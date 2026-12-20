import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Hybrid

/- A product of tag functions supported on pairwise disjoint prime
   sets has at most one nonzero divisor decomposition. This remains
   true when multiplied by the small seed and by either Rosser tail. -/
noncomputable section
namespace L2cCurve
open Finset WangSieve Dyadic2k.RI L2cAlt
variable {N n q : ℕ} {S P Q : Finset ℕ} {L : List (Finset ℕ)} {l : Box}
  {a b : Weight} {η z θ : ℝ} {u : Bool}

theorem odd_ne_rpow (hev : Even N) (hq : Odd q) :
    (q:ℝ) ≠ (N:ℝ)^(7/100:ℝ) := by
  intro he
  have hr : (q:ℝ)^100 = (N:ℝ)^7 := by
    rw [he,← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
    norm_num
  have h : q^100 = N^7 := by exact_mod_cast hr
  have ho : Odd (N^7) := h ▸ hq.pow
  have he' : Even (N^7) := hev.pow_of_ne_zero (by decide)
  have h₀ := Nat.even_iff.mp he'
  have h₁ := Nat.odd_iff.mp ho
  omega

theorem MarkFit.locate (h : MarkFit N L l) (hS : S ∈ L) :
    ∃ w ∈ l, S ⊆ WangS4.marks N w.1 w.2 := by
  induction h with
  | nil => simp at hS
  | @cons A w xs ws h hs ih =>
    rcases List.mem_cons.mp hS with rfl|ht
    · exact ⟨w,List.mem_cons_self,h⟩
    obtain ⟨t,ht',hsub⟩ := ih ht
    exact ⟨t,List.mem_cons_of_mem _ ht',hsub⟩

theorem tag_apply (S : Finset ℕ) {n : ℕ} (hn : n ≠ 0) :
    BB.Mark.tags S n = if n ∈ S then 1 else 0 := by
  rw [BB.Mark.tags,arith_sum_apply]
  simp [WangSieve.mark_apply,hn]

theorem tag_mem (h : BB.Mark.tags S n ≠ 0) : n ∈ S := by
  have hn : n ≠ 0 := fun h' => h (by simp [h'])
  by_contra ht
  exact h ((tag_apply S hn).trans (ite_eq_right ht))

theorem tag_bound (S : Finset ℕ) (n : ℕ) : |BB.Mark.tags S n| ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  rw [tag_apply S hn]
  split <;> norm_num

theorem tags_prime (hp : ∀ p ∈ S, p.Prime) : HasPrimeSupport S (BB.Mark.tags S) := by
  intro n hn p hpn
  have hm := tag_mem hn
  have he := (Nat.prime_dvd_prime_iff_eq (Nat.mem_primeFactors.mp hpn).1
    (hp n hm)).mp (Nat.mem_primeFactors.mp hpn).2.1
  rwa [he]

theorem mul_bound (hd : Disjoint P Q) (hf : HasPrimeSupport P a)
    (hg : HasPrimeSupport Q b) (ha : ∀ n, |a n| ≤ 1) (hb : ∀ n, |b n| ≤ 1)
    (n : ℕ) : |(a*b) n| ≤ 1 := by
  rw [convolution_apply]
  by_cases he : ∃ d ∈ n.divisors, a d * b (n/d) ≠ 0
  · obtain ⟨d,hnd,hd'⟩ := he
    rw [sum_eq_single_of_mem d hnd]
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (ha d)).trans (hb _)
    intro r hnr hne
    by_contra hr
    have h₁ := coprime_of_disjoint_prime_support hd hf hg
      (left_ne_zero_of_mul hr) (right_ne_zero_of_mul hd')
    have h₂ := coprime_of_disjoint_prime_support hd hf hg
      (left_ne_zero_of_mul hd') (right_ne_zero_of_mul hr)
    exact hne (Nat.dvd_antisymm
      (h₁.dvd_of_dvd_mul_right (by rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hnd)]
                                   exact Nat.dvd_of_mem_divisors hnr))
      (h₂.dvd_of_dvd_mul_right (by rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hnr)]
                                   exact Nat.dvd_of_mem_divisors hnd)))
  push Not at he
  rw [sum_eq_zero he,abs_zero]
  exact zero_le_one

def tagUnion : List (Finset ℕ) → Finset ℕ
  | [] => ∅
  | A :: t => A ∪ tagUnion t

theorem mem_tagUnion : q ∈ tagUnion L ↔ ∃ A ∈ L, q ∈ A := by
  induction L with
  | nil => simp [tagUnion]
  | cons A t ih => simp [tagUnion,ih]

theorem tagUnion_prime (hf : MarkFit N L l) :
    ∀ q ∈ tagUnion L, q.Prime ∧ Odd q ∧ ¬q ∣ N := by
  intro p hp
  obtain ⟨S,hS,hp⟩ := mem_tagUnion.mp hp
  obtain ⟨w,_,hw⟩ := hf.locate hS
  obtain ⟨_,hpr,ho,hn,_⟩ := WangS4.mem_marks.mp (hw hp)
  exact ⟨hpr,ho,hn⟩

theorem tags_support (hf : MarkFit N L l) :
    HasPrimeSupport (tagUnion L) (L.map BB.Mark.tags).prod := by
  induction hf with
  | nil =>
    simp only [List.map_nil,List.prod_nil]
    intro n hn
    have he : n = 1 := by
      by_contra he
      exact hn (ArithmeticFunction.one_apply_ne he)
    simp [he]
  | @cons A w xs ws h hs ih =>
    rw [List.map_cons,List.prod_cons,tagUnion]
    exact prime_support_mul
      (prime_support_le (tags_prime (fun _ hp => (WangS4.mem_marks.mp (h hp)).2.1)) subset_union_left)
      (prime_support_le ih subset_union_right)

theorem tags_bound (hf : MarkFit N L l) (hd : L.Pairwise Disjoint)
    (n : ℕ) : |(L.map BB.Mark.tags).prod n| ≤ 1 := by
  induction hf generalizing n with
  | nil =>
    simp only [List.map_nil,List.prod_nil]
    by_cases h : n = 1
    · simp [h]
    rw [ArithmeticFunction.one_apply_ne h]
    norm_num
  | @cons A w xs ws h hs ih =>
    obtain ⟨hA,hxs⟩ := List.pairwise_cons.mp hd
    have hd' : Disjoint A (tagUnion xs) := by
      apply disjoint_left.mpr
      intro p hp hp'
      obtain ⟨S,hS,hq⟩ := mem_tagUnion.mp hp'
      exact disjoint_left.mp (hA S hS) hp hq
    rw [List.map_cons,List.prod_cons]
    exact mul_bound hd' (tags_prime (fun _ hp => (WangS4.mem_marks.mp (h hp)).2.1))
      (tags_support hs) (tag_bound A) (ih hxs) n

theorem marks_disjoint (hN : 1 < N) (hev : Even N) (ha : Admissible l)
    (hf : MarkFit N L l) (hz : z ≤ 7/100) : Disjoint (tagUnion L) (primeSet z N) := by
  apply disjoint_left.mpr
  intro p hp hq
  obtain ⟨S,hS,hp⟩ := mem_tagUnion.mp hp
  obtain ⟨w,hw,hsub⟩ := hf.locate hS
  obtain ⟨_,_,ho,_,hl,_⟩ := WangS4.mem_marks.mp (hsub hp)
  have h₁ : (1:ℝ) ≤ N := by exact_mod_cast hN.le
  have h₂ : (7:ℝ)/100 ≤ w.1 := by linarith [(ha.2.2 w hw).1]
  exact odd_ne_rpow hev ho (le_antisymm
    ((primeSet_mem.mp hq).2.2.2.trans (Real.rpow_le_rpow_of_exponent_le h₁ hz))
    ((Real.rpow_le_rpow_of_exponent_le h₁ h₂).trans hl))

theorem tail_prime : HasPrimeSupport (band η z N) (tail N η z θ u) :=
  fun _ hn => (rosserArithmeticWeight_support _ _ _ (fun _ hp => band_info hp) hn).2.2.2

theorem whole_bound (hN : 1 < N) (hev : Even N) (ha : Admissible l)
    (hf : MarkFit N L l) (hd : L.Pairwise Disjoint)
    (hs : Seed η N a) (hη : η ≤ z) (hz : z ≤ 7/100) (θ : ℝ) (u : Bool) (n : ℕ) :
    |(a * ((L.map BB.Mark.tags).prod * tail N η z θ u)) n| ≤ 1 := by
  rw [mul_left_comm]
  have ht : HasPrimeSupport (primeSet z N) (a * tail N η z θ u) :=
    prime_support_mul (prime_support_le hs.prime (primeSet_mono hN.le hη))
      (prime_support_le tail_prime sdiff_subset)
  exact mul_bound (marks_disjoint hN hev ha hf hz) (tags_support hf) ht (tags_bound hf hd)
    (mul_bound (band_disjoint η z N) hs.prime tail_prime hs.bounded
      (rosserArithmeticWeight_abs_le_one _ _ _)) n

theorem whole_coprime (hf : MarkFit N L l) (hs : Seed η N a)
    (z θ : ℝ) (u : Bool) (n : ℕ)
    (hn : (a * ((L.map BB.Mark.tags).prod * tail N η z θ u)) n ≠ 0) : N.Coprime n := by
  have hp : ∀ p ∈ primeSet η N ∪ (tagUnion L ∪ band η z N), ¬p ∣ N := by
    intro p hp
    rcases mem_union.mp hp with he|hr
    · exact (primeSet_mem.mp he).2.2.1
    rcases mem_union.mp hr with hm|ht
    · exact (tagUnion_prime hf p hm).2.2
    exact (band_mem.mp ht).2.2.1
  exact prime_support_coprime hp (prime_support_mul
    (prime_support_le hs.prime subset_union_left) (prime_support_le (prime_support_mul
      (prime_support_le (tags_support hf) subset_union_left)
      (prime_support_le tail_prime subset_union_right)) subset_union_right)) hn

private theorem split_weight (h : (a*b) n ≠ 0) :
    ∃ r s, n = r*s ∧ a r ≠ 0 ∧ b s ≠ 0 := by
  rw [convolution_apply] at h
  obtain ⟨r,hr,he⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨r,n/r,(Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hr)).symm,
    left_ne_zero_of_mul he,right_ne_zero_of_mul he⟩

theorem tags_length (hN : 1 < N) (hf : MarkFit N L l)
    (n : ℕ) (hn : (L.map BB.Mark.tags).prod n ≠ 0) :
    Odd n ∧ (n:ℝ) ≤ (N:ℝ) ^ (l.map Prod.snd).sum := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  induction hf generalizing n with
  | nil =>
    simp only [List.map_nil,List.prod_nil] at hn
    have he : n = 1 := by
      by_contra he
      exact hn (ArithmeticFunction.one_apply_ne he)
    simp [he]
  | @cons A w xs ws h hs ih =>
    rw [List.map_cons,List.prod_cons] at hn
    obtain ⟨p,m,rfl,ht,hm⟩ := split_weight hn
    obtain ⟨_,_,ho,_,_,hq⟩ := WangS4.mem_marks.mp (h (tag_mem ht))
    obtain ⟨ho',hv⟩ := ih m hm
    refine ⟨ho.mul ho',?_⟩
    rw [Nat.cast_mul,List.map_cons,List.sum_cons,Real.rpow_add hp]
    exact mul_le_mul hq.le hv (by positivity) (by positivity)

theorem whole_support (hN : 1 < N) (hf : MarkFit N L l) (hs : Seed η N a)
    (z θ : ℝ) (u : Bool) (n : ℕ)
    (hn : (a * ((L.map BB.Mark.tags).prod * tail N η z θ u)) n ≠ 0) :
    Odd n ∧ (n:ℝ) ≤ (N:ℝ) ^ ((l.map Prod.snd).sum + 1/100000 + θ) := by
  obtain ⟨r,m,rfl,hr,hm⟩ := split_weight hn
  obtain ⟨s,t,rfl,hss,ht⟩ := split_weight hm
  obtain ⟨hor,hrr⟩ := not_not.mp (mt (hs.support r) hr)
  obtain ⟨hos,hss'⟩ := tags_length hN hf s hss
  obtain ⟨_,hot,htt,_⟩ := rosserArithmeticWeight_support (band η z N) ⌊(N:ℝ)^θ⌋₊ u
    (fun _ hp => band_info hp) ht
  refine ⟨hor.mul (hos.mul hot),?_⟩
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [Nat.cast_mul,Nat.cast_mul,Real.rpow_add hp,Real.rpow_add hp,mul_left_comm,← mul_assoc]
  have h₁ : (r:ℝ) ≤ (N:ℝ)^(1/100000:ℝ) :=
    (Nat.cast_le.mpr hrr).trans (Nat.floor_le (by positivity))
  have h₂ : (t:ℝ) ≤ (N:ℝ)^θ :=
    (Nat.cast_le.mpr htt.le).trans (Nat.floor_le (by positivity))
  exact mul_le_mul (mul_le_mul hss' h₁ (by positivity) (by positivity)) h₂
    (by positivity) (by positivity)

end L2cCurve
end
