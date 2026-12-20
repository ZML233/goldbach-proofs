import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Ring.Finset

private theorem bmPoint (d k : ℤ) : (2*k+1)*d-k*(k+1) ≤ d^2 := by
  have h : 0 ≤ (d-k)*(d-k-1) := by
    by_cases hk : k < d
    · exact mul_nonneg (by omega) (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  nlinarith only [h]

private theorem bmSum (x p m : ℕ) (d : ℕ → ℕ) (hm : m ≤ p)
    (hx : x ≤ ∑ i ∈ Finset.range m, d i) :
    p*(x/p)^2 + (2*(x/p)+1)*(x % p) ≤ ∑ i ∈ Finset.range m, (d i)^2 := by
  let k := (x/p : ℕ)
  have hk : x % p + p * k = x := Nat.mod_add_div x p
  have H := Finset.sum_le_sum (s := Finset.range m) (fun i _ => bmPoint (d i : ℤ) (k : ℤ))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at H
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at H
  have hx' : (x : ℤ) ≤ ∑ i ∈ Finset.range m, (d i : ℤ) := by exact_mod_cast hx
  have hm' : (m : ℤ) ≤ p := by exact_mod_cast hm
  have hk' : (x % p : ℕ) + (p : ℤ) * (k : ℤ) = x := by exact_mod_cast hk
  change p*k^2 + (2*k+1)*(x % p) ≤ _
  have Hx := mul_le_mul_of_nonneg_left hx' (show 0 ≤ 2*(k : ℤ)+1 by positivity)
  have Hm := mul_le_mul_of_nonneg_right hm' (show 0 ≤ (k : ℤ)*((k : ℤ)+1) by positivity)
  have hi : (p : ℤ)*(k : ℤ)^2 + (2*(k : ℤ)+1)*(↑(x % p) : ℤ) =
      (2*(k : ℤ)+1)*(x : ℤ) - (p : ℤ)*((k : ℤ)*((k : ℤ)+1)) := by
    conv_rhs => rw [← hk']
    ring
  have HH : (p : ℤ)*(k : ℤ)^2 + (2*(k : ℤ)+1)*(↑(x % p) : ℤ) ≤ ∑ i ∈ Finset.range m, (d i : ℤ)^2 := by
    rw [hi]
    linarith only [H,Hx,Hm]
  exact_mod_cast HH

private def bmRamp (x p i : ℕ) := (x/p)*(p-i)+(x % p-i)

private theorem bmRampEdge (x p i : ℕ) (hi : i < p) :
    Nat.dist (bmRamp x p i) (bmRamp x p (i+1))
      = x/p + if i < x % p then 1 else 0 := by
  have hp : p - i = p - (i+1) + 1 := by omega
  unfold bmRamp
  rw [hp, Nat.mul_add]
  by_cases h : i < x % p
  · rw [ite_eq_left h]
    have hr : x % p-i = x % p-(i+1)+1 := by omega
    have e : x / p * (p - (i + 1)) + x / p * 1 + (x % p - i) =
        x / p * (p - (i + 1)) + (x % p - (i + 1)) + (x/p + 1) := by rw [hr]; simp only [Nat.mul_one]; omega
    rw [e, Nat.dist]
    omega
  · rw [ite_eq_right h]
    have hz : x % p-i = 0 := by omega
    have hz' : x % p-(i+1) = 0 := by omega
    rw [hz,hz',Nat.mul_one,Nat.add_zero,Nat.add_zero]
    simp only [Nat.add_zero]
    rw [Nat.dist_eq_sub_of_le_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

private theorem bmRampCost (x p : ℕ) (hp : 0 < p) :
    (∑ i ∈ Finset.range p, (Nat.dist (bmRamp x p i) (bmRamp x p (i+1)))^2)
      = p*(x/p)^2 + (2*(x/p)+1)*(x % p) := by
  have hr := Nat.mod_lt x hp
  calc
    _ = ∑ i ∈ Finset.range p, ((x/p)^2 + if i < x % p then 2*(x/p)+1 else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [bmRampEdge x p i (Finset.mem_range.mp hi)]
      split_ifs <;> ring
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [← Finset.sum_filter]
      have he : (Finset.range p).filter (fun i => i < x % p) = Finset.range (x % p) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [he]
      simp [Nat.mul_comm]

private theorem bmWalk (r : ℕ → ℕ) (m : ℕ) :
    Nat.dist (r 0) (r m) ≤ ∑ i ∈ Finset.range m, Nat.dist (r i) (r (i+1)) := by
  induction m with
  | zero => simp [Nat.dist_self]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (Nat.dist.triangle_inequality (r 0) (r n) (r (n+1))).trans (Nat.add_le_add_right ih _)

private theorem bmRampZero (x p i : ℕ) (hp : 0 < p) (hi : p ≤ i) :
    bmRamp x p i = 0 := by
  unfold bmRamp
  rw [Nat.sub_eq_zero_of_le hi, Nat.sub_eq_zero_of_le ((Nat.mod_lt x hp).le.trans hi)]
  simp

private theorem bmRampStart (x p : ℕ) : bmRamp x p 0 = x := by
  unfold bmRamp
  simpa only [Nat.sub_zero, Nat.add_comm, Nat.mul_comm] using Nat.mod_add_div x p

theorem Conjectures.Goldbach.Hpj18aGapThreshold : (by
  classical
  exact
    ∀ a b z L E : ℕ, 0 < a → 0 < b → 0 < z →
    let F := fun x p : ℕ => p*(x/p)^2 + (2*(x/p)+1)*(x % p)
    ((∃ r : ℕ → ℕ, r 0 = a ∧ r L = b ∧
      z ≤ ((Finset.range (L+1)).filter (fun i => r i = 0)).card ∧
      (∑ i ∈ Finset.range L, (Nat.dist (r i) (r (i+1)))^2) ≤ E) ↔
      (∃ p q : ℕ, 0 < p ∧ 0 < q ∧ p+q+z = L+1 ∧ F a p + F b q ≤ E))) := by
  classical
  intro a b z L E ha hb hz
  dsimp only
  constructor
  · rintro ⟨r,ha0,hbL,hz0,hE⟩
    let Z := (Finset.range (L+1)).filter (fun i => r i = 0)
    have hne : Z.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hz hz0)
    let j := Z.min' hne
    let k := Z.max' hne
    have hj := Finset.mem_filter.mp (Finset.min'_mem Z hne)
    have hk := Finset.mem_filter.mp (Finset.max'_mem Z hne)
    change j ∈ Finset.range (L+1) ∧ r j = 0 at hj
    change k ∈ Finset.range (L+1) ∧ r k = 0 at hk
    have hjk : j ≤ k := Finset.min'_le Z k (Finset.max'_mem Z hne)
    have hkl : k < L := by
      have h := Finset.mem_range.mp hk.1
      by_contra! hh
      have : k = L := by omega
      rw [this,hbL] at hk
      omega
    have hj0 : 0 < j := by
      by_contra! h
      have e : j = 0 := by omega
      have hh := hj.2
      rw [e,ha0] at hh
      omega
    have hs : Z ⊆ (Finset.range (k+1-j)).image (fun i => j+i) := by
      intro i hi
      have h₁ := Finset.min'_le Z i hi
      have h₂ := Finset.le_max' Z i hi
      exact Finset.mem_image.mpr ⟨i-j,Finset.mem_range.mpr (by omega),by omega⟩
    have hsize : z ≤ k+1-j := by
      have t := hz0.trans ((Finset.card_le_card hs).trans Finset.card_image_le)
      simpa only [Finset.card_range] using t
    let p := k+1-z
    let q := L-k
    have hpj : j ≤ p := by dsimp [p]; omega
    have hp : 0 < p := hj0.trans_le hpj
    have hq : 0 < q := by dsimp [q]; omega
    refine ⟨p,q,hp,hq,by dsimp [p,q]; omega,?_⟩
    have hl := bmWalk r j
    rw [ha0,hj.2,Nat.dist_zero_right] at hl
    have hr := bmWalk (fun i => r (L-i)) q
    have hLq : L-q = k := by dsimp [q]; omega
    simp only [Nat.sub_zero] at hr
    change Nat.dist (r L) (r (L-q)) ≤ _ at hr
    rw [hbL,hLq,hk.2,Nat.dist_zero_right] at hr
    have cl := bmSum a p j _ hpj hl
    have cr := bmSum b q q _ le_rfl hr
    let d := fun i => (Nat.dist (r i) (r (i+1)))^2
    have hsuf : (∑ i ∈ Finset.range q, (Nat.dist (r (L-i)) (r (L-(i+1))))^2)
        = ∑ i ∈ Finset.range q, d (k+i) := by
      rw [← Finset.sum_range_reflect (fun i => d (k+i)) q]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have e₁ : k+(q-1-i) = L-(i+1) := by dsimp [q] at *; omega
      unfold d
      simp only [e₁]; rw [show L-(i+1)+1=L-i by dsimp [q] at *; omega,Nat.dist_comm]
    rw [hsuf] at cr
    have hc : (∑ i ∈ Finset.range j, d i) ≤ ∑ i ∈ Finset.range k, d i :=
      Finset.sum_le_sum_of_subset (Finset.range_mono hjk)
    have hsplit := Finset.sum_range_add d k q
    have heq : k+q = L := by dsimp [q]; omega
    rw [heq] at hsplit
    change _ ≤ E
    change _ ≤ ∑ i ∈ Finset.range j, d i at cl
    change (∑ i ∈ Finset.range L, d i) ≤ E at hE
    omega
  · rintro ⟨p,q,hp,hq,hs,hE⟩
    have hpq : p+q ≤ L := by omega
    let r := fun i => bmRamp a p i + bmRamp b q (L-i)
    refine ⟨r,?_,?_,?_,?_⟩
    · simp [r,bmRampStart,bmRampZero b q L hq (by omega : q ≤ L)]
    · simp [r,bmRampStart,bmRampZero a p L hp (by omega : p ≤ L)]
    · let I : Finset ℕ := (Finset.range z).image (fun i => p+i)
      have hcard : I.card = z := by
        dsimp [I]
        rw [Finset.card_image_of_injective _ (fun x y h => Nat.add_left_cancel h),Finset.card_range]
      rw [← hcard]
      apply Finset.card_le_card
      intro i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      have hj' := Finset.mem_range.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by
        simp [r,bmRampZero a p (p+j) hp (by omega : p ≤ p+j),
          bmRampZero b q (L-(p+j)) hq (by omega : q ≤ L-(p+j))]⟩
    · let d := fun i => (Nat.dist (r i) (r (i+1)))^2
      have hspl : ∑ i ∈ Finset.range L, d i =
          (∑ i ∈ Finset.range p, d i)+(∑ i ∈ Finset.range (L-q-p), d (p+i))
          +(∑ i ∈ Finset.range q, d ((L-q)+i)) := by
        conv_lhs => rw [show L = (L-q)+q by omega,Finset.sum_range_add]
        congr 1
        conv_lhs => rw [show L-q = p+(L-q-p) by omega,Finset.sum_range_add]
      have hl : (∑ i ∈ Finset.range p, d i) = p*(a/p)^2+(2*(a/p)+1)*(a % p) := by
        rw [← bmRampCost a p hp]
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        simp [d,r,bmRampZero b q (L-i) hq (by omega : q ≤ L-i),
          bmRampZero b q (L-(i+1)) hq (by omega : q ≤ L-(i+1))]
      have hm : (∑ i ∈ Finset.range (L-q-p), d (p+i)) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hi' := Finset.mem_range.mp hi
        simp [d,r,bmRampZero a p (p+i) hp (by omega : p ≤ p+i),
          bmRampZero a p (p+i+1) hp (by omega : p ≤ p+i+1),
          bmRampZero b q (L-(p+i)) hq (by omega : q ≤ L-(p+i)),
          bmRampZero b q (L-(p+i+1)) hq (by omega : q ≤ L-(p+i+1)),Nat.dist_self]
      have hr : (∑ i ∈ Finset.range q, d ((L-q)+i)) = q*(b/q)^2+(2*(b/q)+1)*(b % q) := by
        rw [← bmRampCost b q hq,← Finset.sum_range_reflect (fun i => d (L-q+i)) q]
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have e₁ : L-(L-q+(q-1-i)) = i+1 := by omega
        have e₂ : L-(L-q+(q-1-i)+1) = i := by omega
        simp only [d,r,bmRampZero a p (L-q+(q-1-i)) hp (by omega : p ≤ L-q+(q-1-i)),
          bmRampZero a p (L-q+(q-1-i)+1) hp (by omega : p ≤ L-q+(q-1-i)+1),Nat.zero_add,e₁,e₂]
        rw [Nat.dist_comm]
      change (∑ i ∈ Finset.range L,d i) ≤ E
      rw [hspl,hl,hm,hr,Nat.add_zero]
      exact hE
