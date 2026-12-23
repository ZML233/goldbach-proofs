import Conjectures.TriangleLogSaving.Jr16.Sums
import Conjectures.TriangleLogSaving.Jr16.Potential
import Conjectures.TriangleLogSaving.Je09.FourSpace

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The alternating two-tile chain and its certificates are new. -/

namespace TLS09.J16
open Finset
open Puncture (V)

lemma low_table (g h : Fin 5 → ℤ) {r s : ℕ} (hrs : r = s ∨ (r = 3 ∧ s = 4) ∨ (r = 4 ∧ s = 3))
    (l : Fin 4) (hl : l ≠ 3) : table g r l = table h s l := by
  rcases hrs with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact table_low g h r l hl
  · rw [table_low g h 3 l hl,low_43 h l hl]
  · rw [table_low g h 4 l hl,low_43 h l hl]

lemma tvec_low (i j r s : ℕ) (hrs : r = s ∨ (r = 3 ∧ s = 4) ∨ (r = 4 ∧ s = 3))
    (l : Fin 4) (hl : l ≠ 3) : tvec i r l = tvec j s l := by
  unfold tvec vecA vecB
  split_ifs <;> exact low_table _ _ hrs l hl

lemma fore_rel (r : ℕ) : fore r = r ∨ (fore r = 3 ∧ r = 4) ∨ (fore r = 4 ∧ r = 3) := by
  unfold fore
  split_ifs <;> omega

lemma glue_A {r : ℕ} (h : r = 4 ∨ r = 70 ∨ r = 84 ∨ r = 98) : vecB (fore r) 3 = vecA r 3 := by
  obtain ⟨h1,h2,h3,h4⟩ := glue_even
  rcases h with rfl|rfl|rfl|rfl
  · exact h1.symm
  · exact h2.symm
  · exact h3.symm
  · exact h4.symm

lemma glue_B {r : ℕ} (h : r < 3 ∨ r = 4) :
    (vecB r 3 : ℝ) = vecA (fore r) 3 * rate := by
  obtain ⟨h0,h1,h2,h4⟩ := glue_odd
  have key (x y : ℤ) (e : x * den = y * num) : (x : ℝ) = y * rate := by
    rw [rate,← mul_div_assoc,eq_div_iff den_ne]
    exact_mod_cast e
  have h' : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 4 := by omega
  rcases h' with rfl|rfl|rfl|rfl
  · exact key _ _ h0
  · exact key _ _ h1
  · exact key _ _ h2
  · exact key _ _ h4

noncomputable section

def pot (a : Pos) : RV := shift (tvec a.1 a.2) (rate ^ (a.1 / 2))

lemma pot_link (i r : ℕ) : pot (link i r) = shift (tvec i r) (rate ^ (i / 2)) := by
  unfold link
  split_ifs with h
  · funext l
    simp only [pot,shift]
    by_cases hl : l = 3
    · subst hl
      simp only [ite_true]
      unfold outPort at h
      rcases Nat.mod_two_eq_zero_or_one i with hi|hi
      · have e1 : (i+1)/2 = i/2 := by omega
        have t1 : tvec (i+1) (fore r) = vecB (fore r) := by simp [tvec,show ¬ (i+1) % 2 = 0 by omega]
        have t2 : tvec i r = vecA r := by simp [tvec,hi]
        rw [e1,t1,t2,glue_A (by omega)]
      · have e1 : (i+1)/2 = i/2 + 1 := by omega
        have t1 : tvec (i+1) (fore r) = vecA (fore r) := by simp [tvec,show (i+1) % 2 = 0 by omega]
        have t2 : tvec i r = vecB r := by simp [tvec,hi]
        rw [e1,t1,t2,glue_B (by omega),pow_succ]
        ring
    · simp only [hl,ite_false]
      exact_mod_cast tvec_low (i+1) i (fore r) r (fore_rel r) l hl
  · rfl

lemma pot_column {L : Layout} {z : Pos} (hz : z ∈ pts L) (l : Fin 4) :
    (∑ a ∈ column z, pot a l) = (cvec l : ℝ) := by
  rw [col_sum]
  simp only [pot_link,shift]
  by_cases h : l = 3
  · simp only [h,ite_true,← sum_mul,← Int.cast_sum,column_t z.1 (pt_mem hz)]
    simp [cvec]
  · simp only [h,ite_false,← Int.cast_sum,column_t z.1 (pt_mem hz)]

def gvec (L : Layout) (l : Fin 4) : ℝ := (∑ a ∈ readers L, pot a l) - 2 * cvec l

lemma pot_equation (L : Layout) (d : Pos → ℝ) (l : Fin 4) :
    (∑ a ∈ readers L, pot a l * score L d a) = gvec L l * total L d :=
  weighted L d (fun a => pot a l) (cvec l) (fun _ h => pot_column h l)

/- The alternating geometric sum, multiplied by `1 - rate`. -/
lemma alt_form (a b : ℝ) (n : ℕ) :
    (∑ i ∈ range n, rate ^ (i/2) * (if i % 2 = 0 then a else b)) * (1 - rate) =
      (a+b) * (1 - rate ^ (n/2)) + (if n % 2 = 1 then a * rate ^ (n/2) * (1 - rate) else 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,add_mul,ih]
    rcases Nat.even_or_odd' n with ⟨m,rfl|rfl⟩
    · have e1 : 2*m/2 = m := by omega
      have e2 : (2*m+1)/2 = m := by omega
      have e3 : 2*m % 2 = 0 := by omega
      have e4 : (2*m+1) % 2 = 1 := by omega
      simp only [e1,e2,e3,e4,ite_true,show ¬ (0 = 1) by decide,ite_false]
      ring
    · have e1 : (2*m+1)/2 = m := by omega
      have e2 : (2*m+1+1)/2 = m+1 := by omega
      have e3 : (2*m+1) % 2 = 1 := by omega
      have e4 : (2*m+1+1) % 2 = 0 := by omega
      simp only [e1,e2,e3,e4,ite_true,show ¬ (1 = 0) by decide,show ¬ (0 = 1) by decide,ite_false]
      ring

end

def oddSet := (range 1124).filter (fun r => ¬ (r = 3 ∨ r = 70 ∨ r = 84 ∨ r = 98))

def L0 : ℤ := ∑ r ∈ range 4, lift alpha r
def LA : ℤ := ∑ r ∈ Ico 4 1124, lift alpha r
def LB : ℤ := ∑ r ∈ oddSet, lift beta r
def EA : ℤ := ∑ r ∈ Ico 1124 1130, lift alpha r
def EB : ℤ := ∑ r ∈ Ico 1124 1130, lift beta r

lemma vecA_low (r : ℕ) (l : Fin 4) (hl : l ≠ 3) : vecA r l = 272 * vec r l - wv l * pr r := by
  fin_cases l <;> simp_all [vecA,table]

lemma odd_sum (f : ℕ → ℤ) :
    (∑ r ∈ oddSet, f r) = (∑ r ∈ range 1124, f r) - (f 3 + f 70 + f 84 + f 98) := by
  have h := sum_filter_add_sum_filter_not (range 1124)
    (fun r => r = 3 ∨ r = 70 ∨ r = 84 ∨ r = 98) f
  have e : (range 1124).filter (fun r => r = 3 ∨ r = 70 ∨ r = 84 ∨ r = 98) = {3,70,84,98} := by
    ext r
    simp only [mem_filter,mem_range,mem_insert,mem_singleton]
    omega
  rw [e,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton] at h
  have h' : (∑ r ∈ oddSet, f r) = ∑ x ∈ (range 1124).filter
      (fun x => ¬ (x = 3 ∨ x = 70 ∨ x = 84 ∨ x = 98)), f x := rfl
  rw [h']
  linarith

lemma pr_range : (∑ r ∈ range 1124, pr r) = 140 ∧ (∑ r ∈ Ico 4 1124, pr r) = 136 := by
  simp only [pr]
  rw [← sum_filter,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one]
  rw [show (range 1124).filter (fun r => r < 140) = range 140 from by
      ext; simp only [mem_filter,mem_range]; omega,
    show (Ico 4 1124).filter (fun r => r < 140) = Ico 4 140 from by
      ext; simp only [mem_filter,mem_Ico]; omega]
  simp

lemma vec_range (l : Fin 4) (hl : l ≠ 3) :
    (∑ r ∈ range 1124, vec r l) = vec 0 l + vec 1 l + vec 2 l + vec 3 l := by
  rw [← sum_range_add_sum_Ico _ (show 4 ≤ 1124 by decide),level_eq l,if_neg hl]
  simp [sum_range_succ]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 16384 in
lemma w_rows : ∀ l : Fin 4, l ≠ 3 →
    vec 0 l + vec 1 l + vec 2 l - (vec 70 l + vec 84 l + vec 98 l) = wv l := by
  decide +kernel

lemma low_even (l : Fin 4) (hl : l ≠ 3) : (∑ r ∈ Ico 4 1124, vecA r l) = -136 * wv l := by
  rw [sum_congr rfl (fun r _ => vecA_low r l hl),sum_sub_distrib,← mul_sum,← mul_sum,
    level_eq l,if_neg hl,pr_range.2]
  ring

lemma low_odd (l : Fin 4) (hl : l ≠ 3) : (∑ r ∈ oddSet, vecA r l) = 136 * wv l := by
  rw [sum_congr rfl (fun r _ => vecA_low r l hl),odd_sum,sum_sub_distrib,← mul_sum,← mul_sum,
    vec_range l hl,pr_range.1]
  have hw := w_rows l hl
  simp only [pr,show (3 : ℕ) < 140 by decide,show (70 : ℕ) < 140 by decide,
    show (84 : ℕ) < 140 by decide,show (98 : ℕ) < 140 by decide,ite_true]
  linear_combination 272 * hw

lemma base_sum (i : ℕ) {A : Type} [AddCommMonoid A] (f : ℕ → A) :
    (∑ r ∈ base i, f r) = (if i = 0 then ∑ r ∈ range 4, f r else 0) +
      (if i % 2 = 0 then ∑ r ∈ Ico 4 1124, f r else ∑ r ∈ oddSet, f r) := by
  rcases Nat.eq_zero_or_pos i with h|h
  · subst i
    have e : base 0 = range 1124 := by
      ext r
      simp [base,owned]
    rw [e,← sum_range_add_sum_Ico f (show 4 ≤ 1124 by decide)]
    simp
  rw [if_neg (by omega),zero_add]
  split_ifs with hi
  · rw [show base i = Ico 4 1124 from by
      ext r
      simp only [base,owned,inPort,mem_filter,mem_range,mem_Ico]
      omega]
  · rw [show base i = oddSet from by
      ext r
      simp only [base,owned,inPort,oddSet,mem_filter,mem_range]
      omega]

lemma tile_low (i : ℕ) (l : Fin 4) (hl : l ≠ 3) :
    (∑ r ∈ base i, tvec i r l) = (if i = 0 then ∑ r ∈ range 4, vecA r l else 0) +
      (if i % 2 = 0 then -136 * wv l else 136 * wv l) := by
  have e (r : ℕ) : tvec i r l = vecA r l := tvec_low i 0 r r (.inl rfl) l hl
  simp only [e]
  rw [base_sum]
  split_ifs <;> simp [low_even l hl,low_odd l hl]

lemma tile_top (i : ℕ) :
    (∑ r ∈ base i, tvec i r 3) = (if i = 0 then L0 else 0) +
      (if i % 2 = 0 then LA else LB) := by
  rw [base_sum]
  unfold tvec L0 LA LB
  split_ifs <;> first | (simp [vecA,vecB,table]; done) | omega

lemma extra_top (i : ℕ) :
    (∑ r ∈ Ico 1124 1130, tvec i r 3) = if i % 2 = 0 then EA else EB := by
  unfold tvec EA EB
  split_ifs <;> simp [vecA,vecB,table]

lemma alternate_sum (K : ℕ) (a : ℤ) :
    (∑ i ∈ range K, if i % 2 = 0 then -a else a) = if K % 2 = 1 then -a else 0 := by
  induction K with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    rcases Nat.mod_two_eq_zero_or_one n with h|h
    · simp [h,show (n+1) % 2 = 1 by omega]
    · simp [h,show (n+1) % 2 = 0 by omega]

lemma first_only {K : ℕ} (hK : 0 < K) (g : ℕ → ℝ) (c : ℝ) :
    (∑ i ∈ range K, g i * (if i = 0 then c else 0)) = g 0 * c := by
  rw [Finset.sum_eq_single 0]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact (h (mem_range.mpr hK)).elim

def fixedPart (u p : ℕ) : V := fun j =>
  if j = 3 then 1 else
    (∑ r ∈ range 4, vecA r j) + (if p % 2 = 1 then -136 * wv j else 0) +
      (u : ℤ) * (∑ r ∈ Ico 1124 1130, vecA r j) - 2 * cvec j

def altQ (n : ℕ) (a b : ℤ) : ℚ :=
  ∑ i ∈ range n, rateQ ^ (i/2) * (if i % 2 = 0 then (a : ℚ) else b)

def initialValue (u : ℕ) : ℚ := L0 + (LA + LB) / (1 - rateQ) + altQ u EA EB

def terminal (p : ℕ) : ℚ := -(LA + LB) / (1 - rateQ) + (if p % 2 = 1 then (LA : ℚ) else 0)

noncomputable section

lemma one_sub_rate : (1 : ℝ) - rate ≠ 0 := by
  have := rate_lt
  intro h
  have e : rate = 1 := by linarith
  rw [e] at this
  norm_num at this

lemma alt_closed (a b : ℝ) (n : ℕ) :
    (∑ i ∈ range n, rate ^ (i/2) * (if i % 2 = 0 then a else b)) =
      (a+b) / (1 - rate) + rate ^ (n/2) * (-(a+b) / (1 - rate) +
        (if n % 2 = 1 then a else 0)) := by
  have h := alt_form a b n
  have hn := one_sub_rate
  field_simp
  split_ifs at h ⊢ <;> linear_combination h

lemma altQ_cast (n : ℕ) (a b : ℤ) :
    (altQ n a b : ℝ) = ∑ i ∈ range n, rate ^ (i/2) * (if i % 2 = 0 then (a : ℝ) else b) := by
  unfold altQ
  push_cast
  simp only [rate_cast]
  apply sum_congr rfl
  intro i _
  split_ifs <;> rfl

lemma gvec_form (L : Layout) :
    gvec L = shift (fixedPart L.u L.K) ((initialValue L.u : ℝ) + terminal L.K * rate ^ (L.K/2)) := by
  funext l
  unfold gvec
  rw [readers_split]
  simp only [pot_link,shift]
  by_cases hl : l = 3
  · subst hl
    simp only [ite_true,fixedPart,one_mul]
    have h1 (i : ℕ) : (∑ r ∈ base i, (tvec i r 3 : ℝ) * rate ^ (i/2)) =
        rate ^ (i/2) * ((if i = 0 then (L0 : ℝ) else 0) + (if i % 2 = 0 then (LA : ℝ) else LB)) := by
      rw [← sum_mul,← Int.cast_sum,tile_top]
      push_cast
      split_ifs <;> ring
    have h2 (i : ℕ) : (∑ r ∈ Ico 1124 1130, (tvec i r 3 : ℝ) * rate ^ (i/2)) =
        rate ^ (i/2) * (if i % 2 = 0 then (EA : ℝ) else EB) := by
      rw [← sum_mul,← Int.cast_sum,extra_top]
      push_cast
      split_ifs <;> ring
    simp only [h1,h2,mul_add,sum_add_distrib,first_only L.pos,pow_zero,one_mul,
      alt_closed,cvec]
    have hc : (Matrix.vecCons (272 * increase 0 - 3 * wv 0) ![272 * increase 1 - 3 * wv 1,
      272 * increase 2 - 3 * wv 2, 0] 3 : ℤ) = 0 := rfl
    unfold initialValue terminal
    push_cast
    rw [altQ_cast,alt_closed,rate_cast]
    simp only [Int.cast_zero,mul_zero,sub_zero]
    split_ifs <;> (try simp only [Rat.cast_intCast]) <;> ring
  · simp only [hl,ite_false,fixedPart]
    have h1 (i : ℕ) : (∑ r ∈ base i, (tvec i r l : ℝ)) =
        (if i = 0 then ∑ r ∈ range 4, (vecA r l : ℝ) else 0) +
          (if i % 2 = 0 then -136 * (wv l : ℝ) else 136 * wv l) := by
      rw [← Int.cast_sum,tile_low i l hl]
      push_cast
      split_ifs <;> ring
    have h2 (i : ℕ) : (∑ r ∈ Ico 1124 1130, (tvec i r l : ℝ)) =
        ∑ r ∈ Ico 1124 1130, (vecA r l : ℝ) := by
      apply sum_congr rfl
      intro r _
      exact_mod_cast tvec_low i 0 r r (.inl rfl) l hl
    simp only [h1,h2,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
    have h3 : (∑ i ∈ range L.K, (if i = 0 then ∑ r ∈ range 4, (vecA r l : ℝ) else 0)) =
        ∑ r ∈ range 4, (vecA r l : ℝ) := by
      rw [sum_ite_eq' (range L.K) 0]
      simp [L.pos]
    have h4 : (∑ i ∈ range L.K, (if i % 2 = 0 then -136 * (wv l : ℝ) else 136 * wv l)) =
        if L.K % 2 = 1 then -136 * (wv l : ℝ) else 0 := by
      have := alternate_sum L.K (136 * wv l)
      have e : (∑ i ∈ range L.K, (if i % 2 = 0 then -136 * (wv l : ℝ) else 136 * wv l)) =
          ((∑ i ∈ range L.K, if i % 2 = 0 then -(136 * wv l) else 136 * wv l : ℤ) : ℝ) := by
        push_cast
        apply sum_congr rfl
        intro i _
        split_ifs <;> ring
      rw [e,this]
      split_ifs <;> simp
    rw [h3,h4]
    push_cast
    split_ifs <;> ring

end

end TLS09.J16
