import Mathlib
import Conjectures.Goldbach.Hpz75aOrbit
import Conjectures.Goldbach.Hpz75aSplit

/- Two missing sites in a row, following the question motivated by
   Le Cao, QUOTIENT-FIBERS.md, section 2. Orbit and Split supply the
   one-row minimum and the energy decomposition respectively. -/

namespace Hpz75aMinimum

open Finset

def adj (m d b : ℕ) := max (b - m / d * (d / 2)) (2 * b - m)

def cost (m d b : ℕ) := (m - 4) * b ^ 2 + 2 * b + 2 * adj m d b

def step (m d b : ℕ) := cost m d (b + 1) - cost m d b

lemma cost_step (m d b : ℕ) :
    cost m d (b + 1) = cost m d b + step m d b := by
  unfold step
  symm
  apply Nat.add_sub_of_le
  have h : adj m d b ≤ adj m d (b + 1) := by unfold adj; omega
  unfold cost
  gcongr <;> omega

lemma convex (m d : ℕ) (hm : 5 ≤ m) : StrictMono (step m d) := by
  apply strictMono_nat_of_lt_succ
  intro b
  have ha : 2 * adj m d (b+1) ≤ adj m d b + adj m d (b+2) := by
    unfold adj
    rcases max_choice (b+1 - m / d * (d / 2)) (2 * (b+1) - m) with h | h
    · rw [h]
      apply le_trans _ (Nat.add_le_add (le_max_left _ _) (le_max_left _ _))
      omega
    · rw [h]
      apply le_trans _ (Nat.add_le_add (le_max_right _ _) (le_max_right _ _))
      omega
  have hd : cost m d b + cost m d (b+2) =
      2 * cost m d (b+1) + 2 * (m - 4) +
        2 * (adj m d b + adj m d (b+2) - 2 * adj m d (b+1)) := by
    generalize hz : adj m d b + adj m d (b+2) - 2 * adj m d (b+1) = z
    have he : adj m d b + adj m d (b+2) = z + 2 * adj m d (b+1) := by omega
    unfold cost
    linear_combination 2 * he
  have hlt : 2 * cost m d (b+1) < cost m d b + cost m d (b+2) := by
    rw [hd]
    omega
  have h₂ : cost m d (b+2) = cost m d (b+1) + step m d (b+1) :=
    cost_step m d (b+1)
  rw [h₂, cost_step m d b] at hlt
  change step m d b < step m d (b+1)
  omega

/- Work with a common positive offset on both sides, so that even at
   zero population the supporting line needs no signed arithmetic. -/
lemma support (m d q b : ℕ) (hm : 5 ≤ m) :
    cost m d q + b * step m d q ≤ cost m d b + q * step m d q ∧
    (cost m d q + b * step m d q = cost m d b + q * step m d q →
      b = q ∨ b = q + 1) := by
  rcases le_or_gt b q with h | h
  · induction h using Nat.decreasingInduction with
    | self => simp
    | of_succ i hi ih =>
      have hlt := convex m d hm hi
      have he := cost_step m d i
      rw [Nat.succ_mul] at ih
      omega
  · change q + 1 ≤ b at h
    induction h with
    | refl =>
      rw [Nat.succ_mul, cost_step m d q]
      omega
    | @step i hi ih =>
      have hlt := convex m d hm (show q < i from hi)
      rw [Nat.succ_mul, cost_step m d i]
      omega

lemma sum_cost {K : Type} [Fintype K] (m d q r : ℕ) (hm : 5 ≤ m)
    (hr : r ≤ Fintype.card K) (a : K → ℕ)
    (ha : ∑ j, a j = Fintype.card K * q + r) :
    let V := (Fintype.card K - r) * cost m d q + r * cost m d (q + 1)
    V ≤ ∑ j, cost m d (a j) ∧
    ((∑ j, cost m d (a j)) = V → ∀ j, a j = q ∨ a j = q + 1) := by
  intro V
  let L := fun b => cost m d q + b * step m d q
  let R := fun b => cost m d b + q * step m d q
  have h : ∀ j ∈ (univ : Finset K), L (a j) ≤ R (a j) :=
    fun j _ => (support m d q (a j) hm).1
  have hL : ∑ j, L (a j) = V + Fintype.card K * (q * step m d q) := by
    simp only [L, sum_add_distrib, ← sum_mul, sum_const, smul_eq_mul, card_univ, ha]
    dsimp only [V]
    rw [cost_step m d q]
    conv_lhs =>
      lhs
      lhs
      rw [← Nat.sub_add_cancel hr]
    ring
  have hR : ∑ j, R (a j) = (∑ j, cost m d (a j)) + Fintype.card K * (q * step m d q) := by
    simp only [R, sum_add_distrib, sum_const, smul_eq_mul, card_univ]
  have hp := sum_le_sum h
  rw [hL, hR] at hp
  refine ⟨by omega, ?_⟩
  intro he j
  have hsum : ∑ j, L (a j) = ∑ j, R (a j) := by rw [hL, hR, he]
  exact (support m d q (a j) hm).2
    ((sum_eq_sum_iff_of_le h).mp hsum j (mem_univ j))

lemma balanced (K : Type) [Fintype K] (m d s : ℕ) (hn : 0 < Fintype.card K)
    (hs : s ≤ m * Fintype.card K) :
    let n := Fintype.card K
    let q := s / n
    let r := s % n
    ∃ a : K → ℕ, (∀ j, a j ≤ m) ∧ (∑ j, a j) = s ∧
      (∑ j, cost m d (a j)) = (n-r) * cost m d q + r * cost m d (q+1) := by
  classical
  intro n q r
  have hr : r < n := Nat.mod_lt s hn
  have hqr : n * q + r = s := Nat.div_add_mod s n
  obtain ⟨T, _, hT⟩ := exists_subset_card_eq (s := (univ : Finset K))
    (show r ≤ (univ : Finset K).card by rw [card_univ]; exact hr.le)
  let a := fun j : K => if j ∈ T then q+1 else q
  have split_sum (f : ℕ → ℕ) :
      (∑ j, f (a j)) = (n-r) * f q + r * f (q+1) := by
    rw [← sum_compl_add_sum T]
    rw [sum_const_nat (m := f q) (fun j hj => by simp [a, mem_compl.mp hj]),
      sum_const_nat (m := f (q+1)) (fun j hj => by simp [a, hj]), card_compl, hT]
  refine ⟨a, ?_, ?_, split_sum (cost m d)⟩
  · intro j
    have hu : n * q + r ≤ n * m := by rw [hqr, Nat.mul_comm n m]; exact hs
    dsimp only [a]
    split
    · next hj =>
        have hp : 0 < T.card := card_pos.mpr ⟨j, hj⟩
        have hlt : n * q < n * m := by omega
        exact Nat.lt_of_mul_lt_mul_left hlt
    · exact Nat.le_of_mul_le_mul_left (le_trans (Nat.le_add_right _ _) hu) hn
  · have he : (∑ j, a j) = (n-r) * q + r * (q+1) := split_sum id
    rw [he, ← hqr, Nat.mul_add r, Nat.mul_one, ← Nat.add_assoc, ← Nat.add_mul,
      Nat.sub_add_cancel hr.le]

open scoped Classical

variable {G K : Type} [Fintype G]

noncomputable def row (B : Finset (G × K)) (j : K) : Finset G :=
  univ.filter fun x => (x, j) ∈ B

lemma row_card (B : Finset (G × K)) (j : K) :
    (row B j).card = (B.filter fun p => p.2 = j).card := by
  refine card_bij (fun x _ => (x, j)) ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).2, rfl⟩
  · intro x _ y _ h
    exact congrArg Prod.fst h
  · rintro ⟨x, k⟩ hk
    obtain ⟨hx, rfl⟩ := mem_filter.mp hk
    exact ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩

variable [Fintype K]

lemma sum_row (B : Finset (G × K)) : ∑ j, (row B j).card = B.card := by
  simp_rw [row_card]
  exact (card_eq_sum_card_fiberwise (f := Prod.snd) (s := B) (t := univ)
    (fun _ _ => mem_univ _)).symm

variable [AddCommGroup G]

noncomputable def charge (h : G) (S : Finset G) :=
  (Fintype.card G - 4) * S.card ^ 2 + 2 * S.card +
    2 * (S.filter fun x => x + h ∈ S).card

lemma charge_le (h : G) (hh : h ≠ 0) (S : Finset G) :
    cost (Fintype.card G) (addOrderOf h) S.card ≤ charge h S := by
  have hmin : adj (Fintype.card G) (addOrderOf h) S.card ≤
      (S.filter fun x => x+h ∈ S).card :=
    (Conjectures.Goldbach.Hpz75aOrbit G h S.card hh (card_le_univ S)).2 ⟨S, rfl, rfl⟩
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 hmin) _

lemma realize (h : G) (hh : h ≠ 0) (a : K → ℕ) (ha : ∀ j, a j ≤ Fintype.card G) :
    ∃ B : Finset (G × K), B.card = ∑ j, a j ∧
      ∀ j, charge h (row B j) = cost (Fintype.card G) (addOrderOf h) (a j) := by
  have hopt (j : K) : ∃ S : Finset G, S.card = a j ∧
      adj (Fintype.card G) (addOrderOf h) (a j) = (S.filter fun x => x+h ∈ S).card :=
    (Conjectures.Goldbach.Hpz75aOrbit G h (a j) hh (ha j)).1
  choose S hcard hoptimum using hopt
  let B : Finset (G × K) := univ.filter fun p => p.1 ∈ S p.2
  have hrow (j : K) : row B j = S j := by
    ext x
    simp [row, B]
  refine ⟨B, ?_, ?_⟩
  · rw [← sum_row B]
    exact sum_congr rfl fun j _ => by rw [hrow, hcard]
  · intro j
    rw [hrow]
    unfold charge cost
    rw [hcard, hoptimum]

end Hpz75aMinimum

open Hpz75aMinimum

theorem Conjectures.Goldbach.Hpz75aMinimum : (by
  classical
  exact
    ∀ (G K : Type) [AddCommGroup G] [Fintype G] [AddCommGroup K] [Fintype K]
      (h : G) (s : ℕ),
      h ≠ 0 → 5 ≤ Fintype.card G →
      let m := Fintype.card G
      let n := Fintype.card K
      let d := addOrderOf h
      s ≤ m*n →
      let A := (Finset.univ : Finset (G × K)).filter fun x =>
        x.2 = 0 ∧ x.1 ≠ 0 ∧ x.1 ≠ h
      let E := fun B : Finset (G × K) =>
        ∑ x : G × K, ((A ×ˢ B).filter fun p => p.1 + p.2 = x).card^2
      let F := fun b : ℕ => (m-4)*b^2 + 2*b + 2*max (b-(m/d)*(d/2)) (2*b-m)
      let V := (n-s % n)*F (s/n) + (s % n)*F (s/n+1)
      IsLeast {v : ℕ | ∃ B : Finset (G × K), B.card = s ∧ v = E B} V ∧
        ∀ B : Finset (G × K), B.card = s → E B = V →
          ∀ i j : K, (B.filter fun x => x.2 = i).card ≤ (B.filter fun x => x.2 = j).card + 1) := by
  classical
  intro G K _ _ _ _ h s hh hm m n d hs A E F V
  have hn : 0 < n := Fintype.card_pos
  have hsplit (B : Finset (G × K)) : E B = ∑ j, charge h (row B j) :=
    Conjectures.Goldbach.Hpz75aSplit G K h B hh (le_trans (by decide) hm)
  have bound (B : Finset (G × K)) (hB : B.card = s) :
      V ≤ E B ∧ (E B = V → ∀ i j : K, (row B i).card ≤ (row B j).card + 1) := by
    have htot : ∑ j, (row B j).card = n * (s / n) + s % n := by
      rw [sum_row, hB, Nat.div_add_mod]
    obtain ⟨hlo, heq⟩ := sum_cost m d (s / n) (s % n) hm
      (Nat.mod_lt s hn).le (fun j => (row B j).card) htot
    have hhi : (∑ j, cost m d (row B j).card) ≤ E B := by
      rw [hsplit]
      exact Finset.sum_le_sum fun j _ => charge_le h hh (row B j)
    refine ⟨hlo.trans hhi, ?_⟩
    intro hmin i j
    have he : (∑ j, cost m d (row B j).card) = V := le_antisymm (hhi.trans_eq hmin) hlo
    have hi := heq he i
    have hj := heq he j
    omega
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · obtain ⟨a, ha, hsum, hcost⟩ := balanced K m d s hn hs
    obtain ⟨B, hB, hrows⟩ := realize h hh a ha
    refine ⟨B, hB.trans hsum, ?_⟩
    rw [hsplit]
    exact hcost.symm.trans (Finset.sum_congr rfl fun j _ => (hrows j).symm)
  · rintro v ⟨B, hB, rfl⟩
    exact (bound B hB).1
  · intro B hB he i j
    rw [← row_card, ← row_card]
    exact (bound B hB).2 he i j
