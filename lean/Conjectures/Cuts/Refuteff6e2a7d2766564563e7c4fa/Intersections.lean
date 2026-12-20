import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
Finite intersections in the fixed-matrix construction for GN06.
All densities are stated as inequalities on natural numbers. No real
rounding, asymptotic estimates or primality assumptions are used.
-/


namespace GN06.Intersections

open Finset

section Cover

variable {ι α : Type*} [DecidableEq α]

/-- Multiplicity in an indexed family. Repeated sets count separately. -/
def cover (I : Finset ι) (S : ι → Finset α) (y : α) : ℕ :=
  ∑ i ∈ I, if y ∈ S i then 1 else 0

private theorem sum_mem {A Ω : Finset α} (hA : A ⊆ Ω) :
    (∑ y ∈ Ω, if y ∈ A then 1 else 0 : ℕ) = A.card := by
  rw [sum_boole, Nat.cast_id, filter_mem_eq_inter, inter_eq_right.mpr hA]

theorem cover_sum (I : Finset ι) (S : ι → Finset α) (Ω : Finset α)
    (h : ∀ i ∈ I, S i ⊆ Ω) :
    ∑ y ∈ Ω, cover I S y = ∑ i ∈ I, (S i).card := by
  unfold cover
  rw [sum_comm]
  exact sum_congr rfl fun i hi => sum_mem (h i hi)

theorem cover_sq_sum (I : Finset ι) (S : ι → Finset α) (Ω : Finset α)
    (h : ∀ i ∈ I, S i ⊆ Ω) :
    ∑ y ∈ Ω, (cover I S y)^2 = ∑ i ∈ I, ∑ j ∈ I, (S i ∩ S j).card := by
  simp only [cover, Nat.pow_two, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_mem (show S i ∩ S j ⊆ Ω from
    fun _ hy => h i hi (mem_inter.mp hy).1)]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : y ∈ S i <;> simp [hy]

private theorem twice_mul_le {a b : ℕ} (h : a ≤ b) : 2*(a*b) ≤ a^2 + b^2 := by
  have ha := Nat.mul_le_mul_left a h
  have hb := Nat.mul_le_mul_right b h
  have hh := Nat.mul_le_mul_left (b-a) h
  rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm b a] at hh
  rw [Nat.pow_two, Nat.pow_two]
  omega

private theorem sum_sq_le {α : Type*} (Ω : Finset α) (F : α → ℕ) :
    (∑ y ∈ Ω, F y)^2 ≤ Ω.card * ∑ y ∈ Ω, (F y)^2 := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [Nat.pow_two, sum_mul_sum, mul_sum]
  calc
    _ ≤ ∑ x ∈ Ω, ∑ y ∈ Ω, ((F x)^2 + (F y)^2) := by
      refine sum_le_sum fun x _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun y _ => ?_
      rcases Nat.le_total (F x) (F y) with h | h
      · exact twice_mul_le h
      · rw [Nat.mul_comm (F x), Nat.add_comm]
        exact twice_mul_le h
    _ = _ := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id]
      rw [← mul_sum, Nat.two_mul]

/-- Cauchy–Schwarz with the second moment expanded over ordered pairs. -/
theorem cover_cauchy (I : Finset ι) (S : ι → Finset α) (Ω : Finset α)
    (h : ∀ i ∈ I, S i ⊆ Ω) :
    (∑ i ∈ I, (S i).card)^2 ≤ Ω.card * ∑ i ∈ I, ∑ j ∈ I, (S i ∩ S j).card := by
  rw [← cover_sum I S Ω h, ← cover_sq_sum I S Ω h]
  exact sum_sq_le Ω (cover I S)

/-- If the ambient box has size at most 2V and the family covers at
least 4V incidences, two *different* members intersect in more than
a²/(4V) points. The set of indices may have repeated translates. -/
theorem pair_intersection [DecidableEq ι] {a V : ℕ} (I : Finset ι)
    (S : ι → Finset α) (Ω : Finset α) (hV : 0 < V) (hΩ : Ω.card ≤ 2*V)
    (h : ∀ i ∈ I, S i ⊆ Ω) (ha : ∀ i ∈ I, (S i).card = a)
    (hJ : 4*V ≤ I.card*a) :
    ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ a^2 < 4*V*(S i ∩ S j).card := by
  have hpos : 0 < I.card*a := by omega
  have hI : I.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_right hpos)
  have hapos : 0 < a^2 := Nat.pow_pos (Nat.pos_of_mul_pos_left hpos)
  apply Classical.byContradiction
  intro hn
  have row (i : ι) (hi : i ∈ I) :
      4*V*(∑ j ∈ I, (S i ∩ S j).card) < I.card*a^2 + 4*V*a := by
    rw [mul_sum]
    calc
      _ < ∑ j ∈ I, (a^2 + if i = j then 4*V*a else 0) := by
        apply sum_lt_sum
        · intro j hj
          by_cases he : i = j
          · subst j
            simp [ha i hi]
          · rw [ite_eq_right he, Nat.add_zero]
            exact Nat.le_of_not_lt fun hlt => hn ⟨i, hi, j, hj, he, hlt⟩
        · refine ⟨i, hi, ?_⟩
          simp [ha i hi, hapos]
      _ = _ := by
        rw [sum_add_distrib, sum_const_nat (m := a^2) (fun _ _ => rfl)]
        simp [hi]
  have hc := cover_cauchy I S Ω h
  rw [sum_const_nat ha] at hc
  have hlow : 2*(I.card*a)^2 ≤ 4*V*(∑ i ∈ I, ∑ j ∈ I, (S i ∩ S j).card) := by
    have ht := Nat.mul_le_mul_left 2 hc
    rw [← Nat.mul_assoc] at ht
    exact ht.trans (Nat.mul_le_mul_right _ (by omega))
  rw [mul_sum] at hlow
  have hup := sum_lt_sum_of_nonempty hI row
  rw [sum_const_nat (m := I.card*a^2 + 4*V*a) (fun _ _ => rfl)] at hup
  have hbad : 2*(I.card*a)^2 < 2*(I.card*a)^2 := calc
    _ < I.card * (I.card*a^2 + 4*V*a) := lt_of_le_of_lt hlow hup
    _ ≤ I.card * (I.card*a^2 + I.card*a*a) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right a hJ) _)
    _ = _ := by
      rw [Nat.mul_assoc I.card a a, ← Nat.pow_two a, ← Nat.two_mul,
        Nat.mul_left_comm I.card 2, ← Nat.mul_assoc I.card I.card, ← Nat.pow_two I.card, ← Nat.mul_pow]
  exact (Nat.lt_irrefl _) hbad

end Cover

/-- For positive V,a this is exactly the ceiling of 4V/a. -/
def trials (V a : ℕ) := (4*V - 1)/a + 1

theorem trials_cover {V a : ℕ} (ha : 0 < a) : 4*V ≤ trials V a * a := by
  unfold trials
  rw [Nat.mul_comm _ a]
  have := Nat.lt_mul_div_succ (4*V-1) ha
  omega

theorem lt_trials_iff {V a j : ℕ} (hV : 0 < V) (ha : 0 < a) :
    j < trials V a ↔ j*a < 4*V := by
  rw [trials, Nat.lt_succ_iff, Nat.le_div_iff_mul_le ha]
  omega

section Translate

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Translate a finite set by d. -/
def translate (A : Finset G) (d : G) := A.image (fun x => x+d)

/-- Retain exactly the bases x for which x and x+d both belong to A. -/
def common (A : Finset G) (d : G) := A.filter (fun x => x+d ∈ A)

@[simp] theorem mem_common {x d : G} {A : Finset G} :
    x ∈ common A d ↔ x ∈ A ∧ x+d ∈ A := mem_filter

@[simp] theorem card_translate (A : Finset G) (d : G) :
    (translate A d).card = A.card :=
  card_image_of_injOn fun _ _ _ _ he => add_right_cancel he

/-- Pull back an intersection of two translates to a positive difference. -/
theorem translate_inter (A : Finset G) (d : G) {i j : ℕ} (hij : i ≤ j) :
    translate A (i • d) ∩ translate A (j • d) =
      translate (common A ((j-i) • d)) (j • d) := by
  have hshift (x : G) : x + j • d = x + (j-i) • d + i • d := by
    rw [add_assoc, ← add_nsmul, Nat.sub_add_cancel hij]
  ext y
  simp only [translate, mem_inter, mem_image, mem_common]
  constructor
  · rintro ⟨⟨z,hz,ez⟩,⟨x,hx,ex⟩⟩
    refine ⟨x,⟨hx,?_⟩,ex⟩
    have he : x+(j-i) • d = z := add_right_cancel ((hshift x).symm.trans (ex.trans ez.symm))
    exact he.symm ▸ hz
  · rintro ⟨x,⟨hx,hd⟩,ex⟩
    exact ⟨⟨_,hd,(hshift x).symm.trans ex⟩,⟨_,hx,ex⟩⟩

/-- One intersection step. All translates in the hypothesis are of the
same set and the same direction. No disjointness is required. -/
theorem choose_shift (A Ω : Finset G) (d : G) {V : ℕ}
    (hV : 0 < V) (ha : 0 < A.card) (hΩ : Ω.card ≤ 2*V)
    (hroom : ∀ j < trials V A.card, translate A (j • d) ⊆ Ω) :
    ∃ j : ℕ, 0 < j ∧ j < trials V A.card ∧
      A.card^2 < 4*V*(common A (j • d)).card := by
  let I := range (trials V A.card)
  let S := fun j : ℕ => translate A (j • d)
  obtain ⟨i,hi,j,hj,hne,hbig⟩ := pair_intersection I S Ω hV hΩ
    (fun i hi => hroom i (mem_range.mp hi))
    (fun i _ => card_translate A (i • d))
    (by rw [show I.card = trials V A.card from card_range _]; exact trials_cover ha)
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  change A.card^2 < 4*V*(translate A (i • d) ∩ translate A (j • d)).card at hbig
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · rw [translate_inter A d hlt.le, card_translate] at hbig
    exact ⟨j-i, by omega, by omega, hbig⟩
  · rw [inter_comm, translate_inter A d hgt.le, card_translate] at hbig
    exact ⟨i-j, by omega, by omega, hbig⟩

end Translate

/-- Inverse-density bound after i bits, starting at R. -/
def threshold (R : ℕ) : ℕ → ℕ
  | 0 => R
  | i+1 => 4 * (threshold R i)^2

/-- Upper bound for the shared stride, starting at M. -/
def strideMax (Q M R : ℕ) : ℕ → ℕ
  | 0 => M
  | i+1 => 2 * Q * strideMax Q M R i * (4 * threshold R i)

theorem threshold_closed (R i : ℕ) :
    4 * threshold R i = (4*R)^(2^i) := by
  induction i with
  | zero => simp [threshold]
  | succ i ih =>
    rw [threshold, pow_succ 2, pow_mul, ← ih]
    rw [Nat.mul_pow, ← Nat.mul_assoc, Nat.pow_two 4]

theorem retained {V R a u : ℕ} (hV : 0 < V) (hR : V ≤ R*a)
    (hu : a^2 < 4*V*u) : V ≤ 4*R^2*u := by
  apply Nat.le_of_mul_le_mul_left _ hV
  calc
    V * V ≤ (R*a)*(R*a) := Nat.mul_le_mul hR hR
    _ = R^2*a^2 := by rw [← Nat.pow_two, Nat.mul_pow]
    _ ≤ R^2*(4*V*u) := Nat.mul_le_mul_left _ hu.le
    _ = V*(4*R^2*u) := by ac_rfl

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- At a single bit we may use bounds on the inverse density rather
than enumerating the current size in advance. -/
theorem step (A Ω : Finset G) (d : G) {V R : ℕ}
    (hV : 0 < V) (hR : V ≤ R*A.card) (hΩ : Ω.card ≤ 2*V)
    (hroom : ∀ j < 4*R, translate A (j • d) ⊆ Ω) :
    ∃ j : ℕ, 0 < j ∧ j < 4*R ∧ j*A.card < 4*V ∧
      A.card^2 < 4*V*(common A (j • d)).card ∧
      V ≤ 4*R^2*(common A (j • d)).card := by
  have ha := Nat.pos_of_mul_pos_left (lt_of_lt_of_le hV hR)
  have hbound (j : ℕ) (hj : j < trials V A.card) : j < 4*R := by
    apply Nat.lt_of_mul_lt_mul_right (a := A.card)
    calc
      j*A.card < 4*V := (lt_trials_iff hV ha).mp hj
      _ ≤ 4*(R*A.card) := Nat.mul_le_mul_left _ hR
      _ = 4*R*A.card := (Nat.mul_assoc ..).symm
  obtain ⟨j,hj,hjt,hu⟩ := choose_shift A Ω d hV ha hΩ (fun j hj => hroom j (hbound j hj))
  exact ⟨j,hj,hbound j hjt,(lt_trials_iff hV ha).mp hjt,hu,retained hV hR hu⟩

/-- A shared choice of strides and successive intersections. Here
v i is the fixed direction H D_{f_i}. The starting stride is k 0,
and the contribution of bit i uses k (i+1). -/
structure Chain (A : Finset G) (v : ℕ → G) (V Q M R L : ℕ) where
  k : ℕ → ℕ
  front : ℕ → Finset G
  start : k 0 = M
  initial : front 0 = A
  move : ∀ i < L, ∃ j : ℕ, 0 < j ∧ j < 4 * threshold R i ∧
    j * (front i).card < 4*V ∧
    k (i+1) = 2*Q*k i*j ∧
    front (i+1) = common (front i) (k (i+1) • v i) ∧
    (front i).card^2 < 4*V*(front (i+1)).card
  size : ∀ i ≤ L, V ≤ threshold R i * (front i).card
  stride : ∀ i ≤ L, M ∣ k i ∧ 0 < k i ∧ k i ≤ strideMax Q M R i

variable {A : Finset G} {v : ℕ → G} {V Q M R L : ℕ}

/-- Every surviving base works for all binary choices, with the same
stride at each bit. The finset s specifies the positions of the ones. -/
theorem Chain.corners (C : Chain A v V Q M R L) {i : ℕ} (hi : i ≤ L)
    {x : G} (hx : x ∈ C.front i) {s : Finset ℕ} (hs : s ⊆ range i) :
    x + ∑ j ∈ s, C.k (j+1) • v j ∈ A := by
  induction i generalizing x s with
  | zero =>
    rw [range_zero, subset_empty] at hs
    rw [C.initial] at hx
    simpa [hs] using hx
  | succ i ih =>
    obtain ⟨_,_,_,_,_,he,_⟩ := C.move i hi
    rw [he, mem_common] at hx
    have sub {j : ℕ} (hj : j ∈ s) (hne : j ≠ i) : j ∈ range i := by
      have := mem_range.mp (hs hj)
      exact mem_range.mpr (by omega)
    by_cases his : i ∈ s
    · rw [← add_sum_erase s _ his, ← add_assoc]
      exact ih (by omega) hx.2 (fun j hj => sub (mem_erase.mp hj).2 (mem_erase.mp hj).1)
    · exact ih (by omega) hx.1 (fun j hj => sub hj (fun he => his (he ▸ hj)))

theorem Chain.subset (C : Chain A v V Q M R L) {i : ℕ} (hi : i ≤ L) :
    C.front i ⊆ A := by
  intro x hx
  simpa using C.corners hi hx (empty_subset (range i))

theorem Chain.nonempty (C : Chain A v V Q M R L) (hV : 0 < V) {i : ℕ}
    (hi : i ≤ L) : (C.front i).Nonempty :=
  card_pos.mp (Nat.pos_of_mul_pos_left (lt_of_lt_of_le hV (C.size i hi)))

/-- A geometric hypothesis on translates of the *original* anchor set.
The pool can be chosen separately for each trial stride. -/
def Room (A : Finset G) (v : ℕ → G) (V Q M R L : ℕ) : Prop :=
  ∀ i < L, ∀ k : ℕ, M ∣ k → 0 < k → k ≤ strideMax Q M R i →
    ∃ Ω : Finset G, Ω.card ≤ 2*V ∧
      ∀ j < 4 * threshold R i, translate A ((2*Q*k*j) • v i) ⊆ Ω

theorem Chain.extend (C : Chain A v V Q M R L)
    (hV : 0 < V) (hQ : 0 < Q) (hroom : Room A v V Q M R (L+1)) :
    Nonempty (Chain A v V Q M R (L+1)) := by
  obtain ⟨hd,hp,hk⟩ := C.stride L le_rfl
  obtain ⟨Ω,hΩ,htr⟩ := hroom L (by omega) _ hd hp hk
  let d := (2*Q*C.k L) • v L
  have htr' (j : ℕ) (hj : j < 4*threshold R L) :
      translate (C.front L) (j • d) ⊆ Ω := by
    have hr := htr j hj
    rw [mul_nsmul (v L) (2*Q*C.k L)] at hr
    exact (image_mono _ (C.subset le_rfl)).trans hr
  obtain ⟨j,hj,hj',hmin,hpair,hsize⟩ :=
    step (C.front L) Ω d hV (C.size L le_rfl) hΩ htr'
  let next := 2*Q*C.k L*j
  let B := common (C.front L) (next • v L)
  have he : j • d = next • v L := (mul_nsmul (v L) (2*Q*C.k L) j).symm
  rw [he] at hpair hsize
  refine ⟨{
    k := fun i => if i ≤ L then C.k i else next
    front := fun i => if i ≤ L then C.front i else B
    start := by simpa using C.start
    initial := by simpa using C.initial
    move := ?_
    size := ?_
    stride := ?_ }⟩
  · intro i hi
    by_cases hil : i < L
    · simpa only [ite_eq_left hil.le, ite_eq_left (show i+1 ≤ L from hil)] using C.move i hil
    · have : i = L := by omega
      subst i
      simp only [le_refl, ite_true, Nat.not_succ_le_self, ite_false]
      exact ⟨j,hj,hj',hmin,rfl,rfl,hpair⟩
  · intro i hi
    by_cases hil : i ≤ L
    · simpa only [ite_eq_left hil] using C.size i hil
    · have : i = L+1 := by omega
      subst i
      simpa only [ite_eq_right hil, threshold] using hsize
  · intro i hi
    by_cases hil : i ≤ L
    · simpa only [ite_eq_left hil] using C.stride i hil
    · have : i = L+1 := by omega
      subst i
      simp only [ite_eq_right hil, strideMax]
      exact ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _,
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hQ) hp) hj,
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hk) hj'.le⟩

/-- Choose all L strides at once. The ambient-size hypothesis is imposed
only on the original anchor set, never on a still unknown intersection. -/
theorem exists_chain (hV : 0 < V) (hQ : 0 < Q) (hM : 0 < M)
    (hR : V ≤ R*A.card) (hroom : Room A v V Q M R L) :
    Nonempty (Chain A v V Q M R L) := by
  induction L with
  | zero =>
    refine ⟨{
      k := fun _ => M
      front := fun _ => A
      start := rfl
      initial := rfl
      move := fun _ h => False.elim (Nat.not_lt_zero _ h)
      size := ?_
      stride := ?_ }⟩
    · intro i hi
      obtain rfl := Nat.eq_zero_of_le_zero hi
      exact hR
    · intro i hi
      obtain rfl := Nat.eq_zero_of_le_zero hi
      exact ⟨dvd_refl _,hM,le_rfl⟩
  | succ L ih =>
    obtain ⟨C⟩ := ih (fun i hi => hroom i (by omega))
    exact C.extend hV hQ hroom

theorem strideMax_closed (Q M R i : ℕ) :
    strideMax Q M R i = M * (2*Q)^i * (4*R)^(2^i - 1) := by
  induction i with
  | zero => simp [strideMax]
  | succ i ih =>
    have hexp : 2^(i+1)-1 = (2^i-1)+2^i := by
      have : 0 < (2:ℕ)^i := Nat.pow_pos (by decide)
      rw [pow_succ]
      omega
    rw [strideMax, ih, threshold_closed, hexp, pow_add (4*R), pow_succ (2*Q)]
    ac_rfl

/-- Explicit size and stride at the last bit. -/
theorem Chain.last (C : Chain A v V Q M R L) :
    4*V ≤ (4*R)^(2^L) * (C.front L).card ∧
    M ∣ C.k L ∧ 0 < C.k L ∧ C.k L ≤ M * (2*Q)^L * (4*R)^(2^L - 1) := by
  rw [← threshold_closed, Nat.mul_assoc, ← strideMax_closed]
  exact ⟨Nat.mul_le_mul_left 4 (C.size L le_rfl), C.stride L le_rfl⟩

/-- In a finite partition, one occupied cell retains at least the original
density. Its representative can itself be chosen among the survivors. -/
theorem dense_cell {ι α : Type*} [DecidableEq α] (I : Finset ι)
    (B : ι → Finset α) (A : Finset α) (hd : (↑I : Set ι).PairwiseDisjoint B)
    (ha : A.Nonempty) (hsub : A ⊆ I.biUnion B) :
    ∃ i ∈ I, (B i ∩ A).Nonempty ∧
      A.card * (B i).card ≤ (I.biUnion B).card * (B i ∩ A).card := by
  have hsum : ∑ i ∈ I, (B i ∩ A).card = A.card := by
    rw [← sum_mem hsub, sum_biUnion hd]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_boole, Nat.cast_id, filter_mem_eq_inter]
  apply Classical.byContradiction
  intro hn
  have aux (i : ι) (hi : i ∈ I) (hit : (B i ∩ A).Nonempty) :
      (I.biUnion B).card * (B i ∩ A).card < A.card * (B i).card :=
    Nat.lt_of_not_le fun h => hn ⟨i,hi,hit,h⟩
  obtain ⟨x,hx⟩ := ha
  obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp (hsub hx)
  have hweak (i : ι) (hi : i ∈ I) :
      (I.biUnion B).card * (B i ∩ A).card ≤ A.card * (B i).card := by
    by_cases hit : (B i ∩ A).Nonempty
    · exact (aux i hi hit).le
    · have : (B i ∩ A).card = 0 := Nat.eq_zero_of_not_pos (fun h => hit (card_pos.mp h))
      simp [this]
  have hlt := sum_lt_sum hweak ⟨j,hj,aux j hj ⟨x,mem_inter.mpr ⟨hxj,hx⟩⟩⟩
  rw [← mul_sum, ← mul_sum, hsum, ← card_biUnion hd, Nat.mul_comm] at hlt
  exact (Nat.lt_irrefl _) hlt

section Boxes

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- A finite arithmetic progression, parameterized by its number of terms. -/
def line (M : ℕ) (c : ℤ) (n : ℕ) : Finset ℤ :=
  (range n).image (fun j : ℕ => c+(M : ℤ)*j)

/-- A rectangular box in a coset of the lattice M ℤ^ι. -/
def box (M : ℕ) (c : ι → ℤ) (n : ι → ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset (fun u => line M (c u) (n u))

theorem card_line (hM : 0 < M) (c : ℤ) (n : ℕ) :
    (line M c n).card = n := by
  unfold line
  rw [card_image_of_injOn, card_range]
  intro a _ b _ h
  exact Int.natCast_inj.mp (Int.eq_of_mul_eq_mul_left (Int.natCast_ne_zero.mpr hM.ne')
    (add_left_cancel h))

theorem card_box (hM : 0 < M) (c : ι → ℤ) (n : ι → ℕ) :
    (box M c n).card = ∏ u, n u := by
  unfold box
  rw [Fintype.card_piFinset]
  exact prod_congr rfl fun u _ => card_line hM (c u) (n u)

omit [Fintype ι] in
private theorem enlarged_product (n : ι → ℕ) (q e : ℕ)
    (h : ∀ u, q*e ≤ n u) (s : Finset ι) :
    q * (∏ u ∈ s, (n u+e)) ≤
      q * (∏ u ∈ s, n u) + s.card * (∏ u ∈ s, (n u+e)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [prod_insert has, prod_insert has, card_insert_of_notMem has]
    let T := ∏ u ∈ s, (n u+e)
    let U := ∏ u ∈ s, n u
    calc
      _ = n a*(q*T) + (q*e)*T := by
        change q*((n a+e)*T) = _
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_left_comm q (n a), Nat.mul_assoc q e]
      _ ≤ n a*(q*U + s.card*T) + n a*T :=
        Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.mul_le_mul_right _ (h a))
      _ = q*(n a*U) + (s.card+1)*(n a*T) := by
        rw [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.add_assoc,
          Nat.mul_left_comm (n a) q, Nat.mul_left_comm (n a) s.card]
      _ ≤ _ := Nat.add_le_add_left
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))) _

/-- If each side has at least 4 d T lattice points, enlarging it by T
points on each side at most doubles the volume of a d-dimensional box. -/
theorem enlarged_box_bound (n : ι → ℕ) (T : ℕ)
    (h : ∀ u, 4 * Fintype.card ι * T ≤ n u) :
    (∏ u, (n u + 2*T)) ≤ 2 * (∏ u, n u) := by
  let d := Fintype.card ι
  have hd : (univ : Finset ι).card = d := rfl
  by_cases hzero : d = 0
  · have he := card_eq_zero.mp (hd.trans hzero)
    rw [he]
    simp
  have hg (u : ι) : (2*d)*(2*T) ≤ n u := by
    rw [Nat.mul_mul_mul_comm, ← Nat.mul_assoc (2*2) d]
    exact h u
  have hp := enlarged_product n (2*d) (2*T) hg univ
  rw [hd, Nat.mul_assoc 2 d, Nat.mul_assoc 2 d] at hp
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hzero)
  rw [Nat.mul_left_comm d 2]
  omega

private theorem shift_mem_line {c y a : ℤ} {t n T : ℕ} (hy : y ∈ line M c n)
    (ht : t*a.natAbs ≤ T) :
    y + (M*t) • a ∈ line M (c-(M : ℤ)*T) (n+2*T) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  have hi' := mem_range.mp hi
  have hm : ((t : ℤ)*a).natAbs ≤ T := by rwa [Int.natAbs_mul, Int.natAbs_natCast]
  let j := (i : ℤ) + (t : ℤ)*a + T
  have hj : 0 ≤ j ∧ j < (n : ℤ) + 2*T := by
    unfold j
    rcases Int.natAbs_eq ((t : ℤ)*a) with h | h <;> omega
  apply mem_image.mpr
  refine ⟨j.toNat,mem_range.mpr (by omega),?_⟩
  rw [Int.toNat_of_nonneg hj.1, Int.nsmul_eq_mul, Int.natCast_mul, Int.mul_assoc]
  unfold j
  rw [Int.mul_add, Int.mul_add]
  omega

theorem strideMax_mono (Q M R : ℕ) (hQ : 0 < Q) (hR : 0 < R) :
    Monotone (strideMax Q M R) := by
  have ht (i : ℕ) : 0 < 4 * threshold R i := by
    rw [threshold_closed]
    exact Nat.pow_pos (Nat.mul_pos (by decide) hR)
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [strideMax]
    exact ih.trans ((Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) hQ)).trans
      (Nat.le_mul_of_pos_right _ (ht j)))

/-- Maximum trial displacement in lattice coordinates for directions
whose absolute values are bounded by D. -/
def margin (Q R L D : ℕ) : ℕ := ((2*Q)^L * (4*R)^(2^L - 1)) * D

theorem room_of_box {A : Finset (ι → ℤ)} {v : ℕ → ι → ℤ}
    (c : ι → ℤ) (n : ι → ℕ) {D : ℕ}
    (hQ : 0 < Q) (hM : 0 < M) (hR : 0 < R)
    (hsub : A ⊆ box M c n) (hdir : ∀ i < L, ∀ u, (v i u).natAbs ≤ D)
    (hside : ∀ u, 4 * Fintype.card ι * margin Q R L D ≤ n u) :
    Room A v (∏ u, n u) Q M R L := by
  let T := margin Q R L D
  intro i hi k hd _ hk
  refine ⟨box M (fun u => c u - (M : ℤ)*T) (fun u => n u+2*T),?_,?_⟩
  · rw [card_box hM]
    exact enlarged_box_bound n T hside
  intro j hj y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨t,ht⟩ : M ∣ 2*Q*k*j := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _
  have hcap : M*t ≤ strideMax Q M R L := calc
    _ = 2*Q*k*j := ht.symm
    _ ≤ strideMax Q M R (i+1) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hk) hj.le
    _ ≤ strideMax Q M R L := strideMax_mono Q M R hQ hR hi
  rw [strideMax_closed, Nat.mul_assoc] at hcap
  have ht' := Nat.le_of_mul_le_mul_left hcap hM
  rw [ht]
  apply Fintype.mem_piFinset.mpr
  intro u
  rw [Pi.add_apply, Pi.smul_apply]
  exact shift_mem_line (Fintype.mem_piFinset.mp (hsub hx) u)
    (Nat.mul_le_mul ht' (hdir i hi u))

end Boxes

/-- Choose a common cell after the stride configuration has been fixed.
Its retained points continue to work for all subsets of the bit positions. -/
theorem Chain.cell (C : Chain A v V Q M R L) (hV : 0 < V)
    {ι : Type*} (I : Finset ι) (B : ι → Finset G)
    (hd : (↑I : Set ι).PairwiseDisjoint B)
    (hsub : A ⊆ I.biUnion B) (hcard : (I.biUnion B).card ≤ V) :
    ∃ i ∈ I, ∃ S : Finset G, S.Nonempty ∧ S ⊆ B i ∧
      4*(B i).card ≤ (4*R)^(2^L)*S.card ∧
      ∀ x ∈ S, ∀ s ⊆ range L, x + ∑ j ∈ s, C.k (j+1) • v j ∈ A := by
  obtain ⟨i,hi,hit,hfrac⟩ := dense_cell I B (C.front L) hd
    (C.nonempty hV le_rfl) ((C.subset le_rfl).trans hsub)
  refine ⟨i,hi,B i ∩ C.front L,hit,(fun _ hx => (mem_inter.mp hx).1),?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ hV
    calc
      4*(B i).card*V = 4*V*(B i).card := by ac_rfl
      _ ≤ (4*R)^(2^L)*(C.front L).card*(B i).card :=
        Nat.mul_le_mul_right _ C.last.1
      _ = (4*R)^(2^L)*((C.front L).card*(B i).card) := Nat.mul_assoc ..
      _ ≤ (4*R)^(2^L)*(V*(B i ∩ C.front L).card) :=
        Nat.mul_le_mul_left _ (hfrac.trans (Nat.mul_le_mul_right _ hcard))
      _ = _ := by ac_rfl
  · exact fun _ hx _ hs => C.corners le_rfl (mem_inter.mp hx).2 hs

/-- A sufficient finite anchor count and side length for a full binary
configuration on a lattice. The ambient volume counts lattice points. -/
theorem exists_box_chain {ι : Type*} [DecidableEq ι] [Fintype ι]
    {A : Finset (ι → ℤ)} {v : ℕ → ι → ℤ} (c : ι → ℤ) (n : ι → ℕ) {D : ℕ}
    (hQ : 0 < Q) (hM : 0 < M) (hV : 0 < ∏ u, n u)
    (hsub : A ⊆ box M c n) (hcount : (∏ u, n u) ≤ R*A.card)
    (hdir : ∀ i < L, ∀ u, (v i u).natAbs ≤ D)
    (hside : ∀ u, 4 * Fintype.card ι * margin Q R L D ≤ n u) :
    Nonempty (Chain A v (∏ u, n u) Q M R L) :=
  exists_chain hV hQ hM hcount (room_of_box c n hQ hM
    (Nat.pos_of_mul_pos_right (lt_of_lt_of_le hV hcount)) hsub hdir hside)

/-- Actual place values as integers, indexed from zero. -/
def Chain.weights (C : Chain A v V Q M R L) (i : ℕ) : ℤ := C.k (i+1)

theorem Chain.grows (C : Chain A v V Q M R L) {i : ℕ} (hi : i < L) :
    C.k i ∣ C.k (i+1) ∧ 2*Q*C.k i ≤ C.k (i+1) := by
  obtain ⟨j,hj,_,_,he,_⟩ := C.move i hi
  rw [he]
  exact ⟨dvd_mul_of_dvd_left (Nat.dvd_mul_left _ _) _, Nat.le_mul_of_pos_right _ hj⟩

/-- Divisibility and growth in the format used by the integer grid. -/
theorem Chain.weight_data (C : Chain A v V Q M R L)
    (hl : 0 < L) (hq : 0 < Q) {B : ℕ} (hb : B+1 ≤ 2*Q) :
    1 < (C.weights 0).natAbs ∧
    (∀ i, i+1 < L → (B+1)*(C.weights i).natAbs ≤ (C.weights (i+1)).natAbs) ∧
    (∀ i < L, (M : ℤ) ∣ C.weights i) := by
  simp only [weights, Int.natAbs_natCast, Int.natCast_dvd_natCast]
  refine ⟨?_,?_,fun i hi => (C.stride (i+1) hi).1⟩
  · have hp := (C.stride 0 (Nat.zero_le _)).2.1
    exact lt_of_lt_of_le (lt_of_lt_of_le (by omega : 1 < 2*Q)
      (Nat.le_mul_of_pos_right _ hp)) (C.grows hl).2
  · exact fun i hi => (Nat.mul_le_mul_right (C.k (i+1)) hb).trans (C.grows hi).2

section Restriction

variable {n : ℕ} {W : Finset (Fin n → ℤ)} {w : ℕ → ℕ → ℤ}

/-- Extend the finite coordinates by zero. -/
def extendZero (x : Fin n → ℤ) (u : ℕ) : ℤ :=
  if hu : u < n then x ⟨u,hu⟩ else 0

@[simp] theorem extendZero_apply (x : Fin n → ℤ) (u : Fin n) :
    extendZero x u.val = x u := by simp [extendZero,u.isLt]

/-- An induction interface for predicates on unrestricted integer
coordinates. The step has the same shape as GN06.Reuse.anchors. -/
theorem Chain.lift (C : Chain W (fun i u => w i u.val) V Q M R L)
    (P : ℕ → (ℕ → ℤ) → Prop)
    (h0 : ∀ a : ℕ → ℤ, (fun u : Fin n => a u.val) ∈ W → P 0 a)
    (hstep : ∀ i < L, ∀ a : ℕ → ℤ, P i a →
      P i (fun u => a u + C.weights i * w i u) → P (i+1) a)
    {i : ℕ} (hi : i ≤ L) {a : ℕ → ℤ}
    (ha : (fun u : Fin n => a u.val) ∈ C.front i) : P i a := by
  induction i generalizing a with
  | zero =>
    rw [C.initial] at ha
    exact h0 a ha
  | succ i ih =>
    obtain ⟨_,_,_,_,_,he,_⟩ := C.move i hi
    rw [he, mem_common] at ha
    apply hstep i hi a (ih (by omega) ha.1)
    apply ih (by omega)
    have heq :
        (fun u : Fin n => a u.val + C.weights i * w i u.val) =
          (fun u : Fin n => a u.val) + C.k (i+1) • (fun u : Fin n => w i u.val) := by
      funext u
      rw [Pi.add_apply, Pi.smul_apply, Int.nsmul_eq_mul]
      rfl
    rw [heq]
    exact ha.2

theorem Chain.lift_zero (C : Chain W (fun i u => w i u.val) V Q M R L)
    (P : ℕ → (ℕ → ℤ) → Prop)
    (h0 : ∀ a : ℕ → ℤ, (fun u : Fin n => a u.val) ∈ W → P 0 a)
    (hstep : ∀ i < L, ∀ a : ℕ → ℤ, P i a →
      P i (fun u => a u + C.weights i * w i u) → P (i+1) a)
    {x : Fin n → ℤ} (hx : x ∈ C.front L) : P L (extendZero x) := by
  apply C.lift (w := w) P h0 hstep le_rfl
  simpa using hx

end Restriction

/-- A density bound in terms of the exact initial count. -/
theorem Chain.retention (C : Chain A v V Q M R L) {i : ℕ} (hi : i ≤ L) :
    A.card^(2^i) ≤ (4*V)^(2^i-1) * (C.front i).card := by
  induction i with
  | zero => simp [C.initial]
  | succ i ih =>
    obtain ⟨_,_,_,_,_,_,hp⟩ := C.move i hi
    have hexp : 2^(i+1)-1 = (2^i-1)*2+1 := by
      have : 0 < (2:ℕ)^i := Nat.pow_pos (by decide)
      rw [pow_succ]
      omega
    calc
      _ = (A.card^(2^i))^2 := by rw [pow_succ 2, pow_mul]
      _ ≤ ((4*V)^(2^i-1) * (C.front i).card)^2 :=
        Nat.pow_le_pow_left (ih (by omega)) 2
      _ = (4*V)^((2^i-1)*2) * (C.front i).card^2 := by
        rw [Nat.mul_pow, Nat.pow_mul]
      _ ≤ (4*V)^((2^i-1)*2) * (4*V*(C.front (i+1)).card) := Nat.mul_le_mul_left _ hp.le
      _ = _ := by rw [hexp, pow_succ, ← Nat.mul_assoc _ (4*V)]

/-- Largest intersection with one of finitely many covering sets.
There need be no disjointness and no uniform-size assumption. -/
theorem cover_cell {ι α : Type*} [DecidableEq α] (I : Finset ι)
    (B : ι → Finset α) (A : Finset α)
    (ha : A.Nonempty) (hsub : A ⊆ I.biUnion B) :
    ∃ i ∈ I, (B i ∩ A).Nonempty ∧ A.card ≤ I.card * (B i ∩ A).card := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨j,hj,_⟩ := mem_biUnion.mp (hsub hx)
  obtain ⟨i,hi,hmax⟩ := I.exists_max_image (fun i => (B i ∩ A).card) ⟨j,hj⟩
  have hcount : A.card ≤ I.card * (B i ∩ A).card := by
    calc
      _ = (I.biUnion (fun i => B i ∩ A)).card := by
        rw [← biUnion_inter, inter_eq_right.mpr hsub]
      _ ≤ ∑ j ∈ I, (B j ∩ A).card := card_biUnion_le
      _ ≤ ∑ _j ∈ I, (B i ∩ A).card := sum_le_sum hmax
      _ = _ := sum_const_nat (fun _ _ => rfl)
  exact ⟨i,hi,card_pos.mp (Nat.pos_of_mul_pos_left ((card_pos.mpr ⟨x,hx⟩).trans_le hcount)),hcount⟩

section Cells

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- Indices of q-sided cells that cover a box. The final cell in a
coordinate can extend beyond the box. Only original anchors survive. -/
def cellIndices (n : ι → ℕ) (q : ℕ) : Finset (ι → ℕ) :=
  Fintype.piFinset (fun u => range (n u / q + 1))

def cellBase (c : ι → ℤ) (M q : ℕ) (z : ι → ℕ) (u : ι) : ℤ :=
  c u + (M : ℤ) * ((q * z u : ℕ) : ℤ)

theorem cell_cover (c : ι → ℤ) (n : ι → ℕ) (M : ℕ) {q : ℕ} (hq : 0 < q) :
    box M c n ⊆ (cellIndices n q).biUnion
      (fun z => box M (cellBase c M q z) (fun _ => q)) := by
  intro x hx
  have pick (u : ι) : ∃ j : ℕ, j < n u ∧ c u + (M : ℤ)*j = x u := by
    obtain ⟨j,hj,he⟩ := mem_image.mp (Fintype.mem_piFinset.mp hx u)
    exact ⟨j,mem_range.mp hj,he⟩
  let f := fun u => Classical.choose (pick u)
  have hf (u : ι) : f u < n u ∧ c u + (M : ℤ)*f u = x u :=
    Classical.choose_spec (pick u)
  apply mem_biUnion.mpr
  refine ⟨fun u => f u / q,Fintype.mem_piFinset.mpr (fun u =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hf u).1.le))),?_⟩
  apply Fintype.mem_piFinset.mpr
  intro u
  apply mem_image.mpr
  refine ⟨f u % q, mem_range.mpr (Nat.mod_lt _ hq),?_⟩
  dsimp only [cellBase]
  rw [Int.add_assoc, ← Int.mul_add, ← Int.natCast_add, Nat.div_add_mod]
  exact (hf u).2

theorem cell_count (n : ι → ℕ) (q : ℕ) (hn : ∀ u, q ≤ n u) :
    (cellIndices n q).card * q^(Fintype.card ι) ≤
      2^(Fintype.card ι) * ∏ u, n u := by
  unfold cellIndices
  rw [Fintype.card_piFinset]
  simp only [card_range]
  calc
    _ = ∏ u, ((n u / q + 1)*q) := by rw [prod_mul_distrib,prod_const]; rfl
    _ ≤ ∏ u, 2*n u := by
      apply prod_le_prod
      intro u _
      rw [Nat.add_mul, Nat.one_mul]
      have := Nat.div_mul_le_self (n u) q
      have := hn u
      omega
    _ = _ := by rw [prod_mul_distrib, prod_const]; rfl

/-- A q-sided cell has diameter strictly below Mq in each coordinate. -/
theorem box_distance {c x y : ι → ℤ} {q : ℕ} (hM : 0 < M)
    (hx : x ∈ box M c (fun _ => q)) (hy : y ∈ box M c (fun _ => q))
    (u : ι) : (x u - y u).natAbs < M*q := by
  obtain ⟨i,hi,he⟩ := mem_image.mp (Fintype.mem_piFinset.mp hx u)
  obtain ⟨j,hj,hf⟩ := mem_image.mp (Fintype.mem_piFinset.mp hy u)
  have hi' : i < q := mem_range.mp hi
  have hj' : j < q := mem_range.mp hj
  change c u + (M : ℤ)*i = x u at he
  change c u + (M : ℤ)*j = y u at hf
  have heq : x u - y u = (M : ℤ)*((i : ℤ) - j) := by rw [Int.mul_sub]; omega
  rw [heq, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_lt_mul_of_pos_left (by omega) hM

/-- A concrete common fine box, with an explicit count that includes
the loss from padding the last intervals to q lattice points. -/
theorem Chain.small_box {W : Finset (ι → ℤ)} {w : ℕ → ι → ℤ}
    (C : Chain W w V Q M R L) (c : ι → ℤ) (n : ι → ℕ) (q : ℕ)
    (hV : 0 < V) (hv : (∏ u, n u) ≤ V)
    (hsub : W ⊆ box M c n) (hq : 0 < q) (hn : ∀ u, q ≤ n u) :
    ∃ base : ι → ℤ, ∃ S : Finset (ι → ℤ), S.Nonempty ∧
      S ⊆ box M base (fun _ => q) ∧ S ⊆ C.front L ∧
      4 * q^(Fintype.card ι) ≤ 2^(Fintype.card ι) * (4*R)^(2^L) * S.card := by
  let I := cellIndices n q
  let B := fun z => box M (cellBase c M q z) (fun _ => q)
  obtain ⟨z,_,hit,hfrac⟩ := cover_cell I B (C.front L) (C.nonempty hV le_rfl)
    (((C.subset le_rfl).trans hsub).trans (cell_cover c n M hq))
  let S := B z ∩ C.front L
  refine ⟨cellBase c M q z, S, hit, fun _ hx => (mem_inter.mp hx).1,
    fun _ hx => (mem_inter.mp hx).2,?_⟩
  let d := Fintype.card ι
  let T := (4*R)^(2^L)
  have hboxes : I.card*q^d ≤ 2^d*V :=
    (cell_count n q hn).trans (Nat.mul_le_mul_left _ hv)
  apply Nat.le_of_mul_le_mul_right _ hV
  calc
    4*q^d*V = 4*V*q^d := by ac_rfl
    _ ≤ T*(C.front L).card*q^d := Nat.mul_le_mul_right _ C.last.1
    _ ≤ T*(I.card*S.card)*q^d :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hfrac)
    _ = T*S.card*(I.card*q^d) := by ac_rfl
    _ ≤ T*S.card*(2^d*V) := Nat.mul_le_mul_left _ hboxes
    _ = 2^d*T*S.card*V := by ac_rfl

end Cells

section Thin

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- If each line parallel to u has at most one bad point, replacing
that coordinate by an arbitrary lattice value gives an injection. -/
theorem thin_box (c : ι → ℤ) (q : ℕ) (u : ι) (B : Finset (ι → ℤ))
    (hM : 0 < M) (hsub : B ⊆ box M c (fun _ => q))
    (hthin : ∀ x ∈ B, ∀ y ∈ B, (∀ j, j ≠ u → x j = y j) → x = y) :
    q * B.card ≤ q^(Fintype.card ι) := by
  let fill := fun p : ℤ × (ι → ℤ) => Function.update p.2 u p.1
  have h : ((line M (c u) q) ×ˢ B).card ≤ (box M c (fun _ => q)).card := by
    apply card_le_card_of_injOn fill
    · intro p hp
      obtain ⟨hp₁,hp₂⟩ := mem_product.mp hp
      apply Fintype.mem_piFinset.mpr
      intro j
      by_cases he : j = u
      · subst j
        simpa only [fill, Function.update_self] using hp₁
      · rw [show fill p j = p.2 j from Function.update_of_ne he _ _]
        exact Fintype.mem_piFinset.mp (hsub hp₂) j
    · intro p hp r hr he
      refine Prod.ext ?_ (hthin _ (mem_product.mp hp).2 _ (mem_product.mp hr).2 ?_)
      · simpa only [fill, Function.update_self] using congrFun he u
      · intro j hj
        simpa only [fill, Function.update_of_ne hj] using congrFun he j
  rw [card_product, card_line hM, card_box hM, prod_const] at h
  exact h

/-- A union of bad sets can use a different thin coordinate for each set. -/
theorem thin_union {κ : Type*} (c : ι → ℤ) (q : ℕ) (I : Finset κ)
    (B : κ → Finset (ι → ℤ)) (hM : 0 < M)
    (hsub : ∀ t ∈ I, B t ⊆ box M c (fun _ => q))
    (hthin : ∀ t ∈ I, ∃ u, ∀ x ∈ B t, ∀ y ∈ B t,
      (∀ j, j ≠ u → x j = y j) → x = y) :
    q * (I.biUnion B).card ≤ I.card * q^(Fintype.card ι) := by
  calc
    _ ≤ q * ∑ t ∈ I, (B t).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ t ∈ I, q * (B t).card := mul_sum ..
    _ ≤ ∑ _t ∈ I, q^(Fintype.card ι) := by
      refine sum_le_sum fun t ht => ?_
      obtain ⟨u,hu⟩ := hthin t ht
      exact thin_box c q u (B t) hM (hsub t ht) hu
    _ = _ := sum_const_nat (fun _ _ => rfl)

end Thin

section Deletion

variable {α β : Type*} [DecidableEq α] {q W H E T : ℕ}

theorem deletion (S B : Finset α) (hb : q * B.card ≤ E) :
    q * S.card ≤ q * (S \ B).card + E := by
  calc
    _ = q * ((S \ B).card + (S ∩ B).card) := by rw [card_sdiff_add_card_inter]
    _ ≤ _ := by
      rw [Nat.mul_add]
      exact Nat.add_le_add_left ((Nat.mul_le_mul_left _ (card_le_card
        (show S ∩ B ⊆ B from fun _ hx => (mem_inter.mp hx).2))).trans hb) _

/-- If H thin exclusions use at most half the guaranteed density,
the remaining point count is still at least 2W/T. -/
theorem keep_half (S B : Finset α) (hq : 0 < q)
    (hs : 4*W ≤ T*S.card) (hb : q*B.card ≤ H*W) (he : T*H ≤ 2*q) :
    2*W ≤ T*(S \ B).card := by
  have ha : 4*(q*W) ≤ q*(T*(S \ B).card) + 2*(q*W) := by
    calc
      _ = q*(4*W) := by ac_rfl
      _ ≤ q*(T*S.card) := Nat.mul_le_mul_left _ hs
      _ = T*(q*S.card) := by ac_rfl
      _ ≤ T*(q*(S \ B).card + H*W) := Nat.mul_le_mul_left _ (deletion S B hb)
      _ = q*(T*(S \ B).card) + T*H*W := by
        rw [Nat.mul_add, Nat.mul_left_comm T q, Nat.mul_assoc T H W]
      _ ≤ q*(T*(S \ B).card) + (2*q)*W :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ he) _
      _ = _ := by rw [Nat.mul_assoc 2 q W]
  apply Nat.le_of_mul_le_mul_left _ hq
  rw [Nat.mul_left_comm q 2]
  omega

omit [DecidableEq α] in
/-- A common translation parameter may change the set of surviving
anchors and all exclusions. Only a uniform bound per parameter is used. -/
theorem choose_joint (J : Finset β) (S B : β → Finset α)
    (hb : ∀ j ∈ J, q*(B j).card ≤ E)
    (hs : J.card * E < q * ∑ j ∈ J, (S j).card) :
    ∃ j ∈ J, ∃ x ∈ S j, x ∉ B j := by
  apply Classical.byContradiction
  intro hn
  have hsub (j : β) (hj : j ∈ J) : S j ⊆ B j := by
    intro x hx
    exact Classical.byContradiction fun h => hn ⟨j,hj,x,hx,h⟩
  have hle : q * (∑ j ∈ J, (S j).card) ≤ J.card * E := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _j ∈ J, E := sum_le_sum fun j hj =>
        (Nat.mul_le_mul_left _ (card_le_card (hsub j hj))).trans (hb j hj)
      _ = _ := sum_const_nat (fun _ _ => rfl)
  exact (Nat.not_le_of_gt hs) hle

end Deletion







end GN06.Intersections
