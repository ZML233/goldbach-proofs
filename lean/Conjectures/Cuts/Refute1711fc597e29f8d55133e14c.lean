import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Sort
import Mathlib.Order.PiLex
import Mathlib.Tactic.Positivity

/-!
A first-difference construction with geometrically decreasing multiplicities.
For a word of length h we use m pairs of coordinates and one extra coordinate.
Each pair compares one letter first, then breaks ties in opposite directions
using a polynomial evaluation. The multiplicities give a margin of h + 1,
and the root bound costs at most h. This leaves m + 1 strict wins.

With d = 2m + 1, occupation at n = p ^ (2d) gives exponent at least h / (2d).
The product of this exponent and the threshold m + 1 thus exceeds h / 4
for positive h, regardless of how quickly m grows.
-/

noncomputable section

namespace MajorityWords

open Finset

abbrev Profile (d n : ℕ) := Fin d → Equiv.Perm (Fin n)

variable {k d n : ℕ}

def beats (k : ℕ) (p : Profile d n) (u v : Fin n) : Prop :=
  k ≤ (univ.filter fun i => p i u < p i v).card

def sizes (k : ℕ) (p : Profile d n) : Set ℕ :=
  {m | ∃ S : Finset (Fin n), S.card = m ∧
    ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, beats k p x y → beats k p y z → beats k p x z}

def largest (k : ℕ) (p : Profile d n) : ℕ := sSup (sizes k p)

def mean (k d n : ℕ) : ℝ :=
  (∑ p : Profile d n, (largest k p : ℝ)) / Fintype.card (Profile d n)

theorem sizes_le {p : Profile d n} {m : ℕ} (hm : m ∈ sizes k p) : m ≤ n := by
  obtain ⟨S, rfl, _⟩ := hm
  simpa using S.card_le_univ

theorem largest_le (k : ℕ) (p : Profile d n) : largest k p ≤ n := by
  apply csSup_le _ (fun _ => sizes_le)
  exact ⟨0, ∅, rfl, by simp⟩

theorem mean_le (k d n : ℕ) : mean k d n ≤ n := by
  have hp : 0 < (Fintype.card (Profile d n) : ℝ) := by positivity
  apply (div_le_iff₀ hp).mpr
  calc
    _ ≤ ∑ _p : Profile d n, (n : ℝ) := by
      apply sum_le_sum
      intro p _
      exact_mod_cast largest_le k p
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

theorem asymmetric (hd : d < 2 * k) {p : Profile d n} {x y : Fin n}
    (h : beats k p x y) : ¬ beats k p y x := by
  intro h'
  let S := univ.filter fun i => p i x < p i y
  let T := univ.filter fun i => p i y < p i x
  have dis : Disjoint S T := by
    rw [disjoint_left]
    exact fun _ hi hi' => (mem_filter.mp hi).2.not_gt (mem_filter.mp hi').2
  have hu : S.card + T.card ≤ d := by
    rw [← card_union_of_disjoint dis]
    simpa using (S ∪ T).card_le_univ
  change k ≤ S.card at h
  change k ≤ T.card at h'
  omega

section Occupation

variable {W B : Type} [Fintype W] [LinearOrder W] [LinearOrder B]

def Increasing (k : ℕ) (L : W → Fin d → B) : Prop :=
  ∀ x y, x < y → k ≤ (univ.filter fun i => L x i < L y i).card

/-- Sort by a key, using the original label to break ties. -/
theorem sort_key (f : Fin n → B) :
    ∃ p : Equiv.Perm (Fin n), ∀ u v, f u < f v → p u < p v := by
  let g := fun u => toLex (f u, u)
  have hg : Function.Injective g := fun _ _ e => congrArg (fun t => (ofLex t).2) e
  let S := univ.image g
  have hs : S.card = n := by simp [S, card_image_of_injective _ hg]
  let rank := (S.orderIsoOfFin hs).symm
  let key : Fin n → S := fun u => ⟨g u, mem_image_of_mem _ (mem_univ _)⟩
  have hi : Function.Injective (fun u => rank (key u)) :=
    fun _ _ e => hg (congrArg Subtype.val (rank.injective e))
  refine ⟨Equiv.ofBijective _ hi.bijective_of_finite, fun u v huv => ?_⟩
  apply rank.strictMono
  exact Prod.Lex.left _ _ huv

/-- One representative for each occupied word, ordered by the words. -/
theorem occupied_le (hd : d < 2 * k) {L : W → Fin d → B} (hL : Increasing k L)
    (A : Fin n → Fin d → B) (p : Profile d n)
    (hp : ∀ i u v, A u i < A v i → p i u < p i v) :
    (univ.filter fun w => ∃ u, A u = L w).card ≤ largest k p := by
  let S := univ.filter fun w => ∃ u, A u = L w
  have occ (w : S) : ∃ u, A u = L w.val := (mem_filter.mp w.property).2
  choose rep hrep using occ
  have forward (x y : S) (h : x < y) : beats k p (rep x) (rep y) := by
    refine (hL x.val y.val h).trans (card_le_card ?_)
    intro i hi
    refine mem_filter.mpr ⟨mem_univ i, hp i _ _ ?_⟩
    rw [hrep, hrep]
    exact (mem_filter.mp hi).2
  have back (x y : S) (h : beats k p (rep x) (rep y)) : x < y := by
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact hxy
    · exact (asymmetric hd h h).elim
    · exact (asymmetric hd h (forward _ _ hyx)).elim
  have inj : Function.Injective rep := by
    intro x y e
    rcases lt_trichotomy x y with h | h | h
    · have h' := forward _ _ h
      rw [e] at h'
      exact (asymmetric hd h' h').elim
    · exact h
    · have h' := forward _ _ h
      rw [e] at h'
      exact (asymmetric hd h' h').elim
  apply le_csSup (s := sizes k p) ⟨n, fun _ => sizes_le⟩
  refine ⟨univ.image rep, by rw [card_image_of_injective _ inj, card_univ,
    Fintype.card_coe], ?_⟩
  rintro _ hx _ hy _ hz
  obtain ⟨x, _, rfl⟩ := mem_image.mp hx
  obtain ⟨y, _, rfl⟩ := mem_image.mp hy
  obtain ⟨z, _, rfl⟩ := mem_image.mp hz
  exact fun h₁ h₂ => forward _ _ ((back _ _ h₁).trans (back _ _ h₂))

/-- Of the n ^ n assignments of n balls to n boxes, exactly (n - 1) ^ n
miss a fixed box. By Bernoulli these account for at most half the assignments. -/
theorem half_boxes (hn : 1 ≤ n) : 2 * ((n : ℝ) - 1) ^ n ≤ (n : ℝ) ^ n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have pos : (0 : ℝ) < n := by linarith
  have h : (2 : ℝ) ≤ (1 + 1 / (n : ℝ)) ^ n := by
    apply le_trans _ (one_add_mul_le_pow (a := 1 / (n : ℝ)) (by
      linarith [one_div_pos.mpr pos]) n)
    rw [mul_one_div, div_self pos.ne']
    norm_num
  calc
    _ ≤ (1 + 1 / (n : ℝ)) ^ n * ((n : ℝ) - 1) ^ n :=
      mul_le_mul_of_nonneg_right h (pow_nonneg (by linarith) _)
    _ ≤ _ := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (mul_nonneg (by positivity) (by linarith))
      field_simp
      linarith

theorem hits {D : Type} [Fintype D] [DecidableEq D] (a : D)
    (hc : Fintype.card D = n) :
    (Fintype.card (Fin n → D) : ℝ) / 2 ≤
      ∑ A : Fin n → D, if ∃ u, A u = a then (1 : ℝ) else 0 := by
  let P := fun A : Fin n → D => ∃ u, A u = a
  let e : {A // ¬ P A} ≃ (Fin n → {x : D // x ≠ a}) :=
    { toFun := fun A u => ⟨A.val u, fun h => A.property ⟨u, h⟩⟩
      invFun := fun f => ⟨fun u => (f u).val, fun ⟨u, h⟩ => (f u).property h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hn : 1 ≤ n := hc ▸ Fintype.card_pos_iff.mpr ⟨a⟩
  have hm : (univ.filter fun A => ¬ P A).card = (n - 1) ^ n := by
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
    congr 1
    simp [Fintype.card_subtype, hc, filter_ne', card_erase_of_mem]
  have ht := card_filter_add_card_filter_not (s := univ) P
  rw [hm, card_univ] at ht
  have he : ((univ.filter P).card : ℝ) + ((n : ℝ) - 1) ^ n =
      (Fintype.card (Fin n → D) : ℝ) := by
    exact_mod_cast ht
  rw [sum_boole]
  change _ ≤ ((univ.filter P).card : ℝ)
  rw [Fintype.card_fun, Fintype.card_fin, hc, Nat.cast_pow] at he ⊢
  linarith [half_boxes hn]

/-- Permute the labels independently in each column of an address table. -/
def shuffle (g : Profile d n) : Equiv.Perm (Fin n → Fin d → B) where
  toFun A u i := A (g i u) i
  invFun A u i := A ((g i).symm u) i
  left_inv A := by funext u i; simp
  right_inv A := by funext u i; simp

variable [Fintype B]

/-- Average over tables and independent column permutations.
For each fixed permutation profile, shuffling is a bijection on tables.
For each fixed table, composing with its sorting permutations is a bijection
on profiles. The two orders of summation therefore give the desired bound. -/
theorem occupation (hd : d < 2 * k) {L : W → Fin d → B} (hL : Increasing k L)
    (hc : Fintype.card (Fin d → B) = n) (hn : 0 < n) :
    (Fintype.card W : ℝ) / 2 ≤ mean k d n := by
  let T := Fin n → Fin d → B
  let occ := fun A : T => ((univ.filter fun w => ∃ u, A u = L w).card : ℝ)
  have lower : (Fintype.card W : ℝ) / 2 * Fintype.card T ≤ ∑ A : T, occ A := by
    calc
      _ = ∑ _w : W, (Fintype.card T : ℝ) / 2 := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        ring
      _ ≤ ∑ w : W, ∑ A : T, if ∃ u, A u = L w then (1 : ℝ) else 0 :=
        sum_le_sum fun w _ => hits (L w) hc
      _ = _ := by rw [sum_comm]; simp only [sum_boole, occ]
  have upper (A : T) :
      ∑ g : Profile d n, occ (shuffle g A) ≤ ∑ p : Profile d n, (largest k p : ℝ) := by
    choose q hq using fun i : Fin d => sort_key (fun u => A u i)
    let e : Equiv.Perm (Profile d n) :=
      { toFun := fun g i => (g i).trans (q i)
        invFun := fun g i => (g i).trans (q i).symm
        left_inv := by intro g; funext i; ext u; simp
        right_inv := by intro g; funext i; ext u; simp }
    rw [← Equiv.sum_comp e (fun p => (largest k p : ℝ))]
    exact sum_le_sum fun g _ => Nat.cast_le.mpr
      (occupied_le hd hL (shuffle g A) (e g) fun i u v => hq i (g i u) (g i v))
  have hp : 0 < (Fintype.card (Profile d n) : ℝ) := by positivity
  have ht : 0 < (Fintype.card T : ℝ) := by
    unfold T
    rw [Fintype.card_fun, hc]
    positivity
  apply (le_div_iff₀ hp).mpr
  apply le_of_mul_le_mul_right _ ht
  calc
    _ = ∑ _g : Profile d n, (Fintype.card W : ℝ) / 2 * Fintype.card T := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      ring
    _ ≤ ∑ g : Profile d n, ∑ A : T, occ (shuffle g A) := by
      apply sum_le_sum
      intro g _
      rw [Equiv.sum_comp (shuffle g) occ]
      exact lower
    _ = ∑ A : T, ∑ g : Profile d n, occ (shuffle g A) := sum_comm
    _ ≤ ∑ _A : T, ∑ p : Profile d n, (largest k p : ℝ) := sum_le_sum fun A _ => upper A
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

end Occupation

section Construction

variable {h m p : ℕ}

/-- With first difference at j, the basic count for a pair assigned to i
is one before j, two at j, and zero after j. -/
def score (i j : Fin h) : ℕ := if i < j then 1 else if i = j then 2 else 0

/-- Give the first position as many pairs as all later positions combined,
plus the desired margin. Repeat on the shorter word. -/
theorem schedule (h a : ℕ) :
    ∃ (m : ℕ) (f : Fin m → Fin h), ∀ j, m + a ≤ ∑ r, score (f r) j := by
  induction h with
  | zero => exact ⟨0, Fin.elim0, fun j => Fin.elim0 j⟩
  | succ h ih =>
    obtain ⟨m, f, hf⟩ := ih
    let e : Fin (m + a) ⊕ Fin m ≃ Fin (m + a + m) := finSumFinEquiv
    let g : Fin (m + a) ⊕ Fin m → Fin (h + 1) :=
      Sum.elim (fun _ => 0) (fun i => (f i).succ)
    refine ⟨m + a + m, g ∘ e.symm, fun j => ?_⟩
    rw [← e.sum_comp (fun r => score ((g ∘ e.symm) r) j), Fintype.sum_sum_type]
    simp only [Function.comp_apply, Equiv.symm_apply_apply, g, Sum.elim_inl, Sum.elim_inr]
    induction j using Fin.cases with
    | zero =>
      simp [score]
      omega
    | succ j =>
      have eq (i : Fin h) : score i.succ j.succ = score i j := by simp [score]
      simp only [eq, show score 0 j.succ = 1 from ite_eq_left (Fin.succ_pos j),
        sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      have := hf j
      omega

abbrev Word (h p : ℕ) := Lex (Fin h → Fin p)

variable [Fact p.Prime]

open Polynomial in
def poly (x : Word h p) : Polynomial (ZMod p) :=
  ∑ i : Fin h, C (ZMod.finEquiv p (x i)) * X ^ i.val

open Polynomial in
theorem poly_injective : Function.Injective (poly (h := h) (p := p)) := by
  have coeff_eq (x : Word h p) (i : Fin h) :
      (poly x).coeff i.val = ZMod.finEquiv p (x i) := by
    simp [poly, Fin.val_inj]
  intro x y e
  apply ofLex.injective
  funext i
  apply (ZMod.finEquiv p).injective
  exact (coeff_eq x i).symm.trans ((congrArg (fun q : Polynomial (ZMod p) => q.coeff i.val)
    e).trans (coeff_eq y i))

open Polynomial in
theorem poly_degree (x : Word h p) : (poly x).natDegree ≤ h := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le i.val).trans i.isLt.le)

def digit (x : Word h p) (z : ZMod p) : Fin p :=
  (ZMod.finEquiv p).symm ((poly x).eval z)

open Polynomial in
/-- Distinct evaluation points make all collisions roots of one polynomial. -/
theorem collision_bound (t : Fin m ↪ ZMod p) {x y : Word h p} (hne : x ≠ y) :
    (univ.filter fun r => digit x (t r) = digit y (t r)).card ≤ h := by
  let S := univ.filter fun r => digit x (t r) = digit y (t r)
  have hn : poly x - poly y ≠ 0 := sub_ne_zero.mpr (poly_injective.ne hne)
  change S.card ≤ h
  rw [← card_map (f := t)]
  apply le_trans (b := (poly x - poly y).natDegree)
  · apply card_le_degree_of_subset_roots
    intro z hz
    change z ∈ S.map t at hz
    obtain ⟨r, hr, rfl⟩ := mem_map.mp hz
    rw [mem_roots hn, IsRoot, eval_sub, sub_eq_zero]
    exact (ZMod.finEquiv p).symm.injective (mem_filter.mp hr).2
  · exact (natDegree_sub_le _ _).trans (max_le (poly_degree x) (poly_degree y))

abbrev Letter (p : ℕ) := Fin p ×ₗ Fin p

/-- Keep the chosen letter first, and reverse the evaluation order
in the second coordinate of the pair. -/
def pair (i : Fin h) (z : ZMod p) (x : Word h p) (b : Bool) : Letter p :=
  toLex (x i, if b then (digit x z).rev else digit x z)

theorem pair_score (i j : Fin h) (z : ZMod p) {x y : Word h p}
    (he : ∀ l, l < j → x l = y l) (hj : x j < y j) :
    score i j ≤ (∑ b : Bool, if pair i z x b < pair i z y b then 1 else 0) +
      (if digit x z = digit y z then 1 else 0) := by
  rw [Fintype.sum_bool]
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [score, ite_eq_left hij]
    rcases lt_trichotomy (digit x z) (digit y z) with hlt | heq | hgt
    · have hwin : pair i z x false < pair i z y false := by
        simp only [pair, he i hij, Bool.false_eq_true, ↓reduceIte]
        exact Prod.Lex.right _ hlt
      rw [ite_eq_left hwin]
      omega
    · rw [ite_eq_left heq]
      omega
    · have hwin : pair i z x true < pair i z y true := by
        simp only [pair, he i hij, ↓reduceIte]
        exact Prod.Lex.right _ (Fin.rev_lt_rev.mpr hgt)
      rw [ite_eq_left hwin]
      omega
  · have hwin (b) : pair i z x b < pair i z y b := Prod.Lex.left _ _ hj
    simp only [score, lt_self_iff_false, ↓reduceIte, ite_eq_left (hwin _)]
    omega
  · simp [score, hij.not_gt, hij.ne']

/-- One constant coordinate makes the number of orders odd. -/
theorem build_list (f : Fin m → Fin h)
    (hf : ∀ j, m + (h + 1) ≤ ∑ r, score (f r) j) (hp : m ≤ p) :
    ∃ L : Word h p → Fin (2 * (m + 1) - 1) → Letter p, Increasing (m + 1) L := by
  let t : Fin m ↪ ZMod p := (Fin.castLEEmb hp).trans (ZMod.finEquiv p).toEquiv.toEmbedding
  let I := (Fin m × Bool) ⊕ Unit
  let e : Fin (2 * (m + 1) - 1) ≃ I := Fintype.equivOfCardEq (by simp [I]; omega)
  let g (x : Word h p) : I → Letter p :=
    Sum.elim (fun r => pair (f r.1) (t r.1) x r.2) (fun _ => toLex (0, 0))
  refine ⟨fun x => g x ∘ e, ?_⟩
  intro x y hxy
  have hc := collision_bound t hxy.ne
  obtain ⟨j, he, hj⟩ := hxy
  have hs := (hf j).trans (sum_le_sum fun r _ => pair_score (f r) j (t r) he hj)
  rw [sum_add_distrib, sum_boole, Nat.cast_id] at hs
  have hsum : m + 1 ≤ ∑ r : Fin m, ∑ b : Bool,
      if pair (f r) (t r) x b < pair (f r) (t r) y b then 1 else 0 := by omega
  let win (i : I) : ℕ := if g x i < g y i then 1 else 0
  have hwin : m + 1 ≤ ∑ i, win i := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    exact hsum.trans (Nat.le_add_right _ _)
  rw [← e.sum_comp win] at hwin
  simpa only [win, sum_boole, Nat.cast_id, Function.comp_apply] using hwin

theorem lower_bound (f : Fin m → Fin h)
    (hf : ∀ j, m + (h + 1) ≤ ∑ r, score (f r) j) (hp : m ≤ p) :
    (p : ℝ) ^ h / 2 ≤ mean (m + 1) (2 * (m + 1) - 1)
      (p ^ (2 * (2 * (m + 1) - 1))) := by
  obtain ⟨L, hL⟩ := build_list f hf hp
  have pos : 0 < p := (Fact.out : p.Prime).pos
  have hc : Fintype.card (Fin (2 * (m + 1) - 1) → Letter p) =
      p ^ (2 * (2 * (m + 1) - 1)) := by
    simp [Letter, pow_mul, sq]
  simpa only [Word, Fintype.card_lex, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    using occupation (by omega) hL hc (by positivity)

end Construction

/-- A bound valid beyond a fixed cutoff must hold on arbitrarily large
prime powers. Absorb the constant loss by making the prime large. -/
theorem compare_exponents {r : ℝ} {D h m N : ℕ} (hD : 0 < D)
    (hpow : ∀ p : ℕ, p.Prime → m ≤ p → N ≤ p ^ D →
      (p : ℝ) ^ h / 2 ≤ ((p ^ D : ℕ) : ℝ) ^ r) :
    (h : ℝ) / D ≤ r := by
  have hd : 0 < (D : ℝ) := by positivity
  rw [div_le_iff₀ hd]
  by_contra! hlt
  have gap : 0 < (h : ℝ) - D * r := by linarith
  obtain ⟨M, hM⟩ := exists_nat_gt ((2 : ℝ) ^ ((h : ℝ) - D * r)⁻¹)
  obtain ⟨p, hp, prime⟩ := Nat.exists_infinite_primes (max M (max m N))
  have hp' : 0 < (p : ℝ) := by exact_mod_cast prime.pos
  have big : (2 : ℝ) ^ ((h : ℝ) - D * r)⁻¹ < p :=
    hM.trans_le (Nat.cast_le.mpr ((le_max_left _ _).trans hp))
  have hh := Real.rpow_lt_rpow (by positivity) big gap
  rw [Real.rpow_inv_rpow (by norm_num) gap.ne', Real.rpow_sub hp', Real.rpow_natCast,
    Real.rpow_natCast_mul hp'.le, lt_div_iff₀ (by positivity)] at hh
  have hn : N ≤ p ^ D := le_trans (by omega) (Nat.le_self_pow hD.ne' p)
  have bound := hpow p prime (by omega) hn
  rw [Nat.cast_pow, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)] at bound
  linarith

def exponents (k d : ℕ) : Set ℝ :=
  {r | ∃ N : ℕ, ∀ n : ℕ, N ≤ n → mean k d n ≤ (n : ℝ) ^ r}

theorem exponent_bound {h m : ℕ} (f : Fin m → Fin h)
    (hf : ∀ j, m + (h + 1) ≤ ∑ r, score (f r) j) :
    (h : ℝ) / ((2 * (2 * (m + 1) - 1) : ℕ) : ℝ) ≤
      sInf (exponents (m + 1) (2 * (m + 1) - 1)) := by
  apply le_csInf
  · refine ⟨1, 0, fun n _ => ?_⟩
    rw [Real.rpow_one]
    exact mean_le _ _ _
  · rintro r ⟨N, hN⟩
    apply compare_exponents (m := m) (N := N) (by omega)
    intro p prime hp hn
    let _ : Fact p.Prime := ⟨prime⟩
    exact (lower_bound f hf hp).trans (hN _ hn)

end MajorityWords

open MajorityWords

theorem Conjectures.Cuts.Refute1711fc597e29f8d55133e14c : ¬ (by
  classical
  exact
    ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k →
    let E := fun n : ℕ => let P := Fin (2*k-1) → Equiv.Perm (Fin n)
    let X := fun p : P => let R := fun u v : Fin n => k ≤ (Finset.univ.filter (fun i => p i u < p i v)).card
    sSup {m : ℕ | ∃ S : Finset (Fin n), S.card=m ∧ ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, R x y → R y z → R x z}
    (∑ p : P, (X p : ℝ)) / Fintype.card P
    sInf {r : ℝ | ∃ N : ℕ, ∀ n : ℕ, N ≤ n → E n ≤ (n : ℝ)^r} ≤ C/k) := by
  rintro ⟨C, hC⟩
  obtain ⟨h, hh⟩ := exists_nat_gt (4 * max C 0)
  obtain ⟨m, f, hf⟩ := schedule h (h + 1)
  have upper : sInf (exponents (m + 1) (2 * (m + 1) - 1)) ≤ C / (↑(m + 1 : ℕ) : ℝ) :=
    hC (m + 1) (by omega)
  have hk : 0 < (↑(m + 1 : ℕ) : ℝ) := by positivity
  have hd : 0 < ((2 * (2 * (m + 1) - 1) : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 2 * (2 * (m + 1) - 1) by omega)
  have small := (div_le_div_iff₀ hd hk).mp ((exponent_bound f hf).trans upper)
  have hd' : ((2 * (2 * (m + 1) - 1) : ℕ) : ℝ) ≤ 4 * (↑(m + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * (2 * (m + 1) - 1) ≤ 4 * (m + 1) by omega)
  apply (mul_lt_mul_of_pos_right hh hk).not_ge
  calc
    _ ≤ _ := small
    _ ≤ max C 0 * (4 * (↑(m + 1 : ℕ) : ℝ)) :=
      mul_le_mul (le_max_left _ _) hd' hd.le (le_max_right _ _)
    _ = _ := by ring
