import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadPremise.SwarCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckBase.SwHeadCheckWeights

/-!
# Rosser Recursion, Kronecker Weight, and Checker Soundness Bridge

Connects the kernel checkers `evalAbs14`, `evalAbs7`, `checkHalfWeightList`, `packHalfRev`,
`buildFull14FromLists`, `checkNatLeSwSci`, `checkPrincLo`, `checkOne14`, `checkOne14Dual`,
and `checkOne7` to the real-valued `fullConductorSum` and `upperConductorCoeff` bounds
required by `SwHeadSeedValid`. Also proves Rosser cap-stabilization above `rosserMaxCap`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadBridge

open scoped BigOperators Classical
open BuchstabSwitchingK2.FiniteSlabs
open BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-! ## Section 1: Bitmask-to-Finset Bijection & Arithmetic Helpers -/

/-- Subset of primes in ascending block `blk` selected by bitmask `m`. -/
def maskSet : List (ℕ × ℕ) → ℕ → Finset ℕ
  | [], _ => ∅
  | (p, _) :: rest, m =>
    if m % 2 = 1 then insert p (maskSet rest (m / 2)) else maskSet rest (m / 2)

/-- Total cost degree of bitmask `m` over ascending block `blk`. -/
def maskDeg : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (_, c) :: rest, m => (if m % 2 = 1 then c else 0) + maskDeg rest (m / 2)

/-- Product of `p - 1` over a set of primes `U`. -/
def phiOf (U : Finset ℕ) : ℕ := ∏ p ∈ U, (p - 1)

lemma maskSet_zero : ∀ blk : List (ℕ × ℕ), maskSet blk 0 = ∅
  | [] => rfl
  | (_, _) :: rest => by simp [maskSet, maskSet_zero rest]

lemma maskDeg_zero : ∀ blk : List (ℕ × ℕ), maskDeg blk 0 = 0
  | [] => rfl
  | (_, _) :: rest => by simp [maskDeg, maskDeg_zero rest]

lemma maskSet_subset : ∀ (blk : List (ℕ × ℕ)) (m : ℕ),
    maskSet blk m ⊆ (blk.map Prod.fst).toFinset
  | [], _ => Finset.Subset.refl _
  | (p, _) :: rest, m => by
    simp only [maskSet, List.map_cons, List.toFinset_cons]
    split_ifs
    · exact Finset.insert_subset_insert p (maskSet_subset rest (m / 2))
    · exact (maskSet_subset rest (m / 2)).trans (Finset.subset_insert p _)

lemma maskSet_append : ∀ (blk₁ blk₂ : List (ℕ × ℕ)) (m : ℕ),
    maskSet (blk₁ ++ blk₂) m =
      maskSet blk₁ (m % 2 ^ blk₁.length) ∪ maskSet blk₂ (m / 2 ^ blk₁.length)
  | [], blk₂, m => by simp [maskSet]
  | (p, c) :: rest, blk₂, m => by
    simp only [List.cons_append, List.length_cons, maskSet]
    have hmod2 : (m % 2 ^ (rest.length + 1)) % 2 = m % 2 := by
      rw [pow_succ, Nat.mod_mul_left_mod]
    have hdiv2 : (m % 2 ^ (rest.length + 1)) / 2 = (m / 2) % 2 ^ rest.length := by
      rw [pow_succ', Nat.mod_mul_right_div_self]
    have hdivpow : m / 2 ^ (rest.length + 1) = (m / 2) / 2 ^ rest.length := by
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
    rw [hmod2, hdiv2, hdivpow, maskSet_append rest blk₂ (m / 2)]
    split_ifs
    · exact (Finset.insert_union _ _ _).symm
    · rfl

lemma maskDeg_append : ∀ (blk₁ blk₂ : List (ℕ × ℕ)) (m : ℕ),
    maskDeg (blk₁ ++ blk₂) m =
      maskDeg blk₁ (m % 2 ^ blk₁.length) + maskDeg blk₂ (m / 2 ^ blk₁.length)
  | [], blk₂, m => by simp [maskDeg]
  | (p, c) :: rest, blk₂, m => by
    simp only [List.cons_append, List.length_cons, maskDeg]
    have hmod2 : (m % 2 ^ (rest.length + 1)) % 2 = m % 2 := by
      rw [pow_succ, Nat.mod_mul_left_mod]
    have hdiv2 : (m % 2 ^ (rest.length + 1)) / 2 = (m / 2) % 2 ^ rest.length := by
      rw [pow_succ', Nat.mod_mul_right_div_self]
    have hdivpow : m / 2 ^ (rest.length + 1) = (m / 2) / 2 ^ rest.length := by
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
    simp only [hmod2, hdiv2, hdivpow, maskDeg_append rest blk₂ (m / 2)]
    omega

lemma maskSet_snoc_lo (bs : List (ℕ × ℕ)) (q cost m : ℕ) (hm : m < 2 ^ bs.length) :
    maskSet (bs ++ [(q, cost)]) m = maskSet bs m := by
  rw [maskSet_append, Nat.mod_eq_of_lt hm, Nat.div_eq_of_lt hm, maskSet_zero, Finset.union_empty]

lemma maskSet_snoc_hi (bs : List (ℕ × ℕ)) (q cost m : ℕ) (hm : m < 2 ^ bs.length) :
    maskSet (bs ++ [(q, cost)]) (2 ^ bs.length + m) = insert q (maskSet bs m) := by
  rw [maskSet_append]
  have hmod : (2 ^ bs.length + m) % 2 ^ bs.length = m := by
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt hm]
  have hdiv : (2 ^ bs.length + m) / 2 ^ bs.length = 1 := by
    rw [Nat.add_div_left _ (Nat.two_pow_pos bs.length), Nat.div_eq_of_lt hm]
  rw [hmod, hdiv]
  simp [maskSet]

lemma maskDeg_snoc_lo (bs : List (ℕ × ℕ)) (q cost m : ℕ) (hm : m < 2 ^ bs.length) :
    maskDeg (bs ++ [(q, cost)]) m = maskDeg bs m := by
  rw [maskDeg_append, Nat.mod_eq_of_lt hm, Nat.div_eq_of_lt hm, maskDeg_zero, Nat.add_zero]

lemma maskDeg_snoc_hi (bs : List (ℕ × ℕ)) (q cost m : ℕ) (hm : m < 2 ^ bs.length) :
    maskDeg (bs ++ [(q, cost)]) (2 ^ bs.length + m) = maskDeg bs m + cost := by
  rw [maskDeg_append]
  have hmod : (2 ^ bs.length + m) % 2 ^ bs.length = m := by
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt hm]
  have hdiv : (2 ^ bs.length + m) / 2 ^ bs.length = 1 := by
    rw [Nat.add_div_left _ (Nat.two_pow_pos bs.length), Nat.div_eq_of_lt hm]
  rw [hmod, hdiv]
  simp [maskDeg]

lemma maskDeg_le_sum : ∀ (blk : List (ℕ × ℕ)) (m : ℕ), maskDeg blk m ≤ (blk.map Prod.snd).sum
  | [], _ => le_rfl
  | (_, c) :: rest, m => by
    simp only [maskDeg, List.map_cons, List.sum_cons]
    have ih := maskDeg_le_sum rest (m / 2)
    split_ifs <;> lia

lemma mem_maskSet_iff : ∀ (blk : List (ℕ × ℕ)), (blk.map Prod.fst).Nodup → ∀ (m p : ℕ),
    p ∈ maskSet blk m ↔ ∃ i < blk.length, m.testBit i = true ∧ (blk.getD i (0, 0)).1 = p
  | [], _, _, _ => by simp [maskSet]
  | (q, c) :: rest, hnd, m, p => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hmem_rest : ∀ m', q ∉ maskSet rest m' := fun m' h =>
      hnd.1 (List.mem_toFinset.mp (maskSet_subset rest m' h))
    simp only [maskSet]
    by_cases hpq : p = q
    · subst hpq
      constructor
      · intro hp
        split_ifs at hp with hm2
        · refine ⟨0, Nat.zero_lt_succ _, ?_, rfl⟩
          rw [Nat.testBit_zero]; simp [hm2]
        · exact absurd hp (hmem_rest _)
      · rintro ⟨i, hi, htb, hget⟩
        cases i with
        | zero =>
          rw [Nat.testBit_zero] at htb
          have hm2 : m % 2 = 1 := by simpa using htb
          simp [hm2]
        | succ i' =>
          have hget' : (rest.getD i' (0, 0)).1 = p := hget
          have hi' : i' < rest.length := by simpa using hi
          have hmem : p ∈ rest.map Prod.fst := by
            rw [List.getD_eq_getElem _ _ hi'] at hget'
            exact List.mem_map.mpr ⟨rest[i'], List.getElem_mem hi', hget'⟩
          exact absurd hmem hnd.1
    · have hih := mem_maskSet_iff rest hnd.2 (m / 2) p
      have hleft : p ∈ (if m % 2 = 1 then insert q (maskSet rest (m / 2)) else maskSet rest (m / 2)) ↔
          p ∈ maskSet rest (m / 2) := by
        split_ifs <;> simp [hpq]
      rw [hleft, hih]
      constructor
      · rintro ⟨i', hi', htb, hget⟩
        refine ⟨i' + 1, Nat.succ_lt_succ hi', ?_, hget⟩
        rwa [Nat.testBit_succ]
      · rintro ⟨i, hi, htb, hget⟩
        cases i with
        | zero => exact absurd hget.symm hpq
        | succ i' =>
          refine ⟨i', Nat.lt_of_succ_lt_succ hi, ?_, hget⟩
          rwa [Nat.testBit_succ] at htb

lemma maskSet_subset_iff (blk : List (ℕ × ℕ)) (hnd : (blk.map Prod.fst).Nodup)
    (m m' : ℕ) :
    maskSet blk m ⊆ maskSet blk m' ↔
      ∀ b < blk.length, m.testBit b = true → m'.testBit b = true := by
  constructor
  · intro hsub b hb htb
    set p := (blk.getD b (0, 0)).1
    have hp : p ∈ maskSet blk m := (mem_maskSet_iff blk hnd m p).mpr ⟨b, hb, htb, rfl⟩
    obtain ⟨j, hj, htb', hget⟩ := (mem_maskSet_iff blk hnd m' p).mp (hsub hp)
    have hbj : b = j := by
      have hgetb : (blk.map Prod.fst)[b]'(by simpa using hb) = p := by
        rw [List.getElem_map]; dsimp only [p]; rw [List.getD_eq_getElem _ _ hb]
      have hgetj : (blk.map Prod.fst)[j]'(by simpa using hj) = p := by
        rw [List.getElem_map]; rw [List.getD_eq_getElem _ _ hj] at hget; exact hget
      exact (List.Nodup.getElem_inj_iff hnd).mp (hgetb.trans hgetj.symm)
    rwa [hbj]
  · intro hbit p hp
    obtain ⟨i, hi, htb, hget⟩ := (mem_maskSet_iff blk hnd m p).mp hp
    exact (mem_maskSet_iff blk hnd m' p).mpr ⟨i, hi, hbit i hi htb, hget⟩

lemma maskSet_inj (blk : List (ℕ × ℕ)) (hnd : (blk.map Prod.fst).Nodup)
    {m₁ m₂ : ℕ} (h1 : m₁ < 2 ^ blk.length) (h2 : m₂ < 2 ^ blk.length)
    (heq : maskSet blk m₁ = maskSet blk m₂) : m₁ = m₂ := by
  have h12 := (maskSet_subset_iff blk hnd m₁ m₂).mp (heq ▸ Finset.Subset.refl _)
  have h21 := (maskSet_subset_iff blk hnd m₂ m₁).mp (heq ▸ Finset.Subset.refl _)
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < blk.length
  · cases htb1 : m₁.testBit b
    · cases htb2 : m₂.testBit b
      · rfl
      · exact absurd (h21 b hb htb2) (by rw [htb1]; decide)
    · exact (h12 b hb htb1).symm
  · have hge : blk.length ≤ b := by lia
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hge)),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) hge))]

lemma maskSet_surj : ∀ (blk : List (ℕ × ℕ)) (U : Finset ℕ),
    U ⊆ (blk.map Prod.fst).toFinset → ∃ m < 2 ^ blk.length, maskSet blk m = U
  | [], U, hU => by
    have : U = ∅ := Finset.subset_empty.mp (by simpa using hU)
    exact ⟨0, by decide, by simp [maskSet, this]⟩
  | (p, c) :: rest, U, hU => by
    have hsub : U.erase p ⊆ (rest.map Prod.fst).toFinset := by
      intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hne, hxU⟩
      have := hU hxU
      simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert] at this
      exact this.resolve_left hne
    obtain ⟨m', hm', heq⟩ := maskSet_surj rest (U.erase p) hsub
    by_cases hp : p ∈ U
    · refine ⟨2 * m' + 1, by simp only [List.length_cons, pow_succ']; lia, ?_⟩
      simp only [maskSet]
      have hmod : (2 * m' + 1) % 2 = 1 := by lia
      have hdiv : (2 * m' + 1) / 2 = m' := by lia
      rw [hmod, hdiv]
      simp only [↓reduceIte, heq, Finset.insert_erase hp]
    · refine ⟨2 * m', by simp only [List.length_cons, pow_succ']; lia, ?_⟩
      simp only [maskSet]
      have hmod : (2 * m') % 2 = 0 := by lia
      have hdiv : (2 * m') / 2 = m' := by lia
      rw [hmod, hdiv]
      simp only [Nat.zero_ne_one, ↓reduceIte, heq, Finset.erase_eq_of_notMem hp]

lemma maskDeg_real_eq_headDegOf :
    ∀ (blk : List (ℕ × ℕ)), (blk.map Prod.fst).Nodup →
      ∀ m, (maskDeg blk m : ℝ) = headDegOf blk (maskSet blk m)
  | [], _, _ => by simp [maskDeg, maskSet, headDegOf]
  | (p, c) :: rest, hnd, m => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hp_not : p ∉ maskSet rest (m / 2) := fun h =>
      hnd.1 (List.mem_toFinset.mp (maskSet_subset rest (m / 2) h))
    have hcost_rest : ∀ q ∈ maskSet rest (m / 2), headCostOf ((p, c) :: rest) q = headCostOf rest q := by
      intro q hq
      have hqp : q ≠ p := fun h => hp_not (h ▸ hq)
      have hbeq : (q == p) = false := beq_false_of_ne hqp
      simp [headCostOf, List.lookup, hbeq]
    have hcost_p : headCostOf ((p, c) :: rest) p = c := by simp [headCostOf, List.lookup]
    simp only [maskDeg, maskSet, headDegOf]
    split_ifs with hm2
    · rw [Finset.sum_insert hp_not, hcost_p, Nat.cast_add, maskDeg_real_eq_headDegOf rest hnd.2 (m / 2),
        headDegOf]
      congr 1
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [hcost_rest q hq]
    · rw [Nat.zero_add, maskDeg_real_eq_headDegOf rest hnd.2 (m / 2), headDegOf]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [hcost_rest q hq]

lemma totient_prod_primes (U : Finset ℕ) (hU : ∀ p ∈ U, p.Prime) :
    Nat.totient (∏ p ∈ U, p) = phiOf U := by
  induction U using Finset.induction_on with
  | empty => simp [phiOf]
  | @insert p s hps ih =>
    have hp : p.Prime := hU p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hU q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (Nat.coprime_primes hp (hs q hq)).mpr (fun h => hps (h ▸ hq))
    rw [Finset.prod_insert hps, Nat.totient_mul hcop, Nat.totient_prime hp, ih hs]
    simp only [phiOf, Finset.prod_insert hps]

private lemma foldl_mul_eq (f : ℕ × ℕ → ℕ) :
    ∀ (l : List (ℕ × ℕ)) (init : ℕ),
      l.foldl (fun acc x => acc * f x) init = init * (l.map f).prod
  | [], init => by simp
  | x :: xs, init => by
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, foldl_mul_eq f xs (init * f x), mul_assoc]

lemma denomOf_eq_prod (blk : List (ℕ × ℕ)) :
    denomOf blk = (blk.map fun x => x.1 - 1).prod := by
  unfold denomOf
  have h := foldl_mul_eq (fun x => x.1 - 1) blk 1
  simpa using h

lemma denomOf_append (blk₁ blk₂ : List (ℕ × ℕ)) :
    denomOf (blk₁ ++ blk₂) = denomOf blk₁ * denomOf blk₂ := by
  simp [denomOf_eq_prod]

lemma denomOf_eq_phiOf (blk : List (ℕ × ℕ)) (hnd : (blk.map Prod.fst).Nodup) :
    denomOf blk = phiOf (blk.map Prod.fst).toFinset := by
  rw [denomOf_eq_prod, phiOf]
  induction blk with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.prod_cons, List.toFinset_cons] at hnd ⊢
    rw [Finset.prod_insert (by simpa using hnd.1), ih hnd.2]

lemma phiOf_pos (U : Finset ℕ) (hU : ∀ p ∈ U, 2 ≤ p) : 0 < phiOf U := by
  unfold phiOf
  exact Finset.prod_pos fun p hp => by have := hU p hp; lia

lemma phiOf_dvd_denomOf (blk : List (ℕ × ℕ)) (hnd : (blk.map Prod.fst).Nodup)
    {U : Finset ℕ} (hU : U ⊆ (blk.map Prod.fst).toFinset) :
    phiOf U ∣ denomOf blk := by
  rw [denomOf_eq_phiOf blk hnd]
  exact Finset.prod_dvd_prod_of_subset U (blk.map Prod.fst).toFinset (fun p => p - 1) hU

lemma denomOf_pos (blk : List (ℕ × ℕ)) (hnd : (blk.map Prod.fst).Nodup) (h2 : ∀ x ∈ blk, 2 ≤ x.1) :
    0 < denomOf blk := by
  rw [denomOf_eq_phiOf blk hnd]
  exact phiOf_pos _ (fun p hp => by
    rcases List.mem_map.mp (List.mem_toFinset.mp hp) with ⟨x, hx, rfl⟩
    exact h2 x hx)

lemma sum_denom_div_phiOf :
    ∀ (blk : List (ℕ × ℕ)), (blk.map Prod.fst).Nodup → (∀ x ∈ blk, 2 ≤ x.1) →
      (∑ m ∈ Finset.range (2 ^ blk.length), denomOf blk / phiOf (maskSet blk m)) =
        (blk.map Prod.fst).prod := by
  intro blk
  induction blk using List.reverseRecOn with
  | nil => intro _ _; simp [denomOf, maskSet, phiOf]
  | append_singleton bs item ih =>
    rcases item with ⟨q, cost⟩
    intro hnd h2
    have hnd_bs : (bs.map Prod.fst).Nodup := by
      rw [List.map_append, List.nodup_append] at hnd; exact hnd.1
    have hq_not : q ∉ (bs.map Prod.fst) := by
      rw [List.map_append, List.nodup_append] at hnd
      intro hmem
      exact hnd.2.2 q hmem q List.mem_cons_self rfl
    have h2_bs : ∀ x ∈ bs, 2 ≤ x.1 := fun x hx => h2 x (List.mem_append_left _ hx)
    have hq2 : 2 ≤ q := h2 (q, cost) (List.mem_append_right _ List.mem_cons_self)
    have hden : denomOf (bs ++ [(q, cost)]) = denomOf bs * (q - 1) := by
      rw [denomOf_append]; simp [denomOf]
    rw [List.length_append, List.length_singleton, pow_succ', two_mul, Finset.sum_range_add]
    have hlo : ∑ m ∈ Finset.range (2 ^ bs.length),
        denomOf (bs ++ [(q, cost)]) / phiOf (maskSet (bs ++ [(q, cost)]) m) =
        (q - 1) * ∑ m ∈ Finset.range (2 ^ bs.length), denomOf bs / phiOf (maskSet bs m) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_lt : m < 2 ^ bs.length := Finset.mem_range.mp hm
      rw [maskSet_snoc_lo bs q cost m hm_lt, hden]
      have hdvd := phiOf_dvd_denomOf bs hnd_bs (maskSet_subset bs m)
      have hpos := phiOf_pos (maskSet bs m) (fun p hp => by
        rcases List.mem_map.mp (List.mem_toFinset.mp (maskSet_subset bs m hp)) with ⟨x, hx, rfl⟩
        exact h2_bs x hx)
      rcases hdvd with ⟨k, hk⟩
      rw [hk, mul_assoc, Nat.mul_div_cancel_left _ hpos, Nat.mul_div_cancel_left _ hpos, mul_comm]
    have hhi : ∑ m ∈ Finset.range (2 ^ bs.length),
        denomOf (bs ++ [(q, cost)]) / phiOf (maskSet (bs ++ [(q, cost)]) (2 ^ bs.length + m)) =
        ∑ m ∈ Finset.range (2 ^ bs.length), denomOf bs / phiOf (maskSet bs m) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_lt : m < 2 ^ bs.length := Finset.mem_range.mp hm
      have hqn : q ∉ maskSet bs m := fun h =>
        hq_not (List.mem_toFinset.mp (maskSet_subset bs m h))
      rw [maskSet_snoc_hi bs q cost m hm_lt, hden, phiOf, Finset.prod_insert hqn,
        mul_comm (denomOf bs) (q - 1), Nat.mul_div_mul_left _ _ (by lia : 0 < q - 1)]
      rfl
    rw [hlo, hhi, ih hnd_bs h2_bs]
    simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]
    have hstep : (q - 1) * (bs.map Prod.fst).prod + (bs.map Prod.fst).prod =
        (bs.map Prod.fst).prod * q := by
      zify [show 1 ≤ q by lia]; ring
    exact hstep

/-! ## Section 2: Rosser Recursion, `buildRawDirect`, `assemble14FromHi`, `evalAbs` -/

/-- Boolean acceptance predicate corresponding to `rosserSubsetWeight`. -/
def rosserAllowed : Bool → ℕ → List (ℕ × ℕ) → Finset ℕ → Bool
  | _, _, [], D => decide (D = ∅)
  | false, cap, (p, cost) :: rest, D =>
    if p ∈ D then
      if cost ≤ cap ∧ 3 * cost < cap then rosserAllowed true (cap - cost) rest (D.erase p)
      else false
    else rosserAllowed false cap rest D
  | true, cap, (p, cost) :: rest, D =>
    if p ∈ D then
      if cost ≤ cap then rosserAllowed false (cap - cost) rest (D.erase p)
      else false
    else rosserAllowed true cap rest D

lemma rosserSubsetWeight_eq_allowed :
    ∀ (side : Bool) (cap : ℕ) (rest : List (ℕ × ℕ)) (D : Finset ℕ),
      rosserSubsetWeight side cap rest D =
        if rosserAllowed side cap rest D then (-1 : ℝ) ^ D.card else 0
  | _, _, [], D => by
    by_cases hD : D = ∅ <;> simp [rosserSubsetWeight, rosserAllowed, hD]
  | false, cap, (p, cost) :: rest, D => by
    simp only [rosserSubsetWeight, rosserAllowed]
    by_cases hp : p ∈ D
    · simp only [hp, ↓reduceIte]
      by_cases hc : cost ≤ cap ∧ 3 * cost < cap
      · simp only [hc.1, hc.2, and_self, ↓reduceIte]
        rw [rosserSubsetWeight_eq_allowed true (cap - cost) rest (D.erase p)]
        have hcard : D.card = (D.erase p).card + 1 := (Finset.card_erase_add_one hp).symm
        split_ifs
        · rw [hcard, pow_succ]; ring
        · ring
      · simp [hc]
    · simp only [hp, ↓reduceIte]
      exact rosserSubsetWeight_eq_allowed false cap rest D
  | true, cap, (p, cost) :: rest, D => by
    simp only [rosserSubsetWeight, rosserAllowed]
    by_cases hp : p ∈ D
    · simp only [hp, ↓reduceIte]
      by_cases hc : cost ≤ cap
      · simp only [hc, ↓reduceIte]
        rw [rosserSubsetWeight_eq_allowed false (cap - cost) rest (D.erase p)]
        have hcard : D.card = (D.erase p).card + 1 := (Finset.card_erase_add_one hp).symm
        split_ifs
        · rw [hcard, pow_succ]; ring
        · ring
      · simp [hc]
    · simp only [hp, ↓reduceIte]
      exact rosserSubsetWeight_eq_allowed true cap rest D

/-- Cap threshold above which `rosserSubsetWeight` is constant on `blk`. -/
def rosserMaxCap : Bool → List (ℕ × ℕ) → ℕ
  | _, [] => 0
  | false, (_, c) :: rest =>
    max (rosserMaxCap false rest) (max (3 * c + 1) (c + rosserMaxCap true rest))
  | true, (_, c) :: rest =>
    max (rosserMaxCap true rest) (c + rosserMaxCap false rest)

lemma rosserSubsetWeight_eq_of_ge :
    ∀ (rest : List (ℕ × ℕ)) (side : Bool) (cap₁ cap₂ : ℕ) (D : Finset ℕ),
      rosserMaxCap side rest ≤ cap₁ → rosserMaxCap side rest ≤ cap₂ →
      rosserSubsetWeight side cap₁ rest D = rosserSubsetWeight side cap₂ rest D
  | [], _, _, _, _, _, _ => rfl
  | (p, c) :: rest, false, cap₁, cap₂, D, h1, h2 => by
    simp only [rosserMaxCap, max_le_iff] at h1 h2
    simp only [rosserSubsetWeight]
    by_cases hp : p ∈ D
    · have hc1 : c ≤ cap₁ ∧ 3 * c < cap₁ := ⟨by lia, by lia⟩
      have hc2 : c ≤ cap₂ ∧ 3 * c < cap₂ := ⟨by lia, by lia⟩
      simp only [hp, hc1, hc2, and_self, ↓reduceIte]
      congr 1
      exact rosserSubsetWeight_eq_of_ge rest true (cap₁ - c) (cap₂ - c) (D.erase p)
        (by lia) (by lia)
    · simp only [hp, ↓reduceIte]
      exact rosserSubsetWeight_eq_of_ge rest false cap₁ cap₂ D h1.1 h2.1
  | (p, c) :: rest, true, cap₁, cap₂, D, h1, h2 => by
    simp only [rosserMaxCap, max_le_iff] at h1 h2
    simp only [rosserSubsetWeight]
    by_cases hp : p ∈ D
    · have hc1 : c ≤ cap₁ := by lia
      have hc2 : c ≤ cap₂ := by lia
      simp only [hp, hc1, hc2, ↓reduceIte]
      congr 1
      exact rosserSubsetWeight_eq_of_ge rest false (cap₁ - c) (cap₂ - c) (D.erase p)
        (by lia) (by lia)
    · simp only [hp, ↓reduceIte]
      exact rosserSubsetWeight_eq_of_ge rest true cap₁ cap₂ D h1.1 h2.1

/-- Raw unsigned lane value for `buildRawDirect`. -/
def rawLaneVal (blk : List (ℕ × ℕ)) (denom : ℕ) (side wantPos : Bool) (cap ph : ℕ) (isPos : Bool) (m : ℕ) : ℕ :=
  let D := maskSet blk m
  if rosserAllowed side cap blk.reverse D &&
     ((if D.card % 2 == 0 then isPos else !isPos) == wantPos)
  then denom / (ph * phiOf D)
  else 0

lemma rawLaneVal_le (blk : List (ℕ × ℕ)) (denom : ℕ) (side wantPos : Bool) (cap m : ℕ) :
    rawLaneVal blk denom side wantPos cap 1 true m ≤ denom / phiOf (maskSet blk m) := by
  unfold rawLaneVal
  dsimp only
  split_ifs <;> simp

private lemma canTake_iff (side : Bool) (cost cap : ℕ) :
    (if !side then Nat.ble cost cap && Nat.blt (3 * cost) cap else Nat.ble cost cap) = true ↔
      (if !side then cost ≤ cap ∧ 3 * cost < cap else cost ≤ cap) := by
  cases side with
  | false =>
    simp only [Bool.not_false, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.ble_eq]

private lemma parity_flip (n : ℕ) (isPos : Bool) :
    (if (n + 1) % 2 == 0 then isPos else !isPos) = (if n % 2 == 0 then !isPos else isPos) := by
  have h : (n + 1) % 2 = 0 ↔ n % 2 ≠ 0 := by omega
  by_cases hn : n % 2 = 0
  · have hn1 : (n + 1) % 2 ≠ 0 := by omega
    simp [hn, hn1]
  · have hn1 : (n + 1) % 2 = 0 := by omega
    simp [hn, hn1]

lemma buildRawDirect_eq_packL (L denom : ℕ) (wantPos : Bool) :
    ∀ (blk : List (ℕ × ℕ)), (blk.map Prod.fst).Nodup →
      ∀ (curStride : ℕ), (blk ≠ [] → curStride = L * 2 ^ (blk.length - 1)) →
      ∀ (side : Bool) (cap ph : ℕ) (isPos : Bool),
        buildRawDirect denom wantPos blk.reverse curStride side cap ph isPos =
          packL L (2 ^ blk.length) (rawLaneVal blk denom side wantPos cap ph isPos) := by
  intro blk
  induction blk using List.reverseRecOn with
  | nil =>
    intro _ curStride _ side cap ph isPos
    simp [buildRawDirect, packL, rawLaneVal, maskSet, rosserAllowed, phiOf]
  | append_singleton bs item ih =>
    rcases item with ⟨q, cost⟩
    intro hnd curStride hstride side cap ph isPos
    have hnd_bs : (bs.map Prod.fst).Nodup := by
      rw [List.map_append, List.nodup_append] at hnd; exact hnd.1
    have hq_not : q ∉ (bs.map Prod.fst) := by
      rw [List.map_append, List.nodup_append] at hnd
      intro hmem
      exact hnd.2.2 q hmem q List.mem_cons_self rfl
    have hstr_eq : curStride = L * 2 ^ bs.length := by
      have hne : bs ++ [(q, cost)] ≠ [] := by simp
      simpa using hstride hne
    have hhalf : bs ≠ [] → curStride / 2 = L * 2 ^ (bs.length - 1) := by
      intro hbs
      have hlen : 1 ≤ bs.length := List.length_pos_of_ne_nil hbs
      rw [hstr_eq]
      have hpow : 2 ^ bs.length = 2 ^ (bs.length - 1) * 2 := by
        rw [← pow_succ]; congr 1; lia
      rw [hpow, ← mul_assoc, Nat.mul_div_cancel _ (by decide)]
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
    simp only [buildRawDirect]
    rw [ih hnd_bs (curStride / 2) hhalf side cap ph isPos]
    set canTake := if !side then Nat.ble cost cap && Nat.blt (3 * cost) cap else Nat.ble cost cap
    have hct_iff := canTake_iff side cost cap
    rw [List.length_append, List.length_singleton, pow_succ', two_mul,
      packL_split L (2 ^ bs.length)]
    have hlo_eq :
        packL L (2 ^ bs.length) (rawLaneVal bs denom side wantPos cap ph isPos) =
          packL L (2 ^ bs.length) (rawLaneVal (bs ++ [(q, cost)]) denom side wantPos cap ph isPos) := by
      refine packL_congr fun m hm => ?_
      have hqn : q ∉ maskSet bs m := fun h => hq_not (List.mem_toFinset.mp (maskSet_subset bs m h))
      simp only [rawLaneVal, maskSet_snoc_lo bs q cost m hm, List.reverse_append,
        List.reverse_singleton, List.singleton_append]
      cases side <;> simp [rosserAllowed, hqn]
    rw [hlo_eq]
    by_cases hct : canTake = true
    · simp only [hct, ↓reduceIte]
      rw [ih hnd_bs (curStride / 2) hhalf (!side) (cap - cost) (ph * (q - 1)) (!isPos),
        hstr_eq, mul_comm L (2 ^ bs.length)]
      congr 2
      refine packL_congr fun m hm => ?_
      have hqn : q ∉ maskSet bs m := fun h => hq_not (List.mem_toFinset.mp (maskSet_subset bs m h))
      have hcond := hct_iff.mp hct
      simp only [rawLaneVal, maskSet_snoc_hi bs q cost m hm, List.reverse_append,
        List.reverse_singleton, List.singleton_append, Finset.card_insert_of_notMem hqn,
        parity_flip, phiOf, Finset.prod_insert hqn]
      have hmul : ph * ((q - 1) * ∏ p ∈ maskSet bs m, (p - 1)) =
          ph * (q - 1) * ∏ p ∈ maskSet bs m, (p - 1) := by ring
      rw [hmul]
      cases side with
      | false =>
        simp only [Bool.not_false, ↓reduceIte] at hcond
        simp [rosserAllowed, hcond, Finset.erase_insert hqn]
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcond
        simp [rosserAllowed, hcond, Finset.erase_insert hqn]
    · simp only [hct, Bool.false_eq_true, ↓reduceIte]
      have hcond : ¬ (if !side then cost ≤ cap ∧ 3 * cost < cap else cost ≤ cap) :=
        fun h => hct (hct_iff.mpr h)
      have hzero : packL L (2 ^ bs.length)
          (fun i => rawLaneVal (bs ++ [(q, cost)]) denom side wantPos cap ph isPos (2 ^ bs.length + i)) = 0 := by
        rw [packL_congr (g := fun _ => 0)]
        · simp [packL]
        · intro m hm
          have hqn : q ∉ maskSet bs m := fun h => hq_not (List.mem_toFinset.mp (maskSet_subset bs m h))
          simp only [rawLaneVal, maskSet_snoc_hi bs q cost m hm, List.reverse_append,
            List.reverse_singleton, List.singleton_append]
          cases side with
          | false =>
            simp only [Bool.not_false, ↓reduceIte] at hcond
            simp [rosserAllowed, hcond]
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcond
            simp [rosserAllowed, hcond]
      rw [hzero, Nat.zero_shiftLeft, Nat.add_zero]

private lemma mul_div_mul_of_dvd {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (hac : a ∣ c) (hbd : b ∣ d) :
    (c / a) * (d / b) = (d * c) / (a * b) := by
  rcases hac with ⟨kc, rfl⟩
  rcases hbd with ⟨kd, rfl⟩
  rw [Nat.mul_div_cancel_left _ ha, Nat.mul_div_cancel_left _ hb]
  have heq : b * kd * (a * kc) = a * b * (kc * kd) := by ring
  rw [heq, Nat.mul_div_cancel_left _ (Nat.mul_pos ha hb)]

private lemma bool_parity_compat (p : Bool) (isPos wantPos : Bool) :
    ((if p then true else false) == (isPos == wantPos)) =
      ((if p then isPos else !isPos) == wantPos) := by
  cases p <;> cases isPos <;> cases wantPos <;> rfl

/-- Exact 7-prime low-block upward Möbius lane value inside 14-prime `assemble14FromHi`. -/
noncomputable def mobLoLane (blkLo blkHi : List (ℕ × ℕ)) (denomLo denomHi : ℕ)
    (side wantPos : Bool) (cap ph : ℕ) (isPos : Bool) (m : ℕ) : ℕ :=
  ∑ mLo' ∈ Finset.range 128,
    if (∀ i < 7, (m % 128).testBit i = true → mLo'.testBit i = true) then
      rawLaneVal (blkLo ++ blkHi) (denomLo * denomHi) side wantPos cap ph isPos (128 * (m / 128) + mLo')
    else 0

lemma assemble14FromHi_eq_packL
    (blkLo : List (ℕ × ℕ)) (hLoLen : blkLo.length = 7)
    (hLoNd : (blkLo.map Prod.fst).Nodup) (hLo2 : ∀ x ∈ blkLo, 2 ≤ x.1)
    (hLoProd : (blkLo.map Prod.fst).prod < 2 ^ L14)
    (denomHi : ℕ) (wantPos : Bool)
    (getMobLo : Bool → Bool → ℕ → ℕ) (capLim : ℕ)
    (hget : ∀ s b c, c ≤ capLim →
      getMobLo s b c = mobiusUpFast masksLo7_14
        (buildRawDirect (denomOf blkLo) b blkLo.reverse (L14 <<< 6) s c 1 true)) :
    ∀ (blkHi : List (ℕ × ℕ)),
      ((blkLo ++ blkHi).map Prod.fst).Nodup →
      (∀ x ∈ blkHi, 2 ≤ x.1) →
      ∀ (curStride : ℕ), (blkHi ≠ [] → curStride = (L14 * 128) * 2 ^ (blkHi.length - 1)) →
      ∀ (side : Bool) (cap ph : ℕ) (isPos : Bool),
        cap ≤ capLim → 0 < ph → ph * denomOf blkHi ∣ denomHi →
        assemble14FromHi denomHi wantPos getMobLo blkHi.reverse curStride side cap ph isPos =
          packL L14 (128 * 2 ^ blkHi.length)
            (mobLoLane blkLo blkHi (denomOf blkLo) denomHi side wantPos cap ph isPos) := by
  intro blkHi
  induction blkHi using List.reverseRecOn with
  | nil =>
    intro _ _ curStride _ side cap ph isPos hcap hph_pos hph_dvd
    have hph_dvd' : ph ∣ denomHi := by simpa [denomOf] using hph_dvd
    simp only [List.reverse_nil, assemble14FromHi, List.length_nil, pow_zero, mul_one]
    rw [hget side (isPos == wantPos) cap hcap]
    have hstrLo : L14 <<< 6 = L14 * 2 ^ (blkLo.length - 1) := by
      rw [hLoLen, Nat.shiftLeft_eq]
    rw [buildRawDirect_eq_packL L14 (denomOf blkLo) (isPos == wantPos) blkLo hLoNd (L14 <<< 6)
      (fun _ => hstrLo) side cap 1 true]
    have hL14pos : 0 < L14 := by decide
    have hsum_lt : ∀ m < 2 ^ blkLo.length,
        mobiusFull blkLo.length (rawLaneVal blkLo (denomOf blkLo) side (isPos == wantPos) cap 1 true) m < 2 ^ L14 := by
      intro m _
      unfold mobiusFull
      calc _ ≤ ∑ m' ∈ Finset.range (2 ^ blkLo.length), denomOf blkLo / phiOf (maskSet blkLo m') := by
            refine Finset.sum_le_sum fun m' _ => ?_
            split_ifs
            · exact rawLaneVal_le blkLo (denomOf blkLo) side (isPos == wantPos) cap m'
            · exact Nat.zero_le _
        _ = (blkLo.map Prod.fst).prod := sum_denom_div_phiOf blkLo hLoNd hLo2
        _ < 2 ^ L14 := hLoProd
    have hmob := mobiusUpFast_precompMasks L14 hL14pos 7
      (rawLaneVal blkLo (denomOf blkLo) side (isPos == wantPos) cap 1 true)
      (by simpa [hLoLen] using hsum_lt)
    unfold masksLo7_14
    rw [hLoLen] at *
    rw [hmob, packL_mul_left]
    refine packL_congr fun m hm => ?_
    have hm128 : m < 128 := by simpa using hm
    unfold mobiusFull mobLoLane
    rw [show (2 ^ 7 : ℕ) = 128 by decide, Finset.mul_sum]
    simp only [List.append_nil, Nat.mod_eq_of_lt hm128, Nat.div_eq_of_lt hm128, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun mLo' _ => ?_
    split_ifs with hbit
    · unfold rawLaneVal
      dsimp only
      rw [Bool.not_true, bool_parity_compat]
      have hphi_pos := phiOf_pos (maskSet blkLo mLo') (fun p hp => by
        rcases List.mem_map.mp (List.mem_toFinset.mp (maskSet_subset blkLo mLo' hp)) with ⟨x, hx, rfl⟩
        exact hLo2 x hx)
      have hphi_dvd := phiOf_dvd_denomOf blkLo hLoNd (maskSet_subset blkLo mLo')
      have hmul := mul_div_mul_of_dvd hph_pos hphi_pos hph_dvd' hphi_dvd
      simp only [one_mul]
      split_ifs <;> simp [hmul]
    · simp
  | append_singleton bs item ih =>
    rcases item with ⟨q, cost⟩
    intro hnd h2 curStride hstride side cap ph isPos hcap hph_pos hph_dvd
    have hnd_all : ((blkLo ++ bs).map Prod.fst).Nodup ∧ q ∉ ((blkLo ++ bs).map Prod.fst) := by
      rw [← List.append_assoc, List.map_append, List.nodup_append] at hnd
      refine ⟨hnd.1, fun hmem => hnd.2.2 q hmem q List.mem_cons_self rfl⟩
    have h2_bs : ∀ x ∈ bs, 2 ≤ x.1 := fun x hx => h2 x (List.mem_append_left _ hx)
    have hq2 : 2 ≤ q := h2 (q, cost) (List.mem_append_right _ List.mem_cons_self)
    have hden_step : denomOf (bs ++ [(q, cost)]) = denomOf bs * (q - 1) := by
      rw [denomOf_append]; simp [denomOf]
    have hph_dvd_bs : ph * denomOf bs ∣ denomHi := by
      rw [hden_step, ← mul_assoc] at hph_dvd
      exact dvd_of_mul_right_dvd hph_dvd
    have hph_dvd_take : (ph * (q - 1)) * denomOf bs ∣ denomHi := by
      rw [hden_step] at hph_dvd
      have : ph * (denomOf bs * (q - 1)) = ph * (q - 1) * denomOf bs := by ring
      rwa [← this]
    have hstr_eq : curStride = (L14 * 128) * 2 ^ bs.length := by
      have hne : bs ++ [(q, cost)] ≠ [] := by simp
      simpa using hstride hne
    have hhalf : bs ≠ [] → curStride / 2 = (L14 * 128) * 2 ^ (bs.length - 1) := by
      intro hbs
      have hlen : 1 ≤ bs.length := List.length_pos_of_ne_nil hbs
      rw [hstr_eq]
      have hpow : 2 ^ bs.length = 2 ^ (bs.length - 1) * 2 := by
        rw [← pow_succ]; congr 1; lia
      rw [hpow, ← mul_assoc, Nat.mul_div_cancel _ (by decide)]
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
    simp only [assemble14FromHi]
    rw [ih hnd_all.1 h2_bs (curStride / 2) hhalf side cap ph isPos hcap hph_pos hph_dvd_bs]
    set M := 128 * 2 ^ bs.length
    have hM2 : 128 * 2 ^ (bs ++ [(q, cost)]).length = M + M := by
      simp only [List.length_append, List.length_singleton, pow_succ', M]; ring
    rw [hM2, packL_split L14 M]
    have hlo_eq :
        packL L14 M (mobLoLane blkLo bs (denomOf blkLo) denomHi side wantPos cap ph isPos) =
          packL L14 M (mobLoLane blkLo (bs ++ [(q, cost)]) (denomOf blkLo) denomHi side wantPos cap ph isPos) := by
      refine packL_congr fun m hm => ?_
      simp only [mobLoLane]
      refine Finset.sum_congr rfl fun mLo' hmLo' => ?_
      split_ifs with hbit
      · have hidx_lt : 128 * (m / 128) + mLo' < 2 ^ (blkLo ++ bs).length := by
          have hmLo'_lt : mLo' < 128 := Finset.mem_range.mp hmLo'
          have hdiv_lt : m / 128 < 2 ^ bs.length := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rw [mul_comm]; exact hm)
          rw [List.length_append, hLoLen, pow_add]
          have : 2 ^ 7 = 128 := by decide
          rw [this]; lia
        have hqn : q ∉ maskSet (blkLo ++ bs) (128 * (m / 128) + mLo') := fun h =>
          hnd_all.2 (List.mem_toFinset.mp (maskSet_subset _ _ h))
        simp only [rawLaneVal, ← List.append_assoc, maskSet_snoc_lo _ q cost _ hidx_lt,
          List.reverse_append, List.reverse_singleton, List.singleton_append]
        cases side <;> simp [rosserAllowed, hqn]
      · rfl
    rw [hlo_eq]
    set canTake := if !side then Nat.ble cost cap && Nat.blt (3 * cost) cap else Nat.ble cost cap
    have hct_iff := canTake_iff side cost cap
    by_cases hct : canTake = true
    · simp only [hct, ↓reduceIte]
      have hcap' : cap - cost ≤ capLim := le_trans (Nat.sub_le cap cost) hcap
      rw [ih hnd_all.1 h2_bs (curStride / 2) hhalf (!side) (cap - cost) (ph * (q - 1)) (!isPos)
        hcap' (Nat.mul_pos hph_pos (by lia)) hph_dvd_take]
      have hstr_M : curStride = M * L14 := by rw [hstr_eq]; dsimp only [M]; ring
      rw [hstr_M]
      have hhi_eq :
          packL L14 M (mobLoLane blkLo bs (denomOf blkLo) denomHi (!side) wantPos (cap - cost) (ph * (q - 1)) (!isPos)) =
          packL L14 M (fun i => mobLoLane blkLo (bs ++ [(q, cost)]) (denomOf blkLo) denomHi side wantPos cap ph isPos (M + i)) := by
        refine packL_congr fun m hm => ?_
        have hm_div : (M + m) / 128 = 2 ^ bs.length + m / 128 := by
          dsimp only [M]
          rw [Nat.mul_add_div (by decide : 0 < 128)]
        have hm_mod : (M + m) % 128 = m % 128 := by
          dsimp only [M]
          rw [Nat.mul_add_mod]
        simp only [mobLoLane, hm_div, hm_mod]
        refine Finset.sum_congr rfl fun mLo' hmLo' => ?_
        split_ifs with hbit
        · have hmLo'_lt : mLo' < 128 := Finset.mem_range.mp hmLo'
          have hidx_lt : 128 * (m / 128) + mLo' < 2 ^ (blkLo ++ bs).length := by
            have hdiv_lt : m / 128 < 2 ^ bs.length := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rw [mul_comm]; exact hm)
            rw [List.length_append, hLoLen, pow_add]
            have : 2 ^ 7 = 128 := by decide
            rw [this]; lia
          have hidx_eq : 128 * (2 ^ bs.length + m / 128) + mLo' =
              2 ^ (blkLo ++ bs).length + (128 * (m / 128) + mLo') := by
            rw [List.length_append, hLoLen, pow_add]
            have : 2 ^ 7 = 128 := by decide
            rw [this]; ring
          have hqn : q ∉ maskSet (blkLo ++ bs) (128 * (m / 128) + mLo') := fun h =>
            hnd_all.2 (List.mem_toFinset.mp (maskSet_subset _ _ h))
          have hcond := hct_iff.mp hct
          simp only [rawLaneVal, ← List.append_assoc, hidx_eq, maskSet_snoc_hi _ q cost _ hidx_lt,
            List.reverse_append, List.reverse_singleton, List.singleton_append,
            Finset.card_insert_of_notMem hqn, parity_flip, phiOf, Finset.prod_insert hqn]
          have hmul : ph * ((q - 1) * ∏ p ∈ maskSet (blkLo ++ bs) (128 * (m / 128) + mLo'), (p - 1)) =
              ph * (q - 1) * ∏ p ∈ maskSet (blkLo ++ bs) (128 * (m / 128) + mLo'), (p - 1) := by ring
          rw [hmul]
          cases side with
          | false =>
            simp only [Bool.not_false, ↓reduceIte] at hcond
            simp [rosserAllowed, hcond, Finset.erase_insert hqn]
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcond
            simp [rosserAllowed, hcond, Finset.erase_insert hqn]
        · rfl
      rw [hhi_eq]
    · simp only [hct, Bool.false_eq_true, ↓reduceIte]
      have hcond : ¬ (if !side then cost ≤ cap ∧ 3 * cost < cap else cost ≤ cap) :=
        fun h => hct (hct_iff.mpr h)
      have hzero : packL L14 M
          (fun i => mobLoLane blkLo (bs ++ [(q, cost)]) (denomOf blkLo) denomHi side wantPos cap ph isPos (M + i)) = 0 := by
        rw [packL_congr (g := fun _ => 0)]
        · simp [packL]
        · intro m hm
          have hm_div : (M + m) / 128 = 2 ^ bs.length + m / 128 := by
            dsimp only [M]; rw [Nat.mul_add_div (by decide : 0 < 128)]
          simp only [mobLoLane, hm_div]
          refine Finset.sum_eq_zero fun mLo' hmLo' => ?_
          split_ifs with hbit
          · have hmLo'_lt : mLo' < 128 := Finset.mem_range.mp hmLo'
            have hidx_lt : 128 * (m / 128) + mLo' < 2 ^ (blkLo ++ bs).length := by
              have hdiv_lt : m / 128 < 2 ^ bs.length := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rw [mul_comm]; exact hm)
              rw [List.length_append, hLoLen, pow_add]
              have : 2 ^ 7 = 128 := by decide
              rw [this]; lia
            have hidx_eq : 128 * (2 ^ bs.length + m / 128) + mLo' =
                2 ^ (blkLo ++ bs).length + (128 * (m / 128) + mLo') := by
              rw [List.length_append, hLoLen, pow_add]
              have : 2 ^ 7 = 128 := by decide
              rw [this]; ring
            simp only [rawLaneVal, ← List.append_assoc, hidx_eq, maskSet_snoc_hi _ q cost _ hidx_lt,
              List.reverse_append, List.reverse_singleton, List.singleton_append]
            cases side with
            | false =>
              simp only [Bool.not_false, ↓reduceIte] at hcond
              simp [rosserAllowed, hcond]
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcond
              simp [rosserAllowed, hcond]
          · rfl
      rw [hzero, Nat.zero_shiftLeft, Nat.add_zero]

private lemma mobLoLane_eq_mobiusOver (blk : List (ℕ × ℕ)) (_hLen : blk.length = 14)
    (side wantPos : Bool) (cap m : ℕ) (hm : m < 2 ^ 14) :
    mobLoLane (blk.take 7) (blk.drop 7) (denomOf (blk.take 7)) (denomOf (blk.drop 7))
        side wantPos cap 1 true m =
      mobiusOver 14 (Finset.range 7) (rawLaneVal blk (denomOf blk) side wantPos cap 1 true) m := by
  have hsplit : blk.take 7 ++ blk.drop 7 = blk := List.take_append_drop 7 blk
  have hden : denomOf (blk.take 7) * denomOf (blk.drop 7) = denomOf blk := by
    rw [← denomOf_append, hsplit]
  unfold mobLoLane mobiusOver
  rw [hsplit, hden]
  set f := rawLaneVal blk (denomOf blk) side wantPos cap 1 true
  symm
  rw [← Finset.sum_filter, ← Finset.sum_filter (f := fun mLo' => f (128 * (m / 128) + mLo'))]
  have h128 : 128 = 2 ^ 7 := by decide
  refine Finset.sum_nbij (fun m' => m' % 128) ?_ ?_ ?_ ?_
  · intro m' hm'
    simp only [Finset.mem_filter, Finset.mem_range] at hm' ⊢
    refine ⟨Nat.mod_lt m' (by decide), fun i hi hmb => ?_⟩
    have h1 : (m % 128).testBit i = m.testBit i := by
      rw [h128, Nat.testBit_mod_two_pow]; simp [hi]
    have h2 : (m' % 128).testBit i = m'.testBit i := by
      rw [h128, Nat.testBit_mod_two_pow]; simp [hi]
    rw [h2]; exact hm'.2.1 i hi (h1 ▸ hmb)
  · intro m₁ hm₁ m₂ hm₂ hmod
    dsimp only at hmod
    simp only [Finset.mem_coe, Finset.mem_filter] at hm₁ hm₂
    apply Nat.eq_of_testBit_eq
    intro b
    by_cases hb : b < 7
    · have h1 : (m₁ % 128).testBit b = m₁.testBit b := by
        rw [h128, Nat.testBit_mod_two_pow]; simp [hb]
      have h2 : (m₂ % 128).testBit b = m₂.testBit b := by
        rw [h128, Nat.testBit_mod_two_pow]; simp [hb]
      rw [← h1, ← h2, hmod]
    · have hnb : b ∉ Finset.range 7 := by simp [hb]
      rw [hm₁.2.2 b hnb, hm₂.2.2 b hnb]
  · intro mLo' hmLo'
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hmLo'
    rcases hmLo' with ⟨hmLo'_lt, hbit⟩
    set m' := 128 * (m / 128) + mLo'
    have hm'_mod : m' % 128 = mLo' := by
      dsimp only [m']; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hmLo'_lt]
    have hm'_div : m' / 128 = m / 128 := by
      dsimp only [m']; rw [Nat.mul_add_div (by decide : 0 < 128), Nat.div_eq_of_lt hmLo'_lt, Nat.add_zero]
    have hm'_lt : m' < 2 ^ 14 := by
      have hdm := Nat.div_add_mod m 128
      have hq : m / 128 < 128 := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by lia)
      dsimp only [m']; lia
    refine ⟨m', ?_, hm'_mod⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    refine ⟨hm'_lt, ?_, ?_⟩
    · intro b hb7 hmb
      have h1 : (m % 128).testBit b = m.testBit b := by
        rw [h128, Nat.testBit_mod_two_pow]; simp [hb7]
      have h2 : mLo'.testBit b = m'.testBit b := by
        rw [← hm'_mod, h128, Nat.testBit_mod_two_pow]; simp [hb7]
      rw [← h2]; exact hbit b hb7 (h1.symm ▸ hmb)
    · intro b hnb
      have hb7 : 7 ≤ b := by lia
      have hb_eq : 7 + (b - 7) = b := by omega
      have htb_div : ∀ x, x.testBit b = (x / 128).testBit (b - 7) := fun x => by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
          Nat.div_div_eq_div_mul, h128, ← pow_add, hb_eq]
      rw [htb_div m', htb_div m, hm'_div]
  · intro m' hm'
    simp only [Finset.mem_filter] at hm'
    have hdiv_eq : m' / 128 = m / 128 := by
      apply Nat.eq_of_testBit_eq
      intro j
      have htb_div : ∀ x, (x / 128).testBit j = x.testBit (j + 7) := fun x => by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
          Nat.div_div_eq_div_mul, h128, ← pow_add, add_comm]
      rw [htb_div m', htb_div m]
      exact hm'.2.2 (j + 7) (by simp)
    have hdm := Nat.div_add_mod m' 128
    rw [hdiv_eq] at hdm
    rw [hdm]

/-- Signed conductor sum of `headRosserCoeff` scaled by `denomOf blk`. -/
noncomputable def mobAbsLane (blk : List (ℕ × ℕ)) (side : Bool) (k m : ℕ) : ℕ :=
  ((mobiusFull blk.length (rawLaneVal blk (denomOf blk) side true k 1 true) m : ℤ) -
   (mobiusFull blk.length (rawLaneVal blk (denomOf blk) side false k 1 true) m : ℤ)).natAbs

lemma mobAbsLane_le_prod (blk : List (ℕ × ℕ)) (hnd : (blk.map Prod.fst).Nodup)
    (h2 : ∀ x ∈ blk, 2 ≤ x.1) (side : Bool) (k m : ℕ) :
    mobAbsLane blk side k m ≤ (blk.map Prod.fst).prod := by
  unfold mobAbsLane
  set P := mobiusFull blk.length (rawLaneVal blk (denomOf blk) side true k 1 true) m
  set N := mobiusFull blk.length (rawLaneVal blk (denomOf blk) side false k 1 true) m
  have hP : P ≤ (blk.map Prod.fst).prod := by
    unfold P mobiusFull
    calc _ ≤ ∑ m' ∈ Finset.range (2 ^ blk.length), denomOf blk / phiOf (maskSet blk m') := by
          refine Finset.sum_le_sum fun m' _ => ?_
          split_ifs
          · exact rawLaneVal_le blk (denomOf blk) side true k m'
          · exact Nat.zero_le _
      _ = (blk.map Prod.fst).prod := sum_denom_div_phiOf blk hnd h2
  have hN : N ≤ (blk.map Prod.fst).prod := by
    unfold N mobiusFull
    calc _ ≤ ∑ m' ∈ Finset.range (2 ^ blk.length), denomOf blk / phiOf (maskSet blk m') := by
          refine Finset.sum_le_sum fun m' _ => ?_
          split_ifs
          · exact rawLaneVal_le blk (denomOf blk) side false k m'
          · exact Nat.zero_le _
      _ = (blk.map Prod.fst).prod := sum_denom_div_phiOf blk hnd h2
  lia

lemma mobAbsLane_real_eq (blk : List (ℕ × ℕ)) (hnd : (blk.map Prod.fst).Nodup)
    (hpr : ∀ x ∈ blk, x.1.Prime) (side : Bool) (k m : ℕ) (_hm : m < 2 ^ blk.length) :
    (mobAbsLane blk side k m : ℝ) / (denomOf blk : ℝ) =
      |upperConductorCoeff
        (fun D => rosserSubsetWeight side k blk.reverse D / (Nat.totient (∏ ℓ ∈ D, ℓ) : ℝ))
        (blk.map Prod.fst).toFinset (maskSet blk m)| := by
  have h2 : ∀ x ∈ blk, 2 ≤ x.1 := fun x hx => (hpr x hx).two_le
  have hden_pos : (0 : ℝ) < (denomOf blk : ℝ) := Nat.cast_pos.mpr (denomOf_pos blk hnd h2)
  set P := mobiusFull blk.length (rawLaneVal blk (denomOf blk) side true k 1 true) m
  set N := mobiusFull blk.length (rawLaneVal blk (denomOf blk) side false k 1 true) m
  have hdiff_eq :
      ((P : ℝ) - (N : ℝ)) / (denomOf blk : ℝ) =
        upperConductorCoeff
          (fun D => rosserSubsetWeight side k blk.reverse D / (Nat.totient (∏ ℓ ∈ D, ℓ) : ℝ))
          (blk.map Prod.fst).toFinset (maskSet blk m) := by
    dsimp only [P, N]
    unfold mobiusFull
    rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    unfold upperConductorCoeff
    refine Finset.sum_nbij (maskSet blk) ?_ ?_ ?_ ?_
    · intro m' _; exact Finset.mem_powerset.mpr (maskSet_subset blk m')
    · intro m₁ hm₁ m₂ hm₂ heq
      exact maskSet_inj blk hnd (Finset.mem_range.mp (Finset.mem_coe.mp hm₁))
        (Finset.mem_range.mp (Finset.mem_coe.mp hm₂)) heq
    · intro U hU
      obtain ⟨m', hm', heq⟩ := maskSet_surj blk U (Finset.mem_powerset.mp (Finset.mem_coe.mp hU))
      exact ⟨m', Finset.mem_coe.mpr (Finset.mem_range.mpr hm'), heq⟩
    · intro m' _
      have hsub_iff := maskSet_subset_iff blk hnd m m'
      by_cases hsub : maskSet blk m ⊆ maskSet blk m'
      · have hbit : (∀ b < blk.length, m.testBit b = true → m'.testBit b = true) := hsub_iff.mp hsub
        have hbitT : (∀ b < blk.length, m.testBit b = true → m'.testBit b = true) ↔ True := iff_true_intro hbit
        simp only [hsub, hbitT, ↓reduceIte]
        set D := maskSet blk m'
        have hD_pr : ∀ ℓ ∈ D, ℓ.Prime := fun ℓ hℓ => by
          rcases List.mem_map.mp (List.mem_toFinset.mp (maskSet_subset blk m' hℓ)) with ⟨x, hx, rfl⟩
          exact hpr x hx
        have hD_2 : ∀ ℓ ∈ D, 2 ≤ ℓ := fun ℓ hℓ => (hD_pr ℓ hℓ).two_le
        have hphi_dvd := phiOf_dvd_denomOf blk hnd (maskSet_subset blk m')
        have hphi_pos : (0 : ℝ) < (phiOf D : ℝ) := Nat.cast_pos.mpr (phiOf_pos D hD_2)
        have hdiv_real : ((denomOf blk / phiOf D : ℕ) : ℝ) / (denomOf blk : ℝ) = 1 / (phiOf D : ℝ) := by
          rcases hphi_dvd with ⟨q, hq⟩
          have hqR : (denomOf blk : ℝ) = (phiOf D : ℝ) * (q : ℝ) := by exact_mod_cast hq
          have hdivN : denomOf blk / phiOf D = q := by
            rw [hq, Nat.mul_div_cancel_left _ (phiOf_pos D hD_2)]
          rw [hdivN, hqR]
          field_simp [hphi_pos.ne', hden_pos.ne']
          rw [hqR] at hden_pos
          have hq_ne : (q : ℝ) ≠ 0 := by
            intro hq0; rw [hq0, mul_zero] at hden_pos; exact lt_irrefl _ hden_pos
          field_simp [hq_ne]
        rw [totient_prod_primes D hD_pr, rosserSubsetWeight_eq_allowed]
        unfold rawLaneVal
        dsimp only
        simp only [one_mul, show maskSet blk m' = D from rfl]
        cases hallow : rosserAllowed side k blk.reverse D
        · simp
        · by_cases hev : D.card % 2 = 0
          · have hpow : (-1 : ℝ) ^ D.card = 1 := by
              rw [show D.card = 2 * (D.card / 2) by lia, pow_mul]; norm_num
            have hevB : (D.card % 2 == 0) = true := beq_iff_eq.mpr hev
            simp only [hevB, ↓reduceIte, Bool.true_and, beq_self_eq_true,
              show (true == false) = false by decide, Bool.false_eq_true,
              Nat.cast_zero, sub_zero, hpow]
            exact hdiv_real
          · have hpow : (-1 : ℝ) ^ D.card = -1 := by
              rw [show D.card = 2 * (D.card / 2) + 1 by lia, pow_add, pow_mul]; norm_num
            have hnev : (D.card % 2 == 0) = false := beq_false_of_ne hev
            simp only [hnev, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.true_and,
              beq_self_eq_true, show (false == true) = false by decide,
              Nat.cast_zero, zero_sub, neg_div, hpow, hdiv_real]
      · have hbit : ¬ (∀ b < blk.length, m.testBit b = true → m'.testBit b = true) :=
          fun h => hsub (hsub_iff.mpr h)
        simp [hsub, hbit]
  rw [← hdiff_eq, abs_div, abs_of_pos hden_pos]
  congr 1
  change ((((P : ℤ) - (N : ℤ)).natAbs : ℕ) : ℝ) = |(P : ℝ) - (N : ℝ)|
  by_cases hNP : N ≤ P
  · have h1 : ((P : ℤ) - (N : ℤ)).natAbs = P - N := by omega
    rw [h1, Nat.cast_sub hNP, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hNP))]
  · have hPN : P ≤ N := by omega
    have h1 : ((P : ℤ) - (N : ℤ)).natAbs = N - P := by omega
    rw [h1, Nat.cast_sub hPN, abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hPN)), neg_sub]

lemma evalAbs14_eq_packL (blk : List (ℕ × ℕ)) (hLen : blk.length = 14)
    (hnd : (blk.map Prod.fst).Nodup) (h2 : ∀ x ∈ blk, 2 ≤ x.1)
    (hProd : (blk.map Prod.fst).prod < 2 ^ (L14 - 1))
    (getMobLo : Bool → Bool → ℕ → ℕ) (capLim : ℕ)
    (hget : ∀ s b c, c ≤ capLim →
      getMobLo s b c = mobiusUpFast masksLo7_14
        (buildRawDirect (denomOf (blk.take 7)) b (blk.take 7).reverse (L14 <<< 6) s c 1 true))
    (side : Bool) (k : ℕ) (hk : k ≤ capLim) :
    evalAbs14 (denomOf (blk.drop 7)) getMobLo (blk.drop 7).reverse side k =
      packL L14 (2 ^ 14) (mobAbsLane blk side k) := by
  have hLoLen : (blk.take 7).length = 7 := by simp [hLen]
  have hHiLen : (blk.drop 7).length = 7 := by simp [hLen]
  have hsplit : blk.take 7 ++ blk.drop 7 = blk := List.take_append_drop 7 blk
  have hLoNd : ((blk.take 7).map Prod.fst).Nodup := by
    have h := hnd; rw [← hsplit, List.map_append, List.nodup_append] at h; exact h.1
  have hLo2 : ∀ x ∈ blk.take 7, 2 ≤ x.1 := fun x hx => h2 x (List.mem_of_mem_take hx)
  have hHi2 : ∀ x ∈ blk.drop 7, 2 ≤ x.1 := fun x hx => h2 x (List.mem_of_mem_drop hx)
  have hLoProd_le : ((blk.take 7).map Prod.fst).prod ≤ (blk.map Prod.fst).prod := by
    have h1 : (blk.map Prod.fst).prod = ((blk.take 7).map Prod.fst).prod * ((blk.drop 7).map Prod.fst).prod := by
      rw [← List.prod_append, ← List.map_append, hsplit]
    have hhi_pos : 0 < ((blk.drop 7).map Prod.fst).prod :=
      List.prod_pos fun p hp => by
        rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩; have := hHi2 x hx; lia
    rw [h1]; exact Nat.le_mul_of_pos_right _ hhi_pos
  have hL14pos : 0 < L14 := by decide
  have hL14ge2 : 2 ≤ L14 := by decide
  have hhalf_lt : 2 ^ (L14 - 1) < 2 ^ L14 := Nat.pow_lt_pow_right (by decide) (by decide)
  have hLoProd : ((blk.take 7).map Prod.fst).prod < 2 ^ L14 :=
    lt_trans (lt_of_le_of_lt hLoProd_le hProd) hhalf_lt
  have hstrHi : L14 <<< 13 = (L14 * 128) * 2 ^ ((blk.drop 7).length - 1) := by
    rw [hHiLen, Nat.shiftLeft_eq]; decide
  have hsum_bound : ∀ (wantPos : Bool) (m : ℕ), m < 2 ^ 14 →
      mobiusFull 14 (rawLaneVal blk (denomOf blk) side wantPos k 1 true) m < 2 ^ (L14 - 1) := by
    intro wantPos m _
    unfold mobiusFull
    calc _ ≤ ∑ m' ∈ Finset.range (2 ^ blk.length), denomOf blk / phiOf (maskSet blk m') := by
          rw [hLen]
          refine Finset.sum_le_sum fun m' _ => ?_
          split_ifs
          · exact rawLaneVal_le blk (denomOf blk) side wantPos k m'
          · exact Nat.zero_le _
      _ = (blk.map Prod.fst).prod := sum_denom_div_phiOf blk hnd h2
      _ < 2 ^ (L14 - 1) := hProd
  have hassem : ∀ wantPos : Bool,
      assemble14FromHi (denomOf (blk.drop 7)) wantPos getMobLo (blk.drop 7).reverse (L14 <<< 13) side k 1 true =
        packL L14 (2 ^ 14) (mobiusOver 14 (Finset.range 7) (rawLaneVal blk (denomOf blk) side wantPos k 1 true)) := by
    intro wantPos
    rw [assemble14FromHi_eq_packL (blk.take 7) hLoLen hLoNd hLo2 hLoProd
      (denomOf (blk.drop 7)) wantPos getMobLo capLim hget (blk.drop 7) (by rwa [hsplit]) hHi2
      (L14 <<< 13) (fun _ => hstrHi) side k 1 true hk Nat.zero_lt_one (by simp)]
    rw [hHiLen, show (128 * 2 ^ 7 : ℕ) = 2 ^ 14 by decide]
    exact packL_congr fun m hm => mobLoLane_eq_mobiusOver blk hLen side wantPos k m hm
  unfold evalAbs14
  dsimp only
  rw [hassem true, hassem false]
  unfold masksHi7_14
  rw [mobiusUpFast_precompMasksHi7 L14 hL14pos _ (fun m hm => lt_trans (hsum_bound true m hm) hhalf_lt),
      mobiusUpFast_precompMasksHi7 L14 hL14pos _ (fun m hm => lt_trans (hsum_bound false m hm) hhalf_lt)]
  have hg14 : g14 = packL L14 (2 ^ 14) (fun _ => 2 ^ (L14 - 1)) := by
    unfold g14
    rw [Nat.shiftLeft_eq, one_mul]
    exact repBits_eq_packL (2 ^ (L14 - 1)) L14 hhalf_lt 14
  have hp14_aux : ∀ L : ℕ, 2 ^ (L - 1) < 2 ^ L →
      repBits ((1 <<< (L - 1)) - 1) L 14 = packL L (2 ^ 14) (fun _ => 2 ^ (L - 1) - 1) := by
    intro L hlt
    rw [Nat.shiftLeft_eq, one_mul]
    exact repBits_eq_packL (2 ^ (L - 1) - 1) L (lt_of_le_of_lt (Nat.sub_le _ _) hlt) 14
  have hp14 : p14 = packL L14 (2 ^ 14) (fun _ => 2 ^ (L14 - 1) - 1) := hp14_aux L14 hhalf_lt
  rw [hg14, hp14, absDiffSWAR_sound L14 hL14ge2 (2 ^ 14) _ _ (hsum_bound true) (hsum_bound false)]
  refine packL_congr fun m _ => ?_
  unfold mobAbsLane
  rw [hLen]

lemma evalAbs7_eq_packL (blk : List (ℕ × ℕ)) (hLen : blk.length = 7)
    (hnd : (blk.map Prod.fst).Nodup) (h2 : ∀ x ∈ blk, 2 ≤ x.1)
    (hProd : (blk.map Prod.fst).prod < 2 ^ (L7 - 1))
    (side : Bool) (k : ℕ) :
    evalAbs7 (denomOf blk) blk.reverse side k =
      packL L7 (2 ^ 7) (mobAbsLane blk side k) := by
  have hL7pos : 0 < L7 := by decide
  have hL7ge2 : 2 ≤ L7 := by decide
  have hhalf_lt : 2 ^ (L7 - 1) < 2 ^ L7 := Nat.pow_lt_pow_right (by decide) (by decide)
  have hstr7 : L7 <<< 6 = L7 * 2 ^ (blk.length - 1) := by rw [hLen, Nat.shiftLeft_eq]
  have hsum_bound : ∀ (wantPos : Bool) (m : ℕ), m < 2 ^ 7 →
      mobiusFull 7 (rawLaneVal blk (denomOf blk) side wantPos k 1 true) m < 2 ^ (L7 - 1) := by
    intro wantPos m _
    unfold mobiusFull
    calc _ ≤ ∑ m' ∈ Finset.range (2 ^ blk.length), denomOf blk / phiOf (maskSet blk m') := by
          rw [hLen]
          refine Finset.sum_le_sum fun m' _ => ?_
          split_ifs
          · exact rawLaneVal_le blk (denomOf blk) side wantPos k m'
          · exact Nat.zero_le _
      _ = (blk.map Prod.fst).prod := sum_denom_div_phiOf blk hnd h2
      _ < 2 ^ (L7 - 1) := hProd
  unfold evalAbs7
  dsimp only
  rw [buildRawDirect_eq_packL L7 (denomOf blk) true blk hnd (L7 <<< 6) (fun _ => hstr7) side k 1 true,
      buildRawDirect_eq_packL L7 (denomOf blk) false blk hnd (L7 <<< 6) (fun _ => hstr7) side k 1 true,
      hLen]
  unfold masks7
  rw [mobiusUpFast_precompMasks L7 hL7pos 7 _ (fun m hm => lt_trans (hsum_bound true m hm) hhalf_lt),
      mobiusUpFast_precompMasks L7 hL7pos 7 _ (fun m hm => lt_trans (hsum_bound false m hm) hhalf_lt)]
  have hg7 : g7 = packL L7 (2 ^ 7) (fun _ => 2 ^ (L7 - 1)) := by
    unfold g7; rw [Nat.shiftLeft_eq, one_mul]; exact repBits_eq_packL (2 ^ (L7 - 1)) L7 hhalf_lt 7
  have hp7 : p7 = packL L7 (2 ^ 7) (fun _ => 2 ^ (L7 - 1) - 1) := by
    unfold p7; rw [Nat.shiftLeft_eq, one_mul]
    exact repBits_eq_packL (2 ^ (L7 - 1) - 1) L7 (lt_of_le_of_lt (Nat.sub_le _ _) hhalf_lt) 7
  rw [hg7, hp7, absDiffSWAR_sound L7 hL7ge2 (2 ^ 7) _ _ (hsum_bound true) (hsum_bound false)]
  refine packL_congr fun m _ => ?_
  unfold mobAbsLane
  rw [hLen]

/-! ## Section 3: Half-Weight Soundness & Kronecker Weight Packing -/

private lemma effInterpWeight_true_formula {σ : ℝ} {U : Finset ℕ} (hU : ∀ ℓ ∈ U, 3 ≤ ℓ) :
    effInterpWeight true σ U =
      ((∏ ℓ ∈ U, (ℓ - 2) : ℕ) : ℝ) ^ (1 - σ) *
      ((∏ ℓ ∈ U, (2 * ℓ - 3) : ℕ) : ℝ) ^ σ /
      ((∏ ℓ ∈ U, ℓ : ℕ) : ℝ) ^ σ := by
  have hphi_pos : (0 : ℝ) < (∏ ℓ ∈ U, ((ℓ : ℝ) - 1)) :=
    Finset.prod_pos fun ℓ hℓ => by
      have h3 : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hU ℓ hℓ
      linarith
  have hd_pos : (0 : ℝ) < (∏ ℓ ∈ U, (ℓ : ℝ)) :=
    Finset.prod_pos fun ℓ hℓ => by
      have h3 : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hU ℓ hℓ
      linarith
  have hcnt_eq : ((∏ ℓ ∈ U, (ℓ - 2) : ℕ) : ℝ) = ∏ ℓ ∈ U, ((ℓ : ℝ) - 2) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun ℓ hℓ => ?_
    rw [Nat.cast_sub (by have := hU ℓ hℓ; lia)]; norm_num
  have hsp_eq : ((∏ ℓ ∈ U, (2 * ℓ - 3) : ℕ) : ℝ) = ∏ ℓ ∈ U, (2 * (ℓ : ℝ) - 3) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun ℓ hℓ => ?_
    rw [Nat.cast_sub (by have := hU ℓ hℓ; lia)]; push_cast; ring
  have hcnt_nn : 0 ≤ ∏ ℓ ∈ U, ((ℓ : ℝ) - 2) := Finset.prod_nonneg fun ℓ hℓ => by
    have h3 : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hU ℓ hℓ
    linarith
  have hsp_nn : 0 ≤ ∏ ℓ ∈ U, (2 * (ℓ : ℝ) - 3) := Finset.prod_nonneg fun ℓ hℓ => by
    have h3 : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hU ℓ hℓ
    linarith
  rw [effInterpWeight_true_eq, primInterpWeight, primDiagFactor, primSpaceFactor,
    Finset.prod_div_distrib, Finset.prod_div_distrib, Finset.prod_mul_distrib,
    hcnt_eq, hsp_eq, Nat.cast_prod,
    Real.div_rpow hcnt_nn hphi_pos.le,
    Real.div_rpow hsp_nn (mul_nonneg hd_pos.le hphi_pos.le),
    Real.mul_rpow hd_pos.le hphi_pos.le]
  have hcomb : (∏ ℓ ∈ U, ((ℓ : ℝ) - 1)) ^ (1 - σ) * (∏ ℓ ∈ U, ((ℓ : ℝ) - 1)) ^ σ =
      ∏ ℓ ∈ U, ((ℓ : ℝ) - 1) := by
    rw [← Real.rpow_add hphi_pos, sub_add_cancel, Real.rpow_one]
  have h1 : (∏ ℓ ∈ U, ((ℓ : ℝ) - 1)) ^ (1 - σ) ≠ 0 := (Real.rpow_pos_of_pos hphi_pos _).ne'
  have h2 : (∏ ℓ ∈ U, ((ℓ : ℝ) - 1)) ^ σ ≠ 0 := (Real.rpow_pos_of_pos hphi_pos _).ne'
  have h3 : (∏ ℓ ∈ U, (ℓ : ℝ)) ^ σ ≠ 0 := (Real.rpow_pos_of_pos hd_pos _).ne'
  field_simp [h1, h2, h3]
  calc (∏ ℓ ∈ U, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ U, ((ℓ : ℝ) - 2)) ^ (1 - σ) *
        (∏ ℓ ∈ U, (2 * (ℓ : ℝ) - 3)) ^ σ
      = ((∏ ℓ ∈ U, ((ℓ : ℝ) - 1)) ^ (1 - σ) * (∏ ℓ ∈ U, ((ℓ : ℝ) - 1)) ^ σ) *
        (∏ ℓ ∈ U, ((ℓ : ℝ) - 2)) ^ (1 - σ) * (∏ ℓ ∈ U, (2 * (ℓ : ℝ) - 3)) ^ σ := by rw [hcomb]
    _ = _ := by ring

lemma effInterpWeight_union (prim : Bool) (σ : ℝ) {U₁ U₂ : Finset ℕ}
    (hdisj : Disjoint U₁ U₂) (h1 : ∀ ℓ ∈ U₁, 3 ≤ ℓ) (h2 : ∀ ℓ ∈ U₂, 3 ≤ ℓ) :
    effInterpWeight prim σ (U₁ ∪ U₂) = effInterpWeight prim σ U₁ * effInterpWeight prim σ U₂ := by
  cases prim with
  | false =>
    unfold effInterpWeight effDiagFactor effSpaceFactor
    simp only [Bool.false_eq_true, ↓reduceIte, Real.one_rpow, mul_one,
      Finset.prod_union hdisj, one_div, mul_inv]
    have hd1 : 0 ≤ (∏ ℓ ∈ U₁, (ℓ : ℝ))⁻¹ := inv_nonneg.mpr (Finset.prod_nonneg fun ℓ _ => Nat.cast_nonneg _)
    have hd2 : 0 ≤ (∏ ℓ ∈ U₂, (ℓ : ℝ))⁻¹ := inv_nonneg.mpr (Finset.prod_nonneg fun ℓ _ => Nat.cast_nonneg _)
    rw [Real.mul_rpow hd1 hd2]; ring
  | true =>
    unfold effInterpWeight effDiagFactor effSpaceFactor
    simp only [↓reduceIte]
    have hphi : ∏ ℓ ∈ U₁ ∪ U₂, ((ℓ : ℝ) - 1) = (∏ ℓ ∈ U₁, ((ℓ : ℝ) - 1)) * ∏ ℓ ∈ U₂, ((ℓ : ℝ) - 1) :=
      Finset.prod_union hdisj
    have hD : primDiagFactor (U₁ ∪ U₂) = primDiagFactor U₁ * primDiagFactor U₂ := by
      unfold primDiagFactor; exact Finset.prod_union hdisj
    have hS : primSpaceFactor (U₁ ∪ U₂) = primSpaceFactor U₁ * primSpaceFactor U₂ := by
      unfold primSpaceFactor; exact Finset.prod_union hdisj
    rw [hphi, hD, hS,
      Real.mul_rpow (primDiagFactor_nonneg h1) (primDiagFactor_nonneg h2),
      Real.mul_rpow (primSpaceFactor_nonneg h1) (primSpaceFactor_nonneg h2)]
    ring

lemma checkHalfWeight_sound (prim : Bool) (sn : ℕ) (hsn : sn ≤ 4) {U : Finset ℕ}
    (hU : ∀ ℓ ∈ U, 3 ≤ ℓ) (w : ℕ)
    (hchk : checkHalfWeight prim sn (∏ ℓ ∈ U, ℓ) (∏ ℓ ∈ U, (ℓ - 1))
      (∏ ℓ ∈ U, (ℓ - 2)) (∏ ℓ ∈ U, (2 * ℓ - 3)) w = true) :
    effInterpWeight prim ((sn : ℝ) / 4) U ≤ (w : ℝ) / (S_HALF : ℝ) := by
  set d := ∏ ℓ ∈ U, ℓ
  set phi := ∏ ℓ ∈ U, (ℓ - 1)
  set cnt := ∏ ℓ ∈ U, (ℓ - 2)
  set sp := ∏ ℓ ∈ U, (2 * ℓ - 3)
  have hS_pos : (0 : ℝ) < (S_HALF : ℝ) := by unfold S_HALF; norm_num
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    exact Nat.cast_pos.mpr (Finset.prod_pos fun ℓ hℓ => by have := hU ℓ hℓ; lia)
  have hphi_eq : (phi : ℝ) = ∏ ℓ ∈ U, ((ℓ : ℝ) - 1) := by
    dsimp only [phi]; rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun ℓ hℓ => ?_
    rw [Nat.cast_sub (by have := hU ℓ hℓ; lia)]; norm_num
  have hd_eq : (d : ℝ) = ∏ ℓ ∈ U, (ℓ : ℝ) := by dsimp only [d]; rw [Nat.cast_prod]
  have h4ne : (4 : ℕ) ≠ 0 := by decide
  have h2ne : (2 : ℕ) ≠ 0 := by decide
  cases prim with
  | false =>
    rw [effInterpWeight_false_eq, ← hphi_eq, ← hd_eq, Real.rpow_neg hd_pos.le, ← div_eq_mul_inv]
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hd_pos _) hS_pos]
    match sn, hsn with
    | 0, _ =>
      simp only [checkHalfWeight, Bool.not_false, ↓reduceIte, beq_self_eq_true, Nat.ble_eq] at hchk
      have hR : (S_HALF : ℝ) * (phi : ℝ) ≤ (w : ℝ) := by exact_mod_cast hchk
      simp only [Nat.cast_zero, zero_div, Real.rpow_zero, mul_one]; linarith
    | 4, _ =>
      simp only [checkHalfWeight, Bool.not_false, ↓reduceIte, beq_self_eq_true, Nat.ble_eq,
        show (4 == 0) = false by decide, Bool.false_eq_true] at hchk
      have hR : (S_HALF : ℝ) * (phi : ℝ) ≤ (w : ℝ) * (d : ℝ) := by exact_mod_cast hchk
      simp only [Nat.cast_ofNat, div_self (by norm_num : (4 : ℝ) ≠ 0), Real.rpow_one]; linarith
    | 2, _ =>
      simp only [checkHalfWeight, Bool.not_false, ↓reduceIte, beq_self_eq_true, Nat.ble_eq,
        show (2 == 0) = false by decide, show (2 == 4) = false by decide, Bool.false_eq_true] at hchk
      have hR : ((S_HALF : ℝ) * (phi : ℝ)) ^ 2 ≤ (w : ℝ) ^ 2 * (d : ℝ) := by
        have : (S_HALF * phi) * (S_HALF * phi) ≤ w * w * d := hchk
        have h' : ((S_HALF : ℝ) * (phi : ℝ)) * ((S_HALF : ℝ) * (phi : ℝ)) ≤ (w : ℝ) * (w : ℝ) * (d : ℝ) := by
          exact_mod_cast this
        linarith [sq ((S_HALF : ℝ) * (phi : ℝ)), sq (w : ℝ)]
      have hpow : (((d : ℝ) ^ ((2 : ℝ) / 4)) ^ (2 : ℕ)) = (d : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; norm_num
      simp only [Nat.cast_ofNat]
      rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) h2ne, mul_pow, mul_pow, hpow]
      have hl : (phi : ℝ) ^ 2 * (S_HALF : ℝ) ^ 2 = ((S_HALF : ℝ) * (phi : ℝ)) ^ 2 := by ring
      simpa [hl] using hR
    | 1, _ =>
      simp only [checkHalfWeight, Bool.not_false, ↓reduceIte, beq_self_eq_true, Nat.ble_eq,
        show (1 == 0) = false by decide, show (1 == 4) = false by decide,
        show (1 == 2) = false by decide, Bool.false_eq_true] at hchk
      have hR : ((S_HALF : ℝ) * (phi : ℝ)) ^ 4 ≤ (w : ℝ) ^ 4 * (d : ℝ) := by
        have h' : ((S_HALF : ℝ) * (phi : ℝ) * ((S_HALF : ℝ) * (phi : ℝ))) *
            ((S_HALF : ℝ) * (phi : ℝ) * ((S_HALF : ℝ) * (phi : ℝ))) ≤
            ((w : ℝ) * (w : ℝ)) * ((w : ℝ) * (w : ℝ)) * (d : ℝ) := by exact_mod_cast hchk
        linarith
      have hpow : (((d : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ)) = (d : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; norm_num
      simp only [Nat.cast_one]
      rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) h4ne, mul_pow, mul_pow, hpow]
      have hl : (phi : ℝ) ^ 4 * (S_HALF : ℝ) ^ 4 = ((S_HALF : ℝ) * (phi : ℝ)) ^ 4 := by ring
      simpa [hl] using hR
    | 3, _ =>
      simp only [checkHalfWeight, Bool.not_false, ↓reduceIte, Nat.ble_eq,
        show (3 == 0) = false by decide, show (3 == 4) = false by decide,
        show (3 == 2) = false by decide, show (3 == 1) = false by decide, Bool.false_eq_true] at hchk
      have hR : ((S_HALF : ℝ) * (phi : ℝ)) ^ 4 ≤ (w : ℝ) ^ 4 * (d : ℝ) ^ 3 := by
        have h' : ((S_HALF : ℝ) * (phi : ℝ) * ((S_HALF : ℝ) * (phi : ℝ))) *
            ((S_HALF : ℝ) * (phi : ℝ) * ((S_HALF : ℝ) * (phi : ℝ))) ≤
            ((w : ℝ) * (w : ℝ)) * ((w : ℝ) * (w : ℝ)) * ((d : ℝ) * (d : ℝ) * (d : ℝ)) := by exact_mod_cast hchk
        linarith
      have hpow : (((d : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ)) = (d : ℝ) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; norm_num
      simp only [Nat.cast_ofNat]
      rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) h4ne, mul_pow, mul_pow, hpow]
      have hl : (phi : ℝ) ^ 4 * (S_HALF : ℝ) ^ 4 = ((S_HALF : ℝ) * (phi : ℝ)) ^ 4 := by ring
      simpa [hl] using hR
    | _ + 5, h => lia
  | true =>
    rw [effInterpWeight_true_formula hU]
    change (cnt : ℝ) ^ (1 - (sn : ℝ) / 4) * (sp : ℝ) ^ ((sn : ℝ) / 4) / (d : ℝ) ^ ((sn : ℝ) / 4) ≤
      (w : ℝ) / (S_HALF : ℝ)
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hd_pos _) hS_pos]
    match sn, hsn with
    | 0, _ =>
      simp only [checkHalfWeight, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Nat.ble_eq] at hchk
      have hR : (S_HALF : ℝ) * (cnt : ℝ) ≤ (w : ℝ) := by exact_mod_cast hchk
      simp only [Nat.cast_zero, zero_div, sub_zero, Real.rpow_one, Real.rpow_zero, mul_one]; linarith
    | 4, _ =>
      simp only [checkHalfWeight, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Nat.ble_eq,
        show (4 == 0) = false by decide] at hchk
      have hR : (S_HALF : ℝ) * (sp : ℝ) ≤ (w : ℝ) * (d : ℝ) := by exact_mod_cast hchk
      simp only [Nat.cast_ofNat, div_self (by norm_num : (4 : ℝ) ≠ 0), sub_self, Real.rpow_zero,
        Real.rpow_one, one_mul]; linarith
    | 2, _ =>
      simp only [checkHalfWeight, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Nat.ble_eq,
        show (2 == 0) = false by decide, show (2 == 4) = false by decide] at hchk
      have hR : (S_HALF : ℝ) ^ 2 * (cnt : ℝ) * (sp : ℝ) ≤ (w : ℝ) ^ 2 * (d : ℝ) := by
        have h' : (S_HALF : ℝ) * (S_HALF : ℝ) * (cnt : ℝ) * (sp : ℝ) ≤ (w : ℝ) * (w : ℝ) * (d : ℝ) := by
          exact_mod_cast hchk
        linarith [sq (S_HALF : ℝ), sq (w : ℝ)]
      have h1 : (((cnt : ℝ) ^ (1 - (2 : ℝ) / 4)) ^ (2 : ℕ)) = (cnt : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
      have h2 : (((sp : ℝ) ^ ((2 : ℝ) / 4)) ^ (2 : ℕ)) = (sp : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
      have h3 : (((d : ℝ) ^ ((2 : ℝ) / 4)) ^ (2 : ℕ)) = (d : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; norm_num
      simp only [Nat.cast_ofNat]
      rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) h2ne, mul_pow, mul_pow, mul_pow,
        h1, h2, h3]
      have hl : (cnt : ℝ) * (sp : ℝ) * (S_HALF : ℝ) ^ 2 = (S_HALF : ℝ) ^ 2 * (cnt : ℝ) * (sp : ℝ) := by ring
      linarith
    | 1, _ =>
      simp only [checkHalfWeight, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Nat.ble_eq,
        show (1 == 0) = false by decide, show (1 == 4) = false by decide,
        show (1 == 2) = false by decide] at hchk
      have hR : (S_HALF : ℝ) ^ 4 * (cnt : ℝ) ^ 3 * (sp : ℝ) ≤ (w : ℝ) ^ 4 * (d : ℝ) := by
        have h' : ((S_HALF : ℝ) * (S_HALF : ℝ)) * ((S_HALF : ℝ) * (S_HALF : ℝ)) *
            (cnt : ℝ) * (cnt : ℝ) * (cnt : ℝ) * (sp : ℝ) ≤
            ((w : ℝ) * (w : ℝ)) * ((w : ℝ) * (w : ℝ)) * (d : ℝ) := by exact_mod_cast hchk
        linarith
      have h1 : (((cnt : ℝ) ^ (1 - (1 : ℝ) / 4)) ^ (4 : ℕ)) = (cnt : ℝ) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
      have h2 : (((sp : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ)) = (sp : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
      have h3 : (((d : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ)) = (d : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; norm_num
      simp only [Nat.cast_one]
      rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) h4ne, mul_pow, mul_pow, mul_pow,
        h1, h2, h3]
      have hl : (cnt : ℝ) ^ 3 * (sp : ℝ) * (S_HALF : ℝ) ^ 4 = (S_HALF : ℝ) ^ 4 * (cnt : ℝ) ^ 3 * (sp : ℝ) := by ring
      linarith
    | 3, _ =>
      simp only [checkHalfWeight, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.ble_eq,
        show (3 == 0) = false by decide, show (3 == 4) = false by decide,
        show (3 == 2) = false by decide, show (3 == 1) = false by decide] at hchk
      have hR : (S_HALF : ℝ) ^ 4 * (cnt : ℝ) * (sp : ℝ) ^ 3 ≤ (w : ℝ) ^ 4 * (d : ℝ) ^ 3 := by
        have h' : ((S_HALF : ℝ) * (S_HALF : ℝ)) * ((S_HALF : ℝ) * (S_HALF : ℝ)) *
            (cnt : ℝ) * (sp : ℝ) * (sp : ℝ) * (sp : ℝ) ≤
            ((w : ℝ) * (w : ℝ)) * ((w : ℝ) * (w : ℝ)) * ((d : ℝ) * (d : ℝ) * (d : ℝ)) := by
          exact_mod_cast hchk
        linarith
      have h1 : (((cnt : ℝ) ^ (1 - (3 : ℝ) / 4)) ^ (4 : ℕ)) = (cnt : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
      have h2 : (((sp : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ)) = (sp : ℝ) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
      have h3 : (((d : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ)) = (d : ℝ) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; norm_num
      simp only [Nat.cast_ofNat]
      rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) h4ne, mul_pow, mul_pow, mul_pow,
        h1, h2, h3]
      have hl : (cnt : ℝ) * (sp : ℝ) ^ 3 * (S_HALF : ℝ) ^ 4 = (S_HALF : ℝ) ^ 4 * (cnt : ℝ) * (sp : ℝ) ^ 3 := by ring
      linarith
    | _ + 5, h => lia

lemma checkHalfWeightListGo_spec (prim : Bool) (sn maxW : ℕ) :
    ∀ (blk : List (ℕ × ℕ)), (blk.map Prod.fst).Nodup →
      ∀ (d0 phi0 cnt0 sp0 : ℕ) (ws : List ℕ),
        (checkHalfWeightListGo prim sn maxW blk.reverse d0 phi0 cnt0 sp0 ws).1 = true →
        2 ^ blk.length ≤ ws.length ∧
        (checkHalfWeightListGo prim sn maxW blk.reverse d0 phi0 cnt0 sp0 ws).2 = ws.drop (2 ^ blk.length) ∧
        ∀ m < 2 ^ blk.length,
          let U := maskSet blk m
          checkHalfWeight prim sn
            (d0 * ∏ p ∈ U, p) (phi0 * ∏ p ∈ U, (p - 1))
            (cnt0 * ∏ p ∈ U, (p - 2)) (sp0 * ∏ p ∈ U, (2 * p - 3))
            (ws.getD m 0) = true ∧
          ws.getD m 0 ≤ maxW := by
  intro blk
  induction blk using List.reverseRecOn with
  | nil =>
    intro _ d0 phi0 cnt0 sp0 ws h
    cases ws with
    | nil => simp [checkHalfWeightListGo] at h
    | cons w rest =>
      simp only [List.reverse_nil, checkHalfWeightListGo, Bool.and_eq_true, Nat.ble_eq] at h
      refine ⟨by simp, by simp [checkHalfWeightListGo], fun m hm => ?_⟩
      have hm0 : m = 0 := by simp at hm; exact hm
      subst hm0
      simpa [maskSet] using h
  | append_singleton bs item ih =>
    rcases item with ⟨q, cost⟩
    intro hnd d0 phi0 cnt0 sp0 ws h
    have hnd_bs : (bs.map Prod.fst).Nodup := by
      rw [List.map_append, List.nodup_append] at hnd; exact hnd.1
    have hq_not : q ∉ (bs.map Prod.fst) := by
      rw [List.map_append, List.nodup_append] at hnd
      intro hmem; exact hnd.2.2 q hmem q List.mem_cons_self rfl
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append] at h ⊢
    simp only [checkHalfWeightListGo] at h ⊢
    set r0 := checkHalfWeightListGo prim sn maxW bs.reverse d0 phi0 cnt0 sp0 ws
    cases hr0 : r0.1
    · rw [hr0] at h; simp at h
    · rw [hr0] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨hlen0, hdrop0, hspec0⟩ := ih hnd_bs d0 phi0 cnt0 sp0 ws hr0
      obtain ⟨hlen1, hdrop1, hspec1⟩ := ih hnd_bs (d0 * q) (phi0 * (q - 1)) (cnt0 * (q - 2))
        (sp0 * (2 * q - 3)) r0.2 h
      rw [hdrop0, List.length_drop] at hlen1
      rw [hdrop0, List.drop_drop] at hdrop1
      have hlen_tot : 2 ^ (bs ++ [(q, cost)]).length = 2 ^ bs.length + 2 ^ bs.length := by
        simp [pow_succ', two_mul]
      refine ⟨by rw [hlen_tot]; lia, by rw [hlen_tot, hdrop0, hdrop1], fun m hm => ?_⟩
      by_cases hmlo : m < 2 ^ bs.length
      · rw [maskSet_snoc_lo bs q cost m hmlo]
        exact hspec0 m hmlo
      · set m' := m - 2 ^ bs.length
        have hm'_lt : m' < 2 ^ bs.length := by rw [hlen_tot] at hm; lia
        have hm_eq : m = 2 ^ bs.length + m' := by lia
        rw [hm_eq, maskSet_snoc_hi bs q cost m' hm'_lt]
        have hqn : q ∉ maskSet bs m' := fun h =>
          hq_not (List.mem_toFinset.mp (maskSet_subset bs m' h))
        have h1 := hspec1 m' hm'_lt
        rw [hdrop0, List.getD_eq_getElem _ _ (by rw [List.length_drop]; lia),
          List.getElem_drop, ← List.getD_eq_getElem _ _ (by lia)] at h1
        rw [Finset.prod_insert hqn, Finset.prod_insert hqn, Finset.prod_insert hqn, Finset.prod_insert hqn]
        have e1 : d0 * (q * ∏ p ∈ maskSet bs m', p) = d0 * q * ∏ p ∈ maskSet bs m', p := by ring
        have e2 : phi0 * ((q - 1) * ∏ p ∈ maskSet bs m', (p - 1)) = phi0 * (q - 1) * ∏ p ∈ maskSet bs m', (p - 1) := by ring
        have e3 : cnt0 * ((q - 2) * ∏ p ∈ maskSet bs m', (p - 2)) = cnt0 * (q - 2) * ∏ p ∈ maskSet bs m', (p - 2) := by ring
        have e4 : sp0 * ((2 * q - 3) * ∏ p ∈ maskSet bs m', (2 * p - 3)) = sp0 * (2 * q - 3) * ∏ p ∈ maskSet bs m', (2 * p - 3) := by ring
        rw [e1, e2, e3, e4]
        exact h1

lemma checkHalfWeightList_spec (prim : Bool) (sn maxW : ℕ) (hsn : sn ≤ 4)
    (blk : List (ℕ × ℕ)) (hnd : (blk.map Prod.fst).Nodup) (h3 : ∀ x ∈ blk, 3 ≤ x.1)
    (ws : List ℕ) (hchk : checkHalfWeightList prim sn maxW blk ws = true) :
    ws.length = 2 ^ blk.length ∧
    ∀ m < 2 ^ blk.length,
      effInterpWeight prim ((sn : ℝ) / 4) (maskSet blk m) ≤ (ws.getD m 0 : ℝ) / (S_HALF : ℝ) ∧
      ws.getD m 0 ≤ maxW := by
  unfold checkHalfWeightList at hchk
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hchk
  obtain ⟨hlen, hdrop, hspec⟩ := checkHalfWeightListGo_spec prim sn maxW blk hnd 1 1 1 1 ws hchk.1
  have hlen_eq : ws.length = 2 ^ blk.length := by
    have hnil : ws.drop (2 ^ blk.length) = [] := hdrop ▸ hchk.2
    have h0 := congrArg List.length hnil
    simp only [List.length_drop, List.length_nil] at h0
    lia
  refine ⟨hlen_eq, fun m hm => ?_⟩
  obtain ⟨hw_ok, hw_le⟩ := hspec m hm
  simp only [one_mul] at hw_ok
  have hU3 : ∀ ℓ ∈ maskSet blk m, 3 ≤ ℓ := fun ℓ hℓ => by
    rcases List.mem_map.mp (List.mem_toFinset.mp (maskSet_subset blk m hℓ)) with ⟨x, hx, rfl⟩
    exact h3 x hx
  exact ⟨checkHalfWeight_sound prim sn hsn hU3 (ws.getD m 0) hw_ok, hw_le⟩

lemma packHalfRevGo_spec (stride : ℕ) :
    ∀ (blk : List (ℕ × ℕ)) (curStride : ℕ),
      (blk ≠ [] → curStride = stride * 2 ^ (blk.length - 1)) →
      ∀ (dg : ℕ) (ws : List ℕ), 2 ^ blk.length ≤ ws.length →
        packHalfRevGo blk.reverse curStride dg ws =
          (packL stride (2 ^ blk.length) (fun i => ws.getD (2 ^ blk.length - 1 - i) 0),
           packL stride (2 ^ blk.length) (fun i => ws.getD (2 ^ blk.length - 1 - i) 0 *
             (dg + maskDeg blk (2 ^ blk.length - 1 - i))),
           ws.drop (2 ^ blk.length)) := by
  intro blk
  induction blk using List.reverseRecOn with
  | nil =>
    intro curStride _ dg ws hlen
    cases ws with
    | nil => simp at hlen
    | cons w rest =>
      simp [packHalfRevGo, packL, maskDeg]
  | append_singleton bs item ih =>
    rcases item with ⟨q, cost⟩
    intro curStride hstride dg ws hlen
    have hstr_eq : curStride = stride * 2 ^ bs.length := by
      have hne : bs ++ [(q, cost)] ≠ [] := by simp
      simpa using hstride hne
    have hhalf : bs ≠ [] → curStride / 2 = stride * 2 ^ (bs.length - 1) := by
      intro hbs
      have hl : 1 ≤ bs.length := List.length_pos_of_ne_nil hbs
      rw [hstr_eq]
      have hpow : 2 ^ bs.length = 2 ^ (bs.length - 1) * 2 := by
        rw [← pow_succ]; congr 1; lia
      rw [hpow, ← mul_assoc, Nat.mul_div_cancel _ (by decide)]
    set M := 2 ^ bs.length
    have hM2 : 2 ^ (bs ++ [(q, cost)]).length = M + M := by
      simp [M, pow_succ', two_mul]
    rw [hM2] at hlen ⊢
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
    simp only [packHalfRevGo]
    rw [ih (curStride / 2) hhalf dg ws (by lia)]
    dsimp only
    rw [ih (curStride / 2) hhalf (dg + cost) (ws.drop M) (by rw [List.length_drop]; lia)]
    dsimp only
    rw [List.drop_drop, hstr_eq, mul_comm stride M]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · dsimp only
      rw [packL_split stride M]
      congr 1
      · refine packL_congr fun i hi => ?_
        rw [List.getD_eq_getElem _ _ (by rw [List.length_drop]; lia),
          List.getElem_drop, ← List.getD_eq_getElem _ _ (by lia)]
        congr 1; lia
      · congr 1
        refine packL_congr fun i hi => ?_
        congr 1; lia
    · dsimp only
      rw [packL_split stride M]
      congr 1
      · refine packL_congr fun i hi => ?_
        rw [List.getD_eq_getElem _ _ (by rw [List.length_drop]; lia),
          List.getElem_drop, ← List.getD_eq_getElem _ _ (by lia)]
        have hidx : M + (M - 1 - i) = M + M - 1 - i := by lia
        rw [hidx, ← hidx, maskDeg_snoc_hi bs q cost (M - 1 - i) (by lia)]
        ring
      · congr 1
        refine packL_congr fun i hi => ?_
        have hidx : M + M - 1 - (M + i) = M - 1 - i := by lia
        rw [hidx, maskDeg_snoc_lo bs q cost (M - 1 - i) (by lia)]

lemma packHalfRev_eq (stride : ℕ) (blk : List (ℕ × ℕ)) (ws : List ℕ) (hlen : 2 ^ blk.length ≤ ws.length) :
    packHalfRev stride blk ws =
      (packL stride (2 ^ blk.length) (fun i => ws.getD (2 ^ blk.length - 1 - i) 0),
       packL stride (2 ^ blk.length) (fun i => ws.getD (2 ^ blk.length - 1 - i) 0 *
         maskDeg blk (2 ^ blk.length - 1 - i))) := by
  unfold packHalfRev
  dsimp only
  rw [packHalfRevGo_spec stride blk (stride <<< (blk.length - 1))
    (fun _ => Nat.shiftLeft_eq _ _) 0 ws hlen]
  simp only [Nat.zero_add]

lemma buildFull14FromLists_eq (L : ℕ) (blk : List (ℕ × ℕ)) (hLen : blk.length = 14)
    (wLo wHi : List ℕ) (hLo : wLo.length = 128) (hHi : wHi.length = 128) :
    buildFull14FromLists L blk wLo wHi =
      (packL L (2 ^ 14) (fun i =>
        let m := 2 ^ 14 - 1 - i
        wLo.getD (m % 128) 0 * wHi.getD (m / 128) 0),
       packL L (2 ^ 14) (fun i =>
        let m := 2 ^ 14 - 1 - i
        wLo.getD (m % 128) 0 * wHi.getD (m / 128) 0 * maskDeg blk m)) := by
  have hTakeLen : (blk.take 7).length = 7 := by simp [hLen]
  have hDropLen : (blk.drop 7).length = 7 := by simp [hLen]
  have hsplit : blk.take 7 ++ blk.drop 7 = blk := List.take_append_drop 7 blk
  unfold buildFull14FromLists
  dsimp only
  rw [packHalfRev_eq L (blk.take 7) wLo (by rw [hTakeLen, hLo]; decide),
      packHalfRev_eq (L * 128) (blk.drop 7) wHi (by rw [hDropLen, hHi]; decide)]
  simp only [hTakeLen, hDropLen]
  have h128 : 2 ^ 7 = 128 := by decide
  have h16384 : 128 * 128 = 2 ^ 14 := by decide
  rw [h128]
  have hidx_mod : ∀ i < 2 ^ 14, 127 - i % 128 = (2 ^ 14 - 1 - i) % 128 := by
    intro i hi
    have hdm := Nat.div_add_mod i 128
    have hmlt := Nat.mod_lt i (by decide : 0 < 128)
    have hq : i / 128 < 128 := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by lia)
    have hrew : 2 ^ 14 - 1 - i = 128 * (127 - i / 128) + (127 - i % 128) := by lia
    have hlt : 127 - i % 128 < 128 := by lia
    rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  have hidx_div : ∀ i < 2 ^ 14, 127 - i / 128 = (2 ^ 14 - 1 - i) / 128 := by
    intro i hi
    have hdm := Nat.div_add_mod i 128
    have hmlt := Nat.mod_lt i (by decide : 0 < 128)
    have hq : i / 128 < 128 := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by lia)
    have hrew : 2 ^ 14 - 1 - i = 128 * (127 - i / 128) + (127 - i % 128) := by lia
    have hlt : 127 - i % 128 < 128 := by lia
    rw [hrew, Nat.mul_add_div (by decide : 0 < 128), Nat.div_eq_of_lt hlt, Nat.add_zero]
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [packL_kronecker L 128 128 (by decide), h16384]
    refine packL_congr fun i hi => ?_
    simp only [show 128 - 1 = 127 by decide, hidx_mod i hi, hidx_div i hi]
  · dsimp only
    rw [packL_kronecker L 128 128 (by decide), packL_kronecker L 128 128 (by decide),
      h16384, packL_add]
    refine packL_congr fun i hi => ?_
    simp only [show 128 - 1 = 127 by decide, hidx_mod i hi, hidx_div i hi]
    have hdeg : maskDeg (blk.take 7) ((2 ^ 14 - 1 - i) % 128) +
        maskDeg (blk.drop 7) ((2 ^ 14 - 1 - i) / 128) = maskDeg blk (2 ^ 14 - 1 - i) := by
      have h := maskDeg_append (blk.take 7) (blk.drop 7) (2 ^ 14 - 1 - i)
      rw [hsplit, hTakeLen, h128] at h
      exact h.symm
    rw [← hdeg]
    ring

/-! ## Section 4: `checkNatLeSwSci`, `checkPrincLo`, and Step Soundness -/

lemma checkNatLeSwSci_sound {num denomS : ℕ} {ref : SwSci18}
    (hden : 0 < denomS) (hchk : checkNatLeSwSci num denomS ref = true) :
    SwSci18.MemUpper ((num : ℝ) / (denomS : ℝ)) ref := by
  have hdenR : (0 : ℝ) < (denomS : ℝ) := Nat.cast_pos.mpr hden
  unfold checkNatLeSwSci at hchk
  by_cases hnum : num = 0
  · subst hnum
    simp only [beq_self_eq_true, ↓reduceIte, bleInt_eq, decide_eq_true_eq] at hchk
    refine ⟨hchk, ?_⟩
    simp only [Nat.cast_zero, zero_div]
    exact SwSci18.val_nonneg hchk
  · have hnumB : (num == 0) = false := beq_false_of_ne hnum
    simp only [hnumB, Bool.false_eq_true, ↓reduceIte] at hchk
    by_cases hmant : ref.mant ≤ 0
    · have hmb : bleInt ref.mant 0 = true := by rw [bleInt_eq]; exact decide_eq_true hmant
      rw [hmb] at hchk; simp at hchk
    · have hmant_pos : 0 < ref.mant := by lia
      have hmb : bleInt ref.mant 0 = false := by rw [bleInt_eq]; exact decide_eq_false hmant
      simp only [hmb, Bool.false_eq_true, ↓reduceIte] at hchk
      have hrm : (ref.mant.toNat : ℝ) = (ref.mant : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hmant_pos.le
      refine ⟨hmant_pos.le, ?_⟩
      unfold SwSci18.val
      by_cases hexp : 0 ≤ ref.exp10
      · have heb : bleInt 0 ref.exp10 = true := by rw [bleInt_eq]; exact decide_eq_true hexp
        simp only [heb, ↓reduceIte, Nat.ble_eq] at hchk
        have hR : (num : ℝ) ≤ (ref.mant.toNat : ℝ) * (10 : ℝ) ^ ref.exp10.toNat * (denomS : ℝ) := by
          exact_mod_cast hchk
        rw [hrm, ← zpow_natCast, Int.toNat_of_nonneg hexp] at hR
        exact (div_le_iff₀ hdenR).mpr hR
      · have heb : bleInt 0 ref.exp10 = false := by rw [bleInt_eq]; exact decide_eq_false hexp
        simp only [heb, Bool.false_eq_true, ↓reduceIte, Nat.ble_eq] at hchk
        have hR : (num : ℝ) * (10 : ℝ) ^ (-ref.exp10).toNat ≤ (ref.mant.toNat : ℝ) * (denomS : ℝ) := by
          exact_mod_cast hchk
        have hpow_pos : (0 : ℝ) < (10 : ℝ) ^ (-ref.exp10).toNat := by positivity
        have hexp_eq : (10 : ℝ) ^ ref.exp10 = ((10 : ℝ) ^ (-ref.exp10).toNat)⁻¹ := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (by lia), zpow_neg, inv_inv]
        rw [hrm] at hR
        rw [hexp_eq, ← div_eq_mul_inv, div_le_div_iff₀ hdenR hpow_pos]
        exact hR

lemma checkPrincLo_sound {denom sg0 : ℕ} {p0 : ℤ} (hden : 0 < denom)
    (hchk : checkPrincLo denom sg0 p0 = true) :
    0 ≤ p0 ∧ (p0 : ℝ) / (SW18 : ℝ) ≤ (sg0 : ℝ) / (denom : ℝ) := by
  unfold checkPrincLo at hchk
  simp only [Bool.and_eq_true, bleInt_eq, decide_eq_true_eq, Nat.ble_eq] at hchk
  refine ⟨hchk.1, ?_⟩
  have hdenR : (0 : ℝ) < (denom : ℝ) := Nat.cast_pos.mpr hden
  have hR : (p0.toNat : ℝ) * (denom : ℝ) ≤ (sg0 : ℝ) * (1000000000000000000 : ℝ) := by
    exact_mod_cast hchk.2
  have hp0 : (p0.toNat : ℝ) = (p0 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hchk.1
  rw [hp0] at hR
  rw [div_le_div_iff₀ SW18_real_pos hdenR]
  simpa [SW18] using hR

/-- Extract component `sn ∈ 0..4` from `PackedW5`. -/
def pwAt (pw : PackedW5) : ℕ → ℕ × ℕ
  | 0 => pw.w0 | 1 => pw.w1 | 2 => pw.w2 | 3 => pw.w3 | _ => pw.w4

/-- Extract component `sn ∈ 0..4` from five row entries. -/
def rowAt5 (r0 r1 r2 r3 r4 : SwSci18 × SwSci18) : ℕ → SwSci18 × SwSci18
  | 0 => r0 | 1 => r1 | 2 => r2 | 3 => r3 | _ => r4

lemma checkCap5_extract {sh lm denomS ab : ℕ} {pw : PackedW5}
    {r0 r1 r2 r3 r4 : SwSci18 × SwSci18}
    (h : checkCap5 sh lm denomS ab pw r0 r1 r2 r3 r4 = true)
    (sn : ℕ) (hsn : sn ≤ 4) :
    checkNatLeSwSci (dotSWAR sh lm ab (pwAt pw sn).1) denomS (rowAt5 r0 r1 r2 r3 r4 sn).1 = true ∧
    checkNatLeSwSci (dotSWAR sh lm ab (pwAt pw sn).2) denomS (rowAt5 r0 r1 r2 r3 r4 sn).2 = true := by
  unfold checkCap5 at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0m, h0d⟩, h1m⟩, h1d⟩, h2m⟩, h2d⟩, h3m⟩, h3d⟩, h4m⟩, h4d⟩
  match sn, hsn with
  | 0, _ => exact ⟨h0m, h0d⟩
  | 1, _ => exact ⟨h1m, h1d⟩
  | 2, _ => exact ⟨h2m, h2d⟩
  | 3, _ => exact ⟨h3m, h3d⟩
  | 4, _ => exact ⟨h4m, h4d⟩
  | _ + 5, h => lia

lemma fullConductorSum_le_dot14
    (blk : List (ℕ × ℕ)) (hLen : blk.length = 14)
    (hnd : (blk.map Prod.fst).Nodup) (hpr : ∀ x ∈ blk, x.1.Prime ∧ 3 ≤ x.1)
    (hProd : (blk.map Prod.fst).prod < 2 ^ 60)
    (hSumC : (blk.map Prod.snd).sum < 2 ^ 10)
    (prim : Bool) (sn : ℕ) (hsn : sn ≤ 4)
    (wLo wHi : List ℕ)
    (hwLo : checkHalfWeightList prim sn MAX_HALF_W (blk.take 7) wLo = true)
    (hwHi : checkHalfWeightList prim sn MAX_HALF_W (blk.drop 7) wHi = true)
    (side : Bool) (k : ℕ) :
    let E_h := (blk.map Prod.fst).toFinset
    let coeff := fun D => rosserSubsetWeight side k blk.reverse D / (Nat.totient (∏ ℓ ∈ D, ℓ) : ℝ)
    let ab := packL L14 (2 ^ 14) (mobAbsLane blk side k)
    let pw := buildFull14FromLists L14 blk wLo wHi
    let denomS := denomOf blk * S_HALF * S_HALF
    fullConductorSum (upperConductorCoeff coeff E_h) (effInterpWeight prim ((sn : ℝ) / 4)) E_h ≤
      (dotSWAR sh14 lm14 ab pw.1 : ℝ) / (denomS : ℝ) ∧
    fullConductorSum (upperConductorCoeff coeff E_h)
      (fun U => effInterpWeight prim ((sn : ℝ) / 4) U * headDegOf blk U) E_h ≤
      (dotSWAR sh14 lm14 ab pw.2 : ℝ) / (denomS : ℝ) := by
  dsimp only
  have h2 : ∀ x ∈ blk, 2 ≤ x.1 := fun x hx => (hpr x hx).1.two_le
  have h3 : ∀ x ∈ blk, 3 ≤ x.1 := fun x hx => (hpr x hx).2
  have hsplit : blk.take 7 ++ blk.drop 7 = blk := List.take_append_drop 7 blk
  have hLoLen : (blk.take 7).length = 7 := by simp [hLen]
  have hHiLen : (blk.drop 7).length = 7 := by simp [hLen]
  have hnd_split : ((blk.take 7).map Prod.fst).Nodup ∧ ((blk.drop 7).map Prod.fst).Nodup ∧
      Disjoint ((blk.take 7).map Prod.fst).toFinset ((blk.drop 7).map Prod.fst).toFinset := by
    have h := hnd
    rw [← hsplit, List.map_append, List.nodup_append] at h
    refine ⟨h.1, h.2.1, Finset.disjoint_left.mpr fun p hp1 hp2 => ?_⟩
    exact h.2.2 p (List.mem_toFinset.mp hp1) p (List.mem_toFinset.mp hp2) rfl
  obtain ⟨hLoWLen, hLoWSpec⟩ := checkHalfWeightList_spec prim sn MAX_HALF_W hsn (blk.take 7)
    hnd_split.1 (fun x hx => h3 x (List.mem_of_mem_take hx)) wLo hwLo
  obtain ⟨hHiWLen, hHiWSpec⟩ := checkHalfWeightList_spec prim sn MAX_HALF_W hsn (blk.drop 7)
    hnd_split.2.1 (fun x hx => h3 x (List.mem_of_mem_drop hx)) wHi hwHi
  rw [hLoLen] at hLoWLen; rw [hHiLen] at hHiWLen
  have h128 : (2 ^ 7 : ℕ) = 128 := by decide
  rw [h128] at hLoWLen hHiWLen
  rw [buildFull14FromLists_eq L14 blk hLen wLo wHi hLoWLen hHiWLen]
  have hL14pos : 0 < L14 := by decide
  have hNpos : 0 < 2 ^ 14 := by decide
  have hMa : ∀ i < 2 ^ 14, mobAbsLane blk side k i ≤ 2 ^ 60 - 1 := fun i _ =>
    Nat.le_sub_one_of_lt (lt_of_le_of_lt (mobAbsLane_le_prod blk hnd h2 side k i) hProd)
  have hMw1 : ∀ j < 2 ^ 14,
      (let m := 2 ^ 14 - 1 - j; wLo.getD (m % 128) 0 * wHi.getD (m / 128) 0) ≤ MAX_HALF_W * MAX_HALF_W := by
    intro j hj
    dsimp only
    have hmlt : (2 ^ 14 - 1 - j) % 128 < 2 ^ (blk.take 7).length := by
      rw [hLoLen, h128]; exact Nat.mod_lt _ (by decide)
    have hdlt : (2 ^ 14 - 1 - j) / 128 < 2 ^ (blk.drop 7).length := by
      rw [hHiLen, h128]; exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (by lia)
    exact Nat.mul_le_mul (hLoWSpec _ hmlt).2 (hHiWSpec _ hdlt).2
  have hMw2 : ∀ j < 2 ^ 14,
      (let m := 2 ^ 14 - 1 - j; wLo.getD (m % 128) 0 * wHi.getD (m / 128) 0 * maskDeg blk m) ≤
        MAX_HALF_W * MAX_HALF_W * 2 ^ 10 := by
    intro j hj
    exact Nat.mul_le_mul (hMw1 j hj) (le_of_lt (lt_of_le_of_lt (maskDeg_le_sum blk _) hSumC))
  have hMW_eq : MAX_HALF_W = 2 ^ 110 := by unfold MAX_HALF_W; rw [Nat.shiftLeft_eq, one_mul]
  have h60_lt : 2 ^ 60 - 1 < 2 ^ 60 := Nat.sub_lt (Nat.two_pow_pos 60) Nat.zero_lt_one
  have hb2 : 2 ^ 14 * (2 ^ 60 - 1) * (MAX_HALF_W * MAX_HALF_W * 2 ^ 10) < 2 ^ L14 := by
    rw [hMW_eq]
    calc 2 ^ 14 * (2 ^ 60 - 1) * (2 ^ 110 * 2 ^ 110 * 2 ^ 10)
        < 2 ^ 14 * 2 ^ 60 * (2 ^ 110 * 2 ^ 110 * 2 ^ 10) :=
          Nat.mul_lt_mul_of_pos_right
            (Nat.mul_lt_mul_of_pos_left h60_lt (Nat.two_pow_pos 14))
            (Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos 110) (Nat.two_pow_pos 110)) (Nat.two_pow_pos 10))
      _ = 2 ^ (14 + 60 + (110 + 110 + 10)) := by rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
      _ = 2 ^ L14 := by congr 1
  have hb1 : 2 ^ 14 * (2 ^ 60 - 1) * (MAX_HALF_W * MAX_HALF_W) < 2 ^ L14 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos 10))) hb2
  have hsh14 : sh14 = L14 * (2 ^ 14 - 1) := by decide
  have hlm14 : lm14 = (1 <<< L14) - 1 := rfl
  rw [hsh14, hlm14,
    dotSWAR_sound L14 hL14pos (2 ^ 14) hNpos _ _ (2 ^ 60 - 1) (MAX_HALF_W * MAX_HALF_W) hMa hMw1 hb1,
    dotSWAR_sound L14 hL14pos (2 ^ 14) hNpos _ _ (2 ^ 60 - 1) (MAX_HALF_W * MAX_HALF_W * 2 ^ 10) hMa hMw2 hb2]
  have hS_pos : (0 : ℝ) < (S_HALF : ℝ) := by unfold S_HALF; norm_num
  have hden_pos : (0 : ℝ) < (denomOf blk : ℝ) := Nat.cast_pos.mpr (denomOf_pos blk hnd h2)
  have hweight_le : ∀ m < 2 ^ 14,
      effInterpWeight prim ((sn : ℝ) / 4) (maskSet blk m) ≤
        ((wLo.getD (m % 128) 0 * wHi.getD (m / 128) 0 : ℕ) : ℝ) / ((S_HALF : ℝ) * (S_HALF : ℝ)) := by
    intro m hm
    have hmlo : m % 128 < 2 ^ (blk.take 7).length := by rw [hLoLen, h128]; exact Nat.mod_lt _ (by decide)
    have hmhi : m / 128 < 2 ^ (blk.drop 7).length := by
      rw [hHiLen, h128]; exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (by lia)
    have hUeq : maskSet blk m = maskSet (blk.take 7) (m % 128) ∪ maskSet (blk.drop 7) (m / 128) := by
      have h := maskSet_append (blk.take 7) (blk.drop 7) m
      rw [hsplit, hLoLen, h128] at h; exact h
    have hdisjU : Disjoint (maskSet (blk.take 7) (m % 128)) (maskSet (blk.drop 7) (m / 128)) :=
      Disjoint.mono (maskSet_subset _ _) (maskSet_subset _ _) hnd_split.2.2
    have h3lo : ∀ ℓ ∈ maskSet (blk.take 7) (m % 128), 3 ≤ ℓ := fun ℓ hℓ => by
      rcases List.mem_map.mp (List.mem_toFinset.mp (maskSet_subset _ _ hℓ)) with ⟨x, hx, rfl⟩
      exact h3 x (List.mem_of_mem_take hx)
    have h3hi : ∀ ℓ ∈ maskSet (blk.drop 7) (m / 128), 3 ≤ ℓ := fun ℓ hℓ => by
      rcases List.mem_map.mp (List.mem_toFinset.mp (maskSet_subset _ _ hℓ)) with ⟨x, hx, rfl⟩
      exact h3 x (List.mem_of_mem_drop hx)
    rw [hUeq, effInterpWeight_union prim ((sn : ℝ) / 4) hdisjU h3lo h3hi, Nat.cast_mul, ← div_mul_div_comm]
    exact mul_le_mul (hLoWSpec _ hmlo).1 (hHiWSpec _ hmhi).1
      (effInterpWeight_nonneg prim h3hi) (div_nonneg (Nat.cast_nonneg _) hS_pos.le)
  have hsum_reindex : ∀ (F : Finset ℕ → ℝ),
      ∑ U ∈ (blk.map Prod.fst).toFinset.powerset, F U =
        ∑ m ∈ Finset.range (2 ^ 14), F (maskSet blk m) := by
    intro F
    symm
    refine Finset.sum_nbij (maskSet blk) ?_ ?_ ?_ ?_
    · intro m _; exact Finset.mem_powerset.mpr (maskSet_subset blk m)
    · intro m₁ hm₁ m₂ hm₂ heq
      exact maskSet_inj blk hnd (hLen ▸ Finset.mem_range.mp (Finset.mem_coe.mp hm₁))
        (hLen ▸ Finset.mem_range.mp (Finset.mem_coe.mp hm₂)) heq
    · intro U hU
      obtain ⟨m, hm, heq⟩ := maskSet_surj blk U (Finset.mem_powerset.mp (Finset.mem_coe.mp hU))
      exact ⟨m, Finset.mem_coe.mpr (Finset.mem_range.mpr (hLen ▸ hm)), heq⟩
    · intro _ _; rfl
  constructor
  · unfold fullConductorSum
    rw [hsum_reindex, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun m hm => ?_
    have hm_lt : m < 2 ^ 14 := Finset.mem_range.mp hm
    have hrev : 2 ^ 14 - 1 - (2 ^ 14 - 1 - m) = m := by lia
    rw [← mobAbsLane_real_eq blk hnd (fun x hx => (hpr x hx).1) side k m (hLen ▸ hm_lt)]
    simp only [hrev, Nat.cast_mul]
    calc effInterpWeight prim ((sn : ℝ) / 4) (maskSet blk m) * ((mobAbsLane blk side k m : ℝ) / (denomOf blk : ℝ))
        ≤ (((wLo.getD (m % 128) 0 * wHi.getD (m / 128) 0 : ℕ) : ℝ) / ((S_HALF : ℝ) * (S_HALF : ℝ))) *
          ((mobAbsLane blk side k m : ℝ) / (denomOf blk : ℝ)) :=
          mul_le_mul_of_nonneg_right (hweight_le m hm_lt) (div_nonneg (Nat.cast_nonneg _) hden_pos.le)
      _ = (mobAbsLane blk side k m : ℝ) * ((wLo.getD (m % 128) 0 : ℝ) * (wHi.getD (m / 128) 0 : ℝ)) /
          ((denomOf blk : ℝ) * (S_HALF : ℝ) * (S_HALF : ℝ)) := by
          rw [Nat.cast_mul]; ring
  · unfold fullConductorSum
    rw [hsum_reindex, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun m hm => ?_
    have hm_lt : m < 2 ^ 14 := Finset.mem_range.mp hm
    have hrev : 2 ^ 14 - 1 - (2 ^ 14 - 1 - m) = m := by lia
    dsimp only
    rw [← mobAbsLane_real_eq blk hnd (fun x hx => (hpr x hx).1) side k m (hLen ▸ hm_lt),
        ← maskDeg_real_eq_headDegOf blk hnd m]
    simp only [hrev, Nat.cast_mul]
    calc effInterpWeight prim ((sn : ℝ) / 4) (maskSet blk m) * (maskDeg blk m : ℝ) *
          ((mobAbsLane blk side k m : ℝ) / (denomOf blk : ℝ))
        ≤ (((wLo.getD (m % 128) 0 * wHi.getD (m / 128) 0 : ℕ) : ℝ) / ((S_HALF : ℝ) * (S_HALF : ℝ))) *
          (maskDeg blk m : ℝ) * ((mobAbsLane blk side k m : ℝ) / (denomOf blk : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hweight_le m hm_lt) (Nat.cast_nonneg _))
            (div_nonneg (Nat.cast_nonneg _) hden_pos.le)
      _ = (mobAbsLane blk side k m : ℝ) *
          ((wLo.getD (m % 128) 0 : ℝ) * (wHi.getD (m / 128) 0 : ℝ) * (maskDeg blk m : ℝ)) /
          ((denomOf blk : ℝ) * (S_HALF : ℝ) * (S_HALF : ℝ)) := by
          rw [Nat.cast_mul]; ring

lemma fullConductorSum_le_dot7
    (blk : List (ℕ × ℕ)) (hLen : blk.length = 7)
    (hnd : (blk.map Prod.fst).Nodup) (hpr : ∀ x ∈ blk, x.1.Prime ∧ 3 ≤ x.1)
    (hProd : (blk.map Prod.fst).prod < 2 ^ 24)
    (hSumC : (blk.map Prod.snd).sum < 2 ^ 8)
    (prim : Bool) (sn : ℕ) (hsn : sn ≤ 4)
    (ws : List ℕ)
    (hws : checkHalfWeightList prim sn MAX_HALF_W blk ws = true)
    (side : Bool) (k : ℕ) :
    let E_h := (blk.map Prod.fst).toFinset
    let coeff := fun D => rosserSubsetWeight side k blk.reverse D / (Nat.totient (∏ ℓ ∈ D, ℓ) : ℝ)
    let ab := packL L7 (2 ^ 7) (mobAbsLane blk side k)
    let pw := packHalfRev L7 blk ws
    let denomS := denomOf blk * S_HALF
    fullConductorSum (upperConductorCoeff coeff E_h) (effInterpWeight prim ((sn : ℝ) / 4)) E_h ≤
      (dotSWAR sh7 lm7 ab pw.1 : ℝ) / (denomS : ℝ) ∧
    fullConductorSum (upperConductorCoeff coeff E_h)
      (fun U => effInterpWeight prim ((sn : ℝ) / 4) U * headDegOf blk U) E_h ≤
      (dotSWAR sh7 lm7 ab pw.2 : ℝ) / (denomS : ℝ) := by
  dsimp only
  have h2 : ∀ x ∈ blk, 2 ≤ x.1 := fun x hx => (hpr x hx).1.two_le
  have h3 : ∀ x ∈ blk, 3 ≤ x.1 := fun x hx => (hpr x hx).2
  obtain ⟨hWLen, hWSpec⟩ := checkHalfWeightList_spec prim sn MAX_HALF_W hsn blk hnd h3 ws hws
  rw [packHalfRev_eq L7 blk ws (by rw [hWLen]), hLen]
  have hL7pos : 0 < L7 := by decide
  have hNpos : 0 < 2 ^ 7 := by decide
  have hMa : ∀ i < 2 ^ 7, mobAbsLane blk side k i ≤ 2 ^ 24 := fun i _ =>
    le_of_lt (lt_of_le_of_lt (mobAbsLane_le_prod blk hnd h2 side k i) hProd)
  have hMw1 : ∀ j < 2 ^ 7, ws.getD (2 ^ 7 - 1 - j) 0 ≤ MAX_HALF_W := fun j hj =>
    (hWSpec (2 ^ 7 - 1 - j) (by rw [hLen]; lia)).2
  have hMw2 : ∀ j < 2 ^ 7, ws.getD (2 ^ 7 - 1 - j) 0 * maskDeg blk (2 ^ 7 - 1 - j) ≤ MAX_HALF_W * 2 ^ 8 :=
    fun j hj => Nat.mul_le_mul (hMw1 j hj) (le_of_lt (lt_of_le_of_lt (maskDeg_le_sum blk _) hSumC))
  have hMW_eq : MAX_HALF_W = 2 ^ 110 := by unfold MAX_HALF_W; rw [Nat.shiftLeft_eq, one_mul]
  have hb1 : 2 ^ 7 * 2 ^ 24 * MAX_HALF_W < 2 ^ L7 := by
    rw [hMW_eq]
    calc 2 ^ 7 * 2 ^ 24 * 2 ^ 110 = 2 ^ 141 := by simp only [← pow_add]
      _ < 2 ^ L7 := Nat.pow_lt_pow_right (by decide) (by unfold L7; decide)
  have hb2 : 2 ^ 7 * 2 ^ 24 * (MAX_HALF_W * 2 ^ 8) < 2 ^ L7 := by
    rw [hMW_eq]
    calc 2 ^ 7 * 2 ^ 24 * (2 ^ 110 * 2 ^ 8) = 2 ^ 149 := by simp only [← pow_add]
      _ < 2 ^ L7 := Nat.pow_lt_pow_right (by decide) (by unfold L7; decide)
  have hsh7 : sh7 = L7 * (2 ^ 7 - 1) := by decide
  have hlm7 : lm7 = (1 <<< L7) - 1 := rfl
  rw [hsh7, hlm7,
    dotSWAR_sound L7 hL7pos (2 ^ 7) hNpos _ _ (2 ^ 24) MAX_HALF_W hMa hMw1 hb1,
    dotSWAR_sound L7 hL7pos (2 ^ 7) hNpos _ _ (2 ^ 24) (MAX_HALF_W * 2 ^ 8) hMa hMw2 hb2]
  have hden_pos : (0 : ℝ) < (denomOf blk : ℝ) := Nat.cast_pos.mpr (denomOf_pos blk hnd h2)
  have hsum_reindex : ∀ (F : Finset ℕ → ℝ),
      ∑ U ∈ (blk.map Prod.fst).toFinset.powerset, F U =
        ∑ m ∈ Finset.range (2 ^ 7), F (maskSet blk m) := by
    intro F
    symm
    refine Finset.sum_nbij (maskSet blk) ?_ ?_ ?_ ?_
    · intro m _; exact Finset.mem_powerset.mpr (maskSet_subset blk m)
    · intro m₁ hm₁ m₂ hm₂ heq
      exact maskSet_inj blk hnd (hLen ▸ Finset.mem_range.mp (Finset.mem_coe.mp hm₁))
        (hLen ▸ Finset.mem_range.mp (Finset.mem_coe.mp hm₂)) heq
    · intro U hU
      obtain ⟨m, hm, heq⟩ := maskSet_surj blk U (Finset.mem_powerset.mp (Finset.mem_coe.mp hU))
      exact ⟨m, Finset.mem_coe.mpr (Finset.mem_range.mpr (hLen ▸ hm)), heq⟩
    · intro _ _; rfl
  constructor
  · unfold fullConductorSum
    rw [hsum_reindex, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun m hm => ?_
    have hm_lt : m < 2 ^ 7 := Finset.mem_range.mp hm
    have hrev : 2 ^ 7 - 1 - (2 ^ 7 - 1 - m) = m := by lia
    rw [← mobAbsLane_real_eq blk hnd (fun x hx => (hpr x hx).1) side k m (hLen ▸ hm_lt)]
    simp only [hrev, Nat.cast_mul]
    calc effInterpWeight prim ((sn : ℝ) / 4) (maskSet blk m) * ((mobAbsLane blk side k m : ℝ) / (denomOf blk : ℝ))
        ≤ ((ws.getD m 0 : ℝ) / (S_HALF : ℝ)) * ((mobAbsLane blk side k m : ℝ) / (denomOf blk : ℝ)) :=
          mul_le_mul_of_nonneg_right (hWSpec m (hLen ▸ hm_lt)).1 (div_nonneg (Nat.cast_nonneg _) hden_pos.le)
      _ = (mobAbsLane blk side k m : ℝ) * (ws.getD m 0 : ℝ) / ((denomOf blk : ℝ) * (S_HALF : ℝ)) := by ring
  · unfold fullConductorSum
    rw [hsum_reindex, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun m hm => ?_
    have hm_lt : m < 2 ^ 7 := Finset.mem_range.mp hm
    have hrev : 2 ^ 7 - 1 - (2 ^ 7 - 1 - m) = m := by lia
    dsimp only
    rw [← mobAbsLane_real_eq blk hnd (fun x hx => (hpr x hx).1) side k m (hLen ▸ hm_lt),
        ← maskDeg_real_eq_headDegOf blk hnd m]
    simp only [hrev, Nat.cast_mul]
    calc effInterpWeight prim ((sn : ℝ) / 4) (maskSet blk m) * (maskDeg blk m : ℝ) *
          ((mobAbsLane blk side k m : ℝ) / (denomOf blk : ℝ))
        ≤ ((ws.getD m 0 : ℝ) / (S_HALF : ℝ)) * (maskDeg blk m : ℝ) *
          ((mobAbsLane blk side k m : ℝ) / (denomOf blk : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hWSpec m (hLen ▸ hm_lt)).1 (Nat.cast_nonneg _))
            (div_nonneg (Nat.cast_nonneg _) hden_pos.le)
      _ = (mobAbsLane blk side k m : ℝ) * ((ws.getD m 0 : ℝ) * (maskDeg blk m : ℝ)) /
          ((denomOf blk : ℝ) * (S_HALF : ℝ)) := by ring

lemma checkOne14_sound (si fp : ℕ) (blk : List (ℕ × ℕ)) (hblk : headBlockFor si fp = blk)
    (hLen : blk.length = 14) (hnd : (blk.map Prod.fst).Nodup)
    (hpr : ∀ x ∈ blk, x.1.Prime ∧ 3 ≤ x.1)
    (hProd : (blk.map Prod.fst).prod < 2 ^ 60)
    (hSumC : (blk.map Prod.snd).sum < 2 ^ 10)
    (getMobLo : Bool → Bool → ℕ → ℕ) (capLim : ℕ)
    (hget : ∀ s b c, c ≤ capLim →
      getMobLo s b c = mobiusUpFast masksLo7_14
        (buildRawDirect (denomOf (blk.take 7)) b (blk.take 7).reverse (L14 <<< 6) s c 1 true))
    (prim : Bool) (pw : PackedW5) (wLo wHi : ℕ → List ℕ)
    (hpw : ∀ sn ≤ 4, pwAt pw sn = buildFull14FromLists L14 blk (wLo sn) (wHi sn))
    (hwLo : ∀ sn ≤ 4, checkHalfWeightList prim sn MAX_HALF_W (blk.take 7) (wLo sn) = true)
    (hwHi : ∀ sn ≤ 4, checkHalfWeightList prim sn MAX_HALF_W (blk.drop 7) (wHi sn) = true)
    (side checkPr : Bool) (k : ℕ) (hk : k ≤ capLim)
    (r0 r1 r2 r3 r4 : SwSci18 × SwSci18) (p0 : ℤ)
    (hchk : checkOne14 (denomOf blk) (denomOf (blk.drop 7)) (denomOf blk * S_HALF * S_HALF)
      getMobLo (blk.drop 7).reverse pw side checkPr k r0 r1 r2 r3 r4 p0 = true) :
    (checkPr = true →
      0 ≤ p0 ∧
      (p0 : ℝ) / (SW18 : ℝ) ≤
        |upperConductorCoeff (headRosserCoeff si fp side k) ((headBlockFor si fp).map Prod.fst).toFinset ∅|) ∧
    ∀ sn : ℕ, sn ≤ 4 →
      let E_h := ((headBlockFor si fp).map Prod.fst).toFinset
      SwSci18.MemUpper
        (fullConductorSum (upperConductorCoeff (headRosserCoeff si fp side k) E_h)
          (effInterpWeight prim ((sn : ℝ) / 4)) E_h)
        (rowAt5 r0 r1 r2 r3 r4 sn).1 ∧
      SwSci18.MemUpper
        (fullConductorSum (upperConductorCoeff (headRosserCoeff si fp side k) E_h)
          (fun U => effInterpWeight prim ((sn : ℝ) / 4) U * headDegOf (headBlockFor si fp) U) E_h)
        (rowAt5 r0 r1 r2 r3 r4 sn).2 := by
  have h2 : ∀ x ∈ blk, 2 ≤ x.1 := fun x hx => (hpr x hx).1.two_le
  have hden_pos : 0 < denomOf blk := denomOf_pos blk hnd h2
  have hS_pos : 0 < S_HALF := by unfold S_HALF; decide
  have hdenS_pos : 0 < denomOf blk * S_HALF * S_HALF := Nat.mul_pos (Nat.mul_pos hden_pos hS_pos) hS_pos
  have hProd_half : (blk.map Prod.fst).prod < 2 ^ (L14 - 1) :=
    lt_trans hProd (Nat.pow_lt_pow_right (by decide) (by unfold L14; decide))
  have hab : evalAbs14 (denomOf (blk.drop 7)) getMobLo (blk.drop 7).reverse side k =
      packL L14 (2 ^ 14) (mobAbsLane blk side k) :=
    evalAbs14_eq_packL blk hLen hnd h2 hProd_half getMobLo capLim hget side k hk
  unfold checkOne14 at hchk
  simp only [Bool.and_eq_true] at hchk
  rw [hab] at hchk
  constructor
  · intro hprT
    have hp := hchk.1
    simp only [hprT, ↓reduceIte] at hp
    have hlane0 : packL L14 (2 ^ 14) (mobAbsLane blk side k) &&& lm14 = mobAbsLane blk side k 0 := by
      unfold lm14
      exact packL_and_laneMask L14 (by decide) (2 ^ 14) (by decide) _
        (fun i _ => lt_trans (lt_of_le_of_lt (mobAbsLane_le_prod blk hnd h2 side k i) hProd_half)
          (Nat.pow_lt_pow_right (by decide) (by decide)))
    rw [hlane0] at hp
    obtain ⟨hp_nn, hp_le⟩ := checkPrincLo_sound hden_pos hp
    refine ⟨hp_nn, ?_⟩
    have hcoeff_eq : headRosserCoeff si fp side k =
        fun D => rosserSubsetWeight side k blk.reverse D / (Nat.totient (∏ ℓ ∈ D, ℓ) : ℝ) := by
      funext D; simp [headRosserCoeff, hblk]
    rw [hblk, hcoeff_eq, ← maskSet_zero blk,
      ← mobAbsLane_real_eq blk hnd (fun x hx => (hpr x hx).1) side k 0 (by rw [hLen]; decide)]
    exact hp_le
  · intro sn hsn
    obtain ⟨h1, h2'⟩ := checkCap5_extract hchk.2 sn hsn
    rw [hpw sn hsn] at h1 h2'
    have hm1 := checkNatLeSwSci_sound hdenS_pos h1
    have hm2 := checkNatLeSwSci_sound hdenS_pos h2'
    obtain ⟨hle1, hle2⟩ := fullConductorSum_le_dot14 blk hLen hnd hpr hProd hSumC
      prim sn hsn (wLo sn) (wHi sn) (hwLo sn hsn) (hwHi sn hsn) side k
    have hcoeff_eq : headRosserCoeff si fp side k =
        fun D => rosserSubsetWeight side k blk.reverse D / (Nat.totient (∏ ℓ ∈ D, ℓ) : ℝ) := by
      funext D; simp [headRosserCoeff, hblk]
    rw [hblk, hcoeff_eq]
    exact ⟨⟨hm1.1, hle1.trans hm1.2⟩, ⟨hm2.1, hle2.trans hm2.2⟩⟩

lemma checkOne14Dual_sound (si fp : ℕ) (blk : List (ℕ × ℕ)) (hblk : headBlockFor si fp = blk)
    (hLen : blk.length = 14) (hnd : (blk.map Prod.fst).Nodup)
    (hpr : ∀ x ∈ blk, x.1.Prime ∧ 3 ≤ x.1)
    (hProd : (blk.map Prod.fst).prod < 2 ^ 60)
    (hSumC : (blk.map Prod.snd).sum < 2 ^ 10)
    (getMobLo : Bool → Bool → ℕ → ℕ) (capLim : ℕ)
    (hget : ∀ s b c, c ≤ capLim →
      getMobLo s b c = mobiusUpFast masksLo7_14
        (buildRawDirect (denomOf (blk.take 7)) b (blk.take 7).reverse (L14 <<< 6) s c 1 true))
    (pwT pwF : PackedW5) (wTLo wTHi wFLo wFHi : ℕ → List ℕ)
    (hpwT : ∀ sn ≤ 4, pwAt pwT sn = buildFull14FromLists L14 blk (wTLo sn) (wTHi sn))
    (hpwF : ∀ sn ≤ 4, pwAt pwF sn = buildFull14FromLists L14 blk (wFLo sn) (wFHi sn))
    (hwTLo : ∀ sn ≤ 4, checkHalfWeightList true sn MAX_HALF_W (blk.take 7) (wTLo sn) = true)
    (hwTHi : ∀ sn ≤ 4, checkHalfWeightList true sn MAX_HALF_W (blk.drop 7) (wTHi sn) = true)
    (hwFLo : ∀ sn ≤ 4, checkHalfWeightList false sn MAX_HALF_W (blk.take 7) (wFLo sn) = true)
    (hwFHi : ∀ sn ≤ 4, checkHalfWeightList false sn MAX_HALF_W (blk.drop 7) (wFHi sn) = true)
    (side checkPr : Bool) (k : ℕ) (hk : k ≤ capLim)
    (t0 t1 t2 t3 t4 f0 f1 f2 f3 f4 : SwSci18 × SwSci18) (p0 : ℤ)
    (hchk : checkOne14Dual (denomOf blk) (denomOf (blk.drop 7)) (denomOf blk * S_HALF * S_HALF)
      getMobLo (blk.drop 7).reverse pwT pwF side checkPr k t0 t1 t2 t3 t4 f0 f1 f2 f3 f4 p0 = true) :
    (checkPr = true →
      0 ≤ p0 ∧
      (p0 : ℝ) / (SW18 : ℝ) ≤
        |upperConductorCoeff (headRosserCoeff si fp side k) ((headBlockFor si fp).map Prod.fst).toFinset ∅|) ∧
    (∀ sn : ℕ, sn ≤ 4 →
      let E_h := ((headBlockFor si fp).map Prod.fst).toFinset
      SwSci18.MemUpper
        (fullConductorSum (upperConductorCoeff (headRosserCoeff si fp side k) E_h)
          (effInterpWeight true ((sn : ℝ) / 4)) E_h)
        (rowAt5 t0 t1 t2 t3 t4 sn).1 ∧
      SwSci18.MemUpper
        (fullConductorSum (upperConductorCoeff (headRosserCoeff si fp side k) E_h)
          (fun U => effInterpWeight true ((sn : ℝ) / 4) U * headDegOf (headBlockFor si fp) U) E_h)
        (rowAt5 t0 t1 t2 t3 t4 sn).2) ∧
    (∀ sn : ℕ, sn ≤ 4 →
      let E_h := ((headBlockFor si fp).map Prod.fst).toFinset
      SwSci18.MemUpper
        (fullConductorSum (upperConductorCoeff (headRosserCoeff si fp side k) E_h)
          (effInterpWeight false ((sn : ℝ) / 4)) E_h)
        (rowAt5 f0 f1 f2 f3 f4 sn).1 ∧
      SwSci18.MemUpper
        (fullConductorSum (upperConductorCoeff (headRosserCoeff si fp side k) E_h)
          (fun U => effInterpWeight false ((sn : ℝ) / 4) U * headDegOf (headBlockFor si fp) U) E_h)
        (rowAt5 f0 f1 f2 f3 f4 sn).2) := by
  unfold checkOne14Dual at hchk
  simp only [Bool.and_eq_true] at hchk
  have hT : checkOne14 (denomOf blk) (denomOf (blk.drop 7)) (denomOf blk * S_HALF * S_HALF)
      getMobLo (blk.drop 7).reverse pwT side checkPr k t0 t1 t2 t3 t4 p0 = true := by
    unfold checkOne14; simp [hchk.1.1, hchk.1.2]
  have hF : checkOne14 (denomOf blk) (denomOf (blk.drop 7)) (denomOf blk * S_HALF * S_HALF)
      getMobLo (blk.drop 7).reverse pwF side false k f0 f1 f2 f3 f4 p0 = true := by
    unfold checkOne14; simp [hchk.2]
  have sT := checkOne14_sound si fp blk hblk hLen hnd hpr hProd hSumC getMobLo capLim hget
    true pwT wTLo wTHi hpwT hwTLo hwTHi side checkPr k hk t0 t1 t2 t3 t4 p0 hT
  have sF := checkOne14_sound si fp blk hblk hLen hnd hpr hProd hSumC getMobLo capLim hget
    false pwF wFLo wFHi hpwF hwFLo hwFHi side false k hk f0 f1 f2 f3 f4 p0 hF
  exact ⟨sT.1, sT.2, sF.2⟩

lemma checkOne7_sound (si fp : ℕ) (blk : List (ℕ × ℕ)) (hblk : headBlockFor si fp = blk)
    (hLen : blk.length = 7) (hnd : (blk.map Prod.fst).Nodup)
    (hpr : ∀ x ∈ blk, x.1.Prime ∧ 3 ≤ x.1)
    (hProd : (blk.map Prod.fst).prod < 2 ^ 24)
    (hSumC : (blk.map Prod.snd).sum < 2 ^ 8)
    (prim : Bool) (pw : PackedW5) (ws : ℕ → List ℕ)
    (hpw : ∀ sn ≤ 4, pwAt pw sn = packHalfRev L7 blk (ws sn))
    (hws : ∀ sn ≤ 4, checkHalfWeightList prim sn MAX_HALF_W blk (ws sn) = true)
    (side checkPr : Bool) (k : ℕ)
    (r0 r1 r2 r3 r4 : SwSci18 × SwSci18) (p0 : ℤ)
    (hchk : checkOne7 (denomOf blk) (denomOf blk * S_HALF) blk.reverse pw side checkPr k
      r0 r1 r2 r3 r4 p0 = true) :
    (checkPr = true →
      0 ≤ p0 ∧
      (p0 : ℝ) / (SW18 : ℝ) ≤
        |upperConductorCoeff (headRosserCoeff si fp side k) ((headBlockFor si fp).map Prod.fst).toFinset ∅|) ∧
    ∀ sn : ℕ, sn ≤ 4 →
      let E_h := ((headBlockFor si fp).map Prod.fst).toFinset
      SwSci18.MemUpper
        (fullConductorSum (upperConductorCoeff (headRosserCoeff si fp side k) E_h)
          (effInterpWeight prim ((sn : ℝ) / 4)) E_h)
        (rowAt5 r0 r1 r2 r3 r4 sn).1 ∧
      SwSci18.MemUpper
        (fullConductorSum (upperConductorCoeff (headRosserCoeff si fp side k) E_h)
          (fun U => effInterpWeight prim ((sn : ℝ) / 4) U * headDegOf (headBlockFor si fp) U) E_h)
        (rowAt5 r0 r1 r2 r3 r4 sn).2 := by
  have h2 : ∀ x ∈ blk, 2 ≤ x.1 := fun x hx => (hpr x hx).1.two_le
  have hden_pos : 0 < denomOf blk := denomOf_pos blk hnd h2
  have hS_pos : 0 < S_HALF := by unfold S_HALF; decide
  have hdenS_pos : 0 < denomOf blk * S_HALF := Nat.mul_pos hden_pos hS_pos
  have hProd_half : (blk.map Prod.fst).prod < 2 ^ (L7 - 1) :=
    lt_trans hProd (Nat.pow_lt_pow_right (by decide) (by unfold L7; decide))
  have hab : evalAbs7 (denomOf blk) blk.reverse side k = packL L7 (2 ^ 7) (mobAbsLane blk side k) :=
    evalAbs7_eq_packL blk hLen hnd h2 hProd_half side k
  unfold checkOne7 at hchk
  simp only [Bool.and_eq_true] at hchk
  rw [hab] at hchk
  constructor
  · intro hprT
    have hp := hchk.1
    simp only [hprT, ↓reduceIte] at hp
    have hlane0 : packL L7 (2 ^ 7) (mobAbsLane blk side k) &&& lm7 = mobAbsLane blk side k 0 := by
      unfold lm7
      exact packL_and_laneMask L7 (by decide) (2 ^ 7) (by decide) _
        (fun i _ => lt_trans (lt_of_le_of_lt (mobAbsLane_le_prod blk hnd h2 side k i) hProd_half)
          (Nat.pow_lt_pow_right (by decide) (by decide)))
    rw [hlane0] at hp
    obtain ⟨hp_nn, hp_le⟩ := checkPrincLo_sound hden_pos hp
    refine ⟨hp_nn, ?_⟩
    have hcoeff_eq : headRosserCoeff si fp side k =
        fun D => rosserSubsetWeight side k blk.reverse D / (Nat.totient (∏ ℓ ∈ D, ℓ) : ℝ) := by
      funext D; simp [headRosserCoeff, hblk]
    rw [hblk, hcoeff_eq, ← maskSet_zero blk,
      ← mobAbsLane_real_eq blk hnd (fun x hx => (hpr x hx).1) side k 0 (by rw [hLen]; decide)]
    exact hp_le
  · intro sn hsn
    obtain ⟨h1, h2'⟩ := checkCap5_extract hchk.2 sn hsn
    rw [hpw sn hsn] at h1 h2'
    have hm1 := checkNatLeSwSci_sound hdenS_pos h1
    have hm2 := checkNatLeSwSci_sound hdenS_pos h2'
    obtain ⟨hle1, hle2⟩ := fullConductorSum_le_dot7 blk hLen hnd hpr hProd hSumC
      prim sn hsn (ws sn) (hws sn hsn) side k
    have hcoeff_eq : headRosserCoeff si fp side k =
        fun D => rosserSubsetWeight side k blk.reverse D / (Nat.totient (∏ ℓ ∈ D, ℓ) : ℝ) := by
      funext D; simp [headRosserCoeff, hblk]
    rw [hblk, hcoeff_eq]
    exact ⟨⟨hm1.1, hle1.trans hm1.2⟩, ⟨hm2.1, hle2.trans hm2.2⟩⟩

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadBridge
