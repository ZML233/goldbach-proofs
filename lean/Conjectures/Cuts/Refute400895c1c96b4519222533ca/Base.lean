import Conjectures.Cuts.Refute400895c1c96b4519222533ca.Common
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MertensFromFirst
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.NaturalPrimeSupportSieve

/- Two fixed shifts, following the initial sieve in §2 of OpenAI,
   The additive indecomposability of the primes (September 2026).
   We remove at most two points per prime by uniqueness of the divisible sum.
   The large sieve and Mertens estimates are the public OAI.Ostmann interfaces. -/

namespace E432

open OAI.Ostmann Finset Filter

private lemma base_moment {ι : Type} (w v d : ι → ℝ)
    (hd : ∀ i, w i * v i = (1 + w i) * d i) (s : Finset ι) :
    ∑ t ∈ s.powerset, (∏ i ∈ t, w i) * (∑ i ∈ t, v i) =
      (∏ i ∈ s, (1 + w i)) * ∑ i ∈ s, d i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hterm :
        ∑ t ∈ s.powerset, (∏ i ∈ insert a t, w i) * (∑ i ∈ insert a t, v i) =
          (w a * v a) * (∏ i ∈ s, (1 + w i)) +
            w a * ((∏ i ∈ s, (1 + w i)) * ∑ i ∈ s, d i) := by
      rw [← ih, Finset.prod_one_add, mul_sum, mul_sum, ← sum_add_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hnot : a ∉ t := fun h => ha (mem_powerset.mp ht h)
      rw [Finset.prod_insert hnot, Finset.sum_insert hnot]
      ring
    rw [sum_powerset_insert ha, hterm, ih, hd a, prod_insert ha, sum_insert ha]
    ring

private noncomputable def baseWt (p : ℕ) : ℝ := 2 / ((p : ℝ) - 2)

private lemma base_wt_pos {p : ℕ} (hp : 2 < p) : 0 < baseWt p := by
  have h : (2:ℝ) < p := by exact_mod_cast hp
  exact div_pos (by norm_num) (sub_pos.mpr h)

private lemma base_wt_moment {p : ℕ} (hp : 2 < p) :
    baseWt p * Real.log p = (1 + baseWt p) * (2 * (Real.log p / p)) := by
  have h : (2:ℝ) < p := by exact_mod_cast hp
  have hn : (p:ℝ) ≠ 0 := by linarith
  have hn' := (sub_pos.mpr h).ne'
  unfold baseWt
  field_simp
  ring

private lemma base_log_weight {p : ℕ} (hp : 2 < p) :
    2 * (p : ℝ)⁻¹ ≤ Real.log (1 + baseWt p) := by
  have h : (2:ℝ) < p := by exact_mod_cast hp
  have h' : (0:ℝ) < p := by linarith
  have hi : (1 + baseWt p)⁻¹ = ((p : ℝ) - 2) / p := by
    unfold baseWt
    rw [inv_eq_iff_eq_inv, inv_div]
    have hn := (sub_pos.mpr h).ne'
    field_simp
    ring
  have hpos : 0 < 1 + baseWt p := add_pos one_pos (base_wt_pos hp)
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv, hi, sub_div, div_self h'.ne', div_eq_mul_inv] at hl
  linarith only [hl]

private noncomputable def baseGood {m : ℕ} (p : Fin m → ℕ) (Q : ℕ) :=
  (Finset.univ : Finset (Fin m)).powerset.filter fun t => (∏ i ∈ t, p i) ≤ Q

private lemma base_truncated {m Q : ℕ} (p : Fin m → ℕ) (hp : ∀ i, 2 < p i)
    (hQ : 1 < Q) (hcost : (∑ i, Real.log (p i) / p i) ≤ Real.log Q / 4) :
    (∏ i, (1 + baseWt (p i))) / 2 ≤
      ∑ t ∈ baseGood p Q, ∏ i ∈ t, baseWt (p i) := by
  have hL : 0 < Real.log Q := Real.log_pos (by exact_mod_cast hQ)
  let w (i : Fin m) := baseWt (p i)
  let v (i : Fin m) := Real.log (p i)
  let d (i : Fin m) := 2 * (Real.log (p i) / p i)
  let W := ∏ i, (1 + w i)
  have hW : 0 < W := Finset.prod_pos fun i _ => add_pos one_pos (base_wt_pos (hp i))
  have hd : (∑ i, d i) ≤ Real.log Q / 2 := by
    dsimp only [d]
    rw [← mul_sum]
    linarith only [hcost]
  have hmain : W * Real.log Q - W * (∑ i, d i) ≤
      (∑ t ∈ baseGood p Q, ∏ i ∈ t, w i) * Real.log Q := by
    dsimp only [W]
    rw [← base_moment w v d (fun i => base_wt_moment (hp i)) univ,
      Finset.prod_one_add, Finset.sum_mul, baseGood, sum_filter, Finset.sum_mul,
      ← sum_sub_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    have wt : 0 < ∏ i ∈ t, w i := Finset.prod_pos fun i _ => base_wt_pos (hp i)
    have hv : ∑ i ∈ t, v i = Real.log (∏ i ∈ t, p i : ℕ) := by
      rw [Nat.cast_prod, Real.log_prod]
      · intro i _
        exact_mod_cast (show p i ≠ 0 by have := hp i; omega)
    split
    · exact sub_le_self _ (mul_nonneg wt.le (Finset.sum_nonneg fun i _ =>
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ p i by have := hp i; omega))))
    · rename_i h
      rw [zero_mul, hv]
      exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left (Real.log_le_log
        (by exact_mod_cast (show 0 < Q by omega))
        (by exact_mod_cast (le_of_not_ge h))) wt.le)
  apply (mul_le_mul_iff_left₀ hL).mp
  apply le_trans _ hmain
  change W / 2 * _ ≤ _
  linarith only [mul_le_mul_of_nonneg_left hd hW.le]

private lemma base_total {m z : ℕ} {K : ℝ} (p : Fin m → ℕ)
    (hp : ∀ i, 2 < p i) (hz : 2 ≤ z)
    (hm : Real.log (Real.log z) - K ≤ ∑ i, (p i : ℝ)⁻¹) :
    Real.exp (-(2 * K)) * Real.log z ^ 2 ≤ ∏ i, (1 + baseWt (p i)) := by
  have hz' : 0 < Real.log z := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hw (i : Fin m) : 0 < 1 + baseWt (p i) := add_pos one_pos (base_wt_pos (hp i))
  have hlog : -(2 * K) + (Real.log (Real.log z) + Real.log (Real.log z)) ≤
      Real.log (∏ i, (1 + baseWt (p i))) := by
    rw [Real.log_prod fun i _ => (hw i).ne']
    have hs := Finset.sum_le_sum (s := (univ : Finset (Fin m)))
      (fun i _ => base_log_weight (hp i))
    rw [← mul_sum] at hs
    linarith only [hm, hs]
  have h := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (Finset.prod_pos fun i _ => hw i), Real.exp_add, Real.exp_add,
    Real.exp_log hz', ← sq] at h
  exact h

private noncomputable def baseEnum (P : Finset ℕ) (i : Fin P.card) : ℕ :=
  (P.equivFin.symm i).val

private lemma base_sum_eq (P : Finset ℕ) (f : ℕ → ℝ) :
    (∑ i, f (baseEnum P i)) = ∑ q ∈ P, f q := by
  rw [← P.sum_attach f, ← Finset.univ_eq_attach]
  exact Fintype.sum_equiv P.equivFin.symm _ _ fun _ => rfl

private lemma base_p_mem (P : Finset ℕ) (i : Fin P.card) : baseEnum P i ∈ P :=
  (P.equivFin.symm i).property

private lemma base_p_inj (P : Finset ℕ) : Function.Injective (baseEnum P) := by
  intro i j hij
  exact P.equivFin.symm.injective (Subtype.ext hij)

private lemma base_p_info {z D : ℕ} (i : Fin (z.primesLE \ D.primesLE).card) :
    let p := baseEnum (z.primesLE \ D.primesLE) i
    D < p ∧ p ≤ z ∧ p.Prime := by
  have h := Finset.mem_sdiff.mp (base_p_mem _ i)
  have hh := Nat.mem_primesLE.mp h.1
  exact ⟨lt_of_not_ge (fun hD => h.2 (Nat.mem_primesLE.mpr ⟨hD, hh.2⟩)), hh⟩

private noncomputable def baseLoss (C : ℝ) (D : ℕ) : ℝ :=
  (|1 - Real.log (Real.log 2)| + (2 * C + Real.log 2) / Real.log 2) +
    ∑ q ∈ D.primesLE, (q : ℝ)⁻¹

private lemma base_retained {z D Q : ℕ} {C : ℝ} (hm : MertensEstimate C)
    (hD : 2 ≤ D) (hz : D ≤ z) (hQ : 1 < Q) (hcost : Real.log z + C ≤ Real.log Q / 4) :
    let p := baseEnum (z.primesLE \ D.primesLE)
    Real.exp (-(2 * baseLoss C D)) * Real.log z ^ 2 / 2 ≤
      ∑ t ∈ baseGood p Q, ∏ i ∈ t, baseWt (p i) := by
  let p := baseEnum (z.primesLE \ D.primesLE)
  have h2 := hD.trans hz
  have hp (i : Fin (z.primesLE \ D.primesLE).card) : 2 < p i :=
    lt_of_le_of_lt hD (base_p_info i).1
  have hlow : Real.log (Real.log z) - baseLoss C D ≤ ∑ i, (p i : ℝ)⁻¹ := by
    dsimp only [p, baseLoss]
    rw [base_sum_eq _ (fun q => (q : ℝ)⁻¹)]
    have h := (abs_le.mp (hm.harmonic z h2)).1
    have hsplit := Finset.sum_sdiff (f := fun q : ℕ => (q : ℝ)⁻¹) (Nat.primesLE_mono hz)
    linarith only [h, hsplit]
  have high : (∑ i, Real.log (p i) / p i) ≤ Real.log Q / 4 := by
    dsimp only [p]
    rw [base_sum_eq _ (fun q => Real.log (q : ℝ) / q)]
    refine le_trans ?_ ((hm.upper z (by omega)).trans hcost)
    refine Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset ?_
    intro q hq _
    have h1 := (Nat.mem_primesLE.mp hq).2.one_lt
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast h1.le)) (Nat.cast_nonneg _)
  exact le_trans (div_le_div_of_nonneg_right (base_total p hp h2 hlow) (by norm_num))
    (base_truncated p hp hQ high)

private lemma base_coef {m : ℕ} (p : Fin m → ℕ)
    (hp : ∀ i, 2 < p i) (S : ∀ i, Finset (ZMod (p i)))
    (hc : ∀ i, (S i).card = p i - 2) (R : Finset (Fin m)) :
    (∏ i ∈ R, baseWt (p i)) = subsetSieveCoefficient p S R ∅ := by
  rw [subsetSieveCoefficient, Finset.prod_empty, one_mul, Finset.sdiff_empty]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h : (2 : ℝ) < p i := by exact_mod_cast hp i
  have hn := (sub_pos.mpr h).ne'
  rw [hc, Nat.cast_sub (hp i).le, Nat.cast_ofNat, baseWt]
  field_simp
  ring

private lemma base_sieve (ls : PublishedAdditiveLargeSieve) {m M Q : ℕ}
    (p : Fin m → ℕ) [∀ i, Fact (p i).Prime] (hp : ∀ i, 2 < p i)
    (hc : Pairwise fun i j => (p i).Coprime (p j))
    (S : ∀ i, Finset (ZMod (p i))) (hS : ∀ i, (S i).card = p i - 2)
    (hQ : 1 ≤ Q) (hM : 1 ≤ M) (U : Finset (Fin M))
    (ha : ∀ x ∈ U, ∀ i, (x.val : ZMod (p i)) ∈ S i) :
    (∑ t ∈ baseGood p Q, ∏ i ∈ t, baseWt (p i)) * U.card ≤
      (M : ℝ) + (Q : ℝ) ^ 2 := by
  rcases U.eq_empty_or_nonempty with hU | hU
  · rw [hU, Finset.card_empty, Nat.cast_zero, mul_zero]
    positivity
  have hs : ∀ i, (S i).Nonempty := by
    intro i
    rw [← Finset.card_pos, hS]
    exact Nat.sub_pos_of_lt (hp i)
  have hprod : ∀ R ∈ baseGood p Q, (∏ i ∈ R, p i) ≤ Q :=
    fun _ hR => (Finset.mem_filter.mp hR).2
  have hweight : ∀ T ∈ ({∅} : Finset (Finset (Fin m))),
      (∑ t ∈ baseGood p Q, ∏ i ∈ t, baseWt (p i)) ≤
        ∑ R ∈ baseGood p Q, if T ⊆ R then subsetSieveCoefficient p S R T else 0 := by
    intro T hT
    rw [Finset.mem_singleton.mp hT]
    apply le_of_eq
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [ite_eq_left (Finset.empty_subset R), base_coef p hp S hS]
  have hsieve := prime_subset_energy_budget ls p hc S hs {∅} (baseGood p Q)
    hQ hM U hU 0 hprod (by
      intro R _ x hx i _
      rw [zero_add, Int.cast_natCast]
      exact ha x hx i) _ hweight
  rw [Finset.sum_singleton, centeredSubsetEnergy_empty _ _ _ hU, mul_one] at hsieve
  exact (le_div_iff₀ (by exact_mod_cast Finset.card_pos.mpr hU : (0 : ℝ) < U.card)).mp hsieve

private noncomputable def baseMask (q b c : ℕ) [Fact q.Prime] : Finset (ZMod q) :=
  Finset.univ \ {-(b : ZMod q), -(c : ZMod q)}

private lemma base_mask_card {q b c : ℕ} [Fact q.Prime] (hb : b < q) (hc : c < q)
    (hne : b ≠ c) : (baseMask q b c).card = q - 2 := by
  have hh : -(b : ZMod q) ≠ -(c : ZMod q) := by
    intro h
    have h' := congrArg ZMod.val (neg_injective h)
    rw [ZMod.val_natCast_of_lt hb, ZMod.val_natCast_of_lt hc] at h'
    exact hne h'
  rw [baseMask, card_sdiff_of_subset (Finset.subset_univ _), card_univ, ZMod.card,
    Finset.card_pair hh]

private lemma base_mask_mem {q b c a : ℕ} [Fact q.Prime] (hb : ¬ q ∣ a+b)
    (hc : ¬ q ∣ a+c) : (a : ZMod q) ∈ baseMask q b c := by
  refine Finset.mem_sdiff.mpr ⟨mem_univ _, ?_⟩
  rw [Finset.mem_insert, Finset.mem_singleton]
  rintro (h|h)
  · apply hb
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, h, neg_add_cancel]
  · apply hc
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, h, neg_add_cancel]

private lemma base_bad_one {A B : Set ℕ} (h : Candidate A B) {b p : ℕ}
    (hb : b ∈ B) (hp : p.Prime) (n : ℕ) :
    ((summandPrefix A n).filter fun a => p ∣ a+b).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro a ha u hu
  obtain ⟨ha, ha'⟩ := Finset.mem_filter.mp ha
  obtain ⟨hu, hu'⟩ := Finset.mem_filter.mp hu
  have hx : a ∈ A := (Finset.mem_filter.mp ha).2
  have hy : u ∈ A := (Finset.mem_filter.mp hu).2
  exact Nat.add_right_cancel (h.unique hp hx hb hy hb ha' hu')

private lemma base_remove {A B : Set ℕ} (h : Candidate A B) {b c : ℕ}
    (hb : b ∈ B) (hc : c ∈ B) (n z : ℕ) :
    ∃ U : Finset (Fin (n+1)),
      (summandPrefix A n).card ≤ U.card + 2*z ∧
      ∀ x ∈ U, ∀ p ∈ z.primesLE, (¬p ∣ x.val + b) ∧ (¬p ∣ x.val + c) := by
  classical
  let S := summandPrefix A n
  let bad (p : ℕ) := (S.filter fun a => p ∣ a+b) ∪ (S.filter fun a => p ∣ a+c)
  let T := z.primesLE.biUnion bad
  have hbad (p) (hp : p ∈ z.primesLE) : (bad p).card ≤ 2 := by
    have hpr := (Nat.mem_primesLE.mp hp).2
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add
      (base_bad_one h hb hpr n) (base_bad_one h hc hpr n))
  have hpc : z.primesLE.card ≤ z := by
    have hs : z.primesLE ⊆ Finset.Ioc 0 z := by
      intro p hp
      have hq := Nat.mem_primesLE.mp hp
      exact Finset.mem_Ioc.mpr ⟨hq.2.pos, hq.1⟩
    simpa only [Nat.card_Ioc, Nat.sub_zero] using Finset.card_le_card hs
  have hT : T.card ≤ 2*z := calc
    T.card ≤ ∑ p ∈ z.primesLE, (bad p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ z.primesLE, 2 := Finset.sum_le_sum hbad
    _ = 2 * z.primesLE.card := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ 2*z := Nat.mul_le_mul_left _ hpc
  have hlt : ∀ a ∈ S \ T, a < n+1 := by
    intro a ha
    exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).1
  refine ⟨(S \ T).attachFin hlt, ?_, ?_⟩
  · rw [Finset.card_attachFin]
    exact Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add_left hT _)
  · intro x hx p hp
    obtain ⟨ha,hnot⟩ := Finset.mem_sdiff.mp ((Finset.mem_attachFin hlt).mp hx)
    constructor
    · intro hd
      exact hnot (Finset.mem_biUnion.mpr
        ⟨p, hp, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha,hd⟩)⟩)
    · intro hd
      exact hnot (Finset.mem_biUnion.mpr
        ⟨p, hp, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha,hd⟩)⟩)

private lemma base_survivors (ls : PublishedAdditiveLargeSieve) {C : ℝ}
    (hm : MertensEstimate C) {b c n z D Q : ℕ} (hD : 2 ≤ D)
    (hb : b ≤ D) (hc : c ≤ D) (hne : b ≠ c) (hz : D ≤ z)
    (hQ : 1 < Q) (hcost : Real.log z + C ≤ Real.log Q / 4)
    (U : Finset (Fin (n + 1)))
    (ha : ∀ x ∈ U, ∀ p ∈ z.primesLE, (¬p ∣ x.val + b) ∧ (¬p ∣ x.val + c)) :
    Real.exp (-(2 * baseLoss C D)) * Real.log z ^ 2 / 2 * U.card ≤
      ((n : ℝ) + 1) + (Q : ℝ)^2 := by
  let p := baseEnum (z.primesLE \ D.primesLE)
  have hlarge (i) : D < p i := (base_p_info i).1
  have hprime (i) : (p i).Prime := (base_p_info i).2.2
  let : ∀ i, Fact (p i).Prime := fun i => ⟨hprime i⟩
  have hcop : Pairwise fun i j => (p i).Coprime (p j) :=
    fun i j hij => (Nat.coprime_primes (hprime i) (hprime j)).mpr
      (fun hh => hij (base_p_inj _ hh))
  let S (i) := baseMask (p i) b c
  have hS (i) : (S i).card = p i - 2 :=
    base_mask_card (lt_of_le_of_lt hb (hlarge i)) (lt_of_le_of_lt hc (hlarge i)) hne
  have hu (x) (hx : x ∈ U) (i) : (x.val : ZMod (p i)) ∈ S i := by
    have hx' := ha x hx (p i) (Nat.mem_primesLE.mpr (base_p_info i).2)
    exact base_mask_mem hx'.1 hx'.2
  have hi := base_sieve ls p (fun i => lt_of_le_of_lt hD (hlarge i))
    hcop S hS hQ.le (Nat.succ_pos n) U hu
  rw [Nat.cast_succ] at hi
  exact le_trans (mul_le_mul_of_nonneg_right (base_retained hm hD hz hQ hcost)
    (Nat.cast_nonneg _)) hi

private lemma base_scales (D : ℕ) (hD : 2 ≤ D) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ ∃ z Q : ℕ,
      D ≤ z ∧ 1 < Q ∧ Real.log z + C ≤ Real.log Q / 4 ∧
      Real.log n / 40 ≤ Real.log z ∧ (Q : ℝ)^2 ≤ n ∧
      2 * (z : ℝ) * Real.log n ^ 2 ≤ 16 * (n : ℝ) := by
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2 : ℕ), ht.eventually (eventually_ge_atTop (40:ℝ)),
    ht.eventually (eventually_ge_atTop (40 * Real.log D)),
    ht.eventually (eventually_ge_atTop (40 * C))] with n hn h1 h2 h3
  let L := Real.log n
  change 40 ≤ L at h1
  change 40 * Real.log D ≤ L at h2
  change 40 * C ≤ L at h3
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hL2 : Real.log 2 < 1 := by
    have h := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)
    exact (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 2)).mpr (by linarith only [h])
  let z := ⌊Real.exp (L / 20)⌋₊
  let Q := ⌊Real.exp (L / 2)⌋₊
  obtain ⟨hz, hzl, hzu⟩ := floor_exp_log_bounds (L / 20) (by linarith only [h1])
  obtain ⟨hq, hql, _⟩ := floor_exp_log_bounds (L / 2) (by linarith only [h1])
  have hzh : L / 40 ≤ Real.log z := by
    change L / 20 - Real.log 2 ≤ Real.log z at hzl
    linarith only [h1, hzl, hL2]
  change 1 ≤ Q at hq
  change L / 2 - Real.log 2 ≤ Real.log Q at hql
  have hQ : 1 < Q := by
    by_contra! h
    rw [le_antisymm h hq, Nat.cast_one, Real.log_one] at hql
    linarith only [h1, hql, hL2]
  have hD' : D ≤ z := by
    have hposD : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
    have hposZ : (0 : ℝ) < z := by exact_mod_cast (show 0 < z from hz)
    have := (Real.log_le_log_iff hposD hposZ).mp (by linarith only [h2, hzh])
    exact_mod_cast this
  have hsq : Real.exp (L / 2) ^ 2 = n := by
    rw [sq, ← Real.exp_add, add_halves, Real.exp_log hn']
  have hcost : Real.log z + C ≤ Real.log Q / 4 := by
    change Real.log z ≤ L / 20 at hzu
    linarith only [h1, h3, hzu, hql, hL2]
  refine ⟨hn, z, Q, hD', hQ, hcost, hzh, ?_, ?_⟩
  · apply le_trans _ hsq.le
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.exp_pos _).le) 2
  · have hZ : (z : ℝ) ≤ Real.exp (L / 2) :=
      (Nat.floor_le (Real.exp_pos (L / 20)).le).trans
        (Real.exp_le_exp.mpr (by linarith only [h1]))
    have hlog : L^2 ≤ 8 * Real.exp (L / 2) := by
      have h := Real.quadratic_le_exp_of_nonneg (by linarith only [h1] : 0 ≤ L/2)
      linarith only [h, h1]
    calc
      2 * (z : ℝ) * L^2 ≤ 2 * Real.exp (L/2) * (8 * Real.exp (L/2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hZ (by norm_num)) hlog (sq_nonneg _)
          (by positivity)
      _ = 16 * Real.exp (L/2)^2 := by ring
      _ = 16 * n := by rw [hsq]

private lemma base_rescale {n Q z m u : ℕ} {a : ℝ} (ha : 0 < a) (hn : 2 ≤ n)
    (hL : Real.log n / 40 ≤ Real.log z) (hQ : (Q : ℝ)^2 ≤ n)
    (hdelete : 2 * (z : ℝ) * Real.log n ^ 2 ≤ 16 * (n : ℝ))
    (hcard : m ≤ u + 2*z)
    (hs : a * Real.log z ^ 2 / 2 * u ≤ ((n : ℝ) + 1) + (Q : ℝ)^2) :
    (m : ℝ) ≤ (9600 / a + 16) * (n : ℝ) / Real.log n ^ 2 := by
  have hn' : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hl := Real.log_pos hn'
  have hl2 := pow_le_pow_left₀ (div_nonneg hl.le (by norm_num)) hL 2
  have hsize : a * ((u : ℝ) * Real.log n ^ 2) ≤ 9600 * (n : ℝ) := by
    have hbound := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hl2 ha.le) (Nat.cast_nonneg (α := ℝ) u)
    linarith only [hbound, hs, hQ, hn']
  have hsize' : (u : ℝ) * Real.log n ^ 2 ≤ 9600 / a * (n : ℝ) := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ ha).mpr (by linarith only [hsize])
  have hc : (m : ℝ) ≤ u + 2 * (z : ℝ) := by exact_mod_cast hcard
  apply (le_div_iff₀ (pow_pos hl 2)).mpr
  calc
    (m : ℝ) * Real.log n ^ 2 ≤ (u + 2 * (z : ℝ)) * Real.log n ^ 2 :=
      mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ ≤ (9600 / a + 16) * (n : ℝ) := by
      rw [add_mul, add_mul]
      exact add_le_add hsize' hdelete

theorem thin_of (ls : PublishedAdditiveLargeSieve) {C : ℝ} (hm : MertensEstimate C)
    {A B : Set ℕ} (h : Candidate A B) : Thin A := by
  obtain ⟨b, hb, c, hc, hbc⟩ := h.right.nontrivial
  let D := b + c + 2
  have hD : 2 ≤ D := by unfold D; omega
  let a := Real.exp (-(2 * baseLoss C D))
  have ha : 0 < a := Real.exp_pos _
  refine ⟨9600 / a + 16, by positivity, ?_⟩
  filter_upwards [base_scales D hD C] with n hn
  obtain ⟨hn, z, Q, hz, hQ, hcost, hL, hq, hdel⟩ := hn
  obtain ⟨U, hcard, hu⟩ := base_remove h hb hc n z
  have hs := base_survivors ls hm hD (by unfold D; omega : b ≤ D) (by unfold D; omega : c ≤ D)
    hbc hz hQ hcost U hu
  exact base_rescale ha hn hL hq hdel hcard hs

end E432
