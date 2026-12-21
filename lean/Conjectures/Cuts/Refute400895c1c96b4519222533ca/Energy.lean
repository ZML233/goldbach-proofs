import Conjectures.Cuts.Refute400895c1c96b4519222533ca.Core
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TailSparsePairSum

/- OpenAI, The additive indecomposability of the primes, Section 5.
   Two independent extensions of the active coordinates let the
   integer energy estimates use all primes up to the sieve radius.
   The pairwise coprimality condition controls the discarded residues.
   Each side uses the public OAI.Ostmann integer_complementary_energy_budgets
   on a separate full family, with a single integer on the other side. -/

namespace E432
open Filter OAI.Ostmann

noncomputable def energyTail (A B : Set ℕ) (lo X : ℕ) {n : ℕ} (p : Fin n → ℕ) : Finset ℤ :=
  (negativeSummandTail B lo X).filter fun x =>
    ∀ i, (x : ZMod (p i)) ∉ tailDensityMask A 0 (p i)

theorem energyTail_subset (A B : Set ℕ) (lo X : ℕ) {n : ℕ} (p : Fin n → ℕ) :
    energyTail A B lo X p ⊆ negativeSummandTail B lo X :=
  Finset.filter_subset _ _

theorem energyTail_mem {A B : Set ℕ} {lo X : ℕ} {n : ℕ} {p : Fin n → ℕ}
    [∀ i, Fact (p i).Prime] {x : ℤ} (hx : x ∈ energyTail A B lo X p) (i : Fin n) :
    (x : ZMod (p i)) ∈ Finset.univ \ tailDensityMask A 0 (p i) :=
  Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2 i⟩

private theorem energyMaskSource {A : Set ℕ} {q : ℕ} {z : ZMod q}
    (h : z ∈ tailDensityMask A 0 q) : ∃ a ∈ A, (a : ZMod q) = z := by
  classical
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨a, ha, he⟩ := (Finset.mem_filter.mp hr).2
  exact ⟨a, ha.1, he⟩

private theorem energyMaskDvd {q a b : ℕ}
    (h : (a : ZMod q) = ((-(b : ℤ) : ℤ) : ZMod q)) : q ∣ a+b := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, h, Int.cast_neg, Int.cast_natCast,
    neg_add_cancel]

private theorem energyBadCard {A B : Set ℕ} (h : Candidate A B)
    (lo X q : ℕ) (hq : q.Prime) :
    ((negativeSummandTail B lo X).filter
      (fun x : ℤ => (x : ZMod q) ∈ tailDensityMask A 0 q)).card ≤ q := by
  classical
  let _ : Fact q.Prime := ⟨hq⟩
  let D := (negativeSummandTail B lo X).filter
    (fun x : ℤ => (x : ZMod q) ∈ tailDensityMask A 0 q)
  have hi : Set.InjOn (fun x : ℤ => (x : ZMod q)) (D : Set ℤ) := by
    intro x hx y hy hxy
    obtain ⟨hx₁, hx₂⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy₁, _⟩ := Finset.mem_filter.mp hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy₁
    obtain ⟨a, ha, haz⟩ := energyMaskSource hx₂
    have he := h.unique hq ha (Finset.mem_filter.mp hb).2 ha (Finset.mem_filter.mp hv).2
      (energyMaskDvd haz) (energyMaskDvd (haz.trans hxy))
    rw [Nat.add_left_cancel he]
  have hc := Finset.card_le_card_of_injOn (fun x : ℤ => (x : ZMod q))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _) hi
  simpa only [Finset.card_univ, ZMod.card] using hc

theorem energyTail_loss {A B : Set ℕ} (h : Candidate A B) (lo X : ℕ)
    {n : ℕ} (p : Fin n → ℕ) [∀ i, Fact (p i).Prime] :
    ((negativeSummandTail B lo X) \ energyTail A B lo X p).card ≤ ∑ i, p i := by
  classical
  let D := negativeSummandTail B lo X
  let bad (i : Fin n) := D.filter (fun x : ℤ => (x : ZMod (p i)) ∈ tailDensityMask A 0 (p i))
  have hsub : D \ energyTail A B lo X p ⊆ Finset.univ.biUnion bad := by
    intro x hx
    obtain ⟨hD, hout⟩ := Finset.mem_sdiff.mp hx
    have hn : ¬ ∀ i, (x : ZMod (p i)) ∉ tailDensityMask A 0 (p i) :=
      fun v => hout (Finset.mem_filter.mpr ⟨hD, v⟩)
    obtain ⟨i, hi⟩ := not_forall.mp hn
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨hD, not_not.mp hi⟩⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun i _ => energyBadCard h lo X (p i) Fact.out))

private theorem energyWitness {A B : Set ℕ} (h : Candidate A B) (Q : ℕ) :
    ∃ x : ℤ, ∀ q : ℕ, q.Prime → q ≤ Q →
      (x : ZMod q) ∈ tailDensityMask A 0 q ∧ -(x : ZMod q) ∉ tailDensityMask B 0 q := by
  classical
  have hmax (q : ℕ) : ∃ c : ℕ, ∀ a ∈ A, ∀ b ∈ B, q.Prime → q ∣ a+b → a ≤ c := by
    by_cases ex : ∃ a ∈ A, ∃ b ∈ B, q ∣ a+b
    · obtain ⟨a, ha, b, hb, hd⟩ := ex
      refine ⟨a+b, ?_⟩
      intro u hu v hv hq hd'
      rw [h.unique hq ha hb hu hv hd hd']
      exact Nat.le_add_right _ _
    · exact ⟨0, fun a ha b hb _ hd => (ex ⟨a, ha, b, hb, hd⟩).elim⟩
  choose c hc using hmax
  obtain ⟨a, ha, hab⟩ := h.left.exists_gt (Q+∑ q ∈ Nat.primesLE Q, c q)
  refine ⟨a, ?_⟩
  intro q hq hQ
  rw [Int.cast_natCast]
  constructor
  · have hm := mod_mem_tailSupport (N := 0) hq.pos ha (by omega)
    exact Finset.mem_image.mpr ⟨_, hm, ZMod.natCast_mod a q⟩
  · intro hv
    obtain ⟨b, hb, he⟩ := energyMaskSource hv
    have hd : q ∣ a+b := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, he, add_neg_cancel]
    have hu := hc q a ha b hb hq hd
    have hv' : c q ≤ ∑ i ∈ Nat.primesLE Q, c i :=
      Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Nat.mem_primesLE.mpr ⟨hQ, hq⟩)
    omega

private noncomputable def energyNegative (B : Set ℕ) (q : ℕ) : Finset (ZMod q) :=
  (tailDensityMask B 0 q).image (fun y => -y)

private noncomputable def energyBlend (A B : Set ℕ) (P : Finset ℕ) (q : ℕ) [NeZero q] :
    Finset (ZMod q) :=
  if q ∈ P then Finset.univ \ tailDensityMask A 0 q else energyNegative B q

private theorem energyNegative_mem (B : Set ℕ) (q lo X : ℕ) (hq : 0 < q) (hqlo : q ≤ lo)
    {x : ℤ} (hx : x ∈ negativeSummandTail B lo X) :
    (x : ZMod q) ∈ energyNegative B q := by
  classical
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
  have hm := positiveSummandTail_mem_mask B 0 lo X q hq (by omega)
    (show (b : ℤ) ∈ positiveSummandTail B lo X from Finset.mem_image.mpr ⟨b, hb, rfl⟩)
  exact Finset.mem_image.mpr ⟨_, hm, (Int.cast_neg _).symm⟩

private theorem energyBlend_mem {A B : Set ℕ} {lo X Q n : ℕ} (p : Fin n → ℕ)
    (hlo : Q ≤ lo) {x : ℤ} (hx : x ∈ energyTail A B lo X p)
    (q : ℕ) [NeZero q] (hq : q.Prime) (hQ : q ≤ Q) :
    (x : ZMod q) ∈ energyBlend A B (Finset.univ.image p) q := by
  classical
  rw [energyBlend]
  split
  · rename_i he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2 i⟩
  · exact energyNegative_mem B q lo X hq.pos (hQ.trans hlo)
      (energyTail_subset A B lo X p hx)

private theorem energyBlend_dummy {A B : Set ℕ} (P : Finset ℕ) (q : ℕ) [NeZero q]
    (x : ℤ) (hx : (x : ZMod q) ∈ tailDensityMask A 0 q)
    (hx' : -(x : ZMod q) ∉ tailDensityMask B 0 q) :
    (x : ZMod q) ∉ energyBlend A B P q := by
  rw [energyBlend]
  split
  · exact fun h => (Finset.mem_sdiff.mp h).2 hx
  · intro h
    obtain ⟨z, hz, he⟩ := Finset.mem_image.mp h
    apply hx'
    rwa [← he, neg_neg]

private theorem energyMask_lt {q : ℕ} [NeZero q] {S : Finset (ZMod q)}
    {x : ZMod q} (hx : x ∉ S) : S.card < q := by
  simpa only [ZMod.card] using Finset.card_lt_univ_of_notMem hx

private noncomputable def energyRatio (A : Set ℕ) (q : ℕ) : ℝ :=
  ((Finset.range q \ tailSupport A 0 q).card : ℝ) / (tailSupport A 0 q).card

private noncomputable def energyOdds (A B : Set ℕ) (P : Finset ℕ) (q : ℕ) : ℝ :=
  if q ∈ P then (energyRatio A q)⁻¹ else energyRatio B q

private theorem energyBlend_ratio {A B : Set ℕ} (h : Candidate A B) (P : Finset ℕ)
    (q : ℕ) [NeZero q] (hq : 0 < q) (hcard : (tailDensityMask A 0 q).card < q) :
    energyOdds A B P q = (q : ℝ) / (energyBlend A B P q).card - 1 := by
  rw [energyOdds, energyBlend]
  split
  · rw [energyRatio, ← tailDensityMask_ratio h.left 0 q hq]
    exact complementary_field_card_ratio _ (tailDensityMask_nonempty h.left 0 q hq) hcard
  · rw [energyRatio, ← tailDensityMask_ratio h.right 0 q hq, energyNegative,
      Finset.card_image_of_injective _ neg_injective]

private theorem energyBlend_log {A B : Set ℕ} (P : Finset ℕ)
    {Q : ℕ} {R : ℝ}
    (hA : (∑ q ∈ Nat.primesLE Q, |Real.log (energyRatio A q)| / q) ≤ R / 32)
    (hB : (∑ q ∈ Nat.primesLE Q, |Real.log (energyRatio B q)| / q) ≤ R / 32) :
    (∑ q ∈ Nat.primesLE Q, |Real.log (energyOdds A B P q)| / q) ≤ R / 16 := by
  have hsum := add_le_add hA hB
  rw [← Finset.sum_add_distrib] at hsum
  refine le_trans (Finset.sum_le_sum ?_) (hsum.trans (by linarith only))
  intro q _
  rw [energyOdds]
  split
  · rw [Real.log_inv, abs_neg]
    exact le_add_of_nonneg_right (by positivity)
  · exact le_add_of_nonneg_left (by positivity)

private theorem energyRatio_pos {q : ℕ} {S : Finset (ZMod q)} (hn : S.Nonempty)
    (hsp : S.card < q) : 0 < (q : ℝ) / S.card - 1 := by
  apply sub_pos.mpr
  have h : 0 < (S.card : ℝ) := by exact_mod_cast hn.card_pos
  apply (one_lt_div h).mpr
  exact_mod_cast hsp

private theorem energyLift {n Q : ℕ} (p : Fin n → ℕ) [∀ i, Fact (p i).Prime]
    (hc : Pairwise (fun i j => (p i).Coprime (p j))) (hpQ : ∀ i, p i ≤ Q) :
    ∃ (m : ℕ) (q : Fin m → ℕ) (e : Fin n ↪ Fin m),
      (∀ i, (q i).Prime) ∧ Pairwise (fun i j => (q i).Coprime (q j)) ∧
      Finset.univ.image q = Nat.primesLE Q ∧ (fun i => q (e i)) = p := by
  classical
  let P := Nat.primesLE Q
  let f := P.equivFin
  let q : Fin P.card → ℕ := fun i => (f.symm i).val
  have hp (i : Fin n) : (p i).Prime := Fact.out
  have ip : Function.Injective p := by
    intro i j he
    by_contra hn
    have hh : Nat.Coprime (p i) (p j) := hc hn
    exact (hp i).coprime_iff_not_dvd.mp hh (dvd_of_eq he)
  let v : Fin n → P := fun i => ⟨p i, Nat.mem_primesLE.mpr ⟨hpQ i, hp i⟩⟩
  have iv : Function.Injective v := by
    intro i j h
    exact ip (congrArg Subtype.val h)
  let e : Fin n ↪ Fin P.card := ⟨f ∘ v, f.injective.comp iv⟩
  have hq (i : Fin P.card) : (q i).Prime := (Nat.mem_primesLE.mp (f.symm i).property).2
  refine ⟨P.card, q, e, hq, ?_, ?_, ?_⟩
  · intro i j hij
    exact (Nat.coprime_primes (hq i) (hq j)).mpr
      (fun h => hij (f.symm.injective (Subtype.ext h)))
  · ext r
    constructor
    · intro hr
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
      exact (f.symm i).property
    · intro hr
      let x : P := ⟨r, hr⟩
      refine Finset.mem_image.mpr ⟨f x, Finset.mem_univ _, ?_⟩
      exact congrArg Subtype.val (f.symm_apply_apply x)
  · funext i
    exact congrArg Subtype.val (f.symm_apply_apply (v i))

private theorem energyLowCongr {n : ℕ} (p q : Fin n → ℕ)
    [∀ i, NeZero (p i)] [∀ i, NeZero (q i)] (he : p = q)
    (S : ∀ r : ℕ, [NeZero r] → Finset (ZMod r)) (E : Finset ℤ) (K : ℕ) :
    countingVectorNorm (lowModeVector K (averagedCoordinates E
      (fun x => tensorPointCoordinates p (fun i => S (p i))
        (fun i => (x : ZMod (p i)))))) ^ 2 =
    countingVectorNorm (lowModeVector K (averagedCoordinates E
      (fun x => tensorPointCoordinates q (fun i => S (q i))
        (fun i => (x : ZMod (q i)))))) ^ 2 := by
  subst q
  rfl

private theorem energyGeneral (ls : PublishedAdditiveLargeSieve)
    {n X Q K : ℕ} (hQ : 1 ≤ Q)
    (p : Fin n → ℕ) [∀ i, Fact (p i).Prime]
    (hc : Pairwise (fun i j => (p i).Coprime (p j))) (hpQ : ∀ i, p i ≤ Q)
    (hprod : ∀ T : Finset (Fin n), T.card ≤ K → (∏ i ∈ T, p i) ≤ Q)
    (hsmall : ∀ T : Finset (Fin n), T.card ≤ K →
      (∑ q ∈ T.image p, (q : ℝ)⁻¹) ≤ 1 / 16)
    (R : ℝ) (hR : 0 < R) (κ : ℕ → ℝ)
    (hP : (∑ q ∈ Nat.primesLE Q, |Real.log (κ q)| / q) ≤ R / 16)
    (E : Finset ℤ) (hE : E.Nonempty) (J : ℤ)
    (hJ : ∀ x ∈ E, J ≤ x ∧ x < J + ((X+1 : ℕ) : ℤ))
    (S : ∀ r : ℕ, [NeZero r] → Finset (ZMod r))
    (hm : ∀ x ∈ E, ∀ r : ℕ, [NeZero r] → r.Prime → r ≤ Q → (x : ZMod r) ∈ S r)
    (y : ℤ) (hy : ∀ r : ℕ, [NeZero r] → r.Prime → r ≤ Q → (y : ZMod r) ∉ S r)
    (hk : ∀ r : ℕ, [NeZero r] → r.Prime → r ≤ Q → κ r = (r : ℝ) / (S r).card - 1) :
    ((Q : ℝ) / 16 * Real.exp (-R)) *
      countingVectorNorm (lowModeVector K (averagedCoordinates E
        (fun x => tensorPointCoordinates p (fun i => S (p i))
          (fun i => (x : ZMod (p i)))))) ^ 2 ≤
      (((X : ℝ) + 1) + (Q : ℝ) ^ 2) / E.card := by
  classical
  obtain ⟨m, q, e, hq, hcop, hcover, he⟩ := energyLift p hc hpQ
  let _ : ∀ i, Fact (q i).Prime := fun i => ⟨hq i⟩
  have hqQ (i : Fin m) : q i ≤ Q := by
    have hr := Finset.mem_image_of_mem q (Finset.mem_univ i)
    rw [hcover] at hr
    exact (Nat.mem_primesLE.mp hr).1
  have hfull (r : ℕ) (hr : r.Prime) (hQr : r ≤ Q) : ∃ i, q i = r := by
    have h : r ∈ Nat.primesLE Q := Nat.mem_primesLE.mpr ⟨hQr, hr⟩
    rw [← hcover] at h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    exact ⟨i, hi⟩
  have hS (i : Fin m) : (S (q i)).Nonempty := by
    obtain ⟨x, hx⟩ := hE
    exact ⟨_, hm x hx (q i) (hq i) (hqQ i)⟩
  have hSp (i : Fin m) : (S (q i)).card < q i :=
    energyMask_lt (hy (q i) (hq i) (hqQ i))
  have hk' (i : Fin m) : κ (q i) = (q i : ℝ) / (S (q i)).card - 1 :=
    hk (q i) (hq i) (hqQ i)
  have hkpos : ∀ r ∈ Finset.univ.image q, 0 < κ r := by
    intro r hr
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
    rw [hk']
    exact energyRatio_pos (hS i) (hSp i)
  have hy' : ∀ z ∈ ({y} : Finset ℤ), ∀ i, (z : ZMod (q i)) ∈ Finset.univ \ S (q i) := by
    intro z hz i
    rw [Finset.mem_singleton.mp hz]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy (q i) (hq i) (hqQ i)⟩
  have hrange : ∀ z ∈ ({y} : Finset ℤ), y ≤ z ∧ z < y + ((X+1 : ℕ) : ℤ) := by
    intro z hz
    rw [Finset.mem_singleton.mp hz]
    omega
  have hprod' : ∀ T : Finset (Fin n), T.card ≤ K → (∏ i ∈ T, q (e i)) ≤ Q := by
    simpa only [← he] using hprod
  have hsmall' : ∀ T : Finset (Fin n), T.card ≤ K →
      (∑ r ∈ T.image (fun i => q (e i)), (r : ℝ)⁻¹) ≤ 1 / 16 := by
    rw [he]
    exact hsmall
  have hlog : (∑ r ∈ Finset.univ.image q, |Real.log (κ r)| / r) ≤ R / 16 := by
    rwa [hcover]
  have hfin := (integer_complementary_energy_budgets ls (M := X+1) q hcop
    (fun i => S (q i)) hS hSp κ hkpos hk' hQ (Nat.succ_pos X) hfull E {y} hE
    (Finset.singleton_nonempty _) J y hJ hrange
    (fun x hx i => hm x hx (q i) (hq i) (hqQ i)) hy' e K hprod' hsmall' R hR hlog).1
  rw [← energyLowCongr (fun i => q (e i)) p he S E K]
  simpa only [Nat.cast_add, Nat.cast_one] using hfin

theorem energyBudgets (ls : PublishedAdditiveLargeSieve) {A B : Set ℕ} (h : Candidate A B)
    (lo X Q K : ℕ) (hQ : 1 ≤ Q) (hlo : Q ≤ lo)
    {n : ℕ} (p : Fin n → ℕ) [∀ i, Fact (p i).Prime]
    (hc : Pairwise (fun i j => (p i).Coprime (p j))) (hpQ : ∀ i, p i ≤ Q)
    (hprod : ∀ T : Finset (Fin n), T.card ≤ 2 * K → (∏ i ∈ T, p i) ≤ Q)
    (hsmall : ∀ T : Finset (Fin n), T.card ≤ 2 * K →
      (∑ q ∈ T.image p, (q : ℝ)⁻¹) ≤ 1 / 16)
    (R : ℝ) (hR : 0 < R)
    (hPA : (∑ q ∈ Nat.primesLE Q, |Real.log (((Finset.range q \ tailSupport A 0 q).card : ℝ) /
      (tailSupport A 0 q).card)| / q) ≤ R / 32)
    (hPB : (∑ q ∈ Nat.primesLE Q, |Real.log (((Finset.range q \ tailSupport B 0 q).card : ℝ) /
      (tailSupport B 0 q).card)| / q) ≤ R / 32)
    (hE : (positiveSummandTail A lo X).Nonempty)
    (hF : (energyTail A B lo X p).Nonempty) :
    let α := (Q : ℝ) / 16 * Real.exp (-R)
    let D := ((X : ℝ) + 1) + (Q : ℝ) ^ 2
    let S := fun i => tailDensityMask A 0 (p i)
    (α * countingVectorNorm (lowModeVector (2 * K)
      (averagedCoordinates (positiveSummandTail A lo X)
        (fun x => tensorPointCoordinates p S (fun i => (x : ZMod (p i)))))) ^ 2 ≤
      D / (positiveSummandTail A lo X).card) ∧
    (α * countingVectorNorm (lowModeVector (2 * K)
      (averagedCoordinates (energyTail A B lo X p)
        (fun x => tensorPointCoordinates p (fun i => Finset.univ \ S i)
          (fun i => (x : ZMod (p i)))))) ^ 2 ≤
      D / (energyTail A B lo X p).card) := by
  classical
  obtain ⟨x, hx⟩ := energyWitness h Q
  obtain ⟨y, hy⟩ := energyWitness h.symm Q
  let P := Finset.univ.image p
  have hneg (r : ℕ) (hr : r.Prime) (hrQ : r ≤ Q) :
      ((-y : ℤ) : ZMod r) ∉ tailDensityMask A 0 r := by
    rw [Int.cast_neg]
    exact (hy r hr hrQ).2
  have hpos (r : ℕ) [NeZero r] (hr : r.Prime) (hrQ : r ≤ Q) :
      (x : ZMod r) ∉ energyBlend A B P r :=
    energyBlend_dummy P r x (hx r hr hrQ).1 (hx r hr hrQ).2
  have hPA' : (∑ q ∈ Nat.primesLE Q, |Real.log (energyRatio A q)| / q) ≤ R / 16 :=
    hPA.trans (by linarith only [hR])
  have hPB' : (∑ q ∈ Nat.primesLE Q, |Real.log (energyOdds A B P q)| / q) ≤ R / 16 :=
    energyBlend_log P hPA hPB
  have hEA := energyGeneral ls (X := X) hQ p hc hpQ hprod hsmall R hR (energyRatio A) hPA'
    (positiveSummandTail A lo X) hE 0
    (fun z hz => by
      have ht := positiveSummandTail_bounds A lo X hz
      omega)
    (fun r _ => tailDensityMask A 0 r)
    (fun _ hz r _ hr hrQ => positiveSummandTail_mem_mask A 0 lo X r hr.pos (by omega) hz)
    (-y) (fun r _ => hneg r)
    (fun r _ hr _ => (tailDensityMask_ratio h.left 0 r hr.pos).symm)
  have hEB := energyGeneral ls (X := X) hQ p hc hpQ hprod hsmall R hR (energyOdds A B P) hPB'
    (energyTail A B lo X p) hF (-(X : ℤ))
    (fun z hz => by
      have ht := negativeSummandTail_bounds B lo X (energyTail_subset A B lo X p hz)
      omega)
    (energyBlend A B P)
    (fun _ hz r _ hr hrQ => energyBlend_mem p hlo hz r hr hrQ)
    x hpos (fun r _ hr hrQ =>
      energyBlend_ratio h P r hr.pos (energyMask_lt (hneg r hr hrQ)))
  have he : (fun i => energyBlend A B P (p i)) =
      (fun i => Finset.univ \ tailDensityMask A 0 (p i)) := by
    funext i
    have hi : p i ∈ P := Finset.mem_image_of_mem p (Finset.mem_univ i)
    simp only [energyBlend, hi, ↓reduceIte]
  rw [he] at hEB
  exact ⟨hEA, hEB⟩

end E432
