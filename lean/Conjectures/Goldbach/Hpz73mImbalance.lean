import Mathlib

theorem Conjectures.Goldbach.Hpz73mImbalance : (by
  classical
  exact
    ∀ (n M m e : ℕ) (f : Fin M → Fin (n+1) → (Fin (n+1) → Bool) → Bool)
      (L : (Fin (n+1) → Bool) → Finset (Fin M)),
      (∀ a i x y, (∀ j < i, x j = y j) → f a i x = f a i y) →
      (∀ x, (L x).card ≤ m) →
      (∀ a x, (Finset.univ.filter fun i => x i ≠ f a i x).card ≤ e → a ∈ L x) →
      M * (∑ k ∈ Finset.range (e+1), Nat.choose (n+1) k) +
        (M % 2)*Nat.choose n e ≤ 2^(n+1)*m) := by
  classical
  intro n M m e f L hcausal hLcard hLmem
  -- Pascal identity for cumulative binomial sums
  set C1 : ℕ := ∑ k ∈ Finset.range (e + 1), Nat.choose n k
  set C2 : ℕ := ∑ k ∈ Finset.range e, Nat.choose n k
  have hC1_eq : C1 = C2 + Nat.choose n e := Finset.sum_range_succ _ e
  have hC_sum : C1 + C2 = ∑ k ∈ Finset.range (e + 1), Nat.choose (n + 1) k := by
    have hrec : ∀ r : ℕ,
        (∑ k ∈ Finset.range (r + 1), Nat.choose n k) + (∑ k ∈ Finset.range r, Nat.choose n k) =
          ∑ k ∈ Finset.range (r + 1), Nat.choose (n + 1) k := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        have h1 : (∑ k ∈ Finset.range (r + 1 + 1), Nat.choose n k) =
            (∑ k ∈ Finset.range (r + 1), Nat.choose n k) + Nat.choose n (r + 1) :=
          Finset.sum_range_succ _ (r + 1)
        have h2 : (∑ k ∈ Finset.range (r + 1), Nat.choose n k) =
            (∑ k ∈ Finset.range r, Nat.choose n k) + Nat.choose n r :=
          Finset.sum_range_succ _ r
        have h3 : (∑ k ∈ Finset.range (r + 1 + 1), Nat.choose (n + 1) k) =
            (∑ k ∈ Finset.range (r + 1), Nat.choose (n + 1) k) + Nat.choose (n + 1) (r + 1) :=
          Finset.sum_range_succ _ (r + 1)
        have h4 : Nat.choose (n + 1) (r + 1) = Nat.choose n r + Nat.choose n (r + 1) :=
          Nat.choose_succ_succ n r
        omega
    exact hrec e
  -- Hamming ball cardinality on Fin n → Bool
  have hball_card : ∀ r : ℕ,
      (Finset.univ.filter fun w : Fin n → Bool =>
        (Finset.univ.filter fun j : Fin n => w j = true).card < r).card =
        ∑ k ∈ Finset.range r, Nat.choose n k := by
    intro r
    have hbiU : (Finset.univ.filter fun w : Fin n → Bool =>
          (Finset.univ.filter fun j : Fin n => w j = true).card < r) =
        (Finset.range r).biUnion (fun k =>
          Finset.univ.filter fun w : Fin n → Bool =>
            (Finset.univ.filter fun j : Fin n => w j = true).card = k) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range]
      exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨k, hk, heq⟩ => heq ▸ hk⟩
    rw [hbiU, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hpc : ((Finset.univ : Finset (Fin n)).powersetCard k).card = Nat.choose n k := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [← hpc]
      refine Finset.card_bij (fun w _ => Finset.univ.filter fun j : Fin n => w j = true) ?_ ?_ ?_
      · intro w hw
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hw).2⟩
      · intro w1 _ w2 _ heq
        funext j
        have hj : j ∈ (Finset.univ.filter fun j : Fin n => w1 j = true) ↔
            j ∈ (Finset.univ.filter fun j : Fin n => w2 j = true) := by rw [heq]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        cases h1 : w1 j <;> cases h2 : w2 j <;> simp_all
      · intro s hs
        rcases Finset.mem_powersetCard.mp hs with ⟨_, hsc⟩
        refine ⟨fun j => decide (j ∈ s), ?_, ?_⟩
        · have heq : (Finset.univ.filter fun j : Fin n => decide (j ∈ s) = true) = s := by
            ext j; simp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [heq]; exact hsc⟩
        · ext j; simp
    · intro k1 _ k2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  -- Error-pattern map Φ a : (Fin (n+1) → Bool) → (Fin (n+1) → Bool) is bijective
  let Φ : Fin M → (Fin (n + 1) → Bool) → (Fin (n + 1) → Bool) :=
    fun a x i => xor (x i) (f a i x)
  have hΦ_inj : ∀ a : Fin M, Function.Injective (Φ a) := by
    intro a x y hxy
    have hcoord : ∀ k : ℕ, ∀ hk : k < n + 1, x ⟨k, hk⟩ = y ⟨k, hk⟩ := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk
        have hprev : ∀ j : Fin (n + 1), j < ⟨k, hk⟩ → x j = y j := by
          intro j hj
          exact ih j.1 hj j.2
        have hfeq : f a ⟨k, hk⟩ x = f a ⟨k, hk⟩ y := hcausal a ⟨k, hk⟩ x y hprev
        have hxeq : xor (x ⟨k, hk⟩) (f a ⟨k, hk⟩ x) = xor (y ⟨k, hk⟩) (f a ⟨k, hk⟩ y) :=
          congrFun hxy ⟨k, hk⟩
        rw [hfeq] at hxeq
        cases hx : x ⟨k, hk⟩ <;> cases hy : y ⟨k, hk⟩ <;> cases hf : f a ⟨k, hk⟩ y <;> simp_all
    funext i
    exact hcoord i.1 i.2
  have hΦ_bij : ∀ a : Fin M, Function.Bijective (Φ a) := fun a =>
    Finite.injective_iff_bijective.mp (hΦ_inj a)
  -- Truthful first answer c a is independent of x
  let c : Fin M → Bool := fun a => f a 0 (fun _ => false)
  have hf0_eq : ∀ a x, f a 0 x = c a := by
    intro a x
    refine hcausal a 0 x (fun _ => false) ?_
    intro j hj
    exact absurd hj (Fin.not_lt_zero j)
  -- Choose majority bit b for c a
  set At : Finset (Fin M) := Finset.univ.filter fun a => c a = true
  set Af : Finset (Fin M) := Finset.univ.filter fun a => c a = false
  have hAtAf_card : At.card + Af.card = M := by
    have hdisj : Disjoint At Af := by
      rw [Finset.disjoint_left]
      intro a h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      rw [e1] at e2
      exact Bool.noConfusion e2
    have hunion : At ∪ Af = Finset.univ := by
      ext a
      simp only [At, Af, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases c a <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  let b : Bool := decide (Af.card ≤ At.card)
  set Amaj : Finset (Fin M) := Finset.univ.filter fun a => c a = b
  set Amin : Finset (Fin M) := Finset.univ.filter fun a => c a ≠ b
  have hmaj_min : Amaj.card + Amin.card = M ∧ Amin.card ≤ Amaj.card := by
    by_cases hcmp : Af.card ≤ At.card
    · have hb : b = true := by simp [b, hcmp]
      have h1 : Amaj = At := by ext a; simp [Amaj, At, hb]
      have h2 : Amin = Af := by
        ext a; simp only [Amin, Af, Finset.mem_filter, Finset.mem_univ, true_and, hb]
        cases c a <;> simp
      rw [h1, h2]
      exact ⟨hAtAf_card, hcmp⟩
    · have hb : b = false := by simp [b, hcmp]
      have h1 : Amaj = Af := by ext a; simp [Amaj, Af, hb]
      have h2 : Amin = At := by
        ext a; simp only [Amin, At, Finset.mem_filter, Finset.mem_univ, true_and, hb]
        cases c a <;> simp
      rw [h1, h2]
      exact ⟨by omega, by omega⟩
  -- Restrict transcripts to Xb = {x | x 0 = b}
  set Xb : Finset (Fin (n + 1) → Bool) := Finset.univ.filter fun x => x 0 = b
  have hXb_card : Xb.card = 2 ^ n := by
    have hcard_fn : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [← hcard_fn]
    refine Finset.card_bij (fun x _ j => x j.succ) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x hx y hy hxy
      funext i
      refine Fin.cases ?_ ?_ i
      · exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
      · intro j; exact congrFun hxy j
    · intro w _
      refine ⟨Fin.cons b w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
      funext j
      simp
  -- Helper: count error patterns z with z 0 = flag and weight(z) ≤ e
  have hwt_tail : ∀ z : Fin (n + 1) → Bool,
      (Finset.univ.filter fun i : Fin (n + 1) => z i = true).card =
        (if z 0 = true then 1 else 0) +
          (Finset.univ.filter fun j : Fin n => z j.succ = true).card := by
    intro z
    set Sfull := Finset.univ.filter fun i : Fin (n + 1) => z i = true
    set Stail := Finset.univ.filter fun j : Fin n => z j.succ = true
    have herase_eq : (Sfull.erase 0).card = Stail.card := by
      refine Finset.card_bij (fun i hi => Fin.pred i (Finset.mem_erase.mp hi).1) ?_ ?_ ?_
      · intro i hi
        have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
        have hzi : z i = true := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa [Fin.succ_pred i hi0] using hzi
      · intro i1 hi1 i2 hi2 heq
        have h1 : i1 ≠ 0 := (Finset.mem_erase.mp hi1).1
        have h2 : i2 ≠ 0 := (Finset.mem_erase.mp hi2).1
        have hs := congrArg Fin.succ heq
        rwa [Fin.succ_pred i1 h1, Fin.succ_pred i2 h2] at hs
      · intro j hj
        have hzj : z j.succ = true := (Finset.mem_filter.mp hj).2
        refine ⟨j.succ, ?_, Fin.pred_succ j⟩
        exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzj⟩⟩
    by_cases hz0 : z 0 = true
    · have h0mem : 0 ∈ Sfull := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz0⟩
      have hcard := Finset.card_erase_add_one h0mem
      simp only [hz0, ↓reduceIte]
      omega
    · have h0not : 0 ∉ Sfull := by
        simp [Sfull, hz0]
      rw [Finset.erase_eq_of_notMem h0not] at herase_eq
      simp [hz0, herase_eq]
  -- Count valid transcripts in Xb for a given target a
  have hcount_a : ∀ a : Fin M,
      (Xb.filter fun x => (Finset.univ.filter fun i => x i ≠ f a i x).card ≤ e).card =
        if c a = b then C1 else C2 := by
    intro a
    set Ea := Xb.filter fun x => (Finset.univ.filter fun i => x i ≠ f a i x).card ≤ e
    have hxor_iff : ∀ x i, (x i ≠ f a i x) ↔ (Φ a x i = true) := by
      intro x i
      dsimp only [Φ]
      cases x i <;> cases f a i x <;> simp
    have hwt_eq : ∀ x, (Finset.univ.filter fun i => x i ≠ f a i x).card =
        (Finset.univ.filter fun i => Φ a x i = true).card := by
      intro x
      simp only [hxor_iff]
    by_cases hca : c a = b
    · simp only [hca, ↓reduceIte]
      dsimp only [C1]
      rw [← hball_card (e + 1)]
      refine Finset.card_bij (fun x _ j => Φ a x j.succ) ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxXb, hxe⟩
        have hx0 : x 0 = b := (Finset.mem_filter.mp hxXb).2
        have hΦ0 : Φ a x 0 = false := by
          dsimp only [Φ]
          rw [hx0, hf0_eq, hca]
          cases b <;> rfl
        have hwt := hwt_tail (Φ a x)
        rw [hΦ0] at hwt
        rw [hwt_eq] at hxe
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hwt
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
      · intro x1 hx1 x2 hx2 htail
        apply hΦ_inj a
        funext i
        refine Fin.cases ?_ ?_ i
        · have hx10 : x1 0 = b := (Finset.mem_filter.mp (Finset.mem_filter.mp hx1).1).2
          have hx20 : x2 0 = b := (Finset.mem_filter.mp (Finset.mem_filter.mp hx2).1).2
          dsimp only [Φ]
          rw [hx10, hx20, hf0_eq, hf0_eq]
        · intro j; exact congrFun htail j
      · intro w hw
        have hwt_w : (Finset.univ.filter fun j : Fin n => w j = true).card < e + 1 :=
          (Finset.mem_filter.mp hw).2
        rcases (hΦ_bij a).2 (Fin.cons false w) with ⟨x, hx⟩
        refine ⟨x, ?_, ?_⟩
        · have hΦ0 : Φ a x 0 = false := by simp [hx]
          have hx0 : x 0 = b := by
            dsimp only [Φ] at hΦ0
            rw [hf0_eq, hca] at hΦ0
            cases hx0' : x 0 <;> cases hb' : b <;> simp_all
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0⟩, ?_⟩
          rw [hwt_eq, hwt_tail, hx]
          simp only [Fin.cons_zero, Bool.false_eq_true, ↓reduceIte, zero_add, Fin.cons_succ]
          omega
        · funext j
          simp [hx]
    · simp only [hca, ↓reduceIte]
      dsimp only [C2]
      rw [← hball_card e]
      refine Finset.card_bij (fun x _ j => Φ a x j.succ) ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxXb, hxe⟩
        have hx0 : x 0 = b := (Finset.mem_filter.mp hxXb).2
        have hΦ0 : Φ a x 0 = true := by
          dsimp only [Φ]
          rw [hx0, hf0_eq]
          cases hca' : c a <;> cases hb' : b <;> simp_all
        have hwt := hwt_tail (Φ a x)
        rw [hΦ0] at hwt
        rw [hwt_eq] at hxe
        simp only [↓reduceIte] at hwt
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
      · intro x1 hx1 x2 hx2 htail
        apply hΦ_inj a
        funext i
        refine Fin.cases ?_ ?_ i
        · have hx10 : x1 0 = b := (Finset.mem_filter.mp (Finset.mem_filter.mp hx1).1).2
          have hx20 : x2 0 = b := (Finset.mem_filter.mp (Finset.mem_filter.mp hx2).1).2
          dsimp only [Φ]
          rw [hx10, hx20, hf0_eq, hf0_eq]
        · intro j; exact congrFun htail j
      · intro w hw
        have hwt_w : (Finset.univ.filter fun j : Fin n => w j = true).card < e :=
          (Finset.mem_filter.mp hw).2
        rcases (hΦ_bij a).2 (Fin.cons true w) with ⟨x, hx⟩
        refine ⟨x, ?_, ?_⟩
        · have hΦ0 : Φ a x 0 = true := by simp [hx]
          have hx0 : x 0 = b := by
            dsimp only [Φ] at hΦ0
            rw [hf0_eq] at hΦ0
            cases hx0' : x 0 <;> cases hca' : c a <;> cases hb' : b <;> simp_all
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0⟩, ?_⟩
          rw [hwt_eq, hwt_tail, hx]
          simp only [Fin.cons_zero, ↓reduceIte, Fin.cons_succ]
          omega
        · funext j
          simp [hx]
  -- Double counting over (a, x) ∈ Fin M × Xb
  have hdouble : Amaj.card * C1 + Amin.card * C2 ≤ 2 ^ n * m := by
    have hL : ∑ a : Fin M, (Xb.filter fun x =>
          (Finset.univ.filter fun i => x i ≠ f a i x).card ≤ e).card =
        Amaj.card * C1 + Amin.card * C2 := by
      simp_rw [hcount_a]
      have hsplit : ∑ a : Fin M, (if c a = b then C1 else C2) =
          (∑ a : Fin M, if c a = b then C1 else 0) +
          (∑ a : Fin M, if c a ≠ b then C2 else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases h : c a = b <;> simp [h]
      rw [hsplit]
      simp only [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      rfl
    have hle_sum : ∑ a : Fin M, (Xb.filter fun x =>
          (Finset.univ.filter fun i => x i ≠ f a i x).card ≤ e).card ≤
        ∑ x ∈ Xb, (L x).card := by
      have h1 : ∀ a : Fin M,
          (Xb.filter fun x => (Finset.univ.filter fun i => x i ≠ f a i x).card ≤ e).card ≤
            (Xb.filter fun x => a ∈ L x).card := by
        intro a
        refine Finset.card_le_card fun x hx => ?_
        rcases Finset.mem_filter.mp hx with ⟨hxXb, hxe⟩
        exact Finset.mem_filter.mpr ⟨hxXb, hLmem a x hxe⟩
      calc ∑ a : Fin M, (Xb.filter fun x =>
              (Finset.univ.filter fun i => x i ≠ f a i x).card ≤ e).card
          ≤ ∑ a : Fin M, (Xb.filter fun x => a ∈ L x).card :=
            Finset.sum_le_sum fun a _ => h1 a
        _ = ∑ a : Fin M, ∑ x ∈ Xb, if a ∈ L x then 1 else 0 := by
            simp_rw [Finset.card_filter]
        _ = ∑ x ∈ Xb, ∑ a : Fin M, if a ∈ L x then 1 else 0 := Finset.sum_comm
        _ = ∑ x ∈ Xb, (L x).card := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.card_filter]
            congr 1
            ext a
            simp
    have hR : ∑ x ∈ Xb, (L x).card ≤ 2 ^ n * m := by
      calc ∑ x ∈ Xb, (L x).card ≤ ∑ _x ∈ Xb, m := Finset.sum_le_sum fun x _ => hLcard x
        _ = Xb.card * m := by rw [Finset.sum_const, smul_eq_mul]
        _ = 2 ^ n * m := by rw [hXb_card]
    omega
  -- Final arithmetic combining parity and Pascal identity
  rcases hmaj_min with ⟨hsumM, hge⟩
  set p := Amaj.card
  set q := Amin.card
  set r := p - q
  have hp_eq : p = q + r := by omega
  have hM_eq : M = 2 * q + r := by omega
  have hmod_le : M % 2 ≤ r := by omega
  have hpow2 : 2 ^ (n + 1) * m = 2 * (2 ^ n * m) := by ring
  rw [← hC_sum, hpow2]
  have halg : M * (C1 + C2) + r * Nat.choose n e = 2 * (p * C1 + q * C2) := by
    rw [hC1_eq, hp_eq, hM_eq]
    ring
  have hmono : M * (C1 + C2) + M % 2 * Nat.choose n e ≤ M * (C1 + C2) + r * Nat.choose n e :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ hmod_le) _
  omega
