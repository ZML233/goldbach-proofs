import Mathlib

namespace HilbertSingularDecisionAux

/-! ### Section 1: Reused `Primrec` arithmetic on `ℤ`, `ℕ`, and `ℚ` -/

lemma int_encode_ofNat (n : ℕ) : Encodable.encode (Int.ofNat n) = 2 * n := by
  change Nat.bit false n = 2 * n
  simp

lemma int_encode_natCast (n : ℕ) : Encodable.encode (n : ℤ) = 2 * n :=
  int_encode_ofNat n

lemma int_encode_negSucc (n : ℕ) : Encodable.encode (Int.negSucc n) = 2 * n + 1 := by
  change Nat.bit true n = 2 * n + 1
  simp

lemma int_natAbs_eq_encode (z : ℤ) : z.natAbs = (Encodable.encode z + 1) / 2 := by
  cases z with
  | ofNat n =>
    rw [int_encode_ofNat]
    simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast]
    omega
  | negSucc n =>
    rw [int_encode_negSucc]
    simp only [Int.natAbs_negSucc]
    omega

lemma int_natAbs_le_iff_encode_lt (z : ℤ) (B : ℕ) :
    z.natAbs ≤ B ↔ Encodable.encode z < 2 * B + 1 := by
  cases z with
  | ofNat n =>
    rw [int_encode_ofNat]
    simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast]
    omega
  | negSucc n =>
    rw [int_encode_negSucc]
    simp only [Int.natAbs_negSucc]
    omega

lemma primrec_int_natAbs : Primrec Int.natAbs :=
  (Primrec.nat_div.comp (Primrec.nat_add.comp Primrec.encode (Primrec.const 1))
    (Primrec.const 2)).of_eq fun z => (int_natAbs_eq_encode z).symm

lemma primrec_int_ofNat : Primrec (Int.ofNat : ℕ → ℤ) :=
  Primrec.encode_iff.mp <|
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).of_eq fun n => (int_encode_ofNat n).symm

lemma primrec_int_ofNat_denumerable : Primrec (Denumerable.ofNat ℤ) :=
  Primrec.encode_iff.mp <| Primrec.id.of_eq fun n => (Denumerable.encode_ofNat (α := ℤ) n).symm

lemma primrec_int_neg : Primrec (Neg.neg : ℤ → ℤ) := by
  refine Primrec.encode_iff.mp ?_
  have h1 : Primrec (fun z : ℤ =>
      if Encodable.encode z = 0 then 0
      else if Encodable.encode z % 2 = 0 then Encodable.encode z - 1
      else Encodable.encode z + 1) := by
    refine Primrec.ite (Primrec.eq.comp Primrec.encode (Primrec.const 0)) (Primrec.const 0) ?_
    refine Primrec.ite
      (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.encode (Primrec.const 2)) (Primrec.const 0))
      (Primrec.nat_sub.comp Primrec.encode (Primrec.const 1))
      (Primrec.nat_add.comp Primrec.encode (Primrec.const 1))
  refine h1.of_eq fun z => ?_
  cases z with
  | ofNat n =>
    cases n with
    | zero =>
      have h0 : Encodable.encode (0 : ℤ) = 0 := by simpa using int_encode_natCast 0
      simp [h0]
    | succ k =>
      have hneg : -(Int.ofNat (k + 1)) = Int.negSucc k := rfl
      rw [hneg, int_encode_ofNat, int_encode_negSucc]
      have hne : 2 * (k + 1) ≠ 0 := by omega
      have hmod : 2 * (k + 1) % 2 = 0 := by omega
      simp [hne, hmod]
      omega
  | negSucc k =>
    have hneg : -(Int.negSucc k) = Int.ofNat (k + 1) := rfl
    rw [hneg, int_encode_negSucc, int_encode_ofNat]
    have hne : 2 * k + 1 ≠ 0 := by omega
    have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
    simp only [hne, hmod, ↓reduceIte]
    omega

lemma primrec_int_isNeg : PrimrecPred (fun z : ℤ => Encodable.encode z % 2 = 1) :=
  Primrec.eq.comp (Primrec.nat_mod.comp Primrec.encode (Primrec.const 2)) (Primrec.const 1)

lemma primrec_int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  have h : Primrec (fun p : ℤ × ℤ =>
      if Encodable.encode p.1 % 2 = 1 then
        if Encodable.encode p.2 % 2 = 1 then
          -(Int.ofNat (p.1.natAbs + p.2.natAbs))
        else if p.1.natAbs ≤ p.2.natAbs then
          Int.ofNat (p.2.natAbs - p.1.natAbs)
        else
          -(Int.ofNat (p.1.natAbs - p.2.natAbs))
      else
        if Encodable.encode p.2 % 2 = 1 then
          if p.2.natAbs ≤ p.1.natAbs then
            Int.ofNat (p.1.natAbs - p.2.natAbs)
          else
            -(Int.ofNat (p.2.natAbs - p.1.natAbs))
        else
          Int.ofNat (p.1.natAbs + p.2.natAbs)) := by
    have hA : Primrec (fun p : ℤ × ℤ => p.1.natAbs) := primrec_int_natAbs.comp Primrec.fst
    have hB : Primrec (fun p : ℤ × ℤ => p.2.natAbs) := primrec_int_natAbs.comp Primrec.snd
    refine Primrec.ite (primrec_int_isNeg.comp Primrec.fst) ?_ ?_
    · refine Primrec.ite (primrec_int_isNeg.comp Primrec.snd)
        (primrec_int_neg.comp (primrec_int_ofNat.comp (Primrec.nat_add.comp hA hB))) ?_
      exact Primrec.ite (Primrec.nat_le.comp hA hB)
        (primrec_int_ofNat.comp (Primrec.nat_sub.comp hB hA))
        (primrec_int_neg.comp (primrec_int_ofNat.comp (Primrec.nat_sub.comp hA hB)))
    · refine Primrec.ite (primrec_int_isNeg.comp Primrec.snd) ?_
        (primrec_int_ofNat.comp (Primrec.nat_add.comp hA hB))
      exact Primrec.ite (Primrec.nat_le.comp hB hA)
        (primrec_int_ofNat.comp (Primrec.nat_sub.comp hA hB))
        (primrec_int_neg.comp (primrec_int_ofNat.comp (Primrec.nat_sub.comp hB hA)))
  refine h.of_eq fun p => ?_
  rcases p with ⟨x, y⟩
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b =>
      simp only [Int.ofNat_eq_natCast, int_encode_natCast, Int.natAbs_natCast]
      simp
    | negSucc b =>
      simp only [Int.ofNat_eq_natCast, int_encode_natCast, int_encode_negSucc, Int.natAbs_natCast,
        Int.natAbs_negSucc]
      have h1 : 2 * a % 2 ≠ 1 := by omega
      have h2 : (2 * b + 1) % 2 = 1 := by omega
      simp only [h1, h2, ↓reduceIte]
      split_ifs with hle <;> omega
  | negSucc a =>
    cases y with
    | ofNat b =>
      simp only [Int.ofNat_eq_natCast, int_encode_natCast, int_encode_negSucc, Int.natAbs_natCast,
        Int.natAbs_negSucc]
      have h1 : (2 * a + 1) % 2 = 1 := by omega
      have h2 : 2 * b % 2 ≠ 1 := by omega
      simp only [h1, h2, ↓reduceIte]
      split_ifs with hle <;> omega
    | negSucc b =>
      simp only [int_encode_negSucc, Int.ofNat_eq_natCast, Int.natAbs_negSucc]
      have h1 : (2 * a + 1) % 2 = 1 := by omega
      have h2 : (2 * b + 1) % 2 = 1 := by omega
      simp only [h1, h2, ↓reduceIte]
      omega

lemma primrec_int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  have hA : Primrec (fun p : ℤ × ℤ => p.1.natAbs) := primrec_int_natAbs.comp Primrec.fst
  have hB : Primrec (fun p : ℤ × ℤ => p.2.natAbs) := primrec_int_natAbs.comp Primrec.snd
  have hprod : Primrec (fun p : ℤ × ℤ => Int.ofNat (p.1.natAbs * p.2.natAbs)) :=
    primrec_int_ofNat.comp (Primrec.nat_mul.comp hA hB)
  have h : Primrec (fun p : ℤ × ℤ =>
      if Encodable.encode p.1 % 2 = Encodable.encode p.2 % 2 then
        Int.ofNat (p.1.natAbs * p.2.natAbs)
      else
        -(Int.ofNat (p.1.natAbs * p.2.natAbs))) :=
    Primrec.ite
      (Primrec.eq.comp
        (Primrec.nat_mod.comp (Primrec.encode.comp Primrec.fst) (Primrec.const 2))
        (Primrec.nat_mod.comp (Primrec.encode.comp Primrec.snd) (Primrec.const 2)))
      hprod (primrec_int_neg.comp hprod)
  refine h.of_eq fun p => ?_
  rcases p with ⟨x, y⟩
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b =>
      simp only [Int.ofNat_eq_natCast, int_encode_natCast, Int.natAbs_natCast]
      have hmod : 2 * a % 2 = 2 * b % 2 := by omega
      simp [hmod]
    | negSucc b =>
      simp only [Int.ofNat_eq_natCast, int_encode_natCast, int_encode_negSucc, Int.natAbs_natCast,
        Int.natAbs_negSucc]
      have hmod : 2 * a % 2 ≠ (2 * b + 1) % 2 := by omega
      simp only [hmod, ↓reduceIte, Int.negSucc_eq]
      push_cast
      ring
  | negSucc a =>
    cases y with
    | ofNat b =>
      simp only [Int.ofNat_eq_natCast, int_encode_natCast, int_encode_negSucc, Int.natAbs_natCast,
        Int.natAbs_negSucc]
      have hmod : (2 * a + 1) % 2 ≠ 2 * b % 2 := by omega
      simp only [hmod, ↓reduceIte, Int.negSucc_eq]
      push_cast
      ring
    | negSucc b =>
      simp only [int_encode_negSucc, Int.ofNat_eq_natCast, Int.natAbs_negSucc]
      have hmod : (2 * a + 1) % 2 = (2 * b + 1) % 2 := by omega
      simp only [hmod, ↓reduceIte, Int.negSucc_eq]
      push_cast
      ring

lemma foldl_mul_range (x : ℤ) :
    ∀ n : ℕ, (List.range n).foldl (fun acc _ => acc * x) (1 : ℤ) = x ^ n
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.foldl_append, foldl_mul_range x n]
    simp [pow_succ]

lemma primrec_int_pow : Primrec₂ ((· ^ ·) : ℤ → ℕ → ℤ) := by
  have hstep : Primrec₂ (fun (p : ℤ × ℕ) (s : ℤ × ℕ) => s.1 * p.1) :=
    primrec_int_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)
  have h : Primrec (fun p : ℤ × ℕ => (List.range p.2).foldl (fun acc _ => acc * p.1) (1 : ℤ)) :=
    Primrec.list_foldl
      (Primrec.list_range.comp Primrec.snd)
      (Primrec.const (1 : ℤ))
      hstep
  exact h.of_eq fun p => foldl_mul_range p.1 p.2

lemma pos_coprime_iff_forall (a b : ℕ) :
    (0 < b ∧ a.Coprime b) ↔
      0 < b ∧ ∀ d ∈ List.range (b + 1), ¬ (2 ≤ d ∧ a % d = 0 ∧ b % d = 0) := by
  constructor
  · rintro ⟨hb, hcop⟩
    refine ⟨hb, fun d _ ⟨hd2, hda, hdb⟩ => ?_⟩
    have hd_dvd : d ∣ Nat.gcd a b :=
      Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hda) (Nat.dvd_of_mod_eq_zero hdb)
    rw [hcop.gcd_eq_one] at hd_dvd
    have := Nat.le_of_dvd Nat.one_pos hd_dvd
    omega
  · rintro ⟨hb, hall⟩
    refine ⟨hb, ?_⟩
    rw [Nat.Coprime]
    by_contra hg1
    set g := Nat.gcd a b
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a hb
    have hg_le : g ≤ b := Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)
    have hg_mem : g ∈ List.range (b + 1) := List.mem_range.mpr (by omega)
    exact hall g hg_mem ⟨by omega, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left a b),
      Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right a b)⟩

lemma primrec_pos_coprime : PrimrecRel (fun a b : ℕ => 0 < b ∧ a.Coprime b) := by
  have hR : PrimrecRel (fun (d : ℕ) (p : ℕ × ℕ) => ¬ (2 ≤ d ∧ p.1 % d = 0 ∧ p.2 % d = 0)) := by
    refine PrimrecPred.not ?_
    refine PrimrecPred.and (Primrec.nat_le.comp (Primrec.const 2) Primrec.fst) ?_
    refine PrimrecPred.and
      (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
        (Primrec.const 0))
      (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
        (Primrec.const 0))
  have hall : PrimrecPred (fun p : ℕ × ℕ =>
      ∀ d ∈ List.range (p.2 + 1), ¬ (2 ≤ d ∧ p.1 % d = 0 ∧ p.2 % d = 0)) :=
    (PrimrecRel.forall_mem_list hR).comp
      (Primrec.list_range.comp (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)))
      Primrec.id
  have hboth : PrimrecPred (fun p : ℕ × ℕ =>
      0 < p.2 ∧ ∀ d ∈ List.range (p.2 + 1), ¬ (2 ≤ d ∧ p.1 % d = 0 ∧ p.2 % d = 0)) :=
    PrimrecPred.and (Primrec.nat_lt.comp (Primrec.const 0) Primrec.snd) hall
  exact hboth.of_eq fun p => (pos_coprime_iff_forall p.1 p.2).symm

lemma rat_mem_range_raw_iff (n : ℕ) :
    n ∈ Set.range (@Encodable.encode ℚ Rat.instEncodable) ↔
      0 < (Nat.unpair n).2 ∧ (((Nat.unpair n).1 + 1) / 2).Coprime (Nat.unpair n).2 := by
  constructor
  · rintro ⟨q, rfl⟩
    have hq_enc : @Encodable.encode ℚ Rat.instEncodable q = Nat.pair (Encodable.encode q.num) q.den :=
      rfl
    rw [hq_enc, Nat.unpair_pair]
    refine ⟨q.pos, ?_⟩
    rw [← int_natAbs_eq_encode q.num]
    exact q.reduced
  · rintro ⟨hd, hcop⟩
    let num : ℤ := Denumerable.ofNat ℤ (Nat.unpair n).1
    let den : ℕ := (Nat.unpair n).2
    have hnum_enc : Encodable.encode num = (Nat.unpair n).1 := Denumerable.encode_ofNat (α := ℤ) _
    have hcop' : num.natAbs.Coprime den := by
      rw [int_natAbs_eq_encode, hnum_enc]
      exact hcop
    refine ⟨⟨num, den, Nat.pos_iff_ne_zero.mp hd, hcop'⟩, ?_⟩
    change Nat.pair (Encodable.encode num) den = n
    rw [hnum_enc]
    exact Nat.pair_unpair n

lemma primrec_rat_range :
    PrimrecPred (fun n : ℕ => n ∈ Set.range (@Encodable.encode ℚ Rat.instEncodable)) := by
  have h : PrimrecPred (fun n : ℕ =>
      0 < (Nat.unpair n).2 ∧ (((Nat.unpair n).1 + 1) / 2).Coprime (Nat.unpair n).2) :=
    primrec_pos_coprime.comp
      (Primrec.nat_div.comp
        (Primrec.nat_add.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 1))
        (Primrec.const 2))
      (Primrec.snd.comp Primrec.unpair)
  exact h.of_eq fun n => (rat_mem_range_raw_iff n).symm

def mkRatSafe (p : ℤ × ℕ) : ℚ :=
  if h : 0 < p.2 ∧ p.1.natAbs.Coprime p.2 then
    ⟨p.1, p.2, Nat.pos_iff_ne_zero.mp h.1, h.2⟩
  else 0

lemma mkRatSafe_num {p : ℤ × ℕ} (h : 0 < p.2 ∧ p.1.natAbs.Coprime p.2) :
    (mkRatSafe p).num = p.1 := by
  unfold mkRatSafe
  split_ifs
  rfl

lemma mkRatSafe_den {p : ℤ × ℕ} (h : 0 < p.2 ∧ p.1.natAbs.Coprime p.2) :
    (mkRatSafe p).den = p.2 := by
  unfold mkRatSafe
  split_ifs
  rfl

lemma mkRatSafe_eq_div {p : ℤ × ℕ} (h : 0 < p.2 ∧ p.1.natAbs.Coprime p.2) :
    mkRatSafe p = (p.1 : ℚ) / (p.2 : ℚ) := by
  have hq := (Rat.num_div_den (mkRatSafe p)).symm
  rw [mkRatSafe_num h, mkRatSafe_den h] at hq
  exact hq

lemma mkRatSafe_rat (q : ℚ) : mkRatSafe (q.num, q.den) = q := by
  have h : 0 < q.den ∧ q.num.natAbs.Coprime q.den := ⟨q.pos, q.reduced⟩
  unfold mkRatSafe
  split_ifs with h'
  · cases q
    rfl
  · exact absurd h h'

lemma rat_encode_eq_length_filter (q : ℚ) :
    @Encodable.encode ℚ (inferInstance : Primcodable ℚ).toEncodable q =
      ((List.range (@Encodable.encode ℚ Rat.instEncodable q)).filter
        (fun n => @decide (n ∈ Set.range (@Encodable.encode ℚ Rat.instEncodable))
          (Classical.propDecidable _))).length := by
  let _ := @Encodable.decidableRangeEncode ℚ Rat.instEncodable
  have hrfl : @Encodable.encode ℚ (inferInstance : Primcodable ℚ).toEncodable q =
      (List.range (@Encodable.encode ℚ Rat.instEncodable q)).countP
        (fun n => @decide (n ∈ Set.range (@Encodable.encode ℚ Rat.instEncodable))
          (@Encodable.decidableRangeEncode ℚ Rat.instEncodable n)) := rfl
  rw [hrfl, List.countP_eq_length_filter]
  congr 1
  apply List.filter_congr
  intro n _
  by_cases hn : n ∈ Set.range (@Encodable.encode ℚ Rat.instEncodable) <;> simp [hn]

lemma primrec_mkRatSafe : Primrec mkRatSafe := by
  classical
  refine Primrec.encode_iff.mp ?_
  have hraw : Primrec (fun p : ℤ × ℕ => @Encodable.encode ℚ Rat.instEncodable (mkRatSafe p)) := by
    have hcond : PrimrecPred (fun p : ℤ × ℕ => 0 < p.2 ∧ p.1.natAbs.Coprime p.2) :=
      primrec_pos_coprime.comp (primrec_int_natAbs.comp Primrec.fst) Primrec.snd
    have hite : Primrec (fun p : ℤ × ℕ =>
        if 0 < p.2 ∧ p.1.natAbs.Coprime p.2 then
          Nat.pair (Encodable.encode p.1) p.2
        else
          @Encodable.encode ℚ Rat.instEncodable 0) :=
      Primrec.ite hcond
        (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst) Primrec.snd)
        (Primrec.const _)
    refine hite.of_eq fun p => ?_
    unfold mkRatSafe
    split_ifs <;> rfl
  have hlen : Primrec (fun m : ℕ =>
      ((List.range m).filter
        (fun n => decide (n ∈ Set.range (@Encodable.encode ℚ Rat.instEncodable)))).length) :=
    Primrec.list_length.comp ((Primrec.listFilter primrec_rat_range).comp Primrec.list_range)
  exact (hlen.comp hraw).of_eq fun p => (rat_encode_eq_length_filter (mkRatSafe p)).symm

def reducedPairs (B : ℕ) : List (ℤ × ℕ) :=
  (((List.range (2 * B + 1)).map (Denumerable.ofNat ℤ)).flatMap fun n =>
    ((List.range B).map (· + 1)).map fun d => (n, d)).filter
    (fun p => decide (0 < p.2 ∧ p.1.natAbs.Coprime p.2))

lemma primrec_reducedPairs : Primrec reducedPairs := by
  have hcond : PrimrecPred (fun p : ℤ × ℕ => 0 < p.2 ∧ p.1.natAbs.Coprime p.2) :=
    primrec_pos_coprime.comp (primrec_int_natAbs.comp Primrec.fst) Primrec.snd
  have hns : Primrec (fun B : ℕ => (List.range (2 * B + 1)).map (Denumerable.ofNat ℤ)) :=
    Primrec.list_map
      (Primrec.list_range.comp
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 1)))
      (primrec_int_ofNat_denumerable.comp Primrec.snd)
  have hds : Primrec (fun B : ℕ => (List.range B).map (· + 1)) :=
    Primrec.list_map Primrec.list_range
      (Primrec.nat_add.comp Primrec.snd (Primrec.const 1))
  have hall : Primrec (fun B : ℕ =>
      ((List.range (2 * B + 1)).map (Denumerable.ofNat ℤ)).flatMap fun n =>
        ((List.range B).map (· + 1)).map fun d => (n, d)) :=
    Primrec.list_flatMap hns
      (Primrec.list_map (hds.comp Primrec.fst)
        (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))
  exact (Primrec.listFilter hcond).comp hall

lemma mem_reducedPairs (B : ℕ) (p : ℤ × ℕ) :
    p ∈ reducedPairs B ↔ p.1.natAbs ≤ B ∧ 0 < p.2 ∧ p.2 ≤ B ∧ p.1.natAbs.Coprime p.2 := by
  simp only [reducedPairs, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨n, ⟨k, hk, rfl⟩, ⟨d, ⟨j, hj, rfl⟩, hpair⟩⟩, hpos, hcop⟩
    cases hpair
    refine ⟨?_, hpos, by omega, hcop⟩
    rw [int_natAbs_le_iff_encode_lt, Denumerable.encode_ofNat]
    exact hk
  · rintro ⟨hn, hdpos, hdle, hcop⟩
    refine ⟨⟨p.1, ⟨Encodable.encode p.1, (int_natAbs_le_iff_encode_lt p.1 B).mp hn,
      Denumerable.ofNat_encode p.1⟩,
      ⟨p.2, ⟨p.2 - 1, by omega, by omega⟩, rfl⟩⟩, hdpos, hcop⟩

lemma nodup_reducedPairs (B : ℕ) : (reducedPairs B).Nodup := by
  refine List.Nodup.filter _ ?_
  have h1 : ((List.range (2 * B + 1)).map (Denumerable.ofNat ℤ)).Nodup :=
    List.nodup_range.map fun a b h => by
      have := congrArg Encodable.encode h
      simpa [Denumerable.encode_ofNat] using this
  have h2 : ((List.range B).map (· + 1)).Nodup :=
    List.nodup_range.map fun a b h => by omega
  refine List.nodup_flatMap.mpr ⟨fun n _ => h2.map fun a b h => (Prod.mk.inj h).2, ?_⟩
  refine h1.pairwise_of_forall_ne fun n₁ _ n₂ _ hne => ?_
  dsimp only [Function.onFun]
  rw [List.disjoint_left]
  intro x hx1 hx2
  simp only [List.mem_map] at hx1 hx2
  obtain ⟨d₁, _, rfl⟩ := hx1
  obtain ⟨d₂, _, heq⟩ := hx2
  exact hne (Prod.mk.inj heq).1.symm

/-! ### Section 2: Unified `RawPoly` engine for `MvPolynomial (Fin V) ℤ` -/

abbrev RawPoly := List (ℤ × List ℕ)

local instance : Primcodable RawPoly := inferInstance

def normMonom (V : ℕ) (e : List ℕ) : List ℕ :=
  (List.range V).map fun i => e.getD i 0

def mulMonom (V : ℕ) (e₁ e₂ : List ℕ) : List ℕ :=
  (List.range V).map fun i => e₁.getD i 0 + e₂.getD i 0

def mvCoeffAt (V : ℕ) (P : RawPoly) (e : List ℕ) : ℤ :=
  P.foldl (fun acc t => if normMonom V t.2 = normMonom V e then acc + t.1 else acc) 0

def mvMul (V : ℕ) (P₁ P₂ : RawPoly) : RawPoly :=
  P₁.flatMap fun t₁ => P₂.map fun t₂ => (t₁.1 * t₂.1, mulMonom V t₁.2 t₂.2)

def scalePoly (c : ℤ) (P : RawPoly) : RawPoly :=
  P.map fun t => (c * t.1, t.2)

def mvSum (V : ℕ) (Qs Fs : List RawPoly) : RawPoly :=
  (List.range Qs.length).flatMap fun i => mvMul V (Qs.getD i []) (Fs.getD i [])

lemma primrec_normMonom : Primrec₂ normMonom :=
  Primrec.list_map (Primrec.list_range.comp Primrec.fst)
    ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)

lemma primrec_mulMonom : Primrec (fun x : ℕ × List ℕ × List ℕ => mulMonom x.1 x.2.1 x.2.2) :=
  Primrec.list_map (Primrec.list_range.comp Primrec.fst)
    (Primrec.nat_add.comp
      ((Primrec.list_getD 0).comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
      ((Primrec.list_getD 0).comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd))

lemma primrec_mvCoeffAt :
    Primrec (fun x : ℕ × RawPoly × List ℕ => mvCoeffAt x.1 x.2.1 x.2.2) := by
  have hstep : Primrec₂ (fun (x : ℕ × RawPoly × List ℕ) (st : ℤ × (ℤ × List ℕ)) =>
      if normMonom x.1 st.2.2 = normMonom x.1 x.2.2 then st.1 + st.2.1 else st.1) :=
    Primrec.ite
      (Primrec.eq.comp
        (primrec_normMonom.comp (Primrec.fst.comp Primrec.fst)
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
        (primrec_normMonom.comp (Primrec.fst.comp Primrec.fst)
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
      (primrec_int_add.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.fst.comp Primrec.snd)
  exact Primrec.list_foldl (Primrec.fst.comp Primrec.snd) (Primrec.const (0 : ℤ)) hstep

lemma primrec_mvIsZero :
    PrimrecRel (fun (V : ℕ) (P : RawPoly) => ∀ t ∈ P, mvCoeffAt V P t.2 = 0) := by
  have hR : PrimrecRel (fun (t : ℤ × List ℕ) (vp : ℕ × RawPoly) =>
      mvCoeffAt vp.1 vp.2 t.2 = 0) :=
    Primrec.eq.comp
      (primrec_mvCoeffAt.comp
        (Primrec.pair (Primrec.fst.comp Primrec.snd)
          (Primrec.pair (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))))
      (Primrec.const (0 : ℤ))
  exact (PrimrecRel.forall_mem_list hR).comp Primrec.snd Primrec.id

lemma primrec_mvMul : Primrec (fun x : ℕ × RawPoly × RawPoly => mvMul x.1 x.2.1 x.2.2) := by
  have hinner : Primrec₂ (fun (x : ℕ × RawPoly × RawPoly) (t₁ : ℤ × List ℕ) =>
      x.2.2.map fun t₂ => (t₁.1 * t₂.1, mulMonom x.1 t₁.2 t₂.2)) :=
    Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.pair
        (primrec_int_mul.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.fst.comp Primrec.snd))
        (primrec_mulMonom.comp
          (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
              (Primrec.snd.comp Primrec.snd)))))
  exact Primrec.list_flatMap (Primrec.fst.comp Primrec.snd) hinner

lemma primrec_scalePoly : Primrec₂ scalePoly :=
  Primrec.list_map Primrec.snd
    (Primrec.pair
      (primrec_int_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))

lemma primrec_mvSum :
    Primrec (fun x : ℕ × List RawPoly × List RawPoly => mvSum x.1 x.2.1 x.2.2) := by
  have hinner : Primrec₂ (fun (x : ℕ × List RawPoly × List RawPoly) (i : ℕ) =>
      mvMul x.1 (x.2.1.getD i []) (x.2.2.getD i [])) :=
    primrec_mvMul.comp
      (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair
          ((Primrec.list_getD ([] : RawPoly)).comp
            (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
          ((Primrec.list_getD ([] : RawPoly)).comp
            (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)))
  exact Primrec.list_flatMap
    (Primrec.list_range.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))) hinner

noncomputable def monomToFinsupp (V : ℕ) (e : List ℕ) : Fin V →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i : Fin V => e.getD i.1 0

lemma monomToFinsupp_apply (V : ℕ) (e : List ℕ) (i : Fin V) :
    monomToFinsupp V e i = e.getD i.1 0 := rfl

lemma monomToFinsupp_eq_iff (V : ℕ) (e₁ e₂ : List ℕ) :
    monomToFinsupp V e₁ = monomToFinsupp V e₂ ↔ normMonom V e₁ = normMonom V e₂ := by
  constructor
  · intro h
    apply List.ext_getElem
    · simp [normMonom]
    · intro i hi1 hi2
      simp only [normMonom, List.length_map, List.length_range] at hi1
      simp only [normMonom, List.getElem_map, List.getElem_range]
      exact congrFun (congrArg DFunLike.coe h) ⟨i, hi1⟩
  · intro h
    ext i
    have hi : i.1 < (normMonom V e₁).length := by simp [normMonom]
    have hg := congrArg (fun L => L[i.1]?) h
    simp only [normMonom, List.getElem?_map, List.getElem?_range i.2, Option.map_some,
      Option.some.injEq] at hg
    exact hg

lemma monomToFinsupp_mulMonom (V : ℕ) (e₁ e₂ : List ℕ) :
    monomToFinsupp V (mulMonom V e₁ e₂) = monomToFinsupp V e₁ + monomToFinsupp V e₂ := by
  ext i
  simp only [Finsupp.add_apply, monomToFinsupp_apply, mulMonom, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range i.2, Option.map_some, Option.getD_some]

lemma monomToFinsupp_nil (V : ℕ) : monomToFinsupp V [] = 0 := by
  ext i
  simp [monomToFinsupp_apply]

noncomputable def mvPoly (V : ℕ) (P : RawPoly) : MvPolynomial (Fin V) ℤ :=
  (P.map fun t => MvPolynomial.monomial (monomToFinsupp V t.2) t.1).sum

lemma mvPoly_nil (V : ℕ) : mvPoly V [] = 0 := rfl

lemma mvPoly_cons (V : ℕ) (t : ℤ × List ℕ) (P : RawPoly) :
    mvPoly V (t :: P) = MvPolynomial.monomial (monomToFinsupp V t.2) t.1 + mvPoly V P := rfl

lemma mvPoly_append (V : ℕ) (P₁ P₂ : RawPoly) :
    mvPoly V (P₁ ++ P₂) = mvPoly V P₁ + mvPoly V P₂ := by
  simp [mvPoly, List.map_append, List.sum_append]

lemma mvPoly_scalePoly (V : ℕ) (c : ℤ) (P : RawPoly) :
    mvPoly V (scalePoly c P) = MvPolynomial.C c * mvPoly V P := by
  induction P with
  | nil => simp [scalePoly, mvPoly]
  | cons t P ih =>
    simp only [scalePoly, List.map_cons, mvPoly_cons] at ih ⊢
    rw [ih, mul_add, MvPolynomial.C_apply, MvPolynomial.monomial_mul_monomial, zero_add]

lemma mvPoly_mvMul (V : ℕ) (P₁ P₂ : RawPoly) :
    mvPoly V (mvMul V P₁ P₂) = mvPoly V P₁ * mvPoly V P₂ := by
  induction P₁ with
  | nil => simp [mvMul, mvPoly]
  | cons t₁ P₁ ih =>
    simp only [mvMul, List.flatMap_cons, mvPoly_append, mvPoly_cons, add_mul] at ih ⊢
    rw [ih]
    congr 1
    clear ih
    induction P₂ with
    | nil => simp [mvPoly]
    | cons t₂ P₂ ih₂ =>
      simp only [List.map_cons, mvPoly_cons, mul_add] at ih₂ ⊢
      rw [ih₂, MvPolynomial.monomial_mul_monomial, monomToFinsupp_mulMonom]

lemma mvPoly_mvSum (V : ℕ) (Qs Fs : List RawPoly) :
    mvPoly V (mvSum V Qs Fs) =
      ((List.range Qs.length).map fun i =>
        mvPoly V (Qs.getD i []) * mvPoly V (Fs.getD i [])).sum := by
  unfold mvSum
  generalize List.range Qs.length = idxs
  induction idxs with
  | nil => simp [mvPoly]
  | cons i idxs ih =>
    simp only [List.flatMap_cons, mvPoly_append, List.map_cons, List.sum_cons, ih, mvPoly_mvMul]

lemma mvCoeffAt_aux (V : ℕ) (e : List ℕ) (P : RawPoly) :
    ∀ init : ℤ,
      P.foldl (fun acc t => if normMonom V t.2 = normMonom V e then acc + t.1 else acc) init =
        init + (mvPoly V P).coeff (monomToFinsupp V e) := by
  induction P with
  | nil =>
    intro init
    simp [mvPoly]
  | cons t P ih =>
    intro init
    simp only [List.foldl_cons, mvPoly_cons]
    have hadd : (MvPolynomial.monomial (monomToFinsupp V t.2) t.1 + mvPoly V P).coeff
        (monomToFinsupp V e) =
        (MvPolynomial.monomial (monomToFinsupp V t.2) t.1).coeff (monomToFinsupp V e) +
        (mvPoly V P).coeff (monomToFinsupp V e) := by simp
    rw [hadd, MvPolynomial.coeff_monomial, ih]
    simp only [monomToFinsupp_eq_iff]
    split_ifs <;> ring

lemma mvCoeffAt_eq (V : ℕ) (P : RawPoly) (e : List ℕ) :
    mvCoeffAt V P e = (mvPoly V P).coeff (monomToFinsupp V e) := by
  simpa [mvCoeffAt] using mvCoeffAt_aux V e P 0

lemma coeff_mvPoly_eq_zero_of_not_mem (V : ℕ) (P : RawPoly) (m : Fin V →₀ ℕ)
    (hm : ∀ t ∈ P, monomToFinsupp V t.2 ≠ m) : (mvPoly V P).coeff m = 0 := by
  induction P with
  | nil => simp [mvPoly]
  | cons t P ih =>
    rw [mvPoly_cons]
    have hadd : (MvPolynomial.monomial (monomToFinsupp V t.2) t.1 + mvPoly V P).coeff m =
        (MvPolynomial.monomial (monomToFinsupp V t.2) t.1).coeff m + (mvPoly V P).coeff m := by
      simp
    rw [hadd, MvPolynomial.coeff_monomial,
      if_neg (hm t (List.mem_cons_self ..)), zero_add]
    exact ih fun s hs => hm s (List.mem_cons_of_mem _ hs)

lemma mvPoly_eq_zero_iff (V : ℕ) (P : RawPoly) :
    mvPoly V P = 0 ↔ ∀ t ∈ P, mvCoeffAt V P t.2 = 0 := by
  constructor
  · intro h0 t _
    rw [mvCoeffAt_eq, h0]
    simp
  · intro h
    ext m
    by_cases hm : ∃ t ∈ P, monomToFinsupp V t.2 = m
    · obtain ⟨t, ht, rfl⟩ := hm
      rw [← mvCoeffAt_eq, h t ht]
      simp
    · push Not at hm
      rw [coeff_mvPoly_eq_zero_of_not_mem V P m hm]
      simp

noncomputable def finsuppToList (V : ℕ) (m : Fin V →₀ ℕ) : List ℕ :=
  (List.range V).map fun i => if h : i < V then m ⟨i, h⟩ else 0

lemma monomToFinsupp_finsuppToList (V : ℕ) (m : Fin V →₀ ℕ) :
    monomToFinsupp V (finsuppToList V m) = m := by
  ext i
  simp [monomToFinsupp_apply, finsuppToList, List.getD_eq_getElem?_getD, i.2]

noncomputable def toRawPoly (V : ℕ) (p : MvPolynomial (Fin V) ℤ) : RawPoly :=
  p.support.toList.map fun m => (p.coeff m, finsuppToList V m)

lemma mvPoly_toRawPoly (V : ℕ) (p : MvPolynomial (Fin V) ℤ) :
    mvPoly V (toRawPoly V p) = p := by
  have hsum : mvPoly V (toRawPoly V p) =
      ∑ m ∈ p.support, MvPolynomial.monomial m (p.coeff m) := by
    unfold mvPoly toRawPoly
    rw [List.map_map]
    have hfn : (fun m : Fin V →₀ ℕ =>
        MvPolynomial.monomial (monomToFinsupp V (finsuppToList V m)) (p.coeff m)) =
        (fun m : Fin V →₀ ℕ => MvPolynomial.monomial m (p.coeff m)) := by
      ext m
      rw [monomToFinsupp_finsuppToList]
    change (p.support.toList.map (fun m : Fin V →₀ ℕ =>
      MvPolynomial.monomial (monomToFinsupp V (finsuppToList V m)) (p.coeff m))).sum = _
    have htf : p.support.toList.toFinset = p.support := by ext x; simp
    rw [hfn, ← List.sum_toFinset _ (Finset.nodup_toList _), htf]
  rw [hsum]
  exact p.as_sum.symm

/-! ### Section 3: Bivariate `poly`, derivatives, exact degree, and box search -/

noncomputable def poly (l : List (ℤ × ℕ × ℕ)) : MvPolynomial (Fin 2) ℤ :=
  (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 :
    ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum

def degBound (l : List (ℤ × ℕ × ℕ)) : ℕ :=
  l.foldl (fun acc t => max acc (t.2.1 + t.2.2)) 0

def coeffBound (l : List (ℤ × ℕ × ℕ)) : ℕ :=
  1 + l.foldl (fun acc t => acc + t.1.natAbs) 0

def coeffAt (l : List (ℤ × ℕ × ℕ)) (a b : ℕ) : ℤ :=
  l.foldl (fun acc t => if t.2.1 = a ∧ t.2.2 = b then acc + t.1 else acc) 0

def exactDeg (l : List (ℤ × ℕ × ℕ)) : ℕ :=
  l.foldl (fun acc t => if coeffAt l t.2.1 t.2.2 = 0 then acc else max acc (t.2.1 + t.2.2)) 0

def mulList (l₁ l₂ : List (ℤ × ℕ × ℕ)) : List (ℤ × ℕ × ℕ) :=
  l₁.flatMap fun t₁ => l₂.map fun t₂ => (t₁.1 * t₂.1, t₁.2.1 + t₂.2.1, t₁.2.2 + t₂.2.2)

def pderiv0List (l : List (ℤ × ℕ × ℕ)) : List (ℤ × ℕ × ℕ) :=
  l.map fun t => (t.1 * Int.ofNat t.2.1, t.2.1 - 1, t.2.2)

def pderiv1List (l : List (ℤ × ℕ × ℕ)) : List (ℤ × ℕ × ℕ) :=
  l.map fun t => (t.1 * Int.ofNat t.2.2, t.2.1, t.2.2 - 1)

def evalPolyClear (l : List (ℤ × ℕ × ℕ)) (p : (ℤ × ℕ) × (ℤ × ℕ)) : ℤ :=
  let D := degBound l
  l.foldl (fun acc t =>
    acc + t.1 * p.1.1 ^ t.2.1 * Int.ofNat p.1.2 ^ (D - t.2.1) *
      p.2.1 ^ t.2.2 * Int.ofNat p.2.2 ^ (D - t.2.2)) 0

def findSingInBox (l : List (ℤ × ℕ × ℕ)) (B : ℕ) : List (ℚ × ℚ) :=
  let ps := reducedPairs B
  ((ps.flatMap fun p₁ => ps.map fun p₂ => (p₁, p₂)).filter
    fun p => decide (evalPolyClear l p = 0 ∧
      evalPolyClear (pderiv0List l) p = 0 ∧
      evalPolyClear (pderiv1List l) p = 0)).map
    fun p => (mkRatSafe p.1, mkRatSafe p.2)

lemma primrec_degBound : Primrec degBound := by
  have hstep : Primrec₂ (fun (_ : List (ℤ × ℕ × ℕ)) (s : ℕ × (ℤ × ℕ × ℕ)) =>
      max s.1 (s.2.2.1 + s.2.2.2)) :=
    Primrec.nat_max.comp
      (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_add.comp
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  exact Primrec.list_foldl Primrec.id (Primrec.const 0) hstep

lemma primrec_coeffBound : Primrec coeffBound := by
  have hstep : Primrec₂ (fun (_ : List (ℤ × ℕ × ℕ)) (s : ℕ × (ℤ × ℕ × ℕ)) =>
      s.1 + s.2.1.natAbs) :=
    Primrec.nat_add.comp
      (Primrec.fst.comp Primrec.snd)
      (primrec_int_natAbs.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  exact Primrec.nat_add.comp (Primrec.const 1) <|
    Primrec.list_foldl Primrec.id (Primrec.const 0) hstep

lemma primrec_coeffAt :
    Primrec (fun x : List (ℤ × ℕ × ℕ) × (ℕ × ℕ) => coeffAt x.1 x.2.1 x.2.2) := by
  have hstep : Primrec₂ (fun (x : List (ℤ × ℕ × ℕ) × (ℕ × ℕ)) (st : ℤ × (ℤ × ℕ × ℕ)) =>
      if st.2.2.1 = x.2.1 ∧ st.2.2.2 = x.2.2 then st.1 + st.2.1 else st.1) :=
    Primrec.ite
      (PrimrecPred.and
        (Primrec.eq.comp
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
          (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
        (Primrec.eq.comp
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
      (primrec_int_add.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.fst.comp Primrec.snd)
  exact Primrec.list_foldl Primrec.fst (Primrec.const (0 : ℤ)) hstep

lemma primrec_exactDeg : Primrec exactDeg := by
  have hstep : Primrec₂ (fun (l : List (ℤ × ℕ × ℕ)) (st : ℕ × (ℤ × ℕ × ℕ)) =>
      if coeffAt l st.2.2.1 st.2.2.2 = 0 then st.1 else max st.1 (st.2.2.1 + st.2.2.2)) :=
    Primrec.ite
      (Primrec.eq.comp
        (primrec_coeffAt.comp
          (Primrec.pair Primrec.fst (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
        (Primrec.const (0 : ℤ)))
      (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.nat_add.comp
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
  exact Primrec.list_foldl Primrec.id (Primrec.const 0) hstep

lemma primrec_mulList : Primrec₂ mulList := by
  have hinner : Primrec₂ (fun (p : List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ)) (t₁ : ℤ × ℕ × ℕ) =>
      p.2.map fun t₂ => (t₁.1 * t₂.1, t₁.2.1 + t₂.2.1, t₁.2.2 + t₂.2.2)) :=
    Primrec.list_map (Primrec.snd.comp Primrec.fst)
      (Primrec.pair
        (primrec_int_mul.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.fst.comp Primrec.snd))
        (Primrec.pair
          (Primrec.nat_add.comp
            (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
            (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
          (Primrec.nat_add.comp
            (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
            (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
  exact Primrec.list_flatMap Primrec.fst hinner

lemma primrec_pderiv0List : Primrec pderiv0List :=
  Primrec.list_map Primrec.id
    (Primrec.pair
      (primrec_int_mul.comp (Primrec.fst.comp Primrec.snd)
        (primrec_int_ofNat.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.pair
        (Primrec.nat_sub.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const 1))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))

lemma primrec_pderiv1List : Primrec pderiv1List :=
  Primrec.list_map Primrec.id
    (Primrec.pair
      (primrec_int_mul.comp (Primrec.fst.comp Primrec.snd)
        (primrec_int_ofNat.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.pair
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.nat_sub.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const 1))))

lemma primrec_evalPolyClear : Primrec₂ evalPolyClear := by
  let step : (List (ℤ × ℕ × ℕ) × ((ℤ × ℕ) × (ℤ × ℕ))) → (ℤ × (ℤ × ℕ × ℕ)) → ℤ :=
    fun a st =>
      st.1 + st.2.1 * a.2.1.1 ^ st.2.2.1 * Int.ofNat a.2.1.2 ^ (degBound a.1 - st.2.2.1) *
        a.2.2.1 ^ st.2.2.2 * Int.ofNat a.2.2.2 ^ (degBound a.1 - st.2.2.2)
  have hstep : Primrec₂ step := by
    have hL : Primrec (fun x : (List (ℤ × ℕ × ℕ) × ((ℤ × ℕ) × (ℤ × ℕ))) × (ℤ × (ℤ × ℕ × ℕ)) =>
        x.1.1) := Primrec.fst.comp Primrec.fst
    have hD : Primrec (fun x : (List (ℤ × ℕ × ℕ) × ((ℤ × ℕ) × (ℤ × ℕ))) × (ℤ × (ℤ × ℕ × ℕ)) =>
        degBound x.1.1) := primrec_degBound.comp hL
    have hn1 : Primrec (fun x : (List (ℤ × ℕ × ℕ) × ((ℤ × ℕ) × (ℤ × ℕ))) × (ℤ × (ℤ × ℕ × ℕ)) =>
        x.1.2.1.1) := Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
    have hd1 : Primrec (fun x : (List (ℤ × ℕ × ℕ) × ((ℤ × ℕ) × (ℤ × ℕ))) × (ℤ × (ℤ × ℕ × ℕ)) =>
        Int.ofNat x.1.2.1.2) :=
      primrec_int_ofNat.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
    have hn2 : Primrec (fun x : (List (ℤ × ℕ × ℕ) × ((ℤ × ℕ) × (ℤ × ℕ))) × (ℤ × (ℤ × ℕ × ℕ)) =>
        x.1.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    have hd2 : Primrec (fun x : (List (ℤ × ℕ × ℕ) × ((ℤ × ℕ) × (ℤ × ℕ))) × (ℤ × (ℤ × ℕ × ℕ)) =>
        Int.ofNat x.1.2.2.2) :=
      primrec_int_ofNat.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
    have hacc : Primrec (fun x : (List (ℤ × ℕ × ℕ) × ((ℤ × ℕ) × (ℤ × ℕ))) × (ℤ × (ℤ × ℕ × ℕ)) =>
        x.2.1) := Primrec.fst.comp Primrec.snd
    have hc : Primrec (fun x : (List (ℤ × ℕ × ℕ) × ((ℤ × ℕ) × (ℤ × ℕ))) × (ℤ × (ℤ × ℕ × ℕ)) =>
        x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have ha : Primrec (fun x : (List (ℤ × ℕ × ℕ) × ((ℤ × ℕ) × (ℤ × ℕ))) × (ℤ × (ℤ × ℕ × ℕ)) =>
        x.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    have hb : Primrec (fun x : (List (ℤ × ℕ × ℕ) × ((ℤ × ℕ) × (ℤ × ℕ))) × (ℤ × (ℤ × ℕ × ℕ)) =>
        x.2.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    have ht1 := primrec_int_mul.comp hc (primrec_int_pow.comp hn1 ha)
    have ht2 := primrec_int_mul.comp ht1 (primrec_int_pow.comp hd1 (Primrec.nat_sub.comp hD ha))
    have ht3 := primrec_int_mul.comp ht2 (primrec_int_pow.comp hn2 hb)
    have ht4 := primrec_int_mul.comp ht3 (primrec_int_pow.comp hd2 (Primrec.nat_sub.comp hD hb))
    exact primrec_int_add.comp hacc ht4
  exact Primrec.list_foldl Primrec.fst (Primrec.const (0 : ℤ)) hstep

lemma primrec_findSingInBox : Primrec₂ findSingInBox := by
  have hps : Primrec (fun x : List (ℤ × ℕ × ℕ) × ℕ => reducedPairs x.2) :=
    primrec_reducedPairs.comp Primrec.snd
  have hpairs : Primrec (fun x : List (ℤ × ℕ × ℕ) × ℕ =>
      (reducedPairs x.2).flatMap fun p₁ => (reducedPairs x.2).map fun p₂ => (p₁, p₂)) :=
    Primrec.list_flatMap hps
      (Primrec.list_map (hps.comp Primrec.fst)
        (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))
  have hrel : PrimrecRel (fun (p : (ℤ × ℕ) × (ℤ × ℕ)) (l : List (ℤ × ℕ × ℕ)) =>
      evalPolyClear l p = 0 ∧
      evalPolyClear (pderiv0List l) p = 0 ∧
      evalPolyClear (pderiv1List l) p = 0) :=
    PrimrecPred.and
      (Primrec.eq.comp (primrec_evalPolyClear.comp Primrec.snd Primrec.fst) (Primrec.const (0 : ℤ)))
      (PrimrecPred.and
        (Primrec.eq.comp
          (primrec_evalPolyClear.comp (primrec_pderiv0List.comp Primrec.snd) Primrec.fst)
          (Primrec.const (0 : ℤ)))
        (Primrec.eq.comp
          (primrec_evalPolyClear.comp (primrec_pderiv1List.comp Primrec.snd) Primrec.fst)
          (Primrec.const (0 : ℤ))))
  have hzeros : Primrec (fun x : List (ℤ × ℕ × ℕ) × ℕ =>
      ((reducedPairs x.2).flatMap fun p₁ => (reducedPairs x.2).map fun p₂ => (p₁, p₂)).filter
        fun p => decide (evalPolyClear x.1 p = 0 ∧
          evalPolyClear (pderiv0List x.1) p = 0 ∧
          evalPolyClear (pderiv1List x.1) p = 0)) :=
    (PrimrecRel.listFilter hrel).comp hpairs Primrec.fst
  exact Primrec.list_map hzeros
    (Primrec.pair
      (primrec_mkRatSafe.comp (Primrec.fst.comp Primrec.snd))
      (primrec_mkRatSafe.comp (Primrec.snd.comp Primrec.snd)))

lemma term_eq_monomial (c : ℤ) (a b : ℕ) :
    (MvPolynomial.C c * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) ℤ) =
      MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) c := by
  rw [MvPolynomial.C_apply, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, zero_add, mul_one,
    mul_one]

lemma fin2_finsupp_eq (m : Fin 2 →₀ ℕ) :
    m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by
  ext i
  fin_cases i <;> simp

lemma single0_add_single1_eq_iff (a₁ b₁ a₂ b₂ : ℕ) :
    Finsupp.single (0 : Fin 2) a₁ + Finsupp.single (1 : Fin 2) b₁ =
      Finsupp.single (0 : Fin 2) a₂ + Finsupp.single (1 : Fin 2) b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · intro h
    have h0 := congrFun (congrArg DFunLike.coe h) 0
    have h1 := congrFun (congrArg DFunLike.coe h) 1
    simp at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

lemma poly_append (l₁ l₂ : List (ℤ × ℕ × ℕ)) :
    poly (l₁ ++ l₂) = poly l₁ + poly l₂ := by
  simp [poly, List.map_append, List.sum_append]

lemma poly_mulList (l₁ l₂ : List (ℤ × ℕ × ℕ)) :
    poly (mulList l₁ l₂) = poly l₁ * poly l₂ := by
  induction l₁ with
  | nil => simp [mulList, poly]
  | cons t₁ l₁ ih =>
    simp only [mulList, List.flatMap_cons, poly_append] at ih ⊢
    have hcons : poly (t₁ :: l₁) =
        (MvPolynomial.C t₁.1 * MvPolynomial.X 0 ^ t₁.2.1 * MvPolynomial.X 1 ^ t₁.2.2) + poly l₁ :=
      rfl
    rw [hcons, add_mul, ih]
    congr 1
    clear ih
    induction l₂ with
    | nil => simp [poly]
    | cons t₂ l₂ ih₂ =>
      simp only [List.map_cons, poly, List.sum_cons, mul_add] at ih₂ ⊢
      rw [← ih₂]
      congr 1
      rw [term_eq_monomial, term_eq_monomial, term_eq_monomial, MvPolynomial.monomial_mul_monomial]
      refine congrArg (fun m => MvPolynomial.monomial m (t₁.1 * t₂.1)) ?_
      ext i
      fin_cases i <;> simp

lemma pderiv_X_pow_eq (i j : Fin 2) (n : ℕ) :
    MvPolynomial.pderiv i ((MvPolynomial.X j : MvPolynomial (Fin 2) ℤ) ^ n) =
      if i = j then MvPolynomial.C (n : ℤ) * MvPolynomial.X j ^ (n - 1) else 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, MvPolynomial.pderiv_mul, ih, MvPolynomial.pderiv_X]
    split_ifs with h
    · subst h
      cases k with
      | zero => simp
      | succ m =>
        simp only [Pi.single_eq_same, mul_one, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
          map_add, map_one]
        rw [pow_succ]
        ring
    · have hne : j ≠ i := Ne.symm h
      simp [Pi.single_eq_of_ne hne]

lemma poly_pderiv0List (l : List (ℤ × ℕ × ℕ)) :
    poly (pderiv0List l) = MvPolynomial.pderiv 0 (poly l) := by
  induction l with
  | nil => simp [pderiv0List, poly]
  | cons t l ih =>
    have hcons : poly (t :: l) =
        (MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2) + poly l := rfl
    have hcons' : poly (pderiv0List (t :: l)) =
        (MvPolynomial.C (t.1 * Int.ofNat t.2.1) * MvPolynomial.X 0 ^ (t.2.1 - 1) *
          MvPolynomial.X 1 ^ t.2.2) + poly (pderiv0List l) := rfl
    rw [hcons, hcons', map_add, ih]
    congr 1
    rcases t with ⟨c, a, b⟩
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add, pderiv_X_pow_eq]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [↓reduceIte, h01, mul_zero, add_zero, Int.ofNat_eq_natCast, map_mul, map_natCast]
    ring

lemma poly_pderiv1List (l : List (ℤ × ℕ × ℕ)) :
    poly (pderiv1List l) = MvPolynomial.pderiv 1 (poly l) := by
  induction l with
  | nil => simp [pderiv1List, poly]
  | cons t l ih =>
    have hcons : poly (t :: l) =
        (MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2) + poly l := rfl
    have hcons' : poly (pderiv1List (t :: l)) =
        (MvPolynomial.C (t.1 * Int.ofNat t.2.2) * MvPolynomial.X 0 ^ t.2.1 *
          MvPolynomial.X 1 ^ (t.2.2 - 1)) + poly (pderiv1List l) := rfl
    rw [hcons, hcons', map_add, ih]
    congr 1
    rcases t with ⟨c, a, b⟩
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add, pderiv_X_pow_eq]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [↓reduceIte, h10, mul_zero, zero_mul, zero_add, Int.ofNat_eq_natCast, map_mul,
      map_natCast]
    ring

lemma coeffAt_aux (a b : ℕ) (l : List (ℤ × ℕ × ℕ)) :
    ∀ init : ℤ,
      l.foldl (fun acc t => if t.2.1 = a ∧ t.2.2 = b then acc + t.1 else acc) init =
        init + (poly l).coeff (Finsupp.single 0 a + Finsupp.single 1 b) := by
  induction l with
  | nil =>
    intro init
    simp [poly]
  | cons t l ih =>
    intro init
    have hcons : poly (t :: l) =
        MvPolynomial.monomial (Finsupp.single 0 t.2.1 + Finsupp.single 1 t.2.2) t.1 + poly l := by
      simp only [poly, List.map_cons, List.sum_cons, term_eq_monomial]
    simp only [List.foldl_cons]
    rw [ih, hcons]
    have hadd : (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) t.2.1 + Finsupp.single 1 t.2.2) t.1 +
        poly l).coeff (Finsupp.single 0 a + Finsupp.single 1 b) =
        (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) t.2.1 + Finsupp.single 1 t.2.2) t.1).coeff
          (Finsupp.single 0 a + Finsupp.single 1 b) +
        (poly l).coeff (Finsupp.single 0 a + Finsupp.single 1 b) := by
      simp [AddMonoidAlgebra.coeff_add]
    rw [hadd]
    by_cases h : t.2.1 = a ∧ t.2.2 = b
    · have hm : Finsupp.single (0 : Fin 2) t.2.1 + Finsupp.single (1 : Fin 2) t.2.2 =
          Finsupp.single 0 a + Finsupp.single 1 b := (single0_add_single1_eq_iff _ _ _ _).mpr h
      have hmc : (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) t.2.1 + Finsupp.single 1 t.2.2) t.1).coeff
          (Finsupp.single 0 a + Finsupp.single 1 b) = t.1 := by
        rw [MvPolynomial.coeff_monomial, ite_eq_left hm]
      simp [h, hmc]
      ring
    · have hm : Finsupp.single (0 : Fin 2) t.2.1 + Finsupp.single (1 : Fin 2) t.2.2 ≠
          Finsupp.single 0 a + Finsupp.single 1 b := fun heq =>
        h ((single0_add_single1_eq_iff _ _ _ _).mp heq)
      have hmc : (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) t.2.1 + Finsupp.single 1 t.2.2) t.1).coeff
          (Finsupp.single 0 a + Finsupp.single 1 b) = 0 := by
        rw [MvPolynomial.coeff_monomial, ite_eq_right hm]
      simp [h, hmc]

lemma coeffAt_eq (l : List (ℤ × ℕ × ℕ)) (a b : ℕ) :
    coeffAt l a b = (poly l).coeff (Finsupp.single 0 a + Finsupp.single 1 b) := by
  simpa [coeffAt] using coeffAt_aux a b l 0

lemma support_poly_subset_list (l : List (ℤ × ℕ × ℕ)) (m : Fin 2 →₀ ℕ)
    (hm : m ∈ (poly l).support) : ∃ t ∈ l, t.2.1 = m 0 ∧ t.2.2 = m 1 := by
  induction l with
  | nil =>
    simp [poly] at hm
  | cons t l ih =>
    have hcons : poly (t :: l) =
        MvPolynomial.monomial (Finsupp.single 0 t.2.1 + Finsupp.single 1 t.2.2) t.1 + poly l := by
      simp only [poly, List.map_cons, List.sum_cons, term_eq_monomial]
    rw [hcons, MvPolynomial.mem_support_iff] at hm
    by_cases h1 : t.2.1 = m 0 ∧ t.2.2 = m 1
    · exact ⟨t, List.mem_cons_self .., h1⟩
    · have hne : Finsupp.single (0 : Fin 2) t.2.1 + Finsupp.single (1 : Fin 2) t.2.2 ≠ m := by
        intro heq
        apply h1
        rw [← heq]
        simp
      have hadd : (MvPolynomial.monomial (Finsupp.single 0 t.2.1 + Finsupp.single 1 t.2.2) t.1 +
          poly l).coeff m = (poly l).coeff m := by
        have : (MvPolynomial.monomial (Finsupp.single 0 t.2.1 + Finsupp.single 1 t.2.2) t.1 +
            poly l).coeff m =
            (MvPolynomial.monomial (Finsupp.single 0 t.2.1 + Finsupp.single 1 t.2.2) t.1).coeff m +
            (poly l).coeff m := by simp
        rw [this, MvPolynomial.coeff_monomial, if_neg hne, zero_add]
      rw [hadd] at hm
      obtain ⟨s, hs, hsm⟩ := ih (MvPolynomial.mem_support_iff.mpr hm)
      exact ⟨s, List.mem_cons_of_mem _ hs, hsm⟩

lemma fin2_finsupp_sum (m : Fin 2 →₀ ℕ) : (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

lemma fin2_finsupp_sum_finset (m : Fin 2 →₀ ℕ) : (∑ i ∈ m.support, m i) = m 0 + m 1 :=
  fin2_finsupp_sum m

lemma foldl_exactDeg_le (l : List (ℤ × ℕ × ℕ)) (L : List (ℤ × ℕ × ℕ)) :
    ∀ init : ℕ, init ≤ (poly l).totalDegree →
      L.foldl (fun acc t => if coeffAt l t.2.1 t.2.2 = 0 then acc else max acc (t.2.1 + t.2.2)) init ≤
        (poly l).totalDegree := by
  induction L with
  | nil => intro init h; exact h
  | cons t L ih =>
    intro init hinit
    simp only [List.foldl_cons]
    refine ih _ ?_
    split_ifs with h0
    · exact hinit
    · refine max_le hinit ?_
      have hmem : Finsupp.single (0 : Fin 2) t.2.1 + Finsupp.single (1 : Fin 2) t.2.2 ∈ (poly l).support := by
        rw [MvPolynomial.mem_support_iff, ← coeffAt_eq]
        exact h0
      have hle := MvPolynomial.le_totalDegree hmem
      rw [fin2_finsupp_sum] at hle
      simpa using hle

lemma foldl_exactDeg_ge (l : List (ℤ × ℕ × ℕ)) (L : List (ℤ × ℕ × ℕ)) :
    ∀ init : ℕ,
      init ≤ L.foldl (fun acc t => if coeffAt l t.2.1 t.2.2 = 0 then acc else max acc (t.2.1 + t.2.2)) init ∧
      ∀ t ∈ L, coeffAt l t.2.1 t.2.2 ≠ 0 →
        t.2.1 + t.2.2 ≤
          L.foldl (fun acc t => if coeffAt l t.2.1 t.2.2 = 0 then acc else max acc (t.2.1 + t.2.2)) init := by
  induction L with
  | nil =>
    intro init
    exact ⟨le_rfl, fun _ h => by cases h⟩
  | cons a L ih =>
    intro init
    simp only [List.foldl_cons]
    set init' := if coeffAt l a.2.1 a.2.2 = 0 then init else max init (a.2.1 + a.2.2)
    obtain ⟨h1, h2⟩ := ih init'
    have hinit_le : init ≤ init' := by
      dsimp only [init']
      split_ifs
      · exact le_rfl
      · exact le_max_left _ _
    refine ⟨hinit_le.trans h1, fun t ht hne => ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht'
    · have ha_le : t.2.1 + t.2.2 ≤ init' := by
        dsimp only [init']
        rw [if_neg hne]
        exact le_max_right _ _
      exact ha_le.trans h1
    · exact h2 t ht' hne

lemma exactDeg_eq_totalDegree (l : List (ℤ × ℕ × ℕ)) :
    exactDeg l = (poly l).totalDegree := by
  apply le_antisymm
  · exact foldl_exactDeg_le l l 0 (Nat.zero_le _)
  · rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun m hm => ?_
    obtain ⟨t, ht, h0, h1⟩ := support_poly_subset_list l m hm
    have hne : coeffAt l t.2.1 t.2.2 ≠ 0 := by
      rw [coeffAt_eq, h0, h1, ← fin2_finsupp_eq]
      exact MvPolynomial.mem_support_iff.mp hm
    have hge := (foldl_exactDeg_ge l l 0).2 t ht hne
    rw [fin2_finsupp_sum]
    change m 0 + m 1 ≤ exactDeg l
    rw [← h0, ← h1]
    exact hge

lemma foldl_max_eq (l : List (ℤ × ℕ × ℕ)) :
    ∀ init : ℕ, l.foldl (fun acc t => max acc (t.2.1 + t.2.2)) init = max init (degBound l) := by
  induction l with
  | nil =>
    intro init
    simp [degBound]
  | cons t l ih =>
    intro init
    simp only [degBound, List.foldl_cons, Nat.zero_max]
    rw [ih (max init (t.2.1 + t.2.2)), ih (t.2.1 + t.2.2), max_assoc]

lemma mem_le_degBound {l : List (ℤ × ℕ × ℕ)} {t : ℤ × ℕ × ℕ} (ht : t ∈ l) :
    t.2.1 + t.2.2 ≤ degBound l := by
  induction l with
  | nil => cases ht
  | cons a l ih =>
    have hstep : degBound (a :: l) = max (a.2.1 + a.2.2) (degBound l) := by
      simp only [degBound, List.foldl_cons, Nat.zero_max]
      exact foldl_max_eq l (a.2.1 + a.2.2)
    rw [hstep]
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact le_max_left _ _
    · exact (ih ht').trans (le_max_right _ _)

lemma foldl_add_eq (l : List (ℤ × ℕ × ℕ)) :
    ∀ init : ℕ, l.foldl (fun acc t => acc + t.1.natAbs) init =
      init + (l.map fun t => t.1.natAbs).sum := by
  induction l with
  | nil =>
    intro init
    simp
  | cons t l ih =>
    intro init
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (init + t.1.natAbs), add_assoc]

lemma coeff_natAbs_poly_le (l : List (ℤ × ℕ × ℕ)) (m : Fin 2 →₀ ℕ) :
    ((poly l).coeff m).natAbs ≤ coeffBound l := by
  have hsum : ((poly l).coeff m).natAbs ≤ (l.map fun t => t.1.natAbs).sum := by
    induction l with
    | nil => simp [poly]
    | cons t l ih =>
      have hpoly : poly (t :: l) =
          MvPolynomial.monomial (Finsupp.single 0 t.2.1 + Finsupp.single 1 t.2.2) t.1 + poly l := by
        simp only [poly, List.map_cons, List.sum_cons, term_eq_monomial]
      rw [hpoly]
      have hadd :
          (MvPolynomial.monomial (Finsupp.single 0 t.2.1 + Finsupp.single 1 t.2.2) t.1 + poly l).coeff m =
          (MvPolynomial.monomial (Finsupp.single 0 t.2.1 + Finsupp.single 1 t.2.2) t.1).coeff m +
            (poly l).coeff m := by simp
      rw [hadd, List.map_cons, List.sum_cons]
      refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ ih)
      rw [MvPolynomial.coeff_monomial]
      split_ifs <;> simp
  rw [coeffBound, foldl_add_eq l 0, zero_add]
  omega

lemma evalPolyClear_aux (D : ℕ) (p : (ℤ × ℕ) × (ℤ × ℕ))
    (hd1 : 0 < p.1.2) (hd2 : 0 < p.2.2) :
    ∀ (l : List (ℤ × ℕ × ℕ)), (∀ t ∈ l, t.2.1 ≤ D ∧ t.2.2 ≤ D) →
    ∀ init : ℤ,
      ((l.foldl (fun acc t =>
        acc + t.1 * p.1.1 ^ t.2.1 * Int.ofNat p.1.2 ^ (D - t.2.1) *
          p.2.1 ^ t.2.2 * Int.ofNat p.2.2 ^ (D - t.2.2)) init : ℤ) : ℚ) =
      (init : ℚ) + (p.1.2 : ℚ) ^ D * (p.2.2 : ℚ) ^ D *
        MvPolynomial.aeval ![(p.1.1 : ℚ) / (p.1.2 : ℚ), (p.2.1 : ℚ) / (p.2.2 : ℚ)] (poly l) := by
  have hd1q : (p.1.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd1)
  have hd2q : (p.2.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd2)
  intro l
  induction l with
  | nil =>
    intro _ init
    simp [poly]
  | cons t l ih =>
    intro hD init
    obtain ⟨ha, hb⟩ := hD t (List.mem_cons_self ..)
    have hDl : ∀ s ∈ l, s.2.1 ≤ D ∧ s.2.2 ≤ D := fun s hs => hD s (List.mem_cons_of_mem _ hs)
    rw [List.foldl_cons, ih hDl]
    simp only [poly, List.map_cons, List.sum_cons, map_add, map_mul, map_pow,
      MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.ofNat_eq_natCast,
      Int.cast_natCast, eq_intCast, map_intCast]
    have hpow1 : (p.1.2 : ℚ) ^ D * ((p.1.1 : ℚ) / (p.1.2 : ℚ)) ^ t.2.1 =
        (p.1.1 : ℚ) ^ t.2.1 * (p.1.2 : ℚ) ^ (D - t.2.1) := by
      conv_lhs => rw [← Nat.add_sub_of_le ha, pow_add]
      rw [div_pow]
      field_simp [hd1q]
    have hpow2 : (p.2.2 : ℚ) ^ D * ((p.2.1 : ℚ) / (p.2.2 : ℚ)) ^ t.2.2 =
        (p.2.1 : ℚ) ^ t.2.2 * (p.2.2 : ℚ) ^ (D - t.2.2) := by
      conv_lhs => rw [← Nat.add_sub_of_le hb, pow_add]
      rw [div_pow]
      field_simp [hd2q]
    change (init : ℚ) + (t.1 : ℚ) * (p.1.1 : ℚ) ^ t.2.1 * (p.1.2 : ℚ) ^ (D - t.2.1) *
            (p.2.1 : ℚ) ^ t.2.2 * (p.2.2 : ℚ) ^ (D - t.2.2) +
            (p.1.2 : ℚ) ^ D * (p.2.2 : ℚ) ^ D *
              MvPolynomial.aeval ![(p.1.1 : ℚ) / (p.1.2 : ℚ), (p.2.1 : ℚ) / (p.2.2 : ℚ)] (poly l) =
          (init : ℚ) + (p.1.2 : ℚ) ^ D * (p.2.2 : ℚ) ^ D *
            ((t.1 : ℚ) * ((p.1.1 : ℚ) / (p.1.2 : ℚ)) ^ t.2.1 *
              ((p.2.1 : ℚ) / (p.2.2 : ℚ)) ^ t.2.2 +
              MvPolynomial.aeval ![(p.1.1 : ℚ) / (p.1.2 : ℚ), (p.2.1 : ℚ) / (p.2.2 : ℚ)] (poly l))
    calc (init : ℚ) + (t.1 : ℚ) * (p.1.1 : ℚ) ^ t.2.1 * (p.1.2 : ℚ) ^ (D - t.2.1) *
            (p.2.1 : ℚ) ^ t.2.2 * (p.2.2 : ℚ) ^ (D - t.2.2) +
            (p.1.2 : ℚ) ^ D * (p.2.2 : ℚ) ^ D *
              MvPolynomial.aeval ![(p.1.1 : ℚ) / (p.1.2 : ℚ), (p.2.1 : ℚ) / (p.2.2 : ℚ)] (poly l)
        = (init : ℚ) + (t.1 : ℚ) * ((p.1.1 : ℚ) ^ t.2.1 * (p.1.2 : ℚ) ^ (D - t.2.1)) *
            ((p.2.1 : ℚ) ^ t.2.2 * (p.2.2 : ℚ) ^ (D - t.2.2)) +
            (p.1.2 : ℚ) ^ D * (p.2.2 : ℚ) ^ D *
              MvPolynomial.aeval ![(p.1.1 : ℚ) / (p.1.2 : ℚ), (p.2.1 : ℚ) / (p.2.2 : ℚ)] (poly l) := by
          ring
      _ = (init : ℚ) + (t.1 : ℚ) * ((p.1.2 : ℚ) ^ D * ((p.1.1 : ℚ) / (p.1.2 : ℚ)) ^ t.2.1) *
            ((p.2.2 : ℚ) ^ D * ((p.2.1 : ℚ) / (p.2.2 : ℚ)) ^ t.2.2) +
            (p.1.2 : ℚ) ^ D * (p.2.2 : ℚ) ^ D *
              MvPolynomial.aeval ![(p.1.1 : ℚ) / (p.1.2 : ℚ), (p.2.1 : ℚ) / (p.2.2 : ℚ)] (poly l) := by
          rw [← hpow1, ← hpow2]
      _ = (init : ℚ) + (p.1.2 : ℚ) ^ D * (p.2.2 : ℚ) ^ D *
            ((t.1 : ℚ) * ((p.1.1 : ℚ) / (p.1.2 : ℚ)) ^ t.2.1 *
              ((p.2.1 : ℚ) / (p.2.2 : ℚ)) ^ t.2.2 +
              MvPolynomial.aeval ![(p.1.1 : ℚ) / (p.1.2 : ℚ), (p.2.1 : ℚ) / (p.2.2 : ℚ)] (poly l)) := by
          ring

lemma evalPolyClear_eq_zero_iff (l : List (ℤ × ℕ × ℕ)) (p : (ℤ × ℕ) × (ℤ × ℕ))
    (hp1 : 0 < p.1.2 ∧ p.1.1.natAbs.Coprime p.1.2)
    (hp2 : 0 < p.2.2 ∧ p.2.1.natAbs.Coprime p.2.2) :
    evalPolyClear l p = 0 ↔
      MvPolynomial.aeval ![mkRatSafe p.1, mkRatSafe p.2] (poly l) = 0 := by
  have hD : ∀ t ∈ l, t.2.1 ≤ degBound l ∧ t.2.2 ≤ degBound l := fun t ht => by
    have := mem_le_degBound ht
    omega
  have hev := evalPolyClear_aux (degBound l) p hp1.1 hp2.1 l hD 0
  simp only [Int.cast_zero, zero_add] at hev
  rw [mkRatSafe_eq_div hp1, mkRatSafe_eq_div hp2]
  have hd1q : (p.1.2 : ℚ) ^ degBound l ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hp1.1))
  have hd2q : (p.2.2 : ℚ) ^ degBound l ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hp2.1))
  constructor
  · intro h0
    have h0q : ((evalPolyClear l p : ℤ) : ℚ) = 0 := by exact_mod_cast h0
    rw [evalPolyClear] at h0q
    rw [hev] at h0q
    rcases mul_eq_zero.mp h0q with hmul | hres
    · exact absurd hmul (mul_ne_zero hd1q hd2q)
    · exact hres
  · intro h0
    have h0q : ((evalPolyClear l p : ℤ) : ℚ) = 0 := by
      rw [evalPolyClear, hev, h0, mul_zero]
    exact_mod_cast h0q

lemma nodup_findSingInBox (l : List (ℤ × ℕ × ℕ)) (B : ℕ) : (findSingInBox l B).Nodup := by
  set ps := reducedPairs B
  have hps : ps.Nodup := nodup_reducedPairs B
  have hpairs : (ps.flatMap fun p₁ => ps.map fun p₂ => (p₁, p₂)).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun p₁ _ => hps.map fun a b h => (Prod.mk.inj h).2, ?_⟩
    refine hps.pairwise_of_forall_ne fun p₁ _ p₂ _ hne => ?_
    dsimp only [Function.onFun]
    rw [List.disjoint_left]
    intro x hx1 hx2
    simp only [List.mem_map] at hx1 hx2
    obtain ⟨q₁, _, rfl⟩ := hx1
    obtain ⟨q₂, _, heq⟩ := hx2
    exact hne (Prod.mk.inj heq).1.symm
  have hzeros := hpairs.filter (fun p => decide (evalPolyClear l p = 0 ∧
    evalPolyClear (pderiv0List l) p = 0 ∧ evalPolyClear (pderiv1List l) p = 0))
  refine hzeros.map_on fun p hp p' hp' heq => ?_
  simp only [List.mem_filter, List.mem_flatMap, List.mem_map] at hp hp'
  obtain ⟨⟨a₁, ha₁, ⟨a₂, ha₂, rfl⟩⟩, _⟩ := hp
  obtain ⟨⟨b₁, hb₁, ⟨b₂, hb₂, rfl⟩⟩, _⟩ := hp'
  have ha₁' := (mem_reducedPairs B a₁).mp ha₁
  have ha₂' := (mem_reducedPairs B a₂).mp ha₂
  have hb₁' := (mem_reducedPairs B b₁).mp hb₁
  have hb₂' := (mem_reducedPairs B b₂).mp hb₂
  have h1 : mkRatSafe a₁ = mkRatSafe b₁ := (Prod.mk.inj heq).1
  have h2 : mkRatSafe a₂ = mkRatSafe b₂ := (Prod.mk.inj heq).2
  have ha₁_eq : a₁ = b₁ := by
    ext
    · rw [← mkRatSafe_num ⟨ha₁'.2.1, ha₁'.2.2.2⟩, ← mkRatSafe_num ⟨hb₁'.2.1, hb₁'.2.2.2⟩, h1]
    · rw [← mkRatSafe_den ⟨ha₁'.2.1, ha₁'.2.2.2⟩, ← mkRatSafe_den ⟨hb₁'.2.1, hb₁'.2.2.2⟩, h1]
  have ha₂_eq : a₂ = b₂ := by
    ext
    · rw [← mkRatSafe_num ⟨ha₂'.2.1, ha₂'.2.2.2⟩, ← mkRatSafe_num ⟨hb₂'.2.1, hb₂'.2.2.2⟩, h2]
    · rw [← mkRatSafe_den ⟨ha₂'.2.1, ha₂'.2.2.2⟩, ← mkRatSafe_den ⟨hb₂'.2.1, hb₂'.2.2.2⟩, h2]
  exact Prod.ext ha₁_eq ha₂_eq

lemma mem_findSingInBox (l : List (ℤ × ℕ × ℕ)) (B : ℕ) (u : ℚ × ℚ) :
    u ∈ findSingInBox l B ↔
      (u.1.num.natAbs ≤ B ∧ u.1.den ≤ B ∧ u.2.num.natAbs ≤ B ∧ u.2.den ≤ B) ∧
      MvPolynomial.aeval ![u.1, u.2] (poly l) = 0 ∧
      ∀ i : Fin 2, MvPolynomial.aeval ![u.1, u.2] (MvPolynomial.pderiv i (poly l)) = 0 := by
  simp only [findSingInBox, List.mem_map, List.mem_filter, List.mem_flatMap, decide_eq_true_eq]
  constructor
  · rintro ⟨p, ⟨⟨p₁, hp₁, ⟨p₂, hp₂, rfl⟩⟩, h0, hd0, hd1⟩, rfl⟩
    have hp₁' := (mem_reducedPairs B p₁).mp hp₁
    have hp₂' := (mem_reducedPairs B p₂).mp hp₂
    have hok1 : 0 < p₁.2 ∧ p₁.1.natAbs.Coprime p₁.2 := ⟨hp₁'.2.1, hp₁'.2.2.2⟩
    have hok2 : 0 < p₂.2 ∧ p₂.1.natAbs.Coprime p₂.2 := ⟨hp₂'.2.1, hp₂'.2.2.2⟩
    rw [evalPolyClear_eq_zero_iff l (p₁, p₂) hok1 hok2] at h0
    rw [evalPolyClear_eq_zero_iff (pderiv0List l) (p₁, p₂) hok1 hok2, poly_pderiv0List] at hd0
    rw [evalPolyClear_eq_zero_iff (pderiv1List l) (p₁, p₂) hok1 hok2, poly_pderiv1List] at hd1
    refine ⟨⟨?_, ?_, ?_, ?_⟩, h0, ?_⟩
    · rw [mkRatSafe_num hok1]; exact hp₁'.1
    · rw [mkRatSafe_den hok1]; exact hp₁'.2.2.1
    · rw [mkRatSafe_num hok2]; exact hp₂'.1
    · rw [mkRatSafe_den hok2]; exact hp₂'.2.2.1
    · intro i; fin_cases i
      · exact hd0
      · exact hd1
  · rintro ⟨⟨h1a, h1d, h2a, h2d⟩, h0, hder⟩
    have hp1 : (u.1.num, u.1.den) ∈ reducedPairs B :=
      (mem_reducedPairs B _).mpr ⟨h1a, u.1.pos, h1d, u.1.reduced⟩
    have hp2 : (u.2.num, u.2.den) ∈ reducedPairs B :=
      (mem_reducedPairs B _).mpr ⟨h2a, u.2.pos, h2d, u.2.reduced⟩
    have hok1 : 0 < u.1.den ∧ u.1.num.natAbs.Coprime u.1.den := ⟨u.1.pos, u.1.reduced⟩
    have hok2 : 0 < u.2.den ∧ u.2.num.natAbs.Coprime u.2.den := ⟨u.2.pos, u.2.reduced⟩
    refine ⟨((u.1.num, u.1.den), (u.2.num, u.2.den)),
      ⟨⟨(u.1.num, u.1.den), hp1, ⟨(u.2.num, u.2.den), hp2, rfl⟩⟩, ?_, ?_, ?_⟩, ?_⟩
    · rw [evalPolyClear_eq_zero_iff l _ hok1 hok2, mkRatSafe_rat, mkRatSafe_rat]
      exact h0
    · rw [evalPolyClear_eq_zero_iff (pderiv0List l) _ hok1 hok2, poly_pderiv0List,
        mkRatSafe_rat, mkRatSafe_rat]
      exact hder 0
    · rw [evalPolyClear_eq_zero_iff (pderiv1List l) _ hok1 hok2, poly_pderiv1List,
        mkRatSafe_rat, mkRatSafe_rat]
      exact hder 1
    · rw [mkRatSafe_rat, mkRatSafe_rat]

noncomputable def toBivList (p : MvPolynomial (Fin 2) ℤ) : List (ℤ × ℕ × ℕ) :=
  p.support.toList.map fun m => (p.coeff m, m 0, m 1)

lemma poly_toBivList (p : MvPolynomial (Fin 2) ℤ) : poly (toBivList p) = p := by
  have hsum : poly (toBivList p) = ∑ m ∈ p.support, MvPolynomial.monomial m (p.coeff m) := by
    unfold poly toBivList
    rw [List.map_map]
    have hfn : (fun m : Fin 2 →₀ ℕ =>
        (MvPolynomial.C (p.coeff m) * MvPolynomial.X 0 ^ (m 0) * MvPolynomial.X 1 ^ (m 1) :
          MvPolynomial (Fin 2) ℤ)) =
        (fun m : Fin 2 →₀ ℕ => MvPolynomial.monomial m (p.coeff m)) := by
      ext m
      rw [term_eq_monomial, ← fin2_finsupp_eq]
    change (p.support.toList.map (fun m : Fin 2 →₀ ℕ =>
      (MvPolynomial.C (p.coeff m) * MvPolynomial.X 0 ^ (m 0) * MvPolynomial.X 1 ^ (m 1) :
        MvPolynomial (Fin 2) ℤ))).sum = _
    have htf : p.support.toList.toFinset = p.support := by ext x; simp
    rw [hfn, ← List.sum_toFinset _ (Finset.nodup_toList _), htf]
  rw [hsum]
  exact p.as_sum.symm

/-! ### Section 4: Singular locus witness (Bezout elimination + Rational Root bound) -/

abbrev SingWitness :=
  (List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ)) × (List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ))

def singElimX (l : List (ℤ × ℕ × ℕ)) (w : SingWitness) : List (ℤ × ℕ × ℕ) :=
  mulList w.1.1 l ++ mulList w.1.2 (pderiv1List l)

def singElimY (l : List (ℤ × ℕ × ℕ)) (w : SingWitness) : List (ℤ × ℕ × ℕ) :=
  mulList w.2.1 l ++ mulList w.2.2 (pderiv0List l)

def singBoxBound (l : List (ℤ × ℕ × ℕ)) (w : SingWitness) : ℕ :=
  max (coeffBound (singElimX l w)) (coeffBound (singElimY l w))

def checkSing (l : List (ℤ × ℕ × ℕ)) (w : SingWitness) : Prop :=
  let S₁ := singElimX l w
  let S₂ := singElimY l w
  (∀ t ∈ S₁, t.2.2 = 0 ∨ coeffAt S₁ t.2.1 t.2.2 = 0) ∧
  (∃ t ∈ S₁, coeffAt S₁ t.2.1 t.2.2 ≠ 0) ∧
  (∀ t ∈ S₂, t.2.1 = 0 ∨ coeffAt S₂ t.2.1 t.2.2 = 0) ∧
  (∃ t ∈ S₂, coeffAt S₂ t.2.1 t.2.2 ≠ 0)

lemma primrec_singElimX : Primrec₂ singElimX :=
  Primrec.list_append.comp
    (primrec_mulList.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) Primrec.fst)
    (primrec_mulList.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
      (primrec_pderiv1List.comp Primrec.fst))

lemma primrec_singElimY : Primrec₂ singElimY :=
  Primrec.list_append.comp
    (primrec_mulList.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) Primrec.fst)
    (primrec_mulList.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
      (primrec_pderiv0List.comp Primrec.fst))

lemma primrec_singBoxBound : Primrec₂ singBoxBound :=
  Primrec.nat_max.comp
    (primrec_coeffBound.comp primrec_singElimX)
    (primrec_coeffBound.comp primrec_singElimY)

lemma primrec_checkSing : PrimrecRel checkSing := by
  have h1 : PrimrecRel (fun (t : ℤ × ℕ × ℕ) (S : List (ℤ × ℕ × ℕ)) =>
      t.2.2 = 0 ∨ coeffAt S t.2.1 t.2.2 = 0) :=
    PrimrecPred.or
      (Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const 0))
      (Primrec.eq.comp
        (primrec_coeffAt.comp (Primrec.pair Primrec.snd (Primrec.snd.comp Primrec.fst)))
        (Primrec.const (0 : ℤ)))
  have h2 : PrimrecRel (fun (t : ℤ × ℕ × ℕ) (S : List (ℤ × ℕ × ℕ)) =>
      coeffAt S t.2.1 t.2.2 ≠ 0) :=
    PrimrecPred.not
      (Primrec.eq.comp
        (primrec_coeffAt.comp (Primrec.pair Primrec.snd (Primrec.snd.comp Primrec.fst)))
        (Primrec.const (0 : ℤ)))
  have h3 : PrimrecRel (fun (t : ℤ × ℕ × ℕ) (S : List (ℤ × ℕ × ℕ)) =>
      t.2.1 = 0 ∨ coeffAt S t.2.1 t.2.2 = 0) :=
    PrimrecPred.or
      (Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const 0))
      (Primrec.eq.comp
        (primrec_coeffAt.comp (Primrec.pair Primrec.snd (Primrec.snd.comp Primrec.fst)))
        (Primrec.const (0 : ℤ)))
  refine PrimrecPred.and ((PrimrecRel.forall_mem_list h1).comp primrec_singElimX primrec_singElimX) ?_
  refine PrimrecPred.and ((PrimrecRel.exists_mem_list h2).comp primrec_singElimX primrec_singElimX) ?_
  refine PrimrecPred.and ((PrimrecRel.forall_mem_list h3).comp primrec_singElimY primrec_singElimY) ?_
  exact (PrimrecRel.exists_mem_list h2).comp primrec_singElimY primrec_singElimY

lemma poly_finset_sum_coeff {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (k : ℕ) : (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff R k) f s

lemma rat_root_bound_of_poly {f : Polynomial ℤ} (hf : f ≠ 0) {x : ℚ}
    (hx : Polynomial.aeval x f = 0) {B : ℕ} (hB1 : 1 ≤ B)
    (hB : ∀ k : ℕ, (f.coeff k).natAbs ≤ B) :
    x.num.natAbs ≤ B ∧ x.den ≤ B := by
  have hden_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hsum_q : ((∑ k ∈ Finset.range (f.natDegree + 1),
      f.coeff k * x.num ^ k * (x.den : ℤ) ^ (f.natDegree - k) : ℤ) : ℚ) = 0 := by
    have hmul : (x.den : ℚ) ^ f.natDegree * Polynomial.aeval x f = 0 := by
      rw [hx, mul_zero]
    rw [← hmul, Polynomial.aeval_eq_sum_range, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Algebra.smul_def, eq_intCast]
    have hmul_den : x * (x.den : ℚ) = (x.num : ℚ) := by
      conv_lhs => arg 1; rw [← Rat.num_div_den x]
      exact div_mul_cancel₀ _ hden_ne
    have hxk : x ^ k * (x.den : ℚ) ^ k = (x.num : ℚ) ^ k := by
      rw [← mul_pow, hmul_den]
    have hpow : (x.den : ℚ) ^ f.natDegree = (x.den : ℚ) ^ k * (x.den : ℚ) ^ (f.natDegree - k) := by
      rw [← pow_add, Nat.add_sub_of_le hk_le]
    calc (f.coeff k : ℚ) * (x.num : ℚ) ^ k * (x.den : ℚ) ^ (f.natDegree - k)
        = (f.coeff k : ℚ) * (x ^ k * (x.den : ℚ) ^ k) * (x.den : ℚ) ^ (f.natDegree - k) := by
          rw [hxk]
      _ = ((x.den : ℚ) ^ k * (x.den : ℚ) ^ (f.natDegree - k)) * ((f.coeff k : ℚ) * x ^ k) := by
          ring
      _ = (x.den : ℚ) ^ f.natDegree * ((f.coeff k : ℚ) * x ^ k) := by rw [← hpow]
  have hsum_z : ∑ k ∈ Finset.range (f.natDegree + 1),
      f.coeff k * x.num ^ k * (x.den : ℤ) ^ (f.natDegree - k) = 0 := by
    exact_mod_cast hsum_q
  have hden_le : x.den ≤ B := by
    have hsplit := Finset.sum_range_succ
      (fun k => f.coeff k * x.num ^ k * (x.den : ℤ) ^ (f.natDegree - k)) f.natDegree
    rw [hsum_z, Nat.sub_self, pow_zero, mul_one] at hsplit
    have hdvd_sum : (x.den : ℤ) ∣ ∑ k ∈ Finset.range f.natDegree,
        f.coeff k * x.num ^ k * (x.den : ℤ) ^ (f.natDegree - k) := by
      refine Finset.dvd_sum fun k hk => ?_
      have hk_lt : k < f.natDegree := Finset.mem_range.mp hk
      have hpos : 1 ≤ f.natDegree - k := by omega
      refine dvd_mul_of_dvd_right ?_ _
      rw [← Nat.sub_add_cancel hpos, pow_succ]
      exact dvd_mul_left _ _
    have hdvd_lead : (x.den : ℤ) ∣ f.coeff f.natDegree * x.num ^ f.natDegree := by
      have heq : f.coeff f.natDegree * x.num ^ f.natDegree =
          -(∑ k ∈ Finset.range f.natDegree,
            f.coeff k * x.num ^ k * (x.den : ℤ) ^ (f.natDegree - k)) := by linarith
      rw [heq]
      exact dvd_neg.mpr hdvd_sum
    have hdvd_nat : x.den ∣ (f.coeff f.natDegree).natAbs * x.num.natAbs ^ f.natDegree := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd_lead
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have hcop : Nat.Coprime x.den (x.num.natAbs ^ f.natDegree) :=
      x.reduced.symm.pow_right f.natDegree
    have hdvd_c : x.den ∣ (f.coeff f.natDegree).natAbs := hcop.dvd_of_dvd_mul_right hdvd_nat
    have hlead_ne : (f.coeff f.natDegree).natAbs ≠ 0 :=
      Int.natAbs_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf)
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hlead_ne) hdvd_c).trans (hB f.natDegree)
  have hnum_le : x.num.natAbs ≤ B := by
    by_cases hnum0 : x.num = 0
    · simp [hnum0]
    · have hex : ∃ k, f.coeff k ≠ 0 := ⟨f.natDegree, Polynomial.leadingCoeff_ne_zero.mpr hf⟩
      let r := Nat.find hex
      have hr_ne : f.coeff r ≠ 0 := Nat.find_spec hex
      have hr_min : ∀ k < r, f.coeff k = 0 := fun k hk =>
        not_not.mp (Nat.find_min hex hk)
      have hr_le : r ≤ f.natDegree := Polynomial.le_natDegree_of_ne_zero hr_ne
      have hfactor : x.num ^ r * ∑ k ∈ Finset.range (f.natDegree + 1),
          (if r ≤ k then f.coeff k * x.num ^ (k - r) * (x.den : ℤ) ^ (f.natDegree - k) else 0) = 0 := by
        rw [Finset.mul_sum]
        conv_rhs => rw [← hsum_z]
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs with hle
        · have : x.num ^ r * (f.coeff k * x.num ^ (k - r) * (x.den : ℤ) ^ (f.natDegree - k)) =
              f.coeff k * (x.num ^ r * x.num ^ (k - r)) * (x.den : ℤ) ^ (f.natDegree - k) := by ring
          rw [this, ← pow_add, Nat.add_sub_of_le hle]
        · rw [mul_zero, hr_min k (by omega), zero_mul, zero_mul]
      have hsum' : ∑ k ∈ Finset.range (f.natDegree + 1),
          (if r ≤ k then f.coeff k * x.num ^ (k - r) * (x.den : ℤ) ^ (f.natDegree - k) else 0) = 0 :=
        (mul_eq_zero.mp hfactor).resolve_left (pow_ne_zero r hnum0)
      have hmem_r : r ∈ Finset.range (f.natDegree + 1) := Finset.mem_range.mpr (by omega)
      have hsplit := Finset.add_sum_erase (Finset.range (f.natDegree + 1))
        (fun k => if r ≤ k then f.coeff k * x.num ^ (k - r) * (x.den : ℤ) ^ (f.natDegree - k) else 0)
        hmem_r
      rw [hsum'] at hsplit
      simp only [le_rfl, ↓reduceIte, Nat.sub_self, pow_zero, mul_one] at hsplit
      have hdvd_rest : x.num ∣ ∑ k ∈ (Finset.range (f.natDegree + 1)).erase r,
          (if r ≤ k then f.coeff k * x.num ^ (k - r) * (x.den : ℤ) ^ (f.natDegree - k) else 0) := by
        refine Finset.dvd_sum fun k hk => ?_
        have hne_r : k ≠ r := (Finset.mem_erase.mp hk).1
        split_ifs with hle
        · have hpos : 1 ≤ k - r := by omega
          refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _
          rw [← Nat.sub_add_cancel hpos, pow_succ]
          exact dvd_mul_left _ _
        · exact dvd_zero _
      have hdvd_trail : x.num ∣ f.coeff r * (x.den : ℤ) ^ (f.natDegree - r) := by
        have heq : f.coeff r * (x.den : ℤ) ^ (f.natDegree - r) =
            -(∑ k ∈ (Finset.range (f.natDegree + 1)).erase r,
              (if r ≤ k then f.coeff k * x.num ^ (k - r) * (x.den : ℤ) ^ (f.natDegree - k) else 0)) := by
          linarith
        rw [heq]
        exact dvd_neg.mpr hdvd_rest
      have hdvd_nat : x.num.natAbs ∣ (f.coeff r).natAbs * x.den ^ (f.natDegree - r) := by
        have := Int.natAbs_dvd_natAbs.mpr hdvd_trail
        simpa [Int.natAbs_mul, Int.natAbs_pow] using this
      have hcop : Nat.Coprime x.num.natAbs (x.den ^ (f.natDegree - r)) :=
        x.reduced.pow_right (f.natDegree - r)
      have hdvd_c : x.num.natAbs ∣ (f.coeff r).natAbs := hcop.dvd_of_dvd_mul_right hdvd_nat
      have hr_nat : (f.coeff r).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hr_ne
      exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hr_nat) hdvd_c).trans (hB r)
  exact ⟨hnum_le, hden_le⟩

lemma checkSing_sound {l : List (ℤ × ℕ × ℕ)} {w : SingWitness} (hw : checkSing l w)
    {u : ℚ × ℚ} (h0 : MvPolynomial.aeval ![u.1, u.2] (poly l) = 0)
    (hd : ∀ i : Fin 2, MvPolynomial.aeval ![u.1, u.2] (MvPolynomial.pderiv i (poly l)) = 0) :
    u.1.num.natAbs ≤ singBoxBound l w ∧ u.1.den ≤ singBoxBound l w ∧
    u.2.num.natAbs ≤ singBoxBound l w ∧ u.2.den ≤ singBoxBound l w := by
  obtain ⟨hX_uni, hX_ne, hY_uni, hY_ne⟩ := hw
  set S₁ := singElimX l w
  set S₂ := singElimY l w
  have hS₁_eval : MvPolynomial.aeval ![u.1, u.2] (poly S₁) = 0 := by
    simp [S₁, singElimX, poly_append, poly_mulList, poly_pderiv1List, h0, hd 1]
  have hS₂_eval : MvPolynomial.aeval ![u.1, u.2] (poly S₂) = 0 := by
    simp [S₂, singElimY, poly_append, poly_mulList, poly_pderiv0List, h0, hd 0]
  have hS₁_supp : ∀ m ∈ (poly S₁).support, m 1 = 0 := by
    intro m hm
    obtain ⟨t, ht, h0t, h1t⟩ := support_poly_subset_list S₁ m hm
    rcases hX_uni t ht with ht1 | ht0
    · omega
    · exfalso
      rw [coeffAt_eq, h0t, h1t, ← fin2_finsupp_eq] at ht0
      exact MvPolynomial.mem_support_iff.mp hm ht0
  have hS₂_supp : ∀ m ∈ (poly S₂).support, m 0 = 0 := by
    intro m hm
    obtain ⟨t, ht, h0t, h1t⟩ := support_poly_subset_list S₂ m hm
    rcases hY_uni t ht with ht0 | htc0
    · omega
    · exfalso
      rw [coeffAt_eq, h0t, h1t, ← fin2_finsupp_eq] at htc0
      exact MvPolynomial.mem_support_iff.mp hm htc0
  let f₁ : Polynomial ℤ := ∑ m ∈ (poly S₁).support, Polynomial.monomial (m 0) ((poly S₁).coeff m)
  have hf₁_coeff : ∀ k : ℕ, f₁.coeff k = (poly S₁).coeff (Finsupp.single 0 k) := by
    intro k
    simp only [f₁, poly_finset_sum_coeff, Polynomial.coeff_monomial]
    by_cases hk : Finsupp.single (0 : Fin 2) k ∈ (poly S₁).support
    · rw [Finset.sum_eq_single (Finsupp.single 0 k)]
      · simp
      · intro m hm hne
        refine Finsupp.single_eq_of_ne ?_
        intro h0eq
        apply hne
        rw [fin2_finsupp_eq m, hS₁_supp m hm, h0eq]
        simp
      · intro h; exact absurd hk h
    · rw [Finset.sum_eq_zero]
      · exact (MvPolynomial.notMem_support_iff.mp hk).symm
      · intro m hm
        refine Finsupp.single_eq_of_ne ?_
        intro h0eq
        apply hk
        have hm_eq : m = Finsupp.single (0 : Fin 2) k := by
          rw [fin2_finsupp_eq m, hS₁_supp m hm, h0eq]
          simp
        exact hm_eq ▸ hm
  have hf₁_ne : f₁ ≠ 0 := by
    obtain ⟨t, ht, htc⟩ := hX_ne
    have h1z : t.2.2 = 0 := (hX_uni t ht).resolve_right htc
    intro hf0
    have := congrArg (fun q : Polynomial ℤ => q.coeff t.2.1) hf0
    rw [hf₁_coeff, Polynomial.coeff_zero] at this
    rw [coeffAt_eq, h1z, Finsupp.single_zero, add_zero] at htc
    exact htc this
  have hf₁_eval : Polynomial.aeval u.1 f₁ = 0 := by
    rw [← hS₁_eval]
    conv_rhs => rw [(poly S₁).as_sum]
    simp only [f₁, map_sum, Polynomial.aeval_monomial, MvPolynomial.aeval_monomial]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp [hS₁_supp m hm]
  have hu1 := rat_root_bound_of_poly hf₁_ne hf₁_eval (B := coeffBound S₁) (Nat.le_add_right 1 _)
    (fun k => by rw [hf₁_coeff]; exact coeff_natAbs_poly_le S₁ _)
  let f₂ : Polynomial ℤ := ∑ m ∈ (poly S₂).support, Polynomial.monomial (m 1) ((poly S₂).coeff m)
  have hf₂_coeff : ∀ k : ℕ, f₂.coeff k = (poly S₂).coeff (Finsupp.single 1 k) := by
    intro k
    simp only [f₂, poly_finset_sum_coeff, Polynomial.coeff_monomial]
    by_cases hk : Finsupp.single (1 : Fin 2) k ∈ (poly S₂).support
    · rw [Finset.sum_eq_single (Finsupp.single 1 k)]
      · simp
      · intro m hm hne
        refine Finsupp.single_eq_of_ne ?_
        intro h1eq
        apply hne
        rw [fin2_finsupp_eq m, hS₂_supp m hm, h1eq]
        simp
      · intro h; exact absurd hk h
    · rw [Finset.sum_eq_zero]
      · exact (MvPolynomial.notMem_support_iff.mp hk).symm
      · intro m hm
        refine Finsupp.single_eq_of_ne ?_
        intro h1eq
        apply hk
        have hm_eq : m = Finsupp.single (1 : Fin 2) k := by
          rw [fin2_finsupp_eq m, hS₂_supp m hm, h1eq]
          simp
        exact hm_eq ▸ hm
  have hf₂_ne : f₂ ≠ 0 := by
    obtain ⟨t, ht, htc⟩ := hY_ne
    have h0z : t.2.1 = 0 := (hY_uni t ht).resolve_right htc
    intro hf0
    have := congrArg (fun q : Polynomial ℤ => q.coeff t.2.2) hf0
    rw [hf₂_coeff, Polynomial.coeff_zero] at this
    rw [coeffAt_eq, h0z, Finsupp.single_zero, zero_add] at htc
    exact htc this
  have hf₂_eval : Polynomial.aeval u.2 f₂ = 0 := by
    rw [← hS₂_eval]
    conv_rhs => rw [(poly S₂).as_sum]
    simp only [f₂, map_sum, Polynomial.aeval_monomial, MvPolynomial.aeval_monomial]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp [hS₂_supp m hm]
  have hu2 := rat_root_bound_of_poly hf₂_ne hf₂_eval (B := coeffBound S₂) (Nat.le_add_right 1 _)
    (fun k => by rw [hf₂_coeff]; exact coeff_natAbs_poly_le S₂ _)
  exact ⟨hu1.1.trans (le_max_left _ _), hu1.2.trans (le_max_left _ _),
    hu2.1.trans (le_max_right _ _), hu2.2.trans (le_max_right _ _)⟩

lemma clear_denom_mv {σ : Type*} (f : MvPolynomial σ ℚ) :
    ∃ (D : ℕ) (fZ : MvPolynomial σ ℤ),
      0 < D ∧ MvPolynomial.map (Int.castRingHom ℚ) fZ = MvPolynomial.C (D : ℚ) * f := by
  classical
  let D : ℕ := ∏ m ∈ f.support, (f.coeff m).den
  have hD : 0 < D := Finset.prod_pos fun m _ => (f.coeff m).pos
  let fZ : MvPolynomial σ ℤ :=
    ∑ m ∈ f.support, MvPolynomial.monomial m ((f.coeff m).num * Int.ofNat (D / (f.coeff m).den))
  refine ⟨D, fZ, hD, ?_⟩
  ext m
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
  simp only [fZ, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
  split_ifs with hm
  · have hdvd : (f.coeff m).den ∣ D := Finset.dvd_prod_of_mem _ hm
    have hden_ne : ((f.coeff m).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (f.coeff m).den_nz
    simp only [Int.coe_castRingHom, Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast]
    have hD_eq : (D : ℚ) = ((D / (f.coeff m).den : ℕ) : ℚ) * ((f.coeff m).den : ℚ) := by
      exact_mod_cast (Nat.div_mul_cancel hdvd).symm
    have hnum : ((f.coeff m).den : ℚ) * f.coeff m = ((f.coeff m).num : ℚ) := by
      conv_lhs => arg 2; rw [← Rat.num_div_den (f.coeff m)]
      exact mul_div_cancel₀ _ hden_ne
    rw [hD_eq, mul_assoc, hnum, mul_comm]
  · rw [MvPolynomial.notMem_support_iff.mp hm, mul_zero, map_zero]

lemma clear_denom_poly (f : Polynomial ℚ) :
    ∃ (D : ℕ) (fZ : Polynomial ℤ),
      0 < D ∧ Polynomial.map (Int.castRingHom ℚ) fZ = Polynomial.C (D : ℚ) * f := by
  classical
  let D : ℕ := ∏ k ∈ f.support, (f.coeff k).den
  have hD : 0 < D := Finset.prod_pos fun k _ => (f.coeff k).pos
  let fZ : Polynomial ℤ :=
    ∑ k ∈ f.support, Polynomial.monomial k ((f.coeff k).num * Int.ofNat (D / (f.coeff k).den))
  refine ⟨D, fZ, hD, ?_⟩
  ext k
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  simp only [fZ, poly_finset_sum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply,
    Finset.sum_ite_eq']
  split_ifs with hk
  · have hdvd : (f.coeff k).den ∣ D := Finset.dvd_prod_of_mem _ hk
    have hden_ne : ((f.coeff k).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (f.coeff k).den_nz
    simp only [Int.coe_castRingHom, Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast]
    have hD_eq : (D : ℚ) = ((D / (f.coeff k).den : ℕ) : ℚ) * ((f.coeff k).den : ℚ) := by
      exact_mod_cast (Nat.div_mul_cancel hdvd).symm
    have hnum : ((f.coeff k).den : ℚ) * f.coeff k = ((f.coeff k).num : ℚ) := by
      conv_lhs => arg 2; rw [← Rat.num_div_den (f.coeff k)]
      exact mul_div_cancel₀ _ hden_ne
    rw [hD_eq, mul_assoc, hnum, mul_comm]
  · rw [Polynomial.notMem_support_iff.mp hk, mul_zero, map_zero]

lemma clear_denom_frac (f : Polynomial (FractionRing (Polynomial ℚ))) :
    ∃ (d : Polynomial ℚ) (g : Polynomial (Polynomial ℚ)),
      d ≠ 0 ∧ Polynomial.map (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ))) g =
        Polynomial.C (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) d) * f := by
  classical
  let ι := algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ))
  have hsurj : ∀ k : ℕ, ∃ a : Polynomial ℚ, ∃ s : nonZeroDivisors (Polynomial ℚ),
      f.coeff k * ι s.1 = ι a := fun k => by
    obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial ℚ)) (f.coeff k)
    exact ⟨a, s, h⟩
  let a : ℕ → Polynomial ℚ := fun k => (hsurj k).choose
  let s : ℕ → nonZeroDivisors (Polynomial ℚ) := fun k => (hsurj k).choose_spec.choose
  have hs_spec : ∀ k, f.coeff k * ι (s k).1 = ι (a k) := fun k => (hsurj k).choose_spec.choose_spec
  let d : Polynomial ℚ := ∏ k ∈ f.support, (s k).1
  have hd : d ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => nonZeroDivisors.ne_zero (s k).2
  let g : Polynomial (Polynomial ℚ) :=
    ∑ k ∈ f.support, Polynomial.monomial k (a k * ∏ j ∈ f.support.erase k, (s j).1)
  refine ⟨d, g, hd, ?_⟩
  ext k
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  simp only [g, poly_finset_sum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply,
    Finset.sum_ite_eq']
  split_ifs with hk
  · have hd_eq : d = (s k).1 * ∏ j ∈ f.support.erase k, (s j).1 :=
      (Finset.mul_prod_erase f.support (fun j => (s j).1) hk).symm
    rw [hd_eq, map_mul, map_mul]
    calc ι (a k) * ι (∏ j ∈ f.support.erase k, (s j).1)
        = (f.coeff k * ι (s k).1) * ι (∏ j ∈ f.support.erase k, (s j).1) := by rw [hs_spec k]
      _ = ι (s k).1 * ι (∏ j ∈ f.support.erase k, (s j).1) * f.coeff k := by ring
  · rw [Polynomial.notMem_support_iff.mp hk, mul_zero, map_zero]

lemma exists_elim_var1 {p : MvPolynomial (Fin 2) ℤ}
    (hpQ : Irreducible (MvPolynomial.map (Int.castRingHom ℚ) p)) :
    ∃ A C : MvPolynomial (Fin 2) ℤ,
      A * p + C * MvPolynomial.pderiv 1 p ≠ 0 ∧
      ∀ m ∈ (A * p + C * MvPolynomial.pderiv 1 p).support, m 1 = 0 := by
  classical
  let pQ : MvPolynomial (Fin 2) ℚ := MvPolynomial.map (Int.castRingHom ℚ) p
  have hpQ0 : pQ ≠ 0 := hpQ.ne_zero
  by_cases hd1 : MvPolynomial.pderiv 1 pQ = 0
  · refine ⟨1, 0, ?_, ?_⟩
    · simp only [one_mul, zero_mul, add_zero]
      intro hp0
      apply hpQ0
      simp [pQ, hp0]
    · simp only [one_mul, zero_mul, add_zero]
      intro m hm
      by_contra hm1
      have hpos : 0 < m 1 := Nat.pos_of_ne_zero hm1
      let m' : Fin 2 →₀ ℕ := Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1 - 1)
      have hm'_add : m' + Finsupp.single 1 1 = m := by
        ext i; fin_cases i
        · simp [m']
        · simp [m']; omega
      have h0 := congrArg (fun q : MvPolynomial (Fin 2) ℚ => q.coeff m') hd1
      rw [MvPolynomial.coeff_pderiv, hm'_add] at h0
      simp only [MvPolynomial.coeff_zero] at h0
      have hm'1_ne : ((m' 1 : ℚ) + 1) ≠ 0 := by positivity
      have hcoeff0 : pQ.coeff m = 0 := (mul_eq_zero.mp h0).resolve_right hm'1_ne
      rw [MvPolynomial.coeff_map] at hcoeff0
      have hpcoeff0 : p.coeff m = 0 := Int.cast_injective (α := ℚ) (by simpa using hcoeff0)
      exact MvPolynomial.mem_support_iff.mp hm hpcoeff0
  · let eSwap : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
      MvPolynomial.renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)
    let e0 : MvPolynomial (Fin 1) ℚ ≃ₐ[ℚ] Polynomial ℚ :=
      (MvPolynomial.finSuccEquiv ℚ 0).trans
        (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv ℚ (Fin 0)))
    let eXY : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] Polynomial (Polynomial ℚ) :=
      (eSwap.trans (MvPolynomial.finSuccEquiv ℚ 1)).trans (Polynomial.mapAlgEquiv e0)
    have heXY_C : ∀ r : ℚ, eXY (MvPolynomial.C r) = Polynomial.C (Polynomial.C r) := by
      intro r
      change eXY (algebraMap ℚ (MvPolynomial (Fin 2) ℚ) r) = Polynomial.C (Polynomial.C r)
      rw [AlgEquiv.commutes]
      simp [Polynomial.algebraMap_eq]
    have heXY_X0 : eXY (MvPolynomial.X 0) = Polynomial.C Polynomial.X := by
      have h1 : eSwap (MvPolynomial.X 0) = MvPolynomial.X (Fin.succ 0) := by
        simp [eSwap]
      have h2 : MvPolynomial.finSuccEquiv ℚ 1 (MvPolynomial.X (Fin.succ 0)) =
          Polynomial.C (MvPolynomial.X 0) := MvPolynomial.finSuccEquiv_X_succ
      have h3 : e0 (MvPolynomial.X 0) = Polynomial.X := by
        simp [e0, MvPolynomial.finSuccEquiv_X_zero]
      dsimp only [eXY]
      rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, h1, h2]
      change Polynomial.map e0.toRingHom (Polynomial.C (MvPolynomial.X 0)) = Polynomial.C Polynomial.X
      rw [Polynomial.map_C]
      exact congrArg Polynomial.C h3
    have heXY_X1 : eXY (MvPolynomial.X 1) = Polynomial.X := by
      simp [eXY, eSwap, e0, MvPolynomial.finSuccEquiv_X_zero]
    have heXY_pderiv1 : ∀ f : MvPolynomial (Fin 2) ℚ,
        eXY (MvPolynomial.pderiv 1 f) = Polynomial.derivative (eXY f) := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C r =>
        rw [MvPolynomial.pderiv_C, map_zero, heXY_C, Polynomial.derivative_C]
      | add a b ha hb =>
        simp [map_add, ha, hb]
      | mul_X a i ha =>
        rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, map_mul, ha,
          Polynomial.derivative_mul]
        fin_cases i
        · dsimp only
          change Polynomial.derivative (eXY a) * eXY (MvPolynomial.X 0) +
              eXY a * eXY (MvPolynomial.pderiv 1 (MvPolynomial.X 0)) =
            Polynomial.derivative (eXY a) * eXY (MvPolynomial.X 0) +
              eXY a * Polynomial.derivative (eXY (MvPolynomial.X 0))
          have h0 : MvPolynomial.pderiv (1 : Fin 2)
              (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) = 0 := by simp
          rw [h0, heXY_X0, Polynomial.derivative_C, map_zero]
        · dsimp only
          simp [heXY_X1]
    let K := FractionRing (Polynomial ℚ)
    let ι : Polynomial ℚ →+* K := algebraMap (Polynomial ℚ) K
    have hι : Function.Injective ι := IsFractionRing.injective (Polynomial ℚ) K
    let pP : Polynomial (Polynomial ℚ) := eXY pQ
    let pK : Polynomial K := Polynomial.map ι pP
    let qK : Polynomial K := Polynomial.derivative pK
    have hpK_ne : pK ≠ 0 := by
      intro h0
      apply hpQ0
      apply eXY.injective
      rw [map_zero]
      exact Polynomial.map_injective ι hι (by simpa [pK] using h0)
    have hqK_eq : qK = Polynomial.map ι (eXY (MvPolynomial.pderiv 1 pQ)) := by
      dsimp only [qK, pK, pP]
      rw [heXY_pderiv1, Polynomial.derivative_map]
    have hqK_ne : qK ≠ 0 := by
      rw [hqK_eq]
      intro h0
      apply hd1
      apply eXY.injective
      rw [map_zero]
      exact Polynomial.map_injective ι hι (by simpa using h0)
    have hpK_deg_pos : pK.natDegree ≠ 0 := by
      intro h0
      apply hqK_ne
      dsimp only [qK]
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
      simp
    have hqK_deg_lt : qK.natDegree < pK.natDegree :=
      Polynomial.natDegree_derivative_lt hpK_deg_pos
    have hcop : IsCoprime pK qK := by
      let g := EuclideanDomain.gcd pK qK
      have hg_dvd_p : g ∣ pK := EuclideanDomain.gcd_dvd_left pK qK
      have hg_dvd_q : g ∣ qK := EuclideanDomain.gcd_dvd_right pK qK
      by_cases hgu : IsUnit g
      · obtain ⟨u, hu⟩ := hgu
        have hbez := EuclideanDomain.gcd_eq_gcd_ab pK qK
        refine ⟨(u⁻¹ : (Polynomial K)ˣ) * EuclideanDomain.gcdA pK qK,
          (u⁻¹ : (Polynomial K)ˣ) * EuclideanDomain.gcdB pK qK, ?_⟩
        calc (u⁻¹ : (Polynomial K)ˣ) * EuclideanDomain.gcdA pK qK * pK +
              (u⁻¹ : (Polynomial K)ˣ) * EuclideanDomain.gcdB pK qK * qK
            = (u⁻¹ : (Polynomial K)ˣ) * (pK * EuclideanDomain.gcdA pK qK +
                qK * EuclideanDomain.gcdB pK qK) := by ring
          _ = (u⁻¹ : (Polynomial K)ˣ) * g := by rw [← hbez]
          _ = 1 := by rw [← hu]; exact Units.inv_mul u
      · exfalso
        have hg0 : g ≠ 0 := fun h0 => hqK_ne (zero_dvd_iff.mp (h0 ▸ hg_dvd_q))
        have hg_deg_pos : 0 < g.natDegree :=
          Nat.pos_of_ne_zero fun h0 => hgu (Polynomial.isUnit_iff_degree_eq_zero.mpr
            (Polynomial.degree_eq_iff_natDegree_eq hg0 |>.mpr h0))
        have hg_deg_lt : g.natDegree < pK.natDegree :=
          lt_of_le_of_lt (Polynomial.natDegree_le_of_dvd hg_dvd_q hqK_ne) hqK_deg_lt
        obtain ⟨h, hpK_eq⟩ := hg_dvd_p
        have hh0 : h ≠ 0 := fun h0 => hpK_ne (by rw [hpK_eq, h0, mul_zero])
        have hh_deg_lt : h.natDegree < pK.natDegree := by
          have := Polynomial.natDegree_mul hg0 hh0
          rw [← hpK_eq] at this
          omega
        obtain ⟨d₁, G, hd₁, hG⟩ := clear_denom_frac g
        obtain ⟨d₂, H, hd₂, hH⟩ := clear_denom_frac h
        have hGH_K : Polynomial.map ι (Polynomial.C (d₁ * d₂) * pP) =
            Polynomial.map ι (G * H) := by
          rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, map_mul,
            Polynomial.C_mul, hG, hH]
          calc Polynomial.C (ι d₁) * Polynomial.C (ι d₂) * pK
              = Polynomial.C (ι d₁) * Polynomial.C (ι d₂) * (g * h) := by rw [hpK_eq]
            _ = Polynomial.C (ι d₁) * g * (Polynomial.C (ι d₂) * h) := by ring
        have hGH_P : Polynomial.C (d₁ * d₂) * pP = G * H :=
          Polynomial.map_injective ι hι hGH_K
        have hGH_mv : eXY.symm (Polynomial.C (d₁ * d₂)) * pQ = eXY.symm G * eXY.symm H := by
          have := congrArg eXY.symm hGH_P
          simpa [pP] using this
        have hpQ_prime : Prime pQ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hpQ
        have hpQ_dvd : pQ ∣ eXY.symm G * eXY.symm H :=
          ⟨eXY.symm (Polynomial.C (d₁ * d₂)), by rw [← hGH_mv, mul_comm]⟩
        rcases hpQ_prime.dvd_or_dvd hpQ_dvd with hG_dvd | hH_dvd
        · have hG_dvd_K : pK ∣ Polynomial.C (ι d₁) * g := by
            rw [← hG]
            have : pP ∣ G := by
              obtain ⟨r, hr⟩ := hG_dvd
              refine ⟨eXY r, ?_⟩
              have := congrArg eXY hr
              simpa [pP] using this
            exact map_dvd (Polynomial.mapRingHom ι) this
          have hC_unit : IsUnit (Polynomial.C (ι d₁)) :=
            Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
              intro h0
              exact hd₁ (hι (by simpa using h0))))
          have hpK_dvd_g : pK ∣ g := by
            obtain ⟨u, hu⟩ := hC_unit
            obtain ⟨r, hr⟩ := hG_dvd_K
            refine ⟨(u⁻¹ : (Polynomial K)ˣ) * r, ?_⟩
            calc g = (u⁻¹ : (Polynomial K)ˣ) * (Polynomial.C (ι d₁) * g) := by
                  rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]
              _ = (u⁻¹ : (Polynomial K)ˣ) * (pK * r) := by rw [hr]
              _ = pK * ((u⁻¹ : (Polynomial K)ˣ) * r) := by ring
          exact absurd (Polynomial.natDegree_le_of_dvd hpK_dvd_g hg0) (not_le_of_gt hg_deg_lt)
        · have hH_dvd_K : pK ∣ Polynomial.C (ι d₂) * h := by
            rw [← hH]
            have : pP ∣ H := by
              obtain ⟨r, hr⟩ := hH_dvd
              refine ⟨eXY r, ?_⟩
              have := congrArg eXY hr
              simpa [pP] using this
            exact map_dvd (Polynomial.mapRingHom ι) this
          have hC_unit : IsUnit (Polynomial.C (ι d₂)) :=
            Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
              intro h0
              exact hd₂ (hι (by simpa using h0))))
          have hpK_dvd_h : pK ∣ h := by
            obtain ⟨u, hu⟩ := hC_unit
            obtain ⟨r, hr⟩ := hH_dvd_K
            refine ⟨(u⁻¹ : (Polynomial K)ˣ) * r, ?_⟩
            calc h = (u⁻¹ : (Polynomial K)ˣ) * (Polynomial.C (ι d₂) * h) := by
                  rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]
              _ = (u⁻¹ : (Polynomial K)ˣ) * (pK * r) := by rw [hr]
              _ = pK * ((u⁻¹ : (Polynomial K)ˣ) * r) := by ring
          exact absurd (Polynomial.natDegree_le_of_dvd hpK_dvd_h hh0) (not_le_of_gt hh_deg_lt)
    obtain ⟨aK, cK, hacK⟩ := hcop
    obtain ⟨da, A_P, hda, hA_P⟩ := clear_denom_frac aK
    obtain ⟨dc, C_P, hdc, hC_P⟩ := clear_denom_frac cK
    have hbez_K : Polynomial.map ι
        (Polynomial.C dc * A_P * pP + Polynomial.C da * C_P * eXY (MvPolynomial.pderiv 1 pQ)) =
        Polynomial.map ι (Polynomial.C (da * dc)) := by
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_C,
        show Polynomial.map ι A_P = Polynomial.C (ι da) * aK from hA_P,
        show Polynomial.map ι C_P = Polynomial.C (ι dc) * cK from hC_P,
        ← hqK_eq]
      change Polynomial.C (ι dc) * (Polynomial.C (ι da) * aK) * pK +
            Polynomial.C (ι da) * (Polynomial.C (ι dc) * cK) * qK =
          Polynomial.C (ι (da * dc))
      calc Polynomial.C (ι dc) * (Polynomial.C (ι da) * aK) * pK +
            Polynomial.C (ι da) * (Polynomial.C (ι dc) * cK) * qK
          = Polynomial.C (ι da) * Polynomial.C (ι dc) * (aK * pK + cK * qK) := by ring
        _ = Polynomial.C (ι da) * Polynomial.C (ι dc) * 1 := by rw [hacK]
        _ = Polynomial.C (ι (da * dc)) := by rw [mul_one, map_mul, Polynomial.C_mul]
    have hbez_P : Polynomial.C dc * A_P * pP +
        Polynomial.C da * C_P * eXY (MvPolynomial.pderiv 1 pQ) = Polynomial.C (da * dc) :=
      Polynomial.map_injective ι hι hbez_K
    let AQ : MvPolynomial (Fin 2) ℚ := eXY.symm (Polynomial.C dc * A_P)
    let CQ : MvPolynomial (Fin 2) ℚ := eXY.symm (Polynomial.C da * C_P)
    let RQ : MvPolynomial (Fin 2) ℚ := eXY.symm (Polynomial.C (da * dc))
    have hbez_Q : AQ * pQ + CQ * MvPolynomial.pderiv 1 pQ = RQ := by
      have := congrArg eXY.symm hbez_P
      simpa [AQ, CQ, RQ, pP] using this
    have hRQ_ne : RQ ≠ 0 := by
      intro h0
      have hC0 : Polynomial.C (da * dc) = 0 := by
        apply eXY.symm.injective
        simpa [RQ] using h0
      exact mul_ne_zero hda hdc (Polynomial.C_eq_zero.mp hC0)
    have hRQ_uni : ∀ m ∈ RQ.support, m 1 = 0 := by
      have hRQ_eq : RQ = Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) (da * dc) := by
        apply eXY.injective
        simp only [RQ, AlgEquiv.apply_symm_apply]
        have hcomp : ∀ r : Polynomial ℚ,
            eXY (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) r) = Polynomial.C r := by
          intro r
          refine Polynomial.induction_on' r (fun f g hf hg => by simp [hf, hg]) (fun k c => ?_)
          rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
            map_mul, map_pow, heXY_C, heXY_X0, ← Polynomial.C_pow, ← Polynomial.C_mul,
            Polynomial.C_mul_X_pow_eq_monomial]
        exact (hcomp (da * dc)).symm
      rw [hRQ_eq]
      intro m hm
      rw [Polynomial.aeval_eq_sum_range] at hm
      have hm' : ∃ k ∈ Finset.range ((da * dc).natDegree + 1),
          m ∈ ((da * dc).coeff k • (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ k).support := by
        by_contra hnone
        push Not at hnone
        apply MvPolynomial.mem_support_iff.mp hm
        rw [MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun k hk => MvPolynomial.notMem_support_iff.mp (hnone k hk)
      obtain ⟨k, _, hmk⟩ := hm'
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.C_apply,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, zero_add, mul_one,
        MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hmk
      split_ifs at hmk with heq
      · rw [← heq]; simp
      · exact absurd rfl hmk
    obtain ⟨Da, AZ, hDa, hAZ⟩ := clear_denom_mv AQ
    obtain ⟨Dc, CZ, hDc, hCZ⟩ := clear_denom_mv CQ
    have hmap : MvPolynomial.map (Int.castRingHom ℚ)
        (MvPolynomial.C (Dc : ℤ) * AZ * p +
          MvPolynomial.C (Da : ℤ) * CZ * MvPolynomial.pderiv 1 p) =
        MvPolynomial.C ((Da * Dc : ℕ) : ℚ) * RQ := by
      rw [map_add, map_mul, map_mul, map_mul, map_mul, MvPolynomial.map_C, MvPolynomial.map_C,
        hAZ, hCZ, ← MvPolynomial.pderiv_map]
      simp only [Int.coe_castRingHom, Int.cast_natCast, Nat.cast_mul]
      change MvPolynomial.C (Dc : ℚ) * (MvPolynomial.C (Da : ℚ) * AQ) * pQ +
            MvPolynomial.C (Da : ℚ) * (MvPolynomial.C (Dc : ℚ) * CQ) *
              MvPolynomial.pderiv 1 pQ =
          MvPolynomial.C ((Da : ℚ) * (Dc : ℚ)) * RQ
      calc MvPolynomial.C (Dc : ℚ) * (MvPolynomial.C (Da : ℚ) * AQ) * pQ +
            MvPolynomial.C (Da : ℚ) * (MvPolynomial.C (Dc : ℚ) * CQ) *
              MvPolynomial.pderiv 1 pQ
          = MvPolynomial.C ((Da : ℚ) * (Dc : ℚ)) * (AQ * pQ + CQ * MvPolynomial.pderiv 1 pQ) := by
            rw [map_mul]; ring
        _ = MvPolynomial.C ((Da : ℚ) * (Dc : ℚ)) * RQ := by rw [hbez_Q]
    refine ⟨MvPolynomial.C (Dc : ℤ) * AZ, MvPolynomial.C (Da : ℤ) * CZ, ?_, ?_⟩
    · intro h0
      rw [h0, map_zero] at hmap
      have hC_ne : (MvPolynomial.C ((Da * Dc : ℕ) : ℚ) : MvPolynomial (Fin 2) ℚ) ≠ 0 := by
        simp [Nat.pos_iff_ne_zero.mp hDa, Nat.pos_iff_ne_zero.mp hDc]
      exact mul_ne_zero hC_ne hRQ_ne hmap.symm
    · intro m hm
      apply hRQ_uni m
      rw [MvPolynomial.mem_support_iff]
      intro hRQ0
      have h1 := congrArg (fun f : MvPolynomial (Fin 2) ℚ => f.coeff m) hmap
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul, hRQ0, mul_zero] at h1
      have h2 : (MvPolynomial.C (Dc : ℤ) * AZ * p +
          MvPolynomial.C (Da : ℤ) * CZ * MvPolynomial.pderiv 1 p).coeff m = 0 :=
        Int.cast_injective (α := ℚ) (by simpa using h1)
      exact MvPolynomial.mem_support_iff.mp hm h2

lemma exists_elim_var0 {p : MvPolynomial (Fin 2) ℤ}
    (hpQ : Irreducible (MvPolynomial.map (Int.castRingHom ℚ) p)) :
    ∃ A B : MvPolynomial (Fin 2) ℤ,
      A * p + B * MvPolynomial.pderiv 0 p ≠ 0 ∧
      ∀ m ∈ (A * p + B * MvPolynomial.pderiv 0 p).support, m 0 = 0 := by
  let sw : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  let eZ : MvPolynomial (Fin 2) ℤ ≃+* MvPolynomial (Fin 2) ℤ :=
    (MvPolynomial.renameEquiv ℤ sw).toRingEquiv
  let eQ : MvPolynomial (Fin 2) ℚ ≃+* MvPolynomial (Fin 2) ℚ :=
    (MvPolynomial.renameEquiv ℚ sw).toRingEquiv
  have hpQ' : Irreducible (MvPolynomial.map (Int.castRingHom ℚ) (eZ p)) := by
    have hcomm : MvPolynomial.map (Int.castRingHom ℚ) (eZ p) =
        eQ (MvPolynomial.map (Int.castRingHom ℚ) p) := by
      simp [eZ, eQ, MvPolynomial.map_rename]
    rw [hcomm]
    exact (MulEquiv.irreducible_iff eQ.toMulEquiv).mpr hpQ
  obtain ⟨A', B', hne', hsupp'⟩ := exists_elim_var1 hpQ'
  refine ⟨eZ.symm A', eZ.symm B', ?_, ?_⟩
  · have hsum : eZ.symm A' * p + eZ.symm B' * MvPolynomial.pderiv 0 p =
        eZ.symm (A' * eZ p + B' * MvPolynomial.pderiv 1 (eZ p)) := by
      have hp0 : MvPolynomial.pderiv (0 : Fin 2) p =
          eZ.symm (MvPolynomial.pderiv (1 : Fin 2) (eZ p)) := by
        have h1 : MvPolynomial.pderiv (sw 0) (MvPolynomial.rename sw p) =
            MvPolynomial.rename sw (MvPolynomial.pderiv 0 p) :=
          MvPolynomial.pderiv_rename sw.injective 0 p
        have hsw0 : sw 0 = 1 := rfl
        rw [hsw0] at h1
        change MvPolynomial.pderiv 0 p = eZ.symm (MvPolynomial.pderiv 1 (eZ p))
        apply eZ.injective
        rw [RingEquiv.apply_symm_apply]
        exact h1.symm
      rw [hp0, map_add, map_mul, map_mul, RingEquiv.symm_apply_apply]
    rw [hsum]
    intro h0
    apply hne'
    apply eZ.symm.injective
    simpa using h0
  · have hsum : eZ.symm A' * p + eZ.symm B' * MvPolynomial.pderiv 0 p =
        eZ.symm (A' * eZ p + B' * MvPolynomial.pderiv 1 (eZ p)) := by
      have hp0 : MvPolynomial.pderiv (0 : Fin 2) p =
          eZ.symm (MvPolynomial.pderiv (1 : Fin 2) (eZ p)) := by
        have h1 : MvPolynomial.pderiv (sw 0) (MvPolynomial.rename sw p) =
            MvPolynomial.rename sw (MvPolynomial.pderiv 0 p) :=
          MvPolynomial.pderiv_rename sw.injective 0 p
        have hsw0 : sw 0 = 1 := rfl
        rw [hsw0] at h1
        change MvPolynomial.pderiv 0 p = eZ.symm (MvPolynomial.pderiv 1 (eZ p))
        apply eZ.injective
        rw [RingEquiv.apply_symm_apply]
        exact h1.symm
      rw [hp0, map_add, map_mul, map_mul, RingEquiv.symm_apply_apply]
    rw [hsum]
    intro m hm
    let m' : Fin 2 →₀ ℕ := Finsupp.mapDomain sw m
    have hm' : m' ∈ (A' * eZ p + B' * MvPolynomial.pderiv 1 (eZ p)).support := by
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      have hcoeff : (eZ.symm (A' * eZ p + B' * MvPolynomial.pderiv 1 (eZ p))).coeff m =
          (A' * eZ p + B' * MvPolynomial.pderiv 1 (eZ p)).coeff m' := by
        have h1 : (MvPolynomial.rename sw (eZ.symm (A' * eZ p + B' * MvPolynomial.pderiv 1 (eZ p)))).coeff m' =
            (eZ.symm (A' * eZ p + B' * MvPolynomial.pderiv 1 (eZ p))).coeff m :=
          MvPolynomial.coeff_rename_mapDomain sw sw.injective
            (eZ.symm (A' * eZ p + B' * MvPolynomial.pderiv 1 (eZ p))) m
        rw [← h1]
        have hcancel : MvPolynomial.rename sw (eZ.symm (A' * eZ p + B' * MvPolynomial.pderiv 1 (eZ p))) =
            A' * eZ p + B' * MvPolynomial.pderiv 1 (eZ p) :=
          eZ.apply_symm_apply _
        rw [hcancel]
      rw [← hcoeff]
      exact hm
    have h1 := hsupp' m' hm'
    have hmap : m' 1 = m 0 := by
      have hm_eq : m' = Finsupp.single (sw 0) (m 0) + Finsupp.single (sw 1) (m 1) := by
        dsimp only [m']
        conv_lhs => rw [fin2_finsupp_eq m]
        rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
      rw [hm_eq]
      simp [sw]
    omega

lemma checkSing_complete {l : List (ℤ × ℕ × ℕ)}
    (hpQ : Irreducible (MvPolynomial.map (Int.castRingHom ℚ) (poly l))) :
    ∃ w : SingWitness, checkSing l w := by
  obtain ⟨A₁, C₁, h1_ne, h1_supp⟩ := exists_elim_var1 hpQ
  obtain ⟨A₂, B₂, h2_ne, h2_supp⟩ := exists_elim_var0 hpQ
  let w : SingWitness := ((toBivList A₁, toBivList C₁), (toBivList A₂, toBivList B₂))
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · have hS₁ : poly (singElimX l w) = A₁ * poly l + C₁ * MvPolynomial.pderiv 1 (poly l) := by
      simp [singElimX, w, poly_append, poly_mulList, poly_pderiv1List, poly_toBivList]
    intro t _
    by_cases h0 : coeffAt (singElimX l w) t.2.1 t.2.2 = 0
    · exact Or.inr h0
    · left
      rw [coeffAt_eq, hS₁] at h0
      have hm : Finsupp.single (0 : Fin 2) t.2.1 + Finsupp.single (1 : Fin 2) t.2.2 ∈
          (A₁ * poly l + C₁ * MvPolynomial.pderiv 1 (poly l)).support :=
        MvPolynomial.mem_support_iff.mpr h0
      simpa using h1_supp _ hm
  · have hS₁ : poly (singElimX l w) = A₁ * poly l + C₁ * MvPolynomial.pderiv 1 (poly l) := by
      simp [singElimX, w, poly_append, poly_mulList, poly_pderiv1List, poly_toBivList]
    have hsupp : (poly (singElimX l w)).support.Nonempty :=
      MvPolynomial.support_nonempty.mpr (hS₁ ▸ h1_ne)
    obtain ⟨m, hm⟩ := hsupp
    obtain ⟨t, ht, h0t, h1t⟩ := support_poly_subset_list (singElimX l w) m hm
    refine ⟨t, ht, ?_⟩
    rw [coeffAt_eq, h0t, h1t, ← fin2_finsupp_eq]
    exact MvPolynomial.mem_support_iff.mp hm
  · have hS₂ : poly (singElimY l w) = A₂ * poly l + B₂ * MvPolynomial.pderiv 0 (poly l) := by
      simp [singElimY, w, poly_append, poly_mulList, poly_pderiv0List, poly_toBivList]
    intro t _
    by_cases h0 : coeffAt (singElimY l w) t.2.1 t.2.2 = 0
    · exact Or.inr h0
    · left
      rw [coeffAt_eq, hS₂] at h0
      have hm : Finsupp.single (0 : Fin 2) t.2.1 + Finsupp.single (1 : Fin 2) t.2.2 ∈
          (A₂ * poly l + B₂ * MvPolynomial.pderiv 0 (poly l)).support :=
        MvPolynomial.mem_support_iff.mpr h0
      simpa using h2_supp _ hm
  · have hS₂ : poly (singElimY l w) = A₂ * poly l + B₂ * MvPolynomial.pderiv 0 (poly l) := by
      simp [singElimY, w, poly_append, poly_mulList, poly_pderiv0List, poly_toBivList]
    have hsupp : (poly (singElimY l w)).support.Nonempty :=
      MvPolynomial.support_nonempty.mpr (hS₂ ▸ h2_ne)
    obtain ⟨m, hm⟩ := hsupp
    obtain ⟨t, ht, h0t, h1t⟩ := support_poly_subset_list (singElimY l w) m hm
    refine ⟨t, ht, ?_⟩
    rw [coeffAt_eq, h0t, h1t, ← fin2_finsupp_eq]
    exact MvPolynomial.mem_support_iff.mp hm


end HilbertSingularDecisionAux
