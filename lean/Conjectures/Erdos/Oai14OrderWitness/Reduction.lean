import Conjectures.Erdos.Oai14OrderWitness.Heights
import Conjectures.Erdos.Oai14OrderWitness.Packing
/-
SPDX-License-Identifier: Apache-2.0

Completeness of the five inventories and the ten search cases.

The residual coefficient ranges are joined first, then expanded along the
two arithmetic progressions for factors prime to six. The price bounds
select certified sublists. Finally, the two possible orders of addition
are reduced to the same check on three lists.
-/

/-

Add a band number to each price by counting crossed endpoints.
The height, price and value then form a single sort key.
-/
namespace OrderTriple.Witness.Packed

variable {n x y i e E d c p j : ℕ}

lemma cross_le (n y e i : ℕ) : field 96 i (crossed n y e) ≤ 1 := by
  rw [crossed,field_and]
  apply Nat.and_le_right.trans
  rw [field_rep_one (by decide)]
  split <;> decide

lemma crossed_field (hi : i < n) (he : e ≤ 260) (hc : 0 < c) (hh : c < 2^65)
    (hy : field 96 i y = c*2^23) :
    field 96 i (crossed n y e) = if e ≤ Witness.band c then 1 else 0 := by
  have hb : endpoint e ≤ 2^65 := by
    have hp := ep_mono he le_rfl
    exact hp.trans (by decide +kernel)
  rw [crossed,field_and,field_rep_one (by decide),ite_eq_left hi,
    show (1:ℕ) = 2^1-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
  have := ep_le hc hh he
  change field 96 i ((y + rep 96 n * (2^95 - endpoint e*2^23)) >>> 95) % 2 = _
  obtain ⟨f,hf,h⟩ := field_add 96 i y (rep 96 n * (2^95 - endpoint e*2^23))
  rw [shr_top,h,hy,field_rep (by decide) hi (by omega)]
  split <;> omega

lemma tally_le (h : e+d ≤ 260) (n y i : ℕ) : field 96 i (tally n y e d) ≤ e+d := by
  induction d generalizing i with
  | zero =>
    rw [tally,scale _ _,field_rep_one (by decide)]
    · split <;> omega
    intro j
    rw [field_rep_one (by decide)]
    split <;> omega
  | succ d ih =>
    have he := ih (by omega) i
    have hl (j : ℕ) : field 96 j (tally n y e d) ≤ e+d := ih (by omega) j
    rw [tally,uncarry _ _]
    · have := cross_le n y (e+d+1) i
      omega
    intro j
    have := cross_le n y (e+d+1) j
    have := hl j
    omega

lemma tally_field (hi : i < n) (he : e ≤ Witness.band c) (h : e+d ≤ 260)
    (hc : 0 < c) (hh : c < 2^65) (hy : field 96 i y = c*2^23) :
    field 96 i (tally n y e d) = min (Witness.band c) (e+d) := by
  induction d with
  | zero => rw [tally,field_rep (by decide) hi (by omega)]; omega
  | succ d ih =>
    rw [tally,uncarry _ _,ih (by omega),crossed_field hi (by omega) hc hh hy]
    · split <;> omega
    intro j
    have := tally_le (e:=e) (d:=d) (by omega) n y j
    have := cross_le n y (e+d+1) j
    omega

lemma entry_small (hc : c < 2^65) (hp : p < 8192) (hj : j ≤ 260) :
    entry c p j < 2^95 := by
  unfold entry record
  omega

theorem label_field (hi : i < n) (hc : 0 < c) (hh : c < 2^65) (hp : p < 8192)
    (he : e ≤ Witness.band c) (he' : Witness.band c ≤ e+d) (h : e+d ≤ 260)
    (hx : field 96 i x = record c p) :
    field 96 i (labelBands n e d x) = entry c p (Witness.band c) := by
  have hy : field 96 i (clip n 72 x * 2^23) = c*2^23 := by
    rw [scale _ _,field_clip hi (by decide),hx,record_low (by omega)]
    intro j
    have := clipped (by decide : 72 < 96) n j x
    omega
  have hz (j : ℕ) : field 96 j (tally n (clip n 72 x * 2^23) e d) * 2^85 < 2^96 := by
    have := tally_le h n (clip n 72 x * 2^23) j
    omega
  rw [labelBands,uncarry _ _,field_clip hi (by decide),hx,scale hz,
    tally_field hi he h hc hh hy,min_eq_left he',Nat.mod_eq_of_lt
      (show record c p < 2^85 by unfold record; omega)]
  · unfold entry record
    omega
  intro j
  rw [scale hz]
  have := tally_le h n (clip n 72 x * 2^23) j
  have := clipped (by decide : 85 < 96) n j x
  omega

end OrderTriple.Witness.Packed

/-

Logarithm table for numbers one or five modulo six.
-/
namespace OrderTriple.Witness

theorem log_entries : allN logCheck 267 = true ∧ logStart 0 = 0 ∧
    logStart 267 = 32768 := by decide +kernel

end OrderTriple.Witness

/-

All positive factors coprime to six occur in the short table whenever
their fourth powers are below the global height bound.
-/
namespace OrderTriple.Witness
open Packed

variable {x y i j k : ℕ}

lemma prime6_pos (i : ℕ) : 0 < prime6 i := by unfold prime6; omega
lemma prime6_mono (h : i ≤ j) : prime6 i ≤ prime6 j := by
  unfold prime6
  omega

lemma six_index (hx : x.Coprime 6) : ∃ i, prime6 i = x := by
  have h2 : ¬2 ∣ x := fun h => cop_not (p:=2) hx h (by decide)
  have h3 : ¬3 ∣ x := fun h => cop_not (p:=3) hx h (by decide)
  refine ⟨x/3,?_⟩
  unfold prime6
  omega

lemma index_small (hx : (prime6 i)^4 < 2^65) : i < 32768 := by
  by_contra! hi
  have hh := Nat.pow_le_pow_left (prime6_mono hi) 4
  exact (not_lt.mpr ((by decide : 2^65 ≤ (prime6 32768)^4).trans hh)) hx

lemma log_segment (hk : k < 267) : logStart k ≤ logStart (k+1) ∧
    ∀ i, logStart k ≤ i → i < logStart (k+1) → scaleLog (prime6 i) = k := by
  have ht := allN_valid log_entries.1 hk
  simp only [logCheck,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at ht
  refine ⟨ht.1,?_⟩
  intro i ha hb
  have hh := ht.2.resolve_left (by omega)
  have h₁ := hh.1.trans (Nat.pow_le_pow_left (prime6_mono ha) 16)
  have h₂ := (Nat.pow_le_pow_left (prime6_mono (show i ≤ logStart (k+1)-1 by omega)) 16).trans_lt hh.2
  have he := order_hi (h₂.trans_le (Nat.pow_le_pow_right (by decide) (show k+1 ≤ 2^10 by omega)))
  have lo := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp (h₁.trans_lt he)
  have hi := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    ((order_lo (pow_pos (prime6_pos i) 16) 10).trans_lt h₂)
  unfold scaleLog
  omega

lemma log_field (hk : k ≤ 267) (i : ℕ) : field 9 i (logTab k) =
    if i < logStart k then scaleLog (prime6 i) else 0 := by
  induction k with
  | zero => simp [log_entries.2.1,logTab,field_zero]
  | succ k ih =>
    obtain ⟨h,he⟩ := log_segment (show k < 267 by omega)
    rw [logTab,field_xor,ih (by omega),left_at]
    by_cases hi : i < logStart k
    · rw [ite_eq_left hi,ite_eq_left hi,Nat.xor_zero,ite_eq_left (hi.trans_le h)]
    rw [ite_eq_right hi,ite_eq_right hi,Nat.zero_xor,scale _ _,field_rep_one (by decide)]
    · split
      · rename_i ha
        rw [one_mul,ite_eq_left (by omega),he i (by omega) (by omega)]
      rw [zero_mul,ite_eq_right (by omega)]
    intro j
    rw [field_rep_one (by decide)]
    split <;> omega

theorem logAt_eq (hi : i < 32768) : logAt digitLog.val i = scaleLog (prime6 i) := by
  have h := log_field (show 267 ≤ 267 by decide) i
  rw [log_entries.2.2,ite_eq_left hi,field] at h
  rw [logAt,digitLog.eq,Nat.shiftRight_eq_div_pow]
  exact h

end OrderTriple.Witness

/-

An ordered index space for residual coefficients. The five cases are
odd fourth, odd third, even third, exact dyadic order three and higher
dyadic order with the fourth power parameter, respectively.
-/
namespace OrderTriple.Witness

structure Admissible (r : ℕ) (s : Coord) : Prop where
  amin : aMin r ≤ s.a
  aend : s.a < aEnd r
  quart : caseExp r = 3 → s.w = 0
  sf : Squarefree (sqPart s)
  lim : coeff r s < 2^caseBits r

variable {s v : Coord} {r t x y z w a b i : ℕ}

lemma cases_exp (r : ℕ) : caseExp r = 3 ∨ caseExp r = 4 := by
  unfold caseExp
  split <;> simp

lemma bits_bound (r : ℕ) : caseBits r ≤ 65 := by
  unfold caseBits
  split <;> decide

lemma price_lt (r : ℕ) (s : Coord) : priceOf r s < 8192 := by
  unfold priceOf price3 price4 cut
  split <;> omega

lemma bVal_mono (h : a ≤ b) : bVal a ≤ bVal b := by
  unfold bVal
  split_ifs <;> omega

lemma bVal_surj (h : b = 0 ∨ 3 ≤ b) : ∃ i, bVal i = b := by
  refine ⟨b-2,?_⟩
  unfold bVal
  split <;> omega

lemma coeff_pos (r : ℕ) (s : Coord) : 0 < coeff r s := by
  have := prime6_pos s.w
  have := prime6_pos s.z
  have := prime6_pos s.y
  unfold coeff pre
  positivity

lemma coeff_mono (r : ℕ) (ha : s.a ≤ v.a) (hb : s.b ≤ v.b) (hw : s.w ≤ v.w)
    (hz : s.z ≤ v.z) (hy : s.y ≤ v.y) : coeff r s ≤ coeff r v :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) ha)
    (Nat.pow_le_pow_right (by decide) (bVal_mono hb)))
    (Nat.pow_le_pow_left (prime6_mono hw) _)) (Nat.pow_le_pow_left (prime6_mono hz) _))
    (Nat.pow_le_pow_left (prime6_mono hy) _)

lemma Admissible.max (h : Admissible r s) : coeff r s < 2^65 :=
  h.lim.trans_le (Nat.pow_le_pow_right (by decide) (bits_bound r))

lemma Admissible.bounded (h : Admissible r s) :
    s.b < 64 ∧ s.w < 1024 ∧ s.z < 4096 ∧ s.y < 32768 := by
  have ha := h.max
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! hx
    have hm := coeff_mono (s:=⟨0,64,0,0,0⟩) (v:=s) r (Nat.zero_le _) hx
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    refine (not_lt.mpr (le_trans ?_ hm)) ha
    simp only [coeff,pre]
    rcases cases_exp r with he|he <;> rw [he] <;> decide
  · by_contra! hx
    have hm := coeff_mono (s:=⟨0,0,1024,0,0⟩) (v:=s) r (Nat.zero_le _) (Nat.zero_le _)
      hx (Nat.zero_le _) (Nat.zero_le _)
    refine (not_lt.mpr (le_trans ?_ hm)) ha
    simp only [coeff,pre]
    rcases cases_exp r with he|he <;> rw [he] <;> decide
  · by_contra! hx
    have hm := coeff_mono (s:=⟨0,0,0,4096,0⟩) (v:=s) r (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _) hx (Nat.zero_le _)
    refine (not_lt.mpr (le_trans ?_ hm)) ha
    simp only [coeff,pre]
    rcases cases_exp r with he|he <;> rw [he] <;> decide
  · by_contra! hx
    have hm := coeff_mono (s:=⟨0,0,0,0,32768⟩) (v:=s) r (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _) hx
    refine (not_lt.mpr (le_trans ?_ hm)) ha
    simp only [coeff,pre]
    rcases cases_exp r with he|he <;> rw [he] <;> decide

lemma Admissible.in_range (h : Admissible r s) :
    firstKey r ≤ key s ∧ key s < lastKey r := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.bounded
  have h₀ := h.amin
  have h₅ := h.aend
  simp only [firstKey,lastKey,key]
  omega

end OrderTriple.Witness

/-

A lexicographic jump is valid only after the next value in every
skipped coordinate has reached the height limit.
-/
namespace OrderTriple.Witness

variable {s v : Coord} {r n i endK : ℕ}

lemma ordered_jumps (h : fits s n = true) :
    key (goY s n) ≤ key (goZ s) ∧ key (goZ s) ≤ key (goW s) ∧
    key (goW s) ≤ key (goB s) ∧ key (goB s) ≤ key (goA s) := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at h
  simp only [key,goY,goZ,goW,goB,goA]
  omega

lemma step_le_A (h : fits s n = true) (r : ℕ) : stepKey r s n ≤ key (goA s) := by
  have hh := ordered_jumps h
  unfold stepKey
  split_ifs <;> omega

lemma step_le_B (h : fits s n = true) (he : coeff r (goB s) < 2^caseBits r) :
    stepKey r s n ≤ key (goB s) := by
  have hh := ordered_jumps h
  unfold stepKey
  rw [ite_eq_left he]
  split_ifs <;> omega

lemma step_le_W (h : fits s n = true) (h₁ : caseExp r = 4)
    (he : coeff r (goW s) < 2^caseBits r) : stepKey r s n ≤ key (goW s) := by
  have hh := ordered_jumps h
  unfold stepKey
  rw [ite_eq_left (And.intro h₁ he)]
  split_ifs <;> omega

lemma step_le_Z (h : fits s n = true) (he : coeff r (goZ s) < 2^caseBits r) :
    stepKey r s n ≤ key (goZ s) := by
  have hh := ordered_jumps h
  unfold stepKey
  rw [ite_eq_left he]
  split_ifs <;> omega

lemma Admissible.in_row (hv : Admissible r v) (h : fits s n = true)
    (hl : key s ≤ key v) (hh : key v < stepKey r s n) :
    ∃ j < n, v = goY s j := by
  obtain ⟨hb,hw,hz,hy⟩ := hv.bounded
  have h₀ := hh.trans_le (step_le_A h r)
  have ha : v.a = s.a := by
    simp only [key,goA] at hl h₀
    omega
  have hb' : v.b = s.b := by
    have h₁ : s.b ≤ v.b := by unfold key at hl; omega
    by_contra! hne
    have h₂ := (coeff_mono (s:=goB s) (v:=v) r ha.ge (by simp only [goB]; omega)
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)).trans_lt hv.lim
    have h₃ := hh.trans_le (step_le_B h h₂)
    simp only [key,goB] at h₃
    omega
  have hw' : v.w = s.w := by
    have h₁ : s.w ≤ v.w := by unfold key at hl; omega
    by_contra! hne
    have h₂ := (coeff_mono (s:=goW s) (v:=v) r ha.ge hb'.ge (by simp only [goW]; omega)
      (Nat.zero_le _) (Nat.zero_le _)).trans_lt hv.lim
    have h₄ : caseExp r = 4 := (cases_exp r).resolve_left (fun he => by
      have := hv.quart he
      omega)
    have h₃ := hh.trans_le (step_le_W h h₄ h₂)
    simp only [key,goW] at h₃
    omega
  have hz' : v.z = s.z := by
    have h₁ : s.z ≤ v.z := by unfold key at hl; omega
    by_contra! hne
    have h₂ := (coeff_mono (s:=goZ s) (v:=v) r ha.ge hb'.ge hw'.ge (by simp only [goZ]; omega)
      (Nat.zero_le _)).trans_lt hv.lim
    have h₃ := hh.trans_le (step_le_Z h h₂)
    simp only [key,goZ] at h₃
    omega
  have hy' : s.y ≤ v.y := by unfold key at hl; omega
  have hy'' : v.y < s.y+n := by
    by_contra! hne
    have h₂ := (coeff_mono (s:=goY s n) (v:=v) r ha.ge hb'.ge hw'.ge hz'.ge hne).trans_lt hv.lim
    rw [stepKey,ite_eq_left h₂] at hh
    simp only [key,goY] at hh
    omega
  refine ⟨v.y-s.y,by omega,?_⟩
  cases v
  simp only [goY,Coord.mk.injEq] at *
  exact ⟨ha,hb',hw',hz',by omega⟩

end OrderTriple.Witness

/-

A row of residual coefficients has a common leading monomial and
a common contribution to the cost.
-/
namespace OrderTriple.Witness
open Packed

variable {m d C k F S i y j r n a b : ℕ} {s v : Coord}

lemma no_square (h : Squarefree m) (hd : 1 < d) : m % (d*d) ≠ 0 := by
  intro he
  have hh := Nat.isUnit_iff.mp (h d (Nat.dvd_of_mod_eq_zero he))
  omega

lemma clean_of_sf (h : Squarefree m) : cleanPart m = true := by
  simp only [cleanPart,Bool.and_eq_true,bne_iff_ne]
  exact ⟨⟨no_square h (by decide : 1 < 5),no_square h (by decide : 1 < 7)⟩,
    no_square h (by decide : 1 < 11)⟩

lemma Admissible.cost_eq (h : Admissible r v) :
    cut (rowFee r v + yFee r*logAt digitLog.val v.y) = priceOf r v := by
  obtain ⟨_,hw,hz,hy⟩ := h.bounded
  simp only [rowFee,yFee,priceOf,price3,price4,logAt_eq hy,
    logAt_eq (show v.w < 32768 by omega),logAt_eq (show v.z < 32768 by omega)]
  split <;> congr 1 <;> ring

lemma Admissible.item_pos (h : Admissible r v) : item r v ≠ 0 := by
  have := coeff_pos r v
  have := h.max
  unfold item record
  omega

lemma Admissible.item_lt (h : Admissible r v) : item r v < 2^85 := by
  have := h.max
  have := price_lt r v
  unfold item record
  omega

lemma Admissible.seed_eq (h : Admissible r v) :
    seedWord (pre r v) (caseExp r+1) (prime6 v.z*prime6 v.w) (rowFee r v)
      (yFee r) v.y = item r v := by
  have hs := clean_of_sf h.sf
  unfold sqPart at hs
  rw [mul_assoc] at hs
  simp only [seedWord,hs,↓reduceIte,h.cost_eq,item,coeff]

lemma has_consBits (x y : ℕ) (h : Has 96 y a) :
    Has 96 (consBits 96 (headBits 96 x) y) a := by
  obtain ⟨i,hi⟩ := h
  have hh : headBits 96 x < 2^96 := by
    rw [headBits,two_val]
    exact Nat.mod_lt _ (by decide)
  exact ⟨i+1, by rw [field_next,← Nat.shiftRight_eq_div_pow,tail_eq hh,hi]⟩

lemma seeded (C k m F S y : ℕ) (hj : j < n) :
    Has 96 (seeds C k m F S y n) (headBits 96 (seedWord C k m F S (y+j))) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [seeds]
    obtain rfl|hl := eq_or_lt_of_le (Nat.le_of_lt_succ hj)
    · have hh (x : ℕ) : headBits 96 x < 2^96 := by
        rw [headBits,two_val]
        exact Nat.mod_lt _ (by decide)
      refine ⟨0,?_⟩
      rw [field_initial,← two_val,← headBits,head_eq (hh _)]
    exact has_consBits _ _ (ih hl)

lemma Admissible.row (h : Admissible r v) (hs : fits s n = true)
    (hl : key s ≤ key v) (hh : key v < stepKey r s n) :
    Has 96 (rowWords r s n) (item r v) := by
  obtain ⟨j,hj,rfl⟩ := h.in_row hs hl hh
  have he := seeded (pre r s) (caseExp r+1) (prime6 s.z*prime6 s.w) (rowFee r s)
    (yFee r) s.y hj
  have hp : headBits 96 (item r (goY s j)) = item r (goY s j) := by
    rw [headBits,two_val,Nat.mod_eq_of_lt (h.item_lt.trans (by decide))]
  rw [← hp,← h.seed_eq]
  exact he

end OrderTriple.Witness

/-

A ledger stores a starting coordinate and a count per row. Its final
coordinate is also the first coordinate in the following ledger.
-/
namespace OrderTriple.Witness
open Packed

def segment (r lo hi p : ℕ) : Prop :=
  ∀ v, Admissible r v → lo ≤ key v → key v < hi → Listed p (item r v)

variable {r data i k lo mi hi p q : ℕ}

lemma line_tight (r data i : ℕ) : Tight (ledgerLine r data i) := by
  simp only [ledgerLine]
  split
  · exact tight_crate _ _
  · exact fun h => (h rfl).elim

lemma ledger_tight (r data i k : ℕ) : Tight (ledger r data i k) := by
  cases k with
  | zero => exact line_tight _ _ _
  | succ k => rw [ledger]; exact tight_glue _ _

lemma line_sound (r data i : ℕ) :
    segment r (startAt data i) (startAt data (i+1)) (ledgerLine r data i) := by
  intro v hv h₁ h₂ hz
  simp only [ledgerLine] at hz ⊢
  split at hz
  · rename_i h
    rw [ite_eq_left h,(uncrate hz).2.1]
    rw [Bool.and_eq_true,decide_eq_true_eq] at h
    exact hv.row h.1 h₁ (h₂.trans_le h.2)
  exact (hz rfl).elim

lemma segment.combine (h₁ : segment r lo mi p) (h₂ : segment r mi hi q) (hp : Tight p) :
    segment r lo hi (glue p q) := by
  intro v hv hl hh
  by_cases h : key v < mi
  · exact (h₁ v hv hl h).left hp hv.item_pos _
  exact (h₂ v hv (le_of_not_gt h) hh).right hp

lemma ledger_sound (r data i k : ℕ) :
    segment r (startAt data i) (startAt data (i+2^k)) (ledger r data i k) := by
  induction k generalizing i with
  | zero => exact line_sound _ _ _
  | succ k ih =>
    rw [ledger,two_val,pow_succ,mul_two,← add_assoc]
    exact (ih i).combine (ih (i+2^k)) (ledger_tight _ _ _ _)

lemma checkLedger_tight (r lo hi data k : ℕ) :
    Tight (checkLedger r lo hi data k) := by
  unfold checkLedger
  split
  · exact ledger_tight _ _ _ _
  · exact fun h => (h rfl).elim

theorem checkLedger_sound (r lo hi data k : ℕ) :
    segment r lo hi (checkLedger r lo hi data k) := by
  intro v hv hl hh hz
  unfold checkLedger at hz ⊢
  split at hz
  · rename_i h
    rw [ite_eq_left h]
    simp only [Bool.and_eq_true,decide_eq_true_eq,two_val] at h
    exact ledger_sound r data 0 k v hv (h.1.trans hl)
      (by rw [zero_add]; exact hh.trans_le h.2) hz
  exact (hz rfl).elim

end OrderTriple.Witness

/-

Sorting the certified batches by height, cost, and finally value.
-/
namespace OrderTriple.Witness
open Packed

def stock (r lo hi x : ℕ) : Prop :=
  Canonical x ∧ ∀ v, Admissible r v → lo ≤ key v → key v < hi →
    Listed x (entry (coeff r v) (priceOf r v) (Witness.band (coeff r v)))

variable {r k n x c p e d hi lo y i : ℕ}

lemma canonical_shelve (k e d x : ℕ) : Canonical (shelve k e d x) := by
  unfold shelve
  split
  · exact ⟨fun h => (h rfl).elim,fun h => (h rfl).elim⟩
  exact canonical_arrange _ _

theorem shelve_sound (ht : Tight x) (h : Listed x (record c p))
    (hc : 0 < c) (hc' : c < 2^65) (hp : p < 8192)
    (he : e ≤ Witness.band c) (he' : Witness.band c ≤ e+d) (hE : e+d ≤ 260)
    (k : ℕ) : Listed (shelve k e d x) (entry c p (Witness.band c)) := by
  unfold shelve
  split
  · exact fun h => (h rfl).elim
  rename_i hz
  have hx : x ≠ 0 := by simpa using hz
  apply Listed.arrange
  apply listed_crate
  obtain ⟨i,hi⟩ := h hx
  have hl := index_lt (ht hx) (show field 96 i (unpack x) ≠ 0 by rw [hi,record]; omega)
  exact ⟨i,label_field hl hc hc' hp he he' hE hi⟩

theorem stock_checked (r lo hi data n k : ℕ) {x y : ℕ}
    (hx : x = checkLedger r lo hi data n)
    (hy : y = shelve k 0 (4*caseBits r) x) : stock r lo hi y := by
  subst y x
  refine ⟨canonical_shelve ..,?_⟩
  intro v hv hl hh
  have he := bounded_band hv.lim (coeff_pos r v)
  have hb := bits_bound r
  exact shelve_sound (checkLedger_tight _ _ _ _ _) (checkLedger_sound r lo hi data n v hv hl hh)
    (coeff_pos r v) hv.max (price_lt r v) (Nat.zero_le _) (by omega) (by omega) k

end OrderTriple.Witness

/-

Gather a range across a collection of sorted lists. Each supplier
provides two index hints, checked locally against its boundary entries.
-/
namespace OrderTriple.Witness
open Packed

def supplies (xs : List ℕ) (a : ℕ) : Prop := ∃ p ∈ xs, Listed p a
def catalog (xs : List ℕ) : Prop := ∀ p ∈ xs, Canonical p

def rangeStock (r lo hi : ℕ) (xs : List ℕ) : Prop :=
  catalog xs ∧ ∀ v, Admissible r v → lo ≤ key v → key v < hi →
    supplies xs (entry (coeff r v) (priceOf r v) (Witness.band (coeff r v)))

variable {r p a L H lo mi hi : ℕ} {ps xs : List ℕ}

lemma gather_tight (L H : ℕ) (xs : List ℕ) (u : ℕ) : Tight (gather L H xs u) := by
  cases xs with
  | nil =>
    intro _
    rw [gather,unpack]
    exact (show 1 >>> 24 = (0:ℕ) by decide).trans_lt (by positivity)
  | cons => rw [gather]; exact tight_glue _ _

lemma catalog.tail (h : catalog (p::ps)) : catalog ps :=
  fun q hq => h q (List.mem_cons_of_mem _ hq)

lemma gathered (hc : catalog xs) (ha : supplies xs a) (h₀ : a ≠ 0)
    (h₁ : L ≤ a) (h₂ : a < H) (u : ℕ) : Listed (gather L H xs u) a := by
  induction xs generalizing u with
  | nil => simp [supplies] at ha
  | cons p ps ih =>
    rw [gather]
    obtain ⟨q,hq,he⟩ := ha
    rcases List.mem_cons.mp hq with rfl|hh
    · exact (he.window (hc q List.mem_cons_self) h₀ h₁ h₂ _ _).left
        (tight_window _ _ _ _ _) h₀ _
    exact (ih hc.tail ⟨q,hh,he⟩ _).right (tight_window _ _ _ _ _)

lemma stock_single (h : stock r lo hi p) : rangeStock r lo hi [p] := by
  refine ⟨fun q hq => ?_,fun v hv hl hh => ⟨p,List.mem_singleton_self _,h.2 _ hv hl hh⟩⟩
  rw [List.mem_singleton.mp hq]
  exact h.1

lemma stock_cons (h : stock r lo mi p) (hs : rangeStock r mi hi ps) :
    rangeStock r lo hi (p::ps) := by
  constructor
  · intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact h.1
    exact hs.1 q hq
  intro v hv hl hh
  by_cases hm : key v < mi
  · exact ⟨p,List.mem_cons_self,h.2 v hv hl hm⟩
  obtain ⟨q,hq,hc⟩ := hs.2 v hv (le_of_not_gt hm) hh
  exact ⟨q,List.mem_cons_of_mem p hq,hc⟩

lemma entry_bounds {a b x j p : ℕ} (hx : x < 2^65) (hp : p < 8192)
    (ha : a ≤ j) (hb : j < b) : edge a ≤ entry x p j ∧ entry x p j < edge b := by
  unfold edge entry record
  omega

def sectionStock (r l h x : ℕ) : Prop := Canonical x ∧ ∀ v, Admissible r v →
  l ≤ Witness.band (coeff r v) → Witness.band (coeff r v) < h →
    Listed x (entry (coeff r v) (priceOf r v) (Witness.band (coeff r v)))

theorem stock_selected (hs : rangeStock r (firstKey r) (lastKey r) xs)
    (l h u k : ℕ) : sectionStock r l h (collectStock xs l h u k) := by
  refine ⟨canonical_arrange _ _,?_⟩
  intro v hv hl hh
  obtain ⟨h₁,h₂⟩ := entry_bounds hv.max (price_lt r v) hl hh
  have hz : entry (coeff r v) (priceOf r v) (Witness.band (coeff r v)) ≠ 0 := by
    have := coeff_pos r v
    unfold entry record
    omega
  exact (gathered hs.1 (hs.2 v hv hv.in_range.1 hv.in_range.2) hz h₁ h₂ u).arrange k

end OrderTriple.Witness

/-

Group coefficients by their binary order, and sort by cost inside
each group. This lets a whole run of perfect powers use one cutoff.
-/
namespace OrderTriple.Witness
open Packed

def hasBucket (r d p : ℕ) : Prop :=
  Canonical p ∧ ∀ v, Admissible r v → Witness.band (coeff r v) / spanQ r = d →
    Listed p (item r v)

def bank (r d : ℕ) (xs : List ℕ) : Prop :=
  ∀ j, startQ r (d+j) < 4*caseBits r → hasBucket r (d+j) (xs[j]?.getD 0)

variable {r d p a l j : ℕ} {xs : List ℕ}

lemma tileWidth_pos (r : ℕ) : 0 < tileWidth r := by unfold tileWidth; split <;> decide
lemma spanQ_pos (r : ℕ) : 0 < spanQ r := Nat.mul_pos (by decide) (tileWidth_pos r)

lemma cell_lo (h : a / spanQ r = d) : startQ r d ≤ a := by
  rw [startQ,← h,mul_comm]
  exact Nat.div_mul_le_self _ _

lemma cell_hi (h : a / spanQ r = d) : a < startQ r (d+1) := by
  rw [startQ,mul_comm]
  exact (Nat.div_lt_iff_lt_mul (spanQ_pos _)).mp (by omega)

lemma eraseBand_sound (h : Listed p a) (hp : Tight p) (ha : a ≠ 0) :
    Listed (eraseBand p) (a % 2^85) := by
  intro hz
  unfold eraseBand at hz ⊢
  split at hz
  · exact (hz rfl).elim
  rename_i he
  rw [ite_eq_right he,(uncrate hz).2.1]
  have hn : p ≠ 0 := by simpa using he
  obtain ⟨i,hi⟩ := h hn
  have hl := index_lt (hp hn) (hi ▸ ha : field 96 i (unpack p) ≠ 0)
  exact ⟨i,by rw [field_clip hl (by decide),hi]⟩

lemma entry_item {v : Coord} (hv : Admissible r v) (j : ℕ) :
    entry (coeff r v) (priceOf r v) j % 2^85 = item r v := by
  have he : entry (coeff r v) (priceOf r v) j = item r v + j*2^85 := by
    unfold entry item record
    omega
  rw [he,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hv.item_lt]

theorem bucket_sound (h : rangeStock r (firstKey r) (lastKey r) xs) (d u k : ℕ) :
    hasBucket r d (bucket xs r d u k) := by
  refine ⟨canonical_arrange _ _,?_⟩
  intro v hv hd
  have hi := h.2 v hv hv.in_range.1 hv.in_range.2
  obtain ⟨h₁,h₂⟩ := entry_bounds hv.max (price_lt r v) (cell_lo hd) (cell_hi hd)
  have hz : entry (coeff r v) (priceOf r v) (Witness.band (coeff r v)) ≠ 0 := by
    have := coeff_pos r v
    unfold entry record
    omega
  have hm := eraseBand_sound (gathered h.1 hi hz (max_le (Nat.pos_of_ne_zero hz) h₁) h₂ u) (gather_tight _ _ _ _) hz
  rw [entry_item hv] at hm
  exact hm.arrange k

lemma bank_end (h : 4*caseBits r ≤ startQ r d) : bank r d [] := by
  intro j hj
  have he : startQ r d ≤ startQ r (d+j) := Nat.mul_le_mul_left _ (by omega)
  omega

lemma bank_add (hp : hasBucket r d p) (h : bank r (d+1) xs) :
    bank r d (p::xs) := by
  intro j
  cases j with
  | zero => intro _; exact hp
  | succ j =>
    rw [show d + (j+1) = d+1+j by omega]
    exact h j

end OrderTriple.Witness

/-

The height of a product lies on one of two adjacent diagonals
in the grid of coefficients and pure powers.
-/
namespace OrderTriple.Witness

structure Possible (r : ℕ) (s : Coord) (i : ℕ) : Prop where
  adm : Admissible r s
  small : valueAt r s i < 2^caseBits r
  paid : 240216*band (valueAt r s i)+9375*priceOf r s < permit r

variable {r x y i j f d : ℕ} {s : Coord}

lemma pow_lo (hx : 0 < x) (he : 4*d ≤ band x) : 2^d ≤ x := by
  have ho : 2^band x ≤ x^4 := order_lo (pow_pos hx 4) 9
  have hh := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) he).trans ho
  rw [mul_comm,pow_mul] at hh
  exact (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp hh

lemma pow_hi (hz : x < 2^65) (h : band x < 4*d) : x < 2^d := by
  have ho : x^4 < 2^(band x+1) := order_hi (pow4_bound hz (by decide : 65*4 < 2^9))
  have he := ho.trans_le (Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt h))
  rw [mul_comm 4 d,pow_mul] at he
  exact (Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).mp he

lemma power_band (hz : x < 2^65) (h : 2^d ≤ x) : 4*d ≤ band x := by
  by_contra! he
  exact (not_lt.mpr h) (pow_hi hz he)

lemma tile_lo (r : ℕ) (hx : 0 < x) : 2^(tileWidth r*tileNo r x) ≤ x := by
  apply pow_lo hx
  rw [← mul_assoc]
  exact cell_lo (r:=r) (d:=tileNo r x) rfl

lemma tile_hi (r : ℕ) (hx : x < 2^65) :
    x < 2^(tileWidth r*(tileNo r x+1)) := by
  apply pow_hi hx
  rw [← mul_assoc]
  exact cell_hi (r:=r) (d:=tileNo r x) rfl

lemma powerAt_pos (r i : ℕ) : 0 < powerAt r i := pow_pos (prime6_pos _) _

lemma valueAt_pos (r : ℕ) (s : Coord) (i : ℕ) : 0 < valueAt r s i :=
  mul_pos (coeff_pos _ _) (powerAt_pos _ _)

lemma Possible.lt (h : Possible r s i) : valueAt r s i < 2^65 :=
  h.small.trans_le (Nat.pow_le_pow_right (by decide) (bits_bound r))

lemma Possible.power_lt (h : Possible r s i) : powerAt r i < 2^65 :=
  lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (coeff_pos r s)) h.lt

lemma Possible.lower (h : Possible r s i) :
    startQ r (diagonal r s i) ≤ band (valueAt r s i) := by
  rw [startQ,spanQ,mul_assoc]
  apply power_band h.lt
  rw [diagonal,mul_add,pow_add]
  exact Nat.mul_le_mul (tile_lo r (coeff_pos r s)) (tile_lo r (powerAt_pos r i))

lemma Possible.upper (h : Possible r s i) :
    band (valueAt r s i) < startQ r (diagonal r s i+2) := by
  rw [startQ,spanQ,mul_assoc]
  apply bounded_band _ (valueAt_pos ..)
  rw [diagonal,show ∀ x y : ℕ, x+y+2=(x+1)+(y+1) by intros; omega,mul_add,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le (tile_hi r h.adm.max) (tile_hi r h.power_lt).le
    (by positivity)

lemma Possible.limit (h : Possible r s i) : band (valueAt r s i) < 4*caseBits r :=
  bounded_band h.small (valueAt_pos ..)

lemma column_lt (r : ℕ) (s : Coord) (i : ℕ) : colNo r s i < 2*(diagonal r s i + 1) := by
  unfold colNo diagonal
  omega

lemma Possible.price_bound (h : Possible r s i) :
    priceOf r s < ceilingCost r (startQ r (diagonal r s i)) := by
  have hh := h.lower
  have hp := h.paid
  unfold ceilingCost
  omega

lemma Possible.diag_bounds (h : Possible r s i) :
    diagonal r s i ≤ tileNo r (valueAt r s i) ∧
    tileNo r (valueAt r s i) ≤ diagonal r s i + 1 := by
  unfold tileNo
  constructor
  · rw [Nat.le_div_iff_mul_le (spanQ_pos _),mul_comm]
    exact h.lower
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (spanQ_pos _),mul_comm]
    exact h.upper

end OrderTriple.Witness

/-

Each column uses one coefficient bucket and one residue class
modulo six. Endpoint tests establish the required progression length.
-/
namespace OrderTriple.Witness
open Packed

variable {r f j a b i x y d : ℕ} {v : Coord} {xs : List ℕ}

lemma progression_pos (j i : ℕ) : 0 < progression j i := by
  unfold progression
  split <;> omega

lemma progression_mono (j : ℕ) (h : a ≤ b) : progression j a ≤ progression j b := by
  unfold progression
  omega

lemma col_projection (hj : j = colNo r v i) :
    j/2 = tileNo r (coeff r v) ∧ progression j (i/2) = prime6 i := by
  unfold colNo at hj
  unfold progression prime6
  split <;> omega

lemma Possible.extent (h : Possible r v i) (hf : f = diagonal r v i)
    (hj : j = colNo r v i) (he : extentOK r f j a b = true) :
    a ≤ i/2 ∧ i/2 < b := by
  obtain ⟨hc,hp⟩ := col_projection hj
  have hd : f-j/2 = tileNo r (powerAt r i) := by rw [hf,hc,diagonal]; omega
  simp only [extentOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,hd] at he
  constructor
  · by_contra! hlt
    have hx := progression_mono j (show i/2 ≤ a-1 by omega)
    rw [hp] at hx
    have hb := (tile_lo r (powerAt_pos r i)).trans (Nat.pow_le_pow_left hx (caseExp r))
    exact (not_lt.mpr hb) (he.1.resolve_left (by omega))
  by_contra! hlt
  have hx := progression_mono j hlt
  rw [hp] at hx
  have hb := (Nat.pow_le_pow_left hx (caseExp r)).trans_lt (tile_hi r h.power_lt)
  exact not_lt.mpr he.2 hb

lemma tight_one : Tight 1 := by
  intro _
  unfold unpack
  exact (show 1 >>> 24 = (0:ℕ) by decide).trans_lt (by positivity)

lemma tight_zero : Tight 0 := fun h => (h rfl).elim

lemma tight_project (r f j a b x : ℕ) : Tight (project r f j a b x) := by
  simp only [project]
  split_ifs
  · exact tight_one
  · exact tight_crate _ _
  · exact tight_zero
  · exact tight_zero

lemma tight_panel (r f j t : ℕ) (xs : List ℕ) : Tight (panel r f j t xs) :=
  tight_project _ _ _ _ _ _

lemma Possible.projected (h : Possible r v i) (hf : f = diagonal r v i)
    (hj : j = colNo r v i) (ht : Tight x) (hx : Listed x (item r v)) (a b : ℕ) :
    Listed (project r f j a b x) (bare r v i) := by
  intro hz
  simp only [project] at hz ⊢
  split at hz
  case isFalse => exact (hz rfl).elim
  rename_i he
  rw [ite_eq_left he]
  rw [Bool.and_eq_true,bne_iff_ne] at he
  obtain ⟨ha,hb⟩ := h.extent hf hj he.2
  have hx' := hx he.1
  have hl : 0 < count96 x := by
    obtain ⟨k,hk⟩ := hx'
    exact Nat.zero_lt_of_lt (index_lt (ht he.1)
      (hk ▸ h.adm.item_pos : field 96 k (unpack x) ≠ 0))
  have hn : ¬ (count96 x == 0 || decide (b ≤ a)) = true := by
    simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
    omega
  rw [ite_eq_right hn] at hz ⊢
  split at hz
  case isFalse => exact (hz rfl).elim
  rename_i hs
  rw [ite_eq_left hs,(uncrate hz).2.1]
  have hc := h.adm.max.trans (by decide : (2:ℕ)^65 < 2^72)
  have hy := sheet_sound (cases_exp r) (progression_pos j a)
    (show i/2-a < b-a by omega) hc (coeff_pos r v).ne' hx' hs
  have heq := (col_projection hj).2
  have hm : progression j a + 6*(i/2-a) = prime6 i := by
    unfold progression at *
    omega
  rw [hm] at hy
  exact hy

lemma Possible.below (h : Possible r v i) (hf : f = diagonal r v i) :
    item r v < batchPrice r f := by
  have hp := h.price_bound
  have hc := h.adm.max
  rw [batchPrice,hf,item,record]
  omega

theorem panel_sound (hc : bank r 0 xs) (h : Possible r v i)
    (hf : f = diagonal r v i) (hj : j = colNo r v i) (t : ℕ) :
    Listed (panel r f j t xs) (bare r v i) := by
  have he := (col_projection hj).1
  have hq : startQ r (0+j/2) < 4*caseBits r := by
    rw [zero_add,he]
    exact (cell_lo (d:=tileNo r (coeff r v)) (r:=r) rfl).trans_lt
      (bounded_band h.adm.lim (coeff_pos ..))
  have ha := hc _ hq
  rw [zero_add] at ha
  have hx := ha.2 v h.adm he.symm
  have hz := h.adm.item_pos
  exact h.projected hf hj (tight_window _ _ _ _ _)
    (hx.window ha.1 hz (Nat.pos_of_ne_zero hz) (h.below hf) _ _) _ _

end OrderTriple.Witness

/-

Assembly of complete diagonals from consecutive columns.
-/
namespace OrderTriple.Witness
open Packed

def panels (r f j h y : ℕ) : Prop := Canonical y ∧ ∀ v i, Possible r v i →
  f = diagonal r v i → j ≤ colNo r v i → colNo r v i < h → Listed y (covered r v i)

def rowGroup (r f j : ℕ) (ys : List ℕ) : Prop :=
  catalog ys ∧ ∀ v i, Possible r v i → f = diagonal r v i → j ≤ colNo r v i →
    supplies ys (covered r v i)

def sweepBank (r f : ℕ) (ys : List (List ℕ)) : Prop :=
  ∀ d, startQ r (f+d) < 4*caseBits r → rowGroup r (f+d) 0 (ys[d]?.getD [])

variable {r f j h k d x y i n data : ℕ} {v : Coord}
  {xs ys : List ℕ} {bs : List (List ℕ)}

lemma tight_span (r f j data : ℕ) (xs : List ℕ) (n : ℕ) :
    Tight (columnSpan r f j data xs n) := by
  cases n with
  | zero => exact tight_one
  | succ n => rw [columnSpan]; exact tight_glue _ _

lemma Possible.bare_ne (hp : Possible r v i) : bare r v i ≠ 0 := by
  have := valueAt_pos r v i
  have := hp.lt
  unfold bare record
  omega

lemma span_contains (hc : bank r 0 xs) (hp : Possible r v i) (hf : f = diagonal r v i)
    (hl : j ≤ colNo r v i) (hh : colNo r v i < j+n) (data : ℕ) :
    Listed (columnSpan r f j data xs n) (bare r v i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [columnSpan]
    rcases eq_or_lt_of_le (show colNo r v i ≤ j+n by omega) with he|he
    · exact (panel_sound hc hp hf he.symm _).left (tight_panel _ _ _ _ _) hp.bare_ne _
    exact (ih he).right (tight_panel _ _ _ _ _)

lemma canonical_validate (n x : ℕ) : Canonical (validate n x) := by
  refine ⟨?_,validate_sorted _ _⟩
  unfold validate
  split
  · exact tight_crate _ _
  · exact tight_zero

lemma canonical_polish (r f k x : ℕ) : Canonical (polish r f k x) := by
  simp only [polish]
  split
  · split
    · exact ⟨tight_zero,fun h => (h rfl).elim⟩
    exact canonical_validate _ _
  exact canonical_shelve _ _ _ _

lemma raw_polish (hc : Tight x) (hp : Possible r v i)
    (hx : Listed x (bare r v i)) (he : j ≤ Witness.band (valueAt r v i))
    (hh : Witness.band (valueAt r v i) ≤ j+d) (hb : j+d ≤ 260) :
    Listed (if x == 0 then 0 else validate (count96 x) (labelBands (count96 x) j d (unpack x)))
      (covered r v i) := by
  split
  · exact fun h => (h rfl).elim
  rename_i hz
  have hn : x ≠ 0 := by simpa using hz
  obtain ⟨a,ha⟩ := hx hn
  have hl := index_lt (hc hn) (ha ▸ hp.bare_ne : field 96 a (unpack x) ≠ 0)
  unfold validate
  split
  · exact listed_crate _ ⟨a,label_field hl (valueAt_pos ..) hp.lt (price_lt ..) he hh hb ha⟩
  exact fun h => (h rfl).elim

lemma polished (hc : Tight x) (hp : Possible r v i) (hf : f = diagonal r v i)
    (hx : Listed x (bare r v i)) (k : ℕ) :
    Listed (polish r f k x) (covered r v i) := by
  subst f
  let s := diagonal r v i
  let e := startQ r s
  let d := min (4*caseBits r) (startQ r (s+2)) - e
  have hh : Witness.band (valueAt r v i) ≤ e+d ∧ e+d ≤ 260 := by
    have := hp.lower
    have := hp.upper
    have := hp.limit
    have := bits_bound r
    unfold d e s
    omega
  simp only [polish]
  split
  · exact raw_polish hc hp hx hp.lower hh.1 hh.2
  exact shelve_sound hc hx (valueAt_pos ..) hp.lt (price_lt ..) hp.lower hh.1 hh.2 _

theorem panels_sound (hc : bank r 0 xs) (j n data k : ℕ)
    (hx : x = columnSpan r f j data xs n) (hy : y = polish r f k x) :
    panels r f j (j+n) y := by
  subst y x
  refine ⟨canonical_polish ..,?_⟩
  intro v i hp hf hl hh
  exact polished (tight_span _ _ _ _ _ _) hp hf (span_contains hc hp hf hl hh _) k

lemma group_end (he : 2*(f+1) ≤ j) (r : ℕ) : rowGroup r f j [] := by
  refine ⟨by simp [catalog],?_⟩
  intro v i hp hf hl
  have := column_lt r v i
  omega

lemma group_add (hp : panels r f j h y) (hb : rowGroup r f h ys) :
    rowGroup r f j (y::ys) := by
  constructor
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact hp.1
    · exact hb.1 x hx
  intro v i hposs hf hl
  by_cases hh : colNo r v i < h
  · exact ⟨y,List.mem_cons_self,hp.2 _ _ hposs hf hl hh⟩
  obtain ⟨p,hp,hx⟩ := hb.2 v i hposs hf (le_of_not_gt hh)
  exact ⟨p,List.mem_cons_of_mem y hp,hx⟩

lemma sweep_end (h : 4*caseBits r ≤ startQ r f) : sweepBank r f [] := by
  intro j hj
  have he : startQ r f ≤ startQ r (f+j) := Nat.mul_le_mul_left _ (by omega)
  omega

lemma sweep_add (hp : rowGroup r f 0 ys) (h : sweepBank r (f+1) bs) :
    sweepBank r f (ys::bs) := by
  intro j
  cases j with
  | zero => intro _; exact hp
  | succ j =>
    rw [show f + (j+1) = f+1+j by omega]
    exact h j

end OrderTriple.Witness

/-

Relating the canonical valuation decompositions to the five
enumerations. The leading perfect power is indexed independently.
-/
namespace OrderTriple.Witness

def Candidate (r t p : ℕ) : Prop :=
  ∃ s i, Possible r s i ∧ valueAt r s i = t ∧ priceOf r s = p

variable {t u v a b x y z w r i p g : ℕ}

theorem Candidate.pos (h : Candidate r t p) : 0 < t := by
  obtain ⟨s,i,_,rfl,_⟩ := h
  exact valueAt_pos ..

theorem Candidate.low (h : Candidate r t p) : t < 2^65 ∧ p < 8192 := by
  obtain ⟨s,i,hp,rfl,rfl⟩ := h
  exact ⟨hp.lt,price_lt ..⟩

lemma two_ceiling (ht : 0 < t) (ha : t.factorization 2 = a) (h : t < 2^r) : a < r := by
  have hd := (Nat.prime_two.pow_dvd_iff_le_factorization ht.ne').mpr ha.ge
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    ((Nat.le_of_dvd ht hd).trans_lt h)

lemma coeff_lim {s : Coord} (h : valueAt r s i < 2^caseBits r) : coeff r s < 2^caseBits r :=
  lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (powerAt_pos r i)) h

lemma Form3.candidate (f : Form3 t a b x y z) (ht : 0 < t)
    (hr : r = if a = 0 then 1 else 2) (hl : t < 2^caseBits r)
    (hp : 240216*band t + 9375*price3 a b y z < permit r) :
    Candidate r t (price3 a b y z) := by
  have ha := two_ceiling ht f.va hl
  have hx := f.ca
  have hw : caseExp r = 3 ∧ aMin r ≤ a ∧ a < aEnd r := by
    unfold caseBits at ha
    unfold caseExp aMin aEnd
    split_ifs at hr ha ⊢ <;> omega
  obtain ⟨i,rfl⟩ := six_index f.xcop
  obtain ⟨j,rfl⟩ := six_index f.ycop
  obtain ⟨k,rfl⟩ := six_index f.zcop
  obtain ⟨m,rfl⟩ := bVal_surj f.cb
  let s : Coord := ⟨a,m,0,k,j⟩
  have he : valueAt r s i = t := by
    rw [f.prod]
    simp only [valueAt,coeff,pre,powerAt,hw.1,s,small,show prime6 0 = 1 from rfl]
    ring
  have hs : Squarefree (sqPart s) := by
    simpa only [sqPart,s,show prime6 0 = 1 from rfl,mul_one] using f.sq
  have hc : priceOf r s = price3 a (bVal m) (prime6 j) (prime6 k) := by
    rw [priceOf,ite_eq_left hw.1]
  have hb : valueAt r s i < 2^caseBits r := he ▸ hl
  refine ⟨s,i,⟨⟨hw.2.1,hw.2.2,fun _ => rfl,hs,coeff_lim hb⟩,hb,?_⟩,he,hc⟩
  rwa [he,hc]

lemma Form4.candidate (f : Form4 u a b x y z w) (hu : 0 < u)
    (hl : u < 2^caseBits (tag u)) :
    Candidate (tag u) u (price4 a b y z w) := by
  have ha := two_ceiling hu f.va hl
  have hx := f.ca
  have hr : tag u = min 4 a := by rw [tag,twoKind,f.va]
  have hq : tag u = 0 ∨ tag u = 3 ∨ tag u = 4 := by omega
  have hw : caseExp (tag u) = 4 ∧ aMin (tag u) ≤ a ∧ a < aEnd (tag u) := by
    rcases hq with g|g|g <;> simp only [g] at ha ⊢ <;>
      norm_num [caseBits,caseExp,aMin,aEnd] at ha ⊢ <;> omega
  obtain ⟨i,rfl⟩ := six_index f.xcop
  obtain ⟨j,rfl⟩ := six_index f.ycop
  obtain ⟨k,rfl⟩ := six_index f.zcop
  obtain ⟨l,rfl⟩ := six_index f.wcop
  obtain ⟨m,rfl⟩ := bVal_surj f.cb
  let s : Coord := ⟨a,m,l,k,j⟩
  have he : valueAt (tag u) s i = u := by
    calc
      _ = small a (bVal m)*(prime6 i)^4*(prime6 j)^5*(prime6 k)^6*(prime6 l)^7 := by
        simp only [valueAt,coeff,pre,powerAt,hw.1,s,small]
        ring
      _ = u := f.prod.symm
  have hc : priceOf (tag u) s = price4 a (bVal m) (prime6 j) (prime6 k) (prime6 l) := by
    rw [priceOf,ite_eq_right (by omega : caseExp (tag u) ≠ 3)]
  have hb : valueAt (tag u) s i < 2^caseBits (tag u) := by rwa [he]
  refine ⟨s,i,⟨⟨hw.2.1,hw.2.2,by omega,f.sq,coeff_lim hb⟩,hb,?_⟩,he,hc⟩
  have ht := bounded_band hb (valueAt_pos ..)
  have hu' := bits_bound (tag u)
  have hp := price_lt (tag u) s
  have : permit (tag u) = 200000000 := by unfold permit; split_ifs <;> omega
  omega

end OrderTriple.Witness

/-

Only a diagonal and its immediate predecessor can contain a given
height. Collect such entries and sort one list per individual band.
-/
namespace OrderTriple.Witness
open Packed

def shelfOK (r i p : ℕ) : Prop :=
  Canonical p ∧ ∀ t a, Candidate r t a → band t = i → Listed p (record t a)

def shelves (r j : ℕ) (xs : List ℕ) : Prop :=
  ∀ i, j+i < 4*caseBits r → i < xs.length ∧ shelfOK r (j+i) (xs[i]?.getD 0)

variable {r j d x i p t s u k a b L H l h : ℕ}
  {bs : List (List ℕ)} {xs : List ℕ}

lemma sweepBank.get (hb : sweepBank r 0 bs) (hh : startQ r j < 4*caseBits r) :
    rowGroup r j 0 (bs[j]?.getD []) := by
  simpa only [zero_add] using hb j (by rwa [zero_add])

lemma adjacent_catalog (hb : sweepBank r 0 bs) (hi : i < 4*caseBits r) :
    catalog (adjacent r i bs) := by
  let j := i / spanQ r
  have hj : startQ r j < 4*caseBits r := lt_of_le_of_lt (cell_lo rfl) hi
  have hk : startQ r (j-1) < 4*caseBits r :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le j 1)) hj
  intro p hp
  simp only [adjacent,List.mem_append] at hp
  rcases hp with hp|hp
  · exact (hb.get hj).1 p hp
  split at hp
  · contradiction
  exact (hb.get hk).1 p hp

theorem Candidate.available (hb : sweepBank r 0 bs) (ht : Candidate r t a) :
    supplies (adjacent r (band t) bs) (entry t a (band t)) := by
  obtain ⟨v,i,hp,rfl,rfl⟩ := ht
  have hj := hp.lower.trans_lt hp.limit
  obtain ⟨p,he,ha⟩ := (hb.get hj).2 v i hp rfl (Nat.zero_le _)
  refine ⟨p,?_,ha⟩
  have hh := hp.diag_bounds
  unfold tileNo at hh
  rw [adjacent,List.mem_append]
  by_cases hd : band (valueAt r v i) / spanQ r = diagonal r v i
  · left; rwa [hd]
  right
  rw [ite_eq_right (show band (valueAt r v i) / spanQ r ≠ 0 by omega),
    show band (valueAt r v i) / spanQ r - 1 = diagonal r v i by omega]
  exact he

lemma canonical_window (hp : Canonical p) (L H l h : ℕ) :
    Canonical (window p L H l h) := by
  refine ⟨tight_window _ _ _ _ _,?_⟩
  intro hz
  unfold window at hz ⊢
  split at hz
  case isFalse => exact (hz rfl).elim
  rename_i ht
  rw [ite_eq_left ht]
  simp only [Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at ht
  intro i j hij hj
  rw [(uncrate hz).1] at hj
  have h₁ := sublist_field (show l ≤ i+l by omega) (show i+l < h by omega) (unpack p)
  have h₂ := sublist_field (show l ≤ j+l by omega) (show j+l < h by omega) (unpack p)
  rw [Nat.add_sub_cancel] at h₁ h₂
  rw [(uncrate hz).2.1,h₁,h₂]
  exact hp.2 ht.1.1.1.1 _ _ (by omega) (by omega)

lemma Candidate.valid_record (ht : Candidate r t a) : 0 < record t a ∧ record t a < 2^85 := by
  have := ht.pos
  have := ht.low
  unfold record
  omega

lemma Candidate.level (ht : Candidate r t a) : band t < 4*caseBits r := by
  obtain ⟨v,i,h,rfl,_⟩ := ht
  exact h.limit

theorem flattenBand_sound (hb : sweepBank r 0 bs) (hi : i < 4*caseBits r) (u k : ℕ) :
    shelfOK r i (flattenBand r i u k bs) := by
  refine ⟨canonical_window (canonical_arrange _ _) _ _ _ _,?_⟩
  intro t a ht he
  subst i
  have hr := ht.valid_record
  obtain ⟨h₁,h₂⟩ := entry_bounds ht.low.1 ht.low.2
    (le_refl (band t)) (show band t < band t+1 by omega)
  have hz : entry t a (band t) ≠ 0 := by
    have := ht.pos
    unfold entry record
    omega
  have hx := gathered (adjacent_catalog hb hi) (ht.available hb) hz h₁ h₂ u
  have hy := eraseBand_sound hx (gather_tight _ _ _ _) hz
  have hmod : entry t a (band t) % 2^85 = record t a := by
    rw [show entry t a (band t) = record t a + band t*2^85 by unfold entry record; omega,
      Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hr.2]
  rw [hmod] at hy
  exact (hy.arrange k).window (canonical_arrange _ _) hr.1.ne' hr.1 hr.2 _ _

lemma shelves_end (h : 4*caseBits r ≤ j) : shelves r j [] := by
  intro i hi
  omega

lemma shelves_add (hp : shelfOK r j p) (hs : shelves r (j+1) xs) :
    shelves r j (p::xs) := by
  intro i
  cases i with
  | zero => intro _; exact ⟨Nat.succ_pos _,hp⟩
  | succ i =>
    rw [show j + (i+1) = j+1+i by omega]
    intro he
    exact ⟨Nat.succ_lt_succ (hs i he).1,(hs i he).2⟩

end OrderTriple.Witness

/-

Necessary conditions for a failure, expressed entirely in the
enumerated candidate lists and integer price inequalities.
-/
namespace OrderTriple.Witness

def sumRule (e E i j : ℕ) : Prop :=
  e ≤ i+4 ∧ i < E ∧ endpoint j+endpoint i < endpoint E ∧
    endpoint e+2 ≤ endpoint j.succ + endpoint i.succ

def diffRule (k : Pattern) (e E h i j a b : ℕ) : Prop :=
  e+h ≤ i ∧ endpoint e+endpoint j < endpoint i.succ ∧
    endpoint i+2 ≤ endpoint E+endpoint j.succ ∧
    1000*i < 1000*(j+1)+maxArch (sector E h i) ∧
    owed k.g k.q i a < offerD (costArch (sector E h i)) (delta (sector E h i) i j) 12199 ∧
    owed k.g k.r i b < offerD (costArch (sector E h i)) (delta (sector E h i) i j) 5112

def inOrder (k : Pattern) (t u v : ℕ) : Prop :=
  if k.sum then Packed.primitive u v t else Packed.primitive t u v

structure Scene (k : Pattern) (t u v p a b : ℕ) : Prop where
  marker : Candidate k.first t p
  left : Candidate k.q u a
  right : Candidate k.r v b
  capT : band t < k.size
  capV : band v < k.size
  le : band u ≤ band v
  equation : inOrder k t u v
  sum : k.sum = true → ∀ e E, e ≤ band t → band t < E → E ≤ 260 →
    loadX e p < grace k.g true ∧ sumRule e E (band v) (band u)
  diff : k.sum = false → ∀ e E h, e ≤ band t → band t < E → E ≤ 260 →
    h ≤ shiftX k.g e p → diffRule k e E h (band v) (band u) a b

variable {g t u v p a b x y z w e E i j h : ℕ}

lemma cap_le (g : ℕ) : cap g ≤ 260 := by
  unfold cap bits
  split <;> decide

lemma Pair.case_sizes (P : Pair t u v) :
    bits (regime (tag u) (tag v)) ≤ caseBits (tag u) ∧
    bits (regime (tag u) (tag v)) ≤ caseBits (markedCase (regime (tag u) (tag v))) := by
  have := P.kind.1
  unfold bits regime caseBits markedCase
  split_ifs <;> omega

lemma Pair.to_left (P : Pair t u v) (f : Form4 u a b x y z w) :
    Candidate (tag u) u (price4 a b y z w) := by
  have hb := P.bound_bits
  exact f.candidate P.b_pos ((show u < 2^bits (regime (tag u) (tag v)) by omega).trans_le
    (Nat.pow_le_pow_right (by decide) P.case_sizes.1))

lemma grace_le (g : ℕ) : grace g false ≤ grace g true := by
  unfold grace allowance
  split <;> decide

lemma mark_permit (g : ℕ) :
    grace g true + 200000*cap g ≤ permit (markedCase g) := by
  unfold grace allowance cap bits permit markedCase
  by_cases hg : g = 3
  · subst g; decide
  by_cases hh : g = 0
  · subst g; decide
  simp only [ite_eq_right hg,ite_eq_right hh]
  decide

lemma Pair.to_marker (P : Pair t u v) (f : Form3 t a b x y z)
    (hg : g = regime (tag u) (tag v)) (huv : u ≤ v) :
    Candidate (markedCase g) t (price3 a b y z) := by
  have h := P.bound_bits
  rw [← hg] at h
  have ht : t < 2^bits g := by omega
  have hv : v < 2^bits g := by omega
  have ht' : band t < cap g := bounded_band ht P.a_pos
  have hv' : band v < cap g := bounded_band hv P.c_pos
  have hm := P.marked_kind f
  rw [← hg,markKind,needKind] at hm
  apply f.candidate P.a_pos
  · unfold markedCase
    split_ifs at hm ⊢ <;> omega
  · exact ht.trans_le (Nat.pow_le_pow_right (by decide) (hg.symm ▸ P.case_sizes.2))
  have hc := mark_permit g
  by_cases he : u+v=t
  · have hx := P.sum_X f hg he le_rfl huv
    unfold loadX at hx
    omega
  have hd : t+u=v := by
    have := P.eqn
    have := P.a_pos
    omega
  have hi := gap_index P.a_pos P.c_pos (P.diff_bound hd) le_rfl (P.diff_X f hg hd le_rfl)
  have ha := grace_le g
  unfold shiftX loadX at hi
  omega

lemma sum_reach {x y : ℕ} (hx : 0 < x) (hy : y < 2^65) (h : x ≤ 2*y) :
    band x ≤ band y + 4 := by
  have hh := Nat.pow_le_pow_left h 4
  rw [mul_pow] at hh
  have hi : y^4 < 2^(band y + 1) := order_hi (pow4_bound hy (by decide : 65*4 < 2^9))
  have he : 2^band x < 2^(4+(band y+1)) := by
    rw [pow_add]
    exact (order_lo (pow_pos hx 4) 9).trans_lt
      (hh.trans_lt (Nat.mul_lt_mul_of_pos_left hi (by decide)))
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp he
  omega

end OrderTriple.Witness

/-

Reduction of the Diophantine problem to ordered scenes.
-/
namespace OrderTriple.Witness
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

variable {t u v p a b e E h : ℕ} {s : Bool}

lemma Pair.role (P : Pair t u v) (huv : u ≤ v) (he : u+v ≠ t) : t+u=v := by
  have := P.eqn
  have := P.a_pos
  omega

lemma Pair.prim (P : Pair t u v) (huv : u ≤ v) (he : u+v=t ↔ s = true) :
    inOrder ⟨tag u,tag v,s⟩ t u v := by
  have hb := P.bound
  cases s
  · exact ⟨by omega,by omega,by omega,P.role huv (by simp [he]),P.ab,P.ac.symm,P.bc.symm⟩
  · exact ⟨by omega,by omega,by omega,he.mpr rfl,P.bc,P.ab,P.ac⟩

lemma Pair.sum_rule (P : Pair t u v) (huv : u ≤ v) (hs : u+v=t)
    (he : e ≤ band t) (he' : band t < E) (hE : E ≤ 260) :
    sumRule e E (band v) (band u) := by
  have hb := P.bound
  have hm := band_mono P.c_pos (show v ≤ t by omega) (show t < 2^65 by omega)
  have hr := sum_reach P.a_pos (show v < 2^65 by omega) (by omega)
  exact ⟨by omega,hm.trans_lt he',P.ep_sum hs he he' hE⟩

lemma Pair.diff_rule {x y z w a' b' x' y' z' w' c d i j l : ℕ} (P : Pair t u v)
    (f : Form3 t c d i j l) (fu : Form4 u a b x y z w) (fv : Form4 v a' b' x' y' z' w')
    (hs : t+u=v) (he : e ≤ band t) (he' : band t < E) (hE : E ≤ 260)
    (hh : h ≤ shiftX (regime (tag u) (tag v)) e (price3 c d j l)) :
    diffRule ⟨tag u,tag v,s⟩ e E h (band v) (band u) (price4 a b y z w)
      (price4 a' b' y' z' w') := by
  have hx := (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hh) log2_pos.le).trans
    (P.diff_X f rfl hs he)
  have hv := P.diff_bound hs
  have hg := gap_sector P.a_pos P.c_pos (show t < 2^65 by omega) he' hx
  have hi := P.ep_diff hs he he' hE
  have hspan := (tab_correct (s:=sector E h (band v)) (min_le_left _ _) hs P.a_pos P.b_pos hv hg).2
  have hd : 1000*band v < 1000*(band u+1) + maxArch (sector E h (band v)) := by
    apply (Nat.cast_lt (α:=ℝ)).mp
    apply (mul_lt_mul_iff_left₀ log2_pos).mp
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
    linarith only [band_lo P.c_pos,band_hi P.b_pos (show u < 2^65 by omega),hspan]
  exact ⟨gap_index P.a_pos P.c_pos hv he hx,hi.1,hi.2,hd,
    P.grid_D hs fu fv rfl (min_le_left _ _) hg⟩

theorem Pair.scene (P : Pair t u v) (huv : u ≤ v) (he : u+v=t ↔ s = true) :
    ∃ p a b, Scene ⟨tag u,tag v,s⟩ t u v p a b := by
  obtain ⟨_,_,_,ft⟩ := form3 P.a_pos P.ft
  obtain ⟨_,_,_,_,fu⟩ := form4 P.b_pos P.fu P.mu
  obtain ⟨_,_,_,_,fv⟩ := form4 P.c_pos P.fv P.mv
  have hc := P.bound_bits
  have hb := P.bound
  have ht : t < 2^bits (regime (tag u) (tag v)) := by omega
  have hv : v < 2^bits (regime (tag u) (tag v)) := by omega
  refine ⟨_,_,_,P.to_marker ft rfl huv,P.to_left fu,P.swap.to_left fv,
    bounded_band ht P.a_pos,bounded_band hv P.c_pos,
    band_mono P.b_pos huv (by omega),P.prim huv he,?_,?_⟩
  · intro hs e E h₁ h₂ h₃
    exact ⟨P.sum_X ft rfl (he.mpr hs) h₁ huv,P.sum_rule huv (he.mpr hs) h₁ h₂ h₃⟩
  intro hs e E h h₁ h₂ h₃ h₄
  have hn : u+v≠t := fun h => Bool.false_ne_true (hs.symm.trans (he.mp h))
  exact P.diff_rule ft fu fv (P.role huv hn) h₁ h₂ h₃ h₄

def Safe (k : Pattern) : Prop := ∀ t u v p a b, Scene k t u v p a b → False

def Both (q r : ℕ) : Prop := Safe ⟨q,r,false⟩ ∧ Safe ⟨q,r,true⟩

def Cleared : Prop :=
  Both 0 0 ∧ Both 3 0 ∧ Both 0 3 ∧ Both 4 0 ∧ Both 0 4

theorem Pair.blocked (hc : Cleared) (P : Pair t u v) (huv : u ≤ v) : False := by
  have hb : Both (tag u) (tag v) := by
    obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := hc
    rcases P.kind.1 with ⟨hu,hv|hv|hv⟩|⟨hu|hu,hv⟩ <;> rw [hu,hv] <;> assumption
  by_cases he : u+v=t
  · obtain ⟨p,a,b,h⟩ := P.scene (s:=true) huv (by simp [he])
    exact hb.2 _ _ _ _ _ _ h
  obtain ⟨p,a,b,h⟩ := P.scene (s:=false) huv (by simp [he])
  exact hb.1 _ _ _ _ _ _ h

theorem Pair.impossible (hc : Cleared) (P : Pair t u v) : False := by
  rcases le_total u v with h|h
  · exact P.blocked hc h
  · exact P.swap.blocked hc h

end OrderTriple.Witness

/-

A column has one 64-bit field for each quarter-bit height.
Only the low sixteen bits are used in the parallel price comparison.
-/
namespace OrderTriple.Witness
open Packed

variable {M x y s g q i j l h b : ℕ}

lemma covered_field (hb : b < 2^64) (h₁ : l ≤ j) (h₂ : j < h)
    (hz : covers l h b x = true) : b ≤ field 64 j x := by
  have he := congrArg (field 64 j) (beq_iff_eq.mp hz)
  have hg : field 64 j (blanket l h b) = b := by
    rw [blanket,left_at,ite_eq_right (by omega)]
    exact field_rep (by decide) (by omega) hb
  rw [field_and,hg] at he
  exact he.ge.trans Nat.and_le_left

lemma wide_rep (j a : ℕ) (ha : a < 2^64) :
    field 64 j (rep 64 260*a) = if j < 260 then a else 0 := by
  rw [scale _ _,field_rep_one (by decide)]
  · split <;> simp
  intro k
  rw [field_rep_one (by decide)]
  split <;> omega

lemma column_field (M j : ℕ) : field 64 j (columnU M) = if j < 260 then cutU M j else 0 := by
  rw [columnU,field_and,wide_rep _ _ (by decide)]
  split
  · rw [show (65535:ℕ)=2^16-1 from rfl,Nat.and_two_pow_sub_one_eq_mod,field,cutU,
      Nat.shiftRight_eq_div_pow,Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by decide : 16 ≤ 64))]
    rfl
  simp

lemma column_bound (M j : ℕ) : field 64 j (columnU M) < 65536 := by
  rw [column_field]
  split
  · exact Nat.mod_lt _ (by decide)
  decide

lemma slopeIdx_spec : allN (fun j => cutU slopeIdx j == j) 260 = true := by decide +kernel

lemma cash_base (g q : ℕ) (hi : i < 260) :
    2^63 + 4096000*(charge g q+161*i) < 2^64 := by
  unfold charge
  split_ifs <;> omega

lemma cash_field (M g q j : ℕ) (hi : i < 260) :
    field 64 j (cash M g q i) =
      if j < 260 then 2^63 + owed g q i (cutU M j) else 0 := by
  have h₁ : ∀ k, field 64 k (columnU M)*400000000 < 2^64 := fun k => by
    have := column_bound M k
    omega
  have hb := cash_base g q hi
  rw [cash,uncarry _ _,wide_rep _ _ hb,scale h₁,column_field,owed]
  · split <;> omega
  intro k
  rw [wide_rep _ _ hb,scale h₁]
  have := column_bound M k
  unfold charge
  split_ifs <;> omega

lemma linear_aux (M g q z : ℕ) (hi : i < 260) (hj : j < 260) (h₂ : cutU z j = j) :
    field 64 j (cash M g q i + columnU z * 12491776000) =
      2^63 + owed g q i (cutU M j) + 12491776000*j := by
  have h₁ : ∀ k, field 64 k (columnU z)*12491776000 < 2^64 := fun k => by
    have := column_bound z k
    omega
  rw [uncarry _ _,cash_field _ _ _ _ hi,scale h₁,column_field,
    ite_eq_left hj,ite_eq_left hj,h₂,mul_comm j]
  intro k
  rw [cash_field _ _ _ _ hi,scale h₁]
  have := column_bound z k
  have hm : cutU M k < 65536 := Nat.mod_lt _ (by decide)
  unfold owed charge
  split_ifs <;> omega

lemma cash_linear_field (M g q : ℕ) (hi : i < 260) (hj : j < 260) :
    field 64 j (cashLinear M g q i) = 2^63 + owed g q i (cutU M j) + 12491776000*j := by
  apply linear_aux M g q slopeIdx hi hj
  have h₂ := allN_valid (test:=fun j => cutU slopeIdx j == j) (n:=260) (i:=j) slopeIdx_spec hj
  exact beq_iff_eq.mp h₂

lemma high_sub (hj : j < 260) (hx : 2^63 ≤ field 64 j x) (hy : y < 2^63)
    (hz : 2^63 ≤ field 64 j (x - rep 64 260*y)) :
    2^63 + y ≤ field 64 j x := by
  let a := rep 64 260*y
  have ha : a ≤ x := by
    by_contra! h
    rw [show x - rep 64 260*y = 0 from Nat.sub_eq_zero_of_le h.le,field_zero] at hz
    omega
  obtain ⟨c,hc,he⟩ := field_add 64 j (x-a) a
  rw [Nat.sub_add_cancel ha,show field 64 j a = y from field_rep (by decide) hj (by omega)] at he
  have := field_below 64 j (x-a)
  change 2^63 ≤ field 64 j (x-a) at hz
  omega

theorem canPay_sound (hi : i < 260) (hj : j ≤ i) (hl : l ≤ j) (hh : j < h)
    (hp : canPay M g q s i l h = true) :
    offerD (costArch s) (delta s i j) 12199 ≤ owed g q i (cutU M j) := by
  have hc : costArch s < 65536 := Nat.mod_lt _ (by decide)
  have hm : maxArch s < 262144 := Nat.mod_lt _ (by decide)
  have hj' := hj.trans_lt hi
  have hp' := covered_field (b:=2^63) (by decide) hl hh hp
  rw [field_or] at hp'
  have hx := cash_field M g q j hi
  rw [ite_eq_left hj'] at hx
  have hy := cash_linear_field M g q hi hj'
  have hs : ∀ a b : ℕ, 2^63 ≤ a ||| b → 2^63 ≤ a ∨ 2^63 ≤ b := by
    intro a b h
    by_contra! h'
    exact (Nat.or_lt_two_pow h'.1 h'.2).not_ge h
  rcases hs _ _ hp' with h'|h'
  · have ha := high_sub hj' (show 2^63 ≤ field 64 j (cash M g q i) by omega)
      (by unfold offerD; omega) h'
    unfold offerD delta at *
    omega
  · have ha := high_sub hj' (show 2^63 ≤ field 64 j (cashLinear M g q i) by omega)
      (by unfold offerD; omega) h'
    unfold offerD delta at *
    omega

end OrderTriple.Witness

/-

Subdivide by marked height, then marked price and the height
of the smaller unmarked term. These are half-open intervals.
-/
namespace OrderTriple.Witness

def Inside (z : Zone) (t u p : ℕ) : Prop :=
  z.e ≤ band t ∧ band t < z.E ∧ z.L ≤ p ∧ p < z.H ∧ z.jl ≤ band u ∧ band u < z.jh

def Excluded (k : Pattern) (z : Zone) : Prop :=
  ∀ t u v p a b, Scene k t u v p a b → Inside z t u p → False

variable {k : Pattern} {z : Zone} {t u v p a b e E L H jl jh x : ℕ}

lemma zone_hurdle (k : Pattern) (hp : z.L ≤ p) :
    hurdle k z ≤ shiftX k.g z.e p := by
  unfold hurdle shiftX loadX
  omega

lemma excluded_tail (hc : beyond k z = true) : Excluded k z := by
  intro t u v p a b s h
  have he := cap_le k.g
  have ht : band t < cap k.g := s.capT
  have hv := s.capV
  unfold beyond at hc
  split at hc
  · rename_i hs
    have ha := (s.sum hs z.e _ h.1 ht he).1
    rw [decide_eq_true_eq] at hc
    have hp := h.2.2.1
    unfold loadX at *
    omega
  rename_i hs
  rw [decide_eq_true_eq] at hc
  have ha := (s.diff (by simpa using hs) z.e _ _ h.1 ht he (zone_hurdle k h.2.2.1)).1
  omega

lemma marked_range (s : Scene k t u v p a b) (hz : Inside z t u p) (hE : z.E ≤ 260) :
    vStart k z ≤ band v ∧ band v < vEnd k z := by
  unfold vStart vEnd
  split
  · rename_i hs
    have hh := (s.sum hs _ _ hz.1 hz.2.1 hE).2
    exact ⟨Nat.sub_le_iff_le_add.mpr hh.1,hh.2.1⟩
  rename_i hs
  exact ⟨(s.diff (by simpa using hs) _ _ _ hz.1 hz.2.1 hE (zone_hurdle k hz.2.2.1)).1,s.capV⟩

lemma joinJ (h₁ : Excluded k ⟨e,E,L,H,jl,x⟩) (h₂ : Excluded k ⟨e,E,L,H,x,jh⟩) :
    Excluded k ⟨e,E,L,H,jl,jh⟩ := by
  intro t u v p a b s h
  obtain ⟨h₃,h₄,h₅,h₆,h₇,h₈⟩ := h
  rcases lt_or_ge (band u) x with h|h
  · exact h₁ _ _ _ _ _ _ s ⟨h₃,h₄,h₅,h₆,h₇,h⟩
  exact h₂ _ _ _ _ _ _ s ⟨h₃,h₄,h₅,h₆,h,h₈⟩

lemma joinP (h₁ : Excluded k ⟨e,E,L,x,jl,jh⟩) (h₂ : Excluded k ⟨e,E,x,H,jl,jh⟩) :
    Excluded k ⟨e,E,L,H,jl,jh⟩ := by
  intro t u v p a b s h
  obtain ⟨h₃,h₄,h₅,h₆,h₇,h₈⟩ := h
  rcases lt_or_ge p x with h|h
  · exact h₁ _ _ _ _ _ _ s ⟨h₃,h₄,h₅,h,h₇,h₈⟩
  exact h₂ _ _ _ _ _ _ s ⟨h₃,h₄,h,h₆,h₇,h₈⟩

lemma joinE (h₁ : Excluded k ⟨e,x,L,H,jl,jh⟩) (h₂ : Excluded k ⟨x,E,L,H,jl,jh⟩) :
    Excluded k ⟨e,E,L,H,jl,jh⟩ := by
  intro t u v p a b s h
  obtain ⟨h₃,h₄,h₅,h₆,h₇,h₈⟩ := h
  rcases lt_or_ge (band t) x with h|h
  · exact h₁ _ _ _ _ _ _ s ⟨h₃,h,h₅,h₆,h₇,h₈⟩
  exact h₂ _ _ _ _ _ _ s ⟨h,h₄,h₅,h₆,h₇,h₈⟩

theorem clear_whole (h : Excluded k ⟨0,k.size,0,8192,0,k.size⟩) : Safe k := by
  intro t u v p a b s
  exact h _ _ _ _ _ _ s ⟨Nat.zero_le _,s.capT,Nat.zero_le _,s.marker.low.2,Nat.zero_le _,
    s.le.trans_lt s.capV⟩

end OrderTriple.Witness

/-

Check bounds for a whole interval of the smaller unmarked heights
at once, using monotonicity at both endpoints.
-/
namespace OrderTriple.Witness
open Packed

variable {k : Pattern} {z : Zone} {t u v p a b e E i j M R s l h : ℕ}

lemma delta_le (s i : ℕ) (hl : l ≤ j) : delta s i j ≤ delta s i l := by
  unfold delta
  omega

lemma affordable (h₁ : owed k.g k.q i a < offerD (costArch s) (delta s i j) 12199)
    (h₂ : owed k.g k.r i b < offerD (costArch s) (delta s i j) 5112)
    (hh : h ≤ j) (hu : unaffordable k s i h = true) : False := by
  simp only [unaffordable,Bool.or_eq_true,decide_eq_true_eq] at hu
  have := delta_le s i hh
  unfold owed offerD at *
  omega

lemma guard_lower (sc : Scene k t u v p a b) (hz : Inside z t u p) (hE : z.E ≤ 260)
    (hg : lowGuard k z (band v) l = true) : l ≤ band u := by
  by_contra! h
  have hj := hz.2.2.2.2.1
  simp only [lowGuard,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hg
  obtain h₁|⟨h₁,h₂⟩ := hg
  · omega
  have hm := ep_mono h h₁
  split at h₂
  · rename_i hs
    have hr := (sc.sum hs _ _ hz.1 hz.2.1 hE).2.2.2.2
    rw [decide_eq_true_eq] at h₂
    omega
  rename_i hs
  have hr := (sc.diff (by simpa using hs) _ _ _ hz.1 hz.2.1 hE (zone_hurdle k hz.2.2.1)).2.2
  simp only [Bool.or_eq_true,decide_eq_true_eq] at h₂
  have := hr.1
  have := hr.2.1
  omega

lemma guard_upper (sc : Scene k t u v p a b) (hz : Inside z t u p) (hE : z.E ≤ 260)
    (hg : highGuard k z (band v) h = true) : band u < h := by
  by_contra! hh
  have hj := hz.2.2.2.2.2
  have hv := sc.le
  have hm := ep_mono hh ((hv.trans_lt sc.capV).le.trans (cap_le k.g))
  simp only [highGuard,Bool.or_eq_true,decide_eq_true_eq] at hg
  obtain hg|hg := hg
  · omega
  split at hg
  · rename_i hs
    have hr := (sc.sum hs _ _ hz.1 hz.2.1 hE).2.2.2.1
    rw [decide_eq_true_eq] at hg
    omega
  rename_i hs
  have hr := sc.diff (by simpa using hs) _ _ _ hz.1 hz.2.1 hE (zone_hurdle k hz.2.2.1)
  simp only [Bool.or_eq_true,decide_eq_true_eq] at hg
  obtain ha|ha := hg
  · have := hr.2.1
    omega
  exact affordable hr.2.2.2.2.1 hr.2.2.2.2.2 hh ha

lemma fees_paid (sc : Scene k t u v p a b) (hz : Inside z t u p) (hE : z.E ≤ 260)
    (hl : l ≤ band u) (hh : band u < h) (hg : feesOK k z M (band v) l h = true) :
    a < cutU M (band u) ∧ b < cutV M (band v) := by
  have hi := sc.capV.trans_le (cap_le k.g)
  unfold feesOK at hg
  split at hg
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at hg
    have hb := covered_field (by decide : 8192 < 2^64) hl hh hg.2
    rw [column_field,ite_eq_left (sc.le.trans_lt hi)] at hb
    exact ⟨sc.left.low.2.trans_le hb,sc.right.low.2.trans_le hg.1⟩
  rename_i hs
  obtain ⟨_,_,_,_,hu,hv⟩ := sc.diff (by simpa using hs) _ _ _ hz.1 hz.2.1 hE (zone_hurdle k hz.2.2.1)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hg
  have ha := hu.trans_le (canPay_sound hi sc.le hl hh hg.2)
  have hb := hg.1
  have hd := delta_le (sector z.E (hurdle k z) (band v)) (band v) hl
  unfold owed at hv ha hb
  unfold offerD at hv hb
  omega

theorem profile_sound (sc : Scene k t u v p a b) (hz : Inside z t u p)
    (hp : profileOK k z M R = true) : a < cutU M (band u) ∧ b < cutV M (band v) := by
  simp only [profileOK,Bool.and_eq_true,decide_eq_true_eq] at hp
  have hr := marked_range sc hz hp.1
  have hb := allN_valid hp.2
    (show band v - vStart k z < vEnd k z - vStart k z by omega)
  simp only [readBand,Nat.add_sub_of_le hr.1,testBand,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq] at hb
  have hl := guard_lower sc hz hp.1 hb.1.1
  have hh := guard_upper sc hz hp.1 hb.1.2
  exact fees_paid sc hz hp.1 hl hh (hb.2.resolve_left (by omega))

end OrderTriple.Witness

/-

Recover the two unmarked lists from checked windows in the shelves.
Entries are copied without reducing their full numerical values.
-/
namespace OrderTriple.Witness
open Packed

variable {v : Bool} {r t a p x j M : ℕ} {xs : List ℕ}

lemma seed_tight : Tight 1 := by
  intro _
  exact (show unpack 1 = 0 from by decide).trans_lt (by positivity)

lemma pool_tight (ht : Tight x) (v : Bool) (M j : ℕ) (xs : List ℕ) :
    Tight (pool v M xs j x) := by
  induction xs generalizing x j with
  | nil => exact ht
  | cons p ps ih =>
    rw [pool]
    apply ih
    simp only [includeShelf]
    split
    · exact ht
    · exact tight_glue _ _

lemma shelves.tail (hs : shelves r j (p::xs)) : shelves r (j+1) xs := by
  intro i hi
  rw [show j+1+i=j+(i+1) by omega] at hi ⊢
  exact ⟨Nat.lt_of_succ_lt_succ (hs (i+1) hi).1,(hs (i+1) hi).2⟩

lemma pool_sound (hs : shelves r j xs) (ht : Candidate r t a)
    (hc : a < unitCut v M (band t)) (hx : Tight x)
    (hy : band t < j → Listed x (record t a)) :
    Listed (pool v M xs j x) (record t a) := by
  have hr := ht.valid_record.1.ne'
  induction xs generalizing x j with
  | nil =>
    rw [pool]
    apply hy
    by_contra! hj
    have hh := hs (band t - j) (by rw [Nat.add_sub_of_le hj]; exact ht.level)
    exact (Nat.not_lt_zero _) hh.1
  | cons p ps ih =>
    rw [pool]
    apply ih hs.tail
    · simp only [includeShelf]
      split
      · exact hx
      · exact tight_glue _ _
    intro hb
    simp only [includeShelf]
    by_cases h : band t < j
    · split
      · exact hy h
      · exact (hy h).left hx hr _
    have he : band t = j := by omega
    subst j
    rw [ite_eq_right (show ¬ (unitCut v M (band t) == 0) = true by simp; omega)]
    have hh : shelfOK r (band t) p := (hs 0 ht.level).2
    have hb' : record t a < 2^72*unitCut v M (band t) := by
      have := ht.low
      unfold record
      omega
    exact ((hh.2 t a ht rfl).window hh.1 hr (Nat.zero_le _) hb' _ _).right hx

theorem fetch_sound (hs : shelves r 0 xs) (ht : Candidate r t a)
    (hc : a < unitCut v M (band t)) : Listed (fetch v M xs) t := by
  have hx := pool_sound hs ht hc seed_tight (by omega)
  have hm : record t a % 2^66 = t := by
    have := ht.low
    unfold record
    omega
  exact hm ▸ hx.cleared (pool_tight seed_tight _ _ _ _) ht.valid_record.1.ne'

end OrderTriple.Witness

/-

Collect the marked terms in one height and price rectangle.
-/
namespace OrderTriple.Witness
open Packed

variable {r t p x n L H i e E : ℕ} {bs : List (List ℕ)} {hs : List ℕ}

lemma takeT_tight (r L H : ℕ) (bs : List (List ℕ)) (n i : ℕ) (hs : List ℕ) :
    Tight (takeT r L H bs n i hs) := by
  cases n with
  | zero => exact seed_tight
  | succ => rw [takeT]; exact tight_glue _ _

lemma takeT_sound (hb : sweepBank r 0 bs) (ht : Candidate r t p)
    (hl : L ≤ p) (hh : p < H) (h₀ : entry t p (band t) ≠ 0)
    (hi : i ≤ band t) (hi' : band t < i + n) (hs : List ℕ) :
    Listed (takeT r L H bs n i hs) (entry t p (band t)) := by
  induction n generalizing i hs with
  | zero => omega
  | succ n ih =>
    rw [takeT]
    obtain rfl|hi := eq_or_lt_of_le hi
    · have hx := ht.low
      have h₁ : line (band t) L ≤ entry t p (band t) := by
        unfold line edge entry record
        omega
      have h₂ : entry t p (band t) < line (band t) H := by
        unfold line edge entry record
        omega
      exact (gathered (adjacent_catalog hb ht.level) (ht.available hb) h₀ h₁ h₂ _).left
        (gather_tight _ _ _ _) h₀ _
    exact (ih hi (by omega) _).right (gather_tight _ _ _ _)

theorem marked_sound (hb : sweepBank r 0 bs) (ht : Candidate r t p)
    (he : e ≤ band t) (he' : band t < E) (hl : L ≤ p) (hh : p < H) (hs : List ℕ) :
    Listed (markedList r e E L H bs hs) t := by
  have hx := ht.low
  have h₀ : entry t p (band t) ≠ 0 := by
    have := ht.pos
    unfold entry record
    omega
  have hm : entry t p (band t) % 2^66 = t := by
    unfold entry record
    omega
  have h := takeT_sound (n:=E-e) hb ht hl hh h₀ he (by omega) hs
  exact hm ▸ h.cleared (takeT_tight _ _ _ _ _ _ _) h₀

end OrderTriple.Witness

/-

Turn a checked price profile and the row computations into
exclusion of a zone. The same test covers both orders of addition.
-/
namespace OrderTriple.Witness
open Packed

variable {k : Pattern} {z : Zone} {w : Bundle} {xs ys hs : List ℕ} {bs : List (List ℕ)}
  {t u v r p a b m n d x c y M R kt ku kv lim : ℕ}

lemma prepared {rev : Bool} (hm : m < 2^24) (hm' : 0 < m) (ha : Candidate r a p)
    (hx : Listed c a) (hy : y = makeCrate rev m n d c) (hz : y ≠ 0) :
    ∃ l ∈ readRows m d y, Carries rev m l a := by
  unfold makeCrate at hy
  split at hy
  · exact (hz hy).elim
  rename_i h
  have ht := ha.low
  exact payload_sound hm hm' (by omega) ha.pos.ne' (hx (by simpa using h)) hy hz

lemma impossible_empty (h : Listed x t) (ht : 0 < t) (he : x = 1) : False := by
  subst x
  obtain ⟨i,hi⟩ := h (by decide)
  rw [show unpack 1 = 0 from by decide,field_zero] at hi
  omega

theorem vacantT (hb : sweepBank k.first 0 bs) {T : ℕ}
    (ht : T = markedList k.first z.e z.E z.L z.H bs hs) (hz : T = 1) :
    Excluded k z := by
  intro t u v p a b sc h
  exact impossible_empty (marked_sound hb sc.marker h.1 h.2.1 h.2.2.1 h.2.2.2.1 hs)
    sc.marker.pos (ht.symm.trans hz)

theorem vacantU (hu : shelves k.q 0 xs) (hp : profileOK k z M R = true)
    (hz : fetch false M xs = 1) : Excluded k z := by
  intro t u v p a b sc h
  exact impossible_empty
    (fetch_sound (v:=false) hu sc.left (profile_sound sc h hp).1) sc.left.pos hz

theorem vacantV (hv : shelves k.r 0 ys) (hp : profileOK k z M R = true)
    (hz : fetch true M ys = 1) : Excluded k z := by
  intro t u v p a b sc h
  exact impossible_empty
    (fetch_sound (v:=true) hv sc.right (profile_sound sc h hp).2) sc.right.pos hz

theorem excluded_run {T : ℕ} (hb : sweepBank k.first 0 bs)
    (hu : shelves k.q 0 xs) (hv : shelves k.r 0 ys)
    (ht : T = markedList k.first z.e z.E z.L z.H bs hs)
    (h₁ : w.T = makeCrate (!k.sum) w.m kt w.dt T)
    (h₂ : w.U = makeCrate true w.m ku w.du (fetch false M xs))
    (h₃ : w.V = makeCrate k.sum w.m kv w.dv (fetch true M ys))
    (hp : patrol k z M R w lim = true)
    (hsw : ClearRange w.m (schedule k.sum w) 0 lim) : Excluded k z := by
  intro t u v p a b sc h
  simp only [patrol,checkBundle,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at hp
  obtain ⟨hpro,⟨⟨⟨⟨⟨hm',hm⟩,ha⟩,hb'⟩,hc⟩,hw⟩⟩ := hp
  obtain ⟨hleft,hright⟩ := profile_sound sc h hpro
  have ht' : Listed T t := ht.symm ▸ marked_sound hb sc.marker h.1 h.2.1 h.2.2.1 h.2.2.2.1 hs
  have ht'' := prepared hm hm' sc.marker ht' h₁ ha
  have hu' := prepared hm hm' sc.left (fetch_sound (v:=false) hu sc.left hleft) h₂ hb'
  have hv' := prepared hm hm' sc.right (fetch_sound (v:=true) hv sc.right hright) h₃ hc
  have he := sc.equation
  cases hsum : k.sum <;> simp only [inOrder,schedule,hsum,Bool.not_true,Bool.not_false,
    ite_true,ite_false,Bool.false_eq_true] at he ht'' hv' hsw hw
  · exact rule_out he ht'' hu' hv' hsw hw
  exact rule_out he hu' hv' ht'' hsw hw

end OrderTriple.Witness

/-

If at most one term were marked, designate it as the first term
and apply the exclusion of pairs with both other masses zero.
-/
namespace OrderTriple.Witness
open OAI.NumberTheory.Beal

lemma empty_mass {n : ℕ} (h : ¬1 < base n) : mass n = 0 := by
  have := base_pos n
  simp [mass,show base n = 1 by omega]

theorem two_of_three (hc : Cleared) {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hs : a+b=c) (hab : a.Coprime b)
    (fa : Full 3 a) (fb : Full 3 b) (fc : Full 3 c) :
    (1 < base a ∧ 1 < base b) ∨ (1 < base a ∧ 1 < base c) ∨
      (1 < base b ∧ 1 < base c) := by
  have h := OrderTriple.primitive ha hb hs hab
  by_cases h₁ : 1 < base a
  · by_cases h₂ : 1 < base b
    · exact Or.inl ⟨h₁,h₂⟩
    by_cases h₃ : 1 < base c
    · exact Or.inr (Or.inl ⟨h₁,h₃⟩)
    exact (Pair.impossible hc (t:=a) (u:=b) (v:=c)
      ⟨h,fa,fb,fc,empty_mass h₂,empty_mass h₃⟩).elim
  by_cases h₂ : 1 < base b
  · by_cases h₃ : 1 < base c
    · exact Or.inr (Or.inr ⟨h₂,h₃⟩)
    exact (Pair.impossible hc (t:=b) (u:=a) (v:=c)
      ⟨h.acb.cab,fb,fa,fc,empty_mass h₁,empty_mass h₃⟩).elim
  exact (Pair.impossible hc (t:=c) (u:=a) (v:=b)
    ⟨h.cab,fc,fa,fb,empty_mass h₁,empty_mass h₂⟩).elim

end OrderTriple.Witness

namespace OrderTriple.Witness

theorem zero_profile {k : Pattern} {z : Zone} {R : ℕ} (hp : profileOK k z 0 R = true) :
    Excluded k z := by
  intro t u v p a b sc h
  have ha := (profile_sound sc h hp).1
  simp [cutU] at ha

end OrderTriple.Witness
