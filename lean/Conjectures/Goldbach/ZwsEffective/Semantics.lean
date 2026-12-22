import Conjectures.Goldbach.ZwsEffective.Test
import Conjectures.Goldbach.ZwsAllSpectral.Finite01

/- Central Chen bound. Finite coverage and interval estimates.
Adapted from Zhe Wei, Higgsinos/goldbach. See ZwsEffective.lean. Apache-2.0. -/

/- Research.ZwsFinite.Quant.Spread -/
section
namespace ChenQuant
theorem ones_bit (n i : ℕ) : (ones n).testBit i = true ↔ i < n := by
  simp [ones, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one]
def Fits (d h n x : ℕ) (f : ℕ → Prop) : Prop :=
  ∀ i, x.testBit i = true ↔ ∃ b < n, ∃ j < h, i = d*b+j ∧ f (h*b+j)
theorem pitch {d b c i j : ℕ} (hi : i < d) (hj : j < d)
    (he : d*b+i = d*c+j) : b = c ∧ i = j := by
  rcases lt_trichotomy b c with h|rfl|h
  · have := Nat.mul_le_mul_left d (show b+1 ≤ c by omega)
    rw [Nat.mul_succ] at this
    omega
  · exact ⟨rfl, by omega⟩
  have := Nat.mul_le_mul_left d (show c+1 ≤ b by omega)
  rw [Nat.mul_succ] at this
  omega
variable {d h n m x t w k : ℕ} {f : ℕ → Prop}
theorem Fits.bit (hx : Fits d h n x f) (hh : h ≤ d) (b j : ℕ) (hj : j < d) :
    x.testBit (d*b+j) = true ↔ b < n ∧ j < h ∧ f (h*b+j) := by
  rw [hx]
  constructor
  · rintro ⟨c,hc,i,hi,he,hf⟩
    obtain ⟨rfl,rfl⟩ := pitch hj (hi.trans_le hh) he
    exact ⟨hc,hi,hf⟩
  rintro ⟨hb,hj,hf⟩
  exact ⟨b,hb,j,hj,rfl,hf⟩
theorem thin_fits (ht : 2*h ≤ t) (hm : Fits (2*t) (2*h) n m (fun _ => True)) :
    Fits (2*t) h n (thin h m) (fun _ => True) := by
  intro i
  rw [thin,Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true]
  constructor
  · rintro ⟨hm0,hb'⟩
    obtain ⟨b,hb,j,hj,rfl,-⟩ := (hm _).mp hm0
    rw [show h+(2*t*b+j) = 2*t*b+(h+j) by omega,
      hm.bit (by omega) _ _ (by omega)] at hb'
    exact ⟨b,hb,j,by omega,rfl,trivial⟩
  rintro ⟨b,hb,j,hj,rfl,-⟩
  rw [show h+(2*t*b+j) = 2*t*b+(h+j) by omega,
    hm.bit (by omega) b j (by omega), hm.bit (by omega) b (h+j) (by omega)]
  exact ⟨⟨hb,by omega,trivial⟩,hb,by omega,trivial⟩
theorem mask_fits (hw : 2 ≤ w) (hm : Fits (2*(w*h)) (2*h) n m (fun _ => True)) :
    Fits (w*h) h (2*n) (spreadMask w h m) (fun _ => True) := by
  have ht := Nat.mul_le_mul_right h hw
  have ht' := thin_fits ht hm
  intro i
  rw [spreadMask,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
    Bool.and_eq_true,decide_eq_true_eq,ht',ht']
  constructor
  · rintro (⟨b,hb,j,hj,rfl,-⟩|⟨hle,b,hb,j,hj,he,-⟩)
    · exact ⟨2*b,by omega,j,hj,by ring,trivial⟩
    · exact ⟨2*b+1,by omega,j,hj,by
        rw [show i = (i-w*h) + w*h by omega,he]; ring,trivial⟩
  rintro ⟨b,hb,j,hj,rfl,-⟩
  rcases show b = 2*(b/2) ∨ b = 2*(b/2)+1 by omega with e|e
  · left
    refine ⟨b/2,by omega,j,hj,?_,trivial⟩
    conv_lhs => rw [e]
    ring
  right
  have he : w*h*b+j = 2*(w*h)*(b/2)+j+w*h := by
    conv_lhs => rw [e]
    ring
  exact ⟨by omega,b/2,by omega,j,hj,by omega,trivial⟩
theorem shift_even (ht : 2*h ≤ t) (hx : Fits (2*t) (2*h) n x f)
    (b j : ℕ) (hb : b < n) (hj : j < h) :
    (x ||| (x <<< (t-h))).testBit (2*t*b+j) = true ↔ f (2*h*b+j) := by
  rw [Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,hx.bit (by omega) b j (by omega)]
  refine ⟨?_,fun e => Or.inl ⟨hb,by omega,e⟩⟩
  rintro (⟨-,-,e⟩|⟨hle,e⟩)
  · exact e
  cases b with
  | zero =>
    rw [Nat.mul_zero] at hle
    omega
  | succ b =>
    rw [Nat.mul_succ, show 2*t*b+2*t+j-(t-h) = 2*t*b+(t+h+j) by omega,
      hx.bit (by omega) b (t+h+j) (by omega)] at e
    omega
theorem shift_odd (ht : 2*h ≤ t) (hx : Fits (2*t) (2*h) n x f)
    (b j : ℕ) (hb : b < n) (hj : j < h) :
    (x ||| (x <<< (t-h))).testBit (2*t*b+(t+j)) = true ↔ f (2*h*b+(h+j)) := by
  rw [Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,hx.bit (by omega) b (t+j) (by omega),
    show 2*t*b+(t+j)-(t-h) = 2*t*b+(h+j) by omega,
    hx.bit (by omega) b (h+j) (by omega)]
  refine ⟨?_,fun e => Or.inr ⟨by omega,hb,by omega,e⟩⟩
  rintro (⟨-,e,-⟩|⟨-,-,-,e⟩)
  · omega
  exact e
theorem shift_at (ht : 2*h ≤ t) (hx : Fits (2*t) (2*h) n x f)
    (b j : ℕ) (hb : b < 2*n) (hj : j < h) :
    (x ||| (x <<< (t-h))).testBit (t*b+j) = true ↔ f (h*b+j) := by
  rcases show (∃ c, b = 2*c) ∨ (∃ c, b = 2*c+1) by
    by_cases hv : b = 2*(b/2)
    · exact Or.inl ⟨_,hv⟩
    exact Or.inr ⟨b/2,by omega⟩ with ⟨c,rfl⟩|⟨c,rfl⟩
  · rw [show t*(2*c)+j = 2*t*c+j by ring, show h*(2*c)+j = 2*h*c+j by ring]
    exact shift_even ht hx c j (by omega) hj
  rw [show t*(2*c+1)+j = 2*t*c+(t+j) by ring,
    show h*(2*c+1)+j = 2*h*c+(h+j) by ring]
  exact shift_odd ht hx c j (by omega) hj
theorem step_fits (hw : 2 ≤ w) (hm : Fits (2*(w*h)) (2*h) n m (fun _ => True))
    (hx : Fits (2*(w*h)) (2*h) n x f) :
    Fits (w*h) h (2*n) (spreadStep w h m x) f := by
  intro i
  have ht := Nat.mul_le_mul_right h hw
  rw [spreadStep, Nat.testBit_and, Bool.and_eq_true, mask_fits hw hm, Nat.sub_mul,
    Nat.one_mul]
  constructor
  · rintro ⟨hits,b,hb,j,hj,rfl,-⟩
    exact ⟨b,hb,j,hj,rfl,(shift_at ht hx b j hb hj).mp hits⟩
  rintro ⟨b,hb,j,hj,rfl,hits⟩
  exact ⟨(shift_at ht hx b j hb hj).mpr hits,b,hb,j,hj,rfl,trivial⟩
theorem aux_fits (hw : 2 ≤ w) (hm : Fits (w*2^k) (2^k) n m (fun _ => True))
    (hx : Fits (w*2^k) (2^k) n x f) :
    Fits w 1 (2^k*n) (spreadAux w k m x) f := by
  induction k generalizing n m x with
  | zero => simpa only [spreadAux,pow_zero,Nat.one_mul,Nat.mul_one] using hx
  | succ k ih =>
    rw [pow_succ',show w*(2*2^k) = 2*(w*2^k) by ring] at hm hx
    rw [spreadAux,pow_succ',show 2*2^k*n = 2^k*(2*n) by ring]
    exact ih (mask_fits hw hm) (step_fits hw hm hx)
theorem base_bits (hw : 2 ≤ w) (x i : ℕ) :
    (branch w 0 x).testBit i = true ↔ ∃ j < 8192, i = w*j ∧ x.testBit j = true := by
  have hm : Fits (w*2^13) (2^13) 1 (ones 8192) (fun _ => True) := by
    intro r
    rw [ones_bit]
    constructor
    · intro hr
      exact ⟨0,by decide,r,hr,by simp,trivial⟩
    rintro ⟨b,hb,j,hj,rfl,-⟩
    rw [show b = 0 by omega, Nat.mul_zero, Nat.zero_add]
    exact hj
  have hx : Fits (w*2^13) (2^13) 1 (x &&& ones 8192) (fun r => x.testBit r = true) := by
    intro r
    rw [Nat.testBit_and,Bool.and_eq_true,ones_bit]
    constructor
    · rintro ⟨hb,hr⟩
      exact ⟨0,by decide,r,hr,by simp,by simpa⟩
    rintro ⟨b,hb,j,hj,rfl,ht⟩
    rw [show b = 0 by omega, Nat.mul_zero, Nat.zero_add] at ht ⊢
    exact ⟨ht,hj⟩
  rw [branch,aux_fits hw hm hx]
  constructor
  · rintro ⟨b,hb,j,hj,hb',hs⟩
    rw [show j = 0 by omega,Nat.add_zero] at hb' hs
    exact ⟨b,hb,hb',by simpa using hs⟩
  rintro ⟨b,hb,hb',hs⟩
  exact ⟨b,hb,0,by decide,by simpa,by simpa⟩
theorem branch_bits (hw : 2 ≤ w) (k x i : ℕ) :
    (branch w k x).testBit i = true ↔ ∃ j < 2^(k+13), i = w*j ∧ x.testBit j = true := by
  induction k generalizing x i with
  | zero => exact base_bits hw x i
  | succ k ih =>
    have eq : 2^(k+1+13) = 2^(k+13)+2^(k+13) := by
      rw [show k+1+13=k+13+1 by omega,pow_succ,Nat.mul_two]
    rw [branch, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq,ih,ih,eq]
    constructor
    · rintro (⟨j,hj,he,hb⟩|⟨hle,j,hj,he,hb⟩)
      · rw [Nat.testBit_and,Bool.and_eq_true] at hb
        exact ⟨j,by omega,he,hb.1⟩
      rw [Nat.testBit_shiftRight] at hb
      exact ⟨2^(k+13)+j,by omega,by rw [Nat.mul_add]; omega,hb⟩
    rintro ⟨j,hj,rfl,hb⟩
    rcases lt_or_ge j (2^(k+13)) with h|h
    · left
      refine ⟨j,h,rfl,?_⟩
      rw [Nat.testBit_and,Bool.and_eq_true,ones_bit]
      exact ⟨hb,h⟩
    right
    refine ⟨Nat.mul_le_mul_left w h, j-2^(k+13),by omega,(Nat.mul_sub _ _ _).symm,?_⟩
    rw [Nat.testBit_shiftRight,Nat.add_sub_of_le h]
    exact hb
theorem spread_bits (hw : 2 ≤ w) (hk : 13 ≤ k) (x i : ℕ) :
    (spread w k x).testBit i = true ↔ ∃ j < 2^k, i = w*j ∧ x.testBit j = true := by
  rw [spread,branch_bits hw,Nat.sub_add_cancel hk]
end ChenQuant
end

/- Research.ZwsFinite.Quant.Packing -/
section
namespace ChenQuant
open Finset
open ChenBlocks (pack pack_add pack_bit unit_bit stripe_bits)
def support (n x : ℕ) : Finset ℕ :=
  (range n).filter fun i => x.testBit i = true
theorem mem_support {i n x : ℕ} :
    i ∈ support n x ↔ i < n ∧ x.testBit i = true := by
  simp only [support,mem_filter,mem_range]
theorem spread_sum {w k : ℕ} (hw : 2 ≤ w) (hk : 13 ≤ k) (x : ℕ) :
    spread w k x = ∑ i ∈ support (2^k) x, (2:ℕ)^(w*i) := by
  let f := fun i : ℕ => if x.testBit i then 1 else 0
  have hf (i) : f i ≤ 1 := by dsimp [f]; split <;> omega
  have he : spread w k x = pack w (2^k) f := by
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    rw [spread_bits hw hk,unit_bit (by omega) _ _ hf]
    simp only [f,ite_eq_left_iff,Nat.zero_ne_one,imp_false,not_not]
    exact exists_congr fun _ => and_congr_right fun _ => and_comm
  rw [he, pack]
  simp only [f, mul_ite, Nat.mul_one, Nat.mul_zero, ← sum_filter,support]
def pairs (s t : Finset ℕ) (m : ℕ) : Finset (ℕ × ℕ) :=
  (s ×ˢ t).filter fun z => z.1 + z.2 = m
theorem fst_inj (s t : Finset ℕ) (m : ℕ) : Set.InjOn Prod.fst (pairs s t m : Set (ℕ × ℕ)) := by
  rintro ⟨p,q⟩ h₁ ⟨r,v⟩ h₂ he
  have e₁ := (mem_filter.mp h₁).2
  have e₂ := (mem_filter.mp h₂).2
  simp only [Prod.mk.injEq] at *
  exact ⟨he,by omega⟩
theorem pairs_le (s t : Finset ℕ) (m : ℕ) : (pairs s t m).card ≤ s.card := by
  rw [← card_image_of_injOn (fst_inj s t m)]
  apply card_le_card
  intro i hi
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
  exact (mem_product.mp (mem_filter.mp hp).1).1
theorem spread_mul {k t w : ℕ} (hw : 2 ≤ w) (hk : 13 ≤ k) (ht : k ≤ t) (p q : ℕ) :
    spread w k p * spread w t q =
      pack w (2^k+2^t) (fun i => (pairs (support (2^k) p) (support (2^t) q) i).card) := by
  rw [spread_sum hw hk,spread_sum hw (hk.trans ht)]
  let A := support (2^k) p
  let B := support (2^t) q
  calc
    _ = ∑ z ∈ A ×ˢ B, (2:ℕ)^(w*(z.1+z.2)) := by
      rw [sum_product, sum_mul]
      exact sum_congr rfl fun i _ => by simp only [mul_sum,Nat.mul_add,pow_add]; rfl
    _ = ∑ i ∈ range (2^k+2^t), ∑ z ∈ A ×ˢ B,
        if z.1+z.2 = i then (2:ℕ)^(w*i) else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro z hz
      obtain ⟨h₁,h₂⟩ := mem_product.mp hz
      have hi := (mem_support.mp h₁).1
      have hj := (mem_support.mp h₂).1
      have hs : z.1+z.2 ∈ range (2^k+2^t) := mem_range.mpr (by omega)
      simp [hs]
    _ = _ := by
      simp only [A,B,pack,pairs,← sum_filter,sum_const,smul_eq_mul,mul_comm]
def row (start size i : ℕ) : ℕ :=
  if start ≤ i ∧ i < start+size then 1 else 0
theorem row_le (start size i : ℕ) : row start size i ≤ 1 := by
  unfold row
  split <;> omega
theorem grid_pack {w start size length : ℕ} (hw : 0 < w) (hl : start+size ≤ length) :
    grid w start size = pack w length (row start size) := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [grid,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
    unit_bit hw _ _ (row_le start size)]
  change (w*start ≤ i ∧ (ChenBlocks.stripe w size).testBit (i-w*start) = true) ↔ _
  rw [stripe_bits hw]
  constructor
  · rintro ⟨hle,j,hj,he⟩
    exact ⟨start+j,by omega,ite_eq_left (by omega),by rw [Nat.mul_add]; omega⟩
  rintro ⟨j,-,hr,rfl⟩
  unfold row at hr
  split at hr
  · rename_i h
    exact ⟨Nat.mul_le_mul_left _ h.1,j-start,by omega,(Nat.mul_sub _ _ _).symm⟩
  contradiction
theorem top_test {j n : ℕ} (hn : n < 2^(j+1)) :
    n.testBit j = true ↔ 2^j ≤ n := by
  by_cases h : n < 2^j
  · rw [Nat.testBit_lt_two_pow h]
    exact iff_of_false (by decide) h.not_ge
  have h' : n-2^j < 2^j := by rw [pow_succ] at hn; omega
  conv_lhs =>
    lhs
    rw [show n = 2^j*1+(n-2^j) by omega,Nat.testBit_two_pow_mul_add _ h']
  simp only [lt_self_iff_false, ↓reduceIte, Nat.sub_self]
  exact iff_of_true (by decide) (not_lt.mp h)
theorem weighted_sound {k t p q n v i : ℕ} (htest : weighted k t p q n v = true)
    (hk : 13 ≤ k) (ht : k ≤ t) (hn : n+2^k ≤ 2^t) (hv : v ≤ 2^(k+1))
    (hi : 2^k-1 ≤ i) (hi' : i < 2^k-1+n) :
    v ≤ (pairs (support (2^k) p) (support (2^t) q) i).card := by
  let w := k+2
  let j := k+1
  let top := 2^j
  let start := 2^k-1
  let f := row start n
  let count := fun i => (pairs (support (2^k) p) (support (2^t) q) i).card
  have hw : 2 ≤ w := by unfold w; omega
  have hj : j < w := by unfold w j; omega
  have hl : start+n ≤ 2^k+2^t := by unfold start; omega
  have hlt : i < 2^k+2^t := hi'.trans_le hl
  have hgrid := grid_pack (show 0 < w by omega) hl
  have hr : f i = 1 := ite_eq_left ⟨hi,hi'⟩
  have hf (i) : f i < 2^w :=
    lt_of_le_of_lt (row_le start n i) (Nat.one_lt_two_pow (by omega))
  have hg : (grid w start n).testBit (w*i) = true := by
    rw [hgrid]
    have hz := pack_bit f hf i hlt (by omega : 0 < w)
    rw [Nat.add_zero,hr] at hz
    exact hz.trans (by decide)
  have high : (top * grid w start n).testBit (w*i+j) = true := by
    rw [show top = 2^j by rfl,← Nat.mul_comm,← Nat.shiftLeft_eq,
      Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,Nat.add_sub_cancel]
    exact hg
  change ((spread w k p * spread w t q + (top-v)*grid w start n) &&&
    (top*grid w start n) == top*grid w start n) = true at htest
  rw [beq_iff_eq] at htest
  have hit := congrArg (fun y : ℕ => y.testBit (w*i+j)) htest
  rw [Nat.testBit_and,high,Bool.and_true,spread_mul hw hk ht,hgrid,pack_add] at hit
  have hp (r) : count r + (top-v)*f r < 2^w := by
    have hcard : count r ≤ 2^k := by
      have hs : support (2^k) p ⊆ range (2^k) := filter_subset _ _
      exact ((pairs_le _ _ _).trans (card_le_card hs)).trans (card_range _).le
    have hr' : (top-v)*f r ≤ (top-v)*1 := Nat.mul_le_mul_left _ (row_le _ _ _)
    have htop : top = 2^k*2 := by unfold top j; rw [pow_succ]
    have hpow : 2^w = top*2 := pow_succ 2 j
    have hpos : 0 < (2:ℕ)^k := by positivity
    omega
  rw [pack_bit _ hp _ hlt hj,top_test (hp i),hr,Nat.mul_one] at hit
  change top ≤ count i + (top-v) at hit
  change v ≤ top at hv
  change v ≤ count i
  omega
end ChenQuant
end

/- FortQuantSemantics -/
section
namespace ChenQuant
open ChenMiddle Finset
def OnlyPrime (a n p : ℕ) : Prop :=
  ∀ i < n, p.testBit i = true → 1 < 2*(a+i)+1 → 2*(a+i)+1 ≤ 659500001 →
    (2*(a+i)+1).Prime
theorem page_sound {a n p : ℕ} (hp : testPrimes a n p = true) : OnlyPrime a n p := by
  intro i hi hv h₁ h₂
  rw [testPrimes,beq_iff_eq] at hp
  have h := congrArg (fun x : ℕ => x.testBit i) hp
  rw [Nat.testBit_and,hv,Bool.true_and,Nat.zero_testBit] at h
  have hr := ChenEarly.rough hi h
  by_contra hn
  have hq := Nat.minFac_prime (by omega : 2*(a+i)+1 ≠ 1)
  have hl := hr _ hq (Nat.minFac_dvd _)
  have hs := Nat.minFac_sq_le_self (by omega : 0 < 2*(a+i)+1) hn
  nlinarith
theorem merge_prime {a n s p q : ℕ} (hp : OnlyPrime a n p) (hq : OnlyPrime (a+n) s q) :
    OnlyPrime a (n+s) (cat n p q) := by
  intro i hi hv h₁ h₂
  rw [cat, Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Nat.testBit_shiftLeft,
    Bool.and_eq_true,Bool.and_eq_true,ones_bit,decide_eq_true_eq] at hv
  rcases hv with ⟨hv,hi⟩|⟨hn,hv⟩
  · exact hp i hi hv h₁ h₂
  rw [show a+i = a+n+(i-n) by omega] at h₁ h₂ ⊢
  exact hq _ (by omega) hv h₁ h₂
theorem pair_slot {a n j : ℕ} (hj : j < n) (hv : (qmask a n).testBit j = true)
    (hl : 1 < 2*(a+j)+1) (hu : 2*(a+j)+1 < 1000000000) : pair (2*(a+j)+1) := by
  have he := (ones_bit n j).mpr hj
  rw [qmask,Nat.testBit_xor,Nat.testBit_and,he,Bool.true_and] at hv
  have h : (ChenEarly.struck a n (ChenEarly.candidates 499)).testBit j = false := by
    cases ht : (ChenEarly.struck a n (ChenEarly.candidates 499)).testBit j <;> simp_all
  exact ChenEarly.pair_of_rough hl hu (ChenEarly.rough hj h)
theorem pairs_count {a n s p l m u : ℕ}
    (hp : OnlyPrime a n p) (ha : 0 < a) (hn : 0 < n)
    (hlo : 2*(a+n) ≤ l) (hhi : u ≤ 4*a) (hu : u ≤ 659500001)
    (hlm : l ≤ m) (hmu : m < u) :
    (pairs (support n p) (support s (qmask (l-a-n) s)) (n-1+(m-l))).card ≤ count (2*m) := by
  classical
  let A := support n p
  let B := support s (qmask (l-a-n) s)
  let off := n-1+(m-l)
  let g := fun z : ℕ × ℕ => 2*(a+z.1)+1
  have hg : Set.InjOn g (pairs A B off : Set (ℕ × ℕ)) := by
    intro z hz w hw he
    apply fst_inj A B off hz hw
    unfold g at he
    omega
  rw [← Finset.card_image_of_injOn hg]
  apply Finset.card_le_card
  intro y hy
  obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨hij,he⟩ := mem_filter.mp hij
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  obtain ⟨hi,hp'⟩ := mem_support.mp hi
  obtain ⟨hj,hq'⟩ := mem_support.mp hj
  change i+j = n-1+(m-l) at he
  change i < n at hi
  change j < s at hj
  have hpt : 2 < 2*(a+i)+1 := by omega
  have hpm : 2*(a+i)+1 < m := by omega
  have hmp : m < 2*(2*(a+i)+1) := by omega
  have hprime := hp i hi hp' (by omega) (by omega)
  have hcp := ChenEarly.central_coprime hprime hpt hpm hmp
  have heq : 2*m-(2*(a+i)+1) = 2*(l-a-n+j)+1 := by omega
  have hpair : pair (2*m-(2*(a+i)+1)) := by
    rw [heq]
    exact pair_slot hj hq' (by omega) (by omega)
  change 2*(a+i)+1 ∈ _
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,by omega,hcp⟩,
    hprime,hpair⟩
def Range (l u : ℕ) : Prop :=
  ∀ m : ℕ, l ≤ m → m < u → ((2*m:ℕ):ℝ) / (74 * Real.log (2*m:ℕ)^2) < (count (2*m):ℝ)
theorem join {l s u : ℕ} (left : Range l s) (right : Range s u) : Range l u := by
  intro m hl hu
  rcases lt_or_ge m s with h|h
  · exact left m hl h
  exact right m h hu
theorem threshold {m u v e : ℕ} (hm : m < u) (he : 1 ≤ e) (hl : 2^e ≤ 2*m)
    (h : 2000000*u < 74 * (693*e)^2 * v) :
    ((2*m:ℕ):ℝ) / (74 * Real.log (2*m:ℕ)^2) < (v:ℝ) := by
  have h₂ : (2:ℝ)^e ≤ ((2*m:ℕ):ℝ) := by exact_mod_cast hl
  have hx := Real.log_le_log (by positivity) h₂
  rw [Real.log_pow] at hx
  have hlog : 693*(e:ℝ)/1000 ≤ Real.log (2*m:ℕ) := by
    refine le_trans ?_ hx
    have : (693:ℝ)/1000 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    linarith only [mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α:=ℝ) e)]
  have hpos : 0 < Real.log (2*m:ℕ) := (by positivity : 0 < 693*(e:ℝ)/1000).trans_le hlog
  have hnum : (1000000:ℝ)*((2*m:ℕ):ℝ) < 74 * (693*(e:ℝ))^2 * (v:ℝ) := by
    exact_mod_cast (show 1000000*(2*m) < 74*(693*e)^2*v by omega)
  rw [div_lt_iff₀ (by positivity),mul_comm (v:ℝ)]
  have hn : ((2*m:ℕ):ℝ) < 74 * (693*(e:ℝ)/1000)^2 * (v:ℝ) := by linarith only [hnum]
  exact hn.trans_le (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlog 2) (by norm_num)) (by positivity))
theorem from_tests {k t a p l u v e : ℕ} (hp : OnlyPrime a (2^k) p)
    (htest : test k t a p l u v = true) (hb : bounds k t a l u v e) : Range l u := by
  obtain ⟨hk,ht,hn,ha,hlo,hhi,hu,hv,he,hl,hnum⟩ := hb
  intro m hm hm'
  have h : v ≤ count (2*m) := by
    unfold test at htest
    have hs := weighted_sound htest hk ht hn hv (i:=2^k-1+(m-l)) (by omega) (by omega)
    exact hs.trans (pairs_count hp ha (by positivity) hlo hhi hu hm hm')
  exact (threshold hm' he (by omega) hnum).trans_le (Nat.cast_le.mpr h)
end ChenQuant
end

/- FortAudit -/
section
namespace CheckMid
open ChenMiddle
def FrozenAllSpectral : Prop := by
  classical
  exact
    let P := fun m : ℕ => Nat.Prime m ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ m = q*r
    let I := fun N : ℕ => (Finset.range N).filter (fun m : ℕ => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N)
    let J := fun m : ℕ => if P m then (1 : ℝ) else 0
    let D := fun m : ℕ => if m.Prime then (1 : ℝ) else 0
    ∀ (N : ℕ) [NeZero N], 8 ≤ N → Even N →
    let W := fun (J : ℕ → ℝ) (χ : DirichletCharacter ℂ N) =>
      ∑ m ∈ I N, (J m : ℂ) * star (χ m)
    0 < (∑ χ : DirichletCharacter ℂ N, χ (-1)*W J χ*star (W D χ)).re
example : FrozenAllSpectral ↔ AllSpectral := Iff.rfl
def FrozenPositive : Prop := by
  classical
  exact
    let P := fun m : ℕ => Nat.Prime m ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ m = q*r
    let I := fun N : ℕ => (Finset.range N).filter (fun m : ℕ => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N)
    let J := fun m : ℕ => if P m then (1 : ℝ) else 0
    let D := fun m : ℕ => if m.Prime then (1 : ℝ) else 0
    ∀ (N : ℕ) [NeZero N], 100000 < N → Even N →
    let W := fun (J : ℕ → ℝ) (χ : DirichletCharacter ℂ N) =>
      ∑ m ∈ I N, (J m : ℂ) * star (χ m)
    0 < (∑ χ : DirichletCharacter ℂ N, χ (-1)*W J χ*star (W D χ)).re
example : FrozenPositive ↔ Positive := Iff.rfl
def FrozenEffective : Prop := by
  classical
  exact
    let P := fun m : ℕ => Nat.Prime m ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ m = q*r
    let I := fun N : ℕ => (Finset.range N).filter (fun m : ℕ => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N)
    let R := fun N : ℕ => ((I N).filter (fun p => p.Prime ∧ P (N-p))).card
    ∀ N : ℕ, 100000 < N → Even N → (N : ℝ) / (74 * Real.log N ^ 2) < (R N : ℝ)
example : FrozenEffective ↔ Effective := Iff.rfl
theorem iff_exact : FrozenAllSpectral ↔ FrozenPositive := all_iff_positive
theorem minimal : FrozenEffective → FrozenPositive := positive_of_effective
theorem full : FrozenEffective → FrozenAllSpectral := all_of_effective
def BelowEffective : Prop := by
  classical
  exact
    let P := fun m : ℕ => Nat.Prime m ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ m = q*r
    let I := fun N : ℕ => (Finset.range N).filter (fun m : ℕ => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N)
    let R := fun N : ℕ => ((I N).filter (fun p => p.Prime ∧ P (N-p))).card
    ∀ N : ℕ, 100000 < N → N ≤ 1210000 → Even N → (N : ℝ) / (74 * Real.log N ^ 2) < (R N : ℝ)
def BelowPositive : Prop := by
  classical
  exact
    let P := fun m : ℕ => Nat.Prime m ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ m = q*r
    let I := fun N : ℕ => (Finset.range N).filter (fun m : ℕ => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N)
    let J := fun m : ℕ => if P m then (1 : ℝ) else 0
    let D := fun m : ℕ => if m.Prime then (1 : ℝ) else 0
    ∀ (N : ℕ) [NeZero N], 100000 < N → N ≤ 1210000 → Even N →
    let W := fun (J : ℕ → ℝ) (χ : DirichletCharacter ℂ N) =>
      ∑ m ∈ I N, (J m : ℂ) * star (χ m)
    0 < (∑ χ : DirichletCharacter ℂ N, χ (-1)*W J χ*star (W D χ)).re
def BelowAllSpectral : Prop := by
  classical
  exact
    let P := fun m : ℕ => Nat.Prime m ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ m = q*r
    let I := fun N : ℕ => (Finset.range N).filter (fun m : ℕ => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N)
    let J := fun m : ℕ => if P m then (1 : ℝ) else 0
    let D := fun m : ℕ => if m.Prime then (1 : ℝ) else 0
    ∀ (N : ℕ) [NeZero N], 8 ≤ N → N ≤ 1210000 → Even N →
    let W := fun (J : ℕ → ℝ) (χ : DirichletCharacter ℂ N) =>
      ∑ m ∈ I N, (J m : ℂ) * star (χ m)
    0 < (∑ χ : DirichletCharacter ℂ N, χ (-1)*W J χ*star (W D χ)).re
theorem verified_effective : BelowEffective :=
  fun _ hl hu he => first_effective hl hu he
theorem verified_positive : BelowPositive :=
  fun _ _ hl hu he => ChenMiddle.verified_spectral (by omega) hu he
theorem verified_all : BelowAllSpectral :=
  fun _ _ hl hu he => ChenMiddle.verified_spectral hl hu he
theorem effective_exact : FrozenEffective ↔ High 1210002 := effective_iff_high
theorem positive_exact : FrozenPositive ↔ ∀ N : ℕ, 1210000 < N → Even N → 0 < count N :=
  positive_iff_beyond
theorem all_exact : FrozenAllSpectral ↔ ∀ N : ℕ, 1210000 < N → Even N → 0 < count N :=
  iff_exact.trans positive_exact
end CheckMid
end

/- FortQuantThreshold -/
section
namespace ChenQuant
open ChenMiddle
theorem extend_count {N : ℕ} (h : Range 605001 659500001)
    (hl : 100000 < N) (hu : N ≤ 1319000000) (he : Even N) :
    (N:ℝ) / (74 * Real.log N ^ 2) < (count N:ℝ) := by
  rcases le_or_gt N 1210000 with hn|hn
  · exact first_effective hl hn he
  obtain ⟨m,hm⟩ := he
  rw [show N = 2*m by omega]
  exact h m (by omega) (by omega)
theorem extend_pos {N : ℕ} (h : Range 605001 659500001)
    (hl : 8 ≤ N) (hu : N ≤ 1319000000) (he : Even N) : 0 < count N := by
  rcases le_or_gt N 100000 with hn|hn
  · exact ChenMiddle.finite_count hl hn he
  have ht : (0:ℝ) < count N := lt_of_le_of_lt (by positivity) (extend_count h hn hu he)
  exact_mod_cast ht
theorem exp21_bounds : (1318815732 : ℝ) < Real.exp 21 ∧ Real.exp 21 < 1318815736 := by
  rw [show (21:ℝ) = (21:ℕ)*1 by norm_num, Real.exp_nat_mul]
  constructor
  · exact lt_of_lt_of_le (by norm_num)
      (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 21)
  · exact lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 21)
      (by norm_num)
theorem even_of_log {N : ℕ} (hl : 0 < N) (hu : Real.log N ≤ 21) (he : Even N) :
    N ≤ 1318815734 := by
  have hh := (Real.log_le_iff_le_exp (by positivity : (0:ℝ) < N)).mp hu
  have h : N < 1318815736 := by exact_mod_cast hh.trans_lt exp21_bounds.2
  have := Nat.even_iff.mp he
  omega
theorem large_of_log {N : ℕ} (hu : 21 < Real.log N) : 1318815732 < N := by
  have hp : 0 < N := by
    by_contra! hn
    norm_num [Nat.eq_zero_of_le_zero hn] at hu
  have hN := (Real.lt_log_iff_exp_lt (by positivity : (0:ℝ) < N)).mp hu
  exact_mod_cast exp21_bounds.1.trans hN
theorem extend_high (h : Range 605001 659500001) :
    CheckMid.FrozenEffective ↔ High 1319000002 := by
  change Effective ↔ _
  constructor
  · exact fun he N hn heven => he N (by omega) heven
  intro hh N hn he
  rcases le_or_gt N 1319000000 with hu|hu
  · exact extend_count h hn hu he
  exact hh N (by have := Nat.even_iff.mp he; omega) he
theorem extend_above (h : Range 605001 659500001) :
    CheckMid.FrozenEffective ↔ ∀ N : ℕ, Even N → 21 < Real.log N →
      (N:ℝ) / (74 * Real.log N ^ 2) < (count N:ℝ) := by
  change Effective ↔ _
  constructor
  · exact fun hl N he hn => hl N (by have := large_of_log hn; omega) he
  intro hh N hn he
  rcases le_or_gt (Real.log N) 21 with hu|hu
  · exact extend_count h hn ((even_of_log (by omega) hu he).trans (by decide)) he
  exact hh N he hu
theorem extend_positive (h : Range 605001 659500001) :
    CheckMid.FrozenPositive ↔ ∀ N : ℕ, Even N → 21 < Real.log N → 0 < count N := by
  change Positive ↔ _
  rw [positive_iff_count]
  constructor
  · exact fun hl N he hn => hl N (by have := large_of_log hn; omega) he
  intro hh N hn he
  rcases le_or_gt (Real.log N) 21 with hu|hu
  · exact extend_pos h (by omega) ((even_of_log (by omega) hu he).trans (by decide)) he
  exact hh N he hu
end ChenQuant
end
