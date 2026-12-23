import Conjectures.Goldbach.DswFive.Marks.Choice
import Conjectures.TwinPrimes.OddtwinBoxUnsignedSwitch.Emp
import Conjectures.TwinPrimes.OddtwinBoxUnsignedSwitch.Model
import Conjectures.TwinPrimes.OddtwinBoxUnsignedSwitch.Moment
import Conjectures.TwinPrimes.OddtwinBoxUnsignedSwitch.Discrepancy
-- SPDX-License-Identifier: Apache-2.0

/-! ## Mirrored -/
section
/- Adapted from Conjectures.TwinPrimes.OddtwinBoxUnsignedSwitch.Raw in goldbach-proofs. -/
open scoped Classical
open Finset Filter
noncomputable section
namespace BoxUnsigned.General


open DswCubicOT.RoughDiscrepancy DswCubicOT.Char3ConcreteUnsigned DswCubicOT.Mark
variable (ψ : ℝ → ℝ)

def raw (a b : ℝ) (n : ℕ) (m : Multiset ℕ) : ℝ :=
  ∑ S : Finset ↥(mLabels m),
    let t := ∑ x ∈ S, (x.1.1 : ℝ) / n
    if t ∈ Set.Ico a b then ψ t * (-1:ℝ)^S.card else 0

def phi (a b t : ℝ) : ℝ := if t ∈ Set.Ico a b then ψ t else 0


lemma phi_bound {a b : ℝ} (hf : ∀ t ∈ Set.Ico a b, |ψ t| ≤ 1) (t : ℝ) :
    |phi ψ a b t| ≤ 1 := by
  unfold phi
  split
  next ht => exact hf _ ht
  next => norm_num

lemma raw_eq (a b : ℝ) (n : ℕ) :
    raw ψ a b n = unsignedMarkType n b (phi ψ a b) := by
  funext m
  unfold raw unsignedMarkType
  refine sum_congr rfl fun S _ => ?_
  let t := ∑ x ∈ S, (x.1.1 : ℝ) / n
  change (if t ∈ Set.Ico a b then ψ t * (-1:ℝ)^S.card else 0) =
    if t ≤ b then (-1:ℝ)^S.card * phi ψ a b t else 0
  by_cases ht : t ∈ Set.Ico a b
  · rw [ite_eq_left ht, ite_eq_left ht.2.le, phi, ite_eq_left ht, mul_comm]
  · rw [ite_eq_right ht, phi, ite_eq_right ht, mul_zero, ite_self]

private lemma raw_compl (a b : ℝ) {n : ℕ} (hn : 0 < n)
    {m : Multiset ℕ} (hm : m.sum = n) :
    raw ψ a b n m = mark n (Set.Ioc (1-b) (1-a)) (fun t => ψ (1-t)) m := by
  unfold raw mark
  refine Finset.sum_bij' (fun S _ => Sᶜ) (fun S _ => Sᶜ)
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
    (fun _ _ => compl_compl _) (fun _ _ => compl_compl _) ?_
  intro S _
  have htot : (∑ x ∈ S, (x.1.1 : ℝ) / n) + (∑ x ∈ Sᶜ, (x.1.1 : ℝ) / n) = 1 := by
    rw [sum_add_sum_compl, sum_mLabels_wt hn hm]
  have hmem : (∑ x ∈ S, (x.1.1 : ℝ) / n) ∈ Set.Ico a b ↔
      (∑ x ∈ Sᶜ, (x.1.1 : ℝ) / n) ∈ Set.Ioc (1-b) (1-a) := by
    constructor <;> intro ht <;> constructor <;> linarith [ht.1, ht.2]
  dsimp only
  have heq : 1 - (∑ x ∈ Sᶜ, (x.1.1 : ℝ) / n) = ∑ x ∈ S, (x.1.1 : ℝ) / n := by
    linarith
  by_cases ht : (∑ x ∈ S, (x.1.1 : ℝ) / n) ∈ Set.Ico a b
  · rw [ite_eq_left ht, ite_eq_left (hmem.mp ht), compl_compl, heq]
  · rw [ite_eq_right ht, ite_eq_right (mt hmem.mpr ht)]

lemma model_raw_bound (a b : ℝ) (ha : 1/5 ≤ a) (hb : b < 1/2)
    (hf' : ∀ t ∈ Set.Ico a b, |ψ t| ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k → ∀ᶠ n : ℕ in atTop,
      |modelMeasure κ n (raw ψ a b n)| * (8 * (2 / κ)^8) ≤ ε := by
  let I := Set.Ioc (1-b) (1-a)
  let f := fun t : ℝ => ψ (1-t)
  have hI : ∀ t ∈ I, 1/2 ≤ t ∧ t ≤ 4/5 := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hf : ∀ t ∈ I, |f t| ≤ 1 := by
    intro t ht

    exact hf' _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨k, hk, h⟩ := model_bound_wide I f hI hf hε
  refine ⟨k, hk, fun κ hκ hκk => ?_⟩
  filter_upwards [h κ hκ hκk, eventually_ge_atTop 1] with n hmodel hn
  have heq : modelMeasure κ n (raw ψ a b n) = modelMeasure κ n (mark n I f) := by
    unfold modelMeasure
    refine sum_congr rfl fun p _ => ?_
    rw [raw_compl ψ a b hn p.parts_sum]
  rw [heq]
  exact hmodel

end BoxUnsigned.General
end
end

/-! ## Unsigned -/
section
/- Adapted from Conjectures.TwinPrimes.OddtwinBoxUnsignedSwitch.Body in goldbach-proofs. -/
open scoped Classical
open Finset Filter
noncomputable section
namespace BoxUnsigned.General


open DswCubicOT.RoughDiscrepancy DswCubicOT.Char3ConcreteUnsigned DswCubicOT.Mark
variable (ψ : ℝ → ℝ)

private lemma model_abs {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) {n : ℕ} (hn : 0 < n)
    (g : Multiset ℕ → ℝ) (hg : ∀ m, |g m| ≤ (8 : ℝ)^m.card) :
    |modelMeasure κ n g| ≤ 8 * (2/κ)^8 := by
  refine le_trans (b := modelMeasure κ n (fun m => |g m|)) ?_
    (model_moment hκ hκ1 hn (fun m => ⟨abs_nonneg _, hg m⟩))
  unfold modelMeasure
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  have hp : 0 ≤ lambdaWeight n p := by unfold lambdaWeight; positivity
  rw [abs_mul, abs_of_nonneg hp]

private lemma field_card {F : Type} [Field F] [Fintype F] (h2 : (2:F) ≠ 0) :
    3 ≤ Fintype.card F := by
  have h21 : (2:F) ≠ 1 := by
    intro h
    rw [← one_add_one_eq_two] at h
    exact one_ne_zero (add_left_cancel (h.trans (add_zero (1:F)).symm))
  have hcard : ({(2:F), 1, 0} : Finset F).card = 3 := by simp [h2, h21]
  exact hcard.ge.trans (card_le_univ _)

theorem body (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (a b : ℝ) (ha : 1/5 ≤ a) (hb0 : 0 ≤ b) (hb : b < 1/2)
    (hf : ∀ t ∈ Set.Ico a b, |ψ t| ≤ 1)
    (g : ℝ → ℕ → Multiset ℕ → ℝ)
    (hg : ∀ κ n m, |g κ n m| ≤ (8 : ℝ)^m.card) :
    ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n : ℕ in atTop, ∀ (s : Fˣ) (h : Polynomial F), good n s h →
        |emp κ n s h (raw ψ a b n) (g κ n)| ≤ ε := by
  intro ε hε
  have hε2 : 0 < ε/2 := half_pos hε
  obtain ⟨k₁, hk₁, hdisc⟩ :=
    vanish (F := F) (field_card h2) hb0 hb zero_le_one (phi ψ a b) (phi_bound ψ hf)
      g hg (@model_moment) (ε/2) hε2
  obtain ⟨k₂, hk₂, hmodel⟩ := model_raw_bound ψ a b ha hb hf hε2
  refine ⟨min (min k₁ k₂) (1/2), lt_min (lt_min hk₁ hk₂) (by norm_num), fun κ hκ hκk => ?_⟩
  have hκ1 : κ < 1 := lt_of_le_of_lt (hκk.trans (min_le_right _ _)) (by norm_num)
  have hk' := hκk.trans (min_le_left _ _)
  filter_upwards [hdisc κ hκ (hk'.trans (min_le_left _ _)),
    hmodel κ hκ (hk'.trans (min_le_right _ _)), eventually_ge_atTop 1] with n hd hm hn
  intro s h hh
  have h₁ := hd s h ((good_iff n s h).mp hh)
  dsimp only [directedRoughDiscrepancy] at h₁
  rw [← raw_eq ψ a b n] at h₁
  have h₂ : |modelMeasure κ n (raw ψ a b n) * modelMeasure κ n (g κ n)| ≤ ε/2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (model_abs hκ hκ1 hn (g κ n) (hg κ n))
      (abs_nonneg _)).trans hm
  rw [emp_eq]
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2]

end BoxUnsigned.General
end
end

/-! ## Parity -/
section
/- Adapted from Conjectures.TwinPrimes.OddtwinHatSquareTransfer in goldbach-proofs. -/
open scoped Classical
open Finset Filter Hat
noncomputable section
namespace DswMarks


open EightSecondProof
variable {i j : ℕ}

def flipSign (i a n : ℕ) (m : Multiset ℕ) := (-1:ℝ)^m.card * plain i a 0 n m

lemma flipSign_eq (i a n : ℕ) :
    flipSign i a n = BoxUnsigned.General.raw (hat i a) (bot i) (top i) n := by
  funext m
  rw [flipSign,plain,mul_sum,BoxUnsigned.General.raw]
  refine sum_congr rfl fun S _ => ?_
  dsimp only
  change _ = if mass n m S ∈ Set.Ico (bot i) (top i) then
    hat i a (mass n m S) * (-1:ℝ)^S.card else 0
  have hdec : mass n m S ∈ Set.Ico (bot i) (top i) ↔ mass n m S ∈ box i := Iff.rfl
  rw [if_congr hdec rfl rfl]
  have h0 : ∀ x ∈ S, (0:ℝ) ≤ (x.1.1:ℝ)/n := fun _ _ => by positivity
  by_cases hs : mass n m S ∈ box i
  · rw [ite_eq_left ⟨h0,hs⟩,ite_eq_left hs,mul_left_comm,← pow_add]
    have ht := card_add_card_compl S
    rw [Fintype.card_coe,card_mLabels] at ht
    rw [show m.card + Sᶜ.card = S.card + 2*Sᶜ.card by omega,pow_add,pow_mul]
    norm_num
  · rw [ite_eq_right (show ¬ (_ ∧ mass n m S ∈ box i) from fun h => hs h.2),
      ite_eq_right hs,mul_zero]

lemma flipSign_vanish {F : Type} [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (h : Territory i j) (a b : ℕ) (c : ℝ) :
    Vanish (F:=F) (fun κ n s H => emp κ n s H (flipSign i a n) (plain j b c n)) := by
  have ha : 1/5 ≤ bot i := by
    have hi : (2816:ℝ) ≤ i := by exact_mod_cast h.i1
    unfold bot
    linarith only [hi]
  have hb : top i < 1/2 := by
    have hi : (i:ℝ) ≤ 3272 := by exact_mod_cast h.i2
    unfold top
    linarith only [hi]
  simp_rw [flipSign_eq]
  exact BoxUnsigned.General.body (hat i a) F h2 _ _ ha (by unfold top; positivity) hb
    (fun _ ht => hat_bound i a ht) (fun _ => plain j b c)
    (fun _ n m => (plain_bound _ _ _ _ _).trans
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _))

def twice (i j a n : ℕ) (m : Multiset ℕ) :=
  if (∀ x ∈ m, low j ≤ (x:ℝ)/n) ∧ Odd m.card then 2*plain i a 0 n m else 0

def rest (i j a n : ℕ) (m : Multiset ℕ) :=
  plain i a 0 n m - flipSign i a n m - twice i j a n m

lemma rest_zero (i j a n : ℕ) (m : Multiset ℕ)
    (hm : ∀ x ∈ m, low j ≤ (x:ℝ)/n) : rest i j a n m = 0 := by
  rw [rest,flipSign,twice]
  rcases Nat.even_or_odd m.card with he|ho
  · rw [ite_eq_right (by exact fun h => (Nat.not_odd_iff_even.mpr he) h.2),he.neg_one_pow]
    ring
  · rw [ite_eq_left ⟨hm,ho⟩,ho.neg_one_pow]
    ring

lemma rest_bd (i j a n : ℕ) (m : Multiset ℕ) :
    |rest i j a n m| ≤ 6*(8:ℝ)^m.card := by
  have hp : |plain i a 0 n m| ≤ (8:ℝ)^m.card :=
    (plain_bound _ _ _ _ _).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  have ht : |twice i j a n m| ≤ 2*(8:ℝ)^m.card := by
    unfold twice
    split
    · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact mul_le_mul_of_nonneg_left hp (by norm_num)
    · rw [abs_zero]
      positivity
  have hf : |flipSign i a n m| ≤ (8:ℝ)^m.card := by
    rw [flipSign,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact hp
  unfold rest
  exact (abs_sub _ _).trans (by
    linarith only [ht,hf,hp,abs_sub (plain i a 0 n m) (flipSign i a n m),
      abs_nonneg (plain i a 0 n m)])

end DswMarks
end
end

/-! ## Gate -/
section
/- Adapted from Conjectures.TwinPrimes.OddtwinHatSquareTransfer in goldbach-proofs. -/
open scoped Classical
open Finset Filter Hat
noncomputable section
namespace DswMarks


variable {F : Type} [Field F] [Fintype F]

omit [Fintype F] in
theorem van_sub {f g : ℝ → ℕ → Fˣ → Polynomial F → ℝ}
    (hf : Vanish f) (hg : Vanish g) : Vanish (fun κ n s h => f κ n s h - g κ n s h) := by
  simpa only [neg_one_mul,← sub_eq_add_neg] using van_add hf (van_mul (-1) hg)

omit [Fintype F] in
theorem van_congr {f g : ℝ → ℕ → Fˣ → Polynomial F → ℝ}
    (hf : Vanish f) (he : ∀ κ n s h, f κ n s h = g κ n s h) : Vanish g :=
  (show f = g from funext fun κ => funext fun n => funext fun s => funext (he κ n s)) ▸ hf

lemma emp_mul (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (c : ℝ) (f g : Multiset ℕ → ℝ) :
    emp κ n s h (fun m => c * f m) g = c * emp κ n s h f g := by
  unfold emp
  rw [mul_left_comm c]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  dsimp only
  rw [mul_ite,mul_zero,mul_assoc]

lemma sum_enc {p : ℕ} [CharP F p] (hp : 3 ≤ p) (n : ℕ) (x : Fin n → F) :
    (typ (enc n x)).sum = n := by
  let _ := DswLeastPrime.mkOddData3 F p hp
  have he : FqtShort.mon F n = univ.image (enc (F:=F) n) := by
    rw [FqtShort.mon,FqtShort.low,image_image]
    rfl
  have hx : enc n x ∈ FqtShort.mon F n := he ▸ mem_image_of_mem _ (mem_univ x)
  rw [← EightSecondProof.monics_eq_mon hp n] at hx
  obtain ⟨hm,hd⟩ := OddGoldbach.mem_monics.mp hx
  exact (DswLeastPrime.degType_sum hm).trans hd

lemma emp_twice {p : ℕ} [CharP F p] (hp : 3 ≤ p)
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (i j a : ℕ) (g : Multiset ℕ → ℝ) :
    emp κ n s h (twice i j a n) g = 2 * emp κ n s h (base i j a n) g := by
  rw [← emp_mul]
  unfold emp
  congr 1
  refine sum_congr rfl fun x _ => ?_
  dsimp only
  have he : twice i j a n (typ (enc n x)) = 2 * base i j a n (typ (enc n x)) := by
    simp only [twice,base,sum_enc hp n x,true_and,mul_ite,mul_zero]
  rw [he]

lemma rest_vanish (h2 : (2:F) ≠ 0) {i j : ℕ} (h : Territory i j)
    (a b : ℕ) (c : ℝ) :
    Vanish (F:=F) (fun κ n s H =>
      emp κ n s H (rest i j a n) (plain j b c n)) := by
  have hj := low_eq (h.j2.trans (by decide : 2954 ≤ 3272))
  have hd : 0 < low j := lt_of_lt_of_le (by norm_num) h.bounds.xmin
  have hl : low j < bot j := by
    have ht : (2503:ℝ) ≤ j := by exact_mod_cast h.j1
    unfold bot
    unfold top HatDensity.slack at hj
    linarith only [ht,hj]
  have he : low j + 2*top j < 1 := by rw [hj]; unfold HatDensity.slack; linarith
  have ht : bot j < top j := by unfold bot top; linarith
  simp_rw [simple_eq]
  exact peel F h2 _ _ _ hd hl ht he _ _ (simple_valid _ _ _) (rest_zero i j a)
    (.inr ⟨rest_bd i j a,@simple_bound j b c⟩)

end DswMarks
end
end

/-! ## Reduce -/
section
/- Adapted from Conjectures.TwinPrimes.OddtwinHatSquareTransfer in goldbach-proofs. -/
open scoped Classical
open Finset Filter Hat
noncomputable section
namespace DswMarks


open HatDensity
variable {F : Type} [Field F] [Fintype F] {p : ℕ} [CharP F p] {i j : ℕ}

lemma twice_replace (hp : 3 ≤ p) (h2 : (2:F) ≠ 0)
    (h : Territory i j) (a b : ℕ) (c : ℝ) :
    Vanish (F:=F) (fun κ n s H =>
      emp κ n s H (plain i a 0 n) (plain j b c n) -
      2 * emp κ n s H (base i j a n) (plain j b c n)) := by
  apply van_congr (van_add (rest_vanish h2 h a b c) (flipSign_vanish h2 h a b c))
  intro κ n s H
  unfold rest
  rw [emp_sub,emp_sub,emp_twice hp]
  ring

theorem reduce_prime (hp : 3 ≤ p) (h2 : (2:F) ≠ 0)
    (h : Territory i j) (a b : ℕ) :
    Vanish (F:=F) (fun κ n s H =>
      emp κ n s H (plain i a 0 n) (plain j b (low i) n) -
      emp κ n s H (plain i a 0 n) (plain j b (cut j) n)) := by
  apply van_congr (van_add (van_sub (twice_replace hp h2 h a b (low i))
    (twice_replace hp h2 h a b (cut j))) (van_mul 2 (delta_vanish hp h2 h.bounds a b)))
  intro κ n s H
  unfold delta
  rw [emp_sub_right]
  ring

lemma low_pos {k : ℕ} (hk : k ≤ 3272) : 0 < low k := by
  have h : (k:ℝ) ≤ 3272 := by exact_mod_cast hk
  rw [low_eq hk]
  unfold top slack
  linarith

lemma low_lt {k : ℕ} (hk : k ≤ 3272) (hl : 2400 ≤ k) : low k < (k:ℝ)/7200 := by
  have h : (2400:ℝ) ≤ k := by exact_mod_cast hl
  rw [low_eq hk]
  unfold top slack
  linarith

lemma low_fit {k : ℕ} (hk : k ≤ 3272) :
    low k + 2*(((k:ℝ)+1)/7200) < 1 := by
  rw [low_eq hk]
  unfold top slack
  linarith
lemma plain_eight (i a : ℕ) (cut : ℝ) (n : ℕ) (m : Multiset ℕ) :
    |plain i a cut n m| ≤ (8:ℝ)^m.card :=
  (plain_bound i a cut n m).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)

lemma piece_eight (j b : ℕ) (cut h k gap : ℝ) (hg : 0 < gap)
    (n : ℕ) (m : Multiset ℕ) :
    |piece j b cut h k gap n m| ≤ (8:ℝ)^m.card := by
  rw [piece_eq j b cut h k gap hg, ← Z_clip_eq _ ((8:ℝ)^m.card) n m le_rfl]
  exact clipped_bound j b cut h k gap hg _ n m
variable (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
include h2

lemma peel_plain (i j a b : ℕ) (cut d : ℝ) (hd : 0 < d)
    (hl : d < (j:ℝ)/7200) (he : d + 2*(((j:ℝ)+1)/7200) < 1)
    (f : ℕ → Multiset ℕ → ℝ)
    (hf : ∀ (n : ℕ) (m : Multiset ℕ), (∀ x ∈ m, d ≤ (x:ℝ)/n) → plain i a 0 n m = f n m)
    (hb : ∀ n m, |f n m| ≤ (8:ℝ)^m.card) :
    Vanish (F:=F) (fun κ n s h =>
      emp κ n s h (fun x => plain i a 0 n x - f n x) (plain j b cut n)) := by
  simp_rw [simple_eq j b cut]
  refine peel F h2 d _ _ hd hl (by linarith) he (fun n x => plain i a 0 n x - f n x)
    (simple j b cut) (simple_valid j b cut) (fun n m hm => sub_eq_zero.mpr (hf n m hm)) ?_
  refine Or.inr ⟨?_, @simple_bound j b cut⟩
  intro n m
  have hpos : 0 ≤ (8:ℝ)^m.card := by positivity
  refine (abs_sub _ _).trans ?_
  linarith only [plain_eight i a 0 n m, hb n m, hpos]

theorem low_replace (i j a b : ℕ) (c : ℝ) (hj : 2400 ≤ j) (hj' : j ≤ 3272) :
    Vanish (F:=F) (fun κ n s H =>
      emp κ n s H (plain i a 0 n) (plain j b c n) -
      emp κ n s H (plain i a (low j) n) (plain j b c n)) := by
  have hh := peel_plain F h2 i j a b c (low j) (low_pos hj') (low_lt hj' hj)
    (low_fit hj') (plain i a (low j)) (plain_zero i a (low j)) (plain_eight i a (low j))
  simp_rw [emp_sub] at hh
  exact hh

theorem start_replace (a b : ℕ) (h : Territory i j) :
    Vanish (F:=F) (fun κ n s H =>
      emp κ n s H (plain i a 0 n) (plain j b 0 n) -
      emp κ n s H (plain i a 0 n) (plain j b (low i) n)) := by
  have hi := h.i2
  have hh := van_flip F h2
    (fun n m => plain j b 0 n m - plain j b (low i) n m) (plain i a 0)
    (peel_plain F h2 j i b a 0 (low i) (low_pos hi) (low_lt hi (le_trans (by decide) h.i1))
      (low_fit hi) (plain j b (low i)) (plain_zero j b (low i)) (plain_eight j b (low i)))
  simp_rw [emp_sub_right] at hh
  exact hh

end DswMarks
end
end

/-! ## Layers -/
section
/- Adapted from Conjectures.TwinPrimes.OddtwinHatSquareTransfer in goldbach-proofs. -/
open scoped Classical
open Finset Filter Hat
noncomputable section
namespace DswMarks


open EightSecondProof
private lemma p_one (cut h gap : ℝ) (hg : 0 < gap) (hgh : gap ≤ h)
    (hh : h < cut) (n : ℕ) (m : Multiset ℕ) (hm : ∀ x ∈ m, cut ≤ (x:ℝ)/n)
    (U : Finset ↥(mLabels m)) : P h gap n m U = 1 := by
  unfold P
  rw [sum_eq_single (∅ : Finset ↥(mLabels m))]
  · have h1 : 1 ≤ h/gap := (one_le_div hg).mpr hgh
    simp [mass, ramp, max_eq_left (hg.le.trans hgh), min_eq_left h1]
  · intro V _ hV
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hV
    have hmass : (x.1.1:ℝ)/n ≤ mass n m V :=
      single_le_sum (f := fun y : ↥(mLabels m) => (y.1.1:ℝ)/n)
        (fun _ _ => by positivity) hx
    have ht : h ≤ mass n m V := hh.le.trans ((hm _ (chosen_mem x)).trans hmass)
    simp [ramp, max_eq_right (sub_nonpos.mpr ht)]
  · simp

private lemma piece_match (j b : ℕ) (d c h k gap : ℝ) (hg : 0 < gap)
    (hgh : gap ≤ h) (hgk : gap ≤ k) (hh : h < d) (hk : k < d)
    (n : ℕ) (m : Multiset ℕ) (hm : ∀ x ∈ m, d ≤ (x:ℝ)/n) :
    plain j b c n m = piece j b c h k gap n m := by
  unfold plain piece
  refine sum_congr rfl fun U _ => ?_
  rw [p_one d h gap hg hgh hh n m hm U, p_one d k gap hg hgk hk n m hm U,
    mul_one, mul_one]

variable (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
include h2

lemma enter (i j a b : ℕ) (hi : 2400 ≤ i) (hi' : i ≤ 3272) (h k gap : ℝ) (hg : 0 < gap)
    (hgh : gap ≤ h) (hgk : gap ≤ k) (hh : h < low i) (hk : k < low i) :
    Vanish (F:=F) (fun κ n s H =>
      emp κ n s H (plain i a (low j) n) (plain j b (HatDensity.cut j) n) -
      emp κ n s H (plain i a (low j) n) (piece j b (HatDensity.cut j) h k gap n)) := by
  let c := HatDensity.cut j
  let f := fun n x => plain j b c n x - piece j b c h k gap n x
  have he : Vanish (F:=F) (fun κ n s H => emp κ n s H (f n) (plain i a (low j) n)) := by
    simp_rw [simple_eq]
    refine peel F h2 _ _ _ (low_pos hi') (low_lt hi' hi) (by linarith) (low_fit hi')
      f _ (simple_valid _ _ _) ?_ (.inr ⟨?_,@simple_bound i a (low j)⟩)
    · exact fun n m hm => sub_eq_zero.mpr (piece_match j b _ c h k gap hg hgh hgk hh hk n m hm)
    · intro n m
      have hp : 0 ≤ (8:ℝ)^m.card := by positivity
      exact (abs_sub _ _).trans (by linarith only [hp,plain_eight j b c n m,piece_eight j b c h k gap hg n m])
  have hs := van_flip F h2 f (plain i a (low j)) he
  dsimp only [f,c] at hs
  simp_rw [emp_sub_right] at hs
  exact hs

private lemma peel_gate (i j a b : ℕ) (cutX cutY gap h k d : ℝ)
    (hg : 0 < gap) (hh : 0 < h) (hk : 0 < k)
    (hd : 0 < d) (hl : d < (j:ℝ)/7200)
    (he : d + 2*(((j:ℝ)+1)/7200+h+k) < 1) :
    Vanish (F:=F) (fun κ n s H => emp κ n s H
      (fun x => plain i a cutX n x - keep d (plain i a cutX) n x)
      (piece j b cutY h k gap n)) := by
  have hpiece : ∀ n, piece j b cutY h k gap n = Z (mark j b cutY h k gap) n :=
    fun n => funext (piece_eq j b cutY h k gap hg n)
  simp_rw [hpiece]
  refine peel F h2 d _ _ hd hl (by linarith) he
    (fun n x => plain i a cutX n x - keep d (plain i a cutX) n x)
    (mark j b cutY h k gap) (mark_valid j b cutY h k gap hh hk hg) ?_ ?_
  · intro n m hm
    exact sub_eq_zero.mpr (ite_eq_left hm).symm
  · refine Or.inl ⟨?_, @mark_bound j b cutY h k gap hg, clipped_bound j b cutY h k gap hg⟩
    intro n m
    dsimp only [keep]
    split
    · rw [sub_self, abs_zero]
      positivity
    · rw [sub_zero]
      exact (plain_bound i a cutX n m).trans (le_mul_of_one_le_left (by positivity) (by norm_num))


theorem steps (i j a b : ℕ) (hlive : Territory i j) (gap h k d : ℝ) (hg : 0 < gap)
    (hgh : gap ≤ h) (hgk : gap ≤ k) (hh : h < low i) (hk : k < low i)
    (hd : 0 < d) (hl : d < (j:ℝ)/7200) (he : d + 2*(((j:ℝ)+1)/7200+h+k) < 1) :
    Vanish (F:=F) (fun κ n s H =>
      emp κ n s H (plain i a 0 n) (plain j b 0 n) -
      emp κ n s H (keep d (plain i a (low j)) n) (piece j b (HatDensity.cut j) h k gap n)) := by
  have hp : 3 ≤ ringChar F := by
    have hp2 := (CharP.char_is_prime F (ringChar F)).two_le
    have hn : ringChar F ≠ 2 := by
      intro h'
      apply h2
      have heq := CharP.cast_eq_zero F (ringChar F)
      rw [h'] at heq
      simpa using heq
    omega
  have h₀ := start_replace F h2 a b hlive
  have h₁ := reduce_prime hp h2 hlive a b
  have h₂ := low_replace F h2 i j a b (HatDensity.cut j) (le_trans (by decide) hlive.j1)
    (hlive.j2.trans (by decide))
  have h₃ := enter F h2 i j a b (le_trans (by decide) hlive.i1) hlive.i2 h k gap hg hgh hgk hh hk
  have h₄ := peel_gate F h2 i j a b (low j) (HatDensity.cut j) gap h k d hg (hg.trans_le hgh)
    (hg.trans_le hgk) hd hl he
  simp_rw [emp_sub] at h₄
  simpa only [sub_add_sub_cancel] using van_add (van_add (van_add (van_add h₀ h₁) h₂) h₃) h₄

end DswMarks
end
end

/-! ## Average -/
section
/- Adapted from Conjectures.TwinPrimes.OddtwinHatSquareTransfer in goldbach-proofs. -/
open scoped Classical
open Finset Filter Hat
noncomputable section
namespace DswMarks

private lemma average_sub {m : ℕ} (alpha : Fin m → ℝ) (ha : (∑ r, alpha r) = 1)
    (A : ℝ) (B : Fin m → Fin m → ℝ) :
    A - (∑ r, ∑ t, alpha r * alpha t * B r t) =
      ∑ r, ∑ t, alpha r * alpha t * (A - B r t) := by
  have hnorm : (∑ r, ∑ t, alpha r * alpha t * A) = A := by
    simp only [← sum_mul, ← mul_sum, ha, mul_one, one_mul]
  simp only [mul_sub, sum_sub_distrib, hnorm]

private lemma joint_sum {F : Type} [Field F] [Fintype F] {m : ℕ}
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F)
    (f : Fin m → Multiset ℕ → Multiset ℕ → ℝ) :
    joint κ n s h (fun x y => ∑ r, f r x y) = ∑ r, joint κ n s h (f r) := by
  unfold joint
  rw [← mul_sum]
  congr 1
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  dsimp only
  split <;> simp_all

private lemma joint_scale {F : Type} [Field F] [Fintype F]
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F)
    (c : ℝ) (f g : Multiset ℕ → ℝ) :
    joint κ n s h (fun x y => c * (f x * g y)) = c * emp κ n s h f g := by
  unfold joint emp
  rw [mul_left_comm c]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  dsimp only
  split <;> simp_all

private lemma expansion {F : Type} [Field F] [Fintype F]
    (i j a b : ℕ) (cutX cutY gap : ℝ) {m : ℕ} (height d alpha : Fin m → ℝ)
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) :
    joint κ n s h (signed i j a b cutX cutY gap height d alpha n) =
      ∑ r, ∑ t, alpha r * alpha t *
        emp κ n s h (keep (max (d r) (d t)) (plain i a cutX) n)
          (piece j b cutY (height r) (height t) gap n) := by
  let G (r t : Fin m) (x y : Multiset ℕ) := alpha r * alpha t *
    (keep (max (d r) (d t)) (plain i a cutX) n x * piece j b cutY (height r) (height t) gap n y)
  have heq : signed i j a b cutX cutY gap height d alpha n =
      fun x y => ∑ r, ∑ t, G r t x y := by
    funext x y
    exact signed_eq i j a b cutX cutY gap height d alpha n x y
  rw [heq, joint_sum κ n s h (fun r x y => ∑ t, G r t x y)]
  refine sum_congr rfl fun r _ => ?_
  rw [joint_sum κ n s h (G r)]
  refine sum_congr rfl fun t _ => ?_
  exact joint_scale κ n s h (alpha r * alpha t) _ _

lemma sum_steps (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (i j a b : ℕ) (hlive : Territory i j) (gap : ℝ) {m : ℕ} (height d alpha : Fin m → ℝ)
    (hg : 0 < gap)
    (hheight : ∀ r, gap ≤ height r ∧ height r < low i)
    (ha : (∑ r, alpha r) = 1)
    (hd : ∀ r t, 0 < max (d r) (d t) ∧ max (d r) (d t) < (j:ℝ)/7200 ∧
      max (d r) (d t) + 2*(((j:ℝ)+1)/7200+height r+height t) < 1) :
    Vanish (F:=F) (fun κ n s h =>
      emp κ n s h (plain i a 0 n) (plain j b 0 n) -
        joint κ n s h (signed i j a b (low j) (HatDensity.cut j) gap height d alpha n)) := by
  let B (r t : Fin m) (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) :=
    emp κ n s h (keep (max (d r) (d t)) (plain i a (low j)) n)
      (piece j b (HatDensity.cut j) (height r) (height t) gap n)
  let E (r t : Fin m) (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) :=
    alpha r * alpha t * (emp κ n s h (plain i a 0 n) (plain j b 0 n) - B r t κ n s h)
  have hev (r t : Fin m) : Vanish (E r t) :=
    van_mul (alpha r * alpha t)
      (steps F h2 i j a b hlive gap (height r) (height t) (max (d r) (d t))
        hg (hheight r).1 (hheight t).1 (hheight r).2 (hheight t).2
        (hd r t).1 (hd r t).2.1 (hd r t).2.2)
  have hs := van_sum (F:=F) (fun r κ n s h => ∑ t, E r t κ n s h)
    (fun r => van_sum (E r) (hev r))
  have heq : (fun κ n (s : Fˣ) h => emp κ n s h (plain i a 0 n) (plain j b 0 n) -
      joint κ n s h (signed i j a b (low j) (HatDensity.cut j) gap height d alpha n)) =
      fun κ n s h => ∑ r, ∑ t, E r t κ n s h := by
    funext κ n s h
    rw [expansion]
    exact average_sub alpha ha _ (fun r t => B r t κ n s h)
  rw [heq]
  exact hs

end DswMarks
end
end
