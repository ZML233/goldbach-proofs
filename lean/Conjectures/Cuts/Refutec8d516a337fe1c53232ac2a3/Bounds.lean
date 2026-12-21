import Mathlib

/- SPDX-License-Identifier: Apache-2.0

The ordinal bound in the branching construction. At a position of
uncountable cofinality, stop if a reserved letter occurs unboundedly, or
if stops after one decoding have already occurred unboundedly. Express
the latter condition by finite iterations of taking limit points.
-/

open Set Filter Function Ordinal Cardinal
open scoped Classical Ordinal Cardinal
noncomputable section
namespace BranchSpace

abbrev O := Ordinal.{0}
abbrev W : O := ω₁
abbrev topO : O := ω_ (1 + 1)

def Long (a : O) : Prop := ℵ₀ < a.cof

theorem cofW : W.cof = ℵ_ 1 := by
  rw [show W = (ℵ_ (1 : O)).ord from (ord_aleph _).symm]
  exact isRegular_aleph_one.cof_ord

theorem cofTop : topO.cof = ℵ_ (1+1) := by
  rw [show topO = (ℵ_ (1+1 : O)).ord from (ord_aleph _).symm]
  exact (isRegular_aleph_add_one _).cof_ord

theorem longW : Long W := by rw [Long, cofW]; exact aleph0_lt_aleph_one

theorem longTop : Long topO := by
  rw [Long, cofTop, ← succ_aleph]
  exact aleph0_lt_aleph_one.trans (Order.lt_succ _)

theorem Long.lim {a : O} (h : Long a) : Order.IsSuccLimit a :=
  one_lt_cof_iff.mp (one_lt_aleph0.trans h)

theorem Long.pos {a : O} (h : Long a) : 0 < a :=
  cof_pos.mp (lt_trans Cardinal.aleph0_pos h)

theorem not_long_zero : ¬ Long 0 := by simp [Long]
theorem not_long_succ (a : O) : ¬ Long (a+1) := by simp [Long]

theorem long_add (a : O) {b : O} (hb : b ≠ 0) : Long (a + b) ↔ Long b := by
  simp only [Long, cof_add a hb]

theorem belowTop {a : O} : a < topO ↔ a.card ≤ ℵ_ 1 := by
  rw [card_le_iff, succ_aleph, ord_aleph]

theorem belowW {a : O} : a < W ↔ a.card ≤ ℵ₀ := by
  rw [card_le_iff, succ_aleph0, ord_aleph]

theorem Long.eq {a : O} (h : Long a) (ha : a < topO) : a.cof = ℵ_ 1 := by
  exact le_antisymm ((cof_le_card _).trans (belowTop.mp ha))
    (by rw [← succ_aleph0]; exact Order.succ_le_iff.mpr h)

theorem add_below {a b : O} (ha : a < topO) (hb : b < topO) : a+b < topO := by
  rw [belowTop, card_add]
  exact (add_le_add (belowTop.mp ha) (belowTop.mp hb)).trans
    (le_of_eq (Cardinal.add_eq_self aleph0_lt_aleph_one.le))

theorem succ_below {a : O} (ha : a < topO) : a+1 < topO :=
  longTop.lim.succ_lt ha

theorem sup_below {a b : O} (h : a.card < b.cof) {f : Iio a → O}
    (hf : ∀ i, f i < b) : (⨆ i, f i) < b := by
  apply Ordinal.lift_iSup_lt_of_lt_cof _ hf
  rw [Ordinal.cardinalMk_Iio, ← lift_cof]
  simpa only [Cardinal.lift_zero, Cardinal.lift_lift, Cardinal.lift_id] using (Cardinal.lift_lt.2 h : Cardinal.lift.{1} a.card < Cardinal.lift.{1} b.cof)

def Frequent (a : O) (P : O → Prop) : Prop :=
  ∀ i < a, ∃ j, i < j ∧ j < a ∧ P j

theorem Frequent.mono {a : O} {P Q : O → Prop} (h : Frequent a P)
    (h' : ∀ j < a, P j → Q j) : Frequent a Q := by
  intro i hi
  obtain ⟨j,hj,hja,hP⟩ := h i hi
  exact ⟨j,hj,hja,h' j hja hP⟩

theorem freq_congr {a : O} {P Q : O → Prop}
    (h : ∀ j < a, P j ↔ Q j) : Frequent a P ↔ Frequent a Q :=
  ⟨fun f => f.mono fun j hj => (h j hj).mp, fun f => f.mono fun j hj => (h j hj).mpr⟩

theorem freq_shift {a b : O} (hb : b ≠ 0) {P Q : O → Prop}
    (h : ∀ j, 0 < j → j < b → (P (a+j) ↔ Q j)) :
    Frequent (a+b) P ↔ Frequent b Q := by
  constructor
  · intro f i hi
    obtain ⟨j,hj,hja,hP⟩ := f _ ((add_lt_add_iff_left a).mpr hi)
    have h' : a ≤ j := (le_self_add).trans hj.le
    obtain ⟨k,rfl⟩ := show ∃ k, j = a+k from ⟨j-a,(Ordinal.add_sub_cancel_of_le h').symm⟩
    have hi' := (add_lt_add_iff_left a).mp hj
    have hk := (add_lt_add_iff_left a).mp hja
    exact ⟨k,hi',hk,(h k (lt_of_le_of_lt bot_le hi') hk).mp hP⟩
  · intro f i hi
    have hz : a < a+b := lt_add_of_pos_right _ (pos_of_ne_zero hb)
    have hmax := max_lt hi hz
    let j := max i a - a
    have he : a+j = max i a := Ordinal.add_sub_cancel_of_le (le_max_right i a)
    obtain ⟨k,hjk,hkb,hQ⟩ := f j ((add_lt_add_iff_left a).mp (he ▸ hmax : a+j < a+b))
    exact ⟨a+k, (show i ≤ a+j by rw [he]; exact le_max_left _ _).trans_lt
      ((add_lt_add_iff_left a).mpr hjk), (add_lt_add_iff_left a).mpr hkb,
      (h k (lt_of_le_of_lt bot_le hjk) hkb).mpr hQ⟩

theorem Frequent.limits {P : O → Prop} (h : Frequent topO P) :
    Frequent topO (fun i => Long i ∧ Frequent i P) := by
  intro b hb
  let T := {a : O // b < a ∧ a < topO ∧ P a}
  have step (i : Iio W) (f : Iio i.val → T) :
      ∃ a : T, ∀ j, (f j).val < a.val := by
    have hsup : (⨆ j, (f j).val) < topO := by
      apply sup_below _ (fun j => (f j).property.2.1)
      rw [cofTop, ← succ_aleph]
      exact (belowW.mp i.property).trans_lt
        (aleph0_lt_aleph_one.trans (Order.lt_succ _))
    obtain ⟨k,hk,hk',hp⟩ := h _ (max_lt hb hsup)
    exact ⟨⟨k,(le_max_left _ _).trans_lt hk,hk',hp⟩,fun j =>
      (Ordinal.le_iSup (fun l => (f l).val) j).trans_lt ((le_max_right _ _).trans_lt hk)⟩
  let S := fun (i : Iio W) (g : ∀ j : Iio W, j < i → T) =>
    (step i (fun j => g ⟨_, lt_trans (mem_Iio.mp j.property) (mem_Iio.mp i.property)⟩ j.property)).choose
  let a : Iio W → T := wellFounded_lt.fix S
  have strict : StrictMono (fun i => (a i).val) := by
    intro i j hij
    change (a i).val < (wellFounded_lt.fix S j).val
    rw [WellFounded.fix_eq]
    exact (step j (fun k => a ⟨_,lt_trans (mem_Iio.mp k.property) (mem_Iio.mp j.property)⟩)).choose_spec ⟨i.val,hij⟩
  let c := ⨆ i, (a i).val
  have hc : c < topO := by
    apply sup_below _ (fun i => (a i).property.2.1)
    rw [cofTop, ← succ_aleph, card_omega]
    exact Order.lt_succ _
  have hc' : Long c := by
    rw [Long, show c.cof = W.cof from cof_iSup_Iio strict longW.lim.isSuccPrelimit, cofW]
    exact aleph0_lt_aleph_one
  let z : Iio W := ⟨0,longW.pos⟩
  refine ⟨c, (a z).property.1.trans_le (Ordinal.le_iSup _ z),hc,hc', ?_⟩
  intro i hi
  obtain ⟨j,hj⟩ := Ordinal.lt_iSup_iff.mp hi
  let k : Iio W := ⟨j.val+1,longW.lim.succ_lt j.property⟩
  exact ⟨(a j).val,hj,(strict (show j < k from Order.lt_succ j.val)).trans_le
    (Ordinal.le_iSup _ k),(a j).property.2.2⟩


theorem Frequent.constant {P : O → Prop} (h : Frequent topO P) (f : O → ℕ) :
    ∃ n, Frequent topO (fun i => P i ∧ f i = n) := by
  by_contra! H
  have B (n : ℕ) : ∃ a, a < topO ∧ ∀ i < topO, P i → f i = n → i ≤ a := by
    have hn := H n
    unfold Frequent at hn
    push Not at hn
    obtain ⟨i,hi,hn'⟩ := hn
    refine ⟨i,hi,fun j hj hp he => le_of_not_gt fun hij => ?_⟩
    exact hn' _ hij hj hp he
  choose a ha ha' using B
  have hs : (⨆ i, a i) < topO := Ordinal.iSup_lt_of_lt_cof
    (by rw [Cardinal.mk_nat]; exact longTop) ha
  obtain ⟨i,hi,hj,hp⟩ := h _ hs
  exact hi.not_ge ((ha' (f i) i hj hp rfl).trans (Ordinal.le_iSup _ (f i)))

def code (j n : ℕ) := 2 * Nat.pair j n + 1
def decode (n : ℕ) := (Nat.unpair (n/2)).2
def tag (n : ℕ) := (Nat.unpair (n/2)).1

theorem decode_code (j n : ℕ) : decode (code j n) = n := by
  simp only [decode, code, show (2 * Nat.pair j n + 1) / 2 = Nat.pair j n by omega,
    Nat.unpair_pair]

theorem tag_code (j n : ℕ) : tag (code j n) = j := by
  simp only [tag, code, show (2 * Nat.pair j n + 1) / 2 = Nat.pair j n by omega,
    Nat.unpair_pair]

theorem code_odd (j n : ℕ) : code j n % 2 = 1 := by unfold code; omega

theorem code_rec {n : ℕ} (h : n % 2 = 1) : code (tag n) (decode n) = n := by
  rw [code, tag, decode, Nat.pair_unpair]
  omega

theorem decode_lt {n : ℕ} (h : 0 < n) : decode n < n :=
  lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)

def stage : ℕ → (O → ℕ) → O → Prop
  | 0, f, a => Long a ∧ Frequent a (fun i => Long i ∧ f i % 2 = 0)
  | n+1, f, a => Long a ∧ Frequent a (stage n (decode ∘ f))

def Stop (f : O → ℕ) (a : O) := ∃ n, stage n f a

theorem stage_long {f : O → ℕ} {n : ℕ} {a : O} (h : stage n f a) : Long a := by
  cases n <;> rw [stage] at h <;> exact h.1

theorem Stop.is_long {f : O → ℕ} {a : O} (h : Stop f a) : Long a :=
  h.elim fun _ => stage_long

theorem stage_congr {f g : O → ℕ} {a : O} (h : ∀ i < a, Long i → f i = g i)
    (n : ℕ) : stage n f a ↔ stage n g a := by
  induction n generalizing f g a with
  | zero =>
    rw [stage,stage]
    exact and_congr_right fun _ => freq_congr fun i hi =>
      and_congr_right fun hl => by rw [h i hi hl]
  | succ n ih =>
    rw [stage,stage]
    exact and_congr_right fun _ => freq_congr fun i hi =>
      ih fun j hj hl => congrArg decode (h j (hj.trans hi) hl)

theorem stop_congr {f g : O → ℕ} {a : O} (h : ∀ i < a, Long i → f i = g i) :
    Stop f a ↔ Stop g a := exists_congr (stage_congr h)

theorem stage_shift {f g : O → ℕ} {a b : O} (hb : b ≠ 0)
    (h : ∀ i < b, Long i → f (a+i) = g i) (n : ℕ) :
    stage n f (a+b) ↔ stage n g b := by
  induction n generalizing f g b with
  | zero =>
    rw [stage,stage]
    refine and_congr (long_add _ hb) (freq_shift hb fun i h0 hi => ?_)
    rw [long_add _ h0.ne']
    exact and_congr_right fun hl => by rw [h i hi hl]
  | succ n ih =>
    rw [stage,stage]
    refine and_congr (long_add _ hb) (freq_shift hb fun i h0 hi => ?_)
    exact ih h0.ne' fun j hj hl => congrArg decode (h j (hj.trans hi) hl)

theorem stop_shift {f g : O → ℕ} {a b : O} (hb : b ≠ 0)
    (h : ∀ i < b, Long i → f (a+i) = g i) :
    Stop f (a+b) ↔ Stop g b := exists_congr (stage_shift hb h)

theorem stop_code {f g : O → ℕ} {a b : O} (hb : b ≠ 0)
    (h : ∀ i < b, Long i → ∃ j, f (a+i) = code j (g i))
    (no : ∀ i < b, ¬Stop g i) : ¬Stop f (a+b) := by
  rintro ⟨n,hn⟩
  rw [stage_shift (g := fun i => f (a+i)) hb (fun _ _ _ => rfl)] at hn
  cases n with
  | zero =>
    rw [stage] at hn
    obtain ⟨i,_,hi,hl,he⟩ := hn.2 _ hn.1.pos
    obtain ⟨j,hj⟩ := h _ hi hl
    simp only [hj, code_odd] at he
    contradiction
  | succ n =>
    rw [stage] at hn
    obtain ⟨i,_,hi,hs⟩ := hn.2 _ hn.1.pos
    refine no i hi ⟨n,(stage_congr (g := g) ?_ n).mp hs⟩
    intro j hj hl
    obtain ⟨k,hk⟩ := h _ (hj.trans hi) hl
    exact (congrArg decode hk).trans (decode_code k (g j))

theorem eventual_stop {f : O → ℕ} {n : ℕ}
    (h : Frequent topO (fun i => Long i ∧ f i = n)) :
    Frequent topO (Stop f) := by
  suffices ∃ k, Frequent topO (stage k f) by
    obtain ⟨k,hk⟩ := this
    exact hk.mono fun _ _ hs => ⟨_,hs⟩
  induction n using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    by_cases hz : n = 0
    · exact ⟨0,(h.mono (Q := fun i => Long i ∧ f i % 2 = 0)
        fun i _ h' => ⟨h'.1,by rw [h'.2,hz]⟩).limits⟩
    obtain ⟨k,hk⟩ := ih (decode n) (decode_lt (Nat.pos_of_ne_zero hz))
      (f := decode ∘ f) (h.mono fun _ _ hp => ⟨hp.1,congrArg decode hp.2⟩)
    exact ⟨k+1,hk.limits⟩

theorem stop_bound {f : O → ℕ} {a : O} (good : ∀ i < a, ¬Stop f i) : a < topO := by
  have hu : Frequent topO (fun _ => True) :=
    fun i hi => ⟨i+1, Order.lt_succ _, succ_below hi, trivial⟩
  obtain ⟨_,h⟩ := (hu.limits.mono (Q := Long) fun _ _ hc => hc.1).constant f
  obtain ⟨i,_,hi,hs⟩ := eventual_stop h 0 longTop.pos
  exact lt_of_not_ge fun he => good i (hi.trans_le he) hs

end BranchSpace
