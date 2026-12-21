import Conjectures.TwinPrimes.OddtwinLowSquareRemainder.Labels
import Conjectures.TwinPrimes.OddtwinHalfOddPeeling.Model
open Finset OddtwinHalfOddPeelingProof TPLowSq RemainderLift LowSquareSupport
open scoped Classical
namespace HatBox
noncomputable section

abbrev M := Multiset ℕ

def bundle (u v w : M → ℝ) (m : M) :=
  mMark m (fun a b => u a * (tr v b * tr w b))

variable {ι : Type} [DecidableEq ι] [Fintype ι]

lemma small_tr (d : ι → ℕ) (n : ℕ) (v : M → ℝ) (H : ℝ)
    (hv : ∀ m, v m ≠ 0 → (m.sum:ℝ)/n ≤ H) (U : Finset ι) :
    small (fun i => (d i:ℝ)/n) H (fun V => tr v ((V \ U).val.map d)) := by
  let a := fun S : Finset ι => (-1:ℝ)^S.card * v (S.val.map d)
  have he : (fun V => tr v ((V \ U).val.map d)) =
      (fun V => ∑ S ∈ Uᶜ.powerset, if S ⊆ V then a S else 0) := by
    ext V
    rw [tr_as, ← sum_filter]
    have h : Uᶜ.powerset.filter (fun S => S ⊆ V) = (V \ U).powerset := by
      ext S
      rw [mem_filter,mem_powerset,mem_powerset]
      constructor
      · rintro ⟨hs,ht⟩ i hi
        exact mem_sdiff.mpr ⟨ht hi,mem_compl.mp (hs hi)⟩
      · intro hs
        exact ⟨fun i hi => mem_compl.mpr (mem_sdiff.mp (hs hi)).2,
          fun i hi => (mem_sdiff.mp (hs hi)).1⟩
    rw [h]
  rw [he]
  apply sum_small _ _ (fun S V => if S ⊆ V then a S else 0)
  intro S _
  apply basic
  intro hs
  rw [← sum_div, ← Nat.cast_sum]
  exact hv _ (fun h => hs (by simp [a,h]))

lemma bundle_small (d : ι → ℕ) (n : ℕ) (u v w : M → ℝ) (e H : ℝ)
    (hu : ∀ m, u m ≠ 0 → (m.sum:ℝ)/n ≤ e)
    (hv : ∀ m, v m ≠ 0 → (m.sum:ℝ)/n ≤ H)
    (hw : ∀ m, w m ≠ 0 → (m.sum:ℝ)/n ≤ H) :
    small (fun i => (d i:ℝ)/n) (e+(H+H)) (fun V => bundle u v w (V.val.map d)) := by
  let G := fun U V : Finset ι =>
    (if U ⊆ V then u (U.val.map d) else 0) *
      (tr v ((V \ U).val.map d) * tr w ((V \ U).val.map d))
  have he : (fun V => bundle u v w (V.val.map d)) = fun V => ∑ U, G U V := by
    ext V
    unfold bundle
    rw [← as_fin]
    simp only [G, ite_mul, zero_mul, ← sum_filter]
    have heq : Finset.univ.filter (fun U : Finset ι => U ⊆ V) = V.powerset := by
      ext; simp
    rw [heq]
  rw [he]
  apply sum_small _ _ G
  intro U _
  have hw0 (i : ι) : 0 ≤ (d i:ℝ)/n := by positivity
  refine prod_small _ hw0 ?_ (prod_small _ hw0 (small_tr d n v H hv U) (small_tr d n w H hw U))
  apply basic
  intro h
  rw [← sum_div, ← Nat.cast_sum]
  exact hu _ h

lemma bundle_high (n : ℕ) (u v w : M → ℝ) (e H : ℝ)
    (hu : ∀ m, u m ≠ 0 → (m.sum:ℝ)/n ≤ e)
    (hv : ∀ m, v m ≠ 0 → (m.sum:ℝ)/n ≤ H)
    (hw : ∀ m, w m ≠ 0 → (m.sum:ℝ)/n ≤ H)
    (m : M) (hm : e+(H+H) < (m.sum:ℝ)/n) :
    tr (bundle u v w) m = 0 := by
  let d := len m
  let U := (univ : Finset ↥(marks m))
  have h : U.val.map d = m := stored m
  have hs : (∑ i ∈ U,(d i:ℝ)/n) = (m.sum:ℝ)/n := by
    rw [← sum_div,← Nat.cast_sum]
    exact congrArg (fun k : Multiset ℕ => (k.sum:ℝ)/n) h
  have hc := LowSquareSupport.cancel _ (bundle_small d n u v w e H hu hv hw) U (hm.trans_eq hs.symm)
  calc
    _ = tr (bundle u v w) (U.val.map d) := by rw [h]
    _ = 0 := by rw [tr_alt, hc, mul_zero]
lemma binomial (s : Finset ι) (a b : ℝ) :
    (∑ t ∈ s.powerset, a^t.card * b^(s.card-t.card)) = (a+b)^s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [sum_powerset_insert hx, card_insert_of_notMem hx, pow_succ, ← ih, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun t ht => ?_
    have hsub := mem_powerset.mp ht
    have hxt : x ∉ t := fun h => hx (hsub h)
    rw [card_insert_of_notMem hxt, Nat.succ_sub_succ_eq_sub,
      show s.card+1-t.card=s.card-t.card+1 by have := card_le_card hsub; omega, pow_succ, pow_succ]
    ring

lemma tr_bd (f : M → ℝ) (a : ℝ) (hf : ∀ m, |f m| ≤ a^m.card) (m : M) :
    |tr f m| ≤ (a+1)^m.card := by
  let d := len m
  let U := (univ : Finset ↥(marks m))
  have h : U.val.map d = m := stored m
  have hc : U.card = m.card := by simpa only [Multiset.card_map,Finset.card_val] using congrArg Multiset.card h
  have he := tr_as d U f
  rw [h] at he
  rw [he, ← hc, ← binomial]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,one_pow,mul_one]
  simpa only [Multiset.card_map, Finset.card_val] using hf (t.val.map d)

lemma bundle_bd (u v w : M → ℝ) (hu : ∀ m, |u m| ≤ 1) (hv : ∀ m, |v m| ≤ 1)
    (hw : ∀ m, |w m| ≤ 1) (m : M) : |tr (bundle u v w) m| ≤ 8^m.card := by
  have ht (f : M → ℝ) (hf : ∀ m, |f m| ≤ 1) (s : M) : |tr f s| ≤ 2^s.card := by
    simpa only [show (1:ℝ)+1 = 2 by norm_num] using tr_bd f 1 (by simpa using hf) s
  have hb (s : M) : |bundle u v w s| ≤ 5^s.card := by
    let d := len s
    let U := (univ : Finset ↥(marks s))
    have h : U.val.map d = s := stored s
    have hc : U.card = s.card := by simpa only [Multiset.card_map,Finset.card_val] using congrArg Multiset.card h
    have he := as_fin d U (fun a b => u a * (tr v b * tr w b))
    rw [h] at he
    unfold bundle
    rw [← he, ← hc, show (5:ℝ) = 1+4 by norm_num, ← binomial]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t ht' => ?_)
    rw [abs_mul,abs_mul]
    refine mul_le_mul ((hu _).trans_eq (one_pow _).symm) ?_ (by positivity) (by positivity)
    refine (mul_le_mul (ht v hv _) (ht w hw _) (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [Multiset.card_map, Finset.card_val, card_sdiff_of_subset (mem_powerset.mp ht'), ← mul_pow]
    norm_num
  exact (tr_bd _ 5 hb m).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
end
end HatBox
