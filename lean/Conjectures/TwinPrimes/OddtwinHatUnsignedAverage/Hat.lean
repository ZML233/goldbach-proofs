import Conjectures.TwinPrimes.OddtwinHatUnsignedAverage.Core
open Finset TPLowSq RemainderLift OddtwinHalfOddPeelingProof
open scoped Classical
namespace HatBox
noncomputable section

def wtMark (j b : ℕ) (cut : ℝ) (n : ℕ) (m : M) : ℝ :=
  if (∀ x∈m,cut ≤ (x:ℝ)/n) ∧ (m.sum:ℝ)/n ∈ Set.Ico ((j:ℝ)/7200) ((j+1:ℝ)/7200)
  then if b=0 then (j:ℝ)+1-7200*((m.sum:ℝ)/n) else 7200*((m.sum:ℝ)/n)-j else 0

def probe (h gap : ℝ) (n : ℕ) (m : M) := min 1 (max (h-(m.sum:ℝ)/n) 0 / gap)

lemma wt_bd (j b : ℕ) (cut : ℝ) (n : ℕ) (m : M) : |wtMark j b cut n m| ≤ 1 := by
  unfold wtMark
  split
  · next h =>
      obtain ⟨ha,hb⟩ := h.2
      split <;> rw [abs_le] <;> constructor <;> linarith
  · norm_num

lemma wt_sup (j b : ℕ) (cut : ℝ) (n : ℕ) (m : M) (hm : wtMark j b cut n m ≠ 0) :
    (m.sum:ℝ)/n ≤ (j+1:ℝ)/7200 := by
  unfold wtMark at hm
  split at hm
  · next h => exact h.2.2.le
  · contradiction

lemma probe_bd (h gap : ℝ) (hg : 0 < gap) (n : ℕ) (m : M) : |probe h gap n m| ≤ 1 := by
  unfold probe
  rw [abs_of_nonneg (by positivity)]
  exact min_le_left _ _

lemma probe_sup {h H : ℝ} (hh : h ≤ H) (gap : ℝ) (n : ℕ) (m : M)
    (hm : probe h gap n m ≠ 0) : (m.sum:ℝ)/n ≤ H := by
  by_contra! h'
  exact hm (by rw [probe,max_eq_right (sub_nonpos.mpr (hh.trans h'.le))]; simp)

variable {ι : Type} [DecidableEq ι] [Fintype ι]

lemma wt_eq (j b : ℕ) (cut : ℝ) (n : ℕ) (d : ι → ℕ) (U : Finset ι) :
    wtMark j b cut n (U.val.map d) =
    let t := ∑ x ∈ U,(d x:ℝ)/n
    if (∀ x ∈ U, cut ≤ (d x:ℝ)/n) ∧ t ∈ Set.Ico ((j:ℝ)/7200) ((j+1:ℝ)/7200)
    then if b=0 then (j:ℝ)+1-7200*t else 7200*t-j else 0 := by
  have he : (∀ x ∈ U.val.map d, cut ≤ (x:ℝ)/n) ↔ (∀ x ∈ U, cut ≤ (d x:ℝ)/n) := by
    simp
  simp only [wtMark,he,← sum_div,← Nat.cast_sum]
  rfl

lemma tr_eq (h gap : ℝ) (n : ℕ) (d : ι → ℕ) (U : Finset ι) :
    tr (probe h gap n) ((univ \ U).val.map d) =
    ∑ V : Finset ι, if Disjoint V U then
      (-1:ℝ)^V.card * min 1 (max (h-∑ x ∈ V,(d x:ℝ)/n) 0 / gap) else 0 := by
  rw [tr_as,← sum_filter]
  have he : univ.filter (fun V => Disjoint V U) = (univ \ U).powerset := by
    ext V
    simp only [mem_filter,mem_univ,true_and,mem_powerset,Finset.disjoint_left]
    exact ⟨fun h x hx => mem_sdiff.mpr ⟨mem_univ x,h hx⟩, fun h x hx => (mem_sdiff.mp (h hx)).2⟩
  rw [he]
  simp only [probe, ← sum_div, ← Nat.cast_sum]
  rfl

lemma bundle_eq (j b : ℕ) (cut gap h k : ℝ) (n : ℕ) (m : M) :
    bundle (wtMark j b cut n) (probe h gap n) (probe k gap n) m =
      ∑ U : Finset ↥(marks m), wtMark j b cut n (U.val.map (len m)) *
        (tr (probe h gap n) ((univ \ U).val.map (len m)) *
          tr (probe k gap n) ((univ \ U).val.map (len m))) := by
  have he := as_fin (len m) univ (fun a z => wtMark j b cut n a *
    (tr (probe h gap n) z * tr (probe k gap n) z))
  rw [stored,show (univ : Finset ↥(marks m)).powerset = univ by ext S; exact iff_of_true (mem_powerset.mpr (subset_univ S)) (mem_univ S)] at he
  exact he.symm

lemma px_bd (j b : ℕ) (cut : ℝ) (n : ℕ) (m : M) :
    |∑ U : Finset ↥(marks m), wtMark j b cut n (U.val.map (len m))| ≤ 2^m.card := by
  have hc := congrArg Multiset.card (stored m)
  simp only [Multiset.card_map,Finset.card_val,card_univ] at hc
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun U _ => wt_bd j b cut n _).trans_eq ?_)
  simp [Fintype.card_finset,hc]

lemma expand {α β : Type} [Fintype α] [Fintype β] (x : ℝ) (u : α → ℝ) (g : β → ℝ)
    (p : α → β → ℝ) :
    x * ∑ a, u a * (∑ r, g r * p a r)^2 =
      ∑ t : β × β, (x * (g t.1 * g t.2)) * ∑ a, u a * (p a t.1 * p a t.2) := by
  simp only [pow_two,Fintype.sum_prod_type,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun a _ => ?_
  ring
end
end HatBox
