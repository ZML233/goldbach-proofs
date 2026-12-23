import Conjectures.TwinPrimes.OddtwinLowUnsignedFourSquare.Mark
import Conjectures.TwinPrimes.OddtwinLowSquareRemainder.Model
import Conjectures.Goldbach.DswResidual.LowUnsignedCountsHSNarrow

-- Copy of OddtwinLowUnsignedCounts.Edge by zcxiaobao; module and space names changed only (HalfSelected to HalfSelectedLow).

namespace LowEdge
open Hat EightSecondProof Finset Filter
open DswCubicOT.WeightedBox (multiMark)
open scoped Classical
noncomputable section

def count (n : ℕ) (m : Multiset ℕ) : ℝ :=
  ∑ S : Finset ↥(mLabels m),
    let t := mass n m S
    if (S.card = 1 ∨ S.card = 2) ∧ t ≤ 1/2 then
      (if t = 1/2 then (1:ℝ)/2 else 1) else 0

def φ (_κ : ℝ) (_n : ℕ) (m : Multiset ℕ) : ℝ :=
  if m.card = 1 ∨ m.card = 2 then (-1:ℝ)^m.card else 0

def edge (κ : ℝ) (n : ℕ) (m : Multiset ℕ) : ℝ :=
  ∑ S : Finset ↥(mLabels m),
    let t := mass n m S
    if (S.card = 1 ∨ S.card = 2) ∧ 1/2 - κ^256 < t ∧ t ≤ 1/2 then
      (if t = 1/2 then (1:ℝ)/2 else 1) else 0

set_option maxRecDepth 8192 in
lemma edge_eq (κ : ℝ) (hk : 0 < κ) (n : ℕ) (m : Multiset ℕ) :
    count n m - multiMark n (1/2 - κ^256) (φ κ n) m = edge κ n m := by
  have hm : multiMark n (1/2 - κ^256) (φ κ n) m =
      ∑ S : Finset ↥(mLabels m),
        if mass n m S ≤ 1/2 - κ^256 then
          (-1:ℝ)^S.card * φ κ n (S.val.map fun x => x.1.1) else 0 := by rfl
  rw [hm,count,edge,← sum_sub_distrib]
  refine sum_congr rfl fun S _ => ?_
  simp only [φ,Multiset.card_map,Finset.card_val]
  by_cases hp : S.card = 1 ∨ S.card = 2
  · by_cases ht : mass n m S ≤ 1/2 - κ^256
    · have hu : mass n m S < 1/2 := ht.trans_lt (sub_lt_self _ (pow_pos hk 256))
      have hs : (-1:ℝ)^S.card * (-1:ℝ)^S.card = 1 := by rw [← mul_pow]; norm_num
      simp only [hp,ht,not_lt.mpr ht,hu.le,hu.ne,hs, true_and, false_and, ite_true, ite_false, sub_self]
    · simp only [hp,ht,lt_of_not_ge ht,true_and,ite_true,ite_false,sub_zero]
  · simp [hp]

lemma edge_bound (κ : ℝ) (n : ℕ) (m : Multiset ℕ) : |edge κ n m| ≤ (2:ℝ)^m.card := by
  unfold edge
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => (1:ℝ)) fun S _ => ?_).trans_eq ?_
  · dsimp only
    split_ifs <;> norm_num
  · rw [sum_const,card_univ,Fintype.card_finset,Fintype.card_coe,card_mLabels,nsmul_eq_mul,mul_one]
    norm_cast

lemma edge_support (κ : ℝ) (n : ℕ) (m : Multiset ℕ) (he : edge κ n m ≠ 0) :
    ∃ U : Finset ↥(mLabels m), 1/2 - κ^256 < mass n m U ∧ mass n m U ≤ 1/2 := by
  by_contra hs
  apply he
  unfold edge
  refine sum_eq_zero fun S _ => ?_
  exact ite_eq_right fun h => hs ⟨S,h.2⟩

def scaled (c : ℝ) (n : ℕ) := HalfSelectedLow.raw (Set.Ico 0 (6/25)) (fun t => (t-c)/(c+1)) n

lemma scale_eq (c : ℝ) (hc : 0 < c) (n : ℕ) (m : Multiset ℕ) :
    RemainderModel.low c n m = (c+1)*scaled c n m := by
  have hl : RemainderModel.low c n m = ∑ S : Finset ↥(mLabels m),
      if mass n m S ∈ Set.Ico (0:ℝ) (6/25) then
        (if mass n m S = 1/2 then (1:ℝ)/2 else 1) * (mass n m S-c) * (-1:ℝ)^Sᶜ.card else 0 := by rfl
  rw [hl,scaled,HalfSelectedLow.raw,mul_sum]
  refine sum_congr rfl fun S _ => ?_
  by_cases ht : mass n m S ∈ Set.Ico (0:ℝ) (6/25)
  · have hn : mass n m S ≠ 1/2 := by linarith only [ht.2]
    rw [ite_eq_left ht,ite_eq_left ht,ite_eq_right hn,one_mul,← mul_assoc,mul_div_cancel₀ _ (by positivity)]
  · simp [ht]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma narrow (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0) (c : ℝ) (hc : 0 < c) :
    Vanish (F:=F) (fun κ n s h => emp κ n s h
      (fun m => count n m - multiMark n (1/2-κ^256) (φ κ n) m) (RemainderModel.low c n)) := by
  have hg : ∀ n m, |scaled c n m| ≤ (2:ℝ)^m.card := by
    refine HalfSelectedLow.raw_bound _ _ ?_
    intro t ht
    rw [abs_div,abs_of_pos (by positivity : 0 < c+1),div_le_iff₀ (by positivity),abs_le]
    constructor <;> linarith only [hc,ht.1,ht.2]
  intro ε hε
  obtain ⟨k,hk,H⟩ := HalfSelectedLow.narrow F h2 edge (scaled c) edge_bound hg edge_support
    (ε/(c+1)) (by positivity)
  refine ⟨k,hk,fun κ hκ hκk => ?_⟩
  filter_upwards [H κ hκ hκk] with n hn
  intro s h hh
  have he : emp κ n s h (fun m => count n m - multiMark n (1/2-κ^256) (φ κ n) m)
      (RemainderModel.low c n) = (c+1)*emp κ n s h (edge κ n) (scaled c n) := by
    unfold emp
    rw [mul_left_comm (c+1)]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    dsimp only
    split
    · rw [edge_eq κ hκ,scale_eq c hc,mul_left_comm]
    · rw [mul_zero]
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < c+1)]
  exact (mul_le_mul_of_nonneg_left (hn s h hh) (by positivity : 0 ≤ c+1)).trans_eq
    (mul_div_cancel₀ _ (by positivity))

end
end LowEdge
