import Conjectures.Goldbach.DswResidual.LowUnsignedCountsCut
import Conjectures.TwinPrimes.OddtwinLowUnsignedCounts.Far
import Conjectures.Goldbach.DswResidual.LowUnsignedCountsEdge

-- Copy of OddtwinLowUnsignedCounts.Join by zcxiaobao; module and space names changed only (HalfSelected to HalfSelectedLow).

namespace LowJoin
open Hat EightSecondProof Finset Filter
open DswCubicOT.WeightedBox (multiMark)
open scoped Classical
noncomputable section

lemma scale_emp {F : Type} [Field F] [Fintype F] (a κ : ℝ) (n : ℕ)
    (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) :
    emp κ n s h f (fun m => a * g m) = a * emp κ n s h f g := by
  unfold emp
  rw [mul_left_comm a]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  dsimp only
  split <;> ring

def lower (φ : ℝ → ℕ → Multiset ℕ → ℝ) (κ : ℝ) (n : ℕ) :=
  multiMark n (1/2-κ^256) (φ κ n)

lemma lower_bound (φ : ℝ → ℕ → Multiset ℕ → ℝ) (hφ : ∀ κ n m, |φ κ n m| ≤ 1)
    (κ : ℝ) (n : ℕ) (m : Multiset ℕ) : |lower φ κ n m| ≤ (2:ℝ)^m.card := by
  change |∑ S : Finset ↥(mLabels m),
    if mass n m S ≤ 1/2-κ^256 then (-1:ℝ)^S.card * φ κ n (S.val.map fun x => x.1.1) else 0| ≤ _
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => (1:ℝ)) fun S _ => ?_).trans_eq ?_
  · split
    · rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      exact hφ κ n _
    · norm_num
  · rw [sum_const,card_univ,Fintype.card_finset,Fintype.card_coe,card_mLabels,nsmul_eq_mul,mul_one]
    norm_cast

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
lemma lower_emp (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (c : ℝ) (hc : 0 < c) (φ : ℝ → ℕ → Multiset ℕ → ℝ)
    (hφ : ∀ κ n m, |φ κ n m| ≤ 1) :
    Vanish (F:=F) (fun κ n s h => emp κ n s h (lower φ κ n) (RemainderModel.low c n)) := by
  let I := Set.Ico (0:ℝ) (6/25)
  let g := fun t : ℝ => (t-c)/(c+1)
  have hg : ∀ t ∈ I, |g t| ≤ 1 := by
    intro t ht
    unfold g
    rw [abs_div,abs_of_pos (by positivity : 0 < c+1),div_le_iff₀ (by positivity),abs_le]
    constructor <;> linarith only [hc,ht.1,ht.2]
  have hcut := SmallCut.cut F h2 I g (fun _ ht => ⟨ht.1,ht.2.le⟩) hg (lower φ) (lower_bound φ hφ)
  have hfar := MovingLow.far F h2 c hc φ hφ
  have hv := Hat.van_add hfar (Hat.van_mul (-(c+1)) hcut)
  intro ε hε
  obtain ⟨k,hk,H⟩ := hv ε hε
  refine ⟨k,hk,fun κ hκ hkκ => ?_⟩
  filter_upwards [H κ hκ hkκ] with n hn s h hh
  have he : MovingLow.restricted c κ n =
      fun m => (c+1)*HalfSelectedLow.restricted I g κ n m := by
    funext m
    unfold MovingLow.restricted HalfSelectedLow.restricted
    rw [LowEdge.scale_eq c hc]
    split <;> simp [LowEdge.scaled,I,g]
  have hu : RemainderModel.low c n = fun m => (c+1)*HalfSelectedLow.raw I g n m :=
    funext (LowEdge.scale_eq c hc n)
  have z := hn s h hh
  change |emp (κ^512) n s h (lower φ κ n) (MovingLow.restricted c κ n) +
    -(c+1) * (emp (κ^512) n s h (lower φ κ n) (HalfSelectedLow.restricted I g κ n) -
      emp κ n s h (lower φ κ n) (HalfSelectedLow.raw I g n))| ≤ ε at z
  rw [he,scale_emp] at z
  rw [hu,scale_emp]
  rw [abs_le] at z ⊢
  constructor <;> linarith only [z]

lemma count_bound (n : ℕ) (m : Multiset ℕ) : |LowEdge.count n m| ≤ (2:ℝ)^m.card := by
  unfold LowEdge.count
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => (1:ℝ)) fun S _ => ?_).trans_eq ?_
  · dsimp only
    split_ifs <;> norm_num
  · rw [sum_const,card_univ,Fintype.card_finset,Fintype.card_coe,card_mLabels,nsmul_eq_mul,mul_one]
    norm_cast

lemma emp_sub {F : Type} [Field F] [Fintype F] (κ : ℝ) (n : ℕ)
    (s : Fˣ) (h : Polynomial F) (f u g : Multiset ℕ → ℝ) :
    emp κ n s h (fun m => f m - u m) g = emp κ n s h f g - emp κ n s h u g := by
  unfold emp
  rw [← mul_sub,← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  dsimp only
  split <;> ring

lemma count_emp (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (c : ℝ) (hc : 0 < c) :
    Vanish (F:=F) (fun κ n s h => emp κ n s h (LowEdge.count n) (RemainderModel.low c n)) := by
  have hφ : ∀ κ n m, |LowEdge.φ κ n m| ≤ 1 := by
    intro κ n m
    unfold LowEdge.φ
    split <;> simp
  have hv := Hat.van_add (LowEdge.narrow F h2 c hc) (lower_emp F h2 c hc LowEdge.φ hφ)
  simp only [emp_sub, lower, sub_add_cancel] at hv
  exact hv

def unitWeight (_ : ℕ) (_ : Multiset ℕ) : ℝ := 1
def emptyWeight (_ : ℝ) (_ : ℕ) (m : Multiset ℕ) : ℝ := if m = 0 then 1 else 0

lemma unit_bound (n : ℕ) (m : Multiset ℕ) : |unitWeight n m| ≤ (2:ℝ)^m.card := by
  rw [unitWeight,abs_one]
  exact one_le_pow₀ (by norm_num)

lemma unit_emp (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (c : ℝ) (hc : 0 < c) :
    Vanish (F:=F) (fun κ n s h => emp κ n s h (unitWeight n) (RemainderModel.low c n)) := by
  have hv := lower_emp F h2 c hc emptyWeight (fun _ _ _ => by unfold emptyWeight; split <;> norm_num)
  intro ε hε
  obtain ⟨k,hk,H⟩ := hv ε hε
  refine ⟨min k (1/2),lt_min hk (by norm_num),fun κ hκ hkκ => ?_⟩
  have hκh : κ ≤ 1/2 := hkκ.trans (min_le_right _ _)
  have h0 : 0 ≤ 1/2-κ^256 := sub_nonneg.mpr
    ((pow_le_of_le_one hκ.le (by linarith : κ ≤ 1) (by decide : (256:ℕ) ≠ 0)).trans hκh)
  filter_upwards [H κ hκ (hkκ.trans (min_le_left _ _))] with n hn
  have hunit : lower emptyWeight κ n = unitWeight n := by
    funext m
    change (∑ S : Finset ↥(mLabels m), if mass n m S ≤ 1/2-κ^256 then
      (-1:ℝ)^S.card * emptyWeight κ n (S.val.map fun x => x.1.1) else 0) = 1
    rw [sum_eq_single (∅ : Finset ↥(mLabels m))]
    · have hm : mass n m ∅ ≤ 1/2-κ^256 := by simpa only [mass, sum_empty] using h0
      rw [ite_eq_left hm]
      simp [emptyWeight]
    · intro S _ hs
      have hne : S.val.map (fun x => x.1.1) ≠ 0 := by
        intro h
        have eq := congrArg Multiset.card h
        simp only [Multiset.card_map,card_val,Multiset.card_zero] at eq
        exact hs (card_eq_zero.mp eq)
      simp [emptyWeight,hne]
    · simp
  rw [hunit] at hn
  exact hn

lemma central (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (c : ℝ) (hc : 0 < c) (T : ℕ → Multiset ℕ → ℝ)
    (hT : ∀ n m, |T n m| ≤ (2:ℝ)^m.card)
    (hv : Vanish (F:=F) (fun κ n s h => emp κ n s h (T n) (RemainderModel.low c n))) :
    Vanish (F:=F) (fun κ n s h => D κ n s h (T n) (RemainderModel.low c n)) := by
  have hv' := Hat.van_flip F h2 _ _ hv
  intro ε hε
  obtain ⟨k₁,hk₁,H₁⟩ := hv _ (half_pos hε)
  obtain ⟨k₂,hk₂,H₂⟩ := hv' _ (half_pos hε)
  obtain ⟨k₃,hk₃,H₃⟩ := MovingLow.model_small c hc T hT _ (half_pos hε)
  refine ⟨min k₁ (min k₂ k₃), lt_min hk₁ (lt_min hk₂ hk₃), fun κ hκ hkκ => ?_⟩
  obtain ⟨ha,hb⟩ := le_min_iff.mp hkκ
  obtain ⟨hb,hd⟩ := le_min_iff.mp hb
  filter_upwards [H₁ κ hκ ha, H₂ κ hκ hb, H₃ κ hκ hd] with n hn₁ hn₂ hn₃ s h hh
  have h₁ := hn₁ s h hh
  have h₂ := hn₂ s h hh
  unfold D dir
  rw [abs_le] at h₁ h₂ hn₃ ⊢
  constructor <;> linarith only [h₁,h₂,hn₃]

def axis (c : ℝ) (n : ℕ) (m : Multiset ℕ) :=
  ∑ S : Finset ↥(mLabels m),
    let t := mass n m S
    if t ∈ ({0} : Set ℝ) then (if t = 1/2 then (1:ℝ)/2 else 1) * (t-c) * (-1:ℝ)^Sᶜ.card else 0

lemma axis_eq {n : ℕ} (hn : 0 < n) (c : ℝ) (m : Multiset ℕ) (hm : ∀ j ∈ m, 0 < j) :
    axis c n m = -c * (-1:ℝ)^m.card := by
  unfold axis
  rw [sum_eq_single (∅ : Finset ↥(mLabels m))]
  · simp [mass,card_mLabels]
  · intro S _ hs
    have hp : 0 < mass n m S := by
      apply sum_pos _ (nonempty_iff_ne_empty.mpr hs)
      intro x _
      obtain ⟨d, hd, hi⟩ := mem_biUnion.mp x.2
      obtain ⟨i, _, he⟩ := mem_image.mp hi
      have hx : 0 < x.1.1 := by
        rw [← he]
        exact hm d (Multiset.mem_toFinset.mp hd)
      exact div_pos (by exact_mod_cast hx) (by exact_mod_cast hn)
    exact if_neg (show mass n m S ∉ ({0} : Set ℝ) from hp.ne')
  · simp

def qwt (n : ℕ) (m : Multiset ℕ) := (2 - (-1:ℝ)^m.card - LowEdge.count n m)/3

set_option maxHeartbeats 1300000 in
lemma relation {F : Type} [Field F] [Fintype F]
    (κ c : ℝ) (n : ℕ) (hn : 0 < n) (s : Fˣ) (h : Polynomial F) (L : Multiset ℕ → ℝ) :
    3*c*D κ n s h (qwt n) L - D κ n s h (axis c n) L =
      2*c*D κ n s h (unitWeight n) L - c*D κ n s h (LowEdge.count n) L := by
  have lin (m : Multiset ℕ) (hm : ∀ j ∈ m, Hat.y κ n < j) :
      axis c n m = 3*c*qwt n m - 2*c*unitWeight n m + c*LowEdge.count n m := by
    rw [axis_eq hn c m (fun j hj => Nat.zero_le _ |>.trans_lt (hm j hj)),qwt,unitWeight]
    ring
  have ml : model κ n (axis c n) = 3*c*model κ n (qwt n) -
      2*c*model κ n (unitWeight n) + c*model κ n (LowEdge.count n) := by
    unfold model
    rw [mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun a ha => ?_
    rw [lin a.parts (mem_filter.mp ha).2]
    ring
  have left : emp κ n s h (axis c n) L = 3*c*emp κ n s h (qwt n) L -
      2*c*emp κ n s h (unitWeight n) L + c*emp κ n s h (LowEdge.count n) L := by
    unfold emp
    rw [mul_left_comm (3*c),mul_left_comm (2*c),mul_left_comm c _ (∑ _x : Fin n → F, _),
      ← mul_sub,← mul_add]
    congr 1
    rw [mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    dsimp only
    split
    next hh => rw [lin _ hh.2.2.2.1]; ring
    next => ring
  have right : emp κ n s h L (axis c n) = 3*c*emp κ n s h L (qwt n) -
      2*c*emp κ n s h L (unitWeight n) + c*emp κ n s h L (LowEdge.count n) := by
    unfold emp
    rw [mul_left_comm (3*c),mul_left_comm (2*c),mul_left_comm c _ (∑ _x : Fin n → F, _),
      ← mul_sub,← mul_add]
    congr 1
    rw [mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    dsimp only
    split
    next hh => rw [lin _ hh.2.2.2.2]; ring
    next => ring
  unfold D dir
  rw [left,right,ml]
  ring

end
end LowJoin
