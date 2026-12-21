import Conjectures.TwinPrimes.F3bgcSignedSieveAndGoldbachApprox.Values

/-
SPDX-License-Identifier: Apache-2.0
Subsets of the factor degrees, the half-degree weight and tail profiles.
-/
namespace Paired
open Polynomial Finset Chowla02 Chowla05 UniqueFactorizationMonoid Digits
open scoped Classical
noncomputable section

variable {n m j k l r b h i x y z t D A p B : ℕ} {s : Multiset ℕ}
variable {α : Type*} {I J : Finset α} {w : Profile}

theorem represent (s : Multiset ℕ) : ∃ I : Finset ℕ, ∃ f : ℕ → ℕ, s = I.val.map f := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨∅,id,rfl⟩
  | cons a s ih =>
    obtain ⟨I,f,rfl⟩ := ih
    obtain ⟨x,hx⟩ := Infinite.exists_notMem_finset I
    refine ⟨insert x I,Function.update f x a,?_⟩
    rw [insert_val_of_notMem hx,Multiset.map_cons,Function.update_self]
    congr 1
    exact Multiset.map_congr rfl (fun y hy =>
      (Function.update_of_ne (show y ≠ x by rintro rfl;exact hx hy) a f).symm)

theorem mark_rep (I : Finset α) (f : α → ℕ) (w : Profile) (k : ℕ) :
    subMark k w (I.val.map f) = ∑ J ∈ I.powersetCard k, w (J.val.map f) := by
  rw [subMark,Multiset.powersetCard_map,← map_val_val_powersetCard]
  simp only [Multiset.map_map];rfl

theorem selected_rep (I : Finset α) (f : α → ℕ) (k : ℕ) (v : ℕ → ℝ) :
    selected k v (I.val.map f) = ∑ J ∈ I.powersetCard k, v (∑ i ∈ J, f i) :=
  mark_rep _ _ (fun s => v s.sum) _

def belowCut (h t : ℕ) : ℝ := if t < h then 1 else 0
def picks (k h : ℕ) := selected k (belowCut h)

theorem pick_rep (I : Finset α) (f : α → ℕ) (k h : ℕ) :
    picks k h (I.val.map f) = ∑ J ∈ I.powersetCard k, belowCut h (∑ i ∈ J, f i) :=
  selected_rep _ _ _ _

theorem below_bounds (h t : ℕ) : 0 ≤ belowCut h t ∧ belowCut h t ≤ 1 := by
  unfold belowCut;split <;> norm_num

theorem pick_bounds (k h : ℕ) (s : Multiset ℕ) :
    0 ≤ picks k h s ∧ picks k h s ≤ Nat.choose s.card k := by
  obtain ⟨I,f,rfl⟩ := represent s
  rw [pick_rep,Multiset.card_map,card_val]
  refine ⟨sum_nonneg fun _ _ => (below_bounds _ _).1,?_⟩
  exact (sum_le_card_nsmul _ _ 1 fun _ _ => (below_bounds _ _).2).trans_eq
    (by rw [nsmul_eq_mul,mul_one,card_powersetCard])

theorem pick_small (k h : ℕ) (hs : s.card ≤ j) : picks k h s ≤ (2:ℝ)^j := by
  refine (pick_bounds _ _ _).2.trans ?_
  exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) hs)

theorem pick_empty (hs : s.card < k) (h : ℕ) : picks k h s = 0 := by
  simp [picks,selected,subMark,Multiset.powersetCard_eq_empty _ hs]

theorem pick_whole (hs : s.card = k) (h : ℕ) :
    picks k h s = belowCut h s.sum := subMark_self hs (fun s => belowCut h s.sum)

theorem pick_grid (z k l n h : ℕ) :
    (n:ℝ)*gridMass z (k+l) n (picks k h) = edge z k l n (min h (n+1)) := by
  have he : (range (n+1)).filter (fun i => i < h) = range (min h (n+1)) := by
    ext i; simp;omega
  rw [picks,grid_selected,edge,integralMark,← he,sum_filter]
  exact congrArg _ (sum_congr rfl fun _ _ => by unfold combo belowCut;split <;> simp)

theorem small_grid (z k l : ℕ) (h₀ : h ≤ n) :
    (n:ℝ)*gridMass z (k+l) n (picks k h) = edge z k l n h := by
  rw [pick_grid,min_eq_left (by omega)]

theorem complement_sum [DecidableEq α] (hk : I.card = 2*k) (f : Finset α → ℝ) :
    ∑ J ∈ I.powersetCard k, f (I \ J) = ∑ J ∈ I.powersetCard k, f J := by
  have hc (J : Finset α) (hj : J ∈ I.powersetCard k) :
      I \ J ∈ I.powersetCard k := by
    obtain ⟨hj,hc⟩ := mem_powersetCard.mp hj
    exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset hj,hk,hc];omega⟩
  have he (J : Finset α) (hj : J ∈ I.powersetCard k) :
      I \ (I \ J) = J := Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hj).1
  exact sum_bij' (fun J _ => I \ J) (fun J _ => I \ J) hc hc he he fun _ _ => rfl

theorem pick_half (hs : s.card = 2*k) (hh : 2*h ≤ s.sum) :
    2*picks k h s ≤ Nat.choose (2*k) k := by
  obtain ⟨I,f,rfl⟩ := represent s
  rw [Multiset.card_map,card_val] at hs
  let F := fun J : Finset ℕ => belowCut h (∑ i ∈ J, f i)
  rw [pick_rep,two_mul]
  conv_lhs => lhs;rw [← complement_sum hs F]
  rw [← sum_add_distrib]
  refine (sum_le_card_nsmul _ _ 1 ?_).trans_eq
    (by rw [nsmul_eq_mul,mul_one,card_powersetCard,hs])
  intro J hj
  have hx := sum_sdiff (f := f) (mem_powersetCard.mp hj).1
  change 2*h ≤ ∑ i ∈ I, f i at hh
  have hu (x y : ℕ) (h₁ : 2*h ≤ x+y) : belowCut h x + belowCut h y ≤ 1 := by
    unfold belowCut;split <;> split <;> norm_num;omega
  exact hu _ _ (hh.trans_eq hx.symm)

theorem pick_four (hs : s.card = 4) (hh : 2*h ≤ s.sum) : picks 2 h s ≤ 3 := by
  have ht := pick_half (k := 2) hs hh
  rw [show Nat.choose (2*2) 2 = 6 by decide] at ht
  norm_num at ht;linarith
theorem pick_six (hs : s.card = 6) (hh : 2*h ≤ s.sum) : picks 3 h s ≤ 10 := by
  have ht := pick_half (k := 3) hs hh
  rw [show Nat.choose (2*3) 3 = 20 by decide] at ht
  norm_num at ht;linarith

theorem five_sorted (hs : s.card = 5) :
    ∃ a b c d e : ℕ, s = a ::ₘ b ::ₘ c ::ₘ d ::ₘ e ::ₘ 0 ∧
      a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ d ≤ e := by
  let L := s.sort (· ≤ ·)
  have he : (L : Multiset ℕ) = s := Multiset.sort_eq _ _
  have hp : L.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hc : L.length = 5 := (Multiset.length_sort _).trans hs
  have hx : ∃ a b c d e, L = [a,b,c,d,e] := by
    clear hp he
    rcases L with _ | ⟨a,L⟩
    · simp at hc
    rcases L with _ | ⟨b,L⟩
    · simp at hc
    rcases L with _ | ⟨c,L⟩
    · simp at hc
    rcases L with _ | ⟨d,L⟩
    · simp at hc
    rcases L with _ | ⟨e,L⟩
    · simp at hc
    have hr : L=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hc;omega)
    exact ⟨a,b,c,d,e,by rw [hr]⟩
  obtain ⟨a,b,c,d,e,hl⟩ := hx
  rw [hl] at hp he
  simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
    forall_eq,forall_const,true_and,false_implies] at hp
  exact ⟨a,b,c,d,e,he.symm,by tauto⟩

theorem five_eq (a b c d e h : ℕ) :
    picks 2 h (a ::ₘ b ::ₘ c ::ₘ d ::ₘ e ::ₘ 0) =
      belowCut h (a+b)+belowCut h (a+c)+belowCut h (a+d)+belowCut h (a+e)+
      belowCut h (b+c)+belowCut h (b+d)+belowCut h (b+e)+
      belowCut h (c+d)+belowCut h (c+e)+belowCut h (d+e) := by
  simp only [picks,selected,subMark,Multiset.powersetCard_cons,Multiset.powersetCard_zero_left,
    Multiset.powersetCard_zero_right,Multiset.map_add,Multiset.map_zero,Multiset.map_singleton,
    Multiset.sum_add,Multiset.sum_zero,Multiset.sum_singleton,Multiset.sum_cons,add_zero]
  ring

theorem pick_five (hs : Simplex z 5 n s) (h₁ : 3*h ≤ n+z+2) :
    picks 2 h s ≤ 6 := by
  obtain ⟨a,b,c,d,e,he,ha,hb,hc,hd⟩ := five_sorted hs.cnt
  rw [he] at hs ⊢
  have h₀ : z < a := hs.big a (Multiset.mem_cons_self _ _)
  have hn := hs.tot
  simp only [Multiset.sum_cons,Multiset.sum_zero,add_zero] at hn
  have h₃ : h ≤ b+e := by omega
  have h₄ : belowCut h (a+e) + belowCut h (c+d) ≤ 1 := by
    unfold belowCut;split <;> split <;> norm_num;omega
  have hz (d : ℕ) (h' : h ≤ d) : belowCut h d = 0 := ite_eq_right h'.not_gt
  rw [five_eq,hz _ h₃,hz (c+e) (by omega),hz (d+e) (by omega)]
  linarith only [h₄,(below_bounds h (a+b)).2,(below_bounds h (a+c)).2,
    (below_bounds h (a+d)).2,(below_bounds h (b+c)).2,(below_bounds h (b+d)).2]

theorem total_pairs (s : Multiset ℕ) :
    selected 2 Nat.cast s = ((s.card:ℝ)-1)*(s.sum:ℝ) := by
  induction s using Multiset.induction_on with
  | empty => simp [selected,subMark,show Multiset.powersetCard 2 (0 : Multiset ℕ) = 0 from Multiset.powersetCard_zero_right 1]
  | cons d s ih =>
    let v : Profile := fun t => t.sum
    have he : subMark 1 (front v d) s = s.card*(d:ℝ) + (s.sum:ℝ) := by
      obtain ⟨I,f,rfl⟩ := represent s
      rw [mark_rep,powersetCard_one,sum_map]
      simp [front,v,sum_add_distrib,nsmul_eq_mul]
    change front (subMark (1+1) v) d s = _
    change subMark 2 v s = _ at ih
    rw [subMark_cons,Multiset.sum_cons,Multiset.card_cons]
    simp only [he,show (1:ℕ)+1=2 by rfl,ih,Nat.cast_add,Nat.cast_one]
    ring

theorem pick_many (hs : Simplex z j n s) (hj : 7 ≤ j) (hn : 0 < n) :
    3 ≤ picks 2 (third n) s := by
  have ht := total_pairs s
  rw [hs.cnt,hs.tot] at ht
  have hc := hs.cnt
  obtain ⟨I,f,rfl⟩ := represent s
  rw [Multiset.card_map,card_val] at hc
  have h₀ (t : ℕ) : (n:ℝ) ≤ n*belowCut (third n) t + 3*t := by
    unfold belowCut third
    split
    · rw [mul_one];linarith [Nat.cast_nonneg (α := ℝ) t]
    rw [mul_zero,zero_add]
    exact_mod_cast (show n ≤ 3*t by omega)
  have ha := sum_le_sum (s := I.powersetCard 2) (fun J _ => h₀ (∑ i ∈ J, f i))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_powersetCard,hc,← mul_sum,← mul_sum,← pick_rep,
    ← selected_rep,ht,Nat.cast_choose_two] at ha
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hj' : (7:ℝ) ≤ j := by exact_mod_cast hj
  have hd : 3+3*((j:ℝ)-1) ≤ (j:ℝ)*(j-1)/2 := by nlinarith
  apply le_of_mul_le_mul_right _ hn'
  linarith [mul_le_mul_of_nonneg_right hd hn'.le]

def lowMass (h : ℕ) : Profile := fun s => ∑ k ∈ range 7, picks k h s

theorem low_rep (I : Finset α) (f : α → ℕ) (h : ℕ) (hj : I.card ≤ 6) :
    lowMass h (I.val.map f) = ∑ J ∈ I.powerset, belowCut h (∑ i ∈ J, f i) := by
  have hv (J : Finset α) (hJ : J ∈ I.powerset) : J.card ∈ range 7 :=
    mem_range.mpr (Nat.lt_succ_of_le ((card_le_card (mem_powerset.mp hJ)).trans hj))
  rw [lowMass,← sum_fiberwise_of_maps_to hv]
  exact sum_congr rfl fun k _ => by rw [pick_rep,powersetCard_eq_filter]

theorem low_mono (s : Multiset ℕ) (hk : x ≤ y) : lowMass x s ≤ lowMass y s := by
  obtain ⟨I,f,rfl⟩ := represent s
  refine sum_le_sum fun i _ => ?_
  rw [pick_rep,pick_rep]
  refine sum_le_sum fun J _ => ?_
  unfold belowCut
  split <;> split <;> norm_num;omega

theorem low_balance (hs : s.card = j) (hj : j ≤ 6) (hn : s.sum = n)
    (m : ℕ) : lowMass (m+1) s + lowMass (n-m) s = (2:ℝ)^j := by
  obtain ⟨I,f,rfl⟩ := represent s
  rw [Multiset.card_map,card_val] at hs
  have hf : ∑ i ∈ I, f i = n := hn
  have he : lowMass (n-m) (I.val.map f) =
      ∑ J ∈ I.powerset, belowCut (n-m) (∑ i ∈ I \ J, f i) := by
    rw [low_rep _ _ _ (by omega)]
    have H (J : Finset ℕ) (_ : J ∈ I.powerset) : I \ J ∈ I.powerset :=
      mem_powerset.mpr sdiff_subset
    have H' (J : Finset ℕ) (hJ : J ∈ I.powerset) :
        I \ (I \ J) = J := Finset.sdiff_sdiff_eq_self (mem_powerset.mp hJ)
    symm
    exact sum_bij' (fun J _ => I \ J) (fun J _ => I \ J) H H H' H' fun _ _ => rfl
  rw [he,low_rep _ _ _ (by omega),← sum_add_distrib]
  trans ∑ _ ∈ I.powerset, (1:ℝ)
  · refine sum_congr rfl fun J hJ => ?_
    have hx := (Finset.sum_sdiff (f := f) (mem_powerset.mp hJ)).trans hf
    unfold belowCut;split <;> split <;> norm_num <;> omega
  rw [sum_const,nsmul_eq_mul,mul_one,card_powerset,hs];norm_cast

def strip (n m : ℕ) : Profile := fun s => lowMass (n-m) s - lowMass (m+1) s

theorem strip_balance (hs : Simplex z j n s) (hj : j ≤ 6) (m : ℕ) :
    2*lowMass (m+1) s + strip n m s = (2:ℝ)^j := by
  rw [strip];linarith [low_balance hs.cnt hj hs.tot m]

theorem strip_nn (s : Multiset ℕ) (h : 2*m < n) : 0 ≤ strip n m s :=
  sub_nonneg.mpr (low_mono _ (by omega))

theorem low_abs (hs : s.card ≤ 6) (h : ℕ) : |lowMass h s| ≤ 448 := by
  rw [lowMass,abs_of_nonneg (sum_nonneg fun _ _ => (pick_bounds _ _ _).1)]
  exact (sum_le_card_nsmul _ _ _ (fun k _ => pick_small k h hs)).trans_eq
    (by rw [card_range,nsmul_eq_mul];norm_num)

theorem strip_abs (hs : s.card ≤ 6) (n m : ℕ) : |strip n m s| ≤ 896 := by
  rw [strip]
  exact (abs_sub _ _).trans ((add_le_add (low_abs hs _) (low_abs hs _)).trans_eq (by norm_num))

theorem pick_diff_grid (hz : 0 < z) (_hj : 1 ≤ j) (hn : n ≤ 20*z)
    (hm : 2*m < n) (ht : stable z (m+1) (n-m)) (k : ℕ) :
    (n:ℝ)*(gridMass z j n (picks k (n-m)) - gridMass z j n (picks k (m+1))) ≤ 0.000000002 := by
  by_cases hk : 0 < k ∧ k < j
  · have he : j = k+(j-k) := by omega
    rw [mul_sub,he,small_grid _ _ _ (by omega),small_grid _ _ _ (by omega)]
    exact ht.edge_cut hz hk.1 (by omega) hn
  suffices he : gridMass z j n (picks k (n-m)) = gridMass z j n (picks k (m+1)) by
    rw [he,sub_self,mul_zero];norm_num
  refine grid_eq fun s hs => ?_
  rcases eq_or_ne k 0 with rfl|h
  · unfold picks selected
    rw [subMark_zero,subMark_zero]
    simp [belowCut,show 0 < n-m by omega]
  have hc := hs.cnt
  rcases eq_or_lt_of_le (by omega : j ≤ k) with rfl|hlt
  · rw [pick_whole hc,pick_whole hc,hs.tot]
    simp [belowCut,show ¬n < m+1 by omega]
  rw [pick_empty (by omega : s.card < k),pick_empty (by omega : s.card < k)]

theorem strip_grid (hz : 0 < z) (hj : 1 ≤ j) (hn : n ≤ 20*z)
    (hm : 2*m < n) (ht : stable z (m+1) (n-m)) :
    (n:ℝ)*gridMass z j n (strip n m) ≤ 0.000000014 := by
  unfold strip
  rw [grid_sub]
  unfold lowMass
  rw [grid_sum z j n _ (fun k => picks k (n-m)),grid_sum z j n _ (fun k => picks k (m+1)),
    ← sum_sub_distrib,mul_sum]
  exact (sum_le_card_nsmul _ _ _ (fun k _ => pick_diff_grid hz hj hn hm ht k)).trans_eq
    (by rw [card_range,nsmul_eq_mul];norm_num)

namespace Weights

def core (t : ℕ) : ℕ → Profile
  | 3 => fun s => (2/3)*picks 2 t s
  | 4 => fun s => 2 - (2/3)*picks 2 t s
  | 5 => fun s => 4 - (2/3)*picks 2 t s
  | 6 => fun _ => 10
  | _ => fun _ => 0

def composite (n m t j : ℕ) : Profile :=
  fun s => core t j s + (1/6)*strip n m s

def signedWeight (j m t : ℕ) (s : Multiset ℕ) :=
  1 - (1/3)*sign j - (1/3)*lowMass (m+1) s + (2/3)*picks 2 t s

def baseWeight (j t : ℕ) (s : Multiset ℕ) :=
  1 - (1/3)*sign j - (1/6)*2^j + (2/3)*picks 2 t s

theorem base_weight (hs : Simplex z j n s) (hj : j ∈ Icc 2 6)
    (ht : 3*t ≤ n+z) : |baseWeight j t s| ≤ core t j s := by
  obtain ⟨hj,hj'⟩ := mem_Icc.mp hj
  have hn := hs.lower
  have ha := (pick_bounds 2 t s).1
  unfold baseWeight
  rw [abs_le]
  interval_cases j
  · rw [pick_whole hs.cnt,hs.tot,belowCut,ite_eq_right (show ¬n < t by omega)]
    norm_num [sign,core]
  · norm_num [sign,core]
    linarith
  · have hh := pick_four hs.cnt (by rw [hs.tot];omega : 2*t ≤ s.sum)
    norm_num [sign,core];linarith
  · have hh := pick_five hs (h := t) (by omega)
    norm_num [sign,core];linarith
  · have hh := (pick_bounds 2 t s).2
    rw [hs.cnt,show Nat.choose 6 2 = 15 by decide] at hh
    norm_num [sign,core] at hh ⊢
    constructor <;> linarith

theorem cost_dominates (hs : Simplex z j n s) (hj : j ∈ Icc 2 6)
    (ht : 3*t ≤ n+z) (hm : 2*m < n) :
    |signedWeight j m t s| ≤ composite n m t j s := by
  have hb := strip_balance hs (mem_Icc.mp hj).2 m
  have he : signedWeight j m t s = baseWeight j t s + (1/6)*strip n m s := by
    unfold signedWeight baseWeight;linarith
  have ht₀ := mul_nonneg (by norm_num : (0:ℝ)≤1/6) (strip_nn s hm)
  rw [he,composite]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg ht₀]
  exact add_le_add (base_weight hs hj ht) le_rfl

theorem nonneg (hs : Simplex z j n s) (hj : j ∈ Icc 2 6)
    (ht : 3*t ≤ n+z) (hm : 2*m < n) : 0 ≤ composite n m t j s :=
  (abs_nonneg _).trans (cost_dominates hs hj ht hm)

theorem core_cap (hc : s.card = j) (hj : j ∈ Icc 2 6) (t : ℕ) : |core t j s| ≤ 50 := by
  obtain ⟨hj,hj'⟩ := mem_Icc.mp hj
  have h₀ := (pick_bounds 2 t s).1
  have h₁ := pick_small 2 t (hc.le.trans hj')
  norm_num at h₁
  rw [abs_le]
  interval_cases j <;> norm_num [core] <;> constructor <;> linarith

theorem cost_cap (hc : s.card = j) (hj : j ∈ Icc 2 6) (n m t : ℕ) :
    |composite n m t j s| ≤ 200 := by
  rw [composite]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤1/6)]
  linarith [core_cap hc hj t,strip_abs (hc.le.trans (mem_Icc.mp hj).2) n m]

theorem cost_profile (hj : j ∈ Icc 2 6) (hn : 200 ≤ n) (m t : ℕ) :
    capProf j n (composite n m t j) := by
  intro s hs
  exact (cost_cap hs hj _ _ _).trans (by exact_mod_cast (show 200 ≤ n+1 by omega))

theorem base_sum (z : ℕ) (ht : t ≤ n) :
    (n:ℝ)*(∑ j ∈ Icc 2 6, gridMass z j n (core t j)) = sourceCost z n t := by
  have h₂ : gridMass z 2 n (core t 2) = 0 := grid_zero _ _ _
  have h₃ : n*gridMass z 3 n (core t 3) = (2/3)*edge z 2 1 n t := by
    rw [core,grid_scale,mul_left_comm,small_grid z 2 1 ht]
  have h₄ : n*gridMass z 4 n (core t 4) = 2*moment z 4 n - (2/3)*edge z 2 2 n t := by
    rw [core,grid_sub,grid_const,grid_scale,mul_sub,mul_left_comm (n:ℝ) (2/3),
      small_grid z 2 2 ht,moment,mul_left_comm]
  have h₅ : n*gridMass z 5 n (core t 5) = 4*moment z 5 n - (2/3)*edge z 2 3 n t := by
    rw [core,grid_sub,grid_const,grid_scale,mul_sub,mul_left_comm (n:ℝ) (2/3),
      small_grid z 2 3 ht,moment,mul_left_comm]
  have h₆ : n*gridMass z 6 n (core t 6) = 10*moment z 6 n := by
    rw [core,grid_const,moment,mul_left_comm]
  rw [show Icc 2 6 = ({2,3,4,5,6} : Finset ℕ) by decide,sourceCost]
  norm_num [mul_add,h₂,h₃,h₄,h₅,h₆]
  ring

def cost (z n m t : ℕ) :=
  (n:ℝ)*(∑ j ∈ Icc 2 6, gridMass z j n (composite n m t j))

theorem cost_estimate (hz : 0 < z) (hn : n ≤ 20*z) (ht : t ≤ n) (hm : 2*m < n)
    (hw : stable z (m+1) (n-m)) : cost z n m t ≤ sourceCost z n t + 0.000001 := by
  rw [cost,← base_sum z ht]
  unfold composite
  simp only [grid_add,grid_scale,sum_add_distrib,mul_add]
  apply add_le_add le_rfl
  rw [mul_sum]
  refine (sum_le_card_nsmul _ _ ((1/6:ℝ)*0.000000014) ?_).trans ?_
  · intro j hj
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (strip_grid hz (by have := (mem_Icc.mp hj).1;omega : 1 ≤ j) hn hm hw) (by norm_num)
  rw [nsmul_eq_mul,Nat.card_Icc];norm_num

theorem cost_nonneg (ht : 3*t ≤ n+z) (hm : 2*m < n) : 0 ≤ cost z n m t :=
  mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ hj => grid_nonneg fun _ hs => nonneg hs hj ht hm)

end Weights

theorem Scales.cost_bound (S : Scales n p A D) :
    0 ≤ Weights.cost (6*A) n (halfway n p) (cut A 29) ∧
      Weights.cost (6*A) n (halfway n p) (cut A 29) ≤ 0.2072 := by
  have h₀ := source_actual S.bigA S.evenA S.stableA
  obtain ⟨_,_,_,_,_,_,_,_⟩ := S
  have ht : 3*cut A 29 ≤ n + 6*A := by unfold cut;omega
  have hm : 2*halfway n p < n := by unfold halfway;omega
  have hw : stable (6*A) (halfway n p+1) (n-halfway n p) := by unfold stable halfway;omega
  refine ⟨Weights.cost_nonneg ht hm,?_⟩
  linarith [Weights.cost_estimate (by omega) (by omega) (by omega : cut A 29 ≤ n) hm hw]

variable {f F G a P g : R3} {S T U : Batch} {lam : Field3} {e : Bool}

theorem degs_simplex (hf : f ∈ box n) (hr : rough z f) :
    Simplex z (om f) n (degs f) :=
  ⟨degs_card f,(degs_sum (box_spec.mp hf).1).trans (box_spec.mp hf).2,
    degs_rough (box_spec.mp hf).1 hr⟩

theorem fac_degs (hf : f.Monic) (hs : Squarefree f) :
    degs f = (factors f).val.map natDegree := by
  rw [degs,factors,Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr ((squarefree_iff_nodup_normalizedFactors hf.ne_zero).mp hs)]

theorem combined_card (hs : PList S) : om (combined S) = S.card := by
  rw [om,combined_nf hs,card_val]

theorem fac_subset_iff (hf : f.Monic) (hs : Squarefree f) (ht : PList S) :
    combined S ∣ f ↔ S ⊆ factors f := by
  constructor
  · intro he
    simpa only [factors_combined ht] using fac_mono hf (combined_monic ht) he
  intro h
  exact (combined_dvd h).trans (dvd_of_eq (combined_eq hf hs))

theorem divisor_bijection (hf : f.Monic) (hs : Squarefree f) (w : R3 → ℝ) :
    ∑ P ∈ divs f, w P = ∑ T ∈ (factors f).powerset, w (combined T) := by
  have H := p_factors hf
  symm
  refine sum_bij' (fun T _ => combined T) (fun P _ => factors P) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro T ht
    have he := mem_powerset.mp ht
    have hp := p_sub H he
    exact (divs_mem hf).mpr ⟨combined_monic hp,(fac_subset_iff hf hs hp).mpr he⟩
  · intro P hp
    obtain ⟨hm,hd⟩ := (divs_mem hf).mp hp
    exact mem_powerset.mpr (fac_mono hf hm hd)
  · exact fun T ht => factors_combined (p_sub H (mem_powerset.mp ht))
  intro P hp
  obtain ⟨hm,hd⟩ := (divs_mem hf).mp hp
  exact combined_eq hm (hs.squarefree_of_dvd hd)

theorem pick_fac (hf : f.Monic) (hs : Squarefree f) (k t : ℕ) :
    picks k t (degs f) = ∑ S ∈ (factors f).powersetCard k, belowCut t (size S) := by
  rw [fac_degs hf hs,pick_rep]
  rfl

theorem pick_div (hf : f.Monic) (hs : Squarefree f) (k t : ℕ) :
    picks k t (degs f) = ∑ P ∈ divs f, if om P = k then belowCut t P.natDegree else 0 := by
  rw [pick_fac hf hs,divisor_bijection hf hs,powersetCard_eq_filter,sum_filter]
  refine sum_congr rfl fun T ht => ?_
  have hh := p_sub (p_factors hf) (mem_powerset.mp ht)
  rw [combined_card hh,degree_combined hh]

theorem low_div (hf : f.Monic) (hs : Squarefree f) (hj : om f ≤ 6) (m : ℕ) :
    lowMass (m+1) (degs f) = ∑ P ∈ divs f, belowCut (m+1) P.natDegree := by
  rw [fac_degs hf hs,low_rep _ _ _ (by rw [fac_card hf hs];exact hj),divisor_bijection hf hs]
  exact sum_congr rfl fun T ht => by rw [degree_combined (p_sub (p_factors hf) (mem_powerset.mp ht))];rfl

namespace Weights

def marker (z t : ℕ) (F : R3) : ℝ :=
  if rough z F then if om F = 2 ∧ F.natDegree < t then -1 else 1 else 0

theorem marker_bound (z t : ℕ) (F : R3) : |marker z t F| ≤ 1 := by
  unfold marker;split_ifs <;> norm_num

theorem marker_light (z t d : ℕ) : roughWeight z d (fun F => (marker z t F:ℂ)) := by
  refine ⟨fun F _ => ?_,fun F _ hl => ?_⟩
  · rw [Complex.norm_real,Real.norm_eq_abs];exact marker_bound _ _ _
  by_contra h
  simp [marker,h] at hl

def charge (z m t : ℕ) (f : R3) :=
  ∑ F ∈ divs f, if F.natDegree ≤ m then marker z t F else 0

def signal (z m t : ℕ) (f : R3) :=
  if rough z f then 1 - (1/3)*liou f - (1/3)*charge z m t f else 0

theorem counted_eq (hf : f.Monic) (hr : rough z f) (d : ℕ) (w : R3 → ℝ) :
    counted z d w f = ∑ F ∈ divs f, if F.natDegree = d then w F else 0 := by
  rw [counted,ite_eq_left hr,← sum_filter,← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext P
  rw [mem_filter,box_spec,mem_filter,divs_mem hf]
  tauto

theorem counted_sum (hf : f.Monic) (hr : rough z f) (m t : ℕ) :
    ∑ d ∈ range (m+1), counted z d (marker z t) f = charge z m t f := by
  simp only [counted_eq hf hr]
  rw [sum_comm,charge]
  exact sum_congr rfl fun F _ => by simp

theorem counted_first (hr : rough z f) (t : ℕ) : counted z 0 (marker z t) f = 1 := by
  have h₀ : om (1:R3) = 0 := (om_zero monic_one).mpr rfl
  simp [counted,hr,zero_box,marker,h₀,rough_one]

theorem signal_counted (hf : f.Monic) (z m t : ℕ) :
    signal z m t f = counted z 0 (marker z t) f - (1/3)*roughSign z f -
      (1/3)*∑ d ∈ range (m+1), counted z d (marker z t) f := by
  by_cases hr : rough z f
  · rw [signal,ite_eq_left hr,counted_first hr,roughSign,ite_eq_left hr,counted_sum hf hr]
  simp [signal,hr,counted,roughSign]

theorem charge_bound (z m t : ℕ) (f : R3) : |charge z m t f| ≤ tau f := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 ?_).trans_eq ?_)
  · intro P _;split
    · exact marker_bound _ _ _
    norm_num
  rw [nsmul_eq_mul,mul_one];rfl

theorem signal_abs (z m t : ℕ) (f : R3) :
    |signal z m t f| ≤ 2+tau f := by
  have hx := charge_bound z m t f
  have ht : 0 ≤ tau f := (abs_nonneg _).trans hx
  have h₁ : |liou f| = 1 := abs_sign _
  rw [signal]
  split
  · exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp hx).1,(abs_le.mp hx).2,
      (abs_le.mp h₁.le).1,(abs_le.mp h₁.le).2])
  rw [abs_zero];linarith

theorem marker_eq (hr : rough z F) (ht : t ≤ m) :
    (if F.natDegree ≤ m then marker z t F else 0) =
      belowCut (m+1) F.natDegree - 2 * (if om F=2 then belowCut t F.natDegree else 0) := by
  rw [marker,ite_eq_left hr]
  unfold belowCut
  split_ifs <;> first | norm_num1;done | omega

theorem signal_sf (hf : f.Monic) (hs : Squarefree f) (hr : rough z f) (hj : om f ≤ 6)
    (ht : t ≤ m) :
    signal z m t f = signedWeight (om f) m t (degs f) := by
  have he : charge z m t f = lowMass (m+1) (degs f) - 2*picks 2 t (degs f) := by
    rw [low_div hf hs hj,pick_div hf hs,mul_sum,← sum_sub_distrib,charge]
    exact sum_congr rfl fun F hF => marker_eq (rough_dvd ((divs_mem hf).mp hF).2 hr) ht
  rw [signal,ite_eq_left hr,signedWeight,liou,he]
  ring

theorem low_prime (hm : m < n) : lowMass (m+1) {n} = 1 := by
  have hx : (({n}:Multiset ℕ).card) = 1 := rfl
  rw [lowMass,sum_eq_single_of_mem 0 (by simp)]
  · simp [picks,selected,subMark,Multiset.powersetCard_zero_left,belowCut]
  intro k _ hk
  by_cases h : k=1
  · subst k
    rw [pick_whole hx,Multiset.sum_singleton,belowCut,ite_eq_right (by omega : ¬n < m+1)]
  exact pick_empty (by omega) _

theorem signal_prime (hf : f ∈ box n) (hi : Irreducible f)
    (hz : z < n) (ht : t ≤ m) (hm : m < n) :
    signal z m t f = 1 := by
  have hh := (box_spec.mp hf).1
  have hr := rough_prime hh hi (hz.trans_eq (box_spec.mp hf).2.symm)
  rw [signal_sf hh hi.squarefree hr (by rw [om_prime hi];decide) ht,om_prime hi,signedWeight,
    degs_prime (d := n) (mem_filter.mpr ⟨hf,hi⟩),low_prime hm,pick_empty
    (by simp : ({n} : Multiset ℕ).card < 2)]
  norm_num [sign]

end Weights

def primeFlag (f : R3) : ℝ := if Irreducible f then 1 else 0

theorem prime_flag_bounds (f : R3) : 0 ≤ primeFlag f ∧ primeFlag f ≤ 1 := by
  unfold primeFlag;split <;> norm_num

theorem prime_row (hf : f ∈ box n) (hz : z < n) : primeFlag f = rowWeight z 1 unweighted f := by
  have hm := (box_spec.mp hf).1
  rw [primeFlag,rowWeight]
  by_cases hi : Irreducible f
  · have hr := rough_prime hm hi (hz.trans_eq (box_spec.mp hf).2.symm)
    rw [ite_eq_left hi,ite_eq_left hr,census_sf hm hi.squarefree (om_prime hi)]
    simp [unweighted]
  simp [hi,census_zero hm (mt (om_one hm).mp hi)]

theorem row_sf (hf : f.Monic) (hs : Squarefree f) (hj : om f=j) (hr : rough z f)
    (w : Profile) : rowWeight z j w f = w (degs f) := by
  rw [rowWeight,ite_eq_left hr,census_sf hf hs hj,one_mul]

theorem row_other (hf : f.Monic) (hj : om f ≠ j) (z : ℕ) (w : Profile) :
    rowWeight z j w f = 0 := by simp [rowWeight,census_zero hf hj]

def familyRow (z : ℕ) (I : Finset ℕ) (V : ℕ → Profile) (f : R3) := ∑ j ∈ I, rowWeight z j (V j) f

def familyMass (z n : ℕ) (I : Finset ℕ) (V : ℕ → Profile) := ∑ j ∈ I, gridMass z j n (V j)

theorem family_eq {I : Finset ℕ} (hf : f.Monic) (hj : om f ∈ I) (z : ℕ) (V : ℕ → Profile) :
    familyRow z I V f = rowWeight z (om f) (V (om f)) f := by
  rw [familyRow,sum_eq_single_of_mem _ hj]
  exact fun j _ hj => row_other hf hj.symm _ _

theorem family_else {I : Finset ℕ} (hf : f.Monic) (hj : om f ∉ I) (z : ℕ) (V : ℕ → Profile) :
    familyRow z I V f = 0 :=
  sum_eq_zero fun j h => row_other hf (by rintro rfl;exact hj h) _ _

theorem family_unrough (hr : ¬rough z f) (I : Finset ℕ) (V : ℕ → Profile) :
    familyRow z I V f = 0 := sum_eq_zero fun _ _ => ite_eq_right hr

theorem family_abs {I : Finset ℕ} {V : ℕ → Profile} {u : ℝ} (hf : f ∈ box n)
    (hu : 0 ≤ u) (hb : ∀ j ∈ I, ∀ s, Simplex z j n s → |V j s| ≤ u) :
    |familyRow z I V f| ≤ u := by
  have hm := (box_spec.mp hf).1
  by_cases hj : om f ∈ I
  · rw [family_eq hm hj,rowWeight]
    split
    next hr =>
      rw [abs_mul,abs_of_nonneg (census_nonneg _ _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (census_le hm _)).trans
        (hb _ hj _ (degs_simplex hf hr))
    rwa [abs_zero]
  rwa [family_else hm hj,abs_zero]

theorem family_nn {I : Finset ℕ} {V : ℕ → Profile} (hf : f ∈ box n)
    (hb : ∀ j ∈ I, ∀ s, Simplex z j n s → 0 ≤ V j s) :
    0 ≤ familyRow z I V f := by
  have hm := (box_spec.mp hf).1
  by_cases hj : om f ∈ I
  · rw [family_eq hm hj,rowWeight]
    split
    next hr => exact mul_nonneg (census_nonneg _ _) (hb _ hj _ (degs_simplex hf hr))
    exact le_rfl
  rw [family_else hm hj]

namespace Weights

def penalty (n p A : ℕ) :=
  familyRow (6*A) (Icc 2 6) (composite n (halfway n p) (cut A 29))

def weight (n p A : ℕ) := signal (6*A) (halfway n p) (cut A 29)

def expense (n p A : ℕ) := cost (6*A) n (halfway n p) (cut A 29)

theorem penalty_bound (hf : f ∈ box n) (p A : ℕ) : |penalty n p A f| ≤ 200 :=
  family_abs hf (by norm_num) (fun _ hj _ hs => cost_cap hs.cnt hj _ _ _)

theorem penalty_nonnegative (S : Scales n p A D) (hf : f ∈ box n) : 0 ≤ penalty n p A f := by
  obtain ⟨_,_,_,_,_,_,_,_⟩ := S
  exact family_nn hf fun _ hj _ hs => nonneg hs hj (by unfold cut;omega) (by unfold halfway;omega)

theorem pointwise (S : Scales n p A D) (hf : f ∈ box n) (hc : clean (6*A) f) :
    |weight n p A f - primeFlag f| ≤ penalty n p A f := by
  obtain ⟨_,_,_,_,_,_,_,_⟩ := S
  have hm := (box_spec.mp hf).1
  have he := (box_spec.mp hf).2
  have ht : cut A 29 ≤ halfway n p := by unfold cut halfway;omega
  have hx : halfway n p < n := by unfold halfway;omega
  have hz : 6*A < n := by omega
  rw [weight,penalty,primeFlag]
  split
  next hi =>
    rw [signal_prime hf hi hz ht hx,sub_self,abs_zero,
      family_else hm (by rw [om_prime hi];decide : om f ∉ Icc 2 6)]
  next hi =>
    rw [sub_zero]
    by_cases hr : rough (6*A) f
    · have hs := sf_rough hm hr hc
      have h₁ := om_not_zero hm (by omega)
      have h₂ : om f ≠ 1 := mt (om_one hm).mp hi
      have h₃ := rough_deg hm hr
      have hj : om f ∈ Icc 2 6 := mem_Icc.mpr ⟨by omega,by
        by_contra! h;have := Nat.mul_le_mul_right (6*A+1) h;omega⟩
      rw [family_eq hm hj,row_sf hm hs rfl hr,signal_sf hm hs hr (mem_Icc.mp hj).2 ht]
      exact cost_dominates (degs_simplex hf hr) hj (by unfold cut;omega) (by unfold halfway;omega)
    rw [signal,ite_eq_right hr,abs_zero,family_unrough hr]
end Weights

variable {L : ℕ} {u v u₁ u₂ v₁ v₂ : R3 → ℝ} {R X Y q : ℝ}

theorem joint_congr (H : Shifted n lam a) (hu : ∀ F ∈ box n, u₁ F = u₂ F)
    (hv : ∀ G ∈ box n, v₁ G = v₂ G) :
    joint n lam a u₁ v₁ = joint n lam a u₂ v₂ :=
  mean_congr fun F hF => congrArg₂ (· * ·) (hu F hF) (hv _ (H.2.2 F hF))

theorem joint_sum_left (n : ℕ) (lam : Field3) (a : R3) (I : Finset α)
    (V : α → R3 → ℝ) (u : R3 → ℝ) :
    joint n lam a (fun f => ∑ j ∈ I, V j f) u = ∑ j ∈ I, joint n lam a (V j) u := by
  simpa only [one_mul] using joint_left (n := n) (lam := lam) (h := a) I (fun _ => 1) V u

theorem joint_sum_right (n : ℕ) (lam : Field3) (a : R3) (I : Finset α)
    (V : α → R3 → ℝ) (u : R3 → ℝ) :
    joint n lam a u (fun f => ∑ j ∈ I, V j f) = ∑ j ∈ I, joint n lam a u (V j) := by
  simpa only [one_mul] using joint_right (n := n) (lam := lam) (h := a) I (fun _ => 1) V u

theorem Distribution.replace (H : Distribution n b L lam a u X)
    (hu : ∀ F ∈ box n, v F = u F) (hx : Y = X) :
    Distribution n b L lam a v Y := by
  intro S hs ht hh
  have he : joint n lam a v (tests S) = joint n lam a u (tests S) :=
    mean_congr fun F hF => by rw [hu _ hF]
  rw [he,hx]
  exact H _ hs ht hh

theorem Distribution.weaken (H : Distribution n b (L+1) lam a u X) :
    Distribution n b L lam a u X := by
  intro S hs ht hh
  exact (mul_le_mul_of_nonneg_left (tax_mono n (Nat.le_succ _)) (by positivity)).trans
    (H _ hs ht hh)

theorem Distribution.family {V : ℕ → Profile} {I : Finset ℕ} (hi : I.card ≤ n+1)
    (h : ∀ j ∈ I, Distribution n b (L+1) lam a (rowWeight z j (V j)) (gridMass z j n (V j))) :
    Distribution n b L lam a (familyRow z I V) (familyMass z n I V) := by
  intro S hs ht hh
  let v := fun j => (joint n lam a (rowWeight z j (V j)) (tests S) -
    gridMass z j n (V j) * gmass S)*3^(size S)
  have hv (j : ℕ) (hj : j ∈ I) : tinyError n (L+1) (v j) := by
    rw [tinyError];unfold v
    rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 3^(size S))]
    exact h j hj S hs ht hh
  have hc := tiny_sum hi hv
  unfold tinyError v at hc
  rw [← sum_mul,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 3^(size S))] at hc
  unfold familyRow familyMass
  rw [joint_sum_left n lam a I (fun j => rowWeight z j (V j)),sum_mul,← sum_sub_distrib]
  exact hc

theorem Plan.single_dist (P : Plan n p A D B) (H : Shifted n lam a)
    (hz : 4*p ≤ z) (hj : j ≤ 17) (hw : capProf j n w) :
    Distribution n (reach n p) 22 lam a (rowWeight z j w) (gridMass z j n w) := by
  apply P.ray.distribution P.signed.hn _ hw hz _ H.1
  · exact (P.window H).small_tax (by omega : 3*j+22+2 ≤ 100) P.sub
  have := P.small;unfold reach;omega

theorem Plan.prime_dist (P : Plan n p A D B) (H : Shifted n lam a) :
    Distribution n (reach n p) 21 lam a primeFlag (1/(n:ℝ)) := by
  have h₀ := P.floorD
  have h₁ := P.ceilD
  have hp := P.pos
  have hs := P.small
  have hz : 6*D < n := by omega
  have hc : capProf 1 n unweighted := fun _ _ => by simp [unweighted]
  have hv : 4*p ≤ 6*D := by omega
  exact (P.single_dist H hv (by decide) hc).weaken.replace
    (fun _ hf => prime_row hf hz) (by rw [grid_one,ite_eq_left hz];rfl)

theorem Plan.family_dist {V : ℕ → Profile} {I : Finset ℕ}
    (P : Plan n p A D B) (H : Shifted n lam a) (hz : 4*p ≤ z)
    (hi : I ⊆ Icc 1 17) (hv : ∀ j ∈ I, capProf j n (V j)) :
    Distribution n (reach n p) 21 lam a (familyRow z I V) (familyMass z n I V) := by
  have hc := card_le_card hi
  rw [Nat.card_Icc] at hc
  exact Distribution.family (by have := P.huge;omega)
    fun j hj => P.single_dist H hz (mem_Icc.mp (hi hj)).2 (hv j hj)

open Weights

theorem Plan.penalty_dist (P : Plan n p A D B) (H : Shifted n lam a) :
    Distribution n (reach n p) 21 lam a (penalty n p A) (expense n p A/n) := by
  have h₀ := P.huge
  have h₁ := P.ceilA
  have h₂ := P.small
  have hc := P.family_dist H (by omega : 4*p ≤ 6*A)
    (by decide : Icc 2 6 ⊆ Icc 1 17)
    (fun j hj => cost_profile hj (by omega : 200 ≤ n) (halfway n p) (cut A 29))
  unfold expense cost
  have hn : 0 < n := by omega
  rw [mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)]
  exact hc

theorem tinyError.third_mul (h : tinyError n L q) : tinyError n L ((1/3)*q) := by
  rw [tinyError,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/3),mul_assoc]
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤1/3)).trans (by norm_num)

def signedScreen (m z : ℕ) (a : R3) (G : R3) := liou G * rule m false (screen z a) G

theorem sign_identity (n p A : ℕ) (lam : Field3) (a : R3) (v : R3 → ℝ) :
    joint n lam a (Weights.weight n p A) v =
    joint n lam a (counted (6*A) 0 (marker (6*A) (cut A 29))) v -
    (1/3)*joint n lam a (roughSign (6*A)) v -
    (1/3)*∑ j ∈ range (halfway n p+1), joint n lam a (counted (6*A) j (marker (6*A) (cut A 29))) v := by
  rw [← joint_sum_left n lam a _ (fun j => counted (6*A) j (marker (6*A) (cut A 29)))]
  unfold joint
  rw [← mean_scale,← mean_sub,← mean_scale,← mean_sub]
  refine mean_congr fun f hf => ?_
  rw [Weights.weight,signal_counted (box_spec.mp hf).1];ring

theorem Plan.signed_dist (P : Plan n p A D B) (H : Shifted n lam a) (hm : m ≤ theta n p) :
    tinyError n 20 (joint n lam a (Weights.weight n p A) (signedScreen m (6*D) a)) := by
  have hn := P.signed.hn
  have hh := P.small
  have he := P.ceilD
  have hp := P.pos
  let v := signedScreen m (6*D) a
  let W := marker (6*A) (cut A 29)
  have hc (d : ℕ) (hd : d ≤ halfway n p) : tinyError n 25
      (joint n lam a (counted (6*A) d W) v) :=
    P.signed.mark P.ray H hm _ _ (by unfold halfway at hd;omega) (marker_light _ _ _)
  have hs : tinyError n 25 (joint n lam a (roughSign (6*A)) v) :=
    P.signed.sign H hm (by omega) _
  have h₀ := hc 0 (Nat.zero_le _)
  have h₁ := tiny_sum (n := n) (L := 24)
    (by rw [card_range];unfold halfway;omega : (range (halfway n p+1)).card ≤ n+1)
    (fun d hd => hc d (Nat.le_of_lt_succ (mem_range.mp hd)))
  rw [sign_identity]
  exact ((h₀.sub hs.third_mul hn).sub h₁.third_mul hn).mono (by decide)

open Reference

def normal (n : ℕ) (a : R3) : ℝ := n^2*K a n

theorem normal_nn (n : ℕ) (a : R3) : 0 ≤ normal n a :=
  mul_nonneg (by positivity) (K_pos _ _).le

theorem normal_bound (hn : 27 ≤ n) (a : R3) : normal n a ≤ tax n 3 := by
  have h₁ : (27:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : K a n ≤ n+1 := by linarith [K_le a n]
  rw [normal,tax,pow_succ ((n:ℝ)+1) 2]
  exact mul_le_mul (by nlinarith) h₂ (K_pos _ _).le (sq_nonneg _)

theorem scale_small (hn : 1000000000 ≤ n) (h : tinyError n L q) (hl : 4 ≤ L) (a : R3) :
    |normal n a * q| ≤ 0.000000001 := by
  have ht : tinyError n (1+3) q := h.mono hl
  have hh := ht.mul (L := 1) (k := 3)
    (by rw [abs_of_nonneg (normal_nn n a)];exact normal_bound (by omega) a : |normal n a| ≤ tax n 3)
  refine (tinyError.iff.mp hh).trans ?_
  rw [tax,pow_one,div_le_iff₀ (by positivity)]
  linarith [show (1000000000:ℝ) ≤ n by exact_mod_cast hn]

def measured (n : ℕ) (lam : Field3) (a : R3) (u v : R3 → ℝ) :=
  normal n a * joint n lam a u v

theorem Plan.rule_estimate (P : Plan n p A D B)
    (hd : Distribution n (reach n p) 21 lam a u (X/n))
    (hm : m ≤ reach n p) (z : ℕ) (e : Bool) :
    |measured n lam a u (rule m e (screen z a)) - X*mainScale n a m z e| ≤ 0.000000001 := by
  have hh := P.huge
  have hn : 0 < n := by omega
  have hr := hd.rule (by unfold reach;omega) hm (screen_list z a) (screen_avoids z a) e
  have hx : X*mainScale n a m z e = normal n a * (X/n * mainTerm m e (screen z a)) := by
    rw [mainScale,normal];field_simp
  rw [measured,hx,← mul_sub]
  exact scale_small (by omega) hr (by decide) _

theorem Plan.signal_estimate (P : Plan n p A D B) (H : Shifted n lam a) (hm : m ≤ theta n p) :
    |measured n lam a (Weights.weight n p A) (signedScreen m (6*D) a)| ≤ 0.000000001 :=
  scale_small (by have := P.huge;omega) (P.signed_dist H hm) (by decide) _

theorem rule_tau (hu : PList U) (hf : f.Monic) (m : ℕ) (e : Bool) :
    |rule m e U f| ≤ tau f := by
  let I := (admissible m e U).filter (fun S => combined S ∣ f)
  have hc : I.card ≤ (divs f).card := by
    refine card_le_card_of_injOn combined ?_ ((FqMonicThree.TracePolynomial.primeSetPoly_injOn U hu).mono ?_)
    · intro S hs
      obtain ⟨hs,hd⟩ := mem_filter.mp hs
      exact (divs_mem hf).mpr ⟨combined_monic (p_sub hu (adm_mem.mp hs).1),hd⟩
    exact fun S hs => mem_powerset.mpr (adm_mem.mp (mem_filter.mp hs).1).1
  have he : rule m e U f = ∑ S ∈ I, sign S.card := by
    simp only [rule,tests,I,sum_filter,mul_ite,mul_one,mul_zero]
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_sign,sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr hc

theorem hits_bounds (U : Batch) (f : R3) : 0 ≤ hits U f ∧ hits U f ≤ 1 := by
  unfold hits;split <;> norm_num

theorem screen_upper (hm : 2*z < m) (a f : R3) :
    hits (screen z a) f ≤ rule m true (screen z a) f :=
  rule_upper (room_screen _ _ hm) (screen_list _ _) _

theorem screen_lower (hm : 2*z < m) (a f : R3) :
    rule m false (screen z a) f ≤ hits (screen z a) f :=
  rule_lower (room_screen _ _ hm) (screen_list _ _) _

theorem screen_positive (hm : 2*z < m) (a f : R3) :
    0 ≤ rule m true (screen z a) f :=
  (hits_bounds _ _).1.trans (screen_upper hm a f)

def wildLoss (p z : ℕ) (f : R3) := 1000*((3:ℝ)^p)^2*indicator (wild z) f

theorem defect_nn (p z : ℕ) (f : R3) : 0 ≤ wildLoss p z f := by
  unfold wildLoss indicator;split <;> positivity

theorem defect_ge (hw : wild z f) (p : ℕ) : 1000 ≤ wildLoss p z f := by
  rw [wildLoss,indicator,ite_eq_left hw,mul_one]
  exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (one_le_pow₀ (by norm_num)))

theorem Plan.defect_small (P : Plan n p A D B) (H : Shifted n lam a)
    (hz : 4*p ≤ z) (hz' : z ≤ n) :
    normal n a * mean n (wildLoss p z) ≤ 0.000000001 := by
  have hs := P.huge
  have he := (P.window H).small_tax (by decide : 6 ≤ 100) P.sub
  have ha : 1000 ≤ (n:ℝ)+1 := by exact_mod_cast (show 1000 ≤ n+1 by omega)
  have h₁ : 1000*((n:ℝ)+1)*tax n 4 ≤ 3^p := by
    refine le_trans ?_ he
    have ht := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (n:ℝ)+1)
    exact (mul_le_mul_of_nonneg_right ht (tax_pos n 4).le).trans_eq (by unfold tax;ring)
  have hw : tinyError n 4 (mean n (wildLoss p z)) := by
    unfold wildLoss
    rw [tinyError,mean_scale,mean_indicator,abs_of_nonneg (by positivity : (0:ℝ) ≤ 1000*_ * (_ / 3^n)),
      ← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
    have ht : (((box n).filter (wild z)).card:ℝ) ≤ (n+1:ℝ)*3^(n-z) := by
      exact_mod_cast wild_card n z
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht
      (by positivity : (0:ℝ)≤1000*((3:ℝ)^p)^2)) (tax_pos _ _).le).trans ?_
    calc
      _ = 1000*(n+1:ℝ)*tax n 4 * (3^p)^2 * 3^(n-z) := by ring
      _ ≤ (3:ℝ)^p*(3^p)^2*3^(n-z) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (by positivity)) (by positivity)
      _ ≤ 3^n := by
        rw [← pow_mul,← pow_add,← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
  exact (le_abs_self _).trans (scale_small (by omega) hw le_rfl a)

def pass (z : ℕ) (a : R3) (e : Bool) (G : R3) := gateParity e G * hits (screen z a) G

theorem pass_nn (z : ℕ) (a : R3) (e : Bool) (G : R3) : 0 ≤ pass z a e G :=
  mul_nonneg (gateParity_le _ _).1 (hits_bounds _ _).1

theorem parity_ineq {x y c L U I d : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c)
    (hd : |d| ≤ 1) (hy : |y-x| ≤ c) (hL : L ≤ I) (hU : I ≤ U) (hI : 0 ≤ I) :
    (x+c-d*y)*L - 2*c*U ≤ x*((1-d)*I) := by
  have hg : 0 ≤ x*(1-d) := mul_nonneg hx (sub_nonneg.mpr (le_trans (le_abs_self _) hd))
  have he : |d*(y-x)| ≤ c := by
    rw [abs_mul];exact (mul_le_of_le_one_left (abs_nonneg _) hd).trans hy
  have ha : 0 ≤ x+c-d*y := by linarith [(abs_le.mp he).2]
  have hb : x+c-d*y ≤ x*(1-d)+2*c := by linarith [(abs_le.mp he).1]
  have ht := (mul_le_mul_of_nonneg_left hL ha).trans (mul_le_mul_of_nonneg_right hb hI)
  linarith [mul_le_mul_of_nonneg_left hU hc]

theorem parity_fallback {x y c L U I d R : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hc : 0 ≤ c) (hc' : |c| ≤ 200) (hd : |d| ≤ 1) (hy : |y| ≤ 2+R)
    (hL : |L| ≤ R) (hU : 0 ≤ U) (hI : 0 ≤ I) (hR : 1 ≤ R) :
    (x+c-d*y)*L - 2*c*U ≤ x*((1-d)*I) + 1000*R^2 := by
  have hg : 0 ≤ x*((1-d)*I) :=
    mul_nonneg hx (mul_nonneg (sub_nonneg.mpr (le_trans (le_abs_self _) hd)) hI)
  have ha : |x+c-d*y| ≤ 1000*R := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have h₁ := mul_le_of_le_one_left (abs_nonneg y) hd
    rw [abs_of_nonneg (add_nonneg hx hc)]
    linarith [(abs_le.mp hc').2]
  have hb : (x+c-d*y)*L ≤ 1000*R^2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,sq,← mul_assoc]
    exact mul_le_mul ha hL (abs_nonneg _) (by linarith)
  linarith [mul_nonneg hc hU]

theorem direction_abs (e : Bool) : |direction e| = 1 := by cases e <;> norm_num [direction]
theorem liou_abs (G : R3) : |liou G| = 1 := abs_sign _

theorem Plan.sieve_point (P : Plan n p A D B) (e : Bool)
    (hl : 2*(6*D) < l) (hu : 2*(6*D) < k) (a : R3) (hf : f ∈ box n) (hg : g ∈ box n) :
    primeFlag f * rule l false (screen (6*D) a) g +
      penalty n p A f * rule l false (screen (6*D) a) g -
      direction e*(Weights.weight n p A f * signedScreen l (6*D) a g) -
      2*(penalty n p A f * rule k true (screen (6*D) a) g) ≤
    primeFlag f * pass (6*D) a e g + wildLoss p (6*A) f := by
  let d := direction e*liou g
  have hd : |d| ≤ 1 := by rw [show d = _ from rfl,abs_mul,direction_abs,liou_abs,mul_one]
  have hc := penalty_nonnegative P.toScales hf
  obtain ⟨h₀,h₁⟩ := prime_flag_bounds f
  have hh := (hits_bounds (screen (6*D) a) g).1
  have he :
      (primeFlag f + penalty n p A f - d*Weights.weight n p A f) * rule l false (screen (6*D) a) g -
      2*penalty n p A f * rule k true (screen (6*D) a) g ≤
      primeFlag f * ((1-d)*hits (screen (6*D) a) g) + wildLoss p (6*A) f := by
    by_cases hw : wild (6*A) f
    · rw [wildLoss,indicator,ite_eq_left hw,mul_one]
      have ht (g : R3) (hg : g ∈ box n) := P.ray.div g (box_spec.mp hg).1 (box_spec.mp hg).2.le
      exact parity_fallback h₀ h₁ hc (penalty_bound hf _ _) hd
        ((signal_abs _ _ _ _).trans (add_le_add le_rfl (ht f hf)))
        ((rule_tau (screen_list _ _) (box_spec.mp hg).1 _ _).trans (ht g hg))
        (screen_positive hu a g) hh (one_le_pow₀ (by norm_num))
    exact (parity_ineq h₀ hc hd (pointwise P.toScales hf hw) (screen_lower hl a g)
      (screen_upper hu a g) hh).trans (le_add_of_nonneg_right (defect_nn _ _ _))
  unfold d at he
  rw [pass,gateParity,signedScreen]
  linarith only [he]

theorem Plan.sieve_mean (P : Plan n p A D B) (H : Shifted n lam a) (e : Bool)
    (hl : 2*(6*D) < l) (hu : 2*(6*D) < k) :
    measured n lam a primeFlag (rule l false (screen (6*D) a)) +
      measured n lam a (penalty n p A) (rule l false (screen (6*D) a)) -
      direction e * measured n lam a (Weights.weight n p A) (signedScreen l (6*D) a) -
      2 * measured n lam a (penalty n p A) (rule k true (screen (6*D) a)) ≤
      measured n lam a primeFlag (pass (6*D) a e) + normal n a * mean n (wildLoss p (6*A)) := by
  have he := mean_mono (n := n) (fun f hf => P.sieve_point e hl hu a hf (H.2.2 f hf))
  rw [mean_sub,mean_sub,mean_add,mean_scale,mean_scale,mean_add] at he
  unfold measured joint
  linarith only [mul_le_mul_of_nonneg_left he (normal_nn n a)]

theorem Plan.raw (P : Plan n p A D B) (H : Shifted n lam a) (e : Bool) :
    4.824 ≤ measured n lam a primeFlag (pass (6*D) a e) := by
  obtain ⟨l,hl,hl',hv⟩ := P.lower_level H
  obtain ⟨k,hk,hk',hw⟩ := P.upper_level H
  have ht : theta n p ≤ reach n p := by unfold theta reach;omega
  have ha := P.rule_estimate (P.prime_dist H) (hl'.trans ht) (6*D) false
  have hb := P.rule_estimate (P.penalty_dist H) (hl'.trans ht) (6*D) false
  have hc := P.rule_estimate (P.penalty_dist H) hk' (6*D) true
  have hd := P.signal_estimate H hl'
  have he := P.sieve_mean H e hl hk
  have hw₀ := P.defect_small H (z := 6*A)
    (by have := P.small;have := P.ceilA;omega) (by have := P.floorA;omega)
  have hsign : direction e * measured n lam a (Weights.weight n p A) (signedScreen l (6*D) a)
      ≤ 0.000000001 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,direction_abs,one_mul];exact hd
  have hcost : 0 ≤ expense n p A ∧ expense n p A ≤ 0.2072 := P.cost_bound
  linarith only [he,hw₀,hsign,hcost.2,hv,mul_le_mul_of_nonneg_left hv hcost.1,
    mul_le_mul_of_nonneg_left hw hcost.1,(abs_le.mp ha).1,(abs_le.mp hb).1,(abs_le.mp hc).2]

theorem opposite_dvd (hl : lam = 1 ∨ lam = -1) (P a : R3) :
    P ∣ opposite lam a ↔ P ∣ a := by
  rw [opposite,dvd_neg]
  exact ⟨fun hd => by simpa only [sign_mul hl] using hd.mul_left (C lam),fun hd => hd.mul_left _⟩

theorem opposite_K (H : Shifted n lam a) : K (opposite lam a) n = K a n := by
  unfold K norming
  exact prod_congr rfl fun _ _ => by simp only [adj,extra,opposite_dvd H.1]

theorem joint_flip (H : Shifted n lam a) (u v : R3 → ℝ) :
    joint n lam a u v = joint n lam (opposite lam a) v u := by
  rw [joint,joint,mean,mean,← H.reindex (fun f => v f * u (shift lam (opposite lam a) f))]
  exact congrArg (· / _) (sum_congr rfl fun f _ => by rw [opposite_eq H.1,mul_comm])

theorem measured_flip (H : Shifted n lam a) (u v : R3 → ℝ) :
    measured n lam a u v = measured n lam (opposite lam a) v u := by
  rw [measured,measured,joint_flip H,normal,normal,opposite_K H]

theorem measured_left (n : ℕ) (lam : Field3) (a : R3) (u v w : R3 → ℝ) (c : ℝ) :
    measured n lam a (fun f => u f + c*v f) w =
    measured n lam a u w + c*measured n lam a v w := by
  simp only [measured,joint,add_mul,mul_assoc,mean_add,mean_scale,mul_add]
  ring

theorem measured_right (n : ℕ) (lam : Field3) (a : R3) (u v w : R3 → ℝ) (c : ℝ) :
    measured n lam a w (fun f => u f + c*v f) =
    measured n lam a w u + c*measured n lam a w v := by
  simp only [measured,joint,mul_add,mul_left_comm (w _) c,mean_add,mean_scale]
  ring

theorem prime_screen (hf : f ∈ box n) (hz : z < n) (a : R3) :
    primeFlag f ≤ hits (screen z a) f := by
  rw [primeFlag]
  split
  next hi => rw [hits_mem (rough_prime (box_spec.mp hf).1 hi
    (hz.trans_eq (box_spec.mp hf).2.symm))]
  exact (hits_bounds _ _).1

theorem Plan.reversed (P : Plan n p A D B) (H : Shifted n lam a)
    (hd : Distribution n (reach n p) 21 lam (opposite lam a) u (X/n))
    (hu : ∀ F ∈ box n, 0 ≤ u F) (hx : 0 ≤ X) :
    measured n lam a primeFlag u ≤ 4.001*X + 0.000000001 := by
  obtain ⟨m,hm,hm',hc⟩ := P.reverse_level H.flip
  have he := (abs_le.mp (P.rule_estimate hd hm' (n/5) true)).2
  rw [measured_flip H]
  have hle : measured n lam (opposite lam a) u primeFlag ≤
      measured n lam (opposite lam a) u (rule m true (screen (n/5) (opposite lam a))) := by
    refine mul_le_mul_of_nonneg_left (mean_mono fun f hf =>
      mul_le_mul_of_nonneg_left ?_ (hu _ hf)) (normal_nn _ _)
    exact (prime_screen (H.flip.2.2 f hf) (by have := P.huge;omega) _).trans (screen_upper hm _ _)
  linarith only [he,hle,mul_le_mul_of_nonneg_left hc hx]

namespace Tail

def slots (e : Bool) : ℕ := if e then 2 else 3
def quota (e : Bool) : ℕ := if e then 6 else 10
def share (e : Bool) : ℝ := if e then 1/2 else 1
def startAt (e : Bool) : ℕ := slots e + 5

theorem slot_range (e : Bool) : 2 ≤ slots e ∧ slots e ≤ 3 := by cases e <;> decide
theorem quota_pos (e : Bool) : (0:ℝ) < quota e := by cases e <;> norm_num [quota]
theorem share_nn (e : Bool) : 0 ≤ share e := by cases e <;> norm_num [share]
theorem share_one (e : Bool) : share e ≤ 1 := by cases e <;> norm_num [share]

def discount (n : ℕ) (e : Bool) : Profile :=
  fun s => 1 - (1/(quota e:ℝ))*picks (slots e) (third n) s
def earlyRow (z n : ℕ) (e : Bool) :=
  rowWeight z (slots e+3) (discount n e)
def laterRow (z : ℕ) (e : Bool) :=
  familyRow z (Icc (startAt e) 17) (fun _ => unweighted)
def profile (z n : ℕ) (e : Bool) (f : R3) :=
  earlyRow z n e f + share e * laterRow z e f

theorem discount_cap (e : Bool) (hn : 100 ≤ n) : capProf (slots e+3) n (discount n e) := by
  intro s hs
  have hx := slot_range e
  have hh := pick_small (slots e) (third n) (show s.card ≤ 6 by omega)
  have hv := (pick_bounds (slots e) (third n) s).1
  have hn' : (100:ℝ) ≤ n := by exact_mod_cast hn
  have hq : (1:ℝ) ≤ quota e := by cases e <;> norm_num [quota]
  have hp : (1:ℝ)/(quota e) ≤ 1 := (div_le_iff₀ (quota_pos e)).mpr (by linarith)
  rw [discount,abs_le]
  norm_num at hh
  constructor <;> linarith [mul_le_of_le_one_left hv hp,
    mul_nonneg (div_nonneg zero_le_one (quota_pos e).le) hv]

theorem discount_nn (hs : Simplex z (slots e+3) n s) :
    0 ≤ discount n e s := by
  have ht := hs.lower
  have he := hs.tot
  rw [discount,sub_nonneg,one_div,inv_mul_le_iff₀ (quota_pos e),mul_one]
  cases e
  · norm_num [slots,quota] at *
    exact pick_six hs.cnt (by unfold third;omega)
  norm_num [slots,quota] at *
  exact pick_five hs (by unfold third;omega)

theorem early_nonneg (hf : f ∈ box n) (z : ℕ) (e : Bool) : 0 ≤ earlyRow z n e f := by
  by_cases hh : om f = slots e + 3
  · have hc : ∀ hr : rough z f, Simplex z (slots e+3) n (degs f) :=
      fun hr => hh ▸ degs_simplex hf hr
    rw [earlyRow,rowWeight];split
    · exact mul_nonneg (census_nonneg _ _) (discount_nn (hc ‹_›))
    exact le_rfl
  rw [earlyRow,row_other (box_spec.mp hf).1 hh]

theorem later_nonneg (hf : f ∈ box n) (z : ℕ) (e : Bool) : 0 ≤ laterRow z e f :=
  family_nn hf fun _ _ _ _ => zero_le_one

theorem profile_nn (hf : f ∈ box n) (z : ℕ) (e : Bool) : 0 ≤ profile z n e f := add_nonneg
  (early_nonneg hf z e) (mul_nonneg (share_nn e) (later_nonneg hf z e))

theorem grid_discount (z : ℕ) (e : Bool) (hn : 0 < n) :
    (n:ℝ)*gridMass z (slots e+3) n (discount n e) =
      Digits.residue z n (third n) (slots e) (quota e) := by
  unfold discount
  rw [grid_sub,grid_const,grid_scale,one_mul,mul_sub,mul_left_comm (n:ℝ) (1/_),
    small_grid _ _ _ (by unfold third;omega),Digits.residue,moment,div_mul_eq_mul_div,one_mul]

theorem late_grid (z n : ℕ) (e : Bool) :
    (n:ℝ)*familyMass z n (Icc (startAt e) 17) (fun _ => unweighted) = late z (startAt e) n := by
  rw [familyMass,mul_sum,late];rfl

theorem late_nn (z j n : ℕ) : 0 ≤ late z j n := sum_nonneg fun _ _ => moment_nn _ _ _

def maxLoss (e : Bool) : ℝ := if e then 0.2349 else 0.1129

theorem bound (S : Scales n p A D) (e : Bool) :
    Digits.residue (6*D) n (third n) (slots e) (quota e) +
      share e*late (6*D) (startAt e) n ≤ maxLoss e := by
  cases e
  · simpa [slots,quota,share,startAt,maxLoss] using even_actual S.bigD S.evenD S.stableD
  simpa [slots,quota,share,startAt,maxLoss,div_eq_mul_inv,mul_comm] using
    odd_actual S.bigD S.evenD S.stableD

end Tail
open Tail

theorem Plan.loss (P : Plan n p A D B) (H : Shifted n lam a) (e : Bool) :
    measured n lam a primeFlag (Tail.profile (6*D) n e) ≤
      4.001*maxLoss e + 0.000000002 := by
  have hp := P.small
  have hx := P.floorD
  have hj := slot_range e
  have hh := P.huge
  have hn : 0 < n := by omega
  have hz : 4*p ≤ 6*D := by omega
  have he := grid_discount (6*D) e hn
  have h₀ : 0 ≤ Digits.residue (6*D) n (third n) (slots e) (quota e) := by
    rw [← he]; exact mul_nonneg (Nat.cast_nonneg _) (grid_nonneg fun _ hs => discount_nn hs)
  have h₁ := (P.single_dist H.flip hz (by omega : slots e + 3 ≤ 17)
    (discount_cap e (by omega : 100 ≤ n))).weaken
  have hearly : Distribution n (reach n p) 21 lam (opposite lam a) (earlyRow (6*D) n e)
      (Digits.residue (6*D) n (third n) (slots e) (quota e)/n) := by
    rw [← he,mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)]
    exact h₁
  have h₂ := P.reversed H hearly (fun _ hf => early_nonneg hf _ _) h₀
  have h₃ : Distribution n (reach n p) 21 lam (opposite lam a) (laterRow (6*D) e)
      (late (6*D) (startAt e) n/n) := by
    rw [← late_grid (6*D) n e,mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)]
    refine P.family_dist H.flip hz (Icc_subset_Icc (by unfold startAt;omega) le_rfl) ?_
    exact fun _ _ _ _ => by simp [unweighted]
  have h₄ := P.reversed H h₃ (fun _ hf => later_nonneg hf _ _) (late_nn _ _ _)
  unfold Tail.profile
  rw [measured_right]
  linarith only [h₂,mul_le_mul_of_nonneg_left h₄ (share_nn e),share_one e,Tail.bound P.toScales e]

namespace Tail

def capSet (e : Bool) : Finset ℕ := if e then {1,3} else {2,4}

def goalRow (z : ℕ) (e : Bool) (g : R3) : ℝ :=
  if Squarefree g ∧ om g ∈ capSet e ∧ rough z g then 1 else 0

def marked (z n k : ℕ) (g : R3) : ℝ :=
  if Squarefree g ∧ rough z g then picks k (third n) (degs g) else 0

theorem goal_nn (z : ℕ) (e : Bool) (g : R3) : 0 ≤ goalRow z e g := by
  unfold goalRow;split <;> norm_num

theorem marked_nn (z n k : ℕ) (g : R3) : 0 ≤ marked z n k g := by
  unfold marked
  split
  · exact (pick_bounds _ _ _).1
  exact le_rfl

theorem gate_tail (he : gateParity e g = 2) (hj : 1 ≤ om g) (hbad : om g ∉ capSet e) :
    om g = slots e + 3 ∨ startAt e ≤ om g := by
  by_cases hh : startAt e ≤ om g
  · exact Or.inr hh
  left
  unfold gateParity liou at he
  generalize om g = j at *
  have hu : j ≤ 7 := by unfold startAt at hh;have := slot_range e;omega
  cases e <;> interval_cases j <;> norm_num [slots,sign,direction,capSet,startAt] at *

theorem early_cover (hf : g ∈ box n) (hs : Squarefree g) (hr : rough z g)
    (he : om g = slots e+3) :
    1 ≤ Tail.profile z n e g + 1/(quota e:ℝ)*marked z n (slots e) g := by
  rw [Tail.profile,earlyRow,row_sf (box_spec.mp hf).1 hs he hr,discount,marked,
    ite_eq_left (show Squarefree g ∧ rough z g from ⟨hs,hr⟩)]
  linarith [mul_nonneg (share_nn e) (later_nonneg hf z e)]

theorem late_cover (hf : g ∈ box n) (hz : n < 18*(z+1)) (hs : Squarefree g) (hr : rough z g)
    (he : startAt e ≤ om g) :
    1 ≤ Tail.profile z n e g + 1/(quota e:ℝ)*marked z n (slots e) g := by
  have hi := mem_Icc.mpr (show startAt e ≤ om g ∧ om g ≤ 17 from ⟨he,om_bound hf hz hr⟩)
  have hc := (box_spec.mp hf).1
  have h₁ : laterRow z e g = 1 := by
    rw [laterRow,family_eq hc hi,row_sf hc hs rfl hr];rfl
  rw [Tail.profile,h₁,mul_one,marked,ite_eq_left (show Squarefree g ∧ rough z g from ⟨hs,hr⟩)]
  have ha := early_nonneg hf z e
  cases e
  · rw [share,ite_eq_right (by decide)]
    linarith [mul_nonneg (div_nonneg zero_le_one (quota_pos false).le)
      (pick_bounds (slots false) (third n) (degs g)).1]
  have hn : 0 < n := by
    have h := (degs_simplex hf hr).lower
    have h₀ : 7 ≤ om g := he
    have := Nat.mul_le_mul_left (z+1) h₀;omega
  have ht := pick_many (degs_simplex hf hr) he hn
  norm_num [slots,share,quota]
  linarith

theorem clean_cover (hf : g ∈ box n) (hz : n < 18*(z+1)) (hs : Squarefree g) (hr : rough z g)
    (hn : 0 < n) (e : Bool) :
    gateParity e g ≤ 2 * (goalRow z e g + Tail.profile z n e g +
      1/(quota e:ℝ)*marked z n (slots e) g) := by
  have h₀ := goal_nn z e g
  have h₁ := profile_nn hf z e
  have h₂ := mul_nonneg (div_nonneg zero_le_one (quota_pos e).le) (marked_nn z n (slots e) g)
  rcases gateParity_mem e g with he|he
  · linarith
  by_cases h : om g ∈ capSet e
  · rw [goalRow,ite_eq_left (show Squarefree g ∧ om g ∈ capSet e ∧ rough z g from ⟨hs,h,hr⟩)]
    linarith
  have hj := om_not_zero (box_spec.mp hf).1 (hn.trans_eq (box_spec.mp hf).2.symm)
  rcases gate_tail he hj h with h'|h'
  · linarith [early_cover hf hs hr h']
  linarith [late_cover hf hz hs hr h']

end Tail

theorem shared_prime (H : Shifted n lam a) (hf : f ∈ box n) (hi : Irreducible f)
    (hp : Unbal.primeIn P (shift lam a f)) (hd : P.natDegree < n) : ¬P ∣ a := by
  intro h
  have hx : P ∣ C lam*f := by
    have he := dvd_sub hp.2.2 h
    rwa [shift,add_sub_cancel_right] at he
  have hy : P ∣ f := by simpa only [sign_mul H.1] using hx.mul_left (C lam)
  have he := Unbal.prime_dvd hi ⟨hp.1,hp.2.1,hy⟩ (box_spec.mp hf).1
  exact hd.ne (by rw [he,(box_spec.mp hf).2])

theorem prime_rough (H : Shifted n lam a) (hf : f ∈ box n) (hi : Irreducible f)
    (hz : z < n) (hh : avoids (screen z a) (shift lam a f)) :
    rough z (shift lam a f) := by
  intro P hp
  by_contra! hd
  exact hh _ (mem_filter.mpr ⟨whole_mem.mpr ⟨hp.1,hp.2.1,hd⟩,
    shared_prime H hf hi hp (hd.trans_lt hz)⟩) hp.2.2

theorem point_remaining (S : Scales n p A D) (H : Shifted n lam a) (hf : f ∈ box n)
    (hi : Irreducible f) (e : Bool) :
    pass (6*D) a e (shift lam a f) ≤
    2*(goalRow (6*D) e (shift lam a f) + Tail.profile (6*D) n e (shift lam a f) +
      (1/(quota e:ℝ))*Tail.marked (6*D) n (slots e) (shift lam a f)) +
    wildLoss p (6*D) (shift lam a f) := by
  let g := shift lam a f
  have hg := H.2.2 f hf
  have hh : 0 ≤ goalRow (6*D) e g + Tail.profile (6*D) n e g +
      (1/(quota e:ℝ))*Tail.marked (6*D) n (slots e) g := add_nonneg
    (add_nonneg (goal_nn _ _ _) (profile_nn hg _ _))
      (mul_nonneg (div_nonneg zero_le_one (quota_pos e).le) (marked_nn _ _ _ _))
  rw [pass,hits]
  split
  next ht =>
    rw [mul_one]
    obtain ⟨_,_,_,_,_,_,_,_⟩ := S
    have hr := prime_rough H hf hi (by omega) ht
    by_cases hw : wild (6*D) g
    · exact (gateParity_le _ _).2.trans
        (le_add_of_nonneg_of_le (mul_nonneg (by norm_num) hh) ((by norm_num : (2:ℝ) ≤ 1000).trans
          (defect_ge hw p)))
    have hs := sf_rough (box_spec.mp hg).1 hr hw
    exact (clean_cover hg (by omega) hs hr (by omega) e).trans
      (le_add_of_nonneg_right (defect_nn _ _ _))
  rw [mul_zero]
  exact add_nonneg (mul_nonneg (by norm_num) hh) (defect_nn _ _ _)

theorem Plan.remove_tail (P : Plan n p A D B) (H : Shifted n lam a) (e : Bool) :
    4.824 ≤ 2 * (measured n lam a primeFlag (goalRow (6*D) e) +
      (4.001*maxLoss e + 0.000000002) +
      (1/(quota e:ℝ))*measured n lam a primeFlag (Tail.marked (6*D) n (slots e))) + 0.000000001 := by
  let g := shift lam a
  let goal := goalRow (6*D) e
  let Y := Tail.profile (6*D) n e
  let V := Tail.marked (6*D) n (slots e)
  let R := wildLoss p (6*D)
  have hsum : mean n (fun f => primeFlag f * pass (6*D) a e (g f)) ≤
      mean n (fun f => 2 * (primeFlag f*goal (g f) + primeFlag f*Y (g f) +
        1/(quota e:ℝ)*(primeFlag f*V (g f))) + R (g f)) := by
    refine mean_mono fun f hf => ?_
    by_cases hi : Irreducible f
    · simp only [primeFlag,hi,ite_true,one_mul]
      exact point_remaining P.toScales H hf hi e
    simp only [primeFlag,hi,ite_false,zero_mul,add_zero,mul_zero,zero_add]
    exact defect_nn _ _ _
  have hr : mean n (fun f => R (g f)) = mean n R := by
    unfold mean g;rw [H.reindex]
  rw [mean_add,mean_scale,mean_add,mean_add,mean_scale,hr] at hsum
  have hc : measured n lam a primeFlag (pass (6*D) a e) ≤ 2 *
      (measured n lam a primeFlag goal + measured n lam a primeFlag Y +
        (1/(quota e:ℝ))*measured n lam a primeFlag V) + normal n a * mean n R := by
    unfold measured joint
    unfold g at hsum
    linarith only [mul_le_mul_of_nonneg_left hsum (normal_nn n a)]
  have hl := P.loss H e
  have hq := P.defect_small H (z := 6*D) (by have := P.floorD;have := P.small;omega)
    (by have := P.ceilD;have := P.huge;omega)
  unfold goal Y V R at hc
  linarith only [P.raw H e,hl,hq,hc]
