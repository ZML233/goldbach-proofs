import Mathlib
import Conjectures.TwinPrimes.OddtwinLowWeightedParityModel
import Conjectures.TwinPrimes.OddtwinLowSquareCoefficient

section

open Finset
namespace LowSquareSupport
variable {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → ℝ)

def small (r : ℝ) (f : Finset ι → ℝ) : Prop :=
  ∀ L : (Finset ι → ℝ) →ₗ[ℝ] ℝ,
    (∀ A : Finset ι, (∑ i ∈ A, w i) ≤ r →
      L (fun V => if A ⊆ V then (1:ℝ) else 0) = 0) → L f = 0

theorem prod_small (hw : ∀ i, 0 ≤ w i) {r s : ℝ} {f g : Finset ι → ℝ}
    (hf : small w r f) (hg : small w s g) : small w (r+s) (fun V => f V * g V) := by
  intro L hL
  let M (z : Finset ι → ℝ) : (Finset ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u => L (fun V => z V * u V)
      map_add' := by
        intro u v
        rw [← map_add]
        congr 1
        ext V
        simp [mul_add]
      map_smul' := by
        intro a u
        simp only [RingHom.id_apply,← map_smul]
        congr 1
        ext V
        simp only [Pi.smul_apply,smul_eq_mul]
        ring }
  apply hg (M f)
  intro A ha
  let z := fun V : Finset ι => if A ⊆ V then (1:ℝ) else 0
  change L (fun V => f V * z V) = 0
  simp_rw [mul_comm (f _) (z _)]
  apply hf (M z)
  intro B hb
  have hs : (∑ i ∈ A ∪ B, w i) ≤ r+s := by
    have h0 : 0 ≤ ∑ i ∈ A ∩ B, w i := sum_nonneg fun i _ => hw i
    have eq : (∑ i ∈ A ∪ B,w i) + (∑ i ∈ A ∩ B,w i) = (∑ i ∈ A,w i) + ∑ i ∈ B,w i := sum_union_inter
    linarith
  change L (fun V => z V * if B ⊆ V then (1:ℝ) else 0) = 0
  convert hL _ hs using 2
  ext V
  simp only [z,union_subset_iff]
  split_ifs <;> simp_all

theorem sum_small {α : Type} {r : ℝ} (S : Finset α) (f : α → Finset ι → ℝ)
    (h : ∀ a ∈ S, small w r (f a)) :
    small w r (fun V => ∑ a ∈ S, f a V) := by
  intro L hL
  have e : (fun V => ∑ a ∈ S, f a V) = ∑ a ∈ S, f a := by
    ext V
    simp [Finset.sum_apply]
  rw [e,map_sum]
  exact sum_eq_zero fun a ha => h a ha L hL

theorem mono_small {r s : ℝ} (hrs : r ≤ s) {f : Finset ι → ℝ} (hf : small w r f) :
    small w s f := fun L hL => hf L fun A hA => hL A (hA.trans hrs)

theorem basic {r : ℝ} (S : Finset ι) (a : ℝ)
    (h : a ≠ 0 → (∑ i ∈ S, w i) ≤ r) :
    small w r (fun V => if S ⊆ V then a else 0) := by
  intro L hL
  by_cases ha : a = 0
  · rw [ha]
    simp only [ite_self]
    exact map_zero L
  have e : (fun V : Finset ι => if S ⊆ V then a else 0) =
      a • (fun V : Finset ι => if S ⊆ V then (1:ℝ) else 0) := by
    ext V
    simp [mul_ite]
  rw [e,map_smul,hL _ (h ha),smul_zero]

noncomputable def alt (V : Finset ι) :=
  ∑ S ∈ V.powerset, (-1:ℝ)^S.card * min 1 (max (8/100 - ∑ i ∈ S, w i) 0 / (56/1000))

theorem alt_small (T : Finset ι) :
    small w (8/100) (fun V => alt w (V ∩ T)) := by
  let a := fun S : Finset ι => (-1:ℝ)^S.card *
    min 1 (max (8/100 - ∑ i ∈ S, w i) 0 / (56/1000))
  have he : (fun V => alt w (V ∩ T)) =
      (fun V => ∑ S ∈ T.powerset, if S ⊆ V then a S else 0) := by
    funext V
    rw [← sum_filter]
    have eq : (T.powerset.filter fun S => S ⊆ V) = (V ∩ T).powerset := by
      ext S
      simp [subset_inter_iff,and_comm]
    rw [eq]
    rfl
  rw [he]
  apply sum_small w T.powerset (fun S V => if S ⊆ V then a S else 0)
  intro S _
  apply basic
  intro hn
  by_contra! h
  apply hn
  simp [a,max_eq_right (sub_nonpos.mpr h.le)]

theorem cancel {r : ℝ} {f : Finset ι → ℝ} (hf : small w r f)
    (U : Finset ι) (hu : r < ∑ i ∈ U, w i) :
    (∑ V ∈ U.powerset, (-1:ℝ)^(U.card-V.card)*f V) = 0 := by
  let L : (Finset ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g => ∑ V ∈ U.powerset, (-1:ℝ)^(U.card-V.card)*g V
      map_add' := by intros; simp [mul_add,sum_add_distrib]
      map_smul' := by
        intro a g
        simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum]
        exact sum_congr rfl fun V _ => by ring }
  apply hf L
  intro A hA
  have hn : A ≠ U := by rintro rfl; linarith
  by_cases ha : A ⊆ U
  · have him : ∃ i ∈ U, i ∉ A := by
      by_contra! h
      exact hn (Subset.antisymm ha h)
    obtain ⟨i,hi,hia⟩ := him
    let F := fun V : Finset ι => (-1:ℝ)^(U.card-V.card)*(if A ⊆ V then (1:ℝ) else 0)
    change ∑ V ∈ U.powerset, F V = 0
    have eq : U.powerset = (insert i (U.erase i)).powerset := by rw [insert_erase hi]
    rw [eq,sum_powerset_insert (notMem_erase i U),← sum_add_distrib]
    apply sum_eq_zero
    intro V hv
    have hs := mem_powerset.mp hv
    have hn : i ∉ V := fun h => notMem_erase i U (hs h)
    have hlt := card_le_card hs
    rw [card_erase_of_mem hi] at hlt
    have hp := card_pos.mpr (show U.Nonempty from ⟨_,hi⟩)
    have eq : A ⊆ insert i V ↔ A ⊆ V := by
      constructor
      · intro h j hj
        exact (mem_insert.mp (h hj)).resolve_left (fun he => hia (he ▸ hj))
      · exact fun h => h.trans (subset_insert _ _)
    unfold F
    simp only [card_insert_of_notMem hn,eq]
    rw [show U.card - V.card =
        U.card - (V.card+1) + 1 by omega,pow_succ]
    ring
  · change ∑ V ∈ U.powerset, (-1:ℝ)^(U.card-V.card)*(if A ⊆ V then (1:ℝ) else 0) = 0
    apply sum_eq_zero
    intro V hv
    rw [if_neg (fun h => ha (h.trans (mem_powerset.mp hv))),mul_zero]

theorem support (c : ℝ) (hw : ∀ i, 0 ≤ w i) (U : Finset ι)
    (hu : 184/1000 < ∑ i ∈ U, w i) :
    (∑ V ∈ U.powerset, (-1:ℝ)^(U.card-V.card) *
      (c * (alt w V)^2 + ∑ i ∈ V, if w i ≤ 24/1000 then
        w i * (alt w (V.erase i))^2 else 0)) = 0 := by
  apply cancel w _ U hu
  let G := fun i V => (if ({i} : Finset ι) ⊆ V then
      (if w i ≤ 24/1000 then w i else 0) else 0) * (alt w (V.erase i))^2
  have hg (i) : small w (184/1000) (G i) := by
    have h1 : small w (24/1000) (fun V => if ({i} : Finset ι) ⊆ V then
        (if w i ≤ 24/1000 then w i else 0) else 0) := by
      apply basic
      intro h
      simpa using (show w i ≤ 24/1000 by by_contra hh; simp [hh] at h)
    have h2 : small w (8/100) (fun V => alt w (V.erase i)) := by
      have he : (fun V : Finset ι => V.erase i) =
          (fun V : Finset ι => V ∩ univ.erase i) := by
        ext V j
        simp [and_comm]
      have eq := congrArg (fun g : Finset ι → Finset ι => fun V => alt w (g V)) he
      exact eq.symm ▸ alt_small w (univ.erase i)
    unfold G
    simp only [sq]
    exact mono_small w (by norm_num : 24/1000 + (8/100 + 8/100) ≤ (184/1000:ℝ))
      (prod_small w hw h1 (prod_small w hw h2 h2))
  have hv (V : Finset ι) :
      (∑ i ∈ V, if w i ≤ 24/1000 then w i * (alt w (V.erase i))^2 else 0) =
      ∑ i, G i V := by
    rw [← sum_subset (subset_univ V) (f := fun i => G i V)
      (fun i _ hi => by simp [G,hi])]
    exact sum_congr rfl fun i hi => by simp [G,hi,ite_mul]
  have h0 : small w (8/100) (alt w) := by simpa using alt_small w univ
  have hsq : small w (184/1000) (fun V => (alt w V)^2) := by
    simp only [sq]
    exact mono_small w (by norm_num : 8/100 + 8/100 ≤ (184/1000:ℝ)) (prod_small w hw h0 h0)
  intro L hL
  simp_rw [hv]
  change L (c • (fun V => (alt w V)^2) + (fun V => ∑ i, G i V)) = 0
  rw [map_add,map_smul,hsq L hL,sum_small w univ G (fun i _ => hg i) L hL,smul_zero,zero_add]
end LowSquareSupport

namespace DswLeastPrime.Weighted
noncomputable section
def scale (κ : ℝ) : ℝ := 8 ^ ⌊1/κ⌋₊
lemma scale_pos (κ : ℝ) : 0 < scale κ := by unfold scale; positivity


end
end DswLeastPrime.Weighted
end

section
open Finset TPLowSq
open scoped Classical
noncomputable section
namespace RemainderLift

def W (c : ℝ) (n : ℕ) (m : Multiset ℕ) : ℝ :=
  c * (A m (probe n))^2 + (m.map (fun j : ℕ =>
    if (j:ℝ)/n ≤ 24/1000 then (j:ℝ)/n * (A (m.erase j) (probe n))^2 else 0)).sum

def tr (f : Multiset ℕ → ℝ) (m : Multiset ℕ) :=
  (m.powerset.map (fun s => (-1:ℝ)^s.card * f s)).sum

lemma tr_cons (f : Multiset ℕ → ℝ) (j : ℕ) (m : Multiset ℕ) :
    tr f (j ::ₘ m) = tr (fun s => f s - f (j ::ₘ s)) m := by
  unfold tr
  rw [Multiset.powerset_cons,Multiset.map_add,Multiset.sum_add,Multiset.map_map]
  simp only [Function.comp_apply,Multiset.card_cons,pow_succ,mul_neg_one,
    neg_mul,Multiset.sum_map_neg,mul_sub,Multiset.sum_map_sub]
  rw [sub_eq_add_neg]

lemma tr_sub (f g : Multiset ℕ → ℝ) (m : Multiset ℕ) :
    tr (fun s => f s - g s) m = tr f m - tr g m := by
  simp [tr,mul_sub,Multiset.sum_map_sub]

lemma inv (f : Multiset ℕ → ℝ) (m : Multiset ℕ) : tr (tr f) m = f m := by
  induction m using Multiset.induction_on generalizing f with
  | empty => simp [tr]
  | @cons j m ih =>
    rw [tr_cons]
    have e : (fun s => tr f s - tr f (j ::ₘ s)) = tr (fun s => f (j ::ₘ s)) := by
      funext s
      rw [tr_cons,tr_sub]
      ring
    rw [e,ih]

lemma tr_as {ι : Type} [DecidableEq ι] (d : ι → ℕ) (U : Finset ι) (f : Multiset ℕ → ℝ) :
    tr f (U.val.map d) = ∑ V ∈ U.powerset, (-1:ℝ)^V.card * f (V.val.map d) := by
  induction U using Finset.induction_on generalizing f with
  | empty => simp [tr]
  | @insert x U hx ih =>
    rw [sum_powerset_insert hx,show (insert x U).val = x ::ₘ U.val from
      Multiset.ndinsert_of_notMem (show x ∉ U.val from hx),Multiset.map_cons,tr_cons,ih]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro V hv
    have hn : x ∉ V := fun h => hx (mem_powerset.mp hv h)
    rw [card_insert_of_notMem hn,show (insert x V).val = x ::ₘ V.val from
      Multiset.ndinsert_of_notMem (show x ∉ V.val from hn),Multiset.map_cons,pow_succ]
    ring

lemma W_as {ι : Type} [DecidableEq ι] [Fintype ι] (d : ι → ℕ) (V : Finset ι)
    (n : ℕ) (c : ℝ) :
    W c n (V.val.map d) =
      c*(LowSquareSupport.alt (fun i => (d i:ℝ)/n) V)^2 +
        ∑ i ∈ V, if (d i:ℝ)/n ≤ 24/1000 then (d i:ℝ)/n *
          (LowSquareSupport.alt (fun i => (d i:ℝ)/n) (V.erase i))^2 else 0 := by
  have h (S : Finset ι) : A (S.val.map d) (probe n) =
      LowSquareSupport.alt (fun i => (d i:ℝ)/n) S := by
    rw [← as_labels]
    unfold LowSquareSupport.alt
    exact sum_congr rfl fun T _ => by simp only [← sum_div,← Nat.cast_sum,probe,bump]
  unfold W
  rw [h,Multiset.map_map]
  congr 1
  change (∑ i ∈ V, if (d i:ℝ)/n ≤ 24/1000 then (d i:ℝ)/n *
    (A ((V.val.map d).erase (d i)) (probe n))^2 else 0) = _
  apply sum_congr rfl
  intro i hi
  have he := h (V.erase i)
  rw [show (V.erase i).val = V.val.erase i from rfl,
    Multiset.map_erase_of_mem d _ (show i ∈ V.val from hi)] at he
  rw [he]

lemma tr_alt {ι : Type} [DecidableEq ι] (d : ι → ℕ) (U : Finset ι) (f : Multiset ℕ → ℝ) :
    tr f (U.val.map d) = (-1:ℝ)^U.card *
      (∑ V ∈ U.powerset, (-1:ℝ)^(U.card - V.card) * f (V.val.map d)) := by
  rw [tr_as,mul_sum]
  apply sum_congr rfl
  intro V hv
  have h := card_le_card (mem_powerset.mp hv)
  have e : (-1:ℝ)^U.card = (-1:ℝ)^V.card * (-1:ℝ)^(U.card-V.card) := by
    rw [← pow_add,Nat.add_sub_of_le h]
  rw [e,← mul_assoc,mul_assoc ((-1:ℝ)^V.card),← mul_pow]
  norm_num

lemma W_high (c : ℝ) (n : ℕ) (m : Multiset ℕ) (hm : 184/1000 < (m.sum:ℝ)/n) :
    tr (W c n) m = 0 := by
  let d := len m
  let U := (univ : Finset ↥(marks m))
  have h : U.val.map d = m := stored m
  have hs : (∑ i ∈ U,(d i:ℝ)/n) = (m.sum:ℝ)/n := by
    rw [← sum_div,← Nat.cast_sum]
    exact congrArg (fun k : Multiset ℕ => (k.sum:ℝ)/n) h
  have hc := LowSquareSupport.support (fun i => (d i:ℝ)/n) c (by intro i; positivity)
    U (hm.trans_eq hs.symm)
  calc
    _ = tr (W c n) (U.val.map d) := by rw [h]
    _ = 0 := by rw [tr_alt]; simp only [W_as,hc,mul_zero]

lemma W_low (c : ℝ) (hc : 0 < c) (n : ℕ) (m : Multiset ℕ) (hm : (m.sum:ℝ)/n ≤ 24/1000) :
    tr (W c n) m = c - (m.sum:ℝ)/n := by
  let d := len m
  let U := (univ : Finset ↥(marks m))
  have h : U.val.map d = m := stored m
  have hs : (∑ i ∈ U,(d i:ℝ)/n) = (m.sum:ℝ)/n := by
    rw [← sum_div,← Nat.cast_sum]
    exact congrArg (fun k : Multiset ℕ => (k.sum:ℝ)/n) h
  have hl := Conjectures.TwinPrimes.OddtwinLowSquareCoefficient c hc n m U (hs.trans_le hm)
  calc
    _ = tr (W c n) (U.val.map d) := by rw [h]
    _ = _ := by
      rw [tr_alt,← hs]
      simp only [W_as]
      refine (congrArg (fun z => (-1:ℝ)^U.card*z) hl).trans ?_
      dsimp only
      rw [← mul_assoc]
      have hp : (-1:ℝ)^U.card * (-1:ℝ)^U.card = 1 := by rw [← mul_pow]; norm_num
      exact (congrArg (fun z => z * (c - ∑ i ∈ U, (d i:ℝ)/n)) hp).trans (one_mul _)

def band (c : ℝ) (n : ℕ) (m : Multiset ℕ) :=
  if (m.sum:ℝ)/n ∈ Set.Ico (0:ℝ) (6/25) then (m.sum:ℝ)/n-c else 0

def rem (c : ℝ) (n : ℕ) (m : Multiset ℕ) := band c n m + tr (W c n) m

lemma rem_low (c : ℝ) (hc : 0 < c) (n : ℕ) (m : Multiset ℕ)
    (h : (m.sum:ℝ)/n ≤ 24/1000) : rem c n m = 0 := by
  rw [rem,W_low c hc n m h,band,if_pos (show (m.sum:ℝ)/n ∈ Set.Ico (0:ℝ) (6/25)
    from ⟨by positivity,by linarith⟩)]
  ring

lemma centered (c : ℝ) (n : ℕ) (m : Multiset ℕ) :
    tr (rem c n) m = tr (band c n) m + W c n m := by
  rw [← inv (W c n) m]
  simp only [tr,rem,mul_add,Multiset.sum_map_add]
end RemainderLift
end
end

