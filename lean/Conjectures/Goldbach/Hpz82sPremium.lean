import Mathlib.Tactic.LinearCombination
import Conjectures.Goldbach.Hpz82sGate
import Conjectures.Goldbach.Hpz82sCharge
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/- We use the published Gate and Charge lemmas from the same series. -/
open Finset
namespace Premium82
variable {h : ℕ}
def gap (E : Fin (h+1) → ℤ) (i : Fin h) := E i.castSucc - E i.succ

theorem expand (E : Fin (h+1) → ℤ) :
    ∃ c : ℤ, ∀ i, E i = c + ∑ j : Fin h, if i ≤ j.castSucc then gap E j else 0 := by
  refine ⟨E 0 - ∑ j, gap E j, ?_⟩
  intro i
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    have step : (∑ j : Fin h, if i.castSucc ≤ j.castSucc then gap E j else 0) =
        (∑ j : Fin h, if i.succ ≤ j.castSucc then gap E j else 0) + gap E i := by
      have p (j : Fin h) : (if i.castSucc ≤ j.castSucc then gap E j else 0) =
          (if i.succ ≤ j.castSucc then gap E j else 0) + (if i=j then gap E j else 0) := by
        split_ifs <;> simp_all <;> omega
      simp_rw [p]
      rw [sum_add_distrib,sum_ite_eq,if_pos (mem_univ _)]
    rw [step] at ih
    unfold gap at *
    omega

def top (σ : Equiv.Perm (Fin (h+1))) (j : Fin h) := (Iic j.castSucc).image σ
theorem cardTop (σ : Equiv.Perm (Fin (h+1))) (j : Fin h) : (top σ j).card=j.val+1 := by
  rw [top,card_image_of_injective _ σ.injective, Fin.card_Iic];rfl
theorem inTop (σ : Equiv.Perm (Fin (h+1))) (j : Fin h) (x : Fin (h+1)) :
    x ∈ top σ j ↔ σ.symm x ≤ j.castSucc := by
  simp [top,Equiv.apply_eq_iff_eq_symm_apply]

theorem coef {N s i b : ℕ} (hs : s ≤ N) (hi : i ≤ N) (bs : b ≤ s) (bi : b ≤ i) :
    (N : ℤ)*b - (s : ℤ)*i ≤ ((min i s * (N - max i s) : ℕ) : ℤ) := by
  have le : b ≤ min i s := le_min bi bs
  have m := Nat.mul_le_mul_left N le
  have z : (N : ℤ)*b ≤ (N:ℤ)*↑(min i s) := by exact_mod_cast m
  rw [Nat.cast_mul,Nat.cast_sub (max_le hi hs)]
  rcases le_total i s with k|k
  · rw [min_eq_left k, max_eq_right k] at *
    linarith
  · rw [min_eq_right k, max_eq_left k] at *
    linarith

theorem bound (e : Fin (h+1) → ℤ) (σ : Equiv.Perm (Fin (h+1)))
    (anti : Antitone (e ∘ σ)) (hz : ∑ i, e i = 0) (S : Finset (Fin (h+1))) :
    ((h+1 : ℕ):ℤ) * (∑ i ∈ S,e i) ≤
    ∑ j : Fin h, ((min (j.val+1) S.card * (h+1 - max (j.val+1) S.card) : ℕ):ℤ) * gap (e ∘ σ) j := by
  obtain ⟨c,hc⟩ := expand (e ∘ σ)
  have ee (x) : e x = c + ∑ j : Fin h, if x ∈ top σ j then gap (e ∘ σ) j else 0 := by
    simpa only [Function.comp_apply,Equiv.apply_symm_apply,inTop] using hc (σ.symm x)
  have ex (U : Finset (Fin (h+1))) :
      ∑ i ∈ U,e i = U.card*c + ∑ j : Fin h, ((U ∩ top σ j).card:ℤ)*gap (e ∘ σ) j := by
    rw [sum_congr rfl (fun x (_:x ∈ U) => ee x),sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_filter, sum_const,nsmul_eq_mul,filter_mem_eq_inter]
  have z := ex univ
  simp only [hz,card_univ,Fintype.card_fin,univ_inter,cardTop] at z
  rw [ex]
  have id : ((h+1:ℕ):ℤ) * (↑S.card*c + ∑ j : Fin h, ((S ∩ top σ j).card:ℤ)*gap (e ∘ σ) j) =
      ∑ j : Fin h, (((h+1:ℕ):ℤ)*↑(S ∩ top σ j).card - (S.card:ℤ)*↑(j.val+1:ℕ))*gap (e ∘ σ) j := by
    simp_rw [sub_mul,mul_assoc]
    rw [sum_sub_distrib,← mul_sum,← mul_sum]
    linear_combination -(S.card:ℤ) * z
  rw [id]
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (anti j.castSucc_lt_succ.le))
  apply coef
  · simpa using card_le_univ S
  · omega
  · exact card_le_card inter_subset_left
  · rw [← cardTop σ j]
    exact card_le_card inter_subset_right

theorem positive (e : Fin (h+1) → ℤ) (σ : Equiv.Perm (Fin (h+1)))
    (anti : Antitone (e ∘ σ)) (hz : ∑ i, e i = 0) (j : Fin h)
    (hj : 0 < gap (e ∘ σ) j) : 0 < ∑ i ∈ top σ j, e i := by
  by_contra! hn
  have low : e (σ j.castSucc) ≤ 0 := by
    by_contra! hp
    have ha : 0 < ∑ i ∈ top σ j, e i := by
      apply sum_pos
      · intro x hx
        have le := anti ((inTop σ j x).mp hx)
        simp only [Function.comp_apply,Equiv.apply_symm_apply] at le
        exact hp.trans_le le
      · rw [← card_pos,cardTop];omega
    exact hn.not_gt ha
  have next : e (σ j.succ) < 0 := lt_of_lt_of_le (sub_pos.mp hj) low
  have neg : ∑ i ∈ (top σ j)ᶜ, e i < 0 := by
    apply sum_neg
    · intro x hx
      have hi : j.succ ≤ σ.symm x := by
        have := mt (inTop σ j x).mpr (mem_compl.mp hx)
        exact Nat.succ_le_of_lt (show j.val < (σ.symm x).val from lt_of_not_ge this)
      have le := anti hi
      simp only [Function.comp_apply,Equiv.apply_symm_apply] at le
      exact le.trans_lt next
    · refine ⟨σ j.succ,mem_compl.mpr ?_⟩
      rw [inTop,Equiv.symm_apply_apply]
      exact not_le.mpr j.castSucc_lt_succ
  have Z := sum_compl_add_sum (top σ j) e
  omega

end Premium82
open Premium82

theorem Conjectures.Goldbach.Hpz82sPremium : (by
  classical
  exact
    ∀ (h d n : ℕ) (a : Fin d → Fin (n+1) → ℤ)
      (f : Fin d → Fin (n+1) → Fin (h+1)) (t : Fin (h+1) → ℤ),
      (∀ j, StrictMono (a j)) →
      let Q := fun g : Fin d → Fin (n+1) → Fin (h+1) => ∀ j i,
        (Finset.univ.filter fun x => g j x = i).card =
        (Finset.univ.filter fun x => f j x = i).card
      let e := fun (g : Fin d → Fin (n+1) → Fin (h+1)) (i : Fin (h+1)) =>
        (∑ j, ∑ x ∈ Finset.univ.filter (fun x => g j x = i), a j x) - t i
      (∑ i, e f i) = 0 →
      (∀ S : Finset (Fin (h+1)), ∃ g, Q g ∧ (∑ i ∈ S, e g i) ≤ 0) →
      ∃ g, Q g ∧ ∀ S : Finset (Fin (h+1)),
        let w := fun i : Fin h => min (i.val+1) S.card * (h+1 - max (i.val+1) S.card)
        ∃ (T : Finset (Fin h)) (z : ↥T → Fin d × Fin n), Function.Injective z ∧
          ((h+1 : ℕ) : ℤ) * (∑ i ∈ S, e g i) ≤
            ∑ i : ↥T, (w i.val : ℤ) * (a (z i).1 (z i).2.succ - a (z i).1 (z i).2.castSucc)) := by
  classical
  intro h d n a f t ha Q e hf hs
  obtain ⟨g,hg,gate⟩ := Conjectures.Goldbach.Hpz82sGate h d n a f t ha hf hs
  refine ⟨g,hg,?_⟩
  have total (w : Fin d → Fin (n+1) → Fin (h+1)) :
      (∑ i,e w i) = (∑ j,∑ x,a j x) - ∑ i,t i := by
    unfold e
    rw [sum_sub_distrib,sum_comm]
    simp_rw [sum_fiberwise]
  have hz : ∑ i, e g i = 0 := (total g).trans ((total f).symm.trans hf)
  let σ := Tuple.sortDesc (e g)
  have anti : Antitone (e g ∘ σ) := Tuple.antitone_sortDesc _
  let E (x) := -((e g (σ x)):ℝ)
  have mono : Monotone E := by
    intro i j ij
    exact neg_le_neg (Int.cast_le.mpr (anti ij))
  let M := Fintype.card (Fin d × Fin n)
  let P : Fin M ≃ Fin d × Fin n := (Fintype.equivFin _).symm
  let b (y : Fin d × Fin n) := a y.1 y.2.succ - a y.1 y.2.castSucc
  let lo (y : Fin d × Fin n) := g y.1 y.2.castSucc
  let hi (y : Fin d × Fin n) := g y.1 y.2.succ
  let good (y) := e g (hi y) - e g (lo y) ≤ b y
  let u (k) := σ.symm (hi (P k))
  let v (k) := if good (P k) then σ.symm (lo (P k)) else u k
  have hb (k) : 0 ≤ (b (P k):ℝ) ∧ E (v k) - E (u k) ≤ (b (P k):ℝ) := by
    have nn : 0 ≤ (b (P k):ℝ) := by
      exact_mod_cast (show 0 ≤ b (P k) from sub_nonneg.mpr
        ((ha (P k).1) (P k).2.castSucc_lt_succ).le)
    refine ⟨nn,?_⟩
    unfold v
    split
    · rename_i hgood
      simp only [E,u,Equiv.apply_symm_apply,neg_sub_neg]
      exact_mod_cast (show e g (hi (P k)) - e g (lo (P k)) ≤ b (P k) from hgood)
    · rwa [sub_self]
  have eq (i : Fin h) : E i.succ - E i.castSucc = (gap (e g ∘ σ) i:ℝ) := by
    simp [E,gap]; ring
  have cover (i : Fin h) (hp : 0 < E i.succ - E i.castSucc) :
      ∃ k, u k ≤ i.castSucc ∧ i.succ ≤ v k := by
    rw [eq] at hp
    obtain ⟨j,x,hl,hh,bd⟩ := gate (top σ i) (positive (e g) σ anti hz i (Int.cast_pos.mp hp))
    refine ⟨P.symm (j,x),?_⟩
    unfold v u
    rw [P.apply_symm_apply,if_pos (show good (j,x) from bd)]
    refine ⟨(inTop σ i _).mp hh,?_⟩
    have hlt := lt_of_not_ge (mt (inTop σ i _).mpr hl)
    exact Nat.succ_le_of_lt (show i.val < (σ.symm (lo (j,x))).val from hlt)
  intro S w
  obtain ⟨T,z,inj,_,le⟩ := Conjectures.Goldbach.Hpz82sCharge h M E u v
    (fun k => (b (P k):ℝ)) mono hb cover (fun i => (w i:ℝ)) (fun i => Nat.cast_nonneg _)
  refine ⟨T,P ∘ z,P.injective.comp inj,(bound (e g) σ anti hz S).trans ?_⟩
  change (∑ i, (w i:ℝ)*(E i.succ - E i.castSucc)) ≤ ∑ i : ↥T, (w i.val:ℝ)*(b (P (z i)):ℝ) at le
  simp_rw [eq] at le
  change (∑ i, (w i:ℤ) * gap (e g ∘ σ) i) ≤ ∑ i : ↥T, (w i.val:ℤ)*b (P (z i))
  exact_mod_cast le
