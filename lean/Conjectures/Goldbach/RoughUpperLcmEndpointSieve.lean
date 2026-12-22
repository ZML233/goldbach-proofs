import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Harmonic.Bounds

namespace Tr
open Finset

theorem progressionBlocks (M Q : ℕ) (ok : ℕ → Prop) [DecidablePred ok] (hq : 0 < Q)
    (h : ∀ i, ok (i+Q) ↔ ok i) :
    |(((range M).filter ok).card:ℝ) - M * ((((range Q).filter ok).card:ℝ) / Q)| ≤
      (((range Q).filter ok).card:ℝ) := by
  let A (n : ℕ) := (((range n).filter ok).card:ℝ)
  have eq (n : ℕ) : A n = ∑ i ∈ range n, if ok i then (1:ℝ) else 0 := by
    rw [← sum_filter]
    simp [A]
  have step (n : ℕ) : A (Q+n) = A Q + A n := by
    rw [eq,eq,eq,sum_range_add]
    congr 1
    refine sum_congr rfl (fun i _ => ?_)
    simp only [Nat.add_comm Q i,h]
  have full (j : ℕ) : A (j*Q) = j * A Q := by
    induction j with
    | zero => simp [A]
    | succ j ih =>
      rw [Nat.succ_mul,Nat.add_comm,step,ih,Nat.cast_succ,add_mul,one_mul,add_comm]
  have monoA : Monotone A := by
    intro n m hnm
    exact Nat.cast_le.mpr (card_le_card (filter_subset_filter ok (range_mono hnm)))
  let k := M / Q
  have l : k*Q ≤ M := Nat.div_mul_le_self _ _
  have u : M ≤ (k+1)*Q := by
    have dd := Nat.mod_add_div M Q
    have rr := Nat.mod_lt M hq
    rw [Nat.mul_comm Q] at dd
    unfold k
    rw [Nat.succ_mul]
    omega
  have lo := monoA l
  have hi := monoA u
  rw [full] at lo
  rw [full,Nat.cast_add,Nat.cast_one] at hi
  have hp : 0 < (Q:ℝ) := by exact_mod_cast hq
  have hn : 0 ≤ A Q := Nat.cast_nonneg _
  have dl : (k:ℝ) ≤ M / (Q:ℝ) := (le_div_iff₀ hp).mpr (by exact_mod_cast l)
  have du : M / (Q:ℝ) ≤ (k:ℝ)+1 := (div_le_iff₀ hp).mpr (by exact_mod_cast u)
  change |A M - M * (A Q / Q)| ≤ A Q
  rw [← mul_div_assoc,← div_mul_eq_mul_div]
  exact abs_sub_le_iff.mpr ⟨by linarith [mul_le_mul_of_nonneg_right dl hn],
    by linarith [mul_le_mul_of_nonneg_right du hn]⟩
end Tr


namespace Up
open Finset
theorem count (N t L w : ℕ) (hw : 1 ≤ w) (hc : w.Coprime N) (hl : t*L < N) :
    |(((Finset.Icc 1 L).filter (fun i => w ∣ N-t*i)).card:ℝ) -
      (if w.Coprime t then (L:ℝ)/w else 0)| ≤ 1 := by
  by_cases h : w.Coprime t
  · let F (i : ℕ) := (t*(i+1)) % w
    let ok := fun i => F i = N % w
    have hf : Set.InjOn F (range w) := by
      intro i hi j hj he
      have hu : Nat.ModEq w (i+1) (j+1) := Nat.ModEq.cancel_left_of_coprime h he
      exact (hu.add_right_cancel' 1).eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
    have hs : (range w).image F = range w := by
      refine eq_of_subset_of_card_le ?_ (card_image_of_injOn hf).ge
      exact image_subset_iff.mpr fun i _ => mem_range.mpr (Nat.mod_lt _ hw)
    have hm : N % w ∈ range w := mem_range.mpr (Nat.mod_lt N hw)
    rw [← hs] at hm
    obtain ⟨j,hj,hfj⟩ := mem_image.mp hm
    have hu : (range w).filter ok = {j} := by
      ext i
      rw [mem_singleton,mem_filter]
      exact ⟨fun hi => hf hi.1 hj ((show F i = N % w from hi.2).trans hfj.symm),
        fun e => e.symm ▸ (show j ∈ range w ∧ ok j from ⟨hj,hfj⟩)⟩
    have hp (i : ℕ) : ok (i+w) ↔ ok i := by
      change Nat.ModEq w (t*(i+w+1)) N ↔ Nat.ModEq w (t*(i+1)) N
      rw [show i+w+1 = i+1+w by omega,Nat.mul_add,Nat.add_mul_modulus_modEq_iff]
    have he : ((range L).filter ok).card =
        ((Icc 1 L).filter (fun i => w ∣ N-t*i)).card := by
      apply card_bij (fun i _ => i+1)
      · intro i hi
        obtain ⟨hi,hf⟩ := mem_filter.mp hi
        have hu := mem_range.mp hi
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hu⟩,
          (Nat.modEq_iff_dvd' ((Nat.mul_le_mul_left t hu).trans hl.le)).mp hf⟩
      · intro i _ j _ e
        exact Nat.succ.inj e
      · intro i hi
        obtain ⟨hi,hd⟩ := mem_filter.mp hi
        obtain ⟨hi,hj⟩ := mem_Icc.mp hi
        refine ⟨i-1,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,by omega⟩
        change Nat.ModEq w (t*(i-1+1)) N
        rw [Nat.sub_add_cancel hi]
        exact (Nat.modEq_iff_dvd' ((Nat.mul_le_mul_left t hj).trans hl.le)).mpr hd
    have hb := Tr.progressionBlocks L w ok hw hp
    rw [hu,card_singleton,Nat.cast_one,← mul_div_assoc,mul_one,he] at hb
    rw [ite_eq_left h]
    exact hb
  · have hf : (Icc 1 L).filter (fun i => w ∣ N-t*i) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      intro i hi
      obtain ⟨hi,hv⟩ := mem_filter.mp hi
      have hti := (Nat.mul_le_mul_left t (mem_Icc.mp hi).2).trans hl.le
      have hn : w.gcd t ∣ N := by
        have hm := dvd_add ((Nat.gcd_dvd_left w t).trans hv)
          (dvd_mul_of_dvd_left (Nat.gcd_dvd_right w t) i)
        rwa [Nat.sub_add_cancel hti] at hm
      exact h (Nat.eq_one_of_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd (Nat.gcd_dvd_left w t) hn))
    simp [hf,h]
end Up


namespace Up
open Finset

theorem ap_aux (N t L W : ℕ) (a : ℕ → ℝ) (M V : ℝ) (ht : t ∈ Finset.Icc 1 N)
    (hc : ∀ w : ℕ, 1 ≤ w → w.Coprime N →
      |(((Finset.Icc 1 L).filter (fun i => w ∣ N-t*i)).card:ℝ) -
        (if w.Coprime t then (L:ℝ)/w else 0)| ≤ 1) :
    let S := Finset.Icc 1 W
    let F := fun n : ℕ => ∑ w ∈ S.filter (fun w : ℕ => w ∣ n), a w
    (∀ w ∈ S, a w ≠ 0 → w.Coprime N) →
    (∑ w ∈ S, |a w|) ≤ V →
    (∀ t ∈ Finset.Icc 1 N, (∑ w ∈ S.filter (fun w : ℕ => w.Coprime t), a w / (w : ℝ)) ≤ M) →
    (∑ i ∈ Finset.Icc 1 L, F (N-t*i)) ≤ L*M+V := by
  intro S F hs hv hm
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (hm t ht) (Nat.cast_nonneg L)) hv)
  unfold F
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w hw => ?_
  rw [← Finset.sum_filter,sum_const,nsmul_eq_mul]
  by_cases hn : a w = 0
  · simp [hn]
  have h := hc w (mem_Icc.mp hw).1 (hs w hw hn)
  have e := (le_abs_self (((((Finset.Icc 1 L).filter (fun i => w ∣ N-t*i)).card:ℝ) -
      (if w.Coprime t then (L:ℝ)/w else 0)) * a w)).trans
      ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right h (abs_nonneg _)))
  simp only [div_eq_mul_inv] at e ⊢
  split_ifs at e ⊢ <;> linarith only [e]

theorem ap (N t L W : ℕ) (a : ℕ → ℝ) (M V : ℝ) (ht : t ∈ Finset.Icc 1 N)
    (hl : t*L < N) :
    let S := Finset.Icc 1 W
    let F := fun n : ℕ => ∑ w ∈ S.filter (fun w : ℕ => w ∣ n), a w
    (∀ w ∈ S, a w ≠ 0 → w.Coprime N) →
    (∑ w ∈ S, |a w|) ≤ V →
    (∀ t ∈ Finset.Icc 1 N, (∑ w ∈ S.filter (fun w : ℕ => w.Coprime t), a w / (w : ℝ)) ≤ M) →
    (∑ i ∈ Finset.Icc 1 L, F (N-t*i)) ≤ L*M+V :=
  ap_aux N t L W a M V ht (fun w hw hc => Up.count N t L w hw hc hl)

end Up


namespace Up
open Finset

theorem useAP (N W : ℕ) (a : ℕ → ℝ) (M V : ℝ) (hn : 2 ≤ N) (hm : 0 ≤ M)
    (hv : 0 ≤ V) :
    let S := Finset.Icc 1 W
    let F := fun n : ℕ => ∑ w ∈ S.filter (fun w : ℕ => w ∣ n), a w
    (∀ w ∈ S, a w ≠ 0 → w.Coprime N) →
    (∑ w ∈ S, |a w|) ≤ V →
    (∀ t ∈ Finset.Icc 1 N, (∑ w ∈ S.filter (fun w : ℕ => w.Coprime t), a w / (w : ℝ)) ≤ M) →
    (∑ n ∈ Finset.Ico 1 N, F n) ≤ N*M+V ∧
    ∀ t L : ℕ, 1 ≤ t → L ≤ (N-1)/t → (∑ i ∈ Finset.Icc 1 L, F (N-t*i)) ≤ L*M+V := by
  intro S F hs ha ht
  have rap (t L : ℕ) (h : 1 ≤ t) (hl : L ≤ (N-1)/t) :
      (∑ i ∈ Icc 1 L, F (N-t*i)) ≤ L*M+V := by
    have hb : t*L ≤ N-1 := (Nat.mul_le_mul_left t hl).trans (Nat.mul_div_le _ _)
    by_cases h0 : L = 0
    · simpa [h0] using hv
    have ht' : t ≤ t*L := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h0)
    exact ap N t L W a M V (mem_Icc.mpr ⟨h,by omega⟩) (by omega) hs ha ht
  refine ⟨?_,rap⟩
  have eq : (∑ n ∈ Ico 1 N, F n) = ∑ i ∈ Icc 1 (N-1), F (N-1*i) := by
    symm
    apply sum_bij (fun i _ => N-1*i)
    · intro i hi
      simp only [mem_Icc,mem_Ico,one_mul] at *
      omega
    · intro i hi j hj he
      rw [mem_Icc] at hi hj
      simp only [one_mul] at he
      omega
    · intro n hn'
      rw [mem_Ico] at hn'
      refine ⟨N-n,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
      rw [one_mul]
      omega
    · intro i hi
      rfl
  rw [eq]
  exact (rap 1 (N-1) le_rfl (by simp)).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le N 1)) hm) _)
end Up

namespace Up
open Finset

private lemma short (S : Finset ℕ) (A H : ℕ) (hh : 1 ≤ H)
    (h : ∀ i ∈ S, 1 ≤ i ∧ i ≤ A ∧ A ≤ i*H) :
    (∑ i ∈ S, (1:ℝ)/i) ≤ 1 + Real.log H := by
  rcases S.eq_empty_or_nonempty with hS|hS
  · rw [hS,sum_empty]
    exact add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hh))
  let m := S.min' hS
  have hm : m ∈ S := min'_mem _ _
  obtain ⟨hm1,hmA,hmH⟩ := h m hm
  have hm0 : 0 < m := hm1
  have ha0 : 0 < A := le_trans hm1 hmA
  have sub : S ∪ Icc 1 (m-1) ⊆ Icc 1 A := by
    intro i hi
    rcases mem_union.mp hi with a|a
    · exact mem_Icc.mpr ⟨(h i a).1,(h i a).2.1⟩
    · obtain ⟨h1,h2⟩ := mem_Icc.mp a
      exact mem_Icc.mpr ⟨h1,by omega⟩
  have hd : Disjoint S (Icc 1 (m-1)) := by
    refine disjoint_left.mpr fun i hi hj => ?_
    have hi' : m ≤ i := min'_le _ _ hi
    have := (mem_Icc.mp hj).2
    omega
  have up := harmonic_le_one_add_log A
  have lo := log_add_one_le_harmonic (m-1)
  rw [Nat.sub_add_cancel hm1] at lo
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at up lo
  have hsum := (sum_le_sum_of_subset_of_nonneg sub
    (f := fun i : ℕ => (i:ℝ)⁻¹) (fun i _ _ => inv_nonneg.mpr (Nat.cast_nonneg i))).trans up
  rw [sum_union hd] at hsum
  have lh := Real.log_le_log (by exact_mod_cast ha0 : 0 < (A : ℝ))
    (by exact_mod_cast hmH : (A:ℝ) ≤ (m:ℝ)*H)
  rw [Real.log_mul (by positivity) (by positivity)] at lh
  simp only [one_div]
  linarith only [lo, hsum, lh]

theorem harm (A H : ℕ) (ha : 1 ≤ A) (hh : 1 ≤ H) :
    (∑ i ∈ (Finset.Icc 1 A).filter (fun i => A ≤ i*H), (1:ℝ)/i) ≤ 1 + Real.log H := by
  refine short _ A H hh ?_
  intro i hi
  obtain ⟨hi,h⟩ := mem_filter.mp hi
  exact ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2,h⟩

theorem harmK (N A H : ℕ) (ha : 1 ≤ A) (han : A ≤ N) (hh : 1 ≤ H) :
    (∑ i ∈ (Finset.Icc 1 (N*H/A)).filter (fun i => N < A*i), (1:ℝ)/i) ≤ 1 + Real.log H := by
  refine short _ (N*H/A) H hh ?_
  intro i hi
  obtain ⟨hi,h⟩ := mem_filter.mp hi
  refine ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < A from ha)
  rw [← Nat.mul_assoc A i H]
  exact le_trans (Nat.mul_div_le (N*H) A) (Nat.mul_le_mul_right H h.le)
end Up


namespace Up
open Finset
private lemma k_cast (m n : ℕ) (hn : 0 < n) :
    ((m/n:ℕ):ℝ) ≤ (m:ℝ)/n := by
  rw [le_div_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)]
  exact_mod_cast Nat.div_mul_le_self m n

theorem kbound (N R T H g x : ℕ) (hr : 1 ≤ R) (ht : 1 ≤ T) (hrt : R*T ≤ N)
    (hh : 1 ≤ H) (hg : 1 ≤ g) (hx : 1 ≤ x) (M V : ℝ) (hm : 0 ≤ M) (hv : 0 ≤ V) :
    (∑ k ∈ Finset.Icc 1 (N*H/(R*T)), (((min (T/g) ((N-1)/(g*x*k)):ℕ):ℝ)*M+V)) ≤
      (N:ℝ)*M*(1/g)*(1/R + (1/x)*(1+Real.log H)) + V * (N:ℝ)*H/((R:ℝ)*T) := by
  have hr' : 0 < R := hr
  have ht' : 0 < T := ht
  have hg' : 0 < g := hg
  have hx' : 0 < x := hx
  have hp : 0 < R*T := Nat.mul_pos hr ht
  let S := Icc 1 (N*H/(R*T))
  let f := fun k : ℕ => ((min (T/g) ((N-1)/(g*x*k)):ℕ):ℝ)*M
  have lo : (∑ k ∈ S.filter (fun i => ¬ N < R*T*i), f k) ≤
      (N:ℝ)*M*(1/g)*(1/R) := by
    have sub : S.filter (fun i => ¬ N < R*T*i) ⊆ Icc 1 (N/(R*T)) := by
      intro k hk
      obtain ⟨hk,hk'⟩ := mem_filter.mp hk
      exact mem_Icc.mpr ⟨(mem_Icc.mp hk).1,(Nat.le_div_iff_mul_le hp).mpr
        (by rw [mul_comm]; exact le_of_not_gt hk')⟩
    calc
      _ ≤ ∑ k ∈ Icc 1 (N/(R*T)), ((T:ℝ)/g)*M := by
        apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity))
        apply sum_le_sum
        intro k _
        apply mul_le_mul_of_nonneg_right _ hm
        exact le_trans (Nat.cast_le.mpr (min_le_left _ _)) (k_cast T g hg)
      _ = ((N/(R*T):ℕ):ℝ)*(((T:ℝ)/g)*M) := by
        rw [sum_const, nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
      _ ≤ ((N:ℝ)/(R*T:ℕ)) * (((T:ℝ)/g)*M) :=
        mul_le_mul_of_nonneg_right (k_cast _ _ hp) (by positivity)
      _ = _ := by rw [Nat.cast_mul]; field_simp
  have hi : (∑ k ∈ S.filter (fun i => N < R*T*i), f k) ≤
      (N:ℝ)*M*(1/g)*((1/x)*(1+Real.log H)) := by
    calc
      _ ≤ ∑ k ∈ S.filter (fun i => N < R*T*i), (N:ℝ)*M*(1/g)*(1/x)*(1/k) := by
        apply sum_le_sum
        intro k hk
        have hk' : 0 < k := (mem_Icc.mp (mem_filter.mp hk).1).1
        have b : ((min (T/g) ((N-1)/(g*x*k)):ℕ):ℝ) ≤ (N:ℝ)/(g*x*k:ℕ) :=
          (Nat.cast_le.mpr ((min_le_right _ _).trans (Nat.div_le_div_right (Nat.sub_le N 1)))).trans
            (k_cast _ _ (by positivity))
        exact (mul_le_mul_of_nonneg_right b hm).trans_eq (by push_cast; field_simp)
      _ ≤ _ := by
        rw [← mul_sum, ← mul_assoc _ (1/(x:ℝ))]
        exact mul_le_mul_of_nonneg_left (harmK N (R*T) H hp hrt hh) (by positivity)
  rw [sum_add_distrib, sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  apply add_le_add
  · rw [← sum_filter_add_sum_filter_not S (fun i => N < R*T*i) f, mul_add, add_comm]
    exact add_le_add lo hi
  · exact (mul_le_mul_of_nonneg_right (k_cast _ _ hp) hv).trans_eq (by push_cast; ring)
end Up

namespace Up
open Finset

theorem reindex (R T H : ℕ) (hr : 1 ≤ R) (ht : 1 ≤ T) (B : ℕ → ℝ) (hb : ∀ q, 0 ≤ B q) :
    let J := fun A : ℕ => (Finset.Icc 1 A).filter fun i => A ≤ i*H
    (∑ d ∈ Finset.Icc 1 R, ∑ e ∈ Finset.Icc 1 T,
      if R*T ≤ Nat.lcm d e * H then B (Nat.lcm d e) else 0) ≤
    ∑ g ∈ Finset.Icc 1 H, ∑ x ∈ J R, ∑ y ∈ J T,
      if g*x ≤ R ∧ g*y ≤ T ∧ R*T ≤ g*x*y*H then B (g*x*y) else 0 := by
  intro J
  let S := (Icc 1 R ×ˢ Icc 1 T).filter fun p => R*T ≤ p.1.lcm p.2 * H
  let U := (Icc 1 H ×ˢ (J R ×ˢ J T)).filter fun p =>
    p.1*p.2.1 ≤ R ∧ p.1*p.2.2 ≤ T ∧ R*T ≤ p.1*p.2.1*p.2.2*H
  let f := fun p : ℕ × ℕ => (p.1.gcd p.2, p.1 / p.1.gcd p.2, p.2 / p.1.gcd p.2)
  let v := fun p : ℕ × ℕ × ℕ => B (p.1*p.2.1*p.2.2)
  have hl (d e : ℕ) (hd : 0 < d) :
      d.gcd e * (d / d.gcd e) * (e / d.gcd e) = d.lcm e := by
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d e)]
    apply Nat.mul_left_cancel (Nat.gcd_pos_of_pos_left e hd)
    rw [Nat.gcd_mul_lcm, Nat.mul_left_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)]
  have hi : Set.InjOn f ↑S := by
    have left : Function.LeftInverse (fun t : ℕ × ℕ × ℕ => (t.1*t.2.1, t.1*t.2.2)) f := by
      rintro ⟨d,e⟩
      exact Prod.ext (Nat.mul_div_cancel' (Nat.gcd_dvd_left d e))
        (Nat.mul_div_cancel' (Nat.gcd_dvd_right d e))
    exact left.injective.injOn
  have hu : S.image f ⊆ U := by
    intro p hp
    obtain ⟨⟨d,e⟩,h,rfl⟩ := mem_image.mp hp
    simp only [S,mem_filter,mem_product,mem_Icc] at h
    obtain ⟨⟨⟨hd,hdr⟩,⟨he,het⟩⟩,hh⟩ := h
    have hg : d.gcd e ≤ H := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.lcm_pos hd he)
      rw [Nat.gcd_mul_lcm,Nat.mul_comm H]
      exact (Nat.mul_le_mul hdr het).trans hh
    have hx : R ≤ d / d.gcd e * H := by
      apply Nat.le_of_mul_le_mul_right _ ht
      refine hh.trans ?_
      have e1 : d.lcm e = d / d.gcd e * e := by
        rw [← hl d e hd, Nat.mul_comm (d.gcd e), Nat.mul_assoc,
          Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)]
      rw [e1,Nat.mul_right_comm]
      exact Nat.mul_le_mul_left _ het
    have hy : T ≤ e / d.gcd e * H := by
      apply Nat.le_of_mul_le_mul_right _ hr
      rw [Nat.mul_comm T]
      refine hh.trans ?_
      rw [← hl d e hd, Nat.mul_div_cancel' (Nat.gcd_dvd_left d e),
        Nat.mul_comm d, Nat.mul_right_comm]
      exact Nat.mul_le_mul_left _ hdr
    have hg0 := Nat.gcd_pos_of_pos_left e hd
    simp only [U,J,mem_filter,mem_product,mem_Icc,f]
    refine ⟨⟨⟨hg0,hg⟩,
      ⟨⟨Nat.div_pos (Nat.gcd_le_left e hd) hg0, (Nat.div_le_self _ _).trans hdr⟩,hx⟩,
      ⟨Nat.div_pos (Nat.gcd_le_right d he) hg0, (Nat.div_le_self _ _).trans het⟩,hy⟩,?_⟩
    rw [hl d e hd,Nat.mul_div_cancel' (Nat.gcd_dvd_left d e),
        Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)]
    exact ⟨hdr,het,hh⟩
  calc
    _ = ∑ p ∈ S, B (p.1.lcm p.2) := by unfold S; rw [sum_filter, sum_product]
    _ = ∑ t ∈ S.image f, v t := by
      rw [sum_image hi]
      refine sum_congr rfl ?_
      rintro ⟨d,e⟩ h
      simp only [S,mem_filter,mem_product,mem_Icc] at h
      simp only [v,f,hl d e h.1.1.1]
    _ ≤ ∑ t ∈ U, v t := sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => hb _)
    _ = _ := by
      unfold U v
      rw [sum_filter, sum_product]
      simp_rw [sum_product]
end Up


namespace Up
open Finset

theorem switch (N R T H d : ℕ) (_hn : 2 ≤ N) (hr : 1 ≤ R) (ht : 1 ≤ T) (hd : 1 ≤ d)
    (F : ℕ → ℝ) (hf : ∀ n ∈ Finset.Ico 1 N, 0 ≤ F n) (g : ℕ) (hg : 1 ≤ g) :
    let I := Finset.Ico 1 N
    let J := (Finset.Icc 1 T).filter fun i => T ≤ i*H
    (∑ y ∈ J, if d ≤ R ∧ g*y ≤ T ∧ R*T ≤ d*y*H then
      (∑ n ∈ I.filter (fun n => d*y ∣ N-n), F n) else 0) ≤
      ∑ k ∈ Finset.Icc 1 (N*H/(R*T)), ∑ y ∈ Finset.Icc 1 (min (T/g) ((N-1)/(d*k))),
        F (N - d*k*y) := by
  intro I J
  let K := Icc 1 (N*H/(R*T))
  let L := fun k : ℕ => min (T/g) ((N-1)/(d*k))
  let G := fun (y k : ℕ) => if y ≤ L k then F (N-d*k*y) else 0
  have gn (y k : ℕ) (hy : 1 ≤ y) (hk : k ∈ K) : 0 ≤ G y k := by
    have hk' := (mem_Icc.mp hk).1
    unfold G
    split
    next h =>
      have h1 : y ≤ (N-1)/(d*k) := (le_min_iff.mp h).2
      have h2 := (Nat.le_div_iff_mul_le (Nat.mul_pos hd hk')).mp h1
      rw [Nat.mul_comm y] at h2
      have h3 := Nat.mul_pos (Nat.mul_pos hd hk') hy
      exact hf _ (mem_Ico.mpr (by omega))
    next => exact le_rfl
  have hright :
      (∑ k ∈ K, ∑ y ∈ Icc 1 (L k), F (N-d*k*y)) =
        ∑ y ∈ Icc 1 T, ∑ k ∈ K, G y k := by
    rw [sum_comm (s := Icc 1 T)]
    refine sum_congr rfl fun k _ => ?_
    unfold G
    rw [← sum_filter]
    have hl : L k ≤ T := (min_le_left _ _).trans (Nat.div_le_self _ _)
    have eq : (Icc 1 T).filter (fun y => y ≤ L k) = Icc 1 (L k) := by
      ext y
      simp only [mem_filter,mem_Icc]
      omega
    rw [eq]
  rw [hright]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show J ⊆ Icc 1 T from filter_subset _ _)
    (fun y hy _ => sum_nonneg (fun k hk => gn y k (mem_Icc.mp hy).1 hk)))
  refine sum_le_sum fun y hy => ?_
  have hy' := (mem_Icc.mp (mem_filter.mp hy).1).1
  split
  next h =>
    let S := I.filter (fun n => d*y ∣ N-n)
    let e := fun n : ℕ => (N-n)/(d*y)
    have he (n : ℕ) (hn : n ∈ S) :
        e n ∈ K ∧ y ≤ L (e n) ∧ N-d*e n*y = n := by
      obtain ⟨hin,hdiv⟩ := mem_filter.mp hn
      obtain ⟨h1,h2⟩ := mem_Ico.mp hin
      have heq : d*y*e n = N-n := Nat.mul_div_cancel' hdiv
      have hk : 1 ≤ e n := by
        by_contra! hz
        rw [show e n = 0 by omega, mul_zero] at heq
        omega
      have hx : d*e n*y = N-n := (Nat.mul_right_comm _ _ _).trans heq
      refine ⟨mem_Icc.mpr ⟨hk,?_⟩,le_min_iff.mpr ⟨?_,?_⟩, by omega⟩
      · apply (Nat.le_div_iff_mul_le (Nat.mul_pos hr ht)).mpr
        calc
          _ ≤ e n * (d*y*H) := Nat.mul_le_mul_left _ h.2.2
          _ = d*y*e n*H := by ring
          _ ≤ N*H := Nat.mul_le_mul_right _ (heq.trans_le (Nat.sub_le _ _))
      · exact (Nat.le_div_iff_mul_le hg).mpr ((Nat.mul_comm _ _).trans_le h.2.1)
      · apply (Nat.le_div_iff_mul_le (Nat.mul_pos hd hk)).mpr
        rw [Nat.mul_comm y, hx]
        omega
    refine sum_le_sum_of_injOn e ?_ ?_ ?_ (fun k hk _ => gn y k hy' hk)
    · intro n hn m hm hnm
      exact (he n hn).2.2.symm.trans (by rw [hnm,(he m hm).2.2])
    · intro k hk
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hk
      exact (he n hn).1
    · intro n hn
      unfold G
      rw [ite_eq_left (he n hn).2.1, (he n hn).2.2]
  next => exact sum_nonneg (fun k hk => gn y k hy' hk)
end Up

namespace Up
open Finset
theorem total (N R T H : ℕ) (hr : 1 ≤ R) (ht : 1 ≤ T) (hh : 1 ≤ H)
    (M V : ℝ) (hm : 0 ≤ M) (hv : 0 ≤ V) (L : ℝ) (hl : 1 ≤ L)
    (G X : Finset ℕ) (hg : G.card ≤ H) (hx : X.card ≤ R)
    (g1 : (∑ g ∈ G, (1:ℝ)/g) ≤ L) (x1 : (∑ x ∈ X, (1:ℝ)/x) ≤ L) :
    (∑ g ∈ G, ∑ x ∈ X, ((N:ℝ)*M*(1/g)*(1/R + (1/x)*L) + V*N*H/((R:ℝ)*T) +
      ((N:ℝ)*M+V)*(1/g)*(1/x)*L)) ≤ 3*((N:ℝ)*M+V)*L^3 + V*H^2*N/T := by
  have lp := zero_lt_one.trans_le hl
  have h1 : (X.card:ℝ)/R ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hx)
  have h2 : (G.card:ℝ) ≤ H := by exact_mod_cast hg
  have h3 : (X.card:ℝ) ≤ R := by exact_mod_cast hx
  let S := ∑ g ∈ G, (1:ℝ)/g
  let U := ∑ x ∈ X, (1:ℝ)/x
  have sp : 0 ≤ S := sum_nonneg fun i _ => by positivity
  have up : 0 ≤ U := sum_nonneg fun i _ => by positivity
  calc
    _ = (N:ℝ)*M*S*(X.card/R) + (N*M+(N*M+V))*S*U*L +
        G.card*X.card*(V*N*H/((R:ℝ)*T)) := by
      simp only [mul_add,sum_add_distrib,← sum_mul,← mul_sum,sum_const,nsmul_eq_mul,S,U]
      ring
    _ ≤ ((N:ℝ)*M+V)*L*1 + (2*(N*M+V))*L*L*L + (H:ℝ)*R*(V*N*H/((R:ℝ)*T)) := by
      have g' : S ≤ L := g1
      have x' : U ≤ L := x1
      have a : (N:ℝ)*M ≤ N*M+V := le_add_of_nonneg_right hv
      have b : (N:ℝ)*M+(N*M+V) ≤ 2*(N*M+V) := by linarith
      gcongr
    _ ≤ _ := by
      have he : (H:ℝ)*R*(V*N*H/((R:ℝ)*T)) = V*H^2*N/T := by field_simp
      rw [he]
      have lc : L ≤ L^3 := le_self_pow₀ hl (by decide)
      nlinarith only [mul_le_mul_of_nonneg_left lc (show 0 ≤ (N:ℝ)*M+V by positivity)]
end Up

open Up Finset in
set_option maxHeartbeats 3800000 in
theorem Conjectures.Goldbach.RoughUpperLcmEndpointSieve : (by
  classical
  exact
    ∀ N R T H W : ℕ, 2 ≤ N → 1 ≤ R → 1 ≤ T → R*T ≤ N →
      1 ≤ H → 1 ≤ W →
    ∀ (a : ℕ → ℝ) (M V : ℝ), 0 ≤ M → 0 ≤ V →
    let S := Finset.Icc 1 W
    let I := Finset.Ico 1 N
    let F := fun n : ℕ => ∑ w ∈ S.filter (fun w : ℕ => w ∣ n), a w
    (∀ w ∈ S, a w ≠ 0 → w.Coprime N) →
    (∑ w ∈ S, |a w|) ≤ V →
    (∀ t ∈ Finset.Icc 1 N,
      (∑ w ∈ S.filter (fun w : ℕ => w.Coprime t), a w / (w : ℝ)) ≤ M) →
    (∀ n ∈ I, 0 ≤ F n) →
    let B := fun q : ℕ =>
      (∑ n ∈ I.filter (fun n : ℕ => q ∣ N-n), F n) + (∑ n ∈ I, F n) / (q : ℝ)
    (∑ d ∈ Finset.Icc 1 R, ∑ e ∈ Finset.Icc 1 T,
      if R*T ≤ Nat.lcm d e * H then B (Nat.lcm d e) else 0) ≤
      3 * ((N : ℝ) * M + V) * (1 + Real.log H)^3 +
        V * (H : ℝ)^2 * N / T) := by
  classical
  intro N R T H W hn hr ht hrt hh _ a M V hm hv S I F ha hv' hm' hf B
  let J := fun A : ℕ => (Icc 1 A).filter fun i => A ≤ i*H
  let L := 1 + Real.log H
  let U := ∑ n ∈ I, F n
  let hit := fun q : ℕ => ∑ n ∈ I.filter (fun n => q ∣ N-n), F n
  have up : 0 ≤ U := sum_nonneg hf
  have bp (q : ℕ) : 0 ≤ B q :=
    by
      have h₁ : 0 ≤ hit q := sum_nonneg fun n h => hf n (mem_filter.mp h).1
      exact h₁.trans (le_add_of_nonneg_right (div_nonneg up (Nat.cast_nonneg _)))
  have jh : J H = Icc 1 H := filter_true_of_mem fun i h => Nat.le_mul_of_pos_left H (mem_Icc.mp h).1
  have gh : (∑ i ∈ Icc 1 H, (1:ℝ)/i) ≤ L := by
    rw [← jh]
    exact Up.harm H H hh hh
  have hj (A : ℕ) : (J A).card ≤ A :=
    (card_le_card (show J A ⊆ Icc 1 A from filter_subset _ _)).trans (by simp)
  have hl : 1 ≤ L := le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast hh))
  obtain ⟨ut,ap⟩ := Up.useAP N W a M V hn hm hv ha hv' hm'
  refine (Up.reindex R T H hr ht B bp).trans ?_
  refine le_trans ?_ (Up.total N R T H hr ht hh M V hm hv L hl (Icc 1 H) (J R)
    (by simp) (hj R) gh (Up.harm R H hr hh))
  refine sum_le_sum fun g hg => sum_le_sum fun x hx => ?_
  have pg := (mem_Icc.mp hg).1
  have px := (mem_Icc.mp (mem_filter.mp hx).1).1
  have pd : 1 ≤ g*x := Nat.mul_pos pg px
  let C := fun y : ℕ => g*x ≤ R ∧ g*y ≤ T ∧ R*T ≤ g*x*y*H
  refine le_trans (b := (∑ y ∈ J T, if C y then hit (g*x*y) else 0) +
      ∑ y ∈ J T, (U / ((g*x*y:ℕ):ℝ))) ?_ ?_
  · rw [← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    change (if C y then B (g*x*y) else 0) ≤ _
    by_cases h : C y
    · rw [if_pos h,if_pos h]
    · rw [if_neg h,if_neg h]
      exact le_add_of_nonneg_right (div_nonneg up (Nat.cast_nonneg _))
  refine add_le_add ?_ ?_
  · refine (Up.switch N R T H (g*x) hn hr ht pd F hf g pg).trans ?_
    refine le_trans ?_ (Up.kbound N R T H g x hr ht hrt hh pg px M V hm hv)
    refine sum_le_sum fun k hk => ?_
    exact ap _ _ (Nat.mul_pos pd (mem_Icc.mp hk).1) (min_le_right _ _)
  · have u : U ≤ N*M+V := ut
    calc
      _ = U * (1/g) * (1/x) * ∑ y ∈ J T, (1:ℝ)/y := by
        rw [mul_sum]
        refine sum_congr rfl fun y _ => ?_
        push_cast
        simp only [div_eq_mul_inv,mul_inv,one_mul,mul_assoc]
      _ ≤ _ := mul_le_mul (by gcongr) (Up.harm T H ht hh)
        (sum_nonneg fun _ _ => by positivity) (by positivity)
