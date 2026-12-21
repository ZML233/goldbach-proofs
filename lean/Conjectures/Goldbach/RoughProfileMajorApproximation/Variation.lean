import Mathlib
import Conjectures.Goldbach.RoughProfileMajorApproximation.Weights

/-! # Bounded variation on logarithmic sections -/

section RPVarBasicPart

/- A common budget for the absolute value and all sums of absolute increments.
   The last lemma converts it to Mathlib's extended variation. -/
noncomputable section
open Finset
namespace RPM.Slice

structure Good (s : Set ℝ) (f : ℝ → ℝ) (M : ℝ) : Prop where
  nn : 0 ≤ M
  bound : ∀ x ∈ s, |f x| ≤ M
  total : ∀ (u : ℕ → ℝ), Monotone u → (∀ i, u i ∈ s) → ∀ n : ℕ,
    (∑ i ∈ range n, |f (u (i+1)) - f (u i)|) ≤ M

namespace Good
variable {s : Set ℝ} {f g w : ℝ → ℝ} {M N : ℝ}

lemma enlarge (hf : Good s f M) (hm : M ≤ N) : Good s f N :=
  ⟨hf.nn.trans hm, fun x hx => (hf.bound x hx).trans hm,
    fun u hu hs n => (hf.total u hu hs n).trans hm⟩

lemma congr (hf : Good s f M) (he : Set.EqOn f g s) : Good s g M := by
  refine ⟨hf.nn, fun x hx => (he hx) ▸ hf.bound x hx, ?_⟩
  intro u hu hs n
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (hf.total u hu hs n)
  intro i _
  rw [he (hs i), he (hs (i+1))]

lemma const (c : ℝ) (hc : |c| ≤ M) : Good s (fun _ => c) M := by
  have hn := (abs_nonneg _).trans hc
  exact ⟨hn, fun _ _ => hc, fun _ _ _ _ => by simpa using hn⟩

lemma mono (hm : 0 ≤ M) (hb : ∀ x ∈ s, f x ∈ Set.Icc 0 M)
    (hf : MonotoneOn f s ∨ AntitoneOn f s) : Good s f M := by
  refine ⟨hm,fun x hx => (abs_of_nonneg (hb x hx).1).le.trans (hb x hx).2,?_⟩
  intro u hu hs n
  rcases hf with hf | hf
  · have e (i : ℕ) : |f (u (i+1)) - f (u i)| = f (u (i+1)) - f (u i) :=
      abs_of_nonneg (sub_nonneg.mpr (hf (hs i) (hs _) (hu (Nat.le_succ i))))
    simp only [e]
    rw [sum_range_sub (fun i => f (u i))]
    exact (sub_le_self _ (hb _ (hs 0)).1).trans (hb _ (hs n)).2
  · have e (i : ℕ) : |f (u (i+1)) - f (u i)| = -(f (u (i+1)) - f (u i)) :=
      abs_of_nonpos (sub_nonpos.mpr (hf (hs i) (hs _) (hu (Nat.le_succ i))))
    simp only [e, sum_neg_distrib]
    rw [sum_range_sub (fun i => f (u i)), neg_sub]
    exact (sub_le_self _ (hb _ (hs n)).1).trans (hb _ (hs 0)).2

lemma neg (hf : Good s f M) : Good s (fun x => -f x) M := by
  refine ⟨hf.nn, fun x hx => by simpa using hf.bound x hx, ?_⟩
  intro u hu hs n
  simpa only [neg_sub_neg, abs_sub_comm (f (u _)) (f (u (_+1)))] using hf.total u hu hs n

lemma pair (hf : Good s f M) (hg : Good s g N)
    (hb : ∀ x ∈ s, |w x| ≤ M+N)
    (hw : ∀ x ∈ s, ∀ y ∈ s, |w x-w y| ≤ |f x-f y| + |g x-g y|) :
    Good s w (M+N) := by
  refine ⟨add_nonneg hf.nn hg.nn, hb, ?_⟩
  intro u hu hs n
  refine le_trans (sum_le_sum (fun i _ => hw _ (hs (i+1)) _ (hs i))) ?_
  rw [sum_add_distrib]
  exact add_le_add (hf.total u hu hs n) (hg.total u hu hs n)

lemma add (hf : Good s f M) (hg : Good s g N) : Good s (fun x => f x + g x) (M+N) := by
  refine hf.pair hg (fun x hx => (abs_add_le ..).trans (add_le_add (hf.bound x hx)
    (hg.bound x hx))) ?_
  intro x _ y _
  rw [add_sub_add_comm]
  exact abs_add_le _ _

lemma sub (hf : Good s f M) (hg : Good s g N) : Good s (fun x => f x - g x) (M+N) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma mul (hf : Good s f M) (hg : Good s g N) : Good s (fun x => f x * g x) (2*M*N) := by
  have hM := hf.nn
  have hN := hg.nn
  refine ⟨by positivity, ?_, ?_⟩
  · intro x hx
    rw [abs_mul]
    exact mul_le_mul ((hf.bound x hx).trans (by linarith)) (hg.bound x hx)
      (abs_nonneg _) (by positivity)
  intro u hu hs n
  have step (x : ℝ) (hx : x ∈ s) (y : ℝ) (hy : y ∈ s) :
      |f x*g x-f y*g y| ≤ M * |g x-g y| + |f x-f y| * N := by
    rw [show f x*g x-f y*g y = f x*(g x-g y)+(f x-f y)*g y by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (hf.bound x hx) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (hg.bound y hy) (abs_nonneg _))
  refine le_trans (sum_le_sum fun i _ => step _ (hs (i+1)) _ (hs i)) ?_
  rw [sum_add_distrib, ← mul_sum, ← sum_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left (hg.total u hu hs n) hM)
    (mul_le_mul_of_nonneg_right (hf.total u hu hs n) hN)).trans_eq ?_
  ring

lemma sq (hf : Good s f M) : Good s (fun x => f x ^ 2) (2*M*M) := by
  simpa only [pow_two] using hf.mul hf

lemma result (hf : Good s f M) :
    BoundedVariationOn f s ∧ (eVariationOn f s).toReal ≤ M := by
  have hle : eVariationOn f s ≤ ENNReal.ofReal M := by
    refine iSup_le fun ⟨n,u,hu,hs⟩ => ?_
    have h := ENNReal.ofReal_le_ofReal (hf.total u hu hs n)
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)] at h
    simpa only [edist_dist, Real.dist_eq] using h
  exact ⟨ne_of_lt (hle.trans_lt ENNReal.ofReal_lt_top),
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hf.nn)⟩

end Good
end RPM.Slice
end

end RPVarBasicPart

section RPVarGatePart

noncomputable section
open Finset
open scoped Classical
namespace RPM.Slice

def gate (P : ℝ → Prop) (x : ℝ) : ℝ := if P x then 1 else 0

namespace Good
variable {s : Set ℝ} {f g : ℝ → ℝ} {M N : ℝ} {ι : Type*}

private lemma min_diff (a b c d : ℝ) : min a b - min c d ≤ |a-c| + |b-d| := by
  rcases le_total c d with h | h
  · rw [min_eq_left h]
    linarith only [min_le_left a b,le_abs_self (a-c),abs_nonneg (b-d)]
  · rw [min_eq_right h]
    linarith only [min_le_right a b,le_abs_self (b-d),abs_nonneg (a-c)]

lemma minimum (hf : Good s f M) (hg : Good s g N) :
    Good s (fun x => min (f x) (g x)) (M+N) := by
  refine hf.pair hg ?_ ?_
  · intro x hx
    rcases min_choice (f x) (g x) with h | h
    · rw [h]
      exact (hf.bound x hx).trans (le_add_of_nonneg_right hg.nn)
    · rw [h]
      exact (hg.bound x hx).trans (le_add_of_nonneg_left hf.nn)
  intro x _ y _
  refine abs_sub_le_iff.mpr ⟨min_diff .., ?_⟩
  rw [abs_sub_comm (f x),abs_sub_comm (g x)]
  exact min_diff ..

lemma max_zero (hf : Good s f M) : Good s (fun x => max (f x) 0) M := by
  have h0 : Good s (fun _ => 0) 0 := const 0 (by simp)
  have h := (hf.neg.minimum h0).neg
  rw [add_zero] at h
  refine h.congr ?_
  intro x _
  change -min (-f x) 0 = max (f x) 0
  rcases le_total (f x) 0 with hx | hx
  · rw [min_eq_right (neg_nonneg.mpr hx),neg_zero,max_eq_right hx]
  · rw [min_eq_left (neg_nonpos.mpr hx),neg_neg,max_eq_left hx]

lemma sum_bound (t : Finset ι) (v : ι → ℝ → ℝ) (hv : ∀ i, Good s (v i) M) :
    Good s (fun x => ∑ i ∈ t, v i x) (t.card*M) := by
  induction t using Finset.induction_on with
  | empty => simpa using (const (s := s) (M := 0) 0 (by simp))
  | @insert i t hi ih =>
    simp only [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rw [add_comm _ M]
    exact (hv i).add ih

lemma min_bound (t : Finset ι) (ht : t.Nonempty) (v : ι → ℝ → ℝ)
    (hv : ∀ i, Good s (v i) M) :
    Good s (fun x => t.inf' ht (fun i => v i x)) (t.card*M) := by
  induction t using Finset.induction_on with
  | empty => simp at ht
  | @insert i t hi ih =>
    rcases t.eq_empty_or_nonempty with rfl | h
    · simpa using hv i
    · simp only [inf'_insert h,card_insert_of_notMem hi,Nat.cast_add,
        Nat.cast_one,add_mul,one_mul]
      rw [add_comm _ M]
      exact (hv i).minimum (ih h)

variable {P Q : ℝ → Prop}

lemma gate_of (h : (∀ x ∈ s, ∀ y ∈ s, x ≤ y → P x → P y) ∨
    (∀ x ∈ s, ∀ y ∈ s, x ≤ y → P y → P x)) : Good s (gate P) 1 := by
  refine mono zero_le_one (fun x _ => by unfold gate; split <;> simp) ?_
  rcases h with h | h
  · left
    intro x hx y hy hxy
    specialize h x hx y hy hxy
    unfold gate
    split_ifs <;> norm_num1
    tauto
  · right
    intro x hx y hy hxy
    specialize h x hx y hy hxy
    unfold gate
    split_ifs <;> norm_num1
    tauto

lemma gate_not (h : Good s (gate P) M) : Good s (gate (fun x => ¬P x)) (1+M) := by
  refine ((const (M := 1) 1 (by simp)).sub h).congr ?_
  intro x _
  by_cases hx : P x <;> simp [gate,hx]

lemma gate_and (h : Good s (gate P) M) (h' : Good s (gate Q) N) :
    Good s (gate (fun x => P x ∧ Q x)) (M+N) := by
  refine (h.minimum h').congr ?_
  intro x _
  by_cases hp : P x <;> by_cases hq : Q x <;> simp [gate,hp,hq]

lemma gate_all (t : Finset ι) (v : ι → ℝ → Prop) (hv : ∀ i, Good s (gate (v i)) M) :
    Good s (gate (fun x => ∀ i ∈ t, v i x)) (t.card*M+1) := by
  induction t using Finset.induction_on with
  | empty =>
    simp only [notMem_empty, IsEmpty.forall_iff, implies_true, card_empty,
      Nat.cast_zero, zero_mul, zero_add]
    exact (const (s := s) (M := 1) 1 (by simp)).congr (by intro x _; simp [gate])
  | @insert i t hi ih =>
    simp only [forall_mem_insert,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    rw [show (t.card+1:ℝ)*M+1 = M+(t.card*M+1) by ring]
    exact (hv i).gate_and ih

end Good
end RPM.Slice
end

end RPVarGatePart

section RPVarShapePart

noncomputable section
open Finset
open scoped Classical
namespace RPM.Slice

variable {k : ℕ} {s : Set ℝ} {x : Fin (k+1) → ℝ → ℝ}

lemma dim (hk : k ≤ 2) : ((univ : Finset (Fin (k+1))).card : ℝ) ≤ 3 := by
  rw [card_univ, Fintype.card_fin]
  exact_mod_cast (show k+1 ≤ 3 by omega)

lemma masks (hk : k ≤ 2) : (((univ : Finset (Fin (k+1))).powerset.card) : ℝ) ≤ 8 := by
  rw [card_powerset,card_univ,Fintype.card_fin]
  exact_mod_cast (show 2^(k+1) ≤ (8:ℕ) from
    pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (by omega : k+1 ≤ 3))

lemma v_good (hk : k ≤ 2) (hx : ∀ a, Good s (x a) 1) :
    Good s (fun t => v (k:=k) (fun a => x a t)) 6000 := by
  let term (J : Finset (Fin (k+1))) (t : ℝ) :=
    (-1:ℝ)^J.card * (max (1 - 2 * ∑ a ∈ J, x a t) 0)^2
  have hterm (J : Finset (Fin (k+1))) : Good s (term J) 676 := by
    have hJ : (J.card:ℝ) ≤ 3 :=
      (Nat.cast_le.mpr (card_le_card (subset_univ J))).trans (dim hk)
    have hsum := (Good.sum_bound J x hx).enlarge (show (J.card:ℝ)*1 ≤ 3 by simpa only [mul_one] using hJ)
    have h1 := Good.const (s:=s) (M:=1) 1 (by norm_num)
    have h2 := Good.const (s:=s) (M:=2) 2 (by norm_num)
    have hsign := Good.const (s:=s) (M:=1) ((-1:ℝ)^J.card) (by rw [abs_pow]; simp)
    exact (hsign.mul (h1.sub (h2.mul hsum)).max_zero.sq).enlarge (by norm_num)
  exact (Good.sum_bound univ.powerset term hterm).enlarge (by linarith only [masks hk])

lemma j_good (hk : k ≤ 2) (hx : ∀ a, Good s (x a) 1) :
    Good s (fun t => jfun (univ.inf' univ_nonempty fun a => x a t)) 12000 := by
  have h0 := (Good.min_bound univ univ_nonempty x hx).enlarge
    (show ((univ : Finset (Fin (k+1))).card:ℝ)*1 ≤ 3 by simpa using dim hk)
  have h1 := Good.const (s:=s) (M:=1) 1 (by norm_num)
  have ha := Good.const (s:=s) (M:=1) 0.2 (by norm_num)
  have hb := Good.const (s:=s) (M:=2) 1.6 (by norm_num)
  have hc := Good.const (s:=s) (M:=5) (0.249:ℝ)⁻¹ (by norm_num)
  have h := ((ha.mul ((h0.mul hc).minimum h1)).add (hb.mul h0)).sq
  simpa only [jfun,div_eq_mul_inv] using h.enlarge (show _ ≤ (12000:ℝ) by norm_num)

lemma select_good {P : ℝ → Prop} [DecidablePred P] {M N : ℝ} {f : ℝ → ℝ}
    (h : Good s (gate P) M) (hf : Good s f N) :
    Good s (fun t => if P t then f t else 0) (2*M*N) := by
  refine (h.mul hf).congr ?_
  intro t _
  by_cases ht : P t <;> simp [gate, ht]

lemma shape_good (i : ℕ) (hk : k ≤ 2) (hx : ∀ a, Good s (x a) 1)
    (hm : ∀ a, MonotoneOn (x a) s ∨ AntitoneOn (x a) s) :
    Good s (fun t => shape (k:=k) i (fun a => x a t)) 1000000 := by
  have all_le (r : ℝ) :
      Good s (gate fun t => ∀ a, r ≤ x a t) 4 := by
    have g (a) : Good s (gate fun t => r ≤ x a t) 1 := by
      apply Good.gate_of
      rcases hm a with ha | ha
      · exact Or.inl fun _ hu _ hv huv h => h.trans (ha hu hv huv)
      · exact Or.inr fun _ hu _ hv huv h => h.trans (ha hu hv huv)
    have gg := Good.gate_all univ (fun a t => r ≤ x a t) g
    simp only [mem_univ, forall_const] at gg
    exact gg.enlarge (by linarith only [dim hk])
  have no_large : Good s (gate fun t => ¬ ∃ a, 1 / 2 ≤ x a t) 4 := by
    have g (a) : Good s (gate fun t => x a t < 1/2) 1 := by
      apply Good.gate_of
      rcases hm a with ha | ha
      · exact Or.inr fun _ hu _ hv huv h => lt_of_le_of_lt (ha hu hv huv) h
      · exact Or.inl fun _ hu _ hv huv h => lt_of_le_of_lt (ha hu hv huv) h
    have gg := Good.gate_all univ (fun a t => x a t < 1/2) g
    simp only [mem_univ,forall_const] at gg
    simpa only [not_exists,not_le] using gg.enlarge (show _ ≤ (4:ℝ) by linarith only [dim hk])
  have choose : Good s (gate fun t => i = 0 ∨ (i = 1 ↔ ∃ a, 1 / 2 ≤ x a t)) 5 := by
    by_cases h0 : i = 0
    · refine (Good.const (M:=5) 1 (by norm_num)).congr ?_
      intro t _
      simp [gate,h0]
    by_cases h1 : i = 1
    · refine (no_large.gate_not.enlarge (by norm_num : (1:ℝ)+4 ≤ 5)).congr ?_
      intro t _
      simp [gate,h1]
    · refine (no_large.enlarge (by norm_num : (4:ℝ) ≤ 5)).congr ?_
      intro t _
      simp [gate,h0,h1]
  unfold shape
  by_cases hi : i = 3
  · simp only [ite_eq_left hi]
    exact (select_good (all_le a₀) (j_good hk hx)).enlarge (by norm_num)
  · simp only [ite_eq_right hi]
    exact (select_good (all_le a₀) (select_good choose (v_good hk hx).max_zero)).enlarge
      (by norm_num)

end RPM.Slice
end

end RPVarShapePart

section RPVarSlicePart

noncomputable section
open Finset Real
open scoped Classical
namespace RPM.Slice

variable {k : ℕ} {l h : ℝ} {u : Fin (k+1) → ℝ}

lemma upd_ge (hl : 1 ≤ l) (hu : ∀ a, 1 ≤ u a) (j a : Fin (k+1))
    {t : ℝ} (ht : t ∈ Set.Icc l h) : 1 ≤ Function.update u j t a := by
  by_cases hj : a = j
  · rw [hj,Function.update_self]
    exact hl.trans ht.1
  rw [Function.update_of_ne hj]
  exact hu a

lemma upd_mono (u : Fin (k+1) → ℝ) (j a : Fin (k+1)) :
    Monotone (fun t => Function.update u j t a) := by
  intro x y hxy
  by_cases hj : a = j
  · simpa only [hj, Function.update_self] using hxy
  simp only [Function.update_of_ne hj,le_refl]

def total (u : Fin (k+1) → ℝ) (j : Fin (k+1)) (t : ℝ) :=
  ∑ a, Function.update u j t a

lemma total_mono (u : Fin (k+1) → ℝ) (j : Fin (k+1)) : Monotone (total u j) :=
  fun _ _ hxy => sum_le_sum fun a _ => upd_mono u j a hxy

lemma total_pos (hl : 1 ≤ l) (hu : ∀ a, 1 ≤ u a) (j : Fin (k+1))
    {t : ℝ} (ht : t ∈ Set.Icc l h) : 0 < total u j t :=
  sum_pos (fun a _ => zero_lt_one.trans_le (upd_ge hl hu j a ht)) univ_nonempty

def ratio (u : Fin (k+1) → ℝ) (j a : Fin (k+1)) (t : ℝ) :=
  Function.update u j t a / total u j t

lemma ratio_mono (hl : 1 ≤ l) (hu : ∀ a, 1 ≤ u a) (j a : Fin (k+1)) :
    MonotoneOn (ratio u j a) (Set.Icc l h) ∨ AntitoneOn (ratio u j a) (Set.Icc l h) := by
  by_cases hj : a = j
  · subst a
    left
    intro x hx y hy hxy
    unfold ratio
    rw [div_le_div_iff₀ (total_pos hl hu j hx) (total_pos hl hu j hy),
      Function.update_self, Function.update_self, total, total,
      sum_update_of_mem (mem_univ j), sum_update_of_mem (mem_univ j),
      mul_add, mul_add, mul_comm x y]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hxy
      (sum_nonneg fun b _ => zero_le_one.trans (hu b)))
  · right
    intro x hx y _ hxy
    unfold ratio
    rw [Function.update_of_ne hj,Function.update_of_ne hj]
    exact div_le_div_of_nonneg_left (zero_le_one.trans (hu a))
      (total_pos hl hu j hx) (total_mono u j hxy)

lemma ratio_good (hl : 1 ≤ l) (hu : ∀ a, 1 ≤ u a) (j a : Fin (k+1)) :
    Good (Set.Icc l h) (ratio u j a) 1 := by
  refine Good.mono zero_le_one ?_ (ratio_mono hl hu j a)
  intro t ht
  have hp := total_pos hl hu j ht
  exact ⟨div_nonneg (zero_le_one.trans (upd_ge hl hu j a ht)) hp.le,
    (div_le_one hp).mpr (single_le_sum
      (fun b _ => zero_le_one.trans (upd_ge hl hu j b ht)) (mem_univ a))⟩

def den (u : Fin (k+1) → ℝ) (j : Fin (k+1)) (t : ℝ) :=
  ((k+1).factorial:ℝ) * ∏ a, Function.update u j t a

lemma inv_good (hl : 1 ≤ l) (hu : ∀ a, 1 ≤ u a) (j : Fin (k+1)) :
    Good (Set.Icc l h) (fun t => (den u j t)⁻¹) 1 := by
  have hd (t : ℝ) (ht : t ∈ Set.Icc l h) : 1 ≤ den u j t := by
    exact one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast (Nat.factorial_pos (k+1) : 1 ≤ (k+1).factorial))
      (one_le_prod₀ (fun a _ => upd_ge hl hu j a ht))
  refine Good.mono zero_le_one ?_ (Or.inr ?_)
  · intro t ht
    exact ⟨inv_nonneg.mpr (zero_le_one.trans (hd t ht)),inv_le_one_of_one_le₀ (hd t ht)⟩
  intro x hx y _ hxy
  refine inv_anti₀ (zero_lt_one.trans_le (hd x hx)) ?_
  exact mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun a _ => zero_le_one.trans (upd_ge hl hu j a hx))
      (fun a _ => upd_mono u j a hxy)) (Nat.cast_nonneg _)

lemma kernel_good (hk : k ≤ 2) (hl : 1 ≤ l) (i : ℕ) (A B : ℝ)
    (hu : ∀ a, 1 ≤ u a) (j : Fin (k+1)) :
    Good (Set.Icc l h) (fun t => kernel i A B (Function.update u j t)) (10^12 * exp B) := by
  have he : Good (Set.Icc l h) (fun t => exp (min (total u j t) B)) (exp B) :=
    Good.mono (exp_pos _).le (fun _ _ => ⟨(exp_pos _).le,exp_le_exp.mpr (min_le_right ..)⟩)
      (Or.inl fun _ _ _ _ hxy => exp_le_exp.mpr (min_le_min (total_mono u j hxy) le_rfl))
  have ha : Good (Set.Icc l h) (gate fun t => A < total u j t) 1 :=
    Good.gate_of (Or.inl fun _ _ _ _ hxy ha => ha.trans_le (total_mono u j hxy))
  have hb : Good (Set.Icc l h) (gate fun t => total u j t ≤ B) 1 :=
    Good.gate_of (Or.inr fun _ _ _ _ hxy hb => (total_mono u j hxy).trans hb)
  have hs := shape_good (s:=Set.Icc l h) i hk (ratio_good hl hu j) (ratio_mono hl hu j)
  have hg := select_good (ha.gate_and hb) ((he.mul hs).mul (inv_good hl hu j))
  refine (hg.enlarge (show _ ≤ 10^12 * exp B by linarith only [exp_pos B])).congr ?_
  intro t _
  change (if A < total u j t ∧ total u j t ≤ B then
    exp (min (total u j t) B) * shape i (fun a => ratio u j a t) * (den u j t)⁻¹ else 0) =
    if A < total u j t ∧ total u j t ≤ B then
      exp (total u j t) * shape i (fun a => ratio u j a t) / den u j t else 0
  split
  · rename_i hw
    rw [min_eq_left hw.2, div_eq_mul_inv]
  · rfl

end RPM.Slice
end

end RPVarSlicePart

section RPVarPart

noncomputable section
open MeasureTheory Real Finset
open scoped Classical
namespace RPM

variable {k : ℕ}

private lemma slice_inf_meas (J : Finset (Fin (k+1))) (hj : J.Nonempty) :
    Measurable (fun x : Fin (k+1) → ℝ => J.inf' hj x) := by
  induction J using Finset.induction_on with
  | empty => simp at hj
  | @insert a J _ ih =>
    rcases J.eq_empty_or_nonempty with rfl | h
    · simp only [insert_empty_eq, inf'_singleton]
      exact measurable_pi_apply a
    · simp only [inf'_insert h]
      exact (measurable_pi_apply a).inf (ih h)

private lemma slice_shape_meas (i : ℕ) : Measurable (shape (k:=k) i) := by
  have h1 : MeasurableSet {x : Fin (k+1) → ℝ | ∀ j, a₀ ≤ x j} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le measurable_const (measurable_pi_apply j)
  have h2 : MeasurableSet {x : Fin (k+1) → ℝ | ∃ j, 1/2 ≤ x j} := by
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun j => measurableSet_le measurable_const (measurable_pi_apply j)
  have h3 : MeasurableSet {x : Fin (k+1) → ℝ | i = 0 ∨ (i = 1 ↔ ∃ j, 1/2 ≤ x j)} := by
    by_cases h0 : i = 0
    · simp [h0]
    by_cases hi : i = 1
    · simpa [hi] using h2
    · simp only [h0, hi, false_or, false_iff]
      exact h2.compl
  unfold shape
  apply Measurable.ite h1 _ measurable_const
  by_cases hi : i = 3
  · simp only [ite_eq_left hi]
    exact (show Measurable jfun by unfold jfun; fun_prop).comp
      (slice_inf_meas univ univ_nonempty)
  · simp only [ite_eq_right hi]
    apply Measurable.ite h3 _ measurable_const
    unfold v
    fun_prop

theorem kernel_measurable (i : ℕ) (A B : ℝ) : Measurable (kernel (k:=k) i A B) := by
  have hm : Measurable (fun u : Fin (k+1) → ℝ => ∑ j, u j) := by fun_prop
  have hr : Measurable (fun u : Fin (k+1) → ℝ => fun j => u j / (∑ a, u a)) := by
    exact Measurable.of_eval fun j => (measurable_pi_apply j).div hm
  unfold kernel
  refine Measurable.ite ((measurableSet_lt measurable_const hm).inter
    (measurableSet_le hm measurable_const)) ?_ measurable_const
  exact (hm.exp.mul ((slice_shape_meas i).comp hr)).div (by fun_prop)

theorem kernel_abs (hk : k ≤ 2) (i : ℕ) (A B : ℝ) (u : Fin (k+1) → ℝ)
    (hu : ∀ a, 1 ≤ u a) :
    |kernel i A B u| ≤ 10^12 * exp B := by
  have h := (Slice.kernel_good (h:=u 0) hk le_rfl i A B hu 0).bound (u 0) ⟨hu 0,le_rfl⟩
  simpa only [Function.update_eq_self] using h

theorem kernel_bv (hk : k ≤ 2) {l h : ℝ} (hl : 1 ≤ l) (i : ℕ) (A B : ℝ)
    (u : Fin (k+1) → ℝ) (hu : ∀ a, u a ∈ Set.Icc l h) (j : Fin (k+1)) :
    BoundedVariationOn (fun t => kernel i A B (Function.update u j t)) (Set.Icc l h) ∧
    (eVariationOn (fun t => kernel i A B (Function.update u j t)) (Set.Icc l h)).toReal ≤
      10^12 * exp B :=
  (Slice.kernel_good hk hl i A B (fun a => hl.trans (hu a).1) j).result

end RPM
end

end RPVarPart
