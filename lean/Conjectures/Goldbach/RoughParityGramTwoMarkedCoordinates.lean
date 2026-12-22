import Mathlib
import Conjectures.Goldbach.RoughCentralEvenHingeGram

noncomputable section
namespace TwoMarks
open Cen MeasureTheory Finset Filter
open scoped Classical
abbrev E (k : ℕ) := Fin k → ℝ
abbrev Wt := (k : ℕ) → E (k+1) → ℝ
def K (σ u s t : ℝ) :=
  let a := min u (max s 0)
  let b := min u (max t 0)
  (min a b - σ * max (a+b-u) 0) / 2
def D (z : ℝ) (B : ℝ → ℝ → ℝ) (s t : ℝ) :=
  B s t - B (s-z) t - B s (t-z) + B (s-z) (t-z)
def H (s z : ℝ) := min s (min z (1-z))
def base (σ u s t : ℝ) (k : ℕ) (y : E k) :=
  if (-1:ℝ)^(k+1) = σ then I u s t k y else 0
def wt (w : Wt) (σ u s t : ℝ) (k : ℕ) (y : E k) :=
  w k (lift k u y) * base σ u s t k y
lemma gram : Gram := (Conjectures.Goldbach.RoughAllRankHingeIsometry
  Conjectures.Goldbach.RoughSimplexLaplaceGram).1
variable {s t u σ : ℝ}
lemma F_cl (k : ℕ) (x : E (k+1)) (h : ∀ i, 0 < x i) (s : ℝ) :
    F k x (max s 0) = F k x s := by
  rcases le_total 0 s with hs|hs
  · rw [max_eq_left hs]
  unfold F
  refine sum_congr rfl fun J _ => ?_
  have hh := sum_nonneg (s:=J) (fun i _ => (h i).le)
  rw [max_eq_right hs,max_eq_right (by linarith : 0 - ∑ i ∈ J, x i ≤ 0),
    max_eq_right (by linarith : s - ∑ i ∈ J, x i ≤ 0)]

lemma I_cl (u s t : ℝ) (k : ℕ) : I u (max s 0) (max t 0) k = I u s t k := by
  funext y
  simp only [I,mass]
  split
  · rename_i hx
    rw [F_cl _ _ hx,F_cl _ _ hx]
  · rfl

lemma ig (hu : 0 < u) (s t : ℝ) (k : ℕ) : Integrable (I u s t k) := by
  rw [← I_cl]
  exact (gram _ _ _ hu (le_max_right ..) (le_max_right ..)).1 k

lemma absI (hu : 0 < u) (s t : ℝ) : Summable (fun k => ∫ y, |I u s t k y|) := by
  have hh (x : ℝ) : Summable (fun k => ∫ y, I u x x k y) := by
    simpa only [I_cl] using (gram u (max x 0) (max x 0) hu (le_max_right ..) (le_max_right ..)).2.summable
  refine ((hh s).add (hh t)).of_nonneg_of_le (fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
  intro k
  rw [← integral_add (ig hu _ _ k) (ig hu _ _ k)]
  exact integral_mono (ig hu s t k).abs ((ig hu _ _ k).add (ig hu _ _ k)) (dom_I _ _ _ _)

lemma ko (hu : 0 < u) (hs : 0 ≤ s) (hst : s ≤ t) :
    K (-1) u s t = O u s t ∧
    K 1 u s t = min u (min s t) - O u s t := by
  simp only [K,O,max_eq_left hs,max_eq_left (hs.trans hst),min_eq_left hst]
  rcases le_total u s with h|h
  · rw [min_eq_left h,min_eq_left (h.trans hst),min_self,
      max_eq_right (by linarith : u-t ≤ 0),max_eq_right (by linarith : u-(s+t) ≤ 0),
      max_eq_left (by linarith : 0 ≤ u+u-u)]
    constructor <;> ring
  rw [min_eq_right h]
  rcases le_total u t with a|a
  · rw [min_eq_left a,min_eq_left h,
      max_eq_right (by linarith : u-t ≤ 0),max_eq_right (by linarith : u-(s+t) ≤ 0),
      max_eq_left (by linarith : 0 ≤ s+u-u)]
    constructor <;> ring
  rw [min_eq_right a,min_eq_left hst,max_eq_left (sub_nonneg.mpr a)]
  rcases le_total (s+t) u with b|b
  · rw [max_eq_left (sub_nonneg.mpr b),max_eq_right (sub_nonpos.mpr b)]
    constructor <;> ring
  rw [max_eq_right (sub_nonpos.mpr b),max_eq_left (sub_nonneg.mpr b)]
  constructor <;> ring

lemma par (hσ : σ = 1 ∨ σ = -1) (hu : 0 < u) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1/2) :
    HasSum (fun k => ∫ y, base σ u s t k y) (K σ u s t) := by
  have ho := (Cen.parity gram s t hs hst ht).2 u hu
  rcases hσ with rfl|rfl
  · rw [(ko hu hs hst).2]
    refine ((gram _ _ _ hu hs (hs.trans hst)).2.sub ho).congr_fun ?_
    intro k
    by_cases he : Even (k+1)
    · norm_num [base,oddI,he,he.neg_one_pow]
    · have hx := Nat.not_even_iff_odd.mp he
      norm_num [base,oddI,he,hx.neg_one_pow]
  · rw [(ko hu hs hst).1]
    refine ho.congr_fun ?_
    intro k
    by_cases he : Even (k+1)
    · norm_num [base,oddI,he,he.neg_one_pow]
    · have hx := Nat.not_even_iff_odd.mp he
      norm_num [base,oddI,he,hx.neg_one_pow]

lemma allpar (hσ : σ = 1 ∨ σ = -1) (hu : 0 < u) (hs : s ≤ 1/2) (ht : t ≤ 1/2) :
    HasSum (fun k => ∫ y, base σ u s t k y) (K σ u s t) := by
  have p (a b : ℝ) (_ha : a ≤ 1/2) (hab : a ≤ b) (hb : b ≤ 1/2) :
      HasSum (fun k => ∫ y, base σ u a b k y) (K σ u a b) := by
    simpa only [K,max_eq_left (le_max_right a 0),max_eq_left (le_max_right b 0),base,I_cl] using
      par hσ hu (le_max_right a 0) (max_le_max hab le_rfl)
      (max_le hb (by norm_num))
  rcases le_total s t with h|h
  · exact p _ _ hs h ht
  have hc : K σ u s t = K σ u t s := by simp only [K];rw [min_comm (min u (max s 0)),add_comm]
  rw [hc]
  refine (p _ _ ht h hs).congr_fun ?_
  intro k
  simp only [base,I,mass,mul_comm (F _ _ t)]

variable {a : ℝ → ℝ} {b : ℝ × ℝ → ℝ}
structure Ok (a : ℝ → ℝ) (b : ℝ × ℝ → ℝ) : Prop where
  ma : Measurable a
  mb : Measurable b
  ba : ∀ z : ℝ, 0 < z → z ≤ 1 → |a z| ≤ 1
  bb : ∀ p, |b p| ≤ 1
def rwt (a : ℝ → ℝ) (b : ℝ × ℝ → ℝ) (z : ℝ) : Wt :=
  fun _ x => a z + ∑ j, x j * b (z,x j)
def fac (a : ℝ → ℝ) (b : ℝ × ℝ → ℝ) (k : ℕ) (x : E (k+1)) (i : Fin (k+1)) :=
  x i * (rwt a b (x i) k x - x i * b (x i,x i))
def one (a : ℝ → ℝ) (b : ℝ × ℝ → ℝ) (σ u s t : ℝ) (k : ℕ) (i : Fin (k+1)) (y : E k) :=
  fac a b k (lift k u y) i * base σ u s t k y
def marks (a : ℝ → ℝ) (b : ℝ × ℝ → ℝ) (σ u s t : ℝ) (k : ℕ) (y : E k) :=
  ∑ i, one a b σ u s t k i y
lemma posL {k : ℕ} {y : E k} (h : ∀ i, 0 < lift k u y i) (i : Fin (k+1)) :
    lift k u y i ≤ u := by
  simpa only [lift_sum] using (single_le_sum (f:=lift k u y) (fun i _ => (h i).le) (mem_univ i))
lemma bound (hc : Ok a b) (hu : u ≤ 1) (σ s t : ℝ) (k : ℕ) (i : Fin (k+1)) (y : E k) :
    |one a b σ u s t k i y| ≤ 3 * lift k u y i * |I u s t k y| := by
  by_cases h : ∀ i, 0 < lift k u y i
  swap
  · simp [one,base,I,mass,h]
  let x := lift k u y
  have hx (i) : 0 < x i := h i
  have hi : x i ≤ 1 := (posL h i).trans hu
  have e (j) : |x j * b (x i,x j)| ≤ x j := by
    rw [abs_mul,abs_of_pos (hx j)]
    exact mul_le_of_le_one_right (hx j).le (hc.bb _)
  have he : |∑ j, x j * b (x i,x j)| ≤ 1 := (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum (fun j _ => e j)).trans ((lift_sum k u y).le.trans hu))
  have hh : |fac a b k x i| ≤ 3*x i := by
    unfold fac rwt
    rw [abs_mul,abs_of_pos (hx i),mul_comm (3:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (hx i).le
    refine (abs_sub ..).trans ?_
    exact (add_le_add ((abs_add_le ..).trans (add_le_add (hc.ba _ (hx i) hi) he))
      ((e i).trans hi)).trans (by norm_num)
  rw [one,abs_mul]
  refine mul_le_mul hh ?_ (abs_nonneg _) (mul_nonneg (by norm_num) (hx i).le)
  unfold base;split <;> simp

lemma ib (σ s t : ℝ) (hu : 0 < u) (k : ℕ) : Integrable (base σ u s t k) := by
  unfold base
  by_cases h : (-1:ℝ)^(k+1) = σ
  · simpa only [h,ite_true] using ig hu s t k
  · simp [h]

lemma ml (k : ℕ) (u : ℝ) (i : Fin (k+1)) : Measurable (fun y => lift k u y i) := by
  unfold lift
  split <;> fun_prop
lemma io (hc : Ok a b) (hu : 0 < u) (hu' : u ≤ 1) (σ s t : ℝ)
    (k : ℕ) (i : Fin (k+1)) : Integrable (one a b σ u s t k i) := by
  have hm : Measurable (fun y => fac a b k (lift k u y) i) := by
    have ha := hc.ma
    have hb := hc.mb
    exact (ml k u i).mul (((ha.comp (ml k u i)).add (Finset.measurable_fun_sum _ fun j _ =>
      (ml k u j).mul (hb.comp ((ml k u i).prodMk (ml k u j))))).sub
        ((ml k u i).mul (hb.comp ((ml k u i).prodMk (ml k u i)))))
  refine ((ig hu s t k).abs.const_mul 3).mono'
    (hm.aestronglyMeasurable.mul (ib σ s t hu k).aestronglyMeasurable) ?_
  filter_upwards with y
  rw [Real.norm_eq_abs]
  refine (bound hc hu' σ s t k i y).trans ?_
  by_cases h : ∀ i, 0 < lift k u y i
  · exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) ((posL h i).trans hu'))
      (abs_nonneg _)
  · simp [I,mass,h]

lemma finite (hc : Ok a b) (hu : 0 < u) (hu' : u ≤ 1) (σ s t : ℝ) (k : ℕ) :
    Integrable (marks a b σ u s t k) :=
  integrable_finsetSum _ fun i _ => io hc hu hu' σ s t k i
lemma abs_sum (hc : Ok a b) (hu : 0 < u) (hu' : u ≤ 1) (σ s t : ℝ) :
    Summable (fun k => ∫ y, ∑ i, |one a b σ u s t k i y|) := by
  refine ((absI hu s t).mul_left 3).of_nonneg_of_le
    (fun _ => integral_nonneg fun _ => sum_nonneg fun _ _ => abs_nonneg _) ?_
  intro k
  rw [← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun i _ => (io hc hu hu' σ s t k i).abs)
    ((ig hu s t k).abs.const_mul 3) fun y => ?_
  calc
    _ ≤ ∑ i, 3*lift k u y i * |I u s t k y| := sum_le_sum fun i _ => bound hc hu' σ s t k i y
    _ ≤ _ := by
      rw [← sum_mul,← mul_sum,lift_sum]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) hu') (abs_nonneg _)

variable {k : ℕ}
lemma Fsymm (x : E (k+1)) (σ : Equiv.Perm (Fin (k+1))) (t : ℝ) :
    F k (x ∘ σ) t = F k x t := by
  unfold F
  conv_rhs => rw [← image_univ_of_surjective σ.surjective, powerset_image,
    sum_image (image_injective σ.injective).injOn]
  refine sum_congr rfl fun J _ => ?_
  rw [card_image_of_injective J σ.injective,sum_image σ.injective.injOn]
  rfl

lemma cons_up (u : ℝ) (k : ℕ) (a : ℝ) (y : E k) :
    lift (k+1) u (Fin.cons a y) = Fin.cons a (lift k (u-a) y) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [lift]
  · simp only [Fin.cons_succ,lift,Fin.val_succ,Nat.succ_lt_succ_iff]
    split
    · rename_i h
      change (Fin.cons a y : E (k+1)) (Fin.succ (⟨j.val,h⟩ : Fin k)) = _
      rw [Fin.cons_succ]
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
      ring

lemma shiftF (x : E (k+2)) (t : ℝ) :
    F (k+1) x t = F k (fun i => x i.succ) t - F k (fun i => x i.succ) (t-x 0) := by
  let σ := (Fin.succ : Fin (k+1) → Fin (k+2))
  have hi : Function.Injective σ := Fin.succ_injective _
  have hn : (0 : Fin (k+2)) ∉ univ.image σ := by simp [σ]
  have eu : (univ : Finset (Fin (k+2))) = insert 0 (univ.image σ) := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · exact iff_of_true (mem_univ _) (mem_insert_of_mem (mem_image_of_mem σ (mem_univ j)))

  unfold F
  rw [eu,sum_powerset_insert hn, ← sum_add_distrib,powerset_image,
    sum_image (image_injective hi).injOn, ← sum_sub_distrib]
  refine sum_congr rfl fun J _ => ?_
  have hj : 0 ∉ J.image σ := by simp [σ]
  rw [card_insert_of_notMem hj,card_image_of_injective J hi,pow_succ,
    sum_insert hj,sum_image hi.injOn, ← sub_sub]
  unfold σ
  ring

lemma same (a b σ u s t) (k : ℕ) (i : Fin (k+1)) (f : ℝ → ℝ) :
    (∫ y, f (one a b σ u s t k i y)) = ∫ y, f (one a b σ u s t k (Fin.last k) y) := by
  obtain ⟨e,he,hh⟩ := exch k u i
  rw [← he.integral_comp' (fun y => f (one a b σ u s t k (Fin.last k) y))]
  apply integral_congr_ae
  filter_upwards with y
  let p := Equiv.swap i (Fin.last k)
  let x := lift k u y
  have h : (∀ j, 0 < (x ∘ p) j) ↔ ∀ j, 0 < x j :=
    ⟨fun ha j => by simpa using ha (p.symm j),fun ha j => ha (p j)⟩
  have hm (z) : rwt a b z k (x ∘ p) = rwt a b z k x :=
    congrArg (a z + ·) (Equiv.sum_comp p (fun j => x j*b (z,x j)))
  simp only [Function.comp_apply,one,fac,base,I,mass,hh]
  simp only [p,x,Function.comp_apply] at hm h

  rw [Fsymm,Fsymm,Equiv.prod_comp (Equiv.swap i (Fin.last k)) (lift k u y)]
  simp only [Equiv.swap_apply_right,hm]
  by_cases hx : ∀ j, 0 < x j
  · rw [ite_eq_left hx,ite_eq_left (h.mpr hx)]
  · rw [ite_eq_right hx,ite_eq_right (mt h.mp hx)]

def sl (a : ℝ → ℝ) (b : ℝ × ℝ → ℝ) (σ u s t : ℝ) (n : ℕ) (p : ℝ × E n) :=
  ((n:ℝ)+2)*one a b σ u s t (n+1) 0 (Fin.cons p.1 p.2)
lemma slicep (hc : Ok a b) (hu : 0 < u) (hu' : u ≤ 1) (σ s t : ℝ) (n : ℕ) :
    Integrable (sl a b σ u s t n) ∧
    (∫ y, marks a b σ u s t (n+1) y) = ∫ p, sl a b σ u s t n p ∧
    (∫ y, ∑ i, |one a b σ u s t (n+1) i y|) = ∫ p, ‖sl a b σ u s t n p‖ := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have he : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have hm (i : Fin (n+2)) (_ : i ∈ univ) := io hc hu hu' σ s t (n+1) i
  have eq (y) : sl a b σ u s t n (e y) = ((n:ℝ)+2)*one a b σ u s t (n+1) 0 y := by
    have hh : (Fin.cons (e y).1 (e y).2 : Fin (n+1) → ℝ) = y := by
      simpa only [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
        Equiv.coe_fn_mk,Fin.insertNth_zero'] using e.symm_apply_apply y
    rw [sl,hh]
  refine ⟨?_,?_,?_⟩
  · apply (he.integrable_comp_emb e.measurableEmbedding).mp
    simp only [Function.comp_def,eq]
    exact (hm 0 (mem_univ _)).const_mul _
  · have hx (i) : (∫ y, one a b σ u s t (n+1) i y) = ∫ y, one a b σ u s t (n+1) 0 y :=
      (same _ _ _ _ _ _ _ i id).trans (same _ _ _ _ _ _ _ 0 id).symm
    rw [show marks a b σ u s t (n+1) = (fun y => ∑ i, one a b σ u s t (n+1) i y) from rfl,integral_finsetSum _ hm,← he.integral_comp' (sl a b σ u s t n)]
    simp only [hx,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat,
      eq,integral_const_mul]
  · have hx (i) : (∫ y, |one a b σ u s t (n+1) i y|) = ∫ y, |one a b σ u s t (n+1) 0 y| :=
      (same _ _ _ _ _ _ _ i abs).trans (same _ _ _ _ _ _ _ 0 abs).symm
    rw [integral_finsetSum _ (fun i hi => (hm i hi).abs),
      ← he.integral_comp' (fun p => ‖sl a b σ u s t n p‖)]
    simp only [hx,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat,
      eq,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+2),integral_const_mul]

lemma okc (hc : Ok a b) (z : ℝ) : Ok (fun w => b (z,w)) 0 :=
  ⟨hc.mb.comp (measurable_const.prodMk measurable_id),measurable_const,
    fun w _ _ => hc.bb _,fun _ => by simp⟩
lemma rest_eq (a b z σ u s t n) :
    wt (rwt a b z) σ u s t n = fun y =>
      a z * base σ u s t n y + marks (fun w => b (z,w)) 0 σ u s t n y := by
  funext y
  simp only [wt,rwt,marks,one,fac,Pi.zero_apply,mul_zero,sum_const_zero,add_zero,sub_zero,
    ← sum_mul,add_mul]
lemma ir (hc : Ok a b) (hu : 0 < u) (hu' : u ≤ 1) (z σ s t n) :
    Integrable (wt (rwt a b z) σ u s t n) := by
  rw [rest_eq]
  exact ((ib σ s t hu n).const_mul _).add (finite (okc hc z) hu hu' σ s t n)

lemma sl_pos {z : ℝ} (hz : 0 < z) (a b σ u s t n) (y : E n) :
    sl a b σ u s t n (z,y) = D z (fun l r => wt (rwt a b z) (-σ) (u-z) l r n y) s t := by
  let x := lift n (u-z) y
  have hc : (∀ i : Fin (n+2), 0 < (Fin.cons z x : E (n+2)) i) ↔ ∀ i, 0 < x i :=
    ⟨fun h i => by simpa using h i.succ,
      fun h i => Fin.cases (by simpa using hz) (fun j => by simpa using h j) i⟩
  have hp : ((-1:ℝ)^(n+1+1) = σ) ↔ ((-1:ℝ)^(n+1) = -σ) := by rw [pow_succ];constructor <;> intro h <;> linarith
  have hf : fac a b (n+1) (Fin.cons z x) 0 = z*rwt a b z n x := by
    simp only [fac,rwt,Fin.cons_zero,Fin.sum_univ_succ,Fin.cons_succ]
    ring
  simp only [sl,one,cons_up,base,hp,D,wt,I,mass]
  rw [hf]
  by_cases h : (-1:ℝ)^(n+1) = -σ
  swap
  · simp only [h,ite_false,mul_zero];ring
  simp only [h,ite_true]
  by_cases hx : ∀ i, 0 < x i
  · rw [ite_eq_left (hc.mpr hx),ite_eq_left hx,ite_eq_left hx,ite_eq_left hx,ite_eq_left hx]
    rw [shiftF,shiftF (Fin.cons z x) t,Fin.prod_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ, Nat.factorial_succ (n+1),Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    have hd : (n:ℝ)+1+1 ≠ 0 := by positivity
    dsimp [x]
    rw [show (n:ℝ)+2 = n+1+1 by ring]
    field_simp
    ring
  · rw [ite_eq_right (mt hc.mp hx),ite_eq_right hx,ite_eq_right hx,ite_eq_right hx,ite_eq_right hx]
    ring

lemma sl_else {z : ℝ} (hz : z ∉ Set.Ioo (0:ℝ) u) (a b σ s t n) (y : E n) :
    sl a b σ u s t n (z,y) = 0 := by
  have hn : ¬∀ i, 0 < lift (n+1) u (Fin.cons z y) i := by
    rw [cons_up]
    intro h
    apply hz
    have hh : ∀ i, 0 < lift n (u-z) y i := fun i => by simpa using h i.succ
    have he := posL hh (0 : Fin (n+1))
    exact ⟨by simpa using h 0, sub_pos.mp ((hh _).trans_le he)⟩
  simp [sl,one,base,I,mass,hn]

def si (a : ℝ → ℝ) (b : ℝ × ℝ → ℝ) (σ u s t : ℝ) (n : ℕ) (z : ℝ) :=
  ∫ y, sl a b σ u s t n (z,y)

lemma integD {α : Type} [MeasurableSpace α] {μ : Measure α} (z s t : ℝ)
    (v : ℝ → ℝ → α → ℝ) (hi : ∀ x y, Integrable (v x y) μ) :
    (∫ y, D z (fun p q => v p q y) s t ∂μ) = D z (fun p q => ∫ y, v p q y ∂μ) s t := by
  simp only [D]
  have h := (hi s t).sub (hi (s-z) t)
  have g := h.sub (hi s (t-z))
  simp only [Pi.sub_def] at h g
  rw [integral_add g (hi (s-z) (t-z)),integral_sub h (hi s (t-z)),
    integral_sub (hi s t) (hi (s-z) t)]

lemma pass (hc : Ok a b) (hu : 0 < u) (hu' : u ≤ 1) (σ : ℝ)
    (hs : s ≤ 1/2) (ht : t ≤ 1/2) (P : ℝ → ℝ → ℝ → ℝ)
    (hp : ∀ z ∈ Set.Ioo (0:ℝ) u, ∀ x y : ℝ, x ≤ 1/2 → y ≤ 1/2 →
      HasSum (fun n => ∫ v, wt (rwt a b z) (-σ) (u-z) x y n v) (P z x y)) :
    HasSum (fun n => ∫ y, marks a b σ u s t (n+1) y)
      (∫ z in Set.Ioo (0:ℝ) u, D z (P z) s t) ∧
    IntegrableOn (fun z => D z (P z) s t) (Set.Ioo (0:ℝ) u) := by
  have hh := slicep hc hu hu' σ s t
  have hi (n) : Integrable (si a b σ u s t n) := (hh n).1.integral_prod_left
  have ha : Summable (fun n => ∫ z, ‖si a b σ u s t n z‖) := by
    have hb := (summable_nat_add_iff 1).mpr (abs_sum hc hu hu' σ s t)
    refine hb.of_nonneg_of_le (fun n => integral_nonneg fun z => norm_nonneg _) ?_
    intro n
    rw [(hh n).2.2]
    refine le_trans ?_ (integral_prod _ (hh n).1.norm).symm.le
    exact integral_mono (hi n).norm (hh n).1.integral_norm_prod_left
      (fun z => norm_integral_le_integral_norm _)
  have he : (fun z => ∑' n, si a b σ u s t n z) =
      (Set.Ioo (0:ℝ) u).indicator (fun z => D z (P z) s t) := by
    funext z
    by_cases hz : z ∈ Set.Ioo (0:ℝ) u
    swap
    · simp [si,sl_else hz,Set.indicator_of_notMem hz]
    rw [Set.indicator_of_mem hz]
    have hz' : 0 < u-z := sub_pos.mpr hz.2
    have hzu : u-z ≤ 1 := by linarith [hz.1]
    have ha := hp z hz
    have hs' := (sub_le_self s hz.1.le).trans hs
    have ht' := (sub_le_self t hz.1.le).trans ht
    apply HasSum.tsum_eq
    refine ((((ha _ _ hs ht).sub (ha _ _ hs' ht)).sub (ha _ _ hs ht')).add
      (ha _ _ hs' ht')).congr_fun ?_
    intro n
    unfold si
    simp_rw [sl_pos hz.1]
    rw [integD z s t (fun p q => wt (rwt a b z) (-σ) (u-z) p q n)
      (fun x y => ir hc hz' hzu z _ x y _)]
    rfl
  constructor
  · rw [← integral_indicator measurableSet_Ioo,← he]
    refine (hasSum_integral_of_summable_integral_norm hi ha).congr_fun ?_
    intro n
    rw [(hh n).2.1]
    exact integral_prod _ (hh n).1
  · rw [← integrable_indicator_iff measurableSet_Ioo,← he]
    let v := si a b σ u s t
    have hn (i : ℕ) : ∫⁻ z, ‖v i z‖ₑ = ‖∫ z, ‖v i z‖‖ₑ := by
      dsimp [eNorm]
      rw [lintegral_coe_eq_integral _ (hi i).norm, ENNReal.coe_nnreal_eq, coe_nnNorm,
        Real.norm_of_nonneg (integral_nonneg (fun z => abs_nonneg (v i z)))]
      simp only [coe_nnNorm,Real.norm_eq_abs]
    refine ⟨?_,?_⟩
    · exact AEStronglyMeasurable.tsum (fun i => (hi i).aestronglyMeasurable)
    · unfold HasFiniteIntegral
      refine lt_of_le_of_lt (lintegral_mono fun z => eNorm_tsum_le_tsum_eNorm (f:=fun i => v i z)) ?_
      rw [lintegral_tsum (fun i => (hi i).aestronglyMeasurable.eNorm),funext hn]
      exact lt_top_iff_ne_top.mpr (ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 ha.abs))

lemma negs (hσ : σ = 1 ∨ σ = -1) : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl|rfl <;> norm_num
lemma oneLayer (hc : Ok a 0) (hu : 0 < u) (hu' : u ≤ 1) (hσ : σ = 1 ∨ σ = -1)
    (hs : s ≤ 1/2) (ht : t ≤ 1/2) :
    HasSum (fun n => ∫ y, marks a 0 σ u s t (n+1) y)
      (∫ z in Set.Ioo (0:ℝ) u, a z * D z (K (-σ) (u-z)) s t) ∧
    IntegrableOn (fun z => a z * D z (K (-σ) (u-z)) s t) (Set.Ioo (0:ℝ) u) := by
  have e := pass hc hu hu' σ hs ht (fun z x y => a z * K (-σ) (u-z) x y) (by
    intro z hz x y hx hy
    have hh := (allpar (negs hσ) (sub_pos.mpr hz.2) hx hy).mul_left (a z)
    simpa only [wt,rwt,Pi.zero_apply,mul_zero,sum_const_zero,add_zero,integral_const_mul] using hh)
  simpa only [D,mul_add,mul_sub] using e

def clip (u s : ℝ) := min u (max s 0)
def tip (a : ℝ → ℝ) (σ u s t : ℝ) := if σ = -1 then a u * clip u s * clip u t else 0
lemma unit (a : ℝ → ℝ) (σ s t : ℝ) (hu : 0 < u) :
    (∫ y, marks a 0 σ u s t 0 y) = tip a σ u s t := by
  have h0 : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
    rw [show (volume : Measure (Fin 0 → ℝ)) = Measure.pi (fun _ => volume) from rfl,Measure.pi_univ]
    simp
  have ef (y : E 0) (q : ℝ) : F 0 (lift 0 u y) q = clip u q := by
    have eu : (univ : Finset (Fin (0+1))) = {0} := by ext i;fin_cases i;simp
    have es : ({0} : Finset (Fin (0+1))).powerset = {∅,{0}} := by decide
    rw [F,eu,es]
    simp [lift,sum_insert,clip]
    simp only [max_def,min_def];split_ifs <;> linarith
  have ew (y : E 0) : marks a 0 σ u s t 0 y = tip a σ u s t := by
    have hx : ∀ i, 0 < lift 0 u y i := by simp [lift,hu]
    simp only [marks,one,fac,rwt,base,I,mass,ite_eq_left hx,ef]
    by_cases h : σ = -1
    · subst σ
      simp [lift,tip]
      field_simp
    · simp [tip,h,Ne.symm h]
  simp_rw [ew]
  rw [integral_const]
  simp [Measure.real,h0]

def inner (a : ℝ → ℝ) (σ u s t : ℝ) :=
  ∫ w in Set.Ioo (0:ℝ) u, a w * D w (K (-σ) (u-w)) s t
lemma allOne (hc : Ok a 0) (hu : 0 < u) (hu' : u ≤ 1) (hσ : σ = 1 ∨ σ = -1)
    (hs : s ≤ 1/2) (ht : t ≤ 1/2) :
    HasSum (fun n => ∫ y, marks a 0 σ u s t n y) (inner a σ u s t + tip a σ u s t) := by
  rw [← hasSum_nat_add_iff' 1,sum_range_one,unit _ _ _ _ hu,add_sub_cancel_right]
  exact (oneLayer hc hu hu' hσ hs ht).1

def row (b : ℝ × ℝ → ℝ) (z w : ℝ) := b (z,w)
def mix (a : ℝ → ℝ) (b : ℝ × ℝ → ℝ) (σ u z s t : ℝ) :=
  a z * K (-σ) (u-z) s t + (inner (row b z) (-σ) (u-z) s t + tip (row b z) (-σ) (u-z) s t)

lemma layers (hc : Ok a b) (hσ : σ = 1 ∨ σ = -1) (hs : s ≤ 1/2) (ht : t ≤ 1/2) :
    HasSum (fun n => ∫ y, marks a b σ 1 s t (n+1) y)
      (∫ z in Set.Ioo (0:ℝ) 1, D z (mix a b σ 1 z) s t) ∧
    IntegrableOn (fun z => D z (mix a b σ 1 z) s t) (Set.Ioo (0:ℝ) 1) := by
  refine pass hc zero_lt_one le_rfl σ hs ht _ ?_
  intro z hz x y hx hy
  have hp := sub_pos.mpr hz.2
  have hl : 1-z ≤ 1 := sub_le_self _ hz.1.le
  refine (((allpar (negs hσ) hp hx hy).mul_left (a z)).add
    (allOne (okc hc z) hp hl (negs hσ) hx hy)).congr_fun ?_
  intro n
  rw [rest_eq,integral_add ((ib _ _ _ hp _).const_mul _)
    (finite (okc hc z) hp hl _ _ _ _),integral_const_mul]

def B (b : ℝ × ℝ → ℝ) (σ s t z w : ℝ) := b (z,w) * D z (D w (K σ (1-z-w))) s t
def C2 (b : ℝ × ℝ → ℝ) (s t z : ℝ) := b (z,1-z) * H s z * H t z

lemma innerD (hc : Ok a b) (hσ : σ = 1 ∨ σ = -1) (hs : s ≤ 1/2) (ht : t ≤ 1/2)
    {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1) :
    D z (inner (row b z) (-σ) (1-z)) s t =
    ∫ w in Set.Ioo (0:ℝ) (1-z), B b σ s t z w := by
  let μ := volume.restrict (Set.Ioo (0:ℝ) (1-z))
  let v := fun x y w => b (z,w) * D w (K σ (1-z-w)) x y
  have hi (x y) (hx : x ≤ 1/2) (hy : y ≤ 1/2) : Integrable (v x y) μ := by
    simpa only [neg_neg,IntegrableOn,v,μ] using (oneLayer (okc hc z) (sub_pos.mpr hz.2) (sub_le_self _ hz.1.le)
      (negs hσ) hx hy).2
  have hx := (sub_le_self s hz.1.le).trans hs
  have hy := (sub_le_self t hz.1.le).trans ht
  have i := hi _ _ hs ht
  have j := hi _ _ hx ht
  have k := hi _ _ hs hy
  have l := hi _ _ hx hy
  have ij := i.sub j
  have ijk := ij.sub k
  simp only [Pi.sub_def] at ij ijk
  have he (w) : B b σ s t z w =
      v s t w - v (s-z) t w - v s (t-z) w + v (s-z) (t-z) w := by
    simp only [B,D,v,mul_add,mul_sub]
  simp_rw [he]
  rw [integral_add ijk l,integral_sub ij k,integral_sub i j]
  simp only [inner,D,row,neg_neg,v,μ]

lemma hclip (hs : 0 ≤ s) (hs' : s ≤ 1/2) {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1) :
    clip (1-z) s - clip (1-z) (s-z) = H s z := by
  have h1 := hz.1
  have h2 := hz.2
  simp only [clip,H,max_eq_left hs,min_def,max_def]
  split_ifs <;> linarith

lemma tipD (hs : 0 ≤ s) (hs' : s ≤ 1/2) (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1) (b : ℝ × ℝ → ℝ) (σ : ℝ) :
    D z (tip (row b z) (-σ) (1-z)) s t =
      if σ = 1 then C2 b s t z else 0 := by
  simp only [D,tip,neg_inj]
  split
  · rw [C2,← hclip hs hs' hz,← hclip ht ht' hz]
    unfold row;ring
  · ring
lemma dec (hc : Ok a b) (hσ : σ = 1 ∨ σ = -1)
    (hs : 0 ≤ s) (hs' : s ≤ 1/2) (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1) :
    D z (mix a b σ 1 z) s t = a z * D z (K (-σ) (1-z)) s t +
      (∫ w in Set.Ioo (0:ℝ) (1-z), B b σ s t z w) + (if σ = 1 then C2 b s t z else 0) := by
  rw [← innerD hc hσ hs' ht' hz,← tipD hs hs' ht ht' hz]
  simp only [D,mix]
  ring

lemma intC (hc : Ok a b) (σ s t : ℝ) :
    IntegrableOn (fun z => if σ = 1 then C2 b s t z else 0) (Set.Ioo (0:ℝ) 1) := by
  by_cases h : σ = 1
  swap
  · simp [h]
  simp only [h,ite_true,C2,mul_assoc]
  have hi : IntegrableOn (fun z => H s z * H t z) (Set.Ioo (0:ℝ) 1) := by
    apply IntegrableOn.mono_set _ Set.Ioo_subset_Icc_self
    exact (show Continuous (fun z => H s z * H t z) by unfold H;fun_prop).integrableOn_Icc
  exact Integrable.bdd_mul hi
    (hc.mb.comp (measurable_id.prodMk (measurable_const.sub measurable_id))).aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hc.bb _)

lemma double (hc : Ok a b) (hσ : σ = 1 ∨ σ = -1)
    (hs : 0 ≤ s) (hs' : s ≤ 1/2) (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    HasSum (fun n => ∫ y, marks a b σ 1 s t (n+1) y)
      ((∫ z in Set.Ioo (0:ℝ) 1, a z * D z (K (-σ) (1-z)) s t) +
       (∫ z in Set.Ioo (0:ℝ) 1, ∫ w in Set.Ioo (0:ℝ) (1-z), B b σ s t z w) +
       (if σ = 1 then (∫ z in Set.Ioo (0:ℝ) 1, C2 b s t z) else 0)) := by
  let μ := volume.restrict (Set.Ioo (0:ℝ) 1)
  let v (z : ℝ) := a z * D z (K (-σ) (1-z)) s t
  let w (z : ℝ) := ∫ x in Set.Ioo (0:ℝ) (1-z), B b σ s t z x
  let c (z : ℝ) := if σ = 1 then C2 b s t z else 0
  have hv : Integrable v μ :=
    (oneLayer (show Ok a 0 from ⟨hc.ma,measurable_const,hc.ba,fun _ => by simp⟩)
      zero_lt_one le_rfl hσ hs' ht').2
  have hi := layers hc hσ hs' ht'
  have he : (fun z => D z (mix a b σ 1 z) s t) =ᵐ[μ] (fun z => v z + w z + c z) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact dec hc hσ hs hs' ht ht' hz
  have hc' : Integrable c μ := intC hc _ _ _
  have hj : Integrable (fun z => v z + w z + c z) μ := Integrable.congr hi.2 he
  have hw : Integrable w μ := by
    simpa only [Pi.sub_def,add_sub_cancel_right,add_sub_cancel_left] using (hj.sub hc').sub hv
  have ec : (∫ z, c z ∂μ) = (if σ = 1 then (∫ z in Set.Ioo (0:ℝ) 1, C2 b s t z) else 0) := by
    by_cases h : σ = 1 <;> simp [μ,c,h]
  have e := integral_congr_ae he
  have hsum := hv.add hw
  simp only [Pi.add_def] at hsum
  rw [integral_add hsum hc',integral_add hv hw,ec] at e
  rw [← e]
  exact hi.1

def M (f : ℝ → ℝ) (g : ℝ × ℝ → ℝ) (k : ℕ) (x : E (k+1)) :=
  (∑ i, (x i)^2 * f (x i)) +
  ∑ i, ∑ j ∈ univ.erase i, x i * x j * g (x i,x j)

def expr (s t σ : ℝ) (f : ℝ → ℝ) (g : ℝ × ℝ → ℝ) (k : ℕ) (y : E k) :=
  let x := lift k 1 y
  if 2 ≤ k+1 ∧ (-1:ℝ)^(k+1) = σ ∧ ∀ i, 0 < x i then
    M f g k x * F k x s * F k x t / (((k+1).factorial:ℝ) * ∏ i, x i)
  else 0

lemma m_eq (f g k) (x : E (k+1)) :
    M f g k x = ∑ i, fac (fun z => z*f z) g k x i := by
  rw [M,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [fac,rwt,← add_sum_erase _ (fun j => x j * g (x i,x j)) (mem_univ i)]
  simp only [mul_assoc,← mul_sum]
  ring

lemma expr_eq (s t σ f g k) : expr s t σ f g (k+1) =
    marks (fun z => z*f z) g σ 1 s t (k+1) := by
  funext y
  simp only [expr,m_eq,marks,one,← sum_mul,base,I,mass,show 2 ≤ k+1+1 by omega,true_and]
  by_cases h : (-1:ℝ)^(k+1+1) = σ
  swap
  · simp [h]
  simp only [h,true_and,ite_true]
  split <;> ring

lemma finish (s t σ : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1/2) (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hσ : σ = 1 ∨ σ = -1)
    (f : ℝ → ℝ) (g : ℝ × ℝ → ℝ) (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ z, |f z| ≤ 1) (bg : ∀ p, |g p| ≤ 1) :
    (∀ k, Integrable (expr s t σ f g k)) ∧
    Summable (fun k => ∫ y, |expr s t σ f g k y|) ∧
    HasSum (fun k => ∫ y, expr s t σ f g k y)
      ((∫ z in Set.Ioo (0:ℝ) 1, z*f z * D z (K (-σ) (1-z)) s t) +
       (∫ z in Set.Ioo (0:ℝ) 1, ∫ w in Set.Ioo (0:ℝ) (1-z), B g σ s t z w) +
       (if σ = 1 then (∫ z in Set.Ioo (0:ℝ) 1, C2 g s t z) else 0)) := by
  have hc : Ok (fun z => z*f z) g :=
    ⟨measurable_id.mul hf,hg,fun z hz hz' => by
      rw [abs_mul,abs_of_pos hz]
      exact (mul_le_of_le_one_right hz.le (bf _)).trans hz',bg⟩
  have hz : expr s t σ f g 0 = 0 := by funext y;simp [expr]
  have hi (k) : Integrable (expr s t σ f g k) := by
    cases k with
    | zero => rw [hz];exact integrable_zero _ _ _
    | succ k => rw [expr_eq];exact finite hc zero_lt_one le_rfl _ _ _ _
  refine ⟨hi,?_,?_⟩
  · rw [← summable_nat_add_iff 1]
    refine ((summable_nat_add_iff 1).mpr (abs_sum hc zero_lt_one le_rfl σ s t)).of_nonneg_of_le
      (fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
    intro n
    refine integral_mono (hi _).abs
      (integrable_finsetSum _ fun i _ => (io hc zero_lt_one le_rfl σ s t (n+1) i).abs) ?_
    intro y
    change |expr s t σ f g (n+1) y| ≤ _
    rw [expr_eq,marks]
    exact abs_sum_le_sum_abs _ _
  · rw [← hasSum_nat_add_iff' 1,sum_range_one,hz]
    simp only [Pi.zero_apply,integral_zero,sub_zero,expr_eq]
    exact double hc hσ hs hs' ht ht'

end TwoMarks
end

theorem Conjectures.Goldbach.RoughParityGramTwoMarkedCoordinates : (by
  classical
  exact
    let lift := fun (k : ℕ) (y : Fin k → ℝ) (i : Fin (k+1)) =>
      if h : i.val < k then y ⟨i.val,h⟩ else 1 - ∑ j, y j
    let F := fun (k : ℕ) (x : Fin (k+1) → ℝ) (t : ℝ) =>
      ∑ J ∈ (Finset.univ : Finset (Fin (k+1))).powerset,
        (-1:ℝ)^J.card * max (t - ∑ i ∈ J, x i) 0
    let K := fun (σ u s t : ℝ) =>
      let a := min u (max s 0)
      let b := min u (max t 0)
      (min a b - σ * max (a+b-u) 0) / 2
    let D := fun (z : ℝ) (B : ℝ → ℝ → ℝ) (s t : ℝ) =>
      B s t - B (s-z) t - B s (t-z) + B (s-z) (t-z)
    let H := fun (t z : ℝ) => min t (min z (1-z))
    ∀ s t σ : ℝ, 0 ≤ s → s ≤ 1/2 → 0 ≤ t → t ≤ 1/2 →
      (σ = 1 ∨ σ = -1) →
    ∀ (f : ℝ → ℝ) (g : ℝ × ℝ → ℝ), Measurable f → Measurable g →
      (∀ z, |f z| ≤ 1) → (∀ p, |g p| ≤ 1) →
    let M := fun (k : ℕ) (x : Fin (k+1) → ℝ) =>
      (∑ i, (x i)^2 * f (x i)) +
      ∑ i, ∑ j ∈ Finset.univ.erase i, x i * x j * g (x i, x j)
    let I := fun (k : ℕ) (y : Fin k → ℝ) =>
      let x := lift k y
      if 2 ≤ k+1 ∧ (-1:ℝ)^(k+1) = σ ∧ ∀ i, 0 < x i then
        M k x * F k x s * F k x t / (((k+1).factorial:ℝ) * ∏ i, x i)
      else 0
    let A := fun z : ℝ => z * f z * D z (K (-σ) (1-z)) s t
    let B := fun z w : ℝ => g (z,w) * D z (D w (K σ (1-z-w))) s t
    let C := fun z : ℝ => g (z,1-z) * H s z * H t z
    (∀ k, MeasureTheory.Integrable (I k)) ∧
    Summable (fun k => ∫ y, |I k y|) ∧
    HasSum (fun k => ∫ y, I k y)
      ((∫ z in Set.Ioo (0:ℝ) 1, A z) +
       (∫ z in Set.Ioo (0:ℝ) 1, ∫ w in Set.Ioo (0:ℝ) (1-z), B z w) +
       (if σ = 1 then (∫ z in Set.Ioo (0:ℝ) 1, C z) else 0))) := by
  exact TwoMarks.finish
