import Conjectures.BenGreen.GowersFixed.Scalar
import Conjectures.BenGreen.GowersFixed.Structural
import Conjectures.BenGreen.GowersFixed.Tests

-- SPDX-License-Identifier: Apache-2.0

/-! The simultaneous probe hypothesis used in affine fitting. -/
noncomputable section
namespace BGFixed.Fit
open Finset Function Side
open scoped BigOperators Matrix Classical

variable {p n d : ℕ} [Fact p.Prime]

abbrev Edge (p n : ℕ) := Edges (Vec p n)
abbrev Probes (p n d : ℕ) := Grid p n d → Table p n 1

def sliceAt (T : Table p n (d+1)) : Probes p n d :=
  fun u x v => T x (Fin.cons (v 0) u)

def probeAt (T : Table p n (d+1)) (e : Edge p n) : Form p n (d+1) :=
  defect T e.1 e.2.1 e.2.2

lemma multi_ones {T : Table p n (d+1)} (hT : ∀ x, Multi (T x))
    (u : Grid p n d) (x : Vec p n) : Multi (sliceAt T u x) := by
  intro v i a b
  rw [Subsingleton.elim i 0]
  simp only [sliceAt,update_self]
  exact (hT x).head u _ _

lemma multi_raw {T : Table p n (d+1)} (hT : ∀ x, Multi (T x)) : Multi (sliceAt T) := by
  intro z i a b
  funext x v
  exact (hT x).slice _ z i a b

lemma exact_ones (T : Table p n (d+1)) {e : Edge p n} (he : probeAt T e = 0)
    (u : Grid p n d) : defect (sliceAt T u) e.1 e.2.1 e.2.2 = 0 := by
  funext v
  exact congrFun he (Fin.cons (v 0) u)

structure Family (H : Finset (Vec p n)) (T : Table p n (d+1)) (q : ℝ) where
  edges : Finset (Edge p n)
  table : Edge p n → Table p n (d+1)
  list : Grid p n d → Finset (Table p n 1)
  dense : q ≤ density edges
  small : ∀ u, ((list u).card : ℝ) * q ≤ 1
  first : ∀ e ∈ edges, e.1 ∈ H
  multi : ∀ e ∈ edges, ∀ x, Multi (table e x)
  close : ∀ e ∈ edges, ∀ x, q ≤ biasF (T x - table e x)
  kill : ∀ e ∈ edges, probeAt (table e) e = 0
  mem : ∀ e ∈ edges, ∀ u, sliceAt (table e) u ∈ list u

def Public (p d : ℕ) [Fact p.Prime] : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∀ {n : ℕ} (H : Finset (Vec p n)) (T : Table p n (d+1)),
    (∀ x, Multi (T x)) → ∀ {t : ℝ}, 0 < t → t ≤ 1/2 → t ≤ quad H T →
    Nonempty (Family H T (t^k))

variable {H : Finset (Vec p n)} {T : Table p n (d+1)} {q : ℝ}

def Family.val (P : Family H T q) (e : Edge p n) := sliceAt (P.table e)

lemma one_miss (T : Table p n 1) (K : Finset (Vec p n)) :
    prob (fun e : Edge p n => e.1 ∈ K ∧ defect T e.1 e.2.1 e.2.2 = 0) ≤ mixed K T := by
  rw [prob,avg_prod]
  refine avg_le fun x => ?_
  rw [avg_prod]
  refine avg_le fun a => avg_le fun b => ?_
  by_cases h : x ∈ K ∧ defect T x a b = 0
  · simp [h.1,h.2,biasF]
  · rw [bit_false h]
    split
    · exact biasF_nn _
    · exact le_rfl

end BGFixed.Fit

end

/-! Per-probe choices of affine predictions. -/
noncomputable section
namespace BGFixed.Fit
open Finset Function Side
open scoped BigOperators Matrix Classical

variable {p n d : ℕ} [Fact p.Prime]
variable {H : Finset (Vec p n)} {T : Table p n (d+1)} {q c a s : ℝ}

abbrev Label (p n : ℕ) [Fact p.Prime] := Table p n 1 × Candidate p n 1

structure Menu (H : Finset (Vec p n)) (a c : ℝ) where
  pool : Table p n 1 → Finset (Candidate p n 1)
  choose : Table p n 1 → Vec p n → Candidate p n 1
  size : ∀ Y, ((pool Y).card : ℝ) * c ≤ 1
  fail : ∀ Y, (∀ x, Multi (Y x)) →
    mixed (H.filter fun x => ¬(choose Y x ∈ pool Y ∧ agrees H Y c (choose Y x) x)) Y ≤ a

lemma menus (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ∃ l : ℕ, 0 < l ∧ ∀ {n : ℕ} (H : Finset (Vec p n)) {a : ℝ},
      0 < a → a ≤ 1/2 → Nonempty (Menu H a (a^l)) := by
  obtain ⟨l,hl,h⟩ := candidate_list (by decide : 0 < 1) (fits_one p hp)
  refine ⟨l,hl,?_⟩
  intro n H a ha ha'
  have aux (Y : Table p n 1) :
      ∃ (S : Finset (Candidate p n 1)) (C : Vec p n → Candidate p n 1),
        S.card * a^l ≤ 1 ∧ ((∀ x, Multi (Y x)) →
          mixed (H.filter fun x => ¬(C x ∈ S ∧ agrees H Y (a^l) (C x) x)) Y ≤ a) := by
    by_cases hb : ∀ x, Multi (Y x)
    · obtain ⟨S,C,hS,hC⟩ := h H Y hb ha ha'
      exact ⟨S,C,hS,fun _ => hC⟩
    exact ⟨∅,fun _ => ⟨(0,0),Multi.zero,Multi.zero⟩,by simp,fun h' => (hb h').elim⟩
  choose S C hS hC using aux
  exact ⟨⟨S,C,hS,hC⟩⟩

variable (P : Family H T q) (M : Menu H a c)

def tag (e : Edge p n) (u : Grid p n d) : Label p n :=
  (P.val e u,M.choose (P.val e u) e.1)

def available (u : Grid p n d) : Finset (Label p n) :=
  (P.list u).biUnion fun Y => (M.pool Y).image fun i => (Y,i)

lemma size_available (hq : 0 < q) (hc : 0 < c) (u : Grid p n d) :
    ((available P M u).card : ℝ) * (q*c) ≤ 1 := by
  unfold available
  rw [mul_comm q c,← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hq.le) (P.small u)
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_biUnion_le) hc.le).trans ?_
  rw [Nat.cast_sum,sum_mul]
  calc
    _ ≤ ∑ _Y ∈ P.list u, (1:ℝ) := sum_le_sum fun Y _ =>
        le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_image_le) hc.le) (M.size Y)
    _ = _ := by simp

def success (e : Edge p n) (u : Grid p n d) :=
  (tag P M e u).2 ∈ M.pool (P.val e u) ∧
    agrees H (P.val e u) c (tag P M e u).2 e.1

lemma tag_mem {e : Edge p n} (he : e ∈ P.edges) {u : Grid p n d}
    (h : success P M e u) : tag P M e u ∈ available P M u :=
  mem_biUnion.mpr ⟨_,P.mem e he u,mem_image.mpr ⟨_,h.1,rfl⟩⟩

lemma loss_single (hq : 0 < q) (ha : 0 < a) (u : Grid p n d) :
    prob (fun e => e ∈ P.edges ∧ ¬success P M e u) ≤ a/q := by
  let K (Y : Table p n 1) := H.filter fun x =>
    ¬(M.choose Y x ∈ M.pool Y ∧ agrees H Y c (M.choose Y x) x)
  let R (Y : Table p n 1) (e : Edge p n) :=
    (∀ x, Multi (Y x)) ∧ e.1 ∈ K Y ∧ defect Y e.1 e.2.1 e.2.2 = 0
  have hh (Y : Table p n 1) : prob (R Y) ≤ a := by
    by_cases h : ∀ x, Multi (Y x)
    · exact (prob_mono (fun _ h' => h'.2)).trans ((one_miss Y (K Y)).trans (M.fail Y h))
    simpa only [R,h,false_and,prob,bit_false (not_false),Fintype.expect_const] using ha.le
  refine (prob_sum_bound (P.list u) R (fun e he => ?_)).trans ?_
  · exact ⟨_,P.mem e he.1 u,multi_ones (P.multi _ he.1) u,
      mem_filter.mpr ⟨P.first _ he.1,he.2⟩,exact_ones _ (P.kill _ he.1) u⟩
  · refine (sum_le_sum (fun Y _ => hh Y)).trans ?_
    rw [sum_const,nsmul_eq_mul,le_div_iff₀ hq,mul_right_comm]
    exact mul_le_of_le_one_left ha.le (P.small _)

end BGFixed.Fit

end

/-! Admitted labels at three prescribed probe positions. -/
noncomputable section
namespace BGFixed.Fit
open Finset Function Side
open scoped BigOperators Matrix Classical

variable {p n d : ℕ} [Fact p.Prime]
variable {H : Finset (Vec p n)} {T : Table p n (d+1)} {q c a s : ℝ}
variable (P : Family H T q) (M : Menu H a c)

def trio (u v w : Grid p n d) (e : Edge p n) :=
  (tag P M e u,tag P M e v,tag P M e w)

def ok (u v w : Grid p n d) (e : Edge p n) :=
  e ∈ P.edges ∧ success P M e u ∧ success P M e v ∧ success P M e w

def hit (e : Edge p n) (u : Grid p n d) (s : ℝ) :=
  agrees H (P.val e u) s (tag P M e u).2

def joint (u v w : Grid p n d) (s : ℝ) (e : Edge p n) :=
  s ≤ prob (fun x => hit P M e u s x ∧ hit P M e v s x ∧ hit P M e w s x)

lemma cluster (u v w : Grid p n d) (hsc : s ≤ c) (e : Edge p n)
    (hh : s ≤ prob (fun f => ok P M u v w f ∧ trio P M u v w f = trio P M u v w e)) :
    joint P M u v w s e := by
  unfold joint
  rw [← prob_fst]
  refine hh.trans (prob_mono fun f hf => ?_)
  have ht (z : Grid p n d) (h : success P M f z) (he : tag P M f z = tag P M e z) :
      hit P M e z s f.1 := by
    have hx : agrees H (tag P M f z).1 c (tag P M f z).2 f.1 := h.2
    rw [he] at hx
    exact ⟨hx.1,hsc.trans hx.2⟩
  obtain ⟨⟨_,hu,hv,hw⟩,he⟩ := hf
  simp only [trio,Prod.mk.injEq] at he
  exact ⟨ht u hu he.1,ht v hv he.2.1,ht w hw he.2.2⟩

lemma rare_trio (u v w : Grid p n d) (hq : 0 < q) (hc : 0 < c)
    (ha : 0 < a) (hsc : s ≤ c) (hs : s = (q*c)^3 * a) :
    prob (fun e => ok P M u v w e ∧ ¬joint P M u v w s e) ≤ a := by
  let S := available P M u ×ˢ available P M v ×ˢ available P M w
  have hm (e : Edge p n) (h : ok P M u v w e) : trio P M u v w e ∈ S :=
    mem_product.mpr ⟨tag_mem P M h.1 h.2.1,mem_product.mpr
      ⟨tag_mem P M h.1 h.2.2.1,tag_mem P M h.1 h.2.2.2⟩⟩
  have hs' : 0 ≤ s := by rw [hs]; positivity
  refine (prob_mono (fun e he => ⟨he.1,not_le.mp (fun h =>
    he.2 (cluster P M u v w hsc e h))⟩)).trans ((rare_cells S _ _ hm hs').trans ?_)
  have h1 := size_available P M hq hc u
  have h2 := size_available P M hq hc v
  have h3 := size_available P M hq hc w
  simp only [S,card_product,Nat.cast_mul,hs]
  rw [← mul_assoc]
  refine mul_le_of_le_one_left ha.le ?_
  have h4 := mul_le_of_le_one_left (by positivity :
    0 ≤ ((available P M w).card : ℝ) * (q*c)) h2
  refine le_trans (le_of_eq ?_) ((mul_le_of_le_one_left
    (mul_nonneg (by positivity) (by positivity) : 0 ≤
      (((available P M v).card : ℝ) * (q*c))*(((available P M w).card : ℝ) * (q*c))) h1).trans
        (h4.trans h3))
  ring

lemma loss_triple (u v w : Grid p n d) (hq : 0 < q) (hq' : q ≤ 1) (hc : 0 < c)
    (ha : 0 < a) (hsc : s ≤ c) (hs : s = (q*c)^3 * a) :
    prob (fun e => e ∈ P.edges ∧ ¬joint P M u v w s e) ≤ 4 * (a/q) := by
  let bad := fun u e => e ∈ P.edges ∧ ¬success P M e u
  let B := fun e => ok P M u v w e ∧ ¬joint P M u v w s e
  have h (e) (he : e ∈ P.edges ∧ ¬joint P M u v w s e) :
      (bad u e ∨ bad v e) ∨ (bad w e ∨ B e) := by
    by_cases hu : success P M e u
    · by_cases hv : success P M e v
      · by_cases hw : success P M e w
        · exact .inr (.inr ⟨⟨he.1,hu,hv,hw⟩,he.2⟩)
        exact .inr (.inl ⟨he.1,hw⟩)
      exact .inl (.inr ⟨he.1,hv⟩)
    exact .inl (.inl ⟨he.1,hu⟩)
  have hr := (rare_trio P M u v w hq hc ha hsc hs).trans (le_div_self ha.le hq hq')
  refine (prob_mono h).trans ((prob_or _ _).trans ?_)
  refine (add_le_add ((prob_or _ _).trans (add_le_add (loss_single P M hq ha u)
    (loss_single P M hq ha v))) ((prob_or _ _).trans (add_le_add
      (loss_single P M hq ha w) hr))).trans ?_
  exact le_of_eq (by ring)

end BGFixed.Fit

end

/-! The affine slope defects on successful tuples have small rank. -/
noncomputable section
namespace BGFixed.Fit
open Finset Function Side
open scoped BigOperators Matrix Classical

variable {p n d : ℕ} [Fact p.Prime]
variable {H : Finset (Vec p n)} {T : Table p n (d+1)} {q c a s : ℝ}
variable (P : Family H T q) (M : Menu H a c)

def slope (e : Edge p n) (u : Grid p n d) : Mat p n :=
  (mform_repr (tag P M e u).2.property.2).choose

lemma slope_eq (e : Edge p n) (u : Grid p n d) :
    (tag P M e u).2.val.2 = mform (slope P M e u) :=
  (mform_repr (tag P M e u).2.property.2).choose_spec

def cutRank (p : ℕ) (s : ℝ) := -Real.logb (p : ℝ) (s^4)

lemma joint_rank (hs : 0 < s) {e : Edge p n} (he : e ∈ P.edges)
    (g : Vec p n → Grid p n d)
    (hg : ∀ x y, P.val e (g (x+y)) = P.val e (g x) + P.val e (g y))
    (x y : Vec p n) (h : joint P M (g x) (g y) (g (x+y)) s e) :
    Rrank (slope P M e (g x) + slope P M e (g y) - slope P M e (g (x+y))) ≤ cutRank p s := by
  have h' := agreement_triangle (by decide : 0 < 1) H (fun z => P.val e (g z))
    (fun z => multi_ones (P.multi e he) (g z)) (fun u v w => congrFun (hg u v) w)
    (fun z => (tag P M e (g z)).2) x y hs h
  let A := slope P M e (g x) + slope P M e (g y) - slope P M e (g (x+y))
  change (A.rank : ℝ) ≤ -Real.logb (p:ℝ) (s^4)
  rw [← ar_mform A, ar_le_iff (by decide : 2 ≤ 2) (mform_multi A) (pow_pos hs 4)]
  unfold A
  rw [mform_sub,mform_add]
  simp only [triangle,slope_eq] at h'
  exact h'

lemma joint_score (hs : 0 < s) (e : Edge p n) (u : Grid p n d)
    (h : joint P M u u u s e) :
    s^2 ≤ score H (P.val e u) (tag P M e u).2.val.1 (tag P M e u).2.val.2 :=
  agreement_score _ _ _ hs (le_trans h (prob_mono fun _ hy => hy.1))

lemma failTests {η : ℝ} (hs : 0 < s) (hh : ∀ u v w,
    prob (fun e => e ∈ P.edges ∧ ¬joint P M u v w s e) ≤ η)
    {k : ℕ} (g : Grid p n k → Grid p n d)
    (hg : ∀ e ∈ P.edges, Multi (P.val e ∘ g)) :
    (𝔼 e, bit (e ∈ P.edges) * tests (slope P M e ∘ g) (cutRank p s)) ≤ k * η := by
  induction k with
  | zero => simp [tests]
  | succ k ih =>
    let h := fun (x : Vec p n) (z : Grid p n k) => g (Fin.cons x z)
    let F := fun e => face (slope P M e ∘ g)
    have h1 : (𝔼 e, bit (e ∈ P.edges) * failHead (F e) (cutRank p s)) ≤ η := by
      simp only [failHead,miss,prob,mul_expect]
      rw [expect_comm]
      refine expect_le univ_nonempty fun x _ => ?_
      rw [expect_comm]
      refine expect_le univ_nonempty fun y _ => ?_
      rw [expect_comm]
      refine expect_le univ_nonempty fun z _ => ?_
      refine le_trans ?_ (hh (h x z) (h y z) (h (x+y) z))
      refine avg_le fun e => ?_
      rw [← bit_and]
      exact bit_mono fun he => ⟨he.1,fun ha => not_le.mpr he.2
        (joint_rank P M hs he.1 (fun u => h u z) ((hg e he.1).head z) x y ha)⟩
    have h2 : (𝔼 e, bit (e ∈ P.edges) * 𝔼 x, tests (F e x) (cutRank p s)) ≤ k * η := by
      simp only [mul_expect]
      rw [expect_comm]
      refine expect_le univ_nonempty fun x _ => ih (h x) (fun e he => (hg e he).slice x)
    simp only [tests,mul_add,expect_add_distrib,Nat.cast_succ]
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    ring

end BGFixed.Fit

end

noncomputable section
namespace BGFixed.Fit
open Finset Function Side
open scoped BigOperators Matrix Classical

variable {p n d : ℕ} [Fact p.Prime]
variable {H : Finset (Vec p n)} {T : Table p n (d+1)} {q c a s : ℝ}
variable (P : Family H T q) (M : Menu H a c)

def goodSlope (s K : ℝ) (e : Edge p n) (L : FieldMat p n d) (u : Grid p n d) :=
  joint P M u u u s e ∧ Rrank (slope P M e u - L u) ≤ K * cutRank p s

lemma pick_field {η K B : ℝ} (hq : 0 < q) (hs : 0 < s) (hs1 : s ≤ 1)
    (hb : 0 < B) (hr : Robust p d K B) (heta : (1+B*d)*η ≤ q/4)
    (hh : ∀ u v w, prob (fun e => e ∈ P.edges ∧ ¬joint P M u v w s e) ≤ η) :
    ∃ e ∈ P.edges, ∃ L : FieldMat p n d, Multi L ∧ 1/2 ≤ prob (goodSlope P M s K e L) := by
  have h0 : 0 ≤ cutRank p s := neg_nonneg.mpr
    (Real.logb_nonpos (p_gt_one p) (pow_nonneg hs.le _) (pow_le_one₀ hs.le hs1))
  choose L hL hl using fun e => hr (slope P M e) (cutRank p s) h0
  have h1 : (𝔼 e, bit (e ∈ P.edges) * prob (fun u => ¬joint P M u u u s e)) ≤ η := by
    simp only [prob,mul_expect,← bit_and]
    rw [expect_comm]
    exact expect_le univ_nonempty fun u _ => hh u u u
  have h2 : (𝔼 e, bit (e ∈ P.edges) * miss (slope P M e - L e) (K*cutRank p s)) ≤ B*(d*η) := by
    have h := failTests P M hs hh id (fun e he => multi_raw (P.multi e he))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h hb.le)
    rw [mul_expect]
    refine avg_le fun e => ?_
    rw [mul_left_comm B]
    exact mul_le_mul_of_nonneg_left (hl _) (bit_nn _)
  have h3 : (𝔼 e, bit (e ∈ P.edges) * prob (fun u => ¬goodSlope P M s K e (L e) u)) ≤ q/4 := by
    refine le_trans ?_ ((add_le_add h1 h2).trans (le_trans (le_of_eq (by ring)) heta))
    rw [← expect_add_distrib]
    refine avg_le fun e => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left (le_trans (prob_mono ?_) (prob_or _ _)) (bit_nn _)
    intro u hu
    by_cases hv : joint P M u u u s e
    · exact Or.inr (lt_of_not_ge fun h => hu ⟨hv,h⟩)
    exact Or.inl hv
  by_contra! hf
  have h4 : prob (fun e => e ∈ P.edges) * (1/2) ≤ q/4 := by
    refine le_trans ?_ h3
    rw [prob,expect_mul]
    refine avg_le fun e => ?_
    by_cases he : e ∈ P.edges
    · rw [bit_true he,one_mul,one_mul,prob_not]
      linarith only [hf e he (L e) (hL e)]
    · rw [bit_false he,zero_mul,zero_mul]
  rw [prob_density] at h4
  linarith only [P.dense,h4,hq]

lemma many_compatible {K : ℝ} (hs : 0 < s) (hs' : s ≤ 1) {k : ℕ} (hk : 4*K ≤ k)
    (hk' : 2 ≤ k) (e : Edge p n) (L : FieldMat p n d)
    (h : 1/2 ≤ prob (goodSlope P M s K e L)) :
    1/2 ≤ prob (fun u => compatible H (P.val e u) (mform (L u)) (s^k)) := by
  refine h.trans (prob_mono fun u hu => ⟨(tag P M e u).2,?_,?_⟩)
  · exact (pow_le_pow_of_le_one hs.le hs' hk').trans (joint_score P M hs _ _ hu.1)
  · rw [slope_eq,← mform_sub,
      ← ar_le_iff (by decide : 2 ≤ 2) (mform_multi _) (pow_pos hs _), ar_mform]
    refine hu.2.trans ?_
    rw [cutRank,← Real.rpow_natCast,Real.logb_rpow_eq_mul_logb_of_pos hs,
      ← Real.rpow_natCast,Real.logb_rpow_eq_mul_logb_of_pos hs]
    push_cast
    have h1 := Real.logb_nonpos (p_gt_one p) hs.le hs'
    linarith only [mul_le_mul_of_nonpos_right hk h1]

end BGFixed.Fit

end

/-! Assembling a multilinear table from the affine slopes. -/
noncomputable section
namespace BGFixed.Fit
open Finset Function Side
open scoped BigOperators Matrix Classical

variable {p n d : ℕ} [Fact p.Prime]
variable {H : Finset (Vec p n)} {T : Table p n (d+1)} {q c a s : ℝ}

def form (L : FieldMat p n d) : Form p n (d+2) :=
  uncut fun x => uncut fun w u => mform (L u) (Fin.cons x (Fin.cons w 0))

lemma form_multi {L : FieldMat p n d} (hL : Multi L) : Multi (form L) := by
  refine multi_uncut (fun x => multi_uncut (fun w => ?_) ?_) ?_
  · intro u i a b
    simp only [hL u i a b,mform_add,Pi.add_apply]
  · intro a b
    funext u
    exact ((mform_multi (L u)).slice x).head _ a b
  · intro x y
    funext v
    exact (mform_multi (L (Fin.tail v))).head _ x y

lemma pair_bias (hT : ∀ x, Multi (T x)) {L : FieldMat p n d} (hL : Multi L)
    (x y : Vec p n) :
    biasF (residual T (form L) x y) =
      𝔼 u, biasF (residual (sliceAt T u) (mform (L u)) x y) := by
  rw [biasF_count (residual_multi hT (form_multi hL) x y)]
  refine avg_ext fun u => ?_
  rw [biasF_count (residual_multi (multi_ones hT u) (mform_multi _) x y),
    Fintype.expect_eq_sum_div_card,Fintype.sum_unique,Fintype.card_unique,Nat.cast_one,div_one]
  have he (w : Vec p n) : residual T (form L) x y (Fin.cons w u) =
      residual (sliceAt T u) (mform (L u)) x y (Fin.cons w default) := by
    simp only [residual,sl,form,uncut_cons,sliceAt,Fin.cons_zero,Pi.sub_apply]
    rw [Subsingleton.elim (default : Tup 0 (Vec p n)) 0]
  simp only [he]
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

lemma pair_assemble (H : Finset (Vec p n)) (hT : ∀ x, Multi (T x))
    {L : FieldMat p n d} (hL : Multi L) :
    paired H T (form L) = 𝔼 u, paired H (sliceAt T u) (mform (L u)) := by
  unfold paired
  simp only [pair_bias hT hL,mul_expect]
  conv_rhs => rw [expect_comm]
  refine avg_ext fun _ => ?_
  rw [expect_comm]

lemma pair_after (P : Family H T q) (hq : 0 < q) (hT : ∀ x, Multi (T x))
    {e : Edge p n} (he : e ∈ P.edges) {B : Form p n (d+2)} (hb : Multi B) :
    q^2 * paired H (P.table e) B ≤ paired H T B := by
  unfold paired
  rw [mul_expect]
  refine avg_le fun x => ?_
  rw [mul_expect]
  refine avg_le fun y => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (bit_nn _) (bit_nn _))
  have hm : ∀ x, Multi (T x - P.table e x) := fun x => (hT x).sub (P.multi e he x)
  have hh := bias_diff_le (hm x) (hm y) hq.le (P.close e he x) (P.close e he y)
  have hr := bias_sum_le (show Multi (T x - P.table e x - (T y - P.table e y))
      from (hm x).sub (hm y)) (residual_multi (P.multi e he) hb x y)
      (mul_nonneg hq.le hq.le) hh (le_refl _)
  rw [show T x - P.table e x - (T y - P.table e y) + residual (P.table e) B x y =
    residual T B x y by unfold residual; abel] at hr
  rw [sq]
  exact hr

lemma recover (P : Family H T q) (hq : 0 < q) (hT : ∀ x, Multi (T x))
    {e : Edge p n} (he : e ∈ P.edges) {L : FieldMat p n d} (hL : Multi L)
    (hs : 0 < s) (hh : 1/2 ≤ prob (fun u => compatible H (P.val e u) (mform (L u)) s)) :
    ∃ A : Form p n (d+1), Multi A ∧ q^2 * (1/2 * s^3) ≤ score H T A (form L) := by
  obtain ⟨A,ha,hb⟩ := score_of_paired H hT (form_multi hL)
  refine ⟨A,ha,le_trans ?_ ((pair_after P hq hT he (form_multi hL)).trans hb)⟩
  rw [pair_assemble _ (P.multi e he) hL]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_right hh (pow_nonneg hs.le _)).trans ?_
  rw [prob,expect_mul]
  refine avg_le fun u => ?_
  by_cases h : compatible H (P.val e u) (mform (L u)) s
  · rw [bit_true h,one_mul]
    exact paired_lb (by decide : 0 < 1) (multi_ones (P.multi e he) u) (mform_multi _) hs h
  · rw [bit_false h,zero_mul]
    exact paired_nn _ _ _

end BGFixed.Fit

end

/-! Affine fitting via simultaneous probes and robust matrix testing. -/
noncomputable section
namespace BGFixed.Fit
open Finset Function Side
open scoped BigOperators Matrix Classical

variable {p n d : ℕ} [Fact p.Prime]
variable {H : Finset (Vec p n)} {T : Table p n (d+1)} {q c a s : ℝ}

lemma choose_cutoff (B : ℝ) (hb : 0 < B) (d : ℕ) :
    ∃ b : ℕ, 0 < b ∧ ∀ {q : ℝ}, 0 < q → q ≤ 1/2 →
      (1+B*d) * (4 * (q^b/q)) ≤ q/4 := by
  obtain ⟨u,hu⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < 1 / (16 * (1+B*d)))
    (by norm_num : (1:ℝ)/2 < 1)
  refine ⟨u+2,by omega,?_⟩
  intro q hq hq'
  have hw := (pow_le_pow_left₀ hq.le hq' u).trans hu.le
  rw [le_div_iff₀ (by positivity)] at hw
  rw [pow_add,show q^u * q^2 / q = q^u*q by field_simp]
  linarith only [mul_le_mul_of_nonneg_right hw hq.le]

theorem fit_public (hp : 5 ≤ p) (h : Public p d) : Fits (d+1) p := by
  obtain ⟨j,hj,hfamily⟩ := h
  obtain ⟨l,hl,hmenu⟩ := menus p hp
  obtain ⟨K,B,hk,hb,hr⟩ := robust p d hp
  obtain ⟨b,hbp,hcut⟩ := choose_cutoff B hb d
  obtain ⟨k,hk'⟩ := exists_nat_gt (4*K+2)
  have hk1 : 4*K ≤ k := by linarith only [hk']
  have hk2 : 2 ≤ k := by exact_mod_cast (show (2:ℝ) ≤ k by linarith)
  let U := (1+b*l)*3+b
  refine ⟨j*(2+(1+U*k*3)),by positivity,?_⟩
  intro n H T hT t ht ht' he
  obtain ⟨P⟩ := hfamily H T hT ht ht' he
  let q := t^j
  have hq : 0 < q := pow_pos ht j
  have hq' : q ≤ 1/2 := half_power ht ht' hj
  have hq1 : q ≤ 1 := by linarith
  let a := q^b
  have ha : 0 < a := pow_pos hq _
  have ha' : a ≤ 1/2 := half_power hq hq' hbp
  let c := a^l
  have hc : 0 < c := pow_pos ha _
  have hc' : c ≤ 1 := pow_le_one₀ ha.le (by linarith)
  obtain ⟨M⟩ := hmenu H ha ha'
  let s := q^U
  have hs : 0 < s := pow_pos hq _
  have hs1 : s ≤ 1 := pow_le_one₀ hq.le hq1
  have heq : s = (q*c)^3 * a := by
    unfold s c a U
    rw [pow_add,pow_mul,pow_add,pow_one,pow_mul]
  have hs' : s ≤ c := by
    have h1 : q*c ≤ c := mul_le_of_le_one_left hc.le hq1
    rw [heq]
    exact (mul_le_of_le_one_right (by positivity) (show a ≤ 1 by linarith)).trans
      ((pow_le_of_le_one (by positivity) (h1.trans hc') (by decide : 3 ≠ 0)).trans h1)
  obtain ⟨e,he',L,hL,hh⟩ := pick_field P M hq hs hs1 hb hr (hcut hq hq')
    (fun u v w => loss_triple P M u v w hq hq1 hc ha hs' heq)
  obtain ⟨A,hA,hsc⟩ := recover P hq hT he' hL (pow_pos hs k)
    (many_compatible P M hs hs1 hk1 hk2 e L hh)
  refine ⟨A,form L,hA,form_multi hL,le_trans ?_ hsc⟩
  rw [pow_mul,pow_add,pow_add,pow_one,pow_mul,pow_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq' (by positivity)) (by positivity)

def AllProbes : Prop :=
  ∀ p : ℕ, ∀ [Fact p.Prime], 5 ≤ p → ∀ d : ℕ, 1 ≤ d → d+2 < p → Public p d

theorem of_probes (h : AllProbes) :
    ∀ p : ℕ, ∀ [Fact p.Prime], 5 ≤ p → ∀ d : ℕ, 2 ≤ d → d+1 < p → Fits d p := by
  intro p _ hp d hd hd'
  cases d with
  | zero => omega
  | succ d => exact fit_public hp (h p hp d (by omega) hd')

end BGFixed.Fit

end
