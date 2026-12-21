import Mathlib

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
open scoped Classical
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ]
def grp (p : ι → Prop) : Finset ι := univ.filter p
@[simp] lemma mem_grp {p : ι → Prop} {i : ι} : i ∈ grp p ↔ p i := by simp [grp]
lemma grp_ext {p q : ι → Prop} (e : ∀ i, p i ↔ q i) : grp p = grp q :=
  by ext x; exact mem_grp.trans ((e x).trans mem_grp.symm)

structure Law (ι : Type) where
  w : ι → ℝ
  nn : ∀ i, 0 ≤ w i

namespace Law
variable (u : Law ι)
def mass (P : ι → Prop) : ℝ := ∑ i ∈ grp P, u.w i
def avg (f : ι → ℝ) : ℝ := ∑ i, u.w i * f i
def prob := ∑ i, u.w i
def trim (P : ι → Prop) : Law ι :=
  ⟨fun i => if P i then u.w i else 0,fun i => by split <;> simp [u.nn]⟩
lemma mass_trim (P Q : ι → Prop) :
    (u.trim P).mass Q = u.mass (fun i => Q i ∧ P i) := by
  unfold mass trim
  simp only
  rw [← sum_filter]
  exact sum_congr (by ext; simp) fun _ _ => rfl
lemma prob_trim (P : ι → Prop) : (u.trim P).prob = u.mass P := by
  simp [prob,trim,mass,grp,sum_filter]
lemma mass_ite (P : ι → Prop) [DecidablePred P] :
    u.mass P = ∑ x, if P x then u.w x else 0 := by
  unfold mass grp
  rw [sum_filter]
  congr 1
  ext x
  split <;> simp_all
lemma pos (P : ι → Prop) : 0 ≤ u.mass P := sum_nonneg fun x _ => u.nn x
lemma avg_nn {f : ι → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ u.avg f :=
  sum_nonneg fun x _ => mul_nonneg (u.nn _) (h _)
lemma mass_congr {P Q : ι → Prop} (e : ∀ i, P i ↔ Q i) : u.mass P = u.mass Q :=
  congrArg u.mass (funext fun i => propext (e i))
lemma mono {P Q : ι → Prop} (e : ∀ i, P i → Q i) : u.mass P ≤ u.mass Q :=
  sum_le_sum_of_subset_of_nonneg (fun i hi => mem_grp.mpr (e i (mem_grp.mp hi)))
    (fun i _ _ => u.nn i)
lemma mass_le (P : ι → Prop) : u.mass P ≤ u.prob :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => u.nn i)
lemma union {P Q R : ι → Prop} (h : ∀ i, P i → Q i ∨ R i) :
    u.mass P ≤ u.mass Q + u.mass R := by
  rw [mass_ite,mass_ite,mass_ite,← sum_add_distrib]
  refine sum_le_sum ?_
  intro i _
  have := u.nn i
  have hi := h i
  split_ifs <;> grind
lemma split_event (P Q : ι → Prop) : u.mass P =
    u.mass (fun i => P i ∧ Q i) + u.mass (fun i => P i ∧ ¬Q i) := by
  rw [mass_ite,mass_ite,mass_ite,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split_ifs <;> grind
lemma compl (P : ι → Prop) : u.mass (fun i => ¬ P i) = u.prob - u.mass P := by
  rw [eq_sub_iff_add_eq,mass_ite,mass_ite,prob,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by by_cases h : P i <;> simp [h]
lemma unions {δ : Type} {P : ι → Prop} (s : Finset δ) (Q : δ → ι → Prop)
    (h : ∀ i, P i → ∃ j ∈ s, Q j i) : u.mass P ≤ ∑ j ∈ s, u.mass (Q j) := by
  simp_rw [mass_ite]
  rw [sum_comm (s := s)]
  apply sum_le_sum
  intro i _
  have hx (j) (_ : j ∈ s) : 0 ≤ if Q j i then u.w i else 0 :=
    ite_nonneg (u.nn i) le_rfl
  split
  · next hp =>
      obtain ⟨j,hj,hq⟩ := h i hp
      simpa [hq] using (single_le_sum hx hj)
  · exact sum_nonneg hx
lemma avg_mono {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) : u.avg f ≤ u.avg g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (u.nn i)
lemma avg_le {f : ι → ℝ} {c : ℝ} (h : ∀ i, f i ≤ c) : u.avg f ≤ u.prob * c := by
  rw [prob,sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (u.nn i)
lemma avg_mass (v : Law κ) (P : ι → κ → Prop) :
    u.avg (fun i => v.mass (P i)) = v.avg (fun j => u.mass (fun i => P i j)) := by
  simp only [avg, mass_ite, mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [mul_comm]
lemma charge {P : ι → Prop} {Q : κ → Prop} (v : Law κ)
    (a : ι → κ → ℝ) (b c : ℝ)
    (ha : ∀ i ∈ grp P, b * u.w i ≤ ∑ j ∈ grp Q, a i j)
    (hb : ∀ j ∈ grp Q, (∑ i ∈ grp P, a i j) ≤ c * v.w j) :
    b * u.mass P ≤ c * v.mass Q := by
  rw [mass,mass,mul_sum,mul_sum]
  apply (sum_le_sum ha).trans
  rw [sum_comm]
  exact sum_le_sum hb
end Law

def Down (P : Finset α → Prop) := ∀ ⦃X Y⦄, X ⊆ Y → P Y → P X
lemma Down.and {P Q : Finset α → Prop} (h : Down P) (hq : Down Q) :
    Down (fun X => P X ∧ Q X) := fun _ _ hs ha => ⟨h hs ha.1,hq hs ha.2⟩
lemma Down.add {P : Finset α → Prop} (h : Down P) (T : Finset α) :
    Down (fun X => P (X ∪ T)) := fun _ _ hs => h (union_subset_union hs Subset.rfl)

end
end LegalLinks

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
open scoped Classical
noncomputable section

def odds (z : ℝ) := max 0 (Real.exp z - 1)
def pick (z : ℝ) := odds z / (1 + odds z)
variable {z a b : ℝ}
lemma odds_nn (z : ℝ) : 0 ≤ odds z := le_max_left .. 
lemma odds_eq (hz : 0 ≤ z) : odds z = Real.exp z - 1 :=
  max_eq_right (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hz))
lemma one_odds (hz : 0 ≤ z) : 1 + odds z = Real.exp z := by rw [odds_eq hz]; ring
lemma pick_nn (z : ℝ) : 0 ≤ pick z :=
  div_nonneg (odds_nn _) (by linarith [odds_nn z])
lemma pick_lt (z : ℝ) : pick z < 1 :=
  (div_lt_one (by linarith [odds_nn z] : 0 < 1 + odds z)).mpr (by linarith)
lemma pick_miss (z : ℝ) : 1 - pick z = 1 / (1 + odds z) := by
  unfold pick
  have hh : 0 < 1 + odds z := by linarith [odds_nn z]
  field_simp
  <;> ring
lemma pick_odds (z : ℝ) : (1 - pick z) * odds z = pick z := by
  rw [pick_miss,one_div,inv_mul_eq_div,pick]
lemma pick_eq (hz : 0 ≤ z) : pick z = 1 - Real.exp (-z) := by
  have h := pick_miss z
  rw [one_odds hz,one_div] at h
  rw [Real.exp_neg]
  linarith
lemma pick_top (hz : 0 ≤ z) : pick z ≤ z := by
  rw [pick_eq hz]
  linarith [Real.add_one_le_exp (-z)]
lemma odds_lo (hz : 0 ≤ z) : z ≤ odds z := by
  rw [odds_eq hz]
  linarith [Real.add_one_le_exp z]
lemma pick_bottom (hz : 0 ≤ z) (hl : z ≤ 1) : z / 2 ≤ pick z := by
  unfold pick
  apply (le_div_iff₀ (show 0 < 1 + odds z by linarith [odds_nn z])).mpr
  nlinarith [odds_lo hz,odds_nn z]
lemma odds_hi (hz : 0 ≤ z) (hl : z ≤ 1) : odds z ≤ 2*z := by
  have h := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (1:ℝ))
    (sub_nonneg.mpr hl) hz (sub_add_cancel 1 z)
  simp only [smul_eq_mul,mul_zero,zero_add,mul_one,Real.exp_zero] at h
  rw [odds_eq hz]
  nlinarith [Real.exp_one_lt_d9]
lemma miss_add (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 - pick (a+b) = (1-pick a)*(1-pick b) := by
  rw [pick_eq ha,pick_eq hb,pick_eq (add_nonneg ha hb),neg_add,Real.exp_add]
  ring

def draw (z : ℝ) (S : Finset α) : Law (Finset α) where
  w X := if X ⊆ S then odds z ^ X.card / (1 + odds z)^S.card else 0
  nn X := by have := odds_nn z; split <;> positivity
def Law.Balanced (u : Law (Finset α)) (z : ℝ) :=
  ∀ X T, Disjoint X T → u.w (X ∪ T) = u.w X * odds z ^ T.card
lemma draw_avg (z : ℝ) (S : Finset α) (f : Finset α → ℝ) :
    (draw z S).avg f =
      (∑ X ∈ S.powerset, odds z^X.card * f X) / (1+odds z)^S.card := by
  rw [Law.avg,Finset.sum_div]
  have he : S.powerset = univ.filter (fun X => X ⊆ S) := by ext; simp
  rw [he, sum_filter]
  apply sum_congr rfl
  intro X _
  simp [draw,ite_mul,div_mul_eq_mul_div]
lemma draw_insert {S : Finset α} {x : α} (hx : x ∉ S) (z : ℝ) (f : Finset α → ℝ) :
    (draw z (insert x S)).avg f = (1-pick z) * (draw z S).avg f +
      pick z * (draw z S).avg (fun X => f (insert x X)) := by
  rw [draw_avg,sum_powerset_insert hx,card_insert_of_notMem hx,pow_succ,
    draw_avg,draw_avg,pick_miss,pick]
  have hs : (∑ T ∈ S.powerset, odds z ^ (insert x T).card * f (insert x T)) =
      odds z * ∑ T ∈ S.powerset, odds z ^ T.card * f (insert x T) := by
    rw [mul_sum]
    refine sum_congr rfl fun T ht => ?_
    rw [card_insert_of_notMem (fun h => hx (mem_powerset.mp ht h)),pow_succ]
    ring
  rw [hs]
  have h : 0 < 1 + odds z := by linarith [odds_nn z]
  field_simp
  <;> ring
@[simp] lemma draw_empty (z : ℝ) (f : Finset α → ℝ) :
    (draw z ∅).avg f = f ∅ := by simp [draw_avg]
@[simp] lemma draw_const (z : ℝ) (S : Finset α) (c : ℝ) :
    (draw z S).avg (fun _ => c) = c := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => rw [draw_insert hx,ih]; ring
@[simp] lemma draw_prob (z : ℝ) (S : Finset α) : (draw z S).prob = 1 := by
  simpa [Law.avg,Law.prob] using draw_const z S 1
lemma draw_bal (z : ℝ) : (draw z (univ : Finset α)).Balanced z := by
  intro X T hd
  simp [draw,card_union_of_disjoint hd,pow_add]
  ring

end
end LegalLinks

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι]
def flag (P : ι → Prop) (i : ι) : ℝ := if P i then 1 else 0
@[simp] lemma flag_yes {P : ι → Prop} {i : ι} (h : P i) : flag P i = 1 :=
  if_pos h
@[simp] lemma flag_no {P : ι → Prop} {i : ι} (h : ¬P i) : flag P i = 0 :=
  if_neg h
lemma Law.avg_flag (u : Law ι) (P : ι → Prop) : u.avg (flag P) = u.mass P := by
  simp only [Law.avg,Law.mass_ite,flag,mul_ite,mul_zero,mul_one]
lemma Law.avg_lin (u : Law ι) (a b : ℝ) (f g : ι → ℝ) :
    u.avg (fun i => a * f i + b * g i) = a * u.avg f + b * u.avg g := by
  simp only [Law.avg,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring
lemma Law.avg_scale (u : Law ι) (a : ℝ) (f : ι → ℝ) :
    u.avg (fun i => a * f i) = a * u.avg f := by
  simp only [Law.avg,mul_sum]
  exact sum_congr rfl fun _ _ => by ring
lemma draw_mass_ins {S : Finset α} {x : α} (hx : x ∉ S) (z : ℝ) (P : Finset α → Prop) :
    (draw z (insert x S)).mass P = (1-pick z) * (draw z S).mass P +
      pick z * (draw z S).mass (fun X => P (insert x X)) := by
  rw [← Law.avg_flag,draw_insert hx,Law.avg_flag]
  rw [← Law.avg_flag (draw z S) (fun X => P (insert x X))]
  rfl
@[simp] lemma draw_mass_empty (z : ℝ) (P : Finset α → Prop) :
    (draw z ∅).mass P = flag P ∅ := by rw [← Law.avg_flag,draw_empty]
lemma harris (z : ℝ) (S : Finset α) (P Q : Finset α → Prop) (hp : Down P) (hq : Down Q) :
    (draw z S).mass P * (draw z S).mass Q ≤ (draw z S).mass (fun X => P X ∧ Q X) := by
  induction S using Finset.induction_on generalizing P Q with
  | empty =>
    simp only [draw_mass_empty,flag]
    split_ifs <;> norm_num <;> tauto
  | @insert x S hx ih =>
    have h0 := ih P Q hp hq
    have h1 := ih (fun X => P (insert x X)) (fun X => Q (insert x X))
      (fun _ _ h => hp (insert_subset_insert x h))
      (fun _ _ h => hq (insert_subset_insert x h))
    have a := (draw z S).mono (Q := P) (P := fun X => P (insert x X))
      (fun X => hp (subset_insert ..))
    have b := (draw z S).mono (Q := Q) (P := fun X => Q (insert x X))
      (fun X => hq (subset_insert ..))
    have c := pick_nn z
    have d := sub_nonneg.mpr (pick_lt z).le
    rw [draw_mass_ins hx,draw_mass_ins hx z Q,draw_mass_ins hx z (fun X => P X ∧ Q X)]
    apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left h0 d)
      (mul_le_mul_of_nonneg_left h1 c))
    linarith only [mul_nonneg (mul_nonneg c d)
      (mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b))]
lemma draw_union {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (S : Finset α)
    (f : Finset α → ℝ) :
    (draw a S).avg (fun X => (draw b S).avg (fun Y => f (X ∪ Y))) = (draw (a+b) S).avg f := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp
  | @insert x S hx ih =>
    rw [draw_insert hx]
    simp_rw [draw_insert hx b,insert_union,union_insert,insert_idem]
    rw [Law.avg_lin,Law.avg_lin,ih f,ih (fun X => f (insert x X)),draw_insert hx]
    have h := miss_add ha hb
    have he : pick (a+b) = 1-(1-pick a)*(1-pick b) := by linarith
    rw [he]
    ring
lemma draw_union_mass {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (S : Finset α)
    (P : Finset α → Prop) :
    (draw a S).avg (fun X => (draw b S).mass (fun Y => P (X ∪ Y))) =
      (draw (a+b) S).mass P := by
  simp_rw [← Law.avg_flag]
  exact draw_union ha hb S (flag P)

end
end LegalLinks

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
open scoped Classical
noncomputable section

variable {u : Law (Finset α)} {z : ℝ}
lemma Law.Balanced.singleton (b : u.Balanced z) (x : α) (P : Finset α → Prop) :
    u.mass (fun X => x ∈ X ∧ P X) = pick z * u.mass (fun X => P (insert x X)) := by
  let f := fun X : Finset α => P (insert x X)
  let a := u.mass (fun X => x ∈ X ∧ P X)
  let c := u.mass (fun X => f X ∧ x ∉ X)
  have h : a = c * odds z := by
    unfold a c Law.mass
    rw [sum_mul]
    symm
    refine sum_bij' (fun X _ => insert x X) (fun Y _ => Y.erase x) ?_ ?_ ?_ ?_ ?_
    · intro X hX
      exact mem_grp.mpr ⟨mem_insert_self ..,(mem_grp.mp hX).1⟩
    · intro Y hY
      obtain ⟨h1,h2⟩ := mem_grp.mp hY
      exact mem_grp.mpr ⟨by simpa [f, insert_erase h1] using h2, by simp⟩
    · intro X hX
      exact erase_insert (mem_grp.mp hX).2
    · intro Y hY
      exact insert_erase (mem_grp.mp hY).1
    · intro X hX
      have he := b X {x} (disjoint_singleton_right.mpr (mem_grp.mp hX).2)
      simpa using he.symm
  have e : u.mass f = a + c := by
    rw [u.split_event f (fun X => x ∈ X)]
    congr 1
    apply u.mass_congr
    intro X
    by_cases hx : x ∈ X <;> simp [hx,f]
  change a = pick z * u.mass f
  rw [e,h]
  linear_combination (c * (pick_odds z))
lemma Law.Balanced.force (b : u.Balanced z) (T : Finset α) (P : Finset α → Prop) :
    u.mass (fun X => T ⊆ X ∧ P X) =
      pick z ^ T.card * u.mass (fun X => P (X ∪ T)) := by
  induction T using Finset.induction_on generalizing P with
  | empty => simp
  | @insert x s hx ih =>
    rw [card_insert_of_notMem hx,pow_succ,
      u.mass_congr (Q := fun X => x ∈ X ∧ (s ⊆ X ∧ P X))
        (fun X => by simp [insert_subset_iff,and_assoc]),b.singleton]
    have eq : ∀ X : Finset α, s ⊆ insert x X ↔ s ⊆ X := fun X => by grind
    simp_rw [eq]
    rw [ih (fun X => P (insert x X))]
    simp_rw [union_insert]
    ring
lemma Law.Balanced.drop (b : u.Balanced z) (T : Finset α) {P : Finset α → Prop} (hp : Down P) :
    u.mass (fun X => T ⊆ X ∧ P X) ≤ pick z ^ T.card * u.mass P := by
  rw [b.force]
  exact mul_le_mul_of_nonneg_left (u.mono fun X => hp subset_union_left)
    (pow_nonneg (pick_nn _) _)
lemma Law.Balanced.scaled (b : u.Balanced z) (P : Finset α → Prop) :
    u.mass P = u.prob * (draw z univ).mass P := by
  let c := u.w ∅ * (1+odds z)^(Fintype.card α)
  have he (X : Finset α) : u.w X = c * (draw z univ).w X := by
    have hx := b ∅ X (by simp)
    rw [empty_union] at hx
    rw [hx]
    simp only [draw,c,subset_univ,ite_true,card_univ]
    have hh : 0 < 1 + odds z := by linarith [odds_nn z]
    field_simp
  have hc : u.prob = c := by
    rw [Law.prob]
    simp_rw [he,← mul_sum]
    change c * (draw z (univ : Finset α)).prob = c
    simp
  rw [hc,Law.mass,Law.mass,mul_sum]
  exact sum_congr rfl fun X _ => he X
lemma Law.Balanced.harris (b : u.Balanced z) {P Q : Finset α → Prop}
    (hp : Down P) (hq : Down Q) :
    u.mass P * (draw z univ).mass Q ≤ u.mass (fun X => P X ∧ Q X) := by
  rw [b.scaled P,b.scaled (fun X => P X ∧ Q X),mul_assoc]
  exact mul_le_mul_of_nonneg_left (LegalLinks.harris z _ P Q hp hq)
    (sum_nonneg fun i _ => u.nn i)

end
end LegalLinks

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
open scoped Classical
noncomputable section

variable {z : ℝ}
lemma draw_project (z : ℝ) (S T : Finset α) (f : Finset α → ℝ) :
    (draw z S).avg (fun X => f (X ∩ T)) = (draw z (S ∩ T)).avg f := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp
  | @insert x S hx ih =>
    rw [draw_insert hx]
    by_cases ht : x ∈ T
    · simp_rw [insert_inter_of_mem ht]
      rw [ih f,ih (fun X => f (insert x X)),draw_insert (fun h => hx (mem_inter.mp h).1)]
    · simp_rw [insert_inter_of_notMem ht,ih f]
      ring
lemma draw_marginal (z : ℝ) (T : Finset α) (P : Finset α → Prop) :
    (draw z univ).mass (fun X => P (X ∩ T)) = (draw z T).mass P := by
  rw [← Law.avg_flag,← Law.avg_flag]
  have e := draw_project z univ T (flag P)
  rw [univ_inter] at e
  exact e
lemma draw_contain (z : ℝ) (S T : Finset α) :
    (draw z S).mass (fun X => T ⊆ X) ≤ pick z^T.card := by
  rw [← draw_marginal]
  have h := (draw_bal z).drop T (P := fun _ : Finset α => True) (fun _ _ _ h => h)
  have he := (draw z (univ : Finset α)).mass_le (fun _ => True)
  rw [draw_prob] at he
  apply le_trans _ ((h.trans (mul_le_of_le_one_right (pow_nonneg (pick_nn _) _) he)))
  exact Law.mono _ fun X hx => ⟨hx.trans inter_subset_left,trivial⟩
lemma draw_ok (z : ℝ) (S : Finset α) (P : Finset α → Prop) :
    (draw z S).mass P = (draw z S).mass (fun X => P X ∧ X ⊆ S) := by
  rw [Law.mass_ite,Law.mass_ite]
  exact sum_congr rfl fun i _ => by by_cases h : i ⊆ S <;> simp [draw,h]
lemma draw_disjoint (z : ℝ) (S T : Finset α) :
    (draw z S).mass (fun X => Disjoint T X) = (1-pick z)^(S ∩ T).card := by
  induction S using Finset.induction_on with
  | empty => simp [flag]
  | @insert x s hx ih =>
    rw [draw_mass_ins hx,ih]
    by_cases ht : x ∈ T
    · have h0 : (draw z s).mass (fun X => Disjoint T (insert x X)) = 0 := by
        simp [Law.mass,grp,disjoint_insert_right,ht]
      rw [h0,insert_inter_of_mem ht,card_insert_of_notMem (fun h => hx (mem_inter.mp h).1),pow_succ]
      ring
    · simp_rw [disjoint_insert_right,ht,not_false_eq_true,true_and,ih,insert_inter_of_notMem ht]
      ring
lemma draw_power (z : ℝ) (S : Finset α) (c : ℝ) :
    (draw z S).avg (fun X => c^X.card) = (1-pick z + c*pick z)^S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have h : (draw z s).avg (fun X => c^(insert x X).card) =
        c * (draw z s).avg (fun X => c^X.card) := by
      rw [← Law.avg_scale]
      unfold Law.avg
      refine sum_congr rfl fun X _ => ?_
      by_cases hh : X ⊆ s
      · dsimp only
        rw [card_insert_of_notMem (fun h => hx (hh h)),pow_succ,mul_comm c]
      · simp [draw,hh]
    rw [draw_insert hx,h,ih,card_insert_of_notMem hx,pow_succ]
    ring
lemma draw_in (z : ℝ) (S : Finset α) (P : Finset α → Prop)
    (h : 0 < (draw z S).mass P) : ∃ X ⊆ S, P X := by
  rw [draw_ok,Law.mass] at h
  obtain ⟨X,hx⟩ := nonempty_of_sum_ne_zero h.ne'
  exact ⟨X,(mem_grp.mp hx).2,(mem_grp.mp hx).1⟩

end
end LegalLinks

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
open scoped Classical
noncomputable section

structure Link (α : Type) [DecidableEq α] [Fintype α] where
  p : ℝ
  t : ℝ
  K : Finset α → Prop
  pos : 0 < p
  cap : p ≤ 1
  lo : p/2 < t
  hi : t ≤ p
  nil : K ∅
  down : Down K
  a : Law (Finset α)
  b : Law (Finset α)
  law_a : a.Balanced (p/8)
  law_b : b.Balanced t
  unit_a : a.mass K = 1
  unit_b : b.mass K = 1
  decay : ∀ D, Down D → (∀ X, D X → K X) → b.mass D ≤ (a.mass D)^2
  avoid : ∀ A : Finset α, (∀ x ∈ A, K {x}) →
    b.mass (fun X => K X ∧ Disjoint A X) ≤ Real.exp (-(p/8) * A.card)
namespace Link
variable (l : Link α)
lemma tp : 0 < l.t := by linarith [l.pos,l.lo]
lemma tcap : l.t ≤ 1 := l.hi.trans l.cap
lemma sp : 0 < pick (l.p/8) := by
  have h := pick_bottom (show 0 ≤ l.p/8 by linarith [l.pos]) (by linarith [l.cap])
  linarith [l.pos]
lemma bp : 0 < pick l.t := by linarith [l.tp,pick_bottom l.tp.le l.tcap]
lemma step_price : pick l.t ≤ 16 * pick (l.p/8) := by
  have h := pick_bottom (show 0 ≤ l.p/8 by linarith [l.pos]) (by linarith [l.cap])
  linarith [l.hi,pick_top l.tp.le]
lemma odds_price : odds l.t ≤ 256 * (odds (l.p/8) / 16) := by
  linarith [l.hi,odds_hi l.tp.le l.tcap,odds_lo (show 0 ≤ l.p/8 by linarith [l.pos])]
lemma lower {P : Finset α → Prop} (h : ∀ X Y, X ⊆ Y → P X → P Y) :
    l.a.mass (fun X => l.K X ∧ P X) ≤ l.b.mass (fun X => l.K X ∧ P X) := by
  let D := fun X => l.K X ∧ ¬P X
  have hd : Down D := fun X Y hxy hy => ⟨l.down hxy hy.1,fun hx => hy.2 (h X Y hxy hx)⟩
  have hlt := l.decay D hd (fun _ hx => hx.1)
  have e1 : l.a.mass (fun X => l.K X ∧ P X) + l.a.mass D = 1 :=
    (l.a.split_event l.K P).symm.trans l.unit_a
  have e2 : l.b.mass (fun X => l.K X ∧ P X) + l.b.mass D = 1 :=
    (l.b.split_event l.K P).symm.trans l.unit_b
  nlinarith [l.a.pos D,l.a.pos (fun X => l.K X ∧ P X)]
lemma legal_price {T : Finset α} (ht : l.K T) :
    1 ≤ (16:ℝ)^(2*T.card) * l.b.mass (fun X => l.K (X ∪ T)) := by
  let D := fun X => l.K (X ∪ T)
  have hd : Down D := l.down.add T
  have hs : ∀ X, D X → l.K X := fun X h => l.down subset_union_left h
  have h1 := l.decay D hd hs
  have h2 := l.lower (P := fun X => T ⊆ X) (fun _ _ h s => s.trans h)
  rw [l.a.mass_congr (Q := fun X => T ⊆ X ∧ l.K X) (fun _ => and_comm),
    l.b.mass_congr (Q := fun X => T ⊆ X ∧ l.K X) (fun _ => and_comm)] at h2
  rw [l.law_a.force,l.law_b.force] at h2
  have h3 : l.a.mass D ≤ (16:ℝ)^T.card * l.b.mass D := by
    apply le_of_mul_le_mul_left _ (pow_pos l.sp T.card)
    apply h2.trans
    rw [← mul_assoc,mul_comm _ ((16:ℝ)^_),← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ l.bp.le l.step_price _) (l.b.pos _)
  have h4 : 0 < l.b.mass D := by
    have hb : 0 < l.b.w ∅ := by
      by_contra! he
      have hn : l.b.mass l.K ≤ 0 := by
        apply sum_nonpos
        intro X _
        have hh := l.law_b ∅ X (by simp)
        rw [empty_union] at hh
        rw [hh]
        exact mul_nonpos_of_nonpos_of_nonneg he (pow_nonneg (odds_nn _) _)
      linarith [l.unit_b]
    exact hb.trans_le (single_le_sum (s := grp D) (f := l.b.w) (fun i _ => l.b.nn i)
      (mem_grp.mpr (by simpa [D] using ht)))
  have h5 := h1.trans (pow_le_pow_left₀ (l.a.pos D) h3 2)
  apply le_of_mul_le_mul_right _ h4
  rw [one_mul,pow_mul',mul_assoc,← pow_two]
  rwa [mul_pow] at h5
end Link

end
end LegalLinks
