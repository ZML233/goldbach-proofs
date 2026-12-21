import Conjectures.ArxivProblems.CoverSubmodular.Peeling

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
open scoped Classical
noncomputable section

def Safe (z : ℝ) (M : Finset α) (P : Finset α → Prop) (X : Finset α) :=
  1/2 ≤ (draw z M).mass (fun Z => P (X ∪ Z))
lemma Safe.down {z : ℝ} (M : Finset α) {P : Finset α → Prop} (h : Down P) :
    Down (Safe z M P) :=
  fun _ _ hs hh => le_trans hh (Law.mono _ fun _ => h (union_subset_union hs Subset.rfl))
lemma Safe.recover {z : ℝ} {M X : Finset α} {P : Finset α → Prop} (h : Down P)
    (hx : Safe z M P X) : P X := by
  obtain ⟨Z,_,hz⟩ := draw_in z M (fun Z => P (X ∪ Z)) (lt_of_lt_of_le (by norm_num) hx)
  exact h subset_union_left hz
lemma safe_project (z : ℝ) (M : Finset α) (P : Finset α → Prop) (X : Finset α) :
    Safe z M P (X ∩ M) ↔ Safe z univ (fun W => P (W ∩ M)) X := by
  unfold Safe
  simp_rw [union_inter_distrib_right]
  rw [draw_marginal z M (fun Z => P (X ∩ M ∪ Z))]
lemma Law.Balanced.safe_roots {u : Law (Finset α)} {z : ℝ} (hu : u.Balanced z)
    {P : Finset α → Prop} (hp : Down P) (I : Finset (Finset α))
    (hi : ∀ T ∈ I, Safe z univ P T) {K : Finset α → Prop} (hk : Down K) :
    u.mass (fun X => K X ∧ ∃ T ∈ I, T ⊆ X) ≤
      2 * u.mass (fun X => (K X ∧ ∃ T ∈ I, T ⊆ X) ∧ P X) := by
  induction I using Finset.induction_on generalizing K with
  | empty => simp [Law.mass,grp]
  | @insert T I ht ih =>
    let A := fun X => K X ∧ T ⊆ X
    let B := fun X => (K X ∧ ¬T ⊆ X) ∧ ∃ W ∈ I, W ⊆ X
    let C := fun X => K X ∧ ∃ W ∈ insert T I, W ⊆ X
    have h1 : u.mass A ≤ 2 * u.mass (fun X => A X ∧ P X) := by
      have h := hu.harris (hk.add T) (hp.add T)
      have hsafe : 1/2 ≤ (draw z univ).mass (fun X => P (X ∪ T)) := by
        simpa [Safe,union_comm T] using hi T (mem_insert_self ..)
      have h2 := (mul_le_mul_of_nonneg_left hsafe (u.pos (fun X => K (X ∪ T)))).trans h
      have h3 : u.mass (fun X => K (X ∪ T)) ≤ 2 * u.mass (fun X => K (X ∪ T) ∧ P (X ∪ T)) :=
        by linarith
      rw [u.mass_congr (P := A) (Q := fun X => T ⊆ X ∧ K X) (fun X => and_comm),
        u.mass_congr (Q := fun X => T ⊆ X ∧ (K X ∧ P X))
          (P := fun X => A X ∧ P X) (by intro X; unfold A; tauto),
        hu.force,hu.force,mul_left_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_left h3 (pow_nonneg (pick_nn _) _)
    have h2 : u.mass B ≤ 2 * u.mass (fun X => B X ∧ P X) :=
      ih (fun W hw => hi _ (mem_insert_of_mem hw)) (K := fun X => K X ∧ ¬T ⊆ X)
        (fun X Y hxy h => ⟨hk hxy h.1,fun h' => h.2 (h'.trans hxy)⟩)
    have e1 : ∀ X, C X ∧ T ⊆ X ↔ A X := by intro X; simp [C,A]; tauto
    have e2 : ∀ X, C X ∧ ¬T ⊆ X ↔ B X := by intro X; simp [C,B]; tauto
    change u.mass C ≤ 2 * u.mass (fun X => C X ∧ P X)
    rw [u.split_event C (fun X => T ⊆ X),
      u.split_event (fun X => C X ∧ P X) (fun X => T ⊆ X),u.mass_congr e1,u.mass_congr e2,
      u.mass_congr (Q := fun X => A X ∧ P X)
        (P := fun X => (C X ∧ P X) ∧ T ⊆ X) (by intro X; rw [← e1 X,and_right_comm]),
      u.mass_congr (Q := fun X => B X ∧ P X)
        (P := fun X => (C X ∧ P X) ∧ ¬T ⊆ X) (by intro X; rw [← e2 X,and_right_comm])]
    linarith
lemma Link.transfer (l : Link α) {P A : Finset α → Prop} (hp : Down P)
    (ha : ∀ X Y, X ⊆ Y → A X → A Y) :
    l.a.mass (fun X => (l.K X ∧ A X) ∧ Safe l.t univ P X) ≤
      2 * l.b.mass (fun X => (l.K X ∧ A X) ∧ P X) := by
  let I := grp (fun T => A T ∧ Safe l.t univ P T)
  let H := fun X => ∃ T ∈ I, T ⊆ X
  have h := l.law_b.safe_roots hp I (fun T ht => (mem_grp.mp ht).2) l.down
  have h1 := l.lower (P := H) (fun X Y hs hh => by
    obtain ⟨T,hT,ht⟩ := hh
    exact ⟨T,hT,ht.trans hs⟩)
  apply le_trans _ ((h1.trans h).trans ?_)
  · exact l.a.mono fun X hx =>
      ⟨hx.1.1,X,mem_grp.mpr ⟨hx.1.2,hx.2⟩,Subset.rfl⟩
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply l.b.mono
    rintro X ⟨⟨hk,T,ht,hs⟩,hx⟩
    exact ⟨⟨hk,ha _ _ hs (mem_grp.mp ht).1⟩,hx⟩

end
end LegalLinks

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
open scoped Classical
noncomputable section

namespace Board
variable (b : Board α) {Y T : Finset α} {P : Finset α → Prop}
def Arena (Y : Finset α) (P : Finset α → Prop) (X : Finset α) :=
  b.l.K (X ∪ Y) ∧ P (X ∩ b.f.M)
def Price (Y : Finset α) (P : Finset α → Prop) (T : Finset α) :=
  attempt b.f.r b.l.b (b.Arena Y P) T
def Pass (Y : Finset α) (P : Finset α → Prop) (e : ℝ) (X : Finset α) :=
  Safe b.l.t b.f.M P X ∧ ∀ T ⊆ X, b.Price Y P T ≤ b.f.s.R^(95*T.card) * e^4
lemma arena_down (Y : Finset α) (hp : Down P) : Down (b.Arena Y P) :=
  (b.l.down.add Y).and (fun _ _ hxy => hp (inter_subset_inter hxy Subset.rfl))
lemma arena_sub (Y : Finset α) (P : Finset α → Prop) (X) (hx : b.Arena Y P X) :
    b.l.K X := b.l.down subset_union_left hx.1
lemma price_nn (Y : Finset α) (P : Finset α → Prop) (T) : 0 ≤ b.Price Y P T :=
  b.l.b.pos _
lemma pass_down (Y : Finset α) (e : ℝ) (hp : Down P) : Down (b.Pass Y P e) :=
  fun X Z hs hh => ⟨Safe.down _ hp hs hh.1,fun T ht => hh.2 T (ht.trans hs)⟩
lemma unused (hy : Disjoint Y b.f.M) (X : Finset α) :
    b.f.r.Full (X ∪ Y) ↔ b.f.r.Full X := by
  have h := Disjoint.mono_right b.f.support hy
  rw [Rank.Full,Rank.Full,← b.f.r.val_inter_supp (X ∪ Y),
    union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp h,union_empty,Rank.val_inter_supp]
lemma actual {u : Law (Finset α)} {z : ℝ} (hu : u.Balanced z)
    (hy : Disjoint Y b.f.M) (T) (P : Finset α → Prop) :
    u.mass (fun X => (b.l.K X ∧ (T ∪ Y ⊆ X ∧ b.f.r.Full X)) ∧ P (X ∩ b.f.M)) =
      pick z ^ (T ∪ Y).card * attempt b.f.r u (b.Arena Y P) T := by
  rw [u.mass_congr (Q := fun X => T ∪ Y ⊆ X ∧ ((b.l.K X ∧ P (X ∩ b.f.M)) ∧ b.f.r.Full X))
    (by intro X; tauto),hu.force]
  congr 1
  apply u.mass_congr
  intro X
  rw [← union_assoc,b.unused hy (X ∪ T),
    show (X ∪ T ∪ Y) ∩ b.f.M = (X ∪ T) ∩ b.f.M by
      rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp hy,union_empty]]
  rfl
lemma transfer (hy : Disjoint Y b.f.M) (hp : Down P) (e : ℝ) (T) :
    attempt b.f.r b.l.a (b.Arena Y (b.Pass Y P e)) T ≤
      2 * 16^(T ∪ Y).card * b.Price Y P T := by
  have h := b.l.transfer (P := fun X => P (X ∩ b.f.M))
    (A := fun X => T ∪ Y ⊆ X ∧ b.f.r.Full X)
    (fun _ _ h => hp (inter_subset_inter h Subset.rfl))
    (fun _ _ hs hx => ⟨hx.1.trans hs,hx.2.mono hs⟩)
  simp_rw [← safe_project] at h
  rw [b.actual b.l.law_a hy T (Safe b.l.t b.f.M P),b.actual b.l.law_b hy T P] at h
  apply le_of_mul_le_mul_left _ (pow_pos b.l.sp (T ∪ Y).card)
  apply le_trans _ (h.trans ?_)
  · apply mul_le_mul_of_nonneg_left _ (pow_nonneg b.l.sp.le _)
    exact b.l.a.mono fun X hx => ⟨⟨hx.1.1,hx.1.2.1⟩,hx.2⟩
  · have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ b.l.bp.le
      b.l.step_price (T ∪ Y).card) (b.price_nn Y P T)
    rw [mul_pow] at hh
    unfold Price at *
    linarith
lemma passed_cost (hy : Disjoint Y b.f.M) (hp : Down P) (e : ℝ)
    (T) (ht : T ⊆ b.f.M) : attempt b.f.r b.l.a (b.Arena Y (b.Pass Y P e)) T ≤
      2 * 16^(T ∪ Y).card * (b.f.s.R^(95*T.card)*e^4) := by
  by_cases h : b.Price Y P T ≤ b.f.s.R^(95*T.card)*e^4
  · exact (b.transfer hy hp e T).trans (mul_le_mul_of_nonneg_left h (by positivity))
  unfold attempt
  have hn : grp (fun X => b.Arena Y (b.Pass Y P e) (X ∪ T) ∧ b.f.r.Full (X ∪ T)) = ∅ := by
    apply eq_empty_of_forall_notMem
    exact fun X hx => h ((mem_grp.mp hx).1.2.2 T (subset_inter subset_union_right ht))
  rw [Law.mass,hn,sum_empty]
  have := b.f.s.pos
  positivity
end Board

end
end LegalLinks

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
open scoped Classical
noncomputable section

open Real
def depth (k i : ℕ) : ℝ := 16*k * log 2 * (26/25)^i
def margin (k i : ℕ) := exp (-depth k i)
lemma depth_min (k i : ℕ) : 16*k * log 2 ≤ depth k i :=
  le_mul_of_one_le_right (mul_nonneg (by positivity)
    (by linarith [log_two_gt_d9])) (one_le_pow₀ (by norm_num))
lemma margin_pos (k i : ℕ) : 0 < margin k i := exp_pos _
lemma margin_top (k i : ℕ) : margin k i ≤ 1 := by
  apply exp_le_one_iff.mpr
  have := depth_min k i
  nlinarith [log_two_gt_d9,Nat.cast_nonneg (α := ℝ) k]
lemma margin_zero (k : ℕ) : margin k 0 ^5 = ((2:ℝ)^(80*k))⁻¹ := by
  rw [margin,← exp_nat_mul,← exp_log (by positivity : 0 < (2:ℝ)^(80*k)),
    ← exp_neg,log_pow]
  unfold depth
  congr 1
  push_cast
  ring
lemma margin_step {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    8*((8:ℝ)^k)^3 * margin k i ^ 6 ≤ margin k (i+1) ^ 5 := by
  have h : (8:ℝ)*((8:ℝ)^k)^3 =
      exp ((3+9*(k:ℝ)) * log 2) := by
    have h : (8:ℝ)*((8:ℝ)^k)^3 = (2:ℝ)^(3+9*k) := by
      rw [show (8:ℝ)=2^3 by norm_num,← pow_mul,← pow_mul,← pow_add]
      congr 1
      omega
    rw [h,← exp_log (by positivity : 0 < (2:ℝ)^(3+9*k)),log_pow]
    push_cast
    rfl
  have e : depth k (i+1) = depth k i * (26/25) := by unfold depth; rw [pow_succ]; ring
  rw [h,margin,margin,← exp_nat_mul,← exp_nat_mul,← exp_add,exp_le_exp,e]
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  push_cast
  linarith [depth_min k i,mul_le_mul_of_nonneg_right hk' (show 0 ≤ log 2 by
    linarith [log_two_gt_d9]),log_two_gt_d9]
namespace Board
variable (b : Board α) {Y : Finset α} {P : Finset α → Prop}
def Capped (P : Finset α → Prop) := ∀ X ⊆ b.f.M, P X → (X.card:ℝ) ≤ b.f.s.R^20
lemma pass_cap (hp : Down P) (hc : b.Capped P) (Y : Finset α) (e : ℝ) :
    b.Capped (b.Pass Y P e) :=
  fun X hx h => hc X hx (h.1.recover hp)
lemma pass_bound (hy : Disjoint Y b.f.M) (hn : 1 ≤ Y.card) (hp : Down P)
    (hc : b.Capped P) (i : ℕ) :
    b.Price Y (b.Pass Y P (margin Y.card i)) ∅ ≤ margin Y.card (i+1)^5 := by
  let e := margin Y.card i
  let Q := b.Pass Y P e
  have hd : Down Q := b.pass_down Y _ hp
  apply le_trans _ (margin_step hn i)
  apply b.peeled (b.arena_down Y hd) (b.arena_sub Y Q)
    (fun X hX => b.pass_cap hp hc Y e _ inter_subset_right hX.2) (by positivity)
  intro T ht
  apply (b.passed_cost hy hp e T ht).trans
  have h0 : 2 * (16:ℝ)^Y.card ≤ ((8:ℝ)^Y.card)^2 := by
    rw [show (16:ℝ)=2^4 by norm_num,show (8:ℝ)=2^3 by norm_num,← pow_mul,
      ← pow_mul, ← pow_mul,← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h1 : 2 * (16:ℝ)^(T ∪ Y).card ≤ ((8:ℝ)^Y.card)^2 * b.f.s.R^T.card := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 16)
      (card_union_le T Y)) (by norm_num : (0:ℝ) ≤ 2)).trans
    rw [pow_add,mul_comm ((16:ℝ)^T.card),← mul_assoc]
    exact mul_le_mul h0 (pow_le_pow_left₀ (by norm_num)
      (show 16 ≤ b.f.s.R by linarith [b.f.s.large]) T.card) (by positivity) (by positivity)
  have h2 : (0:ℝ) ≤ b.f.s.R^(95*T.card)*e^4 :=
    mul_nonneg (b.f.s.rp _).le (by positivity)
  apply (mul_le_mul_of_nonneg_right h1 h2).trans
  rw [mul_assoc,← mul_assoc (b.f.s.R^T.card),← pow_add,
    show T.card+95*T.card=96*T.card by omega,← mul_assoc]
end Board

end
end LegalLinks

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
open scoped Classical
noncomputable section

open Real
set_option maxRecDepth 4096 in
lemma Scale.label_tail (s : Scale) {X : Finset α} (h : (X.card:ℝ) ≤ s.R^20) :
    ∑ T ∈ X.powerset.erase ∅, ((s.R^93)⁻¹)^T.card ≤ 2 / s.R^73 := by
  have hx := inv_pos.mpr (s.rp 93)
  have h1 : X.card * (s.R^93)⁻¹ ≤ 1/s.R^73 := by
    rw [← div_eq_mul_inv,div_le_div_iff₀ (s.rp 93) (s.rp 73),one_mul]
    exact (mul_le_mul_of_nonneg_right h (s.rp _).le).trans_eq (pow_add _ 20 73).symm
  have h2 := mul_nonneg (Nat.cast_nonneg (α := ℝ) X.card) hx.le
  have ho := odds_hi h2 (h1.trans (one_div_le_one_div_of_le (by norm_num) (s.ge 73)
    |>.trans (by norm_num)))
  rw [odds_eq h2] at ho
  have hs := sum_exp_sub X hx.le
  rw [← add_sum_erase _ _ (mem_powerset.mpr (empty_subset X)),card_empty,pow_zero] at hs
  rw [div_eq_mul_inv] at h1 ⊢
  linarith
namespace Board
variable (b : Board α) {Y : Finset α} {P : Finset α → Prop}
def Inc (Y : Finset α) (P : Finset α → Prop) (X : Finset α) :=
  b.Arena Y P X ∧ b.f.r.Full X
lemma incidence (Y : Finset α) (P : Finset α → Prop) (T : Finset α) :
    b.l.b.mass (fun X => T ⊆ X ∧ b.Inc Y P X) =
      pick b.l.t ^ T.card * b.Price Y P T := by
  rw [b.l.law_b.force]
  rfl
lemma inc_empty (Y : Finset α) (P : Finset α → Prop) :
    b.l.b.mass (b.Inc Y P) = b.Price Y P ∅ := by
  simpa using b.incidence Y P ∅
set_option maxRecDepth 4096 in
lemma moment (hc : b.Capped P) (Y : Finset α) :
    ∑ T ∈ b.f.M.powerset.erase ∅, ((b.f.s.R^93)⁻¹)^T.card *
      (pick b.l.t^T.card * b.Price Y P T) ≤ (2 / b.f.s.R^73) * b.Price Y P ∅ := by
  let I := b.f.M.powerset.erase ∅
  let z := (b.f.s.R^93)⁻¹
  have hx : 0 < z := inv_pos.mpr (b.f.s.rp _)
  have hs (X : Finset α) (hX : b.Inc Y P X) :
      ∑ T ∈ I, (if T ⊆ X then z^T.card else 0) ≤ 2 / b.f.s.R^73 := by
    rw [← sum_filter]
    have he : I.filter (fun T => T ⊆ X) = (X ∩ b.f.M).powerset.erase ∅ := by
      ext T
      simp [I,subset_inter_iff]
      tauto
    rw [he]
    exact b.f.s.label_tail (hc _ inter_subset_right hX.1.2)
  simp_rw [← b.incidence Y P,← b.inc_empty Y P,Law.mass_ite,mul_sum]
  rw [sum_comm]
  refine sum_le_sum ?_
  intro X _
  by_cases hX : b.Inc Y P X
  · have h := mul_le_mul_of_nonneg_right (hs X hX) (b.l.b.nn X)
    rw [sum_mul] at h
    simpa only [ite_mul,zero_mul,hX,and_true,ite_true,mul_ite,mul_zero,I,z] using h
  · simp [hX]
end Board

end
end LegalLinks

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
open scoped Classical
noncomputable section

lemma risk_estimate {z t : ℝ} (hz : 0 ≤ z) (ht : 0 ≤ t) (M : Finset α)
    (P : Finset α → Prop) :
    (draw z M).mass (fun X => ¬ Safe t M P X) ≤ 2 * (draw (z+t) M).mass (fun X => ¬P X) := by
  rw [← draw_union_mass hz ht M (fun X => ¬P X), Law.mass_ite,Law.avg,mul_sum]
  apply sum_le_sum
  intro X _
  have hh := (draw t M).compl (fun Z => P (X ∪ Z))
  rw [draw_prob] at hh
  split
  · next h =>
      have hh' : 1 ≤ 2 * (draw t M).mass (fun Z => ¬ P (X ∪ Z)) := by
        unfold Safe at h
        linarith
      nlinarith only [mul_le_mul_of_nonneg_left hh' ((draw z M).nn X)]
  · exact mul_nonneg (by norm_num) (mul_nonneg ((draw z M).nn _) ((draw t M).pos _))
namespace Board
variable (b : Board α) {Y : Finset α} {P : Finset α → Prop}
def Fails (Y : Finset α) (P : Finset α → Prop) (e : ℝ) (X : Finset α) :=
  ¬∀ T ⊆ X, b.Price Y P T ≤ b.f.s.R^(95*T.card) * e^4
set_option maxRecDepth 4096 in
lemma forbid_one {e z : ℝ} (hz : pick z ≤ b.f.s.R^2 * pick b.l.t)
    {T : Finset α} (hT : b.f.s.R^(95*T.card)*e^4 ≤ b.Price Y P T) :
    (draw z b.f.M).mass (fun X => T ⊆ X) * e^4 ≤
      ((b.f.s.R^93)⁻¹)^T.card * (pick b.l.t^T.card * b.Price Y P T) := by
  have h := (draw_contain z b.f.M T).trans (pow_le_pow_left₀ (pick_nn _) hz T.card)
  apply (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ e^4)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hT (pow_nonneg b.l.bp.le T.card))
    (pow_nonneg (inv_pos.mpr (b.f.s.rp 93)).le T.card))
  rw [mul_pow,← pow_mul,inv_pow,← pow_mul,
    show 95*T.card=93*T.card+2*T.card by omega,pow_add]
  have := b.f.s.rp (93*T.card)
  field_simp
  <;> exact le_rfl
set_option maxRecDepth 4096 in
lemma forbid_bound (hc : b.Capped P) {z e : ℝ} (he : 0 < e) (he' : e ≤ 1)
    (hz : pick z ≤ b.f.s.R^2 * pick b.l.t) (ht : b.Price Y P ∅ ≤ e^5) :
    (draw z b.f.M).mass (b.Fails Y P e) ≤ 2 / b.f.s.R^73 := by
  let I := (b.f.M.powerset.erase ∅).filter (fun T => b.f.s.R^(95*T.card)*e^4 < b.Price Y P T)
  have h1 : (draw z b.f.M).mass (b.Fails Y P e) ≤
      ∑ T ∈ I, (draw z b.f.M).mass (fun X => T ⊆ X) := by
    rw [draw_ok]
    refine (draw z b.f.M).unions I (fun T X => T ⊆ X) ?_
    rintro X ⟨hf,hx⟩
    unfold Fails at hf
    push Not at hf
    obtain ⟨T,hT,hg⟩ := hf
    have hn : T ≠ ∅ := by
      rintro rfl
      rw [card_empty,mul_zero,pow_zero,one_mul] at hg
      exact hg.not_ge (ht.trans (by rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) he'))
    exact ⟨T,mem_filter.mpr ⟨mem_erase.mpr ⟨hn,mem_powerset.mpr (hT.trans hx)⟩,hg⟩,hT⟩
  apply le_of_mul_le_mul_right _ (pow_pos he 4)
  apply (mul_le_mul_of_nonneg_right h1 (pow_nonneg he.le 4)).trans
  rw [sum_mul]
  apply le_trans (sum_le_sum (s := I) fun T hT => b.forbid_one (Y := Y) (P := P) (e := e) (T := T) hz (mem_filter.mp hT).2.le)
  apply le_trans _ ((b.moment hc Y).trans (mul_le_mul_of_nonneg_left
    (ht.trans (by rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) he'))
    (div_nonneg (by norm_num) (b.f.s.rp 73).le)))
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun T _ _ =>
    mul_nonneg (pow_nonneg (inv_pos.mpr (b.f.s.rp _)).le _) (mul_nonneg
      (pow_nonneg b.l.bp.le _) (b.price_nn _ _ _)))
end Board

end
end LegalLinks

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
open scoped Classical
noncomputable section

open Real
namespace Scale
variable (s : Scale)
def steps := ⌈100 * log s.R⌉₊
def left (i : ℕ) := s.steps + 2 - i
lemma left_step {i : ℕ} (h : i ≤ s.steps) :
    (s.left (i+1) : ℝ) + 1 = (s.left i : ℝ) := by
  exact_mod_cast (show s.left (i+1) + 1 = s.left i by unfold left; omega)
lemma left_end : s.left (s.steps+1) = 1 := by unfold left; omega
lemma left_bound (i : ℕ) : 2 * (s.left i : ℝ) ≤ s.R^2 := by
  have h := Nat.ceil_lt_add_one (mul_nonneg (show (0:ℝ) ≤ 100 by norm_num) s.logpos.le)
  have hl : (s.left i : ℝ) ≤ (s.steps:ℝ)+2 := by
    exact_mod_cast (show s.left i ≤ s.steps+2 from Nat.sub_le ..)
  unfold steps at hl
  nlinarith [s.large,s.logtop]
set_option maxRecDepth 4096 in
lemma step_power : (2:ℝ)^(s.steps+1) ≤ 4 * s.R^70 := by
  have h : (s.steps:ℝ) < 100 * log s.R + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (by norm_num) s.logpos.le)
  rw [show (4:ℝ)=2^2 by norm_num,← s.exp_form,← exp_log (by norm_num : (0:ℝ) < 2),
    ← exp_nat_mul,← exp_nat_mul,← exp_add,exp_le_exp]
  push_cast
  linarith [mul_lt_mul_of_pos_right h (show 0 < log 2 by linarith [log_two_gt_d9]),
    mul_le_mul_of_nonneg_right log_two_lt_d9.le s.logpos.le,s.logpos]
lemma steps_lower : s.R^3 ≤ (26/25:ℝ)^s.steps := by
  have h : exp (3/100) ≤ (26:ℝ)/25 := by
    have h1 := add_one_le_exp (-(3/100))
    rw [exp_neg,← one_div] at h1
    have h2 := (le_div_iff₀ (exp_pos _)).mp h1
    linarith
  apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le h _)
  rw [← s.exp_form,← exp_nat_mul,exp_le_exp]
  have h' : 100*log s.R ≤ s.steps := Nat.le_ceil _
  push_cast
  linarith
set_option maxRecDepth 4096 in
lemma end_small : (2:ℝ)^(s.steps+1) * (4 / s.R^73) ≤ 1/4 := by
  refine (mul_le_mul_of_nonneg_right s.step_power (div_nonneg (by norm_num) (s.rp 73).le)).trans ?_
  rw [← mul_div_assoc,div_le_div_iff₀ (s.rp 73) (by norm_num),one_mul,
    show 73 = 70+3 by rfl,pow_add s.R 70]
  have h : (64:ℝ) ≤ s.R^3 := (show 64 ≤ s.R^1 by rw [pow_one]; linarith [s.large]).trans
    (s.powers (by decide))
  linarith [mul_le_mul_of_nonneg_left h (s.rp 70).le]
set_option maxRecDepth 4096 in
lemma cap_small {M : Finset α} {z : ℝ} (hz : (M.card:ℝ) * pick z ≤ s.R^10) :
    (draw z M).mass (fun X => ¬(X.card:ℝ) ≤ s.R^20) ≤ 2 / s.R^73 := by
  let P := fun X : Finset α => ¬(X.card:ℝ) ≤ s.R^20
  have h : exp (s.R^20/2) * (draw z M).mass P ≤ (draw z M).avg (fun X => 2^X.card) := by
    rw [Law.mass_ite,mul_sum]
    apply sum_le_sum
    intro X _
    split
    · next hX =>
      have hl : s.R^20 < (X.card:ℝ) := lt_of_not_ge hX
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ ((draw z M).nn _)
      dsimp only
      rw [← exp_log (by positivity : 0 < (2:ℝ)^X.card),exp_le_exp,log_pow]
      nlinarith [log_two_gt_d9,Nat.cast_nonneg (α := ℝ) X.card]
    · rw [mul_zero]
      exact mul_nonneg ((draw z M).nn _) (by positivity)
  rw [draw_power,show 1-pick z+2*pick z = 1+pick z by ring] at h
  have h1 := h.trans ((pow_ex (by linarith [pick_nn z]) _).trans (exp_le_exp.mpr hz))
  apply le_of_mul_le_mul_left _ (exp_pos (s.R^20/2))
  apply h1.trans
  rw [← mul_div_assoc,le_div_iff₀ (s.rp 73),← s.exp_form 73,← exp_add]
  apply le_trans _ (le_mul_of_one_le_right (exp_pos _).le (by norm_num : (1:ℝ) ≤ 2))
  rw [exp_le_exp,show 20 = 10+10 by rfl,pow_add]
  have h2 : log s.R ≤ s.R^10 := s.logtop.trans ((pow_one _).symm.le.trans (s.powers (by decide)))
  have h3 : 1048576 ≤ s.R^10 := s.large.trans ((pow_one _).symm.le.trans (s.powers (by decide)))
  push_cast
  nlinarith
end Scale

end
end LegalLinks

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
open scoped Classical
noncomputable section

namespace Board
variable (b : Board α) {Y : Finset α} {P : Finset α → Prop}
def z (i : ℕ) := b.f.s.left i * b.l.t
lemma z_nn (i : ℕ) : 0 ≤ b.z i := mul_nonneg (Nat.cast_nonneg _) b.l.tp.le
lemma z_step {i : ℕ} (hi : i ≤ b.f.s.steps) : b.z (i+1) + b.l.t = b.z i := by
  unfold z
  rw [← add_one_mul,b.f.s.left_step hi]
lemma z_pick (i : ℕ) : pick (b.z i) ≤ b.f.s.R^2 * pick b.l.t := by
  apply (pick_top (b.z_nn i)).trans
  have h := b.f.s.left_bound i
  have h1 := pick_bottom b.l.tp.le b.l.tcap
  unfold z
  linarith [mul_le_mul_of_nonneg_right h b.l.tp.le,mul_le_mul_of_nonneg_left h1 (b.f.s.rp 2).le]
lemma z_mean (i : ℕ) : b.f.M.card * pick (b.z i) ≤ b.f.s.R^10 := by
  have h : b.f.M.card * pick b.l.t ≤ b.f.s.R^8 :=
    (mul_le_mul_of_nonneg_left b.price_top (Nat.cast_nonneg _)).trans b.f.light
  apply (mul_le_mul_of_nonneg_left (b.z_pick i) (Nat.cast_nonneg _)).trans
  rw [mul_left_comm,show 10=2+8 by rfl,pow_add]
  exact mul_le_mul_of_nonneg_left h (b.f.s.rp _).le
def Start (X : Finset α) := (X.card:ℝ) ≤ b.f.s.R^20
structure Inv (Y : Finset α) (i : ℕ) (P : Finset α → Prop) : Prop where
  down : Down P
  cap : b.Capped P
  low : b.Price Y P ∅ ≤ margin Y.card i^5
  safe : (draw (b.z i) b.f.M).mass (fun X => ¬P X) ≤
    ((2:ℝ)^i * 4-2) / b.f.s.R^73
set_option maxRecDepth 4096 in
lemma inv_zero (h : b.Price Y (fun _ => True) ∅ ≤ margin Y.card 0 ^5) :
    b.Inv Y 0 b.Start := by
  refine ⟨fun X Z hXZ hz => (Nat.cast_le.mpr (card_le_card hXZ)).trans hz,
    fun _ _ hx => hx,?_,?_⟩
  · exact (b.l.b.mono (P := fun X =>
      b.Arena Y b.Start (X ∪ ∅) ∧ b.f.r.Full (X ∪ ∅)) (Q := fun X =>
      b.Arena Y (fun _ => True) (X ∪ ∅) ∧ b.f.r.Full (X ∪ ∅))
      fun X hx => ⟨⟨hx.1.1,trivial⟩,hx.2⟩).trans h
  · rw [pow_zero,one_mul,show (4:ℝ)-2=2 by norm_num]
    exact b.f.s.cap_small (b.z_mean 0)
set_option maxRecDepth 4096 in
lemma advance (hy : Disjoint Y b.f.M) (hn : 1 ≤ Y.card)
    {i : ℕ} (hi : i ≤ b.f.s.steps) (h : b.Inv Y i P) :
    b.Inv Y (i+1) (b.Pass Y P (margin Y.card i)) := by
  refine ⟨b.pass_down _ _ h.down,b.pass_cap h.down h.cap _ _,
    b.pass_bound hy hn h.down h.cap i,?_⟩
  have h1 := risk_estimate (b.z_nn (i+1)) b.l.tp.le b.f.M P
  rw [b.z_step hi] at h1
  have h2 := b.forbid_bound h.cap (margin_pos _ _) (margin_top _ _) (b.z_pick (i+1)) h.low
  apply le_trans ((draw (b.z (i+1)) b.f.M).union (Q := fun X => ¬ Safe b.l.t b.f.M P X)
    (R := b.Fails Y P (margin Y.card i)) (by
      intro X hx
      unfold Pass at hx
      unfold Fails
      tauto))
  apply (add_le_add (h1.trans (mul_le_mul_of_nonneg_left h.safe (by norm_num))) h2).trans
  rw [pow_succ]
  exact le_of_eq (by ring)
lemma exists_inv (hy : Disjoint Y b.f.M) (hn : 1 ≤ Y.card)
    (h : b.Price Y (fun _ => True) ∅ ≤ margin Y.card 0 ^5)
    (i : ℕ) (hi : i ≤ b.f.s.steps + 1) : ∃ P, b.Inv Y i P := by
  induction i with
  | zero => exact ⟨_,b.inv_zero h⟩
  | succ i ih =>
    obtain ⟨P,hp⟩ := ih (by omega)
    exact ⟨_,b.advance hy hn (by omega) hp⟩
set_option maxRecDepth 4096 in
lemma final_pass (h : b.Inv Y (b.f.s.steps+1) P) :
    (draw b.l.t b.f.M).mass (fun X => ¬P X) ≤ 1/4 := by
  have h1 := h.safe
  rw [z,b.f.s.left_end,Nat.cast_one,one_mul] at h1
  apply h1.trans
  apply le_trans _ b.f.s.end_small
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) (b.f.s.rp _).le
end Board

end
end LegalLinks

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
open scoped Classical
noncomputable section

namespace Board
variable (b : Board α) {Y E : Finset α} {P : Finset α → Prop}
lemma full_sample {Q : Finset α → Prop} (hq : Down Q)
    (h : (draw b.l.t b.f.M).mass (fun X => ¬Q X) ≤ 1/4) :
    ∃ E ⊆ b.f.M, b.f.r.Gen E ∧ Q E := by
  have he (X : Finset α) : b.f.r.Full (X ∩ b.f.M) ↔ b.f.r.Full X := by
    refine ⟨fun ha => ha.mono inter_subset_left,fun ha => ?_⟩
    exact Rank.Full.mono (X := X ∩ b.f.r.supp)
      ((b.f.r.val_inter_supp X).trans ha) (inter_subset_inter Subset.rfl b.f.support)
  let V := draw b.l.t b.f.M
  have h1 : V.mass (fun X => ¬ b.f.r.Full X) ≤ 1/4 := by
    unfold V
    rw [← draw_marginal]
    simp_rw [he]
    simpa only [true_and] using b.f.not_full b.free_exposed
  have h2 := V.union (P := fun X => ¬(b.f.r.Full X ∧ Q X))
    (Q := fun X => ¬ b.f.r.Full X) (R := fun X => ¬Q X) (by intro X; tauto)
  rw [V.compl,show V.prob = 1 from draw_prob _ _] at h2
  have hh : 0 < V.mass (fun X => b.f.r.Full X ∧ Q X) := by
    change V.mass _ ≤ _ at h
    linarith
  obtain ⟨X,hx,hf,hq'⟩ := draw_in _ _ _ hh
  obtain ⟨T,ht,hg⟩ := hf.extract
  exact ⟨T,ht.trans hx,hg,hq ht hq'⟩
lemma anchor (hp : Down P) (hs : E ⊆ b.f.M)
    (he : b.f.r.Gen E) (hk : b.l.K (Y ∪ E))
    (hx : Safe b.l.t b.f.M P E) :
    1 ≤ (2 * 16^(2*(Y ∪ E).card)) * b.Price Y P E := by
  let D := fun X => b.l.K (X ∪ (Y ∪ E))
  let A := fun X => P ((X ∪ E) ∩ b.f.M)
  have hd : Down D := b.l.down.add _
  have ha : Down A := fun X Z hh => hp
    (inter_subset_inter (union_subset_union hh Subset.rfl) Subset.rfl)
  have h1 : 1/2 ≤ (draw b.l.t univ).mass A := by
    have h := (safe_project b.l.t b.f.M P E).mp
      (by rwa [inter_eq_left.mpr hs])
    simpa only [Safe,A,union_comm E] using h
  have h2 := (mul_le_mul_of_nonneg_left h1 (b.l.b.pos D)).trans (b.l.law_b.harris hd ha)
  have h3 : b.l.b.mass (fun X => D X ∧ A X) ≤ b.Price Y P E := by
    apply b.l.b.mono
    intro X h
    exact ⟨⟨by rw [union_assoc,union_comm E Y]; exact h.1,h.2⟩,he.1.mono subset_union_right⟩
  have h4 : b.l.b.mass D ≤ 2 * b.Price Y P E := by linarith
  apply (b.l.legal_price hk).trans
  rw [mul_comm (2:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left h4 (by positivity)
end Board

end
end LegalLinks

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
open scoped Classical
noncomputable section

open Real
lemma Scale.prohibit (s : Scale) {k m n : ℕ} (hk : 1 ≤ k) (hm : (m:ℝ) ≤ s.R)
    (hn : n ≤ k + m) :
    2 * (16:ℝ)^(2*n) * (s.R^(95*m) * margin k s.steps^4) < 1 := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (n:ℝ) ≤ k + (m:ℝ) := by exact_mod_cast hn
  have low : 8*(k:ℝ)*s.R^3 ≤ depth k s.steps := by
    unfold depth
    exact mul_le_mul (by nlinarith [log_two_gt_d9]) s.steps_lower
      (s.rp _).le (mul_nonneg (by positivity) (by linarith [log_two_gt_d9]))
  have a : (k:ℝ) ≤ (k:ℝ)*s.R^3 := le_mul_of_one_le_right (by positivity) (s.ge 3)
  have d : s.R^3 ≤ (k:ℝ)*s.R^3 := le_mul_of_one_le_left (s.rp _).le hk'
  have d' : 1048576*s.R^2 ≤ s.R^3 := by
    rw [pow_succ s.R 2,mul_comm]
    exact mul_le_mul_of_nonneg_left s.large (s.rp _).le
  have dm : s.R ≤ s.R^2 := (pow_one _).symm.le.trans (s.powers (by decide))
  have e : (m:ℝ) * log s.R ≤ s.R*s.R := mul_le_mul hm s.logtop s.logpos.le s.pos.le
  have f : 2*(16:ℝ)^(2*n) = exp ((1+8*(n:ℝ))*log 2) := by
    have h : 2*(16:ℝ)^(2*n) = 2^(1+8*n) := by
      rw [show (16:ℝ)=2^4 by norm_num,← pow_mul,← pow_succ']
      congr 1
      omega
    rw [h,← exp_log (by positivity : 0 < (2:ℝ)^(1+8*n)),log_pow]
    push_cast
    rfl
  rw [f,← s.exp_form,margin,← exp_nat_mul,← exp_add,← exp_add,exp_lt_one_iff]
  push_cast
  linarith [mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by linarith [log_two_lt_d9])
    (show 0 ≤ 1+8*(n:ℝ) by positivity),s.large]
namespace Board
variable (b : Board α) {Y : Finset α}
lemma success (hy : Disjoint Y b.f.M) (hn : 1 ≤ Y.card)
    (hlegal : ∀ E, b.f.r.Gen E → b.l.K (Y ∪ E)) :
    ((2:ℝ)^(80*Y.card))⁻¹ ≤
      b.l.b.mass (fun X => b.l.K (X ∪ Y) ∧ b.f.r.Full X) := by
  by_contra! h
  have h0 : b.Price Y (fun _ => True) ∅ ≤ margin Y.card 0 ^5 := by
    rw [margin_zero,← b.inc_empty]
    unfold Inc Arena
    simpa only [and_true] using h.le
  obtain ⟨P,hP⟩ := b.exists_inv hy hn h0 b.f.s.steps (by omega)
  have hnext := b.advance hy hn le_rfl hP
  obtain ⟨E,hE,hg,hh⟩ := b.full_sample hnext.down (b.final_pass hnext)
  have ha := b.anchor hP.down hE hg (hlegal _ hg) hh.1
  have hm : (E.card:ℝ) ≤ b.f.s.R := by
    have h1 := Nat.cast_le (α := ℝ) |>.mpr (hg.card_le.trans (b.f.r.le_gap _))
    have h2 := b.f.room
    unfold Scale.Room at h2
    linarith
  exact (b.f.s.prohibit hn hm (card_union_le Y E)).not_ge (ha.trans
    (mul_le_mul_of_nonneg_left (hh.2 E Subset.rfl) (by positivity)))
end Board

end
end LegalLinks
