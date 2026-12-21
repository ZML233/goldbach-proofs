import Conjectures.ArxivProblems.CoverSubmodular.Rank
import Conjectures.ArxivProblems.CoverSubmodular.Weights

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
open scoped Classical
noncomputable section

open Real
structure Scale where
  R : ℝ
  low : (2:ℝ)^20 ≤ R

namespace Scale
variable (s : Scale)
def d := 2^22 * log s.R
def L₁ := 16 * s.d
def L := 2^24 * s.L₁
def B (p : ℝ) := ⌈2^100 * log s.R / p⌉₊
lemma large : 1048576 ≤ s.R := by have h := s.low; norm_num at h; exact h
lemma one : 1 ≤ s.R := by linarith [s.large]
lemma pos : 0 < s.R := by linarith [s.large]
lemma logs : 1 < log s.R := Real.lt_log_iff_exp_lt s.pos |>.mpr
  (by linarith [s.large,exp_one_lt_d9])
lemma logpos : 0 < log s.R := by linarith [s.logs]
lemma logtop : log s.R ≤ s.R := (log_le_sub_one_of_pos s.pos).trans (by linarith)
lemma dpos : 0 < s.d := mul_pos (by norm_num) s.logpos
lemma lpos : 0 < s.L₁ := mul_pos (by norm_num) s.dpos
lemma posL : 0 < s.L := mul_pos (by norm_num) s.lpos
lemma dL : s.d ≤ s.L₁ := by unfold L₁; linarith [s.dpos]
lemma Ltop : s.L₁ ≤ s.L := by unfold L; linarith [s.lpos]
lemma realL : s.L = 2^50 * log s.R := by unfold L L₁ d; ring
set_option maxRecDepth 4096 in
lemma base_pos {p : ℝ} (hp : 0 < p) : 0 < s.B p :=
  Nat.ceil_pos.mpr (div_pos (mul_pos (pow_pos zero_lt_two 100) s.logpos) hp)
lemma base_low {p : ℝ} (hp : 0 < p) : 2^100 * log s.R ≤ p * (s.B p : ℝ) := by
  rw [mul_comm p]
  exact (div_le_iff₀ hp).mp (Nat.le_ceil _)
set_option maxRecDepth 4096 in
lemma base_up {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    p * (s.B p : ℝ) ≤ 2^101 * log s.R := by
  have hh := Nat.ceil_lt_add_one (div_nonneg
    (mul_nonneg (pow_nonneg (show (0:ℝ) ≤ 2 by norm_num) 100) s.logpos.le) hp.le)
  have e := mul_lt_mul_of_pos_left hh hp
  rw [mul_add,mul_div_cancel₀ _ hp.ne',mul_one] at e
  unfold B
  linarith [s.logs]
set_option maxRecDepth 4096 in
lemma coarse {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    p * (s.B p : ℝ) ≤ s.R^7 := by
  apply (s.base_up hp hp').trans
  have h : (2:ℝ)^101 ≤ s.R^6 :=
    le_trans (by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide) : (2:ℝ)^101 ≤ (2^20)^6) (pow_le_pow_left₀ (by norm_num) s.low 6)
  rw [pow_succ]
  exact mul_le_mul h s.logtop s.logpos.le (pow_nonneg s.pos.le 6)
lemma exp_form (n : ℕ) : exp (n * log s.R) = s.R^n := by rw [exp_nat_mul,exp_log s.pos]
lemma rp (m : ℕ) : 0 < s.R^m := pow_pos s.pos _
lemma ge (m : ℕ) : 1 ≤ s.R^m := one_le_pow₀ s.one
lemma powers {m n : ℕ} (h : m ≤ n) : s.R^m ≤ s.R^n := pow_le_pow_right₀ s.one h
end Scale

lemma sum_pow_sub (M : Finset α) (x : ℝ) :
    ∑ T ∈ M.powerset, x^T.card = (1+x)^M.card := by
  simpa using (prod_one_add (f := fun _ : α => x) M).symm
lemma pow_ex {x : ℝ} (hx : -1 ≤ x) (k : ℕ) :
    (1+x)^k ≤ exp (k*x) := by
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp x]) _
lemma sum_exp_sub (M : Finset α) {x : ℝ} (hx : 0 ≤ x) :
    ∑ T ∈ M.powerset, x^T.card ≤ exp (M.card * x) :=
  (sum_pow_sub M x).le.trans (pow_ex (by linarith) _)
lemma sum_geom (I : Finset ℕ) {x : ℝ} (hx : 0 ≤ x) (hh : x ≤ 1/2) :
    ∑ i ∈ I, x^i ≤ 2 := by
  have ht : x < 1 := by linarith
  apply ((summable_geometric_of_lt_one hx ht).sum_le_tsum I
    (fun i _ => pow_nonneg hx i)).trans
  rw [tsum_geometric_of_lt_one hx ht,← one_div]
  exact (div_le_iff₀ (by linarith : 0 < 1-x)).mpr (by linarith)
lemma sum_geom_after (I : Finset ℕ) {m : ℕ} (hi : ∀ i ∈ I, m ≤ i)
    {x : ℝ} (hx : 0 ≤ x) (hh : x ≤ 1/2) : ∑ i ∈ I, x^i ≤ x^m * 2 := by
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (sum_geom (I.image fun i => i-m) hx hh) (pow_nonneg hx m))
  rw [mul_sum,sum_image]
  · exact sum_le_sum fun i h => (by rw [← pow_add,Nat.add_sub_of_le (hi i h)])
  · intro i hui j huj he
    have := hi i hui
    have := hi j huj
    simp only at he
    omega

end
end LegalLinks

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
open scoped Classical
noncomputable section

/- A weighted contraction argument. The terminal labels may be charged
by their cardinality or by their probability of occurring. -/
lemma flag_growth {D : ℝ} (hd : 0 < D) {j n u : ℕ}
    (hn : D * j ≤ (n : ℝ)) (hj : 2*u < j) :
    n * (j:ℝ)^(4*u) ≤ (n - D*u) * ((j:ℝ)+1)^(4*u) := by
  have h0 : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have h1 : 2 * (u:ℝ) < j := by exact_mod_cast hj
  have ha : 2 * (D*u) ≤ n := by nlinarith
  have hb : 0 ≤ (n:ℝ) - D*u := by nlinarith
  have hc : ((j:ℝ)+1)^(4*u) ≥ (j:ℝ)^(4*u) * (1 + (4*(u:ℝ))/j) := by
    have h := one_add_mul_le_pow (show -2 ≤ (1:ℝ)/j by linarith [one_div_pos.mpr h0]) (4*u)
    push_cast at h
    rw [mul_one_div] at h
    apply (mul_le_mul_of_nonneg_left h (pow_nonneg h0.le (4*u))).trans
    rw [← mul_pow,mul_add,mul_one,mul_one_div,div_self h0.ne']
  apply le_trans _ (mul_le_mul_of_nonneg_left hc hb)
  rw [← mul_assoc, mul_right_comm, mul_assoc]
  have h : (n:ℝ) ≤ (n - D*u) * (1 + (4*(u:ℝ))/j) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) u),
      mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) u)]
  nlinarith only [mul_le_mul_of_nonneg_right h (pow_nonneg h0.le (4*u))]

namespace Rank
variable {D : ℝ} {N : Finset α} {r : Rank α}
def inside (Q : Finset α) (A : Finset (Finset α)) := A.filter (fun F => Q ⊆ F)
lemma flag_sum (hn : r.Dense D N) (hd : 0 < D) (u : ℕ)
    (A : Finset (Finset α)) (w : Finset α → ℝ) (hw : ∀ F, 0 ≤ w F)
    (ha : ∀ F ∈ A, r.Flat F ∧ ((N \ F).card : ℝ) ≤ D * u)
    {b : ℝ} (hb : 0 ≤ b)
    (ht : ∀ Q, r.gap Q ≤ 2*u → ∑ F ∈ inside Q A, w F ≤ b)
    (Q : Finset α) :
    ∑ F ∈ inside Q A, w F ≤ ((r.gap Q:ℝ)+1)^(4*u) * b := by
  by_cases h : r.gap Q ≤ 2*u
  · exact (ht Q h).trans (le_mul_of_one_le_left hb (one_le_pow₀ (by simp)))
  let S := N \ r.cl Q
  have hc : D * r.gap Q ≤ (S.card : ℝ) := by
    simpa [S] using hn _ (r.flat_cl Q)
  have hh : 2*u < r.gap Q := by omega
  have cond : 0 < (S.card:ℝ) - D*u := by
    have hp : (u:ℝ) < r.gap Q := by exact_mod_cast (show u < r.gap Q by omega)
    linarith [mul_lt_mul_of_pos_left hp hd]
  have step (x) (hx : x ∈ S) : r.gap (insert x Q) + 1 ≤ r.gap Q := by
    have he := r.gain (mem_sdiff.mp hx).2
    have := r.gap_add (insert x Q)
    have := r.gap_add Q
    omega
  have hu (x) (hx : x ∈ S) : (∑ F ∈ inside (insert x Q) A, w F) ≤
      (r.gap Q:ℝ)^(4*u) * b := by
    have hp : (r.gap (insert x Q):ℝ)+1 ≤ r.gap Q := by exact_mod_cast step x hx
    exact (flag_sum hn hd u A w hw ha hb ht (insert x Q)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hp _) hb)
  apply le_of_mul_le_mul_left _ cond
  calc
    _ ≤ ∑ F ∈ inside Q A, ∑ x ∈ S, if x ∈ F then w F else 0 := by
      rw [mul_sum]
      refine sum_le_sum fun F hf => ?_
      rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (hw F)
      have a := (ha F (mem_filter.mp hf).1).2
      have b : ((S \ F).card : ℝ) ≤ D*u :=
        (Nat.cast_le.mpr (card_le_card (sdiff_subset_sdiff sdiff_subset Subset.rfl))).trans a
      have c : ((S \ F).card : ℝ) + (S ∩ F).card = S.card :=
        by exact_mod_cast card_sdiff_add_card_inter S F
      linarith
    _ = ∑ x ∈ S, ∑ F ∈ inside (insert x Q) A, w F := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_filter]
      exact sum_congr (by ext F; simp [inside,insert_subset_iff]; tauto) fun _ _ => rfl
    _ ≤ ∑ _x ∈ S, (r.gap Q:ℝ)^(4*u) * b := sum_le_sum hu
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_assoc,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (flag_growth hd hc hh) hb
termination_by r.gap Q
decreasing_by exact step x hx
end Rank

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
def Room (r : Rank α) := (r univ : ℝ) + 1 ≤ s.R
lemma Room.contract {s : Scale} {r : Rank α} (hr : s.Room r) (T : Finset α) :
    s.Room (r.contract T) := by simpa [Room] using hr
lemma short_labels {p : ℝ} {M : Finset α} (hp : 0 ≤ p)
    (hm : M.card * p ≤ s.R^20) {u : ℕ} (hu : 0 < u) :
    ∑ T ∈ M.powerset.filter (fun T => T.card ≤ 2*u), p^T.card ≤ s.R^(42*u) := by
  have hx : 0 ≤ p / s.R^20 := div_nonneg hp (s.rp _).le
  have h1 : M.card * (p/s.R^20) ≤ 1 := by
    rwa [← mul_div_assoc,div_le_one (s.rp _)]
  calc
    _ ≤ ∑ T ∈ M.powerset.filter (fun T => T.card ≤ 2*u), s.R^(40*u)*(p/s.R^20)^T.card := by
      apply sum_le_sum
      intro T ht
      have he := (mem_filter.mp ht).2
      rw [div_pow,← pow_mul,← mul_div_assoc,le_div_iff₀ (s.rp _),mul_comm]
      exact mul_le_mul_of_nonneg_right (s.powers (by omega)) (pow_nonneg hp _)
    _ ≤ ∑ T ∈ M.powerset, s.R^(40*u)*(p/s.R^20)^T.card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun T _ _ => mul_nonneg (s.rp _).le (pow_nonneg hx _))
    _ ≤ _ := by
      rw [← mul_sum]
      have h2 := (sum_exp_sub M hx).trans ((exp_le_exp.mpr h1).trans
        (show exp 1 ≤ s.R by linarith [s.large,exp_one_lt_d9]))
      apply (mul_le_mul_of_nonneg_left h2 (s.rp (40*u)).le).trans
      rw [← pow_succ]
      exact s.powers (by omega)
lemma flag_bound {r : Rank α} (hr : s.Room r) {D : ℝ} {N : Finset α}
    (hn : r.Dense D N) (hd : 0 < D) {u : ℕ} (hu : 0 < u)
    (A : Finset (Finset α)) (w : Finset α → ℝ) (hw : ∀ F, 0 ≤ w F)
    (ha : ∀ F ∈ A, r.Flat F ∧ ((N \ F).card : ℝ) ≤ D * u)
    {p b : ℝ} (hp : 0 ≤ p) (hm : N.card * p ≤ s.R^20) (hb : 0 ≤ b)
    (ht : ∀ Q, r.gap Q ≤ 2*u → ∀ F ∈ A, Q ⊆ F →
      w F ≤ ∑ T ∈ (N.powerset.filter (fun T => T.card ≤ 2*u)).filter
        (fun T => r.cl (Q ∪ T) = F), p^T.card * b) :
    ∑ F ∈ A, w F ≤ s.R^(46*u) * b := by
  have h (Q : Finset α) (hq : r.gap Q ≤ 2*u) :
      ∑ F ∈ Rank.inside Q A, w F ≤ s.R^(42*u) * b := by
    let S := N.powerset.filter (fun T => T.card ≤ 2*u)
    apply (sum_le_sum (s := Rank.inside Q A)
      (fun F hf => ht Q hq F (mem_filter.mp hf).1 (mem_filter.mp hf).2)).trans
    apply le_trans (b := ∑ F, ∑ T ∈ S.filter (fun T => r.cl (Q ∪ T) = F), p^T.card * b)
    · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun F _ _ =>
        sum_nonneg fun T _ => mul_nonneg (pow_nonneg hp _) hb)
    · rw [sum_fiberwise S (fun T => r.cl (Q ∪ T)) (fun T => p^T.card * b),← sum_mul]
      exact mul_le_mul_of_nonneg_right (s.short_labels hp hm hu) hb
  have h' := Rank.flag_sum hn hd u A w hw ha (mul_nonneg (s.rp _).le hb) h ∅
  rw [show Rank.inside ∅ A = A by simp [Rank.inside],← mul_assoc] at h'
  have hj : (r.gap ∅ : ℝ)+1 ≤ s.R :=
    (add_le_add_left (Nat.cast_le.mpr (r.le_gap _)) _).trans hr
  refine h'.trans (mul_le_mul_of_nonneg_right ?_ hb)
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hj (4*u))
    (s.rp (42*u)).le).trans
  rw [← pow_add,show 4*u+42*u=46*u by omega]
end Scale

lemma Rank.label {r : Rank α} {N F Q : Finset α} (hf : r.Trace N F) (hq : Q ⊆ F) :
    ∃ T ⊆ N ∩ F, T.card ≤ r.gap Q ∧ r.cl (Q ∪ T) = F := by
  obtain ⟨T,h1,h2,h3⟩ := r.compress Q (N ∩ F)
  refine ⟨T,h1,h2.trans (Nat.sub_le_sub_right (r.le_top _) _),h3.trans ?_⟩
  exact Subset.antisymm (hf.flat.cl_sub (union_subset hq inter_subset_right))
    (le_trans (Eq.symm hf).le (r.cl_mono subset_union_right))

end
end LegalLinks

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
open scoped Classical
noncomputable section

open Real
def Rank.traces (r : Rank α) (X : Finset α) (k : ℕ) :=
  grp (fun F => r.Trace X F ∧ 0 < r.gap F ∧ (X \ F).card = k)
lemma Rank.Flat.sdiff_eq {r : Rank α} {X F M : Finset α}
    (hf : r.Flat F) (hm : r.supp ⊆ M) : (X ∩ M) \ F = X \ F := by
  ext x
  simp only [mem_sdiff,mem_inter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h =>
    ⟨⟨h.1,hm (hf.outside (mem_sdiff.mpr ⟨mem_univ _,h.2⟩))⟩,h.2⟩⟩
lemma Rank.Flat.cl_sub_wit {r : Rank α} {X F : Finset α}
    (hf : r.Flat F) : X \ r.cl (X ∩ F) = X \ F := by
  have h0 := hf.cl_sub (X := X ∩ F) inter_subset_right
  have h1 := r.subset_cl (X ∩ F)
  grind
lemma Rank.Dense.subsupp {r : Rank α} {X M : Finset α} {d : ℝ}
    (h : r.Dense d X) (hm : r.supp ⊆ M) : r.Dense d (X ∩ M) :=
  fun F hf => by rw [hf.sdiff_eq hm]; exact h F hf
namespace Scale
variable {s : Scale} {r : Rank α} {D : ℝ} {X M : Finset α}
lemma trace_bound (hr : s.Room r) (hs : r.supp ⊆ M) (hx : r.Dense D X)
    (hd : s.d ≤ D) (hc : ((X ∩ M).card : ℝ) ≤ s.R^20) (k : ℕ) :
    ((r.traces X k).card : ℝ) ≤ exp ((k:ℝ)/32768) := by
  by_cases h : (r.traces X k).Nonempty
  · obtain ⟨F,hf⟩ := h
    obtain ⟨ht,hg,he⟩ := mem_grp.mp hf
    have hdk : D ≤ (k:ℝ) := by
      have a := hx F ht.flat
      rw [he] at a
      exact (le_mul_of_one_le_right (s.dpos.le.trans hd)
        (show (1:ℝ) ≤ r.gap F by exact_mod_cast hg)).trans a
    let u := ⌈(k:ℝ)/D⌉₊
    have dp := s.dpos.trans_le hd
    have hp : 0 < u := Nat.ceil_pos.mpr (div_pos (dp.trans_le hdk) dp)
    have hlow : (k:ℝ) ≤ D * u := by rw [mul_comm]; exact (div_le_iff₀ dp).mp (Nat.le_ceil _)
    have hhi : D * u ≤ 2*k := by
      have h := mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one
        (div_nonneg (Nat.cast_nonneg k) dp.le)) dp
      rw [mul_add,mul_div_cancel₀ _ dp.ne',mul_one] at h
      unfold u
      linarith
    have ha : ∀ F ∈ r.traces X k, r.Flat F ∧ (((X ∩ M) \ F).card : ℝ) ≤ D * u := by
      intro F hF
      obtain ⟨htr,_,heq⟩ := mem_grp.mp hF
      exact ⟨htr.flat,by rwa [htr.flat.sdiff_eq hs,heq]⟩
    have h := s.flag_bound hr (hx.subsupp hs) dp hp (r.traces X k) (fun _ => 1)
      (fun _ => zero_le_one) ha (p := 1) zero_le_one (by simpa using hc)
      (b := 1) zero_le_one (by
        intro Q hq F hh hhq
        obtain ⟨T,hT,hc,heq⟩ := Rank.label ((mem_grp.mp hh).1.restrict hs) hhq
        have ht : T ∈ ((X ∩ M).powerset.filter (fun T => T.card ≤ 2*u)).filter
            (fun T => r.cl (Q ∪ T) = F) := mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_powerset.mpr (hT.trans inter_subset_left),hc.trans hq⟩,heq⟩
        simp only [one_pow,mul_one,sum_const,nsmul_eq_mul,Nat.one_le_cast]
        exact card_pos.mpr ⟨T,ht⟩)
    simp only [sum_const,nsmul_eq_mul,mul_one] at h
    apply h.trans
    rw [← s.exp_form,exp_le_exp]
    have h₂ := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) u)
    unfold d at h₂
    push_cast
    linarith
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
    exact (exp_pos _).le
end Scale

end
end LegalLinks

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
open scoped Classical
noncomputable section

open Real
structure FieldData (α : Type) [DecidableEq α] [Fintype α] where
  s : Scale
  r : Rank α
  p : ℝ
  M : Finset α
  pos : 0 < p
  cap : p ≤ 1
  support : r.supp ⊆ M
  strong : r.Strong (s.B p) M
  room : s.Room r
  light : M.card * p ≤ s.R^8

variable {u : Law (Finset α)} {z p : ℝ} {K : Finset α → Prop} {M A : Finset α}
structure Exposure (p z : ℝ) (M : Finset α) (u : Law (Finset α))
    (K : Finset α → Prop) : Prop where
  down : Down K
  bal : u.Balanced z
  top : pick z ≤ p
  avoid : ∀ T ⊆ M, u.mass (fun X => K X ∧ Disjoint T X) ≤ exp (-(p/8) * T.card)

lemma Link.exposure (l : Link α) (hM : ∀ x ∈ M, l.K {x}) :
    Exposure l.p l.t M l.b l.K :=
  ⟨l.down,l.law_b,(pick_top l.tp.le).trans l.hi,fun T ht => l.avoid T (fun x hx => hM x (ht hx))⟩
lemma Link.exposure_free (l : Link α) (M : Finset α) :
    Exposure l.p l.t M (draw l.t univ) (fun _ => True) := by
  refine ⟨fun _ _ _ _ => trivial,draw_bal _,(pick_top l.tp.le).trans l.hi,?_⟩
  intro A _
  simp only [true_and,draw_disjoint,univ_inter,pick_eq l.tp.le,sub_sub_cancel]
  rw [← exp_nat_mul,exp_le_exp,mul_comm (-(l.p/8))]
  exact mul_le_mul_of_nonneg_left (by linarith [l.pos,l.lo]) (Nat.cast_nonneg _)

lemma draw_le_on (z : ℝ) (S : Finset α) (f g : Finset α → ℝ)
    (h : ∀ X ⊆ S, f X ≤ g X) : (draw z S).avg f ≤ (draw z S).avg g := by
  apply sum_le_sum
  intro X _
  by_cases hx : X ⊆ S
  · exact mul_le_mul_of_nonneg_left (h X hx) ((draw z S).nn X)
  · simp [draw,hx]
lemma Exposure.few (he : Exposure p z M u K) (hp : 0 < p) (hc : p ≤ 1)
    (ha : A ⊆ M) (d : ℝ) :
    u.mass (fun X => K X ∧ ((A ∩ X).card : ℝ) ≤ d) ≤ exp (d - p*A.card/32) := by
  let P := fun X => K X ∧ ((A ∩ X).card : ℝ) ≤ d
  let W := draw 1 A
  have h (X) (hx : P X) : exp (-d) ≤ W.mass (fun T => K X ∧ Disjoint T X) := by
    simp only [W,hx.1,true_and]
    have ha : W.mass (fun T => Disjoint T X) = W.mass (fun T => Disjoint X T) :=
      W.mass_congr fun _ => disjoint_comm
    unfold W at ha
    rw [ha,draw_disjoint,pick_eq zero_le_one,sub_sub_cancel,← exp_nat_mul,exp_le_exp]
    linarith [hx.2]
  have hb : exp (-d) * u.mass P ≤
      W.avg (fun T => u.mass (fun X => K X ∧ Disjoint T X)) := by
    rw [W.avg_mass u (fun T X => K X ∧ Disjoint T X),Law.mass_ite,mul_sum]
    apply sum_le_sum
    intro X _
    dsimp
    split
    · next hx => rw [mul_comm]; exact mul_le_mul_of_nonneg_left (h X hx) (u.nn _)
    · rw [mul_zero]; exact mul_nonneg (u.nn _) (W.pos _)
  have hv := draw_le_on 1 A (fun T => u.mass (fun X => K X ∧ Disjoint T X))
    (fun T => exp (-(p/8))^T.card) (fun T ht => by
      rw [← exp_nat_mul,mul_comm]
      exact he.avoid T (ht.trans ha))
  rw [draw_power] at hv
  have hc' : 1-pick 1+exp (-(p/8))*pick 1 ≤ exp (-(p/32)) := by
    have h1 := pick_bottom zero_le_one (le_refl (1:ℝ))
    have h2 := pick_bottom (show 0 ≤ p/8 by linarith) (by linarith)
    rw [pick_eq (show 0 ≤ p/8 by linarith)] at h2
    nlinarith [add_one_le_exp (-(p/32)),pick_nn 1]
  have hn : 0 ≤ 1-pick 1+exp (-(p/8))*pick 1 :=
    by linarith [pick_lt 1,mul_nonneg (exp_pos (-(p/8))).le (pick_nn 1)]
  apply le_of_mul_le_mul_left _ (exp_pos (-d))
  apply (hb.trans hv).trans
  rw [← exp_add,show -d + (d - p*A.card/32) = A.card * (-(p/32)) by ring, exp_nat_mul]
  exact pow_le_pow_left₀ hn hc' _

end
end LegalLinks

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
open scoped Classical
noncomputable section

open Real
namespace FieldData
variable (f : FieldData α)
def idx (F : Finset α) := ⌈((f.M \ F).card : ℝ) / f.s.B f.p⌉₊
lemma idx_up (F : Finset α) :
    ((f.M \ F).card : ℝ) ≤ (f.s.B f.p : ℝ) * f.idx F := by
  rw [mul_comm]
  exact (div_le_iff₀ (Nat.cast_pos.mpr (f.s.base_pos f.pos))).mp (Nat.le_ceil _)
lemma idx_gap (F : Finset α) : f.r.gap F ≤ f.idx F := by
  have h : (f.s.B f.p : ℝ) * f.r.gap F ≤ (f.s.B f.p : ℝ) * f.idx F :=
    le_trans (by exact_mod_cast f.strong F) (f.idx_up F)
  exact Nat.cast_le.mp (le_of_mul_le_mul_left h (Nat.cast_pos.mpr (f.s.base_pos f.pos)))
lemma idx_down {F : Finset α} (hg : 0 < f.r.gap F) :
    2^100 * log f.s.R * f.idx F ≤ 2 * f.p * (f.M \ F).card := by
  have h0 : 0 < (f.s.B f.p : ℝ) := Nat.cast_pos.mpr (f.s.base_pos f.pos)
  have h1 : (f.s.B f.p : ℝ) ≤ (f.M \ F).card := by
    exact_mod_cast (Nat.le_mul_of_pos_right _ hg).trans (f.strong F)
  have h2 := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one
    (div_nonneg (Nat.cast_nonneg (α := ℝ) (f.M \ F).card) h0.le)) h0
  rw [add_mul,div_mul_cancel₀ _ h0.ne',one_mul] at h2
  have h3 : (f.s.B f.p : ℝ)*f.idx F ≤ 2*(f.M \ F).card := by unfold idx; linarith
  apply (mul_le_mul_of_nonneg_right (f.s.base_low f.pos) (Nat.cast_nonneg (α := ℝ) (f.idx F))).trans
  rw [mul_assoc,show 2*f.p*((f.M \ F).card : ℝ) = f.p*(2*(f.M \ F).card) by ring]
  exact mul_le_mul_of_nonneg_left h3 f.pos.le
variable {z : ℝ} {K : Finset α → Prop} {u : Law (Finset α)}
lemma flat_few (he : Exposure f.p z f.M u K) {F : Finset α} (hg : 0 < f.r.gap F) :
    u.mass (fun X => K X ∧ ((X \ F).card : ℝ) ≤ f.s.L * f.r.gap F) ≤
      exp (-(4096:ℝ) * f.idx F * log f.s.R) := by
  apply le_trans _ ((he.few f.pos f.cap (show f.M \ F ⊆ f.M from sdiff_subset)
    (f.s.L * f.r.gap F)).trans (exp_le_exp.mpr ?_))
  · exact u.mono fun X hx => ⟨hx.1,(Nat.cast_le.mpr
      (card_le_card (by grind : (f.M \ F) ∩ X ⊆ X \ F))).trans hx.2⟩
  have h := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (f.idx_gap F) :
    (f.r.gap F:ℝ) ≤ f.idx F) f.s.posL.le
  rw [f.s.realL] at h ⊢
  have := f.idx_down hg
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (f.idx F)) f.s.logpos.le]
def bucket (i : ℕ) := grp (fun F => f.r.Flat F ∧ 0 < f.r.gap F ∧ f.idx F = i)
def sparseAt (F X : Finset α) := f.r.Trace X F ∧
    ((X \ F).card : ℝ) ≤ f.s.L * f.r.gap F
lemma label_cost (he : Exposure f.p z f.M u K) {i : ℕ} {F Q : Finset α}
    (hQ : f.r.gap Q ≤ 2*i) (hf : F ∈ f.bucket i) (hq : Q ⊆ F) :
    u.mass (fun X => K X ∧ f.sparseAt F X) ≤
    ∑ T ∈ (f.M.powerset.filter (fun T => T.card ≤ 2*i)).filter
      (fun T => f.r.cl (Q ∪ T) = F), (pick z)^T.card * exp (-4096 * i * log f.s.R) := by
  have h := (mem_grp.mp hf)
  let P := fun X => K X ∧ (((X \ F).card : ℝ) ≤ f.s.L * f.r.gap F)
  have hp : Down P := fun _ _ hxy hx => ⟨he.down hxy hx.1,
    (Nat.cast_le.mpr (card_le_card (sdiff_subset_sdiff hxy Subset.rfl))).trans hx.2⟩
  let I := (f.M.powerset.filter (fun T => T.card ≤ 2*i)).filter (fun T => f.r.cl (Q ∪ T) = F)
  apply le_trans (u.unions I (fun T X => T ⊆ X ∧ P X) ?_)
  · refine sum_le_sum fun T _ => (he.bal.drop T hp).trans
      (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (pick_nn _) _))
    simpa [P,h.2.2] using f.flat_few he h.2.1
  intro X hx
  obtain ⟨T,ht,hc,heq⟩ := Rank.label (hx.2.1.restrict f.support) hq
  have hh := ht.trans inter_subset_left
  exact ⟨T,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
    (hh.trans inter_subset_right),hc.trans hQ⟩,heq⟩,hh.trans inter_subset_left,hx.1,hx.2.2⟩
end FieldData

end
end LegalLinks

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
open scoped Classical
noncomputable section

open Real
namespace FieldData
variable (f : FieldData α) {z : ℝ} {K : Finset α → Prop} {u : Law (Finset α)}
lemma bucket_cost (he : Exposure f.p z f.M u K) {i : ℕ} (hi : 0 < i) :
    ∑ F ∈ f.bucket i, u.mass (fun X => K X ∧ f.sparseAt F X) ≤
      exp (-4050 * i * log f.s.R) := by
  apply le_trans (f.s.flag_bound f.room f.strong.dense
    (Nat.cast_pos.mpr (f.s.base_pos f.pos)) hi (f.bucket i)
    (fun F => u.mass (fun X => K X ∧ f.sparseAt F X)) (fun _ => u.pos _)
    (by
      intro F hf
      obtain ⟨a,_,h⟩ := mem_grp.mp hf
      exact ⟨a,by rw [← h]; exact f.idx_up F⟩)
    (pick_nn z) ((mul_le_mul_of_nonneg_left he.top (Nat.cast_nonneg _)).trans
      (f.light.trans (f.s.powers (by decide : 8 ≤ 20))))
    (b := exp (-4096*i*log f.s.R)) (exp_pos _).le
    (fun Q hq F hf hh => f.label_cost he hq hf hh))
  rw [← f.s.exp_form,← exp_add,exp_le_exp]
  push_cast
  linarith
lemma rare_bound (he : Exposure f.p z f.M u K) {m : ℕ} (hm : 0 < m) :
    f.s.R^(1024*m) * u.mass (fun X => K X ∧ f.r.Rare f.s.L m X) ≤ 1 := by
  let I := (univ.image f.idx).filter (fun i => m ≤ i)
  let Q := fun i X => K X ∧ ∃ F ∈ f.bucket i, f.sparseAt F X
  have h : u.mass (fun X => K X ∧ f.r.Rare f.s.L m X) ≤ ∑ i ∈ I, u.mass (Q i) := by
    apply u.unions
    intro X hx
    obtain ⟨hK,F,ht,hg,hc⟩ := hx
    exact ⟨f.idx F,mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),hg.trans (f.idx_gap F)⟩,
      hK,F,mem_grp.mpr ⟨ht.flat,hm.trans_le hg,rfl⟩,ht,hc⟩
  apply (mul_le_mul_of_nonneg_left h (f.s.rp _).le).trans
  rw [mul_sum]
  have hi : ∀ i ∈ I, 1 ≤ i := fun i h => hm.trans_le (mem_filter.mp h).2
  apply le_trans (b := ∑ i ∈ I, (1/2:ℝ)^i)
  · apply sum_le_sum
    intro i hI
    have hx := u.unions (P := Q i) (f.bucket i)
      (fun F X => K X ∧ f.sparseAt F X)
      (by rintro X ⟨hK,F,hF,h⟩; exact ⟨F,hF,hK,h⟩)
    apply (mul_le_mul_of_nonneg_left (hx.trans (f.bucket_cost he (hi i hI)))
      (f.s.rp (1024*m)).le).trans
    have hl : exp (-1) ≤ (1/2:ℝ) := by
      rw [exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [exp_one_gt_d9])
    apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le hl i)
    rw [← f.s.exp_form,← exp_add,← exp_nat_mul,exp_le_exp]
    push_cast
    have hle : (m:ℝ) ≤ i := Nat.cast_le.mpr (mem_filter.mp hI).2
    linarith [mul_le_mul_of_nonneg_right hle f.s.logpos.le,
      mul_le_mul_of_nonneg_left f.s.logs.le (Nat.cast_nonneg (α := ℝ) i), Nat.cast_nonneg (α := ℝ) i]
  · exact (sum_geom_after I hi (by norm_num : (0:ℝ) ≤ 1/2) le_rfl).trans (by norm_num)
lemma not_full (he : Exposure f.p z f.M u K) :
    u.mass (fun X => K X ∧ ¬f.r.Full X) ≤ 1/4 := by
  have h := f.rare_bound he (m := 1) (by decide)
  have a : u.mass (fun X => K X ∧ ¬f.r.Full X) ≤ u.mass
      (fun X => K X ∧ f.r.Rare f.s.L 1 X) := by
    refine u.mono (fun X hx => ⟨hx.1,?_⟩)
    have hg : 1 ≤ f.r.gap X := Nat.pos_of_ne_zero (mt Rank.gap_zero.mp hx.2)
    apply f.r.rare_of_cut f.s.posL.le hg
    simp
    exact mul_nonneg f.s.posL.le (Nat.cast_nonneg _)
  have hb : (4:ℝ) ≤ f.s.R^(1024*1) := by
    exact le_trans (show 4 ≤ f.s.R^1 by rw [pow_one]; linarith [f.s.large]) (f.s.powers (by decide))
  apply a.trans
  linarith [mul_le_mul_of_nonneg_right hb
    (u.pos (fun X => K X ∧ f.r.Rare f.s.L 1 X))]
end FieldData

end
end LegalLinks
