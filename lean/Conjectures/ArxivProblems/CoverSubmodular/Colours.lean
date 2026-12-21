import Conjectures.ArxivProblems.CoverSubmodular.Labels

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
open scoped Classical
noncomputable section

open Real
def Rank.cuts (r : Rank α) (X : Finset α) := grp (fun F => r.Trace X F ∧ 0 < r.gap F)
namespace Scale
variable {s : Scale} {r : Rank α} {D : ℝ} {X M : Finset α}
lemma paid (s : Scale) {k : ℕ} (h : s.d ≤ k) :
    exp ((k:ℝ)/32768) * exp (-(k:ℝ)/8192) ≤ (s.R^100)⁻¹ := by
  rw [← s.exp_form,← exp_neg,← exp_add,exp_le_exp]
  unfold d at h
  push_cast
  linarith [s.logpos]
set_option maxRecDepth 4096 in
lemma tiny (s : Scale) :
    (s.R^20+1) * (s.R^100)⁻¹ ≤ (1:ℝ)/4096 := by
  rw [← div_eq_mul_inv,div_le_div_iff₀ (s.rp 100) (by norm_num)]
  rw [one_mul]
  apply le_trans _ (s.powers (by decide : 21 ≤ 100))
  rw [pow_succ s.R 20]
  linarith [s.ge 20,mul_le_mul_of_nonneg_left s.large (s.rp 20).le]
lemma cut_budget (hr : s.Room r) (hs : r.supp ⊆ M) (hx : r.Dense D X)
    (hd : s.d ≤ D) (hc : ((X ∩ M).card : ℝ) ≤ s.R^20) :
    ∑ F ∈ r.cuts X, exp (-((X \ F).card : ℝ)/8192) ≤ (1:ℝ)/4096 := by
  let I := range ((X ∩ M).card+1)
  have he : (∑ F ∈ r.cuts X, exp (-((X \ F).card : ℝ)/8192)) =
      ∑ k ∈ I, ∑ F ∈ r.traces X k, exp (-(k:ℝ)/8192) := by
    have ha : ∀ F ∈ r.cuts X, (X \ F).card ∈ I := by
      intro F hf
      have ht := (mem_grp.mp hf).1
      rw [← ht.flat.sdiff_eq (X := X) hs]
      exact mem_range.mpr (Nat.lt_succ_of_le (card_le_card sdiff_subset))
    rw [← sum_fiberwise_of_maps_to ha]
    refine sum_congr rfl fun k _ => ?_
    have h' : (r.cuts X).filter (fun F => (X \ F).card = k) = r.traces X k := by
      ext F
      simp [Rank.cuts,Rank.traces,and_assoc]
    rw [h']
    exact sum_congr rfl fun F hF => by rw [(mem_grp.mp hF).2.2]
  rw [he]
  apply le_trans (b := ∑ _k ∈ I, (s.R^100)⁻¹)
  · refine sum_le_sum fun k hk => ?_
    by_cases hn : (r.traces X k).Nonempty
    · obtain ⟨F,hf⟩ := hn
      obtain ⟨ht,hg,he⟩ := mem_grp.mp hf
      have h : s.d ≤ k := by
        rw [← he]
        exact (hd.trans (le_mul_of_one_le_right (s.dpos.le.trans hd)
          (show (1:ℝ) ≤ r.gap F by exact_mod_cast hg))).trans (hx F ht.flat)
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (trace_bound hr hs hx hd hc k)
        (exp_pos _).le).trans (s.paid h)
    · rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
      exact inv_nonneg.mpr (s.rp _).le
  · simp only [I,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    exact (mul_le_mul_of_nonneg_right (add_le_add_left hc _)
      (inv_nonneg.mpr (s.rp _).le)).trans s.tiny
end Scale

end
end LegalLinks

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
open scoped Classical
noncomputable section

open Real
variable {β : Type} [Fintype β] [DecidableEq β]
def uniform (ι : Type) [Fintype ι] : Law ι :=
  ⟨fun _ => (Fintype.card ι : ℝ)⁻¹, fun _ => by positivity⟩
lemma uniform_mass {ι : Type} [Fintype ι] (P : ι → Prop) :
    (uniform ι).mass P = (grp P).card / (Fintype.card ι : ℝ) := by
  simp [Law.mass,uniform,nsmul_eq_mul,div_eq_mul_inv]
lemma uniform_prob (ι : Type) [Fintype ι] [Nonempty ι] : (uniform ι).prob = 1 := by
  simp [Law.prob,uniform,nsmul_eq_mul,Fintype.card_ne_zero]
lemma uniform_prod (f : α → β → ℝ) :
    (uniform (α → β)).avg (fun χ => ∏ x, f x (χ x)) =
      ∏ x, (uniform β).avg (f x) := by
  simp only [Law.avg,uniform]
  rw [Fintype.prod_sum (fun x i => (Fintype.card β : ℝ)⁻¹ * f x i)]
  exact sum_congr rfl fun χ _ => by simp [Fintype.card_fun,prod_mul_distrib]
def part (X : Finset α) (χ : α → β) (i : β) := X.filter fun x => χ x = i
@[simp] lemma mem_part {X : Finset α} {x : α} {χ : α → β} {i : β} :
    x ∈ part X χ i ↔ x ∈ X ∧ χ x = i := mem_filter
lemma part_mono {X Y : Finset α} (h : X ⊆ Y) (χ : α → β) (i : β) :
    part X χ i ⊆ part Y χ i := filter_subset_filter _ h
lemma cell_moment [Nonempty β] (X : Finset α) (i : β) :
    (uniform (α → β)).avg (fun χ => exp (-(part X χ i).card : ℝ)) =
      (1 - (1-exp (-1))/(Fintype.card β : ℝ))^X.card := by
  let f := fun x j => if x ∈ X then (if j = i then exp (-1) else 1) else 1
  have h1 (χ : α → β) : exp (-(part X χ i).card : ℝ) = ∏ x, f x (χ x) := by
    have e : ∀ x, f x (χ x) = if x ∈ part X χ i then exp (-1) else 1 := by
      intro x
      simp only [f,mem_part]
      split_ifs <;> grind
    simp_rw [e]
    rw [prod_ite_mem,univ_inter,prod_const,← exp_nat_mul]
    congr 1
    ring
  have h2 (x : α) : (uniform β).avg (f x) =
      if x ∈ X then 1 - (1-exp (-1))/(Fintype.card β : ℝ) else 1 := by
    have hq := uniform_prob β
    unfold Law.prob at hq
    by_cases hx : x ∈ X
    · have h : ∀ j, f x j = 1 - (if j = i then 1-exp (-1) else 0) := by
        intro j
        by_cases hj : j = i <;> simp [hj,hx,f]
      simp only [Law.avg,h,mul_sub,mul_one,mul_ite,mul_zero,sum_sub_distrib,hq,if_pos hx]
      simp [uniform,div_eq_mul_inv,mul_comm,mul_sub]
    · simpa [f,hx,Law.avg] using hq
  simp_rw [h1]
  rw [uniform_prod f]
  simp_rw [h2]
  rw [prod_ite_mem,univ_inter,prod_const]
lemma colour_tail [Nonempty β] (hβ : Fintype.card β = 1024) (X : Finset α) (i : β) :
    (uniform (α → β)).mass (fun χ => ((part X χ i).card:ℝ) < (X.card:ℝ)/4096) ≤
      exp (-(X.card:ℝ)/8192) := by
  let U := uniform (α → β)
  let b := (X.card:ℝ)/4096
  have h : exp (-b) * U.mass (fun χ => ((part X χ i).card:ℝ) < b) ≤
      U.avg (fun χ => exp (-(part X χ i).card:ℝ)) := by
    rw [Law.mass_ite,mul_sum]
    apply sum_le_sum
    intro χ _
    dsimp
    split
    · next ht =>
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg ht.le)) (U.nn _)
    · rw [mul_zero]
      exact mul_nonneg (U.nn _) (exp_pos _).le
  unfold U at h
  rw [cell_moment,hβ] at h
  apply le_of_mul_le_mul_left _ (exp_pos (-b))
  apply h.trans
  rw [← exp_add]
  have hq : exp (-1) ≤ 1/2 := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [exp_one_gt_d9])
  norm_num
  apply le_trans (pow_le_pow_left₀ (by linarith [exp_pos (-1)])
    (show 1 - (1-exp (-1))/1024 ≤ exp (-1/2048) by linarith [add_one_le_exp (-1/2048)]) X.card)
  rw [← exp_nat_mul,exp_le_exp]
  unfold b
  linarith [Nat.cast_nonneg (α := ℝ) X.card]

end
end LegalLinks

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
open scoped Classical
noncomputable section

open Real
variable {β : Type} [Fintype β] [DecidableEq β] [Nonempty β] {s : Scale}
    {M X : Finset α} {r : Rank α}
lemma cell_success (hβ : Fintype.card β = 1024)
    (hr : s.Room r) (hs : r.supp ⊆ M) (hx : r.Dense s.L X)
    (hc : ((X ∩ M).card : ℝ) ≤ s.R^20) (i : β) :
    (uniform (α → β)).mass (fun χ => ¬ r.Dense s.L₁ (part X χ i)) ≤ 1/4096 := by
  let P := fun (F : Finset α) (χ : α → β) =>
    ((part (X \ F) χ i).card : ℝ) < ((X \ F).card : ℝ)/4096
  apply le_trans ((uniform (α → β)).unions (r.cuts X) P ?_)
  · exact (sum_le_sum (fun F _ => colour_tail hβ (X \ F) i)).trans
      (Scale.cut_budget hr hs hx (s.dL.trans s.Ltop) hc)
  intro χ hn
  obtain ⟨F,hf,hg,hc⟩ := r.not_dense hn
  let G := r.cl (X ∩ F)
  have ht : r.Trace X G := r.trace_shrink X F
  have hg' : 0 < r.gap G := hg.trans_le (by
    rw [show G = _ from rfl,r.gap_cl]
    exact r.gap_anti inter_subset_right)
  refine ⟨G,mem_grp.mpr ⟨ht,hg'⟩,?_⟩
  have hd := hx F hf
  have h1 : 4096 * (s.L₁ * r.gap F) ≤ s.L * r.gap F := by
    unfold Scale.L
    linarith [mul_nonneg s.lpos.le (Nat.cast_nonneg (α := ℝ) (r.gap F))]
  unfold P G
  rw [hf.cl_sub_wit,show part (X \ F) χ i = part X χ i \ F by ext; simp; tauto]
  linarith
lemma colour_success (hβ : Fintype.card β = 1024)
    (hr : s.Room r) (hs : r.supp ⊆ M) (hx : r.Dense s.L X)
    (hc : ((X ∩ M).card : ℝ) ≤ s.R^20) :
    1/2 ≤ (uniform (α → β)).mass (fun χ => ∀ i, r.Dense s.L₁ (part X χ i)) := by
  let U := uniform (α → β)
  let P := fun (χ : α → β) => ∀ i, r.Dense s.L₁ (part X χ i)
  have h := U.unions (P := fun χ => ¬P χ) univ
    (fun i χ => ¬r.Dense s.L₁ (part X χ i))
    (by intro χ h; obtain ⟨i,h⟩ := not_forall.mp h; exact ⟨i,mem_univ _,h⟩)
  have hb := h.trans (sum_le_sum (s := univ) (fun i _ => cell_success hβ hr hs hx hc i))
  rw [U.compl,sum_const,card_univ,hβ,nsmul_eq_mul] at hb
  change 1/2 ≤ U.mass P
  have hv : U.prob = 1 := uniform_prob _
  norm_num at hb
  linarith
lemma fixed_colours (C : Finset α) (φ : α → β) :
    (uniform (α → β)).mass (fun χ => ∀ x ∈ C, χ x = φ x) =
      ((Fintype.card β : ℝ)^C.card)⁻¹ := by
  let t := fun x => if x ∈ C then ({φ x} : Finset β) else univ
  have hc : grp (fun χ : α → β => ∀ x ∈ C, χ x = φ x) = Fintype.piFinset t := by
    ext χ
    rw [mem_grp,Fintype.mem_piFinset]
    constructor
    · intro h x
      by_cases hx : x ∈ C <;> simp [t,hx, h]
    · intro h x hx
      simpa [t,hx] using h x
  rw [uniform_mass,hc,Fintype.card_piFinset,Fintype.card_fun]
  have ht (x : α) : (t x).card = if x ∈ univ \ C then Fintype.card β else 1 := by
    by_cases hx : x ∈ C <;> simp [t,hx]
  simp_rw [ht]
  rw [prod_ite_mem,univ_inter,prod_const,card_sdiff_of_subset (subset_univ C),card_univ]
  push_cast
  have h : (Fintype.card β : ℝ) ≠ 0 := by positivity
  conv_rhs => rw [← one_div]
  rw [div_eq_div_iff (pow_ne_zero _ h) (pow_ne_zero _ h),← pow_add,
    Nat.sub_add_cancel (card_le_univ C),one_mul]

end
end LegalLinks

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
open scoped Classical
noncomputable section

variable {β : Type} [Fintype β] [DecidableEq β] [Nonempty β]
lemma part_union (C : Finset α) (χ : α → β) : univ.biUnion (part C χ) = C := by
  ext x
  simp
lemma part_size (C : Finset α) (χ : α → β) : (∑ i, (part C χ i).card) = C.card := by
  have h : (↑(univ : Finset β) : Set β).PairwiseDisjoint (part C χ) := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun x h1 h2 =>
      hij ((mem_part.mp h1).2.symm.trans (mem_part.mp h2).2)
  rw [← card_biUnion h,part_union]
lemma partition_pay (C : Finset α) {a : ℝ} (ha : 0 ≤ a)
    (g : β → Finset α → ℝ) (hg : ∀ i T, 0 ≤ g i T)
    (P : (α → β) → Prop)
    (hp : 1/2 ≤ (uniform (α → β)).mass P)
    (hv : ∀ χ, P χ → ∀ i, (a/Fintype.card β)^(part C χ i).card ≤ g i (part C χ i)) :
    1/2 * a^C.card ≤ ∑ q ∈ (univ : Finset (β → Finset α)).filter
      (fun q => univ.biUnion q = C), ∏ i, g i (q i) := by
  let T := (univ : Finset (β → Finset α)).filter (fun q => univ.biUnion q = C)
  let U := uniform (α → β)
  let H := fun (q : β → Finset α) χ => P χ ∧ part C χ = q
  have h := U.unions (P := P) T H (fun χ hχ =>
    ⟨part C χ,mem_filter.mpr ⟨mem_univ _,part_union _ _⟩,hχ,rfl⟩)
  apply (mul_le_mul_of_nonneg_right (hp.trans h) (pow_nonneg ha C.card)).trans
  rw [sum_mul]
  refine sum_le_sum ?_
  intro q hq
  by_cases hex : ∃ χ, H q χ
  · obtain ⟨χ,hχ,he⟩ := hex
    subst q
    have hh : U.mass (H (part C χ)) ≤ U.mass (fun ψ => ∀ x ∈ C, ψ x = χ x) := by
      apply U.mono
      intro ψ hψ x hx
      have hh : x ∈ part C ψ (χ x) := by rw [hψ.2]; simp [hx]
      exact (mem_part.mp hh).2
    unfold U at hh
    rw [fixed_colours] at hh
    apply (mul_le_mul_of_nonneg_right hh (pow_nonneg ha C.card)).trans
    rw [inv_mul_eq_div,← div_pow,← part_size C χ,← prod_pow_eq_pow_sum]
    exact prod_le_prod₀ (fun i _ => pow_nonneg (div_nonneg ha (Nat.cast_nonneg _)) _)
      (fun i _ => hv χ hχ i)
  · have h0 : U.mass (H q) = 0 := by
      have he : grp (H q) = ∅ := eq_empty_of_forall_notMem fun χ hχ => hex ⟨χ, mem_grp.mp hχ⟩
      rw [Law.mass, he,sum_empty]
    rw [h0,zero_mul]
    exact prod_nonneg fun _ _ => hg _ _
lemma partition_sum (B : Finset (Finset α)) {a : ℝ} (ha : 0 ≤ a)
    (g : β → Finset α → ℝ) (hg : ∀ i T, 0 ≤ g i T)
    (h : ∀ C ∈ B, ∃ P : (α → β) → Prop,
      1/2 ≤ (uniform (α → β)).mass P ∧
      ∀ χ, P χ → ∀ i, (a/Fintype.card β)^(part C χ i).card ≤ g i (part C χ i)) :
    1/2 * (∑ C ∈ B, a^C.card) ≤ ∏ i, ∑ T, g i T := by
  rw [mul_sum,Fintype.prod_sum]
  rw [← sum_fiberwise (univ : Finset (β → Finset α)) (fun q => univ.biUnion q)]
  refine le_trans (b := ∑ C ∈ B, ∑ q ∈ (univ : Finset (β → Finset α)).filter
      (fun q => univ.biUnion q = C), ∏ i, g i (q i)) ?_ ?_
  · apply sum_le_sum
    intro C hc
    obtain ⟨P,hp,hv⟩ := h C hc
    exact partition_pay C ha g hg P hp hv
  · exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => sum_nonneg fun _ _ => prod_nonneg fun _ _ => hg _ _)

end
end LegalLinks

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
open scoped Classical
noncomputable section

variable {β : Type} [Fintype β] [DecidableEq β] [Nonempty β]
lemma partition_one (o : β) (hβ : Fintype.card β = 1024)
    (B : Finset (Finset α)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a ≤ 256*b) (keep send : Finset α → Prop)
    (cost : (∑ T ∈ grp send, b^T.card) ≤ 1)
    (h : ∀ C ∈ B, ∃ P : (α → β) → Prop,
      1/2 ≤ (uniform (α → β)).mass P ∧
      ∀ χ, P χ → keep (part C χ o) ∧ ∀ i, send (part C χ i)) :
    1/2 * (∑ C ∈ B, a^C.card) ≤ ∑ T ∈ grp keep, (a/4)^T.card := by
  let g := fun i T => if i = o then
    (if keep T then (a/4)^T.card else 0) else (if send T then b^T.card else 0)
  have hg : ∀ i T, 0 ≤ g i T := by
    intro i T
    unfold g
    split_ifs <;> positivity
  have hh (i : β) (hi : i ≠ o) : ∑ T, g i T ≤ 1 := by
    simpa [grp,sum_filter,g,hi] using cost
  have ho : ∑ T, g o T = ∑ T ∈ grp keep, (a/4)^T.card := by simp [grp,sum_filter,g]
  apply (partition_sum B ha g hg ?_).trans
  · rw [← prod_erase_mul _ (fun i => ∑ T, g i T) (mem_univ o),ho]
    exact mul_le_of_le_one_left (sum_nonneg fun T _ => pow_nonneg (by positivity) _)
      (prod_le_one₀ (fun i _ => sum_nonneg fun T _ => hg i T)
        (fun i hi => hh i (mem_erase.mp hi).1))
  intro C hc
  obtain ⟨P,hp,hv⟩ := h C hc
  refine ⟨P,hp,?_⟩
  intro χ hχ i
  obtain ⟨hk,hs⟩ := hv χ hχ
  rw [hβ]
  by_cases hi : i = o
  · subst i
    simp only [g,ite_true,if_pos hk]
    exact pow_le_pow_left₀ (by positivity) (by norm_num; linarith) _
  · simp only [g,if_neg hi,if_pos (hs i)]
    exact pow_le_pow_left₀ (by positivity) (by norm_num; linarith) _

end
end LegalLinks
