import Mathlib

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]

/- No normalization or unit-increment hypothesis. In particular contracting
a set need not subtract an offset. -/
structure Rank (α : Type) [DecidableEq α] where
  val : Finset α → ℕ
  mono : ∀ {X Y}, X ⊆ Y → val X ≤ val Y
  subm : ∀ X Y, val (X ∪ Y) + val (X ∩ Y) ≤ val X + val Y

instance : CoeFun (Rank α) (fun _ => Finset α → ℕ) := ⟨Rank.val⟩

namespace Rank
variable (r : Rank α)
def gap (X : Finset α) := r univ - r X
def cl (X : Finset α) := univ.filter fun x => r (insert x X) = r X
def Flat (F : Finset α) := r.cl F = F
def Full (X : Finset α) := r X = r univ
def Dense (d : ℝ) (X : Finset α) := ∀ F, r.Flat F →
  d * r.gap F ≤ ((X \ F).card : ℝ)
def supp := univ \ r.cl ∅

variable {r} {X Y Z F G : Finset α} {x : α}
lemma le_top (r : Rank α) (X : Finset α) : r X ≤ r univ := r.mono (subset_univ X)
lemma le_gap (r : Rank α) (X : Finset α) : r.gap X ≤ r univ := Nat.sub_le _ _
lemma gap_add (r : Rank α) (X : Finset α) : r.gap X + r X = r univ :=
  Nat.sub_add_cancel (r.le_top X)
lemma gap_anti (r : Rank α) (h : X ⊆ Y) : r.gap Y ≤ r.gap X :=
  Nat.sub_le_sub_left (r.mono h) _
lemma gap_zero : r.gap X = 0 ↔ r.Full X := by
  unfold Full
  have := r.gap_add X
  omega
lemma Full.mono (h : r.Full X) (hX : X ⊆ Y) : r.Full Y :=
  le_antisymm (r.le_top Y) (h ▸ r.mono hX : r univ ≤ r Y)
lemma gap_inter (r : Rank α) (X Y : Finset α) :
    r.gap X + r.gap Y ≤ r.gap (X ∩ Y) + r.gap (X ∪ Y) := by
  have := r.subm X Y
  have a := r.gap_add X
  have b := r.gap_add Y
  have c := r.gap_add (X ∪ Y)
  have d := r.gap_add (X ∩ Y)
  omega
lemma mem_cl : x ∈ r.cl X ↔ r (insert x X) = r X := by simp [cl]
lemma subset_cl (r : Rank α) (X : Finset α) : X ⊆ r.cl X :=
  fun x hx => mem_cl.mpr (by rw [insert_eq_of_mem hx])
lemma union_le (r : Rank α) (h : X ⊆ Y) (Z : Finset α) :
    r (Y ∪ Z) + r X ≤ r Y + r (X ∪ Z) := by
  have a := r.subm Y (X ∪ Z)
  rw [← union_assoc, union_eq_left.mpr h] at a
  exact (Nat.add_le_add_left (r.mono (subset_inter h subset_union_left)) _).trans a
lemma cl_mono (r : Rank α) (h : X ⊆ Y) : r.cl X ⊆ r.cl Y := by
  intro x hx
  apply mem_cl.mpr
  have a := r.union_le h {x}
  rw [union_singleton, union_singleton, mem_cl.mp hx] at a
  exact le_antisymm (Nat.le_of_add_le_add_right a) (r.mono (subset_insert ..))
lemma val_eq (r : Rank α) (h : X ⊆ Y) (hc : Y ⊆ r.cl X) : r Y = r X := by
  suffices ∀ Z ⊆ r.cl X, r (Z ∪ X) = r X by
    simpa [union_eq_left.mpr h] using this Y hc
  intro Z
  induction Z using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    intro hs
    obtain ⟨a,b⟩ := insert_subset_iff.mp hs
    rw [insert_union, mem_cl.mp (r.cl_mono (subset_union_right (s₁ := s)) a), ih b]
@[simp] lemma val_cl (r : Rank α) (X : Finset α) : r (r.cl X) = r X :=
  r.val_eq (r.subset_cl X) Subset.rfl
@[simp] lemma gap_cl (r : Rank α) (X : Finset α) : r.gap (r.cl X) = r.gap X := by
  simp [gap]
lemma cl_eq_of_val (r : Rank α) (h : X ⊆ Y) (he : r Y = r X) : r.cl Y = r.cl X := by
  apply Subset.antisymm _ (r.cl_mono h)
  intro x hx
  exact mem_cl.mpr (le_antisymm ((r.mono (insert_subset_insert x h)).trans
    ((mem_cl.mp hx).trans he).le) (r.mono (subset_insert ..)))
@[simp] lemma cl_cl (r : Rank α) (X : Finset α) : r.cl (r.cl X) = r.cl X :=
  r.cl_eq_of_val (r.subset_cl X) (r.val_cl X)
lemma flat_cl (r : Rank α) (X : Finset α) : r.Flat (r.cl X) := r.cl_cl X
lemma Flat.cl_sub (h : r.Flat F) (hs : X ⊆ F) : r.cl X ⊆ F :=
  (r.cl_mono hs).trans (le_of_eq h)
lemma Flat.inter (hf : r.Flat F) (hg : r.Flat G) : r.Flat (F ∩ G) :=
  Subset.antisymm (subset_inter (hf.cl_sub inter_subset_left) (hg.cl_sub inter_subset_right))
    (r.subset_cl _)
lemma Flat.outside (h : r.Flat F) : univ \ F ⊆ r.supp :=
  sdiff_subset_sdiff (Subset.rfl) (h.cl_sub (empty_subset _))
lemma Full.cl_eq (h : r.Full X) : r.cl X = univ := by
  rw [← r.cl_eq_of_val (subset_univ X) (Eq.symm h)]
  exact Subset.antisymm (subset_univ _) (r.subset_cl _)
lemma cl_full (r : Rank α) (X : Finset α) : r.cl X = univ ↔ r.Full X :=
  ⟨fun h => by unfold Full; simpa [h] using (r.val_cl X).symm, Full.cl_eq⟩
end Rank

end LegalLinks

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]

namespace Rank
variable (r : Rank α) {X Y Z F G T : Finset α} {x : α}

def contract (T : Finset α) : Rank α where
  val X := r (X ∪ T)
  mono h := r.mono (union_subset_union h Subset.rfl)
  subm X Y := by
    have h := r.subm (X ∪ T) (Y ∪ T)
    rw [← inter_union_distrib_right, union_union_union_comm X T Y T, union_idempotent] at h
    exact h
def restrict (T : Finset α) : Rank α where
  val X := r (X ∩ T)
  mono h := r.mono (inter_subset_inter h Subset.rfl)
  subm X Y := by
    have h := r.subm (X ∩ T) (Y ∩ T)
    rw [← union_inter_distrib_right, inter_inter_inter_comm X T Y T, inter_self] at h
    exact h
@[simp] lemma contract_eval (T X : Finset α) : r.contract T X = r (X ∪ T) := rfl
@[simp] lemma restrict_eval (T X : Finset α) : r.restrict T X = r (X ∩ T) := rfl
@[simp] lemma contract_empty : r.contract ∅ = r := by
  cases r
  simp [contract]
@[simp] lemma contract_gap (T X : Finset α) : (r.contract T).gap X = r.gap (X ∪ T) := by
  simp [gap]
@[simp] lemma contract_cl (T X : Finset α) : (r.contract T).cl X = r.cl (X ∪ T) := by
  ext x
  simp [mem_cl]
@[simp] lemma contract_full (T X : Finset α) : (r.contract T).Full X ↔ r.Full (X ∪ T) := by
  simp [Full]
lemma contract_flat (T F : Finset α) :
    (r.contract T).Flat F ↔ r.Flat F ∧ T ⊆ F := by
  unfold Flat
  rw [contract_cl]
  constructor
  · intro h
    have hs := r.subset_cl (F ∪ T)
    rw [h] at hs
    have hT := (show T ⊆ F ∪ T from subset_union_right).trans hs
    exact ⟨by rwa [union_eq_left.mpr hT] at h,hT⟩
  · rintro ⟨h,hT⟩
    rwa [union_eq_left.mpr hT]
lemma contract_supp (T : Finset α) : (r.contract T).supp ⊆ r.supp := by
  unfold supp
  rw [contract_cl]
  exact sdiff_subset_sdiff Subset.rfl (r.cl_mono (empty_subset _))
lemma restrict_supp (T : Finset α) : (r.restrict T).supp ⊆ T := by
  intro x hx
  by_contra hn
  exact (mem_sdiff.mp hx).2 (mem_cl.mpr (by simp [hn]))
lemma cl_union (X Y : Finset α) : r.cl (r.cl X ∪ Y) = r.cl (X ∪ Y) := by
  refine r.cl_eq_of_val (union_subset_union (r.subset_cl X) Subset.rfl) ?_
  exact r.val_eq (union_subset_union (r.subset_cl X) Subset.rfl)
    (union_subset (r.cl_mono subset_union_left) (subset_union_right.trans (r.subset_cl _)))
lemma val_union_cl (X Y : Finset α) : r (r.cl X ∪ Y) = r (X ∪ Y) := by
  rw [← r.val_cl (r.cl X ∪ Y),cl_union,val_cl]
lemma val_inter_supp (X : Finset α) : r (X ∩ r.supp) = r X := by
  apply Eq.symm
  refine r.val_eq inter_subset_left ?_
  intro x hx
  by_cases h : x ∈ r.supp
  · exact r.subset_cl _ (mem_inter.mpr ⟨hx,h⟩)
  · exact r.cl_mono (empty_subset _) (by simpa [supp] using h)
lemma cl_inter_supp (X : Finset α) : r.cl (X ∩ r.supp) = r.cl X :=
  (r.cl_eq_of_val inter_subset_left (r.val_inter_supp X).symm).symm
lemma gain (h : x ∉ r.cl X) : r X < r (insert x X) :=
  lt_of_le_of_ne (r.mono (subset_insert x X)) (Ne.symm (mt mem_cl.mpr h))
lemma Dense.full {r : Rank α} {d : ℝ} (h : r.Dense d X) (hd : 0 < d) : r.Full X := by
  have a := h _ (r.flat_cl X)
  rw [gap_cl,sdiff_eq_empty_iff_subset.mpr (r.subset_cl X),card_empty,Nat.cast_zero] at a
  by_contra hn
  have hp : 0 < r.gap X := Nat.pos_of_ne_zero (mt gap_zero.mp hn)
  exact (mul_pos hd (by exact_mod_cast hp)).not_ge a
lemma Dense.mono {r : Rank α} {d e : ℝ} (h : r.Dense d X) (he : e ≤ d) (hs : X ⊆ Y) :
    r.Dense e Y := by
  intro F hf
  exact (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)).trans
    ((h F hf).trans (Nat.cast_le.mpr (card_le_card (sdiff_subset_sdiff hs Subset.rfl))))

end Rank

end LegalLinks

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]

namespace Rank
variable (r : Rank α) {X Y Z F G T : Finset α} {x : α}

def Gen (E : Finset α) := r.Full E ∧ ∀ T ⊂ E, r T < r univ
lemma compress (X Y : Finset α) :
    ∃ T ⊆ Y, T.card ≤ r (X ∪ Y) - r X ∧ r.cl (X ∪ T) = r.cl (X ∪ Y) := by
  by_cases hs : Y ⊆ r.cl X
  · refine ⟨∅,empty_subset _,by simp,?_⟩
    have he := r.val_eq (show X ⊆ X ∪ Y from subset_union_left)
      (union_subset (r.subset_cl _) hs)
    simpa using (r.cl_eq_of_val subset_union_left he).symm
  · obtain ⟨x,hx,hxc⟩ := not_subset.mp hs
    have hlt := r.gain hxc
    have he : insert x X ∪ Y = X ∪ Y := by
      rw [insert_union, insert_eq_of_mem (mem_union_right X hx)]
    obtain ⟨T,hT,ht,hcl⟩ := compress (insert x X) Y
    rw [he] at ht hcl
    refine ⟨insert x T,insert_subset hx hT,?_,?_⟩
    · have h1 := r.mono (show insert x X ⊆ X ∪ Y from
        insert_subset (mem_union_right _ hx) subset_union_left)
      have h2 := card_insert_le x T
      omega
    · rwa [union_insert,← insert_union]
termination_by r univ - r X
decreasing_by have := r.le_top (insert x X); omega
lemma Full.extract {r : Rank α} (hx : r.Full X) : ∃ E ⊆ X, r.Gen E := by
  classical
  let B := X.powerset.filter r.Full
  have hm : X ∈ B := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hx⟩
  obtain ⟨E,he,hmin⟩ := exists_min_image B card ⟨_,hm⟩
  obtain ⟨he',hf⟩ := mem_filter.mp he
  have hs := mem_powerset.mp he'
  refine ⟨E,hs,hf,fun T ht => lt_of_le_of_ne (r.le_top _) ?_⟩
  intro h
  exact (card_lt_card ht).not_ge (hmin T (mem_filter.mpr
    ⟨mem_powerset.mpr (ht.1.trans hs),h⟩))
lemma Gen.sub {r : Rank α} (h : r.Gen X) (hy : Y ⊆ X) (hf : r.Full Y) : X = Y :=
  Subset.antisymm (by
    by_contra hn
    exact (h.2 Y ⟨hy,hn⟩).ne hf) hy
lemma Gen.card_le {r : Rank α} (h : r.Gen X) : X.card ≤ r.gap ∅ := by
  obtain ⟨T,hT,ht,hcl⟩ := r.compress ∅ X
  rw [empty_union,empty_union,h.1.cl_eq] at hcl
  rw [empty_union,show r X = r univ from h.1] at ht
  have e := h.sub hT ((r.cl_full T).mp hcl)
  rwa [e]
lemma Gen.supp {r : Rank α} (h : r.Gen X) : X ⊆ r.supp := by
  have he := h.sub (show X ∩ r.supp ⊆ X from inter_subset_left)
    (show r.Full (X ∩ r.supp) from (r.val_inter_supp X).trans h.1)
  exact he.symm ▸ (inter_subset_right : X ∩ r.supp ⊆ r.supp)
lemma Full.complete {r : Rank α} (h : r.Full X) (F : Finset α) :
    ∃ W ⊆ X \ F, W.card ≤ r.gap F ∧ r.Full (F ∪ W) := by
  have hfull := h.mono (show X ⊆ F ∪ X \ F from by grind)
  obtain ⟨W,hw,hc,hcl⟩ := r.compress F (X \ F)
  rw [show r (F ∪ X \ F) = r univ from hfull] at hc
  exact ⟨W,hw,hc,(r.cl_full _).mp (hcl.trans hfull.cl_eq)⟩
lemma Gen.combine {r : Rank α} (hY : (r.contract X).Gen Y) (hZ : ((r.contract Y).restrict X).Gen Z) :
    r.Gen (Y ∪ Z) := by
  have hs : Z ⊆ X := hZ.supp.trans ((r.contract Y).restrict_supp X)
  have htop : r (X ∪ Y) = r univ := by
    rw [union_comm]
    exact (r.contract_full X Y).mp hY.1
  have hf := hZ.1
  simp only [Full,restrict_eval,contract_eval,univ_inter,inter_eq_left.mpr hs,htop] at hf
  refine ⟨by rwa [Full,union_comm],fun T ht => lt_of_le_of_ne (r.le_top _) ?_⟩
  intro he
  have hy := hY.sub (inter_subset_right (s₁ := T)) ((r.contract_full X _).mpr
    (Full.mono (show r.Full T from he) (by grind)))
  have hz := hZ.sub (inter_subset_right (s₁ := T)) (by
    rw [Full,restrict_eval,restrict_eval,univ_inter,contract_eval,contract_eval,htop,
      inter_eq_left.mpr (inter_subset_right.trans hs)]
    exact Full.mono (show r.Full T from he) (by grind))
  exact ht.2 (union_subset (hy.symm ▸ inter_subset_left) (hz.symm ▸ inter_subset_left))

end Rank

end LegalLinks

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]

namespace Rank
variable (r : Rank α) {X Y Z F G T : Finset α} {x : α}

def Strong (B : ℕ) (S : Finset α) := ∀ Z : Finset α, B * r.gap Z ≤ (S \ Z).card
def Thin (B : ℕ) (M : Finset α) := ∀ Z : Finset α,
  B * r ∅ + (M ∩ Z).card ≤ B * r Z
noncomputable def Used := by
  classical
  exact univ.filter (fun x => ∃ E ∈ univ.powerset, r.Gen E ∧ x ∈ E)
  -- The decidable predicate for this definition is supplied classically.

variable {B : ℕ} {M S : Finset α}
lemma Strong.mono {r : Rank α} (h : r.Strong B M) (hm : M ⊆ S) : r.Strong B S :=
  fun Z => (h Z).trans (card_le_card (sdiff_subset_sdiff hm Subset.rfl))
lemma Strong.full {r : Rank α} (h : r.Strong B M) (hb : 0 < B) : r.Full M := by
  have hh := h M
  have hj : B * r.gap M = 0 := by simpa using hh
  exact gap_zero.mp ((mul_eq_zero.mp hj).resolve_left hb.ne')
lemma Strong.contract {r : Rank α} (h : r.Strong B M) (T : Finset α) :
    (r.contract T).Strong B M := by
  intro Z
  rw [contract_gap]
  exact (h (Z ∪ T)).trans (card_le_card (sdiff_subset_sdiff Subset.rfl subset_union_left))
lemma Strong.restrict {r : Rank α} (h : r.Strong B M) (hb : 0 < B) :
    (r.restrict M).Strong B M := by
  intro Z
  rw [gap,restrict_eval,univ_inter,restrict_eval,show r M = r univ from h.full hb]
  have hh := h (Z ∩ M)
  rw [show M \ (Z ∩ M) = M \ Z by ext; simp] at hh
  exact hh
lemma Strong.dense {r : Rank α} (h : r.Strong B M) :
    r.Dense B M := by
  intro F _
  exact_mod_cast h F
lemma Strong.down {r : Rank α} (h : r.Strong B M) (T : Finset α) :
    (r.contract T).Strong B (M \ T) := by
  intro Z
  rw [contract_gap,sdiff_sdiff_left,union_comm T]
  exact h _
lemma Strong.active {r : Rank α} (h : r.Strong B M) :
    r.Strong B (M ∩ r.supp) := by
  intro Z
  have hh := h (r.cl Z)
  rw [gap_cl] at hh
  refine hh.trans (card_le_card ?_)
  intro x hx
  obtain ⟨hm,hc⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hm,mem_sdiff.mpr ⟨mem_univ _,
    fun hx => hc (r.cl_mono (empty_subset _) hx)⟩⟩,fun hx => hc (r.subset_cl _ hx)⟩
lemma split_core (r : Rank α) (B : ℕ) :
    ∃ S, (univ \ S).card ≤ B * r.gap S ∧ (r.restrict S).Strong B S := by
  obtain ⟨S,_,hs⟩ := exists_min_image (univ : Finset (Finset α))
    (fun X => B * r X + (univ \ X).card) univ_nonempty
  refine ⟨S,?_,?_⟩
  · have h := hs univ (mem_univ _)
    simp at h
    rw [gap,Nat.mul_sub]
    omega
  · intro Z
    rw [gap,restrict_eval,univ_inter,restrict_eval,Nat.mul_sub]
    have h := hs (Z ∩ S) (mem_univ _)
    have ha : (univ \ (Z ∩ S)).card = (univ \ S).card + (S \ Z).card := by
      rw [card_sdiff_of_subset (subset_univ _),card_sdiff_of_subset (subset_univ _)]
      have hc := card_sdiff_add_card_inter S Z
      rw [inter_comm Z]
      have := card_le_card (subset_univ S)
      omega
    rw [ha] at h
    omega

end Rank

end LegalLinks

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]

namespace Rank
variable (r : Rank α) {X Y Z F G T : Finset α} {x : α}

variable {B : ℕ} {M S : Finset α}
lemma Thin.tight {r : Rank α} (h : r.Thin B M)
    (hx : B * r ∅ + (M ∩ X).card = B * r X)
    (hy : B * r ∅ + (M ∩ Y).card = B * r Y) :
    B * r ∅ + (M ∩ (X ∪ Y)).card = B * r (X ∪ Y) := by
  have a := h (X ∩ Y)
  have b := h (X ∪ Y)
  have c := card_union_add_card_inter (M ∩ X) (M ∩ Y)
  rw [← inter_union_distrib_left,inter_inter_inter_comm M X M Y,inter_self] at c
  have d := Nat.mul_le_mul_left B (r.subm X Y)
  rw [Nat.mul_add,Nat.mul_add] at d
  omega
lemma Thin.obstruction {r : Rank α} (h : r.Thin B M) (x : α)
    (hx : ¬ r.Thin B (insert x M)) :
    ∃ F, x ∈ F ∧ B * r ∅ + (M ∩ F).card = B * r F := by
  unfold Thin at hx
  push Not at hx
  obtain ⟨F,hf⟩ := hx
  have he := h F
  by_cases hx : x ∈ F
  · rw [insert_inter_of_mem hx] at hf
    have := card_insert_le x (M ∩ F)
    exact ⟨F,hx,by omega⟩
  · rw [insert_inter_of_notMem hx] at hf
    omega
lemma sparsify {r : Rank α} (hs : r.Strong B S) :
    ∃ M ⊆ S, r.Strong B M ∧ M.card = B * r.gap ∅ := by
  classical
  let L := S.powerset.filter (r.Thin B)
  have he : ∅ ∈ L := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    fun Z => by simpa using Nat.mul_le_mul_left B (r.mono (empty_subset Z))⟩
  obtain ⟨M,hm,hmax⟩ := exists_max_image L card ⟨_,he⟩
  obtain ⟨hm',ht⟩ := mem_filter.mp hm
  have hms := mem_powerset.mp hm'
  let J := univ.filter fun Z => B * r ∅ + (M ∩ Z).card = B * r Z
  have hej : ∅ ∈ J := by simp [J]
  obtain ⟨F,hf,hfin⟩ := exists_max_image J card ⟨_,hej⟩
  have hf' := (mem_filter.mp hf).2
  have hh : S \ F ⊆ M \ F := by
    intro x hx
    obtain ⟨hxs,hxf⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨?_,hxf⟩
    by_contra hn
    have hin : ¬ r.Thin B (insert x M) := by
      intro ha
      have := hmax (insert x M)
        (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hxs hms),ha⟩)
      rw [card_insert_of_notMem hn] at this
      omega
    obtain ⟨G,hg,hg'⟩ := ht.obstruction x hin
    have hu := hfin (F ∪ G) (mem_filter.mpr ⟨mem_univ _,ht.tight hf' hg'⟩)
    have eq := eq_of_subset_of_card_le (show F ⊆ F ∪ G from subset_union_left) hu
    exact hxf (eq.symm ▸ (mem_union_right F hg))
  have heq : B * r ∅ + M.card = B * r univ := by
    have a := (hs F).trans (card_le_card hh)
    have b := ht univ
    rw [inter_univ] at b
    have c := card_sdiff_add_card_inter M F
    have d := congrArg (B * ·) (r.gap_add F)
    rw [Nat.mul_add] at d
    omega
  refine ⟨M,hms,fun Z => ?_,?_⟩
  · have a := ht Z
    have b := card_sdiff_add_card_inter M Z
    have c := congrArg (B * ·) (r.gap_add Z)
    rw [Nat.mul_add] at c
    omega
  · rw [gap,Nat.mul_sub]
    omega

end Rank

end LegalLinks

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]

namespace Rank
variable (r : Rank α) {X Y Z F G T : Finset α} {x : α}

variable {B : ℕ} {M S : Finset α}
lemma Strong.minor {r : Rank α} (hs : (r.restrict S).Strong B S) (Y : Finset α) :
    ((r.contract Y).restrict S).Strong B S := by
  intro Z
  have a := hs Z
  simp only [gap,restrict_eval,univ_inter,contract_eval] at a ⊢
  have b := r.union_le (show Z ∩ S ⊆ S from inter_subset_right) Y
  exact (Nat.mul_le_mul_left B (show r (S ∪ Y) - r (Z ∩ S ∪ Y) ≤ r S - r (Z ∩ S) by omega)).trans a
lemma mem_used : x ∈ r.Used ↔ ∃ E, r.Gen E ∧ x ∈ E := by
  classical
  simp [Used]
lemma used_sub (S : Finset α) : (r.restrict S).Used ⊆ S := by
  intro x hx
  obtain ⟨E,hE,he⟩ := (mem_used _).mp hx
  exact (r.restrict_supp S) (hE.supp he)
lemma full_strip (X : Finset α) : r.Full (X ∪ (univ \ r.Used)) ↔ r.Full X := by
  refine ⟨fun h => ?_,fun h => h.mono subset_union_left⟩
  obtain ⟨E,he,hg⟩ := h.extract
  apply hg.1.mono
  intro x hx
  exact (mem_union.mp (he hx)).resolve_right fun hn =>
    (mem_sdiff.mp hn).2 ((r.mem_used).mpr ⟨E,hg,hx⟩)
lemma gen_strip (E : Finset α) : (r.contract (univ \ r.Used)).Gen E ↔ r.Gen E := by
  have e : ∀ X, (r.contract (univ \ r.Used)).Full X ↔ r.Full X :=
    fun X => (r.contract_full _ X).trans (r.full_strip X)
  have t : ∀ (s : Rank α) T, s T < s univ ↔ ¬s.Full T :=
    fun s T => ⟨fun h => h.ne,fun h => lt_of_le_of_ne (s.le_top T) h⟩
  simp only [Gen,t,e]
lemma gen_restrict {r : Rank α} (hm : r.Full M) (h : (r.restrict M).Gen X) : r.Gen X := by
  have hs : X ⊆ M := h.supp.trans (r.restrict_supp M)
  obtain ⟨a,b⟩ := h
  rw [Full,restrict_eval,restrict_eval,univ_inter,inter_eq_left.mpr hs] at a
  refine ⟨a.trans hm,fun T ht => ?_⟩
  have hc := b T ht
  rwa [restrict_eval,restrict_eval,univ_inter,inter_eq_left.mpr (ht.1.trans hs),
    show r M = r univ from hm] at hc
lemma dense_minor {r : Rank α} (hb : 0 < B) (hs : (r.restrict S).Strong B S)
    (hY : (r.contract S).Gen Y) :
    ∃ (u : Rank α) (M : Finset α), M ⊆ S ∧ u.Strong B M ∧
      M.card ≤ B * r univ ∧ u univ ≤ r univ ∧
      (∀ x ∈ M, ∃ E, r.Gen E ∧ x ∈ E) ∧
      (∀ E, u.Gen E → r.Gen (Y ∪ E)) ∧
      (∀ X, u.Full X → r.Full (Y ∪ (X ∩ M))) := by
  let w := (r.contract Y).restrict S
  let v := w.contract (univ \ w.Used)
  have hws := Rank.used_sub (r.contract Y) S
  have hv : v.Strong B w.Used := by
    have h := (hs.minor Y).down (univ \ w.Used)
    rwa [show S \ (univ \ w.Used) = w.Used by grind] at h
  obtain ⟨M,hM,hm,hc⟩ := sparsify hv
  have hf := hm.full hb
  have he : v univ ≤ r univ := r.le_top _
  refine ⟨v.restrict M,M,hM.trans hws,hm.restrict hb,?_,r.le_top _,?_,?_,?_⟩
  · rw [hc]
    exact Nat.mul_le_mul_left B ((v.le_gap _).trans he)
  · intro x hx
    obtain ⟨E,hg,hx⟩ := w.mem_used.mp (hM hx)
    exact ⟨Y ∪ E,hY.combine hg,mem_union_right _ hx⟩
  · intro E hg
    exact hY.combine ((w.gen_strip E).mp (gen_restrict hf hg))
  · intro X hX
    obtain ⟨E,hE,hg⟩ := hX.extract
    have hw := (w.gen_strip E).mp (gen_restrict hf hg)
    exact (hY.combine hw).1.mono
      (union_subset_union Subset.rfl (subset_inter hE (hg.supp.trans (v.restrict_supp _))))

end Rank

end LegalLinks

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]

namespace Rank
variable (r : Rank α) {X Y Z F G T : Finset α} {x : α}

def Trace (X F : Finset α) : Prop := r.cl (X ∩ F) = F
def Rare (L : ℝ) (m : ℕ) (X : Finset α) := ∃ F, r.Trace X F ∧ m ≤ r.gap F ∧
  ((X \ F).card : ℝ) ≤ L * r.gap F
def Peel (L : ℝ) (T X : Finset α) := ∀ G, T ⊆ G →
  ∃ H ⊆ G, r.gap G + T.card ≤ r.gap H ∧
    (((X ∩ G) \ H).card : ℝ) ≤ L * (r.gap H - (r.gap G : ℝ))
variable {L : ℝ}
lemma Trace.flat {r : Rank α} (h : r.Trace X F) : r.Flat F :=
  (congrArg r.cl h).symm.trans ((r.cl_cl (X ∩ F)).trans h)
lemma Trace.mono {r : Rank α} (h : r.Trace X F) (hs : X ⊆ Y) : r.Trace Y F := by
  refine Subset.antisymm (h.flat.cl_sub inter_subset_right) ?_
  exact le_trans (Eq.symm h).le (r.cl_mono (inter_subset_inter hs Subset.rfl))
lemma Trace.of_inter {r : Rank α} (h : r.Trace X F) (he : Y ∩ F = X ∩ F) : r.Trace Y F :=
  (congrArg r.cl he).trans h
lemma Trace.restrict {r : Rank α} (h : r.Trace X F) (hs : r.supp ⊆ Y) :
    r.Trace (X ∩ Y) F := by
  refine Trace.mono (X := X ∩ r.supp) ?_ (inter_subset_inter Subset.rfl hs)
  unfold Trace
  rw [show X ∩ r.supp ∩ F = X ∩ F ∩ r.supp by grind,cl_inter_supp]
  exact h
lemma trace_shrink (X F : Finset α) :
    r.Trace X (r.cl (X ∩ F)) := by
  exact Subset.antisymm ((r.flat_cl _).cl_sub inter_subset_right)
    (r.cl_mono (subset_inter inter_subset_left (r.subset_cl _)))
lemma rare_of_cut (hL : 0 ≤ L) {m : ℕ} (hm : m ≤ r.gap F)
    (hc : ((X \ F).card : ℝ) ≤ L * r.gap F) : r.Rare L m X := by
  have hk : r.gap F ≤ r.gap (r.cl (X ∩ F)) := by
    rw [gap_cl]
    exact r.gap_anti inter_subset_right
  refine ⟨_,r.trace_shrink X F,hm.trans hk,
    le_trans ?_ (hc.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) hL))⟩
  exact Nat.cast_le.mpr (card_le_card (by
    intro x hx
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨a,fun c => b (r.subset_cl _ (mem_inter.mpr ⟨a,c⟩))⟩))
lemma not_dense (h : ¬r.Dense L X) :
    ∃ F, r.Flat F ∧ 0 < r.gap F ∧ ((X \ F).card : ℝ) < L * r.gap F := by
  unfold Dense at h
  push Not at h
  obtain ⟨F,hf,hc⟩ := h
  exact ⟨F,hf,Nat.pos_of_ne_zero (fun e => by simp [e] at hc; exact (Nat.cast_nonneg _).not_gt hc),hc⟩
lemma Peel.down {r : Rank α} (h : r.Peel L T X) (hy : Y ⊆ X) : r.Peel L T Y := by
  intro G hG
  obtain ⟨H,hs,ha,hb⟩ := h G hG
  exact ⟨H,hs,ha,le_trans (Nat.cast_le.mpr (card_le_card
    (sdiff_subset_sdiff (inter_subset_inter hy Subset.rfl) Subset.rfl))) hb⟩
lemma Peel.rare {r : Rank α} (h : r.Peel L T X) (hL : 0 ≤ L) : r.Rare L T.card X := by
  obtain ⟨H,_,ha,hb⟩ := h univ (subset_univ T)
  simp only [inter_univ, gap_zero.mpr (show r.Full univ from rfl),Nat.cast_zero,
    sub_zero,zero_add] at ha hb
  exact r.rare_of_cut hL ha hb
lemma peel_empty (L : ℝ) (X : Finset α) : r.Peel L ∅ X :=
  fun G _ => ⟨G,Subset.rfl,by simp,by
    rw [sdiff_eq_empty_iff_subset.mpr inter_subset_right]
    simp⟩
lemma Peel.step {r : Rank α} (h : r.Peel L T X)
    (hf : r.Full X) (ht : T ⊆ X) (hL : 0 ≤ L) (hn : ¬(r.contract T).Dense L X) :
    ∃ W ⊆ X, W.Nonempty ∧ W ⊆ r.supp \ T ∧ r.Peel L (T ∪ W) X := by
  obtain ⟨F,hf',hp,hc⟩ := (r.contract T).not_dense hn
  obtain ⟨hflat,htf⟩ := (r.contract_flat _ _).mp hf'
  rw [contract_gap,union_eq_left.mpr htf] at hp hc
  obtain ⟨W,hw,hsize,hwf⟩ := hf.complete F
  have hw' : W ⊆ r.supp \ T := by
    intro x hx
    have ha := (mem_sdiff.mp (hw hx)).2
    exact mem_sdiff.mpr ⟨hflat.outside (mem_sdiff.mpr ⟨mem_univ _,ha⟩),fun h => ha (htf h)⟩
  have hnw : W.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he,union_empty] at hwf
    exact hp.ne' (gap_zero.mpr hwf)
  refine ⟨W,hw.trans sdiff_subset,hnw,hw',?_⟩
  intro G hg
  obtain ⟨htg,hwg⟩ := union_subset_iff.mp hg
  obtain ⟨H,hh,ha,hb⟩ := h (G ∩ F) (subset_inter htg htf)
  have hi := r.gap_inter G F
  rw [gap_zero.mpr (hwf.mono (show F ∪ W ⊆ G ∪ F from by grind)),add_zero] at hi
  have hj := card_union_le T W
  refine ⟨H,hh.trans inter_subset_left,by omega,?_⟩
  have hs : (X ∩ G) \ H ⊆ ((X ∩ (G ∩ F)) \ H) ∪ (X \ F) := by grind
  have hs' : (((X ∩ G) \ H).card : ℝ) ≤ (((X ∩ (G ∩ F)) \ H).card : ℝ) + (X \ F).card :=
    by exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
  have hmul := mul_le_mul_of_nonneg_left (show (r.gap G : ℝ) + r.gap F ≤
    r.gap (G ∩ F) by exact_mod_cast hi) hL
  linarith

end Rank

end LegalLinks

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]

namespace Rank
variable (r : Rank α) {X Y Z F G T : Finset α} {x : α}

def Inside (D : ℝ) (X F : Finset α) := ∀ G, r.Flat G →
    D * ((r.gap (F ∩ G) : ℝ) - r.gap F) ≤ (((X ∩ F) \ G).card : ℝ)
lemma dense_split {d : ℝ} (hd : 0 ≤ d) (hn : ¬r.Full X) :
    ∃ F, r.Trace X F ∧ 1 ≤ r.gap F ∧ ((X \ F).card : ℝ) ≤ d * r.gap F ∧
      r.Inside d X F := by
  obtain ⟨I,hI,hmax⟩ := exists_max_image X.powerset
    (fun T => (T.card : ℝ) + d * r.gap T) (powerset_nonempty X)
  have hi := mem_powerset.mp hI
  let F := r.cl I
  have hs : I ⊆ X ∩ F := subset_inter hi (r.subset_cl _)
  have ht : r.Trace X F := Subset.antisymm ((r.flat_cl _).cl_sub inter_subset_right)
    (r.cl_mono hs)
  have hm := hmax X (mem_powerset.mpr Subset.rfl)
  have he : r.gap F = r.gap I := r.gap_cl _
  have hc : ((X \ F).card : ℝ) + I.card ≤ X.card := by
    exact_mod_cast (Nat.add_le_add_left (card_le_card hs) _).trans_eq
      (card_sdiff_add_card_inter X F)
  have hp : 0 < r.gap I := Nat.pos_of_ne_zero (fun e => hn ((gap_zero.mp e).mono hi))
  refine ⟨F,ht,he.symm ▸ hp,?_,?_⟩
  · rw [he]
    linarith [mul_nonneg hd (Nat.cast_nonneg (α := ℝ) (r.gap X))]
  intro G hg
  have ha := hmax (I ∩ G) (mem_powerset.mpr (inter_subset_left.trans hi))
  have hb : r.gap (F ∩ G) ≤ r.gap (I ∩ G) :=
    r.gap_anti (inter_subset_inter (r.subset_cl _) Subset.rfl)
  have hb' := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hb : (r.gap (F ∩ G) : ℝ) ≤ _) hd
  have hc' : (I.card : ℝ) ≤ ((X ∩ F) \ G).card + ((I ∩ G).card : ℝ) :=
    by exact_mod_cast (card_sdiff_add_card_inter I G).symm.le.trans (Nat.add_le_add_right (card_le_card (sdiff_subset_sdiff hs Subset.rfl)) _)
  rw [he]
  linarith
lemma Inside.glue {r : Rank α} {d e : ℝ} (h : r.Inside d X F)
    (hd : 0 ≤ d) (he : d ≤ e) (hh : (r.contract F).Dense e Y)
    (hx : X ∩ F ⊆ Z) (hy : Y ⊆ Z) : r.Dense d Z := by
  intro G hg
  have ho := hh _ ((r.contract_flat _ _).mpr
    ⟨r.flat_cl (F ∪ G),subset_union_left.trans (r.subset_cl _)⟩)
  rw [contract_gap,union_eq_left.mpr
    (show F ⊆ r.cl (F ∪ G) from subset_union_left.trans (r.subset_cl _)),gap_cl] at ho
  have ha := h G hg
  have hs : ((X ∩ F) \ G) ∪ (Y \ r.cl (F ∪ G)) ⊆ Z \ G := by
    have := r.subset_cl (F ∪ G)
    grind
  have hdis : Disjoint ((X ∩ F) \ G) (Y \ r.cl (F ∪ G)) := by
    have := r.subset_cl (F ∪ G)
    rw [disjoint_left]
    grind
  have hc := card_le_card hs
  rw [card_union_of_disjoint hdis] at hc
  have hcr := Nat.cast_le (α := ℝ) |>.mpr hc
  rw [Nat.cast_add] at hcr
  have h1 : (r.gap F : ℝ) + r.gap G ≤ r.gap (F ∩ G) + (r.gap (F ∪ G) : ℝ) :=
    by exact_mod_cast r.gap_inter F G
  linarith [mul_le_mul_of_nonneg_left h1 hd,
    mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) (r.gap (F ∪ G)))]
lemma Dense.contract_cut {r : Rank α} {d : ℝ} (h : r.Dense d X)
    (F : Finset α) : (r.contract F).Dense d (X \ F) := by
  intro G hg
  obtain ⟨hf,hfg⟩ := (r.contract_flat F G).mp hg
  rw [contract_gap,union_eq_left.mpr hfg,sdiff_sdiff_left,union_eq_right.mpr hfg]
  exact h G hf
lemma Dense.outside {r : Rank α} {d : ℝ} (h : (r.contract F).Dense d X)
    (hf : r.Flat F) : d * r.gap F ≤ (X.card : ℝ) := by
  have hh := h F ((r.contract_flat _ _).mpr ⟨hf,Subset.rfl⟩)
  rw [contract_gap,union_idempotent] at hh
  exact hh.trans (Nat.cast_le.mpr (card_le_card sdiff_subset))

end Rank

end LegalLinks
