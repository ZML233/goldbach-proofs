import Conjectures.TriangleLogSaving.Jr13.G278Jr13FiniteBridge
import Conjectures.TriangleLogSaving.Jr13.G284Jr13Columns

/- Transfers the JE09 box certificate to the common columns. The old and
   enlarged boards agree on those columns for every surviving row. -/

namespace JR13
open Finset

def cleanBoxRow (p : ℕ) : Bool := (attachmentAt p).isNone && decide (p ∉ singletonRows)

def changedBoxOK (p q : ℕ) : Bool :=
  decide (q < p) || ((cleanBoxRow p && cleanBoxRow q) || screen (rowList p ++ rowList q))

def safeChangedRow (p : ℕ) : Bool := (List.range 140).all (changedBoxOK p)

lemma safeChangedRow_of_boxes {p : ℕ} (h : ∀ q : Fin 140, changedBoxOK p q.val = true) :
    safeChangedRow p = true :=
  List.all_eq_true.mpr fun q hq => h ⟨q,List.mem_range.mp hq⟩

def changedBoxWindow (p lo count : ℕ) : Bool :=
  (List.range' lo count).all (changedBoxOK p)

lemma safeChangedRow_of_windows {p : ℕ}
    (h : ∀ q : Fin 140, p ≤ q.val → ∃ lo count, lo ≤ q.val ∧ q.val < lo + count ∧
      changedBoxWindow p lo count = true) : safeChangedRow p = true := by
  apply safeChangedRow_of_boxes
  intro q
  by_cases hqp : q.val < p
  · simp [changedBoxOK,hqp]
  obtain ⟨lo,count,hlo,hhi,hbox⟩ := h q (Nat.le_of_not_gt hqp)
  have hq : q.val ∈ List.range' lo count := List.mem_range'.mpr
    ⟨q.val - lo, by omega, by simp; omega⟩
  exact List.all_eq_true.mp hbox _ hq

abbrev LegacyBoxSound : Prop :=
  ∀ {p q : ℕ}, p < 140 → q < 140 → ∀ {A : Finset ℕ},
    A ⊆ TLS09.R p ∪ TLS09.R q → 1 < A.card → ∀ e : ℕ,
    (∀ x ∈ A, ∀ r ∈ TLS09.priv, TLS09.R r ∩ (TLS09.R p ∪ TLS09.R q) = {x} → r = e) →
    ∃ r ∈ TLS09.priv, r ≠ e ∧ ∃ s ∈ TLS09.priv, s ≠ e ∧
      (TLS09.R r ∩ A).card = 1 ∧ (TLS09.R s ∩ A).card = 1 ∧
      Disjoint (TLS09.R r ∩ (TLS09.R p ∪ TLS09.R q)) (TLS09.R s ∩ (TLS09.R p ∪ TLS09.R q))

private lemma cleanRow_base {p x : ℕ} (h : cleanBoxRow p = true) (hx : x ∈ R p) :
    x < 1120 := by
  have h' := Bool.and_eq_true_iff.mp h
  have ha : attachmentAt p = none := Option.isNone_iff_eq_none.mp h'.1
  have hs : p ∉ singletonRows := of_decide_eq_true h'.2
  have hb : x ∈ basePart p := by simpa [R,row,tilePart,localPair,ha,singletonPart,hs] using hx
  exact mem_basePart hb

private lemma oldReader_of_common {r x : ℕ} (hr : r ∈ TLS09.priv) (hx : x < 1120)
    (hm : x ∈ TLS09.R r) : r < 1124 :=
  legacy_col_bound hx (TLS09.row_col (TLS09.private_iff.mp hr).1 hm).2

private lemma inside_clean_box (old : LegacyBoxSound) {p q : ℕ}
    (hp : p < 140) (hq : q < 140) (hp' : cleanBoxRow p = true) (hq' : cleanBoxRow q = true)
    {A : Finset ℕ} (ha : A ⊆ R p ∪ R q) (hc : 1 < A.card) (e : ℕ)
    (light : ∀ x ∈ A, ∀ r ∈ priv, R r ∩ (R p ∪ R q) = {x} → r = e) :
    Clash (R p ∪ R q) A e := by
  have common {x : ℕ} (hx : x ∈ R p ∪ R q) : x < 1120 :=
    (mem_union.mp hx).elim (cleanRow_base hp') (cleanRow_base hq')
  have subBox : R p ∪ R q ⊆ TLS09.R p ∪ TLS09.R q := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact mem_union_left _ ((base_mem_row_iff (by omega) (common hx)).mp h)
    · exact mem_union_right _ ((base_mem_row_iff (by omega) (common hx)).mp h)
  have privNew {r : ℕ} (hr : r ∈ TLS09.priv) : r ∈ priv := by
    obtain ⟨h,h5⟩ := TLS09.private_iff.mp hr
    have hlt : r < 1131 := mem_range.mp h
    exact private_iff.mpr ⟨mem_range.mpr (by omega),h5⟩
  have oldLight : ∀ x ∈ A, ∀ r ∈ TLS09.priv,
      TLS09.R r ∩ (TLS09.R p ∪ TLS09.R q) = {x} → r = e := by
    intro x hx r hr heq
    have hxo : x ∈ TLS09.R r ∩ (TLS09.R p ∪ TLS09.R q) := heq.symm ▸ mem_singleton_self x
    have hlt := oldReader_of_common hr (common (ha hx)) (mem_inter.mp hxo).1
    apply light x hx r (privNew hr)
    ext y
    constructor
    · intro hy
      obtain ⟨hyR,hyB⟩ := mem_inter.mp hy
      exact heq ▸ mem_inter.mpr ⟨(base_mem_row_iff hlt (common hyB)).mp hyR,subBox hyB⟩
    · intro hy
      obtain rfl := mem_singleton.mp hy
      exact mem_inter.mpr ⟨(base_mem_row_iff hlt (common (ha hx))).mpr (mem_inter.mp hxo).1,ha hx⟩
  obtain ⟨r,hr,hre,s,hs,hse,hrA,hsA,hdis⟩ := old hp hq (ha.trans subBox) hc e oldLight
  have oldEnough {i : ℕ} (hi : i ∈ TLS09.priv) (hcard : (TLS09.R i ∩ A).card = 1) : i < 1124 := by
    have hpos : 0 < (TLS09.R i ∩ A).card := by rw [hcard]; decide
    obtain ⟨x,hx⟩ := card_pos.mp hpos
    exact oldReader_of_common hi (common (ha (mem_inter.mp hx).2)) (mem_inter.mp hx).1
  have hrl := oldEnough hr hrA
  have hsl := oldEnough hs hsA
  have cardTransfer {i : ℕ} (hi : i < 1124) : (R i ∩ A).card = (TLS09.R i ∩ A).card := by
    congr 1
    ext x
    simp only [mem_inter]
    exact ⟨fun ⟨h,ha'⟩ => ⟨(base_mem_row_iff hi (common (ha ha'))).mp h,ha'⟩,
      fun ⟨h,ha'⟩ => ⟨(base_mem_row_iff hi (common (ha ha'))).mpr h,ha'⟩⟩
  refine ⟨r,privNew hr,hre,s,privNew hs,hse,(cardTransfer hrl).trans hrA,(cardTransfer hsl).trans hsA,
    disjoint_left.mpr ?_⟩
  intro x hx hy
  obtain ⟨hxR,hxB⟩ := mem_inter.mp hx
  obtain ⟨hyR,hyB⟩ := mem_inter.mp hy
  exact disjoint_left.mp hdis
    (mem_inter.mpr ⟨(base_mem_row_iff hrl (common hxB)).mp hxR,subBox hxB⟩)
    (mem_inter.mpr ⟨(base_mem_row_iff hsl (common hyB)).mp hyR,subBox hyB⟩)

lemma boxSound_of_changed (old : LegacyBoxSound) (h : ∀ p : Fin 140, safeChangedRow p.val = true) :
    BoxSound := by
  have sorted {p q : ℕ} (hp : p < 140) (hq : q < 140) (hpq : p ≤ q)
      {A : Finset ℕ} (ha : A ⊆ R p ∪ R q) (hc : 1 < A.card) (e : ℕ)
      (light : ∀ x ∈ A, ∀ r ∈ priv, R r ∩ (R p ∪ R q) = {x} → r = e) :
      Clash (R p ∪ R q) A e := by
    have check : changedBoxOK p q = true := List.all_eq_true.mp (h ⟨p,hp⟩) _ (List.mem_range.mpr hq)
    rcases (Bool.or_eq_true_iff.mp check).resolve_left (by simpa using hpq) |> Bool.or_eq_true_iff.mp with hc' | hs
    · exact inside_clean_box old hp hq (Bool.and_eq_true_iff.mp hc').1
        (Bool.and_eq_true_iff.mp hc').2 ha hc e light
    · exact inside_box_of_screen hs ha hc e light
  intro p q hp hq A ha hc e light
  rcases le_total p q with hpq | hqp
  · exact sorted hp hq hpq ha hc e light
  rw [union_comm] at ha light ⊢
  exact sorted hq hp hqp ha hc e light

end JR13
