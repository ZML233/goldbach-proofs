import Mathlib
import Conjectures.TriangleLogSaving.J01
import Conjectures.TriangleLogSaving.J12.Columns
import Conjectures.TriangleLogSaving.By13

/- J01 supplies necessity and sufficiency at short length. J12.Columns
supplies the even hyperplane and its spanning masks. We toggle the new
column on demand to reach every missing singleton and show that the same
parity obstruction persists otherwise. Our By13 family gives the uniform
fallback. All three results are taken from the verified desk library. -/
namespace SwapRows
noncomputable section
open Finset J12
open scoped Classical

abbrev nr (q p : ℕ) := ¬ ∃ x : ℕ, x < q ∧ (x*x) % q = p % q
def col (p : ℕ) := QQ.filter fun q => nr q p
def cnt (p : ℕ) := (SS.filter fun q => nr q p).card
def code (p q j : ℕ) := if j = 170 then (if nr q p then (1:ℕ) else 0) else bit q j
def pc (p : ℕ) (V : Finset ℕ) := QQ.filter fun q => Odd (∑ j ∈ V, code p q j)
abbrev Fam := Finset (Finset ℕ)
def feasible (p : ℕ) (F : Fam → Prop) (b : ℕ) :=
  ∃ H : Fam, H ⊆ (range 171).powerset ∧ F H ∧ J.recovers QQ (pc p) H ∧ H.card ≤ b

lemma atLeast : 3 ≤ QQ.card := by rw [qcard_eq]; decide
lemma pc_sub (p : ℕ) (V : Finset ℕ) : pc p V ⊆ QQ := filter_subset _ _
lemma pc_empty (p : ℕ) : pc p ∅ = ∅ := by
  simp [pc,Nat.odd_iff]
lemma iso_unique {x y : ℕ} {U : Finset ℕ}
    (hx : x ∈ QQ) (hy : y ∈ QQ) (hx' : J.isolates QQ U x) (hy' : J.isolates QQ U y) : x = y := by
  have hc : (QQ.erase x).card = 170 := by rw [card_erase_of_mem hx,qcard_eq]
  have hd : (QQ.erase y).card = 170 := by rw [card_erase_of_mem hy,qcard_eq]
  rcases hx' with ex|ex <;> rcases hy' with ey|ey
  · simpa using ex.symm.trans ey
  · rw [←ey,ex,card_singleton] at hd
    omega
  · rw [←ex,ey,card_singleton] at hc
    omega
  by_contra hn
  have hm := mem_erase.mpr ⟨hn, hx⟩
  rw [←ey,ex] at hm
  exact (notMem_erase _ _) hm

lemma isoMap {p : ℕ} {H : Fam} (hc : J.recovers QQ (pc p) H) (hs : H.card ≤ 173) :
    ∃ f : ℕ → Finset ℕ, (∀ q ∈ QQ, f q ∈ H ∧ J.isolates QQ (pc p (f q)) q) ∧
      Set.InjOn f (↑QQ : Set ℕ) := by
  have need := J.needed atLeast (fun V (_ : V ∈ H) => pc_sub p V)
    (by rw [qcard_eq]; omega) hc
  choose! f hf hi using need
  refine ⟨f,fun i h => ⟨hf i h,hi i h⟩,?_⟩
  intro i h j k eq
  apply iso_unique h k (hi i h)
  rw [eq]
  exact hi j k

lemma lower {p : ℕ} {H : Fam} (hc : J.recovers QQ (pc p) H) : 172 ≤ H.card := by
  by_contra! hs
  obtain ⟨f,hf,hi⟩ := isoMap hc (by omega)
  obtain ⟨E,hE,he⟩ := J.extra atLeast hc
  have h : QQ.card ≤ (H.erase E).card := by
    apply card_le_card_of_injOn f _ hi
    intro q h
    exact mem_erase.mpr ⟨fun e => he q h (e ▸ (hf q h).2),(hf q h).1⟩
  rw [qcard_eq,card_erase_of_mem hE] at h
  omega

lemma upper {p : ℕ} {b : ℕ} {F : Fam → Prop}
    (f : ℕ → Finset ℕ) (hf : ∀ q ∈ QQ, f q ⊆ range 171 ∧ J.isolates QQ (pc p (f q)) q)
    (ht : F (insert ∅ (QQ.image f))) (hb : 172 ≤ b) : feasible p F b := by
  let H := insert (∅ : Finset ℕ) (QQ.image f)
  have emp : (∅ : Finset ℕ) ∈ H := mem_insert_self ..
  refine ⟨H,?_,ht,?_,?_⟩
  · intro V hv
    apply mem_powerset.mpr
    rcases mem_insert.mp hv with e|h
    · simp [e]
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact (hf x hx).1
  · apply J.suff atLeast (fun V _ => pc_sub p V)
    · exact fun q hq => ⟨f q,mem_insert_of_mem (mem_image_of_mem _ hq),(hf q hq).2⟩
    refine ⟨∅,emp,fun q hq => ?_⟩
    rw [pc_empty]
    have e := card_erase_of_mem hq
    rw [qcard_eq] at e
    rintro (h|h)
    · simpa using h
    rw [←h,card_empty] at e
    omega
  have hle : (QQ.image f).card ≤ 171 := card_image_le.trans qcard_eq.le
  exact (card_insert_le _ _).trans (by omega)
end
end SwapRows

namespace SwapRows
noncomputable section
open Finset J12
open scoped Classical

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
lemma count1019 : cnt 1019 = 39 := by
  rw [cnt,card_filter]
  trans ∑ q ∈ SS, bf q 1019
  · apply sum_congr rfl
    intro q hq
    have h := (mem_filter.mp (J12.sub hq)).2
    exact bit_eq_bf (p:=1019) h.2.1 (by decide) (by omega)
  decide +kernel

lemma parity {p : ℕ} {V : Finset ℕ} (hv : V ⊆ range 171) :
    Odd (pc p V ∩ SS).card ↔ 170 ∈ V ∧ Odd (cnt p) := by
  have inter : pc p V ∩ SS = SS.filter (fun q => Odd (∑ j ∈ V, code p q j)) := by
    ext q
    simp only [pc,mem_inter,mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨J12.sub h.1,h.2⟩,h.1⟩⟩
  have count : (pc p V ∩ SS).card % 2 = (∑ j ∈ V, ∑ q ∈ SS, code p q j) % 2 := by
    rw [inter,card_filter,sum_comm,sum_nat_mod SS 2 (fun q => ∑ j ∈ V, code p q j)]
    refine congrArg (fun a => a % 2) (sum_congr rfl fun q _ => ?_)
    simp only [Nat.odd_iff]
    split <;> omega
  have he : Even (∑ j ∈ V.erase 170, ∑ q ∈ SS, code p q j) := by
    apply even_sum
    intro j hj
    obtain ⟨hn,hj⟩ := mem_erase.mp hj
    have hl := mem_range.mp (hv hj)
    simp only [code, hn, ↓reduceIte]
    exact even_columns j (by omega)
  rw [Nat.odd_iff, count]
  by_cases ht : 170 ∈ V
  · rw [← add_sum_erase V _ ht,← Nat.odd_iff,Nat.odd_add]
    rw [iff_true_intro he]
    simp only [ht, iff_true, true_and, code,↓reduceIte,cnt,card_filter]
  rw [erase_eq_of_notMem ht,Nat.even_iff] at he
  simp [ht,he]

lemma inside {x : ℕ} (hx : x ∈ QQ) {U : Finset ℕ} (h : J.isolates QQ U x) :
    Odd (U ∩ SS).card ↔ x ∈ SS := by
  rcases h with h|h
  · rw [h,inter_comm]
    by_cases t : x ∈ SS
    · simp [inter_singleton_of_mem t,t]
    simp [inter_singleton_of_notMem t,t]
  rw [h,erase_inter,inter_eq_right.mpr J12.sub]
  by_cases t : x ∈ SS
  · rw [card_erase_of_mem t,ssCard,iff_true_intro t]
    decide
  rw [erase_eq_of_notMem t,ssCard]
  simp [Nat.odd_iff,t]
end
end SwapRows

namespace SwapRows
noncomputable section
open Finset J12
open scoped Classical

lemma pc_base (p : ℕ) {V : Finset ℕ} (hv : V ⊆ range 170) : pc p V = C V := by
  ext q
  have e : (∑ j ∈ V, code p q j) = ∑ j ∈ V, bit q j := by
    apply sum_congr rfl
    intro j hj
    have hn := (mem_range.mp (hv hj)).ne
    simp [code,hn]
  simp only [pc, C, mem_filter, e]

lemma symNot (a b : Prop) : (a ↔ ¬b) ↔ (b ↔ ¬a) := by tauto

lemma addcol (p : ℕ) {V : Finset ℕ} (hv : V ⊆ range 170)
    {x : ℕ} (hx : x ∈ QQ) :
    x ∈ pc p (insert 170 V) ↔ ((x ∈ C V) ↔ x ∉ col p) := by
  have hn : 170 ∉ V := fun h => (lt_irrefl _) (mem_range.mp (hv h))
  rw [←pc_base p hv]
  simp only [pc,col,mem_filter,hx,true_and,sum_insert hn,Nat.odd_add]
  have hu : Odd (code p x 170) ↔ nr x p := by
    rw [code,if_pos rfl]
    by_cases h : nr x p
    · rw [if_pos h,iff_true_intro h];decide
    rw [if_neg h,iff_false_intro h];decide
  rw [hu, ← Nat.not_odd_iff_even]
  exact symNot _ _

lemma lit (a b : Prop) : (((a ↔ ¬ b) ↔ ¬ a) ↔ b) := by tauto

lemma negLit (a b c : Prop) (h : c) :
    (((c ∧ ¬ (a ↔ ¬ b)) ↔ ¬ a) ↔ ¬ b ∧ c) := by tauto

lemma toggle {p x : ℕ} (hp : Odd (cnt p)) (hx : x ∈ SS) :
    ∃ U ⊆ QQ, Even (U ∩ SS).card ∧ ∀ q ∈ QQ, q ∈ U ↔ ((q ∈ col p) ↔ q ≠ x) := by
  have hc : col p ∩ SS = SS.filter (fun q => nr q p) := by
    ext q
    simp only [col,mem_inter,mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨J12.sub h.1,h.2⟩,h.1⟩⟩
  have ho : Odd (col p ∩ SS).card := by rw [hc];exact hp
  have subp : col p ⊆ QQ := filter_subset _ _
  by_cases h : x ∈ col p
  · refine ⟨(col p).erase x,(erase_subset ..).trans subp,?_,?_⟩
    · rw [erase_inter]
      have h1 := card_erase_add_one (mem_inter.mpr ⟨h,hx⟩)
      rw [Nat.odd_iff] at ho
      rw [Nat.even_iff]
      omega
    intro q _
    rw [mem_erase]
    by_cases qx : q=x <;> simp [qx,h]
  refine ⟨insert x (col p),insert_subset (J12.sub hx) subp,?_,?_⟩
  · rw [show insert x (col p) ∩ SS = insert x (col p ∩ SS) by ext q; simp; grind,
      card_insert_of_notMem (by simp [h]),Nat.even_iff]
    rw [Nat.odd_iff] at ho
    omega
  intro q _
  rw [mem_insert]
  by_cases qx : q=x <;> simp [qx,h]

lemma oddIso {p : ℕ} (hp : Odd (cnt p)) (x : ℕ) (hx : x ∈ QQ) :
    ∃ V ⊆ range 171, J.isolates QQ (pc p V) x := by
  by_cases h : x ∈ SS
  · obtain ⟨U,hu,he,hm⟩ := toggle hp h
    obtain ⟨V,hv,hr⟩ := J12.span J12.basis U hu he
    refine ⟨insert 170 V,insert_subset (by decide) (hv.trans (range_mono (by decide))),?_⟩
    rcases hr with hr|hr
    · left
      ext q
      by_cases hq : q ∈ QQ
      · rw [addcol _ hv hq,hr,hm q hq,mem_singleton]
        exact lit _ _
      have hn : q ≠ x := fun e => hq (e.symm ▸ hx)
      simp only [pc,mem_filter,mem_singleton,hq,hn,false_and]
    right
    ext q
    by_cases hq : q ∈ QQ
    · rw [addcol _ hv hq,hr,mem_sdiff,hm q hq,mem_erase]
      exact negLit _ _ _ hq
    simp only [pc,mem_filter,mem_erase,hq,false_and,and_false]
  have e : Even (({x} : Finset ℕ) ∩ SS).card := by
    simp [inter_comm,inter_singleton_of_notMem h]
  obtain ⟨V,hv,hr⟩ := J12.span J12.basis {x} (singleton_subset_iff.mpr hx) e
  refine ⟨V,hv.trans (range_mono (by decide)),?_⟩
  rw [pc_base _ hv]
  simpa only [J.isolates,sdiff_singleton_eq_erase] using hr
end
end SwapRows

namespace SwapRows
noncomputable section
open Finset J12
open scoped Classical

def old (q j : ℕ) :=
  if ∃ x : ℕ, x < q ∧ (x*x) % q = (Nat.nth Nat.Prime j) % q then (0:ℕ) else 1

lemma oldReading (p : ℕ) {V : Finset ℕ} (hv : V ⊆ range 166) (w : ℕ → ℝ) :
    (∑ q ∈ QQ, if Even (∑ j ∈ V, old q j) then w q else -w q)^2 =
      J.readSq QQ (pc p V) w := by
  rw [pc_base _ (hv.trans (range_mono (by decide)))]
  unfold J.readSq
  refine congrArg (fun z : ℝ => z^2) ?_
  apply sum_congr rfl
  intro i hi
  have e (j : ℕ) : old i j = bit i j := by
    rw [old,bit,ite_not]
  simp only [C,mem_filter,hi,true_and,e,← Nat.not_odd_iff_even,ite_not]

lemma fallback (p : ℕ) {b : ℕ} (h : 174 ≤ b) :
    feasible p (fun _ => True) b := by
  obtain ⟨H,hh,he⟩ := Conjectures.TriangleLogSaving.By13
  obtain ⟨hu,hs⟩ := mem_powersetCard.mp hh
  refine ⟨H, fun V hv => mem_powerset.mpr ((mem_powerset.mp (hu hv)).trans
    (range_mono (by decide))),trivial,?_,hs.le.trans h⟩
  intro w v hw hv hrd
  apply he w v hw hv
  intro V hV
  have hl := mem_powerset.mp (hu hV)
  exact (oldReading p hl w).trans ((hrd V hV).trans (oldReading p hl v).symm)

lemma criterion (p b : ℕ) : feasible p (fun _ => True) b ↔
    (if Odd (cnt p) then 172 else 174) ≤ b := by
  constructor
  · rintro ⟨H,hh,_,he,hc⟩
    split
    · exact (lower he).trans hc
    rename_i hn
    by_contra! h
    obtain ⟨f,hf,_⟩ := isoMap he (by omega)
    obtain ⟨x,hx⟩ := J12.nonempty
    have hq := J12.sub hx
    obtain ⟨hv,hi⟩ := hf x hq
    exact hn ((parity (p:=p) (mem_powerset.mp (hh hv))).mp ((inside hq hi).mpr hx)).2
  split
  · rename_i hp
    intro h
    choose! f hf hi using oddIso hp
    exact upper f (fun q hq => ⟨hf q hq,hi q hq⟩) trivial h
  exact fallback p
end
end SwapRows

open SwapRows
theorem Conjectures.TriangleLogSaving.J02 : (open scoped Classical in
let rows := fun N : ℕ => (Finset.range N).filter fun q =>
  N < 2*q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (N-q) ∧ Odd (N-q)
let nonres := fun q p : ℕ => ¬ ∃ x : ℕ, x < q ∧ (x*x) % q = p % q
let bit := fun q j : ℕ => if nonres q (Nat.nth Nat.Prime j) then (1:ℕ) else 0
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let readSq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let recovers := fun (D : Finset ℕ) (cut : Finset ℕ → Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ V ∈ H, readSq D (cut V) w = readSq D (cut V) v) → ∀ x ∈ D, w x = v x
let Q := rows 16814
let pool := (Finset.range 171).powerset
let achieves := fun (C : Finset ℕ → Finset ℕ) (F : Finset (Finset ℕ) → Prop) (b : ℕ) =>
  ∃ H : Finset (Finset ℕ), H ⊆ pool ∧ F H ∧ recovers Q C H ∧ H.card ≤ b
let C := fun (p : ℕ) (V : Finset ℕ) => Q.filter fun q =>
  Odd (∑ j ∈ V, if j = 170 then (if nonres q p then (1:ℕ) else 0) else bit q j)
∃ S : Finset ℕ, S ⊆ Q ∧ S.card = 80 ∧
  (∀ j < 170, Even (∑ q ∈ S, bit q j)) ∧
  (S.filter fun q => nonres q 1019).card = 39 ∧
  ∀ p : ℕ, Nat.Prime p → 1013 ≤ p → p < 8407 →
    ∀ b : ℕ, achieves (C p) (fun _ => True) b ↔
    (if Odd (S.filter fun q => nonres q p).card then 172 else 174) ≤ b) := by
  exact ⟨J12.SS,J12.sub,J12.ssCard,J12.even_columns,count1019,fun p _ _ _ => criterion p⟩
