import Conjectures.TriangleLogSaving.Jg05.Base
import Conjectures.TriangleLogSaving.Jg05.Clique
import Conjectures.TriangleLogSaving.Jg05.Sparse

namespace Conjectures.TriangleLogSaving.Jg05Proof
open Finset Matrix
open scoped BigOperators

noncomputable section
open scoped Classical

private theorem kRow_le_gen (i : ℕ) (hi : i < 177) :
    ∃ g < 44, (i < 168 → g < 35) ∧ (168 ≤ i → g = 35 + (i - 168)) ∧ kRow i ⊆ genRow g := by
  by_cases h168 : i < 168
  · refine ⟨label i, by have := label_lt h168; omega, fun _ => label_lt h168, fun h => by omega, ?_⟩
    have hlt := label_lt h168
    have hg : genRow (label i) = kRow (label i) := by simp [genRow, genMask, hlt, kRow]
    rw [hg]; exact par_sub h168
  · refine ⟨35 + (i - 168), by omega, fun h => by omega, fun _ => rfl, ?_⟩
    have hg : genRow (35 + (i - 168)) = kRow i := by
      have hge : ¬ (35 + (i - 168) < 35) := by omega
      simp only [genRow, genMask, hge, ↓reduceIte, show 168 + (35 + (i - 168) - 35) = i by omega, kRow]
    rw [hg]

private theorem recover_all {e : ℕ} {m d : ℕ → ℝ} (h : Scene e m d) : ∀ x ∈ D, d x = 0 := by
  by_cases hs : ∀ i ∈ active e d, ∀ j ∈ active e d, touch i j
  · exact recover_clique h hs
  push Not at hs
  obtain ⟨i, hi, j, hj, hno⟩ := hs
  have hdisj : Disjoint (kRow i) (kRow j) := not_not.mp hno
  have hsub := full_half h (kRow_sub i) (kRow_sub j) (h.bal i hi) (h.bal j hj) hdisj
  have hilt := mem_range.mp (act_in e d hi)
  have hjlt := mem_range.mp (act_in e d hj)
  obtain ⟨ga, hga, hga1, hga2, hsa⟩ := kRow_le_gen i hilt
  obtain ⟨gb, hgb, hgb1, hgb2, hsb⟩ := kRow_le_gen j hjlt
  have hne_both : ga < 35 ∨ ga ≠ gb := by
    by_cases h1 : ga < 35
    · exact .inl h1
    · right
      have hi168 : 168 ≤ i := by by_contra hlt; exact h1 (hga1 (by omega))
      intro heq
      have hj168 : 168 ≤ j := by by_contra hlt; exact h1 (heq ▸ hgb1 (by omega))
      have hij : i = j := by have := hga2 hi168; have := hgb2 hj168; omega
      subst hij
      have hemp : kRow i = ∅ := by simpa using disjoint_self.mp hdisj
      exact kRow_ne_empty hilt hemp
  have hsubG : live m ⊆ genRow ga ∪ genRow gb := hsub.trans (union_subset_union hsa hsb)
  rcases le_total ga gb with hle | hle
  · exact recover_bucket h hga hgb hle (by rcases hne_both with h1 | h2; exact .inl h1; exact .inr (by omega)) hsubG
  · rw [union_comm] at hsubG
    exact recover_bucket h hgb hga hle (by
      rcases hne_both with h1 | h2
      · exact .inl (by omega)
      · exact .inr (by omega)) hsubG

private theorem sSum_eq (U : Finset ℕ) (hU : U ⊆ D) (f : ℕ → ℝ) :
    (∑ x ∈ D, if x ∈ U then -f x else f x) = (∑ x ∈ D, f x) - 2 * (∑ x ∈ U, f x) := by
  have he (x : ℕ) : (if x ∈ U then -f x else f x) = f x - 2 * (if x ∈ U then f x else 0) := by
    split_ifs <;> ring
  simp_rw [he]
  rw [sum_sub_distrib, ← mul_sum, sum_ite_mem, inter_eq_right.mpr hU]

set_option maxRecDepth 4096 in
private theorem robust_KFam :
    ∀ E ∈ KFam, ∀ w v : ℕ → ℝ,
      ((∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card) →
      ((∀ x ∈ D, 0 ≤ v x) ∧ 3 ≤ (D.filter fun x => 0 < v x).card) →
      (∀ U ∈ KFam.erase E,
        (∑ x ∈ D, if x ∈ U then -w x else w x) ^ 2 = (∑ x ∈ D, if x ∈ U then -v x else v x) ^ 2) →
      ∀ i ∈ D, w i = v i := by
  intro E hE w v ⟨hw0, hwc⟩ ⟨hv0, _⟩ hsq
  let m : ℕ → ℝ := fun x => w x + v x
  let d : ℕ → ℝ := fun x => w x - v x
  have hnn : ∀ x ∈ D, 0 ≤ m x := fun x hx => add_nonneg (hw0 x hx) (hv0 x hx)
  have hlive_sub : D.filter (fun x => 0 < w x) ⊆ live m := fun x hx => by
    obtain ⟨hxD, hxw⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hxD, add_pos_of_pos_of_nonneg hxw (hv0 x hxD)⟩
  have hsize : 3 ≤ (live m).card := hwc.trans (card_le_card hlive_sub)
  have hincl : diff d ⊆ live m := fun x hx => by
    obtain ⟨hxD, hxd⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hxD, ?_⟩
    have hw := hw0 x hxD; have hv := hv0 x hxD
    by_contra hle; push Not at hle
    have : w x = 0 ∧ v x = 0 := ⟨by linarith, by linarith⟩
    exact hxd (by simp [d, this.1, this.2])
  have hmass_pos : 0 < ∑ x ∈ D, m x := by
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (live m).card)
    obtain ⟨hxD, hxm⟩ := mem_filter.mp hx
    exact lt_of_lt_of_le hxm (single_le_sum hnn hxD)
  have hfac (U : Finset ℕ) (hU : U ∈ KFam.erase E) :
      (∑ x ∈ D, if x ∈ U then -m x else m x) = 0 ∨ (∑ x ∈ D, if x ∈ U then -d x else d x) = 0 := by
    have h1 := hsq U hU
    have hadd : (∑ x ∈ D, if x ∈ U then -w x else w x) + (∑ x ∈ D, if x ∈ U then -v x else v x) =
        ∑ x ∈ D, if x ∈ U then -m x else m x := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun x _ => ?_; split_ifs <;> simp [m] <;> ring
    have hsub : (∑ x ∈ D, if x ∈ U then -w x else w x) - (∑ x ∈ D, if x ∈ U then -v x else v x) =
        ∑ x ∈ D, if x ∈ U then -d x else d x := by
      rw [← sum_sub_distrib]; refine sum_congr rfl fun x _ => ?_; split_ifs <;> simp [d] <;> ring
    have hmul : (∑ x ∈ D, if x ∈ U then -m x else m x) * (∑ x ∈ D, if x ∈ U then -d x else d x) = 0 := by
      rw [← hadd, ← hsub]; linarith
    exact mul_eq_zero.mp hmul
  have hz : ∑ x ∈ D, d x = 0 := by
    by_cases hE0 : E = ∅
    · have hDin : D ∈ KFam.erase E := mem_erase.mpr ⟨hE0.symm ▸ empty_ne_D.symm,
        mem_insert_of_mem (mem_insert_self _ _)⟩
      rcases hfac D hDin with hm | hd
      · rw [sSum_eq D Subset.rfl m] at hm; linarith
      · rw [sSum_eq D Subset.rfl d] at hd; linarith
    · have h0in : (∅ : Finset ℕ) ∈ KFam.erase E := mem_erase.mpr ⟨Ne.symm hE0, mem_insert_self _ _⟩
      rcases hfac ∅ h0in with hm | hd
      · rw [sSum_eq ∅ (empty_subset _) m, sum_empty] at hm; linarith
      · rw [sSum_eq ∅ (empty_subset _) d, sum_empty] at hd; linarith
  let eIdx : ℕ := if h : ∃ i < 177, E = kRow i then Classical.choose h else 177
  have hScene : Scene eIdx m d := by
    refine ⟨hnn, hincl, hsize, hz, fun i hi => ?_⟩
    obtain ⟨hie, hsc⟩ := mem_filter.mp hi
    obtain ⟨hne, hilt⟩ := mem_erase.mp hie
    have hilt' := mem_range.mp hilt
    have hneE : kRow i ≠ E := by
      intro hEq
      have hex : ∃ j < 177, E = kRow j := ⟨i, hilt', hEq.symm⟩
      have hc := Classical.choose_spec hex
      have heqIdx : eIdx = Classical.choose hex := by simp only [eIdx, hex, ↓reduceDIte]
      have hij : i = Classical.choose hex := kRow_inj hilt' hc.1 (hEq.trans hc.2)
      exact hne (hij.trans heqIdx.symm)
    have hmem : kRow i ∈ KFam.erase E :=
      mem_erase.mpr ⟨hneE, mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hilt))⟩
    rcases hfac (kRow i) hmem with hm | hd
    · rw [sSum_eq (kRow i) (kRow_sub i) m] at hm; unfold Half; linarith
    · rw [sSum_eq (kRow i) (kRow_sub i) d, hz] at hd
      exact absurd (by unfold score; linarith) hsc
  have h0 := recover_all hScene
  intro i hi
  have := h0 i hi
  dsimp only [d] at this
  linarith

end

theorem jg05_main : (open scoped Classical in
    let good := fun (D0 : Finset ℕ) (w : ℕ → ℝ) =>
      (∀ x ∈ D0, 0 ≤ w x) ∧ 3 ≤ (D0.filter fun x => 0 < w x).card
    let sq := fun (D0 U : Finset ℕ) (w : ℕ → ℝ) =>
      (∑ x ∈ D0, if x ∈ U then -w x else w x) ^ 2
    let robust := fun (D0 : Finset ℕ) (H0 : Finset (Finset ℕ)) =>
      ∀ E ∈ H0, ∀ w v : ℕ → ℝ, good D0 w → good D0 v →
        (∀ U ∈ H0.erase E, sq D0 U w = sq D0 U v) → ∀ i ∈ D0, w i = v i
    let seeds0 : ℕ → Finset (ℕ × ℕ) := fun i =>
      if i = 0 then {(0,0),(29,1),(34,2)} else
      if i = 1 then {(29,1),(21,3),(2,4)} else
      if i = 2 then {(34,2),(21,4),(12,3)} else
      if i = 3 then {(0,4),(15,4),(2,3)} else {(0,4),(8,3),(23,3)}
    let D0 := Finset.range 175 \ {105,109,115,129}
    let row0 := fun r : ℕ => D0.filter fun x =>
      ∃ e ∈ seeds0 (x / 35), (e.1 + x % 35) % 35 = r % 35 ∧ (r / 35 = 0 ∨ e.2 = r / 35)
    let H0 := (Finset.range 175).image row0
    let bad0 := fun S : Finset ℕ => H0.filter fun U => Odd (U ∩ S).card
    let fixed0 := fun S : Finset ℕ => H0 \ bad0 S
    let fits := fun (S : Finset ℕ) (K : Finset (Finset ℕ)) =>
      S ∈ D0.powersetCard 80 ∧ (bad0 S).card = 7 ∧ K ⊆ D0.powerset ∧
      fixed0 S ⊆ K ∧ (∀ U ∈ K, Even (U ∩ S).card)
    ∃ S K, fits S K ∧ K.card = 179 ∧ robust D0 K) :=
  ⟨S0, KFam, fits_S0_KFam, card_KFam, robust_KFam⟩

end Conjectures.TriangleLogSaving.Jg05Proof

theorem Conjectures.TriangleLogSaving.Jg05 : (open scoped Classical in
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let robust := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ E ∈ H, ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ U ∈ H.erase E, sq D U w = sq D U v) → ∀ i ∈ D, w i = v i
let seeds : ℕ → Finset (ℕ × ℕ) := fun i =>
  if i = 0 then {(0,0),(29,1),(34,2)} else
  if i = 1 then {(29,1),(21,3),(2,4)} else
  if i = 2 then {(34,2),(21,4),(12,3)} else
  if i = 3 then {(0,4),(15,4),(2,3)} else {(0,4),(8,3),(23,3)}
let D := Finset.range 175 \ {105,109,115,129}
let row := fun r : ℕ => D.filter fun x =>
  ∃ e ∈ seeds (x / 35), (e.1 + x % 35) % 35 = r % 35 ∧ (r / 35 = 0 ∨ e.2 = r / 35)
let H := (Finset.range 175).image row
let bad := fun S : Finset ℕ => H.filter fun U => Odd (U ∩ S).card
let fixed := fun S : Finset ℕ => H \ bad S
let fits := fun (S : Finset ℕ) (K : Finset (Finset ℕ)) =>
  S ∈ D.powersetCard 80 ∧ (bad S).card = 7 ∧ K ⊆ D.powerset ∧
  fixed S ⊆ K ∧ (∀ U ∈ K, Even (U ∩ S).card)
∃ S K, fits S K ∧ K.card = 179 ∧ robust D K) :=
  Conjectures.TriangleLogSaving.Jg05Proof.jg05_main
