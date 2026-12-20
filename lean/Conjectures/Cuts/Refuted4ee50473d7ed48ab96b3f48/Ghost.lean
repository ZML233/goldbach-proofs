import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.GhostBase
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
Eliminate collisions with the primes prescribed at other sources.  A tag
can exclude only one state in each narrow band.  Conversely, for a fixed
pair of distinct sites, their distance allows at most two excluding tags.
-/

namespace Drift

open Finset Filter

variable {S B C : Finset ℕ} {W M p q y z t : ℕ}

/-- Positions at which using the label of y would create an unwanted factor. -/
def Bad (S : Finset ℕ) (y p : ℕ) := S.filter (fun w => y ≠ w ∧ y ≡ w [MOD p])

theorem mem_bad : z ∈ Bad S y p ↔ z ∈ S ∧ y ≠ z ∧ y ≡ z [MOD p] :=
  mem_filter

theorem bad_card (hp : 100*W < p)
    (hb : ∀ x ∈ S, ∃ a ∈ B, a ≤ x ∧ x ≤ a+100*W) :
    (Bad S y p).card ≤ B.card := by
  let fiber (a : ℕ) := (Bad S y p).filter (fun x => a ≤ x ∧ x ≤ a+100*W)
  have hcover : Bad S y p ⊆ B.biUnion fiber := by
    intro x hx
    obtain ⟨a,ha,hl,hu⟩ := hb x (mem_bad.mp hx).1
    exact mem_biUnion.mpr ⟨a, ha, mem_filter.mpr ⟨hx, hl, hu⟩⟩
  have hf (a : ℕ) : (fiber a).card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨hbu, hlu, hru⟩ := mem_filter.mp hu
    obtain ⟨hbv, hlv, hrv⟩ := mem_filter.mp hv
    have hc := (mem_bad.mp hbu).2.2.symm.trans (mem_bad.mp hbv).2.2
    exact hc.eq_of_abs_lt (abs_lt.mpr (by omega))
  exact (card_le_card hcover).trans (card_biUnion_le.trans
    ((sum_le_sum fun a _ => hf a).trans_eq (by simp)))

private theorem shifts (hy : p + 20 ≤ y) (hz : z ∈ Out y p) :
    ∃ u ∈ Icc 2 20, u ≠ 11 ∧ (z + 11 = y + p + u ∨ z + p + 11 = y + u) := by
  rcases mem_union.mp hz with hr | hl
  · obtain ⟨u, hu, rfl⟩ := mem_image.mp hr
    obtain ⟨ha, hb, hc, _⟩ := Local.limits_right hu
    exact ⟨u, mem_Icc.mpr ⟨ha, hb⟩, hc, Or.inl (by omega)⟩
  · obtain ⟨u, hu, rfl⟩ := mem_image.mp hl
    obtain ⟨ha, hb, hc, _⟩ := Local.limits_left hu
    exact ⟨u, mem_Icc.mpr ⟨ha, hb⟩, hc, Or.inr (by omega)⟩

theorem out_not_congruent (hp : 20 < p) (hy : p+20 ≤ y) (hz : z ∈ Out y p) :
    ¬ y ≡ z [MOD p] := by
  intro he
  obtain ⟨u, hu, hne, hor⟩ := shifts hy hz
  obtain ⟨ha,hb⟩ := mem_Icc.mp hu
  have h (x : ℕ) : x ≡ x + p [MOD p] :=
    (Nat.modEq_iff_dvd' (Nat.le_add_right x p)).mpr (by simp)
  rcases hor with h₁ | h₂
  · have hh := ((h y).symm.trans he).eq_of_abs_lt (abs_lt.mpr (by omega))
    omega
  · have hh := (he.trans (h z)).eq_of_abs_lt (abs_lt.mpr (by omega))
    omega

theorem bad_disjoint (S : Finset ℕ) (hp : 20 < p) (hy : p+20 ≤ y) :
    Disjoint (insert y (Out y p)) (Bad S y p) := by
  apply disjoint_left.mpr
  intro w hw hb
  rcases mem_insert.mp hw with rfl | ha
  · exact (mem_bad.mp hb).2.1 rfl
  · exact out_not_congruent hp hy ha (mem_bad.mp hb).2.2

private theorem three_large {a b c : ℕ} (hm : 100 ≤ M)
    (ha : M/2 ≤ a) (hb : M/2 ≤ b) (hc : M/2 ≤ c) :
    M^2 < a*b*c := by
  calc
    M^2 = M*M := pow_two M
    _ ≤ 3*a*(3*b) := Nat.mul_le_mul (by omega) (by omega)
    _ = a*b*9 := by ring
    _ < a*b*c := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos (by omega) (by omega))

private theorem two_divisors (hm : 100 ≤ M) {d : ℕ} (hd : 0 < d) (hu : d ≤ M^2)
    (hf : ∀ p ∈ C, p.Prime ∧ M/2 ≤ p ∧ p ∣ d) :
    C.card ≤ 2 := by
  by_contra! h
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := two_lt_card.mp h
  obtain ⟨pa,la,da⟩ := hf a ha
  obtain ⟨pb,lb,db⟩ := hf b hb
  obtain ⟨pc,lc,dc⟩ := hf c hc
  have hab' := (Nat.coprime_primes pa pb).mpr hab
  have hac' := (Nat.coprime_primes pa pc).mpr hac
  have hbc' := (Nat.coprime_primes pb pc).mpr hbc
  have hd' := (hac'.mul_left hbc').mul_dvd_of_dvd_of_dvd
    (hab'.mul_dvd_of_dvd_of_dvd da db) dc
  exact (three_large hm la lb lc).not_ge ((Nat.le_of_dvd hd hd').trans hu)

private theorem bad_overlap (hm : 100 ≤ M)
    (hs : ∀ w ∈ S, w ≤ M^2) (hy : y ∈ S)
    (hc : ∀ p ∈ C, p.Prime ∧ M/2 ≤ p) :
    (C.filter fun p => q ∈ Bad S y p).card ≤ 2 := by
  by_cases hq : q ∈ S ∧ y ≠ q
  · have hy' := hs y hy
    have hq' := hs q hq.1
    rcases lt_or_gt_of_ne hq.2 with hl | hr
    · apply two_divisors hm (Nat.sub_pos_of_lt hl) ((Nat.sub_le _ _).trans hq')
      intro p hp
      obtain ⟨hp, he⟩ := mem_filter.mp hp
      exact ⟨(hc p hp).1, (hc p hp).2, (Nat.modEq_iff_dvd' hl.le).mp (mem_bad.mp he).2.2⟩
    · apply two_divisors hm (Nat.sub_pos_of_lt hr) ((Nat.sub_le _ _).trans hy')
      intro p hp
      obtain ⟨hp, he⟩ := mem_filter.mp hp
      exact ⟨(hc p hp).1, (hc p hp).2, (Nat.modEq_iff_dvd' hr.le).mp (mem_bad.mp he).2.2.symm⟩
  · rw [filter_eq_empty_iff.mpr (fun p _ h => hq ⟨(mem_bad.mp h).1, (mem_bad.mp h).2.1⟩)]
    decide

private theorem two_images (f g : ℕ → ℕ) :
    ((Icc 2 20).image f ∪ (Icc 2 20).image g).card ≤ 38 := by
  refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
  rw [Nat.card_Icc]

theorem ghost_out_card (y p : ℕ) : (Out y p).card ≤ 7 :=
  (card_union_le (R y p) (Lft y p)).trans
    ((Nat.add_le_add card_image_le card_image_le).trans (Local.card_le y))

private theorem fixed_source (hm : 100 ≤ M)
    (hs : ∀ w ∈ S, w ≤ M^2) (hy : y ∈ S)
    (hc : ∀ p ∈ C, p.Prime ∧ M/2 ≤ p ∧ p+20 ≤ y) :
    (C.filter fun p => q ∈ (Out y p ∩ S) ∪ Bad S y p).card ≤ 100 := by
  let f (u : ℕ) := q+11-(y+u)
  let g (u : ℕ) := y+u-(q+11)
  have hf : (C.filter fun p => q ∈ (Out y p ∩ S) ∪ Bad S y p) ⊆
      ((Icc 2 20).image f ∪ (Icc 2 20).image g) ∪ (C.filter fun p => q ∈ Bad S y p) := by
    intro p hp
    obtain ⟨hp, hx⟩ := mem_filter.mp hp
    rcases mem_union.mp hx with ho | hb
    · apply mem_union_left
      obtain ⟨u, hu, _, hl | hr⟩ := shifts (hc p hp).2.2 (mem_inter.mp ho).1
      · exact mem_union_left _ (mem_image.mpr ⟨u, hu, by unfold f; omega⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨u, hu, by unfold g; omega⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,hb⟩)
  have h2 := bad_overlap (q := q) hm hs hy (C := C) (fun p hp => ⟨(hc p hp).1,(hc p hp).2.1⟩)
  exact (card_le_card hf).trans ((card_union_le _ _).trans
    ((Nat.add_le_add (two_images f g) h2).trans (by decide)))

private theorem fixed_label {C : ℕ → Finset ℕ}
    (hc : ∀ y ∈ S, ∀ p ∈ C y, p+20 ≤ y) :
    (S.filter fun y => p ∈ C y ∧ q ∈ Out y p ∩ S).card ≤ 100 := by
  let f (u : ℕ) := q+11-(p+u)
  let g (u : ℕ) := q+p+11-u
  apply le_trans _ ((two_images f g).trans (by decide : 38 ≤ 100))
  apply card_le_card
  intro y hy
  obtain ⟨hy,hp,hq⟩ := mem_filter.mp hy
  obtain ⟨u, hu, _, hl | hr⟩ := shifts (hc y hy p hp) (mem_inter.mp hq).1
  · exact mem_union_left _ (mem_image.mpr ⟨u, hu, by unfold f; omega⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨u, hu, by unfold g; omega⟩)

private theorem scale (ht : 1 ≤ t) : 256*2^(t^2) ≤ 2^(256*t^2) := by
  have h := Nat.one_le_pow 2 t ht
  rw [show (256 : ℕ) = 2^8 from rfl, ← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  norm_num
  omega

theorem selectable_of_pos (ht : 1 ≤ t) (h : Matching.Supply t) : Selectable t := by
  let W := 2^(t^2)
  let M := 2^(256*t^2)
  have hW : 1 ≤ W := Nat.one_le_pow _ _ (by decide)
  have hm : 256*W ≤ M := scale ht
  have hm' : 100 ≤ M := by omega
  intro S z C hz hsz hs hb hc hp
  obtain ⟨B,hB,hcov⟩ := hb
  let T := fun y p => Out y p ∩ S
  have local_ok (y) (hy : y ∈ S) (p) (hpy : p ∈ C y) :
      T y p ⊆ S ∧ (T y p).card ≤ 7 ∧ y ∉ T y p ∧ (Bad S y p).card ≤ t^5 ∧
      Disjoint (insert y (T y p)) (Bad S y p) := by
    obtain ⟨_, hl, hd⟩ := hp y hy p hpy
    change M/2 ≤ p at hl
    have hb := bad_card (y := y) (p := p) (by omega : 100*W < p) hcov
    have hi : T y p ⊆ Out y p := inter_subset_left
    have hp' : 20 < p := by omega
    exact ⟨inter_subset_right, (card_le_card hi).trans (ghost_out_card y p),
      fun hy' => out_not_congruent hp' hd (hi hy') (Nat.ModEq.refl y),
      hb.trans hB, (bad_disjoint S hp' hd).mono_left (insert_subset_insert _ hi)⟩
  obtain ⟨A, f, ha, hza, hinj, hf⟩ := h S z C T (Bad S) hz hsz hc local_ok
    (fun y hy _ => fixed_source hm' hs hy (hp y hy))
    (fun _ _ => fixed_label (fun y hy p hpy => (hp y hy p hpy).2.2))
  refine ⟨A, f, ha, hza, hinj, fun y hy => ⟨(hf y hy).1, (hf y hy).2.1⟩, ?_⟩
  intro y hy w hw hn he
  exact disjoint_left.mp (hf y hy).2.2 hw (mem_bad.mpr ⟨ha hw, hn, he⟩)

theorem selectable : ∀ᶠ t : ℕ in atTop, Matching.Supply t → Selectable t :=
  (eventually_ge_atTop 1).mono fun _ ht => selectable_of_pos ht

end Drift
