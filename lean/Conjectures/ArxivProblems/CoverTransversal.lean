import Mathlib
import Conjectures.ArxivProblems.CoverBases

/- A transversal is a basis. Disjointness and the cardinality requirement
force each selected vertex to lie in a unique block. The representative
of the same block in a second transversal gives the exchange. -/
open Finset
set_option maxHeartbeats 1400000 in
theorem Conjectures.ArxivProblems.CoverTransversal : (∀ n : ℕ,
letI := Classical.propDecidable
let U := (Finset.univ : Finset (Fin n))
let S := U.powerset
let hit := fun (H : Finset (Finset (Fin n))) (X : Finset (Fin n)) => ∃ E ∈ H, E ⊆ X
let mass := fun (x : ℝ) (X : Finset (Fin n)) => x ^ X.card * (1-x) ^ (n-X.card)
let rho := fun z : ℝ => 1 - Real.exp (-z)
let tau := fun (q : ℝ) (H : Finset (Finset (Fin n))) =>
  sInf {w : ℝ | ∃ G ∈ S.powerset, ∅ ∉ G ∧ (∀ E ∈ H, hit G E) ∧ w = ∑ T ∈ G, q ^ T.card}
let down := fun D : Finset (Finset (Fin n)) => D.Nonempty ∧ ∀ X ∈ D, ∀ Y ⊆ X, Y ∈ D
let bd := fun (D : Finset (Finset (Fin n))) (X : Finset (Fin n)) => U.filter (fun v => insert v X ∉ D)
∀ (K : Finset (Finset (Fin n))) (p q t : ℝ), down K → 0 < q → 0 < p → p ≤ 1 → p/2 < t → t ≤ p →
let mu := fun (z : ℝ) (D : Finset (Finset (Fin n))) =>
  (∑ X ∈ D, mass (rho z) X) / (∑ X ∈ K, mass (rho z) X)
let bound := fun H : Finset (Finset (Fin n)) =>
  min 1 (tau q H) ≤ 2 * mu t (K.filter (hit H))
(∀ D ⊆ K, down D → mu t D * Real.exp (p/8 * ((bd D ∅ \ bd K ∅).card : ℝ)) ≤ mu (p/8) D ^ 2) →
∀ r : ℕ, 2 ≤ r →
2^300 * q * Real.log (2*(r:ℝ)) ≤ p →
∀ B ∈ S.powerset, B.Nonempty → ∅ ∉ B → B.card < r →
(∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → Disjoint X Y) →
let H := S.filter (fun E => E.card = B.card ∧ ∀ X ∈ B, (E ∩ X).card = 1)
H ⊆ K → bound H) := by
  classical
  intro n U S hit mass rho tau down bd K p q t hk hq hp hp' hl ht mu bound hyp r hr
    hb B _hS hB hn hBr hd H hK
  letI := Classical.propDecidable
  have elig (E : Finset (Fin n)) :
      E ∈ H ↔ E.card = B.card ∧ ∀ X ∈ B, (E ∩ X).card = 1 := by
    simp [H,S,U]
  have pick : ∀ X ∈ B, ∃ v : Fin n, v ∈ X := fun X hx =>
    nonempty_iff_ne_empty.mpr (fun e => hn (e ▸ hx))
  haveI : Nonempty (Fin n) := by
    obtain ⟨X,hx⟩ := hB
    obtain ⟨v,_⟩ := pick X hx
    exact ⟨v⟩
  choose! f hf using pick
  have dist {X Y} (hx : X ∈ B) (hy : Y ∈ B) (h : f X ∈ Y) : X = Y :=
    Classical.byContradiction fun he => disjoint_left.mp (hd X hx Y hy he) (hf X hx) h
  have hex : H.Nonempty := by
    refine ⟨B.image f,(elig _).mpr ⟨card_image_of_injOn ?_,?_⟩⟩
    · intro X hx Y hy he
      exact dist hx hy (he ▸ hf Y hy)
    · intro X hx
      apply card_eq_one.mpr
      refine ⟨f X,?_⟩
      ext y
      simp only [mem_inter,mem_image,mem_singleton]
      constructor
      · rintro ⟨⟨Y,hy,rfl⟩,h⟩
        exact congrArg f (dist hy hx h)
      · rintro rfl
        exact ⟨⟨X,hx,rfl⟩,hf X hx⟩
  have cov {E : Finset (Fin n)} (he : E ∈ H) :
      E = B.biUnion (fun X => E ∩ X) := by
    obtain ⟨hc,hc'⟩ := (elig _).mp he
    symm
    apply eq_of_subset_of_card_le (biUnion_subset.mpr (fun X _ => inter_subset_left))
    have hds : (↑B : Set (Finset (Fin n))).PairwiseDisjoint (fun X => E ∩ X) :=
      fun X hx Y hy hxy => Disjoint.mono inter_subset_right inter_subset_right (hd X hx Y hy hxy)
    rw [card_biUnion hds,hc,sum_congr rfl hc']
    simp
  refine Conjectures.ArxivProblems.CoverBases n K p q t hk hq hp hp' hl ht hyp r hr hb
    H hK hex ?_ ?_ ?_
  · intro he
    have := ((elig _).mp he).1
    exact (card_pos.mpr hB).ne' (this.symm.trans card_empty)
  · intro E he
    rw [((elig _).mp he).1]
    exact Nat.le_sub_one_of_lt hBr
  intro E he F hF
  have hme := (elig _).mp he
  have hmf := (elig _).mp hF
  refine ⟨hme.1.trans hmf.1.symm,?_⟩
  intro v hv
  obtain ⟨hvE,hvF⟩ := mem_sdiff.mp hv
  obtain ⟨X,hx,hv'⟩ := mem_biUnion.mp ((cov he) ▸ hvE : v ∈ B.biUnion (fun X => E ∩ X))
  have hvX := (mem_inter.mp hv').2
  obtain ⟨w,hw⟩ := card_eq_one.mp (hmf.2 X hx)
  have hw' : w ∈ F ∩ X := hw.symm ▸ mem_singleton_self w
  obtain ⟨hwF,hwX⟩ := mem_inter.mp hw'
  have hvw : v ≠ w := fun e => hvF (e.symm ▸ hwF)
  have hv0 : E ∩ X = {v} := by
    obtain ⟨z,hz⟩ := card_eq_one.mp (hme.2 X hx)
    rw [hz] at hv'
    exact hz.trans (congrArg singleton (mem_singleton.mp hv').symm)
  have hwE : w ∉ E := by
    intro h
    have : w ∈ E ∩ X := mem_inter.mpr ⟨h,hwX⟩
    rw [hv0] at this
    exact hvw (mem_singleton.mp this).symm
  refine ⟨w,mem_sdiff.mpr ⟨hwF,hwE⟩,(elig _).mpr ⟨?_,?_⟩⟩
  · rw [card_insert_of_notMem (fun h => hwE (mem_erase.mp h).2),card_erase_of_mem hvE,
      Nat.sub_add_cancel (card_pos.mpr ⟨_,hvE⟩),hme.1]
  intro Y hy
  by_cases heq : X = Y
  · subst Y
    have hs : insert w (E.erase v) ∩ X = {w} := by
      ext a
      simp only [mem_inter,mem_insert,mem_erase,mem_singleton]
      constructor
      · rintro ⟨h|⟨hne,he⟩,hx⟩
        · exact h
        · have hax : a ∈ E ∩ X := mem_inter.mpr ⟨he,hx⟩
          rw [hv0] at hax
          exact False.elim (hne (mem_singleton.mp hax))
      · rintro rfl
        exact ⟨Or.inl rfl,hwX⟩
    rw [hs,card_singleton]
  have hvy := disjoint_left.mp (hd X hx Y hy heq) hvX
  have hwy := disjoint_left.mp (hd X hx Y hy heq) hwX
  have hh : insert w (E.erase v) ∩ Y = E ∩ Y := by
    ext a
    simp only [mem_inter,mem_insert,mem_erase]
    constructor
    · rintro ⟨h|⟨_,h⟩,hy⟩
      · exact False.elim (hwy (h ▸ hy))
      · exact ⟨h,hy⟩
    · rintro ⟨h,hy⟩
      exact ⟨Or.inr ⟨fun e => hvy (e ▸ hy),h⟩,hy⟩
  rw [hh]
  exact hme.2 Y hy
