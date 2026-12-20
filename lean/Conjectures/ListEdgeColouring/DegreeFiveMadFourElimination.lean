import Mathlib
import Conjectures.ListEdgeColouring.DegreeFiveLocalSumAndBipartitePeel

set_option maxHeartbeats 2000000 in
theorem Conjectures.ListEdgeColouring.DegreeFiveMadFourElimination : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Color : Type := E → ℕ
    let Loop : Prop := ∀ e, ¬ (ends e).IsDiag
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Fits : SetE → Lists → Color → Prop := fun S L c => Proper S c ∧ ∀ e ∈ S, c e ∈ L e
    let Sol : SetE → Lists → Prop := fun S L => ∃ c, Fits S L c
    let Exact : SetE → ℕ → Lists → Prop := fun S k L => ∀ e ∈ S, (L e).card = k
    let Star : SetE → V → SetE := fun S v => S.filter (fun e => v ∈ ends e)
    let DegBound : SetE → ℕ → Prop := fun S k => ∀ v : V, (Star S v).card ≤ k
    let Par : SetE → E → SetE := fun S e => S.filter (fun f => ends f = ends e)
    let Simple : SetE → Prop := fun S => ∀ e ∈ S, (Par S e).card = 1
    let ActV : SetE → Finset V := fun S => S.biUnion (fun e => (ends e).toFinset)
    let Bip : SetE → Prop := fun S => ∃ p : V → Bool, ∀ e ∈ S, ∀ u ∈ ends e, ∀ v ∈ ends e, u ≠ v → p u ≠ p v
    let BKWRed : SetE → Prop := fun S =>
      ∃ F ⊆ S, F.Nonempty ∧ Bip F ∧
        ∀ e ∈ F, ∀ u v, ends e = s(u, v) →
          (Star S u).card + (Star (S \ F) v).card ≤ 6 ∧
          (Star S v).card + (Star (S \ F) u).card ≤ 6
    (Loop →
      (∀ (S : SetE),
        DegBound S 5 →
        (∃ v ∈ ActV S, (Star S v).card = 5) →
        (∀ e ∈ S, ∀ u v, ends e = s(u, v) → 8 ≤ (Star S u).card + (Star S v).card) →
        ¬ BKWRed S →
        4 * (ActV S).card + 2 ≤ 2 * S.card) ∧
      (∀ (S : SetE) (L : Lists),
        Simple S → DegBound S 5 → Exact S 6 L →
        (∀ T ⊆ S, 2 * T.card ≤ 4 * (ActV T).card) →
        Sol S L))) := by
  classical
  intro V E _ ends SetE Lists Color Loop Adj Proper Fits Sol Exact Star DegBound Par Simple ActV Bip BKWRed loopless
  have active {T : Finset E} {e : E} (he : e ∈ T) {v : V} (hv : v ∈ ends e) :
      v ∈ ActV T :=
    Finset.mem_biUnion.mpr ⟨e, he, Sym2.mem_toFinset.mpr hv⟩
  have incidences (T : Finset E) (U : Finset V) :
      ∑ v ∈ U, (Star T v).card = ∑ e ∈ T, (U.filter (fun v => v ∈ ends e)).card := by
    simp only [Star, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
  have dense (S : Finset E) (degree : DegBound S 5)
      (top : ∃ v ∈ ActV S, (Star S v).card = 5)
      (endpoint : ∀ e ∈ S, ∀ u v, ends e = s(u, v) →
        8 ≤ (Star S u).card + (Star S v).card)
      (irreducible : ¬ BKWRed S) : 4 * (ActV S).card + 2 ≤ 2 * S.card := by
    let d (v : V) := (Star S v).card
    let X := (ActV S).filter (fun v => d v = 3)
    let Y := (ActV S).filter (fun v => d v = 5)
    have degrees : (∑ v ∈ ActV S, d v) = 2 * S.card := by
      refine (incidences S (ActV S)).trans ?_
      calc
        _ = ∑ _e ∈ S, (2 : ℕ) := by
          refine Finset.sum_congr rfl fun e he => ?_
          have h : (ActV S).filter (fun v => v ∈ ends e) = (ends e).toFinset := by
            ext v
            rw [Finset.mem_filter, Sym2.mem_toFinset]
            exact ⟨And.right, fun hv => ⟨active he hv, hv⟩⟩
          rw [h, Sym2.card_toFinset_of_not_isDiag _ (loopless e)]
        _ = 2 * S.card := by simp [Nat.mul_comm]
    have balance : 2 * S.card + X.card = 4 * (ActV S).card + Y.card := by
      have pointwise (v : V) (hv : v ∈ ActV S) :
          d v + (if d v = 3 then 1 else 0) = 4 + (if d v = 5 then 1 else 0) := by
        obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hv
        obtain ⟨w, heq⟩ := Sym2.mem_iff_exists.mp (Sym2.mem_toFinset.mp hve)
        have hvw : 8 ≤ d v + d w := endpoint e he v w heq
        have hu : d w ≤ 5 := degree w
        have hd : d v ≤ 5 := degree v
        split_ifs <;> omega
      have hs := Finset.sum_congr rfl pointwise
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, degrees] at hs
      simpa only [X, Y, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
        Nat.mul_one, Nat.mul_comm 4] using hs
    let F := S.filter fun e => ∃ v, v ∈ ends e ∧ d v = 3
    have paired {e : E} (he : e ∈ F) {u v : V} (eq : ends e = s(u, v)) :
        (d u = 3 ∧ d v = 5) ∨ (d u = 5 ∧ d v = 3) := by
      obtain ⟨hes, w, hw, hd⟩ := Finset.mem_filter.mp he
      have h : 8 ≤ d u + d v := endpoint e hes u v eq
      have hu : d u ≤ 5 := degree u
      have hv : d v ≤ 5 := degree v
      rw [eq, Sym2.mem_iff] at hw
      rcases hw with rfl | rfl <;> omega
    have lowEdges : 3 * X.card ≤ F.card := by
      calc
        3 * X.card = ∑ _v ∈ X, (3 : ℕ) := by simp [Nat.mul_comm]
        _ = ∑ v ∈ X, (Star S v).card :=
          Finset.sum_congr rfl fun _ hv => (Finset.mem_filter.mp hv).2.symm
        _ = ∑ e ∈ S, (X.filter (fun v => v ∈ ends e)).card := incidences S X
        _ ≤ ∑ e ∈ S, if ∃ v, v ∈ ends e ∧ d v = 3 then 1 else 0 := by
          refine Finset.sum_le_sum fun e he => ?_
          split
          · refine Finset.card_le_one.mpr ?_
            intro u hu v hv
            obtain ⟨huX, hue⟩ := Finset.mem_filter.mp hu
            obtain ⟨hvX, hve⟩ := Finset.mem_filter.mp hv
            by_contra ne
            have h : 8 ≤ d u + d v := endpoint e he u v
              ((Sym2.mem_and_mem_iff ne).mp ⟨hue, hve⟩)
            rw [(Finset.mem_filter.mp huX).2, (Finset.mem_filter.mp hvX).2] at h
            omega
          · rename_i none
            apply Nat.le_of_eq
            apply Finset.card_eq_zero.mpr
            exact Finset.eq_empty_of_forall_notMem fun v hv =>
              none ⟨v, (Finset.mem_filter.mp hv).2,
                (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2⟩
        _ = F.card := by rw [← Finset.sum_filter]; simp [F]
    have vertexBound : (ActV F).card ≤ X.card + Y.card := by
      apply le_trans _ (Finset.card_union_le X Y)
      apply Finset.card_le_card
      intro u hu
      obtain ⟨e, he, hue⟩ := Finset.mem_biUnion.mp hu
      have hm := Sym2.mem_toFinset.mp hue
      obtain ⟨v, huv⟩ := Sym2.mem_iff_exists.mp hm
      have hs := active (Finset.mem_filter.mp he).1 hm
      rcases paired he huv with h | h
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hs, h.1⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hs, h.1⟩))
    have edgeBound (T : Finset E) : T ⊆ F → T.card ≤ (ActV T).card := by
      induction T using Finset.strongInductionOn with
      | _ T ih =>
        intro ht
        have sub : T ⊆ S := ht.trans (Finset.filter_subset _ _)
        rcases T.eq_empty_or_nonempty with h | hn
        · rw [h, Finset.card_empty]; exact Nat.zero_le _
        by_cases leaf : ∃ v ∈ ActV T, (Star T v).card ≤ 1
        · obtain ⟨v, hv, hv1⟩ := leaf
          obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hv
          have drop : ActV (T.erase e) ⊆ (ActV T).erase v := by
            intro w hw
            obtain ⟨f, hf, hwf⟩ := Finset.mem_biUnion.mp hw
            obtain ⟨hne, hfT⟩ := Finset.mem_erase.mp hf
            refine Finset.mem_erase.mpr ⟨?_, active hfT (Sym2.mem_toFinset.mp hwf)⟩
            rintro rfl
            exact hne (Finset.card_le_one.mp hv1 f
              (Finset.mem_filter.mpr ⟨hfT, Sym2.mem_toFinset.mp hwf⟩) e
              (Finset.mem_filter.mpr ⟨he, Sym2.mem_toFinset.mp hve⟩))
          have hsm := (ih _ (Finset.erase_ssubset he)
            ((Finset.erase_subset _ _).trans ht)).trans (Finset.card_le_card drop)
          rw [Finset.card_erase_of_mem he, Finset.card_erase_of_mem hv] at hsm
          have hp := Finset.card_pos.mpr (show (ActV T).Nonempty from ⟨v, hv⟩)
          omega
        exfalso
        apply irreducible
        refine ⟨T, sub, hn, ?_, ?_⟩
        · refine ⟨fun v => decide (d v = 3), ?_⟩
          intro e he u hu v hv hne
          rcases paired (ht he) ((Sym2.mem_and_mem_iff hne).mp ⟨hu, hv⟩) with h | h <;>
            simp [h.1, h.2]
        · have removed (v : V) (hv : v ∈ ActV T) :
              (Star (S \ T) v).card + 2 ≤ d v := by
            have two : 2 ≤ (Star T v).card := by
              by_contra bad
              exact leaf ⟨v, hv, by omega⟩
            have eq : Star (S \ T) v = Star S v \ Star T v := by
              ext e
              constructor
              · intro h
                obtain ⟨hst, hvx⟩ := Finset.mem_filter.mp h
                obtain ⟨hs, ht'⟩ := Finset.mem_sdiff.mp hst
                exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hs, hvx⟩,
                  fun ht'' => ht' (Finset.mem_filter.mp ht'').1⟩
              · intro h
                obtain ⟨hs, ht'⟩ := Finset.mem_sdiff.mp h
                obtain ⟨hse, hvx⟩ := Finset.mem_filter.mp hs
                exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hse, fun ht'' =>
                  ht' (Finset.mem_filter.mpr ⟨ht'', hvx⟩)⟩, hvx⟩
            have hsub : Star T v ⊆ Star S v := Finset.filter_subset_filter _ sub
            rw [eq]
            exact (Nat.add_le_add_left two _).trans (Finset.card_sdiff_add_card_eq_card hsub).le
          intro e he u v huv
          have hd := paired (ht he) huv
          have hu := removed u (active he (by rw [huv]; exact Sym2.mem_mk_left _ _))
          have hv := removed v (active he (by rw [huv]; exact Sym2.mem_mk_right _ _))
          change d u + _ ≤ 6 ∧ d v + _ ≤ 6
          omega
    have hf := edgeBound F (Finset.Subset.refl _)
    obtain ⟨v, hv, hv5⟩ := top
    have hy := Finset.card_pos.mpr (show Y.Nonempty from ⟨v, Finset.mem_filter.mpr ⟨hv, hv5⟩⟩)
    omega
  refine ⟨dense, ?_⟩
  intro S L simple degree exactList sparse
  by_contra no
  have bad : ∃ k : ℕ, ∃ T : Finset E, T ⊆ S ∧ ¬ Sol T L ∧ T.card = k :=
    ⟨_, S, Finset.Subset.refl _, no, rfl⟩
  obtain ⟨T, sub, fail, size⟩ := Nat.find_spec bad
  have minimal : ∀ R ⊆ T, R.card < T.card → Sol R L := by
    intro R hr lt
    by_contra n
    have h := Nat.find_min' bad ⟨R, hr.trans sub, n, rfl⟩
    omega
  have simpT : Simple T := by
    intro e he
    have hsub : Par T e ⊆ Par S e := Finset.filter_subset_filter _ sub
    exact le_antisymm ((Finset.card_le_card hsub).trans (simple e (sub he)).le)
      (Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩)
  have degT : DegBound T 5 := fun v =>
    (Finset.card_le_card (show Star T v ⊆ Star S v from Finset.filter_subset_filter _ sub)).trans (degree v)
  obtain ⟨_, top, _, _, endpoint, irreducible⟩ :=
    Conjectures.ListEdgeColouring.DegreeFiveLocalSumAndBipartitePeel V E ends
      loopless T L simpT degT (fun e he => exactList e (sub he)) fail minimal
  have lo := dense T degT top endpoint irreducible
  have hi := sparse T sub
  omega
