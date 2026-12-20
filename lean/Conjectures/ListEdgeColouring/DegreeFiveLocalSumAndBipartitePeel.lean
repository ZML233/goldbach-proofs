import Mathlib
import Conjectures.ListEdgeColouring.BkwBipartiteLocalDegreeList

set_option maxHeartbeats 2000000 in
theorem Conjectures.ListEdgeColouring.DegreeFiveLocalSumAndBipartitePeel : (by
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
    let Cut : SetE → Finset V → SetE := fun S W => S.filter (fun e => (∃ u ∈ W, u ∈ ends e) ∧ ∃ v, v ∉ W ∧ v ∈ ends e)
    let Conn : SetE → Prop := fun S => S.Nonempty ∧ ∀ W ⊆ ActV S, W.Nonempty → W ≠ ActV S → (Cut S W).Nonempty
    let Bip : SetE → Prop := fun S => ∃ p : V → Bool, ∀ e ∈ S, ∀ u ∈ ends e, ∀ v ∈ ends e, u ≠ v → p u ≠ p v
    let BKWRed : SetE → Prop := fun S =>
      ∃ F ⊆ S, F.Nonempty ∧ Bip F ∧
        ∀ e ∈ F, ∀ u v, ends e = s(u, v) →
          (Star S u).card + (Star (S \ F) v).card ≤ 6 ∧
          (Star S v).card + (Star (S \ F) u).card ≤ 6
    (Loop → ∀ (S : SetE) (L : Lists),
      Simple S → DegBound S 5 → Exact S 6 L → ¬ Sol S L →
      (∀ T ⊆ S, T.card < S.card → Sol T L) →
      Conn S ∧
      (∃ v ∈ ActV S, (Star S v).card = 5) ∧
      6 ≤ (ActV S).card ∧
      (∃ e ∈ S, ∀ u v, ends e = s(u, v) → 9 ≤ (Star S u).card + (Star S v).card) ∧
      (∀ e ∈ S, ∀ u v, ends e = s(u, v) → 8 ≤ (Star S u).card + (Star S v).card) ∧
      ¬ BKWRed S)) := by
  classical
  intro V E _ ends SetE Lists Color Loop Adj Proper Fits Sol Exact Star DegBound Par Simple
    ActV Cut Conn Bip BKWRed hloop S L hsimple hdegree hexact hbad hmin
  have active {e : E} {v : V} (he : e ∈ S) (hv : v ∈ ends e) : v ∈ ActV S :=
    Finset.mem_biUnion.mpr ⟨e, he, Sym2.mem_toFinset.mpr hv⟩
  have glue (F : SetE) (c d : Color) (hc : Fits (S \ F) L c) (hd : Fits F L d)
      (hcross : ∀ e ∈ F, ∀ f ∈ S \ F, Adj e f → d e ≠ c f) : False := by
    apply hbad
    refine ⟨fun e => if e ∈ F then d e else c e, ?_, ?_⟩
    · intro e he f hf hef
      dsimp only
      split <;> split
      · exact hd.1 e ‹_› f ‹_› hef
      · exact hcross e ‹_› f (Finset.mem_sdiff.mpr ⟨hf, ‹_›⟩) hef
      · obtain ⟨hne, v, he', hf'⟩ := hef
        exact Ne.symm (hcross f ‹_› e (Finset.mem_sdiff.mpr ⟨he, ‹_›⟩)
          ⟨hne.symm, v, hf', he'⟩)
      · exact hc.1 e (Finset.mem_sdiff.mpr ⟨he, ‹_›⟩) f
          (Finset.mem_sdiff.mpr ⟨hf, ‹_›⟩) hef
    · intro e he
      dsimp only
      split
      · exact hd.2 e ‹_›
      · exact hc.2 e (Finset.mem_sdiff.mpr ⟨he, ‹_›⟩)
  have outside (F : SetE) (hF : F ⊆ S) (hne : F.Nonempty) : Sol (S \ F) L := by
    apply hmin _ Finset.sdiff_subset
    have h := Finset.card_sdiff_add_card_eq_card hF
    have hp := Finset.card_pos.mpr hne
    omega
  have splitStar (F : SetE) (hF : F ⊆ S) (x : V) :
      (Star (S \ F) x).card + (Star F x).card = (Star S x).card := by
    have sub : Star F x ⊆ Star S x := by
      intro e he
      exact Finset.mem_filter.mpr ⟨hF (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩
    have eq : Star (S \ F) x = Star S x \ Star F x := by
      ext e
      constructor
      · intro he
        obtain ⟨hes, hev⟩ := Finset.mem_filter.mp he
        obtain ⟨hs, hf⟩ := Finset.mem_sdiff.mp hes
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hs, hev⟩,
          fun h => hf (Finset.mem_filter.mp h).1⟩
      · intro he
        obtain ⟨hes, hef⟩ := Finset.mem_sdiff.mp he
        obtain ⟨hs, hev⟩ := Finset.mem_filter.mp hes
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hs,
          fun h => hef (Finset.mem_filter.mpr ⟨h, hev⟩)⟩, hev⟩
    rw [eq, Finset.card_sdiff_add_card_eq_card sub]
  have irreducible : ¬ BKWRed S := by
    rintro ⟨F, hF, hne, hbip, hbound⟩
    obtain ⟨c, hc⟩ := outside F hF hne
    let forbidden (e : E) := ((S \ F).filter (fun f => Adj e f)).image c
    let M : Lists := fun e => L e \ forbidden e
    have hM (e : E) (he : e ∈ F) (r t : V) (hrt : ends e = s(r, t)) :
        max (Star F r).card (Star F t).card ≤ (M e).card := by
      have bound : (forbidden e).card ≤ (Star (S \ F) r).card + (Star (S \ F) t).card := by
        refine Finset.card_image_le.trans (le_trans (Finset.card_le_card ?_)
          (Finset.card_union_le (Star (S \ F) r) (Star (S \ F) t)))
        intro f hf
        obtain ⟨hf', _, x, hx, hx'⟩ := Finset.mem_filter.mp hf
        rw [hrt] at hx
        rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hf', hx'⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf', hx'⟩)
      apply le_trans _ (Finset.le_card_sdiff (forbidden e) (L e))
      rw [hexact e (hF he)]
      obtain ⟨h1, h2⟩ := hbound e he r t hrt
      have h3 := splitStar F hF r
      have h4 := splitStar F hF t
      omega
    obtain ⟨d, hd, hd'⟩ := Conjectures.ListEdgeColouring.BkwBipartiteLocalDegreeList
      V E ends hloop F M hbip hM
    apply glue F c d hc ⟨hd, fun e he => (Finset.mem_sdiff.mp (hd' e he)).1⟩
    intro e he f hf hef heq
    exact (Finset.mem_sdiff.mp (hd' e he)).2
      (Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨hf, hef⟩, heq.symm⟩)
  -- A largest cut has at least half the incident edges at each vertex.
  have large : ∃ e ∈ S, ∃ u v, ends e = s(u, v) ∧
      9 ≤ (Star S u).card + (Star S v).card := by
    by_contra hn
    let across (p : V → Bool) := S.filter (fun e =>
      ∀ i ∈ ends e, ∀ j ∈ ends e, i ≠ j → p i ≠ p j)
    let cuts := S.powerset.filter (fun F => ∃ p, F = across p)
    have member (p : V → Bool) : across p ∈ cuts :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), p, rfl⟩
    obtain ⟨F, hcuts, hmax⟩ := Finset.exists_max_image cuts Finset.card
      ⟨_, member (fun _ => false)⟩
    obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hcuts).2
    have hF : F ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hcuts).1
    have half (x : V) : (Star (S \ F) x).card ≤ (Star F x).card := by
      let flip (z : V) := if z = x then !(p z) else p z
      have subset : (F \ Star F x) ∪ Star (S \ F) x ⊆ across flip := by
        intro e he
        rcases Finset.mem_union.mp he with h | h
        · obtain ⟨hf, hout⟩ := Finset.mem_sdiff.mp h
          have hx : x ∉ ends e := fun hx => hout (Finset.mem_filter.mpr ⟨hf, hx⟩)
          refine Finset.mem_filter.mpr ⟨hF hf, ?_⟩
          intro i hi j hj hij
          have hix : i ≠ x := fun h => hx (h ▸ hi)
          have hjx : j ≠ x := fun h => hx (h ▸ hj)
          rw [hp] at hf
          simpa only [flip, ite_eq_right hix, ite_eq_right hjx] using
            (Finset.mem_filter.mp hf).2 i hi j hj hij
        · obtain ⟨he', hx⟩ := Finset.mem_filter.mp h
          obtain ⟨hes, hef⟩ := Finset.mem_sdiff.mp he'
          refine Finset.mem_filter.mpr ⟨hes, ?_⟩
          intro i hi j hj hij
          have hends := (Sym2.mem_and_mem_iff hij).mp ⟨hi, hj⟩
          have same : p i = p j := by
            by_contra diff
            apply hef
            rw [hp]
            refine Finset.mem_filter.mpr ⟨hes, ?_⟩
            intro r hr t ht hrt
            have he' := (Sym2.mem_and_mem_iff hrt).mp ⟨hr, ht⟩
            rcases Sym2.eq_iff.mp (he'.symm.trans hends) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact diff
            · exact Ne.symm diff
          rw [hends] at hx
          rcases Sym2.mem_iff.mp hx with hx | hx
          · subst x
            simp [flip, Ne.symm hij, same]
          · subst x
            simp [flip, hij, same]
      have dis : Disjoint (F \ Star F x) (Star (S \ F) x) := by
        refine Finset.disjoint_left.mpr ?_
        intro e he he'
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp he').1).2 (Finset.mem_sdiff.mp he).1
      have hcount := (Finset.card_le_card subset).trans (hmax _ (member flip))
      rw [Finset.card_union_of_disjoint dis] at hcount
      have total := Finset.card_sdiff_add_card_eq_card
        (show Star F x ⊆ F from Finset.filter_subset _ _)
      omega
    have nonempty : F.Nonempty := by
      rcases Finset.eq_empty_or_nonempty S with hempty | ⟨e, he⟩
      · subst S
        apply False.elim
        apply hbad
        exact ⟨fun _ => 0, fun _ h => (Finset.notMem_empty _ h).elim,
          fun _ h => (Finset.notMem_empty _ h).elim⟩
      let x := (ends e).out.1
      have hpos : 0 < (Star S x).card := Finset.card_pos.mpr
        ⟨e, Finset.mem_filter.mpr ⟨he, Sym2.out_fst_mem _⟩⟩
      have h1 := half x
      have h2 := splitStar F hF x
      have h3 := Finset.card_le_card (show Star F x ⊆ F from Finset.filter_subset _ _)
      exact Finset.card_pos.mp (by omega)
    apply irreducible
    refine ⟨F, hF, nonempty, ⟨p, ?_⟩, ?_⟩
    · intro e he
      rw [hp] at he
      exact (Finset.mem_filter.mp he).2
    intro e he x y heq
    have hxy : (Star S x).card + (Star S y).card < 9 :=
      Nat.lt_of_not_ge (fun h => hn ⟨e, hF he, x, y, heq, h⟩)
    have hx := half x
    have hy := half y
    have tx := splitStar F hF x
    have ty := splitStar F hF y
    have dx := hdegree x
    have dy := hdegree y
    omega

  obtain ⟨a, ha, u, v, huv, hsum⟩ := large
  have big : ∃ x ∈ ActV S, (Star S x).card = 5 := by
    have hu := hdegree u
    have hv := hdegree v
    by_cases h : (Star S u).card = 5
    · exact ⟨u, active ha (huv.symm ▸ Sym2.mem_mk_left u v), h⟩
    · exact ⟨v, active ha (huv.symm ▸ Sym2.mem_mk_right u v), by omega⟩
  have size : 6 ≤ (ActV S).card := by
    obtain ⟨x, hx, hfive⟩ := big
    let other (e : E) : V := if h : x ∈ ends e then Sym2.Mem.other h else x
    have count : (Star S x).card ≤ ((ActV S).erase x).card := by
      apply Finset.card_le_card_of_injOn other
      · intro e he
        obtain ⟨hes, hex⟩ := Finset.mem_filter.mp he
        change other e ∈ (ActV S).erase x
        simp only [other, dite_eq_left hex]
        exact Finset.mem_erase.mpr ⟨Sym2.other_ne (hloop e) hex,
          active hes (Sym2.other_mem hex)⟩
      · intro e he f hf heq
        obtain ⟨hes, hex⟩ := Finset.mem_filter.mp he
        obtain ⟨hfs, hfx⟩ := Finset.mem_filter.mp hf
        change other e = other f at heq
        simp only [other, dite_eq_left hex, dite_eq_left hfx] at heq
        have hef : ends e = ends f := by
          rw [← Sym2.other_spec hex, ← Sym2.other_spec hfx, heq]
        exact Finset.card_le_one_iff.mp (hsimple f hfs).le
          (Finset.mem_filter.mpr ⟨hes, hef⟩) (Finset.mem_filter.mpr ⟨hfs, rfl⟩)
    have rem := Finset.card_erase_add_one hx
    omega
  have connected : Conn S := by
    refine ⟨⟨a, ha⟩, ?_⟩
    intro W hW hne hproper
    by_contra hcut
    let F := S.filter (fun e => ∃ x ∈ W, x ∈ ends e)
    have inc (e : E) (he : e ∈ F) (x : V) (hx : x ∈ ends e) : x ∈ W := by
      by_contra hn
      exact hcut ⟨e, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1,
        (Finset.mem_filter.mp he).2, x, hn, hx⟩⟩
    have hsub : F ⊆ S := Finset.filter_subset _ _
    have nonempty : F.Nonempty := by
      obtain ⟨x, hx⟩ := hne
      obtain ⟨e, he, he'⟩ := Finset.mem_biUnion.mp (hW hx)
      exact ⟨e, Finset.mem_filter.mpr ⟨he, x, hx, Sym2.mem_toFinset.mp he'⟩⟩
    have small : F.card < S.card := by
      apply Finset.card_lt_card
      refine ⟨hsub, fun hSF => hproper (Finset.Subset.antisymm hW ?_)⟩
      intro x hx
      obtain ⟨e, he, he'⟩ := Finset.mem_biUnion.mp hx
      exact inc e (hSF he) x (Sym2.mem_toFinset.mp he')
    obtain ⟨c, hc⟩ := outside F hsub nonempty
    obtain ⟨d, hd⟩ := hmin F hsub small
    apply glue F c d hc hd
    rintro e he f hf ⟨_, x, hx, hx'⟩
    exact ((Finset.mem_sdiff.mp hf).2
      (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hf).1, x, inc e he x hx, hx'⟩)).elim
  refine ⟨connected, big, size, ⟨a, ha, ?_⟩, ?_, irreducible⟩
  · intro r t hrt
    rcases Sym2.eq_iff.mp (huv.symm.trans hrt) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · intro e he r t hrt
    by_contra hsmall
    apply irreducible
    have hsub : ({e} : SetE) ⊆ S := Finset.singleton_subset_iff.mpr he
    refine ⟨{e}, hsub, Finset.singleton_nonempty e, ?_, ?_⟩
    · refine ⟨fun z => decide (z = r), ?_⟩
      intro f hf i hi j hj hne
      have ef := Finset.mem_singleton.mp hf
      subst f
      rw [hrt] at hi hj
      rcases Sym2.mem_iff.mp hi with hi | hi <;> rcases Sym2.mem_iff.mp hj with hj | hj
      · exact (hne (hi.trans hj.symm)).elim
      · have hn : j ≠ r := fun h => hne (hi.trans h.symm)
        simp [hi, hn]
      · have hn : i ≠ r := fun h => hne (h.trans hj.symm)
        simp [hj, hn]
      · exact (hne (hi.trans hj.symm)).elim
    · intro f hf x y hxy
      have ef := Finset.mem_singleton.mp hf
      subst f
      have hx := splitStar {e} hsub x
      have hy := splitStar {e} hsub y
      have hx' : 0 < (Star {e} x).card := Finset.card_pos.mpr
        ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self e, hxy.symm ▸ Sym2.mem_mk_left x y⟩⟩
      have hy' : 0 < (Star {e} y).card := Finset.card_pos.mpr
        ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self e, hxy.symm ▸ Sym2.mem_mk_right x y⟩⟩
      rcases Sym2.eq_iff.mp (hrt.symm.trans hxy) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
