import Mathlib
import Conjectures.Vizing.FourfoldBoundFromDisjointBlockBudgets
import Conjectures.Vizing.RookGridPartialDominationForAllPartners
import Conjectures.Vizing.PrivateDomainsAndPetersenRemainders
import Conjectures.Vizing.RelativeCostsForACliqueAndTwins

set_option maxHeartbeats 4000000 in
theorem Conjectures.Vizing.ExtendedRemainderObstructions : (by
  classical
  exact ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (z : V),
    let cov : {A : Type} → SimpleGraph A → Finset A → Finset A → Prop :=
      fun {A} K S T => ∀ v ∈ T, ∃ u ∈ S, u = v ∨ K.Adj u v
    let minD : {A : Type} → SimpleGraph A → Finset A → ℕ → Prop :=
      fun {A} K T k => IsLeast {m : ℕ | ∃ S : Finset A, S.card = m ∧ cov K S T} k
    let Tz : Finset V := Finset.univ.filter (fun u => u = z ∨ G.Adj z u)
    let Uz : Finset V := Finset.univ \ Tz
    let Wz : Finset V := Finset.univ.filter (fun w => ¬ cov G Tz {w})
    let hard : Prop := ∀ S : Finset V, S ⊆ Uz → S.card ≤ 2 → ∃ w ∈ Wz, ¬ cov G S {w}
    let petals : (Fin 3 → V) → Fin 3 → Finset V := fun a i =>
      Wz.filter (fun w => (w = a i ∨ G.Adj w (a i)) ∧
        ∀ j, (w = a j ∨ G.Adj w (a j)) → j = i)
    let rooted : Prop :=
      ∃ a : Fin 3 → V, (∀ i, a i ∈ Wz) ∧
        (∀ i j, i ≠ j → a i ≠ a j ∧ ¬ G.Adj (a i) (a j)) ∧
        ∀ u ∈ Uz, ∀ i j, cov G {u} (petals a i) → cov G {u} (petals a j) → i = j
    let block3 : Prop :=
      ∃ (C : Fin 3 → Finset V) (a : Fin 3 → V),
        let hit := fun (S : Finset V) (i : Fin 3) => ∃ w ∈ S, w ∈ C i
        let ask := fun S : Finset V =>
          Finset.univ.filter (fun i : Fin 3 => hit S i ∨ cov G S (C i))
        (∀ i, a i ∈ C i ∧ C i ⊆ Wz) ∧ (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
        (∀ u ∈ Uz, (ask {u}).card ≤ 1) ∧
        (∀ S : Finset V, S ⊆ Uz → S.card = 2 → 2 < (ask S).card →
          (∀ i j, hit S i → hit S j → i = j) ∧ ∀ i, a i ∉ S)
    let petersen : Prop :=
      ∃ f : V → Finset (Fin 5), (∀ w ∈ Wz, (f w).card = 2) ∧
        (∀ u ∈ Wz, ∀ w ∈ Wz, f u = f w → u = w) ∧
        (∀ s : Finset (Fin 5), s.card = 2 → ∃ w ∈ Wz, f w = s) ∧
        (∀ u ∈ Wz, ∀ w ∈ Wz, (G.Adj u w ↔ Disjoint (f u) (f w)))
    let rook : Prop :=
      ∃ e : Fin 4 × Fin 4 → V, Function.Injective e ∧ Finset.univ.image e = Wz ∧
        (∀ p q, ((e p = e q ∨ G.Adj (e p) (e q)) ↔ (p.1 = q.1 ∨ p.2 = q.2)))
    let cliqueTwins : Prop :=
      ∃ (A1 K1 : Finset V) (c d : V),
        A1.Nonempty ∧ K1.Nonempty ∧ Disjoint A1 K1 ∧ c ≠ d ∧
        c ∉ A1 ∪ K1 ∧ d ∉ A1 ∪ K1 ∧ A1 ∪ K1 ∪ {c, d} ⊆ Wz ∧
        (∀ u, (G.Adj c u ↔ u ∈ A1)) ∧ (∀ u, (G.Adj d u ↔ u ∈ A1)) ∧
        (∀ u ∈ K1, ∀ v ∈ K1, u ≠ v → G.Adj u v) ∧ minD G (A1 ∪ K1 ∪ {c, d}) 3
    let badRem : Prop := hard ∧ (rooted ∨ petersen)
    let extBadRem : Prop := (hard ∧ (block3 ∨ petersen ∨ rook)) ∨ cliqueTwins
    (badRem → extBadRem) ∧
    (extBadRem → ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (h : ℕ) (D : Finset (V × W)),
      minD H Finset.univ h → cov (G.boxProd H) D Finset.univ → 4 * h ≤ D.card)) := by
  classical
  intro V _ G z cov minD Tz Uz Wz hard petals rooted block3 petersen rook cliqueTwins badRem extBadRem
  constructor
  · intro hbad
    obtain ⟨hhard, hrp⟩ := hbad
    rcases hrp with hrooted | hpetersen
    · obtain ⟨a, haW, haPair, haCov⟩ := hrooted
      let C : Fin 3 → Finset V := fun i => petals a i
      have memC : ∀ (i : Fin 3) (w : V), w ∈ C i ↔
          w ∈ Wz ∧ (w = a i ∨ G.Adj w (a i)) ∧
            ∀ j : Fin 3, (w = a j ∨ G.Adj w (a j)) → j = i := by
        intro i w
        simp [C, petals]
      have hCsub : ∀ i : Fin 3, C i ⊆ Wz := fun i w hw => ((memC i w).mp hw).1
      have hanchor : ∀ i : Fin 3, a i ∈ C i := by
        intro i
        rw [memC i (a i)]
        refine ⟨haW i, Or.inl rfl, ?_⟩
        intro j hj
        by_contra hji
        have hp := haPair i j (Ne.symm hji)
        rcases hj with he | hadj
        · exact hp.1 he
        · exact hp.2 hadj
      have hCdisj : ∀ i j : Fin 3, i ≠ j → Disjoint (C i) (C j) := by
        intro i j hij
        refine Finset.disjoint_left.mpr ?_
        intro w hwi hwj
        exact hij (((memC j w).mp hwj).2.2 i ((memC i w).mp hwi).2.1)
      have anchor_not_cover : ∀ (i j : Fin 3), i ≠ j → ∀ w ∈ C j,
          ¬ (a i = w ∨ G.Adj (a i) w) := by
        intro i j hij w hw hcov
        have hj := (memC j w).mp hw
        rcases hcov with he | hadj
        · exact hij (hj.2.2 i (Or.inl he.symm))
        · exact hij (hj.2.2 i (Or.inr (G.symm.symm _ _ hadj)))
      have elem_not_anchor : ∀ (i j : Fin 3), i ≠ j → ∀ w ∈ C i,
          ¬ (w = a j ∨ G.Adj w (a j)) := by
        intro i j hij w hw h
        exact hij (((memC i w).mp hw).2.2 j h).symm
      have hsingle : ∀ u ∈ Uz,
          (Finset.univ.filter (fun i : Fin 3 =>
            (∃ w ∈ ({u} : Finset V), w ∈ C i) ∨ cov G {u} (C i))).card ≤ 1 := by
        intro u hu
        refine Finset.card_le_one.mpr ?_
        intro i hi j hj
        by_contra hij
        have hmi : (∃ w ∈ ({u} : Finset V), w ∈ C i) ∨ cov G {u} (C i) :=
          (Finset.mem_filter.mp hi).2
        have hmj : (∃ w ∈ ({u} : Finset V), w ∈ C j) ∨ cov G {u} (C j) :=
          (Finset.mem_filter.mp hj).2
        have hitmem : ∀ i : Fin 3, (∃ w ∈ ({u} : Finset V), w ∈ C i) → u ∈ C i := by
          intro i h
          obtain ⟨w, hw, hwc⟩ := h
          rw [Finset.mem_singleton] at hw
          exact hw ▸ hwc
        have covAnchor : ∀ i : Fin 3, cov G {u} (C i) → (u = a i ∨ G.Adj u (a i)) := by
          intro i hc
          obtain ⟨u', hu', h⟩ := hc (a i) (hanchor i)
          rw [Finset.mem_singleton] at hu'
          subst hu'
          exact h
        rcases hmi with hhi | hci <;> rcases hmj with hhj | hcj
        · have hui := hitmem i hhi
          have huj := hitmem j hhj
          exact (Finset.disjoint_left.mp (hCdisj i j hij) hui) huj
        · have hui := hitmem i hhi
          exact (elem_not_anchor i j hij u hui) (covAnchor j hcj)
        · have huj := hitmem j hhj
          exact (elem_not_anchor j i (Ne.symm hij) u huj) (covAnchor i hci)
        · exact hij (haCov u hu i j hci hcj)
      have alt3 : ∀ i : Fin 3, ∃ j k : Fin 3, j ≠ i ∧ k ≠ i ∧ k ≠ j := by decide
      have alt_other : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by decide
      have mem_pair : ∀ (u v : V) (i : Fin 3),
          (∃ w ∈ ({u, v} : Finset V), w ∈ C i) ↔ u ∈ C i ∨ v ∈ C i := by
        intro u v i
        constructor
        · rintro ⟨w, hw, hwc⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact Or.inl hwc
          · exact Or.inr hwc
        · intro h
          rcases h with hu | hv
          · exact ⟨u, by simp, hu⟩
          · exact ⟨v, by simp, hv⟩
      have htwo : ∀ S : Finset V, S ⊆ Uz → S.card = 2 →
          2 < (Finset.univ.filter (fun i : Fin 3 =>
            (∃ w ∈ S, w ∈ C i) ∨ cov G S (C i))).card →
          (∀ i j : Fin 3, (∃ w ∈ S, w ∈ C i) → (∃ w ∈ S, w ∈ C j) → i = j) ∧
          ∀ i : Fin 3, a i ∉ S := by
        intro S hSsub hScard hcard
        obtain ⟨s, t, hst, rfl⟩ := Finset.card_eq_two.mp hScard
        have hsU : s ∈ Uz := hSsub (by simp)
        have htU : t ∈ Uz := hSsub (by simp)
        have hall : ∀ i : Fin 3,
            (∃ w ∈ ({s, t} : Finset V), w ∈ C i) ∨ cov G {s, t} (C i) := by
          have he : (Finset.univ.filter (fun i : Fin 3 =>
              (∃ w ∈ ({s, t} : Finset V), w ∈ C i) ∨ cov G {s, t} (C i))) = Finset.univ := by
            apply Finset.eq_univ_of_card
            have hle := Finset.card_le_univ (Finset.univ.filter (fun i : Fin 3 =>
              (∃ w ∈ ({s, t} : Finset V), w ∈ C i) ∨ cov G {s, t} (C i)))
            rw [Fintype.card_fin] at hle ⊢
            omega
          intro i
          have hmem : i ∈ (Finset.univ.filter (fun i : Fin 3 =>
              (∃ w ∈ ({s, t} : Finset V), w ∈ C i) ∨ cov G {s, t} (C i))) := by
            rw [he]
            exact Finset.mem_univ i
          exact (Finset.mem_filter.mp hmem).2
        have collapse : ∀ (i : Fin 3) (u v : V), u = a i → u ≠ v → v ∈ Uz →
            (∀ j : Fin 3, (∃ w ∈ ({u, v} : Finset V), w ∈ C j) ∨ cov G {u, v} (C j)) →
            False := by
          intro i u v hui huv hvU hall'
          obtain ⟨j, k, hji, hki, hkj⟩ := alt3 i
          have other : ∀ (j : Fin 3), j ≠ i → v ∈ C j ∨ cov G {v} (C j) := by
            intro j hji
            rcases hall' j with hhit | hcov
            · rcases (mem_pair u v j).mp hhit with huj | hvj
              · rw [hui] at huj
                exact absurd huj ((Finset.disjoint_left.mp (hCdisj i j (Ne.symm hji)) (hanchor i)))
              · exact Or.inl hvj
            · refine Or.inr ?_
              intro w hw
              obtain ⟨w', hw', hcov'⟩ := hcov w hw
              rcases (show w' = u ∨ w' = v by
                simpa [Finset.mem_insert, Finset.mem_singleton] using hw') with hwu | hwv
              · rw [hwu, hui] at hcov'
                exact absurd hcov' (anchor_not_cover i j (Ne.symm hji) w hw)
              · rw [hwv] at hcov'
                exact ⟨v, by simp, hcov'⟩
          have oj := other j hji
          have ok := other k hki
          rcases oj with hjC | hjC <;> rcases ok with hkC | hkC
          · exact (Finset.disjoint_left.mp (hCdisj j k (Ne.symm hkj)) hjC) hkC
          · obtain ⟨w, hw, hwcov⟩ := hkC (a k) (hanchor k)
            simp only [Finset.mem_singleton] at hw
            rw [hw] at hwcov
            exact (elem_not_anchor j k (Ne.symm hkj) v hjC) hwcov
          · obtain ⟨w, hw, hwcov⟩ := hjC (a j) (hanchor j)
            simp only [Finset.mem_singleton] at hw
            rw [hw] at hwcov
            exact (elem_not_anchor k j hkj v hkC) hwcov
          · exact hkj (haCov v hvU j k hjC hkC).symm
        constructor
        · intro i j hhi hhj
          by_contra hij
          have hsi : s ∈ C i ∨ t ∈ C i := (mem_pair s t i).mp hhi
          have hsj : s ∈ C j ∨ t ∈ C j := (mem_pair s t j).mp hhj
          rcases hsi with hsi | hti <;> rcases hsj with hsj | htj
          · exact (Finset.disjoint_left.mp (hCdisj i j hij) hsi) hsj
          · obtain ⟨k, hki, hkj⟩ := alt_other i j hij
            rcases hall k with hhitk | hcovk
            · rcases (mem_pair s t k).mp hhitk with hsk | htk
              · exact (Finset.disjoint_left.mp (hCdisj i k (Ne.symm hki)) hsi) hsk
              · exact (Finset.disjoint_left.mp (hCdisj j k (Ne.symm hkj)) htj) htk
            · obtain ⟨w, hw, hwcov⟩ := hcovk (a k) (hanchor k)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with hws | hwt
              · rw [hws] at hwcov
                exact (elem_not_anchor i k (Ne.symm hki) s hsi) hwcov
              · rw [hwt] at hwcov
                exact (elem_not_anchor j k (Ne.symm hkj) t htj) hwcov
          · obtain ⟨k, hki, hkj⟩ := alt_other i j hij
            rcases hall k with hhitk | hcovk
            · rcases (mem_pair s t k).mp hhitk with hsk | htk
              · exact (Finset.disjoint_left.mp (hCdisj j k (Ne.symm hkj)) hsj) hsk
              · exact (Finset.disjoint_left.mp (hCdisj i k (Ne.symm hki)) hti) htk
            · obtain ⟨w, hw, hwcov⟩ := hcovk (a k) (hanchor k)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with hws | hwt
              · rw [hws] at hwcov
                exact (elem_not_anchor j k (Ne.symm hkj) s hsj) hwcov
              · rw [hwt] at hwcov
                exact (elem_not_anchor i k (Ne.symm hki) t hti) hwcov
          · exact (Finset.disjoint_left.mp (hCdisj i j hij) hti) htj
        · intro i hai
          simp only [Finset.mem_insert, Finset.mem_singleton] at hai
          rcases hai with hsi | hti
          · exact collapse i s t hsi.symm hst htU hall
          · have hall' : ∀ j : Fin 3,
                (∃ w ∈ ({t, s} : Finset V), w ∈ C j) ∨ cov G {t, s} (C j) := by
              intro j
              have h := hall j
              have hset : ({t, s} : Finset V) = {s, t} := by
                ext x
                simp [or_comm]
              rw [hset]
              exact h
            exact collapse i t s hti.symm (Ne.symm hst) hsU hall'
      have hblock3 : block3 := by
        refine ⟨C, a, ?_⟩
        dsimp only
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro i
          exact ⟨hanchor i, hCsub i⟩
        · intro i j hij
          exact hCdisj i j hij
        · intro u hu
          exact hsingle u hu
        · intro S hS hc hgt
          exact htwo S hS hc hgt
      exact Or.inl ⟨hhard, Or.inl hblock3⟩
    · exact Or.inl ⟨hhard, Or.inr (Or.inl hpetersen)⟩
  · intro hgood W _ H h D hmin hcov
    have hWzeq : ∀ w : V, w ∈ Wz ↔ ¬ ∃ u ∈ Tz, u = w ∨ G.Adj u w := by
      intro w
      constructor
      · intro hw h
        exact (Finset.mem_filter.mp hw).2 (by
          intro v hv
          rw [Finset.mem_singleton] at hv
          subst hv
          exact h)
      · intro h
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
        intro hcov
        exact h (by simpa using hcov w (by simp))
    have hmin4 : IsLeast {n : ℕ | ∃ S : Finset W, S.card = n ∧
        ∀ z : W, ∃ t ∈ S, t = z ∨ H.Adj t z} h := by
      simpa [minD, cov] using hmin
    have hdom : ∀ y : V × W, ∃ t ∈ D, t = y ∨ (G.boxProd H).Adj t y := by
      intro y
      exact hcov y (Finset.mem_univ y)
    have outside : ∀ (w : V), w ∈ Wz → ∀ (v : V), v = w ∨ G.Adj v w → v ∈ Uz := by
      intro w hw v hv
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      intro ht
      exact (Finset.mem_filter.mp hw).2 (by
        intro w' hw'
        rw [Finset.mem_singleton] at hw'
        subst hw'
        exact ⟨v, ht, hv⟩)
    have hsmall : h ≤ (D.filter fun t : V × W => t.1 ∈ Tz).card := by
      suffices h ≤ ((D.filter fun t : V × W => t.1 ∈ Tz).image Prod.snd).card from
        this.trans Finset.card_image_le
      refine hmin4.2 ⟨(D.filter fun t : V × W => t.1 ∈ Tz).image Prod.snd, rfl, ?_⟩
      intro y
      obtain ⟨⟨v, y'⟩, hDt, hc⟩ := hdom (z, y)
      have hpair : v ∈ Tz ∧ (y' = y ∨ H.Adj y' y) := by
        change (v, y') = (z, y) ∨ (G.Adj v z ∧ y' = y) ∨ (H.Adj y' y ∧ v = z) at hc
        rcases hc with he | ⟨hv, hy⟩ | ⟨hy, hv⟩
        · cases he
          exact ⟨by simp [Tz], Or.inl rfl⟩
        · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (G.symm.symm _ _ hv)⟩, Or.inl hy⟩
        · exact ⟨by rw [hv]; simp [Tz], Or.inr hy⟩
      exact ⟨y', Finset.mem_image.mpr ⟨(v, y'), Finset.mem_filter.mpr ⟨hDt, hpair.1⟩, rfl⟩, hpair.2⟩
    let DU : Finset (V × W) := D.filter (fun t : V × W => t.1 ∈ Uz)
    have htotal : (D.filter fun t : V × W => t.1 ∈ Tz).card + DU.card = D.card := by
      have h := Finset.card_filter_add_card_filter_not (s := D) (p := fun t : V × W => t.1 ∈ Tz)
      have hDU : DU = D.filter (fun t : V × W => ¬ t.1 ∈ Tz) := by
        ext t
        simp [DU, Uz, and_comm]
      rw [hDU, h]
    rcases hgood with ⟨hhard, hcases⟩ | htwins
    · rcases hcases with hblock3 | hpetersen | hrook
      · obtain ⟨C, a, hblock⟩ := hblock3
        dsimp only at hblock
        obtain ⟨haC, hdC, hsing, htwo⟩ := hblock
        have hres := Conjectures.Vizing.FourfoldBoundFromDisjointBlockBudgets V G z C a
          (fun S hS hc => by
            obtain ⟨w, hw, hno⟩ := hhard S hS hc
            refine ⟨w, ?_, ?_⟩
            · have hw' := (hWzeq w).mp hw
              simpa [Tz, Finset.mem_filter] using hw'
            · intro hdep
              apply hno
              intro v hv
              rw [Finset.mem_singleton] at hv
              subst hv
              simpa using hdep)
          (fun i => ⟨(haC i).1, by
            intro w hw
            have hw' := (hWzeq w).mp ((haC i).2 hw)
            simpa [Tz, Finset.mem_filter] using hw'⟩)
          hdC
          (fun u hu => by
            change ¬ ({u} : Finset V).card < (Finset.univ.filter (fun i : Fin 3 =>
              (∃ w ∈ ({u} : Finset V), w ∈ C i) ∨ cov G {u} (C i))).card
            rw [not_lt, Finset.card_singleton]
            exact hsing u hu)
          (fun S hS hc ho => by
            have ho' : 2 < (Finset.univ.filter (fun i : Fin 3 =>
                (∃ w ∈ S, w ∈ C i) ∨ cov G S (C i))).card := by
              rw [← hc]
              exact ho
            exact htwo S hS hc ho')
          W H h hmin4 D hdom
        exact hres.2.2
      · obtain ⟨f, h1, h2, h3, h4⟩ := hpetersen
        refine Conjectures.Vizing.PrivateDomainsAndPetersenRemainders V G z ?_ (Or.inr ?_) W H h hmin4 D hdom
        · intro S hS hc
          obtain ⟨w, hw, hno⟩ := hhard S hS hc
          refine ⟨w, ?_, ?_⟩
          · have hw' := (hWzeq w).mp hw
            simpa [Tz, Finset.mem_filter] using hw'
          · intro hdep
            apply hno
            intro v hv
            rw [Finset.mem_singleton] at hv
            subst hv
            simpa using hdep
        · refine ⟨f, ?_, ?_, ?_, ?_⟩
          · intro w hw
            have hwz : w ∈ Wz := (hWzeq w).mpr (by simpa [Tz, Finset.mem_filter] using hw)
            exact h1 w hwz
          · intro u hu w hw huw
            have huz : u ∈ Wz := (hWzeq u).mpr (by simpa [Tz, Finset.mem_filter] using hu)
            have hwz : w ∈ Wz := (hWzeq w).mpr (by simpa [Tz, Finset.mem_filter] using hw)
            exact h2 u huz w hwz huw
          · intro s hs
            obtain ⟨w, hw, hfw⟩ := h3 s hs
            refine ⟨w, ?_, hfw⟩
            have hw' := (hWzeq w).mp hw
            simpa [Tz, Finset.mem_filter] using hw'
          · intro u hu w hw
            have huz : u ∈ Wz := (hWzeq u).mpr (by simpa [Tz, Finset.mem_filter] using hu)
            have hwz : w ∈ Wz := (hWzeq w).mpr (by simpa [Tz, Finset.mem_filter] using hw)
            exact h4 u huz w hwz
      · obtain ⟨e, heinj, heimage, headj⟩ := hrook
        have hWU : (Finset.univ.image e) ⊆ Uz := by
          intro w hw
          rw [heimage] at hw
          exact outside w hw w (Or.inl rfl)
        have hmissR : ∀ S : Finset V, S ⊆ Uz → S.card ≤ 2 →
            ∃ w ∈ (Finset.univ.image e), ¬ ∃ u ∈ S, u = w ∨ G.Adj u w := by
          intro S hS hc
          obtain ⟨w, hw, hno⟩ := hhard S hS hc
          refine ⟨w, heimage.symm ▸ hw, ?_⟩
          intro hdep
          apply hno
          intro v hv
          rw [Finset.mem_singleton] at hv
          subst hv
          exact hdep
        let X : W → Finset V := fun y => (DU.filter (fun t : V × W => t.2 = y)).image Prod.fst
        have xin : ∀ (v : V) (yy : W), (v, yy) ∈ D → v ∈ Uz → v ∈ X yy := by
          intro v yy hdv hv
          exact Finset.mem_image.mpr ⟨(v, yy),
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hdv, hv⟩, rfl⟩, rfl⟩
        have hXsub : ∀ y : W, X y ⊆ Uz := by
          intro y v hv
          obtain ⟨⟨v', yy'⟩, ht, hv'⟩ := Finset.mem_image.mp hv
          change v' = v at hv'
          subst v
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
        have cover : ∀ y : W, ∀ w ∈ Finset.univ.image e,
            (∃ u ∈ X y, u = w ∨ G.Adj u w) ∨
              ∃ z : W, H.Adj y z ∧ w ∈ X z := by
          intro y w hw
          rw [heimage] at hw
          obtain ⟨⟨v, yy⟩, hDv, hc⟩ := hdom (w, y)
          change (v, yy) = (w, y) ∨ (G.Adj v w ∧ yy = y) ∨ (H.Adj yy y ∧ v = w) at hc
          rcases hc with he | ⟨hv, hy⟩ | ⟨hy, hv⟩
          · cases he
            exact Or.inl ⟨w, xin w y hDv (outside w hw w (Or.inl rfl)), Or.inl rfl⟩
          · subst yy
            exact Or.inl ⟨v, xin v y hDv (outside w hw v (Or.inr hv)), Or.inr hv⟩
          · subst v
            exact Or.inr ⟨yy, H.symm.symm _ _ hy, xin w yy hDv (outside w hw w (Or.inl rfl))⟩
        have hbig : 3 * h ≤ DU.card := by
          have hres := Conjectures.Vizing.RookGridPartialDominationForAllPartners V G Uz e
            heinj hWU headj hmissR W H h hmin4 X hXsub cover
          have hsum_le : ∑ y : W, (X y).card ≤ DU.card := by
            calc ∑ y : W, (X y).card
                ≤ ∑ y : W, (DU.filter fun t : V × W => t.2 = y).card :=
                  Finset.sum_le_sum (fun y _ => Finset.card_image_le)
              _ = DU.card := (Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := DU)
                    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
          exact le_trans hres hsum_le
        omega
    · obtain ⟨A1, K1, c, d, hAne, hKne, hdisjAK, hcne, hcnot, hdnot, hsubW,
        hadjc, hadjd, hKclique, hmin3⟩ := htwins
      have hmin3' : IsLeast {k : ℕ | ∃ X : Finset V, X.card = k ∧
          ∀ v ∈ (A1 ∪ K1 ∪ {c, d}), ∃ u ∈ X, u = v ∨ G.Adj u v} 3 := by
        simpa [minD, cov] using hmin3
      have hrel := Conjectures.Vizing.RelativeCostsForACliqueAndTwins V G A1 K1 c d
        hAne hKne hdisjAK hcne hcnot hdnot hadjc hadjd hKclique hmin3'
      have hB := hrel.2.2 W H D (fun z _ => hdom z)
      obtain ⟨B, hBanch, hBU⟩ := hB
      have hout_rel : ∀ z : V, z ∈ Finset.univ.filter (fun v : V =>
          ∃ u ∈ (A1 ∪ K1 ∪ {c, d}), u = v ∨ G.Adj u v) → z ∈ Uz := by
        intro z hz
        rw [Finset.mem_filter] at hz
        obtain ⟨_, u, hu, huv⟩ := hz
        have huW : u ∈ Wz := hsubW hu
        refine outside u huW z ?_
        rcases huv with he | hadj
        · exact Or.inl he.symm
        · exact Or.inr (G.symm.symm _ _ hadj)
      have hBi : ∀ i : Fin 3, h ≤ (B i).card := by
        intro i
        have hdomQ := (hBanch i).2.2.1
        have hcovQ : cov H ((B i).image Prod.snd) Finset.univ := by
          intro y _
          obtain ⟨z, hz, hzy⟩ := hdomQ y
          exact ⟨z, hz, hzy⟩
        have hle := hmin.2 ⟨(B i).image Prod.snd, rfl, hcovQ⟩
        exact hle.trans Finset.card_image_le
      let UB : Finset (V × W) := (Finset.univ : Finset (Fin 3)).biUnion B
      have hUBsub : UB ⊆ DU := by
        intro z hz
        rw [Finset.mem_biUnion] at hz
        obtain ⟨i, _, hzi⟩ := hz
        have hzD := (hBanch i).1 hzi
        have hzU := hBU i z hzi
        exact Finset.mem_filter.mpr ⟨hzD, hout_rel z.1 hzU⟩
      have dx : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint B := by
        intro i _ j _ hij
        exact (hBanch i).2.1 j hij
      have hbig : 3 * h ≤ DU.card := by
        have hsum : ∑ i : Fin 3, h ≤ ∑ i : Fin 3, (B i).card :=
          Finset.sum_le_sum (fun i _ => hBi i)
        have h3 : ∑ i : Fin 3, h = 3 * h := by
          simp [Finset.sum_const, Fintype.card_fin, mul_comm]
        calc 3 * h = ∑ i : Fin 3, h := h3.symm
          _ ≤ ∑ i : Fin 3, (B i).card := hsum
          _ = UB.card := (Finset.card_biUnion dx).symm
          _ ≤ DU.card := Finset.card_le_card hUBsub
      omega
