import Mathlib

theorem Conjectures.Goldbach.Hpg18mWindowDiagonals : (by
  classical
  exact
    ∀ A B E : Finset ℤ,
    let r := fun e : ℤ => (A.filter (fun a => e-a ∈ B)).card
    let D := ((A ×ˢ A).image (fun z => z.1-z.2)).filter (fun d => 0 < d)
    (∑ e ∈ E, (r e)^2) = (∑ e ∈ E, r e) +
      2 * ∑ d ∈ D, ((A ×ˢ B).filter (fun z =>
        z.1+d ∈ A ∧ z.2-d ∈ B ∧ z.1+z.2 ∈ E)).card) := by
  classical
  intro A B E
  dsimp only
  let T : ℤ → Finset ℤ := fun e => A.filter (fun a => e - a ∈ B)
  let G : ℤ → Finset (ℤ × ℤ) := fun e => (T e ×ˢ T e).filter (fun p => p.2 < p.1)
  let D : Finset ℤ := ((A ×ˢ A).image (fun z => z.1 - z.2)).filter (fun d => 0 < d)
  let F : ℤ → Finset (ℤ × ℤ) := fun d =>
    (A ×ˢ B).filter (fun z => z.1 + d ∈ A ∧ z.2 - d ∈ B ∧ z.1 + z.2 ∈ E)
  change (∑ e ∈ E, (T e).card ^ 2) = (∑ e ∈ E, (T e).card) + 2 * ∑ d ∈ D, (F d).card
  have hper : ∀ e : ℤ, (T e).card ^ 2 = (T e).card + 2 * (G e).card := by
    intro e
    let S : Finset (ℤ × ℤ) := T e ×ˢ T e
    let Q : Finset (ℤ × ℤ) := S.filter (fun p => p.1 = p.2)
    let L : Finset (ℤ × ℤ) := S.filter (fun p => p.1 < p.2)
    let C : Finset (ℤ × ℤ) := S.filter (fun p => ¬ p.2 < p.1)
    have hG : (G e).card + C.card = S.card := by
      simpa only [G, C, S] using
        (Finset.card_filter_add_card_filter_not (s := S) (p := fun p : ℤ × ℤ => p.2 < p.1))
    have hC : C.card = Q.card + L.card := by
      have h := Finset.card_filter_add_card_filter_not (s := C) (p := fun p : ℤ × ℤ => p.1 = p.2)
      have h1 : C.filter (fun p : ℤ × ℤ => p.1 = p.2) = Q := by
        ext p
        simp only [C, Q, S, Finset.mem_filter]
        constructor
        · intro hp
          exact ⟨hp.1.1, hp.2⟩
        · intro hp
          exact ⟨⟨hp.1, by omega⟩, hp.2⟩
      have h2 : C.filter (fun p : ℤ × ℤ => ¬ p.1 = p.2) = L := by
        ext p
        simp only [C, L, S, Finset.mem_filter]
        constructor
        · intro hp
          exact ⟨hp.1.1, by omega⟩
        · intro hp
          exact ⟨⟨hp.1, by omega⟩, by omega⟩
      rw [h1, h2] at h
      exact h.symm
    have hQ : Q.card = (T e).card := by
      refine Finset.card_bij' (fun p _ => p.1) (fun a _ => (a, a)) ?_ ?_ ?_ ?_
      · intro p hp
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      · intro a ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, ha⟩, rfl⟩
      · intro p hp
        have hpp : p.1 = p.2 := (Finset.mem_filter.mp hp).2
        ext <;> simp [hpp]
      · intro a ha
        rfl
    have hL : L.card = (G e).card := by
      refine Finset.card_bij' (fun p _ => (p.2, p.1)) (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hpS, hlt⟩ := Finset.mem_filter.mp hp
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpS
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩
      · intro p hp
        obtain ⟨hpS, hlt⟩ := Finset.mem_filter.mp hp
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpS
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩
      · intro p hp
        rfl
      · intro p hp
        rfl
    have hS : S.card = (T e).card * (T e).card := by rw [Finset.card_product]
    rw [sq]
    omega
  have hdiag : (∑ e ∈ E, (T e).card ^ 2) = (∑ e ∈ E, (T e).card) + 2 * ∑ e ∈ E, (G e).card := by
    calc
      ∑ e ∈ E, (T e).card ^ 2 = ∑ e ∈ E, ((T e).card + 2 * (G e).card) := by
        exact Finset.sum_congr rfl (fun e _ => hper e)
      _ = (∑ e ∈ E, (T e).card) + ∑ e ∈ E, 2 * (G e).card := Finset.sum_add_distrib
      _ = (∑ e ∈ E, (T e).card) + 2 * ∑ e ∈ E, (G e).card := by
        rw [Finset.mul_sum]
  have hreindex : ∑ e ∈ E, (G e).card = ∑ d ∈ D, (F d).card := by
    rw [← Finset.card_sigma, ← Finset.card_sigma]
    refine Finset.card_bij'
      (fun x _ => (⟨x.2.1 - x.2.2, (x.2.2, x.1 - x.2.2)⟩ : Sigma (fun _ : ℤ => ℤ × ℤ)))
      (fun y _ => (⟨y.2.1 + y.2.2, (y.2.1 + y.1, y.2.1)⟩ : Sigma (fun _ : ℤ => ℤ × ℤ)))
      ?_ ?_ ?_ ?_
    · rintro ⟨e, ⟨a1, a2⟩⟩ hx
      obtain ⟨he, hp⟩ := Finset.mem_sigma.mp hx
      obtain ⟨hpS, hlt⟩ := Finset.mem_filter.mp hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpS
      dsimp only at hlt
      have ha1 : a1 ∈ A := (Finset.mem_filter.mp h1).1
      have hb1 : e - a1 ∈ B := (Finset.mem_filter.mp h1).2
      have ha2 : a2 ∈ A := (Finset.mem_filter.mp h2).1
      have hb2 : e - a2 ∈ B := (Finset.mem_filter.mp h2).2
      have hd0 : 0 < a1 - a2 := by omega
      have hdD : a1 - a2 ∈ D := by
        simp only [D]
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ?_, hd0⟩
        exact ⟨(a1, a2), Finset.mem_product.mpr ⟨ha1, ha2⟩, rfl⟩
      have hzF : (a2, e - a2) ∈ F (a1 - a2) := by
        simp only [F]
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha2, hb2⟩, ?_⟩
        dsimp only
        constructor
        · have hh : a2 + (a1 - a2) = a1 := by ring
          rw [hh]
          exact ha1
        · constructor
          · have hh : e - a2 - (a1 - a2) = e - a1 := by ring
            rw [hh]
            exact hb1
          · have hh : a2 + (e - a2) = e := by ring
            rw [hh]
            exact he
      exact Finset.mem_sigma.mpr ⟨hdD, hzF⟩
    · rintro ⟨d, ⟨a, b⟩⟩ hy
      obtain ⟨hdD, hzF⟩ := Finset.mem_sigma.mp hy
      obtain ⟨hzAB, hzP⟩ := Finset.mem_filter.mp hzF
      obtain ⟨haA, hbB⟩ := Finset.mem_product.mp hzAB
      obtain ⟨hAd, hBd, hE⟩ := hzP
      have hd0 : 0 < d := (Finset.mem_filter.mp hdD).2
      have hmem : (a + d, a) ∈ G (a + b) := by
        simp only [G]
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · simp only [T]
          refine Finset.mem_filter.mpr ⟨hAd, ?_⟩
          have hh : a + b - (a + d) = b - d := by ring
          rw [hh]
          exact hBd
        · simp only [T]
          refine Finset.mem_filter.mpr ⟨haA, ?_⟩
          have hh : a + b - a = b := by ring
          rw [hh]
          exact hbB
        · dsimp only
          omega
      exact Finset.mem_sigma.mpr ⟨hE, hmem⟩
    · rintro ⟨e, ⟨a1, a2⟩⟩ hx
      dsimp only
      have h1 : a2 + (e - a2) = e := by ring
      have h2 : a2 + (a1 - a2) = a1 := by ring
      simp only [h1, h2]
    · rintro ⟨d, ⟨a, b⟩⟩ hy
      dsimp only
      have h1 : a + d - a = d := by ring
      have h2 : a + b - a = b := by ring
      simp only [h1, h2]
  exact hdiag.trans (by rw [hreindex])
