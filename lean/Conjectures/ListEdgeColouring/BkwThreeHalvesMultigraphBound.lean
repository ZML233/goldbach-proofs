import Mathlib
import Conjectures.ListEdgeColouring.BkwBipartiteLocalDegreeList
import Conjectures.ListEdgeColouring.GreedyAndFatTriangleSharpness

open Finset

set_option maxHeartbeats 2000000 in
theorem Conjectures.ListEdgeColouring.BkwThreeHalvesMultigraphBound : (by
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
    let Star : SetE → V → SetE := fun S v => S.filter (fun e => v ∈ ends e)
    let DegBound : SetE → ℕ → Prop := fun S k => ∀ v : V, (Star S v).card ≤ k
    (Loop →
      (∀ (S : SetE) (L : Lists),
        (∀ e ∈ S, ∀ u v, ends e = s(u, v) →
          max ((Star S u).card) ((Star S v).card) + min ((Star S u).card) ((Star S v).card) / 2 ≤ (L e).card) →
        Sol S L) ∧
      (∀ (S : SetE) (d : ℕ) (L : Lists),
        DegBound S d →
        (∀ e ∈ S, (3 * d) / 2 ≤ (L e).card) →
        Sol S L))) := by
  classical
  intro V E _ ends SetE Lists Color Loop Adj Proper Fits Sol Star DegBound hloop
  have endpoints (e : E) : ∃ u v, ends e = s(u, v) := by
    obtain ⟨⟨u, v⟩, h⟩ := Sym2.mk_surjective (ends e)
    exact ⟨u, v, h.symm⟩
  have localBound (S : Finset E) (L : E → Finset ℕ)
      (hl : ∀ e ∈ S, ∀ u v, ends e = s(u, v) →
        max (Star S u).card (Star S v).card + min (Star S u).card (Star S v).card / 2 ≤
          (L e).card) : Sol S L := by
    let same (p : V → Bool) : Sym2 V → Prop :=
      Sym2.lift ⟨fun u v => p u = p v, fun _ _ => propext eq_comm⟩
    let inside (p : V → Bool) := S.filter fun e => same p (ends e)
    have ex : ∃ n : ℕ, ∃ p : V → Bool, (inside p).card = n :=
      ⟨_, fun _ => false, rfl⟩
    obtain ⟨p, hp⟩ := Nat.find_spec ex
    let T := inside p
    let R := S \ T
    have ts : T ⊆ S := filter_subset _ _
    have rs : R ⊆ S := sdiff_subset
    have splitDeg (x : V) : (Star R x).card + (Star T x).card = (Star S x).card := by
      have h : Star R x = Star S x \ Star T x := by
        ext e
        rw [mem_sdiff]
        simp only [Star, R, mem_filter, mem_sdiff]
        tauto
      rw [h, card_sdiff_add_card_eq_card (filter_subset_filter _ ts)]
    -- Flipping one vertex exchanges its two kinds of incident edges.
    have half (x : V) : 2 * (Star T x).card ≤ (Star S x).card := by
      let q : V → Bool := fun y => if y = x then !(p y) else p y
      have hmin : T.card ≤ (inside q).card := hp.trans_le (Nat.find_min' ex ⟨q, rfl⟩)
      have flip (e : E) : same q (ends e) ↔
          if x ∈ ends e then ¬ same p (ends e) else same p (ends e) := by
        obtain ⟨u, v, h⟩ := endpoints e
        have huv : u ≠ v := fun he => hloop e (by rw [h, Sym2.mk_isDiag_iff]; exact he)
        rw [h]
        change (q u = q v) ↔ (if x ∈ s(u, v) then ¬ (p u = p v) else (p u = p v))
        by_cases hu : u = x
        · subst u
          cases a : p x <;> cases b : p v <;> simp [q, huv.symm, Sym2.mem_iff, a, b]
        by_cases hv : v = x
        · subst v
          cases a : p u <;> cases b : p x <;> simp [q, hu, Sym2.mem_iff, a, b]
        simp [q, hu, hv, Ne.symm hu, Ne.symm hv, Sym2.mem_iff]
      have lost : T \ inside q = Star T x := by
        ext e
        simp only [Star, T, inside, mem_filter, mem_sdiff, flip]
        split <;> tauto
      have gained : inside q \ T = Star R x := by
        ext e
        simp only [Star, R, T, inside, mem_filter, mem_sdiff, flip]
        split <;> tauto
      have h := card_sdiff_le_card_sdiff_iff.mpr hmin
      rw [lost, gained] at h
      have := splitDeg x
      omega
    have link (e : E) (u v : V) (huv : ends e = s(u, v)) :
        (T.filter (Adj e)).card ≤ (Star T u).card + (Star T v).card := by
      refine le_trans (card_le_card ?_) (card_union_le (Star T u) (Star T v))
      intro f hf
      obtain ⟨hfT, _, x, hx, hf'⟩ := mem_filter.mp hf
      rw [huv, Sym2.mem_iff] at hx
      rcases hx with rfl | rfl
      · exact mem_union_left _ (mem_filter.mpr ⟨hfT, hf'⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hfT, hf'⟩)
    obtain ⟨c, hc, lc⟩ := (Conjectures.ListEdgeColouring.GreedyAndFatTriangleSharpness.1 V E ends).1
      hloop T L (by
        intro e he
        change (T.filter (Adj e)).card + 1 ≤ (L e).card
        obtain ⟨u, v, h⟩ := endpoints e
        have hpos : 0 < (Star T u).card :=
          card_pos.mpr ⟨e, mem_filter.mpr ⟨he, by rw [h]; exact Sym2.mem_mk_left _ _⟩⟩
        have hpos' : 0 < (Star T v).card :=
          card_pos.mpr ⟨e, mem_filter.mpr ⟨he, by rw [h]; exact Sym2.mem_mk_right _ _⟩⟩
        have h1 := hl e (ts he) u v h
        have h2 := link e u v h
        have h3 := half u
        have h4 := half v
        omega)
    let blocked := fun e => (T.filter (Adj e)).image c
    let avail := fun e => L e \ blocked e
    have bip : ∃ a : V → Bool, ∀ e ∈ R, ∀ u ∈ ends e, ∀ v ∈ ends e, u ≠ v → a u ≠ a v := by
      refine ⟨p, ?_⟩
      intro e he u hu v hv hne heq
      obtain ⟨heS, heT⟩ := mem_sdiff.mp he
      apply heT
      refine mem_filter.mpr ⟨heS, ?_⟩
      rw [(Sym2.mem_and_mem_iff hne).mp ⟨hu, hv⟩]
      exact heq
    have enough (e : E) (he : e ∈ R) (u v : V) (h : ends e = s(u, v)) :
        max (Star R u).card (Star R v).card ≤ (avail e).card := by
      have h1 := hl e (rs he) u v h
      have h2 : (blocked e).card ≤ (Star T u).card + (Star T v).card :=
        card_image_le.trans (link e u v h)
      have h3 : (L e).card ≤ (avail e).card + (blocked e).card := card_le_card_sdiff_add_card
      have h4 := splitDeg u
      have h5 := splitDeg v
      have h6 := half u
      have h7 := half v
      omega
    obtain ⟨d, hd, ld⟩ := Conjectures.ListEdgeColouring.BkwBipartiteLocalDegreeList V E ends
      hloop R avail bip enough
    have cross (e : E) (he : e ∈ R) (f : E) (hf : f ∈ T) (ha : Adj e f) : d e ≠ c f := by
      intro hh
      exact (mem_sdiff.mp (ld e he)).2 (mem_image.mpr ⟨f, mem_filter.mpr ⟨hf, ha⟩, hh.symm⟩)
    refine ⟨fun e => if e ∈ T then c e else d e, ?_, ?_⟩
    · intro e he f hf ha
      by_cases het : e ∈ T <;> by_cases hft : f ∈ T <;> simp only [het, hft, ite_true, ite_false]
      · exact hc e het f hft ha
      · obtain ⟨hne, x, hx, hy⟩ := ha
        exact (cross f (mem_sdiff.mpr ⟨hf, hft⟩) e het ⟨hne.symm, x, hy, hx⟩).symm
      · exact cross e (mem_sdiff.mpr ⟨he, het⟩) f hft ha
      · exact hd e (mem_sdiff.mpr ⟨he, het⟩) f (mem_sdiff.mpr ⟨hf, hft⟩) ha
    · intro e he
      change (if e ∈ T then c e else d e) ∈ L e
      split
      · exact lc e ‹e ∈ T›
      · exact (mem_sdiff.mp (ld e (mem_sdiff.mpr ⟨he, ‹e ∉ T›⟩))).1
  refine ⟨localBound, ?_⟩
  intro S d L hdeg hl
  apply localBound S L
  intro e he u v _
  have h1 := hdeg u
  have h2 := hdeg v
  have h3 := hl e he
  omega
