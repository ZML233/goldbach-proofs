import Conjectures.TriangleLogSaving.J12.Analysis

namespace J12

theorem bad_pair_blocks {D S : Finset ℕ} {f : ℕ → ℕ → ℕ} {w v : ℕ → ℝ}
    (hD : D.card = 171) (hw : good D w) (hv : good D v)
    (hsub : S ⊆ D) (hf : Indexing S f)
    {r j i b : ℕ} (hr : r < 10) (hj : j < len r) (he : (j+1) % len r = i)
    (hi : i < len r) (hb : b = 0 ∨ b = 3)
    (bi : bad D (edge f r i) w v) (bj : bad D (edge f r j) w v) :
    ¬ bad D (block f b) w v := by
  intro bb
  have hbs := (block_sub hf (show b ≤ 3 by omega)).trans hsub
  have hbc := block_card hf (show b ≤ 3 by omega)
  have elim (t : ℕ) (ht : t < len r) (bt : bad D (edge f r t) w v)
      (hs : edge f r t ⊆ block f b ∨ Disjoint (edge f r t) (block f b)) : False := by
    have hts := (edge_sub hf hr ht).trans hsub
    have htc : (edge f r t).card = 2 := Finset.card_pair (edge_ne hf hr ht)
    rcases hs with hs | hs
    · exact bad_not_subset hD hw hv hts hbs bt bb (by omega) hs
    · exact bad_meet hD hw hv hts hbs (by omega) hbc.le bt bb hs
  exact (block_safe hf hr hj he hi hb).elim (elim i hi bi) (elim j hj bj)

end J12

namespace J12
open Finset

set_option maxHeartbeats 2000000 in
private theorem solve_ring (n i : ℕ) (u : ℕ → ℝ) (c : ℝ)
    (hn : n = 7 ∨ n = 9) (hi : i < n)
    (h : ∀ j < n, j ≠ i → (j+1) % n ≠ i → ea u n j = 0)
    (hs : (∑ j ∈ range n, u j) = -258*c)
    (hfirst : ep u = -28*c ∨ eqt u = -28*c)
    (hmore : (∀ j < n, j ≠ i → ea u n j = 0) ∨
      (ep u = -28*c ∧ eqt u = -28*c)) :
    c = 0 ∧ ∀ j < n, u j = 0 := by
  obtain ⟨hsum,hleft,hright,hrest,hzero,hone⟩ := cyc n i u hn hi h
  have hz : u i = -258*c := hsum.symm.trans hs
  have hc : c = 0 := by
    rcases hmore with hsingle | ⟨hp,hq⟩
    · obtain ⟨p,q⟩ := hone hsingle
      rcases hfirst with h | h
      · rcases p with p | p <;> linarith
      · rcases q with q | q <;> linarith
    · by_cases h3 : i < 3
      · linarith [hleft h3]
      by_cases h6 : i < 6
      · linarith [hright (by omega) h6]
      linarith [hrest (by omega)]
  have hi0 : u i = 0 := by rw [hz,hc,mul_zero]
  refine ⟨hc, ?_⟩
  rcases hmore with hsingle | ⟨hp,hq⟩
  · obtain ⟨p,q⟩ := hone hsingle
    exact hzero (by rcases p with p | p <;> linarith)
      (by rcases q with q | q <;> linarith) hi0
  · exact hzero (by rw [hp,hc,mul_zero]) (by rw [hq,hc,mul_zero]) hi0

private lemma len_cases (r : ℕ) : len r = 7 ∨ len r = 9 := by
  unfold len
  split <;> simp

private lemma row_vanish {u : ℕ → ℕ → ℝ} {r : ℕ}
    (h : ∀ s < 10, s ≠ r → ∀ j < len s, ea (u s) (len s) j = 0)
    {s : ℕ} (hs : s < 10) (hne : s ≠ r) :
    ∀ j < len s, u s j = 0 :=
  cyc_zero _ _ (len_cases s) (h s hs hne)

set_option maxHeartbeats 2000000 in
private theorem ring_recovery (u : ℕ → ℕ → ℝ) (c : ℝ)
    (hfirst : (∑ r ∈ range 10, ep (u r)) = -28*c ∨
        (∑ r ∈ range 10, eqt (u r)) = -28*c)
    (hc : (∀ r < 10, ∀ j < len r, ea (u r) (len r) j = 0) ∨
      (∃ r < 10, ∃ i < len r,
        (∀ s < 10, s ≠ r → ∀ j < len s, ea (u s) (len s) j = 0) ∧
        (∀ j < len r, j ≠ i → (j+1) % len r ≠ i → ea (u r) (len r) j = 0) ∧
        (∑ s ∈ range 10, ∑ j ∈ range (len s), u s j) = -258*c ∧
        ((∀ j < len r, j ≠ i → ea (u r) (len r) j = 0) ∨
          ((∑ s ∈ range 10, ep (u s)) = -28*c ∧
           (∑ s ∈ range 10, eqt (u s)) = -28*c)))) :
    c = 0 ∧ ∀ s < 10, ∀ j < len s, u s j = 0 := by
  rcases hc with hall | ⟨r,hr,i,hi,hother,h,ht,hmore⟩
  · have z (s : ℕ) (hs : s < 10) := cyc_zero _ _ (len_cases s) (hall s hs)
    refine ⟨?_, z⟩
    rcases hfirst with hp | hq
    · have hz : (∑ r ∈ range 10, ep (u r)) = 0 := by
        refine sum_eq_zero fun r hr => ?_
        have hh := z r (mem_range.mp hr)
        have hn := len_cases r
        unfold ep
        rw [hh 0 (by omega),hh 1 (by omega),hh 2 (by omega),add_zero,add_zero]
      linarith
    · have hz : (∑ r ∈ range 10, eqt (u r)) = 0 := by
        refine sum_eq_zero fun r hr => ?_
        have hh := z r (mem_range.mp hr)
        have hn := len_cases r
        unfold eqt
        rw [hh 3 (by omega),hh 4 (by omega),hh 5 (by omega),add_zero,add_zero]
      linarith
  · have hh (s : ℕ) (hs : s ∈ range 10) (hne : s ≠ r) :=
      row_vanish (u := u) hother (mem_range.mp hs) hne
    have ht' : (∑ j ∈ range (len r), u r j) = -258*c := by
      rw [← ht]
      symm
      refine sum_eq_single_of_mem r (mem_range.mpr hr) ?_
      intro s hs hne
      exact sum_eq_zero (fun j hj => hh s hs hne j (mem_range.mp hj))
    have hp : (∑ s ∈ range 10, ep (u s)) = ep (u r) := by
      refine sum_eq_single_of_mem r (mem_range.mpr hr) ?_
      intro s hs hne
      have hn := len_cases s
      have hz := hh s hs hne
      unfold ep
      rw [hz 0 (by omega),hz 1 (by omega),hz 2 (by omega),add_zero,add_zero]
    have hq : (∑ s ∈ range 10, eqt (u s)) = eqt (u r) := by
      refine sum_eq_single_of_mem r (mem_range.mpr hr) ?_
      intro s hs hne
      have hn := len_cases s
      have hz := hh s hs hne
      unfold eqt
      rw [hz 3 (by omega),hz 4 (by omega),hz 5 (by omega),add_zero,add_zero]
    rw [hp,hq] at hfirst hmore
    obtain ⟨hc,hzero⟩ := solve_ring (len r) i (u r) c (len_cases r) hi h ht' hfirst hmore
    refine ⟨hc, ?_⟩
    intro s hs
    by_cases he : s = r
    · exact he.symm ▸ hzero
    exact hh s (mem_range.mpr hs) he

end J12

namespace J12
open Finset

set_option maxHeartbeats 5000000 in
theorem works {D S : Finset ℕ} {f : ℕ → ℕ → ℕ}
    (hD : D.card = 171) (hS : S.card = 80) (hsub : S ⊆ D) (hf : Indexing S f)
    {w v : ℕ → ℝ} (hw : good D w) (hv : good D v)
    (out : ∀ x ∈ D \ S, readSq D {x} w = readSq D {x} v)
    (edges : ∀ r < 10, ∀ j < len r, readSq D (edge f r j) w = readSq D (edge f r j) v)
    (bp : readSq D (block f 0) w = readSq D (block f 0) v)
    (bq : readSq D (block f 3) w = readSq D (block f 3) v) : ∀ x ∈ D, w x = v x := by
  classical
  let c := valSum D w - valSum D v
  let d : ℕ → ℝ := fun x => 4 * (w x - v x) - c
  let u : ℕ → ℕ → ℝ := fun r j => d (f r j)
  let B := fun r j => bad D (edge f r j) w v
  have sub (r : ℕ) (hr : r < 10) (j : ℕ) (hj : j < len r) :
      edge f r j ⊆ D := (edge_sub hf hr hj).trans hsub
  have card (r : ℕ) (hr : r < 10) (j : ℕ) (hj : j < len r) :
      (edge f r j).card ≤ 30 := by simp [edge,edge_ne hf hr hj]
  have normal (r : ℕ) (hr : r < 10) (j : ℕ) (hj : j < len r) (hn : ¬ B r j) :
      ea (u r) (len r) j = 0 := by
    have he := normal_diff (sub r hr j hj) (edges r hr j hj) hn
    simp only [valSum, edge, sum_insert (show f r j ∉ ({f r ((j+1) % len r)} : Finset ℕ)
      by simpa using edge_ne hf hr hj), sum_singleton] at he
    unfold ea u d c valSum
    linarith only [he]
  have hpb : block f 0 ⊆ D := (block_sub hf (by decide : 0 ≤ 3)).trans hsub
  have hqb : block f 3 ⊆ D := (block_sub hf (le_refl 3)).trans hsub
  have hP (hn : ¬ bad D (block f 0) w v) :
      (∑ r ∈ range 10, ep (u r)) = -28*c := by
    have he : (∑ x ∈ block f 0, d x) = -28*c :=
      block_id (block_card hf (by decide)) (normal_diff hpb bp hn)
    rw [block_sum hf (by decide)] at he
    exact he
  have hQ (hn : ¬ bad D (block f 3) w v) :
      (∑ r ∈ range 10, eqt (u r)) = -28*c := by
    have he : (∑ x ∈ block f 3, d x) = -28*c :=
      block_id (block_card hf (by decide)) (normal_diff hqb bq hn)
    rw [block_sum hf (by decide)] at he
    exact he
  have hfirst : (∑ r ∈ range 10, ep (u r)) = -28*c ∨
      (∑ r ∈ range 10, eqt (u r)) = -28*c := by
    by_cases hp : bad D (block f 0) w v
    · right
      apply hQ
      intro hq
      exact bad_meet hD hw hv hpb hqb (block_card hf (by decide)).le
        (block_card hf (by decide)).le hp hq (blocks_disjoint hf)
    exact Or.inl (hP hp)
  have hall : c = 0 ∧ ∀ s < 10, ∀ j < len s, u s j = 0 := by
    refine ring_recovery u c hfirst ?_
    by_cases ex : ∃ r < 10, ∃ j < len r, B r j
    · right
      obtain ⟨r,hr,i,hi,bi,hstar⟩ := J12.star hf B ex
        (fun r hr j hj s hs k hk br bs =>
          bad_meet hD hw hv (sub r hr j hj) (sub s hs k hk)
            (card r hr j hj) (card s hs k hk) br bs)
      refine ⟨r,hr,i,hi,?_,?_,?_,?_⟩
      · intro s hs hne j hj
        exact normal s hs j hj (fun h => hne (hstar s hs j hj h).1)
      · intro j hj hji hji'
        exact normal r hr j hj (fun h => hji' ((hstar r hr j hj h).2.resolve_left hji))
      · have hout := out_of_bad hD hw hv out hsub (edge_sub hf hr hi) (card r hr i hi) bi
        have he : (∑ x ∈ S, d x) = -258*c :=
          total_id hD hS hsub (w := w) (v := v) rfl hout
        rw [hf.sum d] at he
        exact he
      · by_cases hmore : ∃ j < len r, j ≠ i ∧ B r j
        · obtain ⟨j,hj,ne,bj⟩ := hmore
          have ha := (hstar r hr j hj bj).2.resolve_left ne
          exact Or.inr ⟨hP (bad_pair_blocks hD hw hv hsub hf hr hj ha hi (Or.inl rfl) bi bj),
            hQ (bad_pair_blocks hD hw hv hsub hf hr hj ha hi (Or.inr rfl) bi bj)⟩
        · exact Or.inl fun j hj ne => normal r hr j hj
            (fun h => hmore ⟨j,hj,ne,h⟩)
    · exact Or.inl fun r hr j hj => normal r hr j hj (fun h => ex ⟨r,hr,j,hj,h⟩)
  have hsame : ∀ x ∈ S, w x = v x := by
    intro x hx
    obtain ⟨r,hr,j,hj,rfl⟩ := hf.onto x hx
    have he : 4 * (w (f r j) - v (f r j)) - c = 0 := hall.2 r hr j hj
    linarith only [he,hall.1]
  have hs : valSum S w = valSum S v := sum_congr rfl hsame
  have ht : valSum D w = valSum D v := sub_eq_zero.mp hall.1
  intro x hx
  by_cases h : x ∈ S
  · exact hsame x h
  exact out_zero hD hw hv out ht hs hsub x (mem_sdiff.mpr ⟨hx,h⟩)

end J12
