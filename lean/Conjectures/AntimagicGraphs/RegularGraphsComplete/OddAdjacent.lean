import Conjectures.AntimagicGraphs.RegularGraphsComplete.OddVertexGroups
import Conjectures.AntimagicGraphs.RegularGraphsComplete.OddTrailBatch

namespace AntimagicResearch.RegularOdd
open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
variable [DecidableRel G.Adj] [DecidableRel H.Adj]

abbrev vis (z : V) (T : List (Trail H)) := (vertexTrailEdges z T).toFinset

/-- The finite incidence ledger needed for an adjacent layer comparison:
one reserved incident edge, the actual trail visits at that vertex,
and all remaining incident edges. -/
structure LocalLedger (T : List (Trail H)) (z : V) (sigma : Sym2 V) (O : Finset (Sym2 V)) : Prop where
  incidence : G.incidenceFinset z = insert sigma (vis H z T ∪ O)
  fresh : sigma  ∉  vis H z T ∪ O
  disj : Disjoint (vis H z T) O

theorem adjacent_weight {F : Finset V} {N : Set V} (C : Cover H F N)
    (hN : C.trails.Nodup) (hOpen : ∀ t ∈ C.trails, t.first≠t.last)
    (hEnd : ∀ t ∈ C.trails, ∀ u ∈ C.trails, ∀ z, t.End H z → u.End H z → t=u)
    (f : Sym2 V → ℕ) (s l k : ℕ) (hsl : s  ≤  l)
    (hWin : Set.MapsTo f (trailSet C.trails) (Set.Icc s l))
    (hGood : ∀ t ∈ C.trails, WalkGood (F : Set V) t.p f (s+l))
    {u v : V} (hu : u ∈ F) (hv : v ∉ F) {eᵤ eᵥ : Sym2 V}
    {Oᵤ Oᵥ : Finset (Sym2 V)}
    (hdu : G.degree u=2*k+1) (hdv : G.degree v=2*k+1)
    (hlu : LocalLedger G H C.trails u eᵤ Oᵤ)
    (hlv : LocalLedger G H C.trails v eᵥ Oᵥ)
    (hoᵤ : ∀ e ∈ Oᵤ, f e ≤ s) (hoᵥ : ∀ e ∈ Oᵥ, l ≤ f e)
    (hle : f eᵤ < f eᵥ) :
    (∑ e  ∈  G.incidenceFinset u, f e) < ∑ e  ∈  G.incidenceFinset v, f e := by
  classical
  have hND := Cover.trails_nodup H F N C
  obtain ⟨B,hB₁,hB₂,hB₃,hB₄⟩ := grouped_sums f u C.trails hN hOpen (fun a ha b hb => hEnd a ha b hb u) hND
  obtain ⟨D,hD₁,hD₂,hD₃,hD₄⟩ := grouped_sums f v C.trails hN hOpen (fun a ha b hb => hEnd a ha b hb v) hND
  let Q := Oᵤ.toList.map f
  let R := Oᵥ.toList.map f
  have hQ : ∀ a ∈ Q, a ≤ s := by
    intro a ha
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    exact hoᵤ e (mem_toList.mp he)
  have hR : ∀ a ∈ R, l ≤ a := by
    intro a ha
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    exact hoᵥ e (mem_toList.mp he)
  have hPB : ∀ p ∈ B.paired, p.1+p.2 ≤ s+l := by
    intro p hp
    rw [hB₃] at hp
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
    exact (pairs_bound f u C.trails (s+l) hGood).1 e he hu
  have hPD : ∀ p ∈ D.paired, s+l ≤ p.1+p.2 := by
    intro p hp
    rw [hD₃] at hp
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
    exact (pairs_bound f v C.trails (s+l) hGood).2 e he hv
  have hent (z : V) {e : Sym2 V} (he : e ∈ vertexTrailEdges z C.trails) : f e ∈ Set.Icc s l :=
    hWin (List.mem_filter.mp he).1
  have hEB : ∀ a ∈ B.tip, a ≤ l := by
    intro a ha
    obtain ⟨e,he,rfl⟩ := hB₄ a ha
    exact (hent u he).2
  have hED : ∀ a ∈ D.tip, s ≤ a := by
    intro a ha
    obtain ⟨e,he,rfl⟩ := hD₄ a ha
    exact (hent v he).1
  have hTotU : (vis H u C.trails).card+Oᵤ.card+1=2*k+1 := by
    rw [←hdu,←G.card_incidenceFinset_eq_degree,hlu.incidence,card_insert_of_notMem hlu.fresh,
      card_union_of_disjoint hlu.disj]
  have hTotV : (vis H v C.trails).card+Oᵥ.card+1=2*k+1 := by
    rw [←hdv,←G.card_incidenceFinset_eq_degree,hlv.incidence,card_insert_of_notMem hlv.fresh,
      card_union_of_disjoint hlv.disj]
  have hqu : Q.length=Oᵤ.card := by simp [Q]
  have hrv : R.length=Oᵥ.card := by simp [R]
  have hNu : 2*B.paired.length+Q.length+B.tip.toList.length=2*k := by dsimp [vis] at hTotU; omega
  have hNv : 2*D.paired.length+R.length+D.tip.toList.length=2*k := by dsimp [vis] at hTotV; omega
  have hlt := crossLayer s l k B.paired D.paired Q R B.tip D.tip
    (f eᵤ) (f eᵥ) hsl hle hPB hPD hQ hR hEB hED hNu hNv
  have hq : Q.sum = ∑ e  ∈  Oᵤ, f e := by
    rw [←List.sum_toFinset f (nodup_toList Oᵤ),Finset.toList_toFinset]
  have hr : R.sum = ∑ e  ∈  Oᵥ, f e := by
    rw [←List.sum_toFinset f (nodup_toList Oᵥ),Finset.toList_toFinset]
  rw [hlu.incidence,hlv.incidence,sum_insert hlu.fresh,sum_insert hlv.fresh,
    sum_union hlu.disj,sum_union hlv.disj]
  dsimp [vis]
  rw [hB₂,hD₂]
  omega

end AntimagicResearch.RegularOdd
