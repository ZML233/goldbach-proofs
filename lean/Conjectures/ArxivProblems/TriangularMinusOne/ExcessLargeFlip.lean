import Conjectures.ArxivProblems.TriangularMinusOne.ExcessLargeRules
import Conjectures.ArxivProblems.TriangularMinusOne.EquilSurfaceBridge
import Conjectures.ArxivProblems.TriangularMinusOne.ExcessTwoNopair

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Section 7.2a (`ExcessLargeFlip`):
- Simultaneous flipping of a vertex-disjoint matching `ms : List D` of critical edges on a
  `HomotopyDiskPlane D V` via `HomotopyDiskPlane.flip`.
- Exact `totalP` bound after flipping:
    `2 ≤ P - 2 * ms.length + (sharedDeg5 G_p ms).card`
  (via `toDefectPlane`, `totalP_ne_zero`, and `lemma_minmass`).
- **Shared-deg-5 bounds** via `lemma_binary_edges` and `lemma_common_neighbors`:
  - Any two vertex-disjoint critical edges share AT MOST 1 opposite vertex.
  - A `deg 5` vertex opposite to 2 vertex-disjoint critical edges supports `≥ 3` positive edges.
  - Adding any subset `S` of `sharedDeg5` vertices to `posVerts` creates ZERO new unsupported edges,
    giving `2 * (P - S.card) - (|E_+| - |E_+(S)|) ≤ 6`.
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

section ExcessLargeFlip

variable {D V : Type*}

/-- The 6-dart diamond around dart `d₀`. -/
noncomputable def dartDia (T : DartTri D V) (d₀ : D) : Finset D :=
  {d₀, T.nextF d₀, T.prevF d₀, T.twin d₀, T.nextF (T.twin d₀), T.prevF (T.twin d₀)}

/-- A list `ms` of darts forms a vertex-disjoint matching of critical edges in `G`. -/
def IsCritMatching (G : PlaneTri D V) (ms : List D) : Prop :=
  (∀ d ∈ ms, 6 < G.deg (G.T.vert d) ∧ 6 < G.deg (G.T.head d) ∧
    G.deg (G.oppLeft d) < 6 ∧ G.deg (G.oppRight d) < 6) ∧
  ms.Pairwise (fun a b =>
    G.T.vert a ≠ G.T.vert b ∧ G.T.vert a ≠ G.T.head b ∧
    G.T.head a ≠ G.T.vert b ∧ G.T.head a ≠ G.T.head b)

/-- A dart `d` in the diamond of a critical edge `e` has its unique positive-endpoint
characterization: either `{vert d, head d} = {vert e, head e}`, or one endpoint is in
`{vert e, head e}` and the other has degree `< 6`. -/
private lemma dartDia_pos_class (G : PlaneTri D V) {e d : D}
    (he : 6 < G.deg (G.T.vert e) ∧ 6 < G.deg (G.T.head e) ∧
      G.deg (G.oppLeft e) < 6 ∧ G.deg (G.oppRight e) < 6)
    (hd : d ∈ dartDia G.T e) :
    (6 < G.deg (G.T.vert d) → G.T.vert d = G.T.vert e ∨ G.T.vert d = G.T.head e) ∧
    (6 < G.deg (G.T.head d) → G.T.head d = G.T.vert e ∨ G.T.head d = G.T.head e) ∧
    (6 < G.deg (G.T.vert d) ∨ 6 < G.deg (G.T.head d)) := by
  simp only [dartDia, Finset.mem_insert, Finset.mem_singleton] at hd
  have hv_nf : G.T.vert (G.T.nextF e) = G.T.head e := G.T.vert_nextF e
  have hh_nf : G.T.head (G.T.nextF e) = G.oppLeft e := by
    unfold DartTri.head PlaneTri.oppLeft; rw [← G.T.vert_nextF]; rfl
  have hv_pf : G.T.vert (G.T.prevF e) = G.oppLeft e := rfl
  have hh_pf : G.T.head (G.T.prevF e) = G.T.vert e := by
    unfold DartTri.head; rw [← G.T.vert_nextF, G.T.nextF_prevF]
  have hv_tw : G.T.vert (G.T.twin e) = G.T.head e := rfl
  have hh_tw : G.T.head (G.T.twin e) = G.T.vert e := by
    unfold DartTri.head; rw [G.T.twin_invol]
  have hv_nfw : G.T.vert (G.T.nextF (G.T.twin e)) = G.T.vert e := by
    rw [G.T.vert_nextF]; exact hh_tw
  have hh_nfw : G.T.head (G.T.nextF (G.T.twin e)) = G.oppRight e := by
    unfold DartTri.head PlaneTri.oppRight; rw [← G.T.vert_nextF]; rfl
  have hv_pfw : G.T.vert (G.T.prevF (G.T.twin e)) = G.oppRight e := rfl
  have hh_pfw : G.T.head (G.T.prevF (G.T.twin e)) = G.T.head e := by
    unfold DartTri.head; rw [← G.T.vert_nextF, G.T.nextF_prevF]
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun _ => Or.inl rfl, fun _ => Or.inr rfl, Or.inl he.1⟩
  · rw [hv_nf, hh_nf]; exact ⟨fun _ => Or.inr rfl, fun h => by omega, Or.inl he.2.1⟩
  · rw [hv_pf, hh_pf]; exact ⟨fun h => by omega, fun _ => Or.inl rfl, Or.inr he.1⟩
  · rw [hv_tw, hh_tw]; exact ⟨fun _ => Or.inr rfl, fun _ => Or.inl rfl, Or.inl he.2.1⟩
  · rw [hv_nfw, hh_nfw]; exact ⟨fun _ => Or.inl rfl, fun h => by omega, Or.inl he.1⟩
  · rw [hv_pfw, hh_pfw]; exact ⟨fun h => by omega, fun _ => Or.inr rfl, Or.inr he.2.1⟩

/-- Two vertex-disjoint critical edges have completely disjoint 6-dart diamonds! -/
lemma crit_dartDia_disjoint (G : PlaneTri D V) {a b : D}
    (ha : 6 < G.deg (G.T.vert a) ∧ 6 < G.deg (G.T.head a) ∧
      G.deg (G.oppLeft a) < 6 ∧ G.deg (G.oppRight a) < 6)
    (hb : 6 < G.deg (G.T.vert b) ∧ 6 < G.deg (G.T.head b) ∧
      G.deg (G.oppLeft b) < 6 ∧ G.deg (G.oppRight b) < 6)
    (hdisj : G.T.vert a ≠ G.T.vert b ∧ G.T.vert a ≠ G.T.head b ∧
      G.T.head a ≠ G.T.vert b ∧ G.T.head a ≠ G.T.head b) :
    Disjoint (dartDia G.T a) (dartDia G.T b) := by
  refine Finset.disjoint_left.mpr fun d hda hdb => ?_
  have ca := dartDia_pos_class G ha hda
  have cb := dartDia_pos_class G hb hdb
  rcases ca.2.2 with hv | hh
  · rcases ca.1 hv with h1 | h1 <;> rcases cb.1 hv with h2 | h2
    · exact hdisj.1 (h1.symm.trans h2)
    · exact hdisj.2.1 (h1.symm.trans h2)
    · exact hdisj.2.2.1 (h1.symm.trans h2)
    · exact hdisj.2.2.2 (h1.symm.trans h2)
  · rcases ca.2.1 hh with h1 | h1 <;> rcases cb.2.1 hh with h2 | h2
    · exact hdisj.1 (h1.symm.trans h2)
    · exact hdisj.2.1 (h1.symm.trans h2)
    · exact hdisj.2.2.1 (h1.symm.trans h2)
    · exact hdisj.2.2.2 (h1.symm.trans h2)

/-- Outside `dartDia T d₀`, `T.flip d₀` leaves `twin`, `nextF`, `prevF`, `vert`, and `head` unchanged! -/
private lemma flip_unchanged_outside (T : DartTri D V) (d₀ : D)
    (hdisj : T.twin d₀ ≠ T.nextF d₀ ∧ T.twin d₀ ≠ T.prevF d₀)
    {d : D} (hd : d ∉ dartDia T d₀) :
    (T.flip d₀ hdisj).twin d = T.twin d ∧
    (T.flip d₀ hdisj).nextF d = T.nextF d ∧
    (T.flip d₀ hdisj).prevF d = T.prevF d ∧
    (T.flip d₀ hdisj).vert d = T.vert d ∧
    (T.flip d₀ hdisj).head d = T.head d := by
  simp only [dartDia, Finset.mem_insert, Finset.mem_singleton, not_or] at hd
  obtain ⟨h0, h1, h2, he0, he1, he2⟩ := hd
  have htw : (T.flip d₀ hdisj).twin d = T.twin d := rfl
  have hnf : (T.flip d₀ hdisj).nextF d = T.nextF d := by
    change (if d = d₀ then T.prevF d₀
      else if d = T.prevF d₀ then T.nextF (T.twin d₀)
      else if d = T.nextF (T.twin d₀) then d₀
      else if d = T.twin d₀ then T.prevF (T.twin d₀)
      else if d = T.prevF (T.twin d₀) then T.nextF d₀
      else if d = T.nextF d₀ then T.twin d₀
      else T.nextF d) = T.nextF d
    simp only [h0, h1, h2, he0, he1, he2, ↓reduceIte]
  have hv : (T.flip d₀ hdisj).vert d = T.vert d := by
    change (if d = d₀ then T.vert (T.prevF (T.twin d₀))
      else if d = T.twin d₀ then T.vert (T.prevF d₀)
      else T.vert d) = T.vert d
    simp only [h0, he0, ↓reduceIte]
  have htd_ne0 : T.twin d ≠ d₀ := fun h => he0 (by rw [← h, T.twin_invol])
  have htd_nee0 : T.twin d ≠ T.twin d₀ := fun h => h0 (by rw [← T.twin_invol d, h, T.twin_invol])
  have hh : (T.flip d₀ hdisj).head d = T.head d := by
    unfold DartTri.head; rw [htw]
    change (if T.twin d = d₀ then T.vert (T.prevF (T.twin d₀))
      else if T.twin d = T.twin d₀ then T.vert (T.prevF d₀)
      else T.vert (T.twin d)) = T.vert (T.twin d)
    simp only [htd_ne0, htd_nee0, ↓reduceIte]
  have hpf_not : T.prevF d ∉ dartDia T d₀ := by
    intro hmem
    have : T.nextF (T.prevF d) = d := T.nextF_prevF d
    simp only [dartDia, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h | h | h
    · exact h1 (by rw [← this, h])
    · exact h2 (by rw [← this, h]; rfl)
    · exact h0 (by rw [← this, h, T.nextF_prevF])
    · exact he1 (by rw [← this, h])
    · exact he2 (by rw [← this, h]; rfl)
    · exact he0 (by rw [← this, h, T.nextF_prevF])
  have hpf : (T.flip d₀ hdisj).prevF d = T.prevF d := by
    have hnf_pf : (T.flip d₀ hdisj).nextF (T.prevF d) = d := by
      simp only [dartDia, Finset.mem_insert, Finset.mem_singleton, not_or] at hpf_not
      change (if T.prevF d = d₀ then T.prevF d₀
        else if T.prevF d = T.prevF d₀ then T.nextF (T.twin d₀)
        else if T.prevF d = T.nextF (T.twin d₀) then d₀
        else if T.prevF d = T.twin d₀ then T.prevF (T.twin d₀)
        else if T.prevF d = T.prevF (T.twin d₀) then T.nextF d₀
        else if T.prevF d = T.nextF d₀ then T.twin d₀
        else T.nextF (T.prevF d)) = d
      simp only [hpf_not.1, hpf_not.2.1, hpf_not.2.2.1, hpf_not.2.2.2.1, hpf_not.2.2.2.2.1, hpf_not.2.2.2.2.2, ↓reduceIte]
      exact T.nextF_prevF d
    have h := (T.flip d₀ hdisj).prevF_nextF (T.prevF d)
    rwa [hnf_pf] at h
  exact ⟨htw, hnf, hpf, hv, hh⟩

/-- Number of edges in `ms` having `w` as an opposite vertex. -/
noncomputable def oppCount (G : PlaneTri D V) (ms : List D) (w : V) : ℕ :=
  (ms.filter (fun d => w = G.oppLeft d ∨ w = G.oppRight d)).length

/-- Number of edges in `ms` having `v` as an endpoint. -/
noncomputable def endCount (G : PlaneTri D V) (ms : List D) (v : V) : ℕ :=
  (ms.filter (fun d => v = G.T.vert d ∨ v = G.T.head d)).length

/-- Any vertex `w` of degree `< 6` is opposite to AT MOST 2 vertex-disjoint critical edges
(since each edge contributes 2 distinct positive neighbors of `w`). -/
lemma oppCount_le_two_of_deg_lt_six (G : SimplePlaneTri D V) (hdeg4 : ∀ v : V, 4 ≤ G.deg v)
    (ms : List D) (hM : IsCritMatching G.toPlaneTri ms) {w : V} (hw : G.deg w < 6) :
    oppCount G.toPlaneTri ms w ≤ 2 := by
  set F := ms.filter (fun d => w = G.toPlaneTri.oppLeft d ∨ w = G.toPlaneTri.oppRight d)
  have hF_nod : F.Nodup := by
    refine List.Pairwise.imp ?_ (hM.2.filter _)
    intro a b hab heq; subst heq; exact hab.1 rfl
  -- Map each `d ∈ F` to its two distinct neighbors `{vert d, head d}` of `w`!
  let nbrSet : Finset V := F.toFinset.biUnion (fun d => {G.T.vert d, G.T.head d})
  have hcard_eq : nbrSet.card = 2 * F.length := by
    rw [Finset.card_biUnion]
    · have hsum : ∑ d ∈ F.toFinset, ({G.T.vert d, G.T.head d} : Finset V).card = ∑ _d ∈ F.toFinset, 2 :=
        Finset.sum_congr rfl fun d _ => Finset.card_pair (G.no_loop d)
      rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm, List.toFinset_card_of_nodup hF_nod]
    · intro a ha b hb hab
      have hpw : G.T.vert a ≠ G.T.vert b ∧ G.T.vert a ≠ G.T.head b ∧
          G.T.head a ≠ G.T.vert b ∧ G.T.head a ≠ G.T.head b := by
        have hpa := hM.2.filter (fun d => w = G.toPlaneTri.oppLeft d ∨ w = G.toPlaneTri.oppRight d)
        have ha' : a ∈ F := List.mem_toFinset.mp ha
        have hb' : b ∈ F := List.mem_toFinset.mp hb
        obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem ha'
        obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hb'
        have hne : ia ≠ ib := fun h => hab (by subst h; rfl)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact List.pairwise_iff_getElem.mp hpa ia ib hia hib hlt
        · have h := List.pairwise_iff_getElem.mp hpa ib ia hib hia hgt
          exact ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩
      refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
      · exact hpw.1 h
      · exact hpw.2.1 h
      · exact hpw.2.2.1 h
      · exact hpw.2.2.2 h
  have hcard_le : nbrSet.card ≤ G.deg w := by
    have hex : ∀ x ∈ nbrSet, ∃ d : D, G.T.vert d = w ∧ G.T.head d = x := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨d, hd, hdx⟩
      have hdw := (List.mem_filter.mp (List.mem_toFinset.mp hd)).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hdx
      have hvw : w = G.toPlaneTri.oppLeft d ∨ w = G.toPlaneTri.oppRight d := by simpa using hdw
      rcases hdx with rfl | rfl
      · rcases hvw with rfl | rfl
        · exact G.toPlaneTri.adj_symm (G.toPlaneTri.adj_vert_oppLeft d)
        · exact G.toPlaneTri.adj_symm (G.toPlaneTri.adj_vert_oppRight d)
      · rcases hvw with rfl | rfl
        · exact G.toPlaneTri.adj_symm (G.toPlaneTri.adj_head_oppLeft d)
        · exact G.toPlaneTri.adj_symm (G.toPlaneTri.adj_head_oppRight d)
    obtain ⟨d₀, hd₀⟩ := G.exists_dart w
    let orb : Finset V := (Finset.range (G.deg w)).image (fun i => G.T.head (G.T.rotVInv^[i] d₀))
    have hsub : nbrSet ⊆ orb := by
      intro x hx
      obtain ⟨e, hev, heh⟩ := hex x hx
      obtain ⟨k, hk, hkeq⟩ := rotVInv_trans G.toPlaneTri d₀ e (hd₀.trans hev.symm)
      rw [hd₀] at hk
      exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, by rw [hkeq, heh]⟩
    calc nbrSet.card ≤ orb.card := Finset.card_le_card hsub
      _ ≤ (Finset.range (G.deg w)).card := Finset.card_image_le
      _ = G.deg w := Finset.card_range _
  change F.length ≤ 2; omega

/-- Set of degree-5 vertices appearing as opposite vertex of at least 2 edges in `ms`. -/
noncomputable def sharedDeg5 (G : PlaneTri D V) (ms : List D) : Finset V :=
  G.suppV.filter (fun w => G.deg w = 5 ∧ 2 ≤ oppCount G ms w)

/-- Helper: `G.toPlaneTri.oppLeft d ≠ G.toPlaneTri.oppRight d` implies `d` can be flipped
with exact degree change and untouched exterior outside `dartDia`. -/
theorem totalP_flip_matching_ge_two (G : HomotopyDiskPlane D V) (G_p : PhysPlane D V)
    (hG : G.toPlaneTri = G_p.toPlaneTri)
    (ms : List D) (hM : IsCritMatching G_p.toPlaneTri ms) :
    2 ≤ G_p.toPlaneTri.totalP - 2 * ms.length + (sharedDeg5 G_p.toPlaneTri ms).card := by
  have hdeg_eq : ∀ v : V, G.deg v = G_p.deg v := fun v => by rw [PlaneTri.deg, PlaneTri.deg, hG]
  have hT_eq : G.T = G_p.T := by rw [PlaneTri.T, PlaneTri.T, hG]
  let hGS : SimplePlaneTri D V := G_p.toSimplePlaneTri
  have hdeg4 : ∀ v : V, 4 ≤ G_p.deg v := G_p.deg_ge_four
  have hms_nod : ms.Nodup := by
    refine List.Pairwise.imp ?_ hM.2
    intro a b hab heq; subst heq; exact hab.1 rfl
  have hms_dia_disj : ∀ a ∈ ms, ∀ b ∈ ms, a ≠ b → Disjoint (dartDia G_p.T a) (dartDia G_p.T b) := by
    intro a ha b hb hab
    obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hb
    have hne : ia ≠ ib := fun h => hab (by subst h; rfl)
    have hpw : G_p.T.vert ms[ia] ≠ G_p.T.vert ms[ib] ∧ G_p.T.vert ms[ia] ≠ G_p.T.head ms[ib] ∧
        G_p.T.head ms[ia] ≠ G_p.T.vert ms[ib] ∧ G_p.T.head ms[ia] ≠ G_p.T.head ms[ib] := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact List.pairwise_iff_getElem.mp hM.2 ia ib hia hib hlt
      · have h := List.pairwise_iff_getElem.mp hM.2 ib ia hib hia hgt
        exact ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩
    exact crit_dartDia_disjoint G_p.toPlaneTri (hM.1 _ ha) (hM.1 _ hb) hpw
  -- Inductive sequential flip along `ms`, carrying the exact degree change from the initial segment flipped so far!
  have haux : ∀ (rem : List D) (done : List D) (H : HomotopyDiskPlane D V),
      (∀ d ∈ rem, d ∈ ms) →
      (∀ d ∈ done, d ∈ ms) →
      (∀ d ∈ rem, ∀ e ∈ done, d ≠ e) →
      rem.Nodup →
      (∀ v : V, (H.deg v : ℤ) = (G_p.deg v : ℤ) -
        (endCount G_p.toPlaneTri done v : ℤ) + (oppCount G_p.toPlaneTri done v : ℤ)) →
      (∀ d ∈ rem,
        H.T.twin d = G_p.T.twin d ∧ H.T.nextF d = G_p.T.nextF d ∧ H.T.prevF d = G_p.T.prevF d ∧
        H.T.nextF (H.T.twin d) = G_p.T.nextF (G_p.T.twin d) ∧
        H.T.prevF (H.T.twin d) = G_p.T.prevF (G_p.T.twin d) ∧
        H.T.vert d = G_p.T.vert d ∧ H.T.head d = G_p.T.head d ∧
        H.toPlaneTri.oppLeft d = G_p.toPlaneTri.oppLeft d ∧
        H.toPlaneTri.oppRight d = G_p.toPlaneTri.oppRight d) →
      done.Pairwise (fun a b => G_p.T.vert a ≠ G_p.T.vert b ∧ G_p.T.vert a ≠ G_p.T.head b ∧
        G_p.T.head a ≠ G_p.T.vert b ∧ G_p.T.head a ≠ G_p.T.head b) →
      rem.Pairwise (fun a b => G_p.T.vert a ≠ G_p.T.vert b ∧ G_p.T.vert a ≠ G_p.T.head b ∧
        G_p.T.head a ≠ G_p.T.vert b ∧ G_p.T.head a ≠ G_p.T.head b) →
      (∀ a ∈ rem, ∀ b ∈ done, G_p.T.vert a ≠ G_p.T.vert b ∧ G_p.T.vert a ≠ G_p.T.head b ∧
        G_p.T.head a ≠ G_p.T.vert b ∧ G_p.T.head a ≠ G_p.T.head b) →
      ∃ H' : HomotopyDiskPlane D V,
        (∀ v : V, (H'.deg v : ℤ) = (G_p.deg v : ℤ) -
          (endCount G_p.toPlaneTri (rem ++ done) v : ℤ) + (oppCount G_p.toPlaneTri (rem ++ done) v : ℤ)) ∧
        (∀ v : V, H'.deg v ≠ 6 → v ∈ H'.suppV) := by
    intro rem; induction rem with
    | nil =>
      intro done H _ _ _ _ hdeg _ _ _ _
      exact ⟨H, by simpa using hdeg, fun v hv => by by_contra hn; exact hv (H.deg_eq_six_of_notMem v hn)⟩
    | cons d₀ rest ih =>
      intro done H hrem_sub hdone_sub hne_rd hrem_nod hdeg hpres hdone_pw hrem_pw hrd
      have hd0_ms : d₀ ∈ ms := hrem_sub d₀ (by simp)
      have hc0 := hM.1 d₀ hd0_ms
      have hp0 := hpres d₀ (by simp)
      have hdisj0_p : G_p.T.twin d₀ ≠ G_p.T.nextF d₀ ∧ G_p.T.twin d₀ ≠ G_p.T.prevF d₀ := by
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have hv := congrArg G_p.T.head h
          have hh1 : G_p.T.head (G_p.T.twin d₀) = G_p.T.vert d₀ := by unfold DartTri.head; rw [G_p.T.twin_invol]
          have hh2 : G_p.T.head (G_p.T.nextF d₀) = G_p.toPlaneTri.oppLeft d₀ := by unfold DartTri.head PlaneTri.oppLeft; rw [← G_p.T.vert_nextF]; rfl
          rw [hh1, hh2] at hv; rw [hv] at hc0; omega
        · have hv := congrArg G_p.T.vert h; change G_p.T.head d₀ = G_p.toPlaneTri.oppLeft d₀ at hv; rw [hv] at hc0; omega
      have hdisj0 : H.T.twin d₀ ≠ H.T.nextF d₀ ∧ H.T.twin d₀ ≠ H.T.prevF d₀ := by
        rw [hp0.1, hp0.2.1, hp0.2.2.1]; exact hdisj0_p
      have hXY0 : H.T.vert d₀ ≠ H.T.head d₀ := by
        rw [hp0.2.2.2.2.2.1, hp0.2.2.2.2.2.2.1]; exact G_p.no_loop d₀
      have hXU0 : H.T.vert d₀ ≠ H.T.vert (H.T.prevF d₀) := fun h => by
        change H.T.vert d₀ = H.toPlaneTri.oppLeft d₀ at h
        rw [hp0.2.2.2.2.2.1, hp0.2.2.2.2.2.2.2.1] at h; rw [h] at hc0; omega
      have hXV0 : H.T.vert d₀ ≠ H.T.vert (H.T.prevF (H.T.twin d₀)) := fun h => by
        change H.T.vert d₀ = H.toPlaneTri.oppRight d₀ at h
        rw [hp0.2.2.2.2.2.1, hp0.2.2.2.2.2.2.2.2] at h; rw [h] at hc0; omega
      have hYU0 : H.T.head d₀ ≠ H.T.vert (H.T.prevF d₀) := fun h => by
        change H.T.head d₀ = H.toPlaneTri.oppLeft d₀ at h
        rw [hp0.2.2.2.2.2.2.1, hp0.2.2.2.2.2.2.2.1] at h; rw [h] at hc0; omega
      have hYV0 : H.T.head d₀ ≠ H.T.vert (H.T.prevF (H.T.twin d₀)) := fun h => by
        change H.T.head d₀ = H.toPlaneTri.oppRight d₀ at h
        rw [hp0.2.2.2.2.2.2.1, hp0.2.2.2.2.2.2.2.2] at h; rw [h] at hc0; omega
      have hUV0 : H.T.vert (H.T.prevF d₀) ≠ H.T.vert (H.T.prevF (H.T.twin d₀)) := by
        change H.toPlaneTri.oppLeft d₀ ≠ H.toPlaneTri.oppRight d₀
        rw [hp0.2.2.2.2.2.2.2.1, hp0.2.2.2.2.2.2.2.2]; exact hGS.oppLeft_ne_oppRight hdeg4 d₀
      -- Endpoints of `d₀` have degree unchanged from `G_p` (`≥ 7`)!
      have hend0_zero : ∀ v, (v = G_p.T.vert d₀ ∨ v = G_p.T.head d₀) →
          endCount G_p.toPlaneTri done v = 0 ∧ oppCount G_p.toPlaneTri done v = 0 := by
        intro v hv
        constructor
        · unfold endCount; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro b hb; simp only [decide_eq_true_eq]
          have hp := hrd d₀ (by simp) b hb
          rcases hv with rfl | rfl <;> rintro (h | h)
          · exact hp.1 h
          · exact hp.2.1 h
          · exact hp.2.2.1 h
          · exact hp.2.2.2 h
        · unfold oppCount; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro b hb; simp only [decide_eq_true_eq]
          have hcb := hM.1 b (hdone_sub b hb)
          rcases hv with rfl | rfl <;> rintro (h | h) <;> (rw [h] at hc0; omega)
      have hH_v0 : 6 < H.deg (G_p.T.vert d₀) := by
        have h1 := hdeg (G_p.T.vert d₀); have ⟨h2, h3⟩ := hend0_zero _ (Or.inl rfl); omega
      have hH_h0 : 6 < H.deg (G_p.T.head d₀) := by
        have h1 := hdeg (G_p.T.head d₀); have ⟨h2, h3⟩ := hend0_zero _ (Or.inr rfl); omega
      let H₁ := H.flip d₀ hdisj0 hXY0 hXU0 hXV0 hYU0 hYV0 hUV0
      have hH1_deg : ∀ v : V, (H₁.deg v : ℤ) = (G_p.deg v : ℤ) -
          (endCount G_p.toPlaneTri (d₀ :: done) v : ℤ) + (oppCount G_p.toPlaneTri (d₀ :: done) v : ℤ) := by
        intro v
        have hstep : (H₁.deg v : ℤ) = (H.deg v : ℤ) -
            (if v = G_p.T.vert d₀ ∨ v = G_p.T.head d₀ then 1 else 0) +
            (if v = G_p.toPlaneTri.oppLeft d₀ ∨ v = G_p.toPlaneTri.oppRight d₀ then 1 else 0) := by
          change ((if v = H.T.vert d₀ then H.deg (H.T.vert d₀) - 1
            else if v = H.T.head d₀ then H.deg (H.T.head d₀) - 1
            else if v = H.toPlaneTri.oppLeft d₀ then H.deg (H.toPlaneTri.oppLeft d₀) + 1
            else if v = H.toPlaneTri.oppRight d₀ then H.deg (H.toPlaneTri.oppRight d₀) + 1
            else H.deg v : ℕ) : ℤ) = _
          rw [hp0.2.2.2.2.2.1, hp0.2.2.2.2.2.2.1, hp0.2.2.2.2.2.2.2.1, hp0.2.2.2.2.2.2.2.2]
          have hneLR := hGS.oppLeft_ne_oppRight hdeg4 d₀
          by_cases h1 : v = G_p.T.vert d₀
          · subst h1
            have hnL : G_p.T.vert d₀ ≠ G_p.toPlaneTri.oppLeft d₀ := fun h => by rw [h] at hc0; omega
            have hnR : G_p.T.vert d₀ ≠ G_p.toPlaneTri.oppRight d₀ := fun h => by rw [h] at hc0; omega
            simp [hnL, hnR]; omega
          by_cases h2 : v = G_p.T.head d₀
          · subst h2
            have hnL : G_p.T.head d₀ ≠ G_p.toPlaneTri.oppLeft d₀ := fun h => by rw [h] at hc0; omega
            have hnR : G_p.T.head d₀ ≠ G_p.toPlaneTri.oppRight d₀ := fun h => by rw [h] at hc0; omega
            simp [h1, hnL, hnR]; omega
          by_cases h3 : v = G_p.toPlaneTri.oppLeft d₀
          · subst h3; simp [h1, h2]
          by_cases h4 : v = G_p.toPlaneTri.oppRight d₀
          · subst h4; simp [h1, h2, h3]
          · simp [h1, h2, h3, h4]
        have he_cons : endCount G_p.toPlaneTri (d₀ :: done) v =
            (if v = G_p.T.vert d₀ ∨ v = G_p.T.head d₀ then 1 else 0) + endCount G_p.toPlaneTri done v := by
          unfold endCount; rw [List.filter_cons]
          by_cases hc : v = G_p.T.vert d₀ ∨ v = G_p.T.head d₀ <;> simp [hc, add_comm]
        have ho_cons : oppCount G_p.toPlaneTri (d₀ :: done) v =
            (if v = G_p.toPlaneTri.oppLeft d₀ ∨ v = G_p.toPlaneTri.oppRight d₀ then 1 else 0) + oppCount G_p.toPlaneTri done v := by
          unfold oppCount; rw [List.filter_cons]
          by_cases hc : v = G_p.toPlaneTri.oppLeft d₀ ∨ v = G_p.toPlaneTri.oppRight d₀ <;> simp [hc, add_comm]
        rw [hstep, hdeg v, he_cons, ho_cons]; push_cast; ring
      have hpres1 : ∀ d ∈ rest,
          H₁.T.twin d = G_p.T.twin d ∧ H₁.T.nextF d = G_p.T.nextF d ∧ H₁.T.prevF d = G_p.T.prevF d ∧
          H₁.T.nextF (H₁.T.twin d) = G_p.T.nextF (G_p.T.twin d) ∧
          H₁.T.prevF (H₁.T.twin d) = G_p.T.prevF (G_p.T.twin d) ∧
          H₁.T.vert d = G_p.T.vert d ∧ H₁.T.head d = G_p.T.head d ∧
          H₁.toPlaneTri.oppLeft d = G_p.toPlaneTri.oppLeft d ∧
          H₁.toPlaneTri.oppRight d = G_p.toPlaneTri.oppRight d := by
        intro d hd
        have hd_ms := hrem_sub d (by simp [hd])
        have hpd := hpres d (by simp [hd])
        have hne_d : d ≠ d₀ := fun h => (List.nodup_cons.mp hrem_nod).1 (h ▸ hd)
        have hdisj_d := hms_dia_disj d hd_ms d₀ hd0_ms hne_d
        have hdia_H : dartDia H.T d₀ = dartDia G_p.T d₀ := by
          unfold dartDia; rw [hp0.2.1, hp0.2.2.1, hp0.2.2.2.1, hp0.2.2.2.2.1, hp0.1]
        have hnot_in : ∀ x ∈ dartDia G_p.T d, x ∉ dartDia H.T d₀ := fun x hx hmem =>
          Finset.disjoint_left.mp hdisj_d hx (hdia_H ▸ hmem)
        have hd_out := flip_unchanged_outside H.T d₀ hdisj0 (hnot_in d (by simp [dartDia]))
        have htd_out := flip_unchanged_outside H.T d₀ hdisj0 (hnot_in (G_p.T.twin d) (by simp [dartDia]))
        have hpf_out := flip_unchanged_outside H.T d₀ hdisj0 (hnot_in (G_p.T.prevF d) (by simp [dartDia]))
        have hpfw_out := flip_unchanged_outside H.T d₀ hdisj0 (hnot_in (G_p.T.prevF (G_p.T.twin d)) (by simp [dartDia]))
        have hH1_T : H₁.T = H.T.flip d₀ hdisj0 := rfl
        have htw_d : H₁.T.twin d = G_p.T.twin d := by rw [hH1_T]; exact hd_out.1.trans hpd.1
        have hnf_d : H₁.T.nextF d = G_p.T.nextF d := by rw [hH1_T]; exact hd_out.2.1.trans hpd.2.1
        have hpf_d : H₁.T.prevF d = G_p.T.prevF d := by rw [hH1_T]; exact hd_out.2.2.1.trans hpd.2.2.1
        have hv_d : H₁.T.vert d = G_p.T.vert d := by rw [hH1_T]; exact hd_out.2.2.2.1.trans hpd.2.2.2.2.2.1
        have hh_d : H₁.T.head d = G_p.T.head d := by rw [hH1_T]; exact hd_out.2.2.2.2.trans hpd.2.2.2.2.2.2.1
        have hnf_tw : H₁.T.nextF (H₁.T.twin d) = G_p.T.nextF (G_p.T.twin d) := by
          rw [htw_d, hH1_T]; exact htd_out.2.1.trans (hpd.1 ▸ hpd.2.2.2.1)
        have hpf_tw : H₁.T.prevF (H₁.T.twin d) = G_p.T.prevF (G_p.T.twin d) := by
          rw [htw_d, hH1_T]; exact htd_out.2.2.1.trans (hpd.1 ▸ hpd.2.2.2.2.1)
        have hoL_d : H₁.toPlaneTri.oppLeft d = G_p.toPlaneTri.oppLeft d := by
          change H₁.T.vert (H₁.T.prevF d) = G_p.T.vert (G_p.T.prevF d)
          rw [hpf_d, hH1_T]
          exact hpf_out.2.2.2.1.trans (by
            have h1 : H.T.prevF d = G_p.T.prevF d := hpd.2.2.1
            have h2 : H.T.vert (H.T.prevF d) = G_p.T.vert (G_p.T.prevF d) := hpd.2.2.2.2.2.2.2.1
            exact h1 ▸ h2)
        have hoR_d : H₁.toPlaneTri.oppRight d = G_p.toPlaneTri.oppRight d := by
          change H₁.T.vert (H₁.T.prevF (H₁.T.twin d)) = G_p.T.vert (G_p.T.prevF (G_p.T.twin d))
          rw [hpf_tw, hH1_T]
          exact hpfw_out.2.2.2.1.trans (by
            have h1 : H.T.prevF (H.T.twin d) = G_p.T.prevF (G_p.T.twin d) := hpd.2.2.2.2.1
            have h2 : H.T.vert (H.T.prevF (H.T.twin d)) = G_p.T.vert (G_p.T.prevF (G_p.T.twin d)) := hpd.2.2.2.2.2.2.2.2
            exact h1 ▸ h2)
        exact ⟨htw_d, hnf_d, hpf_d, hnf_tw, hpf_tw, hv_d, hh_d, hoL_d, hoR_d⟩
      have hrem_eq : ∀ v : V,
          endCount G_p.toPlaneTri (rest ++ d₀ :: done) v = endCount G_p.toPlaneTri ((d₀ :: rest) ++ done) v ∧
          oppCount G_p.toPlaneTri (rest ++ d₀ :: done) v = oppCount G_p.toPlaneTri ((d₀ :: rest) ++ done) v := fun v => by
        constructor
        · unfold endCount; simp only [List.filter_append, List.filter_cons, List.length_append]
          by_cases hc : v = G_p.T.vert d₀ ∨ v = G_p.T.head d₀ <;> simp [hc] <;> omega
        · unfold oppCount; simp only [List.filter_append, List.filter_cons, List.length_append]
          by_cases hc : v = G_p.toPlaneTri.oppLeft d₀ ∨ v = G_p.toPlaneTri.oppRight d₀ <;> simp [hc] <;> omega
      obtain ⟨H', hH'_deg, hH'_supp⟩ := ih (d₀ :: done) H₁
        (fun d hd => hrem_sub d (by simp [hd]))
        (fun d hd => by rcases List.mem_cons.mp hd with rfl | h; exact hd0_ms; exact hdone_sub d h)
        (fun d hd e he => by
          rcases List.mem_cons.mp he with rfl | h
          · exact fun heq => (List.nodup_cons.mp hrem_nod).1 (heq ▸ hd)
          · exact hne_rd d (by simp [hd]) e h)
        (List.nodup_cons.mp hrem_nod).2 hH1_deg hpres1
        (List.Pairwise.cons (fun b hb => hrd d₀ (by simp) b hb) hdone_pw)
        (List.Pairwise.of_cons hrem_pw)
        (fun a ha b hb => by
          rcases List.mem_cons.mp hb with rfl | h
          · exact (List.pairwise_cons.mp hrem_pw).1 a ha |> fun hp => ⟨hp.1.symm, hp.2.2.1.symm, hp.2.1.symm, hp.2.2.2.symm⟩
          · exact hrd a (by simp [ha]) b h)
      exact ⟨H', fun v => by rw [hH'_deg v, (hrem_eq v).1, (hrem_eq v).2], hH'_supp⟩
  have hG0_deg : ∀ v : V, (G.deg v : ℤ) = (G_p.deg v : ℤ) -
      (endCount G_p.toPlaneTri [] v : ℤ) + (oppCount G_p.toPlaneTri [] v : ℤ) := fun v => by
    rw [hdeg_eq v]; unfold endCount oppCount; simp
  have hG0_pres : ∀ d ∈ ms,
      G.T.twin d = G_p.T.twin d ∧ G.T.nextF d = G_p.T.nextF d ∧ G.T.prevF d = G_p.T.prevF d ∧
      G.T.nextF (G.T.twin d) = G_p.T.nextF (G_p.T.twin d) ∧
      G.T.prevF (G.T.twin d) = G_p.T.prevF (G_p.T.twin d) ∧
      G.T.vert d = G_p.T.vert d ∧ G.T.head d = G_p.T.head d ∧
      G.toPlaneTri.oppLeft d = G_p.toPlaneTri.oppLeft d ∧
      G.toPlaneTri.oppRight d = G_p.toPlaneTri.oppRight d := fun d _ => by
    simp only [hG, and_self]
  obtain ⟨G', hG'_deg, _⟩ := haux ms [] G (fun _ h => h) (by simp) (by simp) hms_nod hG0_deg hG0_pres
    .nil hM.2 (by simp)
  have hG'_deg' : ∀ v : V, (G'.deg v : ℤ) = (G_p.deg v : ℤ) -
      (endCount G_p.toPlaneTri ms v : ℤ) + (oppCount G_p.toPlaneTri ms v : ℤ) := by
    intro v; simpa using hG'_deg v
  -- Compute `G'.toPlaneTri.totalP = G_p.toPlaneTri.totalP - 2 * ms.length + (sharedDeg5 G_p.toPlaneTri ms).card`!
  have hP'_ge2 : 2 ≤ G'.toPlaneTri.totalP := G'.toDefectPlane.lemma_minmass
  -- Exact vertex-by-vertex `posExc` comparison over `U := G'.suppV ∪ G_p.suppV`:
  let U : Finset V := G'.suppV ∪ G_p.suppV
  have hsum_G' : G'.toPlaneTri.totalP = ∑ v ∈ U, G'.toPlaneTri.posExc v := by
    unfold PlaneTri.totalP; refine Finset.sum_subset Finset.subset_union_left fun v _ hv => ?_
    unfold PlaneTri.posExc; rw [G'.deg_eq_six_of_notMem v hv]; rfl
  have hsum_G : G_p.toPlaneTri.totalP = ∑ v ∈ U, G_p.toPlaneTri.posExc v := by
    unfold PlaneTri.totalP; refine Finset.sum_subset Finset.subset_union_right fun v _ hv => ?_
    unfold PlaneTri.posExc; rw [G_p.deg_eq_six_of_notMem v hv]; rfl
  have hsum_end : ∑ v ∈ U, endCount G_p.toPlaneTri ms v = 2 * ms.length := by
    have h1 : ∀ d ∈ ms, ∑ v ∈ U, (if v = G_p.T.vert d ∨ v = G_p.T.head d then 1 else 0) = 2 := by
      intro d hd; have hc := hM.1 d hd
      have hv_in : G_p.T.vert d ∈ U := Finset.mem_union_right _ (by by_contra hn; have := G_p.deg_eq_six_of_notMem _ hn; omega)
      have hh_in : G_p.T.head d ∈ U := Finset.mem_union_right _ (by by_contra hn; have := G_p.deg_eq_six_of_notMem _ hn; omega)
      have hne := G_p.no_loop d
      have hfilt : U.filter (fun v => v = G_p.T.vert d ∨ v = G_p.T.head d) = {G_p.T.vert d, G_p.T.head d} := by
        ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact And.right
        · rintro (rfl | rfl)
          · exact ⟨hv_in, Or.inl rfl⟩
          · exact ⟨hh_in, Or.inr rfl⟩
      rw [← Finset.sum_filter, hfilt, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_pair hne]
    calc ∑ v ∈ U, endCount G_p.toPlaneTri ms v
        = ∑ v ∈ U, ∑ d ∈ ms.toFinset, (if v = G_p.T.vert d ∨ v = G_p.T.head d then 1 else 0) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            unfold endCount; rw [← List.toFinset_card_of_nodup (hms_nod.filter _)]
            have : (ms.filter (fun d => v = G_p.T.vert d ∨ v = G_p.T.head d)).toFinset =
                ms.toFinset.filter (fun d => v = G_p.T.vert d ∨ v = G_p.T.head d) := by ext d; simp
            rw [this, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ d ∈ ms.toFinset, ∑ v ∈ U, (if v = G_p.T.vert d ∨ v = G_p.T.head d then 1 else 0) := Finset.sum_comm
      _ = ∑ _d ∈ ms.toFinset, 2 := Finset.sum_congr rfl fun d hd => h1 d (List.mem_toFinset.mp hd)
      _ = 2 * ms.length := by rw [Finset.sum_const, smul_eq_mul, mul_comm, List.toFinset_card_of_nodup hms_nod]
  have hsum_sh : ∑ v ∈ U, (if v ∈ sharedDeg5 G_p.toPlaneTri ms then 1 else 0) = (sharedDeg5 G_p.toPlaneTri ms).card := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1; ext v; simp only [Finset.mem_filter, and_iff_right_iff_imp]
    intro hv; exact Finset.mem_union_right _ (Finset.mem_filter.mp hv).1
  have hsum_le : ∑ v ∈ U, (G'.toPlaneTri.posExc v : ℤ) ≤
      ∑ v ∈ U, ((G_p.toPlaneTri.posExc v : ℤ) - (endCount G_p.toPlaneTri ms v : ℤ) +
        (if v ∈ sharedDeg5 G_p.toPlaneTri ms then 1 else 0)) := by
    refine Finset.sum_le_sum fun v _ => ?_
    have hd := hG'_deg' v
    have he_le1 : endCount G_p.toPlaneTri ms v ≤ 1 := by
      unfold endCount; by_contra hgt; push Not at hgt
      set F := ms.filter (fun d => v = G_p.T.vert d ∨ v = G_p.T.head d)
      have hF : 2 ≤ F.length := hgt
      have hsub : F.Pairwise (fun a b =>
          G_p.T.vert a ≠ G_p.T.vert b ∧ G_p.T.vert a ≠ G_p.T.head b ∧
          G_p.T.head a ≠ G_p.T.vert b ∧ G_p.T.head a ≠ G_p.T.head b) :=
        hM.2.filter _
      have hpw := List.pairwise_iff_getElem.mp hsub 0 1 (by omega) (by omega) (by omega)
      have hv0 : v = G_p.T.vert (F[0]'(by omega)) ∨ v = G_p.T.head (F[0]'(by omega)) := by
        simpa [F] using (List.mem_filter.mp (List.getElem_mem (l := F) (n := 0) (by omega))).2
      have hv1 : v = G_p.T.vert (F[1]'(by omega)) ∨ v = G_p.T.head (F[1]'(by omega)) := by
        simpa [F] using (List.mem_filter.mp (List.getElem_mem (l := F) (n := 1) (by omega))).2
      rcases hv0 with a | a <;> rcases hv1 with b | b
      · exact hpw.1 (a.symm.trans b)
      · exact hpw.2.1 (a.symm.trans b)
      · exact hpw.2.2.1 (a.symm.trans b)
      · exact hpw.2.2.2 (a.symm.trans b)
    by_cases hpos : 6 < G_p.deg v
    · have ho0 : oppCount G_p.toPlaneTri ms v = 0 := by
        unfold oppCount; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro d hd'; simp only [decide_eq_true_eq]
        have hc := hM.1 d hd'; rintro (rfl | rfl) <;> omega
      have hnotsh : v ∉ sharedDeg5 G_p.toPlaneTri ms := fun h => by
        have := (Finset.mem_filter.mp h).2.1; omega
      simp only [hnotsh, ↓reduceIte, add_zero]
      unfold PlaneTri.posExc; rw [ho0] at hd; omega
    · have he0 : endCount G_p.toPlaneTri ms v = 0 := by
        unfold endCount; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro d hd'; simp only [decide_eq_true_eq]
        have hc := hM.1 d hd'; rintro (rfl | rfl) <;> omega
      by_cases hneg : G_p.deg v < 6
      · have ho_le2 : oppCount G_p.toPlaneTri ms v ≤ 2 := oppCount_le_two_of_deg_lt_six hGS hdeg4 ms hM hneg
        by_cases h5 : G_p.deg v = 5 ∧ 2 ≤ oppCount G_p.toPlaneTri ms v
        · have hsh : v ∈ sharedDeg5 G_p.toPlaneTri ms :=
            Finset.mem_filter.mpr ⟨by by_contra hn; have := G_p.deg_eq_six_of_notMem v hn; omega, h5⟩
          simp only [hsh, ↓reduceIte, he0]; unfold PlaneTri.posExc; rw [he0] at hd; omega
        · have hnotsh : v ∉ sharedDeg5 G_p.toPlaneTri ms := fun h => h5 (Finset.mem_filter.mp h).2
          have ho_le1 : G_p.deg v = 4 ∨ oppCount G_p.toPlaneTri ms v ≤ 1 := by
            by_cases h4 : G_p.deg v = 4; · exact Or.inl h4
            · right; by_contra hgt; push Not at hgt; have := hdeg4 v; exact h5 ⟨by omega, hgt⟩
          simp only [hnotsh, ↓reduceIte, he0, add_zero]; unfold PlaneTri.posExc; rw [he0] at hd
          rcases ho_le1 with h4 | hle1 <;> omega
      · have h6 : G_p.deg v = 6 := by omega
        have ho0 : oppCount G_p.toPlaneTri ms v = 0 := by
          unfold oppCount; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro d hd'; simp only [decide_eq_true_eq]
          have hc := hM.1 d hd'; rintro (rfl | rfl) <;> omega
        have hnotsh : v ∉ sharedDeg5 G_p.toPlaneTri ms := fun h => by
          have := (Finset.mem_filter.mp h).2.1; omega
        simp only [hnotsh, ↓reduceIte, he0, add_zero]; unfold PlaneTri.posExc; rw [ho0, he0] at hd; omega
  have hcast : (G'.toPlaneTri.totalP : ℤ) ≤
      (G_p.toPlaneTri.totalP : ℤ) - 2 * (ms.length : ℤ) + ((sharedDeg5 G_p.toPlaneTri ms).card : ℤ) := by
    rw [hsum_G', hsum_G]
    have he' : (∑ v ∈ U, (endCount G_p.toPlaneTri ms v : ℤ)) = 2 * (ms.length : ℤ) := by exact_mod_cast hsum_end
    have hs' : (∑ v ∈ U, if v ∈ sharedDeg5 G_p.toPlaneTri ms then (1 : ℤ) else 0) = ((sharedDeg5 G_p.toPlaneTri ms).card : ℤ) := by exact_mod_cast hsum_sh
    rw [← he', ← hs']
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Nat.cast_sum] at hsum_le ⊢
    exact hsum_le
  omega

/-- Any two vertex-disjoint critical edges share AT MOST 1 opposite vertex! -/
lemma crit_edges_shared_opp_card_le_one (G : PhysPlane D V) {a b : D}
    (ha : 6 < G.deg (G.T.vert a) ∧ 6 < G.deg (G.T.head a) ∧
      G.deg (G.toPlaneTri.oppLeft a) < 6 ∧ G.deg (G.toPlaneTri.oppRight a) < 6)
    (hb : 6 < G.deg (G.T.vert b) ∧ 6 < G.deg (G.T.head b) ∧
      G.deg (G.toPlaneTri.oppLeft b) < 6 ∧ G.deg (G.toPlaneTri.oppRight b) < 6)
    (hdisj : G.T.vert a ≠ G.T.vert b ∧ G.T.vert a ≠ G.T.head b ∧
      G.T.head a ≠ G.T.vert b ∧ G.T.head a ≠ G.T.head b) :
    (({G.toPlaneTri.oppLeft a, G.toPlaneTri.oppRight a} : Finset V) ∩
     ({G.toPlaneTri.oppLeft b, G.toPlaneTri.oppRight b} : Finset V)).card ≤ 1 := by
  by_contra hgt; push Not at hgt
  set u := G.toPlaneTri.oppLeft a; set v := G.toPlaneTri.oppRight a
  have huv : u ≠ v := G.toSimplePlaneTri.oppLeft_ne_oppRight G.deg_ge_four a
  have hsub : ({u, v} : Finset V) ⊆ {G.toPlaneTri.oppLeft b, G.toPlaneTri.oppRight b} := by
    have hcard_inter : (({u, v} : Finset V) ∩ {G.toPlaneTri.oppLeft b, G.toPlaneTri.oppRight b}).card = 2 := by
      have hle : (({u, v} : Finset V) ∩ {G.toPlaneTri.oppLeft b, G.toPlaneTri.oppRight b}).card ≤ ({u, v} : Finset V).card :=
        Finset.card_le_card Finset.inter_subset_left
      rw [Finset.card_pair huv] at hle; omega
    have heq := Finset.eq_of_subset_of_card_le (s := ({u, v} : Finset V) ∩ {G.toPlaneTri.oppLeft b, G.toPlaneTri.oppRight b})
      (t := {u, v}) Finset.inter_subset_left (by rw [hcard_inter, Finset.card_pair huv])
    rw [← heq]; exact Finset.inter_subset_right
  have hN_sub : ({G.T.vert a, G.T.head a, G.T.vert b, G.T.head b} : Finset V) ⊆
      ({G.T.vert a, G.T.head a, G.T.vert b, G.T.head b} : Finset V).filter
        (fun w => G.toPlaneTri.adj u w ∧ G.toPlaneTri.adj v w) := by
    intro w hw; refine Finset.mem_filter.mpr ⟨hw, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    have hu_b : u = G.toPlaneTri.oppLeft b ∨ u = G.toPlaneTri.oppRight b := by
      simpa using hsub (by simp : u ∈ ({u, v} : Finset V))
    have hv_b : v = G.toPlaneTri.oppLeft b ∨ v = G.toPlaneTri.oppRight b := by
      simpa using hsub (by simp : v ∈ ({u, v} : Finset V))
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨G.toPlaneTri.adj_symm (G.toPlaneTri.adj_vert_oppLeft a), G.toPlaneTri.adj_symm (G.toPlaneTri.adj_vert_oppRight a)⟩
    · exact ⟨G.toPlaneTri.adj_symm (G.toPlaneTri.adj_head_oppLeft a), G.toPlaneTri.adj_symm (G.toPlaneTri.adj_head_oppRight a)⟩
    · exact ⟨hu_b.elim (fun h => h ▸ G.toPlaneTri.adj_symm (G.toPlaneTri.adj_vert_oppLeft b)) (fun h => h ▸ G.toPlaneTri.adj_symm (G.toPlaneTri.adj_vert_oppRight b)),
             hv_b.elim (fun h => h ▸ G.toPlaneTri.adj_symm (G.toPlaneTri.adj_vert_oppLeft b)) (fun h => h ▸ G.toPlaneTri.adj_symm (G.toPlaneTri.adj_vert_oppRight b))⟩
    · exact ⟨hu_b.elim (fun h => h ▸ G.toPlaneTri.adj_symm (G.toPlaneTri.adj_head_oppLeft b)) (fun h => h ▸ G.toPlaneTri.adj_symm (G.toPlaneTri.adj_head_oppRight b)),
             hv_b.elim (fun h => h ▸ G.toPlaneTri.adj_symm (G.toPlaneTri.adj_head_oppLeft b)) (fun h => h ▸ G.toPlaneTri.adj_symm (G.toPlaneTri.adj_head_oppRight b))⟩
  have h4 : ({G.T.vert a, G.T.head a, G.T.vert b, G.T.head b} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [G.no_loop a, hdisj.1, hdisj.2.1]),
        Finset.card_insert_of_notMem (by simp [hdisj.2.2.1, hdisj.2.2.2]),
        Finset.card_pair (G.no_loop b)]
  by_cases huv_adj : G.toPlaneTri.adj u v
  · obtain ⟨e, he1, he2⟩ := huv_adj
    have hmem_opp : ∀ w, G.toPlaneTri.adj u w → G.toPlaneTri.adj v w →
        w = G.toPlaneTri.oppLeft e ∨ w = G.toPlaneTri.oppRight e := fun w h1 h2 =>
      G.toSimplePlaneTri.common_nbr_of_adj_eq_opp he1 he2 h1 h2
    have hsub2 : ({G.T.vert a, G.T.head a, G.T.vert b, G.T.head b} : Finset V) ⊆
        {G.toPlaneTri.oppLeft e, G.toPlaneTri.oppRight e} := fun w hw => by
      have ⟨h1, h2⟩ := (Finset.mem_filter.mp (hN_sub hw)).2
      simpa using hmem_opp w h1 h2
    have := Finset.card_le_card hsub2
    rw [h4] at this; have := Finset.card_le_two (a := G.toPlaneTri.oppLeft e) (b := G.toPlaneTri.oppRight e); omega
  · let S : Finset V := ({G.T.vert a, G.T.head a, G.T.vert b, G.T.head b} : Finset V)
    -- Enlarge? Wait: `lemma_common_neighbors` needs `S_iff`, so take `G.deg u < 6`:
    have hu_lt : G.deg u ≤ 5 := by omega
    obtain ⟨d₀, hd₀⟩ := G.exists_dart u
    let Nu : Finset V := (Finset.range (G.deg u)).image (fun i => G.T.head (G.T.rotVInv^[i] d₀))
    let S_all : Finset V := Nu.filter (fun w => G.toPlaneTri.adj v w)
    have hS_iff : ∀ w, w ∈ S_all ↔ G.toPlaneTri.adj u w ∧ G.toPlaneTri.adj v w := fun w => by
      simp only [S_all, Nu, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨k, _, rfl⟩, hv⟩; exact ⟨⟨G.T.rotVInv^[k] d₀, by rw [vert_rotVInv_iter, hd₀], rfl⟩, hv⟩
      · rintro ⟨⟨e, hev, heh⟩, hv⟩
        obtain ⟨k, hk, hkeq⟩ := rotVInv_trans G.toPlaneTri d₀ e (hd₀.trans hev.symm)
        rw [hd₀] at hk; exact ⟨⟨k, hk, by rw [hkeq, heh]⟩, hv⟩
    have hle3 := (G.lemma_common_neighbors huv huv_adj S_all hS_iff).1
    have hsub_all : S ⊆ S_all := fun w hw => (hS_iff w).mpr (Finset.mem_filter.mp (hN_sub hw)).2
    have := Finset.card_le_card hsub_all; rw [h4] at this; omega

/-- **Shared-`deg 5` supporting lemma**: if `w` (`deg w = 5`) is opposite to two vertex-disjoint
critical edges `d₁, d₂` (with `4 ≤ P`), then `w` supports AT MOST? No: **AT LEAST 3** distinct
positive edges of `G_p` (namely `d₁`, `d₂`, and a bridge edge between `{vert d₁, head d₁}` and
`{vert d₂, head d₂}` consecutive around `w`'s 5-cycle)! -/
lemma shared_deg5_supports_three_pos_edges (G : PhysPlane D V)
    {w : V} (hw5 : G.deg w = 5) {d₁ d₂ : D}
    (hc1 : 6 < G.deg (G.T.vert d₁) ∧ 6 < G.deg (G.T.head d₁))
    (hc2 : 6 < G.deg (G.T.vert d₂) ∧ 6 < G.deg (G.T.head d₂))
    (hw1 : w = G.toPlaneTri.oppLeft d₁ ∨ w = G.toPlaneTri.oppRight d₁)
    (hw2 : w = G.toPlaneTri.oppLeft d₂ ∨ w = G.toPlaneTri.oppRight d₂)
    (hdisj : G.T.vert d₁ ≠ G.T.vert d₂ ∧ G.T.vert d₁ ≠ G.T.head d₂ ∧
      G.T.head d₁ ≠ G.T.vert d₂ ∧ G.T.head d₁ ≠ G.T.head d₂) :
    ∃ (E3 : Finset (Sym2 V)), E3.card = 3 ∧
      (∀ e ∈ E3, ∃ a b : V, e = s(a, b) ∧ 6 < G.deg a ∧ 6 < G.deg b ∧ G.toPlaneTri.boundsFace a b w) := by
  -- Around `w` (`deg w = 5`), the 5 neighbors in CW order form a 5-cycle `f : Fin 5 → V`.
  obtain ⟨e₀, he₀⟩ := G.exists_dart w
  let nw : Fin 5 → V := fun i => G.T.head (G.T.rotVInv^[i.val] e₀)
  have hnw_adj_w : ∀ i : Fin 5, G.toPlaneTri.adj w (nw i) := fun i =>
    ⟨G.T.rotVInv^[i.val] e₀, by rw [vert_rotVInv_iter, he₀], rfl⟩
  have hnw_inj : Function.Injective nw := fun i j hij => by
    have hv1 : G.T.vert (G.T.rotVInv^[i.val] e₀) = w := by rw [vert_rotVInv_iter, he₀]
    have hv2 : G.T.vert (G.T.rotVInv^[j.val] e₀) = w := by rw [vert_rotVInv_iter, he₀]
    have hdeq := G.no_parallel _ _ (hv1.trans hv2.symm) hij
    by_contra hne; have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have hst : G.T.rotVInv^[j.val - i.val] (G.T.rotVInv^[i.val] e₀) = G.T.rotVInv^[i.val] e₀ := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt), hdeq]
      exact rotVInv_inj_lt G.toPlaneTri _ (by omega) (by rw [hv1, hw5]; omega) hst
    · have hst : G.T.rotVInv^[i.val - j.val] (G.T.rotVInv^[j.val] e₀) = G.T.rotVInv^[j.val] e₀ := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hgt), ← hdeq]
      exact rotVInv_inj_lt G.toPlaneTri _ (by omega) (by rw [hv2, hw5]; omega) hst
  have hnw_iff : ∀ x, G.toPlaneTri.adj w x ↔ ∃ i : Fin 5, nw i = x := fun x => by
    constructor
    · rintro ⟨d, hdv, hdh⟩
      obtain ⟨k, hk, hkeq⟩ := rotVInv_trans G.toPlaneTri e₀ d (he₀.trans hdv.symm)
      rw [he₀, hw5] at hk; exact ⟨⟨k, hk⟩, by dsimp only [nw]; rw [hkeq, hdh]⟩
    · rintro ⟨i, rfl⟩; exact hnw_adj_w i
  have hnw_bf : ∀ i : Fin 5, G.toPlaneTri.boundsFace (nw i) (nw (i + 1)) w := fun i => by
    have hstep : G.T.rotVInv (G.T.rotVInv^[i.val] e₀) = G.T.rotVInv^[(i + 1).val] e₀ := by
      have hpow : G.T.rotVInv^[5] e₀ = e₀ := by rw [← hw5, ← he₀]; exact rotVInv_pow_deg G.toPlaneTri e₀
      fin_cases i
      · rfl
      · rfl
      · rfl
      · rfl
      · change G.T.rotVInv^[5] e₀ = e₀; exact hpow
    set d := G.T.rotVInv^[i.val] e₀
    set d' := G.T.nextF (G.T.twin d)
    have hstep' : G.T.rotVInv d = d' := rfl
    have hcyc : G.toPlaneTri.isFace (G.T.vert d') (G.T.head d') (G.toPlaneTri.oppLeft d') := ⟨d', rfl, rfl, rfl⟩
    have hv' : G.T.vert d' = w := by
      dsimp only [d']; rw [G.T.vert_nextF, G.T.twin_invol, vert_rotVInv_iter, he₀]
    have hh' : G.T.head d' = nw (i + 1) := by
      change G.T.head (G.T.rotVInv d) = nw (i + 1); rw [hstep]
    have ho' : G.toPlaneTri.oppLeft d' = nw i := by
      unfold PlaneTri.oppLeft; dsimp only [d']; rw [G.T.prevF_nextF]; rfl
    rw [hv', hh', ho'] at hcyc
    exact Or.inr (G.toPlaneTri.isFace_cyc hcyc)
  have hnw_bf_sym : ∀ i : Fin 5, G.toPlaneTri.boundsFace (nw (i + 1)) (nw i) w := fun i =>
    (hnw_bf i).symm
  -- Find the 4 distinct indices `i1, j1, i2, j2 : Fin 5` corresponding to `vert d₁, head d₁, vert d₂, head d₂`!
  have hpair_consec : ∀ (d : D), (w = G.toPlaneTri.oppLeft d ∨ w = G.toPlaneTri.oppRight d) →
      ∃ i j : Fin 5, nw i = G.T.vert d ∧ nw j = G.T.head d ∧ (j = i + 1 ∨ i = j + 1) := by
    intro d hwd
    have hav : G.toPlaneTri.adj w (G.T.vert d) := hwd.elim (fun h => h ▸ G.toPlaneTri.adj_symm (G.toPlaneTri.adj_vert_oppLeft d)) (fun h => h ▸ G.toPlaneTri.adj_symm (G.toPlaneTri.adj_vert_oppRight d))
    have hah : G.toPlaneTri.adj w (G.T.head d) := hwd.elim (fun h => h ▸ G.toPlaneTri.adj_symm (G.toPlaneTri.adj_head_oppLeft d)) (fun h => h ▸ G.toPlaneTri.adj_symm (G.toPlaneTri.adj_head_oppRight d))
    obtain ⟨i, hi⟩ := (hnw_iff _).mp hav
    obtain ⟨j, hj⟩ := (hnw_iff _).mp hah
    have hL : G.toPlaneTri.oppLeft (G.T.rotVInv^[i.val] e₀) = nw (i + 4) := by
      have hpow : G.T.rotVInv (G.T.rotVInv^[(i + 4).val] e₀) = G.T.rotVInv^[i.val] e₀ := by
        have h5 : G.T.rotVInv^[5] e₀ = e₀ := by rw [← hw5, ← he₀]; exact rotVInv_pow_deg G.toPlaneTri e₀
        fin_cases i
        · change G.T.rotVInv^[5] e₀ = e₀; exact h5
        · rfl
        · rfl
        · rfl
        · rfl
      have hrot : G.T.rotV (G.T.rotVInv^[i.val] e₀) = G.T.rotVInv^[(i + 4).val] e₀ := by
        rw [← hpow, G.T.rotV_rotVInv]
      have hhead : G.toPlaneTri.oppLeft (G.T.rotVInv^[i.val] e₀) = G.T.head (G.T.rotV (G.T.rotVInv^[i.val] e₀)) := by
        unfold PlaneTri.oppLeft DartTri.rotV DartTri.head; rw [G.T.twin_invol]
      rw [hhead, hrot]
    have hR : G.toPlaneTri.oppRight (G.T.rotVInv^[i.val] e₀) = nw (i + 1) := by
      have hstep : G.T.rotVInv (G.T.rotVInv^[i.val] e₀) = G.T.rotVInv^[(i + 1).val] e₀ := by
        have h5 : G.T.rotVInv^[5] e₀ = e₀ := by rw [← hw5, ← he₀]; exact rotVInv_pow_deg G.toPlaneTri e₀
        fin_cases i
        · rfl
        · rfl
        · rfl
        · rfl
        · change G.T.rotVInv^[5] e₀ = e₀; exact h5
      have hhead : G.toPlaneTri.oppRight (G.T.rotVInv^[i.val] e₀) = G.T.head (G.T.rotVInv (G.T.rotVInv^[i.val] e₀)) := by
        unfold PlaneTri.oppRight DartTri.rotVInv DartTri.head; rw [← G.T.vert_nextF]; rfl
      rw [hhead, hstep]
    have hor := G.toSimplePlaneTri.common_nbr_of_adj_eq_opp (by rw [vert_rotVInv_iter, he₀] : G.T.vert (G.T.rotVInv^[i.val] e₀) = w) hi hah ⟨d, rfl, rfl⟩
    have hfin5 : ∀ k : Fin 5, k = k + 4 + 1 := by decide
    rcases hor with h | h
    · refine ⟨i, j, hi, hj, Or.inr ?_⟩
      have hj4 : j = i + 4 := hnw_inj (hj.trans (h.trans hL))
      rw [hj4]; exact hfin5 i
    · refine ⟨i, j, hi, hj, Or.inl ?_⟩
      exact hnw_inj (hj.trans (h.trans hR))
  obtain ⟨i1, j1, hi1, hj1, hc1_ij⟩ := hpair_consec d₁ hw1
  obtain ⟨i2, j2, hi2, hj2, hc2_ij⟩ := hpair_consec d₂ hw2
  have hne1 : i1 ≠ i2 := fun h => hdisj.1 (hi1.symm.trans (h ▸ hi2))
  have hne2 : i1 ≠ j2 := fun h => hdisj.2.1 (hi1.symm.trans (h ▸ hj2))
  have hne3 : j1 ≠ i2 := fun h => hdisj.2.2.1 (hj1.symm.trans (h ▸ hi2))
  have hne4 : j1 ≠ j2 := fun h => hdisj.2.2.2 (hj1.symm.trans (h ▸ hj2))
  -- Combinatorial fact on `Fin 5`: any two disjoint consecutive pairs have a consecutive edge between them!
  have hbridge_aux : ∀ (p1 q1 p2 q2 : Fin 5),
      (q1 = p1 + 1 ∨ p1 = q1 + 1) → (q2 = p2 + 1 ∨ p2 = q2 + 1) →
      p1 ≠ p2 → p1 ≠ q2 → q1 ≠ p2 → q1 ≠ q2 →
      ∃ a b : Fin 5, ((a = p1 ∨ a = q1) ∧ (b = p2 ∨ b = q2) ∧ b = a + 1) ∨
        ((b = p1 ∨ b = q1) ∧ (a = p2 ∨ a = q2) ∧ b = a + 1) := by
    decide
  have hbridge := hbridge_aux i1 j1 i2 j2 hc1_ij hc2_ij hne1 hne2 hne3 hne4
  have hpos_i1 : 6 < G.deg (nw i1) := by rw [hi1]; exact hc1.1
  have hpos_j1 : 6 < G.deg (nw j1) := by rw [hj1]; exact hc1.2
  have hpos_i2 : 6 < G.deg (nw i2) := by rw [hi2]; exact hc2.1
  have hpos_j2 : 6 < G.deg (nw j2) := by rw [hj2]; exact hc2.2
  have hbf_pair : ∀ (x y : Fin 5), (y = x + 1 ∨ x = y + 1) →
      G.toPlaneTri.boundsFace (nw x) (nw y) w := fun x y h => by
    rcases h with rfl | rfl
    · exact hnw_bf x
    · exact hnw_bf_sym y
  obtain ⟨a, b, hbridge'⟩ := hbridge
  refine ⟨{s(nw i1, nw j1), s(nw i2, nw j2), s(nw a, nw b)}, ?_, ?_⟩
  · have h12 : s(nw i1, nw j1) ≠ s(nw i2, nw j2) := fun h => by
      rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hdisj.1 (hi1.symm.trans (h1.trans hi2))
      · exact hdisj.2.1 (hi1.symm.trans (h1.trans hj2))
    have hab1 : s(nw a, nw b) ≠ s(nw i1, nw j1) := fun h => by
      rw [Sym2.eq_iff] at h; rcases hbridge' with ⟨ha, hb, _⟩ | ⟨hb, ha, _⟩ <;>
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact hne1 (hnw_inj h1) | exact hne2 (hnw_inj h1) | exact hne3 (hnw_inj h1) | exact hne4 (hnw_inj h1)
              | exact hne1 (hnw_inj h2) | exact hne2 (hnw_inj h2) | exact hne3 (hnw_inj h2) | exact hne4 (hnw_inj h2)
              | exact hne1 (hnw_inj h1).symm | exact hne2 (hnw_inj h1).symm | exact hne3 (hnw_inj h1).symm | exact hne4 (hnw_inj h1).symm
              | exact hne1 (hnw_inj h2).symm | exact hne2 (hnw_inj h2).symm | exact hne3 (hnw_inj h2).symm | exact hne4 (hnw_inj h2).symm
    have hab2 : s(nw a, nw b) ≠ s(nw i2, nw j2) := fun h => by
      rw [Sym2.eq_iff] at h; rcases hbridge' with ⟨ha, hb, _⟩ | ⟨hb, ha, _⟩ <;>
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact hne1 (hnw_inj h1) | exact hne2 (hnw_inj h1) | exact hne3 (hnw_inj h1) | exact hne4 (hnw_inj h1)
              | exact hne1 (hnw_inj h2) | exact hne2 (hnw_inj h2) | exact hne3 (hnw_inj h2) | exact hne4 (hnw_inj h2)
              | exact hne1 (hnw_inj h1).symm | exact hne2 (hnw_inj h1).symm | exact hne3 (hnw_inj h1).symm | exact hne4 (hnw_inj h1).symm
              | exact hne1 (hnw_inj h2).symm | exact hne2 (hnw_inj h2).symm | exact hne3 (hnw_inj h2).symm | exact hne4 (hnw_inj h2).symm
    rw [Finset.card_insert_of_notMem (by simp [h12, hab1.symm]), Finset.card_insert_of_notMem (by simp [hab2.symm]), Finset.card_singleton]
  · intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨nw i1, nw j1, rfl, hpos_i1, hpos_j1, hbf_pair i1 j1 hc1_ij⟩
    · exact ⟨nw i2, nw j2, rfl, hpos_i2, hpos_j2, hbf_pair i2 j2 hc2_ij⟩
    · rcases hbridge' with ⟨ha, hb, heq⟩ | ⟨hb, ha, heq⟩
      · exact ⟨nw a, nw b, rfl, ha.elim (fun h => h ▸ hpos_i1) (fun h => h ▸ hpos_j1),
          hb.elim (fun h => h ▸ hpos_i2) (fun h => h ▸ hpos_j2), heq ▸ hnw_bf a⟩
      · exact ⟨nw a, nw b, rfl, ha.elim (fun h => h ▸ hpos_i2) (fun h => h ▸ hpos_j2),
          hb.elim (fun h => h ▸ hpos_i1) (fun h => h ▸ hpos_j1), heq ▸ hnw_bf a⟩

end ExcessLargeFlip

end Conjectures.ArxivProblems.TriangularMinusOneAux
