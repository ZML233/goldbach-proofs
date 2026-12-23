import Conjectures.ArxivProblems.TriangularMinusOne.ExcessTwoStep

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Section 6.1 (`ExcessTwoConcentrated`):
- `classify_855`: exact geometric classification of `(8, 5, 5)` on any `HomotopyDiskPlane`.
- **Lemma 6.1 (`lemma_concentrated`)**: on any `HomotopyDiskPlane` with `deg ≥ 4`, `totalP = 2`,
  and `< 4` exceptional vertices, the exceptional vertices are uniquely `(8, 5, 5)` with both
  `deg 5` vertices adjacent to the `deg 8` vertex and exactly 4 steps apart in its cyclic link.

Following G. Wang, J. Yue, and X. Zeng (arXiv:2612.21789v1), Section 6.1.
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

section LemmaConcentrated

variable {D V : Type*}

/-- Finite check ruling out the `v₁`-centered `(5; 8, 5)` 2-star with `a₁` of length 1 and `a₂` of norm² 3. -/
private lemma no_585_star_check (d₁ : Fin 6) (r : Fin 4) (s : Bool) :
    let d₂ : Fin 6 := d₁ + 4 - Fin.ofNat 6 (r.val + 1)
    let a₁ := unitVec d₁
    let a₂ := eAdd (unitVec d₂) (unitVec (if s then d₂ + 1 else d₂ - 1))
    eAdd (eSub a₁ (rotEis 4 a₁)) (eSub a₂ (rotEis 1 a₂)) ≠ (0, 0) := by
  fin_cases d₁ <;> fin_cases r <;> fin_cases s <;> decide

/-- Finite check for `O`-centered `(8; 5, 5)` 2-star with length-1 arms: `r12 % 6 = 4`! -/
private lemma star_855_dir_check (d₁ : Fin 6) (r : Fin 6)
    (h : eAdd (eSub (unitVec d₁) (rotEis 1 (unitVec d₁)))
              (eSub (unitVec (d₁ + 1 - r)) (rotEis 1 (unitVec (d₁ + 1 - r)))) = (0, 0)) :
    r = 4 := by
  revert h; fin_cases d₁ <;> fin_cases r <;> decide

/-- Exact geometric classification of `(8, 5, 5)` on any `HomotopyDiskPlane`: both `deg 5`
vertices are adjacent to the `deg 8` vertex `O` and exactly 4 CW (`rotVInv`) steps apart! -/
theorem classify_855 (G : HomotopyDiskPlane D V) (O v₁ v₂ : V)
    (hOv1 : O ≠ v₁) (hOv2 : O ≠ v₂) (hv12 : v₁ ≠ v₂)
    (hdO : G.deg O = 8) (hd1 : G.deg v₁ = 5) (hd2 : G.deg v₂ = 5)
    (honly : ∀ x : V, G.deg x ≠ 6 → x = O ∨ x = v₁ ∨ x = v₂) :
    ∃ d₁ d₂ : D,
      G.T.vert d₁ = O ∧ G.T.head d₁ = v₁ ∧
      G.T.vert d₂ = O ∧ G.T.head d₂ = v₂ ∧
      G.T.rotVInv^[4] d₁ = d₂ := by
  have hS : ({v₁, v₂} : Finset V).Nonempty := ⟨v₁, by simp⟩
  have hO_not : O ∉ ({v₁, v₂} : Finset V) := by simp [hOv1, hOv2]
  obtain ⟨t, htS, Q, hQ_s, hQ_not⟩ := shortest_path_to_finset G hS hO_not
  -- WLOG `t = v₁` (if `t = v₂`, swap `v₁` and `v₂` and note `rotVInv^[4]` is an involution at `deg O = 8`!):
  suffices hmain : ∀ (u₁ u₂ : V), O ≠ u₁ → O ≠ u₂ → u₁ ≠ u₂ → G.deg u₁ = 5 → G.deg u₂ = 5 →
      (∀ x : V, G.deg x ≠ 6 → x = O ∨ x = u₁ ∨ x = u₂) →
      ∀ (Q : List D), IsShortestDartPath G.T O u₁ Q → (∀ e ∈ Q, G.T.vert e ∉ ({u₁, u₂} : Finset V)) →
      ∃ d₁ d₂ : D, G.T.vert d₁ = O ∧ G.T.head d₁ = u₁ ∧ G.T.vert d₂ = O ∧ G.T.head d₂ = u₂ ∧ G.T.rotVInv^[4] d₁ = d₂ by
    rcases Finset.mem_insert.mp htS with ht1 | ht2
    · rw [ht1] at hQ_s
      exact hmain v₁ v₂ hOv1 hOv2 hv12 hd1 hd2 honly Q hQ_s hQ_not
    · rw [Finset.mem_singleton.mp ht2] at hQ_s
      obtain ⟨d₂, d₁, hv2, hh2, hv1, hh1, hrot⟩ :=
        hmain v₂ v₁ hOv2 hOv1 hv12.symm hd2 hd1 (fun x hx => by rcases honly x hx with h | h | h <;> tauto) Q hQ_s
          (fun e he hm => hQ_not e he (by simpa [Finset.pair_comm] using hm))
      refine ⟨d₁, d₂, hv1, hh1, hv2, hh2, ?_⟩
      rw [← hrot, ← Function.iterate_add_apply]
      have h8 : 4 + 4 = G.deg (G.T.vert d₂) := by rw [hv2, hdO]
      rw [h8]; exact rotVInv_pow_deg G.toPlaneTri d₂
  clear hOv1 hOv2 hv12 hd1 hd2 honly hS hO_not t htS Q hQ_s hQ_not v₁ v₂
  intro v₁ v₂ hOv1 hOv2 hv12 hd1 hd2 honly Q hQ_s hQ_not
  obtain ⟨hQ_nod, hQ_no_end⟩ := isShortestDartPath_simple hOv1 hQ_s
  have hQpos : 0 < Q.length := List.length_pos_of_ne_nil hQ_s.1.1
  have hQ_reg : ∀ i : Fin (Q.length - 1), G.deg (G.T.vert (Q[i.val + 1]'(by omega))) = 6 := by
    intro i; by_contra hne
    rcases honly _ hne with hO' | hv1' | hv2'
    · have hinj := List.nodup_iff_injective_getElem.mp hQ_nod
      have := congrArg Fin.val (hinj (a₁ := ⟨i.val + 1, by simp; omega⟩)
        (a₂ := ⟨0, by simp [hQpos]⟩) (by simpa [dartPathStart] using hO'.trans hQ_s.2.1.symm))
      dsimp only at this; omega
    · exact hQ_no_end _ (List.getElem_mem _) hv1'
    · exact hQ_not _ (List.getElem_mem _) (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hv2'))
  set S_Q : Finset V := (Q.map G.T.vert).toFinset ∪ {v₁}
  have hSQ_ne : S_Q.Nonempty := ⟨v₁, by simp [S_Q]⟩
  have hv2_not : v₂ ∉ S_Q := by
    intro hmem; rcases Finset.mem_union.mp hmem with h1 | h2
    · obtain ⟨e, he, hve⟩ := List.mem_map.mp (List.mem_toFinset.mp h1)
      exact hQ_not e he (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hve))
    · exact hv12 (Finset.mem_singleton.mp h2).symm
  obtain ⟨z, hzSQ, R, hR_s, hR_not⟩ := shortest_path_to_finset G hSQ_ne hv2_not
  set P₃ := dartPathRev G.T R
  have hP3_s : IsShortestDartPath G.T z v₂ P₃ := dartPathRev_isShortest hR_s
  have hP3pos : 0 < P₃.length := List.length_pos_of_ne_nil hP3_s.1.1
  have hzv2 : z ≠ v₂ := fun h => hv2_not (h ▸ hzSQ)
  obtain ⟨hP3_nod, hP3_no_end⟩ := isShortestDartPath_simple hzv2 hP3_s
  have hP3_disj : ∀ x ∈ (P₃.map G.T.vert).tail, x ∉ S_Q := by
    intro x hx; rw [dartPathRev_tail_mem hR_s.1] at hx
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hx
    simp only [List.length_tail, List.length_map] at hj
    rw [List.getElem_tail, List.getElem_map] at hjeq
    rw [← hjeq]; exact hR_not _ (List.getElem_mem (by omega))
  have hP3_reg : ∀ i : Fin (P₃.length - 1), G.deg (G.T.vert (P₃[i.val + 1]'(by omega))) = 6 := by
    intro i; by_contra hne
    have hmem_t : G.T.vert (P₃[i.val + 1]'(by omega)) ∈ (P₃.map G.T.vert).tail := by
      have hl : i.val < (P₃.map G.T.vert).tail.length := by simp
      have : (P₃.map G.T.vert).tail[i.val]'hl = G.T.vert (P₃[i.val + 1]'(by omega)) := by rw [List.getElem_tail, List.getElem_map]
      rw [← this]; exact List.getElem_mem hl
    rcases honly _ hne with hO' | hv1' | hv2'
    · exact hP3_disj _ hmem_t (Finset.mem_union_left _ (List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨Q[0]'hQpos, List.getElem_mem _, hQ_s.2.1.trans hO'.symm⟩)))
    · exact hP3_disj _ hmem_t (by simp [S_Q, hv1'])
    · exact hP3_no_end _ (List.getElem_mem _) hv2'
  have hne_init : ∀ {Pa Pb : List D} (hPa : DartPath G.T Pa) (hPb : DartPath G.T Pb) (va vb : V),
      dartPathEnd G.T Pa hPa.1 = va → dartPathEnd G.T Pb hPb.1 = vb →
      (∀ x, x ∈ (Pa.map G.T.vert).tail ∨ x = va → x ∉ (Pb.map G.T.vert).tail ∧ x ≠ vb) →
      Pa[0]'(List.length_pos_of_ne_nil hPa.1) ≠ Pb[0]'(List.length_pos_of_ne_nil hPb.1) := by
    intro Pa Pb hPa hPb va vb hea heb hd heq
    have hPapos : 0 < Pa.length := List.length_pos_of_ne_nil hPa.1
    have hPbpos : 0 < Pb.length := List.length_pos_of_ne_nil hPb.1
    have hh := congrArg G.T.head heq
    have ha_in : G.T.head (Pa[0]'hPapos) ∈ (Pa.map G.T.vert).tail ∨ G.T.head (Pa[0]'hPapos) = va := by
      by_cases h1 : Pa.length = 1
      · right; rw [← hea]; unfold dartPathEnd; rw [List.getLast_eq_getElem]; congr 2; omega
      · left; rw [hPa.2 ⟨0, by omega⟩]
        have hl : 0 < (Pa.map G.T.vert).tail.length := by simp; omega
        have : (Pa.map G.T.vert).tail[0]'hl = G.T.vert (Pa[1]'(by omega)) := by rw [List.getElem_tail, List.getElem_map]
        rw [← this]; exact List.getElem_mem hl
    have hb_in : G.T.head (Pb[0]'hPbpos) ∈ (Pb.map G.T.vert).tail ∨ G.T.head (Pb[0]'hPbpos) = vb := by
      by_cases h1 : Pb.length = 1
      · right; rw [← heb]; unfold dartPathEnd; rw [List.getLast_eq_getElem]; congr 2; omega
      · left; rw [hPb.2 ⟨0, by omega⟩]
        have hl : 0 < (Pb.map G.T.vert).tail.length := by simp; omega
        have : (Pb.map G.T.vert).tail[0]'hl = G.T.vert (Pb[1]'(by omega)) := by rw [List.getElem_tail, List.getElem_map]
        rw [← this]; exact List.getElem_mem hl
    rw [← hh] at hb_in
    rcases hb_in with h | h
    · exact (hd _ ha_in).1 h
    · exact (hd _ ha_in).2 h
  -- Case 1: `z = O` (the unique winning case!)
  by_cases hzO : z = O
  · have hP3_s' : IsShortestDartPath G.T O v₂ P₃ := hzO ▸ hP3_s
    have hdisj : ∀ x, x ∈ (Q.map G.T.vert).tail ∨ x = v₁ → x ∉ (P₃.map G.T.vert).tail ∧ x ≠ v₂ := fun x hx =>
      ⟨fun hx3 => hP3_disj x hx3 (by
        rcases hx with ht | rfl
        · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_of_mem_tail ht))
        · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)),
       fun hxv => by
         rcases hx with ht | rfl
         · exact hv2_not (Finset.mem_union_left _ (List.mem_toFinset.mpr (hxv ▸ List.mem_of_mem_tail ht)))
         · exact hv12 hxv⟩
    have hinit_ne := hne_init hQ_s.1 hP3_s'.1 v₁ v₂ hQ_s.2.2.1 hP3_s'.2.2.1 hdisj
    obtain ⟨r12, dir1, hr0, hrlt, hrot, hsum, _, hsh⟩ :=
      two_star_contour_eq G O v₁ v₂ hOv1 hOv2 hv12 honly
        Q P₃ hQ_s.1 hP3_s'.1 hQ_s.2.1 hQ_s.2.2.1 hP3_s'.2.1 hP3_s'.2.2.1
        hQ_nod hP3_nod hQ_no_end hP3_no_end hQ_reg hP3_reg hdisj hinit_ne
    simp only [hd1, hd2] at hsum hsh
    set a₁ := ∑ i : Fin Q.length, unitVec (pathDirs G.toPlaneTri Q hQ_s.1 hQ_reg dir1 i)
    set a₂ := ∑ i : Fin P₃.length, unitVec (pathDirs G.toPlaneTri P₃ hP3_s'.1 hP3_reg (dir1 + -Fin.ofNat 6 5 - Fin.ofNat 6 r12) i)
    have hsh' : -eCross a₁ (rotEis 1 a₁) - eCross a₂ (rotEis 1 a₂) = -2 := hsh
    rw [eCross_rotEis_one, eCross_rotEis_one] at hsh'
    have hge1 : 1 ≤ eNormSq a₁ := by
      have h := shortest_reg_path_eNormSq hOv1 hQ_s hQ_reg dir1
      by_cases h1 : Q.length = 1
      · have h' : eNormSq a₁ = 1 := h.1.mpr h1; omega
      · have h' : 3 ≤ eNormSq a₁ := h.2.2.1 (by omega); omega
    have hge2 : 1 ≤ eNormSq a₂ := by
      have h := shortest_reg_path_eNormSq hOv2 hP3_s' hP3_reg (dir1 + -Fin.ofNat 6 5 - Fin.ofNat 6 r12)
      by_cases h1 : P₃.length = 1
      · have h' : eNormSq a₂ = 1 := h.1.mpr h1; omega
      · have h' : 3 ≤ eNormSq a₂ := h.2.2.1 (by omega); omega
    have he1 : eNormSq a₁ = 1 := by omega
    have he2 : eNormSq a₂ = 1 := by omega
    have hQ1 : Q.length = 1 := (shortest_reg_path_eNormSq hOv1 hQ_s hQ_reg dir1).1.mp he1
    have hP31 : P₃.length = 1 := (shortest_reg_path_eNormSq hOv2 hP3_s' hP3_reg _).1.mp he2
    have ha1_eq : a₁ = unitVec dir1 := by
      dsimp only [a₁]
      have : (Finset.univ : Finset (Fin Q.length)) = {⟨0, hQpos⟩} := by
        ext ⟨k, hk⟩; simp; omega
      rw [this, Finset.sum_singleton]; rfl
    have ha2_eq : a₂ = unitVec (dir1 + 1 - Fin.ofNat 6 r12) := by
      dsimp only [a₂]
      have : (Finset.univ : Finset (Fin P₃.length)) = {⟨0, hP3pos⟩} := by
        ext ⟨k, hk⟩; simp; omega
      rw [this, Finset.sum_singleton]; rfl
    have hsum' : eAdd (eSub a₁ (rotEis 1 a₁)) (eSub a₂ (rotEis 1 a₂)) = (0, 0) := hsum
    rw [ha1_eq, ha2_eq] at hsum'
    have hr_mod : Fin.ofNat 6 r12 = 4 := star_855_dir_check dir1 (Fin.ofNat 6 r12) hsum'
    have hr4 : r12 = 4 := by
      have hval := congrArg Fin.val hr_mod
      simp only [Fin.val_ofNat] at hval; rw [hdO] at hrlt; omega
    subst hr4
    refine ⟨Q[0]'hQpos, P₃[0]'hP3pos, hQ_s.2.1, ?_, hP3_s'.2.1, ?_, hrot⟩
    · rw [← hQ_s.2.2.1]; unfold dartPathEnd; rw [List.getLast_eq_getElem]; congr 2; omega
    · rw [← hP3_s'.2.2.1]; unfold dartPathEnd; rw [List.getLast_eq_getElem]; congr 2; omega
  -- Case 2: `z = v₁` (impossible by finite check `no_585_star_check`)
  · by_cases hzv1 : z = v₁
    · exfalso
      have hP3_s' : IsShortestDartPath G.T v₁ v₂ P₃ := hzv1 ▸ hP3_s
      set Qr := dartPathRev G.T Q
      have hQr_s : IsShortestDartPath G.T v₁ O Qr := dartPathRev_isShortest hQ_s
      have hQrpos : 0 < Qr.length := List.length_pos_of_ne_nil hQr_s.1.1
      obtain ⟨hQr_nod, hQr_no_end⟩ := isShortestDartPath_simple hOv1.symm hQr_s
      have hQr_reg : ∀ i : Fin (Qr.length - 1), G.deg (G.T.vert (Qr[i.val + 1]'(by omega))) = 6 := by
        intro i
        have hmem_t : G.T.vert (Qr[i.val + 1]'(by omega)) ∈ (Q.map G.T.vert).tail := by
          rw [← dartPathRev_tail_mem hQ_s.1]
          have hl : i.val < (Qr.map G.T.vert).tail.length := by simp
          have : (Qr.map G.T.vert).tail[i.val]'hl = G.T.vert (Qr[i.val + 1]'(by omega)) := by rw [List.getElem_tail, List.getElem_map]
          rw [← this]; exact List.getElem_mem hl
        obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem_t
        simp only [List.length_tail, List.length_map] at hj
        rw [List.getElem_tail, List.getElem_map] at hjeq
        rw [← hjeq]; exact hQ_reg ⟨j, hj⟩
      have hdisj : ∀ x, x ∈ (Qr.map G.T.vert).tail ∨ x = O → x ∉ (P₃.map G.T.vert).tail ∧ x ≠ v₂ := fun x hx =>
        ⟨fun hx3 => hP3_disj x hx3 (by
          rcases hx with ht | rfl
          · rw [dartPathRev_tail_mem hQ_s.1] at ht
            exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_of_mem_tail ht))
          · exact Finset.mem_union_left _ (List.mem_toFinset.mpr
              (List.mem_map.mpr ⟨Q[0]'hQpos, List.getElem_mem _, hQ_s.2.1⟩))),
         fun hxv => by
           rcases hx with ht | rfl
           · rw [dartPathRev_tail_mem hQ_s.1] at ht
             exact hv2_not (Finset.mem_union_left _ (List.mem_toFinset.mpr (hxv ▸ List.mem_of_mem_tail ht)))
           · exact hOv2 hxv⟩
      have hinit_ne := hne_init hQr_s.1 hP3_s'.1 O v₂ hQr_s.2.2.1 hP3_s'.2.2.1 hdisj
      obtain ⟨r12, dir1, hr0, hrlt, _, hsum, hnorm, hsh⟩ :=
        two_star_contour_eq G v₁ O v₂ hOv1.symm hv12 hOv2
          (fun x hx => by rcases honly x hx with h | h | h <;> tauto)
          Qr P₃ hQr_s.1 hP3_s'.1 hQr_s.2.1 hQr_s.2.2.1 hP3_s'.2.1 hP3_s'.2.2.1
          hQr_nod hP3_nod hQr_no_end hP3_no_end hQr_reg hP3_reg hdisj hinit_ne
      simp only [hdO, hd2] at hsum hnorm hsh
      rw [hd1] at hrlt
      set dir2 := dir1 + 4 - Fin.ofNat 6 r12
      set a₁ := ∑ i : Fin Qr.length, unitVec (pathDirs G.toPlaneTri Qr hQr_s.1 hQr_reg dir1 i)
      set a₂ := ∑ i : Fin P₃.length, unitVec (pathDirs G.toPlaneTri P₃ hP3_s'.1 hP3_reg dir2 i)
      have hnorm' : eNormSq (eSub a₁ (rotEis 4 a₁)) = eNormSq (eSub a₂ (rotEis 1 a₂)) := hnorm
      have hsh' : -eCross a₁ (rotEis 4 a₁) - eCross a₂ (rotEis 1 a₂) = -2 := hsh
      rw [eNormSq_sub_rotEis_four, eNormSq_sub_rotEis_one] at hnorm'
      rw [eCross_rotEis_four, eCross_rotEis_one] at hsh'
      have he1 : eNormSq a₁ = 1 := by omega
      have he2 : eNormSq a₂ = 3 := by omega
      have hQr1 : Qr.length = 1 := (shortest_reg_path_eNormSq hOv1.symm hQr_s hQr_reg dir1).1.mp he1
      have hP3_le2 : P₃.length ≤ 2 := (shortest_reg_path_eNormSq hv12 hP3_s' hP3_reg dir2).2.2.2.2 (by change eNormSq a₂ ≤ 4; omega)
      have hP3_ne1 : P₃.length ≠ 1 := fun h1 => by
        have h' : eNormSq a₂ = 1 := (shortest_reg_path_eNormSq hv12 hP3_s' hP3_reg dir2).1.mpr h1; omega
      have hP32 : P₃.length = 2 := by omega
      have ha1_eq : a₁ = unitVec dir1 := by
        dsimp only [a₁]
        have : (Finset.univ : Finset (Fin Qr.length)) = {⟨0, hQrpos⟩} := by ext ⟨k, hk⟩; simp; omega
        rw [this, Finset.sum_singleton]; rfl
      have ha2_split : a₂ = eAdd (unitVec dir2) (unitVec (pathDirs G.toPlaneTri P₃ hP3_s'.1 hP3_reg dir2 ⟨1, by omega⟩)) := by
        dsimp only [a₂]
        have : (Finset.univ : Finset (Fin P₃.length)) = {⟨0, hP3pos⟩, ⟨1, by omega⟩} := by
          ext ⟨k, hk⟩; simp; omega
        rw [this, Finset.sum_pair (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]; rfl
      set d_next := pathDirs G.toPlaneTri P₃ hP3_s'.1 hP3_reg dir2 ⟨1, by omega⟩
      have hd_next_ne : d_next ≠ dir2 := by
        intro heq; rw [heq] at ha2_split
        have h4 : eNormSq (eAdd (unitVec dir2) (unitVec dir2)) = 4 := by
          generalize dir2 = dd; fin_cases dd <;> decide
        rw [ha2_split, h4] at he2; omega
      have htwo := shortest_reg_path_two_dirs hv12 hP3_s' hP3_reg dir2
      have hsum' : eAdd (eSub a₁ (rotEis 4 a₁)) (eSub a₂ (rotEis 1 a₂)) = (0, 0) := hsum
      have hrf : (⟨r12 - 1, by omega⟩ : Fin 4).val + 1 = r12 := by dsimp only; omega
      rcases htwo with h | h
      · have h1 : d_next = dir2 + 1 := (h ⟨1, by omega⟩).resolve_left hd_next_ne
        rw [ha1_eq, ha2_split, h1] at hsum'
        have hbad := no_585_star_check dir1 ⟨r12 - 1, by omega⟩ true
        dsimp only at hbad; rw [hrf] at hbad; exact hbad hsum'
      · have h1 : d_next = dir2 - 1 := (h ⟨1, by omega⟩).resolve_right hd_next_ne
        rw [ha1_eq, ha2_split, h1] at hsum'
        have hbad := no_585_star_check dir1 ⟨r12 - 1, by omega⟩ false
        dsimp only at hbad; rw [hrf] at hbad; exact hbad hsum'
    -- Case 3: `z` is an interior vertex of `Q` (`deg z = 6`) — impossible by `three_star_855_shoelace_id` + `path_split_disp_eq`!
    · exfalso
      have hz_in_Q : z ∈ Q.map G.T.vert := by
        rcases Finset.mem_union.mp hzSQ with h1 | h2
        · exact List.mem_toFinset.mp h1
        · exact absurd (Finset.mem_singleton.mp h2) hzv1
      obtain ⟨e, heQ, hze⟩ := List.mem_map.mp hz_in_Q
      obtain ⟨m, hmlt, rfl⟩ := List.getElem_of_mem heQ
      have hm0 : 0 < m := by
        by_contra h0; push Not at h0; have hm0' : m = 0 := by omega
        subst hm0'; exact hzO (hze.symm.trans hQ_s.2.1)
      have hdeg_z : G.deg z = 6 := by
        have hpeq : Q[m]'hmlt = Q[m - 1 + 1]'(by omega) := by congr 1; omega
        rw [← hze, hpeq]; exact hQ_reg ⟨m - 1, by omega⟩
      have hQ1_s : IsShortestDartPath G.T O z (Q.take m) := by
        have hsub := isShortestDartPath_sub hQ_s (a := 0) (b := m) (by omega) (by omega)
        simp only [List.drop_zero, Nat.sub_zero] at hsub
        have h0 : G.T.vert (Q[0]'hQpos) = O := hQ_s.2.1
        have hm1 : G.T.head (Q[m - 1]'(by omega)) = z := by
          have h1 := hQ_s.1.2 ⟨m - 1, by omega⟩; dsimp only at h1
          exact (h1.trans (by congr 2; omega)).trans hze
        rwa [h0, hm1] at hsub
      set A₁ := dartPathRev G.T (Q.take m)
      have hA1_s : IsShortestDartPath G.T z O A₁ := dartPathRev_isShortest hQ1_s
      set A₂ := Q.drop m
      have hA2_s : IsShortestDartPath G.T z v₁ A₂ := by
        have hsub := isShortestDartPath_sub hQ_s (a := m) (b := Q.length) (by omega) le_rfl
        have hdrop : (Q.drop m).take (Q.length - m) = Q.drop m := by
          rw [List.take_of_length_le]; rw [List.length_drop]
        rw [hdrop] at hsub
        have hlast : G.T.head (Q[Q.length - 1]'(by omega)) = v₁ := by
          rw [← hQ_s.2.2.1]; unfold dartPathEnd; rw [List.getLast_eq_getElem]
        rwa [hze, hlast] at hsub
      obtain ⟨hA1_nod, hA1_no_end⟩ := isShortestDartPath_simple hzO hA1_s
      obtain ⟨hA2_nod, hA2_no_end⟩ := isShortestDartPath_simple hzv1 hA2_s
      have hA1_reg : ∀ i : Fin (A₁.length - 1), G.deg (G.T.vert (A₁[i.val + 1]'(by omega))) = 6 := by
        intro i
        have hmem_t : G.T.vert (A₁[i.val + 1]'(by omega)) ∈ ((Q.take m).map G.T.vert).tail := by
          rw [← dartPathRev_tail_mem hQ1_s.1]
          have hl : i.val < (A₁.map G.T.vert).tail.length := by simp
          have : (A₁.map G.T.vert).tail[i.val]'hl = G.T.vert (A₁[i.val + 1]'(by omega)) := by rw [List.getElem_tail, List.getElem_map]
          rw [← this]; exact List.getElem_mem hl
        obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem_t
        simp only [List.length_tail, List.length_map, List.length_take] at hj
        rw [List.getElem_tail, List.getElem_map, List.getElem_take] at hjeq
        rw [← hjeq]; exact hQ_reg ⟨j, by omega⟩
      have hA2_reg : ∀ i : Fin (A₂.length - 1), G.deg (G.T.vert (A₂[i.val + 1]'(by omega))) = 6 := by
        intro i
        have hlenA2 : A₂.length = Q.length - m := List.length_drop
        have hi := i.isLt
        dsimp only [A₂]; rw [List.getElem_drop]
        have hpeq : Q[m + (i.val + 1)]'(by omega) = Q[(m + i.val) + 1]'(by omega) := by congr 1
        rw [hpeq]; exact hQ_reg ⟨m + i.val, by omega⟩
      have hA1_sub : ∀ x, x ∈ (A₁.map G.T.vert).tail ∨ x = O → ∃ (k : ℕ) (_ : k < m), G.T.vert (Q[k]'(by omega)) = x := by
        intro x hx; rcases hx with ht | rfl
        · rw [dartPathRev_tail_mem hQ1_s.1] at ht
          obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem ht
          simp only [List.length_tail, List.length_map, List.length_take] at hj
          rw [List.getElem_tail, List.getElem_map, List.getElem_take] at hjeq
          exact ⟨j + 1, by omega, hjeq⟩
        · exact ⟨0, hm0, hQ_s.2.1⟩
      have hA2_sub : ∀ x, x ∈ (A₂.map G.T.vert).tail ∨ x = v₁ → (∃ (k : ℕ) (hk : k < Q.length), m < k ∧ G.T.vert (Q[k]'hk) = x) ∨ x = v₁ := by
        intro x hx; rcases hx with ht | rfl
        · obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem ht
          simp only [List.length_tail, List.length_map, A₂, List.length_drop] at hj
          rw [List.getElem_tail, List.getElem_map, List.getElem_drop] at hjeq
          exact Or.inl ⟨m + (j + 1), by omega, by omega, hjeq⟩
        · exact Or.inr rfl
      have hdisj12 : ∀ x, x ∈ (A₁.map G.T.vert).tail ∨ x = O → x ∉ (A₂.map G.T.vert).tail ∧ x ≠ v₁ := by
        intro x hx; obtain ⟨k1, hk1, hq1⟩ := hA1_sub x hx
        constructor
        · intro hx2
          rcases hA2_sub x (Or.inl hx2) with ⟨k2, hk2l, hk2, hq2⟩ | rfl
          · have hinj := List.nodup_iff_injective_getElem.mp hQ_nod
            have := congrArg Fin.val (hinj (a₁ := ⟨k1, by simp; omega⟩) (a₂ := ⟨k2, by simp [hk2l]⟩) (by simpa using hq1.trans hq2.symm))
            dsimp only at this; omega
          · exact hQ_no_end _ (List.getElem_mem (by omega)) hq1
        · intro hxv; exact hQ_no_end _ (List.getElem_mem (by omega)) (hq1.trans hxv)
      have hdisj13 : ∀ x, x ∈ (A₁.map G.T.vert).tail ∨ x = O → x ∉ (P₃.map G.T.vert).tail ∧ x ≠ v₂ := by
        intro x hx; obtain ⟨k1, hk1, hq1⟩ := hA1_sub x hx
        have hsq : x ∈ S_Q := Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨Q[k1]'(by omega), List.getElem_mem _, hq1⟩))
        exact ⟨fun h3 => hP3_disj x h3 hsq, fun hxv => hv2_not (hxv ▸ hsq)⟩
      have hdisj23 : ∀ x, x ∈ (A₂.map G.T.vert).tail ∨ x = v₁ → x ∉ (P₃.map G.T.vert).tail ∧ x ≠ v₂ := by
        intro x hx
        have hsq : x ∈ S_Q := by
          rcases hA2_sub x hx with ⟨k2, hk2l, _, hq2⟩ | rfl
          · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨Q[k2]'hk2l, List.getElem_mem _, hq2⟩))
          · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
        exact ⟨fun h3 => hP3_disj x h3 hsq, fun hxv => hv2_not (hxv ▸ hsq)⟩
      set d₁ := A₁[0]'(List.length_pos_of_ne_nil hA1_s.1.1)
      set d₂ := A₂[0]'(List.length_pos_of_ne_nil hA2_s.1.1)
      set d₃ := P₃[0]'hP3pos
      obtain ⟨r₁₂, hr12_lt, hr12_eq⟩ := rotVInv_trans G.toPlaneTri d₁ d₂ (hA1_s.2.1.trans hA2_s.2.1.symm)
      obtain ⟨r₁₃, hr13_lt, hr13_eq⟩ := rotVInv_trans G.toPlaneTri d₁ d₃ (hA1_s.2.1.trans hP3_s.2.1.symm)
      have hd1_v : G.T.vert d₁ = z := hA1_s.2.1
      rw [hd1_v] at hr12_lt hr13_lt
      have hne12 : d₁ ≠ d₂ := hne_init hA1_s.1 hA2_s.1 O v₁ hA1_s.2.2.1 hA2_s.2.2.1 hdisj12
      have hne13 : d₁ ≠ d₃ := hne_init hA1_s.1 hP3_s.1 O v₂ hA1_s.2.2.1 hP3_s.2.2.1 hdisj13
      have hne23 : d₂ ≠ d₃ := hne_init hA2_s.1 hP3_s.1 v₁ v₂ hA2_s.2.2.1 hP3_s.2.2.1 hdisj23
      have hr12_pos : 0 < r₁₂ := by
        by_contra h0; push Not at h0; have hz : r₁₂ = 0 := by omega
        rw [hz, Function.iterate_zero, id_eq] at hr12_eq; exact hne12 hr12_eq
      have hr13_pos : 0 < r₁₃ := by
        by_contra h0; push Not at h0; have hz : r₁₃ = 0 := by omega
        rw [hz, Function.iterate_zero, id_eq] at hr13_eq; exact hne13 hr13_eq
      have hr12_ne_13 : r₁₂ ≠ r₁₃ := fun h => hne23 (hr12_eq.symm.trans (h ▸ hr13_eq))
      -- Both orderings force `eNormSq (eSub a₂ a₁) = 1`, contradicting `Q.length ≥ 2` via `path_split_disp_eq`!
      have hnorm_one : eNormSq (eSub (∑ i : Fin A₂.length, unitVec (pathDirs G.toPlaneTri A₂ hA2_s.1 hA2_reg (-Fin.ofNat 6 r₁₂) i))
          (∑ i : Fin A₁.length, unitVec (pathDirs G.toPlaneTri A₁ hA1_s.1 hA1_reg 0 i))) = 1 := by
        rcases lt_or_gt_of_ne hr12_ne_13 with hlt | hgt
        · obtain ⟨hsum, hsh⟩ := three_star_contour_eq G z O v₁ v₂ hzO hzv1 hzv2 hOv1 hOv2 hv12
            (fun x hx => by rcases honly x hx with h | h | h <;> tauto)
            A₁ A₂ P₃ hA1_s.1 hA2_s.1 hP3_s.1 hA1_s.2.1 hA1_s.2.2.1 hA2_s.2.1 hA2_s.2.2.1 hP3_s.2.1 hP3_s.2.2.1
            hA1_nod hA2_nod hP3_nod hA1_no_end hA2_no_end hP3_no_end hA1_reg hA2_reg hP3_reg
            hdisj12 hdisj13 hdisj23 r₁₂ r₁₃ hr12_pos hlt hr13_lt hr12_eq hr13_eq
          simp only [hdO, hd1, hd2] at hsum hsh
          have heq := three_star_855_shoelace_id _ _ _ hsum
          change -eCross _ (rotEis 4 _) - eCross _ (rotEis 1 _) - eCross _ (rotEis 1 _) +
            eCross (eSub _ (rotEis 4 _)) (rotEis 4 (eSub _ (rotEis 1 _))) = -2 at hsh
          rw [heq] at hsh; omega
        · have hdisj32 : ∀ x, x ∈ (P₃.map G.T.vert).tail ∨ x = v₂ → x ∉ (A₂.map G.T.vert).tail ∧ x ≠ v₁ := by
            intro x hx; constructor
            · intro hx2
              rcases hx with ht | hxv
              · exact (hdisj23 x (Or.inl hx2)).1 ht
              · exact (hdisj23 x (Or.inl hx2)).2 hxv
            · intro hxv1
              rcases hx with ht | hxv
              · exact (hdisj23 v₁ (Or.inr rfl)).1 (hxv1 ▸ ht)
              · exact hv12 (hxv1.symm.trans hxv)
          obtain ⟨hsum, hsh⟩ := three_star_contour_eq G z O v₂ v₁ hzO hzv2 hzv1 hOv2 hOv1 hv12.symm
            (fun x hx => by rcases honly x hx with h | h | h <;> tauto)
            A₁ P₃ A₂ hA1_s.1 hP3_s.1 hA2_s.1 hA1_s.2.1 hA1_s.2.2.1 hP3_s.2.1 hP3_s.2.2.1 hA2_s.2.1 hA2_s.2.2.1
            hA1_nod hP3_nod hA2_nod hA1_no_end hP3_no_end hA2_no_end hA1_reg hP3_reg hA2_reg
            hdisj13 hdisj12 hdisj32 r₁₃ r₁₂ hr13_pos hgt hr12_lt hr13_eq hr12_eq
          simp only [hdO, hd1, hd2] at hsum hsh
          have heq := three_star_855_shoelace_id _ _ _ hsum
          have hrev := three_star_855_rev_normSq _ _ _ hsum
          change -eCross _ (rotEis 4 _) - eCross _ (rotEis 1 _) - eCross _ (rotEis 1 _) +
            eCross (eSub _ (rotEis 4 _)) (rotEis 4 (eSub _ (rotEis 1 _))) = -2 at hsh
          rw [heq] at hsh; omega
      obtain ⟨dir₀, hsplit⟩ := path_split_disp_eq G.toPlaneTri Q hQ_s.1 hQ_reg hm0 hmlt hA1_s.1 hA1_reg hA2_s.1 hA2_reg
        hr12_pos (by rw [hdeg_z] at hr12_lt; exact hr12_lt) hr12_eq
      rw [← hsplit] at hnorm_one
      have hQ1 := (shortest_reg_path_eNormSq hOv1 hQ_s hQ_reg dir₀).1.mp hnorm_one
      omega

/-- **Lemma 6.1 (`concentrated`)**: on any `HomotopyDiskPlane` with `deg ≥ 4`, `totalP = 2`,
and `< 4` exceptional vertices (`G.suppV.card < 4`), the exceptional vertices are uniquely
`(8, 5, 5)` with both `deg 5` vertices adjacent to the `deg 8` vertex and exactly 4 CW steps apart! -/
theorem lemma_concentrated (G : HomotopyDiskPlane D V)
    (hdeg4 : ∀ v : V, 4 ≤ G.deg v)
    (hP2 : G.toPlaneTri.totalP = 2)
    (hcard4 : (G.suppV.filter (fun v => G.deg v ≠ 6)).card < 4) :
    ∃ (O v₁ v₂ : V),
      O ≠ v₁ ∧ O ≠ v₂ ∧ v₁ ≠ v₂ ∧
      G.deg O = 8 ∧ G.deg v₁ = 5 ∧ G.deg v₂ = 5 ∧
      (∀ v : V, G.deg v ≠ 6 ↔ v = O ∨ v = v₁ ∨ v = v₂) ∧
      ∃ d₁ d₂ : D,
        G.T.vert d₁ = O ∧ G.T.head d₁ = v₁ ∧
        G.T.vert d₂ = O ∧ G.T.head d₂ = v₂ ∧
        G.T.rotVInv^[4] d₁ = d₂ := by
  have hN2 : G.toPlaneTri.totalN = 2 := G.toPlaneTri.totalP_eq_totalN.symm.trans hP2
  set Pset := G.suppV.filter (fun v => 6 < G.deg v)
  set Nset := G.suppV.filter (fun v => G.deg v < 6)
  have hPN_disj : Disjoint Pset Nset := Finset.disjoint_left.mpr fun v h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hPN_union : Pset ∪ Nset = G.suppV.filter (fun v => G.deg v ≠ 6) := by
    ext v; simp only [Pset, Nset, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, hlt⟩ | ⟨h, hgt⟩) <;> exact ⟨h, by omega⟩
    · rintro ⟨hv, hne⟩; by_cases hlt : 6 < G.deg v
      · exact Or.inl ⟨hv, hlt⟩
      · exact Or.inr ⟨hv, by omega⟩
  have hcard_sum : Pset.card + Nset.card = (G.suppV.filter (fun v => G.deg v ≠ 6)).card := by
    rw [← Finset.card_union_of_disjoint hPN_disj, hPN_union]
  have hsumP : ∑ v ∈ Pset, G.toPlaneTri.posExc v = 2 := by
    rw [← hP2]; unfold PlaneTri.totalP
    refine Finset.sum_subset (show Pset ⊆ G.suppV from Finset.filter_subset _ _) fun v hv hnot => ?_
    simp only [Pset, Finset.mem_filter] at hnot
    have : ¬ 6 < G.deg v := fun h => hnot ⟨hv, h⟩
    unfold PlaneTri.posExc; omega
  have hsumN : ∑ v ∈ Nset, G.toPlaneTri.negExc v = 2 := by
    rw [← hN2]; unfold PlaneTri.totalN
    refine Finset.sum_subset (show Nset ⊆ G.suppV from Finset.filter_subset _ _) fun v hv hnot => ?_
    simp only [Nset, Finset.mem_filter] at hnot
    have : ¬ G.deg v < 6 := fun h => hnot ⟨hv, h⟩
    unfold PlaneTri.negExc; omega
  have hmem_PN : ∀ v : V, G.deg v ≠ 6 → v ∈ Pset ∪ Nset := fun v hv => by
    rw [hPN_union]; refine Finset.mem_filter.mpr ⟨?_, hv⟩
    by_contra hnot; exact hv (G.deg_eq_six_of_notMem v hnot)
  have hP_pos : ∀ v ∈ Pset, 1 ≤ G.toPlaneTri.posExc v := fun v hv => by
    have := (Finset.mem_filter.mp hv).2; unfold PlaneTri.posExc; omega
  have hN_pos : ∀ v ∈ Nset, 1 ≤ G.toPlaneTri.negExc v := fun v hv => by
    have := (Finset.mem_filter.mp hv).2; unfold PlaneTri.negExc; omega
  have hP_card_le : Pset.card ≤ 2 := by
    have h1 : Pset.card = ∑ _v ∈ Pset, 1 := by simp
    have h2 : ∑ _v ∈ Pset, 1 ≤ ∑ v ∈ Pset, G.toPlaneTri.posExc v := Finset.sum_le_sum hP_pos
    omega
  have hN_card_le : Nset.card ≤ 2 := by
    have h1 : Nset.card = ∑ _v ∈ Nset, 1 := by simp
    have h2 : ∑ _v ∈ Nset, 1 ≤ ∑ v ∈ Nset, G.toPlaneTri.negExc v := Finset.sum_le_sum hN_pos
    omega
  have hP_ne : Pset.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hsumP; omega
  have hN_ne : Nset.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hsumN; omega
  have hP_ge1 : 1 ≤ Pset.card := Finset.Nonempty.card_pos hP_ne
  have hN_ge1 : 1 ≤ Nset.card := Finset.Nonempty.card_pos hN_ne
  -- Since `Pset.card + Nset.card < 4` and both are in `{1, 2}`, we have `(1, 1)`, `(2, 1)`, or `(1, 2)`:
  have hcases : (Pset.card = 1 ∧ Nset.card = 1) ∨ (Pset.card = 2 ∧ Nset.card = 1) ∨ (Pset.card = 1 ∧ Nset.card = 2) := by omega
  rcases hcases with ⟨hP1, hN1⟩ | ⟨hP2c, hN1⟩ | ⟨hP1, hN2c⟩
  · -- `(8, 4)` -> impossible by `single_arm_contour_impossible`!
    obtain ⟨O, hO⟩ := Finset.card_eq_one.mp hP1
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hN1
    have hOw : O ≠ w := fun h => Finset.disjoint_left.mp hPN_disj (by simp [hO] : O ∈ Pset) (by rw [h]; simp [hw])
    exfalso; refine single_arm_contour_impossible G O w hOw fun v hv => ?_
    have hmem := hmem_PN v hv
    rw [hO, hw] at hmem; simpa using hmem
  · -- `(7, 7, 4)` -> impossible by `impossible_774`!
    obtain ⟨u, v, huv, hPuv⟩ := Finset.card_eq_two.mp hP2c
    obtain ⟨w, hNw⟩ := Finset.card_eq_one.mp hN1
    have huw : u ≠ w := fun h => Finset.disjoint_left.mp hPN_disj (by simp [hPuv] : u ∈ Pset) (by rw [h]; simp [hNw])
    have hvw : v ≠ w := fun h => Finset.disjoint_left.mp hPN_disj (by simp [hPuv] : v ∈ Pset) (by rw [h]; simp [hNw])
    rw [hPuv, Finset.sum_pair huv] at hsumP
    rw [hNw, Finset.sum_singleton] at hsumN
    have hpu : 1 ≤ G.toPlaneTri.posExc u := hP_pos u (by simp [hPuv])
    have hpv : 1 ≤ G.toPlaneTri.posExc v := hP_pos v (by simp [hPuv])
    have hdu : G.deg u = 7 := by unfold PlaneTri.posExc at hsumP hpu hpv; omega
    have hdv : G.deg v = 7 := by unfold PlaneTri.posExc at hsumP hpu hpv; omega
    have hdw : G.deg w = 4 := by have := hdeg4 w; unfold PlaneTri.negExc at hsumN; omega
    exfalso; refine impossible_774 G u v w huv huw hvw hdu hdv hdw fun x hx => ?_
    have hmem := hmem_PN x hx
    rw [hPuv, hNw] at hmem; simpa using hmem
  · -- `(8, 5, 5)` -> uniquely classified by `classify_855`!
    obtain ⟨O, hPO⟩ := Finset.card_eq_one.mp hP1
    obtain ⟨v₁, v₂, hv12, hNv⟩ := Finset.card_eq_two.mp hN2c
    have hOv1 : O ≠ v₁ := fun h => Finset.disjoint_left.mp hPN_disj (by simp [hPO] : O ∈ Pset) (by rw [h]; simp [hNv])
    have hOv2 : O ≠ v₂ := fun h => Finset.disjoint_left.mp hPN_disj (by simp [hPO] : O ∈ Pset) (by rw [h]; simp [hNv])
    rw [hPO, Finset.sum_singleton] at hsumP
    rw [hNv, Finset.sum_pair hv12] at hsumN
    have hn1 : 1 ≤ G.toPlaneTri.negExc v₁ := hN_pos v₁ (by simp [hNv])
    have hn2 : 1 ≤ G.toPlaneTri.negExc v₂ := hN_pos v₂ (by simp [hNv])
    have hdO : G.deg O = 8 := by unfold PlaneTri.posExc at hsumP; omega
    have hd1 : G.deg v₁ = 5 := by have := hdeg4 v₁; unfold PlaneTri.negExc at hsumN hn1 hn2; omega
    have hd2 : G.deg v₂ = 5 := by have := hdeg4 v₂; unfold PlaneTri.negExc at hsumN hn1 hn2; omega
    have honly : ∀ x : V, G.deg x ≠ 6 → x = O ∨ x = v₁ ∨ x = v₂ := fun x hx => by
      have hmem := hmem_PN x hx
      simp [hPO, hNv] at hmem; tauto
    obtain ⟨d₁, d₂, h1, h2, h3, h4, h5⟩ := classify_855 G O v₁ v₂ hOv1 hOv2 hv12 hdO hd1 hd2 honly
    refine ⟨O, v₁, v₂, hOv1, hOv2, hv12, hdO, hd1, hd2, fun v => ⟨honly v, ?_⟩, d₁, d₂, h1, h2, h3, h4, h5⟩
    rintro (rfl | rfl | rfl) <;> omega

end LemmaConcentrated

end Conjectures.ArxivProblems.TriangularMinusOneAux
