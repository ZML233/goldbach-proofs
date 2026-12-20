import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Constructions

open scoped BigOperators

theorem Conjectures.Goldbach.Hpz28sPairKill : (by
  classical
  exact
    ∀ (p n : ℕ) (C : Matrix (Fin p) (Fin n) ℚ),
      let link := fun (I : Finset (Fin p)) =>
        ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
        ∃ i ∈ I, ∃ j ∈ S, ∃ k ∉ S, C i j ≠ 0 ∧ C i k ≠ 0 ∧
          ∀ l, l ≠ j → l ≠ k → C i l = 0
      ∀ I, link I →
      ∀ (u : Fin n → ℚ) (a : Fin p),
        (∀ i ∈ I, C.mulVec u i = 0) → C.mulVec u a ≠ 0 →
        ∃ f : Fin n → Fin p, Function.Injective f ∧
          (∀ j, f j ∈ insert a I) ∧ (∃ j, f j = a) ∧ (C.submatrix f id).det ≠ 0) := by
  classical
  intro p n C
  dsimp only
  intro I hI u a hu ha
  let J := insert a I
  let E := C.submatrix (fun i : ↥J => i.val) id
  have propZero (z : Fin n → ℚ) (hz : ∀ i ∈ I, C.mulVec z i = 0)
      (hzero : ∃ j, z j = 0) : z = 0 := by
    let S := Finset.univ.filter (fun j => z j = 0)
    obtain ⟨j, hj⟩ := hzero
    have hSN : S.Nonempty := ⟨j, by simp [S,hj]⟩
    have hs : S = Finset.univ := by
      by_contra hh
      obtain ⟨i, hi, b, hb, c, hc, hCb, hCc, hother⟩ := hI S hSN hh
      have hbc : b ≠ c := fun h => hc (h ▸ hb)
      have hbz : z b = 0 := (Finset.mem_filter.mp hb).2
      have hcz : z c ≠ 0 := fun h => hc (by simp [S,h])
      have hrow : C.mulVec z i = C i c * z c := by
        unfold Matrix.mulVec dotProduct
        apply Finset.sum_eq_single c
        · intro l _ hl
          by_cases hlb : l=b
          · simp [hlb,hbz]
          · simp [hother l hlb hl]
        · simp
      exact (mul_ne_zero hCc hcz) (hrow ▸ hz i hi)
    funext j
    exact (Finset.mem_filter.mp (show j ∈ S by rw [hs]; simp)).2
  have hzker (x : Fin n → ℚ) (hx : ∀ i ∈ J, C.mulVec x i = 0) : x = 0 := by
    have hun : u ≠ 0 := by
      intro he
      exact ha (by simp [he])
    obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
      by_contra! hh
      exact hun (funext hh)
    let c := x j / u j
    let z := x - c • u
    have heval (i : Fin p) : C.mulVec z i = C.mulVec x i - c * C.mulVec u i := by
      change C.mulVecLin (x - c • u) i = _
      rw [map_sub, map_smul]
      rfl
    have hz : z = 0 := propZero z (fun i hi => by
      rw [heval, hx i (Finset.mem_insert_of_mem hi), hu i hi]
      simp) ⟨j, by
        change x j - (x j / u j) * u j = 0
        rw [div_mul_cancel₀ _ hj, sub_self]⟩
    have hca : c * C.mulVec u a = 0 := by
      have h := heval a
      rw [hz, hx a (Finset.mem_insert_self _ _)] at h
      simpa using h.symm
    have hc : c = 0 := (mul_eq_zero.mp hca).resolve_right ha
    simpa [z,hc] using hz
  have hinj : Function.Injective E.mulVecLin := by
    rw [← LinearMap.ker_eq_bot]
    apply le_antisymm ?_ bot_le
    intro x hx
    apply (Submodule.mem_bot ℚ).mpr
    apply hzker
    intro i hi
    exact congrFun (LinearMap.mem_ker.mp hx) ⟨i,hi⟩
  have hr : E.rank = n := by
    unfold Matrix.rank
    have h := E.mulVecLin.finrank_range_add_finrank_ker
    rw [LinearMap.ker_eq_bot.mpr hinj] at h
    simpa using h
  obtain ⟨κ, b, hb, hbsp, hbli⟩ := exists_linearIndependent' ℚ E.row
  let : Finite κ := Finite.of_injective b hb
  let : Fintype κ := Fintype.ofFinite κ
  have hn : Fintype.card κ = n := by
    have hh := linearIndependent_iff_card_eq_finrank_span.mp hbli
    rw [Set.finrank, hbsp, ← E.rank_eq_finrank_span_row, hr] at hh
    exact hh
  let e : Fin n ≃ κ := Fintype.equivOfCardEq (by simp [hn])
  let f : Fin n → Fin p := fun j => (b (e j)).val
  have hfi : Function.Injective f := Subtype.val_injective.comp (hb.comp e.injective)
  have hfJ (j : Fin n) : f j ∈ J := (b (e j)).property
  have hli : LinearIndependent ℚ (C.submatrix f id).row := hbli.comp e e.injective
  have hdet : (C.submatrix f id).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp hli))
  have hfa : ∃ j, f j = a := by
    by_contra! hh
    have hk : (C.submatrix f id).mulVec u = 0 := by
      funext j
      exact hu (f j) ((Finset.mem_insert.mp (hfJ j)).resolve_left (hh j))
    have hu0 : u = 0 := by
      have hM := (Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.linearIndependent_row_iff_isUnit.mp hli))
      apply hM
      simpa using hk
    exact ha (by simp [hu0])
  exact ⟨f,hfi,hfJ,hfa,hdet⟩

