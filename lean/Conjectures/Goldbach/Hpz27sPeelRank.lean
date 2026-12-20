import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Constructions

open scoped BigOperators

theorem Conjectures.Goldbach.Hpz27sPeelRank : (by
  classical
  exact
    ∀ (p q : ℕ) (C : Matrix (Fin p) (Fin q) ℚ),
      let supp := fun (S : Finset (Fin q)) (i : Fin p) => S.filter (fun j => C i j ≠ 0)
      ∀ R : Finset (Fin q),
      (  ∀ S : Finset (Fin q), S.Nonempty → Disjoint S R →
        ∃ i, (supp R i) = ∅ ∧ (supp S i).card = 1) →
      C.rank = (C.submatrix id (fun j : ↥R => j.val)).rank + (q - R.card)) := by
  classical
  intro p q C
  dsimp only
  intro R hp
  let A := C.mulVecLin
  let D := (C.submatrix id (fun j : ↥R => j.val)).mulVecLin
  have hz {x : Fin q → ℚ} (hx : C.mulVec x = 0) :
      ∀ j ∉ R, x j = 0 := by
    let S := Finset.univ.filter (fun j => j ∉ R ∧ x j ≠ 0)
    by_contra! h
    obtain ⟨j, hjR, hj⟩ := h
    have hn : S.Nonempty := ⟨j, by simp [S, hjR, hj]⟩
    have hd : Disjoint S R := Finset.disjoint_left.mpr (by
      intro a ha haR
      exact ((Finset.mem_filter.mp ha).2.1 haR))
    obtain ⟨i, hiR, hiS⟩ := hp S hn hd
    obtain ⟨l, hl⟩ := Finset.card_eq_one.mp hiS
    have hls : l ∈ (S.filter (fun j => C i j ≠ 0)) := by rw [hl]; simp
    have hrow : C.mulVec x i = C i l * x l := by
      unfold Matrix.mulVec dotProduct
      apply Finset.sum_eq_single l
      · intro a _ hal
        by_cases haR : a ∈ R
        · have hc : C i a = 0 := by
            by_contra hnz
            have hm : a ∈ R.filter (fun j => C i j ≠ 0) := Finset.mem_filter.mpr ⟨haR,hnz⟩
            rw [hiR] at hm
            exact Finset.notMem_empty _ hm
          simp [hc]
        · by_cases hxa : x a = 0
          · simp [hxa]
          · have hc : C i a = 0 := by
              by_contra hnz
              have hm : a ∈ S.filter (fun j => C i j ≠ 0) :=
                Finset.mem_filter.mpr ⟨by simp [S, haR, hxa], hnz⟩
              rw [hl] at hm
              exact hal (Finset.mem_singleton.mp hm)
            simp [hc]
      · simp
    have hv := congrFun hx i
    rw [hrow] at hv
    exact (mul_ne_zero (Finset.mem_filter.mp hls).2
      (Finset.mem_filter.mp (Finset.mem_filter.mp hls).1).2.2) hv
  have eval (x : Fin q → ℚ) (h : ∀ j ∉ R, x j = 0) (i : Fin p) :
      D (fun j => x j.val) i = A x i := by
    change (∑ j : ↥R, C i j.val * x j.val) = ∑ j : Fin q, C i j * x j
    rw [← Finset.sum_subtype R (fun _ => Iff.rfl) (fun j => C i j * x j)]
    conv_lhs => rw [show R = Finset.univ.filter (fun j => j ∈ R) by simp, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ R <;> simp [hj, h]
  let res : (Fin q → ℚ) →ₗ[ℚ] (↥R → ℚ) :=
    { toFun := fun x j => x j.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let g : A.ker →ₗ[ℚ] D.ker :=
    (res.comp A.ker.subtype).codRestrict D.ker (by
      intro x
      apply LinearMap.mem_ker.mpr
      funext i
      change D (fun j => x.val j.val) i = 0
      exact (eval x (hz (LinearMap.mem_ker.mp x.property)) i).trans
        (congrFun (LinearMap.mem_ker.mp x.property) i))
  have hbij : Function.Bijective g := by
    constructor
    · intro x y he
      apply Subtype.ext
      funext j
      by_cases hj : j ∈ R
      · exact congrFun (congrArg Subtype.val he) ⟨j,hj⟩
      · rw [hz (LinearMap.mem_ker.mp x.property) j hj, hz (LinearMap.mem_ker.mp y.property) j hj]
    · intro y
      let x (j : Fin q) := if hj : j ∈ R then y.val ⟨j,hj⟩ else 0
      have hxr (j : ↥R) : x j.val = y.val j := by simp [x]
      have hxo : ∀ j ∉ R, x j = 0 := by intro j hj; simp [x, hj]
      have hxa : x ∈ A.ker := by
        apply LinearMap.mem_ker.mpr
        funext i
        rw [← eval x hxo i, show (fun j : ↥R => x j.val) = y.val from funext hxr]
        exact congrFun (LinearMap.mem_ker.mp y.property) i
      exact ⟨⟨x,hxa⟩, Subtype.ext (funext hxr)⟩
  have hdim := LinearEquiv.finrank_eq (LinearEquiv.ofBijective g hbij)
  have ha := A.finrank_range_add_finrank_ker
  have hd := D.finrank_range_add_finrank_ker
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_coe] at ha hd
  change Module.finrank ℚ A.range = Module.finrank ℚ D.range + (q - R.card)
  have hcard : R.card ≤ q := by simpa using Finset.card_le_univ R
  omega

