import Mathlib

theorem Conjectures.MolsTen.S3DiagonalRowDistinctness : (by
  classical
  let Label : Type := Fin 10
  let Axis : Type := Fin 3
  let Point : Type := Label × Label
  let Levels : Type := Axis → Point → Label
  let IsArray : Levels → Prop := fun L =>
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.1, L a p))) ∧
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.2, L a p))) ∧
    (∀ a e : Axis, a ≠ e → Function.Bijective (fun p : Point => (L a p, L e p)))
  let HasBlock3 : Levels → Prop := fun L =>
    ∀ p : Point, ((((L 0 p).val < 3 ∧ (L 1 p).val < 3) → (L 2 p).val < 3) ∧
      (((L 0 p).val < 3 ∧ (L 2 p).val < 3) → (L 1 p).val < 3) ∧
      (((L 1 p).val < 3 ∧ (L 2 p).val < 3) → (L 0 p).val < 3))
  let Blk3 : Levels → Finset Point := fun L =>
    Finset.univ.filter (fun p : Point => (L 0 p).val < 3 ∧ (L 1 p).val < 3 ∧ (L 2 p).val < 3)
  exact (∀ (L : Levels) (r₀ : Label), IsArray L → HasBlock3 L →
    (∀ v : Label, 3 ≤ v.val → ∃ c : Label, L 0 (r₀, c) = v ∧ L 1 (r₀, c) = v ∧ L 2 (r₀, c) = v) →
    ∀ p : Point, p.1 ≠ r₀ → p ∉ Blk3 L →
      L 0 p ≠ L 1 p ∧ L 0 p ≠ L 2 p ∧ L 1 p ≠ L 2 p)) := by
  classical
  dsimp only
  intro L r harr close diag p off outside
  have low : ¬ ((L 0 p).val < 3 ∧ (L 1 p).val < 3 ∧ (L 2 p).val < 3) :=
    fun h => outside (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have high (a b : Fin 3) (hab : a ≠ b) (eq : L a p = L b p) : (L a p).val < 3 := by
    by_contra! h
    obtain ⟨c,h₀,h₁,h₂⟩ := diag (L a p) h
    have d (i : Fin 3) : L i (r,c) = L a p := by
      fin_cases i
      · exact h₀
      · exact h₁
      · exact h₂
    have hp : p = (r,c) := (harr.2.2 a b hab).1
      (Prod.ext (d a).symm (eq.symm.trans (d b).symm))
    exact off (congrArg Prod.fst hp)
  obtain ⟨h01,h02,h12⟩ := close p
  refine ⟨fun e => ?_,fun e => ?_,fun e => ?_⟩
  · have h := high 0 1 (by decide) e
    have k : (L 1 p).val < 3 := e ▸ h
    exact low ⟨h,k,h01 ⟨h,k⟩⟩
  · have h := high 0 2 (by decide) e
    have k : (L 2 p).val < 3 := e ▸ h
    exact low ⟨h,h02 ⟨h,k⟩,k⟩
  · have h := high 1 2 (by decide) e
    have k : (L 2 p).val < 3 := e ▸ h
    exact low ⟨h12 ⟨h,k⟩,h,k⟩
