import Mathlib
open Finset


theorem Conjectures.Goldbach.Hpz70vSwitch : (by
  classical
  exact
    ∀ (n m : ℕ) (E : Finset (Fin n × Fin m)) (s : Fin n → Fin m → ZMod 2),
      ((∃ (r : Fin n → ZMod 2) (c : Fin m → ZMod 2), ∀ e ∈ E, s e.1 e.2 = r e.1 + c e.2) ↔
        (∀ F ⊆ E, (∀ i, Even (F.filter (fun e => e.1 = i)).card) →
          (∀ j, Even (F.filter (fun e => e.2 = j)).card) →
          (∑ e ∈ F, s e.1 e.2) = 0))) := by
  classical
  intro n m E s
  have parity (k : ℕ) : (k : ZMod 2) = 0 ↔ Even k := by
    rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]
  constructor
  · rintro ⟨r,c,h⟩ F hF hr hc
    rw [sum_congr rfl (fun e he => h e (hF he)), sum_add_distrib]
    have zero {k : ℕ} (p : Fin n × Fin m → Fin k) (v : Fin k → ZMod 2)
        (he : ∀ i, Even (F.filter fun e => p e = i).card) :
        (∑ e ∈ F, v (p e)) = 0 := by
      rw [← sum_fiberwise F p]
      apply sum_eq_zero
      intro i _
      rw [sum_congr rfl (fun e h' => congrArg v (mem_filter.mp h').2), sum_const,
        nsmul_eq_mul, (parity _).mpr (he i), zero_mul]
    rw [zero Prod.fst r hr, zero Prod.snd c hc, zero_add]
  intro h
  let V := (Fin n × Fin m) → ZMod 2
  let X := (Fin n → ZMod 2) × (Fin m → ZMod 2)
  let L : X →ₗ[ZMod 2] V := {
    toFun := fun b e => if e ∈ E then b.1 e.1 + b.2 e.2 else 0
    map_add' := by unfold V X; intros; funext e; simp; split <;> ring
    map_smul' := by unfold V X; intros; funext e; simp; split <;> ring }
  let t : V := fun e => if e ∈ E then s e.1 e.2 else 0
  suffices t ∈ LinearMap.range L by
    obtain ⟨b,hb⟩ := this
    refine ⟨b.1,b.2,fun e he => ?_⟩
    simpa [L,t,he] using (congrFun hb e).symm
  by_contra hn
  let Q := (LinearMap.range L).mkQ
  have nt : Q t ≠ 0 := fun eq => hn ((Submodule.Quotient.mk_eq_zero _).mp eq)
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) nt
  let D := φ.comp Q
  let w := fun e : Fin n × Fin m => D (Pi.single e 1)
  let F := E.filter fun e => w e = 1
  have calcD (v : V) (hv : ∀ e, e ∉ E → v e = 0) : D v = ∑ e ∈ F, v e := by
    have eq : (∑ e ∈ E, v e • (Pi.single e 1 : V)) = v := by
      funext j
      let ev : V →ₗ[ZMod 2] ZMod 2 := LinearMap.proj j
      change ev (∑ e ∈ E, v e • (Pi.single e 1 : V)) = v j
      rw [map_sum]
      simp only [map_smul, smul_eq_mul]
      change (∑ e ∈ E, v e * (Pi.single e 1 : (Fin n × Fin m) → ZMod 2) j) = v j
      by_cases hj : j ∈ E
      · rw [sum_eq_single_of_mem j hj]
        · simp
        · intro e _ he
          simp [Pi.single_eq_of_ne (Ne.symm he)]
      · rw [hv j hj]
        apply sum_eq_zero
        intro e he
        simp [Pi.single_eq_of_ne (show j ≠ e from fun h' => hj (h' ▸ he))]
    conv_lhs => rw [← eq, map_sum]
    unfold F
    rw [sum_filter]
    apply sum_congr rfl
    intro e _
    rw [map_smul, smul_eq_mul]
    change v e * w e = _
    have bit : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases bit (w e) with he|he <;> simp [he]
  have van (b : X) : (∑ e ∈ F, (b.1 e.1 + b.2 e.2)) = 0 := by
    have hz : Q (L b) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨b,rfl⟩
    rw [sum_congr rfl (show ∀ e ∈ F, b.1 e.1 + b.2 e.2 = L b e from by
      intro e he; simp [L,(mem_filter.mp he).1]), ← calcD _ (by intro e he; simp [L,he])]
    change φ (Q (L b)) = 0
    rw [hz,map_zero]
  have sub : F ⊆ E := filter_subset _ _
  have hz := h F sub (by
    intro i
    rw [← parity]
    simpa [Pi.single_apply, ← sum_filter] using van (Pi.single i 1,0)) (by
    intro j
    rw [← parity]
    simpa [Pi.single_apply, ← sum_filter] using van (0,Pi.single j 1))
  change D t = 1 at hφ
  rw [calcD _ (by intro e he; simp [t,he]), sum_congr rfl (show ∀ e ∈ F, t e = s e.1 e.2 from
    fun e he => by simp [t,sub he]), hz] at hφ
  exact zero_ne_one hφ


