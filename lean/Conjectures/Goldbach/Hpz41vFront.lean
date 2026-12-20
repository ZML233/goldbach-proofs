import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Basic

theorem Conjectures.Goldbach.Hpz41vFront : (by
  classical
  exact
    ∀ (S : Finset (ℕ × ℕ)) (h y : ℕ), (∀ z ∈ S, 0 < z.1) →
      let F := S.filter (fun z => ∀ w ∈ S, w.1 ∣ z.1 → w.2 ≤ z.2 → w = z)
      ((∃ z ∈ S, z.1 ∣ h ∧ z.2 < y) ↔ (∃ z ∈ F, z.1 ∣ h ∧ z.2 < y))) := by
  classical
  intro S h y hp F
  constructor
  · rintro ⟨z,hz,hd,hl⟩
    let T := S.filter (fun x => x.1 ∣ h ∧ x.2 < y)
    obtain ⟨u,hu,hmin⟩ := Finset.exists_min_image T (fun x => x.1+x.2)
      ⟨z,Finset.mem_filter.mpr ⟨hz,hd,hl⟩⟩
    obtain ⟨hus,du,lu⟩ := Finset.mem_filter.mp hu
    refine ⟨u,Finset.mem_filter.mpr ⟨hus,?_⟩,du,lu⟩
    intro w hw d l
    have le := Nat.le_of_dvd (hp u hus) d
    have hl' := hmin w (Finset.mem_filter.mpr ⟨hw,Nat.dvd_trans d du,lt_of_le_of_lt l lu⟩)
    exact Prod.ext (by omega) (by omega)
  · rintro ⟨z,hz,hd,hl⟩
    exact ⟨z,(Finset.mem_filter.mp hz).1,hd,hl⟩
