import Conjectures.Cuts.Refuteb9d3712d1fb0e6fc56af0e00.Reflection
import Conjectures.Cuts.Refuteb9d3712d1fb0e6fc56af0e00.Locality

/-!
SPDX-License-Identifier: Apache-2.0

Realizing a basic neighborhood on the varying ranks. We choose a common
Kronecker bound before making the chain. The colors themselves can depend
on the lower tuple. This covers multiple prescribed bits on a single rank.
-/

open Set Order

namespace Refute336HL
noncomputable section

def Pattern (x : TsabanPt) (F : Finset TsabanPt) (β : Ω) (j : ℕ) : Prop :=
  ∀ y ∈ F, rank y = β → (y.val ∈ B β j ↔ memS y x)

theorem pattern_exists (x : TsabanPt) (F : Finset TsabanPt) (β : Ω) :
    ∃ j, Pattern x F β j := by
  classical
  let G := (F.filter (fun y => rank y = β)).image TsabanPt.val
  have hG : ∀ z ∈ G, z ∈ ZBelow β := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    rw [← (Finset.mem_filter.mp hy).2]
    exact layer_subset_ZBelow _ (mem_layer_rank y)
  obtain ⟨j, hj⟩ := exists_B_sep G hG (fun z => ∃ a, a.val = z ∧ memS a x)
  refine ⟨j, fun y hy he => ?_⟩
  rw [hj y.val (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, he⟩, rfl⟩)]
  exact ⟨fun ⟨a, ha, h⟩ => TsabanPt.ext_val ha ▸ h, fun h => ⟨y, rfl, h⟩⟩

/-- A uniform bound on the number of rotations needed at an individual tuple. -/
def Hits {k : ℕ} (r : Fin k → Ω) (t : Fin k → ℕ) (n : ℕ) : Prop :=
  ∀ u : Fin k → UnitAddCircle, ∃ m ≤ n,
    ∀ i, arcIdx (u i + m • zMoore (r i)) = t i

theorem hits_of_chain {k n : ℕ} {r : Fin k → Ω} {t : Fin k → ℕ} (hk : Hits r t n)
    (b : Fin (n+1) → Ω)
    (h : ∀ i m, oscMoore (r i) (b m) = oscMoore (r i) (b 0) + (m : ℕ)) :
    ∃ m, ∀ i, mooreColor (r i) (b m) = t i := by
  obtain ⟨m, hm, hm'⟩ := hk (fun i => oscMoore (r i) (b 0) • zMoore (r i))
  refine ⟨⟨m, Nat.lt_succ_of_le hm⟩, fun i => ?_⟩
  rw [mooreColor, h, add_smul]
  exact hm' i

/-- An earlier tuple can be matched at a later point when all its ranks are
free to grow. The tests applied at the final reflection depend on the finitely
many upper points supplied by the oscillation lemma. -/
theorem hit_tuple {k n : ℕ} (S : Set Ω) (x : Ω → TsabanPt) (F : Ω → Finset TsabanPt)
    (r : Ω → Fin k → Ω) (t : Ω → Fin k → ℕ)
    (hx : ∀ μ, ∃ η ∈ S, μ < η ∧ μ < rank (x η))
    (hr : ∀ μ, ∃ ξ ∈ S, ∀ i, μ < r ξ i)
    (hf : ∀ ξ ∈ S, ∀ y ∈ F ξ, ∃ i, rank y = r ξ i)
    (ht : ∀ ξ ∈ S, ∀ i, Pattern (x ξ) (F ξ) (r ξ i) (t ξ i))
    (hk : ∀ ξ ∈ S, Hits (r ξ) (t ξ) n) :
    ∃ ξ ∈ S, ∃ η ∈ S, ξ < η ∧ ∀ y ∈ F ξ, (memS y (x η) ↔ memS y (x ξ)) := by
  classical
  choose γ hγ using fun ξ => exists_controls (x ξ)
  choose p hp hpidx hprank using hx
  let g := fun μ => γ (p μ)
  let A := r '' S
  let C := range g
  have hA (μ) : ∃ a ∈ A, ∀ i, μ < a i := by
    obtain ⟨ξ, hξ, hξr⟩ := hr μ
    exact ⟨r ξ, ⟨ξ, hξ, rfl⟩, hξr⟩
  have hC (μ) : ∃ b ∈ C, μ < b :=
    ⟨g μ, mem_range_self _, (hprank μ).trans_le (hγ _).1⟩
  let test := fun ν (K : Fin (n + 1) → Finset ℕ) ξ => ∀ m, CoveredBy ν (K m) (F ξ)
  obtain ⟨H, hc, hH⟩ := reflect_tests S r test
  obtain ⟨δ, hδ, hclosed, heq, hgt⟩ := common_limit A C
    (F := H ⊔ (fun μ => {g μ})) (fun μ => (hc μ).union (countable_singleton _))
  obtain ⟨_, ⟨ζ, hζ, rfl⟩, hz, b, hb, θ, hθ, hosc⟩ :=
    uniform_chain A C hA hC δ hδ heq hgt n
  have hupper (m : Fin (n + 1)) :
      ∃ η ∈ S, δ < η ∧ δ < rank (x η) ∧ γ η = b m := by
    obtain ⟨μ, hμ⟩ := (hb m).1
    have hδμ : δ ≤ μ := by
      by_contra! hlt
      exact ((closedUnder_union.mp hclosed).2 μ hlt (g μ) rfl).not_ge
        (hμ.symm ▸ (hb m).2)
    exact ⟨p μ, hp μ, hδμ.trans_lt (hpidx μ), hδμ.trans_lt (hprank μ), hμ⟩
  choose η hη hηidx hηrank hηb using hupper
  have hzF (a) (ha : a ∈ F ζ) : δ ≤ rank a := by
    obtain ⟨i, hi⟩ := hf ζ hζ a ha
    exact hi.symm ▸ hz i
  obtain ⟨ν, hν, hθν, K, hK, hread⟩ := simultaneous_tests hδ hθ (fun m => x (η m)) b
    (fun m => (hηb m) ▸ hγ (η m)) hηrank (F ζ) hzF
  obtain ⟨ξ, hξ, hξδ, hξr, hξK, hag⟩ :=
    hH δ (closedUnder_union.mp hclosed).1 ν hν K ζ hζ hz hK
  have hcol := hosc (r ξ) (fun i => ⟨hθν.trans (hξr i).1, (hξr i).2⟩)
    (fun i α hα => hag i α (hα.trans hθν))
  obtain ⟨m, hm⟩ := hits_of_chain (hk ξ hξ) b hcol
  refine ⟨ξ, hξ, η m, hη m, hξδ.trans (hηidx m), fun y hy => ?_⟩
  obtain ⟨i, hi⟩ := hf ξ hξ y hy
  have hrank : ν < rank y ∧ rank y < δ := hi.symm ▸ hξr i
  have hy' := hread m y hrank.1 hrank.2 (hξK m y hy)
  unfold ReadsColor at hy'
  rw [hy', hi, hm i]
  exact ht ξ hξ i y hy hi

end
end Refute336HL
