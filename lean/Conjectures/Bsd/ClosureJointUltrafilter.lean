import Mathlib

open Filter in
theorem Conjectures.Bsd.ClosureJointUltrafilter : (by classical exact ∀ {ι : Type*} [Countable ι] (u : ι → Ultrafilter ℕ), ∃ v : Ultrafilter ℕ, (v : Filter ℕ) ≤ Filter.atTop ∧ ∀ i, ∃ r : ℕ → ℕ, v.map r = u i) := by
  intro ι _ u
  classical
  let p := Filter.pi fun i => (u i : Filter ℕ)
  let a (v : ι →₀ ℕ) := (v : ι → ℕ)
  let q := comap a p
  haveI : q.NeBot := by
    apply comap_neBot_iff.mpr
    intro s hs
    obtain ⟨I,t,ht,hsub⟩ := mem_pi'.mp hs
    choose x hx using fun i => nonempty_of_mem (ht i)
    refine ⟨Finsupp.indicator I (fun i _ => x i), hsub ?_⟩
    intro i hi
    simpa [a, Finsupp.indicator_of_mem (show i ∈ I from hi)] using hx i
  let W := Ultrafilter.of ((atTop : Filter ℕ) ×ˢ q)
  obtain ⟨c,hc⟩ := Countable.exists_injective_nat (ι →₀ ℕ)
  let e (v : ℕ × (ι →₀ ℕ)) := Nat.pair v.1 (c v.2)
  refine ⟨W.map e, ?_, fun i => ⟨fun n => Function.invFun c n.unpair.2 i, ?_⟩⟩
  · rw [Ultrafilter.coe_map]
    change Tendsto e (W : Filter _) atTop
    exact tendsto_atTop_mono (fun v => Nat.left_le_pair v.1 (c v.2))
      (tendsto_fst.mono_left (Ultrafilter.of_le _))
  · rw [Ultrafilter.map_map]
    have he : ((fun n : ℕ => Function.invFun c n.unpair.2 i) ∘ e) =
        fun v => a v.2 i := by
      funext v
      simp [e, a, Function.leftInverse_invFun hc _]
    rw [he]
    apply Ultrafilter.eq_of_le
    rw [Ultrafilter.coe_map]
    have ht : Tendsto a q p := tendsto_comap
    exact (tendsto_pi.mp ht i).comp (tendsto_snd.mono_left (Ultrafilter.of_le _))
