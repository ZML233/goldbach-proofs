import Mathlib
open Filter

namespace OrbitAverages

theorem extendLimit {ι : Type*} (p : Filter ι) [p.NeBot] :
    ∃ L : (ι → ℝ) →ₗ[ℝ] ℝ,
      (∀ f x, Tendsto f p (nhds x) → L f = x) ∧
      (∀ f a b, (∀ᶠ i in p, a ≤ f i ∧ f i ≤ b) → a ≤ L f ∧ L f ≤ b) := by
  let U := Ultrafilter.of p
  let l := (U : Filter ι)
  let S : Submodule ℝ (ι → ℝ) := ⟨⟨⟨{f | ∃ x, Tendsto f l (nhds x)}, by
    rintro f g ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨_,hx.add hy⟩⟩, ⟨0,tendsto_const_nhds⟩⟩, by
    rintro a f ⟨x,hx⟩
    exact ⟨_,hx.const_mul a⟩⟩
  have h (f : S) : Tendsto f.val l (nhds (limUnder l f.val)) := by
    obtain ⟨x,hx⟩ := f.property
    rwa [hx.limUnder_eq]
  let L : S →ₗ[ℝ] ℝ := {
    toFun := fun f => limUnder l f.val
    map_add' := fun f g => ((h f).add (h g)).limUnder_eq
    map_smul' := fun a f => ((h f).const_mul a).limUnder_eq }
  obtain ⟨m, hm⟩ := L.exists_extend
  have hm' (f x) (hx : Tendsto f l (nhds x)) : m f = x :=
    (DFunLike.congr_fun hm (⟨f,x,hx⟩ : S)).trans hx.limUnder_eq
  refine ⟨m,fun f x hx => hm' f x (hx.mono_left (Ultrafilter.of_le p)),?_⟩
  intro f a b hab
  have hmem : Set.Icc a b ∈ U.map f := hab.filter_mono (Ultrafilter.of_le p)
  obtain ⟨x,hx,hfx⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hmem
  rwa [hm' f x hfx]

variable {I : Type*} [AddCommMonoid I]

def Stable (s : Finset I) (m : (I → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  (∀ f a b, (∀ i, a ≤ f i ∧ f i ≤ b) → a ≤ m f ∧ m f ≤ b) ∧
  ∀ f a b, (∀ i, a ≤ f i ∧ f i ≤ b) → ∀ j ∈ s, m (fun i => f (i+j)) = m f

theorem finiteMeans {I : Type*} [AddCommMonoid I] (s : Finset I) :
    ∃ m, Stable s m := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨LinearMap.proj (0 : I), fun _ _ _ h => h 0, by simp⟩
  | @insert u s _ ih =>
    obtain ⟨m, hmb, hmi⟩ := ih
    obtain ⟨L,hL,hB⟩ := extendLimit (atTop : Filter ℕ)
    let A : (I → ℝ) →ₗ[ℝ] (ℕ → ℝ) := {
      toFun := fun f n => (∑ k ∈ Finset.range n, m (fun i => f (i + k • u))) / n
      map_add' := by
        intro f g
        funext n
        change (∑ k ∈ Finset.range n,
          m ((fun i => f (i + k • u)) + (fun i => g (i + k • u)))) / _ = _
        simp [map_add,Finset.sum_add_distrib,add_div]
      map_smul' := by
        intro c f
        funext n
        change (∑ k ∈ Finset.range n, m (c • (fun i => f (i + k • u)))) / _ = _
        simp [map_smul, ← Finset.mul_sum, mul_div_assoc] }
    refine ⟨L.comp A,?_,?_⟩
    · intro f a b hf
      apply hB
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      have hn' : 0 < (n : ℝ) := by positivity
      have h (k : ℕ) := hmb (fun i => f (i + k • u)) a b (fun _ => hf _)
      change a ≤ (∑ k ∈ Finset.range n, m (fun i => f (i + k • u))) / n ∧ _ / (n:ℝ) ≤ b
      rw [le_div_iff₀ hn', div_le_iff₀ hn']
      constructor
      · simpa [mul_comm] using Finset.sum_le_sum (s := Finset.range n) (fun k _ => (h k).1)
      · simpa [mul_comm] using Finset.sum_le_sum (s := Finset.range n) (fun k _ => (h k).2)
    · intro f a b hf j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simp only [LinearMap.comp_apply]
        apply sub_eq_zero.mp
        rw [← map_sub]
        apply hL
        let t (k : ℕ) := m (fun i => f (i + k • j))
        have ht (k : ℕ) : a ≤ t k ∧ t k ≤ b := hmb _ a b (fun _ => hf _)
        have e (n : ℕ) : (A (fun i => f (i+j)) - A f) n = (t n - t 0) / n := by
          change (∑ k ∈ Finset.range n, m (fun i => f (i + k • j + j))) / (n:ℝ) -
            (∑ k ∈ Finset.range n, t k) / n = _
          rw [← sub_div, ← Finset.sum_sub_distrib, ← Finset.sum_range_sub]
          simp [t,succ_nsmul,add_assoc]
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
          ((tendsto_const_nhds (x := a-b)).div_atTop tendsto_natCast_atTop_atTop)
          ((tendsto_const_nhds (x := b-a)).div_atTop tendsto_natCast_atTop_atTop)
        · exact Eventually.of_forall fun n => by
            rw [e]
            exact div_le_div_of_nonneg_right (sub_le_sub (ht n).1 (ht 0).2) (by positivity)
        · exact Eventually.of_forall fun n => by
            rw [e]
            exact div_le_div_of_nonneg_right (sub_le_sub (ht n).2 (ht 0).1) (by positivity)
      · have e : A (fun i => f (i+j)) = A f := by
          funext n
          change (∑ k ∈ Finset.range n, m (fun i => f (i + k • u + j))) / (n:ℝ) =
            (∑ k ∈ Finset.range n, m (fun i => f (i + k • u))) / n
          congr 1
          apply Finset.sum_congr rfl
          intro k _
          simpa only [add_right_comm _ j (k • u)] using
            hmi (fun i => f (i + k • u)) a b (fun _ => hf _) j hj
        exact congrArg L e

end OrbitAverages

open OrbitAverages

theorem Conjectures.Bsd.ClosureMeanInvariant : (by classical exact ∀ (I : Type*) [AddCommMonoid I], ∃ avg : (I → ℝ) → ℝ, (∀ c : ℝ, avg (fun _ : I => c) = c) ∧ (∀ f g : I → ℝ, avg (fun i : I => f i + g i) = avg f + avg g) ∧ (∀ (c : ℝ) (f : I → ℝ), avg (fun i : I => c * f i) = c * avg f) ∧ (∀ f g : I → ℝ, (∃ C : ℝ, ∀ i : I, |f i| ≤ C) → (∃ C : ℝ, ∀ i : I, |g i| ≤ C) → (∀ i : I, f i ≤ g i) → avg f ≤ avg g) ∧ (∀ f : I → ℝ, (∃ C : ℝ, ∀ i : I, |f i| ≤ C) → ∀ a : I, avg (fun i : I => f (i + a)) = avg f)) := by
  intro I _
  classical
  choose m hm using (finiteMeans (I := I))
  obtain ⟨L,hL,hB⟩ := extendLimit (atTop : Filter (Finset I))
  let A : (I → ℝ) →ₗ[ℝ] (Finset I → ℝ) := {
    toFun := fun f s => m s f
    map_add' := by intro x y; ext s; simp
    map_smul' := by intro c x; ext s; simp }
  let M := L.comp A
  have hb (f : I → ℝ) a b (h : ∀ i, a ≤ f i ∧ f i ≤ b) : a ≤ M f ∧ M f ≤ b :=
    hB _ a b (Eventually.of_forall fun s => (hm s).1 f a b h)
  refine ⟨M,?_, fun f g => map_add M f g, fun c f => map_smul M c f, ?_, ?_⟩
  · intro c
    exact le_antisymm (hb _ c c (fun _ => ⟨le_rfl,le_rfl⟩)).2
      (hb _ c c (fun _ => ⟨le_rfl,le_rfl⟩)).1
  · rintro f g ⟨C,hC⟩ ⟨D,hD⟩ h
    apply sub_nonneg.mp
    rw [← map_sub]
    apply (hb _ 0 (D - -C) ?_).1
    intro i
    exact ⟨sub_nonneg.mpr (h i), sub_le_sub (abs_le.mp (hD i)).2 (abs_le.mp (hC i)).1⟩
  · rintro f ⟨C,hC⟩ j
    apply sub_eq_zero.mp
    change L (A (fun i => f (i+j))) - L (A f) = 0
    rw [← map_sub]
    apply hL
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({j} : Finset I)] with s hs
    exact (sub_eq_zero.mpr ((hm s).2 f (-C) C (fun i => abs_le.mp (hC i))
      j (hs (Finset.mem_singleton_self j)))).symm
