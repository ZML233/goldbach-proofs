import Mathlib
namespace InterRadius
open Polynomial Set
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

omit [IsUltrametricDist K] in
theorem normBetween (e : ℂ ≃+* K) (a b : ℝ) (ha : 0 < a) (hb : a < b) :
    ∃ z : ℂ, a < ‖e z‖ ∧ ‖e z‖ < b := by
  obtain ⟨u,hu,hu'⟩ := NormedField.exists_norm_lt_one K
  have hb' : 0 < b := ha.trans hb
  have hr : a/b < 1 := (div_lt_one hb').mpr hb
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hu hr
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by
    intro h
    rw [h,pow_zero] at hn
    exact (lt_irrefl _ (hn.trans hu')))
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (e.symm u) hn0
  have he : ‖e z‖ ^ n = ‖u‖ := by rw [← norm_pow,← map_pow,hz,e.apply_symm_apply]
  have hlo : a/b < ‖e z‖ := by
    by_contra! h
    have hx := pow_le_pow_left₀ (norm_nonneg _) h n
    rw [he] at hx
    exact hn.not_ge hx
  have hhi : ‖e z‖ < 1 := by
    by_contra! h
    have hx := one_le_pow₀ (n := n) h
    rw [he] at hx
    exact hu'.not_ge hx
  obtain ⟨m,hm⟩ := exists_zpow_btwn_of_lt_mul ((div_lt_iff₀' hb').mp hlo)
    hb' ((div_pos ha hb').trans hlo) hhi
  exact ⟨z^m, by rwa [map_zpow₀,norm_zpow]⟩

theorem envelope (e : ℂ ≃+* K) (P : Polynomial ℂ) (x : ℂ) :
    ∃ (f : ℝ → ℝ) (s : Finset ℝ), Continuous f ∧ f 0 = ‖e (P.eval x)‖ ∧
      (∀ t, ‖e (P.eval t)‖ ≤ f ‖e (t-x)‖) ∧
      ∀ t, ‖e (t-x)‖ ∉ s → ‖e (P.eval t)‖ = f ‖e (t-x)‖ := by
  classical
  have aux (A : Multiset ℂ) :
      ∃ (f : ℝ → ℝ) (s : Finset ℝ), Continuous f ∧
        f 0 = ‖e ((A.map (x - ·)).prod)‖ ∧
        (∀ t, ‖e ((A.map (t - ·)).prod)‖ ≤ f ‖e (t-x)‖) ∧
        ∀ t, ‖e (t-x)‖ ∉ s → ‖e ((A.map (t - ·)).prod)‖ = f ‖e (t-x)‖ := by
    induction A using Multiset.induction_on with
    | empty => exact ⟨fun _ => 1, ∅, continuous_const, by simp⟩
    | cons a A ih =>
      obtain ⟨f,s,hc,h0,hu,he⟩ := ih
      refine ⟨fun r => max r ‖e (x-a)‖ * f r, insert ‖e (x-a)‖ s,
        (continuous_id.max continuous_const).mul hc, ?_, ?_, ?_⟩
      · simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, norm_mul,
          max_eq_right (norm_nonneg _), h0]
      · intro t
        have ht : ‖e (t-a)‖ ≤ max ‖e (t-x)‖ ‖e (x-a)‖ := by
          rw [← sub_add_sub_cancel t x a, map_add]
          exact IsUltrametricDist.norm_add_le_max _ _
        rw [Multiset.map_cons, Multiset.prod_cons, map_mul, norm_mul]
        exact mul_le_mul ht (hu t) (norm_nonneg _) (le_max_of_le_left (norm_nonneg _))
      · intro t h
        rw [Finset.mem_insert, not_or] at h
        rw [Multiset.map_cons, Multiset.prod_cons, map_mul, norm_mul, he t h.2,
          ← sub_add_sub_cancel t x a, map_add, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.1]
  obtain ⟨f,s,hc,h0,hu,he⟩ := aux P.roots
  have eval (t : ℂ) : ‖e (P.eval t)‖ = ‖e P.leadingCoeff‖ * ‖e ((P.roots.map (t - ·)).prod)‖ := by
    rw [(IsAlgClosed.splits P).eval_eq_prod_roots, map_mul, norm_mul]
  refine ⟨fun r => ‖e P.leadingCoeff‖ * f r,s,continuous_const.mul hc,?_,?_,?_⟩
  · simp only [eval, h0]
  · intro t
    rw [eval]
    exact mul_le_mul_of_nonneg_left (hu t) (norm_nonneg _)
  · intro t h
    rw [eval, he t h]

end InterRadius


theorem Conjectures.Bsd.ClosureSup3miscRamUltrametricIntermediate : (by classical exact ∀ {p : Nat.Primes} [Fact p.val.Prime] (e : ℂ ≃+* PadicComplex p.val) {ι : Type*} [Finite ι] (P : ι → Polynomial ℂ) {x y : ℂ} {r s : ℝ}, 0 ≤ r → r < s → (∀ i, (P i).eval x = 0) → (∃ i, s < ‖e ((P i).eval y)‖) → ∃ t, ‖e (t - x)‖ < ‖e (y - x)‖ ∧ (∀ i, ‖e ((P i).eval t)‖ ≤ s) ∧ ∃ i, r < ‖e ((P i).eval t)‖) := by

  classical
  intro p _ e ι _ P x y r s hr hrs hx hy
  obtain ⟨j,hj⟩ := hy
  let _ := Fintype.ofFinite ι
  have hne : (Finset.univ : Finset ι).Nonempty := ⟨j,Finset.mem_univ _⟩
  choose f S hc hz hb he using fun i => InterRadius.envelope e (P i) x
  let F : ℝ → ℝ := Finset.univ.sup' hne f
  have hF : Continuous F := Continuous.finset_sup' hne (fun i _ => hc i)
  have le (i : ι) (u : ℝ) : f i u ≤ F u := Finset.le_sup' f (Finset.mem_univ i) u
  have low : F 0 ≤ 0 := by
    unfold F
    rw [Finset.sup'_apply]
    exact Finset.sup'_le _ _ (fun i _ => by simp [hz,hx])
  let R := ‖e (y-x)‖
  have high : s < F R := hj.trans_le ((hb j y).trans (le j R))
  let bad := Finset.univ.biUnion S
  obtain ⟨b,⟨hl,hu⟩,hn⟩ := (Set.Ioo_infinite hrs).exists_notMem_finset (bad.image F)
  obtain ⟨a,⟨ha,ha'⟩,eq⟩ := intermediate_value_Icc (show 0 ≤ R from norm_nonneg _)
    hF.continuousOn (Set.mem_Icc.mpr ⟨low.trans (hr.trans hl.le),hu.le.trans high.le⟩)
  have ha0 : 0 < a := ha.lt_of_ne (by intro h; rw [← h] at eq; linarith)
  have haR : a < R := ha'.lt_of_ne (by intro h; rw [h] at eq; linarith)
  have haB : a ∈ (↑bad : Set ℝ)ᶜ := fun h => hn (Finset.mem_image.mpr ⟨a,h,eq⟩)
  have oo := (isOpen_Ioo.inter (bad.finite_toSet.isClosed.isOpen_compl.inter
    (isOpen_Ioo.preimage hF))).mem_nhds
    (show a ∈ Set.Ioo (0:ℝ) R ∩ ((↑bad : Set ℝ)ᶜ ∩ F ⁻¹' Set.Ioo r s) from
      ⟨⟨ha0,haR⟩,haB,by simpa [eq] using And.intro hl hu⟩)
  obtain ⟨l,u,⟨_,hau⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp oo
  obtain ⟨z,haZ,hZu⟩ := InterRadius.normBetween e a u ha0 hau
  have zmem := sub (show ‖e z‖ ∈ Set.Ioo l u from ⟨by linarith,hZu⟩)
  have zF : F ‖e z‖ ∈ Set.Ioo r s := zmem.2.2
  have shift : z+x-x=z := add_sub_cancel_right z x
  refine ⟨z+x,by rw [shift]; exact zmem.1.2,?_,?_⟩
  · intro i
    apply (hb i _).trans
    rw [shift]
    exact (le _ _).trans zF.2.le
  · obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' hne (fun i => f i ‖e z‖)
    have h : F ‖e z‖ = f i ‖e z‖ := (Finset.sup'_apply hne f _).trans hi
    refine ⟨i,?_⟩
    rw [he i _ (by
      rw [shift]
      exact fun hh => zmem.2.1 (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hh⟩)),
      shift, ← h]
    exact zF.1
