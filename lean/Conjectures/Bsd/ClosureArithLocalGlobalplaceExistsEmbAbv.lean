import Mathlib
namespace Place
variable {p : ℕ} [Fact p.Prime]

theorem ratAbs {K : Type} [Field K] [CharZero K] (w : AbsoluteValue K ℝ)
    (h : IsNonarchimedean w) (hp : w p = (p : ℝ)⁻¹) :
    ∀ q : ℚ, w q = ‖(q : Padic p)‖ := by
  have prime := Fact.out (p := p.Prime)
  have hp' : w p < 1 := by rw [hp,← Padic.norm_p]; exact Padic.norm_p_lt_one
  have hi (x : ℤ) : w (x : K) ≤ 1 :=
    h.apply_intCast_le_one (by simp) (map_one w) (fun y => by simp)
  have hn (n : ℕ) : w (n : K) = ‖(n : Padic p)‖ := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n = 0
      · simp [hn]
      by_cases hd : p ∣ n
      · have hl := Nat.div_lt_self (Nat.pos_of_ne_zero hn) prime.one_lt
        have e := Nat.mul_div_cancel' hd
        calc
          _ = w ((p : K) * ((n / p : ℕ) : K)) := by rw [← Nat.cast_mul,e]
          _ = ‖(p : Padic p) * ((n/p : ℕ) : Padic p)‖ := by
            rw [map_mul,norm_mul,ih _ hl,hp,Padic.norm_p]
          _ = _ := by rw [← Nat.cast_mul,e]
      have hc := prime.coprime_iff_not_dvd.mpr hd
      rw [Padic.norm_natCast_eq_one_iff.mpr hc]
      refine le_antisymm (h.apply_natCast_le_one (by simp) (map_one w)) ?_
      obtain ⟨u,v,hb⟩ := hc.isCoprime
      have e : (u : K)*p + (v : K)*n = 1 := by exact_mod_cast hb
      have bnd := h ((u : K)*p) ((v : K)*n)
      rw [e,map_one,map_mul,map_mul] at bnd
      have hu : w (u : K) * w p < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_left (w.nonneg _) (hi u)) hp'
      exact ((le_max_iff.mp bnd).resolve_left (not_le.mpr hu)).trans
        (mul_le_of_le_one_left (w.nonneg _) (hi v))
  have hz (n : ℤ) : w (n : K) = ‖(n : Padic p)‖ := by
    obtain ⟨a,rfl | rfl⟩ := Int.eq_nat_or_neg n <;> simp [hn]
  intro q
  rw [Rat.cast_def, Rat.cast_def, map_div₀, norm_div, hz, hn]

theorem completeLift {E : Type} [NormedField E] [CharZero E] [CompleteSpace E]
    (h : ∀ q : ℚ, ‖(q:E)‖ = ‖(q:Padic p)‖) :
    ∃ j : Padic p →+* E, ∀ z : Padic p, ‖j z‖ = ‖z‖ := by
  let F := (Rat.castHom E).comp (WithVal.equiv (Rat.padicValuation p)).toRingHom
  let i := (Rat.castHom (Padic p)).comp (WithVal.equiv (Rat.padicValuation p)).toRingHom
  have hi : IsUniformInducing i := Padic.isUniformInducing_cast_withVal
  have hd : DenseRange i := Padic.isDenseInducing_cast_withVal.dense
  have he (x y : WithVal (Rat.padicValuation p)) : dist (F x) (F y) = dist (i x) (i y) := by
    rw [dist_eq_norm_sub,dist_eq_norm_sub,← map_sub,← map_sub]
    exact h (WithVal.equiv (Rat.padicValuation p) (x-y))
  have hf : UniformContinuous F := by
    apply uniformContinuous_def.mpr
    intro s hs
    obtain ⟨ε,hε,hs'⟩ := Metric.mem_uniformity_dist.mp hs
    refine Filter.mem_of_superset (uniformContinuous_def.mp hi.uniformContinuous _
      (Metric.dist_mem_uniformity hε)) ?_
    rintro ⟨x,y⟩ hxy
    apply hs'
    exact (he x y).trans_lt hxy
  let j := IsDenseInducing.extendRingHom hi hd hf
  have hj : Continuous j := (uniformContinuous_uniformly_extend hi hd hf).continuous
  refine ⟨j,?_⟩
  intro z
  induction z using isClosed_property (Padic.denseRange_ratCast p)
  · exact isClosed_eq hj.norm continuous_norm
  · rename_i q
    rw [map_ratCast]
    exact h q

private lemma embedNorm {L : Type} [NormedField L] [NormedAlgebra (Padic p) L]
    [Algebra.IsAlgebraic (Padic p) L] (φ : L →ₐ[Padic p] PadicAlgCl p) (x : L) :
    ‖x‖ = ‖φ x‖ := by
  rw [NormedAlgebra.norm_eq_spectralNorm (Padic p) x,← PadicAlgCl.spectralNorm_eq]
  unfold spectralNorm
  rw [minpoly.algHom_eq φ φ.injective]

theorem restrictLift {E K : Type} [NormedField E] [CharZero E] [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] (j : Padic p →+* E) (hj : ∀ z, ‖j z‖ = ‖z‖)
    (i : K →+* E) : ∃ ι : K →+* PadicAlgCl p, ∀ x, ‖i x‖ = ‖ι x‖ := by
  let _ : Algebra (Padic p) E := j.toAlgebra
  let _ : NormedAlgebra (Padic p) E := {
    toAlgebra := j.toAlgebra
    norm_smul_le := by
      intro u x
      change ‖j u * x‖ ≤ ‖u‖ * ‖x‖
      rw [norm_mul,hj] }
  let L := algebraicClosure (Padic p) E
  have hm (x : K) : i x ∈ L := by
    apply mem_algebraicClosure_iff.mpr
    apply IsAlgebraic.extendScalars (algebraMap ℚ (Padic p)).injective
    exact mem_algebraicClosure_iff.mp ((map_mem_algebraicClosure_iff i.toRatAlgHom).mpr
      (mem_algebraicClosure_iff.mpr (Algebra.IsAlgebraic.isAlgebraic x)))
  let ρ : K →+* L := {
    toFun := fun x => ⟨i x,hm x⟩
    map_one' := Subtype.ext i.map_one
    map_zero' := Subtype.ext i.map_zero
    map_mul' := fun x y => Subtype.ext (i.map_mul x y)
    map_add' := fun x y => Subtype.ext (i.map_add x y) }
  let φ : L →ₐ[Padic p] PadicAlgCl p := IsAlgClosed.lift
  exact ⟨φ.toRingHom.comp ρ, fun x => embedNorm φ (ρ x)⟩

theorem full {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (w : AbsoluteValue K ℝ) (h : IsNonarchimedean w) (hp : w p = (p : ℝ)⁻¹) :
    ∃ ι : K →+* PadicAlgCl p, ∀ x, w x = ‖ι x‖ := by
  let _ := w.toNormedField
  let i : K →+* UniformSpace.Completion K := UniformSpace.Completion.coeRingHom
  let _ : CharZero (UniformSpace.Completion K) := ⟨by
    intro m n he
    apply (Nat.cast_injective (R := K))
    apply i.injective
    simpa only [map_natCast] using he⟩
  have hi (x : K) : ‖i x‖ = w x := UniformSpace.Completion.norm_coe x
  have hr (q : ℚ) : ‖(q : UniformSpace.Completion K)‖ = ‖(q : Padic p)‖ := by
    rw [← map_ratCast i,hi,ratAbs w h hp]
  obtain ⟨j,hj⟩ := completeLift hr
  obtain ⟨ι,hι⟩ := restrictLift j hj i
  exact ⟨ι,fun x => (hi x).symm.trans (hι x)⟩

end Place


theorem Conjectures.Bsd.ClosureArithLocalGlobalplaceExistsEmbAbv : (by classical exact ∀ {p : ℕ} [Fact p.Prime] {w : AbsoluteValue (algebraicClosure ℚ ℂ) ℝ}, IsNonarchimedean w → w p = (p : ℝ)⁻¹ → ∃ ι : (algebraicClosure ℚ ℂ) →+* PadicAlgCl p, ∀ x, w x = ‖ι x‖) := by
  intro p hp w h he
  exact Place.full w h he
