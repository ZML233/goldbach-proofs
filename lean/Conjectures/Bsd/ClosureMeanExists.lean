import Mathlib

theorem Conjectures.Bsd.ClosureMeanExists : (by classical exact ∀ (I : Type*) (Test : (I → ℝ) → Prop), Test (0 : I → ℝ) → (∀ f g : I → ℝ, Test f → Test g → Test (f + g)) → (∀ f : I → ℝ, Test f → ∀ b : ℝ, (∀ i : I, f i ≤ b) → 0 ≤ b) → ∃ avg : (I → ℝ) → ℝ, (∀ c : ℝ, avg (fun _ : I => c) = c) ∧ (∀ f g : I → ℝ, avg (fun i : I => f i + g i) = avg f + avg g) ∧ (∀ (c : ℝ) (f : I → ℝ), avg (fun i : I => c * f i) = c * avg f) ∧ (∀ f g : I → ℝ, (∃ C : ℝ, ∀ i : I, |f i| ≤ C) → (∃ C : ℝ, ∀ i : I, |g i| ≤ C) → (∀ i : I, f i ≤ g i) → avg f ≤ avg g) ∧ (∀ f : I → ℝ, Test f → (∃ C : ℝ, ∀ i : I, |f i| ≤ C) → 0 ≤ avg f)) := by
  classical
  intro I Test hz hadd hbound
  letI : TopologicalSpace I := ⊥
  letI : DiscreteTopology I := ⟨rfl⟩
  let E := BoundedContinuousFunction I ℝ
  let U : E →ₗ[ℝ] (I → ℝ) :=
    { toFun := fun f => f
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective U := by
    intro f g h
    exact DFunLike.ext _ _ (congrFun h)
  obtain ⟨p,hp⟩ := U.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have left (f : E) : p (U f) = f := DFunLike.congr_fun hp f
  have bounded {f : I → ℝ} (h : ∃ C, ∀ i, |f i| ≤ C) : U (p f) = f := by
    obtain ⟨C,hC⟩ := h
    let g : E := BoundedContinuousFunction.mkOfBound
      ⟨f,continuous_of_discreteTopology⟩ (C+C) fun x y => by
        change dist (f x) (f y) ≤ C+C
        rw [Real.dist_eq]
        exact (abs_sub _ _).trans (add_le_add (hC x) (hC y))
    change U (p (U g)) = U g
    rw [left]
  let T : AddSubmonoid (I → ℝ) := ⟨⟨{f | Test f},fun hf hg => hadd _ _ hf hg⟩,hz⟩
  let S := {f : E | ∃ n : ℕ, 0 < n ∧ ∃ g ∈ T, ∀ i, g i ≤ n*(f i)}
  have basic (f : E) (g : I → ℝ) (hg : Test g) (hle : ∀ i, g i ≤ f i) : f ∈ S :=
    ⟨1,by decide,g,hg,by simpa⟩
  have add {f g : E} (hf : f ∈ S) (hg : g ∈ S) : f+g ∈ S := by
    obtain ⟨n,hn,z,hz,hz'⟩ := hf
    obtain ⟨m,hm,w,hw,hw'⟩ := hg
    refine ⟨m*n,by positivity, m • z + n • w, T.add_mem (T.nsmul_mem hz m) (T.nsmul_mem hw n),?_⟩
    intro i
    change (m • (z i)) + (n • (w i)) ≤ (↑(m*n) : ℝ) * (f i + g i)
    rw [nsmul_eq_mul,nsmul_eq_mul,Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_left (hz' i) (Nat.cast_nonneg m : 0 ≤ (m:ℝ)),
      mul_le_mul_of_nonneg_left (hw' i) (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
  have zer : (0:E) ∈ S := basic 0 0 hz fun _ => le_rfl
  let A : AddSubmonoid E := ⟨⟨S,fun hf hg => add hf hg⟩,zer⟩
  have rat {f : E} (hf : f ∈ S) (q : ℚ) : |(q:ℝ)| • f ∈ S := by
    obtain ⟨n,hn,z,hz,h⟩ := hf
    have hd := q.den_pos
    refine ⟨q.den*n,by positivity,q.num.natAbs • z,T.nsmul_mem hz _,?_⟩
    intro i
    change q.num.natAbs • z i ≤ (↑(q.den*n) : ℝ) * (|(q:ℝ)| * f i)
    rw [nsmul_eq_mul,Nat.cast_mul]
    have he : (q.num.natAbs:ℝ) = |(q:ℝ)| * q.den := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,Rat.cast_def,abs_div,
        abs_of_pos (show 0 < (q.den : ℝ) by positivity)]
      field_simp
    have h' := mul_le_mul_of_nonneg_left (h i) (Nat.cast_nonneg q.num.natAbs : 0 ≤ (q.num.natAbs:ℝ))
    rw [he] at h' ⊢
    linarith only [h']
  have smul {f : E} (hf : f ∈ S) (r : ℝ) : |r| • f ∈ closure S :=
    (Rat.denseRange_cast (𝕜 := ℝ)).induction_on (p := fun s => |s| • f ∈ closure S) r
      (isClosed_closure.preimage (continuous_abs.smul continuous_const))
      (fun q => subset_closure (rat hf q))
  let K : PointedCone ℝ E := ⟨A.topologicalClosure,by
    rintro ⟨r,hr⟩ f hf
    change r • f ∈ closure S
    apply closure_minimal (s:=S) (t:=(fun g => r • g) ⁻¹' closure S) _
      (isClosed_closure.preimage (continuous_id.const_smul r)) hf
    intro g hg
    change r • g ∈ closure S
    simpa [abs_of_nonneg hr] using smul hg r⟩
  let one : E := BoundedContinuousFunction.const I 1
  have excl : -one ∉ K := by
    intro h
    obtain ⟨f,⟨n,hn,g,hg,hle⟩,hd⟩ :=
      Metric.mem_closure_iff.mp (show -one ∈ closure S from h) (1/2) (by norm_num)
    have hn' : 0 < (n:ℝ) := by positivity
    apply (show -(n:ℝ)/2 < 0 by linarith).not_ge
    apply hbound g hg
    intro i
    have h' := (BoundedContinuousFunction.dist_coe_le_dist i).trans_lt hd
    change dist (-1:ℝ) (f i) < 1/2 at h'
    rw [Real.dist_eq,abs_lt] at h'
    exact (hle i).trans (by nlinarith)
  obtain ⟨L,r,hr,hL⟩ := geometric_hahn_banach_point_closed K.convex
    (show IsClosed (K : Set E) from isClosed_closure) excl
  have hr0 : r < 0 := by simpa using hL 0 K.zero_mem
  have hpos : 0 < L one := by rw [map_neg] at hr; linarith
  have nonneg {f} (hf : f ∈ S) : 0 ≤ L f := by
    by_contra! h
    obtain ⟨n,hn⟩ := exists_nat_gt (r/L f)
    have h' := hL _ (K.nsmul_mem (show f ∈ K from subset_closure hf) n)
    rw [map_nsmul,nsmul_eq_mul] at h'
    linarith [(div_lt_iff_of_neg h).mp hn]
  let avg : (I → ℝ) →ₗ[ℝ] ℝ := (L one)⁻¹ • (L.toLinearMap.comp p)
  refine ⟨avg,?_,fun f g => map_add avg f g,fun c f => map_smul avg c f,?_,?_⟩
  · intro c
    have he : (fun _ : I => c) = U (c • one) := by
      funext i
      exact (mul_one c).symm
    rw [he]
    change (L one)⁻¹ * L (p (U (c • one))) = c
    rw [left,map_smul,smul_eq_mul]
    field_simp
  · intro f g hf hg h
    change (L one)⁻¹ * L (p f) ≤ (L one)⁻¹ * L (p g)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← sub_nonneg,← map_sub]
    apply nonneg (basic _ _ hz ?_)
    intro i
    change 0 ≤ U (p g) i - U (p f) i
    rw [bounded hg,bounded hf]
    exact sub_nonneg.mpr (h i)
  · intro f h hf
    change 0 ≤ (L one)⁻¹ * L (p f)
    apply mul_nonneg (by positivity)
    exact nonneg (basic _ _ h fun i => (congrFun (bounded hf) i).ge)
