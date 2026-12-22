import Mathlib
open Filter Topology
set_option maxHeartbeats 1500000 in

theorem Conjectures.Bsd.ClosureSupbsdGo : (by classical exact ∀ {M : Type*} [CommMonoid M] {f : M → ℝ}, (∀ x y, f (x * y) ≤ f x + f y) → (∀ x y, f y ≤ f (x * y)) → (∀ x, f (x ^ 2) = 2 * f x) → ∀ x : M, ∃ (u : Ultrafilter M) (p : M → ℝ), (∀ y, Filter.Tendsto (fun c => f (c * y) - f c) u (nhds (p y))) ∧ (∀ y z, p (y * z) = p y + p z) ∧ p x = f x) := by
  classical
  intro M cm f sa mo sq x
  let D := fun (g : M → ℝ) (c y : M) => g (c*y) - g c
  let K := closure (Set.range (D f))
  let good := fun (g : M → ℝ) => g ∈ K ∧
    (∀ y z, g (y*z) ≤ g y + g z) ∧ (∀ y z, g z ≤ g (y*z)) ∧ (∀ y, g (y^2) = 2*g y)
  have gf : good f := by
    have o := sq 1
    rw [one_pow] at o
    refine ⟨subset_closure ⟨1,?_⟩,sa,mo,sq⟩
    funext y
    unfold D
    rw [one_mul]
    linarith
  have stay (g : M → ℝ) (hg : g ∈ K) (a : M) : D g a ∈ K := by
    have co : Continuous (fun h : M → ℝ => D h a) :=
      continuous_pi fun y => (continuous_apply (a*y)).sub (continuous_apply a)
    apply closure_minimal (s := Set.range (D f)) _ (isClosed_closure.preimage co) hg
    rintro _ ⟨c,rfl⟩
    apply subset_closure
    refine ⟨c*a,?_⟩
    funext y
    unfold D
    rw [mul_assoc]
    ring
  have step (g : M → ℝ) (hg : good g) (a : M) :
      ∃ h : M → ℝ, good h ∧ h ≤ g ∧ (∀ y, h (a*y) = g a + h y) ∧
        ((∀ y, g (x*y) = f x + g y) → ∀ y, h (x*y) = f x + h y) := by
    obtain ⟨hgk,gs,gm,gq⟩ := hg
    have pow (n : ℕ) : g (a^(n+1)) = g (a^n) + g a := by
      induction n with
      | zero =>
        have oo := gq 1
        rw [one_pow] at oo
        simp only [zero_add,pow_one,pow_zero]
        linarith
      | succ n ih =>
        have ub := gs (a^(n+1)) a
        rw [← pow_succ] at ub
        have lb := gs (a^n) (a^(n+1+1))
        rw [← pow_add,show n+(n+1+1)=(n+1)*2 by omega,pow_mul,gq] at lb
        linarith
    let v := fun n : ℕ => D g (a^n)
    let h := fun y => ⨅ n, v n y
    have lim (y) : Tendsto (fun n => v n y) atTop (𝓝 (h y)) := by
      apply tendsto_atTop_ciInf
      · apply antitone_nat_of_succ_le
        intro n
        change g (a^(n+1)*y)-g (a^(n+1)) ≤ g (a^n*y)-g (a^n)
        rw [pow n,pow_succ,mul_right_comm]
        linarith [gs (a^n*y) a]
      · refine ⟨0,?_⟩
        rintro _ ⟨n,rfl⟩
        exact sub_nonneg.mpr (by rw [mul_comm];apply gm)
    have dbl (y) : Tendsto (fun n => v (n*2) y) atTop (𝓝 (h y)) :=
      (lim y).comp (tendsto_atTop_mono (fun n : ℕ => show n ≤ n*2 by omega) tendsto_id)
    refine ⟨h,⟨?_,?_,?_,?_⟩,?_,?_,?_⟩
    · exact isClosed_closure.mem_of_tendsto (tendsto_pi_nhds.mpr lim : Tendsto v atTop (𝓝 h))
        (Eventually.of_forall fun n => stay g hgk (a^n))
    · intro y z
      apply le_of_tendsto_of_tendsto (dbl (y*z)) ((lim y).add (lim z))
      apply Eventually.of_forall
      intro n
      change g (a^(n*2)*(y*z))-g (a^(n*2)) ≤ (g (a^n*y)-g (a^n))+(g (a^n*z)-g (a^n))
      rw [pow_mul,gq, pow_two, mul_mul_mul_comm]
      linarith [gs (a^n*y) (a^n*z)]
    · intro y z
      apply le_of_tendsto_of_tendsto (lim z) (lim (y*z))
      apply Eventually.of_forall
      intro n
      change g (a^n*z)-g (a^n) ≤ g (a^n*(y*z))-g (a^n)
      rw [mul_left_comm]
      linarith [gm y (a^n*z)]
    · intro y
      apply tendsto_nhds_unique (dbl (y^2))
      apply (tendsto_const_nhds.mul (lim y) : Tendsto (fun n => 2*v n y) atTop _).congr'
      apply Eventually.of_forall
      intro n
      change 2*(g (a^n*y)-g (a^n)) = g (a^(n*2)*y^2)-g (a^(n*2))
      rw [pow_mul,← mul_pow,gq,gq]
      ring
    · intro y
      apply le_of_tendsto (lim y)
      exact Eventually.of_forall fun n => sub_le_iff_le_add'.mpr (gs (a^n) y)
    · intro y
      apply tendsto_nhds_unique (lim (a*y))
      apply (tendsto_const_nhds.add ((lim y).comp (tendsto_add_atTop_nat 1)) :
        Tendsto (fun n => g a + v (n+1) y) atTop _).congr'
      apply Eventually.of_forall
      intro n
      change g a + (g (a^(n+1)*y)-g (a^(n+1))) = g (a^n*(a*y))-g (a^n)
      rw [pow n,pow_succ,mul_assoc]
      ring
    · intro gx y
      apply tendsto_nhds_unique (lim (x*y))
      apply (tendsto_const_nhds.add (lim y) : Tendsto (fun n => f x + v n y) atTop _).congr'
      apply Eventually.of_forall
      intro n
      change f x + (g (a^n*y)-g (a^n)) = g (a^n*(x*y))-g (a^n)
      rw [mul_left_comm,gx]
      ring
  let S := {g : M → ℝ | good g ∧ ∀ y, g (x*y) = f x + g y}
  obtain ⟨g,hg,_,hx,_⟩ := step f gf x
  have hs : g ∈ S := ⟨hg,hx⟩
  have chain : ∀ C ⊆ S, IsChain (fun a b => b ≤ a) C → ∀ y ∈ C,
      ∃ p ∈ S, ∀ z ∈ C, p ≤ z := by
    intro C cs ch y hy
    letI : Nonempty C := ⟨⟨y,hy⟩⟩
    letI : IsCodirectedOrder C := ⟨ch.directedOn.directed_val⟩
    let p := fun a => ⨅ z : C, z.val a
    have bb (a) : BddBelow (Set.range fun z : C => z.val a) := by
      refine ⟨0,?_⟩
      rintro _ ⟨z,rfl⟩
      have zz := (cs z.property).1.2.2.2 1
      have ma := (cs z.property).1.2.2.1 a 1
      rw [one_pow] at zz
      rw [mul_one] at ma
      linarith
    have lim (a) : Tendsto (fun z : C => z.val a) atBot (𝓝 (p a)) :=
      tendsto_atBot_ciInf (fun _ _ h => h a) (bb a)
    refine ⟨p,⟨⟨?_,?_,?_,?_⟩,?_⟩,?_⟩
    · exact isClosed_closure.mem_of_tendsto (tendsto_pi_nhds.mpr lim : Tendsto (fun z : C => z.val) atBot (𝓝 p))
        (Eventually.of_forall fun z => (cs z.property).1.1)
    · intro a b
      exact le_of_tendsto_of_tendsto (lim (a*b)) ((lim a).add (lim b))
        (Eventually.of_forall fun z => (cs z.property).1.2.1 a b)
    · intro a b
      exact le_of_tendsto_of_tendsto (lim b) (lim (a*b))
        (Eventually.of_forall fun z => (cs z.property).1.2.2.1 a b)
    · intro a
      apply tendsto_nhds_unique (lim (a^2))
      exact (tendsto_const_nhds.mul (lim a)).congr' (Eventually.of_forall fun z => ((cs z.property).1.2.2.2 a).symm)
    · intro a
      apply tendsto_nhds_unique (lim (x*a))
      exact (tendsto_const_nhds.add (lim a)).congr' (Eventually.of_forall fun z => ((cs z.property).2 a).symm)
    · intro z hz a
      exact ciInf_le (bb a) (⟨z,hz⟩ : C)
  obtain ⟨p,_,hp⟩ := zorn_ge_nonempty₀ S chain g hs
  have hps : p ∈ S := hp.1
  have nep : (comap (D f) (𝓝 p)).NeBot :=
    comap_neBot_iff_frequently.mpr (mem_closure_iff_frequently.mp hps.1.1)
  refine ⟨Ultrafilter.of (comap (D f) (𝓝 p)),p,?_,?_,?_⟩
  · exact tendsto_pi_nhds.mp (tendsto_comap.mono_left (Ultrafilter.of_le (comap (D f) (𝓝 p))))
  · intro a b
    obtain ⟨h,hh,hp',ha,hhx⟩ := step p hps.1 a
    have he : h = p := le_antisymm hp' (hp.2 (show h ∈ S from ⟨hh,hhx hps.2⟩) hp')
    simpa only [he] using ha b
  · have o := hps.1.2.2.2 1
    rw [one_pow] at o
    have h := hps.2 1
    rw [mul_one] at h
    linarith
