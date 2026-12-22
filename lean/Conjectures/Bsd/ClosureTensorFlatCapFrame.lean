import Mathlib

theorem Conjectures.Bsd.ClosureTensorFlatCapFrame : (
by classical exact ∀ (s : Finset (EuclideanSpace ℝ (Fin 2))) (z : EuclideanSpace ℝ (Fin 2)),
  s.Nonempty → z ∉ s → (∀ v ∈ s, ‖v‖ ≤ ‖z‖) →
  ∃ (h y : EuclideanSpace ℝ (Fin 2) → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 2)) (start : ℝ),
    (∀ g : EuclideanSpace ℝ (Fin 2), ∃ r q k : ℝ, ∀ v : EuclideanSpace ℝ (Fin 2), Inner.inner ℝ v g = r * h v + q * y v + k) ∧
    (∀ t : ℝ, h (x t) = t) ∧ (∀ t : ℝ, y (x t) = 0) ∧ x start ∈ s ∧
    (∀ v ∈ s, 0 ≤ y v) ∧ (∀ v ∈ s, y v = 0 → h v ≤ start) ∧ start < 0 ∧ x 0 = z) := by
  classical
  intro s z hs hz top
  let h (v : EuclideanSpace ℝ (Fin 2)) := inner ℝ (v-z) z
  let d (v : EuclideanSpace ℝ (Fin 2)) := z 0 * (v 1 - z 1) - z 1 * (v 0 - z 0)
  have neg (v) (hv : v ∈ s) : h v < 0 := by
    have ne : v ≠ z := by rintro rfl; contradiction
    have strict := sq_pos_of_pos (norm_sub_pos_iff.mpr ne)
    unfold h
    rw [inner_sub_left,real_inner_self_eq_norm_sq]
    rw [norm_sub_sq_real] at strict
    nlinarith [top v hv,norm_nonneg v]
  have zn : z ≠ 0 := by
    obtain ⟨v,hv⟩ := hs
    have hh := neg _ hv
    intro e
    simp [h,e] at hh
  obtain ⟨a,ha,w⟩ := s.exists_max_image (fun v => d v / h v) hs
  let m := d a / h a
  let y (v : EuclideanSpace ℝ (Fin 2)) := d v - m * h v
  have ypos (v) (hv : v ∈ s) : 0 ≤ y v :=
    sub_nonneg.mpr ((div_le_iff_of_neg (neg v hv)).mp (w v hv))
  have ya : y a = 0 := by
    unfold y m
    rw [div_mul_cancel₀ _ (neg a ha).ne,sub_self]
  let T := s.filter fun v => y v = 0
  obtain ⟨p,hp,maxp⟩ := T.exists_max_image h ⟨a,Finset.mem_filter.mpr ⟨ha,ya⟩⟩
  obtain ⟨ps,yp⟩ := Finset.mem_filter.mp hp
  have hpn := (neg _ ps).ne
  let x (t : ℝ) := z + (t / h p) • (p-z)
  refine ⟨h,y,x,h p,?_,?_,?_,?_,ypos,fun v hv eq =>
    maxp v (Finset.mem_filter.mpr ⟨hv,eq⟩),neg _ ps,by simp [x]⟩
  · intro g
    have dot (u v : EuclideanSpace ℝ (Fin 2)) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, Real.inner_apply]
    let N := z 0 * z 0 + z 1 * z 1
    have nz : N ≠ 0 := by
      change z 0 * z 0 + z 1 * z 1 ≠ 0
      rw [← dot z z,real_inner_self_eq_norm_sq]
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr zn)
    let q := (g 1 * z 0 - g 0 * z 1) / N
    refine ⟨inner ℝ z g / N + m * q,q,inner ℝ z g,fun v => ?_⟩
    simp only [y,d,h,dot,PiLp.sub_apply,q]
    field_simp
    unfold N
    ring
  · intro t
    change inner ℝ (z + (t/h p) • (p-z) - z) z = t
    rw [add_sub_cancel_left,real_inner_smul_left]
    exact div_mul_cancel₀ _ hpn
  · intro t
    have mul : y (x t) = (t / h p) * y p := by
      simp only [y,d,h,x,add_sub_cancel_left,real_inner_smul_left,
        PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
      ring
    rw [mul,yp,mul_zero]
  · simpa [x,div_self hpn] using ps
