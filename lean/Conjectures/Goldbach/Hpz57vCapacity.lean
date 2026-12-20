import Mathlib

theorem Conjectures.Goldbach.Hpz57vCapacity : (by
  classical
  exact
    ∀ M a b : ℕ, 0 < M →
      let W := (Finset.range M).image (fun x => (a*x) % M)
      let f := fun x : ℕ => (b*x) % M
      ∀ y ∈ W.image f,
        (W.filter (fun x => f x = y)).card = Nat.gcd M (a*b) / Nat.gcd M a) := by
  classical
  intro M a b hM W f y hy
  -- Each attained residue of multiplication by c has gcd(M,c) origins.
  have fibre (c z : ℕ) (hz : z ∈ (Finset.range M).image (fun x => c*x % M)) :
      ((Finset.range M).filter (fun x => c*x % M = z)).card = Nat.gcd M c := by
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz
    let d := Nat.gcd M c
    let m := M / d
    have dm : d * m = M := Nat.mul_div_cancel' (Nat.gcd_dvd_left M c)
    have hm : 0 < m := Nat.pos_of_ne_zero (fun h => by simp [h] at dm; omega)
    have criterion (x : ℕ) : c*x % M = c*u % M ↔ x % m = u % m := by
      constructor
      · intro h
        exact Nat.ModEq.cancel_left_div_gcd (c := c) (a := x) (b := u) hM h
      · intro h
        have h1 := Nat.ModEq.mul_left' d (show x ≡ u [MOD m] from h)
        rw [dm] at h1
        obtain ⟨k,hk⟩ := (show d ∣ c from Nat.gcd_dvd_right M c)
        have h2 := h1.mul_left k
        rw [← mul_assoc, ← mul_assoc, mul_comm k d, ← hk] at h2
        exact h2
    let liftR (i : ℕ) := u % m + i * m
    have e : ((Finset.range M).filter (fun x => c*x % M = c*u % M)) =
        (Finset.range d).image liftR := by
      ext x
      rw [Finset.mem_filter, Finset.mem_range, criterion, Finset.mem_image]
      constructor
      · rintro ⟨hx,he⟩
        refine ⟨x/m, Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr (dm.symm ▸ hx)), ?_⟩
        unfold liftR
        rw [← he, Nat.mod_add_div']
      · rintro ⟨i,hi,rfl⟩
        have hi' := Finset.mem_range.mp hi
        unfold liftR
        refine ⟨?_, by rw [Nat.add_mul_mod_self_right, Nat.mod_mod]⟩
        calc
          _ < m + i * m := Nat.add_lt_add_right (Nat.mod_lt u hm) _
          _ = (i+1)*m := by ring
          _ ≤ d*m := Nat.mul_le_mul_right m hi'
          _ = M := dm
    have inj : Function.Injective liftR := fun _ _ h => Nat.mul_right_cancel hm (Nat.add_left_cancel h)
    rw [e, Finset.card_image_of_injective _ inj, Finset.card_range]
  let r (x : ℕ) := (a*x) % M
  have comp (x : ℕ) : f (r x) = (a*b)*x % M := by
    unfold r f
    rw [Nat.mul_mod_mod, ← mul_assoc, mul_comm b a]
  have hy' : y ∈ (Finset.range M).image (fun x => (a*b)*x % M) := by
    obtain ⟨w,hw,hw'⟩ := Finset.mem_image.mp hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_image.mpr ⟨x,hx,(comp x).symm.trans hw'⟩
  let B := W.filter (fun w => f w = y)
  have pre : ((Finset.range M).filter (fun x => r x ∈ B)) =
      (Finset.range M).filter (fun x => (a*b)*x % M = y) := by
    apply Finset.filter_congr
    intro x hx
    have h : r x ∈ W := Finset.mem_image_of_mem _ hx
    simp only [B, Finset.mem_filter, h, true_and, comp]
  have eq : B.card * Nat.gcd M a = Nat.gcd M (a*b) := by
    calc
      _ = ∑ _w ∈ B, Nat.gcd M a := by simp
      _ = ∑ w ∈ B, ((Finset.range M).filter (fun x => r x = w)).card := by
        exact Finset.sum_congr rfl fun w hw => (fibre a w (Finset.mem_filter.mp hw).1).symm
      _ = _ := by rw [Finset.sum_card_fiberwise_eq_card_filter, pre, fibre _ _ hy']
  exact (Nat.mul_div_cancel B.card (Nat.gcd_pos_of_pos_left a hM)).symm.trans
    (congrArg (fun k => k / Nat.gcd M a) eq)
