import Mathlib

theorem Conjectures.Goldbach.Hpz57vCascade : (by
  classical
  exact
    ∀ (M n : ℕ) (b : ℕ → ℕ) (W : ℕ → Finset ℕ), 0 < M →
      W 0 ⊆ Finset.range M →
      let f := fun (i x : ℕ) => (b i * x) % M
      (∀ i < n, W (i+1) = (W i).image (f i)) →
      let a := fun i => ∏ j ∈ Finset.range i, b j
      let q := fun i => Nat.gcd M (a (i+1)) / Nat.gcd M (a i)
      let C := fun i => (((W i).product (W i)).filter
        (fun p => p.1 ≠ p.2 ∧ f i p.1 = f i p.2)).card
      (W n).card + (∑ i ∈ Finset.range n, (C i + q i - 1) / q i) ≤ (W 0).card) := by
  classical
  -- Prove the full-image fibre count locally.
  have capacity : (by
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
  -- A fibre of size k contributes k(k-1) ordered collisions.
  have loss (S : Finset ℕ) (g : ℕ → ℕ) (d : ℕ)
      (hd : ∀ y ∈ S.image g, (S.filter (fun x => g x = y)).card ≤ d) :
      ((S.product S).filter (fun p => p.1 ≠ p.2 ∧ g p.1 = g p.2)).card ≤
        d * (S.card - (S.image g).card) := by
    let k (y : ℕ) := (S.filter (fun x => g x = y)).card
    have fk (y : ℕ) (hy : y ∈ S.image g) : 1 ≤ k y := by
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx,rfl⟩⟩
    have sumk : (∑ y ∈ S.image g, k y) = S.card := by
      unfold k
      rw [Finset.sum_card_fiberwise_eq_card_filter,
        Finset.filter_true_of_mem (fun _ hi => Finset.mem_image_of_mem g hi)]
    have hcount : (∑ y ∈ S.image g, (k y - 1)) = S.card - (S.image g).card := by
      rw [Finset.sum_tsub_distrib _ fk, sumk]
      simp
    calc
      _ = ∑ i ∈ S, (k (g i) - 1) := by
        rw [Finset.card_filter]
        erw [Finset.sum_product]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hses : S.filter (fun j => i ≠ j ∧ g i = g j) =
            (S.filter (fun j => g j = g i)).erase i := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_erase, ne_eq]
          grind
        have hc := Finset.card_erase_of_mem (show i ∈ S.filter (fun j => g j = g i) from
          Finset.mem_filter.mpr ⟨hi,rfl⟩)
        exact (Finset.card_filter (fun j => i ≠ j ∧ g i = g j) S).symm.trans
          ((congrArg Finset.card hses).trans hc)
      _ = ∑ y ∈ S.image g, ∑ i ∈ S with g i = y, (k (g i) - 1) :=
        (Finset.sum_fiberwise_of_maps_to (fun i (hi : i ∈ S) => Finset.mem_image_of_mem g hi)
          (fun i => k (g i) - 1)).symm
      _ ≤ ∑ y ∈ S.image g, d * (k y - 1) := by
        refine Finset.sum_le_sum fun y hy => ?_
        calc
          _ = ∑ _i ∈ S.filter (fun i => g i = y), (k y - 1) :=
            Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
          _ = k y * (k y - 1) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ _ := Nat.mul_le_mul_right _ (hd y hy)
      _ = _ := by rw [← Finset.mul_sum, hcount]
  intro M n b W hM hW f hstep a q C
  let full (i : ℕ) := (Finset.range M).image (fun x => a i * x % M)
  have ha (i : ℕ) : a (i+1) = a i * b i := Finset.prod_range_succ _ _
  have sub (i : ℕ) (hi : i ≤ n) : W i ⊆ full i := by
    induction i with
    | zero =>
      intro x hx
      exact Finset.mem_image.mpr ⟨x,hW hx, by simp [a, Nat.mod_eq_of_lt (Finset.mem_range.mp (hW hx))]⟩
    | succ i ih =>
      rw [hstep i hi]
      intro z hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp (ih (by omega) hx)
      refine Finset.mem_image.mpr ⟨u,hu,?_⟩
      unfold f
      rw [ha, Nat.mul_mod_mod, ← mul_assoc, mul_comm (b i)]
  have step (i : ℕ) (hi : i < n) : (W (i+1)).card + (C i + q i - 1) / q i ≤ (W i).card := by
    have hd (y : ℕ) (hy : y ∈ (W i).image (f i)) :
        ((W i).filter (fun x => f i x = y)).card ≤ q i := by
      have hfull := Finset.image_subset_image (f := f i) (sub i hi.le) hy
      calc
        _ ≤ ((full i).filter (fun x => f i x = y)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (sub i hi.le))
        _ = q i := by unfold q; rw [ha]; exact capacity M (a i) (b i) hM y hfull
    have hC : C i ≤ q i * ((W i).card - ((W i).image (f i)).card) :=
      loss (W i) (f i) (q i) hd
    rw [hstep i hi]
    have hcard := Finset.card_image_le (s := W i) (f := f i)
    by_cases hq : q i = 0
    · simpa [hq] using hcard
    have hr : (C i + q i - 1) / q i < ((W i).card - ((W i).image (f i)).card) + 1 := by
      rw [Nat.div_lt_iff_lt_mul (by omega), Nat.add_mul, one_mul, mul_comm _ (q i)]
      omega
    omega
  have total (m : ℕ) (hm : m ≤ n) :
      (W m).card + (∑ i ∈ Finset.range m, (C i + q i - 1) / q i) ≤ (W 0).card := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have := step m hm
      have := ih (by omega)
      omega
  exact total n le_rfl
