import Mathlib

theorem Conjectures.Goldbach.Hpz55aFold : (by
  classical
  exact
    ∀ (Q d e a b : ℕ), 0 < Q → 0 < d → 0 < e → d ∣ Q → e ∣ Q →
      let X := fun m t : ℕ => (m : ℚ) - 1 - 2 * (t % m : ℕ)
      let g := Nat.gcd d e
      (∑ r ∈ Finset.range Q, X d (r+a) * X e (r+b)) =
        ∑ r ∈ Finset.range Q, X g (r+a) * X g (r+b)) := by
  classical
  intro Q d e a b hQ hd he hdQ heQ X g
  have hblock (m k : ℕ) (F : ℕ → ℚ) :
      (∑ r ∈ Finset.range (m*k), F r) = ∑ j ∈ Finset.range k, ∑ c ∈ Finset.range m, F (c+m*j) := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_range_succ, ih]
        congr 1
        exact Finset.sum_congr rfl (fun c _ => by rw [Nat.add_comm])
  have hmean (m : ℕ) (hm : 0 < m) : (∑ i ∈ Finset.range m, X m i) = 0 := by
    have hh : (∑ i ∈ Finset.range m, (i : ℚ))*2 = (m : ℚ)*((m : ℚ)-1) := by
      have h := congrArg (fun z : ℕ => (z : ℚ)) (Finset.sum_range_id_mul_two m)
      simpa [Nat.cast_sum, Nat.cast_sub (show 1 ≤ m by omega)] using h
    calc
      _ = ∑ i ∈ Finset.range m, ((m : ℚ)-1-2*(i : ℚ)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp [X,Nat.mod_eq_of_lt (Finset.mem_range.mp hi)]
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_range, ← Finset.mul_sum]
        linarith only [hh]
  have hcrt (D E p q : ℕ) (hD : 0 < D) (hE : 0 < E) (hcop : D.Coprime E)
      (F : ℕ → ℕ → ℚ) :
      (∑ k ∈ Finset.range (D*E), F ((k+p) % D) ((k+q) % E)) =
        ∑ i ∈ Finset.range D, ∑ j ∈ Finset.range E, F i j := by
    let f (k : ℕ) := ((k+p) % D,(k+q) % E)
    have hmap : (Finset.range (D*E)).image f ⊆ Finset.range D ×ˢ Finset.range E := by
      intro x hx
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hD),
        Finset.mem_range.mpr (Nat.mod_lt _ hE)⟩
    have hinj : Set.InjOn f (↑(Finset.range (D*E)) : Set ℕ) := by
      intro i hi j hj hh
      have h1 : i+p ≡ j+p [MOD D] := congrArg Prod.fst hh
      have h2 : i+q ≡ j+q [MOD E] := congrArg Prod.snd hh
      have hh' : i ≡ j [MOD D.lcm E] :=
        Nat.mod_lcm (h1.add_right_cancel' p) (h2.add_right_cancel' q)
      rw [hcop.lcm_eq_mul] at hh'
      exact hh'.eq_of_lt_of_lt (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
    have he : (Finset.range (D*E)).image f = Finset.range D ×ˢ Finset.range E := by
      apply Finset.eq_of_subset_of_card_le hmap
      rw [Finset.card_image_of_injOn hinj, Finset.card_product]
      simp
    change (∑ k ∈ Finset.range (D*E), F (f k).1 (f k).2) = _
    calc
      _ = ∑ z ∈ (Finset.range (D*E)).image f, F z.1 z.2 := (Finset.sum_image hinj).symm
      _ = _ := by rw [he, Finset.sum_product]

  have hrem (m l r k : ℕ) (hr : r < m) (hl : 0 < l) :
      (r+m*k) % (m*l) = r+m*(k % l) := by
    have hlt : r + m*(k % l) < m*l := calc
      _ < m + m*(k % l) := Nat.add_lt_add_right hr _
      _ = m*((k % l)+1) := by ring
      _ ≤ m*l := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (Nat.mod_lt _ hl))
    have hrw : r+m*k = (r+m*(k % l))+(m*l)*(k/l) := calc
      _ = r+m*(k % l + l*(k/l)) := by rw [Nat.mod_add_div]
      _ = _ := by ring
    rw [hrw,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlt]
  have hxsplit (m l c k p : ℕ) (hm : 0 < m) (hl : 0 < l) :
      X (m*l) (c+m*k+p) = X m (c+p) + (m : ℚ)*X l (k+(c+p)/m) := by
    have hr : c+m*k+p = ((c+p) % m) + m*(k+(c+p)/m) := calc
      _ = (c+p)+m*k := by ac_rfl
      _ = (((c+p) % m)+m*((c+p)/m))+m*k := by rw [Nat.mod_add_div]
      _ = _ := by ring
    dsimp only [X]
    rw [hr,hrem m l ((c+p) % m) _ (Nat.mod_lt _ hm) hl]
    push_cast
    ring
  have hxf (m c k p : ℕ) : X m (c+m*k+p) = X m (c+p) := by
    have hr : c+m*k+p = (c+p)+m*k := by ac_rfl
    simp only [X,hr,Nat.add_mul_mod_self_left]
  let D := d/g
  let E := e/g
  let L := Q/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left e hd
  have hgD : g*D = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d e)
  have hgE : g*E = e := Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)
  have hgL : g*L = Q := Nat.mul_div_cancel' ((Nat.gcd_dvd_left d e).trans hdQ)
  have hD : 0 < D := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hgD; omega)
  have hE : 0 < E := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hgE; omega)
  have hcop : D.Coprime E := Nat.coprime_div_gcd_div_gcd hg
  have hDL : D ∣ L := Nat.dvd_of_mul_dvd_mul_left hg (by rw [hgD,hgL]; exact hdQ)
  have hEL : E ∣ L := Nat.dvd_of_mul_dvd_mul_left hg (by rw [hgE,hgL]; exact heQ)
  obtain ⟨l,hl⟩ := hcop.mul_dvd_of_dvd_of_dvd hDL hEL

  have hlinear (m : ℕ) (hm : 0 < m) (A : ℚ) :
      (∑ i ∈ Finset.range m, (A+(g : ℚ)*X m i)) = (m : ℚ)*A := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hmean m hm, mul_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, Finset.card_range]
  have hgrid (p q : ℕ) (A B : ℚ) :
      (∑ k ∈ Finset.range (D*E), (A+(g : ℚ)*X D (k+p))*(B+(g : ℚ)*X E (k+q))) =
        ((D*E : ℕ) : ℚ)*A*B := by
    calc
      _ = ∑ k ∈ Finset.range (D*E),
          (A+(g : ℚ)*X D ((k+p) % D))*(B+(g : ℚ)*X E ((k+q) % E)) := by
        exact Finset.sum_congr rfl fun k _ => by simp [X,Nat.mod_mod]
      _ = ∑ i ∈ Finset.range D, ∑ j ∈ Finset.range E, (A+(g : ℚ)*X D i)*(B+(g : ℚ)*X E j) :=
        hcrt D E p q hD hE hcop (fun i j => (A+(g : ℚ)*X D i)*(B+(g : ℚ)*X E j))
      _ = (∑ i ∈ Finset.range D, (A+(g : ℚ)*X D i)) *
          ∑ j ∈ Finset.range E, (B+(g : ℚ)*X E j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
      _ = _ := by rw [hlinear D hD A, hlinear E hE B]; push_cast; ring
  have hperiod (x j p m t : ℕ) : X m (x+(m*t)*j+p) = X m (x+p) := by
    have he : x+(m*t)*j+p = (x+p)+m*(t*j) := by ring
    simp only [X,he,Nat.add_mul_mod_self_left]
  have hfull (p q : ℕ) (A B : ℚ) :
      (∑ k ∈ Finset.range L, (A+(g : ℚ)*X D (k+p))*(B+(g : ℚ)*X E (k+q))) =
        (L : ℚ)*A*B := by
    rw [hl, hblock]
    calc
      _ = ∑ _j ∈ Finset.range l, ((D*E : ℕ) : ℚ)*A*B := by
        refine Finset.sum_congr rfl fun j _ => ?_
        calc
          _ = ∑ k ∈ Finset.range (D*E),
              (A+(g : ℚ)*X D (k+p))*(B+(g : ℚ)*X E (k+q)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            have h1 := hperiod k j p D E
            have h2 : X E (k+(D*E)*j+q) = X E (k+q) := by
              rw [Nat.mul_comm D E]
              exact hperiod k j q E D
            rw [h1,h2]
          _ = _ := hgrid p q A B
      _ = _ := by
        simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_range,Nat.cast_mul]
        ring
  calc
    _ = ∑ c ∈ Finset.range g, ∑ k ∈ Finset.range L,
        X d (c+g*k+a)*X e (c+g*k+b) := by
      rw [← hgL, hblock, Finset.sum_comm]
    _ = ∑ c ∈ Finset.range g, (L : ℚ)*X g (c+a)*X g (c+b) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      calc
        _ = ∑ k ∈ Finset.range L,
            (X g (c+a)+(g : ℚ)*X D (k+(c+a)/g)) *
            (X g (c+b)+(g : ℚ)*X E (k+(c+b)/g)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← hgD, ← hgE, hxsplit g D c k a hg hD, hxsplit g E c k b hg hE]
        _ = _ := hfull ((c+a)/g) ((c+b)/g) _ _
    _ = ∑ c ∈ Finset.range g, ∑ k ∈ Finset.range L, X g (c+g*k+a)*X g (c+g*k+b) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [hxf,Finset.sum_const,nsmul_eq_mul,Finset.card_range]
      ring
    _ = _ := by rw [← hgL,hblock, Finset.sum_comm]

