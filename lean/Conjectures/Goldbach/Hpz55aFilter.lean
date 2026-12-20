import Mathlib

theorem Conjectures.Goldbach.Hpz55aFilter : (by
  classical
  exact
    ∀ (Q d e : ℕ) (T : Finset ℕ) (w : ℕ → ℚ),
      0 < Q → 0 < d → 0 < e → d ∣ Q → e ∣ Q →
      let Y := fun m r : ℕ => ∑ t ∈ T, w t * ((m:ℚ) - 1 - 2 * ((r+t) % m : ℕ))
      let g := Nat.gcd d e
      (∑ r ∈ Finset.range Q, Y d r * Y e r) =
        ((Q/g : ℕ) : ℚ) * ∑ r ∈ Finset.range g, (Y g r)^2) := by
  classical
  intro Q d e T w hQ hd he hdQ heQ Y g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left e hd
  have hge : g ∣ e := Nat.gcd_dvd_right d e
  have hgQ := dvd_trans hge heQ
  have mult (f : ℕ → ℚ) {n m : ℕ} (p : Function.Periodic f n) (h : n ∣ m) :
      Function.Periodic f m := by
    obtain ⟨k, rfl⟩ := h
    simpa only [Nat.cast_id, mul_comm k n] using p.nat_mul k
  have rot (f : ℕ → ℚ) (n : ℕ) (p : Function.Periodic f n) (a : ℕ) :
      (∑ i ∈ Finset.range n, f (i+a)) = ∑ i ∈ Finset.range n, f i := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [← ih]
      have ht := (Finset.sum_range_succ' (fun i => f (i+a)) n).symm.trans
        (Finset.sum_range_succ (fun i => f (i+a)) n)
      simp only [zero_add, show n + a = a + n by omega, p a] at ht
      simpa only [show ∀ i : ℕ, i + 1 + a = i + (a+1) from fun i => by omega]
        using add_right_cancel ht
  have gg (f : ℕ → ℚ) (m n : ℕ) (p : Function.Periodic f m)
      (q : Function.Periodic f n) : Function.Periodic f (m.gcd n) := by
    induction m using Nat.strong_induction_on generalizing n with
    | ind m ih =>
      by_cases h : m = 0
      · subst m
        simpa using q
      rw [Nat.gcd_rec]
      apply ih (n % m) (Nat.mod_lt _ (Nat.pos_of_ne_zero h)) m _ p
      intro a
      have hp := mult f p (dvd_mul_right m (n/m))
      rw [← hp (a+n % m), add_assoc, Nat.mod_add_div, q a]
  have per (m : ℕ) : Function.Periodic (Y m) m := by
    intro r
    dsimp [Y]
    apply Finset.sum_congr rfl
    intro t _
    rw [show r+m+t = r+t+m by omega, Nat.add_mod_right]
  have avg (k r : ℕ) (hk : 0 < k) :
      (∑ j ∈ Finset.range k, Y (k*g) (r+j*g)) = (k:ℚ) * Y g r := by
    dsimp [Y]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro t _
    rw [← Finset.mul_sum, mul_left_comm (k:ℚ)]
    congr 1
    let F := fun a : ℕ => ((↑(k*g) : ℚ) - 1 - 2 * ((a % (k*g) : ℕ) : ℚ))
    let S := fun a : ℕ => ∑ j ∈ Finset.range k, F (a+j*g)
    have pp : Function.Periodic S g := by
      intro a
      have h : Function.Periodic (fun j => F (a+j*g)) k := by
        intro j
        dsimp [F]
        rw [Nat.add_mul, ← Nat.add_assoc, Nat.add_mod_right]
      simpa only [S, show ∀ j : ℕ, a+(j+1)*g = a+g+j*g from fun j => by ring] using
        rot (fun j => F (a+j*g)) k h 1
    simp only [show ∀ j : ℕ, r+j*g+t = r+t+j*g from fun j => by omega]
    change S (r+t) = _
    have ht : S (r+t) = S ((r+t) % g) := by
      have q := mult S pp (dvd_mul_right g ((r+t)/g))
      simpa only [Nat.mod_add_div] using q ((r+t) % g)
    rw [ht]
    let a := (r+t) % g
    have ha : a < g := Nat.mod_lt _ hg
    have sum (n : ℕ) (hn : n ≤ k) :
        (∑ j ∈ Finset.range n, F (a+j*g)) =
        (n:ℚ) * (k*g - 1 - 2*a) - n*(n-1:ℚ)*g := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih (by omega)]
        have hlt : a+n*g < k*g := by
          have l := Nat.mul_le_mul_right g hn
          rw [Nat.succ_mul] at l
          omega
        dsimp only [F]
        rw [Nat.mod_eq_of_lt hlt]
        push_cast
        ring
    change (∑ j ∈ Finset.range k, F (a+j*g)) = (k:ℚ) * ((g:ℚ)-1-2*a)
    rw [sum k le_rfl]
    ring
  have proj (m n : ℕ) (hm : 0 < m) (hmQ : m ∣ Q) (hnQ : n ∣ Q) (hmn : m.gcd n = g) :
      (∑ r ∈ Finset.range Q, Y m r * Y n r) = ∑ r ∈ Finset.range Q, Y g r * Y n r := by
    let X := fun a => ∑ r ∈ Finset.range Q, Y m (r+a) * Y n r
    have pm : Function.Periodic X m := by
      intro a
      simp only [X, ← Nat.add_assoc, show ∀ r, Y m (r+m) = Y m r from per m]
    have pn : Function.Periodic X n := by
      intro a
      let f := fun r => Y m (r+a) * Y n r
      have h : Function.Periodic f Q := by
        intro r
        dsimp [f]
        rw [show r+Q+a = r+a+Q by omega, mult _ (per m) hmQ, mult _ (per n) hnQ]
      simpa only [X, f, show ∀ r : ℕ, r+n+a = r+(a+n) from fun r => by omega,
        show ∀ r, Y n (r+n) = Y n r from per n] using rot f Q h n
    have pg := gg X m n pm pn
    rw [hmn] at pg
    have hgdiv : g ∣ m := hmn ▸ Nat.gcd_dvd_left m n
    obtain ⟨k,hk⟩ := hgdiv
    have kpos : 0 < k := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at hk; omega)
    apply mul_left_cancel₀ (show (k:ℚ) ≠ 0 by positivity)
    calc
      _ = ∑ j ∈ Finset.range k, X (j*g) := by
        have aux (j : ℕ) : X (j*g) = X 0 := by simpa using pg.nat_mul_eq j
        simp only [aux, Finset.sum_const, Finset.card_range, nsmul_eq_mul, X, Nat.add_zero]
      _ = _ := by
        dsimp only [X]
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        rw [← Finset.sum_mul, show m=k*g by rw [hk, mul_comm], avg k r kpos, mul_assoc]
  rw [proj d e hd hdQ heQ rfl]
  simp_rw [mul_comm (Y g _) (Y e _)]
  rw [proj e g he heQ hgQ (Nat.gcd_eq_right hge)]
  simp_rw [← pow_two]
  have period (k : ℕ) : (∑ r ∈ Finset.range (k*g), (Y g r)^2) =
      (k:ℚ) * ∑ r ∈ Finset.range g, (Y g r)^2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih]
      have ph (r : ℕ) : Y g (k*g+r) = Y g r := by
        rw [add_comm]
        exact mult _ (per g) (dvd_mul_left g k) r
      simp only [ph, Nat.cast_succ]
      ring
  simpa only [Nat.div_mul_cancel hgQ] using period (Q/g)
