import Mathlib

open ArithmeticFunction

set_option maxHeartbeats 1200000 in

theorem Conjectures.Goldbach.AsmGcdSplitL2Mobius : (by
  classical
  exact (
∀ (Q1 Q2 N m : Nat), 1 ≤ Q1 → 1 ≤ m →
  (Finset.sum ((Finset.Icc Q1 Q2).filter (fun q => Nat.gcd q N = 1 ∧ q ∣ m))
    (fun q => (ArithmeticFunction.moebius q : Int))) ^ 2 =
  Finset.sum ((Finset.Icc 1 Q2).filter (fun g => Nat.gcd g N = 1 ∧ g ∣ m))
    (fun g => ((ArithmeticFunction.moebius g : Int) ^ 2) *
      Finset.sum ((Finset.Icc 1 (Q2 / g)).filter
        (fun s1 => Q1 ≤ g * s1 ∧ g * s1 ≤ Q2 ∧ Nat.gcd s1 (g * N) = 1 ∧ g * s1 ∣ m))
        (fun s1 => Finset.sum ((Finset.Icc 1 (Q2 / g)).filter
          (fun s2 => Q1 ≤ g * s2 ∧ g * s2 ≤ Q2 ∧ Nat.gcd s2 (g * N) = 1 ∧ Nat.gcd s1 s2 = 1 ∧ g * s1 * s2 ∣ m))
          (fun s2 => (ArithmeticFunction.moebius s1 : Int) * (ArithmeticFunction.moebius s2 : Int))))
)) := by
  intro A B N m hA hm
  rw [sq, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_product']
  simp_rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij_ne_zero (fun t _ _ => (t.1 * t.2.1, t.1 * t.2.2)) ?_ ?_ ?_ ?_
  · rintro ⟨g,a,b⟩ h _
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at h
    rcases h with ⟨⟨_,hg,hgm⟩, ⟨_,ha,ha',ca,da⟩, _,hb,hb',cb,cab,dab⟩
    have c : g.Coprime N := hg
    have x : a.Coprime (g*N) := ca
    have y : b.Coprime (g*N) := cb
    have db : g*b ∣ m := dvd_trans (by rw [mul_right_comm]; exact dvd_mul_right _ _) dab
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha,ha'⟩,
      (c.mul_left (x.coprime_dvd_right (dvd_mul_left _ _))).gcd_eq_one, da⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb,hb'⟩,
      (c.mul_left (y.coprime_dvd_right (dvd_mul_left _ _))).gcd_eq_one, db⟩⟩
  · rintro ⟨g,a,b⟩ h _ ⟨t,c,d⟩ k _ e
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at h k
    simp only [Prod.mk.injEq] at e
    have he := congrArg₂ Nat.gcd e.1 e.2
    rw [Nat.gcd_mul_left, Nat.gcd_mul_left, h.2.2.2.2.2.2.1, k.2.2.2.2.2.2.1, mul_one, mul_one] at he
    subst t
    have ht : 0 < g := h.1.1.1
    rw [Nat.eq_of_mul_eq_mul_left ht e.1, Nat.eq_of_mul_eq_mul_left ht e.2]
  · rintro ⟨x,y⟩ h hn
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_Icc] at h
    rcases h with ⟨⟨⟨x0,x1⟩,xc,xd⟩,⟨⟨y0,y1⟩,yc,yd⟩⟩
    let g := x.gcd y
    let a := x/g
    let b := y/g
    have hx : 0 < x := hA.trans x0
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hx
    have xa : g*a = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
    have yb : g*b = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)
    have cx : g.Coprime a := Nat.coprime_of_squarefree_mul (by
      rw [xa]; exact moebius_ne_zero_iff_squarefree.mp (left_ne_zero_of_mul hn))
    have cy : g.Coprime b := Nat.coprime_of_squarefree_mul (by
      rw [yb]; exact moebius_ne_zero_iff_squarefree.mp (right_ne_zero_of_mul hn))
    have gx : g.Coprime N := Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left _ _) xc
    have ax : a.Coprime N := Nat.Coprime.coprime_dvd_left (by rw [← xa]; exact dvd_mul_left _ _) xc
    have by' : b.Coprime N := Nat.Coprime.coprime_dvd_left (by rw [← yb]; exact dvd_mul_left _ _) yc
    have cab : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
    have gm : g ∣ m := dvd_trans (Nat.gcd_dvd_left _ _) xd
    have dab : g*a*b ∣ m := by
      rw [mul_assoc, ← Nat.dvd_div_iff_mul_dvd gm]
      apply cab.mul_dvd_of_dvd_of_dvd
      · rwa [Nat.dvd_div_iff_mul_dvd gm, xa]
      · rwa [Nat.dvd_div_iff_mul_dvd gm, yb]
    refine ⟨⟨g,a,b⟩, ?_, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨⟨hg, (Nat.le_of_dvd hx (Nat.gcd_dvd_left x y)).trans x1⟩, gx, gm⟩,
        ⟨⟨?_, (Nat.le_div_iff_mul_le hg).mpr (by rw [mul_comm, xa]; exact x1)⟩,
         xa.symm ▸ x0, xa.symm ▸ x1, (cx.symm.mul_right ax), by rwa [xa]⟩,
        ⟨?_, (Nat.le_div_iff_mul_le hg).mpr (by rw [mul_comm, yb]; exact y1)⟩,
        yb.symm ▸ y0, yb.symm ▸ y1, (cy.symm.mul_right by'), cab, dab⟩
      · exact Nat.pos_of_ne_zero (fun e => by rw [e, mul_zero] at xa; omega)
      · exact Nat.pos_of_ne_zero (fun e => by rw [e, mul_zero] at yb; omega)
    · change moebius g ^ 2 * (moebius a * moebius b) ≠ 0
      have he : moebius g ^ 2 * (moebius a * moebius b) = moebius x * moebius y := by
        rw [← xa, ← yb, isMultiplicative_moebius.map_mul_of_coprime cx,
          isMultiplicative_moebius.map_mul_of_coprime cy]; ring
      rwa [he]
    · exact Prod.ext xa yb
  · rintro ⟨g,a,b⟩ h _
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at h
    have ca : a.Coprime (g*N) := h.2.1.2.2.2.1
    have cb : b.Coprime (g*N) := h.2.2.2.2.2.1
    change moebius g ^ 2 * (moebius a * moebius b) = moebius (g*a) * moebius (g*b)
    rw [isMultiplicative_moebius.map_mul_of_coprime (ca.coprime_dvd_right (dvd_mul_right _ _)).symm,
        isMultiplicative_moebius.map_mul_of_coprime (cb.coprime_dvd_right (dvd_mul_right _ _)).symm]
    ring
