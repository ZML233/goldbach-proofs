import Mathlib

open Finset
private lemma first_q {q m : ℕ} (hp : q.Prime) (hm : 2 ≤ m) (hl : q ≤ m.minFac) :
    (q*m).minFac = q := by
  apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right ..))
  have h : q*m ≠ 1 := by nlinarith [hp.two_le]
  refine (Nat.le_minFac.mpr ?_).resolve_left h
  intro p hpp hd
  rcases hpp.dvd_or_dvd hd with H|H
  · exact ((Nat.dvd_prime hp).mp H |>.resolve_left hpp.ne_one).ge
  · exact hl.trans (Nat.minFac_le_of_dvd hpp.two_le H)

private lemma not_sq_vw {v w : ℕ} (hv : v.Prime) (hw : w.Prime) (h : v < w) :
    ¬IsSquare (v*w) := by
  rintro ⟨z,hz⟩
  have hp : v ∣ z := (hv.dvd_or_dvd (show v ∣ z*z by rw [←hz]; exact dvd_mul_right ..)).elim id id
  have hh : v*v ∣ v*w := by rw [hz]; exact Nat.mul_dvd_mul hp hp
  exact h.ne (((Nat.dvd_prime hw).mp ((Nat.mul_dvd_mul_iff_left hv.pos).mp hh)).resolve_left hv.ne_one)

theorem Conjectures.Goldbach.RoughJointChargeFibers : (by
  classical
  exact
    let I := fun N : ℕ => (Finset.Ico 2 N).filter (fun n => (N-n).Prime)
    let a := fun N n : ℕ =>
      if ¬ n.Prime ∧ n.minFac^3 < N ∧ N ≤ n.minFac^4 then (1/2:ℝ) else 0
    let s := fun N n : ℕ =>
      if ∃ u v w : ℕ, u.Prime ∧ v.Prime ∧ w.Prime ∧ u < v ∧ v < w ∧
        n = u*v*w ∧ u^4 ≤ N ∧ N < u^5 ∧ N < (u*v)^2 ∧
        (u*v).Coprime N ∧ N < 3*n ∧ 3*n < 2*N then (12/25:ℝ) else 0
    let A := fun N q m : ℕ =>
      q^3 < N ∧ N ≤ q^4 ∧ 2 ≤ m ∧ q ≤ m.minFac
    let S := fun N q m : ℕ =>
      q^4 ≤ N ∧ N < q^5 ∧ N < 3*(q*m) ∧ 3*(q*m) < 2*N ∧
      2 ≤ m ∧ ¬ m.Prime ∧ ¬ IsSquare m ∧
      N < (q*m.minFac)^2 ∧ (q*m.minFac).Coprime N
    let T := fun N q : ℕ =>
      (Finset.Ico 2 N).filter (fun m => q*m < N ∧ (N-q*m).Prime)
    ∀ N : ℕ,
      (∀ q m : ℕ, q.Prime → S N q m →
        q < m.minFac ∧ (m / m.minFac).Prime ∧ m.minFac < m / m.minFac) ∧
      (∑ n ∈ I N, (a N n + s N n)) =
      ∑ q ∈ (Finset.Ico 2 N).filter Nat.Prime,
        ((((T N q).filter (A N q)).card:ℝ) / 2 +
        (12/25:ℝ) * (((T N q).filter (S N q)).card:ℝ))) := by
  classical
  intro I a s A S T N
  have cond (q m) (hq : Nat.Prime q) (h : S N q m) :
      q < m.minFac ∧ (m / m.minFac).Prime ∧ m.minFac < m / m.minFac := by
    obtain ⟨h4,_,_,hN,hm,np,ns,hqv,_⟩ := h
    have hv : q < m.minFac := by
      by_contra! he
      have : (q*m.minFac)^2 ≤ (q*q)^2 := by gcongr
      rw [←sq,←pow_mul] at this
      norm_num at this
      omega
    have hp : 0 < m := by omega
    have hw := Nat.minFac_le_div hp np
    have he := Nat.mul_div_cancel' (Nat.minFac_dvd m)
    have hq0 := hq.pos
    have hv0 := Nat.minFac_pos m
    refine ⟨hv,?_,lt_of_le_of_ne hw ?_⟩
    · by_contra hn
      have hml := Nat.minFac_sq_le_self (show 0 < m/m.minFac by omega) hn
      have hl : m.minFac ≤ (m/m.minFac).minFac :=
        Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : m/m.minFac ≠ 1)).two_le
          (dvd_trans (Nat.minFac_dvd _) (Nat.div_dvd_of_dvd (Nat.minFac_dvd m)))
      have hh : (q*m.minFac)^2 ≤ q*m := by
        calc
          _ = q * (m.minFac * (q*m.minFac)) := by ring
          _ ≤ q * (m.minFac * (m/m.minFac)) := by
            have : q*m.minFac ≤ m/m.minFac := le_trans (by rw [sq]; gcongr <;> omega) hml
            gcongr
          _ = _ := by rw [he]
      omega
    · intro h
      exact ns ⟨m.minFac, by rw [←h] at he; exact he.symm⟩
  refine ⟨cond,?_⟩
  let P := (Ico 2 N).filter Nat.Prime
  let J := (I N).filter (fun n => ¬n.Prime)
  have pr (n) (hn : n ∈ I N) (hp : n.Prime) : a N n + s N n = 0 := by
    have hh (u v w : ℕ) (hu : u.Prime) (hv : v.Prime) (hw : w.Prime) : n ≠ u*v*w := by
      rintro rfl
      exact Nat.not_prime_mul (by nlinarith [hu.two_le,hv.two_le]) hw.ne_one hp
    unfold a s
    rw [ite_eq_right (by tauto : ¬ (¬ n.Prime ∧ n.minFac^3 < N ∧ N ≤ n.minFac^4)),
       ite_eq_right (by rintro ⟨u,v,w,hu,hv,hw,_,_,e,_⟩; exact hh u v w hu hv hw e),add_zero]
  have hj : ∑ n ∈ I N, (a N n + s N n) = ∑ n ∈ J, (a N n + s N n) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro n hn h
    exact pr n hn (by by_contra hp; exact h (mem_filter.mpr ⟨hn,hp⟩))
  have map (n) (hn : n ∈ J) : n.minFac ∈ P := by
    obtain ⟨hn,_⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Ico.mp (mem_filter.mp hn).1
    have hp := Nat.minFac_prime (show n ≠ 1 by omega)
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hp.two_le,(Nat.minFac_le (by omega)).trans_lt hu⟩,hp⟩
  rw [hj,←sum_fiberwise_of_maps_to (g:=Nat.minFac) map]
  apply sum_congr rfl
  intro q hq
  have hp := (mem_filter.mp hq).2
  have hq0 := hp.pos
  have hp2 := hp.two_le
  let R := (T N q).filter (fun m => q ≤ m.minFac)
  have eq : (∑ m ∈ R,(a N (q*m)+s N (q*m))) =
      ∑ n ∈ J.filter (fun n => n.minFac = q), (a N n+s N n) := by
    apply sum_bij (fun m _ => q*m)
    · intro m hm
      obtain ⟨hm,hl⟩ := mem_filter.mp hm
      obtain ⟨h,ht⟩ := mem_filter.mp hm
      have hm2 := (mem_Ico.mp h).1
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_Ico.mpr ⟨by nlinarith,ht.1⟩,ht.2⟩,Nat.not_prime_mul hp.ne_one (by omega)⟩,
        first_q hp hm2 hl⟩
    · intro m _ k _ e; exact Nat.eq_of_mul_eq_mul_left hq0 e
    · intro n hn
      obtain ⟨hn,he⟩ := mem_filter.mp hn
      obtain ⟨hn,np⟩ := mem_filter.mp hn
      obtain ⟨hi,ht⟩ := mem_filter.mp hn
      obtain ⟨h,h'⟩ := mem_Ico.mp hi
      have h0 : 0 < n := by omega
      have hm : q * (n/q) = n := Nat.mul_div_cancel' (he ▸ Nat.minFac_dvd n)
      have he' : q ≤ n/q := by rw [←he]; exact Nat.minFac_le_div h0 np
      refine ⟨n/q,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,?_⟩,by rw [hm]; tauto⟩,?_⟩,hm⟩
      · exact (Nat.div_le_self _ _).trans_lt h'
      · rw [←he]
        exact Nat.minFac_le_of_dvd (Nat.minFac_prime (by rw [he]; omega : n/n.minFac ≠ 1)).two_le
          (dvd_trans (Nat.minFac_dvd _) (Nat.div_dvd_of_dvd (Nat.minFac_dvd _)))
    · intros; rfl
  rw [←eq,sum_add_distrib]
  congr 1
  · have ha : (R.filter (A N q)) = (T N q).filter (A N q) := by
      ext m; simp [R,A]; tauto
    have hh (m) (hm : m ∈ R) : a N (q*m) = if A N q m then 1/2 else 0 := by
      obtain ⟨ht,hl⟩ := mem_filter.mp hm
      have hm2 := (mem_Ico.mp (mem_filter.mp ht).1).1
      simp [a,A,first_q hp hm2 hl, Nat.not_prime_mul hp.ne_one (show m ≠ 1 by omega),hm2,hl]
    rw [sum_congr rfl hh,←sum_filter,ha,sum_const,nsmul_eq_mul]; ring
  · have ha : (R.filter (S N q)) = (T N q).filter (S N q) := by
      ext m
      simp only [R,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(cond q m hp h.2).1.le⟩,h.2⟩⟩
    have hh (m) (hm : m ∈ R) : s N (q*m) = if S N q m then 12/25 else 0 := by
      obtain ⟨ht,hl⟩ := mem_filter.mp hm
      have hm2 := (mem_Ico.mp (mem_filter.mp ht).1).1
      unfold s
      apply if_congr _ rfl rfl
      constructor
      · rintro ⟨u,v,w,hu,hv,hw,h1,h2,he,h4,h5,h6,h7,h8,h9⟩
        rw [mul_assoc] at he
        have hf := first_q hv hw.two_le (by rw [hw.minFac_eq]; exact h2.le)
        have h1' : 2 ≤ v*w := by nlinarith [hv.two_le,hw.two_le]
        have heq : q = u := by
          rw [←first_q hp hm2 hl,he,first_q hu h1' (by rw [hf]; exact h1.le)]
        subst u
        have he' := Nat.eq_of_mul_eq_mul_left hq0 he
        subst m
        unfold S; rw [hf]
        exact ⟨h4,h5,h8,h9,hm2,Nat.not_prime_mul hv.ne_one hw.ne_one,not_sq_vw hv hw h2,h6,h7⟩
      · intro h
        obtain ⟨hv,hw,hl'⟩ := cond q m hp h
        exact ⟨q,m.minFac,m/m.minFac,hp,Nat.minFac_prime (by omega),hw,hv,hl',
          by rw [mul_assoc,Nat.mul_div_cancel' (Nat.minFac_dvd m)],h.1,h.2.1,h.2.2.2.2.2.2.2.1,
          h.2.2.2.2.2.2.2.2,h.2.2.1,h.2.2.2.1⟩
    rw [sum_congr rfl hh,←sum_filter,ha,sum_const,nsmul_eq_mul]; ring
