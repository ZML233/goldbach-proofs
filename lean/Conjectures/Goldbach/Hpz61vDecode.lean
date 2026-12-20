import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Hpz61vDecode : (by
  classical
  exact
    ∀ P B n : ℕ, B < (P+1)^3 → 2 ≤ n → n ≤ B → ¬ Nat.Prime n →
      ((∀ p : ℕ, Nat.Prime p → p ∣ n → P < p) ↔
        ∃! z : ℕ × ℕ, Nat.Prime z.1 ∧ Nat.Prime z.2 ∧ z.1 ≤ z.2 ∧
          P < z.1 ∧ z.2 ≤ B / (P+1) ∧ z.1 * z.2 = n)) := by
  classical
  intro P B n hB hn le comp
  have factor (m) (h : 2 ≤ m) (c : ¬Nat.Prime m) :
      ∃ a b, Nat.Prime a ∧ 2 ≤ b ∧ a*b = m := by
    obtain ⟨b,e⟩ := Nat.minFac_dvd m
    have p := Nat.minFac_prime (show m ≠ 1 by omega)
    refine ⟨m.minFac,b,p,?_,e.symm⟩
    by_contra! l
    rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
    · simp at e;omega
    · rw [mul_one] at e
      exact c (by rw [← e] at p; exact p)
  constructor
  · intro h
    obtain ⟨a,b,pa,b2,e⟩ := factor n hn comp
    have ap := h a pa ⟨b,e.symm⟩
    have pb : Nat.Prime b := by
      by_contra bad
      obtain ⟨x,y,px,y2,t⟩ := factor b b2 bad
      have z : a*(x*y) = n := by rw [t,e]
      have xp := h x px ⟨a*y,by rw [← z];ring⟩
      have yp := h y.minFac (Nat.minFac_prime (by omega)) ((Nat.minFac_dvd y).trans
        (show y ∣ n by rw [← z];exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _))
      have yb := Nat.minFac_le (show 0 < y by omega)
      have u : (P+1)^3 ≤ n := by
        rw [← z,show (P+1)^3 = (P+1)*((P+1)*(P+1)) by ring]
        exact Nat.mul_le_mul ap (Nat.mul_le_mul xp (by omega))
      omega
    have bp := h b pb ⟨a,by rw [← e,mul_comm]⟩
    have uniq (x y : ℕ) (px : Nat.Prime x) (py : Nat.Prime y) (t : x*y=n) (l : x ≤ y) : x = n.minFac := by
      have s := Nat.minFac_prime (show n ≠ 1 by omega)
      have d := Nat.minFac_le_of_dvd px.two_le (show x ∣ n from ⟨y,t.symm⟩)
      have g : n.minFac ∣ x*y := by rw [t];exact Nat.minFac_dvd _
      rcases s.dvd_mul.mp g with i|i
      · exact ((Nat.prime_dvd_prime_iff_eq s px).mp i).symm
      have := (Nat.prime_dvd_prime_iff_eq s py).mp i
      omega
    have make (x y : ℕ) (px : Nat.Prime x) (py : Nat.Prime y) (t : x*y=n) (l : x ≤ y) (u : P < x) :
        Nat.Prime x ∧ Nat.Prime y ∧ x ≤ y ∧ P < x ∧ y ≤ B/(P+1) ∧ x*y=n := by
      refine ⟨px,py,l,u,(Nat.le_div_iff_mul_le (by omega : 0 < P+1)).mpr ?_,t⟩
      rw [mul_comm]
      exact (Nat.mul_le_mul_right y u).trans (t.trans_le le)
    have ex : ∃ z : ℕ × ℕ, z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ P < z.1 ∧ z.2 ≤ B/(P+1) ∧ z.1*z.2=n := by
      rcases le_total a b with l|l
      · exact ⟨(a,b),make a b pa pb e l ap⟩
      exact ⟨(b,a),make b a pb pa ((mul_comm _ _).trans e) l bp⟩
    obtain ⟨z,hz⟩ := ex
    refine ⟨z,hz,?_⟩
    rintro w ⟨p,q,l,_,_,m⟩
    obtain ⟨r,s,k,_,_,f⟩ := hz
    have d := (uniq _ _ p q m l).trans (uniq _ _ r s f k).symm
    rw [d] at m
    exact Prod.ext d (Nat.eq_of_mul_eq_mul_left r.pos (m.trans f.symm))
  · rintro ⟨z,⟨p,q,l,u,_,e⟩,_⟩ a ha m
    rw [← e] at m
    rcases ha.dvd_mul.mp m with d|d
    · rwa [(Nat.prime_dvd_prime_iff_eq ha p).mp d]
    rw [(Nat.prime_dvd_prime_iff_eq ha q).mp d]
    omega
