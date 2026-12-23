import Mathlib

theorem Conjectures.CenterManuscripts.PlaneConicParametrization : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); ∀ l, absq l → (poly l).totalDegree ≤ 2 → par l) := by
  classical
  have coeff (p : MvPolynomial (Fin 2) ℤ) (hp : p.totalDegree ≤ 2) :
      ∃ a b c d e f : ℤ, p = MvPolynomial.C a * MvPolynomial.X 0 ^ 2 + MvPolynomial.C b * MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.C c * MvPolynomial.X 1 ^ 2 + MvPolynomial.C d * MvPolynomial.X 0 + MvPolynomial.C e * MvPolynomial.X 1 + MvPolynomial.C f := by
    let c (i j : ℕ) (m : Fin 2 →₀ ℕ) := if m 0 = i ∧ m 1 = j then p.coeff m else 0
    let a (i j : ℕ) := ∑ m ∈ p.support, c i j m
    refine ⟨a 2 0, a 1 1, a 0 2, a 1 0, a 0 1, a 0 0, ?_⟩
    refine (MvPolynomial.as_sum p).trans ?_
    simp only [a, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro m hm
    have h := (MvPolynomial.le_totalDegree hm).trans hp
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp only [c]
    generalize m 0 = i, m 1 = j at h ⊢
    have h0 : i ≤ 2 := by omega
    have h1 : j ≤ 2 := by omega
    interval_cases i <;> interval_cases j <;> simp [mul_assoc] at h ⊢
  have solve {k E : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E]
      (u : E) (hu : Transcendental k u) (a b c d e f : k)
      (good : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0) :
      let A := algebraMap k E
      ∃ x y : E, A a*x^2 + A b*x*y + A c*y^2 + A d*x + A e*y + A f = 0 ∧
        ¬ (IsAlgebraic k x ∧ IsAlgebraic k y) := by
    intro A
    have root (r s t : k) (hr : r ≠ 0 ∨ s ≠ 0) : ∃ z, r*z^2 + s*z + t = 0 := by
      by_cases h : r = 0
      · have hs := hr.resolve_left (not_not.mpr h)
        refine ⟨-t/s,?_⟩
        rw [h,zero_mul,zero_add,mul_div_cancel₀ _ hs,neg_add_cancel]
      obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (s^2 - 4*r*t) (show 0 < 2 by decide)
      refine ⟨(w-s)/(2*r),?_⟩
      field_simp
      linear_combination hw
    have ca (w : k) : IsAlgebraic k (A w) := isAlgebraic_algebraMap w
    have side (p q r s t w : k) (h : p ≠ 0 ∨ q ≠ 0 ∨ r = 0 ∧ t ≠ 0) :
        ∃ x y : E, A p*x^2 + A q*x*y + A r*y^2 + A s*x + A t*y + A w = 0 ∧
          ¬ (IsAlgebraic k x ∧ IsAlgebraic k y) := by
      have hr : ∃ z, p*z^2+q*z+r=0 := by
        by_cases h0 : p ≠ 0 ∨ q ≠ 0
        · exact root _ _ _ h0
        push Not at h0
        exact ⟨0,by simp [((h.resolve_left (not_not.mpr h0.1)).resolve_left (not_not.mpr h0.2)).1]⟩
      obtain ⟨z,hz⟩ := hr
      let B := 2*p*z+q
      let C := s*z+t
      have hv : ∃ v y : E, A p*v^2+A s*v+A w+(A B*v+A C)*y=0 ∧
          ¬ (IsAlgebraic k v ∧ IsAlgebraic k y) := by
        by_cases H : A B*u+A C = 0
        · have hb : B = 0 := by
            by_contra hn
            have hne := (map_ne_zero_iff A (algebraMap k E).injective).mpr hn
            have heq : u = A (-C/B) := by
              rw [map_div₀,map_neg,eq_div_iff hne,mul_comm]
              exact eq_neg_of_add_eq_zero_left H
            exact hu (heq.symm ▸ ca _)
          have hc : C = 0 := by
            rw [hb,map_zero,zero_mul,zero_add] at H
            exact (map_eq_zero_iff A (algebraMap k E).injective).mp H
          obtain ⟨v,hv⟩ := root p s w (by
            by_contra! h0
            have hq : q = 0 := by simpa [B,h0.1] using hb
            have ht : t = 0 := by simpa [C,h0.2] using hc
            simp [h0.1,hq,ht] at h)
          refine ⟨A v,u,?_,fun h0 => hu h0.2⟩
          simpa [hb,hc] using congrArg A hv
        · refine ⟨u,-(A p*u^2+A s*u+A w)/(A B*u+A C),?_,fun h0 => hu h0.1⟩
          rw [mul_div_cancel₀ _ H,add_neg_cancel]
      obtain ⟨v,y,hv,htr⟩ := hv
      refine ⟨v+A z*y,y,?_,?_⟩
      · have hzero := congrArg A hz
        simp only [map_add,map_mul,map_pow,map_zero] at hzero
        simp only [B,C,map_add,map_mul,map_ofNat] at hv
        linear_combination hv + y^2 * hzero
      · intro h0
        apply htr
        exact ⟨by simpa only [add_sub_cancel_right] using h0.1.sub ((ca z).mul h0.2),h0.2⟩
    by_cases h : a ≠ 0 ∨ b ≠ 0 ∨ c = 0 ∧ e ≠ 0
    · exact side a b c d e f h
    have h' : c ≠ 0 ∨ b ≠ 0 ∨ a = 0 ∧ d ≠ 0 := by tauto
    obtain ⟨y,x,hxy,hn⟩ := side c b a e d f h'
    exact ⟨x,y,by linear_combination hxy,fun ⟨hx,hy⟩ => hn ⟨hy,hx⟩⟩
  intro poly Z absq K par l hi hdeg
  obtain ⟨a,b,c,d,e,f,hp⟩ := coeff (poly l) hdeg
  have good : (a:K) ≠ 0 ∨ (b:K) ≠ 0 ∨ (c:K) ≠ 0 ∨ (d:K) ≠ 0 ∨ (e:K) ≠ 0 := by
    by_contra! hh
    simp only [Int.cast_eq_zero] at hh
    obtain ⟨ha,hb,hc,hd,he⟩ := hh
    change Irreducible (MvPolynomial.map (Int.castRingHom K) (poly l)) at hi
    simp only [hp,ha,hb,hc,hd,he,map_zero,zero_mul,zero_add,MvPolynomial.map_C] at hi
    by_cases h : Int.castRingHom K f = 0
    · rw [h,map_zero] at hi
      exact hi.ne_zero rfl
    · exact hi.not_isUnit ((isUnit_iff_ne_zero.mpr h).map MvPolynomial.C)
  obtain ⟨x,y,hxy,htr⟩ := solve (RatFunc.X : RatFunc K) (RatFunc.transcendental_X (K := K)) a b c d e f good
  refine ⟨x,y,?_,htr⟩
  rw [hp]
  simpa [MvPolynomial.aeval_C] using hxy
