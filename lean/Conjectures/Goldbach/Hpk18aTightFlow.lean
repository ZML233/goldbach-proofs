import Mathlib

set_option maxHeartbeats 1600000 in
theorem Conjectures.Goldbach.Hpk18aTightFlow : (by
  classical
  exact
    ∀ (V : Finset ℕ) (E : Finset (ℕ × ℕ)) (A : Finset ℕ),
    E ⊆ V ×ˢ V → A ⊆ V →
    let Q := fun f : ℕ → ℤ => ∑ e ∈ E, (f e.1 - f e.2)^2
    let D := fun (p : ℕ × ℕ → ℤ) (i : ℕ) =>
      (∑ e ∈ E, if e.1 = i then p e else 0) - (∑ e ∈ E, if e.2 = i then p e else 0)
    let K := fun p : ℕ × ℕ → ℤ => ∑ e ∈ E, (p e)^2 / 4

    ∀ h : ℕ → ℕ, ∃ (f : ℕ → ℤ) (p : ℕ × ℕ → ℤ),
      (∀ i ∈ V, 0 ≤ f i) ∧ (∀ i ∈ A, f i = h i) ∧
      (∀ i ∈ V \ A, D p i = 0) ∧
      Q f + K p = (∑ i ∈ A, (h i : ℤ) * D p i) ∧
      ∀ g : ℕ → ℤ, (∀ i ∈ A, g i = h i) → Q f ≤ Q g) := by
  classical
  intro V E A he ha Q D K h
  let grad (x : ℕ → ℤ) (e : ℕ × ℕ) := x e.1 - x e.2
  let test (x : ℕ → ℤ) := (∀ i, x i = 0 ∨ x i = 1) ∧ ∃ b, ∀ i ∈ A, x i = b
  let dot (p : ℕ × ℕ → ℤ) (x : ℕ → ℤ) := ∑ e ∈ E, p e * grad x e
  let val (U : Finset (ℕ × ℕ)) (p : ℕ × ℕ → ℤ) (x : ℕ → ℤ) :=
    dot p x + ∑ e ∈ U, grad x e ^ 2
  have edge (a b c d : ℤ) :
      (max a c - max b d)^2 + (min a c - min b d)^2 ≤ (a-b)^2 + (c-d)^2 := by
    rcases le_total a c with x|x <;> rcases le_total b d with y|y
    · rw [max_eq_right x, max_eq_right y, min_eq_left x, min_eq_left y, add_comm]
    · rw [max_eq_right x, max_eq_left y, min_eq_left x, min_eq_right y]
      nlinarith [mul_nonneg (sub_nonneg.mpr x) (sub_nonneg.mpr y)]
    · rw [max_eq_left x, max_eq_right y, min_eq_right x, min_eq_left y]
      nlinarith [mul_nonneg (sub_nonneg.mpr x) (sub_nonneg.mpr y)]
    · rw [max_eq_left x, max_eq_left y, min_eq_right x, min_eq_right y]
  have choose (U : Finset (ℕ × ℕ)) (p : ℕ × ℕ → ℤ) (a : ℕ × ℕ)
      (pos : ∀ x, test x → 0 ≤ val U p x + (grad x a)^2) :
      ∃ t : ℤ, -1 ≤ t ∧ t ≤ 1 ∧ ∀ x, test x → 0 ≤ val U p x + t * grad x a := by
    by_cases ok : ∀ x, test x → 0 ≤ val U p x
    · exact ⟨0,by decide,by decide,fun x hx => by simpa using ok x hx⟩
    push Not at ok
    obtain ⟨x,hx,bad⟩ := ok
    have unit (z : ℕ → ℤ) (hz : test z) :
        grad z a = -1 ∨ grad z a = 0 ∨ grad z a = 1 := by
      have := hz.1 a.1
      have hh := hz.1 a.2
      unfold grad
      omega
    have nz : grad x a ≠ 0 := by
      intro hz
      have ht := pos x hx
      rw [hz] at ht
      norm_num at ht
      omega
    have sign := unit x hx
    refine ⟨grad x a,by omega,by omega,?_⟩
    intro y hy
    have py := pos y hy
    by_cases op : grad x a + grad y a = 0
    · let u := fun i => max (x i) (y i)
      let v := fun i => min (x i) (y i)
      obtain ⟨b,hb⟩ := hx.2
      obtain ⟨c,hc⟩ := hy.2
      have hu : test u := by
        refine ⟨fun i => ?_,max b c,fun i hi => by simp [u,hb i hi,hc i hi]⟩
        unfold u
        have := hx.1 i
        have hh := hy.1 i
        omega
      have hv : test v := by
        refine ⟨fun i => ?_,min b c,fun i hi => by simp [v,hb i hi,hc i hi]⟩
        unfold v
        have := hx.1 i
        have hh := hy.1 i
        omega
      have both : grad u a = 0 ∧ grad v a = 0 := by
        have x1 := hx.1 a.1
        have x2 := hx.1 a.2
        have y1 := hy.1 a.1
        have y2 := hy.1 a.2
        unfold grad at nz op ⊢
        unfold u v
        omega
      have pu := pos u hu
      have pv := pos v hv
      rw [both.1] at pu
      rw [both.2] at pv
      have modl : dot p u + dot p v = dot p x + dot p y := by
        unfold dot
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro e _
        rw [← mul_add, ← mul_add]
        congr 1
        unfold grad u v
        omega
      have sub : val U p u + val U p v ≤ val U p x + val U p y := by
        unfold val
        rw [add_add_add_comm, modl]
        conv => rhs; rw [add_add_add_comm]
        apply add_le_add le_rfl
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ => edge _ _ _ _
      have xy : grad x a * grad y a = -1 := by
        rcases sign with q|q|q
        · rw [q, show grad y a = 1 by omega]; decide
        · contradiction
        · rw [q, show grad y a = -1 by omega]; decide
      rw [xy]
      norm_num at pu pv
      omega
    · have eq : grad x a * grad y a = grad y a ^ 2 := by
        rcases unit y hy with q|q|q
        · rw [q,show grad x a = -1 by omega]; decide
        · rw [q]; ring
        · rw [q,show grad x a = 1 by omega]; decide
      rwa [eq]
  have roundFlow (U : Finset (ℕ × ℕ)) (hu : U ⊆ E) (p : ℕ × ℕ → ℤ)
      (hp : ∀ x, test x → 0 ≤ val U p x) :
      ∃ q : ℕ × ℕ → ℤ, (∀ x, test x → 0 ≤ dot q x) ∧
        ∀ e, (e ∉ U → q e = p e) ∧ p e - 1 ≤ q e ∧ q e ≤ p e + 1 := by
    induction U using Finset.induction_on generalizing p with
    | empty =>
      exact ⟨p,fun x hx => by simpa [val] using hp x hx,fun e => by simp⟩
    | @insert a U ha ih =>
      obtain ⟨t,tl,tr,ht⟩ := choose U p a (by
        intro x hx
        have w := hp x hx
        unfold val at w ⊢
        rw [Finset.sum_insert ha] at w
        omega)
      let p' := fun e => p e + if e = a then t else 0
      have ae : a ∈ E := hu (Finset.mem_insert_self _ _)
      have good : ∀ x, test x → 0 ≤ val U p' x := by
        intro x hx
        have w : dot p' x = dot p x + t * grad x a := by
          unfold dot p'
          simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
            Finset.sum_ite_eq', ite_eq_left ae]
        unfold val
        rw [w]
        have htx := ht x hx
        unfold val at htx
        omega
      obtain ⟨q,hq,bd⟩ := ih ((Finset.subset_insert _ _).trans hu) p' good
      refine ⟨q,hq,fun e => ?_⟩
      by_cases hh : e = a
      · subst e
        rw [(bd a).1 ha]
        simp [p']
        omega
      · simpa [p',hh] using bd e
  let pin := fun g : ℕ → ℤ => ∀ i ∈ A, g i = (h i : ℤ)
  have ex : ∃ n : ℕ, ∃ g, pin g ∧ (Q g).toNat = n :=
    ⟨_,fun i => (h i : ℤ),fun _ _ => rfl,rfl⟩
  obtain ⟨w,hw,ew⟩ := Nat.find_spec ex
  let f := fun i => max 0 (w i)
  have hf : pin f := fun i hi => by simp [f,hw i hi]
  have opt (g : ℕ → ℤ) (hg : pin g) : Q f ≤ Q g := by
    have hmin : Nat.find ex ≤ (Q g).toNat := Nat.find_min' ex ⟨g,hg,rfl⟩
    have ng : 0 ≤ Q g := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have best : Q w ≤ Q g := by omega
    refine le_trans ?_ best
    apply Finset.sum_le_sum
    intro e _
    have u := edge 0 0 (w e.1) (w e.2)
    unfold f
    nlinarith [sq_nonneg (min 0 (w e.1) - min 0 (w e.2))]
  let p := fun e => 2 * grad f e
  have cuts (x : ℕ → ℤ) (hx : test x) : 0 ≤ val E p x := by
    obtain ⟨b,hb⟩ := hx.2
    let g := fun i => f i + x i - b
    have eq : Q g = Q f + val E p x := by
      unfold Q val dot
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      unfold g p grad
      ring
    have le := opt g (fun i hi => by simp [g,hb i hi,hf i hi])
    omega
  obtain ⟨q,hq,bounds⟩ := roundFlow E (Finset.Subset.refl _) p cuts
  have div (i : ℕ) (hi : i ∈ V \ A) : D q i = 0 := by
    have ni := (Finset.mem_sdiff.mp hi).2
    let x := fun j : ℕ => if j = i then (1 : ℤ) else 0
    have ax : ∀ j ∈ A, x j = 0 := by
      intro j hj
      have ne : j ≠ i := fun eq => ni (eq ▸ hj)
      simp [x,ne]
    have hx : test x := ⟨fun j => by by_cases heq : j = i <;> simp [x,heq],0,ax⟩
    have lx := hq x hx
    have ux := hq (fun j => 1-x j)
      ⟨fun j => by by_cases heq : j = i <;> simp [x,heq],1,fun j hj => by simp [ax j hj]⟩
    have inv : dot q (fun j => 1-x j) = - dot q x := by
      unfold dot
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro e _
      unfold grad
      ring
    have eq : dot q x = D q i := by
      unfold dot D
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro e _
      simp [grad,x,mul_sub,mul_ite]
    omega
  refine ⟨f,q,fun _ _ => le_max_left _ _,hf,div,?_,opt⟩
  have transfer : (∑ i ∈ V, f i * D q i) = dot q f := by
    unfold D dot
    simp_rw [mul_sub, Finset.mul_sum]
    rw [Finset.sum_sub_distrib, Finset.sum_comm, Finset.sum_comm (s := V) (t := E),
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e hm
    obtain ⟨x,y⟩ := Finset.mem_product.mp (he hm)
    simp only [grad, mul_ite, mul_zero, Finset.sum_ite_eq, ite_eq_left x, ite_eq_left y]
    ring
  have interior : (∑ i ∈ V \ A, f i * D q i) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [div i hi,mul_zero]
  rw [← Finset.sum_sdiff ha, interior, zero_add] at transfer
  have dual : Q f + K q = dot q f := by
    unfold Q K dot
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    change (grad f e)^2 + (q e)^2 / 4 = q e * grad f e
    have bd := (bounds e).2
    unfold p at bd
    have eq : q e = 2*grad f e - 1 ∨ q e = 2*grad f e ∨ q e = 2*grad f e + 1 := by omega
    rcases eq with u|u|u
    · have w1 : (q e)^2 = 4*(q e * grad f e - grad f e ^ 2) + 1 := by rw [u]; ring
      omega
    · have w1 : (q e)^2 = 4*(q e * grad f e - grad f e ^ 2) := by rw [u]; ring
      omega
    · have w1 : (q e)^2 = 4*(q e * grad f e - grad f e ^ 2) + 1 := by rw [u]; ring
      omega
  rw [dual, ← transfer]
  exact Finset.sum_congr rfl fun i hi => by rw [hf i hi]
