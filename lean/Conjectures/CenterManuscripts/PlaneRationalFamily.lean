import Mathlib

theorem Conjectures.CenterManuscripts.PlaneRationalFamily : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let K := ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); ∀ l, par l → ∀ S : Finset (ℚ × ℚ), ∃ u ∈ Z l, u ∉ S) := by
  classical
  intro poly Z
  dsimp only
  intro l h S
  obtain ⟨x,y,hxy,hnot⟩ := h
  have hconst (q : ℚ) : IsAlgebraic ℚ (RatFunc.C q) := by
    have ce : (RatFunc.C : ℚ →+* RatFunc ℚ) = algebraMap ℚ (RatFunc ℚ) := Subsingleton.elim _ _
    rw [ce]
    exact isAlgebraic_algebraMap (A := RatFunc ℚ) q
  let f := RingHom.id ℚ
  let V := fun (a : ℚ) (u : RatFunc ℚ) => u.num.eval₂ f a / u.denom.eval₂ f a
  have hn (p : Polynomial ℚ) (hp : p ≠ 0) :
      ∀ᶠ a in Filter.cofinite, p.eval₂ f a ≠ 0 := by
    apply Filter.eventually_cofinite.mpr
    apply (p.roots.toFinset.finite_toSet).subset
    intro a ha
    change ¬ p.eval₂ f a ≠ 0 at ha
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp]
    simpa [Polynomial.IsRoot,f] using not_not.mp ha
  have hd (u : RatFunc ℚ) := hn u.denom (RatFunc.denom_ne_zero u)
  have hC (a c : ℚ) : V a (RatFunc.C c) = c := RatFunc.eval_C f a
  have ha (u v : RatFunc ℚ) :
      ∀ᶠ a in Filter.cofinite, V a (u+v) = V a u + V a v := by
    filter_upwards [hd u, hd v] with a hu hv
    exact RatFunc.eval_add f a hu hv
  have hm (u v : RatFunc ℚ) :
      ∀ᶠ a in Filter.cofinite, V a (u*v) = V a u * V a v := by
    filter_upwards [hd u, hd v] with a hu hv
    exact RatFunc.eval_mul f a hu hv
  let e := MvPolynomial.aeval ![x,y] (R := ℤ)
  let g := fun a => MvPolynomial.aeval ![V a x,V a y] (R := ℤ)
  have hp (p : MvPolynomial (Fin 2) ℤ) :
      ∀ᶠ a in Filter.cofinite, V a (e p) = g a p := by
    induction p using MvPolynomial.induction_on with
    | C z =>
      apply Filter.Eventually.of_forall
      intro a
      simp only [e,g,MvPolynomial.aeval_C,algebraMap_int_eq]
      simpa using hC a z
    | add p q ip iq =>
      filter_upwards [ip,iq,ha (e p) (e q)] with a h1 h2 h3
      rw [map_add,map_add,h3,h1,h2]
    | mul_X p i ip =>
      filter_upwards [ip,hm (e p) (e (MvPolynomial.X i))] with a h1 h2
      rw [map_mul,map_mul,h2,h1]
      fin_cases i <;> simp [e,g]
  have hgood (u : RatFunc ℚ) (c : ℚ) (h : u ≠ RatFunc.C c) :
      ∀ᶠ a in Filter.cofinite, V a u ≠ c := by
    let w := u + RatFunc.C (-c)
    have hw : w ≠ 0 := by rw [show w = u - RatFunc.C c by rw [sub_eq_add_neg,← map_neg]]; exact sub_ne_zero.mpr h
    filter_upwards [hn w.num (RatFunc.num_ne_zero hw),hd w,ha u (RatFunc.C (-c))] with a h1 h2 h3
    have hu : V a w ≠ 0 := div_ne_zero h1 h2
    intro eq
    exact hu (h3.trans (by rw [eq,hC,add_neg_cancel]))
  have hout (s : Finset (ℚ × ℚ)) :
      ∀ᶠ a in Filter.cofinite, (V a x, V a y) ∉ s := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert u s h ih =>
      by_cases hx : x = RatFunc.C u.1
      · have hy : y ≠ RatFunc.C u.2 := by
          intro hy
          apply hnot
          exact ⟨hx.symm ▸ hconst u.1,hy.symm ▸ hconst u.2⟩
        filter_upwards [ih,hgood y u.2 hy] with a h1 h2
        exact fun hh => (Finset.mem_insert.mp hh).elim (fun eq => h2 (congrArg Prod.snd eq)) h1
      · filter_upwards [ih,hgood x u.1 hx] with a h1 h2
        exact fun hh => (Finset.mem_insert.mp hh).elim (fun eq => h2 (congrArg Prod.fst eq)) h1
  obtain ⟨a, hg, ho⟩ := ((hp (poly l)).and (hout S)).exists
  refine ⟨(V a x,V a y),?_,ho⟩
  change e (poly l) = 0 at hxy
  rw [hxy] at hg
  exact hg.symm.trans (RatFunc.eval_zero f a)
