import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Hpz68aPeaks : (by
  classical
  exact
    ∀ (P S : Finset ℕ) (n : ℕ) (A : Fin n → Finset ℕ) (r : Fin n → ℕ → ℕ)
        (g t : ℕ → ℚ) (b : Fin n → ℚ),
      (∀ p ∈ P, Nat.Prime p ∧ 0 ≤ g p) → (∀ i, A i ⊆ P ∧ 0 ≤ b i) →
      (∀ i, ∀ s ∈ S, t s ≤ ∑ p ∈ A i, if p ∣ r i p + s then g p else 0) →
      let d := fun i => (∏ p ∈ P \ A i, (p : ℚ))
      let C := fun i j => if ∀ p ∈ A i ∩ A j, r i p % p = r j p % p
        then ∏ p ∈ P \ (A i ∪ A j), (p : ℚ) else 0
      let H := (Finset.range (∏ p ∈ P, p)).filter fun x =>
        ∀ s ∈ S, t s ≤ ∑ p ∈ P, if p ∣ x+s then g p else 0
      let L := fun x : ℕ => ∑ i, if ∀ p ∈ A i, x % p = r i p % p then b i else 0
      (∀ i, d i ≤ (∑ j, C i j * b j) ∧ (0 < b i → d i = ∑ j, C i j * b j)) →
      (H.card : ℚ) = (∑ i, d i * b i) + ∑ x ∈ H, (1-L x)^2) := by
  classical

  have overlap :
    ∀ (P A B : Finset ℕ) (r s : ℕ → ℕ), (∀ p ∈ P, Nat.Prime p) →
      A ⊆ P → B ⊆ P →
      let I := Finset.range (∏ p ∈ P, p)
      let E := fun (T : Finset ℕ) (a : ℕ → ℕ) => I.filter (fun x => ∀ p ∈ T, x % p = a p % p)
      (E A r ∩ E B s).card =
        if ∀ p ∈ A ∩ B, r p % p = s p % p then ∏ p ∈ P \ (A ∪ B), p else 0 := by
    intro P A B r s prime ha hb I E
    split
    next ok =>
      let T := A ∪ B
      let D := ∏ p ∈ T, p
      let N := ∏ p ∈ P \ T, p
      have sub : T ⊆ P := Finset.union_subset ha hb
      have pos : 0 < D := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p h => (prime p (sub h)).ne_zero)
      have mul : N*D = ∏ p ∈ P, p := Finset.prod_sdiff sub
      let f := fun p => if p ∈ A then r p else s p
      have cop (p) (hp : p ∈ T) (q) (hq : q ∈ T) (ne : p ≠ q) : Nat.Coprime p q :=
        (prime p (sub hp)).coprime_iff_not_dvd.mpr fun d =>
          ne (((Nat.dvd_prime (prime q (sub hq))).mp d).resolve_left (prime p (sub hp)).ne_one)
      obtain ⟨a,h⟩ := Nat.chineseRemainderOfFinset f id T (fun p hp => (prime p (sub hp)).ne_zero)
        (fun {_} hp {_} hq ne => cop _ hp _ hq ne)
      have ar (p) (m : p ∈ A) : a % p = r p % p := by
        have e : a % p = f p % p := h p (Finset.mem_union_left _ m)
        simpa [f,m] using e
      have as' (p) (m : p ∈ B) : a % p = s p % p := by
        by_cases t : p ∈ A
        · exact (ar p t).trans (ok p (Finset.mem_inter.mpr ⟨t,m⟩))
        have e : a % p = f p % p := h p (Finset.mem_union_right _ m)
        simpa [f,t] using e
      have combine (x) (U : Finset ℕ) (su : U ⊆ T) (l : ∀ p ∈ U, Nat.ModEq p x a) :
          Nat.ModEq (∏ p ∈ U, p) x a := by
        induction U using Finset.induction_on with
        | empty => simp [Nat.ModEq,Nat.mod_one]
        | @insert p U m ih =>
          have u := (Finset.insert_subset_iff.mp su)
          have co : Nat.Coprime p (∏ q ∈ U, q) := Nat.coprime_prod_right_iff.mpr
            (fun q hq => cop _ u.1 _ (u.2 hq) (fun e => m (e.symm ▸ hq)))
          rw [Finset.prod_insert m]
          exact (Nat.modEq_and_modEq_iff_modEq_mul co).mp
            ⟨l _ (Finset.mem_insert_self _ _),ih u.2 (fun i t => l i (Finset.mem_insert_of_mem t))⟩
      have eq : E A r ∩ E B s = I.filter (fun i => i % D = a % D) := by
        ext i
        simp only [E,Finset.mem_inter,Finset.mem_filter]
        constructor
        · rintro ⟨⟨m,h1⟩,_,h2⟩
          refine ⟨m,combine i T (Finset.Subset.refl _) ?_⟩
          intro p hp
          rcases Finset.mem_union.mp hp with t|t
          · exact (h1 p t).trans (ar p t).symm
          exact (h2 p t).trans (as' p t).symm
        rintro ⟨m,t⟩
        have e (p) (u : p ∈ T) : i % p = a % p :=
          Nat.ModEq.of_dvd (show p ∣ D from Finset.dvd_prod_of_mem _ u) (show Nat.ModEq D i a from t)
        exact ⟨⟨m,fun p hp => (e p (Finset.mem_union_left _ hp)).trans (ar p hp)⟩,
          m,fun p hp => (e p (Finset.mem_union_right _ hp)).trans (as' p hp)⟩
      rw [eq]
      change _ = N
      rw [← Finset.card_range N]
      apply Finset.card_bij (fun i _ => i/D)
      · intro i hi
        have l := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul pos).mpr (by rw [mul];exact l))
      · intro i hi j hj e
        have t := Nat.div_add_mod i D
        rw [e,(Finset.mem_filter.mp hi).2,← (Finset.mem_filter.mp hj).2,Nat.div_add_mod] at t
        exact t.symm
      intro j hj
      have m := Nat.mod_lt a pos
      have v := Nat.mul_le_mul_right D (show j+1 ≤ N from Finset.mem_range.mp hj)
      rw [Nat.add_mul,one_mul,mul] at v
      refine ⟨a % D+j*D,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by simp⟩,?_⟩
      rw [Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt m,zero_add]
    next bad =>
      rw [Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
      intro i hi
      obtain ⟨l,t⟩ := Finset.mem_inter.mp hi
      apply bad
      intro p hp
      obtain ⟨u,v⟩ := Finset.mem_inter.mp hp
      exact ((Finset.mem_filter.mp l).2 p u).symm.trans ((Finset.mem_filter.mp t).2 p v)
  intro P S n A r g t b prime sub peak d C H L eq
  let I := Finset.range (∏ p ∈ P, p)
  let mem := fun i x => ∀ p ∈ A i, x % p = r i p % p
  let E := fun i => I.filter (mem i)
  have inc (i) : E i ⊆ H := by
    intro x hx
    obtain ⟨m,h⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨m,?_⟩
    intro s hs
    apply (peak i s hs).trans
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (sub i).1
      (f := fun p => if p ∣ x+s then g p else 0) (by
        intro p hp _
        split
        · exact (prime p hp).2
        exact le_rfl))
    apply Finset.sum_le_sum
    intro p hp
    have l : Nat.ModEq p x (r i p) := h p hp
    simp only [(l.add_right s).dvd_iff (dvd_refl p),le_refl]
  have size (i j) : ((E i ∩ E j).card:ℚ) = C i j := by
    have z := overlap P (A i) (A j) (r i) (r j) (fun p h => (prime p h).1) (sub i).1 (sub j).1
    unfold E mem I C
    rw [z]
    split <;> simp
  have single (i) : ((E i).card:ℚ) = d i := by
    simpa [d,C] using size i i
  let X := fun i x => if mem i x then b i else 0
  have restrict (i) : H.filter (mem i) = E i := by
    ext x
    constructor
    · intro h
      obtain ⟨m,k⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp m).1,k⟩
    intro h
    exact Finset.mem_filter.mpr ⟨inc i h,(Finset.mem_filter.mp h).2⟩
  have mass : (∑ x ∈ H, L x) = ∑ i, d i*b i := by
    unfold L
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    change (∑ x ∈ H, if mem i x then b i else 0) = _
    rw [← Finset.sum_filter,restrict,Finset.sum_const,nsmul_eq_mul,single]
  have pair (i j) : (∑ x ∈ H, X i x * X j x) = C i j * (b i*b j) := by
    have e : H.filter (fun x => mem i x ∧ mem j x) = E i ∩ E j := by
      rw [← restrict,← restrict]
      ext x
      simp only [Finset.mem_filter,Finset.mem_inter]
      tauto
    rw [← size,← nsmul_eq_mul,← Finset.sum_const,← e]
    conv => rhs; rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    unfold X
    by_cases u : mem i x <;> by_cases v : mem j x <;> simp [u,v]
  have energy : (∑ x ∈ H, L x^2) = ∑ i, d i*b i := by
    have e (x) : L x^2 = ∑ i, ∑ j, X i x * X j x := by
      rw [sq]
      simp only [← Finset.mul_sum,← Finset.sum_mul]
      rfl
    simp_rw [e]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    simp_rw [pair]
    rcases (sub i).2.eq_or_lt with z|z
    · simp [← z]
    rw [(eq i).2 z,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [sub_sq,one_pow,mul_one,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    nsmul_eq_mul,← Finset.mul_sum,mass,energy]
  ring
