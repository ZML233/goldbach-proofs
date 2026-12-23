import Mathlib

theorem Conjectures.CenterManuscripts.FieldConductorResidues : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K] (s : Finset K), Algebra.adjoin ℚ (↑s : Set K) = ⊤ → let A := Algebra.adjoin ℤ (↑s : Set K); let D := Algebra.adjoin ℤ ((↑s : Set K) ∪ {x : K | IsIntegral ℤ x}); ∃ c : ℕ, 0 < c ∧ (∀ z ∈ D, (c : K)*z ∈ A) ∧ ∃ P : Finset K, (∀ r ∈ P, r ∈ A) ∧ (∀ x : K, x ∈ A ↔ ∃ r ∈ P, ∃ z ∈ D, x = r + (c : K)*z) ∧ ∀ r ∈ P, ∀ t ∈ P, (∃ z ∈ D, r-t = (c : K)*z) → r = t) := by
  classical
  intro K _ _ s hs A D
  have hAD : A ≤ D := by
    apply Algebra.adjoin_le
    intro z hz
    exact Algebra.subset_adjoin (Or.inl hz)
  have hden : ∀ x : K, ∃ n : ℕ, 0 < n ∧ (n:K)*x ∈ A := by
    intro x
    have h : x ∈ Algebra.adjoin ℚ (↑s : Set K) := by rw [hs]; trivial
    refine Algebra.adjoin_induction
      (p := fun x _ => ∃ n : ℕ, 0 < n ∧ (n:K)*x ∈ A) ?_ ?_ ?_ ?_ h
    · intro y hy
      exact ⟨1,by decide,by simpa using (show y ∈ A from Algebra.subset_adjoin hy)⟩
    · intro q
      refine ⟨q.den, q.den_pos, ?_⟩
      have he := congrArg (algebraMap ℚ K) (Rat.den_mul_eq_num q)
      rw [map_mul, map_natCast, map_intCast] at he
      rw [he]
      exact A.intCast_mem q.num
    · rintro a b _ _ ⟨n, hn, en⟩ ⟨m, hm, em⟩
      refine ⟨n*m, Nat.mul_pos hn hm, ?_⟩
      rw [Nat.cast_mul, mul_add, mul_right_comm, mul_assoc (n:K) m b]
      exact A.add_mem (A.mul_mem en (A.natCast_mem m)) (A.mul_mem (A.natCast_mem n) em)
    · rintro a b _ _ ⟨n, hn, en⟩ ⟨m, hm, em⟩
      exact ⟨n*m, Nat.mul_pos hn hm, by rw [Nat.cast_mul, mul_mul_mul_comm]; exact A.mul_mem en em⟩
  let O := NumberField.RingOfIntegers K
  obtain ⟨t, ht⟩ := IsNoetherian.noetherian (⊤ : Submodule ℤ O)
  choose n hn en using hden
  let c := ∏ o ∈ t, n (o : K)
  have hc : 0 < c := Finset.prod_pos (fun i _ => hn _)
  have ho : ∀ x : K, IsIntegral ℤ x → (c:K)*x ∈ A := by
    intro x hx
    let y : O := ⟨x,hx⟩
    have hy : y ∈ Submodule.span ℤ (t : Set O) := by rw [ht]; trivial
    refine Submodule.span_induction (p := fun z _ => (c:K) * algebraMap O K z ∈ A)
      ?_ (by simp) ?_ ?_ hy
    · intro z hz
      have dd : n (z:K) ∣ c := Finset.dvd_prod_of_mem (fun w : O => n (w:K)) hz
      obtain ⟨k,hk⟩ := dd
      rw [hk, Nat.cast_mul, mul_right_comm]
      exact A.mul_mem (en (z:K)) (A.natCast_mem k)
    · intro a b _ _ ha hb
      rw [map_add, mul_add]
      exact A.add_mem ha hb
    · intro a b _ hb
      rw [zsmul_eq_mul, map_mul, map_intCast, mul_left_comm]
      exact A.mul_mem (A.intCast_mem a) hb
  have cd : ∀ z ∈ D, (c:K)*z ∈ A := by
    let B := fun y : K => ∀ o : K, IsIntegral ℤ o → (c:K)*(o*y) ∈ A
    intro z hz
    have hh : ∀ y, B y → B (z*y) := by
      refine Algebra.adjoin_induction (p := fun u _ => ∀ y, B y → B (u*y)) ?_ ?_ ?_ ?_ hz
      · rintro u (hu|hu) y hy o ho'
        · rw [mul_left_comm o, mul_left_comm (c:K)]
          exact A.mul_mem (Algebra.subset_adjoin hu) (hy o ho')
        · rw [← mul_assoc o]
          exact hy (o*u) (ho'.mul hu)
      · intro r y hy o ho'
        rw [mul_left_comm o, mul_left_comm (c:K)]
        exact A.mul_mem (A.algebraMap_mem r) (hy o ho')
      · intro a b _ _ ha hb y hy o ho'
        rw [add_mul, mul_add, mul_add]
        exact A.add_mem (ha y hy o ho') (hb y hy o ho')
      · intro a b _ _ ha hb y hy
        rw [mul_assoc]
        exact ha _ (hb _ hy)
    simpa using hh 1 (fun o h => by simpa using ho o h) 1 isIntegral_one
  refine ⟨c,hc,cd,?_⟩
  obtain ⟨v, hv⟩ := IsNoetherian.noetherian (⊤ : Submodule ℚ K)
  have rk := rank_span_finset_le (R := ℚ) v
  rw [hv, rank_top, IsFractionRing.rank_right_eq ℤ ℚ K] at rk
  let Good := fun p : Finset K => (∀ x ∈ p, x ∈ A) ∧
    ∀ x ∈ p, ∀ y ∈ p, (∃ z ∈ D, x-y=(c:K)*z) → x=y
  have bd : ∀ p, Good p → p.card ≤ c ^ v.card := by
    intro p hp
    let M := Submodule.span ℤ (↑p : Set K)
    have hM : M ≤ A.toSubmodule := Submodule.span_le.mpr (fun y hy => hp.1 y hy)
    have hr := Cardinal.toNat_le_toNat (M.rank_le.trans rk) Cardinal.natCast_lt_aleph0
    rw [Cardinal.toNat_natCast] at hr
    let N := (nsmulAddMonoidHom (α := M) c).range
    have hn := AddSubgroup.index_range_nsmul M c
    rw [AddSubgroup.index_eq_card] at hn
    letI : Finite (M ⧸ N) := Nat.finite_of_card_ne_zero (hn.trans_ne (pow_ne_zero _ hc.ne'))
    let u : ↥p → M := fun x => ⟨x.val, Submodule.subset_span x.property⟩
    let f : ↥p → M ⧸ N := fun x => QuotientAddGroup.mk (u x)
    have hf : Function.Injective f := by
      intro x y h
      have hmem : u x - u y ∈ N := QuotientAddGroup.eq_iff_sub_mem.mp h
      obtain ⟨z,hz⟩ := hmem
      apply Subtype.ext
      refine hp.2 x.val x.property y.val y.property ⟨z.val, hAD (hM z.property), ?_⟩
      change c • z = u x - u y at hz
      rw [← nsmul_eq_mul]
      exact congrArg (fun w : M => w.val) hz.symm
    have H := Nat.card_le_card_of_injective f hf
    change Nat.card ↥p ≤ Nat.card (M ⧸ (nsmulAddMonoidHom (α := M) c).range) at H
    rw [hn] at H
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using H.trans (Nat.pow_le_pow_right hc hr)
  let P : ℕ → Prop := fun m => ∃ p, Good p ∧ p.card = m
  have emp : P 0 := ⟨∅, by simp [Good], rfl⟩
  obtain ⟨p,hp,ep⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le (c ^ v.card)) emp
  refine ⟨p,hp.1,?_,hp.2⟩
  intro x
  constructor
  · intro hx
    by_contra h
    have hxp : x ∉ p := fun hmem => h ⟨x,hmem,0,D.zero_mem,by simp⟩
    have g : Good (insert x p) := by
      constructor
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl|h'
        · exact hx
        · exact hp.1 y h'
      · intro a ha b hb he
        rcases Finset.mem_insert.mp ha with ea|ua <;>
          rcases Finset.mem_insert.mp hb with eb|ub
        · exact ea.trans eb.symm
        · obtain ⟨z,hz,e⟩ := he
          exact (h ⟨b,ub,z,hz,by rw [← ea, ← e]; ring⟩).elim
        · obtain ⟨z,hz,e⟩ := he
          exact (h ⟨a,ua,-z,D.neg_mem hz,by rw [← eb,mul_neg,← e]; ring⟩).elim
        · exact hp.2 a ua b ub he
    have hh := Nat.le_findGreatest (P := P) (bd _ g) ⟨_,g,rfl⟩
    rw [Finset.card_insert_of_notMem hxp,ep] at hh
    exact Nat.not_succ_le_self _ hh
  · rintro ⟨r,hr,z,hz,e⟩
    rw [e]
    exact A.add_mem (hp.1 r hr) (cd z hz)
