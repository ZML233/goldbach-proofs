import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.ThreeRows

namespace SixBridge.Three
open AddSubgroup HamTorus
variable {V : Type} [AddCommGroup V] [Fintype V] {a b c : V} {S : Finset V}

lemma two_choices (s : Spans b c) (n : width b c = 3) (out : a ∉ zmultiples b) :
    row b a = row b c ∨ row b (-a) = row b c := by
  have h : row b a ∈ zmultiples (row b c) := by rw [spans_iff.mp s];trivial
  have nz : row b a ≠ 0 := fun e => out ((QuotientAddGroup.eq_zero_iff _).mp e)
  obtain ⟨j,hj,e⟩ := pos_exists h
  change j < width b c at hj
  rw [n] at hj
  interval_cases j
  · rw [zero_smul] at e
    exact (nz e.symm).elim
  · rw [one_smul] at e;exact .inl e.symm
  · right
    rw [map_neg,← e,two_nsmul,eq_comm,eq_neg_iff_add_eq_zero,← add_assoc]
    exact three_zero n

omit [Fintype V] in
lemma killed (s : Spans b c) (i : ℕ) (hb : i • b = 0) (hc : i • c = 0) (x : V) :
    i • x = 0 := by
  obtain ⟨u,v,rfl⟩ := s x
  rw [smul_add,smul_comm i u,smul_comm i v,hb,hc,smul_zero,smul_zero,zero_add]

lemma room (ha : Half a) (h : Spans b c) (n : (zmultiples b).index = 3)
    (l : 2 ≤ (zmultiples c).index) (r : (zmultiples c).index ≤ 4)
    (big : 16 < Fintype.card V) : 6 ≤ addOrderOf b ∧ (c ∈ zmultiples a ∨ 8 ≤ addOrderOf b) := by
  have e := ix_mul b
  rw [n] at e
  have f := ix_mul a
  have eq : (zmultiples a).index = 2 := ha
  rw [eq] at f
  refine ⟨by omega,?_⟩
  by_cases h8 : 8 ≤ addOrderOf b
  · exact .inr h8
  left
  have k : addOrderOf b = 6 := by omega
  have q := ix_mul c
  by_contra cn
  have even := (Twin.parity ha cn (addOrderOf c)).mp (by
    rw [addOrderOf_nsmul_eq_zero];exact zero_mem _)
  rw [Nat.even_iff] at even
  have alt : (zmultiples c).index = 2 ∨ (zmultiples c).index = 3 ∨
      (zmultiples c).index = 4 := by omega
  rcases alt with d|d|d <;> rw [d] at q
  · omega
  · have g : addOrderOf c = 6 := by omega
    have z := killed h 6 (by rw [← k,addOrderOf_nsmul_eq_zero])
      (by rw [← g,addOrderOf_nsmul_eq_zero]) a
    have := Nat.le_of_dvd (by decide : 0 < 6) (addOrderOf_dvd_of_nsmul_eq_zero z)
    omega
  · omega

theorem solve (D : Triple S a b c) (ha : Half a) (sp : Spans b c)
    (n : (zmultiples b).index = 3) (l : 2 ≤ (zmultiples c).index)
    (r : (zmultiples c).index ≤ 4) (big : 16 < Fintype.card V) : Goal S := by
  have eq : (zmultiples a).index = 2 := ha
  have out : b ∉ zmultiples a := by
    intro h
    have d := index_dvd_of_le (zmultiples_le.mpr h)
    rw [n,eq] at d
    omega
  have out' : a ∉ zmultiples b := by
    intro h
    have d := index_dvd_of_le (zmultiples_le.mpr h)
    rw [n,eq] at d
    omega
  have w : width b c = 3 := sp.width_eq.trans n
  have u : width c b = (zmultiples c).index := sp.symm.width_eq
  rw [← u] at l r
  obtain ⟨len,k⟩ := room ha sp n (u ▸ l) (u ▸ r) big
  rcases two_choices sp w out' with e|e
  · exact apply_plan D ha out sp w l r len k e
  · apply apply_plan (Twin.sign D) _ _ sp w l r len _ e
    · unfold Half; rwa [zmultiples_neg]
    · rwa [zmultiples_neg]
    · rwa [zmultiples_neg]

end SixBridge.Three
