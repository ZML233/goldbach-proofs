import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.TwinJoin

namespace SixBridge.Twin
open AddSubgroup HamTorus
variable {V : Type} [AddCommGroup V] [Fintype V] {S : Finset V} {a r s : V}

lemma inside (D : Triple S a r s) (ha : Half a) (hr : Half r) (hs : Half s)
    (rs : s ∉ zmultiples r) (sr : r ∉ zmultiples s) (h : a ∈ zmultiples r) :
    Goal S := by
  have eq := hr.same ha h
  have out : a ∉ zmultiples s := by
    intro e
    exact sr (by rw [← hs.same ha e,eq];exact mem_zmultiples _)
  obtain ⟨z,M,N⟩ := crossing hr hs rs sr h out D.ab.ab D.ab.anb
  exact M.solve N D ha (by rwa [eq]) (.inl rfl)

lemma third (D : Triple S a r s) (ha : Half a) (hr : Half r) (hs : Half s)
    (rs : s ∉ zmultiples r) (sr : r ∉ zmultiples s)
    (ar : a ∉ zmultiples r) (as' : a ∉ zmultiples s)
    (n : a-s ≠ r) (m : a-s ≠ -r) : Goal S := by
  have y := (hr.classify rs a).resolve_left ar
  have h : a-s ∉ zmultiples s := by
    intro e
    exact as' (by simpa using add_mem e (mem_zmultiples s))
  obtain ⟨z,M,N⟩ := crossing hr hs rs sr y h n m
  have ra : r ∉ zmultiples a := by
    intro e
    exact ar (by rw [ha.same hr e];exact mem_zmultiples _)
  exact N.solve M D.flip ha ra (.inr (sub_add_cancel _ _).symm)

omit [Fintype V] in
lemma neg_dir (D : Directions a r) : Directions (-a) r := by
  refine ⟨neg_ne_zero.mpr D.a0,D.b0,?_,D.b2,?_,?_⟩
  · simpa using D.a2.symm
  · exact fun h => D.anb (neg_eq_iff_eq_neg.mp h)
  · exact fun h => D.ab (neg_injective h)

omit [Fintype V] in
lemma sign (D : Triple S a r s) : Triple S (-a) r s := by
  refine ⟨D.good,neg_dir D.ab,neg_dir D.ac,D.bc,?_⟩
  intro x
  rw [D.mem,neg_neg]
  tauto

theorem solve (D : Triple S a r s) (ha : Half a) (hr : Half r) (hs : Half s)
    (sp : Spans r s) : Goal S := by
  have rs := outside sp hr.proper
  have sr := outside sp.symm hs.proper
  by_cases ar : a ∈ zmultiples r
  · exact inside D ha hr hs rs sr ar
  by_cases as' : a ∈ zmultiples s
  · exact inside D.flip ha hs hr sr rs as'
  by_cases e : a-s = r ∨ a-s = -r
  · have u : -a-s ≠ r ∧ -a-s ≠ -r := by
      have notboth : a-s ≠ -a-s := fun e => D.ab.a2 (sub_left_inj.mp e)
      have notopp : a-s ≠ -(-a-s) := by
        intro eq
        have e' : a + -s = a + s := by rw [sub_eq_add_neg] at eq; rw [eq]; abel
        exact D.ac.b2 (add_left_cancel e').symm
      rcases e with e|e <;> constructor <;> intro h
      · exact notboth (e.trans h.symm)
      · exact notopp (by rw [h,neg_neg,e])
      · exact notopp (by rw [h,e])
      · exact notboth (e.trans h.symm)
    apply third (sign D) _ hr hs rs sr _ _ u.1 u.2
    · unfold Half; rwa [zmultiples_neg]
    · simpa using ar
    · simpa using as'
  exact third D ha hr hs rs sr ar as' (not_or.mp e).1 (not_or.mp e).2

end SixBridge.Twin
