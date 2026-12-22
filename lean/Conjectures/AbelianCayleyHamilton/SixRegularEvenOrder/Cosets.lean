import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.Dean

namespace SixBridge
open AddSubgroup HamTorus
variable {V : Type} [AddCommGroup V] [Fintype V] {a b c x y : V}

def Half (a : V) := (zmultiples a).index = 2

omit [Fintype V] in
lemma Half.proper (h : Half a) : zmultiples a ≠ ⊤ := by
  intro e
  have := index_eq_one.mpr e
  unfold Half at h
  omega

omit [Fintype V] in
lemma Half.twice (h : Half a) (x : V) : x+x ∈ zmultiples a := by
  have e : (zmultiples a).index = 2 := h
  have z := (zmultiples a).nsmul_index_mem x
  rwa [e,two_nsmul] at z

omit [Fintype V] in
lemma Half.classify (h : Half a) (hb : b ∉ zmultiples a) (x : V) :
    x ∈ zmultiples a ∨ x-b ∈ zmultiples a := by
  let q := QuotientAddGroup.mk' (zmultiples a)
  have ha : q b ≠ 0 := fun e => hb ((QuotientAddGroup.eq_zero_iff _).mp e)
  have card : Nat.card (V ⧸ zmultiples a) = 2 := h
  obtain ⟨u,v,_,e⟩ := Nat.card_eq_two_iff.mp card
  have cases (w : V ⧸ zmultiples a) : w = u ∨ w = v :=
    (show w ∈ ({u,v} : Set (V ⧸ zmultiples a)) by rw [e]; trivial)
  have alt : q x = 0 ∨ q x = q b := by
    have := cases 0
    have := cases (q b)
    have := cases (q x)
    grind
  exact alt.imp (QuotientAddGroup.eq_zero_iff _).mp QuotientAddGroup.eq_iff_sub_mem.mp

omit [Fintype V] in
lemma Half.span (h : Half a) (hb : b ∉ zmultiples a) : Spans a b := by
  intro x
  rcases h.classify hb x with e|e
  · obtain ⟨i,hi⟩ := mem_zmultiples_iff.mp e
    exact ⟨i,0,by rw [zero_smul,add_zero,hi]⟩
  · obtain ⟨i,hi⟩ := mem_zmultiples_iff.mp e
    exact ⟨i,1,by rw [one_smul,hi,sub_add_cancel]⟩

lemma outside (s : Spans a b) (p : zmultiples a ≠ ⊤) : b ∉ zmultiples a := by
  intro h
  have t := span2_iff.mpr s
  exact p ((sup_eq_left.mpr (zmultiples_le.mpr h)).symm.trans t)

lemma Half.same (ha : Half a) (hb : Half b) (h : b ∈ zmultiples a) :
    zmultiples b = zmultiples a := by
  have e := (zmultiples a).index_mul_card.trans (zmultiples b).index_mul_card.symm
  unfold Half at ha hb
  rw [ha,hb] at e
  exact eq_of_le_of_card_ge (zmultiples_le.mpr h) (by omega)

lemma Half.even (ha : Half a) : Even (Fintype.card V) := by
  have e := ix_mul a
  unfold Half at ha
  rw [ha] at e
  exact ⟨addOrderOf a,by omega⟩

omit [Fintype V] in
lemma inside_add_out {K : AddSubgroup V} (hx : x ∈ K) (hy : y ∉ K) : x+y ∉ K := by
  intro h; exact hy (by simpa using K.sub_mem h hx)

omit [Fintype V] in
lemma out_add_inside {K : AddSubgroup V} (hx : x ∉ K) (hy : y ∈ K) : x+y ∉ K := by
  rw [add_comm]; exact inside_add_out hy hx

omit [Fintype V] in
lemma Half.both_out (h : Half a) (hx : x ∉ zmultiples a) (hy : y ∉ zmultiples a) :
    x+y ∈ zmultiples a := by
  have e := (h.classify hy x).resolve_left hx
  simpa [sub_add_eq_add_sub,sub_eq_add_neg,add_assoc] using
    (zmultiples a).add_mem e (h.twice y)

lemma pos_exists (h : x ∈ zmultiples a) :
    ∃ i : ℕ, i < addOrderOf a ∧ i • a = x := by
  classical
  let _ := Fintype.ofFinite (zmultiples a)
  let f (i : Fin (addOrderOf a)) : zmultiples a := ⟨i.val • a,nsmul_mem (mem_zmultiples a) _⟩
  have bi : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card,Fintype.card_fin,← Nat.card_eq_fintype_card,
      Nat.card_zmultiples]
    refine ⟨?_,rfl⟩
    intro i j eq
    have e : i.val • a = j.val • a := congrArg Subtype.val eq
    exact Fin.ext ((nsmul_eq_nsmul_iff_modEq.mp e).eq_of_lt_of_lt i.isLt j.isLt)
  obtain ⟨i,hi⟩ := bi.2 ⟨x,h⟩
  exact ⟨_,i.isLt,congrArg Subtype.val hi⟩

noncomputable def pos (a x : V) : ℕ := by
  classical
  exact if h : x ∈ zmultiples a then (pos_exists h).choose else 0

lemma pos_lt (a x : V) : pos a x < addOrderOf a := by
  unfold pos
  split
  · exact (pos_exists ‹_›).choose_spec.1
  · exact addOrderOf_pos _

lemma pos_spec (h : x ∈ zmultiples a) : pos a x • a = x := by
  unfold pos; rw [dite_eq_left h]
  exact (pos_exists h).choose_spec.2

lemma pos_of {i : ℕ} (hi : i < addOrderOf a) : pos a (i • a) = i :=
  (nsmul_eq_nsmul_iff_modEq.mp (pos_spec (nsmul_mem (mem_zmultiples a) i))).eq_of_lt_of_lt
    (pos_lt _ _) hi

lemma pos_zero (a : V) : pos a 0 = 0 := by simpa using pos_of (addOrderOf_pos a)

lemma pos_ne (h : x ∈ zmultiples a) (ne : x ≠ 0) : 0 < pos a x := by
  by_contra! he
  exact ne (by rw [← pos_spec h,Nat.eq_zero_of_le_zero he,zero_smul])

lemma offset (hx : x ∈ zmultiples a) (n : x ≠ a) (m : x ≠ -a) (z : x ≠ 0) :
    0 < pos a (x-a) ∧ pos a (x-a)+1 = pos a x ∧
      pos a (x+a) = pos a x+1 ∧ pos a (x+a) < addOrderOf a := by
  have p := pos_ne hx z
  have l := pos_lt a x
  have h : pos a x + 1 < addOrderOf a := by
    by_contra! he
    have e := addOrderOf_nsmul_eq_zero a
    rw [show addOrderOf a = pos a x + 1 by omega,succ_nsmul,pos_spec hx] at e
    exact m (eq_neg_iff_add_eq_zero.mpr e)
  have p' : 1 < pos a x := by
    by_contra! hh
    have e := pos_spec hx
    rw [show pos a x = 1 by omega,one_smul] at e
    exact n e.symm
  have la : (pos a x - 1) • a = x-a := by
    rw [eq_sub_iff_add_eq,← succ_nsmul,Nat.sub_add_cancel p,pos_spec hx]
  have ra : (pos a x + 1) • a = x+a := by rw [succ_nsmul,pos_spec hx]
  rw [← la,← ra,pos_of (by omega),pos_of h]
  omega

end SixBridge
