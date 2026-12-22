import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.IndexThree

/- The remaining classical hypothesis has a direction of index two,
with the other two directions together generating the whole group. -/
namespace SixBridge
open HamTorus AddSubgroup
open Conjectures.AbelianCayleyHamilton
variable {V : Type} [AddCommGroup V] [Fintype V] {S : Finset V} {a b c : V}

lemma wide_jump (h : Spans b c) (n : 4 ≤ (zmultiples b).index) : c+c ∉ zmultiples b := by
  intro hc
  have e : (2 : ℕ) • row b c = 0 := by
    rw [two_nsmul,← map_add]
    exact (QuotientAddGroup.eq_zero_iff _).mpr hc
  have le : width b c ≤ 2 :=
    Nat.le_of_dvd (by decide : 0 < 2) (addOrderOf_dvd_of_nsmul_eq_zero e)
  have eq : width b c = (zmultiples b).index := h.width_eq
  omega

lemma far_case (F : Free S) (D : Triple S a b c) (ha : Half a) (sp : Spans b c)
    (n : 4 ≤ (zmultiples b).index) (e : a+a ∉ zmultiples b) : Goal S := by
  classical
  have h := Finset.card_le_univ S
  rw [D.good.2.2.2.1] at h
  apply (HamDecomp.perm_iff _ _ (by omega)).mp
  apply SixRegularEvenStronglyAMinimal V S ha.even D.good F.clean
  refine ⟨b,D.rotate.first,?_,?_⟩
  · rw [← ix_mul b];exact Nat.mul_le_mul_right _ n
  · intro x hx xb xn
    have f := wide_jump sp n
    rcases (D.mem _).mp hx with rfl|rfl|rfl|rfl|rfl|rfl
    · exact e
    · intro u;exact e (by simpa using neg_mem u)
    · exact (xb rfl).elim
    · exact (xn rfl).elim
    · exact f
    · intro u;exact f (by simpa using neg_mem u)

lemma forced (F : Free S) (D : Triple S a b c) (ha : Half a) (sp : Spans b c)
    (bad : ¬ Goal S) (n : 4 ≤ (zmultiples b).index) :
    (zmultiples b).index = 4 ∧ zmultiples b = zmultiples (a+a) := by
  have e : a+a ∈ zmultiples b := by_contra fun g => bad (far_case F D ha sp n g)
  have le := zmultiples_le.mpr e
  have x := card_le_of_le le
  rw [Nat.card_zmultiples,Nat.card_zmultiples] at x
  have k : (addOrderOf (a+a) + addOrderOf (a+a)) • a = 0 := by
    rw [add_smul,← smul_add,addOrderOf_nsmul_eq_zero]
  have p := addOrderOf_pos (a+a)
  have l := Nat.le_of_dvd (show 0 < addOrderOf (a+a) + addOrderOf (a+a) by omega)
    (addOrderOf_dvd_of_nsmul_eq_zero k)
  have count := ix_mul a
  unfold Half at ha
  rw [ha] at count
  have q : 4 * addOrderOf b ≤ Fintype.card V := by
    rw [← ix_mul b];exact Nat.mul_le_mul_right _ n
  have same : addOrderOf b = addOrderOf (a+a) := by omega
  have exact_card : 4 * addOrderOf b = Fintype.card V := by omega
  refine ⟨Nat.eq_of_mul_eq_mul_right (addOrderOf_pos b) ((ix_mul b).trans exact_card.symm),?_⟩
  exact (eq_of_le_of_card_ge le (by rw [Nat.card_zmultiples,Nat.card_zmultiples,same])).symm

lemma small_index (F : Free S) (D : Triple S a b c) (ha : Half a) (sp : Spans b c)
    (bad : ¬Goal S) :
    2 ≤ (zmultiples b).index ∧ (zmultiples b).index ≤ 4 := by
  have p : 0 < (zmultiples b).index := index_pos
  have e : (zmultiples b).index ≠ 1 :=
    fun h => bad (dean F D.rotate.first (index_eq_one.mp h))
  by_cases h : 4 ≤ (zmultiples b).index
  · have := (forced F D ha sp bad h).1;omega
  omega

lemma at_most_two (F : Free S) (D : Triple S a b c) (ha : Half a) (sp : Spans b c)
    (bad : ¬Goal S) (big : 16 < Fintype.card V) : Half b := by
  obtain ⟨p,q⟩ := small_index F D ha sp bad
  obtain ⟨l,r⟩ := small_index F D.flip ha sp.symm bad
  by_cases e : (zmultiples b).index = 3
  · exact (bad (Three.solve D ha sp e l r big)).elim
  by_cases f : (zmultiples c).index = 3
  · exact (bad (Three.solve D.flip ha sp.symm f p q big)).elim
  unfold Half
  by_contra g
  have h := (forced F D ha sp bad (by omega)).2
  have out : b ∉ zmultiples c := outside sp.symm (fun hc => by
    have := index_eq_one.mpr hc;omega)
  have mem : a+a ∈ zmultiples c := by
    by_cases n : (zmultiples c).index = 2
    · exact Half.twice n a
    have hc := (forced F D.flip ha sp.symm bad (by omega)).2
    rw [hc]
    exact mem_zmultiples _
  apply out
  have incl : zmultiples b ≤ zmultiples c := h.symm ▸ zmultiples_le.mpr mem
  exact incl (mem_zmultiples _)

theorem index_two (F : Free S) (D : Triple S a b c) (ha : Half a) (sp : Spans b c) :
    Goal S := by
  by_cases small : Fintype.card V ≤ 16
  · exact F.small a D.first ⊤ (fun _ _ _ _ => trivial) (by
      rw [card_top,Nat.card_eq_fintype_card];exact small)
  by_contra bad
  have hb := at_most_two F D ha sp bad (by omega)
  have hc := at_most_two F D.flip ha sp.symm bad (by omega)
  exact bad (Twin.solve D ha hb hc sp)

open AlspachSixReg SectionFour
theorem west_base (A : FinAbelianGroup) (W : SixRegCayley A) (a : Point A)
    (h : InvFree W) (gen : Generator W a) (idx : DirectionIndex A a 2)
    (rest : ∀ x, ComplementMember A W a x) : HasThreeHamiltonDecomp A W := by
  obtain ⟨b,c,D⟩ := (freeData h).triple ((mem_steps W a).mpr gen)
  apply toOriginal
  apply index_two (freeData h) D (dirIndex a idx)
  apply span2_iff.mp
  apply top_unique
  intro x _
  have incl (y : Fin A.order) (p : ComplementMember A W a y) : y ∈ span2 b c := by
    induction p with
    | zero => exact (span2 b c).zero_mem
    | step i _ e f ih =>
      exact (span2 b c).add_mem ih (D.rest _ ((mem_steps W _).mpr ⟨i,rfl⟩) e f)
  exact incl x (rest x)

theorem foundations : ClassicalAlspachBaselines :=
  ⟨bfm,odd_base,dean_base,west_base,wide_base⟩

end SixBridge
