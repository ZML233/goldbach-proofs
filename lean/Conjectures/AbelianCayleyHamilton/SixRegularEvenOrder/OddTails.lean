import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.OrientPath

namespace SixBridge.Three
open AddSubgroup HamTorus Finset
variable {V : Type} [AddCommGroup V] [Fintype V] {a b c x y u : V}

omit [Fintype V] in
lemma reduce_pair (ha : Half a) (hb : b ∉ zmultiples a) (y : V) :
    ∃ z, ∀ x ∉ zmultiples a, x ≠ z → x ≠ y ∧ x ≠ y+b := by
  by_cases e : y ∈ zmultiples a
  · exact ⟨y+b,fun _ h ne => ⟨fun eq => h (eq.symm ▸ e),ne⟩⟩
  exact ⟨y,fun _ h ne => ⟨ne,fun eq => h (eq.symm ▸ ha.both_out e hb)⟩⟩

lemma choose_odd (ha : Half a) (hb : b ∉ zmultiples a)
    (B : Finset V) (h : 2*(B.card+1) ≤ addOrderOf b) :
    ∃ x ∈ zmultiples b, x ∉ zmultiples a ∧ x ∉ B := by
  classical
  let f (i : Fin (B.card+1)) := (2*i.val+1) • b
  have inj : Function.Injective f := by
    intro i j eq
    have w : 2*i.val+1 ≡ 2*j.val+1 [MOD addOrderOf b] := nsmul_eq_nsmul_iff_modEq.mp eq
    have e := w.eq_of_lt_of_lt (by omega) (by omega)
    exact Fin.ext (by omega)
  have size : B.card < (univ.image f).card := by
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin];omega
  obtain ⟨x,hx,e⟩ := exists_mem_notMem_of_card_lt_card size
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  refine ⟨f i,nsmul_mem (mem_zmultiples _) _,?_,e⟩
  unfold f
  rw [Twin.parity ha hb,Nat.even_iff]
  omega

lemma avoid (ha : Half a) (hb : b ∉ zmultiples a)
    (len : 6 ≤ addOrderOf b) (room : u ∈ zmultiples a ∨ 8 ≤ addOrderOf b) (y z : V) :
    ∃ x ∈ zmultiples b, x ≠ 0 ∧ x ≠ u ∧ x ≠ y ∧ x ≠ y+b ∧ x ≠ z ∧ x ≠ z+b := by
  classical
  obtain ⟨v,hv⟩ := reduce_pair ha hb y
  obtain ⟨w,hw⟩ := reduce_pair ha hb z
  have pair : ({v,w} : Finset V).card ≤ 2 := by
    have e := card_insert_le v ({w} : Finset V)
    rw [card_singleton] at e
    exact e
  have ex : ∃ x ∈ zmultiples b, x ∉ zmultiples a ∧ x ≠ u ∧ x ≠ v ∧ x ≠ w := by
    rcases room with h|h
    · obtain ⟨x,hx,e,f⟩ := choose_odd ha hb {v,w} (by omega)
      simp only [mem_insert,mem_singleton,not_or] at f
      exact ⟨x,hx,e,fun eq => e (eq.symm ▸ h),f⟩
    · have := card_insert_le u ({v,w} : Finset V)
      obtain ⟨x,hx,e,f⟩ := choose_odd ha hb {u,v,w} (by omega)
      simp only [mem_insert,mem_singleton,not_or] at f
      exact ⟨x,hx,e,f⟩
  obtain ⟨x,hx,e,p,q,r⟩ := ex
  obtain ⟨f,g⟩ := hv x e q
  exact ⟨x,hx,fun eq => e (eq.symm ▸ zero_mem _),p,f,g,hw x e r⟩

omit [Fintype V] in
lemma clean_shift {w z : V} (hx : x ∈ zmultiples b) (h : row b w = row b z)
    (a : x ≠ z-w) (c : x ≠ z-w+b) : Clean b z (x+w) := by
  have e : row b x = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hx
  exact ⟨by rw [map_add,e,zero_add,h],fun eq => a (eq_sub_iff_add_eq.mpr eq),
    fun eq => c (by rw [show z-w+b=z+b-w by abel];exact eq_sub_iff_add_eq.mpr eq)⟩

lemma locate {l r : V} (ha : Half a) (hb : b ∉ zmultiples a)
    (len : 6 ≤ addOrderOf b) (room : u ∈ zmultiples a ∨ 8 ≤ addOrderOf b)
    (left : row b a = row b l) (right : row b (-a) = row b r)
    (right' : row b (a+a) = row b r) :
    ∃ x y, x ∈ zmultiples b ∧ x ≠ 0 ∧ x ≠ u ∧
      Clean b l (x+a) ∧ Clean b r (x-a) ∧ Clean b l (y+a) ∧ Clean b r (y+a+a) := by
  obtain ⟨x,hx,x0,xu,p,q,j,k⟩ := avoid ha hb len room (l-a) (r- -a)
  obtain ⟨y,hy,_,_,v,w,t,s⟩ := avoid ha hb len room (l-a) (r-(a+a))
  exact ⟨x,y,hx,x0,xu,clean_shift hx left p q,by rw [sub_eq_add_neg];exact clean_shift hx right j k,
    clean_shift hy left v w,by rw [add_assoc];exact clean_shift hy right' t s⟩

end SixBridge.Three
