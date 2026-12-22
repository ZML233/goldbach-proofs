import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.OddTails

namespace SixBridge.Three
open Equiv AddSubgroup HamTorus
variable {V : Type} [AddCommGroup V] [Fintype V] {a b c : V} {S : Finset V}

structure Diagram (b c : V) where
  P : Plan b c
  l : V
  r : V
  u : V
  row_l : row b l = row b c
  row_r : row b r = (2:ℕ) • row b c
  row_u : row b u = 0
  excluded : ∀ x, x ∈ P.sites ∨ x-c ∈ P.sites →
    x = 0 ∨ x = u ∨ x = l ∨ x = l+b ∨ x = r ∨ x = r+b
  tail : u = c+c+c ∨ u = c+c+c+(b+b)

lemma three_zero (n : width b c = 3) : row b c + row b c + row b c = 0 := by
  have t : addOrderOf (row b c) • row b c = 0 := addOrderOf_nsmul_eq_zero _
  unfold width at n
  rwa [n,show (3:ℕ)=2+1 by rfl,succ_nsmul,two_nsmul] at t

set_option maxHeartbeats 1000000 in
lemma diagram (s : Spans b c) (n : width b c = 3) (m : 2 ≤ width c b)
    (k : width c b ≤ 4) (len : 3 ≤ addOrderOf b) : Nonempty (Diagram b c) := by
  classical
  obtain ⟨w,hw⟩ := cap_exists _ (width_pos c b)
  have e : w=1 ∨ w=3 := by
    have := hw.le
    have := Nat.odd_iff.mp hw.odd
    omega
  let P : Plan b c := ⟨3,w,3-w,⟨by decide,by decide,by omega,by omega⟩,
    hw,Nat.even_iff.mpr (by omega),by omega,len,by omega,s⟩
  have l : P.L=0 ∨ P.L=2 := by change 3-w=0 ∨ 3-w=2;omega
  have p1 : P.point 1 = c+b := by
    rcases l with z|z <;> simp [Plan.point,Plan.col,z]
  have p2 : P.point 2 = c+c ∨ P.point 2 = c+c+(b+b) := by
    rcases l with z|z <;> simp [Plan.point,Plan.col,z,two_nsmul]
  have E (x : V) (h : x ∈ P.sites) : x=0 ∨ x=c+b ∨ x=P.point 2 := by
    obtain ⟨i,hi,rfl⟩ := P.site h
    change i < 3 at hi
    interval_cases i <;> simp [p1]
  have ex (x : V) (h : x ∈ P.sites ∨ x-c ∈ P.sites) :
      x=0 ∨ x=P.point 2+c ∨ x=c ∨ x=c+b ∨ x=P.point 2 ∨ x=(c+c)+b := by
    rcases h with h|h
    · exact (E x h).elim Or.inl (fun e => .inr (.inr (.inr (e.imp_right Or.inl))))
    have g := E _ h
    rw [sub_eq_zero,sub_eq_iff_eq_add,sub_eq_iff_eq_add,show c+b+c=c+c+b by abel] at g
    rcases g with f|f|f
    · exact .inr (.inr (.inl f))
    · exact .inr (.inr (.inr (.inr (.inr f))))
    · exact .inr (.inl f)
  have z : row b (P.point 2+c) = 0 := by
    rw [map_add,P.row_point,two_nsmul,three_zero n]
  have tail : P.point 2+c = c+c+c ∨ P.point 2+c=c+c+c+(b+b) := by
    rcases p2 with f|f <;> rw [f]
    · exact .inl rfl
    · right;abel
  rcases p2 with f|f
  · refine ⟨⟨P,c,c+c,_,rfl,by rw [map_add,two_nsmul],z,?_,tail⟩⟩
    intro x hx
    have d := ex x hx
    rw [f] at d ⊢
    exact d
  · refine ⟨⟨P,c,c+c+b,_,rfl,by simp [two_nsmul],z,?_,tail⟩⟩
    intro x hx
    have d := ex x hx
    have u : P.point 2 = c+c+b+b := f.trans (add_assoc _ _ _).symm
    rw [u] at d ⊢
    exact d.imp_right fun w => w.imp_right fun w => w.imp_right fun w => w.imp_right Or.symm

namespace Diagram
variable (D : Diagram b c)

lemma distinct (n : width b c = 3) :
    row b D.l ≠ 0 ∧ row b D.r ≠ 0 ∧ row b D.l ≠ row b D.r := by
  rw [D.row_l,D.row_r]
  have inj (i j : ℕ) (l : i < 3) (r : j < 3) :
      i • row b c = j • row b c ↔ i=j := row_eq_min (by omega) (by omega)
  have l := inj 1 0 (by decide) (by decide)
  have r := inj 2 0 (by decide) (by decide)
  have t := inj 1 2 (by decide) (by decide)
  simp only [one_smul,zero_smul] at l r t
  exact ⟨fun e => by have := l.mp e;omega,fun e => by have := r.mp e;omega,
    fun e => by have := t.mp e;omega⟩

lemma free (n : width b c = 3) (x : V)
    (ok : (row b x = 0 ∧ x ≠ 0 ∧ x ≠ D.u) ∨ Clean b D.l x ∨ Clean b D.r x) :
    0 < color b c D.P.sites x (x+b) := by
  obtain ⟨l,r,t⟩ := D.distinct n
  have f : ¬(x ∈ D.P.sites ∨ x-c ∈ D.P.sites) := by
    intro bad
    have e := D.excluded _ bad
    have hl : row b (D.l+b) = row b D.l := by simp
    have hr : row b (D.r+b) = row b D.r := by simp
    have z : row b 0 = 0 := map_zero _
    have u := D.row_u
    unfold Clean at ok
    grind
  exact keep_color D.P.directions _ (not_or.mp f).1 (not_or.mp f).2

lemma room (ha : Half a) (w : c ∈ zmultiples a ∨ 8 ≤ addOrderOf b) :
    D.u ∈ zmultiples a ∨ 8 ≤ addOrderOf b := by
  rcases w with g|g
  · left
    rcases D.tail with f|f <;> rw [f]
    · exact add_mem (add_mem g g) g
    · exact add_mem (add_mem (add_mem g g) g) (ha.twice b)
  exact .inr g

end Diagram

theorem apply_plan (D : Triple S a b c) (ha : Half a) (out : b ∉ zmultiples a)
    (s : Spans b c) (n : width b c = 3) (m : 2 ≤ width c b)
    (k : width c b ≤ 4) (len : 6 ≤ addOrderOf b)
    (w : c ∈ zmultiples a ∨ 8 ≤ addOrderOf b) (e : row b a = row b c) : Goal S := by
  obtain ⟨B⟩ := diagram s n m k (by omega)
  have size : 3 ≤ Fintype.card V := by
    have h := Finset.card_le_univ S
    rw [D.good.2.2.2.1] at h
    omega
  have back : row b (-a) = row b B.r := by
    rw [map_neg,e,B.row_r,two_nsmul,eq_comm,eq_neg_iff_add_eq_zero,three_zero n]
  have front : row b (a+a) = row b B.r := by rw [map_add,e,B.row_r,two_nsmul]
  obtain ⟨x,y,hx,x0,xu,x1,x2,y1,y2⟩ :=
    locate ha out len (B.room ha w) (e.trans B.row_l.symm) back front
  obtain ⟨p,hp,eq⟩ := orient (two D.bc B.P.apart_a B.P.apart_b) B.P.horizontal size
  change color b c B.P.sites = circle p at eq
  have live (z) (h : (row b z = 0 ∧ z ≠ 0 ∧ z ≠ B.u) ∨ Clean b B.l z ∨ Clean b B.r z) :
      Live p b z := by rw [Live,←eq];exact B.free n _ h
  have lx := live x (.inl ⟨(QuotientAddGroup.eq_zero_iff _).mpr hx,x0,xu⟩)
  obtain ⟨u,h,g,v⟩ := pick hp size D.ab.b2 (fun z h => live z (.inr (.inl h)))
    (fun z h => live z (.inr (.inr h))) lx x1 x2 y1 y2
  have fin := color_round D.bc.flip B.P.apart_b B.P.apart_a size B.P.vertical
  exact splice D ha D.ab out (round_of_cycle hp) fin
    (by rw [← eq,color_sum D.bc s]) h g v

end SixBridge.Three
