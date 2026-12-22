import Conjectures.Cuts.Refute53029f3261d6563ba7362a9c.Allocation

open Finset
namespace TriadBound.Arrangement
variable (s : Arrangement)

def fiber (a : Mark) := s.middleSet.filter fun x => (s.v x).M = a

lemma props {a : Mark} {x : ℕ} (hx : x ∈ s.fiber a) :
    x ∈ latePoints ∧ ((s.v x).i = 4 ∨ (s.v x).k = 3) ∧ (s.v x).M = a := by
  obtain ⟨h,e⟩ := mem_filter.mp hx
  exact ⟨(mem_filter.mp h).1,(mem_filter.mp h).2,e⟩

lemma neighbors {a : Mark} {x : ℕ} (hx : x ∈ s.fiber a) :
    a.1 < 28 ∧ (s.v x).l ∈ s.prevs a.1 ∧ (s.v x).r ∈ s.nexts a.1 := by
  obtain ⟨h,_,e⟩ := s.props hx
  obtain ⟨lo,hi⟩ := mem_Ico.mp h
  obtain ⟨l,r⟩ := s.edges (by omega) hi
  rw [← e]
  exact ⟨r.1,mem_filter.mpr ⟨mem_range.mpr l.1,l⟩,mem_filter.mpr ⟨mem_range.mpr r.2.1,r⟩⟩

lemma separate {a : Mark} {x y : ℕ} (hx : x ∈ s.fiber a) (hy : y ∈ s.fiber a) (ne : x ≠ y) :
    ((s.v x).i = 4 → (s.v x).r ≠ (s.v y).r) ∧
    ((s.v x).k = 3 → (s.v x).l ≠ (s.v y).l) := by
  obtain ⟨h,_,e⟩ := s.props hx
  obtain ⟨k,_,d⟩ := s.props hy
  have hm : (s.v y).sees (s.v x).M := by rw [e,← d]; exact Word.seeM _
  exact ⟨fun i eq => s.noMR h k ne hm (Or.inr (Or.inr eq)) (Or.inr i),
    fun j eq => s.noLM h k ne hm (Or.inl eq) (Or.inr j)⟩

-- Among three points in one fiber, two would have the same kind of fixed
-- end. Their opposite parents and that of the third would be distinct.
lemma no_three {a : Mark} {x y z : ℕ}
    (hx : x ∈ s.fiber a) (hy : y ∈ s.fiber a) (hz : z ∈ s.fiber a)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (alt : ((s.v x).i = 4 ∧ (s.v y).i = 4) ∨ ((s.v x).k = 3 ∧ (s.v y).k = 3)) :
    False := by
  obtain ⟨ha,lx,rx⟩ := s.neighbors hx
  obtain ⟨_,ly,ry⟩ := s.neighbors hy
  obtain ⟨_,lz,rz⟩ := s.neighbors hz
  rcases alt with ⟨i,j⟩|⟨i,j⟩
  · exact (s.nexts_card _ ha).not_gt (two_lt_card_iff.mpr
      ⟨_,_,_,rx,ry,rz,(s.separate hx hy xy).1 i,
      (s.separate hx hz xz).1 i,(s.separate hy hz yz).1 j⟩)
  · exact (s.prevs_card _ ha).not_gt (two_lt_card_iff.mpr
      ⟨_,_,_,lx,ly,lz,(s.separate hx hy xy).2 i,
      (s.separate hx hz xz).2 i,(s.separate hy hz yz).2 j⟩)

lemma fiber_card (a : Mark) : (s.fiber a).card ≤ 2 := by
  by_contra! h
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := two_lt_card_iff.mp h
  have ix := (s.props hx).2.1
  have iy := (s.props hy).2.1
  have iz := (s.props hz).2.1
  have nxy := s.no_three hx hy hz xy xz yz
  have nxz := s.no_three hx hz hy xz xy yz.symm
  have nyz := s.no_three hy hz hx yz xy.symm xz.symm
  tauto

lemma middle_card : s.middleSet.card ≤ 70 := by
  have eq : (∑ a ∈ freeMarks, (s.fiber a).card) = s.middleSet.card := by
    unfold fiber
    rw [sum_card_fiberwise_eq_card_filter s.middleSet freeMarks (fun x => (s.v x).M)]
    have h : ∀ x ∈ s.middleSet, (s.v x).M ∈ freeMarks :=
      fun _ hx => s.midFree (mem_filter.mp hx).1
    rw [filter_eq_self.mpr h]
  rw [← eq]
  refine (sum_le_card_nsmul _ _ 2 (fun a _ => s.fiber_card a)).trans ?_
  exact Nat.mul_le_mul_right 2 free_card

theorem impossible (w : Arrangement) : False := by
  have h := w.total
  have l := w.ends_card
  have r := w.middle_card
  omega

end TriadBound.Arrangement
