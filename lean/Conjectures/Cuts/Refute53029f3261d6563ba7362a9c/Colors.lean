import Conjectures.Cuts.Refute53029f3261d6563ba7362a9c.Coverage

open Finset
namespace TriadBound

lemma aligned {b z : Word} (bf : b.fits) (zf : z.fits) (same : z.l = b.l ∨ z.r = b.r) :
    z.l % 7 = b.l % 7 ∧ z.m % 7 = b.m % 7 ∧ z.r % 7 = b.r % 7 := by
  unfold Word.fits step at bf zf
  omega

-- A shared outer tag and the middle parent leave just the middle tag
-- uncovered if a second fixed word supplies the other end.
lemma captured {b x z : Word} (bf : b.fits) (xf : x.fits) (zf : z.fits)
    (bi : b.i = 3) (bk : b.k = 4) (zi : z.i = 3) (zk : z.k = 4)
    (mn : z.m ≠ b.m) (xm : x.has b.m)
    (ends : (x.sees (b.l,3) ∧ z.r = b.r) ∨ (x.sees (b.r,4) ∧ z.l = b.l))
    (sep : Separated b x z) : False := by
  obtain ⟨hl,hm,hr⟩ := aligned bf zf (by tauto)
  have no := Word.noOther xf xm hm mn
  have left (h : x.has z.l) : z.l = b.l := by
    rcases ends with ⟨hx,_⟩|⟨_,e⟩
    · exact by_contra fun ne => Word.noOther xf (Word.proj hx) hl ne h
    · exact e
  have right (h : x.has z.r) : z.r = b.r := by
    rcases ends with ⟨_,e⟩|⟨hx,_⟩
    · exact e
    · exact by_contra fun ne => Word.noOther xf (Word.proj hx) hr ne h
  apply sep (b.m,b.j)
  · rintro ⟨g,c⟩ h
    simp only [Word.sees] at h
    rcases h with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
    · rcases ends with ⟨hx,_⟩|⟨_,e⟩
      · left
        rcases h with rfl|rfl
        · exact Word.parent (Word.proj hx)
        · rwa [bi]
      · exact Or.inr (Or.inl (Or.inl ⟨e.symm,by dsimp; grind⟩))
    · rcases h with rfl|rfl
      · exact Or.inl (Word.parent xm)
      · exact Or.inr (Or.inr rfl)
    · rcases ends with ⟨_,e⟩|⟨hx,_⟩
      · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨e.symm,by dsimp; grind⟩)))
      · left
        rcases h with rfl|rfl
        · exact Word.parent (Word.proj hx)
        · rwa [bk]
  · rintro ⟨g,c⟩ h h'
    have hx : x.has g := Word.proj h
    simp only [Word.sees] at h' ⊢
    rcases h' with ⟨rfl,h'⟩|⟨rfl,_⟩|⟨rfl,h'⟩
    · exact Or.inl ⟨left hx,by grind⟩
    · exact (no hx).elim
    · exact Or.inr (Or.inr ⟨right hx,by grind⟩)

namespace Arrangement
variable (s : Arrangement)

lemma mates {y : ℕ} (hy : 28 ≤ y) (hy' : y < 84) :
    (s.v y).i = 3 ∧ (s.v y).k = 4 ∧
    (∃ z, 28 ≤ z ∧ z < 84 ∧ (s.v z).m ≠ (s.v y).m ∧ (s.v z).l = (s.v y).l) ∧
    (∃ z, 28 ≤ z ∧ z < 84 ∧ (s.v z).m ≠ (s.v y).m ∧ (s.v z).r = (s.v y).r) := by
  by_cases h : y < 56
  · obtain ⟨t,ht,rfl⟩ : ∃ t < 28, y = 28+t := ⟨y-28,by omega,by omega⟩
    obtain ⟨u,hu,eu⟩ := s.pe.exists_val (s.pc.lt ht)
    obtain ⟨v,hv,ev⟩ := s.pc.exists_val (s.pd.lt ht)
    rw [s.second t ht]
    refine ⟨rfl,rfl,⟨56+u,by omega,by omega,?_⟩,⟨56+v,by omega,by omega,?_⟩⟩
    · rw [s.third u hu]
      exact ⟨fun e => (s.distinct_ends ht hu e.symm).1 eu.symm,eu⟩
    · rw [s.third v hv]
      exact ⟨fun e => (s.distinct_ends ht hv e.symm).2 ev.symm,ev⟩
  · obtain ⟨u,hu,rfl⟩ : ∃ u < 28, y = 56+u := ⟨y-56,by omega,by omega⟩
    obtain ⟨t,ht,et⟩ := s.pc.exists_val (s.pe.lt hu)
    obtain ⟨v,hv,ev⟩ := s.pd.exists_val (s.pc.lt hu)
    rw [s.third u hu]
    refine ⟨rfl,rfl,⟨28+t,by omega,by omega,?_⟩,⟨28+v,by omega,by omega,?_⟩⟩
    · rw [s.second t ht]
      exact ⟨fun e => (s.distinct_ends ht hu e).1 et,et⟩
    · rw [s.second v hv]
      exact ⟨fun e => (s.distinct_ends hv hu e).2 ev,ev⟩

lemma block {x y : ℕ} (hx : 84 ≤ x) (hx' : x < 171) (hy : 28 ≤ y) (hy' : y < 84)
    (hm : (s.v x).has (s.v y).m)
    (h : (s.v x).sees ((s.v y).l,3) ∨ (s.v x).sees ((s.v y).r,4)) : False := by
  obtain ⟨bi,bk,⟨u,hu,hu',um,ul⟩,⟨v,hv,hv',vm,vr⟩⟩ := s.mates hy hy'
  obtain ⟨z,hz,hz',mn,ends⟩ : ∃ z, 28 ≤ z ∧ z < 84 ∧ (s.v z).m ≠ (s.v y).m ∧
      (((s.v x).sees ((s.v y).l,3) ∧ (s.v z).r = (s.v y).r) ∨
       ((s.v x).sees ((s.v y).r,4) ∧ (s.v z).l = (s.v y).l)) := by
    rcases h with h|h
    · exact ⟨v,hv,hv',vm,Or.inl ⟨h,vr⟩⟩
    · exact ⟨u,hu,hu',um,Or.inr ⟨h,ul⟩⟩
  have ne : y ≠ z := fun e => mn (by rw [e])
  exact captured (s.fits (by omega)) (s.fits hx') (s.fits (by omega))
    bi bk (s.mates hz hz').1 (s.mates hz hz').2.1 mn hm ends
    (s.sep y x z (by omega) hx' (by omega) (by omega) ne (by omega))

-- On either edge the fixed point centred at the second group excludes
-- color 3 at the first. The one at the first excludes 4 at the second.
lemma limits {x p q : ℕ} (hx : 84 ≤ x) (hx' : x < 171)
    (e : s.edge p q) (hp : (s.v x).has p) (hq : (s.v x).has q) :
    ¬(s.v x).sees (p,3) ∧ ¬(s.v x).sees (q,4) := by
  constructor
  · intro h
    obtain ⟨t,ht,u,hu,et,eu,_,_,left,_⟩ := s.two_ends e.2.1
    rcases left p e with e'|e'
    · apply s.block (y := 28+t) hx hx' (by omega) (by omega)
      · rw [s.second t ht]; exact et.symm ▸ hq
      · rw [s.second t ht]; exact Or.inl (e' ▸ h)
    · apply s.block (y := 56+u) hx hx' (by omega) (by omega)
      · rw [s.third u hu]; exact eu.symm ▸ hq
      · rw [s.third u hu]; exact Or.inl (e' ▸ h)
  · intro h
    obtain ⟨t,ht,u,hu,et,eu,_,_,_,right⟩ := s.two_ends e.1
    rcases right q e with e'|e'
    · apply s.block (y := 28+t) hx hx' (by omega) (by omega)
      · rw [s.second t ht]; exact et.symm ▸ hp
      · rw [s.second t ht]; exact Or.inr (e' ▸ h)
    · apply s.block (y := 56+u) hx hx' (by omega) (by omega)
      · rw [s.third u hu]; exact eu.symm ▸ hp
      · rw [s.third u hu]; exact Or.inr (e' ▸ h)

lemma colors {x : ℕ} (hx : 84 ≤ x) (hx' : x < 171) :
    (s.v x).i ≠ 3 ∧ (s.v x).j ≠ 3 ∧ (s.v x).j ≠ 4 ∧ (s.v x).k ≠ 4 := by
  obtain ⟨a,b⟩ := s.edges (by omega) hx'
  have l : (s.v x).has (s.v x).l := Or.inl rfl
  have m : (s.v x).has (s.v x).m := Or.inr (Or.inl rfl)
  have r : (s.v x).has (s.v x).r := Or.inr (Or.inr rfl)
  obtain ⟨i,j⟩ := s.limits hx hx' a l m
  obtain ⟨j',k⟩ := s.limits hx hx' b m r
  exact ⟨fun e => i (Or.inl ⟨rfl,Or.inr e.symm⟩),
    fun e => j' (Or.inr (Or.inl ⟨rfl,Or.inr e.symm⟩)),
    fun e => j (Or.inr (Or.inl ⟨rfl,Or.inr e.symm⟩)),
    fun e => k (Or.inr (Or.inr ⟨rfl,Or.inr e.symm⟩))⟩

end Arrangement
end TriadBound
