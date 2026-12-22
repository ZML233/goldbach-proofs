import Conjectures.Cuts.Refute53029f3261d6563ba7362a9c.Geometry

open Finset
namespace TriadBound

def latePoints := Ico 84 171

namespace Word

def L (x : Word) : Mark := (x.l,x.i)
def M (x : Word) : Mark := (x.m,x.j)
def R (x : Word) : Mark := (x.r,x.k)

lemma seeL (x : Word) : x.sees x.L := Or.inl ⟨rfl,Or.inr rfl⟩
lemma seeM (x : Word) : x.sees x.M := Or.inr (Or.inl ⟨rfl,Or.inr rfl⟩)
lemma seeR (x : Word) : x.sees x.R := Or.inr (Or.inr ⟨rfl,Or.inr rfl⟩)

lemma high {y : Word} (hy : y.tail) {g c : ℕ} (h : y.sees (g,c)) : c = 0 ∨ 3 ≤ c := by
  obtain ⟨_,⟨a,_⟩,⟨b,_⟩,⟨d,_⟩⟩ := hy
  simp only [sees] at h
  omega

-- The two consecutive groups of y and the two far groups of z
-- cannot overlap, by their positions on the seven-cycle.
lemma gapMR {x y z : Word} (hx : x.fits) (hy : y.fits) (hz : z.fits)
    (hm : y.has x.m) (hr : y.has x.r) (he : z.r = x.l) :
    ¬ y.has z.l ∧ ¬ y.has z.m := by
  have k := @only_left y hy x.m x.r
  have a := @k z.l hx.2.2.2.2 hm hr
  have b := @k z.m hx.2.2.2.2 hm hr
  unfold fits step at hx hz
  unfold step at a b
  constructor
  · intro h
    have := a h
    omega
  · intro h
    have := b h
    omega

lemma gapLM {x y z : Word} (hx : x.fits) (hy : y.fits) (hz : z.fits)
    (hl : y.has x.l) (hm : y.has x.m) (he : z.l = x.r) :
    ¬ y.has z.m ∧ ¬ y.has z.r := by
  have k := @only_left y hy x.l x.m
  have a := @k z.m hx.2.2.2.1 hl hm
  have b := @k z.r hx.2.2.2.1 hl hm
  unfold fits step at hx hz
  unfold step at a b
  constructor
  · intro h
    have := a h
    omega
  · intro h
    have := b h
    omega

lemma cover {x y z : Word} (e : Mark)
    (pl : y.has x.l ∨ z.has x.l) (pm : y.has x.m) (pr : y.has x.r ∨ z.has x.r)
    (cl : y.sees x.L ∨ z.sees x.L ∨ x.L = e)
    (cm : y.sees x.M) (cr : y.sees x.R ∨ z.sees x.R ∨ x.R = e)
    (q : Mark) (h : x.sees q) : y.sees q ∨ z.sees q ∨ q = e := by
  obtain ⟨g,c⟩ := q
  simp only [sees] at h
  rcases h with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩
  · exact pl.elim (fun h => Or.inl (parent h)) (fun h => Or.inr (Or.inl (parent h)))
  · exact cl
  · exact Or.inl (parent pm)
  · exact Or.inl cm
  · exact pr.elim (fun h => Or.inl (parent h)) (fun h => Or.inr (Or.inl (parent h)))
  · exact cr

lemma clashMR {x y z : Word} (hx : x.fits) (hy : y.tail) (hz : z.fits)
    (hm : y.sees x.M) (hr : y.has x.r) (he : z.r = x.l)
    (alt : (y.sees x.R ∧ z.k = 1) ∨ z.k = x.i) (sep : Separated x y z) : False := by
  have pm : y.has x.m := proj hm
  have pl : z.has x.l := Or.inr (Or.inr he.symm)
  obtain ⟨a,b⟩ := gapMR hx hy.1 hz pm hr he
  have common : ∀ q, y.sees q → z.sees q → x.sees q := by
    rintro ⟨g,c⟩ h h'
    have p : y.has g := proj h
    have u := high hy h
    simp only [sees] at h' ⊢
    rcases h' with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,hc⟩
    · exact (a p).elim
    · exact (b p).elim
    · exact Or.inl ⟨he,by rcases alt with ⟨_,h⟩|h <;> omega⟩
  rcases alt with ⟨r,_⟩|l
  · exact sep x.L (cover x.L (Or.inr pl) pm (Or.inl hr) (Or.inr (Or.inr rfl))
      hm (Or.inl r)) common
  · have e : z.R = x.L := Prod.ext he l
    exact sep x.R (cover x.R (Or.inr pl) pm (Or.inl hr)
      (Or.inr (Or.inl (e ▸ z.seeR))) hm (Or.inr (Or.inr rfl))) common

lemma clashLM {x y z : Word} (hx : x.fits) (hy : y.tail) (hz : z.fits)
    (hm : y.sees x.M) (hl : y.has x.l) (he : z.l = x.r)
    (alt : (y.sees x.L ∧ z.i = 2) ∨ z.i = x.k) (sep : Separated x y z) : False := by
  have pm : y.has x.m := proj hm
  have pr : z.has x.r := Or.inl he.symm
  obtain ⟨a,b⟩ := gapLM hx hy.1 hz hl pm he
  have common : ∀ q, y.sees q → z.sees q → x.sees q := by
    rintro ⟨g,c⟩ h h'
    have p : y.has g := proj h
    have u := high hy h
    simp only [sees] at h' ⊢
    rcases h' with ⟨rfl,hc⟩|⟨rfl,_⟩|⟨rfl,_⟩
    · exact Or.inr (Or.inr ⟨he,by rcases alt with ⟨_,h⟩|h <;> omega⟩)
    · exact (a p).elim
    · exact (b p).elim
  rcases alt with ⟨l,_⟩|r
  · exact sep x.R (cover x.R (Or.inl hl) pm (Or.inr pr) (Or.inl l)
      hm (Or.inr (Or.inr rfl))) common
  · have e : z.L = x.R := Prod.ext he r
    exact sep x.L (cover x.L (Or.inl hl) pm (Or.inr pr) (Or.inr (Or.inr rfl))
      hm (Or.inr (Or.inl (e ▸ z.seeL)))) common

end Word

namespace Arrangement
variable (s : Arrangement)

-- For an end already carrying its fixed color, a shared middle tag
-- rules out sharing even the parent at the opposite end.
lemma noMR {x y : ℕ} (hx : x ∈ latePoints) (hy : y ∈ latePoints) (ne : x ≠ y)
    (hm : (s.v y).sees (s.v x).M) (hr : (s.v y).has (s.v x).r)
    (h : (s.v y).sees (s.v x).R ∨ (s.v x).i = 4) : False := by
  obtain ⟨lx,ux⟩ := mem_Ico.mp hx
  obtain ⟨ly,uy⟩ := mem_Ico.mp hy
  have xl := (s.fits ux).1
  obtain ⟨z,hz,he,alt⟩ : ∃ z < 84, (s.v z).r = (s.v x).l ∧
      (((s.v y).sees (s.v x).R ∧ (s.v z).k = 1) ∨ (s.v z).k = (s.v x).i) := by
    rcases h with h|h
    · obtain ⟨t,ht,et⟩ := s.pa.exists_val xl
      refine ⟨t,by omega,?_⟩
      rw [s.first t ht]
      exact ⟨et,Or.inl ⟨h,rfl⟩⟩
    · obtain ⟨t,ht,et⟩ := s.pd.exists_val xl
      refine ⟨28+t,by omega,?_⟩
      rw [s.second t ht]
      exact ⟨et,Or.inr h.symm⟩
  exact Word.clashMR (s.fits ux) (s.tail y ly uy) (s.fits (by omega)) hm hr he alt
    (s.sep x y z ux uy (by omega) ne (by omega) (by omega))

lemma noLM {x y : ℕ} (hx : x ∈ latePoints) (hy : y ∈ latePoints) (ne : x ≠ y)
    (hm : (s.v y).sees (s.v x).M) (hl : (s.v y).has (s.v x).l)
    (h : (s.v y).sees (s.v x).L ∨ (s.v x).k = 3) : False := by
  obtain ⟨lx,ux⟩ := mem_Ico.mp hx
  obtain ⟨ly,uy⟩ := mem_Ico.mp hy
  have xr := (s.fits ux).2.2.1
  obtain ⟨z,hz,he,alt⟩ : ∃ z < 84, (s.v z).l = (s.v x).r ∧
      (((s.v y).sees (s.v x).L ∧ (s.v z).i = 2) ∨ (s.v z).i = (s.v x).k) := by
    rcases h with h|h
    · obtain ⟨t,ht,et⟩ := s.pb.exists_val xr
      refine ⟨t,by omega,?_⟩
      rw [s.first t ht]
      exact ⟨et,Or.inl ⟨h,rfl⟩⟩
    · obtain ⟨t,ht,et⟩ := s.pc.exists_val xr
      refine ⟨28+t,by omega,?_⟩
      rw [s.second t ht]
      exact ⟨et,Or.inr h.symm⟩
  exact Word.clashLM (s.fits ux) (s.tail y ly uy) (s.fits (by omega)) hm hl he alt
    (s.sep x y z ux uy (by omega) ne (by omega) (by omega))

end Arrangement

end TriadBound
