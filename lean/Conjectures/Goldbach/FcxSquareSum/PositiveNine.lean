import Conjectures.Goldbach.FcxSquareSum.PositiveForm

/-
SPDX-License-Identifier: Apache-2.0
The cubic is constant modulo nine on each residue class modulo three.
A represented value must occur, up to sign, on one of four lines.
-/
namespace PositiveGrid
open SquareSmall SquareSmall.Verify

variable {z : ℤ} {g : Form} {D m n : ℕ} {x : Raw}

lemma represented (hs : Solves z D g) : ∃ i j : ℤ, IsCoprime i j ∧ g.F i j = D := by
  obtain ⟨f,u,v,r,s,hi,hd,rfl⟩ := hs
  let t := u*s-v*r
  have ht : t^2=1 := hd
  refine ⟨t*s,-(t*v),⟨u,r,?_⟩,?_⟩
  · unfold t; linear_combination hd
  rw [Form.move_F,show u*(t*s)+r* -(t*v) = 1 by unfold t; linear_combination hd,
    show v*(t*s)+s* -(t*v)=0 by ring]
  simpa [Form.F] using hi.ha

lemma mod_nine (g : Form) (r s i j : ℤ) :
    ∃ k : ℤ, g.F (r+3*i) (s+3*j) = g.F r s+9*k := by
  refine ⟨g.a*(r^2*i+3*r*i^2+3*i^3) + g.e*(s^2*j+3*s*j^2+3*j^3) +
    g.b*(r^2*j+2*r*s*i+6*r*i*j+3*s*i^2+9*i^2*j) +
    g.c*(s^2*i+2*r*s*j+6*s*i*j+3*r*j^2+9*j^2*i),?_⟩
  unfold Form.F
  ring

def hit (d m n : ℕ) :=
  (m+d) % 9 == n % 9 || m % 9 == (n+d) % 9

def possible (x : Raw) (D : ℕ) :=
  let d := D % 9
  hit d x.a 0 || hit d x.t x.w ||
    hit d (x.a+3*(x.b+x.p)+x.t) (3*x.q+x.w) ||
    hit d (x.a+3*x.p+x.w) (3*(x.b+x.q)+x.t)

lemma hit_ok {r s i j : ℤ} (he : g.F (r+3*i) (s+3*j) = D)
    (h : g.F r s = (m:ℤ)-n ∨ g.F r s = -((m:ℤ)-n)) : hit (D % 9) m n := by
  obtain ⟨k,hk⟩ := mod_nine g r s i j
  simp only [hit,Bool.or_eq_true,beq_iff_eq]
  omega

lemma small_residue (i : ℤ) : ∃ r k : ℤ, i=r+3*k ∧ (r=0 ∨ r=1 ∨ r= -1) := by
  have h : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  rcases h with h|h|h
  · exact ⟨0,i/3,by omega,.inl rfl⟩
  · exact ⟨1,i/3,by omega,.inr (.inl rfl)⟩
  exact ⟨-1,i/3+1,by omega,.inr (.inr rfl)⟩

lemma possible_ok (hf : x.Fits g) (hs : Solves z D g) : possible x D := by
  obtain ⟨i,j,hc,he⟩ := represented hs
  obtain ⟨r,u,rfl,hr⟩ := small_residue i
  obtain ⟨s,v,rfl,hs'⟩ := small_residue j
  simp only [possible,Bool.or_eq_true]
  rcases hr with rfl|rfl|rfl <;> rcases hs' with rfl|rfl|rfl
  · obtain ⟨a,b,hh⟩ := hc
    have hl : 3*(a*u+b*v) = 1 := by linear_combination hh
    omega
  · left; left; right; apply hit_ok he; left; simp [Form.F,hf.e]
  · left; left; right; apply hit_ok he; right; simp [Form.F,hf.e]
  · left; left; left; apply hit_ok he; left; simp [Form.F,hf.a]
  · left; right; apply hit_ok he; left; simp [Form.F,hf.a,hf.b,hf.c,hf.e]; ring
  · right; apply hit_ok he; left; simp [Form.F,hf.a,hf.b,hf.c,hf.e]; ring
  · left; left; left; apply hit_ok he; right; simp [Form.F,hf.a]
  · right; apply hit_ok he; right; simp [Form.F,hf.a,hf.b,hf.c,hf.e]; ring
  left; right; apply hit_ok he; right; simp [Form.F,hf.a,hf.b,hf.c,hf.e]; ring

end PositiveGrid
