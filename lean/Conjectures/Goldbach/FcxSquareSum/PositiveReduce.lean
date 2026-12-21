import Conjectures.Goldbach.FcxSquareSum.PositiveForm

/-
SPDX-License-Identifier: Apache-2.0
Diagonal reduction including the signs on the edges of a fundamental strip.
-/
namespace PositiveGrid
open SquareLarge SquareSmall SquareSmall.Form

structure Chosen (z : ℤ) (g : Form) : Prop where
  reduced : Reduced false z g
  tight : 27*g.a^4 ≤ 256*z
  edge : g.b = 0 ∨ 2*g.b = g.a → 0 ≤ g.J

variable {f : Form} {z D u v r s : ℤ}

theorem reflect_basis (hf : f.good) (hd : (u*s-v*r)^2 = 1)
    (hn : (f.move u v r s).normal) :
    ∃ R S : ℤ, (u*S-v*R)^2 = 1 ∧ (f.move u v R S).normal ∧
      ((f.move u v R S).b = 0 ∨ 2*(f.move u v R S).b = (f.move u v R S).a →
        0 ≤ (f.move u v R S).J) := by
  let g := f.move u v r s
  by_cases h : g.b = 0 ∨ 2*g.b = g.a
  · by_cases hJ : 0 ≤ g.J
    · exact ⟨r,s,hd,hn,fun _ => hJ⟩
    obtain ⟨k,hk⟩ : ∃ k : ℤ, k*g.a = 2*g.b := by
      rcases h with h|h
      · exact ⟨0,by rw [h]; ring⟩
      exact ⟨1,by rw [h,one_mul]⟩
    let R := k*u-r
    let S := k*v-s
    let p := f.move u v R S
    have hd' : (u*S-v*R)^2 = 1 := by unfold R S; linear_combination hd
    have ha : p.a = g.a := rfl
    have hb : p.b = g.b := by
      have hh : p.b = k*g.a-g.b := by
        unfold p g R S
        simp only [move,polar,F]
        ring
      rw [hh,hk]; ring
    have he : p.A = g.A := (move_A hf hd').trans (move_A hf hd).symm
    have hB : p.B = k*g.A-g.B := by
      rw [show g.A = _ from move_A hf hd]
      unfold p g R S
      simp only [move,mid,H]
      ring
    have hj : p.J = -g.J := by
      rw [J,J,hb,he,ha,hB]
      linear_combination -g.A*hk
    refine ⟨R,S,hd',?_,fun _ => (show 0 ≤ p.J by rw [hj]; omega)⟩
    change p.normal
    change g.normal at hn
    unfold normal at hn ⊢
    rw [ha,hb]
    omega
  exact ⟨r,s,hd,hn,fun ht => False.elim (h ht)⟩

theorem Input.reduce (hi : Input z D f) :
    ∃ g : Form, Chosen z g ∧ Solves z D g := by
  have hz := hi.hz
  have he := hi.hd
  let t := Real.sqrt (z:ℝ)
  have ht : 0 < t := Real.sqrt_pos.2 (by exact_mod_cast hz)
  have ht₂ : t^2=(z:ℝ) := Real.sq_sqrt (by positivity)
  obtain ⟨m,hm⟩ := diagonal (r:=t) hi.good hi.hA (by rw [he];exact ht₂)
  obtain ⟨u,v,r,s,hd,_,hb⟩ := Plane.hermite (m:=m) (by rw [hm.det]; positivity)
  obtain ⟨U,V,R,S,hd₀,hg₀,hq⟩ := normal_form m hi.good (by omega) hd
  obtain ⟨R',S',hd',hg,hj⟩ := reflect_basis hi.good hd₀ hg₀
  rw [← hq] at hb
  obtain ⟨ha,h₁⟩ := column_bounds hm ht₂ ht hb
  rw [← move_A hi.good hd'] at ha
  have h₂ : 3*(f.F U V)^4 ≤ 1024*z := by omega
  refine ⟨f.move U V R' S',⟨⟨move_good hi.good hd',(move_disc hi.good hd').trans hi.hd,
    hg,ha,h₂,coprime_content hi.good hd' hi.cop,
    fun h => ⟨hi.active_three h U V,hi.active_three h R' S'⟩⟩,h₁,hj⟩,f,U,V,R',S',hi,hd',rfl⟩

end PositiveGrid
