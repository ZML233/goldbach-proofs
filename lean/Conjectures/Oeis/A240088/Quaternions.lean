import Mathlib

-- SPDX-License-Identifier: Apache-2.0

/-! Centered division of integral quaternions by a positive integer. -/

namespace Polygonal345.Hamilton
open Quaternion
abbrev H := Quaternion ℤ

lemma centerOne (x : ℤ) {d : ℕ} (hd : 0 < d) :
    4 * (x.bmod d) ^ 2 ≤ (d : ℤ) ^ 2 ∧
    (4 * (x.bmod d) ^ 2 = (d : ℤ) ^ 2 → 2 * x.bmod d = -(d:ℤ)) := by
  have h₁ := Int.bmod_le (x := x) hd
  have h₂ := Int.le_bmod (x := x) hd
  have hl : 0 ≤ (d:ℤ) + 2 * x.bmod d := by omega
  have hu : 0 < (d:ℤ) - 2 * x.bmod d := by omega
  constructor
  · linarith only [mul_nonneg hl hu.le]
  intro h
  by_contra hn
  have hl' : 0 < (d:ℤ) + 2 * x.bmod d := by omega
  linarith only [mul_pos hl' hu,h]

def rem (x : H) (d : ℕ) : H := ⟨x.re.bmod d,x.imI.bmod d,x.imJ.bmod d,x.imK.bmod d⟩
def quot (x : H) (d : ℕ) : H := ⟨x.re.bdiv d,x.imI.bdiv d,x.imJ.bdiv d,x.imK.bdiv d⟩

lemma rem_add (x : H) (d : ℕ) : rem x d + (d : ℤ) • quot x d = x := by
  apply Quaternion.ext <;> exact Int.bmod_add_bdiv _ _

private lemma corner_sq (t : ℤ) {a d : ℤ} (h : 2 * a = -d) :
    4 * (a + d * t)^2 = d^2 * (1+4*(t^2-t)) := by
  linear_combination (2*a + 4*d*t - d) * h

lemma corner (t s : H) {d : ℤ}
    (ha : 2*s.re = -d) (hb : 2*s.imI = -d) (hc : 2*s.imJ = -d) (he : 2*s.imK = -d) :
    d^2 ∣ normSq (s + d • t) := by
  refine ⟨1 + normSq t - t.re - t.imI - t.imJ - t.imK, ?_⟩
  rw [normSq_def',normSq_def']
  change (s.re+d*t.re)^2+(s.imI+d*t.imI)^2+(s.imJ+d*t.imJ)^2+(s.imK+d*t.imK)^2 = _
  linarith only [corner_sq t.re ha,corner_sq t.imI hb,corner_sq t.imJ hc,corner_sq t.imK he]

lemma rem_small (x : H) {d : ℕ} (hd : 0 < d)
    (h : Odd d ∨ ¬ (d:ℤ)^2 ∣ normSq x) : normSq (rem x d) < (d:ℤ)^2 := by
  obtain ⟨h₁,g₁⟩ := centerOne x.re hd
  obtain ⟨h₂,g₂⟩ := centerOne x.imI hd
  obtain ⟨h₃,g₃⟩ := centerOne x.imJ hd
  obtain ⟨h₄,g₄⟩ := centerOne x.imK hd
  rw [normSq_def']
  unfold rem
  dsimp only
  by_contra! hn
  have a := g₁ (by linarith)
  rcases h with h|h
  · rw [Nat.odd_iff] at h
    omega
  have b := g₂ (by linarith)
  have c := g₃ (by linarith)
  have e := g₄ (by linarith)
  exact h (rem_add x d ▸ (corner (quot x d) (rem x d) (d := d) a b c e))

lemma norm_pos {x : H} (hx : x ≠ 0) : 0 < normSq x :=
  lt_of_le_of_ne normSq_nonneg (normSq_ne_zero.mpr hx).symm

lemma rem_ne {x : H} {d : ℕ} (h : ¬ (d:ℤ)^2 ∣ normSq x) : rem x d ≠ 0 := by
  intro he
  have hu := rem_add x d
  rw [he,zero_add] at hu
  apply h
  exact ⟨normSq (quot x d), by rw [← normSq_smul,hu]⟩

def Div (d : ℤ) (x : H) : Prop := ∃ y : H, x = d • y

variable {p d : ℤ} {x y : H}

lemma Div.re (h : Div p x) : p ∣ x.re := by
  obtain ⟨z,rfl⟩ := h
  exact ⟨z.re,rfl⟩

lemma Div.norm (h : Div p x) : p^2 ∣ normSq x := by
  obtain ⟨z,rfl⟩ := h
  exact ⟨normSq z,normSq_smul _ _⟩

lemma Div.right (h : Div p x) (y : H) : Div p (x * y) := by
  obtain ⟨z,rfl⟩ := h
  exact ⟨z*y,smul_mul_assoc _ _ _⟩

lemma Div.left (h : Div p x) (y : H) : Div p (y * x) := by
  obtain ⟨z,rfl⟩ := h
  exact ⟨y*z,mul_smul_comm _ _ _⟩

lemma Div.sub (h : Div p x) (g : Div p y) : Div p (x-y) := by
  obtain ⟨z,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  exact ⟨z-w,(smul_sub _ _ _).symm⟩

lemma Div.cancel (h : Div p (d • x)) (hc : IsCoprime p d) : Div p x := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨a,b,hab⟩ := hc
  refine ⟨a • x + b • z, ?_⟩
  calc
    _ = (a*p+b*d) • x := by rw [hab,one_smul]
    _ = p • (a • x + b • z) := by
      rw [add_smul,mul_smul,mul_smul,hz,smul_add,smul_comm a p,smul_comm b p]

end Polygonal345.Hamilton

/-! A prime-norm left multiplier with prescribed right kernel, by four-square descent. -/
namespace Polygonal345.Hamilton
open Quaternion

variable {p d : ℕ} {A x : H}

lemma div_norm (hp : p.Prime) (ha : ¬ (p:ℤ) ∣ A.re) (h : Div p (x * A)) :
    (p:ℤ) ∣ normSq x := by
  have hz := h.left (star x)
  rw [← mul_assoc,star_mul_self,coe_mul_eq_smul] at hz
  have ht : (p:ℤ) ∣ normSq x * A.re := hz.re
  exact ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp ht).resolve_right ha

lemma div_initial (p : ℕ) (A : H) (hn : (p:ℤ) ∣ normSq A) :
    Div p (rem (star A) p * A) := by
  have h : Div p (star A * A) := by
    obtain ⟨k,hk⟩ := hn
    rw [star_mul_self,hk]
    exact ⟨(k : H),(smul_coe _ _).symm⟩
  have h' : Div p ((p:ℤ) • quot (star A) p) := ⟨_,rfl⟩
  rw [show rem (star A) p = star A - (p:ℤ) • quot (star A) p from
    eq_sub_of_add_eq (rem_add _ _), sub_mul]
  exact h.sub (h'.right _)

lemma candidate (hp : p.Prime) (ha : ¬ (p:ℤ) ∣ A.re) (hx : Div p (x * A))
    (h₁ : 0 < normSq x) (h₂ : normSq x < (p:ℤ)^2) :
    ∃ d : ℕ, 0 < d ∧ d < p ∧ normSq x = (d:ℤ)*p := by
  obtain ⟨k,hk⟩ := div_norm hp ha hx
  have hpos : (0:ℤ) < p := by exact_mod_cast hp.pos
  have hk' := pos_of_mul_pos_left (show 0 < k * p by rwa [mul_comm,← hk]) hpos.le
  have hk'' : k < p := lt_of_mul_lt_mul_left (by rw [← hk,← sq]; exact h₂) hpos.le
  exact ⟨k.toNat,by omega,by omega,by rw [Int.toNat_of_nonneg hk'.le,mul_comm,← hk]⟩

lemma descent_identity (hn : normSq x = (d:ℤ)*p) :
    ∃ z : H, star (rem x d) * x = (d:ℤ) • z := by
  refine ⟨(↑(p:ℤ):H) - star (quot x d) * x,?_⟩
  rw [show rem x d = x - (d:ℤ) • quot x d from eq_sub_of_add_eq (rem_add _ _),
    star_sub,Quaternion.star_smul,sub_mul,star_mul_self,hn,smul_mul_assoc,smul_sub]
  congr 1

lemma descent_step (hp : p.Prime) (hd : 1 < d) (hpd : d < p)
    (hx : Div p (x * A)) (hn : normSq x = (d:ℤ)*p) :
    ∃ z : H, Div p (z * A) ∧ 0 < normSq z ∧ normSq z < normSq x := by
  have hd' : 0 < (d:ℤ) := by omega
  have hp' : 0 < (p:ℤ) := by omega
  have hnx : 0 < normSq x := by rw [hn]; positivity
  have hnd : ¬ (d:ℤ)^2 ∣ normSq x := by
    rw [hn,sq,mul_dvd_mul_iff_left hd'.ne',Int.natCast_dvd_natCast]
    intro h
    exact (hp.eq_one_or_self_of_dvd _ h).elim (by omega) (by omega)
  have hc : IsCoprime (p:ℤ) d :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hpd)).isCoprime
  obtain ⟨z,hz⟩ := descent_identity hn
  have hv : Div p ((d:ℤ) • (z * A)) := by
    rw [← smul_mul_assoc,← hz,mul_assoc]
    exact hx.left _
  have he := congrArg normSq hz
  rw [map_mul,normSq_star,normSq_smul] at he
  have hl := rem_small x (show 0 < d by omega) (Or.inr hnd)
  have hk := norm_pos (rem_ne hnd)
  refine ⟨z,hv.cancel hc,?_,?_⟩
  · exact pos_of_mul_pos_right (by rw [← he]; exact mul_pos hk hnx) (sq_nonneg (d:ℤ))
  · apply lt_of_mul_lt_mul_left _ (sq_nonneg (d:ℤ))
    rw [← he]
    exact mul_lt_mul_of_pos_right hl hnx

theorem multiplier (hp : p.Prime) (ho : Odd p) (ha : ¬ (p:ℤ) ∣ A.re)
    (hn : (p:ℤ) ∣ normSq A) : ∃ r : H, normSq r = p ∧ Div p (r * A) := by
  classical
  have hr := div_initial p A hn
  have hr' : rem (star A) p ≠ 0 := by
    intro h
    have ht := rem_add (star A) p
    rw [h,zero_add] at ht
    exact ha (by simpa only [Quaternion.re_star] using (show Div p (star A) from ⟨_,ht.symm⟩).re)
  have hm : ∃ d : ℕ, 0 < d ∧ d < p ∧
      ∃ x : H, Div p (x * A) ∧ normSq x = (d:ℤ)*p := by
    obtain ⟨d,hd,hpd,he⟩ := candidate hp ha hr (norm_pos hr') (rem_small _ hp.pos (Or.inl ho))
    exact ⟨d,hd,hpd,_,hr,he⟩
  obtain ⟨d,⟨hd,hpd,x,hx,hnx⟩,hmin⟩ := Nat.findX hm
  rcases eq_or_lt_of_le (show 1 ≤ d by omega) with hd|hd
  · subst d
    exact ⟨x,by simpa using hnx,hx⟩
  obtain ⟨z,hz,h₁,h₂⟩ := descent_step hp hd hpd hx hnx
  have h₃ : normSq x < (p:ℤ)^2 := by
    rw [hnx,sq]
    exact mul_lt_mul_of_pos_right (by omega) (by omega)
  obtain ⟨c,hc,hcp,he⟩ := candidate hp ha hz h₁ (h₂.trans h₃)
  have hcd : (c:ℤ) < d := lt_of_mul_lt_mul_right (by rwa [← he,← hnx]) (Int.natCast_nonneg p)
  exact False.elim (hmin c (by omega) ⟨hc,hcp,z,hz,he⟩)

end Polygonal345.Hamilton

/-! Transport a pure quaternion through a split prime. -/

namespace Polygonal345.Hamilton
open Quaternion

def vec (a b c : ℤ) : H := ⟨0,a,b,c⟩

@[simp] lemma norm_vec (a b c : ℤ) : normSq (vec a b c) = a^2+b^2+c^2 := by
  simp [normSq_def',vec]

lemma shift {V : H} (hv : V.re = 0) (t : ℤ) :
    normSq ((Quaternion.coe t) + V) = t^2 + normSq V := by
  rw [normSq_add,normSq_coe,coe_mul_eq_smul,Quaternion.re_smul,Quaternion.re_star,hv,smul_zero]
  ring

lemma real_cycle (a b : H) : (a*b).re = (b*a).re := by
  rw [re_mul,re_mul]
  ring

lemma conjugate {V r : H} {p t : ℤ} (hp : 0 < p) (hv : V.re = 0)
    (hr : normSq r = p) (hd : Div p (r * ((Quaternion.coe t) + V))) :
    ∃ W : H, W.re = 0 ∧ normSq W = normSq V ∧ r * V = W * r := by
  have ht : Div p (r * (Quaternion.coe t) * star r) := by
    rw [mul_coe_eq_smul,smul_mul_assoc,self_mul_star,hr,smul_coe,mul_comm]
    exact ⟨(Quaternion.coe t),(smul_coe _ _).symm⟩
  have he := (hd.right (star r)).sub ht
  rw [mul_add,add_mul,add_sub_cancel_left] at he
  obtain ⟨W,hW⟩ := he
  have hw : r * V = W * r := by
    have h := congrArg (· * r) hW
    rw [mul_assoc,star_mul_self,hr,mul_coe_eq_smul,smul_mul_assoc] at h
    exact (smul_right_inj hp.ne').mp h
  refine ⟨W,?_,?_,hw⟩
  · have h := congrArg QuaternionAlgebra.re hW
    change (r * V * star r).re = p * W.re at h
    rw [real_cycle,← mul_assoc,star_mul_self,hr,coe_mul_eq_smul,Quaternion.re_smul,
      hv,smul_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hp.ne'
  · have h := congrArg normSq hw
    rw [map_mul,map_mul,hr,mul_comm (normSq W)] at h
    exact (mul_left_cancel₀ hp.ne' h).symm

theorem move {V : H} {p : ℕ} {t : ℤ} (hp : p.Prime) (ho : Odd p)
    (hv : V.re = 0) (ht : ¬(p:ℤ) ∣ t) (hd : (p:ℤ) ∣ t^2 + normSq V) :
    ∃ r W : H, normSq r = p ∧ Div p (r * ((Quaternion.coe t) + V)) ∧
      W.re = 0 ∧ normSq W = normSq V ∧ r * V = W * r := by
  rw [← shift hv] at hd
  obtain ⟨r,hr,h⟩ := multiplier hp ho (by simpa [hv] using ht) hd
  obtain ⟨W,hW⟩ := conjugate (by exact_mod_cast hp.pos) hv hr h
  exact ⟨r,W,hr,h,hW⟩

def Small (e : ℤ) : Prop := e = 1 ∨ e = 2 ∨ e = 4

def Carries (V E : H) (p : ℕ) (t : ℤ) : Prop :=
  ∃ z : H, ∃ e : ℤ, Small e ∧ normSq z = e * p ∧ Div p (z * ((Quaternion.coe t) + V)) ∧ z * V = E * z

lemma carries_of_move {V W E r g : H} {p : ℕ} {t : ℤ} (hr : normSq r = p)
    (hd : Div p (r * ((Quaternion.coe t) + V))) (h : r * V = W * r)
    (hg : Small (normSq g)) (hk : g * W = E * g) : Carries V E p t := by
  refine ⟨g*r,_,hg,by rw [map_mul,hr],?_,?_⟩
  · rw [mul_assoc]
    exact hd.left g
  · rw [mul_assoc,h,← mul_assoc,hk,mul_assoc]

lemma mixed_commutes {V E z w : H} (hv : V.re = 0) (he : E.re = 0)
    (hz : z * V = E * z) (hw : w * V = E * w) : star w * z * V = V * (star w * z) := by
  have h := congrArg star hw
  rw [star_mul,star_mul,Quaternion.star_eq_neg.mpr hv,Quaternion.star_eq_neg.mpr he,
    neg_mul,mul_neg,neg_inj] at h
  rw [mul_assoc,hz,← mul_assoc,← h,mul_assoc]

end Polygonal345.Hamilton

/-! Small elements of the integral centralizer of a primitive vector. -/
namespace Polygonal345.Hamilton
open Quaternion

variable {V z : H} {a b M C P e f : ℤ}

lemma central_norm (hv : V.re = 0) (hz : z * V = V * z) :
    normSq z * normSq V = (z * V).re^2 + normSq V * z.re^2 := by
  have hi : (z*V).imI = (V*z).imI := by rw [hz]
  have hj : (z*V).imJ = (V*z).imJ := by rw [hz]
  have hk : (z*V).imK = (V*z).imK := by rw [hz]
  have hi' : (z*V).imI = z.re * V.imI := by
    rw [imI_mul,imI_mul,hv] at hi
    rw [imI_mul,hv]
    linarith
  have hj' : (z*V).imJ = z.re * V.imJ := by
    rw [imJ_mul,imJ_mul,hv] at hj
    rw [imJ_mul,hv]
    linarith
  have hk' : (z*V).imK = z.re * V.imK := by
    rw [imK_mul,imK_mul,hv] at hk
    rw [imK_mul,hv]
    linarith
  rw [← map_mul, normSq_def', hi',hj',hk',normSq_def',hv]
  ring

lemma central_form (hv : V.re = 0) (hz : z * V = V * z)
    (hs : Squarefree (normSq V)) (hp : 0 < normSq V) :
    ∃ b : ℤ, normSq z = z.re^2 + normSq V * b^2 := by
  have he := central_norm hv hz
  have hd : normSq V ∣ (z*V).re ^ 2 := ⟨normSq z-z.re^2, by linarith⟩
  obtain ⟨b,hb⟩ := hs.isRadical 2 _ hd
  refine ⟨b,mul_left_cancel₀ hp.ne' ?_⟩
  rw [hb] at he
  linarith only [he]

lemma residue4 (a : ℤ) : a^2 % 4 = if a % 2 = 0 then 0 else 1 := by
  rw [sq,Int.mul_emod]
  rcases show a % 4=0 ∨ a % 4=1 ∨ a % 4=2 ∨ a % 4=3 by omega with h|h|h|h <;>
    rw [h] <;> split <;> omega

lemma remove_four (hm : M % 4 = 2) (h : a^2 + M*b^2 = 4*C) :
    ∃ a' b' : ℤ, a'^2 + M*b'^2 = C ∧ b = 2*b' := by
  have ha := residue4 a
  have hb := residue4 b
  have ht : (M*b^2) % 4 = (2 * (b^2 % 4)) % 4 := by rw [Int.mul_emod M,hm]
  have hd : a % 2 = 0 ∧ b % 2 = 0 := by
    split at ha <;> split at hb <;> omega
  obtain ⟨x,hx⟩ := Int.dvd_of_emod_eq_zero hd.1
  obtain ⟨y,hy⟩ := Int.dvd_of_emod_eq_zero hd.2
  rw [hx,hy] at h
  exact ⟨x,y,by linarith,hy⟩

lemma vanish_small (hm : 0 < M) (h : a^2 + M*b^2 < M) : b = 0 := by
  by_contra hb
  have h₀ := sq_pos_of_ne_zero hb
  have h₁ : 1 ≤ b^2 := by omega
  nlinarith [mul_le_mul_of_nonneg_left h₁ hm.le]

lemma vanish_scaled (hm : M % 4 = 2) (hp : 0 < P) (hu : 2*P < M)
    (he : Small e) (hf : Small f) (h : a^2 + M*b^2 = e*f*P) : b = 0 := by
  have hs : 0 < M := by omega
  have hdis : e*f = 1 ∨ e*f = 2 ∨ e*f = 4 ∨ e*f = 8 ∨ e*f = 16 := by
    rcases he with rfl|rfl|rfl <;> rcases hf with rfl|rfl|rfl <;> decide
  rcases hdis with hl|hl|hl|hl|hl
  · rw [hl] at h
    exact vanish_small (a := a) hs (by linarith)
  · rw [hl] at h
    exact vanish_small (a := a) hs (by linarith)
  · rw [hl] at h
    obtain ⟨u,v,hw,hv⟩ := remove_four hm h
    have := vanish_small (a := u) (b := v) hs (by linarith)
    omega
  · rw [hl,show 8*P = 4*(2*P) by ring] at h
    obtain ⟨u,v,hw,hv⟩ := remove_four hm h
    have := vanish_small (a := u) (b := v) hs (by linarith)
    omega
  · rw [hl,show 16*P = 4*(4*P) by ring] at h
    obtain ⟨u,v,hw,hv⟩ := remove_four hm h
    obtain ⟨x,y,hz,hy⟩ := remove_four hm hw
    have := vanish_small (a := x) (b := y) hs (by linarith)
    omega

lemma real_of_central (hv : V.re = 0) (hz : z * V = V * z)
    (hs : Squarefree (normSq V)) (hm : normSq V % 4 = 2)
    (hp : 0 < P) (hu : 2*P < normSq V) (he : Small e) (hf : Small f)
    (h : normSq z = e*f*P) : z = Quaternion.coe z.re := by
  obtain ⟨b,hb⟩ := central_form hv hz hs (by omega)
  have h₀ := vanish_scaled hm hp hu he hf (hb.symm.trans h)
  rw [normSq_def',h₀] at hb
  have ht : z.imI = 0 ∧ z.imJ = 0 ∧ z.imK = 0 := by
    have h₁ := sq_nonneg z.imI
    have h₂ := sq_nonneg z.imJ
    have h₃ := sq_nonneg z.imK
    exact ⟨sq_eq_zero_iff.mp (by linarith),sq_eq_zero_iff.mp (by linarith),
      sq_eq_zero_iff.mp (by linarith)⟩
  exact Quaternion.ext _ _ rfl ht.1 ht.2.1 ht.2.2

end Polygonal345.Hamilton

/-! A common image determines the prime and the root. -/
namespace Polygonal345.Hamilton
open Quaternion

variable {p q : ℕ} {e f a c t u : ℤ} {z w V E : H}

lemma prime_coprime (hp : p.Prime) (h : ¬ (p:ℤ) ∣ c) : IsCoprime (p:ℤ) c := by
  rw [Int.natCast_dvd] at h
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
  exact hp.coprime_iff_not_dvd.mpr h

lemma small_not_dvd (hp : 4 < p) (he : Small e) : ¬(p:ℤ) ∣ e := by
  intro hd
  have hl : 0 < e ∧ e ≤ 4 := by rcases he with rfl|rfl|rfl <;> decide
  have ht := Int.le_of_dvd hl.1 hd
  omega

lemma compare_scalar (hp : p.Prime) (hq : q.Prime) (hl : 4 < p)
    (he : Small e) (hf : Small f) (h : a^2 = e*f*((p:ℤ)*q)) :
    p = q ∧ ∃ c : ℤ, a = (p:ℤ)*c ∧ IsCoprime (p:ℤ) c := by
  have hpr := Nat.prime_iff_prime_int.mp hp
  have hef : ¬(p:ℤ) ∣ e*f := mt hpr.dvd_mul.mp
    (not_or.mpr ⟨small_not_dvd hl he, small_not_dvd hl hf⟩)
  have ha : (p:ℤ) ∣ a := hpr.dvd_of_dvd_pow (n := 2) (by
    rw [h]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  obtain ⟨c,rfl⟩ := ha
  have h' : e*f*q = (p:ℤ)*c^2 := by
    apply mul_left_cancel₀ hpr.ne_zero
    linarith only [h]
  have hd : (p:ℤ) ∣ q := (hpr.dvd_mul.mp (show (p:ℤ) ∣ e*f*q from ⟨_,h'⟩)).resolve_left hef
  have heq := (hq.eq_one_or_self_of_dvd _ (Int.natCast_dvd_natCast.mp hd)).resolve_left hp.ne_one
  subst q
  have hc : c^2 = e*f := mul_left_cancel₀ hpr.ne_zero (by linarith only [h'])
  refine ⟨rfl,c,rfl,prime_coprime hp ?_⟩
  intro g
  apply hef
  rw [← hc]
  exact dvd_trans g (dvd_pow_self _ (by decide))

lemma same_line (hp : p.Prime) (hw : normSq w = f*p)
    (h : star w * z = Quaternion.coe ((p:ℤ)*c)) : f • z = c • w := by
  have hn : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have ht := congrArg (w * ·) h
  rw [← mul_assoc,self_mul_star,hw,coe_mul_eq_smul,mul_coe_eq_smul,mul_comm f,
    mul_smul,mul_smul] at ht
  exact (smul_right_inj hn).mp ht

lemma compare_root (hp : p.Prime) (hl : 4 < p) (hf : Small f) (hw : normSq w = f*p)
    (hz : Div p (z * (Quaternion.coe t + V))) (hw' : Div p (w * (Quaternion.coe u + V)))
    (heq : f • z = c • w) (hc : IsCoprime (p:ℤ) c) : (p:ℤ) ∣ t-u := by
  have hd : Div p (c • (w * (Quaternion.coe t + V))) := by
    rw [← smul_mul_assoc,← heq,smul_mul_assoc]
    obtain ⟨v,hv⟩ := hz
    exact ⟨f • v,by rw [hv,smul_comm]⟩
  have h := (hd.cancel hc).sub hw'
  rw [mul_add,mul_add,add_sub_add_right_eq_sub,mul_coe_eq_smul,mul_coe_eq_smul,
    ← sub_smul] at h
  by_contra ht
  have hn := (h.cancel (prime_coprime hp ht)).norm
  have hp' : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [hw,sq,mul_comm f,mul_dvd_mul_iff_left hp'] at hn
  exact small_not_dvd hl hf hn

theorem Carries.unique (hv : V.re = 0) (hE : E.re = 0)
    (hs : Squarefree (normSq V)) (hm : normSq V % 4 = 2) (hp : p.Prime)
    (hq : q.Prime) (hl : 4 < p) (hu : 2*((p:ℤ)*q) < normSq V)
    (hz : Carries V E p t) (hw : Carries V E q u) : p = q ∧ (p:ℤ) ∣ t-u := by
  obtain ⟨z,e,he,hnz,hdz,hz⟩ := hz
  obtain ⟨w,f,hf,hnw,hdw,hw⟩ := hw
  have h₀ : 0 < (p:ℤ)*q := by have := hq.pos; positivity
  have h : normSq (star w * z) = e*f*((p:ℤ)*q) := by
    rw [map_mul,normSq_star,hnw,hnz]
    ring
  have heq := real_of_central hv (mixed_commutes hv hE hz hw) hs hm h₀ hu he hf h
  have h' : (star w * z).re^2 = e*f*((p:ℤ)*q) := by
    rw [← normSq_coe,← heq,h]
  obtain ⟨rfl,c,hc,hcp⟩ := compare_scalar hp hq hl he hf h'
  rw [hc] at heq
  exact ⟨rfl,compare_root hp hl hf hnw hdz hdw (same_line hp hnw heq) hcp⟩

end Polygonal345.Hamilton
