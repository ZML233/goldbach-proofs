import Conjectures.Erdos.Oai14Beal.EisensteinPart01
import Conjectures.Goldbach.FctCube25.PEnvelope
import Conjectures.Goldbach.FctCube25.PNonunit
import Conjectures.Goldbach.FctCube25.PSite
import Conjectures.Goldbach.FctCube25.PUnitOdd
import Conjectures.Goldbach.FctCube25.PUnitTwo
import Conjectures.Goldbach.FctCube25.PWJet

/- Base -/
section
namespace CubeprimeHeight
open OAI.NumberTheory.Beal

structure Frame (x y z : ℤ) : Prop where
  hx : 0 < x.natAbs
  hy : 0 < y.natAbs
  hz : 0 < z.natAbs
  xy : x.natAbs.Coprime y.natAbs
  xz : x.natAbs.Coprime z.natAbs
  yz : y.natAbs.Coprime z.natAbs
  eqn : x^2 + y^3 = z
  full : Full 25 z.natAbs

theorem normalize {x y A : ℕ} (h : PrimitiveSum A (x^2) (y^3)) (ha : Full 25 A) :
    ∃ b c : ℤ, b.natAbs = y ∧ c.natAbs = A ∧ Frame x b c := by
  have hx := Nat.pos_of_ne_zero (show x ≠ 0 from fun e => by
    have := h.b_pos
    simp [e] at this)
  have hy := Nat.pos_of_ne_zero (show y ≠ 0 from fun e => by
    have := h.c_pos
    simp [e] at this)
  have xy : x.Coprime y := Nat.Coprime.of_dvd (dvd_pow_self _ (by decide : 2 ≠ 0))
    (dvd_pow_self _ (by decide : 3 ≠ 0)) h.bc
  have xa : x.Coprime A := Nat.Coprime.of_dvd_left (dvd_pow_self _ (by decide)) h.ab.symm
  have ya : y.Coprime A := Nat.Coprime.of_dvd_left (dvd_pow_self _ (by decide)) h.ac.symm
  have mk (b c : ℤ) (hb : b.natAbs = y) (hc : c.natAbs = A)
      (he : (x:ℤ)^2+b^3=c) : Frame x b c := by
    refine ⟨hx, hb.symm ▸ hy, hc.symm ▸ h.a_pos, ?_, ?_, ?_, he, ?_⟩
    · rwa [hb]
    · rwa [hc]
    · rwa [hb,hc]
    · rwa [hc]
  rcases h.eqn with e|e|e
  · exact ⟨y,A,rfl,rfl,mk _ _ rfl rfl (by exact_mod_cast e.symm)⟩
  · refine ⟨-(y:ℤ), A, Int.natAbs_neg _, rfl, mk _ _ (Int.natAbs_neg _) rfl ?_⟩
    have t : (x:ℤ)^2 = A + (y:ℤ)^3 := by exact_mod_cast e
    rw [t]
    ring
  · refine ⟨-(y:ℤ), -(A:ℤ), Int.natAbs_neg _, Int.natAbs_neg _,
      mk _ _ (Int.natAbs_neg _) (Int.natAbs_neg _) ?_⟩
    have t : (y:ℤ)^3 = A + (x:ℤ)^2 := by exact_mod_cast e
    rw [show (-(y:ℤ))^3 = -((y:ℤ)^3) by ring, t]
    ring

theorem primitive {x y z n : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxy : x.Coprime y) (hxz : x.Coprime z) (hyz : y.Coprime z)
    (he : x^2 + y^3 = z^n ∨ x^2 + z^n = y^3 ∨ y^3 + z^n = x^2) :
    PrimitiveSum (z^n) (x^2) (y^3) := by
  exact ⟨pow_pos hz _, pow_pos hx _, pow_pos hy _,
    (hxz.symm.pow_left n).pow_right 2, (hxy.pow_left 2).pow_right 3,
    (hyz.symm.pow_left n).pow_right 3, by omega⟩

end CubeprimeHeight
end

/- Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0.
   Cover with modifications for Goldbach, version 4.36 and the indicated heights. -/
section
noncomputable section
namespace CubeprimeHeight
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open CubeTwentyFive.Price (split_quartic regular regular_inv)

def ratio (y z : ℤ) : Qbar := 64 * (y:Qbar)^3 / (z:Qbar)

structure Cover (y z : ℤ) where
  a : Fin 4 → Qbar
  b : Fin 4 → Qbar
  nb : ∀ i, b i ≠ 0
  scale : ∀ i, (a i)^6 * (b i)^2 = (z:Qbar)
  split : ∀ u : Qbar, (∏ i, (u - (a i / b i)^2)) =
    (u - 1) * (u - 9)^3 + ratio y z * u^3

variable {x y z : ℤ}

theorem base_nonzero (h : Frame x y z) : (y:Qbar) ≠ 0 ∧ (z:Qbar) ≠ 0 := by
  constructor
  · exact_mod_cast Int.natAbs_pos.mp h.hy
  · exact_mod_cast Int.natAbs_pos.mp h.hz

theorem cover_exists (h : Frame x y z) : Nonempty (Cover y z) := by
  obtain ⟨T,ht⟩ := split_quartic (ratio y z)
  have nz (i : Fin 4) : T i ≠ 0 := by
    intro e
    have f := ht 0
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [e,sub_zero])] at f
    norm_num at f
  choose t et using (fun i => IsAlgClosed.exists_pow_nat_eq (T i) (by decide : 0 < 2))
  have nt (i : Fin 4) : t i ≠ 0 := by
    intro e
    apply nz i
    rw [← et, e, zero_pow (by decide : 2 ≠ 0)]
  choose b eb using (fun i => IsAlgClosed.exists_pow_nat_eq
    ((z:Qbar) / (t i)^6) (by decide : 0 < 8))
  have hz := (base_nonzero h).2
  have nb (i : Fin 4) : b i ≠ 0 := by
    intro e
    have g := eb i
    rw [e, zero_pow (by decide : 8 ≠ 0)] at g
    exact div_ne_zero hz (pow_ne_zero _ (nt i)) g.symm
  refine ⟨⟨fun i => t i * b i, b, nb, fun i => ?_, fun u => ?_⟩⟩
  · rw [mul_pow, mul_assoc, ← pow_add, show 6+2 = 8 by rfl, eb,
      mul_div_cancel₀ _ (pow_ne_zero _ (nt i))]
  · simp only [mul_div_cancel_right₀ _ (nb _), et]
    exact ht u

namespace Cover
variable (r : Cover y z)

lemma is_root (i : Fin 4) :
    ((r.a i / r.b i)^2 - 1) * ((r.a i / r.b i)^2 - 9)^3 +
      ratio y z * ((r.a i / r.b i)^2)^3 = 0 := by
  rw [← r.split]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)

lemma scaled (h : Frame x y z) (i : Fin 4) :
    ((r.a i)^2 - (r.b i)^2) * ((r.a i)^2 - 9*(r.b i)^2)^3 =
      -64 * (y:Qbar)^3 := by
  let a := r.a i
  let b := r.b i
  have hn : b ≠ 0 := r.nb i
  have hz := (base_nonzero h).2
  have h1 : (a^2 - b^2) * (a^2 - 9*b^2)^3 +
      ratio y z * (a^6*b^2) = 0 := by
    calc
      _ = (((a/b)^2 - 1) * ((a/b)^2 - 9)^3 + ratio y z * ((a/b)^2)^3) * b^8 := by
        field_simp
      _ = 0 := by rw [show ((a/b)^2 - 1) * ((a/b)^2 - 9)^3 +
        ratio y z * ((a/b)^2)^3 = 0 from r.is_root i, zero_mul]
  rw [show a^6*b^2 = (z:Qbar) from r.scale i, ratio,
      div_mul_cancel₀ _ hz] at h1
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_left h1

end Cover

namespace Cover

variable {x y z : ℤ}

lemma envelope (r : Cover y z) (h : Frame x y z) (w : Qbar) :
    ∃ R : Finset Qbar, R.card ≤ 16 ∧ inverseStable w R ∧
      (∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) ∧
      ∀ i t, t^2 = (r.a i / r.b i)^2 → t ∈ R := by
  classical
  let S := Finset.univ.biUnion fun i => Polynomial.nthRootsFinset 2 ((r.a i / r.b i)^2)
  have cs : S.card ≤ 8 := by
    have hc : S.card ≤ (Finset.univ : Finset (Fin 4)).card * 2 :=
      Finset.card_biUnion_le_card_mul _ _ _ fun _ _ =>
        (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
    exact hc.trans (by simp)
  have mem (t : Qbar) : t ∈ S ↔ ∃ i, t^2 = (r.a i / r.b i)^2 := by
    simp [S, Polynomial.mem_nthRootsFinset (by decide : 0 < 2)]
  have zero (t : Qbar) : t ∈ S ↔
      (t^2 - 1) * (t^2 - 9)^3 + ratio y z * (t^2)^3 = 0 := by
    rw [mem, ← r.split, Finset.prod_eq_zero_iff]
    simp only [Finset.mem_univ, true_and, sub_eq_zero]
  have stable (t : Qbar) (ht : t ∈ S) (σ : Qbar →+* Qbar) : σ t ∈ S := by
    rw [zero] at ht ⊢
    simpa [ratio, map_div₀, map_ofNat] using congrArg σ ht
  have nr : ratio y z ≠ 0 := by
    obtain ⟨hy,hz⟩ := base_nonzero h
    unfold ratio
    exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hy)) hz
  have safe (t : Qbar) (ht : t ∈ S) : regular t := by
    have e := (zero t).mp ht
    refine ⟨?_,?_,?_⟩ <;> intro he <;> rw [he] at e <;> norm_num at e
    · exact nr e
    · exact nr e
  refine ⟨S ∪ S.image Inv.inv, ?_, ?_, ?_, ?_⟩
  · have hcard : (S.image Inv.inv).card ≤ 8 := Finset.card_image_le.trans cs
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add cs hcard)
  · intro t ht σ
    simp only [Finset.mem_union, Finset.mem_image] at ht ⊢
    rcases ht with ht | ⟨u,hu,rfl⟩
    · exact ⟨fun _ => .inl (stable t ht σ), fun _ => .inr ⟨σ t,stable t ht σ,rfl⟩⟩
    · rw [map_inv₀, inv_inv]
      exact ⟨fun _ => .inr ⟨σ u,stable u hu σ,rfl⟩, fun _ => .inl (stable u hu σ)⟩
  · intro t ht
    rcases Finset.mem_union.mp ht with a | b
    · exact safe _ a
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp b
      exact regular_inv (safe _ hu)
  · exact fun i t he => Finset.mem_union_left _ ((mem t).mpr ⟨i,he⟩)

end Cover

end CubeprimeHeight
end
end

/- ThreeJet -/
section
noncomputable section

namespace CubeprimeHeight
open CubeTwentyFive.Price OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

section

variable {p : ℕ} [Fact p.Prime] {u W : PadicAlgCl p}

private theorem three_solve (h3 : VExact p (3 : PadicAlgCl p) 1)
    (hu : VExact p u 0) (hr : VExact p (u^2-1) 0)
    (eq : 3*u^4+6*u^2-1 = 8*W*u^3) {D : ℂ_[p]}
    (hd : VBound p ((12*(u : ℂ_[p])^3+12*u-24*W*u^2)*D) 0) :
    VBound p D (0-1) := by
  have hcoeff := h3.coe.mul (hr.coe.pow 2)
  apply hcoeff.cancel_left
  rw [show (1 : ℝ)+(2 : ℕ)*(0 : ℝ)+(0-1) = 0+0 by norm_num]
  apply (hu.coe.bound.mul hd).congr
  have eq' := congrArg (algebraMap (PadicAlgCl p) ℂ_[p]) eq
  simp only [PadicComplex.coe_eq, map_add, map_sub, map_pow, map_mul, map_ofNat,
    map_one] at eq' ⊢
  linear_combination -3 * D * eq'

private theorem three_unit_jet (h3 : VExact p (3 : PadicAlgCl p) 1)
    (hu : VExact p u 0) (hr : VExact p (u^2-1) 0)
    (eq : 3*u^4+6*u^2-1 = 8*W*u^3) (hW : JBound W 0 0) :
    JExact u 0 (0-1) := by
  refine ⟨hu, fun j ↦ ?_⟩
  have ju := j.proxy hu.bound
  have j3 : JBound (3 : PadicAlgCl p) 0 0 := by
    simpa only [Nat.cast_ofNat] using JBound.natCast (p := p) 3
  have j6 : JBound (6 : PadicAlgCl p) 0 0 := by
    simpa only [Nat.cast_ofNat] using JBound.natCast (p := p) 6
  have hw := (JBound.natCast (p := p) 8).mul hW
  norm_num at hw
  have a := ((constant_proxy j j3).mul (ju.pow 4)).mono
    (show (0 : ℝ) ≤ 0+(4 : ℕ)*(0 : ℝ) by norm_num)
  have b := ((constant_proxy j j6).mul (ju.pow 2)).mono
    (show (0 : ℝ) ≤ 0+(2 : ℕ)*(0 : ℝ) by norm_num)
  have d := ((constant_proxy j hw).mul (ju.pow 3)).mono
    (show (0 : ℝ) ≤ 0+(3 : ℕ)*(0 : ℝ) by norm_num)
  have he := (((a.add b).sub Jet.Proxy.one).sub d).err
  rw [eq, sub_self, j.D_zero] at he
  apply three_solve h3 hu hr eq
  apply he.neg.congr
  simp only [PadicComplex.coe_eq, map_pow, map_mul, map_ofNat]
  norm_num
  ring

end

theorem three_scaled {p : Nat.Primes} (hp : p.val = 3) {t W : PadicAlgCl p.val}
    (ht : VExact p.val t 1) (hr : VExact p.val (t^2-9) 2)
    (heq : t^4+18*t^2-27 = 8*W*t^3) (hW : JBound W 0 0) :
    JExact t 1 (1-1) := by
  have h3 : VExact p.val (3 : PadicAlgCl p.val) 1 := by
    simpa only [f, ite_eq_left hp] using val_three p
  let u := t / 3
  have ht' : t = 3 * u := by
    dsimp [u]
    rw [mul_comm, div_mul_cancel₀ _ h3.ne]
  have hu : VExact p.val u 0 := by
    simpa only [u, sub_self] using ht.div h3
  have hv : VExact p.val (u^2-1) 0 := by
    have h := hr.div (h3.pow 2)
    rw [show (t^2-9)/(3 : PadicAlgCl p.val)^2 = u^2-1 by
      apply (div_eq_iff (pow_ne_zero 2 h3.ne)).2
      rw [ht']
      ring] at h
    norm_num at h
    exact h
  have eq : 3*u^4+6*u^2-1 = 8*W*u^3 := by
    rw [ht'] at heq
    apply mul_left_cancel₀ (by norm_num : (27 : PadicAlgCl p.val) ≠ 0)
    linear_combination heq
  have ju := three_unit_jet h3 hu hv eq hW
  have j3 : JExact (3 : PadicAlgCl p.val) 1 (1-1) := by
    rw [sub_self]
    exact (JBound.natCast (p := p.val) 3).exact (by simpa using h3)
  rw [ht']
  simpa only [add_zero] using j3.mul_loss ju

end CubeprimeHeight
end
end

/- Three -/
section
noncomputable section

namespace CubeprimeHeight
open CubeTwentyFive.Price OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

variable {p : Nat.Primes} {t : PadicAlgCl p.val}

private def ThreeBound (s : Site p t) : Prop :=
  ∃ d₁ d₂ : ℝ, Shape.hex.Local p 4 t d₁ ∧ Shape.hex.Local p 4 (-t) d₂ ∧
    s.common ≤ fee p ∧ (4/5 : ℝ)*s.measured - 10/3 ≤ d₁+d₂+2*s.common

variable (s : Site p t)

private theorem three_half (hp : p.val = 3) {D : ℝ}
    (hj : JExact (t^2) (2*s.h) (2*s.h-D)) : JExact t s.h (s.h-D) := by
  have hk := hj.of_pow (DegreeSix.two p)
  have h₂ : DegreeSix.w p = 0 := by simp [DegreeSix.w, hp]
  rw [Nat.cast_ofNat, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0), h₂, sub_zero] at hk
  exact hk

private theorem three_inactive (hp : p.val = 3) {D G : ℝ}
    (hj : JExact t s.h (s.h-D)) (hD : 0 ≤ D) (hc : s.common ≤ 0)
    (hm : s.measured = 0) (hg : G ≤ -1/2)
    (hd : G ≤ -1/2-D+|s.h|/3)
    (hpay : -10/3 ≤ G+G+2*s.common) : ThreeBound s := by
  have h : G ≤ min (-Shape.hex.vd p.val)
      (Shape.hex.vd p.val - Shape.hex.wild p.val - D + |s.h|/Shape.hex.n) := by
    change G ≤ min (-(f p/2)) (f p/2 - f p - D + |s.h|/((3:ℕ) : ℝ))
    rw [show f p = 1 by simp [f,hp], Nat.cast_ofNat]
    exact le_min (by linarith) (by linarith)
  refine ⟨G,G,.inactive hj hD h,.inactive hj.neg hD h,?_,?_⟩
  · simpa [fee,hp] using hc
  · rw [hm]
    linarith only [hpay]

private theorem three_inner_pay (hp : p.val = 3) (h₀ : 0 ≤ s.h) (h₁ : s.h ≤ 1)
    (hc : s.C = 0) (hd : s.d = 0) (hj : JExact t s.h (s.h-1)) : ThreeBound s := by
  have hcom : s.common = -s.h/2 := by
    rw [Site.common, min_eq_right h₀, hc]
    ring
  have hm : s.measured = 0 := by simp [Site.measured, hd]
  apply three_inactive s hp (G := -3/2+s.h/3) hj (by norm_num) (by linarith) hm
  · linarith
  · rw [abs_of_nonneg h₀]
    linarith
  · linarith

private theorem three_far_pay (hp : p.val = 3)
    (hd : s.d ≤ 2*s.h) (hr : s.r ≤ 2*s.h) (hw : -1 ≤ s.d+s.r-s.w)
    (hh : 9/2 ≤ |s.h|) (ha : s.A = 0)
    (hl : -1 ≤ 2*s.common) (hc : s.common ≤ 0) : ThreeBound s := by
  obtain ⟨L,l,hL,heq⟩ := s.slope
  have hj := jet_plain s.hT s.hd s.hr s.hw hL heq hd hr
  have ht := three_half s hp (D := 2) (hj.mono (by linarith only [hw]))
  have hm : s.measured = 0 := by simp [Site.measured, ha]
  apply three_inactive s hp (G := -1) ht (by norm_num) hc hm
  · norm_num
  · linarith only [hh]
  · linarith only [hl]

private theorem three_negative (hp : p.val = 3) (hh : s.h < 0) : ThreeBound s := by
  have he : e p = 0 := by simp [e,hp]
  have hf : f p = 1 := by simp [f,hp]
  have hd : s.d = 2*s.h := (s.d_eq hh.ne).trans (min_eq_left (by linarith))
  have hr : s.r = 2*s.h := (s.r_eq (by linarith)).trans (min_eq_left (by linarith))
  have hc : 0 < s.C := by linarith [s.valA,s.nonneg.1]
  obtain ⟨ha,hx⟩ := s.ca hc
  have hgap : 25 ≤ s.C := s.c_gap.resolve_left hc.ne'
  have hC : s.C = -2*s.h := by linarith [s.valA]
  have hw : s.w = 4*s.h := by linarith [s.valX]
  have hcom : s.common = 0 := by
    rw [Site.common,min_eq_left hh.le,hC]
    ring
  apply three_far_pay s hp hd.le hr.le (by linarith) _ ha (by linarith) hcom.le
  rw [abs_of_neg hh]
  linarith

private theorem three_positive_far (hp : p.val = 3) (hh : 1 < s.h) : ThreeBound s := by
  have he : e p = 0 := by simp [e,hp]
  have hf : f p = 1 := by simp [f,hp]
  have hd : s.d = 0 := (s.d_eq (by linarith)).trans (min_eq_right (by linarith))
  have hr : s.r = 2*f p := (s.r_eq (by linarith)).trans (min_eq_right (by linarith))
  have hc : 0 < s.C := by linarith [s.valA,s.nonneg.1]
  obtain ⟨ha,hx⟩ := s.ca hc
  have hgap : 25 ≤ s.C := s.c_gap.resolve_left hc.ne'
  have hC : s.C = 6*(s.h-1) := by linarith [s.valA]
  have hw : s.w = 3 := by linarith [s.valX]
  have hcom : s.common = -1/2 := by
    rw [Site.common,min_eq_right (by linarith : 0 ≤ s.h),hC]
    ring
  apply three_far_pay s hp (by linarith) (by linarith) (by linarith) _ ha
    (by linarith) (by linarith)
  rw [abs_of_pos (by linarith : 0 < s.h)]
  linarith

private theorem three_constant (p : Nat.Primes) {n : ℕ} {d : ℝ} (hn : n ≠ 0)
    (hv : VExact p.val (n : PadicAlgCl p.val) (d+1)) :
    JBound (n : PadicAlgCl p.val) d d := by
  have h := JExact.natCast (p := p.val) hn
  rw [h.val.unique hv] at h
  exact h.bound.mono (by linarith) (by linarith)

private theorem three_small (hp : p.val = 3) (h₀ : 0 < s.h) (h₁ : s.h < 1) :
    ThreeBound s := by
  obtain ⟨_,hc,hh,hr⟩ := s.three_inner hp h₀ h₁
  obtain ⟨W,heq,hW⟩ := s.square hc
  rw [show e p = 0 by simp [e,hp],sub_zero] at hW
  have j18 : JBound (18 : PadicAlgCl p.val) 1 1 := by
    have h := three_constant p (n := 18) (d := 1) (by decide) (by
      have hv := val_eighteen p
      norm_num [e,f,hp] at hv ⊢
      exact hv)
    simpa only [Nat.cast_ofNat] using h
  have j27 : JBound (27 : PadicAlgCl p.val) 2 2 := by
    have h := three_constant p (n := 27) (d := 2) (by decide) (by
      have hv := val_twentyseven p
      norm_num [f,hp] at hv ⊢
      exact hv)
    simpa only [Nat.cast_ofNat] using h
  have hj := w_jet (k := 2) s.ht s.hr heq hW (by linarith) h₀.le j18 (by linarith) j27
  have hd : s.d = 0 := (s.d_eq h₀.ne').trans (min_eq_right (by linarith))
  exact three_inner_pay s hp h₀.le h₁.le hc hd (hj.mono (by linarith))

private theorem three_equal (hp : p.val = 3) (hh : s.h = 1) : ThreeBound s := by
  have h₀ : 0 < s.h := by linarith
  have hd : s.d = 0 := (s.d_eq h₀.ne').trans (min_eq_right (by linarith))
  have he : e p = 0 := by simp [e,hp]
  have hf : f p = 1 := by simp [f,hp]
  have hr := s.r_ge
  rw [hh,hf,min_self] at hr
  have hc : s.C = 0 := by
    rcases s.c_gap with h|h
    · exact h
    linarith [s.valA,(s.ca (by linarith)).1]
  apply three_inner_pay s hp h₀.le hh.le hc hd
  rcases s.a_gap with ha|ha
  · have hr' : s.r = 2 := by linarith [s.valA]
    obtain ⟨W,heq,hW⟩ := s.square hc
    rw [he,sub_zero] at hW
    rw [hh]
    have ht := s.ht
    have hr2 := s.hr
    rw [hh] at ht
    rw [hr'] at hr2
    exact three_scaled hp ht hr2 heq hW
  · have hr' : 3 ≤ s.r := by linarith [s.valA]
    have hw := s.three_far hp (by linarith)
    obtain ⟨L,l,hL,heq⟩ := s.slope
    have hj := jet_nine s.hT s.hd s.hr s.hw hL heq (by linarith) (by linarith)
    have hdiff : JBound (t^2-9) 1 1 := hj.bound.mono (by linarith) (by linarith)
    have j9 : JBound (9 : PadicAlgCl p.val) 1 1 := by
      have h := three_constant p (n := 9) (d := 1) (by decide) (by
        have hv := val_nine p
        norm_num [hf] at hv ⊢
        exact hv)
      simpa only [Nat.cast_ofNat] using h
    have jt := hdiff.add j9
    rw [sub_add_cancel] at jt
    exact three_half s hp (D := 1) ((jt.exact s.hT).mono (by linarith))

private theorem three_target (hp : p.val = 3) (b : Bool) {u : PadicAlgCl p.val}
    (hd : 3 ≤ s.d) (h : JBound (u - Shape.ε b) s.d (s.d-1)) :
    Shape.hex.Local p 4 u ((s.d-3)*rate b) := by
  have vf : Shape.hex.vf p.val b ≤ f p/2 := Shape.hex.vf_le p.val b
  have vd : Shape.hex.vd p.val = f p/2 := rfl
  have wild : Shape.hex.wild p.val = f p := rfl
  have hf : f p = 1 := by simp [f,hp]
  refine Shape.Local.scaled b (s.d-3) (2/3) (rate b) h ?_ ?_ (by norm_num) (by norm_num)
    ?_ ?_ (rate_le b) ?_
  · linarith
  · linarith
  · rw [Shape.depth]
    linarith
  · rw [Shape.depth]
    linarith
  · linarith [Shape.hex.vf_nonneg p.val b]

private theorem three_active (hp : p.val = 3) (hh : s.h = 0)
    (ha : 0 < s.A) (hd : 3 ≤ s.d) (hj : JExact (t^2-1) s.d (s.d-1)) :
    ThreeBound s := by
  have hcom := s.common_zero hh
  have hfee : s.common ≤ fee p := by simp [hcom,fee,hp]
  have pay : 4/5*s.measured - 10/3 ≤ (s.d-3)*rate true + (s.d-3)*rate false := by
    norm_num [Site.measured,ha,rate]
    linarith
  have h₂ := val_two p
  rw [show e p = 0 by simp [e,hp]] at h₂
  rcases hj.peel_sq_one h₂ (by linarith) (by linarith) with ⟨h,_⟩|⟨h,_⟩
  · rw [sub_zero] at h
    have hn : JBound (-t - Shape.ε false) s.d (s.d-1) := by
      rw [show -t - Shape.ε false = -(t-1) by simp [Shape.ε]; ring]
      exact h.neg.bound
    exact ⟨_,_,three_target s hp true hd h.bound,three_target s hp false hd hn,hfee,
      by linarith only [hcom,pay]⟩
  · rw [sub_zero] at h
    have hn : JBound (-t - Shape.ε true) s.d (s.d-1) := by
      rw [show -t - Shape.ε true = -(t+1) by simp [Shape.ε]; ring]
      exact h.neg.bound
    have ht : JBound (t - Shape.ε false) s.d (s.d-1) := by simpa [Shape.ε] using h.bound
    exact ⟨_,_,three_target s hp false hd ht,three_target s hp true hd hn,hfee,
      by linarith only [hcom,pay]⟩

private theorem three_unit (hp : p.val = 3) (hh : s.h = 0) : ThreeBound s := by
  have he : e p = 0 := by simp [e,hp]
  have hf : f p = 1 := by simp [f,hp]
  have hc := s.c_zero hh
  have hr : s.r = 0 := by
    rw [s.r_eq (by linarith),min_eq_left (by linarith)]
    linarith
  rcases s.a_gap with ha|ha
  · have hd : s.d = 0 := by linarith [s.valA]
    obtain ⟨W,heq,hW⟩ := s.square hc
    rw [he,sub_zero] at hW
    have h18 : JBound (18 : PadicAlgCl p.val) 0 0 := by
      simpa only [Nat.cast_ofNat] using JBound.natCast (p := p.val) 18
    have h27 : JBound (27 : PadicAlgCl p.val) 0 0 := by
      simpa only [Nat.cast_ofNat] using JBound.natCast (p := p.val) 27
    have hj := w_jet (k := 0) s.ht s.hr heq hW (by linarith) hh.ge h18 (by linarith) h27
    exact three_inner_pay s hp hh.ge (by linarith) hc hd (hj.mono (by linarith))
  · have hd : 3 ≤ s.d := by linarith [s.valA]
    have hw : s.w = 0 := by linarith [s.valX,s.ax (by linarith)]
    obtain ⟨L,l,hL,heq⟩ := s.slope
    have hj := jet_one s.hT s.hd s.hr s.hw hL heq (by linarith) (by linarith)
    exact three_active s hp hh (by linarith) hd (hj.mono (by linarith))

theorem site_three (hp : p.val = 3) :
    ∃ d₁ d₂ : ℝ, Shape.hex.Local p 4 t d₁ ∧ Shape.hex.Local p 4 (-t) d₂ ∧
      s.common ≤ fee p ∧ (4/5 : ℝ)*s.measured - 10/3 ≤ d₁+d₂+2*s.common := by
  rcases lt_trichotomy s.h 0 with hh|hh|hh
  · exact three_negative s hp hh
  · exact three_unit s hp hh
  rcases lt_trichotomy s.h 1 with h|h|h
  · exact three_small s hp hh h
  · exact three_equal s hp h
  · exact three_positive_far s hp h

end CubeprimeHeight
end
end

/- Two -/
section
noncomputable section

namespace CubeprimeHeight
open CubeTwentyFive.Price OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

variable {p : Nat.Primes} {t : PadicAlgCl p.val}

def TwoPays (s : Site p t) : Prop :=
  ∃ d₁ d₂ : ℝ, Shape.hex.Local p 4 t d₁ ∧ Shape.hex.Local p 4 (-t) d₂ ∧
    s.common ≤ fee p ∧
    (4/5 : ℝ)*s.measured - (if 0 < s.A then 17/5 else 2) ≤ d₁+d₂+2*s.common

private theorem inactive_two (s : Site p t) (hp : p.val = 2) {D G : ℝ}
    (hj : JExact t s.h (s.h-D)) (hD : 0 ≤ D) (hG : G ≤ 0)
    (hg : G ≤ -D + |s.h|/3) (hc : s.common ≤ 1/2)
    (hpay : (4/5 : ℝ)*s.measured - (if 0 < s.A then 17/5 else 2) ≤ G+G+2*s.common) :
    TwoPays s := by
  have h : G ≤ min (-Shape.hex.vd p.val)
      (Shape.hex.vd p.val - Shape.hex.wild p.val - D + |s.h|/Shape.hex.n) := by
    change G ≤ min (-(f p/2)) (f p/2 - f p - D + |s.h|/((3:ℕ) : ℝ))
    rw [show f p = 0 by simp [f,hp],Nat.cast_ofNat]
    exact le_min (by linarith) (by linarith)
  exact ⟨G,G,.inactive hj hD h,.inactive hj.neg hD h,by rw [fee,ite_eq_left hp]; exact hc,hpay⟩

private theorem nonunit_two (s : Site p t) (hp : p.val = 2) (hh : s.h ≠ 0) :
    TwoPays s := by
  have he : e p = 1 := by simp [e,hp]
  have hf : f p = 0 := by simp [f,hp]
  have hd := s.d_eq hh
  have hr := s.r_eq (by rwa [hf])
  rw [hf,mul_zero] at hr
  have hdt : s.d ≤ 2*s.h := hd.trans_le (min_le_left _ _)
  have hrt : s.r ≤ 2*s.h := hr.trans_le (min_le_left _ _)
  have hd0 : s.d ≤ 0 := hd.trans_le (min_le_right _ _)
  have hr0 : s.r ≤ 0 := hr.trans_le (min_le_right _ _)
  have hc : 0 < s.C := by linarith [s.valA,s.nonneg.1]
  obtain ⟨ha,hx⟩ := s.ca hc
  have hc' := s.c_gap.resolve_left hc.ne'
  have hw : s.d+s.r = s.w := by linarith [s.valA,s.valX]
  have hmin : min s.h 0 = s.d/2 := by
    rcases lt_or_gt_of_ne hh with h|h
    · rw [min_eq_left h.le,hd,min_eq_left (by linarith)]
      ring
    · rw [min_eq_right h.le,hd,min_eq_right (by linarith)]
      ring
  have hcom : s.common = 1/2 := by
    rw [Site.common,hmin]
    linarith [s.valA]
  have hdepth : 3 ≤ |s.h| := by
    rcases lt_or_gt_of_ne hh with h|h
    · rw [min_eq_left (by linarith)] at hd hr
      rw [abs_of_neg h]
      linarith [s.valA]
    · rw [min_eq_right (by linarith)] at hd hr
      rw [abs_of_pos h]
      linarith [s.valA]
  obtain ⟨L,l,hL,eq⟩ := s.slope
  have hj := jet_plain s.hT s.hd s.hr s.hw hL eq hdt hrt
  have hk : JExact (t^2) (2*s.h) (2*s.h-1) := hj.mono (by linarith)
  have hv : VExact p.val ((2:ℕ) : PadicAlgCl p.val) 1 := by
    simpa only [Nat.cast_ofNat,he] using val_two p
  have ht := hk.of_pow hv
  rw [Nat.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at ht
  apply inactive_two s hp (D := 2) (G := -1)
    (ht.mono (by linarith)) (by norm_num) (by norm_num) (by linarith) hcom.le
  norm_num [Site.measured,ha,hcom]

private theorem shifted_half {d : ℝ} (he : VExact p.val (2 : PadicAlgCl p.val) 1)
    (hd : VExact p.val (t^2-1) d) (h : 1 ≤ d) :
    VBound p.val (t-1) (1/2) := by
  by_cases hz : t-1 = 0
  · rw [hz]
    exact VBound.zero
  obtain ⟨v,hv⟩ := VExact.exists (p:=p.val) hz
  rw [hv.bound_iff]
  by_contra! h'
  have hv' := hv.add_of_lt he.bound (by linarith)
  have hm := hv.mul hv'
  rw [show (t-1)*(t-1+2)=t^2-1 by ring] at hm
  linarith [hd.unique hm]

private theorem shallow_two (s : Site p t) (hp : p.val = 2) (hh : s.h = 0)
    (ha : 0 < s.A) (hw : s.w = 3) (hd : 9/4 ≤ s.d) (hd' : s.d ≤ 3) (hr : s.d ≤ s.r) :
    TwoPays s := by
  have h₂ : VExact p.val (2 : PadicAlgCl p.val) 1 := by
    simpa only [show e p = 1 by simp [e,hp]] using val_two p
  obtain ⟨L,l,hl,hL⟩ := s.slope
  have hz := jet_nine s.hT s.hd s.hr s.hw hl hL (by linarith) hr
  have h₉ : JBound (t^2-9) (3/2) (3/2-1) := hz.bound.mono (by linarith) (by linarith)
  have h₈ : JBound (8 : PadicAlgCl p.val) 3 (3-1) := by
    convert ((JExact.two_of h₂).pow_loss 3).bound using 1 <;> norm_num
  have h₁ := h₉.add (h₈.mono (by norm_num) (by norm_num))
  rw [show t^2-9+8=t^2-1 by ring] at h₁
  have hnear : VBound p.val (t-1) (3/2-1) := by
    convert shifted_half h₂ s.hd (by linarith) using 1
    norm_num
  have hn : VExact p.val ((2:ℕ) : PadicAlgCl p.val) 1 := by
    simpa only [Nat.cast_ofNat] using h₂
  have hj := (h₁.peel_one hn (by norm_num) hnear (by norm_num)).add_min
    (JExact.one (p:=p.val)).bound
  rw [sub_add_cancel] at hj
  have ht : JExact t s.h (s.h-1/2) := (hj.exact s.ht).mono (by rw [hh]; norm_num)
  have hc : s.common = 0 := by simp [Site.common,hh,s.c_zero hh]
  apply inactive_two s hp (G := -(1/2)) ht (by norm_num) (by norm_num)
    (by norm_num [hh]) (by norm_num [hc])
  simp only [Site.measured,ha,↓reduceIte,hc]
  linarith

private theorem deep_line (hp : p.val = 2) (b : Bool) {d : ℝ} {u : PadicAlgCl p.val}
    (hd : 3 ≤ d) (hj : JBound (u - Shape.ε b) (d-1) (d-1-1)) :
    Shape.hex.Local p 4 u ((d-2)*rate b) := by
  have hv : Shape.hex.vd p.val = 0 := by norm_num [Shape.vd,Shape.wild,Shape.n,hp]
  have hw : Shape.hex.wild p.val = 0 := by norm_num [Shape.wild,Shape.n,hp]
  have hf : Shape.hex.vf p.val b = 0 := by simp [Shape.vf,hv]
  refine Shape.Local.scaled b (d-2) (2/3) (rate b) hj ?_ ?_ (by norm_num)
    (by norm_num) ?_ ?_ (rate_le b) ?_
  · linarith
  · linarith
  · rw [Shape.depth]; linarith
  · rw [Shape.depth]; linarith
  · rw [hf]; linarith

private theorem deep_two (s : Site p t) (hp : p.val = 2) (hh : s.h = 0)
    (ha : 0 < s.A) (hw : s.w = 3) (hd : 3 ≤ s.d) (hr : s.r = 3) :
    TwoPays s := by
  have h₂ : VExact p.val (2 : PadicAlgCl p.val) 1 := by
    simpa only [show e p = 1 by simp [e,hp]] using val_two p
  obtain ⟨L,l,hl,hL⟩ := s.slope
  have hz := jet_one s.hT s.hd s.hr s.hw hl hL (by linarith) (by linarith)
  have hj : JExact (t^2-1) s.d (s.d-1) := hz.mono (by linarith)
  have hc : s.common = 0 := by simp [Site.common,hh,s.c_zero hh]
  have hfee : s.common ≤ fee p := by norm_num [hc,fee,hp]
  have hpay : 4/5*s.measured - (if 0 < s.A then 17/5 else 2) ≤
      (s.d-2)*(rate true+rate false) := by
    simp only [Site.measured,ha,↓reduceIte]
    norm_num [rate]
    linarith
  rcases hj.peel_sq_one h₂ (by linarith) (by linarith) with ⟨h₁,_⟩ | ⟨h₁,_⟩
  · have h₃ : JBound (-t - Shape.ε false) (s.d-1) (s.d-1-1) := by
      rw [show -t - Shape.ε false = -(t-1) by simp [Shape.ε]; ring]
      exact h₁.neg.bound
    exact ⟨_,_,deep_line hp true hd h₁.bound,deep_line hp false hd h₃,hfee,by linarith⟩
  · have h₃ : JBound (-t - Shape.ε true) (s.d-1) (s.d-1-1) := by
      rw [show -t - Shape.ε true = -(t+1) by simp [Shape.ε]; ring]
      exact h₁.neg.bound
    have h₄ : JBound (t - Shape.ε false) (s.d-1) (s.d-1-1) := by
      simpa [Shape.ε] using h₁.bound
    exact ⟨_,_,deep_line hp false hd h₄,deep_line hp true hd h₃,hfee,by linarith⟩

theorem site_two (s : Site p t) (hp : p.val = 2) :
    ∃ d₁ d₂ : ℝ, Shape.hex.Local p 4 t d₁ ∧ Shape.hex.Local p 4 (-t) d₂ ∧
      s.common ≤ fee p ∧
      (4/5 : ℝ)*s.measured - (if 0 < s.A then 17/5 else 2) ≤ d₁+d₂+2*s.common := by
  by_cases hh : s.h = 0
  · have he : e p = 1 := by simp [e,hp]
    have hc := s.c_zero hh
    have hA := s.valA
    have hX := s.valX
    rcases s.a_gap with ha|ha
    · have hd : s.d = 3/2 := by rcases s.dr with h|h|h <;> linarith
      have hr : s.r = 3/2 := by linarith
      obtain ⟨W,heq,hw⟩ := s.square hc
      have h₂ := val_two p
      rw [he] at hw h₂
      have ht : JExact t 0 (0-1) := w_jet_two (by rw [← hh]; exact s.ht)
        (by rw [← hd]; exact s.hd) (by rw [← hr]; exact s.hr) heq h₂ hw
      have hcom : s.common = 0 := by simp [Site.common,hh,hc]
      apply inactive_two s hp (D := 1) (G := -1) (by rwa [hh]) (by norm_num)
        (by norm_num) (by norm_num [hh]) (by norm_num [hcom])
      norm_num [Site.measured,ha,hcom]
    have ha' : 0 < s.A := by linarith
    have hx := s.ax ha'
    have hw : s.w = 3 := by linarith
    rcases s.dr with h|h|h
    · exact shallow_two s hp hh ha' hw (by linarith) (by linarith) (by linarith)
    · exact shallow_two s hp hh ha' hw (by linarith) (by linarith) (by linarith)
    · exact deep_two s hp hh ha' hw (by linarith) (by linarith)
  exact nonunit_two s hp hh

end CubeprimeHeight
end
end
