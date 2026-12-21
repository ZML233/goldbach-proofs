import Conjectures.Erdos.Oai14OrderTriple.Archimedean
import Conjectures.Erdos.Oai14OrderTriple.SmallPrimes
import Conjectures.Erdos.Oai14OrderTriple.Window
import Conjectures.Erdos.Oai14Beal.JetsPart01
import Conjectures.Erdos.Oai14Beal.JetsPart02

/-
SPDX-License-Identifier: Apache-2.0
Transport through the common Witt column, and evaluation of the two
layers of the unscaled input. The dual map has ξ-coordinate -1.
-/

noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open TrivSqZeroExt

variable {p : Nat.Primes} (F : Fontaine p)
variable {x c d δ : ℝ} {s : ℂ_[p]}

def deriv : Jet p := ⟨fun z => F.D z, fun z t => by simpa [PadicComplex.coe_eq] using F.D_add z t,
  fun z t => by simpa [PadicComplex.coe_eq] using F.D_mul z t⟩

lemma deriv_val {z : PadicAlgCl p} (hz : JBound z c d) :
    VBound p (F.D z) d := hz.der (deriv F)

lemma zero_bound (y : F.A) : VBound p (F.θ y) 0 := by
  simpa only [VBound,neg_zero,Real.rpow_zero] using F.norm_le y

lemma zero_iff {t : ℂ_[p]} : VBound p t 0 ↔ ‖t‖ ≤ 1 := by
  rw [VBound,neg_zero,Real.rpow_zero]

lemma one_p : VExact p (p.val : ℂ_[p]) 1 := by
  simpa using (VExact.self (p:=p.val)).coe

lemma θp : F.θ (F.bracket p.val) = p.val := by
  apply F.bracket_spec
  exact zero_iff.mp (one_p.bound.mono zero_le_one)

lemma shift_param {k : ℕ} (hk : 1 ≤ p.val ^ k) :
    VBound p (F.atShift k F.param) 1 := by
  rw [Fontaine.param,map_sub,map_natCast,F.atShift_T k (F.bracket_mem _), θp F]
  exact one_p.bound.sub ((one_p.bound.pow _).mono (by simp only [mul_one]; exact_mod_cast hk))

lemma expand (y : F.A) : ∃ t, y = F.bracket (F.θ y) + F.param * t := by
  have h : F.θ (y - F.bracket (F.θ y)) = 0 := by
    rw [map_sub,F.bracket_spec (F.norm_le y),sub_self]
  obtain ⟨t,ht⟩ := F.ker _ h
  exact ⟨t, by rw [add_comm]; exact (sub_eq_iff_eq_add.mp ht)⟩

lemma transport (k : ℕ) {y : F.A} (hy : VBound p (F.θ y) x) :
    VBound p (F.atShift k y) (min 1 ((p.val ^ k : ℕ) * x)) := by
  obtain ⟨t,ht⟩ := expand F y
  have hk := Nat.one_le_pow k _ p.prop.pos
  rw [ht, map_add,map_mul,F.atShift_T _ (F.bracket_mem _),F.bracket_spec (F.norm_le y)]
  refine ((hy.pow _).mono (min_le_right ..)).add ?_
  have hz : VBound p (F.atShift k t) 0 := zero_iff.mpr (F.norm_atShift_le k t)
  exact ((shift_param F hk).mul hz).mono (by rw [add_zero]; exact min_le_left ..)

def first (s : ℂ_[p]) (z t : F.A) := F.θ z + s*F.θ t

def second (s : ℂ_[p]) (z t : F.A) := snd (F.dual z) + s*snd (F.dual t)

lemma first_lift (hs : ‖s‖ ≤ 1) (z t : F.A) :
    first F s z t = F.θ (z + F.bracket s*t) := by
  rw [first,map_add,map_mul,F.bracket_spec hs]

lemma second_lift (hs : ‖s‖ ≤ 1) (z t : F.A) :
    second F s z t = snd (F.dual (z + F.bracket s*t)) - F.D s * F.θ t := by
  rw [second,map_add,map_mul,snd_add,DualNumber.snd_mul,F.fst_dual,F.fst_dual,
    F.bracket_spec hs,F.D_of hs]
  ring

lemma snd_bound {z R : F.A} (hz : F.θ z = 0) (hR : VExact p (F.θ R) x)
    (h : R ∣ z) : VBound p (snd (F.dual z)) x := by
  obtain ⟨a,rfl⟩ := h
  rw [map_mul] at hz
  have ha := (mul_eq_zero.mp hz).resolve_left hR.ne
  have hl : VBound p (snd (F.dual a)) 0 :=
    zero_iff.mpr (F.range_bound ⟨a,rfl⟩ (by rwa [F.fst_dual]))
  rw [map_mul,DualNumber.snd_mul,F.fst_dual,F.fst_dual,ha,mul_zero,add_zero]
  simpa only [add_zero] using hR.bound.mul hl

lemma low_kernel {z t R : F.A} (hs : VBound p s x) (hx : 0 ≤ x)
    (hR : VExact p (F.θ R) x) (hT : R ∈ F.T) (hz : first F s (R*z) t = 0) :
    ∃ y, R*z + F.bracket s*t = R*F.param*y ∧
      second F s (R*z) t = -(F.θ R * F.θ y) - F.D s * F.θ t := by
  have hs' := zero_iff.mp (hs.mono hx)
  obtain ⟨b,hb⟩ := F.T_dvd hT (F.bracket_mem s)
    (by rw [F.bracket_spec hs',hR]; exact hs)
  rw [first_lift F hs',hb,mul_assoc,← mul_add,map_mul] at hz
  obtain ⟨y,hy⟩ := F.ker _ ((mul_eq_zero.mp hz).resolve_left hR.ne)
  have h : R*z + F.bracket s*t = R*F.param*y := by
    rw [hb,mul_assoc,← mul_add,hy,mul_assoc]; rfl
  refine ⟨y,h,?_⟩
  rw [second_lift F hs',h,map_mul,map_mul,DualNumber.snd_mul,DualNumber.snd_mul,
    fst_mul,F.fst_dual,F.fst_dual,F.fst_dual,F.θ_param,F.snd_dual_param]
  ring

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
Isolated one- and two-layer estimates on a Witt column. Adjusting
the input by a scalar of valuation -x/2 costs x for two layers.
-/

noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open TrivSqZeroExt
variable {p : Nat.Primes} (F : Fontaine p)
variable {x c d δ : ℝ} {s : ℂ_[p]}

structure PairBound (s : ℂ_[p]) (R : F.A) (a b : ℝ) : Prop where
  one (z t : F.A) : VBound p (first F s (R*z) t) a
  two (z t : F.A) : first F s (R*z) t = 0 → VBound p (second F s (R*z) t) b

lemma iso_first {R : F.A} (hs : VBound p s c) (hR : VExact p (F.θ R) x)
    (z t : F.A) : VBound p (first F s (R*z) t) (min x c) := by
  rw [first,map_mul]
  simpa only [add_zero] using
    (hR.bound.mul (zero_bound F z)).add_min (hs.mul (zero_bound F t))

lemma iso_low {R : F.A} (hs : VBound p s x) (hx : 0 ≤ x) (hd : VBound p (F.D s) d)
    (hR : VExact p (F.θ R) x) (hT : R ∈ F.T) :
    PairBound F s R x (min x d) where
  one z t := by simpa only [min_self] using iso_first F hs hR z t
  two z t hz := by
    obtain ⟨y,_,he⟩ := low_kernel F hs hx hR hT hz
    rw [he]
    simpa only [add_zero] using
      (hR.bound.mul (zero_bound F y)).neg.sub_min (hd.mul (zero_bound F t))

lemma iso_high {R : F.A} (hs : VExact p s c) (hc : 0 ≤ c) (hd : VBound p (F.D s) d)
    (hR : VExact p (F.θ R) x) (hT : R ∈ F.T) (hcx : c ≤ x) :
    PairBound F s R c (min c (d+(x-c))) where
  one z t := by simpa only [min_eq_right hcx] using iso_first F hs.bound hR z t
  two z t hz := by
    have hu := zero_iff.mp (hs.bound.mono hc)
    have hb : F.bracket s ∣ R := F.T_dvd (F.bracket_mem s) hT
      (by rw [F.bracket_spec hu,hs]; exact hR.bound.mono hcx)
    have he : VExact p (F.θ (F.bracket s)) c := by rwa [F.bracket_spec hu]
    have ht : VBound p (F.θ t) (x-c) := by
      rw [first,map_mul] at hz
      apply hs.cancel_left
      rw [eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hz), add_sub_cancel]
      simpa only [add_zero] using (hR.bound.mul (zero_bound F z)).neg
    rw [second_lift F hu]
    rw [first_lift F hu] at hz
    exact (snd_bound F hz he (dvd_add (dvd_mul_of_dvd_left hb _) (dvd_mul_right ..))).sub_min
      (hd.mul ht)

lemma iso {R : F.A} (hs : VBound p s c) (hc : 0 ≤ c) (hx : 0 ≤ x)
    (hd : VBound p (F.D s) d) (hR : VExact p (F.θ R) x) (hT : R ∈ F.T) :
    ∃ a b, PairBound F s R a b ∧ min (x/2) (c-x/2) ≤ a-x/2 ∧
      min x (min d (2*c-x)) ≤ a+b-x := by
  by_cases hsx : VBound p s x
  · refine ⟨_,_,iso_low F hsx hx hd hR hT,?_,?_⟩
    · linarith only [min_le_left (x/2) (c-x/2)]
    rw [add_comm x,add_sub_cancel_right]
    exact le_min (min_le_left ..) ((min_le_right ..).trans (min_le_left ..))
  obtain ⟨m,hm⟩ := VExact.exists (p:=p.val) (x:=s) (by
    rintro rfl; exact hsx VBound.zero)
  have hcm := hm.bound_iff.mp hs
  have hmx := (lt_of_not_ge (mt hm.bound_iff.mpr hsx)).le
  refine ⟨_,_,iso_high F hm (hc.trans hcm) hd hR hT hmx,?_,?_⟩
  · linarith only [min_le_right (x/2) (c-x/2),hcm]
  have h₁ := (min_le_right x (min d (2*c-x))).trans (min_le_left ..)
  have h₂ := (min_le_right x (min d (2*c-x))).trans (min_le_right ..)
  rw [add_min, ← min_sub_sub_right]
  exact le_min (by linarith) (by linarith)

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
A common choice of first-order valuation for all weights, and the
first pivot at q times the lower frequency on the two-layer kernel.
-/

noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
variable {p : Nat.Primes} (F : Fontaine p)
variable {x c d δ : ℝ} {s : ℂ_[p]}

def DerivAt (s : ℂ_[p]) (c δ : ℝ) : Prop :=
  VExact p (F.D s) δ ∨ (F.D s = 0 ∧ c ≤ δ)

lemma choose_deriv (hd : VBound p (F.D s) d) (c : ℝ) :
    ∃ δ, d ≤ δ ∧ DerivAt F s c δ := by
  by_cases h : F.D s = 0
  · exact ⟨max d c,le_max_left ..,.inr ⟨h,le_max_right ..⟩⟩
  obtain ⟨δ,hδ⟩ := VExact.exists (p:=p.val) h
  exact ⟨δ,hδ.bound_iff.mp hd,.inl hδ⟩

variable {F} in
lemma DerivAt.bound (hd : DerivAt F s c δ) : VBound p (F.D s) δ := by
  rcases hd with h|⟨h,_⟩
  · exact h.bound
  · rw [h]; exact VBound.zero

lemma common_kernel {R t y : F.A} (hR : VExact p (F.θ R) x)
    (hd : DerivAt F s c δ) (hxc : x ≤ c) (h : -(F.θ R * F.θ y) - F.D s * F.θ t = 0) :
    VBound p (F.θ t) (max (x-δ) 0) ∧ VBound p (F.θ y) (max (δ-x) 0) := by
  have h₀ := sub_eq_zero.mp h
  constructor
  · rcases le_total x δ with hx|hx
    · rw [max_eq_right (by linarith)]; exact zero_bound F t
    rw [max_eq_left (by linarith)]
    rcases hd with hd|⟨_,hc⟩
    · apply hd.cancel_left
      rw [← h₀,add_sub_cancel]
      simpa only [add_zero] using (hR.bound.mul (zero_bound F y)).neg
    rw [show x-δ=0 by linarith]; exact zero_bound F t
  · rcases le_total δ x with hx|hx
    · rw [max_eq_right (by linarith)]; exact zero_bound F y
    rw [max_eq_left (by linarith)]
    apply hR.cancel_left
    rw [add_sub_cancel,neg_eq_iff_eq_neg.mp h₀]
    simpa only [add_zero] using (hd.bound.mul (zero_bound F t)).neg

lemma high_eq {R z t y : F.A} (hs : ‖s‖ ≤ 1) (hT : R ∈ F.T)
    (hy : R*z + F.bracket s*t = R*F.param*y) (k : ℕ) :
    first F s (F.frob k (R*z)) (F.frob k t) =
    (s - s ^ (p.val ^ k)) * F.atShift k t +
      F.θ R ^ (p.val ^ k) * F.atShift k F.param * F.atShift k y := by
  change F.atShift k (R*z) + s * F.atShift k t = _
  rw [eq_sub_of_add_eq hy,map_sub,map_mul,map_mul,map_mul,F.atShift_T k hT,
    F.atShift_T k (F.bracket_mem _),F.bracket_spec hs]
  ring

lemma upper_eq {q : ℝ} (hq : 0 < q) (x c δ : ℝ) :
    q * (upper (1/q) x c δ + x/2) =
      min (c+min 1 (q*max (x-δ) 0)) (q*x+1+min 1 (q*max (δ-x) 0)) := by
  rw [upper,sub_add_cancel,mul_min_of_nonneg _ _ hq.le,mul_add,mul_add q (x+1/q),
    mul_min_of_nonneg _ _ hq.le,mul_min_of_nonneg _ _ hq.le,
    mul_add q x,mul_one_div_cancel hq.ne',mul_left_comm q c,mul_one_div_cancel hq.ne',mul_one]

def Both (s : ℂ_[p]) (A t : F.A) : Prop := first F s A t = 0 ∧ second F s A t = 0

lemma high {R z t : F.A} (hs : VBound p s c) (hd : DerivAt F s c δ)
    (hx : 0 ≤ x) (hxc : x ≤ c) (hR : VExact p (F.θ R) x) (hT : R ∈ F.T)
    (h : Both F s (R*z) t) (k : ℕ) :
    VBound p (first F s (F.frob k (R*z)) (F.frob k t))
      ((p.val ^ k : ℕ) * (upper (1/(p.val ^ k : ℕ)) x c δ + x/2)) := by
  obtain ⟨y,hy,h₂⟩ := low_kernel F (hs.mono hxc) hx hR hT h.1
  obtain ⟨ht,hy'⟩ := common_kernel F hR hd hxc (h₂.symm.trans h.2)
  have hq := Nat.one_le_pow k _ p.prop.pos
  have hq' : (1:ℝ) ≤ (p.val ^ k : ℕ) := by exact_mod_cast hq
  have hc := hx.trans hxc
  rw [high_eq F (zero_iff.mp (hs.mono hc)) hT hy,upper_eq (zero_lt_one.trans_le hq')]
  have hp := (hs.pow (p.val^k)).mono (le_mul_of_one_le_left hc hq')
  exact ((hs.sub hp).mul (transport F k ht)).add_min
    (((hR.bound.pow _).mul (shift_param F hq)).mul (transport F k hy'))

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
When v(Ds) < -1/p, keep the common Teichmüller factor [p]
after imposing the first upper equation.
-/

noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open TrivSqZeroExt

variable {p : Nat.Primes} (F : Fontaine p)
variable {ℓ : ℝ} {s : ℂ_[p]}

def b₀ := F.bracket p.val - F.bracket p.val ^ p.val

lemma θb₀ : VExact p (F.θ (b₀ F)) 1 := by
  rw [b₀,map_sub,map_pow,θp F]
  refine one_p.sub_of_lt (one_p.bound.pow p.val) ?_
  rw [mul_one]; exact_mod_cast p.prop.one_lt

lemma b₀_split : F.frob 1 F.param = b₀ F + F.param := by
  rw [b₀,Fontaine.param,map_sub,map_natCast,F.frob_teich 1 (F.bracket_mem _),pow_one]
  ring

lemma split_upper {z t y H u : F.A}
    (hy : z + F.bracket s*t = F.param*y)
    (ht : t = -(H*y) + F.param*u) :
    F.frob 1 z + F.bracket s * F.frob 1 t =
      (b₀ F + F.param)*(F.frob 1 y + (F.bracket s - F.frob 1 (F.bracket s))*F.frob 1 u) -
        (F.bracket s - F.frob 1 (F.bracket s))*F.frob 1 H*F.frob 1 y := by
  rw [eq_sub_of_add_eq hy,ht]
  simp only [map_sub,map_add,map_mul,map_neg,b₀_split]
  ring

lemma retain {A H Y U : F.A} {L : ℝ} (hH : H ∈ F.T) (hθ : VBound p (F.θ H) L)
    (hL : 1 ≤ L) (h : F.θ ((b₀ F + F.param)*U - A*H*Y) = 0) :
    VBound p (snd (F.dual ((b₀ F + F.param)*U - A*H*Y))) (min 1 (L-1)) := by
  have hb := θb₀ F
  have hp : VExact p (F.θ (F.bracket p.val)) 1 := by rw [θp]; exact one_p
  have hd : F.bracket p.val ∣ H := F.T_dvd (F.bracket_mem _) hH
    (by rw [hp]; exact hθ.mono hL)
  have hd' : F.bracket p.val ∣ b₀ F := dvd_sub (dvd_refl _) (dvd_pow_self _ p.prop.ne_zero)
  have he : F.θ (b₀ F*U - A*H*Y) = 0 := by
    simpa only [map_sub,map_mul,map_add,F.θ_param,add_zero] using h
  have ht := snd_bound F he hp
    (dvd_sub (dvd_mul_of_dvd_left hd' _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _))
  have hu : VBound p (F.θ U) (L-1) := by
    rw [map_sub,map_mul,map_mul,map_mul,sub_eq_zero] at he
    apply hb.cancel_left
    rw [he,add_sub_cancel]
    simpa only [add_zero,zero_add] using ((zero_bound F A).mul hθ).mul (zero_bound F Y)
  rw [show (b₀ F + F.param)*U - A*H*Y = (b₀ F*U - A*H*Y) + F.param*U by ring,
    map_add,snd_add,map_mul _ F.param,DualNumber.snd_mul,F.fst_dual,F.fst_dual,
    F.θ_param,F.snd_dual_param,zero_mul,neg_one_mul,zero_add]
  exact ht.add_min hu.neg

lemma lift_inv {t y : F.A} (hδ : VExact p (F.D s) (-ℓ)) (hℓ : 0 ≤ ℓ)
    (h : -F.θ y - F.D s * F.θ t = 0) :
    ∃ H u, H ∈ F.T ∧ VExact p (F.θ H) ℓ ∧ t = -(H*y) + F.param*u := by
  have hi : VExact p ((F.D s)⁻¹) ℓ := by simpa only [neg_neg] using hδ.inv
  let H := F.bracket ((F.D s)⁻¹)
  have hH : F.θ H = (F.D s)⁻¹ := F.bracket_spec (zero_iff.mp (hi.bound.mono hℓ))
  have hzero : F.θ (t + H*y) = 0 := by
    rw [map_add,map_mul,hH,neg_eq_iff_eq_neg.mp (sub_eq_zero.mp h),mul_neg,
      inv_mul_cancel_left₀ hδ.ne,add_neg_cancel]
  obtain ⟨u,hu⟩ := F.ker _ hzero
  refine ⟨H,u,F.bracket_mem _,hH.symm ▸ hi,?_⟩
  change t + H*y = F.param*u at hu
  rw [← hu]; ring

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
The second upper pivot at zero input weight.
-/

noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open TrivSqZeroExt

variable {p : Nat.Primes} (F : Fontaine p)
variable {ℓ δ : ℝ} {s : ℂ_[p]}

lemma zero_kernel {z t : F.A} (hs : VBound p s 0) (h : Both F s z t) :
    ∃ y, z + F.bracket s*t = F.param*y ∧ -F.θ y - F.D s * F.θ t = 0 := by
  have ho : VExact p (F.θ 1) 0 := by rw [map_one]; exact VExact.one
  obtain ⟨y,hy,he⟩ := low_kernel F hs le_rfl ho F.T.one_mem
    (show first F s (1*z) t = 0 by rw [one_mul]; exact h.1)
  rw [one_mul,one_mul] at hy
  rw [one_mul,h.2,map_one,one_mul] at he
  exact ⟨y,hy,he.symm⟩

lemma transport_t {z t : F.A} (hs : VBound p s 0) (hd : DerivAt F s 0 δ)
    (h : Both F s z t) :
    VBound p (F.θ (F.frob 1 t)) (min 1 (p.val*max (-δ) 0)) := by
  obtain ⟨y,_,he⟩ := zero_kernel F hs h
  have ho : VExact p (F.θ 1) 0 := by rw [map_one]; exact VExact.one
  have ht := (common_kernel F (y:=y) (t:=t) ho hd le_rfl
    (by rw [map_one,one_mul]; exact he)).1
  simpa only [pow_one,zero_sub,Fontaine.atShift_apply] using transport F 1 ht

lemma upper_small {z t : F.A} (hs : VBound p s 0) (hd : DerivAt F s 0 δ)
    (hδ : -1 ≤ p.val*δ)
    (h : Both F s z t) (hh : first F s (F.frob 1 z) (F.frob 1 t) = 0) :
    VBound p (second F s (F.frob 1 z) (F.frob 1 t)) 0 := by
  have hp : (1:ℝ) ≤ p.val := by exact_mod_cast p.prop.one_le
  have hu := zero_iff.mp hs
  rw [second_lift F hu]
  rw [first_lift F hu] at hh
  refine (zero_iff.mpr (F.range_bound ⟨_,rfl⟩ (by rwa [F.fst_dual]))).sub
    ((hd.bound.mul (transport_t F hs hd h)).mono ?_)
  rcases le_total 0 δ with h'|h'
  · exact add_nonneg h' (le_min zero_le_one (mul_nonneg (by positivity) (le_max_right ..)))
  rw [max_eq_left (by linarith),mul_neg]
  have he := mul_le_mul_of_nonpos_right hp h'
  rw [add_min]
  exact le_min (by linarith) (by linarith)

lemma upper_large {z t : F.A} (hs : VBound p s 0) (hd : VExact p (F.D s) (-ℓ))
    (hℓ : 0 ≤ ℓ) (hL : 1 ≤ p.val*ℓ)
    (h : Both F s z t) (hh : first F s (F.frob 1 z) (F.frob 1 t) = 0) :
    VBound p (second F s (F.frob 1 z) (F.frob 1 t)) (min (p.val*ℓ-1) (1-ℓ)) := by
  have hu := zero_iff.mp hs
  obtain ⟨y,hy,he⟩ := zero_kernel F hs h
  obtain ⟨H,u,hH,hθ,ht⟩ := lift_inv F hd hℓ he
  have h₁ := split_upper F hy ht
  have hm : F.frob 1 H ∈ F.T := by rw [F.frob_teich 1 hH]; exact pow_mem hH _
  have hn : VBound p (F.θ (F.frob 1 H)) (p.val*ℓ) := by
    rw [F.frob_teich 1 hH,pow_one,map_pow]; exact hθ.bound.pow _
  rw [second_lift F hu,h₁]
  rw [first_lift F hu,h₁] at hh
  have ht' := transport_t F hs (δ:=-ℓ) (.inl hd) h
  rw [neg_neg,max_eq_left hℓ,min_eq_left hL] at ht'
  refine ((retain F hm hn hL hh).sub_min (hd.bound.mul ht')).mono ?_
  exact le_min (le_min ((min_le_right ..).trans (by linarith)) (min_le_left ..))
    ((min_le_right ..).trans (by linarith))

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
Joint lower and upper pivot test for the four-layer X pair.
-/

noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
variable {p : Nat.Primes} (F : Fontaine p)
variable {ℓ δ : ℝ} {s : ℂ_[p]}

lemma up_one {z t : F.A} (hs : VBound p s 0) (hd : DerivAt F s 0 δ)
    (h : Both F s z t) :
    VBound p (first F s (F.frob 1 z) (F.frob 1 t)) (min 1 (p.val*max (-δ) 0)) := by
  have hu := zero_iff.mp hs
  obtain ⟨y,hy,_⟩ := zero_kernel F hs h
  have hm : (1:ℝ) ≤ p.val := by exact_mod_cast p.prop.one_le
  have hx : first F s (F.frob 1 z) (F.frob 1 t) =
      (s-s^p.val)*F.θ (F.frob 1 t)+F.atShift 1 F.param*F.atShift 1 y := by
    have h' := high_eq F (z:=z) (t:=t) (y:=y) hu F.T.one_mem (by simpa using hy) 1
    simpa only [one_mul,map_one,one_pow,pow_one,Fontaine.atShift_apply] using h'
  rw [hx]
  have hy' : VBound p (F.atShift 1 y) 0 := zero_iff.mpr (F.norm_atShift_le 1 _)
  have hv := (hs.pow p.val).mono (le_of_eq (mul_zero _).symm)
  have hw := shift_param F (k:=1) (by rw [pow_one]; exact p.prop.one_le)
  refine VBound.add ?_ ?_
  · simpa only [zero_add] using (hs.sub hv).mul (transport_t F hs hd h)
  · exact (hw.mul hy').mono (by rw [add_zero]; exact min_le_left ..)

structure FourBound (s : ℂ_[p]) (b a' b' : ℝ) : Prop where
  low : PairBound F s 1 0 b
  one (z t : F.A) : Both F s z t →
    VBound p (first F s (F.frob 1 z) (F.frob 1 t)) a'
  two (z t : F.A) : Both F s z t → first F s (F.frob 1 z) (F.frob 1 t) = 0 →
    VBound p (second F s (F.frob 1 z) (F.frob 1 t)) b'

lemma four {s : ℂ_[p]} (hs : VBound p s 0) (hd : VBound p (F.D s) (-ℓ)) :
    ∃ b a' b', FourBound F s b a' b' ∧ pairX p.val ℓ ≤ b + (a'+b')/p.val := by
  obtain ⟨δ,hδ,hde⟩ := choose_deriv F hd 0
  have ho : VExact p (F.θ 1) 0 := by rw [map_one]; exact VExact.one
  have hl := iso_low F hs le_rfl hde.bound ho F.T.one_mem
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.prop.pos
  rcases le_total (-1) (p.val*δ) with h|h
  · refine ⟨_,_,0,⟨hl,fun _ _ => up_one F hs hde,fun _ _ => upper_small F hs hde h⟩,?_⟩
    refine (min_le_left ..).trans ?_
    rw [add_zero,add_comm,← neg_le_iff_add_nonneg,le_div_iff₀ hp]
    rcases le_total 0 δ with hv|hv
    · rw [min_eq_left hv,max_eq_right (by linarith),neg_zero,zero_mul,mul_zero]
      exact le_min zero_le_one le_rfl
    rw [min_eq_right hv,max_eq_left (by linarith)]
    exact le_min (by linarith) (by linarith)
  have hn : δ < 0 := lt_of_not_ge (fun hd' => by linarith [mul_nonneg hp.le hd'])
  have he : VExact p (F.D s) (-(-δ)) := by
    rcases hde with hd' | ⟨_,h'⟩
    · rwa [neg_neg]
    · exact (hn.not_ge h').elim
  refine ⟨_,1,_,⟨hl,?_,fun _ _ => upper_large F hs he (by linarith) (by linarith)⟩,?_⟩
  · intro z t hz
    have hx := up_one F hs hde hz
    rwa [max_eq_left (by linarith), min_eq_left (by linarith)] at hx
  rw [min_eq_right hn.le,add_min,← min_div_div_right hp.le,add_min]
  have hv := mul_le_mul_of_nonneg_left hδ (show (0:ℝ) ≤ p.val+1 by positivity)
  refine le_min ((min_le_left ..).trans ?_) ((min_le_right ..).trans ?_)
  · rw [add_comm,← neg_le_iff_add_nonneg,le_div_iff₀ hp]; linarith
  field_simp
  linarith

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
The two reciprocal-frequency profiles and their archimedean energy.
All interval endpoints below are reciprocal frequencies.
-/

noncomputable section
namespace OrderTriple.Energy
open Real

structure Cell where
  lo : ℝ
  hi : ℝ
  order : ℝ

def Cell.mass (a : Cell) := a.order * (a.hi-a.lo)
def F (t : ℝ) := t*log t

def same (a : Cell) :=
  a.order^2 / 2 * (F a.hi - F a.lo - F (a.hi-a.lo) - (a.hi-a.lo)*Γ)

def cross (a b : Cell) :=
  -(a.order*b.order)/2 * (F (b.hi-a.lo) - F (b.lo-a.lo) - F (b.hi-a.hi) + F (b.lo-a.hi))

def reflection (a b : Cell) :=
  a.order*b.order/4 * (F (a.hi+b.hi) - F (a.hi+b.lo) - F (a.lo+b.hi) + F (a.lo+b.lo))

def DL : Cell := ⟨1/5,1/2,1⟩
def DH : Cell := ⟨1/2,1,2⟩
def X : Cell := ⟨1/4,1,2⟩

def R : Cover → ℝ
  | .D => DL.mass + DH.mass
  | .X => X.mass

lemma R_d : R .D = 13/10 := by norm_num [R,Cell.mass,DL,DH]
lemma R_x : R .X = 3/2 := by norm_num [R,Cell.mass,X]

lemma mass_pos (k : Cover) : 0 < R k := by cases k <;> norm_num [R_d,R_x]

def arch : Cover → ℝ
  | .D => same DL + same DH + cross DL DH + reflection DL DL +
    reflection DL DH + reflection DH DL + reflection DH DH
  | .X => same X + reflection X X

lemma arch_d : (arch .D + 13/20 * log 2 + 4/15 * log 3) / (2*R .D) = phiD := by
  rw [R_d]
  norm_num [arch,same,cross,reflection,DL,DH,F,phiD]
  have h4 : log 4 = 2*log 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num),two_mul]
  have h10 : log 10 = log 2 + log 5 := by
    rw [show (10:ℝ) = 2*5 by norm_num,log_mul (by norm_num) (by norm_num)]
  have h6 : log 6 = log 2 + log 3 := by
    rw [show (6:ℝ) = 2*3 by norm_num,log_mul (by norm_num) (by norm_num)]
  simp (disch := norm_num) only [log_div,log_one,h4,h10,h6]
  ring

lemma arch_x : (arch .X + log 2 + 1/3 * log 3) / (2*R .X) = phiX := by
  rw [R_x]
  norm_num [arch,same,reflection,X,F,phiX]
  have h4 : log 4 = 2*log 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num),two_mul]
  simp (disch := norm_num) only [log_div,log_one,h4]
  ring

end OrderTriple.Energy
end

/-
SPDX-License-Identifier: Apache-2.0
Scalar contacts from the lengths of the intersections of the
reciprocal bands at all possible prime-power ratios.
-/

noncomputable section
namespace OrderTriple.Energy
open Real OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators

def intersection (a b : Cell) (q : ℝ) :=
  a.order*b.order*(max 0 (min (a.hi/q) b.hi - max (a.lo/q) b.lo))

def overlap : Cover → ℝ → ℝ
  | .D, q => intersection DL DL q + intersection DH DL q +
    intersection DL DH q + intersection DH DH q
  | .X, q => intersection X X q

lemma large {q : ℝ} (k : Cover) (hq : 5 ≤ q) : overlap k q = 0 := by
  have hz (a b : Cell) (ha : a.hi ≤ 1) (hb : 1/5 ≤ b.lo) : intersection a b q = 0 := by
    have hh : a.hi/q ≤ 1/5 := by
      rw [div_le_iff₀ (by linarith : 0 < q)]; linarith
    rw [intersection,max_eq_left (sub_nonpos.mpr
      ((min_le_left ..).trans (hh.trans (hb.trans (le_max_right ..))))),mul_zero]
  cases k
  · rw [overlap,hz DL DL,hz DH DL,hz DL DH,hz DH DH] <;> norm_num [DL,DH]
  rw [overlap,hz X X] <;> norm_num [X]

def contact (k : Cover) (p : Nat.Primes) :=
  log p.val * (∑ᶠ i : ℕ, overlap k (p.val^(i+1) : ℕ))

lemma contact_eq (k : Cover) (p : Nat.Primes) :
    contact k p = log p.val * (overlap k p.val + overlap k (p.val^2 : ℕ)) := by
  have h : Function.support (fun i : ℕ => overlap k (p.val^(i+1) : ℕ)) ⊆
      (↑({0,1} : Finset ℕ) : Set ℕ) := by
    intro i hi
    by_contra hi'
    simp only [Finset.coe_insert,Finset.coe_singleton,Set.mem_insert_iff,
      Set.mem_singleton_iff] at hi'
    have hl : 5 ≤ p.val ^ (i+1) := calc
      5 ≤ (2:ℕ)^3 := by decide
      _ ≤ p.val ^ 3 := Nat.pow_le_pow_left p.prop.two_le _
      _ ≤ p.val ^ (i+1) := Nat.pow_le_pow_right p.prop.pos (by omega)
    exact hi (large k (by exact_mod_cast hl))
  rw [contact,finsum_eq_sum_of_support_subset _ h]; simp

def p₂ : Nat.Primes := ⟨2,by decide⟩
def p₃ : Nat.Primes := ⟨3,by decide⟩

lemma support (k : Cover) : Function.support (contact k) ⊆
    (↑({p₂,p₃} : Finset Nat.Primes) : Set Nat.Primes) := by
  intro p hp
  by_contra hn
  have hl : 5 ≤ p.val := by
    have hp₂ : p.val ≠ 2 := fun h => hn (by
      have : p = p₂ := Subtype.ext h
      simp [this])
    have hp₃ : p.val ≠ 3 := fun h => hn (by
      have : p = p₃ := Subtype.ext h
      simp [this])
    have hp₄ : p.val ≠ 4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ p.prop)
    have := p.prop.two_le
    omega
  have hl' : 5 ≤ p.val^2 := hl.trans (Nat.le_self_pow (by decide) p.val)
  apply hp
  rw [contact_eq,large k (by exact_mod_cast hl),large k (by exact_mod_cast hl'),
    zero_add,mul_zero]

def C (k : Cover) := ∑ᶠ p, contact k p

lemma C_eq (k : Cover) : C k = contact k p₂ + contact k p₃ := by
  rw [C,finsum_eq_sum_of_support_subset _ (support k),Finset.sum_pair (by decide : p₂ ≠ p₃)]

lemma C_d : C .D = 13/20 * log 2 + 4/15 * log 3 := by
  rw [C_eq,contact_eq,contact_eq]
  norm_num [p₂,p₃,overlap,intersection,DL,DH]; ring

lemma C_x : C .X = log 2 + 1/3 * log 3 := by
  rw [C_eq,contact_eq,contact_eq]
  norm_num [p₂,p₃,overlap,intersection,X]; ring

lemma total_contact (K : Type) [Field K] [NumberField K] (k : Cover) :
    Total (fun v : FinPlace K => contact k v.resPrime) (C k) :=
  total_resPrime K (Finset.finite_toSet _ |>.subset (support k))

end OrderTriple.Energy
end

/-
SPDX-License-Identifier: Apache-2.0
Lower bounds for the ordered readings of one or more frequencies.
Valuations include the common input rescaling. The log-frequency
densities include the Jacobian exp(-t).
-/

noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Real MeasureTheory
variable {p : Nat.Primes} (F : Fontaine p) (s : ℂ_[p])

def One (x g : ℝ) : Prop :=
  ∀ R ∈ F.T, VExact p (F.θ R) x → ∀ z t, VBound p (first F s (R*z) t) (g+x/2)

def Two (x g : ℝ) : Prop :=
  ∀ R ∈ F.T, VExact p (F.θ R) x → ∃ a b, PairBound F s R a b ∧ g ≤ a+b-x

def Next (R : F.A) (x : ℝ) (k : ℕ) (g : ℝ) : Prop :=
  ∀ z t, Both F s (R*z) t →
    VBound p (first F s (F.frob k (R*z)) (F.frob k t)) ((p.val^k : ℕ) * (g+x/2))

def Three (x g : ℝ) : Prop :=
  ∀ R ∈ F.T, VExact p (F.θ R) x → ∃ a b r, PairBound F s R a b ∧
    Next F s R x 1 r ∧ g ≤ a+b-x+r

def Extra (x g : ℝ) : Prop :=
  ∀ R ∈ F.T, VExact p (F.θ R) x → ∃ a b r r', PairBound F s R a b ∧
    Next F s R x 1 r ∧ Next F s R x 2 r' ∧ g ≤ a+b-x+r+r'

def Four (g : ℝ) : Prop :=
  ∃ b a' b', FourBound F s b a' b' ∧ g ≤ b+(a'+b')/p.val

def Segment (test : ℝ → ℝ → Prop) (w a b : ℝ) (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ ∀ t ∈ Set.Icc (log a) (log b), test (w*exp t) (f t*exp t)

def amount (a b : ℝ) (f : ℝ → ℝ) := ∫ t in log a..log b, f t

/-- The disjoint partitions of the two profiles used in this proof. -/
inductive Pay : Cover → ℝ → ℝ → Prop
  | isoD {w g : ℝ} {f h : ℝ → ℝ}
      (hf : Segment (Two F s) w 1 2 f) (hh : Segment (One F s) w 2 5 h)
      (hg : g ≤ amount 1 2 f + amount 2 5 h) : Pay .D w g
  | isoX {w g : ℝ} {f : ℝ → ℝ} (hf : Segment (Two F s) w 1 4 f)
      (hg : g ≤ amount 1 4 f) : Pay .X w g
  | d2 {w g : ℝ} {f h : ℝ → ℝ} (hp : p.val = 2)
      (hf : Segment (Extra F s) w 1 (5/4) f)
      (hh : Segment (Three F s) w (5/4) 2 h)
      (hg : g ≤ amount 1 (5/4) f + amount (5/4) 2 h) : Pay .D w g
  | d3 {w g : ℝ} {f h j : ℝ → ℝ} (hp : p.val = 3)
      (hf : Segment (Three F s) w 1 (5/3) f)
      (hh : Segment (Two F s) w (5/3) 2 h)
      (hj : Segment (One F s) w 2 3 j)
      (hg : g ≤ amount 1 (5/3) f + amount (5/3) 2 h + amount 2 3 j) : Pay .D w g
  | x2 {g u : ℝ} (hp : p.val = 2) (hu : Four F s u)
      (hg : g ≤ (1-1/2)*u) : Pay .X 0 g
  | x3 {g u v : ℝ} (hp : p.val = 3) (hu : Four F s u) (hv : Two F s 0 v)
      (hg : g ≤ (1-3/4)*u + (3/4-1/3)*v) : Pay .X 0 g

variable {s} {c d w : ℝ}
lemma one_value (w c t : ℝ) :
    one w c t*exp t = min (w*exp t/2) (c-w*exp t/2) := by
  rw [one,min_mul_of_nonneg _ _ (exp_pos _).le,sub_mul,exp_neg]
  field_simp

lemma two_value (w c d t : ℝ) :
    two w c d t*exp t = min (w*exp t) (min d (2*c-w*exp t)) := by
  rw [two,min_mul_of_nonneg _ _ (exp_pos _).le,min_mul_of_nonneg _ _ (exp_pos _).le,
    sub_mul,exp_neg,min_comm (_-_)]; field_simp

lemma one_seg (hs : VBound p s c) (a b w : ℝ) :
    Segment (One F s) w a b (one w c) := by
  refine ⟨by unfold one; fun_prop,?_⟩
  intro t _ R _ hR z u
  rw [one_value]
  apply (iso_first F hs hR z u).mono
  rw [min_add]; apply min_le_min <;> linarith

lemma two_seg (hs : VBound p s c) (hd : VBound p (F.D s) d)
    (hc : 0 ≤ c) (hw : 0 ≤ w) (a b : ℝ) : Segment (Two F s) w a b (two w c d) := by
  refine ⟨by unfold two; fun_prop,?_⟩
  intro t _ R hT hR
  rw [two_value]
  obtain ⟨u,v,h,_,h'⟩ := iso F hs hc (by positivity) hd hR hT
  exact ⟨u,v,h,h'⟩

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
Certificates for the first upper slot and the additional frequency at 2.
-/

noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Real MeasureTheory
variable {p : Nat.Primes} (F : Fontaine p)
variable {s : ℂ_[p]} {c d δ w a b Δ : ℝ}

lemma segment_range (hw : 0 ≤ w) {t : ℝ} (ht : t ∈ Set.Icc (log a) (log b))
    (ha : 0 < a) (hb : 0 < b) : w*a ≤ w*exp t ∧ w*exp t ≤ w*b := by
  exact ⟨mul_le_mul_of_nonneg_left (by simpa [exp_log ha] using exp_le_exp.mpr ht.1) hw,
    mul_le_mul_of_nonneg_left (by simpa [exp_log hb] using exp_le_exp.mpr ht.2) hw⟩

lemma next {x : ℝ} {R : F.A} (hs : VBound p s c) (hd : DerivAt F s c δ)
    (hx : 0 ≤ x) (hxc : x ≤ c) (hR : VExact p (F.θ R) x) (hT : R ∈ F.T) (k : ℕ) :
    Next F s R x k (upper (1/(p.val ^ k : ℕ)) x c δ) := by
  intro z t h
  exact high F hs hd hx hxc hR hT h k

lemma joint_seg (hs : VBound p s c) (hd : DerivAt F s c δ) (hd' : d ≤ δ)
    (hw : 0 ≤ w) (hc : 2*w ≤ c) (ha : 0 < a) (hb : 0 < b) (hb' : b ≤ 2) :
    Segment (Three F s) w a b (jointF (1/p.val) w c d) := by
  refine ⟨by unfold jointF; fun_prop,?_⟩
  intro t ht R hT hR
  have hl := (segment_range hw ht ha hb).2
  have hx : w*exp t ≤ c := hl.trans (by nlinarith)
  have hn : 0 ≤ w*exp t := by positivity
  refine ⟨_,_,_,iso_low F (hs.mono hx) hn hd.bound hR hT,next F hs hd hn hx hR hT 1,?_⟩
  rw [jointF_eq,mul_assoc,exp_neg,inv_mul_cancel₀ (exp_pos _).ne',mul_one,
    pow_one,add_comm (w*exp t),add_sub_cancel_right,lower_plus_upper _ _ _ _ (by positivity)]
  exact joint_mono _ _ _ hd'

def bumpFee (w c Δ t : ℝ) := min (w/2) (c/4*exp (-t)-w/2) + Δ*exp (-t)

lemma bump_eq (w c Δ t : ℝ) :
    bumpFee w c Δ t*exp t = min (w*exp t/2) (c/4-w*exp t/2) + Δ := by
  change (one w (c/4) t + Δ*exp (-t))*exp t = _
  rw [add_mul,one_value,mul_assoc,exp_neg,inv_mul_cancel₀ (exp_pos _).ne',mul_one]

def Aux (w c d δ Δ : ℝ) : Prop :=
  ∀ x, w ≤ x → x ≤ 5*w/4 → joint (1/2) x c d + min (x/2) (c/4-x/2) + Δ ≤
    joint (1/2) x c δ + upper (1/4) x c δ

lemma aux_zero (w c : ℝ) (hd : d ≤ δ) : Aux w c d δ 0 := by
  intro x _ _
  rw [add_zero]
  refine add_le_add (joint_mono _ _ _ hd) ?_
  rw [upper,← min_sub_sub_right]
  have a := le_min (by norm_num : (0:ℝ) ≤ 1/4) (le_max_right (x-δ) 0)
  have b := le_min (by norm_num : (0:ℝ) ≤ 1/4) (le_max_right (δ-x) 0)
  exact le_min (by linarith only [a,min_le_right (x/2) (c/4-x/2)])
    (by linarith only [b,min_le_left (x/2) (c/4-x/2)])

lemma extra_seg (hp : p.val = 2) (hs : VBound p s c) (hd : DerivAt F s c δ)
    (hw : 0 ≤ w) (hc : 2*w ≤ c) (hf : Aux w c d δ Δ) :
    Segment (Extra F s) w 1 (5/4) (fun t => jointF (1/2) w c d t + bumpFee w c Δ t) := by
  refine ⟨by unfold jointF bumpFee; fun_prop,?_⟩
  intro t ht R hT hR
  obtain ⟨hl,hr⟩ := segment_range hw ht (by norm_num) (by norm_num)
  have hx : w*exp t ≤ c := by linarith
  have hn : 0 ≤ w*exp t := by positivity
  refine ⟨_,_,_,_,iso_low F (hs.mono hx) hn hd.bound hR hT,next F hs hd hn hx hR hT 1,
    next F hs hd hn hx hR hT 2,?_⟩
  rw [add_mul,bump_eq,jointF_eq,mul_assoc,exp_neg,inv_mul_cancel₀ (exp_pos _).ne',
    mul_one,add_comm (w*exp t),add_sub_cancel_right,hp]
  norm_num
  rw [lower_plus_upper _ _ _ _ (by norm_num),← add_assoc]
  exact hf _ (by linarith) (by linarith)

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
Integration on disjoint logarithmic intervals of the D profile.
-/

noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Real MeasureTheory
variable {p : Nat.Primes} (F : Fontaine p)
variable {s : ℂ_[p]} {c d δ w a b Δ S g : ℝ}

lemma bump_int (w c Δ : ℝ) :
    amount 1 (5/4) (bumpFee w c Δ) =
      cut 4 5 w c - (log 5-log 4)*(w/2) + Δ/5 := by
  have he (t : ℝ) : bumpFee w c Δ t =
      (min w (c/4*exp (-t)) - w/2) + Δ*exp (-t) := by
    rw [bumpFee,← min_sub_sub_right,show w-w/2 = w/2 by ring]
  have hc : cut 1 (5/4) w (c/4) = cut 4 5 w c := by
    simpa only [one_mul,show (5:ℝ)/4 * 4 = 5 by norm_num] using
      cut_shift (a:=1) (b:=5/4) (m:=4) zero_lt_one (by norm_num) (by norm_num) w c
  unfold amount
  simp_rw [he]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_neg,integral_exp,exp_neg (log (5/4)),exp_log (by norm_num : (0:ℝ)<5/4)]
  unfold cut at hc ⊢
  rw [hc,log_div (by norm_num) (by norm_num),log_one,neg_zero,exp_zero,smul_eq_mul]
  ring

lemma d_two (hp : p.val = 2) (hs : VBound p s c) (hd : DerivAt F s c δ) (hd' : d ≤ δ)
    (hw : 0 ≤ w) (hc : 2*w ≤ c) (hf : Aux w c d δ Δ)
    (hg : g ≤ atTwo S w c d + 2/13*Δ) :
    Pay F s .D w (g*Energy.R .D+S*w) := by
  have h₃ := joint_seg F hs hd hd' hw hc (a:=5/4) (b:=2) (by norm_num) (by norm_num) le_rfl
  rw [hp,Nat.cast_ofNat] at h₃
  refine .d2 hp (extra_seg F hp hs hd hw hc hf) h₃ ?_
  have hj : Continuous (jointF (1/2) w c d) := by unfold jointF; fun_prop
  have hb : Continuous (bumpFee w c Δ) := by unfold bumpFee; fun_prop
  unfold amount
  rw [intervalIntegral.integral_add (hj.intervalIntegrable ..) (hb.intervalIntegrable ..), add_right_comm,
    intervalIntegral.integral_add_adjacent_intervals
      (hj.intervalIntegrable ..) (hj.intervalIntegrable ..),Energy.R_d]
  have he := bump_int w c Δ
  unfold amount at he
  unfold atTwo pairInt at hg
  linarith only [hg,he]

lemma short_seg (hs : VBound p s c) (hd : VBound p (F.D s) d)
    (hw : 0 ≤ w) (hc : 2*w ≤ c) :
    Segment (Two F s) w (5/3) 2 (fun t => min w (d*exp (-t))) := by
  refine ⟨by fun_prop,?_⟩
  intro t ht R hT hR
  have he := (segment_range hw ht (by norm_num) (by norm_num)).2
  have hx : w*exp t ≤ c := by linarith
  refine ⟨_,_,iso_low F (hs.mono hx) (by positivity) hd hR hT,?_⟩
  rw [min_mul_of_nonneg _ _ (exp_pos _).le,mul_assoc,exp_neg,inv_mul_cancel₀
    (exp_pos _).ne',mul_one,add_comm (w*exp t),add_sub_cancel_right]

lemma d_three (hp : p.val = 3) (hs : VBound p s c) (hd : VBound p (F.D s) d)
    (hw : 0 ≤ w) (hc : 2*w ≤ c) (hg : g ≤ atThree S w c d) :
    Pay F s .D w (g*Energy.R .D+S*w) := by
  obtain ⟨δ,hδ,he⟩ := choose_deriv F hd c
  have h₃ := joint_seg F hs he hδ hw hc (a:=1) (b:=5/3) (by norm_num) (by norm_num) (by norm_num)
  rw [hp,Nat.cast_ofNat] at h₃
  refine .d3 hp h₃ (short_seg F hs hd hw hc) (one_seg F hs _ _ _) ?_
  have hi : amount 2 3 (one w c) = cut 2 3 w c - (log 3-log 2)*(w/2) := by
    have he' (t : ℝ) : one w c t = min w (c*exp (-t)) - w/2 := by
      rw [one,← min_sub_sub_right,show w-w/2 = w/2 by ring]
    unfold amount cut
    simp_rw [he']
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      intervalIntegrable_const,intervalIntegral.integral_const,smul_eq_mul]
  rw [hi,Energy.R_d]
  unfold amount
  unfold atThree pairInt cut at hg
  unfold cut
  linarith only [hg]

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
Realization of all eight numerical tests by simultaneous readings.
-/

noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Real MeasureTheory
variable {p : Nat.Primes} {s : ℂ_[p]} {c d w S g : ℝ} {k : Cover}

lemma one_charge (hs : VBound p s c) (hc : 0 ≤ c)
    (hd : ∀ F : Fontaine p, VBound p (F.D s) d)
    (h : Offer S c d k p.val g) :
    ∃ w ≥ 0, ∀ F : Fontaine p, Pay F s k w (g*Energy.R k+S*w) := by
  obtain ⟨p,hp⟩ := p
  change Offer S c d k p g at h
  cases h with
  | @isoD p w g hw hg =>
    refine ⟨w,hw,fun F => .isoD (two_seg F hs (hd F) hc hw _ _) (one_seg F hs _ _ _) ?_⟩
    rw [Energy.R_d]
    unfold amount
    unfold gainD at hg
    linarith only [hg]
  | @isoX p w g hw hg =>
    refine ⟨w,hw,fun F => .isoX (two_seg F hs (hd F) hc hw _ _) ?_⟩
    rw [Energy.R_x]
    unfold amount
    unfold gainX at hg
    linarith only [hg]
  | @two w g hw hc' hg =>
    refine ⟨w,hw,?_⟩
    intro F
    obtain ⟨δ,hδ,he⟩ := choose_deriv F (hd F) c
    exact d_two F rfl hs he hδ hw hc' (aux_zero _ _ hδ) (by simpa using hg)
  | @three w g hw hc' hg =>
    exact ⟨w,hw,fun F => d_three F rfl hs (hd F) hw hc' hg⟩
  | @fourth w g Δ hw hc' hf hg =>
    refine ⟨w,hw,?_⟩
    intro F
    obtain ⟨δ,hδ,he⟩ := choose_deriv F (hd F) c
    exact d_two F rfl hs he hδ hw hc' (fun x h₁ h₂ => hf x δ h₁ h₂ hδ) hg
  | fourthZero hc' hg =>
    refine ⟨0,le_rfl,?_⟩
    intro F
    obtain ⟨δ,hδ,he⟩ := choose_deriv F (hd F) c
    refine d_two F rfl hs he le_rfl le_rfl (by linarith) ?_ (hg δ hδ)
    intro x h₁ h₂
    rw [show x=0 by linarith]
    norm_num [min_eq_left (show (0:ℝ) ≤ c/4 by positivity)]
  | @twoX g ℓ he hl hg =>
    subst d
    refine ⟨0,le_rfl,fun F => .x2 rfl (four F (hs.mono hc) (hd F)) ?_⟩
    rw [Energy.R_x]
    unfold offX2 at hg
    norm_num
    linarith only [hg]
  | @threeX g ℓ he hl hg =>
    subst d
    refine ⟨0,le_rfl,fun F => .x3 (v:=-ℓ) rfl (four F (hs.mono hc) (hd F)) ?_ ?_⟩
    · intro R hT hR
      refine ⟨_,_,iso_low F (hs.mono hc) le_rfl (hd F) hR hT,?_⟩
      rw [min_eq_right (by linarith),zero_add,sub_zero]
    rw [Energy.R_x]
    unfold offX3 at hg
    norm_num
    linarith only [hg]

end OrderTriple.Column
end
