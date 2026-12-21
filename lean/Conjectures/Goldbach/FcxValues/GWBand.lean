import Conjectures.Goldbach.FcxValues.ShortCap

/-
Adapted from Conjectures.Goldbach.FcxSquareLarge.GWBand.
-/

/-
SPDX-License-Identifier: Apache-2.0
The complete product identity for the twelve Gaussian points, after any embedding.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace LargeProfile.Extended
open Finset
variable {K : Type} [Field K]

private lemma enumerate (m : Multiset K) {n : ℕ} (hc : m.card = n) :
    ∃ a : Fin n → K, ∀ z, ∏ j, (z-a j) = (m.map (z-·)).prod := by
  classical
  have he : m.toList.length = n := by simp [hc]
  subst n
  refine ⟨fun j => m.toList.get (Fin.cast he.symm j),?_⟩
  intro z
  rw [← Fin.prod_ofFn]
  have h (l : List K) {n : ℕ} (h : l.length = n) :
      List.ofFn (fun j => z-l.get (Fin.cast h.symm j)) = l.map (z-·) := by
    subst n
    simp
  rw [h _ he]
  simp [← Multiset.prod_coe,← Multiset.map_coe]

open Polynomial in
private lemma choose_a [IsAlgClosed K] (Y : K) (hy : Y ≠ 0) :
    ∃ a : Index → K, ∀ z, Y * ∏ j, (z-a j) = Y*z^12 - A z * B z ^ 3 := by
  let P : K[X] := X^2 - 2*X + 2
  let Q : K[X] := 4*X^3 - 27*P
  let G : K[X] := Polynomial.C Y⁻¹ * P * Q^3
  have hG : G.natDegree ≤ 11 := by
    unfold G Q P
    compute_degree!
  let f : K[X] := X^12 - G
  have hf : f.Monic := monic_X_pow_sub (degree_le_natDegree.trans_lt
    (WithBot.coe_lt_coe.mpr (show G.natDegree < 12 by omega)))
  have hd : f.natDegree = 12 := by
    rw [show f = X^12 - G from rfl,natDegree_sub_eq_left_of_natDegree_lt (by
      rw [natDegree_X_pow]; omega),natDegree_X_pow]
  have hs := IsAlgClosed.splits f
  obtain ⟨a,ha⟩ := enumerate f.roots (hs.natDegree_eq_card_roots.symm.trans hd)
  refine ⟨a,fun z => ?_⟩
  rw [ha,← hs.eval_eq_prod_roots_of_monic hf]
  simp [f,G,Q,P,A,B]
  field_simp

lemma family {i : K} [CharZero K] [IsAlgClosed K] (Y : K) (hy : Y ≠ 0) (hi : i^2 = -1) :
    ∃ a e : Index → K, Family Y a e ∧ ∀ z, Y * ∏ j, (z-a j) = Y*z^12 - A z * B z ^ 3 := by
  obtain ⟨a,ha⟩ := choose_a Y hy
  choose e he using fun j => IsAlgClosed.exists_pow_nat_eq (M (a j)) (by decide : 0 < 2)
  refine ⟨a,e,⟨?_,?_,?_,?_,?_⟩,ha⟩
  · intro j
    have h := ha (a j)
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _),mul_zero] at h
    exact ⟨(sub_eq_zero.mp h.symm).symm,he j,fun hn => by norm_num [hn,A,B] at h⟩
  · have h := ha 0
    norm_num [Finset.prod_neg,Index,A,B] at h ⊢
    exact h
  · have hm : A (1+i) = 0 := by rw [A_sq]; simp [hi]
    have hn : A (1-i) = 0 := by rw [A_sq]; simp [hi]
    have hp (z : K) (hz : A z = 0) : ∏ j, (z-a j) = z^12 := by
      apply mul_left_cancel₀ hy
      simpa [hz] using ha z
    have hA (j) : A (a j) = (1+i-a j)*(1-i-a j) := by
      unfold A
      linear_combination hi
    simp_rw [hA]
    rw [Finset.prod_mul_distrib,hp _ hm,hp _ hn,← mul_pow,show (1+i)*(1-i) = 2 by
      linear_combination -hi]
  · simpa using ha 1
  simpa [show (-1:K)^12=1 by norm_num] using ha (-1)


open Polynomial in
lemma all_values [CharZero K] {a : Index → K} {Y : K}
    (h : ∀ z, Y * ∏ j, (z-a j) = Y*z^12 - A z * B z ^ 3)
    (σ : K →+* ℂ) (z : ℂ) :
    σ Y * ∏ j, (z-σ (a j)) = σ Y*z^12 - A z * B z ^ 3 := by
  let P : K[X] := X^2 - 2*X + 2
  let Q : K[X] := 4*X^3 - 27*P
  have he : Polynomial.C Y * ∏ j, (X-Polynomial.C (a j)) =
      Polynomial.C Y*X^12 - P*Q^3 := by
    apply Polynomial.funext
    intro x
    simpa [eval_prod,P,Q,A,B] using h x
  have hh := congrArg (eval₂RingHom σ z) he
  have hX : eval₂RingHom σ z X = z := eval₂_X ..
  have hC (r : K) : eval₂RingHom σ z (Polynomial.C r) = σ r := eval₂_C ..
  simpa only [Q,P,A,B,map_prod,map_sub,map_add,map_mul,map_pow,map_ofNat,hX,hC] using hh

end LargeProfile.Extended
end

/-
SPDX-License-Identifier: Apache-2.0
A disk containing a zero. The comparison term only has to dominate
the remainder on the boundary. We apply the maximum principle to
an exponential, so there is no need to count zeros with multiplicity.
-/
noncomputable section
namespace LargeProfile.Extended
open Metric

lemma positive_re {p l : ℂ} (hp : p ≠ 0) (h : ‖p-l‖ < ‖l‖) : 0 < (l/p).re := by
  have hh := pow_lt_pow_left₀ h (norm_nonneg _) (by decide : 2 ≠ 0)
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_sub] at hh
  have hn := Complex.normSq_pos.mpr hp
  rw [Complex.div_re,← add_div]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im] at hh
  exact div_pos (by linarith) hn

theorem in_disk {r : ℝ} {c l : ℂ} {P : ℂ → ℂ} (hr : 0 < r)
    (hd : Differentiable ℂ P) (h : ∀ z : ℂ, ‖z-c‖ = r → ‖P z-l*(z-c)‖ < ‖l*(z-c)‖) :
    ∃ z, ‖z-c‖ ≤ r ∧ P z = 0 := by
  by_contra! hn
  have hp (z : ℂ) (hz : z ∈ closure (ball c r)) : P z ≠ 0 :=
    hn z (by simpa [closure_ball c hr.ne',dist_eq_norm] using hz)
  have hc : c ∈ ball c r := mem_ball_self hr
  have hl : DifferentiableOn ℂ (fun z => -(l*(z-c))) (closure (ball c r)) := by fun_prop
  have he := (hl.div hd.differentiableOn hp).cexp
  obtain ⟨z,hz,hm⟩ := Complex.exists_mem_frontier_isMaxOn_norm isBounded_ball ⟨c,hc⟩
    he.diffContOnCl
  have hq := hp z (frontier_subset_closure hz)
  have ht := positive_re hq (h z (by simpa [frontier_ball c hr.ne',dist_eq_norm] using hz))
  have hu := hm (subset_closure hc)
  change ‖Complex.exp (-(l*(c-c))/P c)‖ ≤ ‖Complex.exp (-(l*(z-c))/P z)‖ at hu
  rw [Complex.norm_exp,Complex.norm_exp,Real.exp_le_exp,neg_div,neg_div,Complex.neg_re,
    Complex.neg_re,sub_self,mul_zero,zero_div,Complex.zero_re,neg_zero] at hu
  linarith

end LargeProfile.Extended
end

/-
SPDX-License-Identifier: Apache-2.0
Multiplicative Taylor estimates. The constant and linear terms are
kept exact and the remaining terms use a real majorant.
-/
noncomputable section
namespace LargeProfile.Extended

structure Approx (r : ℝ) (v x a b : ℂ) (l m u : ℝ) : Prop where
  fst : ‖a‖ ≤ l
  snd : ‖b‖ ≤ m
  tail : ‖x-a-b*v‖ + l + m*r ≤ u

namespace Approx
variable {r : ℝ} {v x a b y c d : ℂ} {l m u k n w : ℝ}

lemma remaining (h : Approx r v x a b l m u) (hv : ‖v‖ ≤ r) : ‖x-a‖ + l ≤ u := by
  have hb := mul_le_mul h.snd hv (norm_nonneg v) ((norm_nonneg b).trans h.snd)
  have he := norm_sub_norm_le (x-a) (b*v)
  rw [norm_mul] at he
  linarith only [he,hb,h.tail]

lemma total (h : Approx r v x a b l m u) (hv : ‖v‖ ≤ r) : ‖x‖ ≤ u := by
  linarith only [norm_sub_norm_le x a,h.fst,h.remaining hv]

lemma mul (h : Approx r v x a b l m u) (g : Approx r v y c d k n w)
    (hv : ‖v‖ ≤ r) : Approx r v (x*y) (a*c) (b*c+a*d) (l*k) (m*k+l*n) (u*w) := by
  have ha := (norm_nonneg a).trans h.fst
  have hb := (norm_nonneg b).trans h.snd
  have hc := (norm_nonneg c).trans g.fst
  have hd := (norm_nonneg d).trans g.snd
  have hw := (norm_nonneg y).trans (g.total hv)
  refine ⟨?_,?_,?_⟩
  · rw [norm_mul]
    exact mul_le_mul h.fst g.fst (norm_nonneg _) ha
  · refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
    · exact mul_le_mul h.snd g.fst (norm_nonneg _) hb
    exact mul_le_mul h.fst g.snd (norm_nonneg _) ha
  rw [show x*y-a*c-(b*c+a*d)*v=(x-a-b*v)*y+b*v*(y-c)+a*(y-c-d*v) by ring]
  have he := (norm_add_le ((x-a-b*v)*y+b*v*(y-c)) (a*(y-c-d*v))).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  rw [norm_mul,norm_mul,norm_mul,norm_mul] at he
  have h₁ := mul_le_mul (show ‖x-a-b*v‖ ≤ u-l-m*r by linarith only [h.tail])
    (g.total hv) (norm_nonneg y) (by linarith only [h.tail,norm_nonneg (x-a-b*v)])
  have h₂ := mul_le_mul (mul_le_mul h.snd hv (norm_nonneg _) hb)
    (show ‖y-c‖ ≤ w-k by linarith only [g.remaining hv]) (norm_nonneg _)
    (mul_nonneg hb ((norm_nonneg v).trans hv))
  have h₃ := mul_le_mul h.fst (show ‖y-c-d*v‖ ≤ w-k-n*r by linarith only [g.tail])
    (norm_nonneg _) ha
  linarith only [he,h₁,h₂,h₃]

lemma pow (h : Approx r v x a b l m u) (hv : ‖v‖ ≤ r) (q : ℕ) :
    Approx r v (x^q) (a^q) (q*a^(q-1)*b) (l^q) (q*l^(q-1)*m) (u^q) := by
  induction q with
  | zero => constructor <;> simp
  | succ q ih =>
    have he : (q:ℂ)*a^(q-1)*b*a+a^q*b=(↑(q+1:ℕ):ℂ)*a^q*b := by
      cases q <;> simp [pow_succ]
      ring
    have hu : (q:ℝ)*l^(q-1)*m*l+l^q*m=(↑(q+1:ℕ):ℝ)*l^q*m := by
      cases q <;> simp [pow_succ]
      ring
    have ht := ih.mul h hv
    rw [he,hu] at ht
    rw [Nat.add_sub_cancel,pow_succ,pow_succ,pow_succ,pow_succ]
    exact ht

end Approx
end LargeProfile.Extended
end

/-
SPDX-License-Identifier: Apache-2.0
Integral complex coordinates for the disk checks.
-/
namespace LargeProfile.Extended

structure DInt where
  x : ℤ
  y : ℤ

namespace DInt

def ofNat (n : ℕ) : DInt := ⟨n,0⟩

instance : Add DInt := ⟨fun a b => ⟨a.x+b.x,a.y+b.y⟩⟩
instance : Sub DInt := ⟨fun a b => ⟨a.x-b.x,a.y-b.y⟩⟩
instance : Mul DInt := ⟨fun a b => ⟨a.x*b.x-a.y*b.y,a.x*b.y+a.y*b.x⟩⟩
def pp (a : DInt) : ℕ → DInt
  | 0 => ofNat 1
  | n+1 => pp a n*a

def size (a : DInt) := a.x.natAbs + a.y.natAbs
def low (a : DInt) := max a.x.natAbs a.y.natAbs
def sq (a : DInt) := a.x.natAbs^2 + a.y.natAbs^2

noncomputable def val (a : DInt) : ℂ := ⟨a.x,a.y⟩

theorem val_nat (n : ℕ) : (ofNat n).val = n := by
  apply Complex.ext <;> simp [ofNat,val]

theorem val_add (a b : DInt) : (a+b).val = a.val+b.val := by
  change val ⟨a.x+b.x,a.y+b.y⟩ = _
  apply Complex.ext <;> simp [val]

theorem val_sub (a b : DInt) : (a-b).val = a.val-b.val := by
  change val ⟨a.x-b.x,a.y-b.y⟩ = _
  apply Complex.ext <;> simp [val]

theorem val_mul (a b : DInt) : (a*b).val = a.val*b.val := by
  change val ⟨a.x*b.x-a.y*b.y,a.x*b.y+a.y*b.x⟩ = _
  apply Complex.ext <;> simp [val]

theorem val_pp (a : DInt) (n : ℕ) : (a.pp n).val = a.val^n := by
  induction n with
  | zero => simp [pp,val_nat]
  | succ n ih => rw [pp,val_mul,ih,pow_succ]

theorem size_le (a : DInt) : ‖a.val‖ ≤ a.size := by
  simpa [size,val,Nat.cast_natAbs] using Complex.norm_le_abs_re_add_abs_im a.val

theorem low_le (a : DInt) : (a.low:ℝ) ≤ ‖a.val‖ := by
  simpa [low,val,Nat.cast_natAbs] using
    max_le (Complex.abs_re_le_norm a.val) (Complex.abs_im_le_norm a.val)

theorem val_sq (a : DInt) : (a.sq:ℝ) = ‖a.val‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [sq,val,Nat.cast_natAbs,pow_two]

theorem bound {a : DInt} {u : ℕ} (h : a.sq ≤ u^2) : ‖a.val‖ ≤ u := by
  have ht : (a.sq:ℝ) ≤ (u:ℝ)^2 := by exact_mod_cast h
  rw [val_sq] at ht
  exact le_of_sq_le_sq ht (by positivity)

end DInt
end LargeProfile.Extended

/-
SPDX-License-Identifier: Apache-2.0
A test for a linear combination of two polynomial expressions.
One coefficient ranges in a disk and the other is integral.
-/
namespace LargeProfile.Extended
open DInt

structure Major where
  a : DInt
  b : DInt
  l : ℕ
  m : ℕ
  u : ℕ

namespace Major

def Good (j : Major) (r : ℕ) (v x : ℂ) :=
  Approx r v x j.a.val j.b.val j.l j.m j.u

def mul (j k : Major) : Major :=
  ⟨j.a*k.a,j.b*k.a+j.a*k.b,j.l*k.l,j.m*k.l+j.l*k.m,j.u*k.u⟩

def pow (j : Major) (n : ℕ) : Major :=
  ⟨j.a.pp n,ofNat n*j.a.pp (n-1)*j.b,j.l^n,n*j.l^(n-1)*j.m,j.u^n⟩

variable {j k : Major} {r : ℕ} {v x y : ℂ}

lemma Good.mul (h : j.Good r v x) (g : k.Good r v y) (hv : ‖v‖ ≤ r) :
    (j.mul k).Good r v (x*y) := by
  simpa only [Good,Major.mul,val_mul,DInt.val_add,Nat.cast_mul,Nat.cast_add] using
    Approx.mul h g hv

lemma Good.pow (h : j.Good r v x) (hv : ‖v‖ ≤ r) (n : ℕ) :
    (j.pow n).Good r v (x^n) := by
  simpa only [Good,Major.pow,val_mul,val_pp,val_nat,Nat.cast_mul,Nat.cast_pow] using
    Approx.pow h hv n

def test (p q : DInt) (s r : ℕ) (j k : Major) : Bool :=
  decide ((p*j.a-q*k.a).size+s*j.u+p.size*j.u+q.size*k.u <
    (p*j.b-q*k.b).low*r+p.size*(j.l+j.m*r)+q.size*(k.l+k.m*r))

lemma test_real {p q : DInt} {s : ℕ} (hh : test p q s r j k) :
    ((p*j.a-q*k.a).size:ℝ)+s*(j.u:ℝ)+p.size*(j.u:ℝ)+q.size*(k.u:ℝ) <
    (p*j.b-q*k.b).low*(r:ℝ)+p.size*((j.l:ℝ)+j.m*(r:ℝ))+
      q.size*((k.l:ℝ)+k.m*(r:ℝ)) := by
  unfold test at hh
  exact_mod_cast of_decide_eq_true hh

lemma dominate {p q : DInt} {s : ℕ} {Y : ℂ} (hy : ‖Y-p.val‖ ≤ s)
    (hh : test p q s r j k) (h : j.Good r v x) (g : k.Good r v y) (hv : ‖v‖ = r) :
    ‖Y*x-q.val*y-(p*j.b-q*k.b).val*v‖ < ‖(p*j.b-q*k.b).val*v‖ := by
  have h₁ := mul_le_mul hy (Approx.total h hv.le) (norm_nonneg x) (by positivity)
  have h₂ := mul_le_mul p.size_le (le_refl ‖x-j.a.val-j.b.val*v‖) (norm_nonneg _) (by positivity)
  have h₃ := mul_le_mul q.size_le (le_refl ‖y-k.a.val-k.b.val*v‖) (norm_nonneg _) (by positivity)
  have h₄ := mul_le_mul_of_nonneg_left (Approx.tail h) (Nat.cast_nonneg (α:=ℝ) p.size)
  have h₅ := mul_le_mul_of_nonneg_left (Approx.tail g) (Nat.cast_nonneg (α:=ℝ) q.size)
  have h₆ := mul_le_mul_of_nonneg_right (p*j.b-q*k.b).low_le (Nat.cast_nonneg (α:=ℝ) r)
  have he : Y*x-q.val*y-(p*j.b-q*k.b).val*v =
      ((p*j.a-q*k.a).val+(Y-p.val)*x)+p.val*(x-j.a.val-j.b.val*v)-
        q.val*(y-k.a.val-k.b.val*v) := by
    simp only [val_sub,val_mul]
    ring
  rw [he,norm_mul,hv]
  refine lt_of_le_of_lt (norm_sub_le _ _) ?_
  refine lt_of_le_of_lt (add_le_add (norm_add_le _ _) le_rfl) ?_
  refine lt_of_le_of_lt (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) ?_
  rw [norm_mul,norm_mul,norm_mul]
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,(p*j.a-q*k.a).size_le,test_real hh]

end Major
end LargeProfile.Extended

/-
SPDX-License-Identifier: Apache-2.0
Explicit coefficients for the scaled equation at an integral center.
-/
namespace LargeProfile.Extended
open DInt

noncomputable def quad (d : ℕ) (z : ℂ) := z^2-2*d*z+2*d^2
noncomputable def cub (d : ℕ) (z : ℂ) := 4*z^3-27*d*quad d z

def ac (d : ℕ) (c : DInt) := c.pp 2-ofNat (2*d)*c+ofNat (2*d^2)
def da (d : ℕ) (c : DInt) := ofNat 2*(c-ofNat d)
def bc (d : ℕ) (c : DInt) := ofNat 4*c.pp 3-ofNat (27*d)*ac d c
def db (d : ℕ) (c : DInt) := ofNat 12*c.pp 2-ofNat (27*d)*da d c
def dd (d : ℕ) (c : DInt) := ofNat 12*c-ofNat (27*d)

def step (d r : ℕ) (c : DInt) := (da d c).size*r+r^2

def lineA (d r : ℕ) (c : DInt) : Major :=
  ⟨ac d c,da d c,(ac d c).size,(da d c).size,(ac d c).size+step d r c⟩

def lineB (d r : ℕ) (c : DInt) : Major :=
  ⟨bc d c,db d c,(bc d c).size,(db d c).size,
    (bc d c).size+(db d c).size*r+((dd d c).size+4*r)*r^2⟩

def simple (n r : ℕ) (c : DInt) : Major := ⟨c,ofNat 1,n,1,n+r⟩

variable {d n r : ℕ} {c : DInt} {z : ℂ}

lemma ac_value : (ac d c).val = quad d c.val := by
  simp only [ac,quad,DInt.val_add,val_sub,val_pp,val_mul,val_nat,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat]

lemma quad_expand : quad d z - (ac d c).val - (da d c).val*(z-c.val) = (z-c.val)^2 := by
  rw [ac_value,da,val_mul,val_sub,val_nat,val_nat,quad,quad]
  push_cast
  ring

lemma cub_expand : cub d z - (bc d c).val - (db d c).val*(z-c.val) =
    ((dd d c).val+4*(z-c.val))*(z-c.val)^2 := by
  simp only [cub,bc,db,dd,ac_value,quad,da,val_mul,val_sub,val_nat,val_pp,
    Nat.cast_mul,Nat.cast_ofNat]
  ring

lemma quad_good (hv : ‖z-c.val‖ ≤ (r:ℝ)) :
    (lineA d r c).Good r (z-c.val) (quad d z) := by
  refine ⟨(ac d c).size_le,(da d c).size_le,?_⟩
  simp only [lineA,step,quad_expand,norm_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hv 2]

lemma cub_good (hv : ‖z-c.val‖ ≤ (r:ℝ)) :
    (lineB d r c).Good r (z-c.val) (cub d z) := by
  refine ⟨(bc d c).size_le,(db d c).size_le,?_⟩
  have hh : ‖(dd d c).val+4*(z-c.val)‖ ≤ (dd d c).size+4*(r:ℝ) := by
    apply le_trans (norm_add_le _ _)
    rw [norm_mul]
    exact add_le_add (dd d c).size_le
      (mul_le_mul (by norm_num) hv (norm_nonneg _) (by norm_num))
  simp only [lineB,cub_expand,norm_mul,norm_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat]
  have hu := mul_le_mul hh (pow_le_pow_left₀ (norm_nonneg _) hv 2) (by positivity)
    (by positivity)
  linarith only [hu]

lemma simple_good (hn : c.sq ≤ n^2) :
    (simple n r c).Good r (z-c.val) z := by
  refine ⟨DInt.bound hn,?_,?_⟩ <;> simp [simple,val_nat]

lemma quad_step (hv : ‖z-c.val‖ ≤ (r:ℝ)) :
    ‖quad d z - (ac d c).val‖ ≤ step d r c := by
  have h := Approx.remaining (quad_good (d:=d) hv) hv
  simp only [lineA,Nat.cast_add] at h
  linarith

end LargeProfile.Extended

/-
SPDX-License-Identifier: Apache-2.0
Pass from an integral test on the scaled equation to one of the
twelve roots in the prescribed disk.
-/
namespace LargeProfile.Extended
open DInt Finset

structure Disk where
  c : DInt
  n : ℕ
  r : ℕ
  price : ℕ

variable {Y : ℂ} {d s : ℕ} {p : DInt} {a : Index → ℂ}

lemma scale_quad (d : ℕ) (z : ℂ) : quad d (d*z) = d^2*A z := by
  unfold quad A
  ring

lemma scale_cub (d : ℕ) (z : ℂ) : cub d (d*z) = d^3*B z := by
  rw [cub,scale_quad,B]
  ring

noncomputable def scaled (d : ℕ) (Y z : ℂ) :=
  2*Y*z^12-(ofNat (2*d)).val*(quad d z*cub d z^3)

lemma scale_poly (Y : ℂ) (d : ℕ) (z : ℂ) :
    scaled d Y (d*z) = 2*d^12*(Y*z^12-A z*B z^3) := by
  rw [scaled,scale_quad,scale_cub,val_nat,Nat.cast_mul,Nat.cast_ofNat]
  ring

def Complete (Y : ℂ) (a : Index → ℂ) :=
  ∀ z, Y*∏ j, (z-a j) = Y*z^12-A z*B z^3

lemma locate (h : Complete Y a) (hy : Y ≠ 0) (hd : 0 < d)
    {z : ℂ} (hz : scaled d Y z = 0) : ∃ j, z = d*a j := by
  have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have he : (d:ℂ)*(z/d) = z := mul_div_cancel₀ _ hd'
  have hh := scale_poly Y d (z/d)
  rw [he,hz,← h] at hh
  have hu := (mul_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero _ hd')))).resolve_left hy
  obtain ⟨j,_,hj⟩ := Finset.prod_eq_zero_iff.mp hu
  exact ⟨j,by rw [← sub_eq_zero.mp hj,he]⟩

namespace Disk

def rootTest (b : Disk) (d s : ℕ) (p : DInt) : Bool :=
  decide (0 < b.r) && decide (b.c.sq ≤ b.n^2) &&
    Major.test p (ofNat (2*d)) s b.r ((simple b.n b.r b.c).pow 12)
      ((lineA d b.r b.c).mul ((lineB d b.r b.c).pow 3))

def Contains (b : Disk) (d : ℕ) (x : ℂ) := ‖d*x-b.c.val‖ ≤ b.r

lemma root {b : Disk} (h : Complete Y a) (hy : Y ≠ 0) (hd : 0 < d)
    (hp : ‖2*Y-p.val‖ ≤ s) (hc : b.rootTest d s p) : ∃ j, b.Contains d (a j) := by
  simp only [rootTest,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hs : Differentiable ℂ (scaled d Y) := by unfold scaled cub quad; fun_prop
  let U := (simple b.n b.r b.c).pow 12
  let V := (lineA d b.r b.c).mul ((lineB d b.r b.c).pow 3)
  let l := (p*U.b-ofNat (2*d)*V.b).val
  have he (z : ℂ) (hz : ‖z-b.c.val‖ = b.r) :
      ‖scaled d Y z-l*(z-b.c.val)‖ < ‖l*(z-b.c.val)‖ :=
    Major.dominate hp hc.2 ((simple_good hc.1.2).pow hz.le 12)
      ((quad_good hz.le).mul ((cub_good hz.le).pow hz.le 3) hz.le) hz
  obtain ⟨z,hz,hz'⟩ := in_disk (by exact_mod_cast hc.1.1 : 0 < (b.r:ℝ)) hs he
  obtain ⟨j,rfl⟩ := locate h hy hd hz'
  exact ⟨j,hz⟩

end Disk
end LargeProfile.Extended

/-
SPDX-License-Identifier: Apache-2.0
Perturbation bounds for a quadratic image and a test for the
multiplicative correction to the archimedean cost.
-/
namespace LargeProfile.Extended
open DInt

lemma norm_lower {w a : ℂ} {u r : ℝ} (ha : ‖a‖ ≤ u) (h : ‖w-a‖ ≤ r) :
    ‖a‖^2 ≤ ‖w‖^2+2*u*r := by
  have h₁ := norm_sub_norm_le a w
  rw [norm_sub_rev] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁ (norm_nonneg a)
  have h₃ := mul_le_mul ha h (norm_nonneg _) ((norm_nonneg _).trans ha)
  linarith only [h₂,h₃,sq_nonneg (‖a‖-‖w‖)]

lemma norm_upper {w a : ℂ} {u r : ℝ} (ha : ‖a‖ ≤ u) (h : ‖w-a‖ ≤ r) (v : ℂ) :
    ‖w^2-v‖ ≤ ‖a^2-v‖+(2*u+r)*r := by
  have hl : ‖a+w‖ ≤ 2*u+r := by
    linarith only [norm_add_le a w,ha,h,norm_sub_norm_le w a]
  rw [show w^2-v=a^2-v+(a+w)*(w-a) by ring]
  apply le_trans (norm_add_le _ _)
  rw [norm_mul]
  exact add_le_add le_rfl (mul_le_mul hl h (norm_nonneg _) ((norm_nonneg _).trans hl))

def within (f b k : ℕ) (a : DInt) : Bool :=
  decide (f ≤ b) && decide (k^2 * a.sq ≤ (b-f)^2)

lemma within_ok {f b k : ℕ} {a : DInt} (h : within f b k a) :
    (f:ℝ)+k*‖a.val‖ ≤ b := by
  simp only [within,Bool.and_eq_true,decide_eq_true_eq] at h
  have hh : (k:ℝ)^2*a.sq ≤ ((b-f:ℕ):ℝ)^2 := by exact_mod_cast h.2
  rw [val_sq,← mul_pow,Nat.cast_sub h.1] at hh
  have hle := le_of_sq_le_sq hh (sub_nonneg.mpr (by exact_mod_cast h.1))
  linarith

def priceTest (x : DInt) (j d k t : ℕ) : Bool :=
  within (k*(d^4+(2*x.size+j)*j)+t*(2*x.size*j)) (t*x.sq) k (x.pp 2-ofNat (d^4))

lemma price_ok {x : DInt} {j d k t : ℕ} {w : ℂ} (h : priceTest x j d k t)
    (hw : ‖w-x.val‖ ≤ (j:ℝ)) :
    (k:ℝ)*((d:ℝ)^4+‖w^2-(d:ℂ)^4‖) ≤ t*‖w‖^2 := by
  have hh := within_ok h
  simp only [val_sub,val_pp,val_nat,val_sq,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,
    Nat.cast_ofNat] at hh
  have h₁ := mul_le_mul_of_nonneg_left (norm_lower x.size_le hw) (Nat.cast_nonneg (α:=ℝ) t)
  have h₂ := mul_le_mul_of_nonneg_left (norm_upper x.size_le hw ((d:ℂ)^4))
    (Nat.cast_nonneg (α:=ℝ) k)
  linarith only [hh,h₁,h₂]

end LargeProfile.Extended

/-
SPDX-License-Identifier: Apache-2.0
A disk certifies a half-plane condition as well as its contribution
to the archimedean product.
-/
noncomputable section
namespace LargeProfile.Extended
open Real

namespace Disk

def rateTest (b : Disk) (d k : ℕ) : Bool :=
  decide ((step d b.r b.c:ℤ) < (ac d b.c).x) &&
    priceTest (ac d b.c) (step d b.r b.c) d k (k+2*b.price)

variable {d k : ℕ} {b : Disk} {z e i : ℂ}

lemma orient (h : b.rateTest d k) (hz : b.Contains d z) : 0 < (A z).re := by
  have hh := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  have ht : (step d b.r b.c:ℝ) < (ac d b.c).val.re := by
    change _ < ((ac d b.c).x:ℝ)
    exact_mod_cast hh
  have he := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans
    (quad_step (d:=d) hz))
  rw [Complex.sub_re,scale_quad,← Complex.ofReal_natCast,← Complex.ofReal_pow,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at he
  by_contra! hu
  linarith only [he,ht,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (d:ℝ)) hu]

lemma ratio (hd : 0 < d) (h : b.rateTest d k) (hz : b.Contains d z) :
    (k:ℝ)*(1+‖A z^2-1‖) ≤ (k+2*(b.price:ℝ))*‖A z‖^2 := by
  have hh := price_ok (Bool.and_eq_true_iff.mp h).2 (quad_step (d:=d) hz)
  rw [scale_quad,show ((d:ℂ)^2*A z)^2-d^4 = d^4*(A z^2-1) by ring,
    norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_natCast] at hh
  push_cast at hh
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (d:ℝ)^4)
  linarith only [hh]

def weight (b : Disk) (k : ℕ) := ((k:ℝ)+b.price)/k

lemma cost_le (hd : 0 < d) (hk : 0 < k) (hi : i^2 = -1) (he : e^2 = M z)
    (h : b.rateTest d k) (hz : b.Contains d z) :
    LargeProfile.cost (mark i z e) ≤ (log 2+log ‖A z‖)/2+log (b.weight k)/4 := by
  have ht := norm_pos_iff.mpr (mark_ne hi he)
  have hn : 0 < ‖A z‖ := lt_of_lt_of_le (orient h hz) (Complex.re_le_norm _)
  have hw : 0 < b.weight k := by unfold weight; positivity
  have hh : (‖mark i z e‖+‖mark i z e‖⁻¹)^2 ≤ (2*‖A z‖)^2*b.weight k := by
    rw [norm_mark hi he,weight,← mul_div_assoc]
    apply (le_div_iff₀ (by positivity : 0 < (k:ℝ))).mpr
    linarith only [ratio hd h hz]
  have hu := Real.log_le_log (by positivity) hh
  rw [log_pow,log_mul (by positivity) hw.ne',log_pow,
    log_mul (by norm_num) hn.ne',Nat.cast_ofNat] at hu
  rw [LargeProfile.cost,← log_div (by positivity) ht.ne',
    show (1+‖mark i z e‖^2)/‖mark i z e‖ = ‖mark i z e‖ + ‖mark i z e‖⁻¹ by field_simp; ring]
  linarith

end Disk
end LargeProfile.Extended
end

/-
SPDX-License-Identifier: Apache-2.0
Counting the disjoint disks and checking their total multiplicative weight.
-/
namespace LargeProfile.Extended
open Finset

def apart (b c : Disk) : Bool := decide (b.r+c.r < (b.c-c.c).low)

lemma apart_ok {d : ℕ} {b c : Disk} {x : ℂ} (h : apart b c)
    (hb : b.Contains d x) (hc : c.Contains d x) : False := by
  have ht : (b.r:ℝ)+c.r < (b.c-c.c).low := by exact_mod_cast of_decide_eq_true h
  have hu := ht.trans_le (b.c-c.c).low_le
  rw [DInt.val_sub] at hu
  have hl := norm_sub_le (d*x-c.c.val) (d*x-b.c.val)
  rw [show d*x-c.c.val-(d*x-b.c.val)=b.c.val-c.c.val by ring] at hl
  unfold Disk.Contains at hb hc
  linarith

def distinct : List Disk → Bool
  | [] => true
  | b::bs => bs.all (apart b) && distinct bs

lemma distinct_ok {bs : List Disk} (h : distinct bs) :
    bs.Pairwise (fun b c => apart b c = true) := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.pairwise_cons]
    simp only [distinct,Bool.and_eq_true,List.all_eq_true] at h
    exact ⟨h.1,ih h.2⟩

def pack (d k m s : ℕ) (p : DInt) (bs : List Disk) : Bool :=
  decide (bs.length = 12) && distinct bs &&
    bs.all (fun b => b.rootTest d s p && b.rateTest d k) &&
    decide ((bs.map fun b => k+b.price).prod ≤ m*k^12)

variable {d k m s : ℕ} {Y : ℂ} {a : Index → ℂ} {p : DInt} {bs : List Disk}

lemma indexing (h : Complete Y a) (hy : Y ≠ 0) (hd : 0 < d)
    (hp : ‖2*Y-p.val‖ ≤ s) (hh : pack d k m s p bs) :
    ∃ f : Fin bs.length ≃ Index, ∀ j, (bs.get j).rateTest d k ∧
      (bs.get j).Contains d (a (f j)) := by
  simp only [pack,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hh
  have hj (j : Fin bs.length) := hh.1.2 _ (bs.get_mem j)
  choose f hf using fun j => Disk.root h hy hd hp (hj j).1
  have hl {i j : Fin bs.length} (hij : i < j) (he : f i = f j) : False := by
    have ha := List.pairwise_iff_get.mp (distinct_ok hh.1.1.2) i j hij
    have hi := hf i
    rw [he] at hi
    exact apart_ok ha hi (hf j)
  have hg : Function.Injective f := by
    intro i j he
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (hl h he)
    · exact h
    exact False.elim (hl h he.symm)
  have hb := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hg,by simp only [Index,Fintype.card_fin,hh.1.1.1]⟩
  exact ⟨Equiv.ofBijective f hb,fun j => ⟨(hj j).2,hf j⟩⟩

lemma weights (hk : 0 < k) (hh : pack d k m s p bs) :
    ∏ j, (bs.get j).weight k ≤ (m:ℝ) := by
  simp only [pack,Bool.and_eq_true,decide_eq_true_eq] at hh
  have h' : (∏ j, (k+(bs.get j).price)) ≤ m*k^12 := by
    rw [← List.prod_ofFn,show (fun j => k+(bs.get j).price) =
      (fun b => k+b.price) ∘ bs.get from rfl,← List.map_ofFn,List.ofFn_get]
    exact hh.2
  simp only [Disk.weight,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,hh.1.1.1]
  apply (div_le_iff₀ (by positivity : 0 < (k:ℝ)^12)).mpr
  exact_mod_cast h'

end LargeProfile.Extended

/-
SPDX-License-Identifier: Apache-2.0
The cost of all twelve points on a real parameter interval.
-/
noncomputable section
namespace LargeProfile.Extended
open Real Finset

def Bound (Y : ℂ) (m : ℕ) : Prop :=
  ∀ {a e : Index → ℂ} {i : ℂ}, i^2 = -1 → Family Y a e → Complete Y a →
    (∀ j, 0 < (A (a j)).re) ∧
    ∑ j, cost (mark i (a j) (e j)) ≤ 12*log 2 + log m/4

variable {d k m s : ℕ} {Y : ℂ} {p : DInt} {bs : List Disk}

lemma pack_bound (hy : Y ≠ 0) (hd : 0 < d) (hk : 0 < k)
    (hp : ‖2*Y-p.val‖ ≤ s) (hh : pack d k m s p bs) : Bound Y m := by
  intro a e i hi h hc
  obtain ⟨f,hf⟩ := indexing hc hy hd hp hh
  constructor
  · intro j
    obtain ⟨t,rfl⟩ := f.surjective j
    exact Disk.orient (hf t).1 (hf t).2
  have hu : ∑ j, log ‖A (a j)‖ = 12*log 2 := by
    rw [← Real.log_prod (fun j _ => norm_ne_zero_iff.mpr ((h.pt j).ne hy).1),
      ← norm_prod,h.prodA,norm_pow,log_pow]
    norm_num
  have hw (j : Fin bs.length) : 0 < (bs.get j).weight k := by unfold Disk.weight; positivity
  have hw' := log_le_log (prod_pos fun j _ => hw j) (weights hk hh)
  rw [Real.log_prod (fun j _ => (hw j).ne')] at hw'
  have hr (j : Fin bs.length) := Disk.cost_le hd hk hi (h.pt (f j)).aux (hf j).1 (hf j).2
  have ht := sum_le_sum (s:=Finset.univ) (fun j _ => hr j)
  rw [sum_add_distrib,← sum_div,← sum_div,sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at ht
  have hn := Fintype.card_congr f
  simp only [Index,Fintype.card_fin] at hn
  have hn' : (bs.length:ℝ) = 12 := by exact_mod_cast hn
  rw [hn',f.sum_comp (fun j => cost (mark i (a j) (e j))),
    f.sum_comp (fun j => log ‖A (a j)‖),hu] at ht
  linarith only [ht,hw']

lemma Bound.mono {n : ℕ} (h : Bound Y m) (hm : 0 < m) (hn : m ≤ n) : Bound Y n := by
  intro a e i hi f hf
  obtain ⟨h₁,h₂⟩ := h hi f hf
  have hh := log_le_log (by positivity : 0 < (m:ℝ)) (Nat.cast_le.mpr hn)
  exact ⟨h₁,by linarith⟩

end LargeProfile.Extended
end

/-
SPDX-License-Identifier: Apache-2.0
Closed real intervals, including the two possible signs of the parameter.
-/
noncomputable section
namespace LargeProfile.Extended
open Real

def signedReal (pos : Bool) (x : ℝ) : ℂ := if pos then (x:ℂ) else -(x:ℂ)

def Band (pos : Bool) (l h m : ℕ) : Prop :=
  ∀ x : ℝ, l ≤ x → x ≤ h → Bound (signedReal pos x) m

def centre (pos : Bool) (l h : ℕ) : DInt :=
  if pos then ⟨↑(l+h),0⟩ else ⟨-↑(l+h),0⟩

variable {pos : Bool} {l h b m : ℕ}

lemma signed_norm (pos : Bool) {x : ℝ} (hx : 0 ≤ x) : ‖signedReal pos x‖ = x := by
  cases pos <;> simp [signedReal,abs_of_nonneg hx]

lemma middle {x : ℝ} (hl : l ≤ x) (hh : x ≤ h) (pos : Bool) :
    ‖2*signedReal pos x-(centre pos l h).val‖ ≤ ((h-l:ℕ):ℝ) := by
  have hu : l ≤ h := by exact_mod_cast hl.trans hh
  have he : |2*x-(l+h)| ≤ (h:ℝ)-l := by rw [abs_le]; constructor <;> linarith
  have hv : (centre pos l h).val = signedReal pos (l+h) := by
    cases pos <;> apply Complex.ext <;> simp [centre,signedReal,DInt.val]
  rw [hv,Nat.cast_sub hu]
  have ha : ‖(2:ℂ)*x-(l+h)‖ ≤ (h:ℝ)-l := by
    simpa only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_add,
      Complex.ofReal_natCast,Complex.ofReal_ofNat,Complex.norm_real,Real.norm_eq_abs] using
      (show ‖((2*x-(l+h):ℝ):ℂ)‖ ≤ (h:ℝ)-l by rw [Complex.norm_real,Real.norm_eq_abs]; exact he)
  cases pos
  · simp only [signedReal,Bool.false_eq_true,ite_false,Complex.ofReal_add,Complex.ofReal_natCast]
    rw [mul_neg,neg_sub_neg,norm_sub_rev]
    exact ha
  simpa [signedReal] using ha

lemma band_of_disks (bs : List Disk)
    (ht : decide (0 < l) && pack 10000000 100000 m (h-l) (centre pos l h) bs = true) :
    Band pos l h m := by
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ht
  intro x hl hh
  have hx := lt_of_lt_of_le (Nat.cast_pos.mpr ht.1) hl
  have hy := norm_pos_iff.mp ((signed_norm pos hx.le).symm ▸ hx : 0 < ‖signedReal pos x‖)
  intro a e i hi f hf
  exact pack_bound hy (by norm_num) (by norm_num) (middle hl hh pos) ht.2 hi f hf

lemma Band.join (h₁ : Band pos l b m) (h₂ : Band pos b h m) : Band pos l h m := by
  intro x hl hh
  rcases le_total x (b:ℝ) with hb|hb
  · exact h₁ x hl hb
  exact h₂ x hb hh

lemma far_bound {Y : ℂ} (h : far Y) : Bound Y 37 := by
  intro a e i hi f _
  constructor
  · intro j
    have he := (neg_le_abs _).trans
      ((Complex.abs_re_le_norm _).trans (disk (f.pt j) h))
    norm_num [Complex.sub_re] at he
    linarith
  have h₁ := Real.log_le_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≤37)
  linarith only [arch_bound hi f h,log_two_gt_d9,h₁]

end LargeProfile.Extended
end
