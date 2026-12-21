import Conjectures.Goldbach.AlreadZetaCompositumC4.Block030
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block023
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block024
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block003
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block020

section FileRieszClockPrime
/-!
SPDX-License-Identifier: Apache-2.0

# 同时用于所有候选的素位

一次选择后保留整个有理素数纤维。先避开判别式，再用对数间距
统一避开所有允许的模数和二的幂。此选择与历史、地址、行指数都无关。
-/

noncomputable section
namespace Goldbach.Arithmetic.Diagonal
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Terminal Terminal.Scale NumberField Finset
open Real (log exp)
open scoped Classical

structure Auxiliary (K : Type) [Field K] [NumberField K] (r : ℕ) (q : Nat.Primes) : Prop where
  rank : 120 ≤ (r:ℝ)
  lower : 2*(r:ℝ)^7 < log q.val
  upper : log q.val ≤ (r:ℝ)^8
  good : ¬ q.val ∣ (discr K).natAbs
  norm : ‖(discr K : ℂ_[q])‖ = 1

variable {K : Type} [Field K] [NumberField K] {r : ℕ} {x : ℝ}

set_option maxHeartbeats 700000 in
theorem auxiliary (F : Clock r x) (hb : log (discr K).natAbs ≤ r) :
    ∃ q : Nat.Primes, Auxiliary K r q := by
  let d : ℕ := 8*r^7
  have hr := F.oneR
  have hd : 6 ≤ d := by
    have h : 1 ≤ r^7 := one_le_pow₀ (Nat.succ_le_of_lt F.pos)
    unfold d
    omega
  have he : (d:ℝ) = 8*(r:ℝ)^7 := by simp [d]
  have hp := le_self_pow₀ hr (by decide : (7:ℕ) ≠ 0)
  have hg : (d:ℝ) ≤ (2:ℝ)^d := by exact_mod_cast d.lt_two_pow_self.le
  have hD : log (discr K).natAbs + log (1:ℕ) + Fintype.card Unit * (0:ℝ) ≤
      (2:ℝ)^d * log 2 := by
    rw [Nat.cast_one,Real.log_one,add_zero,mul_zero,add_zero]
    refine le_trans ?_ (mul_le_mul hg log_half (by norm_num) (by positivity))
    linarith only [hb,hp,he,hr]
  let c : Unit → ℕ := fun _ => 1
  have hc : ∀ j, 1 ≤ c j := fun _ => le_rfl
  have hs : ∀ j, (c j:ℝ) ≤ exp 0 := by simp [c]
  obtain ⟨v,hv⟩ := Warm.available_set K (P := 1) hc hs hd hD
  obtain ⟨hl,hu,ha⟩ := Warm.places_mem K hc hv
  have hn := (Warm.allowed K v.resPrime ha).1
  have hq : ¬ v.resPrime.val ∣ (discr K).natAbs :=
    fun h => ha (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _)
  refine ⟨v.resPrime,F.rank,?_,?_,hq,hn⟩
  · have ht := Real.log_lt_log (by positivity : 0 < ((2^d:ℕ):ℝ)) (Nat.cast_lt.mpr hl)
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at ht
    have hm := mul_le_mul_of_nonneg_left log_half (Nat.cast_nonneg d : (0:ℝ) ≤ d)
    linarith only [ht,hm,he,hp,hr]
  · have ht := Real.log_le_log (Nat.cast_pos.mpr v.resPrime.property.pos) (Nat.cast_le.mpr hu)
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_mul,Nat.cast_ofNat] at ht
    have hm := mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ 2*d)
      (show log 2 ≤ 1 by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
    have hh := Terminal.Scale.grow hr (by decide : 7 < 8) 16 (by linarith only [F.rank])
    linarith only [ht,hm,he,hh]

namespace Auxiliary
variable {q : Nat.Primes} (A : Auxiliary K r q)
include A

theorem fiber : (pPlaces K q.val).Nonempty ∧
    ∀ v ∈ pPlaces K q.val, Auxiliary K r v.resPrime := by
  let _ : Fact q.val.Prime := ⟨q.property⟩
  refine ⟨pPlaces_nonempty K q.val,fun v hv => ?_⟩
  rwa [show v.resPrime = q from Subtype.ext (mem_pPlaces.mp hv)]

theorem covers : exp ((r:ℝ)^7) ≤ q.val := by
  rw [← Real.le_log_iff_exp_le (Nat.cast_pos.mpr q.property.pos)]
  exact (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans A.lower.le

theorem coprime {m : ℕ} [NeZero m] (hm : log m ≤ 2*(r:ℝ)^7) :
    m.Coprime q.val := by
  apply Nat.Coprime.symm
  refine q.property.coprime_iff_not_dvd.mpr fun h => ?_
  have he := Real.log_le_log (Nat.cast_pos.mpr q.property.pos)
    (Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos m) h))
  exact (not_le.mpr A.lower) (he.trans hm)

theorem binary (j : ℕ) : (2^j).Coprime q.val := by
  refine Nat.Coprime.pow_left _ (A.coprime ?_)
  have h : 1 ≤ (r:ℝ) := by linarith only [A.rank]
  rw [Nat.cast_ofNat]
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
    one_le_pow₀ h (n := 7)]

theorem budget {m : ℕ} {W : ℝ} (hm : log m ≤ 2*(r:ℝ)^7)
    (hw : (r:ℝ)^12 ≤ W) {u : ℝ} (hu : u ≤ r) :
    log m + u*log q.val ≤ W := by
  have hr : 1 ≤ (r:ℝ) := by linarith only [A.rank]
  have hp := Real.log_nonneg (show (1:ℝ) ≤ q.val by exact_mod_cast q.property.one_le)
  have h₁ := Terminal.Scale.grow hr (by decide : 7 < 9) 2 (by linarith only [A.rank])
  have h₂ := Terminal.Scale.grow hr (by decide : 9 < 12) 2 (by linarith only [A.rank])
  have he := mul_le_mul hu A.upper hp (Nat.cast_nonneg _)
  rw [← pow_succ'] at he
  exact (add_le_add (hm.trans h₁) he).trans
    ((two_mul _).symm.le.trans (h₂.trans hw))

theorem fits {m : ℕ} {W : ℝ} (hm : log m ≤ 2*(r:ℝ)^7)
    (hw : (r:ℝ)^12 ≤ W) :
    log m ≤ W ∧ ((q.val^r:ℕ):ℝ) ≤ exp (W-log m) := by
  constructor
  · simpa only [zero_mul,add_zero] using A.budget hm hw (Nat.cast_nonneg r)
  · have hq : (0:ℝ) < q.val := Nat.cast_pos.mpr q.property.pos
    rw [Nat.cast_pow,← Real.log_le_iff_le_exp (by positivity),Real.log_pow]
    exact le_sub_iff_add_le'.mpr (A.budget hm hw le_rfl)

end Auxiliary

theorem advance_log {m f t r : ℕ} (hr : 1 ≤ (r:ℝ))
    (h : log m ≤ r) (hf : (f:ℝ)*log m ≤ r) (ht : t ≤ r^6) :
    log (m^(1+t*f):ℕ) ≤ 2*(r:ℝ)^7 := by
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_add,Nat.cast_one,Nat.cast_mul,add_mul,
    one_mul,mul_assoc]
  have he : (t:ℝ) ≤ (r:ℝ)^6 := by exact_mod_cast ht
  have hp := (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg t)).trans
    (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg r))
  rw [← pow_succ] at hp
  exact (add_le_add (h.trans (le_self_pow₀ hr (by decide : (7:ℕ) ≠ 0))) hp).trans_eq
    (two_mul _).symm

end Goldbach.Arithmetic.Diagonal
end

noncomputable section
namespace Goldbach.Arithmetic.Diagonal
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField Finset
open Real (log exp)
open scoped Classical

variable {K B E : Type} [Field K] [NumberField K] [Fintype B] [Fintype E]
  {M : Mixer B} {r n k m f : ℕ} {x C L η W z h : ℝ}

open Terminal.Scale in
/-- 用进位模数实付每一票所需的容量。同一个素位可先于历史和二进指数选定。 -/
theorem fund_rows (F : Resources M K E r n k x C L η W z h)
    [NeZero m] (hm : log m ≤ r) (hf : (f:ℝ)*log m ≤ r) :
    ∃ v : FinPlace K, Auxiliary K r v.resPrime ∧
      (∀ j : ℕ, (2^j).Coprime v.resPrime.val) ∧
      ∀ t ≤ r^6, (powers m f t).Coprime v.resPrime.val ∧
        log (powers m f t) + (2:ℝ)^n * log v.resPrime.val ≤ W ∧
        ∀ s : ℕ,
          let R := W + Terminal.excessWidth M (Fin s) z C L n k
          log (powers m f t) ≤ R ∧
            ((v.resPrime.val^r:ℕ):ℝ) ≤ exp (R-log (powers m f t)) := by
  obtain ⟨q,A⟩ := auxiliary F.time F.bad
  obtain ⟨⟨v,hv⟩,H⟩ := A.fiber
  have V := H v hv
  refine ⟨v,V,V.binary,fun t ht => ?_⟩
  have hb : log (powers m f t) ≤ 2*(r:ℝ)^7 := advance_log F.time.oneR hm hf ht
  refine ⟨V.coprime hb,V.budget hb F.lo F.mult,fun s => ?_⟩
  exact V.fits hb (F.lo.trans (le_add_of_nonneg_right
    (Terminal.positive_width M F.c0 F.l0 F.z0)))

end Goldbach.Arithmetic.Diagonal
end
end FileRieszClockPrime

section FileGBField
/-!
# 有限域树的共同平坦温度试验

在每个内部节点接入一个独立字母及其差分。保留全部差分为共同背景。
净增量对相邻两层满足单向递推。字母的长度等于有效最高次加一。
-/

noncomputable section
namespace Goldbach.Arithmetic.Slice
open OAI.NumberTheory.Beal ProbeCalculus Cone Filter Finset
open Real (log)
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} (L : Series u)
variable {X G : Type} [Finite X] [Nonempty X] [Finite G] [AddCommGroup G]
variable {A : Env X} (C : Cut) {d e : ℝ} (f : X → G)
variable (R : Read L (fun _ => A))

def attach (d : ℝ) (R : Read L (fun _ => A)) :=
  R.left (fun _ => Env.atom C.J G) ⊔ link L C A d f

theorem total (hf : A.Typed C.I f) (he : e ≤ d) :
    attach L C f d R ⊔ Read.tap (up e) (fun _ => Prod.snd) =
      attach L C f d (R ⊔ cut L C A e f) := by
  refine Read.ext fun W z hz => ?_
  simp only [attach,World.sees_sup,World.sees_left,World.sees_tap,hz,true_and]
  constructor
  · rintro ⟨⟨hr,hl⟩,hy⟩
    exact ⟨⟨hr,(compatible L C f hf hl he).mpr hy⟩,hl⟩
  · rintro ⟨⟨hr,hy⟩,hl⟩
    exact ⟨⟨hr,hl⟩,(compatible L C f hf hl he).mp hy⟩

theorem increment (hf : A.Typed C.I f) (hd : 0 ≤ d) (he : e ≤ d) :
    (attach L C f d R ⊔ Read.tap (up e) (fun _ => Prod.snd)).cost -
      (attach L C f d R).cost =
      (R ⊔ cut L C A e f).cost - R.cost := by
  rw [total L C f R hf he,attach,attach,exact_cost L C f hf hd,exact_cost L C f hf hd,add_sub_add_right_eq_sub]

theorem full {W : World L} {z : W.Val (fun _ => X × G)}
    (hf : A.Typed C.I f) (he : e ≤ d) (hl : W.Sees (link L C A d f) z)
    (ht : W.At (up e) (fun i w => (z i w).1)) :
    W.At (up e) z := by
  have ha := (World.assigns_prod.mp hl.assigns).1
  have hy : W.At (up e) (fun i w => (z i w).2) := by
    apply (compatible L C f hf hl he).mp
    rw [reduce L C f hf,and_iff_right ha]
    have h : W.Has (Probe.tap (up e) : Probe L C.I _) (fun i w => f (z i w).1) :=
      World.has_tap.mpr ⟨ha.typed (.of_forall fun _ => hf),ht.map fun _ => f⟩
    rw [← Probe.focus_tap _ C.le] at h
    exact h.change_focus C.le (ha.zero.map fun _ => f)
  exact ht.map₂ hy (fun _ => Prod.mk)

theorem move {W : World L} {z : W.Val (fun _ => X × G)} (hf : A.Typed C.I f)
    (hl : W.Sees (link L C A (e+d) f) z) (ht : W.At (up e) z) :
    (W.shift (-up e)).Sees (link L C A d f) z := by
  have ha : (W.shift (-up e)).Assigns (fun _ => A.prod (Env.atom C.J G)) z := by
    rw [World.assigns_shift_iff hl.assigns,neg_neg]
    exact ht
  refine (evaluate _ _ _ hf).mpr ⟨ha,?_⟩
  have hm := (evaluate L C f hf).mp hl
  have ht' := (World.has_shift (a := -up e)).mpr hm.2
  unfold mask at ht'
  rw [Probe.shift_mask _ _ _ C.le,up_add,add_comm (up e),add_neg_cancel_right] at ht'
  exact ht'.change_focus C.le (ha.zero.map fun _ z => f z.1-z.2)

end Goldbach.Arithmetic.Slice
end

noncomputable section
namespace Goldbach.Arithmetic.Joint
open OAI.NumberTheory.Beal ProbeCalculus Cone Filter Finset
open Real (log)
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} (L : Series u)
variable {I : Type} [Fintype I] (F : I → Type) [∀ p, Field (F p)] [∀ p, Finite (F p)]
variable (n : I → ℕ) {J : Sector} {g : Angle} {h H : ℝ}

def depth (n : I → ℕ) : ℕ → I → ℕ
  | 0 => n
  | m+1 => next (depth n m)

theorem depth_pos (hn : ∀ p, 0 < n p) (m : ℕ) (p) : 0 < depth n m p := by
  induction m with
  | zero => exact hn p
  | succ m ih => rw [depth,next]; omega

theorem degree (hn : ∀ p, 0 < n p) (m : ℕ) (p) :
    depth n m p + 2^m = Gradient.Step.count (n p) m + 1 := by
  induction m with
  | zero => simp [depth,Gradient.Step.count]
  | succ m ih =>
    have hp := depth_pos n hn m p
    rw [depth,next,Gradient.Step.count_next,pow_succ]
    omega

theorem room (hn : ∀ p, 0 < n p) (m : ℕ) (p) :
    depth n m p ≤ Gradient.Step.count (n p) m := by
  have he := degree n hn m p
  have : 0 < 2^m := by positivity
  omega

abbrev Level (n : I → ℕ) := ∀ p, Fin (n p) → ℝ

def trace {X : Type} [Finite X] [Nonempty X] (A : Env X)
    (t : Level n) (x : X → Word F n) : Read L (fun _ => A) :=
  univ.sup fun p => univ.sup fun k => Read.tap (up (t p k)) (fun _ z => x z p k)

variable {F n}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {W : World L} {z : W.Val (fun _ => X)}

theorem observe (t : Level n) (x : X → Word F n) (hz : W.Assigns (fun _ => A) z) :
    W.Sees (trace L F n A t x) z ↔
      ∀ p k, W.At (up (t p k)) (fun i w => x (z i w) p k) := by
  simp only [trace,World.sees_finset_sup,World.sees_tap,mem_univ,forall_true_left,hz,true_and]

def constLevel (n : I → ℕ) (h : ℝ) : Level n := fun _ _ => h

theorem flat (h : ℝ) (x : X → Word F n) :
    trace L F n A (constLevel n h) x = Read.tap (up h) (fun _ => x) := by
  refine Read.ext fun W z hz => ?_
  rw [observe L _ _ hz,World.sees_tap,and_iff_right hz]
  have hu := World.at_pi (W := W) (a := up h)
    (X := fun p : I => fun _ : ι => Fin (n p) → F p)
    (x := fun i w => x (z i w))
  rw [hu]
  refine forall_congr' fun p => ?_
  exact (World.at_pi (W := W) (a := up h)
    (X := fun _ : Fin (n p) => fun _ : ι => F p)
    (x := fun i w => x (z i w) p)).symm

theorem midpoint {a b c : ℝ} (he : a+b=2*c) :
    up c = (1-(1/2:ℝ)) • up a + (1/2:ℝ) • up b := by
  rw [← up_mul,← up_mul,← up_add]
  congr 1
  linarith

theorem mix_trace (x : X → Word F n) {a b c : Level n}
    (he : ∀ p k, a p k+b p k=2*c p k) :
    Read.Interp (1/2) (A := fun _ => A) (trace L F n A a x)
      (trace L F n A b x) (trace L F n A c x) :=
  Read.interp_finset_sup fun p _ => Read.interp_finset_sup fun k _ =>
    Read.interp_tap _ (midpoint (he p k))

variable (F n)

structure TreeData (k : I → ℕ) (J : Sector) where
  X : Type
  [fin : Finite X]
  [ne : Nonempty X]
  env : Env X
  out : X → Word F k
  typed : env.Typed J out
  prior : ℝ → Level n → Read L (fun _ => env)

instance {k : I → ℕ} (P : TreeData L F n k J) : Finite P.X := P.fin
instance {k : I → ℕ} (P : TreeData L F n k J) : Nonempty P.X := P.ne

variable {L F n} {k : I → ℕ}
variable (P : TreeData L F n k g.left) (Q : TreeData L F n k g.right)

namespace TreeData

def both (a : Level n) (H : ℝ) :=
  (P.prior H a).left (fun _ => Q.env) ⊔ (Q.prior H a).right (fun _ => P.env)

def result (z : P.X × Q.X) : Word F (next k) := product F k (P.out z.1) (Q.out z.2)

theorem typed_result : (P.env.prod Q.env).Typed g.all (result P Q) := by
  intro x y h
  exact congrArg₂ (product F k) (P.typed.mono g.left_le h.1) (Q.typed.mono g.right_le h.2)

abbrev linkEnv := (P.env.prod Q.env).prod (Env.atom g.mid (Word F (next k)))

abbrev combine : TreeData L F n (next k) g.mid where
  X := (P.X × Q.X) × Word F (next k)
  env := linkEnv P Q
  out := Prod.snd
  typed := fun _ _ h => h.2 le_rfl
  prior H a := Slice.attach L g.cut (result P Q) H (both P Q a H)

theorem cost_combine (hH : 0 ≤ H) (a : Level n) :
    ((combine P Q).prior H a).cost = (P.prior H a).cost + (Q.prior H a).cost +
      Asymptotic.const u (g.mid.mass*H*log (Nat.card (Word F (next k)))) := by
  change (Slice.attach L g.cut (result P Q) H (both P Q a H)).cost = _
  rw [Slice.attach,Slice.exact_cost L g.cut _ (typed_result P Q) hH,both,Read.cost_prod]
  rfl

end TreeData
end Goldbach.Arithmetic.Joint
end

noncomputable section
namespace Goldbach.Arithmetic.Joint
open OAI.NumberTheory.Beal ProbeCalculus Cone Filter Finset
open Real (log)
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {H h η : ℝ}
variable {I : Type} [Fintype I] {F : I → Type} [∀ p, Field (F p)] [∀ p, Finite (F p)]
variable {k n : I → ℕ} {J : Sector} {g : Angle}

namespace TreeData
variable (P : TreeData L F n k g.left) (Q : TreeData L F n k g.right)
variable (D : TreeData L F n k J)

def value (a : Level n) (H h : ℝ) :=
  (D.prior H a ⊔ Read.tap (up h) (fun _ => D.out)).cost - (D.prior H a).cost

theorem both_tap (a : Level n) (H h : ℝ) :
    both P Q a H ⊔ Read.tap (up h) (fun _ z => (P.out z.1,Q.out z.2)) =
      (P.prior H a ⊔ Read.tap (up h) (fun _ => P.out)).left (fun _ => Q.env) ⊔
      (Q.prior H a ⊔ Read.tap (up h) (fun _ => Q.out)).right (fun _ => P.env) := by
  refine Read.ext fun W z hz => ?_
  have hp := World.assigns_prod.mp hz
  simp only [both,World.sees_sup,World.sees_left,World.sees_right,World.sees_tap,hz,hp.1,hp.2,
    true_and]
  constructor
  · rintro ⟨⟨hx,hy⟩,h⟩
    exact ⟨⟨hx,h.map fun _ => Prod.fst⟩,⟨hy,h.map fun _ => Prod.snd⟩⟩
  · rintro ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩
    exact ⟨⟨hx,hy⟩,hx'.map₂ hy' fun _ => Prod.mk⟩

theorem both_value (a : Level n) (H h : ℝ) :
    (both P Q a H ⊔ Read.tap (up h) (fun _ z => (P.out z.1,Q.out z.2))).cost -
      (both P Q a H).cost = P.value a H h + Q.value a H h := by
  rw [both_tap,both,Read.cost_prod,Read.cost_prod,value,value]
  abel

set_option maxHeartbeats 700000 in
theorem pass (a : Level n) (sat : Segre.Saturated L) (hh : 0 ≤ h) (hh' : h ≤ H) :
    P.value a H (3*h) + Q.value a H (3*h) +
      Asymptotic.const u ((∑ p, earn F k g h p) - ∑ p, pay F k g h p) ≤
      (combine P Q).value a H h := by
  have he := bundle L F k g h (A := P.env.prod Q.env) (fun z => P.out z.1) (fun z => Q.out z.2)
    (P.typed.comp Env.local_fst) (Q.typed.comp Env.local_snd) hh sat (both P Q a H)
  rw [← both_value,map_sub]
  change _ ≤ (Slice.attach L g.cut (result P Q) H (both P Q a H) ⊔
    Read.tap (up h) (fun _ => Prod.snd)).cost -
      (Slice.attach L g.cut (result P Q) H (both P Q a H)).cost
  rw [Slice.increment L g.cut _ (both P Q a H) (typed_result P Q) (hh.trans hh') hh']
  rw [le_sub_iff_add_le]
  refine le_trans (le_of_eq ?_) (sub_le_iff_le_add.mpr he)
  abel

end TreeData

variable (L F n)

abbrev plant (J : Sector) : TreeData L F n n J where
  X := Word F n
  env := Env.atom J _
  out := id
  typed := Env.typed_atom
  prior _ a := trace L F n _ a id

def make : ∀ {d J}, Fan.Tree η d J → TreeData L F n (depth n d) J
  | 0, J, .leaf _ => plant L F n J
  | _+1, _, .join _ _ x y => TreeData.combine (make x) (make y)

def amount (η : ℝ) (h : ℝ) (k : I → ℕ) :=
  (∑ p, h*log (Nat.card (F p))*(2*(k p:ℝ)*(1-10*η)-√(2*(k p:ℝ)))) -
    ∑ p, 3*h*log (Nat.card (F p))*(2*(k p:ℝ))

def score (η : ℝ) : ℕ → ℝ → ℝ
  | 0,h => h*log (Nat.card (Word F n))
  | d+1,h => 2*score η d (3*h) + amount F η h (depth n d)

theorem scale (h : ℝ) :
    g.ω * amount F g.η h k = (∑ p, earn F k g h p) - ∑ p, pay F k g h p := by
  unfold amount earn pay
  rw [mul_sub,mul_sum,mul_sum]
  exact congrArg₂ (· - ·) (Finset.sum_congr rfl fun _ _ => by ring)
    (Finset.sum_congr rfl fun _ _ => by ring)

theorem planar {d : ℕ} (T : Fan.Tree η d J) (sat : Segre.Saturated L) (hh : 0 ≤ h)
    (hH : 3^d*h ≤ H) :
    Asymptotic.const u (J.mass * score F n η d h) ≤
      (make L F n T).value (constLevel n 0) H h := by
  induction T generalizing h with
  | @leaf J _ =>
    change _ ≤ (trace L F n _ (constLevel n 0) id ⊔
      (Read.tap (up h) (fun _ => id) : Read L (fun _ => Env.atom J (Word F n)))).cost -
      (trace L F n (Env.atom J _) (constLevel n 0) id).cost
    rw [flat,up_zero,Read.tap_zero,bot_sup_eq,Read.cost_bot,sub_zero,
      Read.cost_tap_id_atom_up hh,score,mul_assoc]
  | @join d a he x y ix iy =>
    have hH' : 3^d*(3*h) ≤ H := by rwa [← mul_assoc,← pow_succ]
    have hx := ix (h := 3*h) (by positivity) hH'
    have hy := iy (h := 3*h) (by positivity) hH'
    have hi : h ≤ H := (le_mul_of_one_le_left hh (one_le_pow₀ (by norm_num))).trans hH
    rw [make]
    refine le_trans ?_ (TreeData.pass _ _ _ sat hh hi)
    rw [a.mass_left] at hx
    rw [a.mass_right] at hy
    rw [score,a.mass_mid,mul_add,mul_left_comm _ 2,two_mul,map_add,map_add]
    refine add_le_add (add_le_add hx hy) ?_
    rw [← he,scale]

end Goldbach.Arithmetic.Joint
end

noncomputable section
namespace Goldbach.Arithmetic.Slice
open OAI.NumberTheory.Beal ProbeCalculus Cone Filter Finset
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} (L : Series u)
variable {X G : Type} [Finite X] [Nonempty X] [Finite G] [AddCommGroup G]
variable {A : Env X} (C : Cut) {d e : ℝ} (f : X → G)

theorem back {W : World L} {z : W.Val (fun _ => X × G)} (hf : A.Typed C.I f)
    (ha : W.Assigns (fun _ => A.prod (Env.atom C.J G)) z)
    (hl : (W.shift (-up e)).Sees (link L C A d f) z) :
    W.Sees (link L C A (e+d) f) z := by
  refine (evaluate _ _ _ hf).mpr ⟨ha,?_⟩
  have hm := (evaluate L C f hf).mp hl
  have ht' := (World.has_shift (a := up e)).mpr hm.2
  unfold mask at ht' ⊢
  rw [Probe.shift_mask _ _ _ C.le,World.shift_shift,neg_add_cancel,World.shift_zero,add_comm (up d),← up_add] at ht'
  exact ht'.change_focus C.le (ha.zero.map fun _ z => f z.1-z.2)

end Goldbach.Arithmetic.Slice
end

noncomputable section
namespace Goldbach.Arithmetic.Joint
open OAI.NumberTheory.Beal ProbeCalculus Cone Filter Finset
open Real (log)
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {H h η : ℝ}
variable {I : Type} [Fintype I] {F : I → Type} [∀ p, Field (F p)] [∀ p, Finite (F p)]
variable {k n : I → ℕ} {J : Sector} {g : Angle}

namespace TreeData
variable (P : TreeData L F n k g.left) (Q : TreeData L F n k g.right)
variable (D : TreeData L F n k J)

def Shifted : Prop := ∀ c H : ℝ, 0 ≤ c → 0 ≤ H →
  D.prior (c+H) (constLevel n c) = (D.prior H (constLevel n 0)).raise c

theorem attuned {W : World L}
    {z : W.Val (fun _ => (P.X × Q.X) × Word F (next k))} (a : Level n) :
    W.Sees ((combine P Q).prior H a) z ↔
      W.Sees (P.prior H a) (fun i w => (z i w).1.1) ∧
      W.Sees (Q.prior H a) (fun i w => (z i w).1.2) ∧
      W.Sees (Slice.link L g.cut (P.env.prod Q.env) H (result P Q)) z := by
  change W.Sees (Slice.attach L g.cut (result P Q) H (both P Q a H)) z ↔ _
  rw [Slice.attach,World.sees_sup,World.sees_left,both,World.sees_sup,World.sees_left,
    World.sees_right]
  exact ⟨fun ⟨⟨_,⟨_,h⟩,_,k⟩,l⟩ => ⟨h,k,l⟩,fun ⟨h,k,l⟩ =>
    let ha := (World.assigns_prod.mp l.assigns).1
    ⟨⟨l.assigns,⟨ha,h⟩,ha,k⟩,l⟩⟩

theorem shifted_combine (hp : P.Shifted) (hq : Q.Shifted) : (combine P Q).Shifted := by
  intro c H hc hH
  refine Read.ext fun W z hz => ?_
  rw [attuned,World.sees_raise hc,attuned,hp _ _ hc hH,hq _ _ hc hH,
    World.sees_raise hc,World.sees_raise hc]
  have ha := World.assigns_prod.mp (World.assigns_prod.mp hz).1
  constructor
  · rintro ⟨h,k,l⟩
    have hu := (World.assigns_shift_iff ha.1).mp h.assigns
    have hv := (World.assigns_shift_iff ha.2).mp k.assigns
    rw [neg_neg] at hu hv
    have he := Slice.full L g.cut _ (typed_result P Q) (le_add_of_nonneg_right hH) l
      (hu.map₂ hv fun _ => Prod.mk)
    exact ⟨h,k,Slice.move L g.cut _ (typed_result P Q) l he⟩
  · rintro ⟨h,k,l⟩
    exact ⟨h,k,Slice.back L g.cut _ (typed_result P Q) hz l⟩

theorem shifted_value (hd : D.Shifted) {c : ℝ} (hc : 0 ≤ c) (hH : 0 ≤ H) :
    D.value (constLevel n c) (c+H) (c+h) = D.value (constLevel n 0) H h := by
  have he :
      D.prior (c+H) (constLevel n c) ⊔ Read.tap (up (c+h)) (fun _ => D.out) =
      (D.prior H (constLevel n 0) ⊔ Read.tap (up h) (fun _ => D.out)).raise c := by
    refine Read.ext fun W z hz => ?_
    rw [hd _ _ hc hH,World.sees_sup,World.sees_raise hc,World.sees_tap,and_iff_right hz,
      World.sees_raise hc,World.sees_sup,World.sees_tap,World.shift_at,sub_neg_eq_add,add_comm (up h),← up_add]
    exact and_congr_right fun ha => (and_iff_right ha.assigns).symm
  rw [value,he,hd c H hc hH,Read.cost_raise_sub _ _ hc]
  rfl

end TreeData

variable (L F n)

theorem shifted {d : ℕ} (T : Fan.Tree η d J) : (make L F n T).Shifted := by
  induction T with
  | @leaf J _ =>
    intro c H hc hH
    change trace L F n (Env.atom J _) (constLevel n c) id =
      (trace L F n (Env.atom J _) (constLevel n 0) id).raise c
    rw [flat,flat,up_zero,Read.tap_zero,Read.raise_bot hc]
  | join a he x y ix iy =>
    rw [make]
    exact TreeData.shifted_combine _ _ ix iy

end Goldbach.Arithmetic.Joint
end

/-!
# 反序与平移

Every edge keeps just the effective degree plus one. This makes all
coefficient reversals commute with multiplication.
The scalar reversal argument is adapted from OpenAI/math
d8a83e95f2784780115951f4e26343f0de305676, Width/Gradient.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
namespace Goldbach.Arithmetic.Joint
open OAI.NumberTheory.Beal ProbeCalculus Cone Filter Finset
open Real (log)
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {H h η : ℝ}
variable {I : Type} [Fintype I] (F : I → Type) [∀ p, Field (F p)] [∀ p, Finite (F p)]
variable (k : I → ℕ) {J : Sector} {g : Angle}

def mirror : Word F k ≃+ Word F k where
  toFun x p i := x p i.rev
  invFun x p i := x p i.rev
  left_inv x := funext fun p => funext fun i => by simp
  right_inv x := funext fun p => funext fun i => by simp
  map_add' _ _ := rfl

theorem mirror_twice (x : Word F k) : mirror F k (mirror F k x) = x :=
  (mirror F k).symm_apply_apply x

theorem mirror_product (x y : Word F k) :
    product F k (mirror F k x) (mirror F k y) = mirror F (next k) (product F k x y) := by
  funext p i
  exact Width.coeff_rev (pair F k x y p) i

variable {F k} {n : I → ℕ}

def flip (a : Level n) : Level n := fun p i => a p i.rev

namespace TreeData
variable (P : TreeData L F n k g.left) (Q : TreeData L F n k g.right)
variable (D : TreeData L F n k J)

structure Reversal where
  e : D.X ≃ D.X
  iso : D.env.IsIso D.env e
  out : ∀ z, D.out (e z) = mirror F k (D.out z)
  take : ∀ (H : ℝ) (a : Level n) (W : World L) (z : W.Val (fun _ => D.X)),
    W.Assigns (fun _ => D.env) z →
    W.Sees (D.prior H a) (fun i w => e (z i w)) → W.Sees (D.prior H (flip a)) z

def test (H : ℝ) (a : Level n) (b : Level k) := D.prior H a ⊔ trace L F k D.env b D.out

theorem backwards (r : D.Reversal) (H : ℝ) (a : Level n) (b : Level k) :
    (D.test H (flip a) (flip b)).cost ≤ (D.test H a b).cost := by
  refine le_trans (Read.cost_mono ?_)
    (Read.cost_comap (.of_forall fun _ => r.iso) (D.test H a b)).le
  refine Read.le_iff.mpr fun W z hz => ?_
  obtain ⟨ha,ht⟩ := (World.sees_comap (.of_forall fun _ => r.iso.local)).mp hz
  obtain ⟨hp,hq⟩ := World.sees_sup.mp ht
  refine World.sees_sup.mpr ⟨r.take H a W z ha hp,(observe L _ _ ha).mpr ?_⟩
  intro p j
  have hv := (observe L _ _ hp.assigns).mp hq p j.rev
  simpa only [r.out,mirror,AddEquiv.coe_mk,Equiv.coe_fn_mk,Fin.rev_rev,flip] using hv

def combineRev (r : P.Reversal) (s : Q.Reversal) : (combine P Q).Reversal where
  e := (r.e.prodCongr s.e).prodCongr (mirror F (next k)).toEquiv
  iso I x y :=
    ⟨fun h => ⟨⟨(r.iso I _ _).mp h.1.1,(s.iso I _ _).mp h.1.2⟩,
        fun hz => congrArg (mirror F (next k)) (h.2 hz)⟩,
      fun h => ⟨⟨(r.iso I _ _).mpr h.1.1,(s.iso I _ _).mpr h.1.2⟩,
        fun hz => (mirror F (next k)).injective (h.2 hz)⟩⟩
  out _ := rfl
  take H a W z ha ht := by
    have hl := World.assigns_prod.mp (World.assigns_prod.mp ha).1
    obtain ⟨hx,hy,hv⟩ := (attuned P Q _).mp ht
    refine (attuned P Q _).mpr ⟨r.take H a W _ hl.1 hx,s.take H a W _ hl.2 hy,?_⟩
    have hu := ((Slice.evaluate L g.cut _ (typed_result P Q)).mp hv).2
    have hw := hu.mask_map g.mid_le (fun _ => (mirror F (next k)).toAddMonoidHom)
    refine (Slice.evaluate L g.cut _ (typed_result P Q)).mpr
      ⟨ha,hw.congr (.of_forall fun i => funext fun w => ?_)⟩
    change mirror F (next k)
      (product F k (P.out (r.e (z i w).1.1)) (Q.out (s.e (z i w).1.2)) -
        mirror F (next k) (z i w).2) = _
    rw [r.out,s.out,mirror_product,← map_sub,mirror_twice]
    rfl

def Mid : Prop := ∀ (H : ℝ) (a b c : Level n), (∀ p i, a p i+b p i = 2*c p i) →
    Read.Interp (1/2) (D.prior H a) (D.prior H b) (D.prior H c)

theorem combine_mid (hp : P.Mid) (hq : Q.Mid) : (combine P Q).Mid := by
  intro H a b c he
  have hm := ((hp H a b c he).comap (.of_forall fun _ =>
      Env.local_fst (A := P.env) (B := Q.env))).sup
    ((hq H a b c he).comap (.of_forall fun _ =>
      Env.local_snd (A := P.env) (B := Q.env)))
  exact (hm.comap (.of_forall fun _ => Env.local_fst (B := Env.atom g.mid
    (Word F (next k))))).sup (Read.interp_refl _ (Slice.link L g.cut
      (P.env.prod Q.env) H (result P Q)))

theorem center (hm : D.Mid) (r : D.Reversal) (H c h : ℝ) (a : Level n) (b : Level k)
    (ha : ∀ p i, a p i + a p i.rev = 2*c)
    (hb : ∀ p i, b p i + b p i.rev = 2*(c+h)) :
    (D.test H (constLevel n c) (constLevel k (c+h))).cost ≤ (D.test H a b).cost := by
  have hi : Read.Interp (1/2) (D.test H a b) (D.test H (flip a) (flip b))
      (D.test H (constLevel n c) (constLevel k (c+h))) :=
    (hm H a (flip a) _ ha).sup (mix_trace L D.out hb)
  refine (hi.cost ⟨by norm_num,by norm_num⟩).trans ?_
  refine (add_le_add le_rfl (smul_le_smul_of_nonneg_left (backwards D r H a b)
    (by norm_num : 0 ≤ (1:ℝ)/2))).trans ?_
  rw [← add_smul,sub_add_cancel,one_smul]

end TreeData

variable (L F n)

def reversal : ∀ {d J} (T : Fan.Tree η d J), (make L F n T).Reversal
  | 0,J,.leaf _ => {
    e := (mirror F n).toEquiv
    iso := fun _ _ _ =>
      ⟨fun h hi => congrArg (mirror F n) (h hi),fun h hi => (mirror F n).injective (h hi)⟩
    out := fun _ => rfl
    take := by
      intro H a W z hz ht
      refine (observe L _ _ hz).mpr fun p j => ?_
      have hv := (observe L _ _ ht.assigns).mp ht p j.rev
      change W.At (up (a p j.rev)) (fun i w => z i w p j.rev.rev) at hv
      rw [Fin.rev_rev] at hv
      exact hv }
  | _+1,_,.join _ _ x y => TreeData.combineRev _ _ (reversal x) (reversal y)

theorem mid {d : ℕ} (T : Fan.Tree η d J) : (make L F n T).Mid := by
  induction T with
  | leaf => exact fun _ _ _ _ he => mix_trace L id he
  | join a he x y ix iy =>
    rw [make]
    exact TreeData.combine_mid _ _ ix iy

theorem val_le {d : ℕ} (T : Fan.Tree η d J) (sat : Segre.Saturated L)
    (c : ℝ) (hc : 0 ≤ c) (hh : 0 ≤ h) (hH : c+3^d*h ≤ H)
    (a : Level n) (b : Level (depth n d)) (ha : ∀ p i, a p i + a p i.rev = 2*c)
    (hb : ∀ p i, b p i + b p i.rev = 2*(c+h)) :
    Asymptotic.const u (J.mass * score F n η d h) ≤
      ((make L F n T).test H a b).cost -
        ((make L F n T).prior H (constLevel n c)).cost := by
  have ht : 3^d*h ≤ H-c := by linarith
  have hh' := (show 0 ≤ (3:ℝ)^d*h by positivity).trans ht
  have hx := planar L F n T sat hh ht
  have hu := TreeData.shifted_value (h := h) _ (shifted L F n T) hc hh'
  rw [show c+(H-c)=H by ring] at hu
  rw [← hu] at hx
  refine hx.trans ?_
  have he := TreeData.center _ (mid L F n T) (reversal L F n T) H c h a b ha hb
  rw [TreeData.test,flat] at he
  exact sub_le_sub he le_rfl

end Goldbach.Arithmetic.Joint
end
end FileGBField

section FileGBHeat
/-!
# 补零卷积和同一背景下的两次升温

反序作用在真实次数范围。完整长度中的其余位置补零，
照样在整值读数中逐位保留，不忽略任何最高位进位。
-/

noncomputable section
namespace Goldbach.Arithmetic.Joint
open OAI.NumberTheory.Beal ProbeCalculus Cone Filter Finset
open Goldbach.Arithmetic.Gradient Gradient.Step
open scoped Classical

variable {B k : ℕ} {F : Type} [Field F]

def extend (B : ℕ) (x : Fin k → F) (i : Fin B) : F :=
  if h : i.val < k then x ⟨i.val,h⟩ else 0

def pick {I : Type} (F : I → Type) [∀ p, Field (F p)] (n : I → ℕ)
    (p : I) (i : Fin B) : Word F n →+ F p where
  toFun x := extend B (x p) i
  map_zero' := by simp [extend]
  map_add' _ _ := by unfold extend; split <;> simp

theorem scale_sum {Y : Type} [AddCommMonoid Y] (h : k ≤ B)
    (f : Fin k → Y) (g : Fin B → Y) (hz : ∀ i : Fin B, k ≤ i.val → g i = 0)
    (hm : ∀ i, f i = g (i.castLE h)) :
    ∑ i, f i = ∑ i, g i := by
  refine Fintype.sum_of_injective (Fin.castLE h) (fun i j he => Fin.ext (congrArg (@Fin.val B) he))
    f g ?_ hm
  intro i hi
  refine hz i (le_of_not_gt fun hh => hi ?_)
  exact ⟨⟨i.val,hh⟩,rfl⟩

theorem convolution (h : k ≤ B) (x y : Fin k → F) (r : Fin B) :
    Tape.field (extend B x) (extend B y) r =
      ∑ i : Fin k, ∑ j : Fin k,
        if i.val+j.val=r.val then x i*y j else 0 := by
  symm
  unfold Tape.field
  refine scale_sum h _ _ ?_ ?_
  · intro i hi
    simp [Tape.term,extend,not_lt.mpr hi]
  · intro i
    refine scale_sum h _ _ (fun j hj => ?_) (fun j => ?_)
    · simp [Tape.term,extend,not_lt.mpr hj]
    · simp [Tape.term,extend]

variable {I : Type} [Fintype I] {E : I → Type} [∀ p, Field (E p)] [∀ p, Finite (E p)]
variable {n : I → ℕ} {p : I}

theorem roll (x y : Word E n) (hp : n p ≤ B) (r : Fin B) :
    Tape.field (extend B (x p)) (extend B (y p)) r = extend B (product E n x y p) r := by
  rw [convolution hp,extend]
  split
  · rfl
  · rename_i hr
    rw [next] at hr
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    exact if_neg (by omega)

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {R : Type} [AddCommGroup R] {D : Fin B → Type}
variable [∀ i, Finite (D i)] [∀ i, AddCommGroup (D i)] {T : Tape R (E p) D}
variable {m : ℕ} {s : Step} {a : ℝ}
variable {x y o : W.Val (fun _ => R)} {z w : W.Val (fun _ => Word E (depth n m))}
variable {q : W.Val (fun _ => Word E (next (depth n m)))}

def pad (B : ℕ) (p : I) (z : W.Val (fun _ => Word E n)) :
    W.Val (fun _ => Fin B → E p) := fun i r => extend B (z i r p)

theorem join (hn : ∀ p, 0 < n p) (hs : count (n p) (m+1) ≤ s.K)
    (hb : count (n p) (m+1) ≤ B) (he : g.η = s.η) (ha : 2*s.z ≤ a)
    (u₁ : T.Good W g.left s (n p) m x (pad B p z))
    (u₂ : T.Good W g.right s (n p) m y (pad B p w))
    (ho : W.Typed g.mid o) (hq : W.Typed g.mid q)
    (hr : ∀ k, W.Has (Tape.view L g (D k) a) (fun i b =>
      T.proj k (T.mul (x i b) (y i b)) - T.proj k (o i b)))
    (hf : W.Has (Tape.view L g _ a) (fun i b => product E (depth n m) (z i b) (w i b) - q i b)) :
    T.Good W g.mid s (n p) (m+1) o (pad B p q) := by
  refine Tape.join u₁ u₂ he (hn p) hs ha ho (hq.map (fun _ v => extend B (v p))) hr ?_
  intro k
  have hb' : depth n m p ≤ B := by
    rw [count_next] at hb
    exact (room n hn m p).trans (by omega)
  have ht := hf.mask_map g.mid_le (fun _ => pick E (next (depth n m)) p k)
  refine ht.congr (.of_forall fun i => funext fun b => ?_)
  rw [map_sub]
  exact congrArg (· - _) (roll (z i b) (w i b) hb' k).symm

end Goldbach.Arithmetic.Joint
end

noncomputable section
namespace Goldbach.Arithmetic.Gradient
open OAI.NumberTheory.Beal ProbeCalculus Cone Filter Finset
open Step
open scoped Classical

namespace Step
variable (s : Step) {n m i : ℕ}

def double : Step := {s with z := 2*s.z, scale := mul_nonneg (by norm_num) s.scale}

theorem double_heat (n m i : ℕ) : s.double.heat n m i = 2*s.heat n m i := by
  rw [heat,heat,mul_max_of_nonneg _ _ (by norm_num : (0:ℝ)≤2),mul_zero]
  congr 1
  change ((1-s.η)^m * (2*s.z)) * _ = 2*((1-s.η)^m * s.z * _)
  ring

def demand (n m i : ℕ) (h : ℝ) := s.z*(1-i/(count n m:ℝ))+h

theorem leaf_level (hn : 0 < n) (i : Fin n) : s.demand n 0 i 0 = s.heat n 0 i := by
  rw [s.within hn (show i.val < count n 0 by simpa [count] using i.isLt)]
  simp [raw,slope,demand]

theorem heat_upper (n m i : ℕ) (h t : ℝ)
    (he : h + (1-(1-s.η)^m)*s.z ≤ t) :
    s.demand n m i h ≤ s.heat n m i + t := by
  have hp : (1-s.η)^m ≤ 1 :=
    pow_le_one₀ (by linarith [s.small]) (by linarith [s.pos])
  have hb : 0 ≤ (1-(1-s.η)^m)*s.z*((i:ℝ)/count n m) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hp) s.scale) (by positivity)
  refine le_trans ?_ (add_le_add (le_max_right _ _) le_rfl)
  unfold demand raw slope
  linarith

end Step

namespace Tape
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {R F : Type} [AddCommGroup R] [Field F] [Finite F] {B : ℕ}
variable {D : Fin B → Type} [∀ j, AddCommGroup (D j)] {T : Tape R F D}
variable {s : Step} {n m : ℕ} {J : Sector}
variable {x : W.Val (fun _ => R)} {z : W.Val (fun _ => Fin B → F)}

theorem Good.ambient (h : T.Good W J s n m x z) (i : Fin B) :
    W.At (up (s.heat n m i)) (fun a b => T.proj i (x a b)) := by
  have hh := (h.high i).cool (b := up (s.heat n m i)) (by simpa using s.bonus_nn m)
  exact (hh.add ((h.active i).map (fun _ => T.top i))).congr
    (.of_forall fun _ => funext fun _ => by simp [lift])

theorem Good.raised (t : ℝ) (h : T.Good (W.shift (-up t)) J s n m x z)
    (d : ℝ) (hd : d+(1-(1-s.η)^m)*s.z ≤ t) (i : Fin B) :
    W.At (up (s.demand n m i d)) (fun a b => T.proj i (x a b)) := by
  have hh := h.ambient i
  rw [World.shift_at,sub_neg_eq_add,← up_add] at hh
  exact hh.cool (fun _ => by simpa using s.heat_upper n m i d t hd)

end Tape
end Goldbach.Arithmetic.Gradient
end

noncomputable section
namespace Goldbach.Arithmetic.Joint
open OAI.NumberTheory.Beal ProbeCalculus Cone Filter Finset
open Real (log)
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} (L : Series u)
variable {I : Type} [Fintype I] (F : I → Type) [∀ p, Field (F p)] [∀ p, Finite (F p)]
variable (n : I → ℕ) {J : Sector} {H c h η : ℝ}

theorem total_log : log (Nat.card (Word F n)) = ∑ p, (n p:ℝ)*log (Nat.card (F p)) := by
  letI : ∀ p, Fintype (F p) := fun p => Fintype.ofFinite (F p)
  unfold Word
  rw [Nat.card_eq_fintype_card,Fintype.card_pi]
  simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_prod,Nat.cast_pow]
  rw [Real.log_prod (by intros; positivity)]
  simp only [Nat.card_eq_fintype_card,Real.log_pow]

theorem total_height {m : ℕ} (x : Fin m → ℝ)
    (hx : ∀ i, x i+x i.rev = 2*c) :
    ∑ i, x i = m*c := by
  have he : (∑ i, x i) + (∑ i : Fin m, x i.rev) = (m:ℝ)*(2*c) := by
    simp only [← Finset.sum_add_distrib,hx,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
  have hr : (∑ i : Fin m, x i.rev) = ∑ i, x i := Equiv.sum_comp Fin.revPerm x
  linarith

theorem total_price (J : Sector) (a : Level n)
    (ha : ∀ p i, a p i + a p i.rev = 2*c) :
    (∑ p, ∑ i, J.mass * a p i * log (Nat.card (F p))) =
      J.mass*c*log (Nat.card (Word F n)) := by
  rw [total_log,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_mul,← Finset.mul_sum,total_height (a p) (ha p)]
  ring

theorem leaf_upper (J : Sector) (a : Level n)
    (hn : ∀ p i, 0 ≤ a p i) (ha : ∀ p i, a p i + a p i.rev = 2*c) :
    (trace L F n (Env.atom J _) a id).UB ⊥
      (Asymptotic.const u (J.mass*c*log (Nat.card (Word F n)))) := by
  rw [← total_price F n J a ha,map_sum]
  have hi (p : I) :
      (univ.sup fun i => Read.tap (up (a p i)) (fun _ (z : Word F n) => z p i) :
        Read L (fun _ => Env.atom J _)).UB ⊥
        (Asymptotic.const u (∑ i, J.mass*a p i*log (Nat.card (F p)))) := by
    rw [map_sum]
    simpa only [Finset.sup_bot] using
      Read.ub_finset_sup (d := univ) (S := fun _ => ⊥) fun i _ =>
        Fresh.single L (a p i) (B := Env.atom J _)
          (g := fun z : Word F n => z p i) Env.typed_atom (hn p i)
  simpa only [trace,id_eq,Finset.sup_bot] using
    Read.ub_finset_sup (d := univ) (S := fun _ => ⊥) fun p _ => hi p

theorem combine_upper {k : I → ℕ} {g : Angle}
    (P : TreeData L F n k g.left) (Q : TreeData L F n k g.right)
    (a : Level n) (hH : 0 ≤ H)
    (hp : (P.prior H a).UB ⊥ (P.prior H (constLevel n c)).cost)
    (hq : (Q.prior H a).UB ⊥ (Q.prior H (constLevel n c)).cost) :
    ((TreeData.combine P Q).prior H a).UB ⊥
      ((TreeData.combine P Q).prior H (constLevel n c)).cost := by
  rw [TreeData.cost_combine _ _ hH]
  have hl := hp.comap (.of_forall fun _ => Env.local_fst (B := Q.env))
  have hr := hq.comap (.of_forall fun _ => Env.local_snd (A := P.env))
  rw [Read.comap_bot (.of_forall fun _ => Env.local_fst)] at hl
  rw [Read.comap_bot (.of_forall fun _ => Env.local_snd)] at hr
  have ht := (hl.sup hr).comap (.of_forall fun _ =>
    Env.local_fst (B := Env.atom g.mid (Word F (next k))))
  rw [sup_bot_eq,Read.comap_bot (.of_forall fun _ => Env.local_fst)] at ht
  have hs := ht.sup (Slice.charge L g.cut _ (TreeData.typed_result P Q) hH)
  rw [← sup_bot_eq (⊥ : Read L (fun _ => TreeData.linkEnv P Q))]
  exact hs

theorem prior_upper {d : ℕ} (T : Fan.Tree η d J) (hH : 0 ≤ H) (hc : 0 ≤ c)
    (a : Level n) (hn : ∀ p i, 0 ≤ a p i) (ha : ∀ p i, a p i+a p i.rev=2*c) :
    ((make L F n T).prior H a).UB ⊥ ((make L F n T).prior H (constLevel n c)).cost := by
  induction T with
  | @leaf J _ =>
    change (trace L F n (Env.atom J _) a id).UB ⊥
      (trace L F n (Env.atom J _) (constLevel n c) id).cost
    rw [flat,Read.cost_tap_id_atom_up hc]
    exact leaf_upper L F n J a hn ha
  | join g he x y ix iy =>
    rw [make]
    exact combine_upper L F n _ _ a hH ix iy

theorem prior_zero {d : ℕ} (T : Fan.Tree η d J) (hH : 0 ≤ H) :
    ((make L F n T).prior H (constLevel n 0)).UB ⊥
      ((make L F n T).prior H (constLevel n 0)).cost :=
  prior_upper L F n T hH le_rfl _ (fun _ _ => le_rfl) (fun _ _ => by simp [constLevel])

def linear (d : ℕ) (J : Sector) (c : ℝ) :=
  J.mass * 2^d * c * log (Nat.card (Word F n))

theorem prior_const {d : ℕ} (T : Fan.Tree η d J) (hH : 0 ≤ H) (hc : 0 ≤ c) :
    ((make L F n T).prior H (constLevel n c)).cost =
      ((make L F n T).prior H (constLevel n 0)).cost +
        Asymptotic.const u (linear F n d J c) := by
  induction T with
  | @leaf J _ =>
    change (trace L F n (Env.atom J _) (constLevel n c) id).cost =
      (trace L F n (Env.atom J _) (constLevel n 0) id).cost + _
    rw [flat,flat,up_zero,Read.tap_zero,Read.cost_bot,zero_add,Read.cost_tap_id_atom_up hc]
    simp [linear]
  | @join d g he x y ix iy =>
    have ht : linear F n (d+1) g.mid c =
        linear F n d g.left c + linear F n d g.right c := by
      rw [linear,linear,linear,g.mass_left,g.mass_right,g.mass_mid,pow_succ]
      ring
    let A := TreeData.combine (make L F n x) (make L F n y)
    change (A.prior H (constLevel n c)).cost =
      (A.prior H (constLevel n 0)).cost + _
    rw [TreeData.cost_combine _ _ hH,TreeData.cost_combine _ _ hH,ix,iy,ht,map_add]
    abel

end Goldbach.Arithmetic.Joint
end

noncomputable section
namespace Goldbach.Arithmetic.Joint
open OAI.NumberTheory.Beal ProbeCalculus Cone Filter Finset
open Goldbach.Arithmetic.Gradient Gradient.Step
open scoped Classical Topology

variable {I : Type} [Fintype I] {d : ℕ} {n : I → ℕ} {η H c h t : ℝ}

structure Climate (n : I → ℕ) (d : ℕ) (η : ℝ) where
  s : I → Step
  pos : ∀ p, 0 < n p
  agree : ∀ p, (s p).η = η
  size : ∀ p, count (n p) d ≤ (s p).K
  common : ∀ p q (i : Fin (n q)), (s p).z / (s p).K ≤ (s q).heat (n q) 0 i

namespace Climate
variable (P : Climate n d η)

def input (t : ℝ) : Level n := fun p i => (P.s p).heat (n p) 0 i + t

def output (h : ℝ) : Level (depth n d) := fun p i => (P.s p).demand (n p) d i h

def double : Climate n d η where
  s p := (P.s p).double
  pos := P.pos
  agree := P.agree
  size := P.size
  common p q i := by
    rw [Step.double_heat]
    change 2*(P.s p).z / _ ≤ _
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (P.common p q i) (by norm_num)

theorem n_le (p : I) : n p ≤ (P.s p).K :=
  (Nat.le_mul_of_pos_left (n p) (by positivity : 0 < 2^d)).trans (P.size p)

include P in
theorem room_at (p : I) {m : ℕ} (hm : m ≤ d) : count (n p) m ≤ count (n p) d :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hm)

def Warm (H t : ℝ) : Prop := 0 ≤ t ∧ t ≤ H ∧ ∀ p, 2*(P.s p).z ≤ H-t

theorem source (p : I) (i : Fin (n p)) :
    P.input 0 p i = (P.s p).demand (n p) 0 i 0 := by
  rw [input,add_zero,(P.s p).leaf_level (P.pos p)]

theorem twice (p : I) (i : Fin (n p)) :
    P.double.input 0 p i = 2*P.input 0 p i := by
  simp only [input,double,Step.double_heat,add_zero]

theorem positive (ht : 0 ≤ t) (p : I) (i : Fin (n p)) : 0 ≤ P.input t p i :=
  by exact add_nonneg ((P.s p).heat_nn ..) ht

theorem demand_pair (p : I) (i : ℕ) (h : ℝ) :
    h + (P.double.s p).demand (n p) d i h = 2*(P.s p).demand (n p) d i h := by
  simp only [Step.demand,double,Step.double]
  ring

theorem rev_temp (hc : ∀ p, (P.s p).z=2*c*n p/((n p:ℝ)+1))
    (m : ℕ) (p : I) (i : Fin (depth n m p)) (h : ℝ) :
    (P.s p).demand (n p) m i h + (P.s p).demand (n p) m i.rev h = 2*(c+h) := by
  have hn := P.pos p
  have hp : (0:ℝ) < n p := Nat.cast_pos.mpr hn
  have hdeg := degree n P.pos m p
  have hn' : i.val + i.rev.val + 2^m = 2^m*n p := by
    rw [Fin.val_rev]
    unfold count at hdeg
    omega
  have he : (i.val:ℝ) + i.rev.val + 2^m = 2^m*n p := by exact_mod_cast hn'
  rw [Step.demand,Step.demand,hc,count,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [show (i.rev.val:ℝ) = 2^m*n p-2^m-i.val by linarith]
  field_simp
  ring

theorem symmetry (hc : ∀ p, (P.s p).z=2*c*n p/((n p:ℝ)+1)) (p : I) (i : Fin (n p)) :
    P.input 0 p i + P.input 0 p i.rev = 2*c := by
  rw [P.source,P.source]
  have he := P.rev_temp hc 0 p i 0
  rw [add_zero] at he
  exact he

theorem double_symmetry (hc : ∀ p, (P.s p).z=2*c*n p/((n p:ℝ)+1)) (t : ℝ)
    (p : I) (i : Fin (n p)) :
    P.double.input t p i + P.double.input t p i.rev = 2*(2*c+t) := by
  have hp := P.symmetry hc p i
  simp only [input,double,Step.double_heat] at hp ⊢
  linarith

def tuned (n : I → ℕ) (d N : ℕ) (c η : ℝ)
    (hn : ∀ p, 0 < n p) (hN : 0 < N) (hb : ∀ p, count (n p) d ≤ N)
    (hc : 0 ≤ c) (he : 0 < η) (hs : η ≤ 1/10) : Climate n d η where
  s p := ⟨η,2*c*n p/((n p:ℝ)+1),2*N,he,hs,by positivity,by omega⟩
  pos := hn
  agree _ := rfl
  size p := by change count (n p) d ≤ 2*N; exact (hb p).trans (by omega)
  common p q i := by
    have hnq := hn q
    have hNq : n q ≤ N := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^d)).trans (hb q)
    have h₀ : (0:ℝ) < N := by positivity
    have h₁ : (0:ℝ) < n q := by positivity
    have h₂ : (n q:ℝ) ≤ N := by exact_mod_cast hNq
    have h₃ : (i.val:ℝ)+1 ≤ n q := by exact_mod_cast i.isLt
    have h₄ : (1:ℝ) ≤ n q := by exact_mod_cast hnq
    have hu : 2*c*n p/((n p:ℝ)+1) ≤ 2*c :=
      (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    refine le_trans (div_le_div_of_nonneg_right hu (by positivity : (0:ℝ) ≤ ↑(2*N))) ?_
    refine le_trans ?_ (le_max_right _ _)
    simp only [Step.raw,Step.slope,count,pow_zero,one_mul,Nat.cast_mul,Nat.cast_ofNat]
    calc
      2*c/(2*(N:ℝ)) = c/N := by ring
      _ ≤ c/n q := div_le_div_of_nonneg_left hc h₁ h₂
      _ ≤ (2*c*n q/((n q:ℝ)+1))*(1-i.val/(n q:ℝ)) := by
        have hv : c ≤ 2*c*n q/((n q:ℝ)+1) :=
          (le_div_iff₀ (by positivity)).mpr (by nlinarith)
        refine le_trans ?_ (mul_le_mul_of_nonneg_right hv
          (sub_nonneg.mpr ((div_le_one h₁).mpr (by linarith))))
        rw [div_eq_mul_one_div c]
        exact mul_le_mul_of_nonneg_left (by field_simp; linarith) hc

end Climate
end Goldbach.Arithmetic.Joint
end

noncomputable section
namespace Goldbach.Arithmetic.Joint
open OAI.NumberTheory.Beal ProbeCalculus Cone Filter Finset Set
open Goldbach.Arithmetic.Gradient Gradient.Step
open scoped Classical Topology

variable {I : Type} [Fintype I] {d : ℕ} {n : I → ℕ} {η H c h t : ℝ}

structure Adjusted (n : I → ℕ) (d : ℕ) (η H c h t : ℝ) extends Climate n d η where
  cn : 0 ≤ c
  hn : 0 ≤ h
  margin : c+3^d*h ≤ H
  center : ∀ p, (s p).z=2*c*n p/((n p:ℝ)+1)
  middle : toClimate.Warm H 0
  upper : toClimate.double.Warm H t
  need : ∀ p, h+(1-(1-(s p).η)^d)*(s p).z ≤ (s p).bonus d
  finish : ∀ p, h+(1-(1-(s p).η)^d)*(toClimate.double.s p).z ≤ t

def centerBound (n : I → ℕ) (d : ℕ) (t : ℝ) :=
  (3:ℝ)^d * (2*(1 + ∑ p, count (n p) d):ℕ) * t

theorem precise (n : I → ℕ) (d : ℕ) (hn : ∀ p, 0 < n p) (hh : 0 ≤ h) (ht : h < t)
    (hH : centerBound n d t+3^d*h ≤ H) (hK : t+8*centerBound n d t ≤ H)
    (hη : 0 < η) (hη' : η < 1/10)
    (hη'' : h+(1-(1-η)^d)*(4*centerBound n d t) ≤ t) :
    Nonempty (Adjusted n d η H (centerBound n d t) h t) := by
  let N := 1 + ∑ p, count (n p) d
  have hN : 0 < N := by unfold N; omega
  have hb (p) : count (n p) d ≤ N :=
    (Finset.single_le_sum (f := fun p => count (n p) d) (fun _ _ => Nat.zero_le _)
      (mem_univ p)).trans (Nat.le_add_left ..)
  have ht' := hh.trans_lt ht
  let c := (3:ℝ)^d * (2*N:ℕ) * t
  have hc : 0 < c := by unfold c; positivity
  change c+3^d*h ≤ H at hH
  change t+8*c ≤ H at hK
  change h+(1-(1-η)^d)*(4*c) ≤ t at hη''
  let P := Climate.tuned n d N c η hn hN hb hc.le hη hη'.le
  have upper (p) : (P.s p).z ≤ 2*c := by
    change 2*c*n p/((n p:ℝ)+1) ≤ _
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have lower (p) : c ≤ (P.s p).z := by
    change c ≤ 2*c*n p/((n p:ℝ)+1)
    have hp : (1:ℝ) ≤ n p := by exact_mod_cast hn p
    exact (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  have room (p) : t ≤ (P.s p).bonus d := by
    have hn' : (0:ℝ) < ↑(2*N:ℕ) := by positivity
    change t ≤ (3:ℝ)⁻¹^d*((P.s p).z/↑(2*N:ℕ))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (lower p) hn'.le) (by positivity))
    apply le_of_eq
    unfold c
    rw [inv_pow]
    field_simp
  have hv' : 0 ≤ 1-(1-η)^d :=
    sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))
  refine ⟨⟨P,hc.le,hh,hH,fun _ => rfl,⟨le_rfl,by linarith,fun p => ?_⟩,
    ⟨ht'.le,by linarith,fun p => ?_⟩,fun p => ?_,fun p => ?_⟩⟩
  · linarith [upper p]
  · change 2*(2*(P.s p).z) ≤ _
    linarith [upper p]
  · change h+(1-(1-η)^d)*(P.s p).z ≤ _
    exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (show (P.s p).z ≤ 4*c by linarith [upper p]) hv')) (hη''.trans (room p))
  · change h+(1-(1-η)^d)*(2*(P.s p).z) ≤ t
    exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (show 2*(P.s p).z ≤ 4*c by linarith [upper p]) hv')) hη''

theorem choose_center (n : I → ℕ) (d : ℕ) (hn : ∀ p, 0 < n p) (hh : 0 ≤ h)
    (ht : h < t) :
    ∃ c : ℝ, 0 < c ∧ ∀ H : ℝ, c+3^d*h ≤ H → t+8*c ≤ H →
      ∀ᶠ η in 𝓝[>] (0:ℝ), Nonempty (Adjusted n d η H c h t) := by
  let N := 1 + ∑ p, count (n p) d
  have hN : 0 < N := by unfold N; omega
  have hb (p) : count (n p) d ≤ N :=
    (Finset.single_le_sum (f := fun p => count (n p) d) (fun _ _ => Nat.zero_le _)
      (mem_univ p)).trans (Nat.le_add_left ..)
  have ht' := hh.trans_lt ht
  let c := (3:ℝ)^d * (2*N:ℕ) * t
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,fun H hH hK => ?_⟩
  have hv : Tendsto (fun η : ℝ => h+(1-(1-η)^d)*(4*c)) (𝓝[>] (0:ℝ)) (𝓝 h) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have h₀ : Continuous (fun η : ℝ => h+(1-(1-η)^d)*(4*c)) := by fun_prop
    simpa using h₀.tendsto 0
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (Iio_mem_nhds (show (0:ℝ) < 1/10 by norm_num)),hv.eventually (Iio_mem_nhds ht)]
    with η hη hη' hη''
  change 0 < η at hη
  change η < 1/10 at hη'
  change h+(1-(1-η)^d)*(4*c) < t at hη''
  exact precise n d hn hh ht hH hK hη hη' hη''.le

end Goldbach.Arithmetic.Joint
end

/-!
# 升温增量的显式损失

以 a 控制每个处的平方根损失。所有估计同时适用于增长的树深和字母数。
-/

noncomputable section
namespace Goldbach.Arithmetic.Joint
open OAI.NumberTheory.Beal ProbeCalculus Cone Filter Finset Real
open scoped Classical

variable {I : Type} [Fintype I] (F : I → Type) [∀ p, Field (F p)] [∀ p, Finite (F p)]
variable (n : I → ℕ) {h η a : ℝ}

theorem local_loss {k N : ℝ} (hk : 0 ≤ k) (he : 0 ≤ η) (ha : 0 ≤ a)
    (hkN : k ≤ N) (hN : 2 ≤ a^2*N) :
    -(4+20*η+a)*N ≤ 2*k*(1-10*η)-√(2*k)-3*(2*k) := by
  have hn := hk.trans hkN
  have hx : √(2*k) ≤ a*N := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_right hN hn,hkN]
  linarith only [hx,hkN,mul_le_mul_of_nonneg_left hkN he]

theorem amount_lower (hn : ∀ p, 0 < n p) (he : 0 ≤ η) (ha : 0 ≤ a)
    (hs : ∀ p, 2 ≤ a^2*(n p:ℝ)) (hh : 0 ≤ h) (d : ℕ) :
    -(4+20*η+a)*2^d*h*log (Nat.card (Word F n)) ≤ amount F η h (depth n d) := by
  rw [total_log,Finset.mul_sum,amount,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  have hl : 0 ≤ log (Nat.card (F p)) := Real.log_nonneg (by exact_mod_cast Nat.card_pos)
  have hb : (depth n d p:ℝ) ≤ 2^d*(n p:ℝ) := by
    simpa only [Gradient.Step.count,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
      (Nat.cast_le (α := ℝ)).mpr (room n hn d p)
  have hu : 2 ≤ a^2*(2^d*(n p:ℝ)) := (hs p).trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))) (sq_nonneg a))
  have hx := local_loss (by positivity) he ha hb hu
  linear_combination (h * log (Nat.card (F p))) * hx

def waste (η a : ℝ) (d : ℕ) : ℝ := (20*η+a)*(6^d-2^d)/4

theorem waste_step (η a : ℝ) (d : ℕ) :
    2^(d+1) - waste η a (d+1) =
      6*(2^d - waste η a d) - (4+20*η+a)*2^d := by
  simp only [waste,pow_succ]
  ring

theorem score_lower (hn : ∀ p, 0 < n p) (he : 0 ≤ η) (ha : 0 ≤ a)
    (hs : ∀ p, 2 ≤ a^2*(n p:ℝ)) (hh : 0 ≤ h) (d : ℕ) :
    (2^d - waste η a d)*h*log (Nat.card (Word F n)) ≤ score F n η d h := by
  induction d generalizing h with
  | zero => simp [score,waste]
  | succ d ih =>
    rw [score,waste_step]
    linear_combination 2 * ih (show 0 ≤ 3*h by positivity) + amount_lower F n hn he ha hs hh d

theorem score_defect (hn : ∀ p, 0 < n p) (he : 0 ≤ η) (ha : 0 ≤ a)
    (hs : ∀ p, 2 ≤ a^2*(n p:ℝ)) (hh : 0 ≤ h) (d : ℕ) (t : ℝ) :
    let V := log (Nat.card (Word F n))
    2^d*h*V - (2*waste η a d*h + 2^d*(t-h))*V ≤
      2*score F n η d h - 2^d*t*V := by
  dsimp only
  linear_combination 2 * score_lower F n hn he ha hs hh d

end Goldbach.Arithmetic.Joint
end
end FileGBHeat

section FileRieszGBBridge
/-!
# 共用叶片时的费用比较

两棵树的内部坐标分别独立。中间温度处保留整个域试验，
高温只按域侧的输入收费。只对整值树附加的盒子收两次误差。
-/

noncomputable section
namespace Goldbach.Arithmetic
open OAI.NumberTheory.Beal ProbeCalculus Cone Filter
open scoped Classical

variable {X Y U V : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
variable [Finite U] [Nonempty U] [Finite V] [Nonempty V]
variable (A : Env X) (B : Env Y)

structure Twin where
  Z : Type
  [fin : Finite Z]
  [ne : Nonempty Z]
  env : Env Z
  r : Z → X
  f : Z → Y
  left : Split env A r
  right : Split env B f

namespace Twin
variable {A B} {C : Env U} {D : Env V}
instance (P : Twin A B) : Finite P.Z := P.fin
instance (P : Twin A B) : Nonempty P.Z := P.ne

def iso (e : X ≃ Y) (he : A.IsIso B e) (J : Sector) : Twin A B where
  Z := X
  env := A
  r := id
  f := e
  left := Split.ofEquiv (Equiv.refl X) (fun _ _ _ => Iff.rfl) J
  right := Split.ofEquiv e he J

def independent (A : Env X) (B : Env Y) : Twin A B where
  Z := X × Y
  env := A.prod B
  r := Prod.fst
  f := Prod.snd
  left := Split.fst A B
  right := Split.snd A B

def prod (P : Twin A B) (Q : Twin C D) : Twin (A.prod C) (B.prod D) where
  Z := P.Z × Q.Z
  env := P.env.prod Q.env
  r z := (P.r z.1,Q.r z.2)
  f z := (P.f z.1,Q.f z.2)
  left := P.left.prod Q.left
  right := P.right.prod Q.right

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {H : ℝ}
variable (P : Twin A B) (R : Read L (fun _ => A)) (S : Read L (fun _ => B))

def both : Read L (fun _ => P.env) :=
  R.comap (fun _ => P.r) ⊔ S.comap (fun _ => P.f)

theorem seen {W : World L} {z : W.Val (fun _ => P.Z)} :
    W.Sees (P.both R S) z ↔ W.Assigns (fun _ => P.env) z ∧
      W.Sees R (fun i w => P.r (z i w)) ∧ W.Sees S (fun i w => P.f (z i w)) := by
  rw [both,World.sees_sup,World.sees_comap (.of_forall fun _ => P.left.maps),
    World.sees_comap (.of_forall fun _ => P.right.maps)]
  exact ⟨fun ⟨⟨a,b⟩,_,c⟩ => ⟨a,b,c⟩,fun ⟨a,b,c⟩ => ⟨⟨a,b⟩,a,c⟩⟩

theorem ceiling {e : Asymptotic u} (he : S.UB ⊥ e) :
    (P.both R S).cost ≤ R.cost + e := by
  have ht := he.comap (.of_forall fun _ => P.right.maps)
  rw [Read.comap_bot (.of_forall fun _ => P.right.maps)] at ht
  have hc := (ht.sup_left (R.comap (fun _ => P.r))).cost
  rw [sup_bot_eq,P.left.cost L] at hc
  exact hc

def Recover (H : ℝ) : Prop :=
  ∀ (W : World L) (z : W.Val (fun _ => P.Z)), W.Assigns (fun _ => P.env) z →
    W.Sees R (fun i w => P.r (z i w)) →
    W.At (up H) (fun i w => P.f (z i w)) → W.At (up H) z

variable {R S}

theorem floor (h : P.Recover R H) {R' : Read L (fun _ => A)}
    {T : Read L (fun _ => B)} (hr : R ≤ R')
    (hs : ∀ (W : World L) (z : W.Val (fun _ => P.Z)), W.Assigns (fun _ => P.env) z →
      W.Sees R' (fun i w => P.r (z i w)) → W.Sees S (fun i w => P.f (z i w)) →
      W.Sees T (fun i w => P.f (z i w))) :
    T.cost + P.right.fee L H ≤ (P.both R' S).cost := by
  refine P.right.lower L H T _ (Read.le_iff.mpr fun W z hz => ?_)
    (Read.le_iff.mpr fun W z hz => ?_)
  · obtain ⟨ha,hx,hy⟩ := (P.seen _ _).mp hz
    exact (World.sees_comap (.of_forall fun _ => P.right.maps)).mpr ⟨ha,hs W z ha hx hy⟩
  · obtain ⟨hl,hf⟩ := World.sees_sup.mp hz
    obtain ⟨ha,hx,_⟩ := (P.seen _ _).mp hl
    have he := ((World.sees_comap (.of_forall fun _ => P.right.maps)).mp hf).2
    exact World.sees_tap.mpr ⟨ha,h W z ha (hx.mono hr) (World.sees_tap.mp he).2⟩

theorem twice {M N D : Read L (fun _ => A)} (hi : Read.Interp (1/2) M N D) :
    D.cost + D.cost ≤ M.cost + N.cost := by
  have he := hi.cost ⟨by norm_num,by norm_num⟩
  refine (add_le_add he he).trans_eq ?_
  rw [add_add_add_comm,← add_smul,← add_smul]
  norm_num

theorem principle {R₀ R₁ R₂ : Read L (fun _ => A)} {S₀ S₁ S₂ S₃ T : Read L (fun _ => B)}
    {e : Asymptotic u} (hr : Read.Interp (1/2) R₀ R₂ R₁)
    (hs : Read.Interp (1/2) S₀ S₂ S₁) (hz : S₀.UB ⊥ S₀.cost) (hu : S₃.UB ⊥ e)
    (hm : T.cost + P.right.fee L H ≤ (P.both R₁ S₁).cost)
    (hh : P.both R₂ S₂ ≤ P.both R S₃) :
    (T.cost-S₀.cost)+(T.cost-S₀.cost) - (e-S₀.cost) ≤
      (R₀.cost-R.cost) + (R.cost-P.right.fee L H) + (R.cost-P.right.fee L H) := by
  have hv : Read.Interp (1/2) (P.both R₀ S₀) (P.both R₂ S₂) (P.both R₁ S₁) :=
    (hr.comap (.of_forall fun _ => P.left.maps)).sup
      (hs.comap (.of_forall fun _ => P.right.maps))
  have h := (add_le_add hm hm).trans ((twice hv).trans
    (add_le_add (P.ceiling R₀ S₀ hz) ((Read.cost_mono hh).trans (P.ceiling R S₃ hu))))
  rw [← sub_nonpos] at h ⊢
  refine le_trans (le_of_eq ?_) h
  abel

end Twin
end Goldbach.Arithmetic
end

noncomputable section
namespace Goldbach.Arithmetic.Shadow
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField WindowPrice SectorTap
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {K : Type} [Field K] [NumberField K] {b : ℕ} {g : Angle}
variable {V : Type} [Finite V] (B : Module.Basis V ℤ (𝓞 K)) {r : Fin b → ℝ} {H t ℓ : ℝ}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → Fin b → 𝓞 K}

theorem move_mask {G : Type} [Finite G] [AddCommGroup G] {x : W.Val (fun _ => G)}
    (hx : W.Has (Gradient.Tape.view L g G H) x) (ht : W.At (up t) x) :
    (W.shift (-up t)).Has (Gradient.Tape.view L g G (H-t)) x := by
  have hm := (World.has_shift (a := -up t)).mpr hx
  unfold Gradient.Tape.view at hm
  rw [Probe.shift_mask _ _ _ g.mid_le,← sub_eq_add_neg (up H),← up_sub] at hm
  refine hm.change_focus g.mid_le ?_
  rwa [World.shift_at,zero_sub,neg_neg]

variable [Fact (¬ CountableInterFilter u.toFilter)]

theorem room_at {c : Cut} {z : W.Val (fun _ => X × Room V r ℓ)}
    (hf : A.Typed c.I f) (h : W.Sees (readings L B r A c H ℓ f) z)
    (ht : t ≤ H) (hx : W.At (up t) (fun i w => (z i w).1)) :
    W.At (up t) (fun i w => (z i w).2) := by
  have hr : W.Sees (readings L B r A c t ℓ f) z := by
    obtain ⟨ha,hb⟩ := (sees L B r hf).mp h
    exact (sees L B r hf).mpr ⟨ha,fun j => (hb j).mono ht⟩
  have hv := (World.sees_right.mp ((World.sees_sup.mpr ⟨hr,
    World.sees_left.mpr ⟨h.assigns,World.sees_tap.mpr ⟨(World.assigns_prod.mp h.assigns).1,
      hx⟩⟩⟩).mono (recover L B r hf))).2
  exact (World.sees_tap.mp hv).2

variable (P : Pack K b g.left) (Q : Pack K b g.right) (S : Stage K b)
variable {v : FinPlace K} {κ : ℝ} {M : ScaledModel v κ}

theorem strands {W : World M.series}
    {z : W.Val (fun _ => (P.X × Q.X) × Room V r ℓ)}
    (hz : W.Sees ((Pack.combine P Q S B r H ℓ).base.read M) z) :
    W.Sees (P.base.read M) (fun i w => (z i w).1.1) ∧
      W.Sees (Q.base.read M) (fun i w => (z i w).1.2) ∧
      W.Sees (readings M.series B r (P.env.prod Q.env) g.cut H ℓ (Pack.value P Q S)) z := by
  rw [base_read,branch] at hz
  obtain ⟨ha,hr⟩ := World.sees_sup.mp hz
  obtain ⟨hx,hy⟩ := World.sees_sup.mp (World.sees_left.mp ha).2
  exact ⟨(World.sees_left.mp hx).2,(World.sees_right.mp hy).2,hr⟩

end Goldbach.Arithmetic.Shadow
end

noncomputable section
namespace Goldbach.Arithmetic.Twin
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField WindowPrice SectorTap
open Shadow Joint
open Real (exp)
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {K : Type} [Field K] [NumberField K] {b : ℕ} {g : Angle}
variable {V : Type} [Finite V] (B : Module.Basis V ℤ (𝓞 K)) (r : Fin b → ℝ) (H ℓ : ℝ)
variable (P : Pack K b g.left) (Q : Pack K b g.right) (S : Stage K b)
variable {v : FinPlace K} {κ : ℝ} {M : ScaledModel v κ}
variable {I : Type} [Fintype I] {F : I → Type} [∀ p, Field (F p)] [∀ p, Finite (F p)]
variable {n k : I → ℕ}
variable (X : TreeData M.series F n k g.left) (Y : TreeData M.series F n k g.right)
variable (A : Twin P.env X.env) (D : Twin Q.env Y.env)

abbrev weave :
    Twin (Pack.combine P Q S B r H ℓ).env (TreeData.combine X Y).env :=
  (A.prod D).prod (independent (Env.atom g.mid (Room V r ℓ)) (Env.atom g.mid (Word F (next k))))

theorem recovered (hp : A.Recover (P.base.read M) H) (hq : D.Recover (Q.base.read M) H) :
    (weave B r H ℓ P Q S X Y A D).Recover ((Pack.combine P Q S B r H ℓ).base.read M) H := by
  intro W z ha he hx
  obtain ⟨hu,hv,hw⟩ := strands B P Q S he
  have ht := World.assigns_prod.mp (World.assigns_prod.mp ha).1
  have h₁ := hp W (fun i w => (z i w).1.1) ht.1 hu (hx.map fun _ x => x.1.1)
  have h₂ := hq W (fun i w => (z i w).1.2) ht.2 hv (hx.map fun _ x => x.1.2)
  have hr := room_at B (Pack.value_typed P Q S) hw le_rfl
    ((h₁.pair h₂).map fun _ x => (A.r x.1,D.r x.2))
  exact (h₁.pair h₂).pair (hr.pair (hx.map fun _ y => y.2))

theorem charge {t U E E' : ℝ}
    (ht : g.all.hi-g.all.lo ≤ t) (hH : 0 ≤ H) (hU : 0 ≤ U) (hℓ : 0 ≤ ℓ)
    (hr : ∀ j, 0 ≤ r j) (hub : ∀ j, r j ≤ U)
    (hx : ∀ x j i, |(B.equivFun (Pack.value P Q S x j) i : ℝ)| ≤ exp (r j))
    (hp : (P.base.read M).cost ≤ A.right.fee M.series H + Asymptotic.const M.U E)
    (hq : (Q.base.read M).cost ≤ D.right.fee M.series H + Asymptotic.const M.U E') :
    ((Pack.combine P Q S B r H ℓ).base.read M).cost ≤
      (weave B r H ℓ P Q S X Y A D).right.fee M.series H +
        Asymptotic.const M.U (E+E'+excess g.cut (Nat.card (Fin b × V)) H t U ℓ) := by
  rw [base_read]
  refine (Shadow.upper M.series P Q S B r H ℓ ht hH hU hℓ hr hub hx _ _).trans ?_
  refine (add_le_add (add_le_add hp hq) le_rfl).trans_eq ?_
  change _ = ((A.right.prod D.right).prod (Split.snd (Env.atom g.mid (Room V r ℓ))
    (Env.atom g.mid (Word F (next k))))).fee M.series H + _
  rw [Split.fee_prod,Split.fee_prod]
  have hf : (Split.snd (Env.atom g.mid (Room V r ℓ))
      (Env.atom g.mid (Word F (next k)))).fee M.series H =
      Asymptotic.const M.U (fixed g.mid V r H ℓ) := Read.cost_tap_id_atom_up hH
  rw [hf,map_add,map_add,map_add]
  abel

end Goldbach.Arithmetic.Twin
end

noncomputable section
namespace Goldbach.Arithmetic.Joint
open OAI.NumberTheory.Beal ProbeCalculus Cone Filter Finset
open Goldbach.Arithmetic.Gradient Gradient.Step
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} (L : Series u)
variable {I : Type} [Fintype I] (F : I → Type) [∀ p, Field (F p)] [∀ p, Finite (F p)]
variable (n : I → ℕ) {η H h t c : ℝ} {J : Sector} {d m : ℕ}

theorem prior_up (T : Fan.Tree η d J) {a b : Level n} (hab : ∀ p i, a p i ≤ b p i) :
    (make L F n T).prior H a ≤ (make L F n T).prior H b := by
  induction T with
  | @leaf J _ =>
    change trace L F n (Env.atom J _) a id ≤ trace L F n (Env.atom J _) b id
    refine Read.le_iff.mpr fun W z h => ?_
    exact (observe L _ _ h.assigns).mpr fun p i =>
      ((observe L _ _ h.assigns).mp h p i).cool (fun _ => by simpa using hab p i)
  | join g he x y ix iy =>
    rw [make]
    refine Read.le_iff.mpr fun W z h => ?_
    obtain ⟨ha,hb,hc⟩ := (TreeData.attuned (make L F n x) (make L F n y) _).mp h
    exact (TreeData.attuned (make L F n x) (make L F n y) _).mpr ⟨ha.mono ix,hb.mono iy,hc⟩

variable {L F n}
variable {R X : Type} [AddCommGroup R] [Finite X] [Nonempty X] {A : Env X}
variable {B : I → ℕ} {D : ∀ p, Fin (B p) → Type} [∀ p i, AddCommGroup (D p i)]
variable (f : ∀ p, Tape R (F p) (D p)) (out : X → R)
variable (G : TreeData L F n (depth n m) J) (P : Twin A G.env) (R₀ : Read L (fun _ => A))

def Drives (d : ℕ) (η H : ℝ) : Prop :=
  ∀ (C : Climate n d η) (t : ℝ), C.Warm H t →
    ∀ (W : World L) (z : W.Val (fun _ => P.Z)), W.Assigns (fun _ => P.env) z →
    W.Sees R₀ (fun i w => P.r (z i w)) →
    W.Sees (G.prior H (C.input t)) (fun i w => P.f (z i w)) →
    W.At (up t) z ∧ ∀ p, (f p).Good (W.shift (-up t)) J (C.s p) (n p) m
      (fun i w => out (P.r (z i w))) (pad (B p) p (fun i w => G.out (P.f (z i w))))

def report (a : ∀ p, Fin (B p) → ℝ) : Read L (fun _ => A) :=
  univ.sup fun p => univ.sup fun i =>
    Read.tap (up (a p i)) (fun _ x => (f p).proj i (out x))

theorem report_iff {W : World L} {z : W.Val (fun _ => X)} (a : ∀ p, Fin (B p) → ℝ)
    (hz : W.Assigns (fun _ => A) z) :
    W.Sees (report (L := L) (A := A) f out a) z ↔
      ∀ p i, W.At (up (a p i)) (fun j w => (f p).proj i (out (z j w))) := by
  simp only [report,World.sees_finset_sup,World.sees_tap,mem_univ,forall_true_left,hz,true_and]

def gradient (C : Climate n d η) (B : I → ℕ) (h : ℝ) (p : I) (i : Fin (B p)) :=
  (C.s p).demand (n p) d i h

def request (C : Climate n d η) (h : ℝ) :=
  R₀ ⊔ report (L := L) (A := A) f out (gradient C B h)

def flatRequest (h : ℝ) := R₀ ⊔ report (L := L) (A := A) f out (fun _ _ => h)

theorem request_mid (C : Climate n d η) :
    Read.Interp (1/2) (flatRequest f out R₀ h) (request f out R₀ C.double h)
      (request f out R₀ C h) :=
  (Read.interp_refl _ _).sup (Read.interp_finset_sup fun p _ =>
    Read.interp_finset_sup fun i _ => Read.interp_tap _ (midpoint (C.demand_pair p i h)))

variable (Y : TreeData L F n (depth n d) J) (Q : Twin A Y.env)
variable (C : Adjusted n d η H c h t)

theorem middle_test (hb : ∀ p, count (n p) d ≤ B p)
    (hi : ∀ p i, Function.Injective ((f p).top i))
    (hd : Drives f out Y Q R₀ d η H)
    {W : World L} {z : W.Val (fun _ => Q.Z)}
    (ha : W.Assigns (fun _ => Q.env) z)
    (hr : W.Sees (request f out R₀ C.toClimate h) (fun i w => Q.r (z i w)))
    (hs : W.Sees (Y.prior H (C.input 0)) (fun i w => Q.f (z i w))) :
    W.Sees (Y.test H (C.input 0) (C.output h)) (fun i w => Q.f (z i w)) := by
  obtain ⟨hx,hv⟩ := World.sees_sup.mp hr
  have hh := (hd C.toClimate 0 C.middle W z ha hx hs).2
  rw [up_zero,neg_zero,World.shift_zero] at hh
  refine World.sees_sup.mpr ⟨hs,(observe L _ _ hs.assigns).mpr fun p i => ?_⟩
  let j := Fin.castLE ((room n C.pos d p).trans (hb p)) i
  have hr' := (report_iff f out _ hx.assigns).mp hv p j
  -- 只用 terminal 的正向推理。高位误差由 Good.high 直接给出，
  -- 因而不必给所有目标加法群 D p i 添加有限性假设。
  have ht := ((hh p).high j).cool (b := up ((C.s p).demand (n p) d j h))
    (fun _ => by simpa [Step.demand] using (C.s p).required (n p) d j h (C.need p))
  refine (hr'.sub ht).of_factors (.of_forall fun a v w hw => hi p j ?_)
  simpa [Pi.sub_apply,Tape.lift,pad,extend,j] using hw

theorem hot_test (hd : Drives f out Y Q R₀ d η H)
    (hm : Y.prior H (C.double.input 0) ≤ Y.prior H (C.double.input t)) :
    Q.both (request f out R₀ C.double h) (Y.prior H (C.double.input 0)) ≤
      Q.both R₀ (Y.prior H (C.double.input t)) := by
  refine Read.le_iff.mpr fun W z hz => ?_
  obtain ⟨ha,hx,hy⟩ := (Q.seen _ _).mp hz
  have hh := (hd C.double t C.upper W z ha hx hy).2
  exact (Q.seen _ _).mpr ⟨ha,World.sees_sup.mpr ⟨hx,
    (report_iff f out _ hx.assigns).mpr (fun p i =>
      (hh p).raised t h (C.finish p) i)⟩,hy.mono hm⟩

end Goldbach.Arithmetic.Joint
end

noncomputable section
namespace Goldbach.Arithmetic.Joint
open OAI.NumberTheory.Beal ProbeCalculus Cone Filter Finset
open Goldbach.Arithmetic.Gradient Gradient.Step
open Real (log)
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} (L : Series u)
variable {I : Type} [Fintype I] (F : I → Type) [∀ p, Field (F p)] [∀ p, Finite (F p)]
variable (n : I → ℕ) {η H h t c : ℝ} {J : Sector} {d : ℕ}

theorem settle {a b q e : ℝ} {x y z X Y : Asymptotic u}
    (hm : Asymptotic.const u a ≤ y - (z+Asymptotic.const u b))
    (hc : X ≤ x + Asymptotic.const u e)
    (hi : (y-z)+(y-z)-((z+Asymptotic.const u q)-z) ≤ Y-X+(X-x)+(X-x)) :
    Asymptotic.const u ((a+b)+(a+b)-q-(e+e)) ≤ Y-X := by
  have hl : Asymptotic.const u (a+b) ≤ y-z := by
    rw [map_add,le_sub_iff_add_le,add_assoc,add_comm (Asymptotic.const u b)]
    exact le_sub_iff_add_le.mp hm
  have hp : X-x ≤ Asymptotic.const u e := sub_le_iff_le_add'.mpr hc
  rw [add_sub_cancel_left] at hi
  rw [map_sub,map_add,sub_le_iff_le_add]
  refine le_trans ?_ (hi.trans (add_le_add (add_le_add le_rfl hp) hp) |>.trans_eq
    (add_assoc (Y-X) _ _))
  rw [map_sub,map_add]
  exact sub_le_sub (add_le_add hl hl) le_rfl

def lowerPrice (η : ℝ) (J : Sector) (d : ℕ) (h t E : ℝ) :=
  J.mass * (2*score F n η d h - 2^d*t*log (Nat.card (Word F n))) - 2*E

theorem simplify (η : ℝ) (J : Sector) (d : ℕ) (h t E c : ℝ) :
    (J.mass*score F n η d h + linear F n d J c) +
      (J.mass*score F n η d h + linear F n d J c) -
      linear F n d J (2*c+t) - (E+E) = lowerPrice F n η J d h t E := by
  unfold linear lowerPrice
  ring

variable {L F n}
variable {R X : Type} [AddCommGroup R] [Finite X] [Nonempty X] {A : Env X}
variable {B : I → ℕ} {D : ∀ p, Fin (B p) → Type} [∀ p i, AddCommGroup (D p i)]
variable (f : ∀ p, Tape R (F p) (D p)) (out : X → R)
variable (R₀ : Read L (fun _ => A)) (T : Fan.Tree η d J)
variable (P : Twin A (make L F n T).env)

set_option maxHeartbeats 900000 in
theorem compare (C : Adjusted n d η H c h t)
    (hb : ∀ p, count (n p) d ≤ B p)
    (hi : ∀ p i, Function.Injective ((f p).top i))
    (hd : Drives f out (make L F n T) P R₀ d η H)
    (hr : P.Recover R₀ H) (sat : Segre.Saturated L) {E : ℝ}
    (hc : R₀.cost ≤ P.right.fee L H + Asymptotic.const u E) :
    Asymptotic.const u (lowerPrice F n η J d h t E) ≤
      (flatRequest f out R₀ h).cost - R₀.cost := by
  have hH := C.middle.2.1
  have ht := C.upper.1
  have hm := val_le L F n T sat c C.cn C.hn C.margin (C.input 0) (C.output h)
    (C.symmetry C.center) (fun p i => C.rev_temp C.center d p i h)
  rw [prior_const L F n T hH C.cn] at hm
  have hmix := mid L F n T H (constLevel n 0) (C.double.input 0) (C.input 0)
    (fun p i => by rw [constLevel,zero_add,C.twice])
  have hh := prior_upper L F n T hH (show 0 ≤ 2*c+t by linarith [C.cn])
    (C.double.input t) (C.double.positive ht) (C.double_symmetry C.center t)
  rw [prior_const L F n T hH (show 0 ≤ 2*c+t by linarith [C.cn])] at hh
  have he := P.floor hr (le_sup_left : R₀ ≤ request f out R₀ C.toClimate h)
    (fun W z => middle_test f out R₀ (make L F n T) P C hb hi hd (W := W) (z := z))
  have hu := hot_test f out R₀ (make L F n T) P C hd
    (prior_up L F n T (fun p i => add_le_add le_rfl ht))
  have hv := P.principle (request_mid f out R₀ C.toClimate) hmix
    (prior_zero L F n T hH) hh he hu
  rw [← simplify F n η J d h t E c]
  exact settle hm hc hv

end Goldbach.Arithmetic.Joint
end
end FileRieszGBBridge

section FileRieszGBDecode
/-!
# 只用不除判别式的增长素数

在每个标签上分别用 Frobenius 还原高段，随后合并所有标签的完整周期。
同一套整数坐标同时恢复新字母以及旧窗。
-/

noncomputable section
namespace Goldbach.Arithmetic.Decode
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter Finset Profile Jets NumberField
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) {W : World L.series}
variable {x y : W.Val (fun _ => 𝓞 K)} {J : Sector} {f : ℝ → ℝ}
variable {t : ℝ} {D : Band}

theorem downshift [Profiles] (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    (hf : Window 0 f) (low : ∀ r, 0 < r → r * f r ≤ κ * Real.log v.resPrime.val)
    (m : ℕ) (hx : L.RealizesProfile W (.full J) f ((frob v)^m • x)) :
    L.RealizesProfile W (.full J) (fun r => f ((v.resPrime.val:ℝ)^m * r)) x := by
  induction m generalizing x with
  | zero => simpa using hx
  | succ m ih =>
    simp_rw [pow_succ,mul_assoc]
    have h := prime_gt v.resPrime
    have hp := pow_pos (one_pos.trans h) m
    apply (realizesProfile_frob_iff (lower K (prisms K)) hk hu (hf.dilate hp) ?_).mpr
    · rw [pow_succ,mul_smul] at hx
      exact ih hx
    · intro r hr
      refine le_trans ?_ (low _ (mul_pos hp hr))
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hr.le (one_le_pow₀ h.le))
        (hf.le (mul_pos hp hr))

variable {E : Type} (S : Finset E) (tag : E → Gal(K/ℚ)) (V : E → Band) (m : E → ℕ)

def Coverage (p : ℕ) (φ : Gal(K/ℚ)) (D : Band) :=
  ∀ σ : Gal(K/ℚ), ∀ r ∈ D, ∃ i ∈ S, tag i = φ^m i * σ ∧ (p:ℝ)^m i*r ∈ V i

theorem right {p : ℕ} {φ : Gal(K/ℚ)} (hc : Coverage S tag V m p φ D) (r : Gal(K/ℚ)) :
    Coverage S (fun i => tag i * r) V m p φ D := by
  intro σ a ha
  obtain ⟨i,hi,he,hm⟩ := hc (σ*r⁻¹) a ha
  refine ⟨i,hi,?_,hm⟩
  change tag i * r = φ ^ m i * σ
  rw [he,mul_assoc,inv_mul_cancel_right]

theorem moved
    (cov : Coverage S tag V m v.resPrime.val (frob v) D)
    (a : E → Band) (ha : ∀ i ∈ S, V i ≤ a i) (b : ℝ) (hb : 0 < b)
    (B : E → Band) (hB : ∀ i ∈ S, (a i).scale b hb ≤ B i) :
    Coverage S tag B m v.resPrime.val (frob v) (D.scale b hb) := by
  intro σ r hr
  obtain ⟨i,hi,he,hh⟩ := cov σ (r/b) ((D.mem_scale b hb).mp hr)
  refine ⟨i,hi,he,hB i hi (((a i).mem_scale b hb).mpr ?_)⟩
  rw [mul_div_assoc]
  exact ha i hi hh

theorem small (ht : 0 ≤ t) (low : t * D.hi ≤ κ * Real.log v.resPrime.val) (hk : 0 < κ)
    (r : ℝ) (hr : 0 < r) :
    r * D.up 0 t r ≤ κ * Real.log v.resPrime.val := by
  by_cases hd : r ∈ D
  · rw [D.up_of_mem _ _ hd,max_eq_right ht,mul_comm]
    exact (mul_le_mul_of_nonneg_left hd.2.le ht).trans low
  rw [D.up_of_notMem _ _ hd,mul_zero]
  exact mul_nonneg hk.le (log_prime_pos _).le

theorem extract (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    (hd : Period v.resPrime D) (ht : 0 ≤ t)
    (hD : t * D.hi ≤ κ * Real.log v.resPrime.val)
    (cov : Coverage S tag V m v.resPrime.val (frob v) D)
    (low : ∀ i ∈ S, t * (V i).hi ≤ κ * Real.log v.resPrime.val)
    (hx : ∀ i ∈ S, L.RealizesProfile W (.full J) ((V i).up 0 t) (tag i • x)) :
    W.At (up t) (fun i w => modO v.resPrime.val (x i w)) := by
  let _ : Profiles := @profiles (@bose Cone.costs)
  refine Jets.period_at (L := L) (W := W) (I := J) (x := x)
    (lower K (prisms K)) hk hu hd ht hD ?_
  intro σ
  let R := S.filter fun i => tag i = (frob v)^m i * σ
  let F (i : E) (r : ℝ) := (V i).up 0 t ((v.resPrime.val:ℝ)^m i * r)
  have hf i : Window 0 (F i) :=
    ((V i).window_up ..).dilate (pow_pos (Nat.cast_pos.mpr v.resPrime.property.pos) _)
  refine ScaledModel.RealizesProfile.of_cover (s := R) (f := F) ?_
    (fun i _ => (hf i).toRadial) (D.window_up ..).toRadial ?_
  · intro i hi
    obtain ⟨hl,he⟩ := mem_filter.mp hi
    refine downshift L hk hu ((V i).window_up ..) (small ht (low i hl) hk) (m i) ?_
    rw [← mul_smul,← he]
    exact hx i hl
  · intro r hr
    by_cases h : r ∈ D
    · obtain ⟨i,hi,he,hu⟩ := cov σ r h
      refine ⟨i,mem_filter.mpr ⟨hi,he⟩,?_⟩
      rw [D.up_of_mem _ _ h]
      exact ((V i).up_of_mem _ _ hu).ge
    obtain ⟨i,hi,he,_⟩ := cov σ D.lo D.lo_mem
    exact ⟨i,mem_filter.mpr ⟨hi,he⟩,(D.up_of_notMem _ _ h).trans_le ((hf i).le hr)⟩

theorem ordinary {p : ℕ} (φ : Gal(K/ℚ))
    (hN : ∀ i ∈ S, Fintype.card Gal(K/ℚ) ∣ m i)
    (cover : ∀ σ : Gal(K/ℚ), ∀ r ∈ D, ∃ i ∈ S, tag i = σ ∧ (p:ℝ)^m i*r ∈ V i) :
    Coverage S tag V m p φ D := by
  intro σ r hr
  obtain ⟨i,hi,he,h⟩ := cover σ r hr
  obtain ⟨k,hk⟩ := hN i hi
  exact ⟨i,hi,by rw [hk,pow_mul,pow_card_eq_one,one_pow,one_mul,he],h⟩

variable {z : W.Val (fun _ => 𝓞 K)}

theorem digits (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    (hd : Period v.resPrime D) (ht : 0 ≤ t)
    (hD : t * D.hi ≤ κ * Real.log v.resPrime.val)
    (cov : Coverage S tag V m v.resPrime.val (frob v) D)
    (low : ∀ i ∈ S, t * (V i).hi ≤ κ * Real.log v.resPrime.val)
    (hx : ∀ i ∈ S, L.RealizesProfile W (.full J) ((V i).up 0 t) (tag i • x))
    {A : Type} (d : W.Val (fun _ => A)) (inj : ∀ᶠ i in L.U, ∀ r w,
      modO v.resPrime.val (x i r) = modO v.resPrime.val (x i w) → d i r = d i w) :
    W.At (up t) d :=
  (extract L S tag V m hk hu hd ht hD cov low hx).of_factors inj

theorem symbol {Y : Type} [Fintype Y] (β : Module.Basis Y ℤ (𝓞 K)) (p : ℕ)
    (a : 𝓞 K) (d : ModO K p) :
    modO p ((p : 𝓞 K) * a + ModO.rep β d) = d := by
  rw [map_add,map_mul,map_natCast,ModO.cast_self,zero_mul,zero_add,ModO.modO_rep]

theorem restore [L.WindowLaws] {ε : ℝ} {σ : Gal(K/ℚ)}
    (hk : 0 < κ) (hε : κ * Real.log v.resPrime.val ≤ D.lo * ε)
    (he : x = (v.resPrime.val : 𝓞 K) • y + z)
    (hx : L.RealizesProfile W (.full J) (D.up 0 t) (σ • x))
    (hz : W.HasTapMod (.full J) t 0 z) :
    L.RealizesProfile W (.full J) (D.up 0 (t-ε)) (σ • y) := by
  have hc : σ • x - σ • z = (v.resPrime.val : 𝓞 K) • (σ • y) := by
    rw [he]
    funext i w
    change σ • ((v.resPrime.val : 𝓞 K) * y i w + z i w) - σ • z i w =
      (v.resPrime.val : 𝓞 K) * (σ • y i w)
    rw [← nsmul_eq_mul,← nsmul_eq_mul,smul_add,smul_comm σ v.resPrime.val,add_sub_cancel_right]
  have hl : L.RealizesProfile W (.full J) (D.up 0 t) (σ • z) := by
    refine ScaledModel.RealizesProfile.up_of_exact ?_ D
    exact World.hasTapMod_of_at (hz.typed.map fun _ a => σ • a)
      (hz.floor.map fun _ a => σ • a) ((hz.at_exact hz.typed).map fun _ a => σ • a) (by simp)
  have ha := hx.sub hl
  have hn : (v.resPrime.val : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr v.resPrime.property.ne_zero
  have hd := (D.window_up 0 t).toRadial
  rw [hc,ScaledModel.RealizesProfile.smul_iff hd hn] at ha
  have hb := (L.val_glob hn).nonneg
  refine ha.mono (hd.tilt hb) (D.window_up ..).toRadial fun r hr => ?_
  by_cases h : r ∈ D
  · rw [D.up_of_mem _ _ h,D.up_of_mem _ _ h]
    refine max_le_max le_rfl (sub_le_sub (le_max_right ..) ?_)
    rw [show v.abv (v.resPrime.val : 𝓞 K) = (v.resPrime.val:ℝ)⁻¹ by
      simpa using v.abv_resPrime,Real.log_inv,neg_neg]
    have hp := mul_nonneg hk.le (log_prime_pos v.resPrime).le
    have he' : 0 ≤ ε := nonneg_of_mul_nonneg_right (hp.trans hε) D.pos
    exact (div_le_iff₀' hr).mpr (hε.trans (mul_le_mul_of_nonneg_right h.1 he'))
  rw [D.up_of_notMem _ _ h]
  exact le_max_left ..

end Goldbach.Arithmetic.Decode
end

/-!
# 一个扇区门保留差向量的前三分之一

Adapted from WidthPart02, OpenAI/math d8a83e95f2784780115951f4e26343f0de305676,
Apache-2.0. Work at the actual child prices instead of widened sites.
-/

noncomputable section
namespace Goldbach.Arithmetic.Decode
open OAI.NumberTheory.Beal ProbeCalculus Cone Filter Finset NumberField WindowPrice
open scoped Classical Matrix

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {K : Type} [Field K] [NumberField K]
variable {g : Angle} {h s t : ℝ} {X Y : Type}
variable {x : W.Val (fun _ => X)} {y : W.Val (fun _ => Y)}

theorem focus (hs : 0 ≤ s) (ht : 0 ≤ t) (hx : W.Typed g.left x) (hy : W.Typed g.right y)
    (hx' : W.At (up s) x) (hy' : W.At (up t) y)
    (hh : 3*h ≤ s+t) (F : X → Y → 𝓞 K) :
    W.HasTapMod g.cut h 0 (fun i w => F (x i w) (y i w)) where
  typed := (hx.mono g.left_le).map₂ (hy.mono g.right_le) (fun _ => F)
  floor := (hx'.cool (b := 0) (by simpa using hs)).map₂
    (hy'.cool (by simpa using ht)) (fun _ => F)
  send φ _ := by
    have he : h ≤ (1-g.η)/2*(s+t) := by
      linarith [mul_le_mul_of_nonneg_right g.small (add_nonneg hs ht)]
    obtain ⟨a,ha,hb,hc⟩ := Fresh.exists_site g hs ht he
    let f := fun i b c => φ i (F b c)
    have hz := (hx.mono g.left_le).map₂ (hy.mono g.right_le) f
    have h₁ := hx'.cool_on (b := a) hx (by simpa using ha)
    have h₂ := hy'.cool_on (b := a) hy (by simpa using hb)
    have h₃ := World.has_tap.mpr ⟨hz,h₁.map₂ h₂ f⟩
    have h₄ : W.At 0 x := hx'.cool (by simpa using hs)
    have h₅ : W.At 0 y := hy'.cool (by simpa using ht)
    rw [← Probe.focus_tap _ g.mid_le] at h₃
    exact (h₃.change_focus g.mid_le (h₄.map₂ h₅ f)).mono
      (Probe.mask_mono g.mid_le (fun r hr => by simpa using hc r hr))

variable {b : ℕ} (S : Stage K b) (a : 𝓞 K)

theorem difference (r r' t t' : Fin b → 𝓞 K) (j : Fin b) :
    S.gate (r'-a • r) t' j + a*S.gate r (t'-a • t) j =
      S.gate r' t' j - a^2*S.gate r t j := by
  simp only [Stage.gate,Stage.mul,Matrix.mulVec_sub,Matrix.mulVec_smul,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

abbrev Vec (K : Type) [Field K] (b : ℕ) := Fin b → 𝓞 K
variable {J : Sector} {a}
variable {r r' t₀ t' o o' : W.Val (fun _ => Vec K b)}

structure Tracks (J : Sector) (a : 𝓞 K) (s : ℝ) (r r' : W.Val (fun _ => Vec K b)) : Prop where
  first : W.Typed J r
  other : W.Typed J r'
  base : W.At 0 r
  floor : W.At 0 r'
  known : W.At (up s) (r'-a • r)

theorem Tracks.typed (hr : Tracks J a s r r') : W.Typed J (r'-a • r) :=
  hr.other.sub (hr.first.map fun _ z => a • z)

theorem exact_gate (hr : Tracks g.left a s r r') (ht : Tracks g.right a s t₀ t')
    (hs : 0 ≤ s) (hh : 3*h ≤ s) (j : Fin b) :
    W.HasTapMod g.cut h 0 (fun i w =>
      S.gate (r' i w) (t' i w) j - a^2 * S.gate (r i w) (t₀ i w) j) := by
  have h₁ := focus hs le_rfl hr.typed ht.other hr.known
    (show W.At (up 0) t' by simpa using ht.floor) (by linarith : 3*h ≤ s+0)
    (fun x y => S.gate x y j)
  have h₂ := focus le_rfl hs hr.first ht.typed
    (show W.At (up 0) r by simpa using hr.base) ht.known (by linarith : 3*h ≤ 0+s)
    (fun x y => a*S.gate x y j)
  exact (h₁.add h₂).congr (.of_forall fun i => funext fun w =>
    difference S a (r i w) (r' i w) (t₀ i w) (t' i w) j)

variable {H : ℝ}

theorem joined (hr : Tracks g.left a s r r') (ht : Tracks g.right a s t₀ t')
    (hs : 0 ≤ s) (hh : 3*h ≤ s) (htop : h ≤ H)
    (ho : W.Typed g.mid o) (ho' : W.Typed g.mid o') (h₀ : W.At 0 o) (h₁ : W.At 0 o')
    (e : ∀ j, W.HasTapMod g.cut H 0 (fun i w => S.gate (r i w) (t₀ i w) j - o i w j))
    (e' : ∀ j, W.HasTapMod g.cut H 0 (fun i w => S.gate (r' i w) (t' i w) j - o' i w j)) :
    Tracks g.mid (a^2) h o o' := by
  refine ⟨ho,ho',h₀,h₁,?_⟩
  refine (World.at_pi (X := fun _ : Fin b => fun _ : ι => 𝓞 K)).mpr fun j => ?_
  have hp := ((exact_gate S hr ht hs hh j).sub ((e' j).mono htop)).add
    (((e j).mono htop).mul_left (a^2))
  have hz : W.HasTapMod g.cut h 0 (fun i w => o' i w j - a^2*o i w j) := by
    refine hp.congr (.of_forall fun i => funext fun w => ?_)
    simp only [Pi.sub_apply,Pi.add_apply]
    ring
  exact hz.at_exact ((ho'.map fun _ x => x j).sub (ho.map fun _ x => a^2*x j))

end Goldbach.Arithmetic.Decode
end
end FileRieszGBDecode

section FileRieszGBLift
/-!
# 从旧字母延伸成独立的新数字

两组内部扇区盒分别接在同一份叶数据上。旧背景用逐门上界，
新背景扣回各独立盒的精确价格。恢复命题保留所有旧输出的差向量。
-/

noncomputable section
namespace Goldbach.Arithmetic
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField WindowPrice Finset
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {b : ℕ}
variable {v : FinPlace K} {κ H t L E D : ℝ} {J : Sector} (M : ScaledModel v κ)
variable (P Q : Pack K b J) (a : 𝓞 K)

structure Lift (H t D E L : ℝ) where
  via : Twin Q.env P.env
  mild : Read M.series (fun _ => P.env)
  budget : (P.base.read M).UB ⊥ ((P.base.read M).cost + Asymptotic.const M.U E)
  spend : (Q.base.read M).cost + Asymptotic.const M.U D ≤
    via.right.fee M.series H + Asymptotic.const M.U E
  leak : (P.mark.read M).UB mild (Asymptotic.const M.U L)
  full : via.Recover (Q.all.read M) H
  recover : ∀ (W : World M.series) (z : W.Val (fun _ => via.Z)),
    W.Assigns (fun _ => via.env) z →
    W.Sees (Q.all.read M) (fun i w => via.r (z i w)) →
    W.Sees (P.base.read M) (fun i w => via.f (z i w)) →
    W.Sees mild (fun i w => via.f (z i w)) ∧ Decode.Tracks J a t
      (fun i w => P.out (via.f (z i w))) (fun i w => Q.out (via.r (z i w)))

namespace Lift
variable {M P Q a}

theorem bound (h : Lift M P Q a H t D E L)
    (T : Read M.series (fun _ => P.env)) (T' : Read M.series (fun _ => Q.env))
    (pull : ∀ (W : World M.series) (x : W.Val (fun _ => P.X)) (y : W.Val (fun _ => Q.X)),
      W.Assigns (fun _ => P.env) x → W.Assigns (fun _ => Q.env) y →
      Decode.Tracks J a t (fun i w => P.out (x i w)) (fun i w => Q.out (y i w)) →
      W.Sees T' y → W.Sees T x) :
    (P.all.read M ⊔ T).cost - (P.base.read M).cost + Asymptotic.const M.U D ≤
      (Q.all.read M ⊔ T').cost - (Q.base.read M).cost +
        Asymptotic.const M.U (L+2*E) := by
  let Y := P.base.read M ⊔ h.mild ⊔ T
  have hb : (P.all.read M ⊔ T).cost ≤ Y.cost + Asymptotic.const M.U L := by
    rw [Pack.all,Test.read_add]
    exact ((h.leak.sup_left (P.base.read M)).sup_right T).cost
  have hl : Y.cost + h.via.right.fee M.series H ≤
      (h.via.both (Q.all.read M ⊔ T') (P.base.read M)).cost := by
    refine h.via.floor h.full le_sup_left ?_
    intro W z hz hx hy
    obtain ⟨hq,hu⟩ := World.sees_sup.mp hx
    obtain ⟨hm,ht⟩ := h.recover W z hz hq hy
    exact World.sees_sup.mpr ⟨World.sees_sup.mpr ⟨hy,hm⟩,pull W _ _ hy.assigns hq.assigns ht hu⟩
  have hh := hl.trans (h.via.ceiling _ _ h.budget)
  have hs := h.spend
  rw [two_mul,map_add,map_add]
  calc
    _ = (P.all.read M ⊔ T).cost + ((Q.base.read M).cost + Asymptotic.const M.U D)
        - (P.base.read M).cost - (Q.base.read M).cost := by abel
    _ ≤ Y.cost + Asymptotic.const M.U L +
        (h.via.right.fee M.series H + Asymptotic.const M.U E)
        - (P.base.read M).cost - (Q.base.read M).cost :=
      sub_le_sub (sub_le_sub (add_le_add hb hs) le_rfl) le_rfl
    _ = Y.cost + h.via.right.fee M.series H + Asymptotic.const M.U L +
        Asymptotic.const M.U E - (P.base.read M).cost - (Q.base.read M).cost := by abel
    _ ≤ (Q.all.read M ⊔ T').cost + ((P.base.read M).cost + Asymptotic.const M.U E) +
        Asymptotic.const M.U L + Asymptotic.const M.U E - (P.base.read M).cost -
        (Q.base.read M).cost := sub_le_sub
          (sub_le_sub (add_le_add (add_le_add hh le_rfl) le_rfl) le_rfl) le_rfl
    _ = _ := by abel

end Lift
end Goldbach.Arithmetic
end

noncomputable section
namespace Goldbach.Arithmetic.Launch
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField WindowPrice Finset
open Goldbach.Arithmetic.Decode
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {b : ℕ}
variable (R : Leaf K b) (β : Module.Basis (K →+* ℂ) ℤ (𝓞 K))
variable (p : ℕ) [NeZero p] (J : Sector)

abbrev Digit (K : Type) [Field K] (p b : ℕ) := Fin b → ModO K p

def grow : Leaf K b :=
  letI := Fintype.ofFinite (ModO K p)
  ⟨R.α × Digit K p b,fun z j => (p : 𝓞 K) * R.sig z.1 j + ModO.rep β (z.2 j)⟩

theorem read_second (x : (grow R β p).α) (j : Fin b) :
    modO p ((grow R β p).sig x j) = x.2 j := by
  -- 此处只取剩余类，无需 K/ℚ 为 Galois 扩张。
  change modO p ((p : 𝓞 K) * R.sig x.1 j + ModO.rep β (x.2 j)) = x.2 j
  rw [map_add,map_mul,map_natCast,ModO.cast_self,zero_mul,zero_add,ModO.modO_rep]

theorem gross (hb : 0 < b) : (grow R β p).width = R.width + Real.log p := by
  have he : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hp := NeZero.pos p
  have hc : Fintype.card (grow R β p).α =
      Fintype.card R.α * (p ^ Module.finrank ℚ K)^b := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (R.α × Digit K p b) = _
    rw [Nat.card_prod,Nat.card_fun,ModO.card,Nat.card_fin,Nat.card_eq_fintype_card]
  rw [Leaf.width,Leaf.width,hc,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  field_simp

def seed : Twin (Env.atom J (grow R β p).α) (Env.atom J R.α) where
  Z := (grow R β p).α
  env := Env.atom J (grow R β p).α
  r := id
  f := Prod.fst
  left := Split.ofEquiv (Equiv.refl _) (fun _ _ _ => Iff.rfl) J
  right := {
    Z := Digit K p b
    other := Env.atom J _
    e := Equiv.refl _
    iso _ _ _ := ⟨fun h => ⟨fun i => congrArg Prod.fst (h i),fun i => congrArg Prod.snd (h i)⟩,
      fun h i => Prod.ext (h.1 i) (h.2 i)⟩
    eq _ := rfl
  }

def gain (K : Type) [Field K] [NumberField K] (b p : ℕ) (J : Sector) (H : ℝ) :=
  J.mass * H * (b * (Module.finrank ℚ K * Real.log p))

theorem seed_cost {ι : Type} {u : Ultrafilter ι} (L : Series u) {H : ℝ} (hH : 0 ≤ H) :
    (seed R β p J).right.fee L H = Asymptotic.const u (gain K b p J H) := by
  change (hot L H (Env.atom J (Digit K p b))).cost = _
  rw [hot,Read.cost_tap_id_atom_up hH,Nat.card_fun,Nat.card_fin,ModO.card,
    Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow]
  rfl

end Goldbach.Arithmetic.Launch
end

noncomputable section
namespace Goldbach.Arithmetic.Pack
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField WindowPrice Finset
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {b : ℕ}
variable {E : Type} [Fintype E] (J : Sector) (R : Leaf K b)
variable (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ)) (q : E → ℕ) (V : E → Band)
variable {v : FinPlace K} {κ : ℝ} (M : ScaledModel v κ) {W : World M.series} {H ε : ℝ}

abbrev live (q : E → ℕ) : Finset E := univ.filter fun e => 0 < q e

def sight (H : ℝ) := (raw J R s q V H).mark.read M

theorem sees_iff {x : W.Val (fun _ => R.α)} :
    W.Sees (sight J R s q V M H) x ↔
      W.Assigns (fun _ => Env.atom J R.α) x ∧ ∀ e ∈ live q, ∀ i,
        M.RealizesProfile W (.full J) ((V e).up 0 H)
          ((s e).tag • fun j w => R.sig (x j w) i) := by
  change W.Sees (Test.read M (∑ e ∈ live q, ∑ i, Test.win (window J R s e i) (V e) H)) x ↔ _
  simp only [Test.read_sum,Test.read_win,World.sees_finset_sup,mem_univ,forall_true_left]
  constructor
  · rintro ⟨ha,h⟩
    refine ⟨ha,fun e he i => ?_⟩
    have hr := (h e he).2 i
    rw [Win.slope_one (w := window J R s e i) rfl,Win.sees_read,Band.lid_zero] at hr
    exact hr.2
  · rintro ⟨ha,h⟩
    refine ⟨ha,fun e he => ⟨ha,fun i => ?_⟩⟩
    rw [Win.slope_one (w := window J R s e i) rfl,Win.sees_read,Band.lid_zero]
    exact ⟨ha,h e he i⟩

def loss (J : Sector) (b : ℕ) (q : E → ℕ) (V : E → Band) (ε : ℝ) :=
  ∑ e ∈ live q, ∑ _i : Fin b, J.mass * (V e).len * ε

theorem price [M.WindowLaws] (H : ℝ) (hε : 0 ≤ ε) :
    (sight J R s q V M H).UB (sight J R s q V M (H-ε))
      (Asymptotic.const M.U (loss J b q V ε)) := by
  change (Test.read M (∑ e ∈ live q, ∑ i, Test.win (window J R s e i) (V e) H)).UB
    (Test.read M (∑ e ∈ live q, ∑ i, Test.win (window J R s e i) (V e) (H-ε))) _
  simp only [Test.read_sum,Test.read_win,loss,map_sum]
  refine Read.ub_finset_sup fun e _ => Read.ub_finset_sup fun i _ => ?_
  exact (window J R s e i).read_ub_top M hε (fun _ _ => by linarith)

end Goldbach.Arithmetic.Pack
end

noncomputable section
namespace Goldbach.Arithmetic.Launch
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField WindowPrice Finset Jets
open Decode Pack
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {b : ℕ}
variable (R : Leaf K b) (β : Module.Basis (K →+* ℂ) ℤ (𝓞 K)) (J : Sector)
variable {v : FinPlace K} {κ H ε : ℝ} (M : ScaledModel v κ) [M.WindowLaws]
variable {E F : Type} [Fintype E] [Fintype F]
variable (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ)) (q : E → ℕ) (V : E → Band)
variable (s' : F → Goldbach.Cubic.Period.Band Gal(K/ℚ)) (q' : F → ℕ) (V' : F → Band)

structure Changes (v : FinPlace K) (κ H ε : ℝ) : Prop where
  pos : 0 < κ
  unram : v.abv (discr K) = 1
  nonneg : 0 ≤ H
  debit : 0 ≤ ε
  old : ∀ e ∈ live q, ∃ i ∈ live q', (s' i).tag = (s e).tag ∧ V e ≤ V' i
  warm : ∀ e ∈ live q, κ * Real.log v.resPrime.val ≤ (V e).lo * ε
  added : ∃ (S : Finset F) (m : F → ℕ) (D : Band),
    S ⊆ live q' ∧ Period v.resPrime D ∧ H*D.hi ≤ κ*Real.log v.resPrime.val ∧
    Coverage S (fun i => (s' i).tag) V' m v.resPrime.val (frob v) D ∧
    ∀ i ∈ S, H*(V' i).hi ≤ κ*Real.log v.resPrime.val

variable {s q V s' q' V'}
variable (C : Changes s q V s' q' V' v κ H ε)
variable {W : World M.series} {z : W.Val (fun _ => (grow R β v.resPrime.val).α)}

include C in
theorem decode
    (hz : W.Sees ((raw J (grow R β v.resPrime.val) s' q' V' H).all.read M) z) :
    W.At (up H) (fun i w => (z i w).2) := by
  obtain ⟨S,m,D,hS,hD,hd,hc,hl⟩ := C.added
  rw [Pack.all,Test.read_add] at hz
  have hf := ((sees_iff J (grow R β v.resPrime.val) s' q' V' M).mp
    (World.sees_sup.mp hz).2).2
  refine (World.at_pi (X := fun _ : Fin b => fun _ : M.ι => ModO K v.resPrime.val)).mpr fun j => ?_
  let x := fun i w => (grow R β v.resPrime.val).sig (z i w) j
  have he := extract M S (fun i => (s' i).tag) V' m (x := x) C.pos C.unram hD C.nonneg hd hc hl
    (fun i hi => hf i (hS hi) j)
  exact he.congr (.of_forall fun i => funext fun w => read_second R β _ (z i w) j)

include C in
set_option maxHeartbeats 1400000 in
theorem rewind
    (hz : W.Sees ((raw J (grow R β v.resPrime.val) s' q' V' H).all.read M) z)
    (hd : W.At (up H) (fun i w => (z i w).2))
    (ha : W.Assigns (fun _ => Env.atom J R.α) (fun i w => (z i w).1)) :
    W.Sees (sight J R s q V M (H-ε)) (fun i w => (z i w).1) := by
  have hu := hz.assigns
  rw [Pack.all,Test.read_add] at hz
  have hf := ((sees_iff J (grow R β v.resPrime.val) s' q' V' M).mp
    (World.sees_sup.mp hz).2).2
  refine (sees_iff J R s q V M).mpr ⟨ha,?_⟩
  intro e he j
  obtain ⟨i,hi,ht,hw⟩ := C.old e he
  have h := hf i hi j
  rw [ht] at h
  let rep : (grow R β v.resPrime.val).α → 𝓞 K := fun y => ModO.rep β (y.2 j)
  let d : W.Val (fun _ => 𝓞 K) := fun k w => rep (z k w)
  have h₀ : W.HasTapMod (.full J) H 0 d :=
    World.hasTapMod_of_at (x := d) (hu.typed (.of_forall fun _ => Env.typed_atom.post rep))
      (hu.zero.map (fun _ => rep)) (hd.map fun _ x => ModO.rep β (x j)) (by simp)
  refine restore M (t := H) (ε := ε) (D := V e) (σ := (s e).tag)
    (x := fun k w => (grow R β v.resPrime.val).sig (z k w) j)
    (y := fun k w => R.sig (z k w).1 j) (z := d) C.pos (C.warm e he) rfl ?_ h₀
  refine h.mono ((V' i).window_up ..).toRadial ((V e).window_up ..).toRadial fun r hr => ?_
  by_cases h : r ∈ V e
  · rw [(V e).up_of_mem _ _ h,(V' i).up_of_mem _ _ (hw h)]
  rw [(V e).up_of_notMem _ _ h]
  exact ((V' i).window_up ..).le hr

include C in
theorem leaf_lift :
    Nonempty (Lift M (raw J R s q V H) (raw J (grow R β v.resPrime.val) s' q' V' H)
      v.resPrime.val H H (gain K b v.resPrime.val J H) 0 (loss J b q V ε)) := by
  refine ⟨⟨seed R β v.resPrime.val J,sight J R s q V M (H-ε),?_,?_,
    price J R s q V M H C.debit,?_,?_⟩⟩
  · change (Test.read M (0 : Test K (Env.atom J R.α))).UB ⊥
      ((Test.read M (0 : Test K (Env.atom J R.α))).cost + _)
    rw [Test.read_zero,Read.cost_bot,map_zero,add_zero]
    exact Read.ub_refl _
  · rw [seed_cost R β _ J _ C.nonneg,map_zero,add_zero]
    change (Test.read M (0 : Test K (Env.atom J (grow R β v.resPrime.val).α))).cost + _ ≤ _
    rw [Test.read_zero,Read.cost_bot,zero_add]
  · intro W z _ hz hx
    have hd := decode R β J M C (z := z) hz
    exact (hx.pair hd).of_factors (.of_forall fun _ _ _ he => he)
  · intro W z ha hq hp
    have hd := decode R β J M C (z := z) hq
    refine ⟨rewind R β J M C hq hd hp.assigns,⟨?_,?_,?_,?_,?_⟩⟩
    · exact hp.assigns.typed (.of_forall fun _ => Env.typed_atom.post R.sig)
    · exact hq.assigns.typed (.of_forall fun _ => Env.typed_atom.post (grow R β _).sig)
    · exact hp.assigns.zero.map fun _ => R.sig
    · exact hq.assigns.zero.map fun _ => (grow R β _).sig
    refine (hd.map (fun _ x j => ModO.rep β (x j))).congr (.of_forall fun i => funext fun w =>
      funext fun j => ?_)
    exact (add_sub_cancel_left _ _).symm

end Goldbach.Arithmetic.Launch
end

noncomputable section
namespace Goldbach.Arithmetic.Lift
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField WindowPrice Finset SectorTap
open Shadow Decode
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
variable [Finite Z] [Nonempty Z] {A : Env X} {B : Env Y} (C : Env Z)
variable {e f : Asymptotic u} {H ℓ : ℝ}

def pair (R : Read L (fun _ => A)) (T : Read L (fun _ => B)) :=
  (R.left (fun _ => B) ⊔ T.right (fun _ => A)).left (fun _ => C)

theorem paired {R R' : Read L (fun _ => A)} {T T' : Read L (fun _ => B)}
    (hr : R.UB R' e) (ht : T.UB T' f) :
    (pair C R T).UB (pair C R' T') (e+f) :=
  ((hr.comap (.of_forall fun _ => Env.local_fst)).sup
    (ht.comap (.of_forall fun _ => Env.local_snd))).comap
      (.of_forall fun _ => Env.local_fst)

theorem pair_bot : pair C (⊥ : Read L (fun _ => A)) (⊥ : Read L (fun _ => B)) = ⊥ := by
  rw [pair,Read.left,Read.left,Read.right,Read.comap_bot (.of_forall fun _ => Env.local_fst),
    Read.comap_bot (.of_forall fun _ => Env.local_snd),sup_bot_eq,
    Read.comap_bot (.of_forall fun _ => Env.local_fst)]

/-- 共同背景收费 z 与其恢复下界抵消。这里只保留左右两项误差和
    新掩码的净损失，与具体的乘法门及坐标盒无关。 -/
private theorem pair_budget {R : Read L (fun _ => A)} {T : Read L (fun _ => B)}
    {Y₀ : Read L (fun _ => (A.prod B).prod C)} {e₀ e₁ z δ : ℝ}
    (hp : R.UB ⊥ (R.cost + Asymptotic.const u e₀))
    (hq : T.UB ⊥ (T.cost + Asymptotic.const u e₁))
    (hy : Y₀.UB ⊥ (Asymptotic.const u (z+δ)))
    (hl : R.cost + T.cost + Asymptotic.const u z ≤ (pair C R T ⊔ Y₀).cost) :
    (pair C R T ⊔ Y₀).UB ⊥
      ((pair C R T ⊔ Y₀).cost + Asymptotic.const u (e₀+e₁+δ)) := by
  have ht := paired C hp hq
  rw [pair_bot] at ht
  have hr := ht.sup hy
  rw [sup_bot_eq] at hr
  refine hr.weaken (le_trans ?_ (add_le_add hl le_rfl))
  apply le_of_eq
  rw [map_add,map_add,map_add]
  ac_rfl

theorem components {R : Read L (fun _ => A)} {T : Read L (fun _ => B)}
    {W : World L} {z : W.Val (fun _ => (X × Y) × Z)} :
    W.Sees (pair C R T) z ↔ W.Assigns (fun _ => (A.prod B).prod C) z ∧
      W.Sees R (fun i w => (z i w).1.1) ∧ W.Sees T (fun i w => (z i w).1.2) := by
  rw [pair,World.sees_left,World.sees_sup,World.sees_left,World.sees_right]
  exact ⟨fun ⟨ha,⟨_,h⟩,_,k⟩ => ⟨ha,h,k⟩,fun ⟨ha,h,k⟩ =>
    ⟨ha,⟨(World.assigns_prod.mp ha).1,h⟩,(World.assigns_prod.mp ha).1,k⟩⟩

variable {K : Type} [Field K] [NumberField K] {b : ℕ}
variable {v : FinPlace K} {κ : ℝ} {M : ScaledModel v κ}
variable {g : Angle} {P : Pack K b g.left} {Q : Pack K b g.right}
variable {V : Type} [Finite V] (β : Module.Basis V ℤ (𝓞 K)) (S : Stage K b)
variable {r r' : Fin b → ℝ} {U : ℝ}

theorem look (P : Pack K b g.left) (Q : Pack K b g.right) :
    (Pack.combine P Q S β r H ℓ).mark.read M =
      pair (Env.atom g.mid (Room V r ℓ)) (P.mark.read M) (Q.mark.read M) := by
  change (Test.read M (P.mark.pull (Pack.left P Q r ℓ) + Q.mark.pull (Pack.right P Q r ℓ))) = _
  rw [Test.read_add,Test.read_pull,Test.read_pull,pair,pull_pair]
  rfl

structure Fits (H U ℓ : ℝ) (r : Fin b → ℝ) (P : Pack K b g.left) (Q : Pack K b g.right) : Prop where
  pos : 0 ≤ H
  limit : 0 ≤ U
  margin : 0 ≤ ℓ
  bot : ∀ j, 0 ≤ r j
  top : ∀ j, r j ≤ U
  bound : ∀ x j i, |(β.equivFun (Pack.value P Q S x j) i : ℝ)| ≤ Real.exp (r j)

variable {E F : ℝ}

set_option maxHeartbeats 1200000 in
theorem carry (h : Fits β S H U ℓ r P Q)
    (hp : (P.base.read M).UB ⊥ ((P.base.read M).cost + Asymptotic.const M.U E))
    (hq : (Q.base.read M).UB ⊥ ((Q.base.read M).cost + Asymptotic.const M.U F)) :
    let X := (Pack.combine P Q S β r H ℓ).base.read M
    X.UB ⊥ (X.cost + Asymptotic.const M.U
      (E+F+excess g.cut (Nat.card (Fin b × V)) H 2 U ℓ)) := by
  dsimp only
  rw [base_read]
  have hh : g.all.hi-g.all.lo ≤ 2 := by linarith [g.all_lo,g.all_hi]
  have hy := cost_upper M.series β r (c := g.cut) (f := Pack.value P Q S)
    hh h.pos h.limit h.margin (Pack.value_typed P Q S) h.bot h.top h.bound
  have hl := Shadow.lower M.series P Q S β r H ℓ h.pos (P.base.read M) (Q.base.read M)
  exact pair_budget (Env.atom g.mid (Room V r ℓ))
    (Y₀ := readings M.series β r (P.env.prod Q.env) g.cut H ℓ (Pack.value P Q S))
    (z := fixed g.mid V r H ℓ) (δ := excess g.cut (Nat.card (Fin b × V)) H 2 U ℓ)
    hp hq hy hl

variable {P' : Pack K b g.left} {Q' : Pack K b g.right}
variable {a : 𝓞 K} {s t D D' E' L₀ L₁ : ℝ}
variable (p : Lift M P P' a H s D E L₀) (q : Lift M Q Q' a H s D' F L₁)

abbrev link (r r' : Fin b → ℝ) (ℓ : ℝ) :
    Twin (Pack.pairEnv (V := V) P' Q' r' ℓ) (Pack.pairEnv (V := V) P Q r ℓ) :=
  (p.via.prod q.via).prod (Twin.independent
    (Env.atom g.mid (Room V r' ℓ)) (Env.atom g.mid (Room V r ℓ)))

set_option maxHeartbeats 1200000 in
theorem paid (h : Fits β S H U ℓ r' P' Q') (r : Fin b → ℝ) :
    ((Pack.combine P' Q' S β r' H ℓ).base.read M).cost + Asymptotic.const M.U (D+D') ≤
      (link (V := V) p q r r' ℓ).right.fee M.series H +
        Asymptotic.const M.U (E+F+excess g.cut (Nat.card (Fin b × V)) H 2 U ℓ) := by
  rw [base_read]
  have hh : g.all.hi-g.all.lo ≤ 2 := by linarith [g.all_lo,g.all_hi]
  have hu := Shadow.upper M.series P' Q' S β r' H ℓ hh h.pos h.limit h.margin
    h.bot h.top h.bound (P'.base.read M) (Q'.base.read M)
  refine (add_le_add hu le_rfl).trans ?_
  change _ ≤ ((p.via.right.prod q.via.right).prod (Split.snd
    (Env.atom g.mid (Room V r' ℓ)) (Env.atom g.mid (Room V r ℓ)))).fee M.series H + _
  rw [Split.fee_prod,Split.fee_prod]
  have he : (Split.snd (Env.atom g.mid (Room V r' ℓ)) (Env.atom g.mid (Room V r ℓ))).fee
      M.series H = Asymptotic.const M.U (fixed g.mid V r' H ℓ) := Read.cost_tap_id_atom_up h.pos
  rw [he,map_add,map_add,map_add,map_add]
  calc
    _ = ((P'.base.read M).cost + Asymptotic.const M.U D +
        ((Q'.base.read M).cost + Asymptotic.const M.U D')) +
        (Asymptotic.const M.U (fixed g.mid V r' H ℓ) +
        Asymptotic.const M.U (excess g.cut (Nat.card (Fin b × V)) H 2 U ℓ)) := by abel
    _ ≤ _ := (add_le_add (add_le_add p.spend q.spend) le_rfl).trans_eq (by abel)

theorem bands (P : Pack K b g.left) (Q : Pack K b g.right)
    {W : World M.series} {z : W.Val (fun _ => (P.X × Q.X) × Room V r ℓ)}
    (hz : W.Sees ((Pack.combine P Q S β r H ℓ).all.read M) z) :
    W.Sees (P.all.read M) (fun i w => (z i w).1.1) ∧
      W.Sees (Q.all.read M) (fun i w => (z i w).1.2) ∧
      W.Sees (readings M.series β r (P.env.prod Q.env) g.cut H ℓ (Pack.value P Q S)) z := by
  rw [all_read,branch] at hz
  obtain ⟨ha,hr⟩ := World.sees_sup.mp hz
  obtain ⟨hx,hy⟩ := World.sees_sup.mp (World.sees_left.mp ha).2
  exact ⟨(World.sees_left.mp hx).2,(World.sees_right.mp hy).2,hr⟩

theorem hot_link (r r' : Fin b → ℝ) (ℓ : ℝ) :
    (link (V := V) p q r r' ℓ).Recover ((Pack.combine P' Q' S β r' H ℓ).all.read M) H := by
  intro W z ha he hx
  obtain ⟨hu,hv,hw⟩ := bands β S P' Q' he
  have ht := World.assigns_prod.mp (World.assigns_prod.mp ha).1
  have h₁ := p.full W (fun i w => (z i w).1.1) ht.1 hu (hx.map fun _ x => x.1.1)
  have h₂ := q.full W (fun i w => (z i w).1.2) ht.2 hv (hx.map fun _ x => x.1.2)
  have hr := room_at β (Pack.value_typed P' Q' S) hw le_rfl
    ((h₁.pair h₂).map fun _ x => (p.via.r x.1,q.via.r x.2))
  exact (h₁.pair h₂).pair (hr.pair (hx.map fun _ y => y.2))

set_option maxHeartbeats 1100000 in
def combine (h : Fits β S H U ℓ r P Q) (h' : Fits β S H U ℓ r' P' Q')
    (hs : 0 ≤ s) (hh : 3*t ≤ s) (htop : t ≤ H) :
    Lift M (Pack.combine P Q S β r H ℓ) (Pack.combine P' Q' S β r' H ℓ)
      (a^2) H t (D+D') (E+F+excess g.cut (Nat.card (Fin b × V)) H 2 U ℓ) (L₀+L₁) where
  via := link (V := V) p q r r' ℓ
  mild := pair (Env.atom g.mid (Room V r ℓ)) p.mild q.mild
  budget := carry β S h p.budget q.budget
  spend := paid β S p q h' r
  leak := by
    rw [look,map_add]
    exact paired _ p.leak q.leak
  full := hot_link β S p q r r' ℓ
  recover := by
    intro W z ha he hx
    have hw₀ := he.assigns
    have hv₀ := hx.assigns
    obtain ⟨h₁,h₂,hw⟩ := bands β S P' Q' he
    obtain ⟨k₁,k₂,hv⟩ := strands β P Q S hx
    have ht := World.assigns_prod.mp (World.assigns_prod.mp ha).1
    obtain ⟨hu₁,hu₂⟩ := p.recover W (fun i w => (z i w).1.1) ht.1 h₁ k₁
    obtain ⟨hj₁,hj₂⟩ := q.recover W (fun i w => (z i w).1.2) ht.2 h₂ k₂
    refine ⟨(components _).mpr ⟨hv₀,hu₁,hj₁⟩,?_⟩
    have hxr := hv₀.typed (.of_forall fun _ => (Pack.combine P Q S β r H ℓ).typed)
    have hyr := hw₀.typed (.of_forall fun _ => (Pack.combine P' Q' S β r' H ℓ).typed)
    have hxo := hv₀.zero.map (fun _ => (Pack.combine P Q S β r H ℓ).out)
    have hyo := hw₀.zero.map (fun _ => (Pack.combine P' Q' S β r' H ℓ).out)
    have hv' := ((sees M.series β r (Pack.value_typed P Q S)).mp hv).2
    have hw' := ((sees M.series β r' (Pack.value_typed P' Q' S)).mp hw).2
    exact Decode.joined S hu₂ hj₂ hs hh htop hxr hyr hxo hyo hv' hw'

end Goldbach.Arithmetic.Lift
end
end FileRieszGBLift
