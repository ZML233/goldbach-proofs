import Conjectures.Erdos.Oai14OrderTriple.Column
import Conjectures.Erdos.Oai14OrderTriple.Volume

/-
SPDX-License-Identifier: Apache-2.0
Separate the two dual readings of a common linear form into moments.
The slope is the same after evaluating the coefficients at their
respective branches.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine
open Real NumberField TrivSqZeroExt
open scoped Classical

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] (F : Fontaine p)

def coord (x : F.R K) (τ : Branch p K) := (F.basis K).repr x τ

lemma coord_mul (R : F.A) (x : F.R K) (τ : Branch p K) :
    coord F (F.incl K R * x) τ = R * coord F x τ := by
  unfold coord Fontaine.incl
  rw [← Algebra.smul_def R x]
  rw [map_smul,Finsupp.smul_apply]
  rfl

lemma coord_sum (x : F.R K) :
    ∑ τ, F.incl K (coord F x τ) * F.const K (arithBasis p K τ) = x := by
  refine Eq.trans ?_ ((F.basis K).sum_repr x)
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Algebra.smul_def _ (F.basis K τ), F.basis_apply]
  rfl

lemma read_val (m : ℕ) (σ : Branch p K) (x : F.R K) :
    F.ev m σ x = moment σ (fun τ => F.θ (F.frob m (coord F x τ))) := by
  conv => lhs; rw [← coord_sum F x,map_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [map_mul,F.ev_incl,F.ev_const,mul_comm]
  rfl

lemma read_der (m : ℕ) (σ : Branch p K) (x : F.R K) :
    snd (F.dualEv m σ x) = moment σ (fun τ => snd (F.dual (F.frob m (coord F x τ)))) := by
  conv => lhs; rw [← coord_sum F x,map_sum,snd_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [map_mul,DualNumber.snd_mul,F.dualEv_incl,F.dualEv_const]
  simp [mul_comm]

def line (a b : 𝓞 K) (x y : F.R K) := F.const K a*x + F.const K b*y
def valVec (m : ℕ) (s : ℂ_[p]) (x y : F.R K) (τ : Branch p K) :=
  first F s (F.frob m (coord F x τ)) (F.frob m (coord F y τ))
def derVec (m : ℕ) (s : ℂ_[p]) (x y : F.R K) (τ : Branch p K) :=
  second F s (F.frob m (coord F x τ)) (F.frob m (coord F y τ))

lemma moment_line (σ : Branch p K) (a s : ℂ_[p]) (x y : Branch p K → ℂ_[p]) :
    a * moment σ x + a*s * moment σ y = a * moment σ (fun i => x i+s*y i) := by
  unfold moment
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable {σ : Branch p K} {a b : 𝓞 K} {s : ℂ_[p]}

lemma line_val (m : ℕ) (h : σ b = σ a * s) (x y : F.R K) :
    F.ev m σ (line F a b x y) = σ a * moment σ (valVec F m s x y) := by
  rw [line,map_add,map_mul,map_mul,F.ev_const,F.ev_const,h,read_val F m σ x,read_val F m σ y]
  exact moment_line ..

lemma line_der (m : ℕ) (h : σ b = σ a * s) (x y : F.R K) :
    snd (F.dualEv m σ (line F a b x y)) = σ a * moment σ (derVec F m s x y) := by
  rw [line,map_add,map_mul,map_mul,snd_add,
    DualNumber.snd_mul,DualNumber.snd_mul,F.dualEv_const,F.dualEv_const,h]
  simp only [fst_mk,snd_mk,zero_mul,add_zero,read_der]
  exact moment_line ..

variable [IsGalois ℚ K]

lemma line_second (m : ℕ) (h : σ b = σ a * s) (x y z : F.R K)
    (hz : line F a b x y = F.eta m σ * z) :
    F.ev m σ z = -(F.ev m σ ((F.prism K).coeta (m,σ)) * (σ a * moment σ (derVec F m s x y))) := by
  let c : F.R K := (F.prism K).coeta (m,σ)
  have hc : c * F.eta m σ = F.xi K m := (F.prism K).coeta_mul (m,σ)
  have he : c * line F a b x y = F.xi K m * z := by rw [hz,← mul_assoc,hc]
  have hl : F.ev m σ (line F a b x y) = 0 := by rw [hz,map_mul,F.ev_eta,zero_mul]
  have H := congrArg (fun u => snd (F.dualEv m σ u)) he

  rw [map_mul,map_mul,DualNumber.snd_mul,DualNumber.snd_mul,F.dualEv_xi,
    F.fst_dualEv,F.fst_dualEv,hl,F.fst_dualEv,line_der F m h x y] at H
  apply neg_injective
  rw [neg_neg]
  symm
  simpa using H

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
The row is given before applying the branch, so its two images
are constant across the branch set. One more branch divisor
annihilates the corresponding moment.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine
open Real NumberField
open scoped Classical

structure Row (p : Nat.Primes) (K : Type) [Field K] where
  a : Branch p K → 𝓞 K
  b : Branch p K → 𝓞 K
  A : ℂ_[p]
  s : ℂ_[p]
  nz : A ≠ 0
  left (σ : Branch p K) : σ (a σ) = A
  right (σ : Branch p K) : σ (b σ) = A*s

namespace Row
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
  (L : Row p K) (F : Fontaine p)

def out (x y : F.R K) (σ : Branch p K) := line F (L.a σ) (L.b σ) x y

def vec (m j : ℕ) (x y : F.R K) :=
  if j = 0 then valVec F m L.s x y else derVec F m L.s x y

def charge (m : ℕ) := -log ‖L.A‖ / (p.val:ℝ)^m

variable [IsGalois ℚ K] {m j : ℕ} {σ : Branch p K} {x y z : F.R K}

lemma read_eq (hj : j ≤ 1) (h : L.out F x y σ = F.eta m σ ^ j * z) :
    F.ev m σ z = (-F.ev m σ ((F.prism K).coeta (m,σ)))^j *
      (L.A * moment σ (L.vec F m j x y)) := by
  have hb : σ (L.b σ) = σ (L.a σ) * L.s := by rw [L.left,L.right]
  interval_cases j
  · rw [pow_zero,one_mul] at h
    rw [← h,out,line_val F m hb,L.left,pow_zero,one_mul]
    rfl
  · rw [pow_one] at h
    rw [line_second F m hb x y z h,L.left,pow_one,neg_mul]
    rfl

lemma read_null (hj : j ≤ 1) (h : F.eta m σ ^ (j+1) ∣ L.out F x y σ) :
    moment σ (L.vec F m j x y) = 0 := by
  obtain ⟨z,hz⟩ := h
  rw [pow_succ,mul_assoc] at hz
  have H := L.read_eq F hj hz
  rw [map_mul,F.ev_eta,zero_mul] at H
  have hn : F.ev m σ ((F.prism K).coeta (m,σ)) ≠ 0 := (F.prism K).ev_coeta_self (m,σ)
  exact (mul_eq_zero.mp ((mul_eq_zero.mp H.symm).resolve_left
    (pow_ne_zero j (neg_ne_zero.mpr hn)))).resolve_left L.nz

lemma vec_null (hj : j ≤ 1) (h : ∀ σ, F.eta m σ ^ (j+1) ∣ L.out F x y σ) :
    L.vec F m j x y = 0 := moment_zero fun σ => L.read_null F hj (h σ)

lemma read_price (hj : j ≤ 1) {b : ℝ} (hb : ∀ τ, VBound p (L.vec F m j x y τ) b)
    {S : Finset (Branch p K)} (hS : ∀ τ ∈ S, F.eta m τ ^ (j+1) ∣ L.out F x y τ)
    (h : L.out F x y σ = F.eta m σ ^ j * z) (hn : F.ev m σ z ≠ 0) :
    (b * threshold p m + L.charge m) +
      j * (F.prism K).w (m,σ) ((F.prism K).coeta (m,σ)) +
      ∑ τ ∈ S, (F.prism K).w (m,σ) (F.eta m τ) ≤ (F.prism K).w (m,σ) z := by
  have he := L.read_eq F hj h
  have hu := hn
  rw [he] at hu
  have ht := right_ne_zero_of_mul hu
  have hd := right_ne_zero_of_mul ht
  have hl := padded F m hb (fun τ hτ => L.read_null F hj (hS τ hτ)) σ hd
  change _ ≤ -log ‖F.ev m σ z‖ / (p.val:ℝ)^m
  rw [he,norm_mul,log_mul (norm_ne_zero_iff.mpr (left_ne_zero_of_mul hu))
    (norm_ne_zero_iff.mpr ht),norm_mul,log_mul (norm_ne_zero_iff.mpr L.nz)
    (norm_ne_zero_iff.mpr hd),norm_pow,norm_neg,log_pow]
  unfold charge
  change _ + (j:ℝ) * (-log ‖F.ev m σ ((F.prism K).coeta (m,σ))‖ / (p.val:ℝ)^m) + _ ≤ _
  simp only [div_eq_mul_inv] at hl ⊢
  linarith only [hl]

end Row
end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
Schedule one complete layer in an ordered fibre of the index set.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Prism
open NumberField
open scoped Classical

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
variable {κ ι β : Type} {s : κ → Slot p K} {t : κ → ℕ} {U : P.Space κ}

lemma Route.one {i : κ} {d : ℝ} (h : P.Claim s U t i d) :
    P.Route s U (bump t i) t d := by
  simpa only [add_zero] using Route.add (q:=bump t i)
    (show t i < bump t i i by simp) h .finish

def across (β : Type) (t : ι → ℕ) (i : ι × β) := t i.1

lemma Route.each [Fintype β] [LinearOrder β]
    {s : ι × β → Slot p K} {U : P.Space (ι × β)} (t : ι → ℕ) (i : ι)
    (d : β → ℝ) (h : ∀ (u : ι × β → ℕ) (j : β),
        across β t ≤ u → u (i,j) = t i → (∀ k < j, t i < u (i,k)) →
        P.Claim s U u (i,j) (d j)) :
    P.Route s U (across β (bump t i)) (across β t) (∑ j,d j) := by
  let stage (S : Finset β) (k : ι × β) := if k.1 = i ∧ k.2 ∈ S then t i+1 else t k.1
  have aux (S : Finset β) (hS : ∀ a ∈ S, ∀ k < a, k ∈ S) :
      P.Route s U (stage S) (across β t) (∑ j ∈ S, d j) := by
    induction S using Finset.induction_on_max with
    | empty =>
      rw [show stage ∅ = across β t by ext; simp [stage,across],Finset.sum_empty]
      exact .finish
    | insert j S hlt ih =>
      have hn : j ∉ S := fun e => (hlt j e).false
      have ha := ih fun a ha k hk =>
        (Finset.mem_insert.mp (hS a (Finset.mem_insert_of_mem ha) k hk)).resolve_left
          (ne_of_lt (hk.trans (hlt a ha)))
      have h₀ : across β t ≤ stage S := by
        rintro ⟨a,b⟩
        by_cases he : a = i
        · subst a
          simp only [across,stage]
          split <;> omega
        simp [across,stage,he]
      have hc := h (stage S) j h₀ (by simp [stage,hn]) (fun k hk => by
        have hm := (Finset.mem_insert.mp (hS j (Finset.mem_insert_self ..) k hk)).resolve_left
          (ne_of_lt hk)
        simp [stage,hm])
      have he : stage (insert j S) = bump (stage S) (i,j) := by
        funext ⟨a,b⟩
        by_cases hi : a = i
        · subst a
          by_cases hj : b = j
          · subst b; simp [stage,bump,hn]
          simp [stage,bump,hj]
        simp [stage,bump,hi]
      rw [he,Finset.sum_insert hn,add_comm]
      exact ha.join (le_bump _ _) (Route.one hc)
  rw [show across β (bump t i) = stage Finset.univ by
    funext ⟨a,b⟩; simp [across,bump,stage]]
  exact aux _ (by simp)

end OAI.NumberTheory.Beal.Jets.Prism
end

/-
SPDX-License-Identifier: Apache-2.0
Lifting a bound on a scalar reading to an entire batch of embeddings.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open Real NumberField
open scoped Classical
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
  {ι : Type} (F : Fontaine p) (s : ℂ_[p]) (R : F.A) (m : ι → ℕ)

def tap (r j : ℕ) (z t : F.A) :=
  if j = 0 then first F s (F.frob r (R*z)) (F.frob r t)
  else second F s (F.frob r (R*z)) (F.frob r t)

def Test (q : ι → ℕ) (i : ι) (b : ℝ) :=
  ∀ z t : F.A, (∀ k, ∀ j < q k, tap F s R (m k) j z t = 0) →
    VBound p (tap F s R (m i) (q i) z t) b

def slots (p : Nat.Primes) (K : Type) [Field K] (m : ι → ℕ)
    (i : ι × Branch p K) : Slot p K := (m i.1,i.2)

namespace Row
variable (L : Row p K)

lemma vec_coord (r j : ℕ) (x y : F.R K) (τ : Branch p K) :
    L.vec F r j (F.incl K R * x) y τ =
      tap F L.s R r j (coord F x τ) (coord F y τ) := by
  by_cases h : j = 0 <;> simp [vec,h,tap,valVec,derVec,coord_mul]

variable [IsGalois ℚ K] {U : (F.prism K).Space (ι × Branch p K)}

def Range (U : (F.prism K).Space (ι × Branch p K)) : Prop :=
  ∀ v ∈ U, ∃ x y : F.R K, ∀ i σ, v (i,σ) = L.out F (F.incl K R*x) y σ

variable {F R m L} {t : ι → ℕ} {i : ι} {b : ℝ}
lemma batch [LinearOrder (Branch p K)] (hU : L.Range F R U) (ht : ∀ i, t i ≤ 2)
    (hi : t i ≤ 1) (hb : Test F L.s R m t i b) :
    (F.prism K).Route (slots p K m) U (across (Branch p K) (bump t i)) (across _ t)
      (Fintype.card (Branch p K) * (b * threshold p (m i) + L.charge (m i)) +
        (2*t i+1) * (F.prism K).diag (m i)) := by
  let P := F.prism K
  let β := Branch p K
  let cost (σ : Branch p K) :=
    (b * threshold p (m i) + L.charge (m i)) +
      t i * P.w (m i,σ) (P.coeta (m i,σ)) +
      ∑ τ ∈ Finset.univ.filter (· < σ), P.link (m i,σ) (m i,τ)
  have he : ∑ σ,cost σ = Fintype.card β * (b * threshold p (m i) + L.charge (m i)) +
      (2*t i+1) * P.diag (m i) := by
    unfold cost
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,← Finset.mul_sum,← P.diag_eq]
    unfold Prism.diag β
    ring
  rw [← he]
  refine Route.each t i cost fun u σ hu heq hprev v hv hrel a ha hn => ?_
  obtain ⟨x,y,hxy⟩ := hU v hv
  let X := F.incl K R*x
  have wall (k) (τ) : F.eta (m k) τ ^ u (k,τ) ∣ L.out F X y τ := by
    rw [← hxy]
    exact hrel (k,τ)
  have hb' (τ) : VBound p (L.vec F (m i) (t i) X y τ) b := by
    rw [show X = F.incl K R*x from rfl,L.vec_coord]
    refine hb _ _ fun k j hj => ?_
    rw [← L.vec_coord]
    have hn' := L.vec_null F (x:=X) (y:=y) (m:=m k) (j:=j)
      (by have := ht k; omega) (fun τ =>
        (pow_dvd_pow _ (le_trans hj (hu (k,τ)))).trans (wall k τ))
    exact congrFun hn' τ
  rw [heq,hxy] at ha
  exact L.read_price F hi hb' (S:=Finset.univ.filter (· < σ))
    (fun τ hτ => (pow_dvd_pow _ (hprev τ (Finset.mem_filter.mp hτ).2)).trans (wall i τ)) ha hn

end Row
end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
Successive scalar tests produce a route. Joint layers include the
square of the order in the discriminant contribution.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open Real NumberField
open scoped Classical
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
  {ι : Type} (F : Fontaine p) (s : ℂ_[p]) (R : F.A) (m : ι → ℕ)

inductive Plays : (ι → ℕ) → ℝ → Prop where
  | start : Plays 0 0
  | step {t : ι → ℕ} {d b : ℝ} {i : ι} (h : Plays t d) (hi : t i ≤ 1)
      (hb : Test F s R m t i b) : Plays (bump t i) (d+b*threshold p (m i))
  | lower {t : ι → ℕ} {c d : ℝ} (h : Plays t d) (hc : c ≤ d) : Plays t c

variable {F s R m} {t : ι → ℕ} {d b : ℝ} {i : ι}
lemma Plays.le_two (h : Plays F s R m t d) (k) : t k ≤ 2 := by
  induction h with
  | start => exact Nat.zero_le _
  | @step t _ _ i _ hi _ ih =>
    by_cases he : k = i
    · rw [he,bump_self]; omega
    rw [bump_other _ he]; exact ih
  | lower _ _ ih => exact ih

variable [Fintype ι]

lemma sum_at_bump (t : ι → ℕ) (i : ι) (g : ι → ℕ → ℝ) :
    ∑ k,g k (bump t i k) = (∑ k, g k (t k)) + (g i (t i+1)-g i (t i)) := by
  have he (k : ι) : g k (bump t i k) =
      g k (t k)+(if k = i then g i (t i+1)-g i (t i) else 0) := by
    by_cases h : k = i
    · subst k; simp
    simp [bump_other _ h,h]
  simp [he,Finset.sum_add_distrib]

variable [IsGalois ℚ K]
def Row.addition (L : Row p K) (F : Fontaine p) (m : ι → ℕ) (q : ι → ℕ) :=
  ∑ i, ((Fintype.card (Branch p K) : ℝ) * (q i : ℝ) * L.charge (m i) +
    (q i : ℝ)^2 * (F.prism K).diag (m i))

lemma Plays.route [LinearOrder (Branch p K)] {L : Row p K}
    {U : (F.prism K).Space (ι × Branch p K)}
    (h : Plays F L.s R m t d) (hU : L.Range F R U) :
    (F.prism K).Route (slots p K m) U (across (Branch p K) t) 0
      (Fintype.card (Branch p K) * d + L.addition F m t) := by
  induction h with
  | start =>
    rw [show across (Branch p K) (0 : ι → ℕ) = 0 from rfl]
    simp only [Row.addition,Pi.zero_apply,Nat.cast_zero,mul_zero,zero_pow (by decide : 2 ≠ 0),
      zero_mul,add_zero,Finset.sum_const_zero]
    exact .finish
  | @step t d b i h hi hb ih =>
    have ha := L.batch hU h.le_two hi hb
    refine (ih.join ha.ordered ha).lower ?_
    unfold Row.addition
    rw [sum_at_bump _ _ (fun k u => (Fintype.card (Branch p K):ℝ)*(u:ℝ)*L.charge (m k) +
      (u:ℝ)^2 * (F.prism K).diag (m k)),Nat.cast_add,Nat.cast_one]
    exact le_of_eq (by ring)
  | lower _ hc ih =>
    exact ih.lower (add_le_add_left (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)) _)

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
Rebase a column at any initial Frobenius index. Only the action
on the distinguished multiplicative monoid is required.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open Real
variable {p : Nat.Primes} (F : Fontaine p) (u : ℕ)

def rebase : Fontaine p := { F with
  frob k := (F.frob u).symm.trans (F.frob (u+k))
  frob_mem k x h := by
    change (F.frob u) ((F.frob (u+k)).symm x) ∈ F.T
    rw [F.frob_teich _ (F.frob_mem _ h)]
    exact F.T.pow_mem (F.frob_mem _ h) _
  frob_teich k x h := by
    change F.frob (u+k) ((F.frob u).symm x) = _
    have h' := F.frob_mem u h
    rw [F.frob_teich _ h',pow_add,pow_mul,← F.frob_teich _ h',(F.frob u).apply_symm_apply]
}

lemma rebase_zero (x : F.A) : (rebase F u).frob 0 x = x := (F.frob u).apply_symm_apply x

lemma rebase_add (x : F.A) (k : ℕ) :
    F.frob (u+k) x = (rebase F u).frob k (F.frob u x) := by
  change _ = F.frob (u+k) ((F.frob u).symm (F.frob u x))
  rw [RingEquiv.symm_apply_apply]

variable (s : ℂ_[p]) (R : F.A)

lemma tap_zero (z t : F.A) :
    tap F s R u 0 z t = first (rebase F u) s (F.frob u R * F.frob u z) (F.frob u t) := by
  rw [tap,ite_eq_left rfl,map_mul]; rfl

lemma tap_one (z t : F.A) :
    tap F s R u 1 z t = second (rebase F u) s (F.frob u R * F.frob u z) (F.frob u t) := by
  rw [tap,ite_eq_right one_ne_zero,map_mul]; rfl

lemma tap_aux (k : ℕ) (z t : F.A) :
    tap F s R (u+k) 0 z t =
      first (rebase F u) s ((rebase F u).frob k (F.frob u R * F.frob u z))
        ((rebase F u).frob k (F.frob u t)) := by
  rw [tap,ite_eq_left rfl,rebase_add F u,rebase_add F u,map_mul]; rfl

lemma tap_aux' (k : ℕ) (z t : F.A) :
    tap F s R (u+k) 1 z t =
      second (rebase F u) s ((rebase F u).frob k (F.frob u R * F.frob u z))
        ((rebase F u).frob k (F.frob u t)) := by
  rw [tap,ite_eq_right one_ne_zero,rebase_add F u,rebase_add F u,map_mul]; rfl

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
The five local configurations of a single trajectory of frequencies.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open Real
open scoped Classical
variable {p : Nat.Primes} {ι : Type} {F : Fontaine p} {s : ℂ_[p]} {R : F.A}
  {m : ι → ℕ} {t : ι → ℕ} {i j k : ι} {g a b x d : ℝ}

def once (i : ι) : ι → ℕ := bump 0 i
def twice (i : ι) := bump (once i) i

lemma source_mem (F : Fontaine p) (u : ℕ) {R : F.A} (hR : R ∈ F.T) :
    F.frob u R ∈ (rebase F u).T := by
  rw [F.frob_teich _ hR]
  exact F.T.pow_mem hR _

lemma One.play (h : One (rebase F (m i)) s x g)
    (hR : R ∈ F.T) (hv : VExact p (F.atShift (m i) R) x) :
    Plays F s R m (once i) ((g+x/2)*threshold p (m i)) := by
  rw [← zero_add ((g+x/2)*_)]
  refine Plays.start.step (by exact Nat.zero_le _) (fun z t _ => ?_)
  rw [Pi.zero_apply,tap_zero]
  exact h _ (source_mem F _ hR) hv _ _

lemma PairBound.play (h : PairBound (rebase F (m i)) s (F.frob (m i) R) a b) :
    Plays F s R m (twice i) ((a+b)*threshold p (m i)) := by
  have h₁ : Plays F s R m (once i) (a*threshold p (m i)) := by
    rw [← zero_add (a*_)]
    refine Plays.start.step (by exact Nat.zero_le _) (fun z t _ => ?_)
    rw [Pi.zero_apply,tap_zero]
    exact h.one ..
  rw [add_mul]
  refine h₁.step (by simp [once]) (fun z t hz => ?_)
  have he := hz i 0 (by simp [once])
  rw [tap_zero] at he
  rw [show once i i = 1 by simp [once],tap_one]
  exact h.two _ _ he

lemma Two.play (h : Two (rebase F (m i)) s x g)
    (hR : R ∈ F.T) (hv : VExact p (F.atShift (m i) R) x) :
    Plays F s R m (twice i) ((g+x)*threshold p (m i)) := by
  obtain ⟨a,b,hb,he⟩ := h _ (source_mem F _ hR) hv
  exact hb.play.lower (mul_le_mul_of_nonneg_right (by linarith) (threshold_pos ..).le)

lemma tap_both {z y : F.A} (h : 2 ≤ t i)
    (hz : ∀ k, ∀ j < t k, tap F s R (m k) j z y = 0) :
    Both (rebase F (m i)) s (F.frob (m i) R * F.frob (m i) z) (F.frob (m i) y) := by
  exact ⟨(tap_zero ..).symm.trans (hz i 0 (by omega)),
    (tap_one ..).symm.trans (hz i 1 (by omega))⟩

lemma Next.play {r : ℕ} (h : Next (rebase F (m i)) s (F.frob (m i) R) x r g)
    (hm : m j = m i + r) (hprev : Plays F s R m t d) (hi : 2 ≤ t i) (hj : t j = 0) :
    Plays F s R m (bump t j) (d+(g+x/2)*threshold p (m i)) := by
  have ht : (g+x/2)*threshold p (m i) = ((p.val^r:ℕ) * (g+x/2))*threshold p (m j) := by
    rw [hm,threshold,threshold,pow_add,Nat.cast_pow]
    have hp := p.prop.pos
    field_simp
  rw [ht]
  refine hprev.step (by omega) fun z y hz => ?_
  rw [hj,hm,tap_aux]
  exact h _ _ (tap_both hi hz)

lemma Three.play (h : Three (rebase F (m i)) s x g)
    (hR : R ∈ F.T) (hv : VExact p (F.atShift (m i) R) x)
    (hm : m j = m i+1) :
    Plays F s R m (bump (twice i) j) ((g+3*x/2)*threshold p (m i)) := by
  obtain ⟨a,b,r,hb,hr,he⟩ := h _ (source_mem F _ hR) hv
  have hn : j ≠ i := fun h' => by subst j; omega
  have ht := hr.play hm hb.play (by simp [twice,once]) (by simp [twice,once,bump_other _ hn])
  refine ht.lower ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (threshold_pos ..).le

lemma Extra.play (h : Extra (rebase F (m i)) s x g)
    (hR : R ∈ F.T) (hv : VExact p (F.atShift (m i) R) x)
    (hm : m j = m i+1) (hk : m k = m i+2) :
    Plays F s R m (bump (bump (twice i) j) k) ((g+2*x)*threshold p (m i)) := by
  obtain ⟨a,b,r,r',hb,hr,hr',he⟩ := h _ (source_mem F _ hR) hv
  have hn : j ≠ i := fun h' => by subst j; omega
  have hl : k ≠ i := fun h' => by subst k; omega
  have hu : k ≠ j := fun h' => by subst k; omega
  have ht := hr.play hm hb.play (by simp [twice,once]) (by simp [twice,once,bump_other _ hn])
  have ht' := hr'.play hk ht (by simp [bump_other _ hn.symm,twice,once])
    (by simp [bump_other _ hu,bump_other _ hl,twice,once])
  refine ht'.lower ?_
  rw [← add_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (threshold_pos ..).le

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
The paired order-two trajectory uses zero shift in the flag.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open Real
open scoped Classical
variable {p : Nat.Primes} {ι : Type} {F : Fontaine p} {s : ℂ_[p]}
  {m : ι → ℕ} {i j : ι} {g : ℝ}

lemma Four.play (h : Four (rebase F (m i)) s g) (hm : m j = m i+1) :
    Plays F s 1 m (bump (bump (twice i) j) j) (g * threshold p (m i)) := by
  obtain ⟨b,a',b',hf,hg⟩ := h
  have hn : j ≠ i := fun h' => by subst j; omega
  have hj : twice i j = 0 := by simp [twice,once,bump_other _ hn]
  have hi : twice i i = 2 := by simp [twice,once]
  have h₀ : PairBound (rebase F (m i)) s (F.frob (m i) 1) 0 b := by
    rw [map_one]; exact hf.low
  have h₁ : Plays F s 1 m (twice i) (b * threshold p (m i)) := by
    simpa only [zero_add] using (h₀.play (i:=i) (m:=m) (F:=F) (R:=1))
  have h₂ := h₁.step (i:=j) (b:=a') (by omega) (by
    intro z y hz
    have ht := tap_both (le_of_eq hi.symm) hz
    rw [hj,hm,tap_aux,map_one,one_mul]
    rw [map_one,one_mul] at ht
    exact hf.one _ _ ht)
  have h₃ := h₂.step (i:=j) (b:=b') (by rw [bump_self,hj]) (by
    intro z y hz
    have ht := tap_both (i:=i) (by rw [bump_other _ hn.symm,hi]) hz
    have hv := hz j 0 (by simp)
    rw [hm,tap_aux,map_one,one_mul] at hv
    rw [map_one,one_mul] at ht
    rw [bump_self,hj,hm,tap_aux',map_one,one_mul]
    exact hf.two _ _ ht hv)
  refine h₃.lower ((mul_le_mul_of_nonneg_right hg (threshold_pos ..).le).trans_eq ?_)
  rw [hm,threshold,threshold,pow_succ]
  have hp := p.prop.pos
  field_simp
  ring

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
Compatibility of rank-two and homogeneous coordinates under a
change of basis and a single rank-two kernel update.
-/
noncomputable section
namespace OrderTriple.Sym
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open NumberField Real
open scoped Classical Matrix

variable {n : ℕ} {κ : Type} {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
  {P : Prism p K} {s : κ → Slot p K} {T T' : κ → Two P.R} {V : P.Space (κ × N n)}
  {U : P.Space κ} {q : κ × N n → ℕ} {t o : κ → ℕ} {i : κ} {c d : ℝ}

def orders (n : ℕ) (t : κ → ℕ) (a : κ × N n) := t a.1 * a.2.val

def Emits (P : Prism p K) (s : κ → Slot p K) (T : κ → Two P.R) (U : P.Space κ) (t : κ → ℕ) :=
  ∀ x : Fin 2 → P.R, (fun k => P.eta (s k)^t k * (T k *ᵥ x) 0) ∈ U

def Regular (P : Prism p K) (s : κ → Slot p K) (T : κ → Two P.R) :=
  ∀ k, P.ev (s k) (T k).det ≠ 0

lemma Fits.change (hs : Fits P s T V q) {C : Two P.R} (hc : C.det = 1) :
    Fits P s (fun i => T i*C) V q := by
  intro v hv hz
  obtain ⟨x,hx⟩ := hs v hv hz
  refine ⟨rep n C.adjugate *ᵥ x,fun k j => ?_⟩
  rw [hx,Matrix.mulVec_mulVec,← rep_mul,mul_assoc,Matrix.mul_adjugate,hc,one_smul,mul_one]

lemma Emits.change (h : Emits P s T U t) (C : Two P.R) :
    Emits P s (fun i => T i*C) U t := by
  intro x
  simpa only [Matrix.mulVec_mulVec] using h (C *ᵥ x)

lemma Emits.price (h : Emits P s T U t) (hc : P.Claim s U t i c)
    (ht : Triangle P (s i) (T i)) : c ≤ P.w (s i) (T i 0 0) :=
  hc _ (h (Pi.single 0 1)) (fun _ => dvd_mul_right ..) _ (by rw [Matrix.mulVec_single_one]; rfl)
    (left_ne_zero_of_mul ht.nz)

lemma orders_bump (n : ℕ) (t : κ → ℕ) (i : κ) :
    orders n (bump t i) = stage (orders n t) i (fun j => j.val) := by
  funext ⟨k,j⟩
  by_cases hk : k = i
  · subst k; simp [stage,orders,add_mul]
  simp [stage,orders,bump,hk]

def Moved (P : Prism p K) (s : κ → Slot p K) (T T' : κ → Two P.R) (i : κ) :=
  (T i * stretch (P.eta (s i)) = stretch (P.eta (s i)) * T' i) ∧
  (T' i).det = (T i).det ∧ ∀ k, k ≠ i → T' k = T k * stretch (P.eta (s i))

lemma Emits.next (h : Emits P s T U t) (hm : Moved P s T T' i) :
    Emits P s T' U (bump t i) := by
  intro x
  refine (show (fun k => P.eta (s k)^t k * (T k *ᵥ (stretch (P.eta (s i)) *ᵥ x)) 0) =
      (fun k => P.eta (s k)^bump t i k * (T' k *ᵥ x) 0) from ?_) ▸ h (stretch (P.eta (s i)) *ᵥ x)
  funext k
  rw [Matrix.mulVec_mulVec]
  by_cases hk : k = i
  · subst k
    rw [hm.1,bump_self,pow_succ,← Matrix.mulVec_mulVec,stretch,Matrix.mulVec_diagonal,
      Matrix.cons_val_zero,mul_assoc]
  rw [bump_other _ hk,hm.2.2 k hk]

lemma Fits.next (h : Fits P s T V (orders n t)) (hm : Moved P s T T' i)
    (hf : Forces P (s i) (T i) (fun j : N n => j.val)) :
    Fits P s T' V (orders n (bump t i)) := by
  intro v hv hz
  rw [orders_bump] at hz
  obtain ⟨x,hx,hx'⟩ := h.more hv hz hf
  choose y hy using hx'
  have he : x = rep n (stretch (P.eta (s i))) *ᵥ y := by
    funext j; rw [rep_stretch,Matrix.mulVec_diagonal,hy j]
  refine ⟨y,fun k j => ?_⟩
  rw [hx,he,Matrix.mulVec_mulVec,← rep_mul,orders_bump]
  by_cases hk : k = i
  · subst k
    rw [hm.1,rep_mul,rep_stretch,← Matrix.mulVec_mulVec,Matrix.mulVec_diagonal,
      stage,ite_eq_left rfl,pow_add,mul_assoc]
  simp [hm.2.2 k hk,stage,hk]

lemma Triangle.move (h : Triangle P (s i) (T i)) : ∃ T', Moved P s T T' i := by
  obtain ⟨H,he,hd⟩ := h.scale
  let T' (k : κ) := if k = i then H else T k * stretch (P.eta (s i))
  exact ⟨T',by simp [T',he],by simp [T',hd],fun k hk => by simp [T',hk]⟩

end OrderTriple.Sym
end

/-
SPDX-License-Identifier: Apache-2.0
Lifting a full rank-two route. The determinant at each slot records
all contacts with layers already taken elsewhere.
-/
noncomputable section
namespace OrderTriple.Sym
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open NumberField Real
open scoped Classical Matrix

variable {n : ℕ} {κ : Type} {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
  {P : Prism p K} {s : κ → Slot p K} {T T' : κ → Two P.R} {V : P.Space (κ × N n)}
  {U : P.Space κ} {q : κ × N n → ℕ} {t o : κ → ℕ} {i : κ} {c d : ℝ}

variable [Fintype κ] {f : κ → ℝ} {a : κ → ℕ}

structure Ledger (P : Prism p K) (s : κ → Slot p K) (T : κ → Two P.R)
    (f : κ → ℝ) (t : κ → ℕ) : Prop where
  reg : Regular P s T
  eq (k) : P.w (s k) (T k).det = f k + P.interaction s (count t) k

def baseCost (P : Prism p K) (s : κ → Slot p K) (f : κ → ℝ) (t : κ → ℕ) :=
  (∑ k, count t k * f k) + P.quadratic s (count t)

@[simp] lemma baseCost_zero (P : Prism p K) (s : κ → Slot p K) (f : κ → ℝ) :
    baseCost P s f 0 = 0 := by simp [baseCost]

lemma Ledger.bump_cost (h : Ledger P s T f t) (i : κ) :
    baseCost P s f (bump t i) = baseCost P s f t + P.w (s i) (T i).det := by
  rw [baseCost,baseCost,count_bump,P.quadratic_bump,h.eq]
  ring

lemma Ledger.change (h : Ledger P s T f t) {C : Two P.R} (hc : C.det = 1) :
    Ledger P s (fun k => T k*C) f t := by
  constructor
  · intro k; rw [Matrix.det_mul,hc,mul_one]; exact h.reg k
  intro k; rw [Matrix.det_mul,hc,mul_one,h.eq]

lemma Ledger.move (h : Ledger P s T f t) (hs : Function.Injective s) (hm : Moved P s T T' i) :
    Ledger P s T' f (bump t i) := by
  have he (k) (hk : k ≠ i) : (T' k).det = (T k).det * P.eta (s i) := by
    rw [hm.2.2 k hk,Matrix.det_mul,stretch,Matrix.det_diagonal,Fin.prod_univ_two]
    simp
  constructor
  · intro k
    by_cases hk : k = i
    · subst k; rw [hm.2.1]; exact h.reg _
    rw [he k hk,map_mul]
    exact mul_ne_zero (h.reg _) (P.ev_eta_ne (hs.ne hk))
  intro k
  rw [P.interaction_bump]
  by_cases hk : k = i
  · subst k; rw [hm.2.1,P.link_self,add_zero,h.eq]
  rw [he k hk,P.w_mul (h.reg k) (P.ev_eta_ne (hs.ne hk)),h.eq,add_assoc]
  rfl

lemma lift_from (hr : P.Route s U a t d) (hs : Function.Injective s)
    (he : Emits P s T U t) (hf : Fits P s T V (orders n t)) (hl : Ledger P s T f t) :
    ∃ T', Ledger P s T' f a ∧ Fits P s T' V (orders n a) ∧
      P.Route (repeatSlot n s) V (orders n a) (orders n t)
        (index n * d + mixed n * (baseCost P s f a - baseCost P s f t)) := by
  induction hr generalizing T with
  | finish =>
    rw [sub_self,mul_zero,mul_zero,add_zero]; exact ⟨T,hl,hf,.finish⟩
  | @add t i c d _ hc _ ih =>
    obtain ⟨C,hC,htr⟩ := triangle (hl.reg i)
    let H (k) := T k*C
    have ht : Triangle P (s i) (H i) := htr
    have hl' := hl.change hC
    have hf' := hf.change hC
    have he' := he.change C
    obtain ⟨H',hm⟩ := ht.move
    obtain ⟨hforce,hbatch⟩ := hf'.run (i:=i) (h:=fun j => j.val) ht (.inl (fun _ => rfl))
    rw [← orders_bump,cost_orders n ht] at hbatch
    obtain ⟨T',h₁,h₂,h₃⟩ := ih (he'.next hm) (hf'.next hm hforce) (hl'.move hs hm)
    refine ⟨T',h₁,h₂,(hbatch.join h₃.ordered h₃).lower ?_⟩
    rw [hl'.bump_cost]
    have hpr := mul_le_mul_of_nonneg_left (he'.price hc ht) (index_nonneg n)
    unfold H at *
    linarith only [hpr]
  | lower _ hc ih =>
    obtain ⟨T',h₁,h₂,h₃⟩ := ih he hf hl
    exact ⟨T',h₁,h₂,h₃.lower (add_le_add_left
      (mul_le_mul_of_nonneg_left hc (index_nonneg n)) _)⟩

lemma lift (hr : P.Route s U a 0 d) (hs : Function.Injective s)
    (he : Emits P s T U 0) (hf : Fits P s T V (orders n 0)) (h : Regular P s T) :
    ∃ T', Ledger P s T' (fun k => P.w (s k) (T k).det) a ∧ Fits P s T' V (orders n a) ∧
      P.Route (repeatSlot n s) V (orders n a) 0
        (index n * d + mixed n * baseCost P s (fun k => P.w (s k) (T k).det) a) := by
  have hl : Ledger P s T (fun k => P.w (s k) (T k).det) 0 := ⟨h,fun _ => by simp⟩
  have hz : orders n (0 : κ → ℕ) = 0 := by ext; simp [orders]
  simpa only [hz,baseCost_zero,sub_zero] using lift_from hr hs he hf hl

end OrderTriple.Sym
end

/-
SPDX-License-Identifier: Apache-2.0
For common increments, keep the products of parameters as
scalars acting on all monomials at a given slot.
-/
noncomputable section
namespace OrderTriple.Sym
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open NumberField Real
open scoped Classical Matrix

variable {n : ℕ} {κ : Type} {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
  {P : Prism p K} {s : κ → Slot p K} {T T' : κ → Two P.R} {V : P.Space (κ × N n)}
  {U : P.Space κ} {q : κ × N n → ℕ} {t o : κ → ℕ} {i : κ} {c d : ℝ}

def rows (P : Prism p K) (s : κ → Slot p K) (T : κ → Two P.R) (q : κ × N n → ℕ) :
    Matrix (κ × N n) (N n) P.R :=
  Matrix.of fun a l => P.eta (s a.1)^q a * rep n (T a.1) a.2 l

def model (P : Prism p K) (s : κ → Slot p K) (T : κ → Two P.R) (q : κ × N n → ℕ) :=
  (rows P s T q).mulVecLin.range

lemma rows_eval (s : κ → Slot p K) (T : κ → Two P.R) (q : κ × N n → ℕ)
    (x : N n → P.R) (k : κ) (j : N n) :
    (rows P s T q).mulVecLin x (k,j) = P.eta (s k)^q (k,j) * (rep n (T k) *ᵥ x) j := by
  simp [Matrix.mulVec,dotProduct,rows,mul_assoc,Finset.mul_sum]

lemma model_fits (s : κ → Slot p K) (T : κ → Two P.R) (q : κ × N n → ℕ) :
    Fits P s T (model P s T q) q := by
  rintro _ ⟨x,rfl⟩ _
  exact ⟨x,rows_eval s T q x⟩

def weighted (n : ℕ) (b : κ → P.R) (a : κ × N n) := b a.1

structure Common (P : Prism p K) (s : κ → Slot p K) (T : κ → Two P.R)
    (V : P.Space (κ × N n)) (q : κ × N n → ℕ) (b : κ → P.R) : Prop where
  nz (k) : P.ev (s k) (b k) ≠ 0
  members (v) : v ∈ V → v ∈ P.relations (repeatSlot n s) q →
    ∃ x, ∀ k j, v (k,j) = b k * (P.eta (s k)^q (k,j) * (rep n (T k) *ᵥ x) j)

variable {b : κ → P.R}

lemma Fits.common (h : Fits P s T V q) : Common P s T V q 1 := by
  refine ⟨fun k => by simp,fun v hv hz => ?_⟩
  obtain ⟨x,hx⟩ := h v hv hz
  exact ⟨x,fun k j => by rw [hx,Pi.one_apply,one_mul]⟩

lemma Common.scaled (h : Common P s T V q b) :
    P.Scaled (repeatSlot n s) (model P s T q) V q (weighted (P:=P) n b) := by
  intro v hv hz
  obtain ⟨x,hx⟩ := h.members v hv hz
  refine ⟨_,LinearMap.mem_range_self _ x,?_⟩
  rintro ⟨k,j⟩; rw [rows_eval]; exact hx k j

def augment (P : Prism p K) (s : κ → Slot p K) (b : κ → P.R) (i k : κ) :=
  if k = i then b k else b k * P.eta (s i)

lemma Common.next (h : Common P s T V q b) (hs : Function.Injective s)
    {C : Two P.R} (hc : C.det = 1)
    (hf : Forces P (s i) (T i*C) (fun _ : N n => 1)) :
    Common P s T V (stage q i fun _ => 1) (augment P s b i) := by
  constructor
  · intro k
    by_cases he : k = i
    · subst k; simpa [augment] using h.nz i
    simpa only [augment,ite_eq_right he,map_mul] using mul_ne_zero (h.nz k) (P.ev_eta_ne (hs.ne he))
  intro v hv hz
  obtain ⟨u,hu,he⟩ := h.scaled v hv (rel_anti _ (fun a => Nat.le_add_right (q a) _) hz)
  have hu' : u ∈ P.relations (repeatSlot n s) (stage q i fun _ => 1) :=
    fun a => cancel_scale (h.nz a.1) (by have ha := hz a; rw [he] at ha; exact ha)
  obtain ⟨x,hx,hd⟩ := ((model_fits s T q).change hc).more hu hu' hf
  choose y hy using hd
  have hy' : x = P.eta (s i) • y := by
    ext j; rw [hy j,pow_one,Pi.smul_apply,smul_eq_mul]
  refine ⟨rep n C *ᵥ y,fun k j => ?_⟩
  rw [he,hx,hy',Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul,Matrix.mulVec_mulVec,
    ← rep_mul]
  by_cases hk : k = i
  · subst k; simp [weighted,augment,stage,pow_succ,mul_assoc]
  simp only [weighted,augment,stage,ite_eq_right hk,add_zero]
  ring

end OrderTriple.Sym
end

/-
SPDX-License-Identifier: Apache-2.0
Adding a common order to every monomial. Its increment uses the
whole determinant and one interaction for every row.
-/
noncomputable section
namespace OrderTriple.Sym
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open NumberField Real
open scoped Classical Matrix

variable {n : ℕ} {κ : Type} {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
  {P : Prism p K} {s : κ → Slot p K} {T T' : κ → Two P.R} {V : P.Space (κ × N n)}
  {U : P.Space κ} {q : κ × N n → ℕ} {t o : κ → ℕ} {i : κ} {c d : ℝ}

variable [Fintype κ] {b : κ → P.R}

def plus (q : κ × N n → ℕ) (o : κ → ℕ) (a : κ × N n) := q a + o a.1

omit [Fintype κ] in
lemma plus_bump (q : κ × N n → ℕ) (o : κ → ℕ) (i : κ) :
    plus q (bump o i) = stage (plus q o) i (fun _ => 1) := by
  funext ⟨k,j⟩
  by_cases h : k = i
  · subst k; simp [plus,stage,add_assoc]
  simp [plus,stage,bump,h]

lemma val_stage (s : κ → Slot p K) (q : κ × N n → ℕ) (b : κ → P.R) (i : κ) :
    P.scaleVal (repeatSlot n s) (weighted (P:=P) n b) (stage q i fun _ => 1) =
    P.scaleVal (repeatSlot n s) (weighted (P:=P) n b) q + (n+1:ℝ) * P.w (s i) (b i) := by
  have he (a : κ × N n) :
      (stage q i (fun _ => 1) a:ℝ) * P.w (s a.1) (b a.1) =
      q a * P.w (s a.1) (b a.1) + if a.1 = i then P.w (s i) (b i) else 0 := by
    by_cases h : a.1 = i <;> simp [stage,h,add_mul]
  simp only [scaleVal,repeatSlot,weighted,he,Finset.sum_add_distrib]
  congr 1
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp [N]

lemma Common.step (h : Common P s T V q b) (hs : Function.Injective s) (ht : Regular P s T)
    (i : κ) : Common P s T V (stage q i fun _ => 1) (augment P s b i) ∧
      P.Route (repeatSlot n s) V (stage q i fun _ => 1) q
        (linear n * P.w (s i) (T i).det + (n+1:ℝ)*P.w (s i) (b i)) := by
  obtain ⟨C,hc,hh⟩ := triangle (ht i)
  obtain ⟨hf,hr⟩ := ((model_fits s T q).change hc).run (i:=i) (h:=fun _ => 1) hh (.inr fun _ => rfl)
  rw [cost_common n hh,Matrix.det_mul,hc,mul_one] at hr
  have ha := hr.rescale (a:=weighted (P:=P) n b) (fun a => h.nz a.1) h.scaled
  rw [val_stage] at ha
  exact ⟨h.next hs hc hf,ha.lower (le_of_eq (by ring))⟩

def offsetCost (n : ℕ) (P : Prism p K) (s : κ → Slot p K) (T : κ → Two P.R) (o : κ → ℕ) :=
  linear n * (∑ k,count o k * P.w (s k) (T k).det) + (n+1:ℝ)*P.quadratic s (count o)

lemma offset_cost (n : ℕ) (P : Prism p K) (s : κ → Slot p K) (T : κ → Two P.R)
    (o : κ → ℕ) (i : κ) :
    offsetCost n P s T (bump o i) = offsetCost n P s T o +
      (linear n * P.w (s i) (T i).det + (n+1:ℝ)*P.interaction s (count o) i) := by
  rw [offsetCost,offsetCost,count_bump,P.quadratic_bump]; ring

lemma Common.all {r : κ → ℕ} {b : κ → P.R} (h : Common P s T V (plus q r) b) (hs : Function.Injective s)
    (ht : Regular P s T) (hb : ∀ k, P.w (s k) (b k) = P.interaction s (count r) k) (hr : r ≤ o) :
    P.Route (repeatSlot n s) V (plus q o) (plus q r)
      (offsetCost n P s T o - offsetCost n P s T r) := by
  by_cases he : r = o
  · subst r; rw [sub_self]; exact .finish
  have hex : ∃ i, r i < o i := by
    by_contra! hz
    exact he (le_antisymm hr hz)
  obtain ⟨i,hi⟩ := hex
  obtain ⟨h',hv⟩ := h.step hs ht i
  rw [← plus_bump] at h' hv
  have he' (k) : P.w (s k) (augment P s b i k) = P.interaction s (count (bump r i)) k := by
    rw [P.interaction_bump]
    by_cases hk : k = i
    · subst k; simp [augment,hb]
    rw [augment,ite_eq_right hk,P.w_mul (h.nz k) (P.ev_eta_ne (hs.ne hk)),hb]
    rfl
  have hl := h'.all hs ht he' (bump_le hr hi)
  rw [offset_cost] at hl
  rw [hb] at hv
  exact (hv.join hl.ordered hl).lower (le_of_eq (by ring))
termination_by (∑ k,o k) - ∑ k,r k
decreasing_by
  have ha := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => bump_le hr hi k)
  rw [sum_bump] at ha ⊢
  omega

lemma Fits.offset (h : Fits P s T V q) (hs : Function.Injective s) (ht : Regular P s T)
    (o : κ → ℕ) :
    P.Route (repeatSlot n s) V (plus q o) q (offsetCost n P s T o) := by
  have hz : plus q 0 = q := by ext; simp [plus]
  have h' : Common P s T V (plus q 0) 1 := hz.symm ▸ h.common
  have hv := h'.all hs ht (fun k => by simp [w]) (show 0 ≤ o from fun _ => Nat.zero_le _)
  have he : offsetCost n P s T 0 = 0 := by simp [offsetCost]
  rw [hz,he,sub_zero] at hv
  exact hv

end OrderTriple.Sym
end

/-
SPDX-License-Identifier: Apache-2.0
The discounted pivot inequality in arbitrary degree, including the
trace profile and the weight of the original determinant.
-/
noncomputable section
namespace OrderTriple.Sym
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open NumberField Real
open scoped Classical Matrix

variable {n : ℕ} {κ : Type} {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
  {P : Prism p K} {s : κ → Slot p K} {T T' : κ → Two P.R} {V : P.Space (κ × N n)}
  {U : P.Space κ} {q : κ × N n → ℕ} {t o : κ → ℕ} {i : κ} {c d : ℝ}

variable [Fintype κ]

def meanOrder (n : ℕ) (t o : κ → ℕ) := ((n:ℝ)/2) • count t + count o

def expense (n : ℕ) (P : Prism p K) (s : κ → Slot p K) (T : κ → Two P.R)
    (t o : κ → ℕ) (d : ℝ) :=
  index n * (d - P.quadratic s (count t)/2) +
    ((n:ℝ)+1)*P.quadratic s (meanOrder n t o) +
    ∑ k, (mixed n * count t k + linear n * count o k)*P.w (s k) (T k).det

lemma ledger_total (hl : Ledger P s T' (fun k => P.w (s k) (T k).det) t)
    (n : ℕ) (o : κ → ℕ) (d : ℝ) :
    index n * d + mixed n * baseCost P s (fun k => P.w (s k) (T k).det) t +
      offsetCost n P s T' o = expense n P s T t o d := by
  have hc (x : ℝ) (f g : κ → ℝ) :
      P.bilinear s (x • f) g = x * P.bilinear s f g := by
    simp [bilinear,Finset.mul_sum,mul_assoc]
  have he : (∑ k, count o k * P.w (s k) (T' k).det) =
      (∑ k, count o k * P.w (s k) (T k).det) + P.bilinear s (count t) (count o) := by
    rw [P.bilinear_comm,bilinear,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [hl.eq,mul_add]
  have hf :
      (∑ k, (mixed n * count t k + linear n * count o k)*P.w (s k) (T k).det) =
      mixed n * (∑ k, count t k * P.w (s k) (T k).det) +
      linear n * (∑ k, count o k * P.w (s k) (T k).det) := by
    simp only [add_mul,mul_assoc,Finset.mul_sum,Finset.sum_add_distrib]
  rw [expense,hf,meanOrder,P.quadratic_add,P.quadratic_mul,hc,baseCost,offsetCost,he]
  rw [show mixed n = n*linear n/2-index n/2 from eq_sub_of_add_eq (mixed_eq n),linear_eq]
  ring

theorem power_route (h : P.Route s U t 0 d) (hs : Function.Injective s)
    (he : Emits P s T U 0) (hf : Fits P s T V (orders n 0))
    (ht : Regular P s T) (o : κ → ℕ) :
    P.Route (repeatSlot n s) V (plus (orders n t) o) 0 (expense n P s T t o d) := by
  obtain ⟨T',hl,hf',hr⟩ := lift h hs he hf ht
  have h₂ := hf'.offset hs hl.reg o
  rw [← ledger_total hl]
  exact hr.join h₂.ordered h₂

def primary (T : κ → Two P.R) : Matrix κ (Fin 2) P.R :=
  Matrix.of fun k l => T k 0 l

def homogeneous (n : ℕ) (T : κ → Two P.R) : Matrix (κ × N n) (N n) P.R :=
  Matrix.of fun a l => rep n (T a.1) a.2 l

omit [Fintype κ] in
lemma primary_emits (P : Prism p K) (s : κ → Slot p K) (T : κ → Two P.R) :
    Emits P s T (primary (P:=P) T).mulVecLin.range 0 := by
  intro x
  exact ⟨x,by ext k; simp only [Pi.zero_apply,pow_zero,one_mul]; rfl⟩

omit [Fintype κ] in
lemma homogeneous_fits (n : ℕ) (P : Prism p K) (s : κ → Slot p K) (T : κ → Two P.R) :
    Fits P s T (homogeneous (P:=P) n T).mulVecLin.range (orders n 0) := by
  rintro _ ⟨x,rfl⟩ _
  refine ⟨x,fun k j => ?_⟩
  simp only [orders,Pi.zero_apply,zero_mul,pow_zero,one_mul]
  rfl

theorem power (h : P.Route s (primary (P:=P) T).mulVecLin.range t 0 d)
    (hs : Function.Injective s) (ht : Regular P s T) (n : ℕ) (o : κ → ℕ) :
    P.Route (repeatSlot n s) (homogeneous (P:=P) n T).mulVecLin.range
      (plus (orders n t) o) 0 (expense n P s T t o d) :=
  power_route h hs (primary_emits P s T) (homogeneous_fits n P s T) ht o

end OrderTriple.Sym
end

/-
SPDX-License-Identifier: Apache-2.0
The symmetric target has full rank on each slot, so the route
above gives the capacity bound for a genuine system of jets.
-/
noncomputable section
namespace OrderTriple.Sym
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open NumberField Real
open scoped Classical Matrix

variable {n : ℕ} {κ : Type} {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
  {P : Prism p K} {s : κ → Slot p K} {T T' : κ → Two P.R} {V : P.Space (κ × N n)}
  {U : P.Space κ} {q : κ × N n → ℕ} {t o : κ → ℕ} {i : κ} {c d : ℝ}

lemma rep_scalar (n : ℕ) {R : Type} [CommRing R] (a : R) :
    rep n (a • (1 : Two R)) = a^n • 1 := by
  have he : a • (1 : Two R) = Matrix.diagonal fun _ => a := by
    ext i j; simp [Matrix.smul_apply,Matrix.one_apply,Matrix.diagonal_apply]
  rw [he,rep_diag]
  ext i j
  rw [Matrix.diagonal_apply,Matrix.smul_apply,Matrix.one_apply]
  by_cases h : i = j
  · subst j; simp only [ite_true,smul_eq_mul,mul_one,← pow_add,Nat.add_sub_of_le
      (show i.val ≤ n by omega)]
  simp [h]

lemma homogeneous_full (n : ℕ) (hs : Function.Injective s) (ht : Regular P s T) :
    P.Full (repeatSlot n s) (homogeneous (P:=P) n T) := by
  rintro ⟨k,j⟩
  let y : N n → P.R := Pi.single j 1
  let x := rep n (T k).adjugate *ᵥ y
  have he (l) : (homogeneous (P:=P) n T *ᵥ x) (k,l) = (T k).det^n * y l := by
    change (rep n (T k) *ᵥ (rep n (T k).adjugate *ᵥ y)) l = _
    rw [Matrix.mulVec_mulVec,← rep_mul,Matrix.mul_adjugate,rep_scalar,
      Matrix.smul_mulVec,Matrix.one_mulVec,Pi.smul_apply,smul_eq_mul]
  refine ⟨x,?_,?_⟩
  · rw [he,show y j = 1 from Pi.single_eq_same _ _,mul_one,map_pow]
    exact pow_ne_zero _ (ht k)
  rintro ⟨k',l⟩ heq hn
  obtain rfl : k' = k := hs heq
  rw [he,show y l = 0 from Pi.single_eq_of_ne (fun h => hn (by rw [h])) _,mul_zero]

variable [Fintype κ]

theorem power_certificate (h : P.Route s (primary (P:=P) T).mulVecLin.range t 0 d)
    (hs : Function.Injective s) (ht : Regular P s T) (n : ℕ) (o : κ → ℕ)
    {m : ℕ} (hm : ∀ k, (s k).1 ≤ m) :
    let S := repeatSlot n s
    let Q := plus (orders n t) o
    let V := (homogeneous (P:=P) n T).mulVecLin.range
    ∃ D ≥ expense n P s T t o d, P.Stair m (P.relations S Q) ⊤
      (P.relations S Q ⊔ V) (∑ a,Q a) D :=
  (power h hs ht n o).matrix (fun a => hm a.1) (homogeneous_full n hs ht)

end OrderTriple.Sym
end

/-
SPDX-License-Identifier: Apache-2.0
Interface between readings of the common Witt column and the
symmetric jet target at all branches of one local trajectory.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open Real NumberField
open OrderTriple.Sym
open scoped Classical Matrix
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {ι : Type} {L : Row p K} {F : Fontaine p} {R : F.A} {m : ι → ℕ}
  {q : ι → ℕ} {d : ℝ} {T : ι × Branch p K → Sym.Two (F.prism K).R}

structure Row.Input (L : Row p K) (F : Fontaine p) (R : F.A)
    (T : ι × Branch p K → Sym.Two (F.prism K).R) : Prop where
  left (i) (σ) : T (i,σ) 0 0 = F.const K (L.a σ) * F.incl K R
  right (i) (σ) : T (i,σ) 0 1 = F.const K (L.b σ)

lemma Row.Input.sub (h : L.Input F R T) :
    L.Range F R (primary (P:=F.prism K) T).mulVecLin.range := by
  rintro _ ⟨x,rfl⟩
  refine ⟨x 0,x 1,fun i σ => ?_⟩
  change (T (i,σ) *ᵥ x) 0 = _
  rw [Matrix.mulVec,dotProduct,Fin.sum_univ_two,h.left,h.right]
  let X : Fin 2 → F.R K := x
  exact congrArg (fun z : F.R K => z + F.const K (L.b σ) * X 1) (mul_assoc (F.const K (L.a σ)) (F.incl K R) (X 0))

lemma slots_inj (p : Nat.Primes) (K : Type) [Field K] (hm : Function.Injective m) :
    Function.Injective (slots p K m) := by
  rintro ⟨i,σ⟩ ⟨k,τ⟩ e
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj e
  exact Prod.ext (hm h₁) h₂

variable [Fintype ι]
theorem Plays.power_certificate [LinearOrder (Branch p K)] (h : Plays F L.s R m q d)
    (hi : L.Input F R T) (hm : Function.Injective m)
    (ht : Regular (F.prism K) (slots p K m) T)
    (n : ℕ) (o : ι × Branch p K → ℕ) {M : ℕ} (hM : ∀ i, m i ≤ M) :
    let P := F.prism K
    let S := repeatSlot n (slots p K m)
    let Q := plus (orders n (across (Branch p K) q)) o
    let V := (homogeneous (P:=P) n T).mulVecLin.range
    ∃ D ≥ expense n P (slots p K m) T (across (Branch p K) q) o
      (Fintype.card (Branch p K) * d + L.addition F m q),
      P.Stair M (P.relations S Q) ⊤ (P.relations S Q ⊔ V) (∑ a,Q a) D :=
  Sym.power_certificate (h.route hi.sub) (slots_inj p K hm) ht n o (fun a => hM a.1)

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
Products of kernel generators over subsets of the branches give
upper bounds for grouped contacts. The total over a lower shift
is the weight of the scalar parameter.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Prism
open NumberField Real Fontaine
open OAI.NumberTheory.Transcendence.Arith.Local
open scoped Classical Matrix

variable {κ : Type} {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
  (P : Prism p K) (s : κ → Slot p K)

variable {P} {m k : ℕ} {σ : Branch p K}

lemma link_bound {S : Finset (Branch p K)} {z : P.R}
    (hz : ∀ τ ∈ S, P.ev (k,τ) z = 0) (hn : P.ev (m,σ) z ≠ 0) :
    ∑ τ ∈ S, P.link (m,σ) (k,τ) ≤ P.w (m,σ) z := by
  have hh (τ) (hτ : τ ∈ S) : P.ev (m,σ) (P.eta (k,τ)) ≠ 0 := P.ev_eta_ne
    (fun e => hn (by rw [e]; exact hz _ hτ))
  obtain ⟨y,rfl⟩ := OrderTriple.Column.eta_product P k hz
  rw [map_mul] at hn
  rw [P.w_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),P.w_prod _ _ _ hh]
  exact le_add_of_nonneg_right (P.w_nonneg ..)

lemma link_group {S : Finset (Branch p K)} (a : 𝓞 K) {z : ℂ_[p]}
    (hn : ‖z‖ ≤ 1) (he : ∀ τ ∈ S, τ a = z)
    (h : σ a ≠ z ^ (p.val^m)) :
    ∑ τ ∈ S, P.link (k+m,σ) (k,τ) ≤
      -log ‖σ a - z ^ (p.val^m)‖ / (p.val:ℝ)^(k+m) := by
  let y := P.of a - P.teich k z
  have hy (τ : Branch p K) (hτ : τ ∈ S) : P.ev (k,τ) y = 0 := by
    rw [show y = P.of a - _ from rfl,map_sub,P.ev_of,P.ev_teich _ _ _ hn]
    exact sub_eq_zero.mpr (he _ hτ)
  have hv : P.ev (k+m,σ) y = σ a - z ^ (p.val^m) := by
    unfold y
    rw [map_sub,P.ev_of,P.teich_consistent (P.isTeich_teich ..) k m σ σ,P.ev_teich _ _ _ hn]
  have hl := link_bound hy (hv.trans_ne (sub_ne_zero.mpr h))
  rw [w,hv] at hl
  exact hl

lemma scalar_norm (P : Prism p K) (hm : 0 < m) (k : ℕ) (σ : Branch p K) :
    ‖P.ev (k+m,σ) (P.xi k)‖ = ‖(p.val:ℂ_[p])‖ := by
  rw [P.xi_def,map_sub,map_natCast,P.teich_consistent (P.isTeich_teich k (p.val:ℂ_[p])) k m σ σ,
    P.ev_teich k σ _ (norm_p_lt_one p.val ℂ_[p]).le]
  exact norm_sub_of_lt (p:=p) (normP_pow_lt (p:=p) (k:=p.val^m) (one_lt_pow₀ p.prop.one_lt hm.ne'))

lemma link_total (P : Prism p K) (h : k < m) (σ : Branch p K) :
    ∑ τ, P.link (m,σ) (k,τ) = threshold p m := by
  have hh (τ : Branch p K) (_ : τ ∈ Finset.univ) : P.ev (m,σ) (P.eta (k,τ)) ≠ 0 :=
    P.ev_eta_ne (fun e => h.ne' (congrArg Prod.fst e))
  unfold link
  rw [← P.w_prod _ _ _ hh,← P.xi_eq_prod,w]
  obtain ⟨r,he⟩ := Nat.exists_eq_add_of_lt h
  rw [add_assoc] at he
  subst m
  rw [P.scalar_norm (Nat.succ_pos r),cp_norm_p,log_inv,neg_neg]
  rfl

lemma repeated_total (P : Prism p K) (h : m ≠ k) :
    ∑ σ : Branch p K, ∑ τ, P.link (m,σ) (k,τ) =
      Fintype.card (Branch p K) * threshold p (max m k) := by
  rcases lt_or_gt_of_ne h with ht|ht
  · rw [Finset.sum_comm,max_eq_right ht.le]
    simp_rw [P.link_comm (m,_) (k,_),P.link_total ht]
    simp
  rw [max_eq_left ht.le]; simp [P.link_total ht]

end OAI.NumberTheory.Beal.Jets.Prism
end

/-
SPDX-License-Identifier: Apache-2.0
Changing the common Frobenius index or precomposing all
embeddings by a Galois automorphism preserves the raw diagonal contacts.
-/
noncomputable section
namespace OrderTriple.Relabel
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open NumberField Real
open scoped Classical

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] (F : Fontaine p)

def twist (F : Fontaine p) (m k : ℕ) (g : K ≃ₐ[ℚ] K) : F.R K →+* F.R K :=
  F.pair ((F.incl K).comp ((F.frob m).trans (F.frob k).symm).toRingHom)
    ((F.const K).comp (RingOfIntegers.mapRingHom g.toAlgHom.toRingHom))

lemma ev_twist (m k : ℕ) (g : K ≃ₐ[ℚ] K) (σ : Branch p K) (x : F.R K) :
    F.ev k σ (twist F m k g x) = F.ev m (σ.comp g.toAlgHom.toRingHom) x := by
  refine RingHom.congr_fun (show (F.ev k σ).comp (twist F m k g) = _ from ?_) x
  apply F.pair_ext
  · intro a
    rw [RingHom.comp_apply,twist,F.pair_incl,RingHom.comp_apply,F.ev_incl,
      F.ev_incl,atShift_apply,atShift_apply]
    change F.θ (F.frob k ((F.frob k).symm (F.frob m a))) = _
    rw [RingEquiv.apply_symm_apply]
  intro a
  rw [RingHom.comp_apply,twist,F.pair_const,RingHom.comp_apply,F.ev_const,F.ev_const]
  rfl

variable [IsGalois ℚ K]

def act (g : K ≃ₐ[ℚ] K) : Equiv.Perm (Branch p K) where
  toFun σ := σ.comp g.toAlgHom.toRingHom
  invFun σ := σ.comp g.symm.toAlgHom.toRingHom
  left_inv σ := by ext x; exact congrArg σ (g.apply_symm_apply x)
  right_inv σ := by ext x; exact congrArg σ (g.symm_apply_apply x)

lemma norm_shift_le (m k : ℕ) (g : K ≃ₐ[ℚ] K) (σ τ : Branch p K) :
    ‖F.ev m (act g σ) (F.eta m (act g τ))‖ ≤ ‖F.ev k σ (F.eta k τ)‖ := by
  change ‖F.ev m (σ.comp g.toAlgHom.toRingHom) _‖ ≤ _
  rw [← ev_twist F m k g σ]
  exact F.norm_ev_le_of_dvd _ _ ((F.kernel ..).mp ((ev_twist F m k g τ _).trans
    (F.ev_eta m (act g τ))))

lemma norm_shift (m k : ℕ) (g : K ≃ₐ[ℚ] K) (σ τ : Branch p K) :
    ‖F.ev m (act g σ) (F.eta m (act g τ))‖ = ‖F.ev k σ (F.eta k τ)‖ := by
  refine (norm_shift_le F m k g σ τ).antisymm ?_
  have h := norm_shift_le F k m g.symm (act g σ) (act g τ)
  have he (υ : Branch p K) : act g.symm (act g υ) = υ := (act g).symm_apply_apply υ
  rw [he,he] at h
  exact h

lemma link_shift (m : ℕ) (g : K ≃ₐ[ℚ] K) (σ τ : Branch p K) :
    (F.prism K).link (m,act g σ) (m,act g τ) =
      (F.prism K).link (0,σ) (0,τ) / (p.val:ℝ)^m := by
  change -log ‖F.ev m (act g σ) (F.eta m (act g τ))‖ / (p.val:ℝ)^m =
    -log ‖F.ev 0 σ (F.eta 0 τ)‖ / (p.val:ℝ)^0 / (p.val:ℝ)^m
  rw [norm_shift F m 0 g,pow_zero,div_one]

end OrderTriple.Relabel
end

/-
SPDX-License-Identifier: Apache-2.0
The sum of diagonal contacts is constant on every Galois orbit.
-/
noncomputable section
namespace OrderTriple.Relabel
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open NumberField Real
open scoped Classical
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (F : Fontaine p)

lemma act_exists (σ τ : Branch p K) : ∃ g : K ≃ₐ[ℚ] K, act g σ = τ := by
  let := σ.toAlgebra
  let e : Branch p K ≃ Gal(K/ℚ) :=
    (RingHom.equivRatAlgHom K ℂ_[p]).trans (Normal.algHomEquivAut ℚ ℂ_[p] K)
  exact ⟨e τ, e.symm_apply_apply τ⟩

lemma coeta_shift (m : ℕ) (σ τ : Branch p K) :
    (F.prism K).w (m,σ) ((F.prism K).coeta (m,σ)) =
      (F.prism K).w (0,τ) ((F.prism K).coeta (0,τ)) / (p.val:ℝ)^m := by
  obtain ⟨g,rfl⟩ := act_exists τ σ
  rw [Prism.coeta_sum,Prism.coeta_sum,Finset.sum_div]
  conv => lhs; rw [← Equiv.sum_comp (act g)]
  exact Finset.sum_congr rfl fun υ _ => link_shift F m g τ υ

lemma diag_shift (m : ℕ) :
    (F.prism K).diag m = (F.prism K).diag 0 / (p.val:ℝ)^m := by
  rw [Prism.diag,Prism.diag,div_right_comm]
  congr 1
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun σ _ => coeta_shift F m σ σ

lemma coeta_uniform (m : ℕ) (σ : Branch p K) :
    (Fintype.card (Branch p K):ℝ) * (F.prism K).w (m,σ) ((F.prism K).coeta (m,σ)) =
      2 * (F.prism K).diag m := by
  rw [diag_shift,Prism.diag]
  have he : (∑ τ : Branch p K,(F.prism K).w (0,τ) ((F.prism K).coeta (0,τ))) =
      ∑ _ : Branch p K,(F.prism K).w (0,σ) ((F.prism K).coeta (0,σ)) :=
    Finset.sum_congr rfl fun τ _ => by simpa only [pow_zero,div_one] using coeta_shift F 0 τ σ
  rw [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,coeta_shift F m σ σ]
  ring

end OrderTriple.Relabel
end

/-
SPDX-License-Identifier: Apache-2.0
Average the full contact form over a profile which is constant
across the branches at every shift.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open NumberField Real
open scoped Classical Matrix

variable {ι : Type} {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
def same (p : Nat.Primes) (K : Type) [Field K] (f : ι → ℝ) (a : ι × Branch p K) :=
  f a.1

def lowerContact (p : Nat.Primes) (u v : ℕ) := if v < u then threshold p u else 0

lemma all_links (P : Prism p K) (u v : ℕ) :
    ∑ σ : Branch p K, ∑ τ, P.link (u,σ) (v,τ) =
      (if v = u then 2*P.diag u else 0) + (Fintype.card (Branch p K):ℝ) *
        (lowerContact p u v + lowerContact p v u) := by
  rcases lt_trichotomy u v with h|h|h
  · rw [P.repeated_total h.ne,max_eq_right h.le]; simp [lowerContact,h,h.not_gt,h.ne']
  · subst v
    simp only [lowerContact,lt_self_iff_false,ite_false,ite_true,add_zero,mul_zero]
    simp_rw [← P.coeta_sum]
    unfold Prism.diag
    ring
  rw [P.repeated_total h.ne',max_eq_left h.le]; simp [lowerContact,h,h.not_gt,h.ne]

variable [Fintype ι]

def simpleContact (p : Nat.Primes) (m : ι → ℕ) (f : ι → ℝ) :=
  ∑ i, ∑ k, f i * f k * lowerContact p (m i) (m k)

def diagonalCost (P : Prism p K) (m : ι → ℕ) (f : ι → ℝ) :=
  ∑ i, f i ^ 2 * P.diag (m i)

lemma across_sum (P : Prism p K) (m : ι → ℕ) (f : ι → ℝ) :
    P.bilinear (slots p K m) (same p K f) (same p K f) =
      ∑ i, ∑ k, f i*f k * (∑ σ : Branch p K, ∑ τ, P.link (m i,σ) (m k,τ)) := by
  simp only [bilinear,interaction,Finset.mul_sum,Fintype.sum_prod_type,same,slots]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [mul_assoc]

lemma across_contact (P : Prism p K) {m : ι → ℕ} (hm : Function.Injective m) (f : ι → ℝ) :
    P.quadratic (slots p K m) (same p K f) =
      diagonalCost P m f + Fintype.card (Branch p K)*simpleContact p m f := by
  let e : ℝ := Fintype.card (Branch p K)
  let g (i k : ι) := f i * f k * lowerContact p (m i) (m k)
  have he (i k) : f i*f k * (∑ σ : Branch p K, ∑ τ, P.link (m i,σ) (m k,τ)) =
      (if k = i then 2 * (f i^2 * P.diag (m i)) else 0) + e*(g i k + g k i) := by
    simp only [all_links,hm.eq_iff]
    by_cases h : k = i
    · subst k; simp only [ite_true,e,g]; ring
    simp only [ite_eq_right h,e,g]; ring
  have hx : ∑ i, ∑ k, g k i = simpleContact p m f := Finset.sum_comm
  rw [quadratic,across_sum]
  simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,hx]
  change (2 * diagonalCost P m f + e * (simpleContact p m f + simpleContact p m f))/2 = _
  unfold e
  ring

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
The mean, sum of squares, and determinant weights of a degree-n
list, using the centered monomial index.
-/
noncomputable section
namespace OrderTriple.Sym
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open NumberField Real
open scoped Classical Matrix

variable {n : ℕ} {κ : Type} {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
  {P : Prism p K} {s : κ → Slot p K} {T T' : κ → Two P.R} {V : P.Space (κ × N n)}
  {U : P.Space κ} {q : κ × N n → ℕ} {t o : κ → ℕ} {i : κ} {c d : ℝ}

lemma sum_linear (n : ℕ) (x y : ℝ) :
    ∑ j : N n, (x * j.val + y) = (n+1:ℝ)*((n:ℝ)/2*x + y) := by
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,← linear,linear_eq]
  simp only [N,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  ring

lemma sum_square (n : ℕ) (x y : ℝ) :
    ∑ j : N n, (x * j.val + y)^2 =
      index n/2*x^2 + ((n:ℝ)+1)*((n:ℝ)/2*x + y)^2 := by
  have he (j : N n) :
      (x * j.val + y)^2 = j.val*(2*(j.val:ℝ)-n) * (x^2/2) +
        (x^2*n/2 + 2*x*y)*j.val + y^2 := by ring
  simp only [he,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  have hs : ∑ j : N n, (j.val:ℝ) = ((n:ℝ)+1)*n/2 := linear_eq n
  rw [hs]
  simp only [index,N,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  ring

lemma sym_trace (n : ℕ) (x y : ℝ) :
    ∑ j : N n, ((2:ℝ)*j.val-n)*(x*j.val+y) = index n*x := by
  have he (j : N n) :
      (2*(j.val:ℝ)-n)*(x*j.val+y) = j.val*(2*(j.val:ℝ)-n)*x +
      ((2*y)*j.val-n*y) := by ring
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [← Finset.mul_sum]
  have hs : ∑ j : N n, (j.val:ℝ) = ((n:ℝ)+1)*n/2 := linear_eq n
  rw [hs]
  simp only [index,N,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  ring

lemma index_shift (n : ℕ) (x y : ℝ) :
    index n * x/2 + mixed n*x + linear n*y = linear n*((n:ℝ)/2*x + y) := by
  rw [show mixed n = n*linear n/2-index n/2 from eq_sub_of_add_eq (mixed_eq n)]
  ring

lemma mean_apply (n : ℕ) (t o : κ → ℕ) (i : κ) :
    meanOrder n t o i = (n:ℝ)/2*count t i + count o i := rfl

end OrderTriple.Sym
end

/-
SPDX-License-Identifier: Apache-2.0
Per trajectory, the common finite shift cancels and the normalized
diagonal term is a sum of squares of the actual row orders.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open Real NumberField
open OrderTriple.Sym
open scoped Classical Matrix
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {ι : Type} {L : Row p K} {F : Fontaine p} {R : F.A} {m : ι → ℕ}
  {q : ι → ℕ} {d : ℝ} {T : ι × Branch p K → Sym.Two (F.prism K).R}

variable [Fintype ι] {o : ι → ℕ} {n : ℕ}

def listSquare (n : ℕ) (q o : ι → ℕ) (i : ι) :=
  ∑ j : N n, (count q i * j.val + count o i)^2

def branchFee (P : Prism p K) (m : ι → ℕ) (n : ℕ) (q o : ι → ℕ) :=
  ∑ i, listSquare n q o i * P.diag (m i)

omit [IsGalois ℚ K] in
lemma fee_expand (P : Prism p K) :
    branchFee P m n q o = index n/2*diagonalCost P m (count q) +
      (n+1:ℝ)*diagonalCost P m (meanOrder n q o) := by
  rw [branchFee,diagonalCost,diagonalCost,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [listSquare,sum_square,mean_apply]; ring

def detFee (n : ℕ) (q o : ι → ℕ) (b : ι → ℝ) :=
  ∑ i,(mixed n * count q i + linear n * count o i)*b i

lemma shifted (n : ℕ) (q o : ι → ℕ) (b : ι → ℝ) (r : ℝ) :
    index n*((∑ i,count q i)*r/2) + detFee n q o (fun i => b i+r) =
      detFee n q o b + linear n*r*(∑ i, meanOrder n q o i) := by
  simp only [detFee,Finset.sum_mul,Finset.sum_div,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mean_apply]
  linarith only [congrArg (fun x : ℝ => x*r) (index_shift n (count q i) (count o i))]

lemma det_repeat {b : ι → ℝ} (hb : ∀ a,
    (F.prism K).w (slots p K m a) (T a).det = b a.1) :
    detFee n (across (Branch p K) q) (across _ o)
      (fun a => (F.prism K).w (slots p K m a) (T a).det) =
        Fintype.card (Branch p K) * detFee n q o b := by
  unfold detFee
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hb,count,across,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

def correction (L : Row p K) (m : ι → ℕ) (q : ι → ℕ) :=
  ∑ i,count q i * L.charge (m i)

lemma addition_eq (L : Row p K) :
    L.addition F m q = Fintype.card (Branch p K) * correction L m q +
      diagonalCost (F.prism K) m (count q) := by
  simp only [Row.addition,Finset.sum_add_distrib,correction,diagonalCost,count,
    Finset.mul_sum,mul_assoc]

def net (p : Nat.Primes) (m : ι → ℕ) (q : ι → ℕ) (d r : ℝ) :=
  d - (∑ i,count q i)*r/2 - simpleContact p m (count q)/2

theorem expense_eq (n : ℕ) (hm : Function.Injective m) (b : ι → ℝ) (r : ℝ)
    (hb : ∀ a, (F.prism K).w (slots p K m a) (T a).det = b a.1 + r) :
    expense n (F.prism K) (slots p K m) T (across _ q) (across _ o)
      (Fintype.card (Branch p K)*d + L.addition F m q) =
    Fintype.card (Branch p K) * (index n * (net p m q d r + correction L m q) +
      (n+1:ℝ) * simpleContact p m (meanOrder n q o) + detFee n q o b +
      linear n*r*(∑ i,meanOrder n q o i)) + branchFee (F.prism K) m n q o := by
  have hr := det_repeat (q:=q) (o:=o) (n:=n) (b:=fun i => b i+r) hb
  unfold detFee at hr
  have hh : meanOrder n (across (Branch p K) q) (across _ o) =
      same p K (meanOrder n q o) := rfl
  have hc : count (across (Branch p K) q) = same p K (count q) := rfl
  rw [expense,hr,hh,hc,across_contact _ hm,across_contact _ hm,addition_eq,
    fee_expand,net]
  have hx := shifted n q o b r
  have hg : detFee n q o (fun i => b i+r) =
    detFee n q o b + linear n*r*(∑ i,meanOrder n q o i) -
    index n*((∑ i,count q i)*r/2)  := eq_sub_of_add_eq' hx
  unfold detFee at hg ⊢
  rw [hg]
  ring

end OrderTriple.Column
end
