import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleRelDProjBasic

/- TopDDivDefs -/
section
/-! Constant directional derivatives of relative rational functions. -/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum Gysin
open Dwork Finset MvPolynomial
open scoped Classical

variable {n K N : ℕ}

def flow (w : Fin n → ℂ_[2]) : Derivation ℂ_[2] (Rat n) (Rat n) :=
  ∑ i, w i • Ratio.diff (some i)

lemma flow_apply (w : Fin n → ℂ_[2]) (x : Rat n) :
    flow w x = ∑ i, w i • Ratio.diff (some i) x := by
  change (flow w).toLinearMap x = _
  rw [flow,Derivation.coe_sum_linearMap,LinearMap.sum_apply]
  rfl

lemma flow_single (i : Fin n) : flow (Pi.single i 1) = Ratio.diff (some i) := by
  simp [flow,Pi.single_apply,ite_smul]

namespace Family

variable (A : Family n K N)

def direction (w : Fin n → ℂ_[2]) (γ : Fin K → ℂ_[2]) : Module.End ℂ_[2] (Rat n) :=
  twist (flow w) (dworkGamma 2 • flow w (∑ j, γ j • (put (A.L j))⁻¹))

lemma direction_apply (w : Fin n → ℂ_[2]) (γ : Fin K → ℂ_[2]) (x : Rat n) :
    A.direction w γ x = flow w x + (dworkGamma 2 • flow w
      (∑ j, γ j • (put (A.L j))⁻¹))*x := rfl

lemma direction_single (i : Fin n) : A.direction (Pi.single i 1) A.γ = A.conn i := by
  rw [direction,flow_single]
  rfl

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- TopDDivLeibniz -/
section
/-! Divided Leibniz rule, including a separate twist on each factor. -/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum Gysin
open Dwork Finset MvPolynomial
open scoped Classical

variable {n K N : ℕ}

namespace Taylor

variable {F : Type} [Field F] [Algebra ℂ_[2] F]

def term (D : Derivation ℂ_[2] F F) (g : F) (r : ℕ) (x : F) :=
  (r.factorial:ℂ_[2])⁻¹ • ((twist D g)^r) x

variable (D : Derivation ℂ_[2] F F) (g h x y : F)

lemma term_zero : term D g 0 x = x := by simp [term]

lemma term_next (r : ℕ) :
    twist D g (term D g r x) = ((r+1:ℕ):ℂ_[2]) • term D g (r+1) x := by
  have hn : ((r+1:ℕ):ℂ_[2]) ≠ 0 := by exact_mod_cast r.succ_ne_zero
  rw [term,term,map_smul,Nat.factorial_succ,Nat.cast_mul,mul_inv,smul_smul,
    ← mul_assoc,mul_inv_cancel₀ hn,one_mul,pow_succ',mul_apply_eq_comp]

lemma twist_mul :
    twist D (g+h) (x*y) = twist D g x * y + x * twist D h y := by
  rw [twist_at,twist_at,twist_at,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  ring

omit [Algebra ℂ_[2] F] in
lemma reindex (f l : ℕ → F) (r : ℕ) (hf : f (r+1)=0) (hl : l 0=0) :
    ∑ j ∈ range (r+1), (f j + l (j+1)) =
      ∑ j ∈ range (r+1+1), (f j + l j) := by
  rw [sum_add_distrib,sum_add_distrib,sum_range_succ f (r+1),sum_range_succ' l,
    hf,hl,add_zero,add_zero]

lemma term_mul (r : ℕ) :
    term D (g+h) r (x*y) =
      ∑ j ∈ range (r+1), term D g j x * term D h (r-j) y := by
  induction r with
  | zero => simp [term_zero]
  | succ r ih =>
    let z := fun j => term D g j x * term D h (r+1-j) y
    let f := fun j => ((r+1-j:ℕ):ℂ_[2]) • z j
    let l := fun j : ℕ => (j:ℂ_[2]) • z j
    have he (j : ℕ) (hj : j ∈ range (r+1)) :
        twist D (g+h) (term D g j x * term D h (r-j) y) = f j + l (j+1) := by
      have hj' := mem_range.mp hj
      rw [twist_mul,term_next,term_next,smul_mul_assoc,mul_smul_comm,add_comm]
      simp only [f,l,z,show r+1-j=r-j+1 by omega,Nat.add_sub_add_right]
    apply smul_right_injective F (show ((r+1:ℕ):ℂ_[2]) ≠ 0 by
      exact_mod_cast r.succ_ne_zero)
    dsimp only
    rw [← term_next,ih,map_sum,sum_congr rfl he,
      reindex f l r (by simp [f]) (by simp [l]),Finset.smul_sum]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    unfold f l
    rw [← add_smul,← Nat.cast_add,Nat.sub_add_cancel (by omega : j ≤ r+1)]

lemma term_add (r : ℕ) : term D g r (x+y) = term D g r x + term D g r y := by
  rw [term,term,term,map_add,smul_add]

lemma term_smul (c : ℂ_[2]) (r : ℕ) : term D g r (c • x) = c • term D g r x := by
  rw [term,term,map_smul,smul_comm]

lemma term_sum {J : Type} (s : Finset J) (f : J → F) (r : ℕ) :
    term D g r (∑ j ∈ s, f j) = ∑ j ∈ s, term D g r (f j) := by
  simp only [term,map_sum,Finset.smul_sum]

lemma term_fixed (hx : D x = 0) (r : ℕ) :
    term D 0 r x = if r=0 then x else 0 := by
  cases r with
  | zero => simp [term_zero]
  | succ r =>
    rw [term,pow_succ,mul_apply_eq_comp,twist_at,hx,zero_mul,zero_add,map_zero,
      smul_zero,ite_eq_right (Nat.succ_ne_zero _)]

lemma term_static (hy : D y = 0) (r : ℕ) :
    term D g r (x*y) = term D g r x * y := by
  have hl (z : F) : twist D g (z*y) = twist D g z * y := by
    rw [twist_at,twist_at,Derivation.leibniz,hy,smul_zero,zero_add,smul_eq_mul]
    ring
  have hpow : ((twist D g)^r) (x*y) = ((twist D g)^r) x * y := by
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ',mul_apply_eq_comp,ih,hl,mul_apply_eq_comp]
  rw [term,term,hpow,smul_mul_assoc]

end Taylor

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- TopDDivPole -/
section
/-! Divided derivatives of one inverse power, including its simple-pole twist.
Each coefficient is a product of integral binomials, unit-ball scalars,
and a Dwork divided power. -/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum Gysin
open Dwork Finset MvPolynomial
open scoped Classical

variable {n K N : ℕ}

namespace Taylor

def bin (k r q : ℕ) : ℕ :=
  if q ≤ r then (k+r-1).choose (r-q) else 0

def tailBin (k r q : ℕ) := (k+r-1).choose (r+1-q)

lemma tailBin_next (k r q : ℕ) (hq : q ≤ r) : tailBin k r (q+1) = bin k r q := by
  simp [tailBin,bin,hq]

lemma bin_identity (k r q : ℕ) (hq : q ≤ r+1) :
    bin k r q * (k+r+q) + tailBin k r q * q = (r+1) * bin k (r+1) q := by
  by_cases h : q ≤ r
  case neg =>
    have he : q=r+1 := by omega
    simp [he,bin,tailBin]
  by_cases hz : k+q=0
  · have hk : k=0 := by omega
    have hq' : q=0 := by omega
    subst k q
    cases r with
    | zero => simp [bin]
    | succ r => simp [bin]
  have hk : k+r-1+1 = k+r := by omega
  have hp : (k+r).choose (r+1-q) =
      (k+r-1).choose (r-q) + (k+r-1).choose (r+1-q) := by
    simpa only [hk,show r-q+1=r+1-q by omega] using
      Nat.choose_succ_succ' (k+r-1) (r-q)
  have hc := Nat.choose_succ_right_eq (k+r-1) (r-q)
  rw [show r-q+1=r+1-q by omega] at hc
  rw [bin,bin,ite_eq_left h,ite_eq_left hq,tailBin,show k+(r+1)-1=k+r by omega,hp,
    show k+r+q=(r+1)+(k+r-1-(r-q)) by omega,Nat.mul_add,← hc,
    Nat.add_assoc,← Nat.mul_add,show r+1-q+q=r+1 by omega]
  ring

def unitCoeff (c t : ℂ_[2]) (r q : ℕ) := c^r * ladder 2 q * t^q

lemma unitCoeff_norm {c t : ℂ_[2]} (hc : ‖c‖ ≤ 1) (ht : ‖t‖ ≤ 1) (r q : ℕ) :
    ‖unitCoeff c t r q‖ ≤ 1 := by
  rw [unitCoeff,norm_mul,norm_mul,norm_pow,norm_pow]
  refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) ht)).trans ?_
  exact (mul_le_of_le_one_right (by positivity) (norm_ladder_le 2 q)).trans
    (pow_le_one₀ (norm_nonneg _) hc)

variable {F : Type} [Field F] [Algebra ℂ_[2] F]
variable {D : Derivation ℂ_[2] F F} {u : F} {c : ℂ_[2]} (t : ℂ_[2])
variable (h : D u = c • u^2)

include h

lemma diff_pow (a : ℕ) : D (u^a) = ((a:ℂ_[2])*c) • u^(a+1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ,Derivation.leibniz,h,ih,smul_eq_mul,smul_eq_mul,mul_smul_comm,
      mul_smul_comm,← pow_add,← pow_succ',Nat.cast_succ,add_mul,one_mul,add_smul,add_comm]

lemma pole_step (k r q : ℕ) :
    twist D (dworkGamma 2 • D (t • u)) (unitCoeff c t r q • u^(k+r+q)) =
      ((k+r+q:ℕ):ℂ_[2]) • (unitCoeff c t (r+1) q • u^(k+(r+1)+q)) +
      ((q+1:ℕ):ℂ_[2]) • (unitCoeff c t (r+1) (q+1) • u^(k+(r+1)+(q+1))) := by
  rw [map_smul,twist_at,diff_pow h,Derivation.map_smul,h,
    smul_smul,smul_smul,smul_mul_assoc,← pow_add,smul_add,
    show k+(r+1)+q=k+r+q+1 by omega,show k+(r+1)+(q+1)=2+(k+r+q) by omega,
    smul_smul,smul_smul,smul_smul,smul_smul]
  apply congrArg₂ (· + ·)
  · congr 1
    rw [unitCoeff,unitCoeff,pow_succ]
    ring
  · congr 1
    rw [unitCoeff,unitCoeff,Nat.cast_succ,pow_succ c,pow_succ t]
    linear_combination -(c^(r+1)*t^(q+1)) * ladder_succ 2 q

lemma pole_series (k r : ℕ) :
    term D (dworkGamma 2 • D (t • u)) r (u^k) =
      ∑ q ∈ range (r+1), ((bin k r q:ℂ_[2]) * unitCoeff c t r q) • u^(k+r+q) := by
  induction r with
  | zero => simp [term_zero,bin,unitCoeff,ladder]
  | succ r ih =>
    let z := fun q => unitCoeff c t (r+1) q • u^(k+(r+1)+q)
    let f := fun q => ((bin k r q * (k+r+q):ℕ):ℂ_[2]) • z q
    let l := fun q => ((tailBin k r q * q:ℕ):ℂ_[2]) • z q
    have he (q : ℕ) (hq : q ∈ range (r+1)) :
        twist D (dworkGamma 2 • D (t • u))
          (((bin k r q:ℂ_[2]) * unitCoeff c t r q) • u^(k+r+q)) = f q + l (q+1) := by
      rw [← smul_smul,map_smul,pole_step t h,smul_add]
      simp only [f,l,z,tailBin_next k r q (Nat.le_of_lt_succ (mem_range.mp hq)),
        Nat.cast_mul,smul_smul,mul_assoc]
    apply smul_right_injective F (show ((r+1:ℕ):ℂ_[2]) ≠ 0 by
      exact_mod_cast r.succ_ne_zero)
    dsimp only
    rw [← term_next,ih,map_sum,sum_congr rfl he,
      reindex f l r (by simp [f,bin]) (by simp [l]),Finset.smul_sum]
    refine sum_congr rfl fun q hq => ?_
    unfold f l
    rw [← add_smul,← Nat.cast_add,bin_identity k r q (Nat.le_of_lt_succ (mem_range.mp hq)),
      Nat.cast_mul,← smul_smul]
    simp only [z,smul_smul]

end Taylor

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- TopDDivPoly -/
section
/-! Directional divided derivatives preserve the coefficient ball,
the degree bound, and independence of initial coordinates. -/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum Gysin
open Dwork Finset MvPolynomial
open scoped Classical

variable {n K N : ℕ}

namespace Taylor

def Early (a : ℕ) (p : RingPoly n) := ∀ i : Fin n, i.val < a → p.degreeOf (some i) = 0

def Nice (a : ℕ) (b : ℝ) (m : ℕ) (x : Rat n) :=
  ∃ p : RingPoly n, Tame p b m ∧ Early a p ∧ x = put p

def Stable (w : Fin n → ℂ_[2]) (a : ℕ) (b : ℝ) (m : ℕ) (x : Rat n) :=
  ∀ r, Nice a b m (term (flow w) 0 r x)

variable {a m l : ℕ} {b c : ℝ} {w : Fin n → ℂ_[2]} {x y : Rat n}

lemma Nice.zero (hb : 0 ≤ b) : Nice a b m (0 : Rat n) :=
  ⟨0,Tame.zero hb,fun _ _ => degreeOf_zero _,(map_zero put).symm⟩

lemma Nice.add (hx : Nice a b m x) (hy : Nice a b m y) : Nice a b m (x+y) := by
  obtain ⟨p,hp,he,rfl⟩ := hx
  obtain ⟨q,hq,hf,rfl⟩ := hy
  exact ⟨p+q,hp.add hq,fun i hi => Nat.eq_zero_of_le_zero
    ((degreeOf_add_le _ _ _).trans (max_le (he i hi).le (hf i hi).le)),(map_add put p q).symm⟩

lemma Nice.mul (hx : Nice a b m x) (hy : Nice a c l y) : Nice a (b*c) (m+l) (x*y) := by
  obtain ⟨p,hp,he,rfl⟩ := hx
  obtain ⟨q,hq,hf,rfl⟩ := hy
  refine ⟨p*q,hp.mul hq,fun i hi => ?_,(map_mul put p q).symm⟩
  exact Nat.eq_zero_of_le_zero
    ((degreeOf_mul_le _ _ _).trans (by rw [he i hi,hf i hi,Nat.zero_add]))

lemma Nice.sum {J : Type} (s : Finset J) (f : J → Rat n) (hb : 0 ≤ b)
    (h : ∀ j ∈ s, Nice a b m (f j)) : Nice a b m (∑ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact Nice.zero hb
  | @insert j s hj ih =>
    rw [sum_insert hj]
    exact (h j (mem_insert_self ..)).add (ih fun k hk => h k (mem_insert_of_mem hk))

lemma Nice.scale (hx : Nice a b m x) (z : ℂ_[2]) (hz : ‖z‖ * b ≤ c) (hm : m ≤ l) :
    Nice a c l (z • x) := by
  obtain ⟨p,hp,he,rfl⟩ := hx
  refine ⟨z • p,(hp.smul z).mono hz hm,fun i hi => ?_,(map_smul put z p).symm⟩
  rw [← C_mul']
  exact Nat.eq_zero_of_le_zero ((degreeOf_C_mul_le ..).trans (he i hi).le)

lemma Stable.mul (hx : Stable w a 1 m x) (hy : Stable w a 1 l y) :
    Stable w a 1 (m+l) (x*y) := by
  intro r
  have he := term_mul (flow w) 0 0 x y r
  rw [zero_add] at he
  rw [he]
  refine Nice.sum _ _ zero_le_one ?_
  intro j _
  simpa only [one_mul] using (hx j).mul (hy (r-j))

lemma Stable.one : Stable w a 1 0 (1 : Rat n) := by
  intro r
  rw [term_fixed _ _ (Derivation.map_one_eq_zero _)]
  split
  · exact ⟨1,Tame.one,fun _ _ => by simp,(map_one put).symm⟩
  exact Nice.zero zero_le_one

lemma Stable.pow (hx : Stable w a 1 1 x) (k : ℕ) : Stable w a 1 k (x^k) := by
  induction k with
  | zero => rw [pow_zero]; exact Stable.one
  | succ k ih => rw [pow_succ]; exact ih.mul hx

lemma Stable.prod {J : Type} (s : Finset J) (f : J → Rat n) (d : J → ℕ)
    (h : ∀ j ∈ s, Stable w a 1 (d j) (f j)) :
    Stable w a 1 (∑ j ∈ s, d j) (∏ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty];exact Stable.one
  | @insert j s hj ih =>
    rw [prod_insert hj,sum_insert hj]
    exact (h j (mem_insert_self ..)).mul (ih fun k hk => h k (mem_insert_of_mem hk))

lemma flow_linear (hw : ∀ i, ‖w i‖ ≤ 1) (v : Var n) :
    ∃ z : ℂ_[2], ‖z‖ ≤ 1 ∧ flow w (put (X v)) = put (C z) := by
  rw [flow_apply]
  simp only [Ratio.apply_put]
  cases v with
  | none =>
    refine ⟨0,by simp,?_⟩
    simp
  | some i =>
    refine ⟨w i,hw i,?_⟩
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · rw [pderiv_X_self,map_one,Ratio.putC,Algebra.smul_def,mul_one]
    intro j _ hj
    rw [pderiv_X_of_ne (mt Option.some.inj hj.symm),map_zero,smul_zero]

lemma stable_X (hw : ∀ i, ‖w i‖ ≤ 1) {v : Var n}
    (hv : ∀ i : Fin n, i.val < a → some i ≠ v) :
    Stable w a 1 1 (put (X v)) := by
  obtain ⟨z,hz,he⟩ := flow_linear hw v
  intro r
  cases r with
  | zero =>
    rw [term_zero]
    refine ⟨X v,Tame.variable' _,fun i hi => ?_,rfl⟩
    simp [degreeOf_X,hv i hi]
  | succ r =>
    rw [term,pow_succ,mul_apply_eq_comp,twist_at,he,zero_mul,add_zero]
    cases r with
    | zero =>
      simp only [Nat.zero_add,Nat.factorial_one,Nat.cast_one,inv_one,one_smul,pow_zero,one_apply_eq_self]
      exact ⟨C z,Tame.const hz,fun _ _ => degreeOf_C _ _,rfl⟩
    | succ r =>
      rw [pow_succ,mul_apply_eq_comp,twist_at,Ratio.putC,Derivation.map_algebraMap,
        zero_mul,zero_add,map_zero,smul_zero]
      exact Nice.zero zero_le_one

lemma stable_multi (hw : ∀ i, ‖w i‖ ≤ 1) (u : Index (Var n))
    (hu : ∀ i : Fin n, i.val < a → u (some i) = 0) :
    Stable w a 1 (total u) (put (multi X u)) := by
  rw [multi,map_prod]
  apply Stable.prod _ _ u
  intro v _
  rw [map_pow]
  by_cases hv : u v = 0
  · rw [hv,pow_zero]
    exact Stable.one
  exact (stable_X (v:=v) hw (fun i hi e => hv (by rw [← e];exact hu i hi))).pow _

lemma stable_poly (hw : ∀ i, ‖w i‖ ≤ 1) {p : RingPoly n} (hp : Tame p b m)
    (he : Early a p) : Stable w a b m (put p) := by
  have hx : p = ∑ u ∈ p.support, p.coeff u • multi X (⇑u) := by simpa using sub_as_sum X p
  intro r
  rw [hx,map_sum,term_sum]
  refine Nice.sum _ _ hp.pos ?_
  intro u hu
  have h : ∀ i : Fin n, i.val < a → u (some i)=0 := by
    intro i hi
    exact Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hu).trans (he i hi).le)
  rw [map_smul,term_smul]
  refine (stable_multi hw (⇑u) h r).scale _ (by rw [mul_one];exact hp.size _) ?_
  rw [total,← Finsupp.degree_eq_sum]
  exact hp.order hu

end Taylor

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- TopDDivProduct -/
section
/-! Simultaneous control of all pole orders in the divided product rule. -/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum Gysin
open Dwork Finset MvPolynomial
open scoped Classical

variable {n K N : ℕ}

namespace Taylor

lemma add_closed {M J : Type} [AddCommMonoid M] (P : M → Prop) (hz : P 0)
    (ha : ∀ x y, P x → P y → P (x+y)) (s : Finset J) (f : J → M)
    (h : ∀ j ∈ s, P (f j)) : P (∑ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact hz
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact ha _ _ (h i (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))

variable {F J : Type} [Field F] [Algebra ℂ_[2] F]

lemma pole_product (D : Derivation ℂ_[2] F F) (u : J → F) (c t : J → ℂ_[2])
    (h : ∀ j, D (u j) = c j • (u j)^2)
    (hc : ∀ j, ‖c j‖ ≤ 1) (ht : ∀ j, ‖t j‖ ≤ 1) (d : J → ℕ) (s : Finset J)
    (r : ℕ) (P : F → Prop) (hz : P 0) (ha : ∀ x y, P x → P y → P (x+y))
    (hf : ∀ (z : ℂ_[2]) (d' : J → ℕ), ‖z‖ ≤ 1 → d ≤ d' →
      (∀ j, d' j ≤ d j + 2*r) → P (z • ∏ j ∈ s, u j ^ d' j)) :
    P (term D (∑ j ∈ s, dworkGamma 2 • D (t j • u j)) r (∏ j ∈ s, u j ^ d j)) := by
  induction s using Finset.induction_on generalizing r P with
  | empty =>
    rw [sum_empty,prod_empty,term_fixed D _ (Derivation.map_one_eq_zero D)]
    split
    · simpa only [prod_empty,one_smul] using
        hf 1 d (by simp) le_rfl (fun j => Nat.le_add_right _ _)
    exact hz
  | @insert j s hj ih =>
    rw [sum_insert hj,prod_insert hj,term_mul]
    refine add_closed P hz ha _ _ ?_
    intro q hq
    rw [pole_series (t j) (h j),sum_mul]
    refine add_closed P hz ha _ _ ?_
    intro l hl
    let z := (bin (d j) q l:ℂ_[2]) * unitCoeff (c j) (t j) q l
    let v := z • (u j)^(d j+q+l)
    have hz' : ‖z‖ ≤ 1 := by
      rw [show z = _ * _ by rfl,norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (unitCoeff_norm (hc j) (ht j) q l)).trans
        (IsUltrametricDist.norm_natCast_le_one _ _)
    refine ih (r-q) (fun x => P (v*x)) (by rw [mul_zero];exact hz)
      (fun x y hx hy => by rw [mul_add];exact ha _ _ hx hy) ?_
    intro w d' hw hd' hu'
    let e := Function.update d' j (d j+q+l)
    have he : d ≤ e := by
      intro i
      by_cases hi : i=j
      · rw [hi,show e j = d j+q+l by simp [e]]
        exact (Nat.le_add_right (d j) q).trans (Nat.le_add_right _ l)
      rw [show e i = d' i by simp [e,hi]]
      exact hd' i
    have hb (i : J) : e i ≤ d i + 2*r := by
      by_cases hi : i=j
      · rw [hi,show e j = d j+q+l by simp [e]]
        have := mem_range.mp hq
        have := mem_range.mp hl
        omega
      rw [show e i = d' i by simp [e,hi]]
      exact (hu' i).trans (by omega)
    have ht' : ∏ i ∈ s, u i ^ e i = ∏ i ∈ s, u i ^ d' i := by
      apply prod_congr rfl
      intro i hi
      have hn : i ≠ j := fun h => hj (h ▸ hi)
      rw [show e i = d' i by simp [e,hn]]
    have hw' : ‖z*w‖ ≤ 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hw).trans hz'
    have hy := hf (z*w) e hw' he hb
    rw [prod_insert hj,ht',show e j = d j+q+l by simp [e]] at hy
    unfold v
    rw [smul_mul_assoc,mul_smul_comm,smul_smul]
    exact hy

end Taylor

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- TopDDivPower -/
section
/-! Directional derivatives of a relative fraction. The numerator bound
is unchanged and each denominator order grows by at most twice the order
of differentiation. -/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum Gysin
open Dwork Finset MvPolynomial
open scoped Classical

variable {n K N : ℕ}

namespace Family

open Taylor

variable (A : Family n K N)

def drift (w : Fin n → ℂ_[2]) (j : Fin K) := -(∑ i, w i * A.β j ^ i.val)

lemma drift_norm {w : Fin n → ℂ_[2]} (hw : ∀ i, ‖w i‖ ≤ 1) (j : Fin K) :
    ‖A.drift w j‖ ≤ 1 := by
  rw [drift,norm_neg]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro i _
  rw [norm_mul,norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (A.normβ j))).trans (hw i)

lemma deriv_L (j : Fin K) (i : Fin n) :
    pderiv (some i) (A.L j) = C (A.β j ^ i.val) := by
  rw [L,eqn,map_add,map_add,pderiv_C,pderiv_mul,pderiv_C,pderiv_X_of_ne (by simp)]
  simp only [zero_mul,mul_zero,zero_add,map_sum]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · rw [pderiv_mul,pderiv_C,pderiv_X_self,zero_mul,zero_add,mul_one]
  intro k _ hk
  rw [pderiv_mul,pderiv_C,pderiv_X_of_ne (mt Option.some.inj hk),zero_mul,mul_zero,zero_add]

lemma flow_pole (w : Fin n → ℂ_[2]) (j : Fin K) :
    flow w (put (A.L j))⁻¹ = A.drift w j • ((put (A.L j))⁻¹)^2 := by
  rw [Derivation.leibniz_inv,smul_eq_mul,flow_apply,drift]
  simp only [Ratio.apply_put,A.deriv_L,Ratio.putC,Algebra.smul_def,map_neg,map_sum,map_mul,
    neg_mul]
  rw [mul_comm]

lemma flow_base (w : Fin n → ℂ_[2]) (k : ℕ) :
    flow w ((put (A.base.atVar (none : Var n)) ^ k)⁻¹) = 0 := by
  rw [← map_pow,Derivation.leibniz_inv,flow_apply]
  have h (i : Fin n) : pderiv (some i) (A.baseDen k) = 0 :=
    pderiv_eq_zero_of_notMem_vars fun hi =>
      mem_vars_iff_degreeOf_ne_zero.mp hi (A.baseDen_degree k i)
  change _ • (∑ i, w i • Ratio.diff (some i) (put (A.baseDen k))) = 0
  simp only [Ratio.apply_put,h,map_zero,smul_zero,sum_const_zero]

lemma fraction_prod (p : RingPoly n) (k : ℕ) (d : Fin K → ℕ) :
    A.fraction p k d =
      (put p * (put (A.base.atVar (none : Var n)) ^ k)⁻¹) *
      ∏ j, ((put (A.L j))⁻¹) ^ d j := by
  simp only [fraction,den,multi,div_eq_mul_inv,map_prod,map_pow,Finset.prod_inv_distrib,
    inv_pow]

theorem divided_power (A : Family n K N) (w : Fin n → ℂ_[2]) (γ : Fin K → ℂ_[2])
    (hw : ∀ i, ‖w i‖ ≤ 1) (hγ : ∀ j, ‖γ j‖ ≤ 1) (r k : ℕ) (d : Fin K → ℕ)
    {p : RingPoly n} {b : ℝ} {m : ℕ} (hp : Tame p b m) (a : ℕ)
    (hx : ∀ i : Fin n, i.val < a → p.degreeOf (some i) = 0)
    (P : Rat n → Prop) (hz : P 0) (ha : ∀ x y, P x → P y → P (x+y))
    (hf : ∀ p' d', Tame p' b m →
      (∀ i : Fin n, i.val < a → p'.degreeOf (some i) = 0) →
      d ≤ d' → (∀ j, d' j ≤ d j + 2*r) → P (A.fraction p' k d')) :
    P ((r.factorial:ℂ_[2])⁻¹ • ((A.direction w γ)^r) (A.fraction p k d)) := by
  let g := ∑ j, dworkGamma 2 • flow w (γ j • (put (A.L j))⁻¹)
  have hd : A.direction w γ = twist (flow w) (0+g) := by
    rw [direction,map_sum,Finset.smul_sum,zero_add]
  rw [hd,A.fraction_prod]
  change P (term (flow w) (0+g) r _)
  rw [term_mul]
  refine add_closed P hz ha _ _ ?_
  intro l _
  rw [term_static _ _ _ _ (A.flow_base w k)]
  obtain ⟨q,hq,he,heq⟩ := stable_poly hw hp (a:=a) hx l
  rw [heq]
  let y := put q * (put (A.base.atVar (none : Var n)) ^ k)⁻¹
  refine pole_product (flow w) (fun j => (put (A.L j))⁻¹) (A.drift w) γ (A.flow_pole w)
    (A.drift_norm hw) hγ d univ (r-l) (fun x => P (y*x)) (by rw [mul_zero];exact hz)
    (fun x z hx hz => by rw [mul_add];exact ha _ _ hx hz) ?_
  intro z d' hz' hd' hb
  have hq' : Tame (z • q) b m :=
    (hq.smul z).mono (mul_le_of_le_one_left hp.pos hz') le_rfl
  have hq'' : Early a (z • q) := by
    intro i hi
    rw [← C_mul']
    exact Nat.eq_zero_of_le_zero ((degreeOf_C_mul_le ..).trans (he i hi).le)
  have ht := hf _ d' hq' hq'' hd' (fun j => (hb j).trans (by omega))
  rw [A.fraction_prod,map_smul,smul_mul_assoc,smul_mul_assoc] at ht
  rw [mul_smul_comm]
  exact ht

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- TopDDivAtom -/
section
/-! Re-expansion of a divided derivative on a single relative coordinate. -/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum Gysin
open Dwork Finset MvPolynomial
open scoped Classical

variable {n K N : ℕ}

namespace Family

def orderCost (K N : ℕ) := N+3 + (N+1)*K*2

variable (A : Family n K N)

lemma fraction_scalar (s : A.FaceT) (a : MonicBase.Tag N) (u : Index (Var n)) :
    A.scalar s a u = A.fraction (A.numer s a u) (MonicBase.den none a (A.free s u))
      (A.pole s u) := rfl

lemma order_repack (s : A.FaceT) (a : MonicBase.Tag N) (u : Index (Var n))
    (r m : ℕ) (hm : total u ≤ m)
    (d : Fin K → ℕ) (hd : ∀ j, d j ≤ A.pole s u j + 2*r) :
    total (MonicBase.idx none a (A.free s u)) + MonicBase.den none a (A.free s u) +
      (N+1)*(∑ j, d j) ≤ orderCost K N * (m+r) + orderCost K N := by
  have h₀ : total (A.free s u) ≤ m := by
    refine le_trans ?_ hm
    exact sum_le_sum fun j _ => by
      unfold free
      split
      · exact Nat.zero_le _
      exact le_rfl
  have h₁ : total (MonicBase.idx none a (A.free s u)) + MonicBase.den none a (A.free s u)
      ≤ (N+3)*(m+r+1) := by
    refine (MonicBase.idx_bound _ _ _).trans ?_
    nlinarith
  have h₂ : (∑ j, d j) ≤ K * (2 * (m+r+1)) := by
    have hl (j : Fin K) : d j ≤ 2 * (m+r+1) := by
      apply (hd j).trans
      rw [pole]
      split
      · have he : u (some ((A.chart s).pl j)) ≤ total u :=
          single_le_sum (f:=u) (fun _ _ => Nat.zero_le _) (mem_univ _)
        omega
      omega
    simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
      (sum_le_sum (s:=univ) (g:=fun _ => 2 * (m+r+1)) fun j _ => hl j)
  exact (Nat.add_le_add h₁ (Nat.mul_le_mul_left (N+1) h₂)).trans_eq
    (by unfold orderCost;ring)

lemma rank_padded (s : A.FaceT) (p : RingPoly n) (k : ℕ)
    (h : ∀ i : Fin n, i.val < s.val.card → p.degreeOf (some i) = 0)
    (d : Fin K → ℕ) {u : Index (Var n)} (hd : A.pole s u ≤ d) :
    A.rankGe s.val.card (A.repack (A.fraction p k d)) := by
  refine A.rankGe_of_fraction A.detect _ s.property.1 d p k h ?_ _ (A.unpack_repack p k d)
  have hs : s.val ⊆ (univ.filter (fun j => d j ≠ 0)) := by
    intro j hj
    have ht := hd j
    rw [pole,ite_eq_left hj] at ht
    exact mem_filter.mpr ⟨mem_univ _,Nat.ne_of_gt ((Nat.succ_pos _).trans_le ht)⟩
  rw [← card_image_of_injOn s.property.2]
  exact card_le_card (image_mono A.β hs)

lemma expand_direction (s : A.FaceT) (a : MonicBase.Tag N) (u : Index (Var n))
    (w : Fin n → ℂ_[2]) (γ : Fin K → ℂ_[2]) (hw : ∀ i, ‖w i‖ ≤ 1)
    (hγ : ∀ j, ‖γ j‖ ≤ 1) (r m : ℕ) (hm : total u ≤ m) :
    let x := (r.factorial:ℂ_[2])⁻¹ • ((A.direction w γ)^r) (A.scalar s a u)
    A.Expanded x 1 (orderCost K N * (m+r) + orderCost K N) ∧
      A.rankGe s.val.card (A.repack x) := by
  let e := A.free s u
  have ht : Tame (A.numer s a u) 1 (total (MonicBase.idx none a e)) :=
    Tame.multi_good Tame.variable' _
  rw [A.fraction_scalar]
  exact A.divided_power w γ hw hγ r (MonicBase.den none a e) (A.pole s u) ht
    s.val.card (A.numer_degree s a u)
    (fun x => A.Expanded x 1 (orderCost K N * (m+r) + orderCost K N) ∧
      A.rankGe s.val.card (A.repack x))
    (by
      rw [map_zero]
      exact ⟨⟨by simp,fun _ => by rw [map_zero];exact Tame.zero zero_le_one⟩,rankGe.zero _ _⟩)
    (fun x y hx hy => ⟨hx.1.add hy.1,by rw [map_add];exact hx.2.add hy.2⟩)
    (fun p d hp he hd hl =>
      ⟨(A.expanded_elementary d _ hp).mono le_rfl (A.order_repack s a u r m hm d hl),
        A.rank_padded s p _ he d hd⟩)

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end
