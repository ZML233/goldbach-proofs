import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleTopDDefs
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleGysinTameDefs

/- GrDDefs -/
section
/-!
# Algebraic interface for a localized twisted differential
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.GD
open Finset MvPolynomial
open scoped Classical

abbrev K := ℂ_[2]
abbrev Pol (I : Type) := MvPolynomial I K

/-- Polynomial multiplication and commuting coordinate derivatives on coefficients. -/
structure Base (I M : Type) [AddCommGroup M] [Module K M] where
  mul : Pol I →ₐ[K] Module.End K M
  der : I → Module.End K M
  leibniz : ∀ i P x, der i (mul P x) = mul (pderiv i P) x + mul P (der i x)
  comm : ∀ i j x, der i (der j x) = der j (der i x)

variable {I M : Type} [AddCommGroup M] [Module K M]

namespace Base

variable (B : Base I M)

theorem mul_mul (p q : Pol I) (x : M) :
    B.mul p (B.mul q x) = B.mul (p*q) x := by
  rw [map_mul, mul_apply_eq_comp]

theorem mul_comm (p q : Pol I) (x : M) :
    B.mul p (B.mul q x) = B.mul q (B.mul p x) := by
  rw [B.mul_mul, B.mul_mul, show p*q = q*p by ring]

theorem mul_one (x : M) : B.mul 1 x = x := by rw [map_one]; rfl

theorem mul_C (z : K) (x : M) : B.mul (C z) x = z • x := by
  change B.mul (algebraMap K (Pol I) z) x = _
  rw [B.mul.commutes]
  rfl

def twist (a : K) (F : Pol I) (i : I) : Module.End K M :=
  B.der i + a • B.mul (pderiv i F)

theorem twist_apply (a : K) (F : Pol I) (i : I) (x : M) :
    B.twist a F i x = B.der i x + a • B.mul (pderiv i F) x := rfl

theorem twist_comm (a : K) (F : Pol I) (i j : I) (x : M) :
    B.twist a F i (B.twist a F j x) = B.twist a F j (B.twist a F i x) := by
  simp only [twist_apply, map_add, map_smul, B.leibniz]
  rw [B.comm i j, pderiv_comm i j, B.mul_comm (pderiv i F) (pderiv j F)]
  module

end Base

def ins : Pol I →ₐ[K] Pol (Option I) := rename some
def Y : Pol (Option I) := X none

theorem ins_nonder (h : Pol I) : pderiv none (ins h) = 0 := by
  induction h using MvPolynomial.induction_on with
  | C c => rw [ins, rename_C, pderiv_C]
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | mul_X f i hf =>
    rw [map_mul, pderiv_mul, hf, zero_mul, zero_add, ins, rename_X,
      pderiv_X_of_ne (by simp), mul_zero]

theorem ins_der (i : I) (h : Pol I) :
    pderiv (some i) (ins h) = ins (pderiv i h) :=
  pderiv_rename (Option.some_injective _) _ _

def rel (Q : Pol I) : Pol (Option I) := 1 - Y * ins Q

def delta (Q : Pol I) (i : I) : Pol (Option I) := Y^2 * ins (pderiv i Q)

def pd (Q : Pol I) (i : I) (g : Pol (Option I)) : Pol (Option I) :=
  pderiv (some i) g - delta Q i * pderiv none g

theorem pd_rel (Q : Pol I) (i : I) :
    pd Q i (rel Q) = rel Q * (-Y * ins (pderiv i Q)) := by
  rw [pd, rel, delta, map_sub, map_sub, pderiv_one, pderiv_one,
    pderiv_mul, pderiv_mul, ins_nonder, ins_der, Y, pderiv_X_self,
    pderiv_X_of_ne (by simp)]
  ring

theorem pd_pot (P Q : Pol I) (i : I) :
    pd Q i (Y * ins P) = Y * ins (pderiv i P) - delta Q i * ins P := by
  rw [pd, pderiv_mul, pderiv_mul, ins_nonder, ins_der, Y, pderiv_X_self,
    pderiv_X_of_ne (by simp)]
  ring

variable (B : Base (Option I) M)

abbrev locRel (Q : Pol I) := LinearMap.range (B.mul (rel Q))
abbrev Loc (Q : Pol I) := M ⧸ locRel B Q

def locMk (Q : Pol I) : M →ₗ[K] Loc B Q := (locRel B Q).mkQ

theorem locMk_surj (Q : Pol I) : Function.Surjective (locMk B Q) :=
  Submodule.mkQ_surjective _

theorem locMk_zero (Q : Pol I) (x : M) :
    locMk B Q x = 0 ↔ ∃ y, B.mul (rel Q) y = x :=
  Submodule.Quotient.mk_eq_zero _

theorem locMk_rel (Q : Pol I) (x : M) :
    locMk B Q (B.mul (rel Q) x) = 0 := (locMk_zero B Q _).mpr ⟨x,rfl⟩

def rationalRep (a : K) (P Q : Pol I) (i : I) : Module.End K M :=
  B.der (some i) - B.mul (delta Q i) * B.der none + a • B.mul (pd Q i (Y * ins P))

theorem rationalRep_apply (a : K) (P Q : Pol I) (i : I) (x : M) :
    rationalRep B a P Q i x = B.der (some i) x - B.mul (delta Q i) (B.der none x) +
      a • B.mul (pd Q i (Y * ins P)) x := rfl

theorem rationalRep_mul (a : K) (P Q : Pol I) (i : I) (q : Pol (Option I)) (x : M) :
    rationalRep B a P Q i (B.mul q x) = B.mul (pd Q i q) x +
      B.mul q (rationalRep B a P Q i x) := by
  rw [rationalRep_apply, B.leibniz, B.leibniz, map_add,
    B.mul_comm (delta Q i) q, B.mul_comm (pd Q i (Y * ins P)) q, rationalRep_apply,
    show pd Q i q = pderiv (some i) q - delta Q i * pderiv none q from rfl,
    B.mul_mul (delta Q i), map_sub, LinearMap.sub_apply,
    map_add, map_sub, map_smul]
  abel

theorem rationalRep_preserves (a : K) (P Q : Pol I) (i : I) :
    locRel B Q ≤ (locRel B Q).comap (rationalRep B a P Q i) := by
  rintro _ ⟨x,rfl⟩
  refine ⟨B.mul (-Y * ins (pderiv i Q)) x + rationalRep B a P Q i x, ?_⟩
  change _ = rationalRep B a P Q i (B.mul (rel Q) x)
  rw [rationalRep_mul, pd_rel, map_add, B.mul_mul]

def rational (a : K) (P Q : Pol I) (i : I) : Module.End K (Loc B Q) :=
  (locRel B Q).mapQ (locRel B Q) (rationalRep B a P Q i)
    (rationalRep_preserves B a P Q i)

theorem rational_mk (a : K) (P Q : Pol I) (i : I) (x : M) :
    rational B a P Q i (locMk B Q x) = locMk B Q (rationalRep B a P Q i x) := rfl


end ChowlaAndTwinPrimeOverFqT.Pole.GD
end
end

/- GrDMono -/
section
/-!
# Single-variable slices of a tagged polynomial
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.GD
open Finset MvPolynomial
open scoped Classical

open Gysin
open TgfqtLongProof.Polar.Forms (Tame)

variable {A B I J : Type}

def mono (j : ℕ) : Poly A I →ₗ[K] Poly A (Option I) where
  toFun f a := Y^j * ins (f a)
  map_add' f g := by funext; simp [mul_add]
  map_smul' c f := by funext; simp

theorem mono_apply (j : ℕ) (f : Poly A I) (a : A) :
    mono j f a = Y^j * ins (f a) := rfl

theorem option_ins (q : Pol I) : optionEquivLeft K I (ins q) = Polynomial.C q := by
  induction q using MvPolynomial.induction_on with
  | C => simp [ins]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, map_mul]; simp [ins]

def slice (j : ℕ) : Poly A (Option I) →ₗ[K] Poly A I where
  toFun f a := (optionEquivLeft K I (f a)).coeff j
  map_add' f g := by funext; simp
  map_smul' c f := by funext; simp

theorem slice_apply (j : ℕ) (f : Poly A (Option I)) (a : A) :
    slice j f a = (optionEquivLeft K I (f a)).coeff j := rfl

theorem slice_mono (j k : ℕ) (f : Poly A I) :
    slice j (mono k f) = if j = k then f else 0 := by
  funext a
  rw [slice_apply, mono_apply, map_mul, map_pow, option_ins, Y, optionEquivLeft_X_none,
    mul_comm, Polynomial.coeff_C_mul_X_pow]
  split <;> rfl

theorem slice_ext {f g : Poly A (Option I)} (h : ∀ j, slice j f = slice j g) : f = g := by
  funext a
  apply (optionEquivLeft K I).injective
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  exact congrFun (h j) a

theorem tame_ins {p : Pol I} {c : ℝ} {n : ℕ} (h : Tame p c n) : Tame (ins p) c n := by
  refine ⟨h.pos, fun x => ?_, (totalDegree_rename_le some p).trans h.deg⟩
  by_cases hx : ∃ y : I →₀ ℕ, y.mapDomain some = x
  · obtain ⟨y,rfl⟩ := hx
    rw [ins, coeff_rename_mapDomain _ (Option.some_injective _)]
    exact h.size _
  · rw [ins, coeff_rename_eq_zero _ _ _ (fun y hy => (hx ⟨y,hy⟩).elim), norm_zero]
    exact h.pos

def Box (f : Poly A I) (c : ℝ) (n : ℕ) : Prop := ∀ a, Tame (f a) c n

namespace Box
variable {f g : Poly A I} {c b : ℝ} {n m : ℕ}

theorem weak (hf : Box f c n) (hc : c ≤ b) (hn : n ≤ m) : Box f b m :=
  fun a => (hf a).mono hc hn

theorem zero (hc : 0 ≤ c) : Box (0 : Poly A I) c n := fun _ => Tame.zero hc

theorem add (hf : Box f c n) (hg : Box g c n) : Box (f+g) c n :=
  fun a => (hf a).add (hg a)

theorem neg (hf : Box f c n) : Box (-f) c n := by
  intro a
  simpa using (hf a).smul (-1)

theorem sub (hf : Box f c n) (hg : Box g c n) : Box (f-g) c n := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem smul (hf : Box f c n) (a : K) : Box (a • f) (‖a‖*c) n :=
  fun i => (hf i).smul a

theorem sum {U : Type} (s : Finset U) (u : U → Poly A I)
    (hc : 0 ≤ c) (hu : ∀ i ∈ s, Box (u i) c n) : Box (∑ i ∈ s, u i) c n := by
  intro a
  rw [Finset.sum_apply]
  exact Tame.tsum _ _ hc fun i hi => hu _ hi a

theorem lift (hf : Box f c n) (j : ℕ) : Box (mono j f) c (j+n) := by
  intro a
  simpa [mono_apply,Y] using ((Tame.variable' (p:=2) (none : Option I)).pow j).mul
    (tame_ins (hf a))

theorem slice' {g : Poly A (Option I)} (hg : Box g c n) (j : ℕ) :
    Box (slice j g) c (n-j) := by
  intro a
  rw [slice_apply]
  refine ⟨(hg a).pos, fun x => ?_, ?_⟩
  · rw [optionEquivLeft_coeff_coeff]
    exact (hg a).size _
  · by_cases h : j ≤ (g a).totalDegree
    · exact Nat.le_sub_of_add_le ((totalDegree_coeff_optionEquivLeft_add_le K I _ _ h).trans
        (hg a).deg)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
        rw [natDegree_optionEquivLeft]
        exact (degreeOf_le_totalDegree _ _).trans_lt (lt_of_not_ge h))]
      simp

end Box

variable [Fintype A]

def height (f : Poly A I) : ℕ := univ.sup fun a => (f a).totalDegree

theorem height_le {f : Poly A I} {c : ℝ} {n : ℕ} (hf : Box f c n) : height f ≤ n :=
  Finset.sup_le fun a _ => (hf a).deg

theorem slice_eq_zero {f : Poly A (Option I)} {j : ℕ} (hj : height f < j) :
    slice j f = 0 := by
  funext a
  rw [slice_apply]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  rw [natDegree_optionEquivLeft]
  exact (degreeOf_le_totalDegree _ _).trans_lt ((le_sup (f := fun i => (f i).totalDegree)
    (mem_univ a)).trans_lt hj)

theorem expand_mono (f : Poly A (Option I)) {n : ℕ} (hn : height f ≤ n) :
    f = ∑ j ∈ range (n+1), mono j (slice j f) := by
  apply slice_ext
  intro j
  rw [map_sum]
  by_cases hj : j ≤ n
  · rw [sum_eq_single_of_mem j (mem_range.mpr (by omega)), slice_mono, ite_eq_left rfl]
    exact fun k _ hk => by rw [slice_mono, ite_eq_right (Ne.symm hk)]
  · rw [slice_eq_zero (hn.trans_lt (lt_of_not_ge hj))]
    exact (sum_eq_zero fun i hi => by
      rw [slice_mono, ite_eq_right (show j ≠ i by have := mem_range.mp hi; omega)]).symm

variable {M : Type} [AddCommGroup M] [Module K M]

theorem mono_ext {F G : Poly A (Option I) →ₗ[K] M}
    (h : ∀ j f, F (mono j f) = G (mono j f)) : F = G := by
  apply LinearMap.ext
  intro f
  rw [expand_mono f le_rfl,map_sum,map_sum]
  exact sum_congr rfl (fun j _ => h j _)

def applyMono (u : ℕ → Poly A I →ₗ[K] M) (f : Poly A (Option I)) : M :=
  ∑ j ∈ range (height f + 1), u j (slice j f)

theorem applyMono_eq (u : ℕ → Poly A I →ₗ[K] M) (f : Poly A (Option I))
    {n : ℕ} (hn : height f ≤ n) :
    applyMono u f = ∑ j ∈ range (n+1), u j (slice j f) := by
  refine sum_subset (range_mono (Nat.succ_le_succ hn)) fun i _ hi => ?_
  have h : height f < i := by simp only [mem_range] at hi; omega
  rw [slice_eq_zero h, map_zero]

def onMono (u : ℕ → Poly A I →ₗ[K] M) : Poly A (Option I) →ₗ[K] M where
  toFun := applyMono u
  map_add' f g := by
    let n := height (f+g) + height f + height g
    rw [applyMono_eq u (f+g) (n:=n) (by unfold n; omega),
      applyMono_eq u f (n:=n) (by unfold n; omega), applyMono_eq u g (n:=n) (by unfold n; omega),
      ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [map_add, map_add]
  map_smul' b f := by
    let n := height (b • f) + height f
    rw [applyMono_eq u (b • f) (n:=n) (by unfold n; omega),
      applyMono_eq u f (n:=n) (by unfold n; omega), smul_sum]
    exact sum_congr rfl fun j _ => by rw [map_smul, map_smul]; rfl

theorem onMono_apply (u : ℕ → Poly A I →ₗ[K] M) (j : ℕ) (f : Poly A I) :
    onMono u (mono j f) = u j f := by
  let n := height (mono j f) + j
  change applyMono _ _ = _
  rw [applyMono_eq u _ (n:=n) (by unfold n; omega),
    sum_eq_single_of_mem j (mem_range.mpr (by unfold n; omega)), slice_mono, ite_eq_left rfl]
  exact fun k _ hk => by rw [slice_mono, ite_eq_right hk, map_zero]

theorem tame_onMono {F : Poly A (Option I) →ₗ[K] Poly B J} (a b d : ℕ)
    (h : ∀ j f (c : ℝ) (n : ℕ), 0 ≤ c → Box f c n →
      Box (F (mono j f)) ((b:ℝ)*((↑(j+n) : ℝ)+1)^d*c) (a*(j+n)+b)) :
    TameMap F := by
  refine ⟨a,b,d,fun f n c hc hf => ?_⟩
  change Box (F f) _ _
  change Box f c n at hf
  rw [expand_mono f (height_le hf), map_sum]
  refine Box.sum _ _ (by positivity) fun j hj => ?_
  have ht : j + (n-j) = n := Nat.add_sub_of_le (by have := mem_range.mp hj; omega)
  simpa only [ht] using h j (slice j f) c (n-j) hc (hf.slice' j)

end ChowlaAndTwinPrimeOverFqT.Pole.GD
end
end

/- GrDVertical -/
section
/-!
# A vertical exactness criterion for the two graph coordinates
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.GD
open Finset MvPolynomial
open scoped Classical

abbrev V (I : Type) := Option (Option I)
variable {I M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

def graph (P Q : Pol I) : Pol (V I) :=
  ins (Y * ins P) + Y * ins (rel Q)

def tail (P Q : Pol I) : Pol (V I) :=
  ins (ins P) - Y * ins (ins Q)

def deltaX (P Q : Pol I) (i : I) : Pol (V I) :=
  ins Y * tail (pderiv i P) (pderiv i Q)

def root (P : Pol I) : Pol (V I) := Y - ins (Y * ins P)

theorem pderiv_z_graph (P Q : Pol I) :
    pderiv none (graph P Q) = ins (rel Q) := by
  rw [graph, map_add, pderiv_mul, ins_nonder, ins_nonder, Y, pderiv_X_self]
  ring

theorem pderiv_y_graph (P Q : Pol I) :
    pderiv (some none) (graph P Q) = tail P Q := by
  rw [graph, map_add, pderiv_mul (f:=Y), ins_der, ins_der, rel, map_sub, map_sub, pderiv_one,
    pderiv_mul, pderiv_mul, ins_nonder, ins_nonder, tail, Y, Y, pderiv_X_self,
    pderiv_X_of_ne (by simp)]
  simp [sub_eq_add_neg]

theorem pderiv_x_graph (P Q : Pol I) (i : I) :
    pderiv (some (some i)) (graph P Q) = deltaX P Q i := by
  rw [graph, map_add, pderiv_mul (f:=Y), ins_der, ins_der, rel, map_sub, map_sub, pderiv_one,
    pderiv_mul, pderiv_mul, ins_der, ins_der, deltaX, tail, Y, Y,
    pderiv_X_of_ne (by simp), pderiv_X_of_ne (by simp)]
  simp [ins]
  ring

theorem root_tail (P Q : Pol I) :
    root P = Y * ins (rel Q) - ins Y * tail P Q := by
  simp only [root, rel, tail, map_mul, map_sub, map_one]
  ring

theorem tail_root (P Q : Pol I) :
    tail P Q = ins (ins P) * ins (rel Q) - ins (ins Q) * root P := by
  simp only [root, rel, tail, map_mul, map_sub, map_one]
  ring

/-- The three vertical exactness statements and the induced horizontal action. -/
structure Vertical (D : V I → Module.End K M) (d : I → Module.End K N)
    (L : M →ₗ[K] N) : Prop where
  surj : Function.Surjective L
  inj : Function.Injective (D none)
  regular : ∀ x y, D (some none) x = D none y → ∃ z, D none z = x
  kernel : ∀ x, L x = 0 ↔ ∃ y z, D (some none) y + D none z = x
  horiz : ∀ i x, L (D (some (some i)) x) = d i (L x)

variable (A : Base (Option I) N) (B : Base (V I) M)

/-- Substitution at Z=Y P, with division by the monic relation Z−Y P. -/
structure Substitution (P : Pol I) where
  ev : M →ₗ[K] N
  div : Module.End K M
  surj : Function.Surjective ev
  mul : ∀ q x, ev (B.mul (ins q) x) = A.mul q (ev x)
  z : ∀ x, ev (B.mul Y x) = A.mul (Y * ins P) (ev x)
  der : ∀ i x, A.der i (ev x) = ev (B.der (some i) x) +
    A.mul (pderiv i (Y * ins P)) (ev (B.der none x))
  kernel : ∀ x, ev x = 0 → B.mul (root P) (div x) = x
  div_root : ∀ x, div (B.mul (root P) x) = x
  div_mul : ∀ q x, div (B.mul (ins q) x) = B.mul (ins q) (div x)

def conn (a : K) (P Q : Pol I) (i : I) : Module.End K M :=
  B.der (some (some i)) - B.mul (ins (delta Q i)) * B.der (some none) +
    B.mul (deltaX P Q i) * B.der none + a • B.mul (deltaX P Q i) -
    B.mul (ins (Y * ins (pderiv i Q)))

/-- Conjugation by (1+∂Z/a) raised to the Y-degree. -/
structure Straightening (a : K) (P Q : Pol I) where
  phi : M ≃ₗ[K] M
  H : M ≃ₗ[K] M
  z : ∀ x, phi (B.twist a (graph P Q) none x) = B.mul (ins (rel Q)) (H (phi x))
  y : ∀ x, phi (B.twist a (graph P Q) (some none) x) =
    B.mul (ins (rel Q)) (phi (B.der (some none) x)) + a • B.mul (tail P Q) (phi x)
  x : ∀ i x, phi (B.twist a (graph P Q) (some (some i)) x) = conn B a P Q i (phi x)

variable {A B} {P Q : Pol I} {a : K}
namespace Substitution
variable (E : Substitution A B P)

theorem ev_root (x : M) : E.ev (B.mul (root P) x) = 0 := by
  rw [root, map_sub, LinearMap.sub_apply, map_sub, E.z, E.mul, sub_self]

theorem ev_deltaX (Q : Pol I) (i : I) (x : M) :
    E.ev (B.mul (deltaX P Q i) x) = A.mul (pd Q i (Y * ins P)) (E.ev x) := by
  rw [deltaX, tail, ← B.mul_mul, E.mul, map_sub, LinearMap.sub_apply, map_sub, E.mul,
    ← B.mul_mul, E.z, E.mul, map_sub, A.mul_mul, A.mul_mul, A.mul_mul, pd_pot,
    map_sub, LinearMap.sub_apply]
  rw [show Y * (Y * ins P) * ins (pderiv i Q) = delta Q i * ins P by unfold delta; ring]

theorem ev_tail (Q : Pol I) (x : M) :
    E.ev (B.mul (tail P Q) x) = A.mul (rel Q) (A.mul (ins P) (E.ev x)) := by
  rw [tail_root, map_sub, LinearMap.sub_apply, map_sub, ← B.mul_mul, ← B.mul_mul,
    E.mul, E.mul, E.mul, E.ev_root, map_zero, sub_zero, A.mul_comm]

theorem ev_conn (a : K) (Q : Pol I) (i : I) (x : M) :
    E.ev (conn B a P Q i x) = rationalRep A a P Q i (E.ev x) -
      A.mul (Y * ins (pderiv i Q)) (E.ev x) := by
  simp only [conn, LinearMap.sub_apply, LinearMap.add_apply, mul_apply_eq_comp,
    LinearMap.smul_apply, map_sub, map_add, map_smul, E.mul, E.ev_deltaX,
    rationalRep_apply, E.der]
  rw [A.mul_mul (delta Q i), pd, map_sub, LinearMap.sub_apply]
  abel

theorem ev_conn_Y (a : K) (Q : Pol I) (i : I) (x : M) :
    A.mul Y (E.ev (conn B a P Q i x)) =
      rationalRep A a P Q i (A.mul Y (E.ev x)) := by
  have h : pd Q i Y = -delta Q i := by
    rw [pd, Y, pderiv_X_self, pderiv_X_of_ne (by simp), mul_one, zero_sub]
  rw [E.ev_conn, rationalRep_mul, h, map_neg, LinearMap.neg_apply, map_sub, A.mul_mul Y]
  rw [show Y * (Y * ins (pderiv i Q)) = delta Q i by unfold delta; ring]
  abel

end Substitution

end ChowlaAndTwinPrimeOverFqT.Pole.GD
end
end

/- GrDCollapse -/
section
/-!
# Eliminating an injective first direction from an exterior complex
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.GD
open Finset MvPolynomial
open scoped Classical

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms

variable {I M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

scoped instance optionOrder [LinearOrder I] : LinearOrder (Option I) :=
  inferInstanceAs (LinearOrder (WithBot I))

variable [LinearOrder I] [Fintype I]

def Low (D : I → Module.End K M) : Prop :=
  ∀ f, f univ = 0 → exterior D f = 0 → ∃ g, exterior D g = f

theorem exterior_zero (D : I → Module.End K M) (hc : ∀ i j x, D i (D j x) = D j (D i x))
    (f : Form I M) : exterior D (exterior D f) = 0 := by
  rw [expand_simple (p:=2) f, map_sum, map_sum]
  exact sum_eq_zero fun _ _ => exterior_twice D hc _ _

theorem exterior_map (D : I → Module.End K M) (d : I → Module.End K N)
    (L : M →ₗ[K] N) (h : ∀ i x, L (D i x) = d i (L x)) (f : Form I M) (S : Finset I) :
    L (exterior D f S) = exterior d (L ∘ f) S := by
  simp only [exterior, LinearMap.sum_apply, Finset.sum_apply, map_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S <;> simp [directed, hi, h]

namespace Split

def lo (f : Form (Option I) M) : Form I M := fun S => f (S.image some)
def hi (f : Form (Option I) M) : Form I M := fun S => f (insert none (S.image some))

def pack (u v : Form I M) : Form (Option I) M :=
  fun S => if none ∈ S then v S.eraseNone else u S.eraseNone

omit [AddCommGroup M] [Module K M] [Fintype I] in
theorem lo_pack (u v : Form I M) : lo (pack u v) = u := by
  funext S
  simp [lo,pack]

omit [AddCommGroup M] [Module K M] [Fintype I] in
theorem hi_pack (u v : Form I M) : hi (pack u v) = v := by
  funext S
  have hs : (insert none (S.image some)).eraseNone = S := by ext; simp
  simp [hi,pack,hs]

omit [AddCommGroup M] [Module K M] [Fintype I] in
theorem pack_both (f : Form (Option I) M) : pack (lo f) (hi f) = f := by
  funext S
  by_cases h : none ∈ S
  · simp only [pack, h, ite_true, hi, image_some_eraseNone, insert_erase h]
  · simp only [pack, h, ite_false, lo, image_some_eraseNone, erase_eq_of_notMem h]

omit [AddCommGroup M] [Module K M] [Fintype I] in
theorem ext (f g : Form (Option I) M) (hl : lo f = lo g) (hh : hi f = hi g) : f = g := by
  rw [← pack_both f, hl, hh, pack_both]

omit [AddCommGroup M] [Module K M] in
theorem hi_top (f : Form (Option I) M) : hi f univ = f univ := by
  have hj : insert none ((univ : Finset I).image some) = univ := by
    ext i
    cases i <;> simp
  rw [hi, hj]

omit [Fintype I] in
theorem some_sgn (S : Finset I) (i : I) : sgn 2 (S.image some) (some i) = sgn 2 S i := by
  rw [sgn,sgn, filter_image, card_image_of_injective _ (Option.some_injective _)]
  congr 2

omit [Fintype I] in
theorem erase_some (S : Finset I) (i : I) :
    (S.image some).erase (some i) = (S.erase i).image some := by
  ext j
  cases j <;> simp

theorem ext_lo (D : Option I → Module.End K M) (f : Form (Option I) M) :
    lo (exterior D f) = exterior (D ∘ some) (lo f) := by
  funext S
  simp only [lo, exterior, LinearMap.sum_apply, Finset.sum_apply, LinearMap.add_apply, Pi.add_apply, Fintype.sum_option]
  have h0 : directed none (D none) f (S.image some) = 0 := by simp [directed]
  rw [h0, zero_add]
  refine sum_congr rfl fun i _ => ?_
  simp [directed, erase_some, some_sgn, lo]

theorem ext_hi (D : Option I → Module.End K M) (f : Form (Option I) M) :
    hi (exterior D f) = (D none) ∘ lo f - exterior (D ∘ some) (hi f) := by
  funext S
  simp only [hi, lo, Pi.sub_apply, exterior, LinearMap.sum_apply, Finset.sum_apply, LinearMap.add_apply, Pi.add_apply,
    Fintype.sum_option, Function.comp_apply, sub_eq_add_neg, ← sum_neg_distrib]
  have hn : none ∉ S.image some := by simp
  have he : sgn 2 (insert none (S.image some)) none = 1 := by
    rw [sgn]
    convert pow_zero (-1 : K) using 1
    congr 1
    apply card_eq_zero.mpr
    ext i
    cases i <;> simp
    exact fun _ => (bot_le : (⊥ : WithBot I) ≤ _)
  have h0 : directed none (D none) f (insert none (S.image some)) = D none (f (S.image some)) := by
    simp [directed, he, erase_insert hn]
  rw [h0]
  refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
  have hg : sgn 2 (insert none (S.image some)) (some i) = -sgn 2 S i := by
    rw [sgn_more 2 hn, some_sgn]
    split
    · rw [neg_one_mul]
    · rename_i h
      exact (h (WithBot.bot_lt_coe i)).elim
  by_cases hS : i ∈ S <;>
    simp [directed, hg, hi, hS, erase_insert_of_ne (show (none : Option I) ≠ some i by simp), erase_some]

end Split

open Split

theorem low_step (D : Option I → Module.End K M) (d : I → Module.End K N)
    (L : M →ₗ[K] N)
    (hc : ∀ i j x, D i (D j x) = D j (D i x))
    (hs : Function.Surjective L) (hn : Function.Injective (D none))
    (hk : ∀ x, L x = 0 ↔ ∃ y, D none y = x)
    (hh : ∀ i x, L (D (some i) x) = d i (L x))
    (hd : Low d) : Low D := by
  intro f ht hf
  have he : (D none) ∘ lo f = exterior (D ∘ some) (hi f) := by
    apply sub_eq_zero.mp
    rw [← ext_hi, hf]
    rfl
  have hz : exterior d (L ∘ hi f) = 0 := by
    funext S
    rw [← exterior_map (D ∘ some) d L hh, ← he, Function.comp_apply]
    exact (hk _).mpr ⟨_,rfl⟩
  obtain ⟨v,hv⟩ := hd _ (by rw [Function.comp_apply, hi_top, ht, map_zero]) hz
  choose w hw using fun S => hs (v S)
  have hw' : L ∘ w = v := funext hw
  have hprim (S : Finset I) : ∃ z, D none z = hi f S - exterior (D ∘ some) w S := by
    apply (hk _).mp
    rw [map_sub, exterior_map (D ∘ some) d L hh, hw', hv]
    exact sub_self _
  choose z hz' using hprim
  have hz'' : (D none) ∘ z = hi f - exterior (D ∘ some) w := funext hz'
  refine ⟨pack z (-w), Split.ext _ _ ?_ ?_⟩
  · rw [ext_lo, lo_pack]
    funext S
    apply hn
    rw [exterior_map (D ∘ some) (D ∘ some) (D none) (fun i => hc none (some i)),
      hz'', map_sub, exterior_zero (D ∘ some) (fun i j => hc (some i) (some j)),
      sub_zero, ← he]
    rfl
  · rw [ext_hi, lo_pack, hi_pack, hz'', map_neg]
    abel

theorem Vertical.low {D : V I → Module.End K M} {d : I → Module.End K N} {L : M →ₗ[K] N}
    (h : Vertical D d L) (hc : ∀ i j x, D i (D j x) = D j (D i x)) (hd : Low d) : Low D := by
  let R := LinearMap.range (D none)
  let q := R.mkQ
  have hq : Function.Surjective q := Submodule.mkQ_surjective _
  have hz (x : M) : q x = 0 ↔ ∃ z, D none z = x := Submodule.Quotient.mk_eq_zero _
  have hs (i : Option I) : R ≤ R.comap (D (some i)) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨D (some i) x, hc none (some i) x⟩
  let e : Option I → Module.End K (M ⧸ R) := fun i => R.mapQ R (D (some i)) (hs i)
  have he (i : Option I) (x : M) : e i (q x) = q (D (some i) x) := rfl
  have hk : R ≤ LinearMap.ker L := by
    rintro _ ⟨z,rfl⟩
    exact (h.kernel _).mpr ⟨0,z,by rw [map_zero,zero_add]⟩
  let p := R.liftQ L hk
  have hp (x : M) : p (q x) = L x := rfl
  refine low_step D e q hc hq h.inj hz (fun _ _ => rfl) ?_
  refine low_step e d p ?_ ?_ ?_ ?_ ?_ hd
  · intro i j x
    obtain ⟨u,rfl⟩ := hq x
    rw [he, he, he, he, hc]
  · intro y
    obtain ⟨x,rfl⟩ := h.surj y
    exact ⟨q x,rfl⟩
  · intro x y hxy
    obtain ⟨u,rfl⟩ := hq x
    obtain ⟨v,rfl⟩ := hq y
    rw [he, he, ← sub_eq_zero, ← map_sub, hz, ← map_sub] at hxy
    obtain ⟨z,hz'⟩ := hxy
    rw [← sub_eq_zero, ← map_sub, hz]
    exact h.regular _ _ hz'.symm
  · intro x
    obtain ⟨u,rfl⟩ := hq x
    rw [hp, h.kernel]
    constructor
    · rintro ⟨v,z,rfl⟩
      refine ⟨q v, ?_⟩
      rw [he, map_add, (hz _).mpr ⟨z,rfl⟩, add_zero]
    · rintro ⟨y,hy⟩
      obtain ⟨v,rfl⟩ := hq y
      rw [he, eq_comm, ← sub_eq_zero, ← map_sub, hz] at hy
      obtain ⟨z,hz'⟩ := hy
      exact ⟨v,z, by rw [hz', add_sub_cancel]⟩
  · intro i x
    obtain ⟨u,rfl⟩ := hq x
    rw [he, hp, hp, h.horiz]

end ChowlaAndTwinPrimeOverFqT.Pole.GD
end
end

/- GrDGysin -/
section
/-!
# Removing the auxiliary localization in low degrees
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.GD
open Finset MvPolynomial
open scoped Classical

open TgfqtLongProof.Polar.Forms (Form exterior)
open Split

variable {I M N U W : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]

/-- A principal-part quotient and a section of its normal cokernel. -/
structure Removal (D : Option I → Module.End K M) (d : Option I → Module.End K N)
    (P : Option I → Module.End K U) (F : I → Module.End K W)
    (e : M →ₗ[K] N) (p : N →ₗ[K] U) (r : W →ₗ[K] U) : Prop where
  einj : Function.Injective e
  psurj : Function.Surjective p
  kernel : ∀ x, p x = 0 ↔ ∃ y, e y = x
  emap : ∀ i x, e (D i x) = d i (e x)
  pmap : ∀ i x, p (d i x) = P i (p x)
  rmap : ∀ i x, r (F i x) = P (some i) (r x)
  decomp : ∀ x, ∃ y z, x = P none y + r z
  unique : ∀ y z, P none y = r z → y = 0 ∧ z = 0

def below (n : ℕ) (x : Form I M) : Form I M :=
  fun S => if S.card < n then x S else 0

variable [Fintype I] [LinearOrder I]

theorem exterior_below (D : I → Module.End K M) (n : ℕ) (x : Form I M) :
    exterior D (below n x) = below (n+1) (exterior D x) := by
  funext S
  by_cases hs : S.card < n+1
  · simp only [below, hs, ite_true, exterior, LinearMap.sum_apply, Finset.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · have h : (S.erase i).card < n := by
        rw [card_erase_of_mem hi]
        have hp : 0 < S.card := card_pos.mpr ⟨i,hi⟩
        omega
      rw [card_erase_of_mem hi] at h
      simp [TgfqtLongProof.Polar.Forms.directed, hi, h, below]
    · simp [TgfqtLongProof.Polar.Forms.directed, hi]
  · simp only [below, hs, ite_false, exterior, LinearMap.sum_apply, Finset.sum_apply]
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ S
    · have h : ¬(S.erase i).card < n := by rw [card_erase_of_mem hi]; omega
      rw [card_erase_of_mem hi] at h
      simp [TgfqtLongProof.Polar.Forms.directed, hi, h, below]
    · simp [TgfqtLongProof.Polar.Forms.directed, hi]

omit [Module K M] [LinearOrder I] in
theorem below_of_top (x : Form I M) (hx : x univ = 0) :
    below (Fintype.card I) x = x := by
  funext S
  unfold below
  split
  · rfl
  · rename_i hs
    have h := eq_univ_of_card S (le_antisymm (card_le_univ S) (le_of_not_gt hs))
    rw [h,hx]

namespace Removal
variable {D : Option I → Module.End K M} {d : Option I → Module.End K N}
    {P : Option I → Module.End K U} {F : I → Module.End K W}
    {e : M →ₗ[K] N} {p : N →ₗ[K] U} {r : W →ₗ[K] U} (h : Removal D d P F e p r)
    (hd : ∀ i j x, d i (d j x) = d j (d i x))
    (hf : ∀ f : Form I W, (∀ S, Fintype.card I ≤ S.card+1 → f S = 0) →
      exterior F f = 0 → ∃ y, exterior F y = f)
include h hd

omit [Fintype I] [LinearOrder I] in
theorem comm (i j : Option I) (x : U) : P i (P j x) = P j (P i x) := by
  obtain ⟨w,rfl⟩ := h.psurj x
  rw [← h.pmap, ← h.pmap, ← h.pmap, ← h.pmap, hd]

include hf

theorem quotient_exact (x : Form (Option I) U)
    (hx : ∀ S, Fintype.card I ≤ S.card → x S = 0)
    (hc : exterior P x = 0) : ∃ y, exterior P y = x := by
  choose a b hab using fun S => h.decomp (hi x S)
  have hab' : hi x = P none ∘ a + r ∘ b := funext hab
  have hb (S : Finset I) (hs : Fintype.card I ≤ S.card+1) : b S = 0 := by
    have hz : hi x S = 0 := by
      apply hx
      rw [card_insert_of_notMem (by simp), card_image_of_injective _ (Option.some_injective _)]
      exact hs
    have hp : P none (a S) = r (-b S) := by
      rw [map_neg, ← add_eq_zero_iff_eq_neg, ← hab, hz]
    exact neg_eq_zero.mp (h.unique _ _ hp).2
  have he : P none ∘ lo x = exterior (P ∘ some) (hi x) := by
    apply sub_eq_zero.mp
    rw [← ext_hi, hc]
    rfl
  rw [hab', map_add] at he
  have hu (S : Finset I) : lo x S - exterior (P ∘ some) a S = 0 ∧ exterior F b S = 0 := by
    apply h.unique
    rw [map_sub, exterior_map (P ∘ some) (P ∘ some) (P none)
        (fun i => h.comm hd none (some i)), exterior_map F (P ∘ some) r h.rmap]
    have hS : P none (lo x S) = exterior (P ∘ some) (P none ∘ a) S +
        exterior (P ∘ some) (r ∘ b) S := congrFun he S
    rw [hS, add_sub_cancel_left]
  obtain ⟨z,hz⟩ := hf b hb (funext fun S => (hu S).2)
  refine ⟨pack a (-(r ∘ z)), Split.ext _ _ ?_ ?_⟩
  · rw [ext_lo, lo_pack]
    exact funext fun S => (sub_eq_zero.mp (hu S).1).symm
  · rw [ext_hi, lo_pack, hi_pack, map_neg, sub_neg_eq_add, hab']
    have h' : exterior (P ∘ some) (r ∘ z) = r ∘ b := by
      funext S
      rw [← exterior_map F (P ∘ some) r h.rmap, hz]
      rfl
    rw [h']

theorem exact_of (x : Form (Option I) M) (hx : x univ = 0)
    (he : ∃ y, exterior d y = e ∘ x) : ∃ y, exterior D y = x := by
  obtain ⟨y,hy⟩ := he
  let z := below (Fintype.card I) y
  have hz : exterior d z = e ∘ x := by
    unfold z
    rw [exterior_below, hy, ← Fintype.card_option, below_of_top]
    rw [Function.comp_apply, hx, map_zero]
  have hc : exterior P (p ∘ z) = 0 := by
    funext S
    rw [← exterior_map d P p h.pmap, hz]
    exact (h.kernel _).mpr ⟨x S,rfl⟩
  have hs (S : Finset (Option I)) (hs : Fintype.card I ≤ S.card) : (p ∘ z) S = 0 := by
    simp [z, below, not_lt.mpr hs]
  obtain ⟨v,hv⟩ := h.quotient_exact hd hf _ hs hc
  choose w hw using fun S => h.psurj (v S)
  have hw' : p ∘ w = v := funext hw
  have hk (S : Finset (Option I)) : ∃ a, e a = z S - exterior d w S := by
    apply (h.kernel _).mp
    rw [map_sub, exterior_map d P p h.pmap, hw', hv]
    exact sub_self _
  choose a ha using hk
  have ha' : e ∘ a = z - exterior d w := funext ha
  refine ⟨a,?_⟩
  funext S
  apply h.einj
  rw [exterior_map D d e h.emap, ha', map_sub, exterior_zero d hd, sub_zero, hz]
  rfl

end Removal

end ChowlaAndTwinPrimeOverFqT.Pole.GD
end
end

/- GrDHorizontal -/
section
/-!
# Horizontal classes in the relative top degree
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.GD
open Finset MvPolynomial
open scoped Classical

open TgfqtLongProof.Polar.Forms (Form exterior)
open Split
variable {I M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

variable [Fintype I] [LinearOrder I]

def Horizontal (D : I → Module.End K M) (T : Module.End K M) (B : ℕ) : Prop :=
  ∃ A : Fin B → M, ∀ x : M, (∃ y : Form I M, T x = exterior D y univ) →
    ∃ y : Form I M, x - exterior D y univ ∈ Submodule.span K (Set.range A)

theorem top_split (D : V I → Module.End K M) (f : Form (V I) M) :
    exterior D f univ = D none (lo f univ) - D (some none) (lo (hi f) univ) +
      exterior (fun i => D (some (some i))) (hi (hi f)) univ := by
  rw [← hi_top (exterior D f), ext_hi, Pi.sub_apply,
    ← hi_top (exterior (D ∘ some) (hi f)), ext_hi, Pi.sub_apply]
  simp only [Function.comp_apply, sub_sub_eq_add_sub, Function.comp_def]
  abel

namespace Vertical
variable {D : V I → Module.End K M} {d : I → Module.End K N}
    {L : M →ₗ[K] N} (h : Vertical D d L)
include h

omit [Fintype I] [LinearOrder I] in
theorem z_zero (z : M) : L (D none z) = 0 :=
  (h.kernel _).mpr ⟨0,z,by rw [map_zero,zero_add]⟩

omit [Fintype I] [LinearOrder I] in
theorem y_zero (y : M) : L (D (some none) y) = 0 :=
  (h.kernel _).mpr ⟨y,0,by rw [map_zero,add_zero]⟩

theorem top (f : Form (V I) M) :
    L (exterior D f univ) = exterior d (L ∘ hi (hi f)) univ := by
  rw [top_split, map_add, map_sub, h.z_zero, h.y_zero, sub_zero, zero_add,
    exterior_map _ _ _ h.horiz]

theorem lift_top (x : M) (y : Form I N) (hx : L x = exterior d y univ) :
    ∃ f : Form (V I) M, x = exterior D f univ := by
  choose w hw using fun S => h.surj (y S)
  have hy : L ∘ w = y := funext hw
  let g := fun i => D (some (some i))
  have hz : L (x - exterior g w univ) = 0 := by
    rw [map_sub, exterior_map g d L h.horiz, hy, hx, sub_self]
  obtain ⟨u,v,huv⟩ := (h.kernel _).mp hz
  refine ⟨pack (fun _ => v) (pack (fun _ => -u) w), ?_⟩
  rw [top_split, lo_pack, hi_pack, lo_pack, hi_pack, map_neg, sub_neg_eq_add, add_comm _ (D _ u),
    huv, sub_add_cancel]

theorem horizontal (T : Module.End K M) (t : Module.End K N)
    (hL : ∀ x, L (T x) = t (L x)) {B : ℕ} (hb : Horizontal d t B) : Horizontal D T B := by
  obtain ⟨A,hA⟩ := hb
  choose A' hA' using fun i => h.surj (A i)
  refine ⟨A',?_⟩
  rintro x ⟨y,hy⟩
  have hh : t (L x) = exterior d (L ∘ hi (hi y)) univ := by
    rw [← hL, hy, h.top]
  obtain ⟨z,hz⟩ := hA (L x) ⟨_,hh⟩
  have hs : (Submodule.span K (Set.range A')).map L = Submodule.span K (Set.range A) := by
    rw [Submodule.map_span, ← Set.range_comp, show L ∘ A' = A from funext hA']
  rw [← hs] at hz
  obtain ⟨v,hv,hv'⟩ := hz
  obtain ⟨f,hf⟩ := h.lift_top (x-v) z (by rw [map_sub,hv', sub_sub_cancel])
  exact ⟨f, by rw [← hf, sub_sub_cancel]; exact hv⟩

theorem lower (hc : ∀ i j x, D i (D j x) = D j (D i x))
    (f : Form (V I) M) (hh : hi (hi f) = 0) (hf : exterior D f = 0) :
    ∃ y, exterior D y = f := by
  have he : (D none) ∘ lo f = exterior (D ∘ some) (hi f) := by
    apply sub_eq_zero.mp
    rw [← ext_hi, hf]
    rfl
  have hz (S : Finset I) : D (some none) (lo (hi f) S) = D none (hi (lo f) S) := by
    have ht := congrArg hi he
    rw [ext_hi, hh, map_zero, sub_zero] at ht
    exact congrFun ht.symm S
  choose z hz' using fun S => h.regular _ _ (hz S)
  let u := pack z (0 : Form I M)
  have hu : D none ∘ u = hi f := by
    apply Split.ext
    · change D none ∘ lo u = _
      rw [show lo u = z from lo_pack _ _]
      exact funext hz'
    · change D none ∘ hi u = _
      rw [show hi u = 0 from hi_pack _ _, hh]
      funext S
      exact map_zero _
  refine ⟨pack u 0, Split.ext _ _ ?_ ?_⟩
  · rw [ext_lo, lo_pack]
    funext S
    apply h.inj
    rw [exterior_map (D ∘ some) (D ∘ some) (D none) (fun i => hc none (some i)), hu, ← he]
    rfl
  · rw [ext_hi, lo_pack, hi_pack, map_zero, sub_zero, hu]

end Vertical

end ChowlaAndTwinPrimeOverFqT.Pole.GD
end
end

/- GrDCone -/
section
/-!
# Horizontal generation controls the low cohomology of the total complex
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.GD
open Finset MvPolynomial
open scoped Classical

open TgfqtLongProof.Polar.Forms (Form exterior)
open Split
variable {I M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

namespace Cone

theorem section_of_range (f : M →ₗ[K] N) : ∃ s : N →ₗ[K] M, ∀ x, f (s (f x)) = f x := by
  obtain ⟨u,hu⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr f.surjective_rangeRestrict)
  obtain ⟨v,hv⟩ := u.exists_extend
  refine ⟨v, fun x => ?_⟩
  have h : f.rangeRestrict (v (f x)) = f.rangeRestrict x := by
    have h1 : v (f x) = u (f.rangeRestrict x) := DFunLike.congr_fun hv (f.rangeRestrict x)
    rw [h1]
    exact DFunLike.congr_fun hu _
  exact congrArg Subtype.val h

variable [Fintype I] [LinearOrder I] {d : Option I → Module.End K M}
    (hc : ∀ i j x, d i (d j x) = d j (d i x)) (hl : Low (d ∘ some))

theorem cycle_eq (x : Form (Option I) M) (he : exterior d x = 0) :
    d none ∘ lo x = exterior (d ∘ some) (hi x) := by
  apply sub_eq_zero.mp
  rw [← ext_hi, he]
  rfl

include hc hl

theorem exact_of_top (x : Form (Option I) M) (hx : x univ = 0) (he : exterior d x = 0)
    (w : Form I M) (hw : lo x univ = exterior (d ∘ some) w univ) :
    ∃ y, exterior d y = x := by
  let D := d ∘ some
  have hD : ∀ i j u, D i (D j u) = D j (D i u) := fun _ _ => hc _ _
  have hz : exterior D (lo x) = 0 := by
    rw [← ext_lo, he]
    rfl
  have h1 : exterior D (lo x - exterior D w) = 0 := by
    rw [map_sub, hz, exterior_zero _ hD, sub_zero]
  obtain ⟨z,hz'⟩ := hl _ (show (lo x - exterior D w) univ = 0 from sub_eq_zero.mpr hw) h1
  let u := below (Fintype.card I) (z+w)
  have hu : exterior D u = lo x := by
    unfold u
    change exterior D z = lo x - exterior D w at hz'
    rw [exterior_below, map_add, hz', sub_add_cancel]
    funext S
    exact ite_eq_left (Nat.lt_succ_of_le (card_le_univ S))
  have ht : u univ = 0 := by simp [u,below]
  have hv : exterior D (d none ∘ u - hi x) = 0 := by
    rw [map_sub, sub_eq_zero]
    funext S
    rw [← exterior_map D D (d none) (fun i => hc none (some i)), hu]
    exact congrFun (cycle_eq x he) S
  obtain ⟨v,hv'⟩ := hl _ (by rw [Pi.sub_apply, Function.comp_apply, ht, map_zero,
    hi_top, hx, sub_zero]) hv
  refine ⟨pack u v, Split.ext _ _ ?_ ?_⟩
  · rw [ext_lo, lo_pack]
    exact hu
  · rw [ext_hi, lo_pack, hi_pack, hv', sub_sub_cancel]

theorem lower (x : Form (Option I) M)
    (hx : ∀ S, Fintype.card (Option I) ≤ S.card+1 → x S = 0)
    (he : exterior d x = 0) : ∃ y, exterior d y = x := by
  refine exact_of_top hc hl x (hx _ (by simp)) he 0 ?_
  rw [map_zero, lo]
  exact hx _ (by rw [card_image_of_injective _ (Option.some_injective _),
    card_univ, Fintype.card_option])

def cycles (d : Option I → Module.End K M) : Submodule K (Form (Option I) M) :=
  LinearMap.ker (LinearMap.proj univ) ⊓ LinearMap.ker (exterior d)

def residual (d : Option I → Module.End K M) : (cycles d × Form I M) →ₗ[K] M where
  toFun z := lo z.1.val univ - exterior (d ∘ some) z.2 univ
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, lo, Pi.add_apply, map_add]
    abel
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower, lo,
      Pi.smul_apply, map_smul, RingHom.id_apply, smul_sub]

theorem bound {B : ℕ} (hh : Horizontal (d ∘ some) (d none) B) :
    ∃ a : Fin B → Form (Option I) M, ∀ x, x univ = 0 → exterior d x = 0 →
      ∃ y, x - exterior d y ∈ Submodule.span K (Set.range a) := by
  obtain ⟨A,hA⟩ := hh
  obtain ⟨s,hs⟩ := section_of_range (residual d)
  let L : M →ₗ[K] Form (Option I) M :=
    (cycles d).subtype.comp ((LinearMap.fst _ _ _).comp s)
  refine ⟨L ∘ A, fun x hx he => ?_⟩
  obtain ⟨w,hw⟩ := hA (lo x univ) ⟨hi x, congrFun (cycle_eq x he) univ⟩
  let z : cycles d × Form I M := (⟨x,hx,he⟩,w)
  let b := residual d z
  have hb : L b ∈ Submodule.span K (Set.range (L ∘ A)) := by
    rw [Set.range_comp, ← Submodule.map_span]
    exact ⟨b,hw,rfl⟩
  have hz : residual d (z - s b) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr (hs z).symm
  have ht : (x - L b) univ = 0 := (z - s b).1.property.1
  have hu : exterior d (x - L b) = 0 := (z - s b).1.property.2
  obtain ⟨y,hy⟩ := exact_of_top hc hl _ ht hu (z - s b).2 (sub_eq_zero.mp hz)
  exact ⟨y, by rw [hy, sub_sub_cancel]; exact hb⟩

end Cone

end ChowlaAndTwinPrimeOverFqT.Pole.GD
end
end

/- GrDLayer -/
section
/-!
# A polynomial variable above a coefficient system
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.GD
open Finset MvPolynomial
open scoped Classical

open Gysin
open TgfqtLongProof.Polar.Forms (Tame)
variable {A I : Type}
variable {R : Base I (Poly A I)} {S : Base (Option I) (Poly A (Option I))}


/-- In the extra direction the polynomial action is the ordinary one. -/
structure Layer (R : Base I (Poly A I)) (S : Base (Option I) (Poly A (Option I))) : Prop where
  y : ∀ f a, S.mul Y f a = Y * f a
  dy : ∀ f a, S.der none f a = pderiv none (f a)
  mul : ∀ q f, S.mul (ins q) (mono 0 f) = mono 0 (R.mul q f)
  der : ∀ i f, S.der (some i) (mono 0 f) = mono 0 (R.der i f)

def Bounded (R : Base I (Poly A I)) : Prop :=
  ∀ {q c n} {f : Poly A I} {b m}, Tame q c n → Box f b m → Box (R.mul q f) (c*b) (n+m)

namespace Layer
variable (h : Layer R S)
include h

theorem Y_mono (n : ℕ) (f : Poly A I) : S.mul Y (mono n f) = mono (n+1) f := by
  funext a
  rw [h.y, mono_apply, mono_apply, pow_succ', mul_assoc]

theorem d_zero (f : Poly A I) : S.der none (mono 0 f) = 0 := by
  funext a
  rw [h.dy, mono_apply, pow_zero, one_mul, ins_nonder]
  rfl

theorem d_succ (n : ℕ) (f : Poly A I) :
    S.der none (mono (n+1) f) = (↑(n+1):K) • mono n f := by
  induction n with
  | zero =>
    rw [← h.Y_mono, S.leibniz, h.d_zero, map_zero, add_zero, Y, pderiv_X_self,
      S.mul_one, Nat.cast_one, one_smul]
  | succ n ih =>
    rw [← h.Y_mono (n+1), S.leibniz, ih, map_smul, h.Y_mono, Y, pderiv_X_self,
      S.mul_one, Nat.cast_succ (n+1), add_smul, one_smul, add_comm]

theorem mul_mono (q : Pol I) (n : ℕ) (f : Poly A I) :
    S.mul (ins q) (mono n f) = mono n (R.mul q f) := by
  induction n with
  | zero => exact h.mul _ _
  | succ n ih => rw [← h.Y_mono, S.mul_comm, ih, h.Y_mono]

theorem der_mono (i : I) (n : ℕ) (f : Poly A I) :
    S.der (some i) (mono n f) = mono n (R.der i f) := by
  induction n with
  | zero => exact h.der _ _
  | succ n ih =>
    rw [← h.Y_mono, S.leibniz, ih, h.Y_mono, Y, pderiv_X_of_ne (by simp), map_zero,
      LinearMap.zero_apply, zero_add]

end Layer

theorem mono_injective (n : ℕ) : Function.Injective (mono (I:=I) (A:=A) n) := by
  intro f g h
  simpa [slice_mono] using congrArg (slice n) h

theorem mono_zero_apply (f : Poly A I) (a : A) : mono 0 f a = ins (f a) := by
  rw [mono_apply, pow_zero, one_mul]

theorem tame_mono (n : ℕ) : TameMap (mono (I:=I) (A:=A) n) := by
  refine ⟨1,n+1,0,fun f m c hc hf => ?_⟩
  have h : Box f c m := hf
  refine (h.lift n).weak ?_ (by omega)
  simp only [pow_zero, mul_one]
  exact le_mul_of_one_le_left hc (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n])

variable [Fintype A]

theorem mono_ind {F : Poly A (Option I) → Prop}
    (add : ∀ x y, F x → F y → F (x+y)) (zero : F 0)
    (h : ∀ j f, F (mono j f)) (f : Poly A (Option I)) : F f := by
  rw [expand_mono f le_rfl]
  exact Finset.sum_induction _ _ add zero fun j _ => h j _

theorem atom_ext {M : Type} [AddCommGroup M] [Module K M]
    {F G : Poly A (V I) →ₗ[K] M}
    (h : ∀ j k f, F (mono j (mono k f)) = G (mono j (mono k f))) : F = G := by
  apply mono_ext
  intro j
  exact fun f => DFunLike.congr_fun
    (mono_ext (F:=F.comp (mono j)) (G:=G.comp (mono j)) (fun k x => h j k x)) f

theorem atom_ind {F : Poly A (V I) → Prop}
    (add : ∀ x y, F x → F y → F (x+y)) (zero : F 0)
    (h : ∀ j k f, F (mono j (mono k f))) (f : Poly A (V I)) : F f := by
  apply mono_ind add zero _ f
  intro j
  apply mono_ind (F:=fun g => F (mono j g))
  · intro x y hx hy
    rw [map_add]
    exact add _ _ hx hy
  · simpa using zero
  · exact h j

end ChowlaAndTwinPrimeOverFqT.Pole.GD
end
end

/- GrDScaled -/
section
/-!
# Uniform norm control for divided derivatives
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.GD
open Finset MvPolynomial
open scoped Classical

open Gysin
open TgfqtLongProof.Polar.Forms (Tame)
variable {A I : Type}
variable {R : Base I (Poly A I)} {S : Base (Option I) (Poly A (Option I))}

namespace Shift

/- The digit estimates here adapt the factorial calculation in
   Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Dagger (Apache 2.0)
   to the binary absolute value and descending factorials. -/

theorem norm_factorial (n : ℕ) :
    ‖(n.factorial : K)‖ = ((2 : ℝ)^(multiplicity 2 n.factorial))⁻¹ := by
  have h : (n.factorial : K) = ((n.factorial : ℚ_[2]) : ℂ_[2]) := by
    change (n.factorial : K) = algebraMap ℚ_[2] K (n.factorial : ℚ_[2])
    rw [map_natCast]
  rw [h, PadicComplex.norm_extends', Padic.norm_eq_zpow_neg_valuation
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), Padic.valuation_natCast]
  simp

theorem digits_two (n : ℕ) : 2^((Nat.digits 2 n).sum) ≤ 2 * (n+1) := by
  have h : (Nat.digits 2 n).sum ≤ (Nat.digits 2 n).length := by
    simpa using List.sum_le_length_nsmul (Nat.digits 2 n) 1
      (fun _ ha => Nat.le_of_lt_succ (Nat.digits_lt_base (by decide : 1 < 2) ha))
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans ?_
  by_cases hn : n = 0
  · simp [hn]
  exact (Nat.base_pow_length_digits_le 2 n (by decide) hn).trans
    (Nat.mul_le_mul_left _ (Nat.le_succ _))

theorem norm_scaled {a : K} (ha : ‖a‖ = (2:ℝ)⁻¹) (m : ℕ) :
    ‖a⁻¹^m * (m.factorial : K)‖ ≤ 2*((m:ℝ)+1) := by
  have h := Nat.Prime.sub_one_mul_multiplicity_factorial (n:=m) (by decide : Nat.Prime 2)
  have hs : multiplicity 2 m.factorial ≤ m := by omega
  rw [norm_mul, norm_pow, norm_inv, ha, inv_inv, norm_factorial, ← pow_sub₀ _ (by norm_num) hs]
  exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show m - multiplicity 2 m.factorial ≤ (Nat.digits 2 m).sum by omega)).trans (digits_two m)

theorem norm_desc {a : K} (ha : ‖a‖ = (2:ℝ)⁻¹) (j m : ℕ) :
    ‖a⁻¹^m * (j.descFactorial m : K)‖ ≤ 2*((j:ℝ)+1) := by
  by_cases hm : m ≤ j
  · rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← mul_assoc, norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one _ _)).trans ((norm_scaled ha m).trans ?_)
    gcongr
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge hm), Nat.cast_zero, mul_zero,
      norm_zero]
    positivity

variable (S) (a : K)

def L : Module.End K (Poly A (Option I)) := a⁻¹ • S.der none

def H : Module.End K (Poly A (Option I)) := LinearMap.id + L S a

theorem L_apply (x : Poly A (Option I)) : L S a x = a⁻¹ • S.der none x := rfl

theorem H_apply (x : Poly A (Option I)) : H S a x = x + L S a x := rfl

theorem L_H (x : Poly A (Option I)) : L S a (H S a x) = H S a (L S a x) := by
  rw [H_apply, H_apply, map_add]

theorem H_powL (m : ℕ) (x : Poly A (Option I)) :
    H S a ((L S a ^ m) x) = (L S a ^ m) (H S a x) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ih, L_H]

variable {S} (h : Layer R S)
include h

theorem L_mono (m j : ℕ) (f : Poly A I) :
    (L S a ^ m) (mono j f) = (a⁻¹^m * (j.descFactorial m : K)) • mono (j-m) f := by
  induction m generalizing j with
  | zero =>
    rw [pow_zero, pow_zero, Nat.descFactorial_zero, Nat.cast_one, one_mul, one_smul, Nat.sub_zero]
    rfl
  | succ m ih =>
    rw [pow_succ (L S a), mul_apply_eq_comp, L_apply]
    cases j with
    | zero =>
      rw [h.d_zero, smul_zero, map_zero,
        Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.succ_pos m), Nat.cast_zero, mul_zero, zero_smul]
    | succ j =>
      rw [h.d_succ, map_smul, map_smul, ih, smul_smul, smul_smul,
        Nat.succ_descFactorial_succ, Nat.cast_mul, Nat.succ_sub_succ, pow_succ]
      congr 1
      ring

theorem L_mono_zero (m j : ℕ) (hjm : j < m) (f : Poly A I) :
    (L S a ^ m) (mono j f) = 0 := by
  rw [L_mono a h, Nat.descFactorial_eq_zero_iff_lt.mpr hjm, Nat.cast_zero,
    mul_zero, zero_smul]

variable [Fintype A]

theorem nil (x : Poly A (Option I)) : ∃ m : ℕ, (L S a ^ m) x = 0 := by
  refine ⟨height x + 1,?_⟩
  generalize hm : height x = m
  rw [expand_mono x hm.le, map_sum]
  exact sum_eq_zero fun j hj => L_mono_zero a h _ j (mem_range.mp hj) _

theorem H_injective : Function.Injective (H S a) := by
  have ker (x : Poly A (Option I)) (hx : H S a x = 0) : x = 0 := by
    obtain ⟨m,hm⟩ := nil a h x
    induction m generalizing x with
    | zero => exact hm
    | succ m ih =>
      rw [pow_succ, mul_apply_eq_comp] at hm
      have h' : H S a (L S a x) = 0 := by rw [← L_H, hx, map_zero]
      rw [H_apply, ih _ h' hm, add_zero] at hx
      exact hx
  intro x y hxy
  exact sub_eq_zero.mp (ker _ (by rw [map_sub,hxy,sub_self]))

theorem H_surjective : Function.Surjective (H S a) := by
  intro x
  obtain ⟨m,hm⟩ := nil a h x
  induction m generalizing x with
  | zero =>
    change x = 0 at hm
    exact ⟨0,by rw [hm,map_zero]⟩
  | succ m ih =>
    rw [pow_succ, mul_apply_eq_comp] at hm
    obtain ⟨y,hy⟩ := ih _ hm
    exact ⟨x-y,by rw [map_sub, hy, H_apply, add_sub_cancel_right]⟩

def HE (h : Layer R S) : Poly A (Option I) ≃ₗ[K] Poly A (Option I) :=
  LinearEquiv.ofBijective (H S a) ⟨H_injective a h, H_surjective a h⟩

theorem HE_apply (x : Poly A (Option I)) : HE a h x = H S a x := rfl

end Shift

end ChowlaAndTwinPrimeOverFqT.Pole.GD
end
end
