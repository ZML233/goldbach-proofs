import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleGysinTameDefs
import Conjectures.Goldbach.TgfqtLong.Homotopy

/- RelDDefs -/
section
/-!
Relative coordinates for a family of affine hyperplane complements.
The parameter occupies the distinguished coordinate and stays fixed.
We use the affine charts and exterior basis of the Goldbach Proofs
TgfqtLong.LogForms and TgfqtLong.Exterior modules (Apache-2.0).
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Dwork Finset MvPolynomial
open scoped Classical

variable {n K : ℕ} {α : Type}

abbrev Var (n : ℕ) := Option (Fin n)
scoped instance varOrd (n : ℕ) : LinearOrder (Var n) :=
  inferInstanceAs (LinearOrder (WithBot (Fin n)))

abbrev RingPoly (n : ℕ) := Pol 2 (Var n)
abbrev Rat (n : ℕ) := FieldOf 2 (Var n)

/-- The affine coordinates begin with the equations of an independent face. -/
structure Chart (ℓ : Fin K → RingPoly n) (S : Finset (Fin K))
    extends TgfqtLongProof.Polar.Forms.Locale ℓ S where
  t : L none = X none
  tb : back none = X none
  pl : Fin K → Fin n
  place_eq : ∀ j ∈ S, place j = some (pl j)
  front : ∀ i : Fin n, i ∈ S.image pl ↔ i.val < S.card
  tail : ∀ i : Fin n, i ∉ S.image pl → L (some i) = X (some i)
  a : Fin n → Row 2 (Fin n)
  b : Fin n → Row 2 (Fin n)
  norm_a : ∀ i, ‖a i‖ ≤ 1
  norm_b : ∀ i, ‖b i‖ ≤ 1
  dL : ∀ i j, pderiv (some j) (L (some i)) = C (a i j)
  dual : paired a b univ univ

def eqn (n : ℕ) (β u : Fin K → ℂ_[2]) (j : Fin K) : RingPoly n :=
  C (u j) + C (β j ^ n) * X none +
    ∑ i : Fin n, C (β j ^ i.val) * X (some i)

def admissible (n : ℕ) (β : Fin K → ℂ_[2]) (S : Finset (Fin K)) : Prop :=
  S.card ≤ n ∧ Set.InjOn β ↑S

abbrev Face (n : ℕ) (β : Fin K → ℂ_[2]) :=
  {S : Finset (Fin K) // admissible n β S}

def faces (n : ℕ) (β : Fin K → ℂ_[2]) : Finset (Finset (Fin K)) :=
  univ.filter (admissible n β)

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- RelDMonicDefs -/
section
/-!
Use a monic polynomial E to represent localized coefficients by powers of t
and the proper fractions t^j/E^(m+1), j < deg E. The roots of E may collide.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Dwork Finset MvPolynomial
open scoped Classical



open Gysin

variable {N : ℕ} {A B I J M : Type} [Fintype A] [Fintype I]
variable [AddCommGroup M] [Module ℂ_[2] M]

def columns (f : A → Index I → M) : Poly A I →ₗ[ℂ_[2]] M :=
  ∑ a, ((basisMonomials I ℂ_[2]).constr ℂ_[2] (fun u => f a u)).comp (LinearMap.proj a)

theorem columns_atom (f : A → Index I → M) (a : A) (u : Index I) :
    columns f (atom a u) = f a u := by
  rw [columns,LinearMap.sum_apply,sum_eq_single_of_mem a (mem_univ _)]
  · rw [LinearMap.comp_apply,LinearMap.proj_apply,atom,Pi.single_eq_same,multi_X]
    exact Module.Basis.constr_basis _ _ _ (expn u)
  intro b _ hb
  rw [LinearMap.comp_apply,LinearMap.proj_apply,atom,Pi.single_eq_of_ne hb,map_zero]

theorem on_columns (g : Poly A I →ₗ[ℂ_[2]] M) (x : Poly A I) :
    g x = ∑ a, ∑ m ∈ (x a).support, (x a).coeff m • g (atom a m) := by
  conv_lhs => rw [← univ_sum_single x,map_sum]
  refine sum_congr rfl fun a _ => ?_
  let s := LinearMap.single ℂ_[2] (fun _ : A => Pol 2 I) a
  change g (s (x a)) = _
  have hx : x a = ∑ m ∈ (x a).support, (x a).coeff m • multi X m := by
    simpa using (sub_as_sum X (x a))
  conv_lhs => rw [hx,map_sum,map_sum]
  exact sum_congr rfl fun _ _ => by rw [map_smul,map_smul];rfl

theorem by_columns {f g : Poly A I →ₗ[ℂ_[2]] M}
    (h : ∀ a u, f (atom a u) = g (atom a u)) : f = g := by
  apply LinearMap.ext
  intro x
  rw [on_columns f,on_columns g]
  simp only [h]

theorem columns_tame {F : Poly A I →ₗ[ℂ_[2]] Poly B J}
    {r s p : ℕ} (h : ∀ a u b, Tame (F (atom a u) b)
      ((s:ℝ) * ((total u : ℝ) + 1)^p) (r * total u + s)) :
    TameMap F := by
  refine ⟨r,s,p,fun f n c hc hf b => ?_⟩
  rw [on_columns F]
  simp only [Finset.sum_apply,Pi.smul_apply]
  refine Tame.tsum _ _ (by positivity) (fun a _ =>
    Tame.tsum _ _ (by positivity) (fun m hm => ?_))
  have hdeg : total (m : I → ℕ) ≤ n := by
    have hh := (hf a).order hm
    rwa [Finsupp.degree_eq_sum] at hh
  refine ((h a m b).smul _).mono ?_ (by gcongr)
  rw [mul_comm]
  have hsize := (hf a).size m
  gcongr

structure MonicBase (N : ℕ) where
  E : Polynomial ℂ_[2]
  monic : E.Monic
  deg : E.natDegree = N
  unit : ∀ j, ‖E.coeff j‖ ≤ 1

namespace MonicBase

variable (B : MonicBase N) (t : I)

abbrev Tag (N : ℕ) := Option (Fin N)
abbrev V (N : ℕ) (I : Type) := Poly (Tag N) I

def atVar : Pol 2 I := Polynomial.aeval (X t) B.E

def idx (t : I) (a : Tag N) (u : I → ℕ) : I → ℕ :=
  match a with
  | none => u
  | some j => Function.update u t j.val

def den (t : I) (a : Tag N) (u : I → ℕ) : ℕ :=
  match a with
  | none => 0
  | some _ => u t + 1

def entry (a : Tag N) (u : Index I) : FieldOf 2 I :=
  put (multi X (idx t a u)) / put (B.atVar t) ^ den t a u

def join : V N I →ₗ[ℂ_[2]] FieldOf 2 I := columns (B.entry t)

theorem join_atom (a : Tag N) (u : Index I) :
    B.join t (atom a u) = B.entry t a u := columns_atom _ _ _

theorem join_none (u : Index I) :
    B.join t (atom none u) = put (multi X u) := by
  rw [join_atom,entry,den,idx,pow_zero,div_one]

theorem join_some (j : Fin N) (u : Index I) :
    B.join t (atom (some j) u) =
      put (multi X (Function.update u t j.val)) / put (B.atVar t) ^ (u t + 1) :=
  B.join_atom t _ u

end MonicBase

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- RelDCore -/
section
/-!
Coordinates for relative forms. A negative exponent in a normal direction
is recorded by its absolute value minus one. The distinguished variable
is represented by the monic polynomial expansion from RelDMonicDefs.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Dwork Finset MvPolynomial
open scoped Classical

variable {n K N : ℕ}

open Gysin

structure Family (n K N : ℕ) where
  β : Fin K → ℂ_[2]
  u : Fin K → ℂ_[2]
  γ : Fin K → ℂ_[2]
  normβ : ∀ j, ‖β j‖ ≤ 1
  normu : ∀ j, ‖u j‖ ≤ 1
  normγ : ∀ j, γ j ≠ 0 → ‖γ j‖ = 1
  chart : ∀ s : Face n β, Chart (eqn n β u) s.val
  base : MonicBase N
  reduce : ∀ S, ¬admissible n β S →
    ∃ c : Fin K → ℂ_[2], ∃ r : RingPoly n, (∀ j, ‖c j‖ ≤ 1) ∧ Tame r 1 N ∧
      (∑ j ∈ S, c j • eqn n β u j) * r = base.atVar none

namespace Family
variable (A : Family n K N)

abbrev FaceT := Face n A.β
abbrev Label := A.FaceT × MonicBase.Tag N
abbrev Tag := A.FaceT × MonicBase.Tag N × Finset (Fin n)
abbrev FormsP := Poly A.Tag (Var n)
abbrev FormsD := Space A.Tag (Var n)
abbrev ScalarP := Poly A.Label (Var n)
abbrev ScalarD := Space A.Label (Var n)

def L (j : Fin K) : RingPoly n := eqn n A.β A.u j
def slope (j : Fin K) : Row 2 (Fin n) := fun i => A.β j ^ i.val
def limit (j : Fin K) : ℕ := if A.γ j = 0 then 0 else 1
def axes (s : A.FaceT) := s.val.image (A.chart s).pl

def free (s : A.FaceT) (e : Index (Var n)) : Index (Var n) :=
  fun i => if i ∈ (A.axes s).image some then 0 else e i

def pole (s : A.FaceT) (e : Index (Var n)) (j : Fin K) : ℕ :=
  if j ∈ s.val then e (some ((A.chart s).pl j)) + 1 else 0

def scalar (s : A.FaceT) (a : MonicBase.Tag N) (e : Index (Var n)) : Rat n :=
  A.base.entry none a (A.free s e) / put (multi A.L (A.pole s e))

def unpackScalar : A.ScalarP →ₗ[ℂ_[2]] Rat n :=
  columns (fun a => A.scalar a.1 a.2)

def unpack : A.FormsP →ₗ[ℂ_[2]] Form (Fin n) (Rat n) :=
  columns (fun a e => simple (word (A.chart a.1).a a.2.2) (A.scalar a.1 a.2.1 e))

theorem unpack_atom (s : A.FaceT) (a : MonicBase.Tag N) (T : Finset (Fin n))
    (e : Index (Var n)) :
    A.unpack (atom (s,a,T) e) = simple (word (A.chart s).a T) (A.scalar s a e) :=
  columns_atom _ _ _

theorem unpackScalar_atom (s : A.FaceT) (a : MonicBase.Tag N) (e : Index (Var n)) :
    A.unpackScalar (atom (s,a) e) = A.scalar s a e := columns_atom _ _ _

def potential : Rat n := ∑ j, A.γ j • (put (A.L j))⁻¹

def conn (i : Fin n) : Module.End ℂ_[2] (Rat n) :=
  twist (Ratio.diff (some i)) (dworkGamma 2 • Ratio.diff (some i) A.potential)

def delta : Module.End ℂ_[2] (Form (Fin n) (Rat n)) := exterior A.conn

def meek (s : A.FaceT) (T : Finset (Fin n)) (e : Index (Var n)) (j : Fin K) : Prop :=
  j ∈ s.val → (A.chart s).pl j ∈ T ∧ e (some ((A.chart s).pl j)) ≤ A.limit j

def low (x : A.FormsD) : Prop :=
  ∀ s a T e, (x (s,a,T)).val e ≠ 0 → ∀ j, A.meek s T e j

def finite (x : A.FormsD) : Prop :=
  ∀ s a T e, (x (s,a,T)).val e ≠ 0 →
    (∀ j, A.meek s T e j) ∧ T = A.axes s ∧ ∀ i ∉ A.axes s, e (some i) = 0

def FreeReduction : Prop :=
  ∀ (D : Module.End ℂ_[2] A.FormsP) (hd : TameMap D),
    (∀ f, A.unpack (D f) = A.delta (A.unpack f)) → Function.Injective A.unpack →
    ∀ x : A.FormsD, A.low x → hd.extend x = 0 → ∃ y, A.finite (x - hd.extend y)

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- RelDMonicBasis -/
section
/-!
Independence follows by comparing the highest degree in t after clearing
a common denominator. Each index has its own leading monomial.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Dwork Finset MvPolynomial
open scoped Classical



open Gysin

variable {N : ℕ} {A B I J M : Type} [Fintype A] [Fintype I]
variable [AddCommGroup M] [Module ℂ_[2] M]

def sparse : Poly A I →ₗ[ℂ_[2]] ((A × Index I) →₀ ℂ_[2]) :=
  columns fun a u => Finsupp.single (a,u) 1

theorem sparse_atom (a : A) (u : Index I) :
    sparse (atom a u) = Finsupp.single (a,u) 1 := columns_atom _ _ _

theorem columns_sparse (f : A → Index I → M) (x : Poly A I) :
    columns f x = Finsupp.linearCombination ℂ_[2] (Function.uncurry f) (sparse x) := by
  suffices columns f = (Finsupp.linearCombination ℂ_[2] (Function.uncurry f)).comp sparse
    from DFunLike.congr_fun this x
  apply by_columns
  intro a u
  rw [columns_atom,LinearMap.comp_apply,sparse_atom,Finsupp.linearCombination_single,one_smul]
  rfl

theorem sparse_inj : Function.Injective (sparse (A:=A) (I:=I)) := by
  have hid : columns (fun a : A => fun x : Index I => atom a x) = LinearMap.id := by
    exact by_columns fun _ _ => columns_atom _ _ _
  intro x y h
  change LinearMap.id (R:=ℂ_[2]) x = LinearMap.id (R:=ℂ_[2]) y
  rw [← hid,columns_sparse,columns_sparse _ y,h]

theorem columns_inj {f : A → Index I → M}
    (h : LinearIndependent ℂ_[2] (Function.uncurry f)) :
    Function.Injective (columns f) := by
  intro x y he
  rw [columns_sparse,columns_sparse _ y] at he
  exact sparse_inj (h he)

def shift (t : I) (u : Index I) (k : ℕ) := Function.update u t (u t + k)

omit [Fintype I] in
theorem shift_at (t : I) (u : Index I) (k : ℕ) : shift t u k t = u t + k := by simp [shift]

omit [Fintype I] in
theorem shift_away (t : I) (u : Index I) (k : ℕ) {i : I} (hi : i ≠ t) :
    shift t u k i = u i := by simp [shift,hi]

theorem multi_shift (t : I) (u : Index I) (k : ℕ) :
    multi (X (R:=ℂ_[2])) u * X t ^ k = multi X (shift t u k) := by
  rw [multi,multi,← mul_prod_erase _ _ (mem_univ t),← mul_prod_erase _ (fun i =>
    (X i : Pol 2 I) ^ shift t u k i) (mem_univ t),shift_at,pow_add,mul_right_comm]
  congr 1
  exact prod_congr rfl fun i hi => by rw [shift_away _ _ _ (mem_erase.mp hi).1]

namespace MonicBase

variable (B : MonicBase N) (t : I)

omit [Fintype I] in
theorem atVar_tame : Tame (B.atVar t) 1 N := by
  rw [atVar,Polynomial.aeval_eq_sum_range,B.deg]
  refine Tame.tsum _ _ zero_le_one fun i hi => ?_
  refine (((Tame.variable' t).pow i).smul _).mono ?_ ?_
  · rw [mul_one];exact B.unit _
  rw [one_mul]
  exact Nat.le_of_lt_succ (mem_range.mp hi)

theorem expand_pow (u : Index I) (k : ℕ) :
    multi X u * (B.atVar t)^k =
      ∑ i ∈ range (k*N+1), (B.E ^ k).coeff i • multi X (shift t u i) := by
  rw [atVar,← map_pow,Polynomial.aeval_eq_sum_range,B.monic.natDegree_pow,B.deg,mul_sum]
  exact sum_congr rfl fun _ _ => by rw [mul_smul_comm,multi_shift]

theorem coeff_top (u : Index I) (k : ℕ) :
    (multi X u * (B.atVar t)^k).coeff (expn (shift t u (k*N))) = 1 := by
  rw [expand_pow,coeff_sum,sum_eq_single_of_mem (k*N) (mem_range.mpr (Nat.lt_succ_self _))]
  · rw [coeff_smul,multi_X,coeff_monomial,ite_eq_left rfl,smul_eq_mul,mul_one]
    have h := (B.monic.pow k).leadingCoeff
    rwa [Polynomial.leadingCoeff,B.monic.natDegree_pow,B.deg] at h
  intro i _ hi
  have hn : expn (shift t u i) ≠ expn (shift t u (k*N)) := by
    intro he
    have hh := congrFun (expn_inj he) t
    rw [shift_at,shift_at] at hh
    exact hi (Nat.add_left_cancel hh)
  rw [coeff_smul,multi_X,coeff_monomial,ite_eq_right hn,smul_zero]

theorem coeff_off (u : Index I) (k : ℕ) (v : Index I) (hle : u t + k*N ≤ v t)
    (hne : shift t u (k*N) ≠ v) :
    (multi X u * (B.atVar t)^k).coeff (expn v) = 0 := by
  rw [expand_pow,coeff_sum]
  refine sum_eq_zero fun i hi => ?_
  have hn : expn (shift t u i) ≠ expn v := by
    intro he
    have hh := congrFun (expn_inj he) t
    rw [shift_at] at hh
    have hi' := mem_range.mp hi
    have he' : i = k*N := by omega
    exact hne (he' ▸ expn_inj he)
  rw [coeff_smul,multi_X,coeff_monomial,ite_eq_right hn,smul_zero]

theorem atVar_ne : B.atVar t ≠ 0 := by
  intro he
  have hc := B.coeff_top t 0 1
  rw [he,pow_one,mul_zero] at hc
  exact zero_ne_one hc

theorem put_ne : put (B.atVar t) ≠ 0 := Forms.put_ne (B.atVar_ne t)

abbrev Addr (N : ℕ) (I : Type) := Tag N × Index I
def ht (x : Addr N I) := den t x.1 x.2
def exp (x : Addr N I) := idx t x.1 x.2
def lead (m : ℕ) (x : Addr N I) := shift t (exp t x) ((m - ht t x)*N)
def pad (m : ℕ) (x : Addr N I) :=
  multi X (exp t x) * B.atVar t ^ (m - ht t x)

omit [Fintype I] in
theorem lead_inj {m : ℕ} {x y : Addr N I} (hx : ht t x ≤ m) (hy : ht t y ≤ m)
    (h : lead t m x = lead t m y) : x = y := by
  have away (i : I) (hi : i ≠ t) : x.2 i = y.2 i := by
    have he := congrFun h i
    rcases x with ⟨_|j,u⟩ <;> rcases y with ⟨_|l,v⟩ <;>
      simp only [lead,shift_away _ _ _ hi,exp,idx,Function.update_of_ne hi] at he <;> exact he
  have at' := congrFun h t
  rcases x with ⟨_|j,u⟩ <;> rcases y with ⟨_|l,v⟩ <;>
    simp only [lead,shift_at,exp,ht,den,idx,Function.update_self,tsub_zero] at hx hy at'
  · exact Prod.ext rfl (funext fun i => if hi : i = t then hi ▸ Nat.add_right_cancel at' else away i hi)
  · have hr : (m-(v t+1))*N + N ≤ m*N := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  · have hr : (m-(u t+1))*N + N ≤ m*N := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  have huv : u t = v t := by
    rcases lt_trichotomy (u t) (v t) with lt|eq|gt
    · have hr : (m-(v t+1))*N + N ≤ (m-(u t+1))*N := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      omega
    · exact eq
    have hr : (m-(u t+1))*N + N ≤ (m-(v t+1))*N := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  rw [huv] at at'
  exact Prod.ext (congrArg some (Fin.ext (Nat.add_right_cancel at')))
    (funext fun i => if hi : i = t then hi ▸ huv else away i hi)

theorem pad_put (m : ℕ) (x : Addr N I) (hx : ht t x ≤ m) :
    put (B.pad t m x) = put (B.atVar t) ^ m * B.entry t x.1 x.2 := by
  change put (multi X (exp t x) * B.atVar t ^ (m - ht t x)) =
    put (B.atVar t)^m * (put (multi X (exp t x)) / put (B.atVar t) ^ ht t x)
  rw [map_mul,map_pow]
  have he : put (B.atVar t) ^ m = put (B.atVar t) ^ (m - ht t x) * put (B.atVar t) ^ ht t x :=
    by rw [← pow_add,Nat.sub_add_cancel hx]
  rw [he]
  field_simp [B.put_ne]

theorem independent : LinearIndependent ℂ_[2] (Function.uncurry (B.entry t)) := by
  refine linearIndependent_iff.mpr fun a ha => ?_
  by_contra hn
  let m := a.support.sup (ht t)
  have hm : ∀ y ∈ a.support, ht t y ≤ m := fun _ hy => le_sup hy
  obtain ⟨x,hx,hmx⟩ := exists_max_image a.support (fun y => lead t m y t)
    (Finsupp.support_nonempty_iff.mpr hn)
  have he : ∑ y ∈ a.support, a y • B.pad t m y = 0 := by
    apply Forms.put_inj
    rw [map_sum,map_zero]
    suffices ∑ y ∈ a.support, put (a y • B.pad t m y) =
        put (B.atVar t) ^ m * Finsupp.linearCombination ℂ_[2] (Function.uncurry (B.entry t)) a by
      rw [this,ha,mul_zero]
    rw [Finsupp.linearCombination_apply,Finsupp.sum,mul_sum]
    exact sum_congr rfl fun y hy => by rw [map_smul,pad_put _ _ _ _ (hm y hy),mul_smul_comm];rfl
  apply Finsupp.mem_support_iff.mp hx
  have hc := congrArg (fun p : Pol 2 I => p.coeff (expn (lead t m x))) he
  rw [coeff_sum,sum_eq_single_of_mem x hx] at hc
  · change (a x • B.pad t m x).coeff (expn (lead t m x)) = 0 at hc
    simpa only [pad,lead,coeff_smul,B.coeff_top,smul_eq_mul,mul_one] using hc
  intro y hy hyx
  have hh := hmx y hy
  rw [lead,shift_at] at hh
  rw [coeff_smul,pad,B.coeff_off t _ _ _ hh (fun h => hyx (lead_inj t (hm y hy) (hm x hx) h)),
    smul_zero]

theorem join_inj : Function.Injective (B.join t) := columns_inj (B.independent t)

def read : FieldOf 2 I →ₗ[ℂ_[2]] V N I :=
  ((B.join t).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (B.join_inj t))).choose

theorem read_join (f : V N I) : B.read t (B.join t f) = f :=
  DFunLike.congr_fun ((B.join t).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (B.join_inj t))).choose_spec f

end MonicBase

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- RelDMonicRead -/
section
/-!
Monic division in one coordinate preserves every other exponent and never
enlarges the Gauss bound. The number of denominator powers adds to the
degree bound in the normalized array.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Dwork Finset MvPolynomial
open scoped Classical



open Gysin

variable {N : ℕ} {A B I J M : Type} [Fintype A] [Fintype I]
variable [AddCommGroup M] [Module ℂ_[2] M]

namespace MonicBase

variable (B : MonicBase N) (t : I)

structure Fits (u : Index I) (z : FieldOf 2 I) (b : ℝ) (n : ℕ) : Prop where
  exact_eq : B.join t (B.read t z) = z
  bound : ∀ a, Tame (B.read t z a) b n
  off : ∀ a, ∀ m ∈ (B.read t z a).support, ∀ i, i ≠ t → m i = u i

namespace Fits
variable {B t} {u v : Index I} {x y : FieldOf 2 I} {b c : ℝ} {n m : ℕ}

theorem mono (h : B.Fits t u x b n) (hb : b ≤ c) (hn : n ≤ m) :
    B.Fits t u x c m :=
  ⟨h.exact_eq,fun a => (h.bound a).mono hb hn,h.off⟩

theorem same (h : B.Fits t u x b n) (he : ∀ i, i ≠ t → u i = v i) :
    B.Fits t v x b n :=
  ⟨h.exact_eq,h.bound,fun a _ hm i hi => (h.off a _ hm i hi).trans (he i hi)⟩

theorem add (h : B.Fits t u x b n) (h' : B.Fits t u y b n) :
    B.Fits t u (x+y) b n := by
  constructor
  · rw [map_add,map_add,h.exact_eq,h'.exact_eq]
  · intro a
    rw [map_add,Pi.add_apply]
    exact (h.bound a).add (h'.bound a)
  intro a m hm
  rw [map_add,Pi.add_apply] at hm
  exact (mem_union.mp (support_add hm)).elim (h.off a m) (h'.off a m)

theorem smul (h : B.Fits t u x b n) (r : ℂ_[2]) :
    B.Fits t u (r • x) (‖r‖*b) n := by
  constructor
  · rw [map_smul,map_smul,h.exact_eq]
  · intro a
    rw [map_smul,Pi.smul_apply]
    exact (h.bound a).smul r
  intro a m hm
  rw [map_smul,Pi.smul_apply] at hm
  exact h.off a m (support_smul hm)

theorem sum {J : Type} (s : Finset J) (g : J → FieldOf 2 I) (hb : 0 ≤ b)
    (h : ∀ j ∈ s, B.Fits t u (g j) b n) : B.Fits t u (∑ j ∈ s, g j) b n := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact ⟨by simp,fun _ => by rw [map_zero];exact Tame.zero hb,by simp⟩
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem basis (B : MonicBase N) (t : I) (a : Tag N) (u : Index I) :
    B.Fits t u (B.entry t a u) 1 (total u) := by
  rw [← B.join_atom]
  constructor
  · rw [B.read_join]
  · intro b
    rw [B.read_join]
    exact atom_tame a u b
  intro b m hm
  let : DecidableEq (Tag N) := fun a b => Classical.propDecidable (a = b)
  rw [B.read_join,atom] at hm
  by_cases h : b = a
  · rw [h,Pi.single_eq_same,multi_X] at hm
    have he := mem_singleton.mp (support_monomial_subset hm)
    rw [he]
    exact fun _ _ => rfl
  simp [Pi.single_eq_of_ne h] at hm

end Fits

theorem total_update (u : Index I) (k : ℕ) :
    total (Function.update u t k) + u t = total u + k := by
  rw [total,total,← add_sum_erase _ _ (mem_univ t),← add_sum_erase _ u (mem_univ t),
    Function.update_self]
  have he : (∑ i ∈ univ.erase t, Function.update u t k i) = ∑ i ∈ univ.erase t, u i :=
    sum_congr rfl fun i hi => Function.update_of_ne (mem_erase.mp hi).1 _ _
  rw [he]
  omega

theorem total_shift (u : Index I) (k : ℕ) : total (shift t u k) = total u + k := by
  have h := total_update t u (u t + k)
  unfold shift
  omega

theorem frac_step (u : Index I) (m : ℕ) :
    put (multi X (shift t u N)) / put (B.atVar t)^(m+1) =
      put (multi X u) / put (B.atVar t)^m +
      ∑ i ∈ range N, (-(B.E.coeff i)) •
        (put (multi X (shift t u i)) / put (B.atVar t)^(m+1)) := by
  have he := B.expand_pow t u 1
  have hN := B.monic.leadingCoeff
  rw [Polynomial.leadingCoeff,B.deg] at hN
  rw [pow_one,pow_one,one_mul,sum_range_succ,hN,one_smul] at he
  have hn := B.put_ne t
  have hm : put (multi X u) / put (B.atVar t)^m =
      put (multi X u * B.atVar t) / put (B.atVar t)^(m+1) := by
    rw [map_mul,pow_succ]
    field_simp
  rw [hm,he,map_add,map_sum,add_div,Finset.sum_div]
  simp only [map_smul,smul_div_assoc,neg_smul,sum_neg_distrib]
  abel

theorem frac_multi (u : Index I) (m : ℕ) :
    B.Fits t u (put (multi X u) / put (B.atVar t)^m) 1 (total u + m) := by
  suffices ∀ k, ∀ (v : Index I) (l : ℕ), v t + l = k →
      B.Fits t v (put (multi X v) / put (B.atVar t)^l) 1 (total v + l) from this _ u m rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro v l hk
    cases l with
    | zero =>
      rw [pow_zero,div_one,Nat.add_zero]
      simpa only [entry,idx,den,pow_zero,div_one] using Fits.basis B t (none : Tag N) v
    | succ l =>
      by_cases hlo : v t < N
      · let w := Function.update v t l
        have hb := Fits.basis B t (some ⟨v t,hlo⟩) w
        have hidx : idx t (some (⟨v t,hlo⟩ : Fin N)) w = v := by
          simp [idx,w]
        have hden : den t (some (⟨v t,hlo⟩ : Fin N)) w = l+1 := by simp [den,w]
        rw [entry,hidx,hden] at hb
        refine (hb.same (fun i hi => Function.update_of_ne hi _ _)).mono le_rfl ?_
        have h := total_update t v l
        unfold w
        omega
      let w := Function.update v t (v t - N)
      have htv : w t = v t - N := Function.update_self ..
      have he : shift t w N = v := by
        simp [shift,w,Nat.sub_add_cancel (le_of_not_gt hlo)]
      have hdeg : total w + N = total v := by rw [← total_shift,he]
      have hstep := B.frac_step t w l
      rw [he] at hstep
      rw [hstep]
      refine Fits.add ?_ (Fits.sum _ _ zero_le_one ?_)
      · have hb := ih (w t + l) (by omega) w l rfl
        exact (hb.same (fun i hi => Function.update_of_ne hi _ _)).mono le_rfl (by omega)
      intro i hi
      have hi' := mem_range.mp hi
      have hb := ih (shift t w i t + (l+1)) (by rw [shift_at];omega) (shift t w i) (l+1) rfl
      refine ((hb.same ?_).smul _).mono ?_ ?_
      · exact fun j hj => (shift_away t w i hj).trans (Function.update_of_ne hj _ _)
      · rw [norm_neg,mul_one];exact B.unit _
      rw [total_shift]
      omega

theorem frac_pol (f : Pol 2 I) (m : ℕ) :
    put f / put (B.atVar t)^m =
      ∑ u ∈ f.support, f.coeff u • (put (multi X u) / put (B.atVar t)^m) := by
  have he : f = ∑ u ∈ f.support, f.coeff u • multi X u := by simpa using sub_as_sum X f
  conv_lhs => rw [he,map_sum,Finset.sum_div]
  exact sum_congr rfl fun u _ => by rw [map_smul,smul_div_assoc]

theorem join_read (f : Pol 2 I) (m : ℕ) :
    B.join t (B.read t (put f / put (B.atVar t)^m)) = put f / put (B.atVar t)^m := by
  rw [B.frac_pol t f m,map_sum,map_sum]
  exact sum_congr rfl fun u _ => by rw [map_smul,map_smul,(B.frac_multi t u m).exact_eq]

theorem read_tame (m : ℕ) {f : Pol 2 I} {b : ℝ} {n : ℕ} (hf : Tame f b n) (a : Tag N) :
    Tame (B.read t (put f / put (B.atVar t)^m) a) b (n + m) := by
  rw [B.frac_pol t f m,map_sum,Finset.sum_apply]
  refine Tame.tsum _ _ hf.pos fun u hu => ?_
  rw [map_smul,Pi.smul_apply]
  have ht := hf.order hu
  rw [Finsupp.degree_eq_sum] at ht
  exact (((B.frac_multi t u m).bound a).smul _).mono (by rw [mul_one];exact hf.size u)
    (Nat.add_le_add_right ht m)

end MonicBase

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- RelDMonic -/
section
/-!
Polynomial multiplication and differentiation on the monic expansion.
These operators satisfy the bounds for extension to overconvergent arrays.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Dwork Finset MvPolynomial
open scoped Classical



open Gysin

variable {N : ℕ} {A B I J M : Type} [Fintype A] [Fintype I]
variable [AddCommGroup M] [Module ℂ_[2] M]

namespace MonicBase

variable (B : MonicBase N) (t : I)

def mul (P : Pol 2 I) : Module.End ℂ_[2] (V N I) where
  toFun f := B.read t (put P * B.join t f)
  map_add' f g := by rw [map_add,mul_add,map_add]
  map_smul' a f := by rw [map_smul,mul_smul_comm,map_smul];rfl

def der (i : I) : Module.End ℂ_[2] (V N I) :=
  (B.read t).comp ((Ratio.diff i).toLinearMap.comp (B.join t))

theorem mul_eq (P : Pol 2 I) (f : V N I) :
    B.mul t P f = B.read t (put P * B.join t f) := rfl

theorem der_eq (i : I) (f : V N I) :
    B.der t i f = B.read t (Ratio.diff i (B.join t f)) := rfl

theorem diff_frac (i : I) (P : Pol 2 I) (m : ℕ) :
    Ratio.diff i (put P / put (B.atVar t)^m) =
      put (pderiv i P * B.atVar t - (m:ℂ_[2]) • (P * pderiv i (B.atVar t))) /
        put (B.atVar t)^(m+1) := by
  have hn := B.put_ne t
  rw [Derivation.leibniz_div,Ratio.pow_rule _ _ hn,Ratio.apply_put,Ratio.apply_put,
    map_sub,map_mul,map_smul,map_mul,Algebra.smul_def (m:ℂ_[2]),map_natCast]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem join_mul (P : Pol 2 I) (f : V N I) :
    B.join t (B.mul t P f) = put P * B.join t f := by
  have eq : (B.join t).comp (B.mul t P) =
      (LinearMap.mulLeft ℂ_[2] (put P)).comp (B.join t) := by
    apply by_columns
    intro a u
    rw [LinearMap.comp_apply,LinearMap.comp_apply,mul_eq,join_atom,entry,
      LinearMap.mulLeft_apply,← mul_div_assoc,← map_mul,B.join_read]
  exact DFunLike.congr_fun eq f

theorem join_der (i : I) (f : V N I) :
    B.join t (B.der t i f) = Ratio.diff i (B.join t f) := by
  have eq : (B.join t).comp (B.der t i) =
      (Ratio.diff i).toLinearMap.comp (B.join t) := by
    apply by_columns
    intro a u
    rw [LinearMap.comp_apply,LinearMap.comp_apply,der_eq,join_atom,entry,
      B.diff_frac,B.join_read]
    exact (B.diff_frac t i _ _).symm
  exact DFunLike.congr_fun eq f

theorem idx_bound (a : Tag N) (u : Index I) :
    total (idx t a u) + den t a u ≤ 2 * total u + (N+1) := by
  cases a with
  | none => simp only [idx,den];omega
  | some j =>
    rw [idx,den]
    have h := total_update t u j.val
    omega

omit [Fintype I] in
theorem tame_exists (P : Pol 2 I) : ∃ k : ℕ, Tame P (k:ℝ) k := by
  let b := ∑ i ∈ P.support, ‖P.coeff i‖
  obtain ⟨m,hm⟩ := exists_nat_ge b
  refine ⟨max P.totalDegree m, Nat.cast_nonneg _,?_,le_max_left _ _⟩
  intro i
  by_cases h : i ∈ P.support
  · exact le_trans (single_le_sum (f:=fun j => ‖P.coeff j‖) (fun _ _ => norm_nonneg _) h)
      (hm.trans (Nat.cast_le.mpr (le_max_right _ _)))
  rw [notMem_support_iff.mp h,norm_zero]
  exact Nat.cast_nonneg _

theorem mul_tame (P : Pol 2 I) : TameMap (B.mul t P) := by
  obtain ⟨k,hk⟩ := tame_exists P
  apply columns_tame (r:=2) (s:=N+k+1) (p:=0)
  intro a u b
  rw [mul_eq,join_atom,entry,← mul_div_assoc,← map_mul,pow_zero,mul_one]
  have hm := hk.mul (Tame.multi_good Tame.variable' (idx t a u))
  refine (B.read_tame t _ hm b).mono ?_ ?_
  · rw [mul_one]
    exact Nat.cast_le.mpr (by omega)
  have h := idx_bound t a u
  change k + total (idx t a u) + den t a u ≤ _
  omega

theorem der_tame (i : I) : TameMap (B.der t i) := by
  apply columns_tame (r:=2) (s:=2*N+2) (p:=0)
  intro a u b
  rw [der_eq,join_atom,entry,B.diff_frac,pow_zero,mul_one]
  have hu := Tame.multi_good (p:=2) Tame.variable' (idx t a u)
  have hv := B.atVar_tame t
  have hm := ((hu.diff i).leftmul hv).sub
    ((hu.leftmul (hv.diff i)).scale (norm_natCast_padicComplex_le_one 2 (den t a u)))
  refine (B.read_tame t _ hm b).mono ?_ ?_
  · exact_mod_cast (show 1 ≤ 2*N+2 by omega)
  have h := idx_bound t a u
  change total (idx t a u) + N + (den t a u + 1) ≤ _
  omega

end MonicBase

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- RelDTame -/
section
/-!
Finite combinations and compositions of polynomially bounded maps again
have polynomial bounds. The constants may depend on the finite index sets.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Gysin

open TgfqtLongProof.Polar.Forms Dwork Finset
open scoped Classical

variable {A B C I J K L : Type}
variable {F G : Poly A I →ₗ[ℂ_[2]] Poly B J}

theorem TameMap.enlarge {a b d a' b' d' : ℕ}
    (h : ∀ f n c, 0 ≤ c → (∀ t, Tame (f t) c n) → ∀ t,
      Tame (F f t) ((b:ℝ) * ((n:ℝ)+1)^d * c) (a*n+b))
    (ha : a ≤ a') (hb : b ≤ b') (hd : d ≤ d') (f : Poly A I) (n : ℕ) (c : ℝ)
    (hc : 0 ≤ c) (hf : ∀ t, Tame (f t) c n) (t : B) :
    Tame (F f t) ((b':ℝ) * ((n:ℝ)+1)^d' * c) (a'*n+b') := by
  refine (h f n c hc hf t).mono ?_ (by gcongr)
  have h₁ : 1 ≤ (n:ℝ)+1 := by simp
  gcongr

theorem TameMap.zero : TameMap (0 : Poly A I →ₗ[ℂ_[2]] Poly B J) :=
  ⟨0,0,0,fun _ _ _ _ _ _ => Tame.zero (by positivity)⟩

theorem TameMap.id : TameMap (LinearMap.id (M:=Poly A I) (R:=ℂ_[2])) := by
  refine ⟨1,1,0,fun x n c hc h t => ?_⟩
  rw [LinearMap.id_apply,Nat.cast_one,one_mul,one_mul,pow_zero,one_mul]
  exact (h t).mono le_rfl (Nat.le_succ n)

theorem TameMap.add (hF : TameMap F) (hG : TameMap G) : TameMap (F+G) := by
  obtain ⟨a,b,d,h⟩ := hF
  obtain ⟨a',b',d',h'⟩ := hG
  refine ⟨max a a',max b b',max d d',fun x n c hc hx t => ?_⟩
  exact (TameMap.enlarge h (le_max_left ..) (le_max_left ..) (le_max_left ..)
    x n c hc hx t).add (TameMap.enlarge h' (le_max_right ..) (le_max_right ..)
      (le_max_right ..) x n c hc hx t)

theorem TameMap.smul (z : ℂ_[2]) (hF : TameMap F) : TameMap (z • F) := by
  obtain ⟨a,b,d,h⟩ := hF
  obtain ⟨q,hq⟩ := exists_nat_gt ‖z‖
  refine ⟨a,q*b+b,d,fun x n c hc hx t => ?_⟩
  refine ((h x n c hc hx t).smul z).mono ?_ (by omega)
  rw [Nat.cast_add,Nat.cast_mul,← mul_assoc,← mul_assoc]
  have hle : ‖z‖*(b:ℝ) ≤ q*(b:ℝ)+(b:ℝ) :=
    (mul_le_mul_of_nonneg_right hq.le (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  gcongr

theorem TameMap.sub (hF : TameMap F) (hG : TameMap G) : TameMap (F-G) := by
  rw [sub_eq_add_neg,← neg_one_smul ℂ_[2] G]
  exact hF.add (hG.smul _)

theorem TameMap.sum (s : Finset L) (g : L → Poly A I →ₗ[ℂ_[2]] Poly B J)
    (h : ∀ i ∈ s, TameMap (g i)) : TameMap (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty];exact TameMap.zero
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem TameMap.comp {H : Poly B J →ₗ[ℂ_[2]] Poly C K}
    (hH : TameMap H) (hF : TameMap F) : TameMap (H.comp F) := by
  obtain ⟨a,b,d,h⟩ := hF
  obtain ⟨a',b',d',h'⟩ := hH
  let z := b'*(a+b+1)^d'*b
  refine ⟨a'*a,z+(a'*b+b'),d'+d,fun f n c hc hf t => ?_⟩
  refine (h' _ _ _ (by positivity) (h f n c hc hf) t).mono ?_ ?_
  · have ha : ((a*n+b : ℕ):ℝ)+1 ≤ ((a+b+1:ℕ):ℝ)*((n:ℝ)+1) := by
      push_cast
      nlinarith
    calc
      _ ≤ (b':ℝ) * (((a+b+1:ℕ):ℝ)*((n:ℝ)+1))^d' * ((b:ℝ) * ((n:ℝ)+1)^d * c) := by
        gcongr
      _ = (z:ℝ)*((n:ℝ)+1)^(d'+d)*c := by
        dsimp [z]
        rw [mul_pow,pow_add]
        push_cast
        ring
      _ ≤ _ := by gcongr;omega
  rw [Nat.mul_add,← Nat.mul_assoc]
  omega

theorem TameMap.mul {F G : Module.End ℂ_[2] (Poly A I)}
    (hF : TameMap F) (hG : TameMap G) : TameMap (F * G) := hF.comp hG

theorem TameMap.one : TameMap (1 : Module.End ℂ_[2] (Poly A I)) := TameMap.id

theorem Regular.sum [Fintype I] [Fintype J] (s : Finset L)
    (g : L → Space A I →ₗ[ℂ_[2]] Space B J)
    (h : ∀ i ∈ s, Regular (g i)) : Regular (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty];exact Regular.zero
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

end ChowlaAndTwinPrimeOverFqT.Pole.Gysin
end
end
