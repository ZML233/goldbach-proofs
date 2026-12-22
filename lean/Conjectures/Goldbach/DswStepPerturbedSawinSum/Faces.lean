import Conjectures.Goldbach.DswStepPerturbedSawinSum.Tensor
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Transitions
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Spectral
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Parameters
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Chain
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Saturation
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Slots
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Symbols

/- SilentCube -/
section
noncomputable section
namespace Fruit.Silent.Tate

open Dwork Finset
open scoped Classical BigOperators

variable {p : ℕ} [Fact p.Prime] {I E J : Type}

def put (i : I) : Coeffs p E J →L[ℂ_[p]] Coeffs p (I × E) J :=
  labels (fun e => some (i,e))

def get (i : I) : Coeffs p (I × E) J →L[ℂ_[p]] Coeffs p E J :=
  labels (fun z => if z.1 = i then some z.2 else none)

theorem put_basis (i : I) (e : E) (m : J →₀ ℕ) :
    put i (basis p e m) = basis p (i,e) m := by
  rw [put,labels_basis]
  rfl

theorem get_put (i : I) (x : Coeffs p E J) : get i (put i x) = x :=
  Inclusion.cancels
    ⟨Prod.mk i,fun z => if z.1 = i then some z.2 else none,fun _ => by simp⟩ x

theorem get_put_ne {i k : I} (h : i ≠ k) (x : Coeffs p E J) : get i (put k x) = 0 := by
  have he : (get i).comp (put k) = (0 : Operator p E J) := by
    apply ext_basis
    intro e m
    simp [put_basis,get,labels_basis,h.symm]
  exact DFunLike.congr_fun he x

theorem ext_put {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ_[p] V]
    {X Y : Coeffs p (I × E) J →L[ℂ_[p]] V}
    (h : ∀ (i : I) (x : Coeffs p E J), X (put i x) = Y (put i x)) : X = Y := by
  apply ext_basis
  rintro ⟨i,e⟩ m
  rw [← put_basis,h]

variable [Fintype I]

def scatter (f : I → I) (T : I → Operator p E J) : Operator p (I × E) J :=
  ∑ i, (put (f i)).comp ((T i).comp (get i))

theorem scatter_put (f : I → I) (T : I → Operator p E J) (i : I) (x : Coeffs p E J) :
    scatter f T (put i x) = put (f i) (T i x) := by
  rw [scatter,sum_apply,sum_eq_single i]
  · simp only [ContinuousLinearMap.comp_apply,get_put]
  · intro k _ hk
    simp only [ContinuousLinearMap.comp_apply,get_put_ne hk,map_zero]
  · simp

theorem scatter_comp (f g : I → I) (T U : I → Operator p E J) :
    (scatter g U).comp (scatter f T) =
      scatter (g ∘ f) (fun i => (U (f i)).comp (T i)) := by
  apply ext_put
  intro i x
  simp only [ContinuousLinearMap.comp_apply,scatter_put,Function.comp_apply]

theorem scatter_nuclear (f : I → I) {T : I → Operator p E J} (ht : ∀ i, IsNuclear (T i)) :
    IsNuclear (scatter f T) :=
  Nuclear.sum_nuclear _ _ fun i => ((ht i).comp_right (get i)).comp_left (put (f i))

theorem trace_scatter (f : I → I) {T : I → Operator p E J} (ht : ∀ i, IsNuclear (T i)) :
    nuclearTrace (scatter f T) = ∑ i, if f i = i then nuclearTrace (T i) else 0 := by
  rw [scatter,Nuclear.trace_sum _ _ (fun i => ((ht i).comp_right (get i)).comp_left (put (f i)))]
  refine sum_congr rfl fun i _ => ?_
  rw [← nuclearTrace_comp_comm ((ht i).comp_right (get i)) (put (f i))]
  split
  next h =>
    congr 1
    apply ContinuousLinearMap.ext
    intro x
    simp only [ContinuousLinearMap.comp_apply,h,get_put]
  next h =>
    have he : ((T i).comp (get i)).comp (put (f i)) = 0 := by
      apply ContinuousLinearMap.ext
      intro x
      simp [get_put_ne (Ne.symm h)]
    rw [he,nuclearTrace_zero]

def grading (w : I → ℂ_[p]) : Operator p (I × E) J :=
  scatter id (fun i => w i • (1 : Operator p E J))

theorem grading_put (w : I → ℂ_[p]) (i : I) (x : Coeffs p E J) :
    grading w (put i x) = w i • put i x := by
  rw [grading,scatter_put]
  change put i (w i • x) = _
  rw [map_smul]

theorem trace_graded (w : I → ℂ_[p]) (f : I → I) {T : I → Operator p E J}
    (ht : ∀ i, IsNuclear (T i)) :
    nuclearTrace ((scatter f T).comp (grading w)) =
      ∑ i, if f i = i then w i * nuclearTrace (T i) else 0 := by
  have he : (scatter f T).comp (grading w) = scatter f (fun i => w i • T i) := by
    apply ext_put
    intro i x
    rw [ContinuousLinearMap.comp_apply,grading_put,map_smul,scatter_put,scatter_put]
    change _ = put (f i) (w i • T i x)
    rw [map_smul]
  rw [he,trace_scatter _ (fun i => (ht i).smul (w i))]
  simp only [nuclearTrace_smul]

section Exterior
variable {A : Type} [Fintype A] [LinearOrder A] (σ : Equiv.Perm A)

/- The direct sum of all faces, with the actual Koszul orientation on every block. -/
abbrev Faces (p : ℕ) [Fact p.Prime] (A E J : Type) := Coeffs p (Finset A × E) J

def signed (T : Finset A → Operator p E J) : Operator p (Finset A × E) J :=
  scatter (Digits.send σ) (fun s => twist ℂ_[p] σ s • T s)

def degreeSign : Operator p (Finset A × E) J :=
  grading (fun s : Finset A => (-1 : ℂ_[p]) ^ s.card)

omit [LinearOrder A] in
theorem degreeSign_put (s : Finset A) (x : Coeffs p E J) :
    degreeSign (put s x) = (-1 : ℂ_[p]) ^ s.card • put s x :=
  grading_put _ _ _

theorem signed_put (T : Finset A → Operator p E J) (s : Finset A) (x : Coeffs p E J) :
    signed σ T (put s x) = twist ℂ_[p] σ s • put (Digits.send σ s) (T s x) := by
  rw [signed,scatter_put]
  change put (Digits.send σ s) (twist ℂ_[p] σ s • T s x) = _
  rw [map_smul]

theorem signed_comp (ρ : Equiv.Perm A) (T U : Finset A → Operator p E J) :
    (signed ρ U).comp (signed σ T) =
      signed (ρ * σ) (fun s => (U (Digits.send σ s)).comp (T s)) := by
  apply ext_put
  intro s x
  rw [ContinuousLinearMap.comp_apply,signed_put,map_smul,signed_put,signed_put,
    ContinuousLinearMap.comp_apply,smul_smul,Digits.twist_mul,Digits.send_mul]

theorem signed_one (T : Finset A → Operator p E J) (s : Finset A) (x : Coeffs p E J) :
    signed 1 T (put s x) = put s (T s x) := by
  rw [signed_put,Digits.send_one,Digits.twist_one,one_smul]

theorem signed_nuclear {T : Finset A → Operator p E J} (ht : ∀ s, IsNuclear (T s)) :
    IsNuclear (signed σ T) :=
  scatter_nuclear _ (fun s => (ht s).smul _)

theorem signed_grade (T : Finset A → Operator p E J) :
    (signed σ T).comp degreeSign = degreeSign.comp (signed σ T) := by
  apply ext_put
  intro s x
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,degreeSign_put,
    map_smul,signed_put,map_smul,degreeSign_put,Digits.send_card,
    smul_comm]

set_option maxHeartbeats 700000 in
theorem trace_signed {T : Finset A → Operator p E J} (ht : ∀ s, IsNuclear (T s)) :
    nuclearTrace ((signed σ T).comp degreeSign) =
      ∑ s : Stable σ, (-1 : ℂ_[p]) ^ s.val.card * koszul σ s ℂ_[p] *
        nuclearTrace (T s.val) := by
  rw [signed,degreeSign,trace_graded _ _ (fun s => (ht s).smul _)]
  let P (s : Finset A) := ∀ i, σ i ∈ s ↔ i ∈ s
  let f (s : Finset A) := (-1 : ℂ_[p]) ^ s.card * twist ℂ_[p] σ s * nuclearTrace (T s)
  have he : (∑ s ∈ univ.filter P, f s) = ∑ s : Stable σ, f s.val :=
    sum_subtype _ (p := P) (by simp) f
  simp_rw [koszul_twist]
  refine Eq.trans ?_ he
  rw [sum_filter]
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : P s
  · rw [ite_eq_left hs,ite_eq_left ((Digits.send_fixed σ s).mpr hs),nuclearTrace_smul]
    exact (mul_assoc _ _ _).symm
  rw [ite_eq_right hs,ite_eq_right (mt (Digits.send_fixed σ s).mp hs)]

variable [Fintype E] [Fintype J] (τ : Equiv.Perm J) {q : ℂ_[p]} {a : J → ℂ_[p]}

def assembled (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1) (U V : Operator p E J) :
    Operator p (Finset A × (A → E)) J :=
  signed σ (fun s => common σ τ hq ha (onRows U V s))

theorem assembled_nuclear (hq : ‖q‖ < 1) (ha : ∀ j, ‖a j‖ ≤ 1) (U V : Operator p E J) :
    IsNuclear (assembled σ τ hq.le ha U V) := by
  apply signed_nuclear
  intro s
  exact (branch_trace τ (fun e => diagonal (productColumns (B := fun _ => E) σ
    (fun i x => onRows U V s i (basis p x 0)) e)) hq ha).1

variable [DecidableEq J]

theorem trace_assembled (hq : ‖q‖ < 1) (ha : ∀ j, ‖a j‖ ≤ 1) (U V : Operator p E J) :
    nuclearTrace ((assembled σ τ hq.le ha U V).comp degreeSign) =
      superTrace σ τ hq.le ha U V := by
  exact trace_signed σ (T := fun s => common σ τ hq.le ha (onRows U V s))
    (fun s => (branch_trace τ (fun e => diagonal (productColumns (B := fun _ => E) σ
      (fun i x => onRows U V s i (basis p x 0)) e)) hq ha).1)

theorem assembled_ratio {b : ℕ} [NeZero b] {U : Operator p E J} {D : Operator p Unit J}
    (c : E) (hU : Semilinear U τ ((p^b : ℕ) : ℂ_[p]) a)
    (hD : Semilinear D τ ((p^b : ℕ) : ℂ_[p]) a)
    (nu : ‖U‖ ≤ 1) (nd : ‖D‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1) :
    Fruit.Grid.ratio σ τ p b * (∏ z : Cycles σ,
      (nuclearTrace (U ^ Fintype.card (Rows σ z)) -
        nuclearTrace (D ^ Fintype.card (Rows σ z)))) =
      nuclearTrace ((assembled σ τ (power_contract p b).le ha U ((relation c).pad D)).comp
        degreeSign) := by
  rw [trace_assembled σ τ (power_contract p b) ha,zero_ratio σ τ c hU hD nu nd ha]

end Exterior
end Fruit.Silent.Tate
end
end

/- RankDepth -/
section
open MvPolynomial Fruit.Thin.Ordered
open scoped Classical
noncomputable section
namespace Fruit.Rank.Depth

variable {J K S V Y : Type} [CommRing S] [AddCommGroup V] [Module S V]
    [AddCommGroup Y] [Module S Y] {L : ℕ}

/- C i projects the entire ordered complex onto marked chains at i.
The augmentation W is allowed to take values in a larger free module.
Its range need not have a chosen equivariant section. -/
structure Augmented (S V Y : Type) [CommRing S] [AddCommGroup V] [Module S V]
    [AddCommGroup Y] [Module S Y] (L : ℕ) where
  d : Module.End S V
  W : V →ₗ[S] Y
  C : ℕ → Module.End S V
  idem : ∀ i x, C i (C i x) = C i x
  square : ∀ x, d (d x) = 0
  zero : ∀ x, W (d x) = 0
  ground : ∀ x, d (C 0 x) = 0
  above : ∀ i x, W (C (i+1) x) = 0
  chain : ∀ i x, d (C (i+1) x) = C i (d x)
  stop : ∀ i, L < i → ∀ x, C i x = 0

namespace Augmented

variable (T : Augmented S V Y L)

def proj : ℕ → Module.End S (V × Y)
  | 0 => (0 : (V × Y) →ₗ[S] V).prod (LinearMap.snd S V Y)
  | i+1 => ((T.C i).comp (LinearMap.fst S V Y)).prod 0

def total : Module.End S (V × Y) := (T.d.prod T.W).comp (LinearMap.fst S V Y)

lemma proj_start (x : V × Y) : T.proj 0 x = (0,x.2) := rfl

lemma proj_succ (i : ℕ) (x : V × Y) : T.proj (i+1) x = (T.C i x.1,0) := rfl

lemma total_at (x : V × Y) : T.total x = (T.d x.1,T.W x.1) := rfl

def pieces : Pieces S (V × Y) (L+1) where
  piece i := LinearMap.range (T.proj i)
  proj := T.proj
  into i x := ⟨x,rfl⟩
  fix i x hx := by
    obtain ⟨z,rfl⟩ := hx
    cases i with
    | zero => rfl
    | succ i => simp only [proj_succ,T.idem]
  D := T.total
  square x := by rw [total_at,total_at,T.square,T.zero]; rfl
  down i x hx := by
    obtain ⟨z,rfl⟩ := hx
    refine ⟨T.total (T.proj (i+1) z),?_⟩
    cases i with
    | zero => simp only [proj_start,proj_succ,total_at,T.ground]
    | succ i => simp only [proj_succ,total_at,T.above,T.chain,T.idem]
  length i hi x hx := by
    obtain ⟨z,rfl⟩ := hx
    cases i with
    | zero => omega
    | succ i => rw [proj_succ,T.stop i (by omega)]; rfl

/-- No degree condition or marking is needed on the primitive. -/
def Killed (a : S) : Prop :=
  ∀ i x, T.C i x = x → T.d x = 0 → T.W x = 0 → ∃ y, T.d y = a • x

lemma kill_total {a : S} (hk : T.Killed a) (i : ℕ) (x : V × Y)
    (hx : x ∈ T.pieces.piece (i+1)) (hz : T.pieces.D x = 0) :
    ∃ y ∈ T.pieces.piece (i+2), a • x = T.pieces.D y := by
  obtain ⟨z,rfl⟩ := hx
  change (T.d (T.C i z.1),T.W (T.C i z.1)) = ((0 : V),(0 : Y)) at hz
  obtain ⟨y,hy⟩ := hk i _ (T.idem i z.1) (Prod.mk.inj hz).1 (Prod.mk.inj hz).2
  refine ⟨T.proj (i+2) (y,0),⟨_,rfl⟩,?_⟩
  change a • T.proj (i+1) z = T.total (T.proj (i+2) (y,0))
  simp only [proj_succ,total_at,T.chain,T.above,hy,map_smul,T.idem,Prod.smul_mk,smul_zero]

section
variable [Field K] [Fintype J] [Module (MvPolynomial J K) V] [Module (MvPolynomial J K) Y]

theorem resolved (T : Augmented (MvPolynomial J K) V Y L)
    [Module.Free (MvPolynomial J K) (V × Y)] [Module.Finite (MvPolynomial J K) (V × Y)]
    (hl : L+1 ≤ Fintype.card J) (r : ℕ) (hk : ∀ j : J, T.Killed (X j ^ r))
    (i : ℕ) (x : V) (hx : T.C i x = x) (hd : T.d x = 0) (hw : T.W x = 0) :
    ∃ y : V, T.C (i+1) y = y ∧ T.d y = x := by
  let f := (Fintype.equivFin J).symm
  let w (n : ℕ) := if hn : n < Fintype.card J then f ⟨n,hn⟩ else f ⟨0,by omega⟩
  have hne (j : ℕ) (hj : j < L+1) (i : ℕ) (hi : i < j) : w i ≠ w j := by
    intro he
    have hj' : j < Fintype.card J := lt_of_lt_of_le hj hl
    have hi' := hi.trans hj'
    simp only [w,dif_pos hi',dif_pos hj'] at he
    exact hi.ne (congrArg Fin.val (f.injective he))
  let P := fun _ : ℕ => (Polynomial.X : Polynomial K)^r
  let b := Module.Free.chooseBasis (MvPolynomial J K) (V × Y)
  let U := T.pieces.reduce b (parameter w P)
    (fun j hj => monic_regular (w := w) (p := P) (hne j hj) (Polynomial.monic_X_pow r))
  have ha : U.Annihilates := by
    intro t _ n u hu hd
    change ∃ z ∈ T.pieces.piece (n+2), parameter w P t • u = T.pieces.D z
    rw [parameter,show P t = Polynomial.X ^ r from rfl,map_pow,Polynomial.aeval_X]
    exact T.kill_total (hk _) n u hu hd
  have hmem : (x,0) ∈ U.piece (i+1) :=
    ⟨(x,0),by change T.proj (i+1) (x,0) = _; rw [proj_succ,hx]⟩
  have hz : U.D (x,0) = 0 := by
    change T.total (x,0) = 0
    rw [total_at,hd,hw]
    rfl
  obtain ⟨y,hy,he⟩ := U.positive_exact ha i (x,0) hmem hz
  refine ⟨y.1,?_,congrArg Prod.fst he⟩
  exact congrArg Prod.fst (T.pieces.fix (i+2) y hy)

end
end Augmented
end Fruit.Rank.Depth
end
end

/- RankOrderedExact -/
section
section
open Finset Fruit.Fiber.Koszul Fruit.Thin.Ordered
open scoped Classical
noncomputable section
namespace Fruit.Rank.Ordered

variable {A J R : Type} [CommRing R]

abbrev V (A J R : Type) [Zero R] := Words.Space R A J
abbrev Chains (A J R : Type) [Zero R] := Cube A (V A J R)

lemma on_words {M : Type} [AddCommGroup M] [Module R M]
    {T U : V A J R →ₗ[R] M} (h : ∀ w, T (Words.word R w) = U (Words.word R w)) :
    T = U := by
  apply Finsupp.lhom_ext
  intro w r
  have he : Finsupp.single w r = r • Words.word R w := by
    rw [Words.word,Finsupp.smul_single,smul_eq_mul,mul_one]
  rw [he,map_smul,h,map_smul]

def pin (R : Type) [CommRing R] (c : J) (i : A) : Module.End R (V A J R) :=
  Finsupp.linearCombination R (fun w => Words.word R (Function.update w i c))

def pick (R : Type) [CommRing R] (c j : J) (i : A) : Module.End R (V A J R) :=
  Finsupp.linearCombination R fun w : A → J =>
    if w i = j then Words.word R (Function.update w i c) else 0

lemma pin_word (R : Type) [CommRing R] (c : J) (i : A) (w : A → J) :
    pin R c i (Words.word R w) = Words.word R (Function.update w i c) :=
  Tate.lc_unit _ _

lemma pin_fixed (R : Type) [CommRing R] {c : J} {i : A} {w : A → J} (h : w i = c) :
    pin R c i (Words.word R w) = Words.word R w := by
  rw [pin_word,Function.update_eq_self_iff.mpr h.symm]

lemma pick_word (R : Type) [CommRing R] (c j : J) (i : A) (w : A → J) :
    pick R c j i (Words.word R w) =
      if w i = j then Words.word R (Function.update w i c) else 0 :=
  Tate.lc_unit _ _

variable [Fintype J] (v : J → R) (c j : J)

def edge (i : A) : Module.End R (V A J R) :=
  Finsupp.linearCombination R (Words.relation v i)

lemma edge_word (i : A) (w : A → J) :
    edge v i (Words.word R w) = Words.relation v i w := Tate.lc_unit _ _

lemma commute {i k : A} (h : i ≠ k) : edge v i * edge v k = edge v k * edge v i := by
  apply on_words
  intro w
  simp only [mul_apply_eq_comp,edge_word,Words.relation,map_sum,map_smul,Finset.smul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  rw [Function.update_comm h.symm,smul_comm]

lemma pick_edge (i : A) :
    pick R c j i * edge v i = v j • pin R c i := by
  apply on_words
  intro w
  rw [mul_apply_eq_comp,edge_word,Words.relation,map_sum,LinearMap.smul_apply,pin_word]
  simp only [map_smul,pick_word,Function.update_self,Function.update_idem]
  rw [sum_eq_single j]
  · rw [ite_eq_left rfl]
  · intro k _ hk
    rw [ite_eq_right hk,smul_zero]
  · simp

lemma edge_pick (i : A) :
    edge v i * pick R c j i = Words.correction v j i := by
  apply on_words
  intro w
  rw [mul_apply_eq_comp,pick_word,Words.correction_word]
  split
  · rw [edge_word]
    simp only [Words.relation,Function.update_idem]
  · rw [map_zero]

lemma pick_other {i k : A} (h : i ≠ k) :
    pick R c j i * edge v k = edge v k * pick R c j i := by
  apply on_words
  intro w
  rw [mul_apply_eq_comp,mul_apply_eq_comp,edge_word,pick_word,Words.relation,map_sum]
  by_cases hw : w i = j
  · rw [ite_eq_left hw,edge_word,Words.relation]
    apply sum_congr rfl
    intro l _
    rw [map_smul,pick_word,Function.update_of_ne h,ite_eq_left hw,Function.update_comm h.symm]
  · simp [map_smul,pick_word,Function.update_of_ne h,hw]

lemma correction_pin {i k : A} (h : i ≠ k) :
    pin R c k * Words.correction v j i = Words.correction v j i * pin R c k := by
  apply on_words
  intro w
  rw [mul_apply_eq_comp,mul_apply_eq_comp,Words.correction_word,pin_word,
    Words.correction_word,Function.update_of_ne h]
  split
  · rw [Words.relation,map_sum,Words.relation]
    apply sum_congr rfl
    intro l _
    rw [map_smul,pin_word,Function.update_comm h]
  · rw [map_zero]

variable [LinearOrder A] [Fintype A]

def D : Module.End R (Chains A J R) := Tensor.diff (edge v)

lemma square (x : Chains A J R) : D v (D v x) = 0 :=
  LinearMap.congr_fun (Tensor.square (edge v) (fun _ _ h => commute v h)) x

def H (i : A) : Module.End R (Chains A J R) :=
  coeff A (pick R c j i) * put R (V A J R) i

lemma commute_cut (f g : Module.End R (V A J R)) (i k : A) :
    coeff A f * cut R (V A J R) k * (coeff A g * put R (V A J R) i) =
      coeff A (f*g) * (cut R (V A J R) k * put R (V A J R) i) := by
  rw [map_mul,← mul_assoc,mul_assoc (coeff A f) (cut R _ k),← coeff_cut,
    ← mul_assoc,mul_assoc]

lemma commute_put (f g : Module.End R (V A J R)) (i k : A) :
    coeff A f * put R (V A J R) i * (coeff A g * cut R (V A J R) k) =
      coeff A (f*g) * (put R (V A J R) i * cut R (V A J R) k) := by
  rw [map_mul,← mul_assoc,mul_assoc (coeff A f) (put R _ i),← coeff_put,
    ← mul_assoc,mul_assoc]

lemma identity (i : A) :
    D v * H (R := R) c j i + H c j i * D v =
      coeff A (Words.correction v j i) * (cut R (V A J R) i * put R _ i) +
      coeff A (v j • pin R c i) * (put R (V A J R) i * cut R _ i) := by
  rw [D,Tensor.diff,H,sum_mul,mul_sum,← sum_add_distrib,sum_eq_single i]
  · rw [commute_cut,commute_put,edge_pick,pick_edge]
  · intro k _ hk
    rw [commute_cut,commute_put,pick_other v c j (Ne.symm hk),← mul_add,
      cut_put_ne R _ k i hk,mul_zero]
  · simp

lemma homotopy_slot (i : A) (x : Chains A J R) (hx : D v x = 0) (s : Finset A) :
    D v (H c j i x) s =
      if i ∈ s then v j • pin R c i (x s) else Words.correction v j i (x s) := by
  have he := congrFun (LinearMap.congr_fun (identity v c j i) x) s
  rw [LinearMap.add_apply,mul_apply_eq_comp,mul_apply_eq_comp,hx,map_zero,add_zero] at he
  have ht := congrFun (LinearMap.congr_fun (cut_put_same R (V A J R) i) x) s
  rw [LinearMap.add_apply,Pi.add_apply,mul_apply_eq_comp,mul_apply_eq_comp,
    one_apply_eq_self] at ht
  rw [he]
  simp only [LinearMap.add_apply,Pi.add_apply,mul_apply_eq_comp,coeff_apply,LinearMap.smul_apply]
  by_cases hi : i ∈ s
  · rw [cut_apply,ite_eq_left hi,zero_add] at ht
    rw [ite_eq_left hi,ht,cut_apply,ite_eq_left hi,map_zero,zero_add]
  · rw [put_apply,ite_eq_right hi,add_zero] at ht
    rw [ite_eq_right hi,ht,put_apply,ite_eq_right hi,map_zero,smul_zero,add_zero]

def Legal (c : J) (x : Chains A J R) : Prop :=
  ∀ s, ∀ i ∈ s, pin R c i (x s) = x s

lemma kill_subset (T : Finset A) (x : Chains A J R)
    (hx : D v x = 0) (hg : Legal c x) (h0 : x ∅ = 0)
    (ht : ∀ s, x s ≠ 0 → s ⊆ T) :
    ∃ y, D v y = v j ^ T.card • x := by
  induction T using Finset.induction_on generalizing x with
  | empty =>
    have he : x = 0 := by
      funext s
      by_contra hn
      rw [subset_empty.mp (ht s hn)] at hn
      exact hn h0
    exact ⟨0,by rw [he,map_zero,smul_zero]⟩
  | @insert i T hi ih =>
    let z := v j • x - D v (H c j i x)
    have hz (s : Finset A) :
        z s = if i ∈ s then 0 else Words.eliminate v j i (x s) := by
      change (v j • x - D v (H c j i x)) s = _
      rw [Pi.sub_apply,Pi.smul_apply,homotopy_slot v c j i x hx]
      split
      · rename_i h
        rw [hg s i h,sub_self]
      · rfl
    have hd : D v z = 0 := by
      unfold z
      rw [map_sub,map_smul,hx,square,smul_zero,sub_zero]
    have hleg : Legal c z := by
      intro s k hk
      rw [hz]
      split
      · rw [map_zero]
      · rename_i hn
        have hne : i ≠ k := by rintro rfl; exact hn hk
        have he := LinearMap.congr_fun (correction_pin v c j hne) (x s)
        rw [mul_apply_eq_comp,mul_apply_eq_comp,hg s k hk] at he
        rw [Words.eliminate_apply,map_sub,map_smul,he,hg s k hk]
    have hempty : z ∅ = 0 := by rw [hz,ite_eq_right (notMem_empty _),h0,map_zero]
    have hs : ∀ s, z s ≠ 0 → s ⊆ T := by
      intro s hn
      have h : i ∉ s := by
        intro h
        exact hn (by rw [hz,ite_eq_left h])
      have hne : x s ≠ 0 := by
        intro he
        exact hn (by rw [hz,ite_eq_right h,he,map_zero])
      intro k hk
      exact (mem_insert.mp (ht s hne hk)).resolve_left (by rintro rfl; exact h hk)
    obtain ⟨y,hy⟩ := ih z hd hleg hempty hs
    refine ⟨y + v j ^ T.card • H c j i x,?_⟩
    rw [map_add,hy,map_smul,card_insert_of_notMem hi,pow_succ,mul_smul,← smul_add]
    unfold z
    rw [sub_add_cancel]

theorem kill_positive (x : Chains A J R) (hx : D v x = 0) (hg : Legal c x) (h0 : x ∅ = 0) :
    ∃ y, D v y = v j ^ Fintype.card A • x := by
  simpa only [card_univ] using kill_subset v c j univ x hx hg h0 (fun _ _ => subset_univ _)

lemma bottom_mem (x : Chains A J R) : D v x ∅ ∈ Words.relations A v := by
  rw [D,Tensor.component]
  apply Submodule.sum_mem
  intro i _
  rw [ite_eq_right (notMem_empty _)]
  apply Submodule.smul_mem
  generalize x (insert i ∅) = z
  induction z using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add u z hu hz => rw [map_add]; exact Submodule.add_mem _ hu hz
  | single w a =>
    have he : Finsupp.single w a = a • Words.word R w := by
      rw [Words.word,Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [he,map_smul,edge_word]
    exact Submodule.smul_mem _ _ (Words.relation_mem v i w)

lemma bottom_range {z : V A J R} (hz : z ∈ Words.relations A v) :
    ∃ y : Chains A J R, ∀ s, D v y s = if s = ∅ then z else 0 := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,w,rfl⟩ := hz
    let y := fun s : Finset A => if s = {i} then Words.word R w else 0
    refine ⟨y,?_⟩
    intro s
    rw [D,Tensor.component]
    by_cases h : s = ∅
    · subst s
      simp [parity,y,edge_word]
      rw [sum_eq_single i]
      · simp [edge_word]
      · intro l _ hl
        rw [ite_eq_right hl,map_zero]
      · simp
    rw [ite_eq_right h]
    apply sum_eq_zero
    intro k _
    split
    · rfl
    · rename_i hk
      have hn : insert k s ≠ {i} := by
        intro he
        have ha := congrArg Finset.card he
        rw [card_insert_of_notMem hk,card_singleton] at ha
        exact h (card_eq_zero.mp (by omega))
      rw [show y (insert k s) = 0 from ite_eq_right hn,map_zero,smul_zero]
  | zero => exact ⟨0,fun s => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨u,hu⟩ := hx
    obtain ⟨w,hw⟩ := hy
    refine ⟨u+w,fun s => ?_⟩
    rw [map_add,Pi.add_apply,hu,hw]
    split <;> simp
  | smul a x _ hx =>
    obtain ⟨u,hu⟩ := hx
    refine ⟨a • u,fun s => ?_⟩
    rw [map_smul,Pi.smul_apply,hu]
    split <;> simp

theorem kill_ground [IsDomain R] (hc : v c ≠ 0) (x : Chains A J R)
    (hx : ∀ s, s ≠ ∅ → x s = 0) (hw : Words.chart A v c (x ∅) = 0) :
    ∃ y, D v y = v j ^ Fintype.card A • x := by
  have hh : v j ^ Fintype.card A • x ∅ ∈ Words.relations A v := by
    have hu : Words.augment A v c ((Words.relations A v).mkQ (x ∅)) = 0 :=
      Subtype.ext hw
    have he := Words.all_charts v c hc hu j
    rwa [← map_smul,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at he
  obtain ⟨y,hy⟩ := bottom_range v hh
  refine ⟨y,?_⟩
  funext s
  rw [hy,Pi.smul_apply]
  split
  · rename_i hs
    rw [hs]
  · rename_i hs
    rw [hx s hs,smul_zero]

end Fruit.Rank.Ordered
end
end

section
open Finset MvPolynomial Fruit.Thin.Ordered
open scoped Classical
noncomputable section
namespace Fruit.Rank.Ordered

variable {A J R K : Type} [LinearOrder A] [Fintype A] [Fintype J] [CommRing R]

def select (n : ℕ) : Module.End R (Chains A J R) where
  toFun x s := if s.card = n then x s else 0
  map_add' x y := by funext s; by_cases h : s.card = n <;> simp [h]
  map_smul' a x := by funext s; by_cases h : s.card = n <;> simp [h]

lemma select_apply (n : ℕ) (x : Chains A J R) (s : Finset A) :
    select n x s = if s.card = n then x s else 0 := rfl

lemma select_twice (n : ℕ) (x : Chains A J R) : select n (select n x) = select n x := by
  funext s
  by_cases hs : s.card = n <;> simp [select_apply,hs]

lemma select_zero (v : J → R) (x : Chains A J R) : D v (select 0 x) = 0 := by
  funext s
  rw [D,Tensor.component]
  apply sum_eq_zero
  intro i _
  split
  · rfl
  · rename_i hi
    rw [select_apply,card_insert_of_notMem hi,ite_eq_right (Nat.succ_ne_zero _),map_zero,smul_zero]

lemma select_step (v : J → R) (n : ℕ) (x : Chains A J R) :
    D v (select (n+1) x) = select n (D v x) := by
  funext s
  rw [select_apply,D,Tensor.component,Tensor.component]
  by_cases hs : s.card = n
  · rw [ite_eq_left hs]
    apply sum_congr rfl
    intro i _
    split
    · rfl
    · rename_i hi
      rw [select_apply,card_insert_of_notMem hi,hs,ite_eq_left rfl]
  rw [ite_eq_right hs]
  apply sum_eq_zero
  intro i _
  split
  · rfl
  · rename_i hi
    rw [select_apply,card_insert_of_notMem hi,ite_eq_right (by omega),map_zero,smul_zero]

/- The projection includes identification of all dummy letters at
relation positions. Only its height-independent properties enter the
depth argument. -/
structure Mark (A : Type) [LinearOrder A] [Fintype A] (v : J → R) (c : J) (L : ℕ) where
  act : Module.End R (Chains A J R)
  idem : ∀ x, act (act x) = act x
  legal : ∀ x, Legal c (act x)
  grade : ∀ i x, act (select i x) = select i (act x)
  chain : ∀ x, D v (act x) = act (D v x)
  stop : ∀ i, L < i → ∀ x, select i (act x) = 0

namespace Mark

variable {v : J → R} {c : J} {L : ℕ} (P : Mark A v c L)

def augmented : Depth.Augmented R (Chains A J R) (V A J R) L where
  d := D v
  W := (Words.chart A v c).comp (LinearMap.proj ∅)
  C i := (select i).comp P.act
  idem i x := by simp only [LinearMap.comp_apply,P.grade,P.idem,select_twice]
  square := square v
  zero x := LinearMap.mem_ker.mp (Words.chart_relations v c (bottom_mem v x))
  ground x := select_zero v (P.act x)
  above i x := by
    change Words.chart A v c (select (i+1) (P.act x) ∅) = 0
    rw [select_apply,card_empty,ite_eq_right (Nat.succ_ne_zero i).symm,map_zero]
  chain i x := by rw [LinearMap.comp_apply,LinearMap.comp_apply,select_step,P.chain]
  stop := P.stop

theorem kill [IsDomain R] (hc : v c ≠ 0) (j : J) :
    P.augmented.Killed (v j ^ Fintype.card A) := by
  intro i x hx hd hw
  change select i (P.act x) = x at hx
  cases i with
  | zero =>
    apply kill_ground v c j hc x _ hw
    intro s hs
    exact (congrFun hx s).symm.trans (ite_eq_right ((card_pos.mpr (nonempty_iff_ne_empty.mpr hs)).ne'))
  | succ n =>
    have hp : P.act x = x := by
      have hh := congrArg P.act hx
      rw [P.grade,P.idem,hx] at hh
      exact hh.symm
    apply kill_positive v c j x hd
    · rw [← hp]
      exact P.legal x
    · have h := congrFun hx ∅
      rw [select_apply,card_empty,ite_eq_right (Nat.succ_ne_zero n).symm] at h
      exact h.symm

variable [Field K]

theorem resolved (P : Mark A (X : J → MvPolynomial J K) c L)
    (hl : L+1 ≤ Fintype.card J) (i : ℕ) (x : Chains A J (MvPolynomial J K))
    (hp : P.act x = x) (hi : select i x = x) (hd : D X x = 0)
    (hw : Words.chart A X c (x ∅) = 0) :
    ∃ y : Chains A J (MvPolynomial J K),
      P.act y = y ∧ select (i+1) y = y ∧ D X y = x := by
  have hh : P.augmented.C i x = x := by
    change select i (P.act x) = x
    rw [hp,hi]
  obtain ⟨y,hy,he⟩ := P.augmented.resolved hl (Fintype.card A) (P.kill (X_ne_zero _))
    i x hh hd hw
  change select (i+1) (P.act y) = y at hy
  refine ⟨y,?_,?_,he⟩
  · have h := congrArg P.act hy
    rw [P.grade,P.idem,hy] at h
    exact h.symm
  · have h := congrArg (select (i+1)) hy
    rw [select_twice,hy] at h
    exact h.symm

theorem positive (P : Mark A (X : J → MvPolynomial J K) c L)
    (hl : L+1 ≤ Fintype.card J) (i : ℕ) (x : Chains A J (MvPolynomial J K))
    (hp : P.act x = x) (hi : select (i+1) x = x) (hd : D X x = 0) :
    ∃ y : Chains A J (MvPolynomial J K),
      P.act y = y ∧ select (i+2) y = y ∧ D X y = x := by
  apply P.resolved hl (i+1) x hp hi hd
  have h := congrFun hi ∅
  rw [select_apply,card_empty,ite_eq_right (Nat.succ_ne_zero i).symm] at h
  rw [← h,map_zero]

theorem kernel (P : Mark A (X : J → MvPolynomial J K) c L)
    (hl : L+1 ≤ Fintype.card J) (x : Chains A J (MvPolynomial J K))
    (hp : P.act x = x) (hi : select 0 x = x) :
    Words.chart A X c (x ∅) = 0 ↔
      ∃ y : Chains A J (MvPolynomial J K),
        P.act y = y ∧ select 1 y = y ∧ D X y = x := by
  constructor
  · intro hw
    apply P.resolved hl 0 x hp hi _ hw
    exact (congrArg (D X) hi).symm.trans (select_zero X x)
  · rintro ⟨y,_,_,rfl⟩
    exact LinearMap.mem_ker.mp (Words.chart_relations X c (bottom_mem X y))

end Mark
end Fruit.Rank.Ordered
end
end
end

/- RankFlags -/
section
section
open Finset Equiv Fruit.Word.Slots Fruit.Thin.Ordered
open scoped Classical
noncomputable section
namespace Fruit.Rank.Ordered

variable {A J R : Type} [Fintype A] [CommRing R]

/- At an odd position the stored letter is a placeholder. All input
letters collapse to the same placeholder, as in the padded relation. -/
def fill (c : J) (s : Finset A) (w : A → J) : A → J :=
  fun i => if i ∈ s then c else w i

def mapWord (R : Type) [CommRing R] (f : (A → J) → A → J) :
    Module.End R (V A J R) := Finsupp.linearCombination R (fun w => Words.word R (f w))

lemma map_word (R : Type) [CommRing R] (f : (A → J) → A → J) (w : A → J) :
    mapWord R f (Words.word R w) = Words.word R (f w) := Tate.lc_unit _ _

def turn (π : Perm A) (c : J) (s : Finset A) (w : A → J) :=
  fill c s w ∘ π.symm

lemma turn_at (π : Perm A) (c : J) (s : Finset A) (w : A → J) (i : A) :
    turn π c s w (π i) = if i ∈ s then c else w i := by simp [turn,fill]

lemma turn_twice [LinearOrder A] (π ρ : Perm A) (c : J) (s : Finset A) (w : A → J) :
    turn π c (s.image ρ) (turn ρ c s w) = turn (π*ρ) c s w := by
  funext k
  obtain ⟨i,rfl⟩ := (π*ρ).surjective k
  rw [turn_at,Perm.mul_apply,turn_at,turn_at,← Tensor.send_image]
  by_cases hi : i ∈ s <;> simp [Digits.mem_send,hi]

lemma turn_insert (π : Perm A) (c : J) {i : A} {s : Finset A} (hi : i ∉ s)
    (t : Finset A) (ht : ∀ k, k ∈ t ↔ k = i ∨ k ∈ s) (w : A → J) (j : J) :
    Function.update (turn π c t w) (π i) j =
      turn π c s (Function.update w i j) := by
  funext k
  obtain ⟨l,rfl⟩ := π.surjective k
  by_cases hl : l = i
  · subst l
    rw [Function.update_self,turn_at,ite_eq_right hi,Function.update_self]
  rw [Function.update_of_ne (π.injective.ne hl),turn_at,turn_at,Function.update_of_ne hl]
  simp [ht,hl]

variable [LinearOrder A]

def spin (R : Type) [CommRing R] (π : Perm A) (c : J) : Module.End R (Chains A J R) where
  toFun := Tensor.permute π (fun s => mapWord R (turn π c s))
  map_add' x y := by
    funext s
    simp only [Tensor.permute,Pi.add_apply,map_add,smul_add]
  map_smul' a x := by
    funext s
    simp only [Tensor.permute,Pi.smul_apply,map_smul,RingHom.id_apply]
    exact smul_comm _ _ _

lemma spin_at (π : Perm A) (c : J) (x : Chains A J R) (s : Finset A) :
    spin R π c x (s.image π) =
      Silent.Tate.twist R π s • mapWord R (turn π c s) (x s) :=
  Tensor.permute_at π (fun t => mapWord R (turn π c t)) x s

lemma spin_mul (π ρ : Perm A) (c : J) (x : Chains A J R) :
    spin R π c (spin R ρ c x) = spin R (π*ρ) c x := by
  funext u
  have hinv (φ : Perm A) : (u.image φ.symm).image φ = u := by
    simp [image_image,Function.comp_def]
  obtain ⟨s,rfl⟩ : ∃ s : Finset A, s.image (π*ρ) = u :=
    ⟨u.image (π*ρ).symm,hinv _⟩
  have he : s.image (π*ρ) = (s.image ρ).image π := by rw [image_image]; rfl
  have hh : mapWord R (turn π c (s.image ρ)) * mapWord R (turn ρ c s) =
      mapWord R (turn (π*ρ) c s) := by
    apply on_words
    intro w
    rw [mul_apply_eq_comp,map_word,map_word,map_word,turn_twice]
  rw [spin_at (π*ρ),he,spin_at,spin_at,map_smul,smul_smul,Digits.twist_mul,
    Tensor.send_image,mul_comm,← hh,mul_apply_eq_comp]

lemma spin_legal (π : Perm A) (c : J) (x : Chains A J R) :
    Legal c (spin R π c x) := by
  intro u i hi
  obtain ⟨s,rfl⟩ : ∃ s : Finset A, s.image π = u :=
    ⟨u.image π.symm,by simp [image_image,Function.comp_def]⟩
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
  have he : pin R c (π k) * mapWord R (turn π c s) = mapWord R (turn π c s) := by
    apply on_words
    intro w
    rw [mul_apply_eq_comp,map_word]
    exact pin_fixed R (by rw [turn_at,ite_eq_left hk])
  rw [spin_at,map_smul]
  exact congrArg (Silent.Tate.twist R π s • ·) (LinearMap.congr_fun he (x s))

lemma spin_grade [Fintype J] (π : Perm A) (c : J) (n : ℕ) (x : Chains A J R) :
    spin R π c (select n x) = select n (spin R π c x) := by
  funext u
  obtain ⟨s,rfl⟩ : ∃ s : Finset A, s.image π = u :=
    ⟨u.image π.symm,by simp [image_image,Function.comp_def]⟩
  rw [select_apply,spin_at,spin_at,select_apply,card_image_of_injective _ π.injective]
  split <;> simp

lemma spin_chain [Fintype J] (π : Perm A) (c : J) (v : J → R) (x : Chains A J R) :
    D v (spin R π c x) = spin R π c (D v x) := by
  refine Tensor.chain π (edge v) (fun s => mapWord R (turn π c s)) ?_ x
  intro s i hi z
  have he : edge v (π i) * mapWord R (turn π c (insert i s)) =
      mapWord R (turn π c s) * edge v i := by
    apply on_words
    intro w
    rw [mul_apply_eq_comp,mul_apply_eq_comp,map_word,edge_word,edge_word]
    simp only [Words.relation,map_sum,map_smul,map_word]
    apply sum_congr rfl
    intro a _
    exact congrArg (fun z => v a • Words.word R z)
      (turn_insert π c hi (insert i s) (fun k => mem_insert) w a)
  exact LinearMap.congr_fun he z

variable {d k : ℕ} (e : A ≃ Fin d ⊕ Fin k) (c : J)

def sign (R : Type) [CommRing R] (g : Rows d k) : R := ((Perm.sign g.1 : ℤ) : R)

def act (R : Type) [CommRing R] (e : A ≃ Fin d ⊕ Fin k) (c : J) (g : Rows d k) :
    Module.End R (Chains A J R) := sign R g • spin R (perm e g) c

lemma act_mul (g h : Rows d k) (x : Chains A J R) :
    act R e c g (act R e c h x) = act R e c (g*h) x := by
  simp only [act,sign,LinearMap.smul_apply,map_smul,smul_smul,spin_mul,perm_mul,Prod.fst_mul,
    Perm.sign_mul,Units.val_mul,Int.cast_mul]
  rw [mul_comm]

variable {K : Type} [Field K] [CharZero K]
open MvPolynomial

def avg (K : Type) [Field K] (e : A ≃ Fin d ⊕ Fin k) (c : J) :
    Module.End (MvPolynomial J K) (Chains A J (MvPolynomial J K)) :=
  C (σ := J) (Fintype.card (Rows d k) : K)⁻¹ • ∑ g, act (MvPolynomial J K) e c g

lemma avg_apply (x : Chains A J (MvPolynomial J K)) :
    avg K e c x = C (σ := J) (Fintype.card (Rows d k) : K)⁻¹ • ∑ g, act (MvPolynomial J K) e c g x := by
  rw [avg,LinearMap.smul_apply,LinearMap.sum_apply]

lemma fixed (g : Rows d k) (x : Chains A J (MvPolynomial J K)) :
    act _ e c g (avg K e c x) = avg K e c x := by
  rw [avg_apply,map_smul,map_sum]
  simp only [act_mul]
  exact congrArg (C (σ := J) (Fintype.card (Rows d k) : K)⁻¹ • ·) (Equiv.sum_comp (Equiv.mulLeft g) (fun h => act _ e c h x))

lemma avg_idem (x : Chains A J (MvPolynomial J K)) :
    avg K e c (avg K e c x) = avg K e c x := by
  have hn : (Fintype.card (Rows d k) : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [avg_apply]
  simp only [fixed,sum_const,card_univ,← Nat.cast_smul_eq_nsmul (MvPolynomial J K),
    smul_smul,← map_natCast (C (σ := J) (R := K)),← map_mul,inv_mul_cancel₀ hn,map_one,one_smul]

lemma avg_legal (x : Chains A J (MvPolynomial J K)) :
    Legal c (avg K e c x) := by
  intro s i hi
  rw [avg_apply,Pi.smul_apply,Finset.sum_apply,map_smul,map_sum]
  congr 1
  apply sum_congr rfl
  intro g _
  rw [act,LinearMap.smul_apply,Pi.smul_apply,map_smul,spin_legal _ c x s i hi]

lemma avg_grade [Fintype J] (n : ℕ) (x : Chains A J (MvPolynomial J K)) :
    avg K e c (select n x) = select n (avg K e c x) := by
  simp only [avg_apply,map_smul,map_sum,act,LinearMap.smul_apply,spin_grade]

lemma avg_chain [Fintype J] (x : Chains A J (MvPolynomial J K)) :
    D X (avg K e c x) = avg K e c (D X x) := by
  simp only [avg_apply,map_smul,map_sum,act,LinearMap.smul_apply,spin_chain]

end Fruit.Rank.Ordered
end
end

section
open Finset Equiv MvPolynomial Fruit.Word.Slots Fruit.Thin.Ordered
open scoped Classical
noncomputable section
namespace Fruit.Rank.Ordered

variable {A B K R : Type} [Fintype A] [LinearOrder A] [Fintype B] [CommRing R]
    {d k l : ℕ}

def slot (R : Type) [CommRing R] (s : Finset A) (w : A → Option B) :
    Chains A (Option B) R := Pi.single s (Words.word R w)

lemma slot_apply (s t : Finset A) (w : A → Option B) : slot R s w t =
    if t = s then Words.word R w else 0 := by
  simp [slot,Pi.single_apply]

lemma spin_slot (R : Type) [CommRing R] (π : Perm A) (s : Finset A) (w : A → Option B) :
    spin R π none (slot R s w) =
      Silent.Tate.twist R π s • slot R (Digits.send π s) (turn π none s w) := by
  funext t
  obtain ⟨u,rfl⟩ : ∃ u : Finset A, u.image π = t :=
    ⟨t.image π.symm,by simp [image_image,Function.comp_def]⟩
  rw [spin_at,slot_apply,Pi.smul_apply,slot_apply,Tensor.send_image]
  by_cases hu : u = s
  · subst u
    rw [ite_eq_left rfl,ite_eq_left rfl,map_word]
  have h : u.image π ≠ s.image π := by
    intro he
    apply hu
    ext i
    rw [← Tensor.send_image,← Tensor.send_image] at he
    rw [← Digits.mem_send π _ i,he,Digits.mem_send]
  rw [ite_eq_right h,ite_eq_right hu,map_zero,smul_zero,smul_zero]

def encoded (s : Finset A) (w : A → Option B) :
    Word.Slots.Relation A B s.card s.card where
  s := s
  letter := fill none s w
  v := 0
  size := rfl
  forced i hi := by simp [fill,hi]
  height := by simp

variable [Field K] [CharZero K] (e : A ≃ Fin d ⊕ Fin k)

def expand (K : Type) [Field K] (x : Word.Slots.Relation A B l l) :
    Chains A (Option B) (MvPolynomial (Option B) K) :=
  slot _ x.s x.letter

lemma from_flag (K : Type) [Field K] (s : Finset A) (w : A → Option B) (g : Rows d k) :
    act (MvPolynomial (Option B) K) e none g (slot _ s w) =
      C (σ := Option B) (char K g * Silent.Tate.twist K (perm e g) s) •
        expand K (Word.Slots.relabel (perm e g) (encoded s w)) := by
  rw [act,LinearMap.smul_apply,spin_slot,smul_smul,map_mul]
  simp only [sign,char,map_intCast,Silent.Tate.twist,map_prod,apply_ite C,map_neg,map_one]
  rfl

theorem high_slot (s : Finset A) (w : A → Option B) (h : d+1 < s.card) :
    avg K e none (slot (MvPolynomial (Option B) K) s w) = 0 := by
  let Q := relationAction K e B s.card s.card
  let F : (Word.Slots.Relation A B s.card s.card → K) →ₗ[K]
      Chains A (Option B) (MvPolynomial (Option B) K) :=
    (Pi.basisFun K _).constr K (expand K)
  have hf (x : Word.Slots.Relation A B s.card s.card) :
      F (Pi.single x 1) = expand K x := by
    have he := (Pi.basisFun K (Word.Slots.Relation A B s.card s.card)).constr_basis K (expand K) x
    simpa only [Pi.basisFun_apply] using he
  have hh (g : Rows d k) :
      F (Q.push g (Pi.single (encoded s w) 1)) =
        act (MvPolynomial (Option B) K) e none g (slot _ s w) := by
    rw [show Q = relationAction K e B s.card s.card from rfl,
      relation_single,map_smul,hf,from_flag e K]
    exact (IsScalarTower.algebraMap_smul (MvPolynomial (Option B) K)
      (char K g * Silent.Tate.twist K (perm e g) s) _).symm
  have he := congrArg F (LinearMap.congr_fun
    (relation_top K e B _ _ h) (Pi.single (encoded s w) 1))
  change F (Q.project (Pi.single (encoded s w) 1)) = F 0 at he
  rw [Q.project_apply,map_smul,map_sum,map_zero] at he
  simp only [hh] at he
  rw [avg_apply]
  exact (IsScalarTower.algebraMap_smul (MvPolynomial (Option B) K)
    (Fintype.card (Rows d k) : K)⁻¹ _).trans he

lemma above_bound (i : ℕ) (hi : d+1 < i)
    (x : Chains A (Option B) (MvPolynomial (Option B) K)) :
    select i (avg K e none x) = 0 := by
  rw [← avg_grade]
  let z := select i x
  have he : z = ∑ s, Pi.single s (z s) := by
    funext u
    simp [Finset.sum_apply,Pi.single_apply]
  change avg K e none z = 0
  rw [he,map_sum]
  apply sum_eq_zero
  intro s _
  by_cases hs : s.card = i
  · have hu : d+1 < s.card := hs.symm ▸ hi
    generalize z s = v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => rw [Pi.single_add,map_add,hv,hw,add_zero]
    | single w a =>
      have hh : (Pi.single s (Finsupp.single w a) : Chains A (Option B) (MvPolynomial (Option B) K)) = a • slot (MvPolynomial (Option B) K) s w := by
        funext t
        rw [Pi.single_apply,Pi.smul_apply,slot_apply]
        split
        · rw [Words.word,Finsupp.smul_single,smul_eq_mul,mul_one]
        · rw [smul_zero]
      rw [hh,map_smul,high_slot e s w hu,smul_zero]
  have hz : z s = 0 := ite_eq_right hs
  simp [hz]

def marking (K : Type) [Field K] [CharZero K] (e : A ≃ Fin d ⊕ Fin k)
    (B : Type) [Fintype B] :
    Mark A (X : Option B → MvPolynomial (Option B) K) none (d+1) where
  act := avg K e none
  idem := avg_idem e none
  legal := avg_legal e none
  grade := avg_grade e none
  chain := avg_chain e none
  stop := above_bound e

theorem projected_exact (hd : d < Fintype.card B) (i : ℕ)
    (x : Chains A (Option B) (MvPolynomial (Option B) K))
    (hp : avg K e none x = x) (hi : select i x = x) (hx : D X x = 0)
    (hw : Words.chart A X none (x ∅) = 0) :
    ∃ y : Chains A (Option B) (MvPolynomial (Option B) K),
      avg K e none y = y ∧ select (i+1) y = y ∧ D X y = x :=
  (marking K e B).resolved (by rw [Fintype.card_option]; omega) i x hp hi hx hw

/-

On the ground face the chosen section of the quotient need not
respect the group. The kernel of the chart is nevertheless stable.
Clear one common denominator before averaging and cancel it afterwards.
-/
theorem avg_ground (x : Chains A (Option B) (MvPolynomial (Option B) K))
    (hw : Words.chart A X none (x ∅) = 0) :
    Words.chart A X none (avg K e none x ∅) = 0 := by
  have hc : (X none : MvPolynomial (Option B) K) ≠ 0 := X_ne_zero _
  obtain ⟨y,hy⟩ := kill_ground X none none hc (select 0 x)
    (fun s hs => by simp [select_apply,hs]) (by simpa [select_apply] using hw)
  have h := LinearMap.mem_ker.mp (Words.chart_relations X none (bottom_mem X (avg K e none y)))
  rw [avg_chain,hy,map_smul,avg_grade,Pi.smul_apply,select_apply,card_empty,ite_eq_left rfl,
    map_smul] at h
  exact (smul_eq_zero.mp h).resolve_left (pow_ne_zero _ hc)

theorem avg_boundary (hd : d < Fintype.card B)
    (x : Chains A (Option B) (MvPolynomial (Option B) K)) (hx : D X x = 0)
    (hw : Words.chart A X none (x ∅) = 0) :
    ∃ y, D X y = avg K e none x := by
  let z := avg K e none x
  have hp : avg K e none z = z := avg_idem e none x
  have hz : D X z = 0 := by unfold z; rw [avg_chain,hx,map_zero]
  have he (i : ℕ) : ∃ y, D X y = select i z := by
    have h₁ : D X (select i z) = 0 := by
      cases i with
      | zero => exact select_zero X z
      | succ n => rw [select_step,hz,map_zero]
    have h₂ : Words.chart A X none (select i z ∅) = 0 := by
      rw [select_apply]
      split
      · exact avg_ground e x hw
      · rw [map_zero]
    obtain ⟨y,_,_,hy⟩ := projected_exact e hd i (select i z)
      (by rw [avg_grade,hp]) (select_twice i z) h₁ h₂
    exact ⟨y,hy⟩
  choose y hy using he
  refine ⟨∑ i ∈ range (Fintype.card A + 1), y i,?_⟩
  rw [map_sum]
  simp_rw [hy]
  funext s
  rw [Finset.sum_apply,sum_eq_single_of_mem s.card (mem_range.mpr
    (Nat.lt_succ_of_le (card_le_univ s)))]
  · exact ite_eq_left rfl
  · intro i _ hi
    exact ite_eq_right hi.symm

end Fruit.Rank.Ordered
end
end
end

/- RankFaces -/
section
section
open Finset Dwork Fruit.Fiber Fruit.Silent.Tate
open Fruit.Fiber.Koszul (parity)
open scoped Classical
noncomputable section
namespace Fruit.Rank.Facial

variable {p : ℕ} [Fact p.Prime] {A B E J : Type} [LinearOrder A] [Fintype A]

abbrev Total (p : ℕ) [Fact p.Prime] (A J : Type) := Faces p A (A → J) J

def extract (x : Faces p A E J) : Finset A → Coeffs p E J := fun s => get s x

lemma put_get (x : Faces p A E J) : ∑ s, put s (get s x) = x := by
  have h : (∑ s : Finset A, (put s).comp (get s)) =
      ContinuousLinearMap.id ℂ_[p] (Faces p A E J) := by
    apply ext_put
    intro t z
    rw [ContinuousLinearMap.sum_apply,sum_eq_single t]
    · rw [ContinuousLinearMap.comp_apply,get_put,ContinuousLinearMap.id_apply]
    · intro s _ hs
      rw [ContinuousLinearMap.comp_apply,get_put_ne hs,map_zero]
    · simp
  simpa only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply] using DFunLike.congr_fun h x

lemma ext {x y : Faces p A E J} (h : ∀ s : Finset A, get s x = get s y) : x = y := by
  exact (put_get x).symm.trans ((sum_congr rfl fun s _ => congrArg (put s) (h s)).trans (put_get y))

lemma get_signed (σ : Equiv.Perm A) (T : Finset A → Operator p E J)
    (s : Finset A) (x : Faces p A E J) :
    get (s.image σ) (Silent.Tate.signed σ T x) = twist ℂ_[p] σ s • T s (get s x) := by
  have h : (get (s.image σ)).comp (Silent.Tate.signed σ T) =
      twist ℂ_[p] σ s • (T s).comp (get s) := by
    apply ext_put
    intro t z
    rw [ContinuousLinearMap.comp_apply,signed_put,Tensor.send_image,map_smul,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply]
    by_cases ht : s = t
    · subst t
      rw [get_put,get_put]
    have hn : s.image σ ≠ t.image σ := fun he => ht (Finset.image_injective σ.injective he)
    rw [get_put_ne hn,get_put_ne ht,map_zero,smul_zero,smul_zero]
  exact DFunLike.congr_fun h x

lemma extract_signed (σ : Equiv.Perm A) (T : Finset A → Operator p E J)
    (x : Faces p A E J) :
    extract (Silent.Tate.signed σ T x) = Tensor.permute σ (fun s => (T s).toLinearMap) (extract x) := by
  funext u
  obtain ⟨s,rfl⟩ : ∃ s : Finset A, s.image σ = u :=
    ⟨u.image σ.symm,by simp [image_image,Function.comp_def]⟩
  rw [Tensor.permute_at]
  exact get_signed σ T s x

lemma get_sign (s : Finset A) (x : Faces p A E J) :
    get s (degreeSign x) = (-1 : ℂ_[p]) ^ s.card • get s x := by
  have h : (get s).comp degreeSign =
      (-1 : ℂ_[p]) ^ s.card • (get s : Faces p A E J →L[ℂ_[p]] Coeffs p E J) := by
    apply ext_put
    intro t z
    rw [ContinuousLinearMap.comp_apply,degreeSign_put,map_smul,ContinuousLinearMap.smul_apply]
    by_cases hs : s = t
    · subst t
      rfl
    rw [get_put_ne hs,smul_zero,smul_zero]
  exact DFunLike.congr_fun h x

variable [Fintype J]

/- The differential acts on the whole padded space. At an odd slot
it forgets the input letter and inserts the vector of variables. -/
def boundary (p : ℕ) [Fact p.Prime] (A J : Type) [LinearOrder A] [Fintype A] [Fintype J] :
    Operator p (Finset A × (A → J)) J :=
  ∑ s : Finset A, (put s).comp
    (∑ i : A, if i ∈ s then 0 else
      parity ℂ_[p] i s • (Shell.insertOp p i).comp (get (insert i s)))

lemma get_boundary (x : Total p A J) (s : Finset A) :
    get s (boundary p A J x) =
      ∑ i : A, if i ∈ s then 0 else
        parity ℂ_[p] i s • Shell.insertOp p i (get (insert i s) x) := by
  rw [boundary,ContinuousLinearMap.sum_apply,map_sum,sum_eq_single s]
  · rw [ContinuousLinearMap.comp_apply,get_put,ContinuousLinearMap.sum_apply]
    apply sum_congr rfl
    intro i _
    split
    · rw [ContinuousLinearMap.zero_apply]
    · rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply]
  · intro t _ ht
    rw [ContinuousLinearMap.comp_apply,get_put_ne ht.symm]
  · simp

theorem anti (x : Total p A J) :
    degreeSign (boundary p A J x) = -boundary p A J (degreeSign x) := by
  apply ext
  intro s
  rw [get_sign,get_boundary,map_neg,get_boundary,Finset.smul_sum,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  split
  · rw [smul_zero,neg_zero]
  · rename_i hi
    rw [get_sign,card_insert_of_notMem hi,pow_succ,mul_neg_one,neg_smul,map_neg,map_smul,
      smul_neg,neg_neg,smul_comm]

lemma boundary_ground (z : Shell.Space p A J) : boundary p A J (put ∅ z) = 0 := by
  apply ext
  intro s
  rw [get_boundary,map_zero]
  apply sum_eq_zero
  intro i _
  have hn : insert i s ≠ ∅ := by simp
  simp only [get_put_ne hn,map_zero,smul_zero,ite_self]

theorem ground_boundary (c : J) (x : Total p A J) :
    Shell.P p A c (get ∅ (boundary p A J x)) = 0 := by
  rw [get_boundary,map_sum]
  apply sum_eq_zero
  intro i _
  rw [ite_eq_right (notMem_empty _),map_smul,Shell.P_insert,smul_zero]

variable [Fintype B]

lemma extract_boundary (x : Total p A (Option B)) :
    extract (boundary p A _ x) =
      Tensor.diff (Tensor.complete p (fun _ : A => id)) (extract x) := by
  funext s
  rw [Tensor.component]
  change get s _ = _
  rw [get_boundary]
  apply sum_congr rfl
  intro i _
  rw [← rowBoundary_eq]
  rfl

theorem square (x : Total p A (Option B)) :
    boundary p A _ (boundary p A _ x) = 0 := by
  have h := LinearMap.congr_fun
    (Tensor.completed_square p (fun _ : A => @id (Option B))) (extract x)
  apply ext
  intro s
  change extract (boundary p A _ (boundary p A _ x)) s = _
  rw [extract_boundary,extract_boundary,map_zero]
  exact congrFun h s

variable {τ : Equiv.Perm (Option B)} {q : ℂ_[p]} {a : Option B → ℂ_[p]}
  {U : Operator p (Option B) (Option B)} {V : Operator p Unit (Option B)}

theorem chain (σ : Equiv.Perm A) (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1)
    (hu : Semilinear U τ q a) (hv : Semilinear V τ q a)
    (h : ∀ x, Tate.extend (Line.diagonal B (padicValSubring p)) (V x) =
      U (Tate.extend (Line.diagonal B (padicValSubring p)) x))
    (x : Total p A (Option B)) :
    boundary p A _ (assembled σ τ hq ha U ((relation none).pad V) x) =
      assembled σ τ hq ha U ((relation none).pad V) (boundary p A _ x) := by
  have hodd := Tensor.odd_semilinear (none : Option B) hv
  rw [Tensor.odd_pad] at hodd
  let T := fun s : Finset A => onRows U ((relation none).pad V) s
  have ht (s : Finset A) (i : A) : Semilinear (T s i) τ q a := by
    unfold T onRows
    split <;> assumption
  have hc : extract (boundary p A _ (assembled σ τ hq ha U ((relation none).pad V) x)) =
      extract (assembled σ τ hq ha U ((relation none).pad V) (boundary p A _ x)) := by
    unfold assembled
    rw [extract_boundary,extract_signed,extract_signed,extract_boundary]
    apply Tensor.chain
    intro s i hi y
    have he (z) : Tensor.oneEdge p B (T (insert i s) i z) = T s i (Tensor.oneEdge p B z) := by
      simp only [T,onRows,mem_insert_self,hi,ite_true,ite_false,← Tensor.odd_pad]
      exact Tensor.single_chain _ h z
    have ho (l : A) (hl : l ≠ i) : T s l = T (insert i s) l := by simp [T,onRows,hl]
    exact DFunLike.congr_fun
      (Tensor.common_chain σ τ hq ha _ _ i (ht _) (ht _) he ho) y
  exact ext fun s => congrFun hc s

end Fruit.Rank.Facial
end
end

section
open Finset Dwork Filter Fruit.Fiber Fruit.Silent.Tate Fruit.Thin.Ordered
open scoped Classical
noncomputable section
namespace Fruit.Rank.Facial

variable {p : ℕ} [Fact p.Prime] {A E J : Type} [LinearOrder A] [Fintype A] [Fintype J]

/- A sublevel of the *total* degree, including the relation slots. -/
def limitSet (E J : Type) [Finite E] [Finite J] (b : E → ℕ) (n : ℕ) :
    Finset (E × (J →₀ ℕ)) :=
  (show {z : E × (J →₀ ℕ) | b z.1 + z.2.degree ≤ n}.Finite from
    ((range (n+1)).finite_toSet.biUnion (fun k _ => Shell.finite_degree (E := E) (J := J) k)).subset
      (fun z hz => Set.mem_biUnion (show z.2.degree ∈ (range (n+1) : Finset ℕ) from
        mem_range.mpr (Nat.lt_succ_of_le (le_trans (Nat.le_add_left _ _) hz))) rfl)).toFinset

lemma limit_mem [Finite E] (b : E → ℕ) (n : ℕ) (e : E) (m : J →₀ ℕ) :
    (e,m) ∈ limitSet E J b n ↔ b e + m.degree ≤ n := by
  rw [limitSet,Set.Finite.mem_toFinset]
  rfl

def cutoff (A J : Type) [Fintype A] [Fintype J] (n : ℕ) :=
  limitSet (Finset A × (A → J)) J (fun z => z.1.card) n

theorem cutoff_top (A J : Type) [Fintype A] [Fintype J] :
    Tendsto (cutoff A J) atTop atTop := by
  apply tendsto_atTop.2
  intro t
  let h := fun z : (Finset A × (A → J)) × (J →₀ ℕ) => z.1.1.card + z.2.degree
  filter_upwards [eventually_ge_atTop (t.sup h)] with n hn
  rintro ⟨⟨s,e⟩,m⟩ hz
  rw [cutoff,limit_mem]
  exact le_trans (le_sup (f := h) hz) hn

def blockCut (p : ℕ) [Fact p.Prime] (n : ℕ) (s : Finset A) : Operator p (A → J) J :=
  truncProj (limitSet (A → J) J (fun _ => s.card) n)

lemma trunc_basis (t : Finset (E × (J →₀ ℕ))) (e : E) (m : J →₀ ℕ) :
    truncProj t (basis p e m) = if (e,m) ∈ t then basis p e m else 0 := by
  apply WeightedC0.ext
  rintro ⟨f,u⟩
  rw [truncProj_apply,basis_apply]
  by_cases h : f = e ∧ u = m
  · obtain ⟨rfl,rfl⟩ := h
    split <;> simp [basis_apply]
  by_cases ha : (f,u) ∈ t <;> by_cases hb : (e,m) ∈ t <;>
    simp [ha,hb,basis_apply,h]

lemma cut_basis (n : ℕ) (s : Finset A) (e : A → J) (m : J →₀ ℕ) :
    blockCut p n s (basis p e m) =
      if s.card + m.degree ≤ n then basis p e m else 0 := by
  simp only [blockCut,trunc_basis,limit_mem]

lemma get_cut (n : ℕ) (s : Finset A) (x : Total p A J) :
    get s (truncProj (cutoff A J n) x) = blockCut p n s (get s x) := by
  have h : (get s).comp (truncProj (cutoff A J n)) =
      (blockCut p n s).comp (get s) := by
    apply ext_basis
    rintro ⟨t,e⟩ m
    simp only [ContinuousLinearMap.comp_apply,trunc_basis,cutoff,limit_mem]
    rw [← put_basis]
    by_cases ht : s = t
    · subst t
      by_cases hm : s.card + m.degree ≤ n <;> simp [get_put,cut_basis,hm]
    split <;> simp only [get_put_ne ht,map_zero]
  exact DFunLike.congr_fun h x

lemma edge_cut (n : ℕ) {s : Finset A} {i : A} (hi : i ∉ s) (x : Shell.Space p A J) :
    Shell.insertOp p i (blockCut p n (insert i s) x) =
      blockCut p n s (Shell.insertOp p i x) := by
  have h : (Shell.insertOp p i).comp (blockCut p n (insert i s)) =
      (blockCut p n s).comp (Shell.insertOp p (J := J) i) := by
    apply ext_basis
    intro e m
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,cut_basis,
      card_insert_of_notMem hi,Shell.insert_basis,map_sum]
    have hh (j : J) :
        s.card + (m + Finsupp.single j 1).degree ≤ n ↔ s.card + 1 + m.degree ≤ n := by
      rw [map_add,Finsupp.degree_single]
      omega
    simp only [cut_basis,hh]
    split <;> simp [Shell.insert_basis]
  exact DFunLike.congr_fun h x

theorem boundary_cut (n : ℕ) (x : Total p A J) :
    boundary p A _ (truncProj (cutoff A J n) x) = truncProj (cutoff A J n) (boundary p A _ x) := by
  apply ext
  intro s
  rw [get_cut,get_boundary,get_boundary,map_sum]
  apply sum_congr rfl
  intro i _
  split
  · rw [map_zero]
  · rename_i hi
    rw [get_cut,map_smul,edge_cut n hi]

lemma project_cut (n : ℕ) (s : Finset A) (c : J) (x : Shell.Space p A J) :
    Shell.P p A c (blockCut p n s x) = blockCut p n s (Shell.P p A c x) := by
  have h : (Shell.P p A c).comp (blockCut p n s) = (blockCut p n s).comp (Shell.P p A c) := by
    apply ext_basis
    intro e m
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,cut_basis]
    apply WeightedC0.ext
    rintro ⟨f,u⟩
    rw [blockCut,truncProj_apply]
    by_cases hd : u.degree = m.degree
    · by_cases hm : s.card + m.degree ≤ n
      · rw [ite_eq_left hm,ite_eq_left (by rw [limit_mem,hd]; exact hm)]
      · rw [ite_eq_right hm,map_zero,ite_eq_right (by rw [limit_mem,hd]; exact hm)]
        rfl
    split <;> simp [Shell.P_degree c e m f u hd]
  exact DFunLike.congr_fun h x

lemma polynomial_cut (n : ℕ) (s : Finset A) (x : Shell.Space p A J) :
    ∃ y, Shell.evaluate p A J y = blockCut p n s x := by
  let t := limitSet (A → J) J (fun _ => s.card) n
  let z := blockCut p n s x
  let u : Words.Coeff A J ℂ_[p] := Finsupp.onFinset t z (by
    intro i hi
    by_contra hn
    apply hi
    change truncProj t x i = 0
    rw [truncProj_apply,ite_eq_right hn])
  refine ⟨Words.assemble A J ℂ_[p] u,?_⟩
  rw [Shell.evaluate,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  apply WeightedC0.ext
  intro i
  exact includeWord_coeff u i

end Fruit.Rank.Facial
end
end
end

/- RankZero -/
section
open Finset Dwork Fruit.Silent.Tate
open Fruit.Rank.Tate (Ball Travel wordWeight)
open Fruit.Fiber.Koszul (Cube)
open scoped Classical
noncomputable section
namespace Fruit.Rank.Tensor

variable {p : ℕ} [Fact p.Prime] {A B : Type} [Fintype B]
  {τ : Equiv.Perm (Option B)} {q : ℂ_[p]} {a : Option B → ℂ_[p]} {ρ : ℝ}

/- The even and odd parts of an actual zero-layer lift. The relation
row carries one extra unit of output degree. -/
structure Pair (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B]
    (τ : Equiv.Perm (Option B)) (q : ℂ_[p]) (a : Option B → ℂ_[p]) (ρ : ℝ) where
  even : Operator p (Option B) (Option B)
  rel : Operator p Unit (Option B)
  even_var : Semilinear even τ q a
  rel_var : Semilinear rel τ q a
  even_cost : Travel ρ Line.colDegree even
  rel_cost : Travel ρ Line.relDegree rel
  square : ∀ x, Tate.extend (Line.diagonal B (padicValSubring p)) (rel x) =
    even (Tate.extend (Line.diagonal B (padicValSubring p)) x)

def ofLift {b c : B → padicValSubring p} {hb : Line.Nodes b} {hc : Line.Nodes c}
    {h : 1 ≤ Fintype.card B}
    {F : Ball p (Line.Index B) →L[ℂ_[p]] Ball p (Line.Index B)}
    (M : Lift.Lifting (Lift.zeroLayer b hb h) (Lift.zeroLayer c hc h) τ q a ρ F) :
    Pair p B τ q a ρ :=
  ⟨M.base,M.upper,M.base_var,M.upper_var,M.base_cost,M.upper_cost,M.chain⟩

variable [LinearOrder A] [Fintype A] (σ : Equiv.Perm A) (S : A → Pair p B τ q a ρ)

def rows (s : Finset A) : EndRows p A B :=
  fun i => if i ∈ s then odd none (S i).rel else (S i).even

lemma rows_var (s : Finset A) (i : A) : Semilinear (rows S s i) τ q a := by
  by_cases h : i ∈ s
  · rw [rows,ite_eq_left h]
    exact odd_semilinear _ (S i).rel_var
  rw [rows,ite_eq_right h]
  exact (S i).even_var

lemma rows_edge (s : Finset A) (i : A) (hi : i ∉ s)
    (x : Coeffs p (Option B) (Option B)) :
    oneEdge p B (rows S (insert i s) i x) = rows S s i (oneEdge p B x) := by
  rw [rows,rows,ite_eq_left (mem_insert_self _ _),ite_eq_right hi]
  exact single_chain _ (S i).square x

lemma rows_other (s : Finset A) (i j : A) (hj : j ≠ i) :
    rows S s j = rows S (insert i s) j := by
  simp [rows,hj]

def offset (s : Finset A) (i : A) (_ : Option B) : ℕ :=
  if σ.symm i ∈ s then 1 else 0

lemma offset_sum (s : Finset A) (e : A → Option B) :
    Multi.totalShift (offset σ s) e = s.card := by
  unfold Multi.totalShift offset
  rw [← Equiv.sum_comp σ]
  simp

lemma rows_cost (hr : 0 ≤ ρ) (hu : ρ ≤ 1) (s : Finset A) (i : A) :
    Travel ρ (wordWeight (offset σ s (σ i))) (rows S s i) := by
  by_cases h : i ∈ s
  · have hh : Line.relDegree (B := B) =
        wordWeight (fun _ : Unit => 1) := by
      funext z
      exact Nat.add_comm _ _
    have hc := (S i).rel_cost
    rw [hh] at hc
    have he : offset (B := B) σ s (σ i) = fun _ => 1 := by
      funext j
      simp [offset,h]
    rw [he,rows,ite_eq_left h]
    exact odd_bound (none : Option B) hr hu hc
  · have hh : Line.colDegree (B := B) =
        wordWeight (fun _ : Option B => 0) := by
      funext z
      exact (zero_add _).symm
    have hc := (S i).even_cost
    rw [hh] at hc
    have he : offset (B := B) σ s (σ i) = fun _ => 0 := by
      funext j
      simp [offset,h]
    rw [he,rows,ite_eq_right h]
    exact hc

variable (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1)

def separate (s : Finset A) := independent σ τ hq ha (rows S s)
def together (s : Finset A) := common σ τ hq ha (rows S s)

theorem cost (hr : 0 ≤ ρ) (hu : ρ ≤ 1) (hp : ‖q‖ ≤ ρ) (s : Finset A) :
    Travel ρ (height s) (separate σ S hq ha s) ∧
    Travel ρ (height s) (together σ S hq ha s) := by
  have h := Multi.both_cost (B := fun _ => Option B) σ τ hr hu hp ha (offset σ s)
    (rows S s) (rows_cost σ S hr hu s)
  have hw (K : Type) :
      (wordWeight (J := K) (Multi.totalShift (offset (B := B) σ s))) = height s := by
    funext z
    rw [wordWeight,offset_sum,height,Nat.add_comm]
  rw [← hw (A × Option B),← hw (Option B)]
  exact h

abbrev Plane (p : ℕ) [Fact p.Prime] (A B K : Type) :=
  Cube A (Coeffs p (A → Option B) K)

theorem separate_chain (x : Plane p A B (A × Option B)) :
    diff (complete p Prod.mk)
        (permute σ (fun s => (separate σ S hq ha s).toLinearMap) x) =
      permute σ (fun s => (separate σ S hq ha s).toLinearMap)
        (diff (complete p Prod.mk) x) := by
  apply chain
  intro s i hi y
  exact DFunLike.congr_fun (independent_chain σ τ hq ha _ _
    i (rows_var S (insert i s)) (rows_var S s) (rows_edge S s i hi) (rows_other S s i)) y

theorem together_chain (x : Plane p A B (Option B)) :
    diff (complete p (fun _ : A => id))
        (permute σ (fun s => (together σ S hq ha s).toLinearMap) x) =
      permute σ (fun s => (together σ S hq ha s).toLinearMap)
        (diff (complete p (fun _ : A => id)) x) := by
  apply chain
  intro s i hi y
  exact DFunLike.congr_fun (common_chain σ τ hq ha _ _
    i (rows_var S (insert i s)) (rows_var S s) (rows_edge S s i hi) (rows_other S s i)) y

variable [DecidableEq B]

def ratio (τ : Equiv.Perm (Option B)) (q : ℂ_[p]) :=
  (1 - q • Equiv.Perm.permMatrix ℂ_[p] (Equiv.prodCongr σ τ)).det /
    (1 - q • τ.permMatrix ℂ_[p]).det

theorem layer_trace (hp : ‖q‖ < 1) (s : Finset A) :
    IsNuclear (separate σ S hp.le ha s) ∧ IsNuclear (together σ S hp.le ha s) ∧
      nuclearTrace (together σ S hp.le ha s) =
        ratio σ τ q * nuclearTrace (separate σ S hp.le ha s) := by
  have ht := product_trace (B := fun _ => Option B) σ τ
    (fun i e => rows S s i (basis p e 0)) hp ha
  exact ⟨ht.1,ht.2.1,ht.2.2.2.2⟩

/- Only a returned set of odd rows contributes a diagonal block.
The homological sign and the sign of reordering the odd rows both
enter the trace. -/
def signed {K : Type} (T : Finset A → Operator p (A → Option B) K) : ℂ_[p] :=
  ∑ s : Finset A, if s.image σ = s then
    (-1 : ℂ_[p]) ^ s.card * twist ℂ_[p] σ s * nuclearTrace (T s) else 0

lemma stable_image (s : Finset A) :
    s.image σ = s ↔ ∀ i, σ i ∈ s ↔ i ∈ s := by
  constructor
  · intro h i
    calc
      σ i ∈ s ↔ σ i ∈ s.image σ := by rw [h]
      _ ↔ _ := by simp
  · intro h
    ext i
    obtain ⟨j,rfl⟩ := σ.surjective i
    rw [h]
    simp

theorem signed_fixed {K : Type} (T : Finset A → Operator p (A → Option B) K) :
    signed σ T = ∑ s : Stable σ, (-1 : ℂ_[p]) ^ s.val.card * koszul σ s ℂ_[p] *
      nuclearTrace (T s.val) := by
  rw [signed,← sum_filter]
  rw [Finset.sum_subtype (p := fun s : Finset A => ∀ i, σ i ∈ s ↔ i ∈ s)
    _ (fun s => by rw [mem_filter, and_iff_right (mem_univ _),stable_image])]
  apply sum_congr rfl
  intro s _
  rw [koszul_twist]

lemma rows_const (M : Pair p B τ q a ρ) (s : Finset A) :
    rows (fun _ => M) s = onRows M.even ((relation none).pad M.rel) s := by
  funext i
  by_cases hi : i ∈ s <;> simp [rows,onRows,odd_pad,hi]

theorem signed_super (M : Pair p B τ q a ρ) :
    signed σ (together σ (fun _ => M) hq ha) =
      superTrace σ τ hq ha M.even ((relation none).pad M.rel) := by
  rw [signed_fixed,superTrace]
  simp only [together,rows_const]

theorem signed_trace (hp : ‖q‖ < 1) :
    signed σ (together σ S hp.le ha) = ratio σ τ q * signed σ (separate σ S hp.le ha) := by
  rw [signed,signed,mul_sum]
  apply sum_congr rfl
  intro s _
  split
  · rw [(layer_trace σ S ha hp s).2.2]
    ring
  · rw [mul_zero]

theorem character {G : Type} [Fintype G] (hp : ‖q‖ < 1)
    (act : G → Equiv.Perm A) (w : G → ℂ_[p]) :
    (∑ g, w g * signed (act g) (together (act g) S hp.le ha)) =
      ∑ g, w g * ratio (act g) τ q * signed (act g) (separate (act g) S hp.le ha) := by
  apply sum_congr rfl
  intro g _
  rw [signed_trace (act g) S ha hp, mul_assoc]

abbrev GroupRows (d k : ℕ) := Equiv.Perm (Fin d) × Equiv.Perm (Fin k)

def onRows {d k : ℕ} (e : A ≃ (Fin d ⊕ Fin k)) (g : GroupRows d k) : Equiv.Perm A :=
  (e.trans (Equiv.sumCongr g.1 g.2)).trans e.symm

def chi (p : ℕ) [Fact p.Prime] {d k : ℕ} (g : GroupRows d k) : ℂ_[p] :=
  ((Equiv.Perm.sign g.1 : ℤ) : ℂ_[p]) / Fintype.card (GroupRows d k)

theorem two_blocks {d k : ℕ} (e : A ≃ (Fin d ⊕ Fin k)) (hp : ‖q‖ < 1) :
    (∑ g : GroupRows d k, chi p g * signed (onRows e g) (together (onRows e g) S hp.le ha)) =
      ∑ g : GroupRows d k, chi p g * ratio (onRows e g) τ q *
        signed (onRows e g) (separate (onRows e g) S hp.le ha) :=
  character S ha hp (onRows e) (chi p)

end Fruit.Rank.Tensor
end
end
