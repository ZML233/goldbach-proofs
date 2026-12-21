import Conjectures.Cuts.Refuted2b46e117c8f7ef20b929a15.Unit03

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/TorsorFrame.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.Torsor
open LaurentPolynomial
open MvPolynomial (X aeval aeval_X eval₂Hom_C eval₂Hom_X)
variable {P : Type*} [CommRing P] [Algebra ℂ P]
variable (ρ : Degeneration.G →ₐ[ℂ] P)
structure Frame where
  a₀ : P
  d₀ : P
  b₀ : P
  c₀ : P
  ab : a₀*b₀=ρ Degeneration.x
  dc : d₀*c₀=ρ Degeneration.y
  db : d₀*b₀=ρ Degeneration.z
  det : a₀*c₀-d₀*b₀=1
variable (Q : Frame ρ)
abbrev L := LaurentPolynomial P
def cc : P →ₐ[ℂ] L (P := P) := IsScalarTower.toAlgHom ℂ P (L (P := P))
def base : Degeneration.G →ₐ[ℂ] L (P := P) := (cc (P := P)).comp ρ
omit [Algebra ℂ P] in
lemma mono_pair (r s : P) : C r*T (1:ℤ)*(C s*T (-1))=C (r*s) := by
  calc C r*T (1:ℤ)*(C s*T (-1)) = C (r*s)*(T (1:ℤ)*T (-1)) := by rw [map_mul]; ring
    _ = _ := by rw [← T_add]; norm_num

def frameEval : Determinant.Poly →ₐ[ℂ] L (P := P) :=
  aeval ![C Q.a₀*T 1,C Q.d₀*T 1,C Q.b₀*T (-1),C Q.c₀*T (-1),C (ρ Degeneration.u)]
lemma frameEval_relation : frameEval ρ Q Determinant.relation=0 := by
  simp only [frameEval,Determinant.relation,map_sub,map_mul,map_one,aeval_X,
    Matrix.cons_val,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [mono_pair,mul_comm (C Q.b₀*T (-1)),mono_pair,← map_sub,Q.det,map_one,sub_self]
def frameMap : Determinant.T →ₐ[ℂ] L (P := P) :=
  Ideal.Quotient.liftₐ _ (frameEval ρ Q) (by
    intro r hr
    obtain ⟨t,rfl⟩ := Ideal.mem_span_singleton.mp hr
    rw [map_mul,frameEval_relation,zero_mul])
@[simp] lemma frameMap_π (r : Determinant.Poly) : frameMap ρ Q (Determinant.π r)=frameEval ρ Q r :=
  Ideal.Quotient.lift_mk _ _ _
@[simp] lemma frameMap_a : frameMap ρ Q Determinant.a=C Q.a₀*T 1 := by simp [Determinant.a,frameEval]
@[simp] lemma frameMap_d : frameMap ρ Q Determinant.d=C Q.d₀*T 1 := by simp [Determinant.d,frameEval]
@[simp] lemma frameMap_b : frameMap ρ Q Determinant.b=C Q.b₀*T (-1) := by simp [Determinant.b,frameEval,Matrix.cons_val]
@[simp] lemma frameMap_c : frameMap ρ Q Determinant.c=C Q.c₀*T (-1) := by simp [Determinant.c,frameEval,Matrix.cons_val]
@[simp] lemma frameMap_u : frameMap ρ Q Determinant.u=C (ρ Degeneration.u) := by simp [Determinant.u,frameEval,Matrix.cons_val]
lemma frameMap_inclusion : (frameMap ρ Q).comp Bundle.inclusion = (base ρ).comp Degeneration.coefficientMap := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · change frameMap ρ Q (Bundle.inclusion Quadric.x)=base ρ (Degeneration.coefficientMap Quadric.x)
    rw [Bundle.inclusion_x,map_mul,frameMap_a,frameMap_b,mono_pair,Q.ab,Degeneration.coefficientMap_x]
    rfl
  · change frameMap ρ Q (Bundle.inclusion Quadric.y)=base ρ (Degeneration.coefficientMap Quadric.y)
    rw [Bundle.inclusion_y,map_mul,frameMap_d,frameMap_c,mono_pair,Q.dc,Degeneration.coefficientMap_y]
    rfl
  · change frameMap ρ Q (Bundle.inclusion Quadric.z)=base ρ (Degeneration.coefficientMap Quadric.z)
    rw [Bundle.inclusion_z,map_mul,frameMap_d,frameMap_b,mono_pair,Q.db,Degeneration.coefficientMap_z]
    rfl
  · change frameMap ρ Q (Bundle.inclusion Quadric.u)=base ρ (Degeneration.coefficientMap Quadric.u)
    rw [Bundle.inclusion_u,frameMap_u,Degeneration.coefficientMap_u]
    rfl
lemma frame_f : base ρ Degeneration.p^2*base ρ Degeneration.F =
    frameMap ρ Q Bundle.C₁*frameMap ρ Q Determinant.v := by
  have h := DFunLike.congr_fun (frameMap_inclusion ρ Q) Quadric.f
  simpa only [AlgHom.comp_apply,Bundle.inclusion_f,map_mul,Degeneration.coefficientMap_f,map_pow] using h.symm
lemma frame_g : base ρ Degeneration.p^2*base ρ Degeneration.J =
    frameMap ρ Q (Determinant.b^2)*frameMap ρ Q Determinant.v := by
  have h := DFunLike.congr_fun (frameMap_inclusion ρ Q) Quadric.g
  simpa only [AlgHom.comp_apply,Bundle.inclusion_g,map_mul,Degeneration.coefficientMap_g,map_pow] using h.symm

def vb : L (P := P) := frameMap ρ Q Bundle.α*base ρ Degeneration.F+frameMap ρ Q Bundle.β*base ρ Degeneration.J
lemma vb_equation : base ρ Degeneration.p^2*vb ρ Q=frameMap ρ Q Determinant.v := by
  have h := congrArg (frameMap ρ Q) Bundle.certificate
  simp only [map_add,map_mul,map_one] at h
  calc _ = frameMap ρ Q Bundle.α*(base ρ Degeneration.p^2*base ρ Degeneration.F)+
      frameMap ρ Q Bundle.β*(base ρ Degeneration.p^2*base ρ Degeneration.J) := by dsimp [vb]; ring
    _ = _ := by rw [frame_f,frame_g]; linear_combination frameMap ρ Q Determinant.v*h

def forwardEval : AffineModification.P Determinant.T →ₐ[ℂ] L (P := P) where
  __ := MvPolynomial.eval₂Hom (frameMap ρ Q).toRingHom ![base ρ Degeneration.p,vb ρ Q]
  commutes' r := by
    change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C (algebraMap ℂ Determinant.T r))=_
    rw [eval₂Hom_C]
    exact (frameMap ρ Q).commutes r
@[simp] lemma forwardEval_C (r : Determinant.T) : forwardEval ρ Q (MvPolynomial.C r)=frameMap ρ Q r := eval₂Hom_C _ _ _
@[simp] lemma forwardEval_X (i : Fin 2) : forwardEval ρ Q (X i)=![base ρ Degeneration.p,vb ρ Q] i := by
  change MvPolynomial.eval₂ _ _ (X i)=_
  exact MvPolynomial.eval₂_X _ _ _
lemma forwardEval_rel : forwardEval ρ Q (AffineModification.rel Determinant.T Determinant.v)=0 := by
  simp only [AffineModification.rel,map_sub,map_mul,map_pow,forwardEval_C,forwardEval_X,
    Matrix.cons_val_zero,Matrix.cons_val_one,vb_equation,sub_self]
def forward : Bundle.B →ₐ[ℂ] L (P := P) :=
  Ideal.Quotient.liftₐ _ (forwardEval ρ Q) (by
    intro r hr
    obtain ⟨t,rfl⟩ := Ideal.mem_span_singleton.mp hr
    rw [map_mul,forwardEval_rel,zero_mul])
@[simp] lemma forward_π (r : AffineModification.P Determinant.T) :
    forward ρ Q (AffineModification.π Determinant.T Determinant.v r)=forwardEval ρ Q r :=
  Ideal.Quotient.lift_mk _ _ _
@[simp] lemma forward_j (r : Determinant.T) : forward ρ Q (Bundle.j r)=frameMap ρ Q r :=
by
  change forward ρ Q (AffineModification.π Determinant.T Determinant.v (MvPolynomial.C r))=_
  rw [forward_π,forwardEval_C]
@[simp] lemma forward_τ : forward ρ Q Bundle.τ=base ρ Degeneration.p := by
  simp [Bundle.τ,AffineModification.τ]
@[simp] lemma forward_V : forward ρ Q Bundle.V=vb ρ Q := by
  simp [Bundle.V,AffineModification.V]
lemma base_p_ne_zero (hρ : Function.Injective ρ) : base ρ Degeneration.p ≠ 0 := by
  have hp : Degeneration.p ≠ 0 := Degeneration.p_regular.ne_zero
  change C (ρ Degeneration.p) ≠ 0
  intro hz
  have hn : ρ Degeneration.p ≠ 0 := by simpa only [map_zero] using hρ.ne hp
  apply hn
  have he := congrArg (fun z : L (P := P) => z.coeff 0) hz
  simpa [LaurentPolynomial.C_apply] using he
variable [IsDomain P]
lemma forward_pullback (hρ : Function.Injective ρ) : (forward ρ Q).comp Bundle.pullback=base ρ := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  change forward ρ Q (Bundle.pullback (Degeneration.π (X i)))=base ρ (Degeneration.π (X i))
  rw [Bundle.pullback_π]
  simp only [Bundle.eval,MvPolynomial.aeval_X,Bundle.values]
  fin_cases i
  · change forward ρ Q Bundle.τ=base ρ Degeneration.p
    exact forward_τ ρ Q
  · change forward ρ Q (Bundle.j (Bundle.inclusion Quadric.s))=base ρ Degeneration.s
    rw [forward_j]
    simpa only [AlgHom.comp_apply,Degeneration.coefficientMap_s] using DFunLike.congr_fun (frameMap_inclusion ρ Q) Quadric.s
  · change forward ρ Q (Bundle.j Determinant.u)=base ρ Degeneration.u
    rw [forward_j,frameMap_u]
    rfl
  · change forward ρ Q (Bundle.j Bundle.C₁*Bundle.V)=base ρ Degeneration.F
    rw [map_mul,forward_j,forward_V]
    apply mul_left_cancel₀ (pow_ne_zero 2 (base_p_ne_zero ρ hρ))
    calc _ = frameMap ρ Q Bundle.C₁*(base ρ Degeneration.p^2*vb ρ Q) := by ring
      _ = _ := by rw [vb_equation,← frame_f]
  · change forward ρ Q (Bundle.j (Determinant.b^2)*Bundle.V)=base ρ Degeneration.J
    rw [map_mul,forward_j,forward_V]
    apply mul_left_cancel₀ (pow_ne_zero 2 (base_p_ne_zero ρ hρ))
    calc _ = frameMap ρ Q (Determinant.b^2)*(base ρ Degeneration.p^2*vb ρ Q) := by ring
      _ = _ := by rw [vb_equation,← frame_g]
end ComplexCancellation.Torsor

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/ReesGrading.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.Rees
open MvPolynomial LaurentPolynomial
local instance instWeightedCompat {ι : Type*} {S : Type*} [CommSemiring S] (w : ι → ℤ) :
    GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule S w) :=
  MvPolynomial.weightedGradedAlgebra S w
def weight (i : Fin 6) : ℤ := if i=0 then 1 else if i=1 then -1 else if i=2 ∨ i=3 then 0 else 2
def sourcePieces (e : ℤ) := weightedHomogeneousSubmodule ℂ weight e
instance sourceGrading : GradedAlgebra sourcePieces := inferInstanceAs (GradedAlgebra (weightedHomogeneousSubmodule ℂ weight))
lemma xp_homogeneous : IsWeightedHomogeneous weight xp 0 := by
  have h₁ : IsWeightedHomogeneous weight ((X 2 : Poly)^2) 0 := by
    convert (isWeightedHomogeneous_X ℂ weight 2).pow 2 using 1; try simp only [map_ofNat]
    all_goals norm_num [weight,Fin.ext_iff]
  have h₂ : IsWeightedHomogeneous weight ((X 3 : Poly)^3) 0 := by
    convert (isWeightedHomogeneous_X ℂ weight 3).pow 3 using 1; try simp only [map_ofNat]
    all_goals norm_num [weight,Fin.ext_iff]
  have h₃ : IsWeightedHomogeneous weight ((X 1 : Poly)^2*X 4) 0 := by
    convert ((isWeightedHomogeneous_X ℂ weight 1).pow 2).mul (isWeightedHomogeneous_X ℂ weight 4) using 1; try simp only [map_ofNat]
    all_goals norm_num [weight,Fin.ext_iff]
  exact (h₁.add h₂).add h₃
lemma relation_homogeneous : relation ∈ sourcePieces 2 := by
  have h₁ : IsWeightedHomogeneous weight (xp^2*X 4) 2 := by
    convert (xp_homogeneous.pow 2).mul (isWeightedHomogeneous_X ℂ weight 4) using 1; try simp only [map_ofNat]
    all_goals norm_num [weight,Fin.ext_iff]
  have h₂ : IsWeightedHomogeneous weight (1+2*X 2*xp : Poly) 0 := by
    apply (isWeightedHomogeneous_one ℂ weight).add
    convert ((isWeightedHomogeneous_C weight (2:ℂ)).mul (isWeightedHomogeneous_X ℂ weight 2)).mul xp_homogeneous using 1 <;> try simp only [map_ofNat]
    all_goals norm_num [weight,Fin.ext_iff]
  have h₃ : IsWeightedHomogeneous weight ((1+2*X 2*xp)*X 5 : Poly) 2 := by
    convert h₂.mul (isWeightedHomogeneous_X ℂ weight 5) using 1; try simp only [map_ofNat]
    all_goals norm_num [weight,Fin.ext_iff]
  have h₄ : IsWeightedHomogeneous weight (X 1^2*X 5^2 : Poly) 2 := by
    convert ((isWeightedHomogeneous_X ℂ weight 1).pow 2).mul ((isWeightedHomogeneous_X ℂ weight 5).pow 2) using 1; try simp only [map_ofNat]
    all_goals norm_num [weight,Fin.ext_iff]
  have h₅ : IsWeightedHomogeneous weight (X 0^3*X 1*X 3 : Poly) 2 := by
    convert (((isWeightedHomogeneous_X ℂ weight 0).pow 3).mul (isWeightedHomogeneous_X ℂ weight 1)).mul (isWeightedHomogeneous_X ℂ weight 3) using 1; try simp only [map_ofNat]
    all_goals norm_num [weight,Fin.ext_iff]
  exact ((h₁.sub h₃).sub h₄).sub h₅
lemma kernel_homogeneous : (RingHom.ker π).IsHomogeneous sourcePieces := by
  change (RingHom.ker (Ideal.Quotient.mk (Ideal.span {relation}))).IsHomogeneous _
  rw [Ideal.mk_ker]
  apply Ideal.homogeneous_span
  intro r hr
  obtain rfl := Set.mem_singleton_iff.mp hr
  exact ⟨2,relation_homogeneous⟩
def pieces : ℤ → Submodule ℂ B := QuotientGrading.pieces sourcePieces π
instance grading : GradedAlgebra pieces := QuotientGrading.grading _ _ (Ideal.Quotient.mkₐ_surjective ℂ _) kernel_homogeneous
abbrev laurentPieces (e : ℤ) : Submodule ℂ L := (AddMonoidAlgebra.grade A e).restrictScalars ℂ
instance laurentGrading : GradedAlgebra laurentPieces := { (AddMonoidAlgebra.grade.gradedAlgebra (R := A) (ι := ℤ)) with }
lemma laurentMonomial_mem (r : A) (e : ℤ) : LaurentPolynomial.C r*T e ∈ laurentPieces e := by
  rw [← LaurentPolynomial.single_eq_C_mul_T]
  exact AddMonoidAlgebra.single_mem_grade e r
lemma embedding_graded (e : ℤ) (b : B) (hb : b ∈ pieces e) : embedding b ∈ laurentPieces e := by
  obtain ⟨p,hp,rfl⟩ := hb
  change embedding (π p) ∈ _
  rw [embedding_π]
  apply GradedMap.mvpolynomial (k := ℂ) (R := L) laurentPieces weight eval _ hp
  intro i
  fin_cases i <;> simp only [eval,aeval_X,values,weight]
  · simpa using laurentMonomial_mem 1 1
  · exact laurentMonomial_mem _ _
  · change c (aπ (X 1)) ∈ laurentPieces 0
    have h := laurentMonomial_mem (aπ (X 1)) 0
    rw [T_zero,mul_one] at h
    exact h
  · change c (aπ (X 2)) ∈ laurentPieces 0
    have h := laurentMonomial_mem (aπ (X 2)) 0
    rw [T_zero,mul_one] at h
    exact h
  · exact laurentMonomial_mem _ _
  · exact laurentMonomial_mem _ _
lemma red_graded (e : ℤ) (b : B) (hb : b ∈ pieces e) : red b ∈ Degeneration.pieces e := by
  obtain ⟨p,hp,rfl⟩ := hb
  change red (π p) ∈ _
  rw [red_π]
  apply GradedMap.mvpolynomial Degeneration.pieces weight redEval _ hp
  intro i
  fin_cases i <;> simp only [redEval,aeval_X,redValues,weight]
  · exact (Degeneration.pieces 1).zero_mem
  · exact Degeneration.X_mem 0
  · exact Degeneration.X_mem 1
  · exact Degeneration.X_mem 2
  · exact Degeneration.X_mem 3
  · exact Degeneration.X_mem 4
lemma red_monomial_mem (s : B) (r : A) (i : ℤ) (hs : embedding s=T i*c r) :
    red s ∈ Degeneration.pieces i := by
  apply red_graded
  apply GradedMap.reflect (k := ℂ) (R := B) (S := L) pieces laurentPieces embedding embedding_injective embedding_graded
  rw [hs,mul_comm (T i : L) (c r)]
  exact laurentMonomial_mem _ _
end ComplexCancellation.Rees

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/TorsorInverse.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.Torsor
open LaurentPolynomial
variable {P : Type*} [CommRing P] [Algebra ℂ P]
variable (ρ : Degeneration.G →ₐ[ℂ] P) (Q : Frame ρ)
abbrev KB := FractionRing Bundle.B
def ib : Bundle.B →ₐ[ℂ] KB := IsScalarTower.toAlgHom ℂ Bundle.B KB
def bc : Determinant.T →ₐ[ℂ] KB := ib.comp Bundle.j
variable (f : P →ₐ[ℂ] KB) (hf : f.comp ρ=ib.comp Bundle.pullback)
include hf
lemma compatibility (r : Quadric.R) : f (ρ (Degeneration.coefficientMap r))=bc (Bundle.inclusion r) := by
  rw [← AlgHom.comp_apply,hf]
  change ib (Bundle.pullback (Degeneration.coefficientMap r))=_
  change ib ((Bundle.pullback.comp Degeneration.coefficientMap) r)=_
  rw [Bundle.pullback_coefficientMap]
  rfl
lemma back_ab : f Q.a₀*f Q.b₀=bc Determinant.a*bc Determinant.b := by
  rw [← map_mul,Q.ab]
  simpa only [Degeneration.coefficientMap_x,Bundle.inclusion_x,map_mul] using compatibility ρ f hf Quadric.x
lemma back_dc : f Q.d₀*f Q.c₀=bc Determinant.d*bc Determinant.c := by
  rw [← map_mul,Q.dc]
  simpa only [Degeneration.coefficientMap_y,Bundle.inclusion_y,map_mul] using compatibility ρ f hf Quadric.y
lemma back_db : f Q.d₀*f Q.b₀=bc Determinant.d*bc Determinant.b := by
  rw [← map_mul,Q.db]
  simpa only [Degeneration.coefficientMap_z,Bundle.inclusion_z,map_mul] using compatibility ρ f hf Quadric.z
omit hf in
lemma bc_det : bc Determinant.a*bc Determinant.c-bc Determinant.b*bc Determinant.d=1 := by
  simpa only [map_mul,map_sub,map_one] using congrArg bc Determinant.determinant
lemma back_ac : f Q.a₀*f Q.c₀=bc Determinant.a*bc Determinant.c := by
  have he := congrArg f Q.det
  simp only [map_mul,map_sub,map_one] at he
  rw [back_db ρ Q f hf] at he
  linear_combination he-bc_det

def w : KB := f Q.c₀*bc Determinant.a-f Q.b₀*bc Determinant.d
def wi : KB := f Q.a₀*bc Determinant.c-f Q.d₀*bc Determinant.b
lemma back_a : f Q.a₀*w ρ Q f=bc Determinant.a := by
  dsimp [w]
  calc _ = (f Q.a₀*f Q.c₀)*bc Determinant.a-(f Q.a₀*f Q.b₀)*bc Determinant.d := by ring
    _ = _ := by rw [back_ac ρ Q f hf,back_ab ρ Q f hf]; linear_combination bc Determinant.a*bc_det
lemma back_d : f Q.d₀*w ρ Q f=bc Determinant.d := by
  dsimp [w]
  calc _ = (f Q.d₀*f Q.c₀)*bc Determinant.a-(f Q.d₀*f Q.b₀)*bc Determinant.d := by ring
    _ = _ := by rw [back_dc ρ Q f hf,back_db ρ Q f hf]; linear_combination bc Determinant.d*bc_det
lemma back_b : f Q.b₀*wi ρ Q f=bc Determinant.b := by
  dsimp [wi]
  calc _ = (f Q.a₀*f Q.b₀)*bc Determinant.c-(f Q.d₀*f Q.b₀)*bc Determinant.b := by ring
    _ = _ := by rw [back_ab ρ Q f hf,back_db ρ Q f hf]; linear_combination bc Determinant.b*bc_det
lemma back_c : f Q.c₀*wi ρ Q f=bc Determinant.c := by
  dsimp [wi]
  calc _ = (f Q.a₀*f Q.c₀)*bc Determinant.c-(f Q.d₀*f Q.c₀)*bc Determinant.b := by ring
    _ = _ := by rw [back_ac ρ Q f hf,back_dc ρ Q f hf]; linear_combination bc Determinant.c*bc_det
lemma w_wi : w ρ Q f*wi ρ Q f=1 := by
  calc _ = bc Determinant.a*(f Q.c₀*wi ρ Q f)-bc Determinant.d*(f Q.b₀*wi ρ Q f) := by dsimp [w]; ring
    _ = _ := by rw [back_c ρ Q f hf,back_b ρ Q f hf]; linear_combination bc_det
def W : KBˣ := ⟨w ρ Q f,wi ρ Q f,w_wi ρ Q f hf,by rw [mul_comm]; exact w_wi ρ Q f hf⟩
def backward : L (P := P) →ₐ[ℂ] KB where
  __ := LaurentPolynomial.eval₂ f.toRingHom (W ρ Q f hf)
  commutes' r := by
    change LaurentPolynomial.eval₂ f.toRingHom (W ρ Q f hf) (C (algebraMap ℂ P r))=_
    rw [LaurentPolynomial.eval₂_C]
    exact f.commutes r
@[simp] lemma backward_C (r : P) : backward ρ Q f hf (C r)=f r := LaurentPolynomial.eval₂_C _ _ _
@[simp] lemma backward_T_one : backward ρ Q f hf (T 1)=w ρ Q f := by
  change LaurentPolynomial.eval₂ f.toRingHom (W ρ Q f hf) (T 1)=_
  rw [LaurentPolynomial.eval₂_T]
  simp only [zpow_one,W,Units.val_mk]
@[simp] lemma backward_T_neg_one : backward ρ Q f hf (T (-1))=wi ρ Q f := by
  change LaurentPolynomial.eval₂ f.toRingHom (W ρ Q f hf) (T (-1))=_
  rw [LaurentPolynomial.eval₂_T]
  simp only [zpow_neg_one]
  rfl
lemma backward_frameMap : (backward ρ Q f hf).comp (frameMap ρ Q)=bc := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · change backward ρ Q f hf (frameMap ρ Q Determinant.a)=bc Determinant.a
    rw [frameMap_a,map_mul,backward_C,backward_T_one,back_a ρ Q f hf]
  · change backward ρ Q f hf (frameMap ρ Q Determinant.d)=bc Determinant.d
    rw [frameMap_d,map_mul,backward_C,backward_T_one,back_d ρ Q f hf]
  · change backward ρ Q f hf (frameMap ρ Q Determinant.b)=bc Determinant.b
    rw [frameMap_b,map_mul,backward_C,backward_T_neg_one,back_b ρ Q f hf]
  · change backward ρ Q f hf (frameMap ρ Q Determinant.c)=bc Determinant.c
    rw [frameMap_c,map_mul,backward_C,backward_T_neg_one,back_c ρ Q f hf]
  · change backward ρ Q f hf (frameMap ρ Q Determinant.u)=bc Determinant.u
    rw [frameMap_u,backward_C]
    simpa only [Degeneration.coefficientMap_u,Bundle.inclusion_u] using compatibility ρ f hf Quadric.u
lemma backward_forward_j (r : Determinant.T) : backward ρ Q f hf (forward ρ Q (Bundle.j r))=ib (Bundle.j r) := by
  rw [forward_j]
  exact DFunLike.congr_fun (backward_frameMap ρ Q f hf) r
lemma backward_forward_τ : backward ρ Q f hf (forward ρ Q Bundle.τ)=ib Bundle.τ := by
  rw [forward_τ]
  change backward ρ Q f hf (C (ρ Degeneration.p))=_
  rw [backward_C,← AlgHom.comp_apply,hf]
  change ib (Bundle.pullback (Degeneration.π (MvPolynomial.X 0)))=_
  rw [Bundle.pullback_π]
  congr 1
  exact MvPolynomial.aeval_X _ 0
lemma backward_forward_V : backward ρ Q f hf (forward ρ Q Bundle.V)=ib Bundle.V := by
  have hp : ib Bundle.τ ≠ 0 := by
    have hi : Function.Injective ib := IsFractionRing.injective Bundle.B KB
    simpa only [map_zero] using hi.ne Bundle.τ_ne_zero
  apply mul_left_cancel₀ (pow_ne_zero 2 hp)
  have he := congrArg (fun z => backward ρ Q f hf (forward ρ Q z)) Bundle.equation
  rw [map_mul,map_pow,map_mul,map_pow,backward_forward_τ,backward_forward_j] at he
  rw [he,← Bundle.equation,map_mul,map_pow]
lemma backward_forward : (backward ρ Q f hf).comp (forward ρ Q)=ib := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext'
  · ext r
    exact backward_forward_j ρ Q f hf r
  · intro i
    fin_cases i
    · exact backward_forward_τ ρ Q f hf
    · exact backward_forward_V ρ Q f hf
lemma forward_injective : Function.Injective (forward ρ Q) := by
  apply Function.Injective.of_comp (f := backward ρ Q f hf)
  rw [← AlgHom.coe_comp,backward_forward]
  exact IsFractionRing.injective Bundle.B KB
end ComplexCancellation.Torsor

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/PositiveInvariant.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.LND
variable {k R S : Type*} [Field k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
def conjugate (e : R ≃ₐ[k] S) (D : Derivation k S S) : Derivation k R R :=
  Derivation.mk' (e.symm.toLinearMap ∘ₗ D.toLinearMap ∘ₗ e.toLinearMap) (by
    intro r s
    change e.symm (D (e (r*s))) = r*e.symm (D (e s))+s*e.symm (D (e r))
    simp only [map_mul,Derivation.leibniz,smul_eq_mul,map_add,AlgEquiv.symm_apply_apply])
lemma conjugate_apply (e : R ≃ₐ[k] S) (D : Derivation k S S) (r : R) :
    conjugate e D r=e.symm (D (e r)) := rfl
lemma conjugate_iterate (e : R ≃ₐ[k] S) (D : Derivation k S S) (r : R) (n : ℕ) :
    (conjugate e D : R → R)^[n] r=e.symm ((D : S → S)^[n] (e r)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',ih,conjugate_apply,AlgEquiv.apply_symm_apply,Function.iterate_succ_apply']
lemma conjugate_ln (e : R ≃ₐ[k] S) (D : Derivation k S S) (hD : LocallyNilpotent D) :
    LocallyNilpotent (conjugate e D) := by
  intro r
  obtain ⟨n,hn⟩ := hD (e r)
  exact ⟨n,by rw [conjugate_iterate,hn,map_zero]⟩
lemma pderiv_ln {ι : Type*} (i : ι) : LocallyNilpotent (MvPolynomial.pderiv (R := k) i) := by
  classical
  apply mvPolynomial_locallyNilpotent
  intro j
  refine ⟨2,?_⟩
  simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,MvPolynomial.pderiv_X]
  by_cases hij : j=i
  · subst j; simp
  · simp [hij]
end ComplexCancellation.LND

namespace ComplexCancellation.Rees
open MvPolynomial LaurentPolynomial
lemma F_ne_zero : Degeneration.F ≠ 0 := by
  let f : Degeneration.P →ₐ[ℂ] ℂ := aeval (fun i => if i=3 then 1 else 0)
  have hf : f Degeneration.relation=0 := by
    norm_num [f,Degeneration.relation,Degeneration.xp,Fin.ext_iff]
  let g : Degeneration.G →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ _ f (by
    intro r hr
    obtain ⟨t,rfl⟩ := Ideal.mem_span_singleton.mp hr
    rw [map_mul,hf,zero_mul])
  have hg : g Degeneration.F=1 := by
    change f (X 3)=1
    norm_num [f]
  intro hz
  rw [hz,map_zero] at hg
  exact zero_ne_one hg

lemma coefficient_not_mem : c (aπ (X 3)) ∉ embedding.range := by
  rintro ⟨b,hb⟩
  change embedding b=c (aπ (X 3)) at hb
  have he : π (X 4)=q^2*b := by
    apply embedding_injective
    rw [map_mul,map_pow,embedding_q,T_pow,hb,embedding_π]
    simp only [eval,aeval_X,values,Matrix.cons_val]
    change c (aπ (X 3))*T 2=T 2*c (aπ (X 3))
    exact mul_comm (c (aπ (X 3))) (T 2 : L)
  have hr := congrArg red he
  simp only [map_mul,map_pow,red_q,zero_pow (by decide : 2 ≠ 0),zero_mul] at hr
  have hF : red (π (X 4))=Degeneration.F := by simp [redEval,redValues,Matrix.cons_val]
  exact F_ne_zero (hF.symm.trans hr)
lemma positive_clear (r : A) (hr : c r ∉ embedding.range) :
    ∃ (i : ℤ) (s : B), 0 < i ∧ red s ≠ 0 ∧ embedding s=T i*c r := by
  have hcr : c r ≠ 0 := by
    intro hz
    apply hr
    rw [hz]
    exact embedding.range.zero_mem
  obtain ⟨i,s,hs,he⟩ := clear_order (c r) hcr
  refine ⟨i,s,?_,hs,he⟩
  by_contra hn
  have hi : 0 ≤ -i := by omega
  apply hr
  use q^(-i).toNat*s
  change embedding (q^(-i).toNat*s)=c r
  rw [map_mul,map_pow,embedding_q,T_pow,Int.toNat_of_nonneg hi,mul_one,he,← mul_assoc,← T_add]
  simp
lemma polynomial_bad_coordinate (e : A ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ) :
    ∃ i : Fin 4, c (e.symm (X i)) ∉ embedding.range := by
  by_contra hn
  push Not at hn
  apply coefficient_not_mem
  rw [← e.symm_apply_apply (aπ (X 3))]
  generalize e (aπ (X 3))=r
  induction r using MvPolynomial.induction_on with
  | C z =>
    have he : c (e.symm (MvPolynomial.C z))=algebraMap ℂ L z := by
      rw [MvPolynomial.C_eq_algebraMap,AlgEquiv.commutes,c.commutes]
    rw [he]
    exact embedding.range.algebraMap_mem z
  | add r s hr hs => rw [map_add,map_add]; exact add_mem hr hs
  | mul_X r i hr => rw [map_mul,map_mul]; exact mul_mem hr (hn i)
lemma bad_invariant (e : A ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ) :
    ∃ (r : A) (D : Derivation ℂ A A), c r ∉ embedding.range ∧ LND.LocallyNilpotent D ∧ D ≠ 0 ∧ D r=0 := by
  classical
  obtain ⟨i,hi⟩ := polynomial_bad_coordinate e
  obtain ⟨j,hj⟩ : ∃ j : Fin 4, j ≠ i := exists_ne i
  let D := LND.conjugate e (MvPolynomial.pderiv j)
  refine ⟨e.symm (X i),D,hi,LND.conjugate_ln e _ (LND.pderiv_ln j),?_,?_⟩
  · intro hz
    have he := DFunLike.congr_fun hz (e.symm (X j))
    have ho : D (e.symm (X j))=1 := by simp [D,LND.conjugate_apply]
    rw [ho,Derivation.zero_apply] at he
    exact one_ne_zero he
  · simp [D,LND.conjugate_apply,MvPolynomial.pderiv_X,hj]
lemma positive_invariant_of_polynomial (e : A ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ) :
    ∃ (i : ℤ) (r : Degeneration.G) (D : Derivation ℂ Degeneration.G Degeneration.G),
      0 < i ∧ r ≠ 0 ∧ r ∈ Degeneration.pieces i ∧ LND.LocallyNilpotent D ∧ D ≠ 0 ∧ D r=0 := by
  obtain ⟨r,D,hr,hD,hDn,hDr⟩ := bad_invariant e
  obtain ⟨i,s,hi,hs,he⟩ := positive_clear r hr
  obtain ⟨E,hE,hEn,hEq,hEs⟩ := scaled_restriction D hD hDn r hDr i s he
  obtain ⟨D',hD',hDn',hDr'⟩ := primitive_reduction E hE hEn hEq s hEs
  exact ⟨i,red s,D',hi,hs,red_monomial_mem s r i he,hD',hDn',hDr'⟩
end ComplexCancellation.Rees

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/InvariantRestriction.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.InvariantRestriction
variable {k A B R : Type*} [Field k] [CharZero k] [CommRing A] [IsDomain A]
  [CommRing B] [CommRing R] [IsDomain R] [Algebra k A] [Algebra k B] [Algebra k R]
lemma stable_restrict (f : B →ₐ[k] R) (hf : Function.Injective f) (E : Derivation k R R)
    (hE : LND.LocallyNilpotent E) (hs : ∀ b, ∃ t, E (f b)=f t) :
    ∃ D : Derivation k B B, LND.LocallyNilpotent D ∧ ∀ b, E (f b)=f (D b) := by
  have he : ∀ b, ∃ t, E (f b)=1*f t := by simpa only [one_mul] using hs
  let D := FactorDerivation.derivation f hf E 1 one_ne_zero he
  have hspec (b : B) : E (f b)=f (D b) := by
    simpa only [one_mul] using FactorDerivation.apply_spec f hf E 1 one_ne_zero he b
  exact ⟨D,LND.cancel_factor_locallyNilpotent f hf E hE D one_ne_zero (by simpa only [one_mul] using hspec),hspec⟩
lemma exists_restriction [Algebra.FiniteType k B]
    (h : A →ₐ[k] B) (f : B →ₐ[k] R) (hf : Function.Injective f)
    (D : Derivation k A A) (E : Derivation k R R) (hE : LND.LocallyNilpotent E)
    (he : ∀ a, E (f (h a))=f (h (D a)))
    (hc : ∀ r, r ∈ RelativeClearing.subalgebra h f D) :
    ∃ c : A, ∃ E' : Derivation k B B, D c=0 ∧ c≠0 ∧ LND.LocallyNilpotent E' ∧
      ∀ b, f (E' b)=f (h c)*E (f b) := by
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := k) (A := B)
  obtain ⟨c,hDc,hcn,hgen⟩ := RelativeClearing.uniform h f D s E (fun _ => hc _)
  let E₀ := f (h c) • E
  have hE₀ : LND.LocallyNilpotent E₀ := LND.replica E hE _ (by rw [he,hDc,map_zero,map_zero])
  have hstable : ∀ b, ∃ t, E₀ (f b)=f t :=
    DerivationRange.stable_of_generators f E₀ (s : Set B) hs hgen
  obtain ⟨E',hE',hspec⟩ := stable_restrict f hf E₀ hE₀ hstable
  exact ⟨c,E',hDc,hcn,hE',fun b => (hspec b).symm⟩
end ComplexCancellation.InvariantRestriction

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/RationalSlice.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.RationalSlice
open DifferentialSlice FractionDerivation
variable {k R K : Type*} [Field k] [CharZero k] [CommRing R] [IsDomain R]
  [Algebra k R] [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
  [Algebra k K] [IsScalarTower k R K]

omit [IsDomain R] [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
  [Algebra k K] [IsScalarTower k R K] [CharZero k] in
lemma last_nonzero (D : Derivation k R R) {r : R} (hr : r ≠ 0)
    (h : ∃ m : ℕ, (D : R → R)^[m] r = 0) :
    ∃ n : ℕ, (D : R → R)^[n] r ≠ 0 ∧ D ((D : R → R)^[n] r) = 0 := by
  obtain ⟨m, hm⟩ := h
  induction m generalizing r with
  | zero => exact (hr hm).elim
  | succ m ih =>
    by_cases hdr : D r = 0
    · exact ⟨0, hr, hdr⟩
    · rw [Function.iterate_succ_apply] at hm
      obtain ⟨n, hn, hdn⟩ := ih hdr hm
      exact ⟨n+1, by simpa only [Function.iterate_succ_apply] using hn,
        by simpa only [Function.iterate_succ_apply] using hdn⟩

omit [CharZero k] [CharZero K] in
lemma exists_slice (D : Derivation k R R) (hD : LND.LocallyNilpotent D) (hne : D ≠ 0) :
    ∃ t : K, extend D t = 1 := by
  obtain ⟨r, hr⟩ : ∃ r : R, D r ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    ext r
    exact h r
  obtain ⟨n, hn, hdn⟩ := last_nonzero D hr (hD (D r))
  let s := (D : R → R)^[n] r
  have hs : D s ≠ 0 := by simpa only [s, ← Function.iterate_succ_apply',
    Function.iterate_succ_apply] using hn
  have hss : D (D s) = 0 := by simpa only [s, ← Function.iterate_succ_apply',
    Function.iterate_succ_apply] using hdn
  refine ⟨algebraMap R K s / algebraMap R K (D s), ?_⟩
  have hs' : algebraMap R K (D s) ≠ 0 := by simpa using (IsFractionRing.injective R K).ne hs
  rw [Derivation.leibniz_div]
  simp only [extend_algebraMap, hss, map_zero, smul_eq_mul]
  field_simp
  ring

omit [CharZero k] [CharZero K] in
lemma iterate_constant_mul (D : Derivation k K K) {c : K} (hc : D c = 0) (r : K) (n : ℕ) :
    (D : K → K)^[n] (c * r) = c * (D : K → K)^[n] r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.leibniz, hc,
      smul_zero, add_zero, smul_eq_mul, Function.iterate_succ_apply']

omit [CharZero k] [CharZero K] in
lemma constant_fraction (D : Derivation k R R) (hD : LND.LocallyNilpotent D)
    {c : K} (hc : extend D c = 0) :
    ∃ a b : R, D a = 0 ∧ D b = 0 ∧ b ≠ 0 ∧ algebraMap R K a / algebraMap R K b = c := by
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective R c
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  obtain ⟨n, hn, hdn⟩ := last_nonzero D hb0 (hD b)
  have hbK : algebraMap R K b ≠ 0 := by simpa using (IsFractionRing.injective R K).ne hb0
  have hz : c * algebraMap R K b = algebraMap R K a := by rw [← hab]; exact div_mul_cancel₀ _ hbK
  have he := congrArg (fun z : K => (extend D : K → K)^[n] z) hz
  rw [iterate_constant_mul _ hc, iterate_algebraMap, iterate_algebraMap] at he
  refine ⟨(D : R → R)^[n] a, (D : R → R)^[n] b, ?_, hdn, hn, ?_⟩
  · apply IsFractionRing.injective R K
    rw [map_zero, ← extend_algebraMap, ← he, Derivation.leibniz, hc,
      extend_algebraMap, hdn, map_zero, smul_zero, smul_zero, add_zero]
  · rw [← he, mul_div_cancel_right₀ _ (by simpa using (IsFractionRing.injective R K).ne hn)]

omit [CharZero k] [IsDomain R] in
lemma image_is_polynomial (D : Derivation k R R) (hD : LND.LocallyNilpotent D)
    {t : K} (ht : extend D t = 1) (r : R) :
    ∃ p : Polynomial (constants (extend (K := K) D)), Polynomial.aeval t p = algebraMap R K r := by
  apply nilpotent_is_polynomial _ ht
  obtain ⟨n, hn⟩ := hD r
  exact ⟨n, by rw [iterate_algebraMap, hn, map_zero]⟩

end ComplexCancellation.RationalSlice

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/PolynomialSlice.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.DifferentialSlice
variable {k K : Type*} [CommRing k] [Field K] [CharZero K] [Algebra k K]
def constantMap (D : Derivation k K K) : k →+* constants D where
  toFun a := ⟨algebraMap k K a,Derivation.map_algebraMap D a⟩
  map_zero' := by apply Subtype.ext; exact map_zero _
  map_one' := by apply Subtype.ext; exact map_one _
  map_add' a b := by apply Subtype.ext; exact map_add _ a b
  map_mul' a b := by apply Subtype.ext; exact map_mul _ a b
instance constantAlgebra (D : Derivation k K K) : Algebra k (constants D) := (constantMap D).toAlgebra
instance constantTower (D : Derivation k K K) : IsScalarTower k (constants D) K :=
  IsScalarTower.of_algebraMap_eq' rfl
end ComplexCancellation.DifferentialSlice

namespace ComplexCancellation.InvariantClearing
variable {k R S : Type*} [CommRing k] [CommRing R] [IsDomain R] [CommRing S]
  [Algebra k R] [Algebra k S]
def subalgebra (f : R →ₐ[k] S) (D : Derivation k R R) : Subalgebra k S :=
  { add_mem' := by
      rintro s t ⟨c,r,hc,hcn,hcr⟩ ⟨d,u,hd,hdn,hdu⟩
      refine ⟨c*d,d*r+c*u,?_,mul_ne_zero hcn hdn,?_⟩
      · rw [Derivation.leibniz,hc,hd,smul_zero,smul_zero,add_zero]
      · rw [map_mul,mul_add,map_add,map_mul,map_mul]
        calc f c*f d*s+f c*f d*t = f d*(f c*s)+f c*(f d*t) := by ring
          _ = _ := by rw [hcr,hdu]
    carrier := {s | ∃ c r : R, D c=0 ∧ c ≠ 0 ∧ f c*s=f r}
    algebraMap_mem' a := ⟨1,algebraMap k R a,D.map_one_eq_zero,one_ne_zero,by rw [map_one,one_mul,f.commutes]⟩
    mul_mem' := by
      rintro s t ⟨c,r,hc,hcn,hcr⟩ ⟨d,u,hd,hdn,hdu⟩
      refine ⟨c*d,r*u,?_,mul_ne_zero hcn hdn,?_⟩
      · rw [Derivation.leibniz,hc,hd,smul_zero,smul_zero,add_zero]
      · rw [map_mul,map_mul,show f c*f d*(s*t)=(f c*s)*(f d*t) by ring,hcr,hdu] }
lemma image_mem (f : R →ₐ[k] S) (D : Derivation k R R) (r : R) : f r ∈ subalgebra f D :=
  ⟨1,r,D.map_one_eq_zero,one_ne_zero,by rw [map_one,one_mul]⟩
end ComplexCancellation.InvariantClearing

namespace ComplexCancellation.PolynomialModel
open Polynomial DifferentialSlice FractionDerivation
variable {k R : Type*} [Field k] [CommRing R] [IsDomain R] [CharZero R] [Algebra k R]
abbrev K := FractionRing R
variable (D : Derivation k R R) (hD : LND.LocallyNilpotent D)
abbrev F := constants (extend (K := K (R := R)) D)
def ι : R →ₐ[k] K (R := R) := IsScalarTower.toAlgHom k R (K (R := R))
include hD in
omit [IsDomain R] [CharZero R] in
lemma local_slice (hn : D ≠ 0) : ∃ s : R, D s ≠ 0 ∧ D (D s)=0 := by
  obtain ⟨r,hr⟩ : ∃ r, D r ≠ 0 := by
    by_contra h
    push Not at h
    apply hn
    ext r
    exact h r
  obtain ⟨n,hn,hdn⟩ := RationalSlice.last_nonzero D hr (hD (D r))
  refine ⟨(D : R → R)^[n] r,?_,?_⟩
  · simpa only [← Function.iterate_succ_apply',Function.iterate_succ_apply] using hn
  · simpa only [← Function.iterate_succ_apply',Function.iterate_succ_apply] using hdn
variable {t : K (R := R)} (ht : extend D t=1)
def evaluation : Polynomial (F D) →ₐ[k] K (R := R) := (aeval t).restrictScalars k
include ht in
lemma evaluation_injective : Function.Injective (evaluation (D := D) (t := t)) := eval_injective _ ht
include hD ht in
lemma exists_model (r : R) : ∃ p : Polynomial (F D), evaluation (D := D) (t := t) p=ι (k := k) r :=
  RationalSlice.image_is_polynomial D hD ht r

def model : R →ₐ[k] Polynomial (F D) where
  toFun r := Classical.choose (exists_model D hD ht r)
  map_zero' := by
    apply evaluation_injective D ht
    rw [Classical.choose_spec (exists_model D hD ht 0),map_zero,map_zero]
  map_one' := by
    apply evaluation_injective D ht
    rw [Classical.choose_spec (exists_model D hD ht 1),map_one,map_one]
  map_add' r s := by
    apply evaluation_injective D ht
    rw [Classical.choose_spec (exists_model D hD ht (r+s)),map_add,map_add,
      Classical.choose_spec (exists_model D hD ht r),Classical.choose_spec (exists_model D hD ht s)]
  map_mul' r s := by
    apply evaluation_injective D ht
    rw [Classical.choose_spec (exists_model D hD ht (r*s)),map_mul,map_mul,
      Classical.choose_spec (exists_model D hD ht r),Classical.choose_spec (exists_model D hD ht s)]
  commutes' a := by
    apply evaluation_injective D ht
    rw [Classical.choose_spec (exists_model D hD ht (algebraMap k R a)),AlgHom.commutes,AlgHom.commutes]
lemma evaluation_model (r : R) : evaluation (D := D) (t := t) (model D hD ht r)=ι (k := k) r :=
  Classical.choose_spec (exists_model D hD ht r)
lemma model_injective : Function.Injective (model D hD ht) := by
  intro r s he
  have hi : Function.Injective (ι (k := k) (R := R)) := IsFractionRing.injective R (K (R := R))
  apply hi
  have h := congrArg (evaluation (D := D) (t := t)) he
  simpa only [evaluation_model] using h
lemma derivative_model (r : R) : (model D hD ht r).derivative=model D hD ht (D r) := by
  apply evaluation_injective D ht
  change aeval t (model D hD ht r).derivative = evaluation (D := D) (t := t) _
  rw [← derivative_eval _ ht]
  change extend D (evaluation (D := D) (t := t) (model D hD ht r)) = evaluation (D := D) (t := t) _
  rw [evaluation_model,evaluation_model]
  exact extend_algebraMap D r
lemma clear_constant (c : F D) : C c ∈ InvariantClearing.subalgebra (model D hD ht) D := by
  obtain ⟨a,b,ha,hb,hbn,hab⟩ := RationalSlice.constant_fraction D hD c.property
  refine ⟨b,a,hb,hbn,?_⟩
  apply evaluation_injective D ht
  rw [map_mul,evaluation_model,evaluation_model]
  simp only [evaluation,AlgHom.restrictScalars_apply,Polynomial.aeval_C]
  change ι (k := k) b*(c : K (R := R))=ι (k := k) a
  have hn : ι (k := k) b ≠ 0 := by
    have hi : Function.Injective (ι (k := k) (R := R)) := IsFractionRing.injective R (K (R := R))
    simpa only [map_zero] using hi.ne hbn
  change ι (k := k) a/ι (k := k) b=(c : K (R := R)) at hab
  rw [← hab,← mul_div_assoc,mul_div_cancel_left₀ _ hn]
lemma clear_X (s : R) (hs : D s ≠ 0) (he : D (D s)=0)
    (hsl : t=ι (k := k) s/ι (k := k) (D s)) :
    X ∈ InvariantClearing.subalgebra (model D hD ht) D := by
  refine ⟨D s,s,he,hs,?_⟩
  apply evaluation_injective D ht
  rw [map_mul,evaluation_model,evaluation_model]
  simp only [evaluation,AlgHom.restrictScalars_apply,Polynomial.aeval_X]

  rw [hsl,← mul_div_assoc]
  apply mul_div_cancel_left₀
  have hi : Function.Injective (ι (k := k) (R := R)) := IsFractionRing.injective R (K (R := R))
  simpa only [map_zero] using hi.ne hs
lemma clear_polynomial (s : R) (hs : D s ≠ 0) (he : D (D s)=0)
    (hsl : t=ι (k := k) s/ι (k := k) (D s)) (p : Polynomial (F D)) :
    p ∈ InvariantClearing.subalgebra (model D hD ht) D := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact add_mem hp hq
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    exact mul_mem (clear_constant D hD ht c) (pow_mem (clear_X D hD ht s hs he hsl) n)
end ComplexCancellation.PolynomialModel

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/TorsorClearing.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.Torsor
open LaurentPolynomial
variable {P : Type*} [CommRing P] [IsDomain P] [Algebra ℂ P]
variable (ρ : Degeneration.G →ₐ[ℂ] P) (Q : Frame ρ) (D : Derivation ℂ Degeneration.G Degeneration.G)
variable (hρ : Function.Injective ρ)
variable (hc : ∀ p, p ∈ InvariantClearing.subalgebra ρ D)
include hρ hc
lemma clear_C (p : P) : C p ∈ RelativeClearing.subalgebra Bundle.pullback (forward ρ Q) D := by
  obtain ⟨c,r,hc,hcn,hcr⟩ := hc p
  refine ⟨c,Bundle.pullback r,hc,hcn,?_⟩
  have h := DFunLike.congr_fun (forward_pullback ρ Q hρ) c
  have h' := DFunLike.congr_fun (forward_pullback ρ Q hρ) r
  change forward ρ Q (Bundle.pullback c)=C (ρ c) at h
  change forward ρ Q (Bundle.pullback r)=C (ρ r) at h'
  rw [h,h',← map_mul,hcr]
lemma clear_T_one : T 1 ∈ RelativeClearing.subalgebra Bundle.pullback (forward ρ Q) D := by
  have he : T 1=C Q.c₀*forward ρ Q (Bundle.j Determinant.a)-C Q.b₀*forward ρ Q (Bundle.j Determinant.d) := by
    rw [forward_j,forward_j,frameMap_a,frameMap_d]
    calc _ = C (Q.a₀*Q.c₀-Q.d₀*Q.b₀)*T 1 := by rw [Q.det,map_one,one_mul]
      _ = _ := by rw [map_sub,map_mul,map_mul]; ring
  rw [he]
  apply sub_mem
  · exact mul_mem (clear_C ρ Q D hρ hc _) (RelativeClearing.image_mem _ _ _ _)
  · exact mul_mem (clear_C ρ Q D hρ hc _) (RelativeClearing.image_mem _ _ _ _)
lemma clear_T_neg_one : T (-1) ∈ RelativeClearing.subalgebra Bundle.pullback (forward ρ Q) D := by
  have he : T (-1)=C Q.a₀*forward ρ Q (Bundle.j Determinant.c)-C Q.d₀*forward ρ Q (Bundle.j Determinant.b) := by
    rw [forward_j,forward_j,frameMap_c,frameMap_b]
    calc _ = C (Q.a₀*Q.c₀-Q.d₀*Q.b₀)*T (-1) := by rw [Q.det,map_one,one_mul]
      _ = _ := by rw [map_sub,map_mul,map_mul]; ring
  rw [he]
  apply sub_mem
  · exact mul_mem (clear_C ρ Q D hρ hc _) (RelativeClearing.image_mem _ _ _ _)
  · exact mul_mem (clear_C ρ Q D hρ hc _) (RelativeClearing.image_mem _ _ _ _)
lemma clear_T (n : ℤ) : T n ∈ RelativeClearing.subalgebra Bundle.pullback (forward ρ Q) D := by
  by_cases hn : 0 ≤ n
  · have he : T n=(T 1 : L (P := P))^n.toNat := by rw [T_pow,Int.toNat_of_nonneg hn,mul_one]
    rw [he]
    exact pow_mem (clear_T_one ρ Q D hρ hc) _
  · have he : T n=(T (-1) : L (P := P))^(-n).toNat := by rw [T_pow,Int.toNat_of_nonneg (by omega : 0 ≤ -n)]; congr 1; omega
    rw [he]
    exact pow_mem (clear_T_neg_one ρ Q D hρ hc) _
lemma clear_laurent (r : L (P := P)) : r ∈ RelativeClearing.subalgebra Bundle.pullback (forward ρ Q) D := by
  induction r using LaurentPolynomial.induction_on' with
  | add r s hr hs => exact add_mem hr hs
  | C_mul_T n p => exact mul_mem (clear_C ρ Q D hρ hc p) (clear_T ρ Q D hρ hc n)
end ComplexCancellation.Torsor

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/ReplicaLift.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.SliceDerivative
variable {k F : Type*} [Field k] [Field F] [Algebra k F]
def derivation : Derivation k (Polynomial F) (Polynomial F) :=
  Derivation.mk' ((Polynomial.derivative (R := F)).restrictScalars k) (by
    intro p q
    change (p*q).derivative=p*q.derivative+q*p.derivative
    rw [Polynomial.derivative_mul,mul_comm p.derivative q,add_comm])
lemma apply_eq (p : Polynomial F) : derivation (k := k) p=p.derivative := rfl
lemma locallyNilpotent : LND.LocallyNilpotent (derivation (k := k) (F := F)) := by
  intro p
  exact ⟨p.natDegree+1,Polynomial.iterate_derivative_eq_zero (by omega)⟩
end ComplexCancellation.SliceDerivative

namespace ComplexCancellation.Bundle
instance finiteType : Algebra.FiniteType ℂ B := by
  let : Algebra.FiniteType ℂ Determinant.T := Algebra.FiniteType.quotient ℂ _
  infer_instance
end ComplexCancellation.Bundle

namespace ComplexCancellation.Torsor
open LaurentPolynomial
variable {P : Type*} [CommRing P] [IsDomain P] [Algebra ℂ P]
variable (ρ : Degeneration.G →ₐ[ℂ] P) (Q : Frame ρ) (D : Derivation ℂ Degeneration.G Degeneration.G)
variable (hρ : Function.Injective ρ) (hc : ∀ p, p ∈ InvariantClearing.subalgebra ρ D)
variable (Dp : Derivation ℂ P P) (hDp : LND.LocallyNilpotent Dp) (hder : ∀ r, Dp (ρ r)=ρ (D r))
include hder in
omit [IsDomain P] in
lemma extension_base (r : Degeneration.G) : LaurentDerivation.extension Dp (base ρ r)=base ρ (D r) := by
  change LaurentDerivation.extension Dp (C (ρ r))=C (ρ (D r))
  rw [LaurentDerivation.extension_C,hder]
include hρ hc hDp hder
lemma invariant_replica (hf : Function.Injective (forward ρ Q)) :
    ∃ c : Degeneration.G, ∃ E : Derivation ℂ Bundle.B Bundle.B,
      D c=0 ∧ c≠0 ∧ LND.LocallyNilpotent E ∧
      ∀ b, forward ρ Q (E b)=base ρ c*LaurentDerivation.extension Dp (forward ρ Q b) := by
  have hbase (r : Degeneration.G) : forward ρ Q (Bundle.pullback r)=base ρ r :=
    DFunLike.congr_fun (forward_pullback ρ Q hρ) r
  obtain ⟨c,E,hDc,hcn,hE,hs⟩ := InvariantRestriction.exists_restriction Bundle.pullback (forward ρ Q) hf D
    (LaurentDerivation.extension Dp) (LaurentDerivation.locallyNilpotent Dp hDp)
    (fun r => by rw [hbase,hbase,extension_base ρ D Dp hder]) (clear_laurent ρ Q D hρ hc)
  exact ⟨c,E,hDc,hcn,hE,fun b => by rw [hs,hbase]⟩
end ComplexCancellation.Torsor

namespace ComplexCancellation.PolynomialTorsor
open PolynomialModel
instance : CharZero Degeneration.G := Algebra.charZero_of_charZero ℂ Degeneration.G
variable (D : Derivation ℂ Degeneration.G Degeneration.G) (hD : LND.LocallyNilpotent D)
abbrev K := FractionRing Degeneration.G
abbrev P := Polynomial (PolynomialModel.F D)
variable {t : K} (ht : FractionDerivation.extend D t=1)
noncomputable def ρ : Degeneration.G →ₐ[ℂ] P D := model D hD ht
lemma ρ_injective : Function.Injective (ρ D hD ht) := model_injective D hD ht
lemma exists_frame : Nonempty (Torsor.Frame (ρ D hD ht)) := by
  have h := congrArg (ρ D hD ht) Degeneration.equation
  simp only [map_mul,map_add,map_one] at h
  obtain ⟨a,d,b,c,hab,hdc,hdb,hdet⟩ := BezoutFrame.exists_frame _ _ _ h
  exact ⟨⟨a,d,b,c,hab,hdc,hdb,hdet⟩⟩
def toField : K →ₐ[ℂ] Torsor.KB :=
  IsFractionRing.liftAlgHom (g := Torsor.ib.comp Bundle.pullback)
    ((IsFractionRing.injective Bundle.B Torsor.KB).comp Bundle.pullback_injective)
def inverseCoefficient : P D →ₐ[ℂ] Torsor.KB := (toField).comp (PolynomialModel.evaluation (D := D) (t := t))
lemma inverseCoefficient_comp : (inverseCoefficient (D := D) (t := t)).comp (ρ D hD ht)=Torsor.ib.comp Bundle.pullback := by
  ext r
  change toField (PolynomialModel.evaluation (D := D) (t := t) (model D hD ht r))=_
  rw [evaluation_model]
  exact IsFractionRing.lift_algebraMap
    (g := (Torsor.ib.comp Bundle.pullback).toRingHom)
    ((IsFractionRing.injective Bundle.B Torsor.KB).comp Bundle.pullback_injective) r
lemma forward_injective (Q : Torsor.Frame (ρ D hD ht)) : Function.Injective (Torsor.forward (ρ D hD ht) Q) :=
  Torsor.forward_injective _ Q (inverseCoefficient (D := D) (t := t)) (inverseCoefficient_comp D hD ht)
end ComplexCancellation.PolynomialTorsor

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/BundleGrading.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.Bundle
open Determinant
lemma fiberEuler_j (r : T) : fiberEuler (j r)=j (Euler r) := AffineModification.euler_coefficient _ _ _ r
lemma fiberEuler_τ : fiberEuler τ=0 := AffineModification.euler_τ _ _ _
lemma fiberEuler_V : fiberEuler V=2*V := AffineModification.euler_V _ _ _
lemma j_mem (r : T) : j r ∈ valuationPieces 0 := AffineModification.coefficient_mem T v r
lemma τ_mem : τ ∈ valuationPieces (-1) := AffineModification.τ_mem T v
lemma V_mem : V ∈ valuationPieces 2 := AffineModification.V_mem T v
lemma fiberEuler_homogeneous (i : ℤ) (r : B) (hr : r ∈ valuationPieces i) :
    fiberEuler r ∈ valuationPieces i := by
  have he : fiberEuler=GradedLND.component valuationPieces fiberEuler 0 := by
    apply sub_eq_zero.mp
    apply AffineModification.derivation_zero_of_generators v
    · intro a
      change fiberEuler (j a)-GradedLND.component valuationPieces fiberEuler 0 (j a)=0
      rw [GradedLND.component_of_mem valuationPieces fiberEuler 0 (j_mem a),add_zero,
        fiberEuler_j,GradedLND.proj_of_mem valuationPieces (j_mem _),sub_self]
    · change fiberEuler τ-GradedLND.component valuationPieces fiberEuler 0 τ=0
      rw [GradedLND.component_of_mem valuationPieces fiberEuler 0 τ_mem,fiberEuler_τ,map_zero,sub_self]
    · change fiberEuler V-GradedLND.component valuationPieces fiberEuler 0 V=0
      rw [GradedLND.component_of_mem valuationPieces fiberEuler 0 V_mem,add_zero,fiberEuler_V]
      have hm : 2*V ∈ valuationPieces 2 := by simpa only [two_mul] using add_mem V_mem V_mem
      rw [GradedLND.proj_of_mem valuationPieces hm,sub_self]
  rw [he]
  simpa only [add_zero] using GradedLND.component_homogeneous valuationPieces fiberEuler 0 hr
lemma pullback_graded (i : ℤ) (r : Degeneration.G) (hr : r ∈ Degeneration.pieces i) :
    pullback r ∈ valuationPieces i := by
  obtain ⟨p,hp,rfl⟩ := hr
  change pullback (Degeneration.π p) ∈ valuationPieces i
  rw [pullback_π]
  apply GradedMap.mvpolynomial valuationPieces Degeneration.weight eval _ hp
  intro z
  fin_cases z
  · change eval (MvPolynomial.X 0) ∈ valuationPieces (-1)
    simpa only [eval,MvPolynomial.aeval_X,values,Matrix.cons_val_zero] using τ_mem
  · change eval (MvPolynomial.X 1) ∈ valuationPieces 0
    simpa only [eval,MvPolynomial.aeval_X,values,Matrix.cons_val_one,Matrix.cons_val_zero] using j_mem (inclusion Quadric.s)
  · change eval (MvPolynomial.X 2) ∈ valuationPieces 0
    simpa only [eval,MvPolynomial.aeval_X,values,Matrix.cons_val] using j_mem Determinant.u
  · change eval (MvPolynomial.X 3) ∈ valuationPieces 2
    have h := SetLike.mul_mem_graded (j_mem C₁) V_mem
    simpa only [zero_add,eval,MvPolynomial.aeval_X,values,Matrix.cons_val] using h
  · change eval (MvPolynomial.X 4) ∈ valuationPieces 2
    have h := SetLike.mul_mem_graded (j_mem (b^2)) V_mem
    simpa only [zero_add,eval,MvPolynomial.aeval_X,values,Matrix.cons_val] using h
end ComplexCancellation.Bundle

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/TorsorEuler.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.Torsor
open LaurentPolynomial
variable {P : Type*} [CommRing P] [Algebra ℂ P]
variable (ρ : Degeneration.G →ₐ[ℂ] P) (Q : Frame ρ)
lemma frameMap_intertwining (r : Determinant.T) :
    LaurentEuler.derivation (k := ℂ) (frameMap ρ Q r)=frameMap ρ Q (Determinant.Euler r) := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (Ideal.span {Determinant.relation}) r
  apply DerivationIntertwining.mvPolynomial (frameMap ρ Q) Determinant.Euler LaurentEuler.derivation Determinant.π p
  intro i
  fin_cases i
  · change LaurentEuler.derivation (k := ℂ) (frameMap ρ Q Determinant.a)=frameMap ρ Q (Determinant.Euler Determinant.a)
    rw [Determinant.Euler_a,frameMap_a,LaurentEuler.monomial,one_zsmul]
  · change LaurentEuler.derivation (k := ℂ) (frameMap ρ Q Determinant.d)=frameMap ρ Q (Determinant.Euler Determinant.d)
    rw [Determinant.Euler_d,frameMap_d,LaurentEuler.monomial,one_zsmul]
  · change LaurentEuler.derivation (k := ℂ) (frameMap ρ Q Determinant.b)=frameMap ρ Q (Determinant.Euler Determinant.b)
    rw [Determinant.Euler_b,map_neg,frameMap_b,LaurentEuler.monomial,neg_one_zsmul]
  · change LaurentEuler.derivation (k := ℂ) (frameMap ρ Q Determinant.c)=frameMap ρ Q (Determinant.Euler Determinant.c)
    rw [Determinant.Euler_c,map_neg,frameMap_c,LaurentEuler.monomial,neg_one_zsmul]
  · change LaurentEuler.derivation (k := ℂ) (frameMap ρ Q Determinant.u)=frameMap ρ Q (Determinant.Euler Determinant.u)
    rw [Determinant.Euler_u,map_zero,frameMap_u,LaurentEuler.coefficient]
lemma forwardEuler_τ : LaurentEuler.derivation (k := ℂ) (forward ρ Q Bundle.τ)=0 := by
  rw [forward_τ]
  exact LaurentEuler.coefficient _
lemma forwardEuler_j (r : Determinant.T) :
    LaurentEuler.derivation (k := ℂ) (forward ρ Q (Bundle.j r))=forward ρ Q (Bundle.fiberEuler (Bundle.j r)) := by
  change _=forward ρ Q (AffineModification.euler _ _ _ (AffineModification.coefficientHom (k := ℂ) _ r))
  rw [AffineModification.euler_coefficient,forward_j,frameMap_intertwining]
  exact (forward_j ρ Q (Determinant.Euler r)).symm
variable [IsDomain P]
lemma forwardEuler_V (hρ : Function.Injective ρ) :
    LaurentEuler.derivation (k := ℂ) (forward ρ Q Bundle.V)=2*forward ρ Q Bundle.V := by
  have hτ : forward ρ Q Bundle.τ≠0 := by rw [forward_τ]; exact base_p_ne_zero ρ hρ
  apply mul_left_cancel₀ (pow_ne_zero 2 hτ)
  have he := congrArg (LaurentEuler.derivation (k := ℂ) : L (P := P) → L (P := P))
    (congrArg (forward ρ Q) Bundle.equation)
  rw [map_mul,map_pow,Derivation.leibniz,Derivation.leibniz_pow,forwardEuler_τ,
    smul_zero,smul_zero,smul_zero,add_zero,smul_eq_mul,forward_j,frameMap_intertwining,
    Determinant.Euler_v,map_mul,map_ofNat] at he
  rw [he,← forward_j,← Bundle.equation,map_mul,map_pow]
  ring
lemma forward_intertwining (hρ : Function.Injective ρ) (r : Bundle.B) :
    LaurentEuler.derivation (k := ℂ) (forward ρ Q r)=forward ρ Q (Bundle.fiberEuler r) := by
  change r ∈ DerivationIntertwining.subalgebra (forward ρ Q) Bundle.fiberEuler LaurentEuler.derivation
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective Determinant.T (Ideal.span {AffineModification.rel Determinant.T Determinant.v}) r
  change AffineModification.π Determinant.T Determinant.v p ∈ _
  induction p using MvPolynomial.induction_on with
  | C a => exact forwardEuler_j ρ Q a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    apply mul_mem hp
    fin_cases i
    · change LaurentEuler.derivation (k := ℂ) (forward ρ Q Bundle.τ)=forward ρ Q (Bundle.fiberEuler Bundle.τ)
      rw [forwardEuler_τ]
      change 0=forward ρ Q (AffineModification.euler _ _ _ (AffineModification.τ _ _))
      rw [AffineModification.euler_τ,map_zero]
    · change LaurentEuler.derivation (k := ℂ) (forward ρ Q Bundle.V)=forward ρ Q (Bundle.fiberEuler Bundle.V)
      rw [forwardEuler_V ρ Q hρ]
      change _=forward ρ Q (AffineModification.euler _ _ _ (AffineModification.V _ _))
      rw [AffineModification.euler_V,map_mul,map_ofNat]
      rfl
lemma replica_commute (hρ : Function.Injective ρ) (hf : Function.Injective (forward ρ Q))
    (Dp : Derivation ℂ P P) (E : Derivation ℂ Bundle.B Bundle.B) (c : Degeneration.G)
    (hs : ∀ b, forward ρ Q (E b)=base ρ c*LaurentDerivation.extension Dp (forward ρ Q b))
    (b : Bundle.B) : Bundle.fiberEuler (E b)=E (Bundle.fiberEuler b) := by
  apply hf
  rw [← forward_intertwining ρ Q hρ,hs,hs,← forward_intertwining ρ Q hρ]
  exact LaurentEuler.commute_replica Dp (ρ c) (forward ρ Q b)
end ComplexCancellation.Torsor

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/EquivariantLift.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation.PolynomialTorsor
open PolynomialModel
lemma exists_equivariant_lift (D : Derivation ℂ Degeneration.G Degeneration.G)
    (hD : LND.LocallyNilpotent D) (hDn : D ≠ 0) :
    ∃ (c : Degeneration.G) (E : Derivation ℂ Bundle.B Bundle.B),
      c ≠ 0 ∧ LND.LocallyNilpotent E ∧ E ≠ 0 ∧
      (∀ r, E (Bundle.pullback r)=Bundle.pullback (c*D r)) ∧
      ∀ b, Bundle.fiberEuler (E b)=E (Bundle.fiberEuler b) := by
  obtain ⟨s,hs,hss⟩ := local_slice D hD hDn
  let t : K := ι (k := ℂ) s/ι (k := ℂ) (D s)
  have hi : Function.Injective (ι (k := ℂ) (R := Degeneration.G)) :=
    IsFractionRing.injective Degeneration.G K
  have hsn : ι (k := ℂ) (D s) ≠ 0 := by simpa only [map_zero] using hi.ne hs
  have ht : FractionDerivation.extend D t=1 := by
    change FractionDerivation.extend D (algebraMap Degeneration.G K s/algebraMap Degeneration.G K (D s))=1
    rw [Derivation.leibniz_div_const _ _ _ (by rw [FractionDerivation.extend_algebraMap,hss,map_zero]),
      FractionDerivation.extend_algebraMap,smul_eq_mul]
    exact inv_mul_cancel₀ hsn
  let φ := ρ D hD ht
  have hφ : Function.Injective φ := ρ_injective D hD ht
  obtain ⟨Q⟩ := exists_frame D hD ht
  have hf : Function.Injective (Torsor.forward φ Q) := forward_injective D hD ht Q
  let Dp : Derivation ℂ (P D) (P D) := SliceDerivative.derivation
  have hDp : LND.LocallyNilpotent Dp := SliceDerivative.locallyNilpotent
  have hder (r : Degeneration.G) : Dp (φ r)=φ (D r) := derivative_model D hD ht r
  have hc (p : P D) : p ∈ InvariantClearing.subalgebra φ D :=
    clear_polynomial D hD ht s hs hss rfl p
  obtain ⟨c,E,hDc,hcn,hE,hsE⟩ := Torsor.invariant_replica φ Q D hφ hc Dp hDp hder hf
  have hbase (r : Degeneration.G) : Torsor.forward φ Q (Bundle.pullback r)=Torsor.base φ r :=
    DFunLike.congr_fun (Torsor.forward_pullback φ Q hφ) r
  have he (r : Degeneration.G) : E (Bundle.pullback r)=Bundle.pullback (c*D r) := by
    apply hf
    rw [hsE,hbase,Torsor.extension_base φ D Dp hder,hbase,map_mul]
  have hEn : E ≠ 0 := by
    intro hz
    apply hDn
    ext r
    have h := he r
    rw [hz,Derivation.zero_apply] at h
    have hz' : c*D r=0 := Bundle.pullback_injective (by simpa only [map_zero] using h.symm)
    exact (mul_eq_zero.mp hz').resolve_left hcn
  exact ⟨c,E,hcn,hE,hEn,he,Torsor.replica_commute φ Q hφ hf Dp E c hsE⟩
end ComplexCancellation.PolynomialTorsor

end

end OAI

/- Adapted from OpenAI openai/math at d8a83e95f2784780115951f4e26343f0de305676
   OAI/Algebra/AffineCancellation/Main.lean. Apache-2.0.
   Modified imports and compatibility declarations for version 4.36.0. -/

namespace OAI

noncomputable section

namespace ComplexCancellation
/-- The hypersurface algebra is not a polynomial algebra over ℂ. -/
theorem nonpolynomiality : ¬ Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ) := by
  rintro ⟨e⟩
  obtain ⟨i,r,D,hi,hrn,hr,hD,hDn,hDr⟩ := Rees.positive_invariant_of_polynomial e
  obtain ⟨c,E,hcn,hE,hEn,he,hcomm⟩ := PolynomialTorsor.exists_equivariant_lift D hD hDn
  let w := Bundle.pullback r
  have hw : w ≠ 0 := by
    intro hz
    apply hrn
    exact Bundle.pullback_injective (by simpa only [map_zero] using hz)
  have hwg : w ∈ Bundle.valuationPieces i := Bundle.pullback_graded i r hr
  have hEw : E w=0 := by rw [he,hDr,mul_zero,map_zero]
  obtain ⟨j,hjn,_hb,hjln⟩ := GradedLND.highest Bundle.valuationPieces E hEn hE
  have hcw : GradedLND.component Bundle.valuationPieces E j w=0 := by
    rw [GradedLND.component_of_mem Bundle.valuationPieces E j hwg,hEw,map_zero]
  exact Bundle.no_positive_invariant (GradedLND.component Bundle.valuationPieces E j)
    hjln hjn j
    (fun _ _ hz => GradedLND.component_homogeneous Bundle.valuationPieces E j hz)
    (GradedLND.component_commute Bundle.valuationPieces E Bundle.fiberEuler
      Bundle.fiberEuler_homogeneous hcomm j)
    w hw i hi hwg hcw

/-- A four-dimensional complex domain with polynomial cylinder, but not itself polynomial. -/
theorem main : MainStatement :=
  ⟨finiteType,domain,dimension,stabilization,nonpolynomiality⟩
end ComplexCancellation

end

end OAI
