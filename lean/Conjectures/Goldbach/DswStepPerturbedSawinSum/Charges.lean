import Conjectures.Goldbach.DswStepPerturbedSawinSum.Spectral
import Mathlib

/- NuclearPositive -/
section
open Dwork
open scoped Classical
noncomputable section
namespace Fruit.Nuclear

variable {p : ℕ} [Fact p.Prime]
variable {X Y U V L M : Type}
variable [NormedAddCommGroup X] [NormedSpace ℂ_[p] X]
variable [NormedAddCommGroup Y] [NormedSpace ℂ_[p] Y]
variable [NormedAddCommGroup U] [NormedSpace ℂ_[p] U]
variable [NormedAddCommGroup V] [NormedSpace ℂ_[p] V]
variable [NormedAddCommGroup L] [NormedSpace ℂ_[p] L]
variable [NormedAddCommGroup M] [NormedSpace ℂ_[p] M]

/- One adjacent pair of positive degrees.  The raw and contracted
   arrows have the same action modulo boundaries on cycles. -/
structure Transfer (D : Y →ₗ[ℂ_[p]] X) (E : V →ₗ[ℂ_[p]] U)
    (Z : Submodule ℂ_[p] X) (W : Submodule ℂ_[p] U)
    (T A : X →L[ℂ_[p]] U) (S B : Y →L[ℂ_[p]] V) (c : ℝ) : Prop where
  original : ∀ y, E (S y) = T (D y)
  reduced : ∀ y, E (B y) = A (D y)
  cycles : ∀ x ∈ Z, T x ∈ W
  equal : ∀ x ∈ Z, ∃ y, T x = A x + E y
  lower : ‖A‖ ≤ c
  upper : ‖B‖ ≤ c

variable {D : Y →ₗ[ℂ_[p]] X} {E : V →ₗ[ℂ_[p]] U} {G : M →ₗ[ℂ_[p]] L}
variable {Z : Submodule ℂ_[p] X} {W : Submodule ℂ_[p] U} {H : Submodule ℂ_[p] L}
variable {T A : X →L[ℂ_[p]] U} {S B : Y →L[ℂ_[p]] V}
variable {T' A' : U →L[ℂ_[p]] L} {S' B' : V →L[ℂ_[p]] M} {c d : ℝ}

theorem Transfer.comp (g : Transfer E G W H T' A' S' B' d)
    (f : Transfer D E Z W T A S B c) :
    Transfer D G Z H (T'.comp T) (A'.comp A) (S'.comp S) (B'.comp B) (d*c) where
  original y := by simp only [ContinuousLinearMap.comp_apply,g.original,f.original]
  reduced y := by simp only [ContinuousLinearMap.comp_apply,g.reduced,f.reduced]
  cycles x hx := g.cycles _ (f.cycles x hx)
  equal x hx := by
    obtain ⟨y,hy⟩ := f.equal x hx
    obtain ⟨v,hv⟩ := g.equal _ (f.cycles x hx)
    refine ⟨B' y + v,?_⟩
    change T' (T x) = A' (A x) + G (B' y + v)
    rw [hv,hy,map_add,map_add,g.reduced,add_assoc]
  lower := (A'.opNorm_comp_le A).trans (mul_le_mul g.lower f.lower
    (norm_nonneg _) ((norm_nonneg _).trans g.lower))
  upper := (B'.opNorm_comp_le B).trans (mul_le_mul g.upper f.upper
    (norm_nonneg _) ((norm_nonneg _).trans g.upper))

lemma retract_norm (F : X →L[ℂ_[p]] U) (P : U →L[ℂ_[p]] U)
    (hc : 0 ≤ c) (hp : ∀ u, ‖P u‖ ≤ ‖u‖)
    (ht : ∀ x, ∃ a, P a = 0 ∧ ‖F x - a‖ ≤ c * ‖x‖) : ‖P.comp F‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  obtain ⟨a,ha,he⟩ := ht x
  have h := (hp (F x - a)).trans he
  rwa [map_sub,ha,sub_zero] at h

/- In degree i take K from i to i+1, L equal to the lower homotopy
   followed after the outgoing differential, and N the upper boundary
   followed after its homotopy. -/
theorem transfer_of_retract (P : U →L[ℂ_[p]] U) (Q : V →L[ℂ_[p]] V)
    (K : U →ₗ[ℂ_[p]] V) (L : U →ₗ[ℂ_[p]] U) (N : V →ₗ[ℂ_[p]] V)
    (hp : ∀ u, P u = u - E (K u) - L u)
    (hq : ∀ v, Q v = v - K (E v) - N v)
    (hl : ∀ u ∈ W, L u = 0) (hn : ∀ v, E (N v) = 0)
    (he : ∀ v, E v ∈ W)
    (hD : ∀ y, E (S y) = T (D y)) (hz : ∀ x ∈ Z, T x ∈ W)
    (ha : ‖P.comp T‖ ≤ c) (hb : ‖Q.comp S‖ ≤ c) :
    Transfer D E Z W T (P.comp T) S (Q.comp S) c where
  original := hD
  reduced y := by
    change E (Q (S y)) = P (T (D y))
    rw [hq,map_sub,map_sub,hn,sub_zero,hp,← hD,hl _ (he _),sub_zero]
  cycles := hz
  equal x hx := by
    refine ⟨K (T x),?_⟩
    rw [ContinuousLinearMap.comp_apply,hp,hl _ (hz x hx),sub_zero,sub_add_cancel]
  lower := ha
  upper := hb

lemma contraction_of_formula [IsUltrametricDist U] (P : U →L[ℂ_[p]] U)
    (A B : U →ₗ[ℂ_[p]] U) (hp : ∀ u, P u = u - A u - B u)
    (ha : ∀ u, ‖A u‖ ≤ ‖u‖) (hb : ∀ u, ‖B u‖ ≤ ‖u‖) (u : U) : ‖P u‖ ≤ ‖u‖ := by
  rw [hp,sub_eq_add_neg,sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl ?_)) ?_)
  · rw [norm_neg]
    exact ha u
  · rw [norm_neg]
    exact hb u

theorem weighted_retract {I J : Type} {w : I → PosReal} {v : J → PosReal}
    (F : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J v)
    (P : WeightedC0 p J v →L[ℂ_[p]] WeightedC0 p J v)
    (s : Finset J) (hp : ∀ x, ‖P x‖ ≤ ‖x‖) (hz : ∀ x, P (truncProj s x) = 0)
    {R : ℝ} (hr : 0 < R) (ht : ∀ i ∉ s, rowSup F i * R ≤ 1) :
    ‖P.comp F‖ ≤ 1/R :=
  retract_norm F P (by positivity) hp fun x =>
    ⟨truncProj s (F x),hz _,weighted_tail s hr ht x⟩

theorem Transfer.exact_at [CompleteSpace X] [CompleteSpace Y]
    {T A : X →L[ℂ_[p]] X} {S B : Y →L[ℂ_[p]] Y}
    {R : ℝ} (hr : 0 < R) (h : Transfer D D Z Z T A S B (1/R))
    {z : ℂ_[p]} (hin : 1 < ‖z⁻¹‖ * R)
    (ht : Resolved T z) (hs : Resolved S z)
    {x : X} (hx : x ∈ Z) (he : Root T z x) :
    ∃ y, Root S z y ∧ D y = x := by
  have hz : z ≠ 0 := by
    rintro rfl
    norm_num at hin
  rw [norm_inv,← div_eq_inv_mul] at hin
  have hlt := (one_lt_div (norm_pos_iff.mpr hz)).mp hin
  have hsmall : ‖z‖ * (1/R) < 1 := by
    rw [mul_one_div]
    exact (div_lt_one hr).mpr hlt
  apply positive_exact ht hs Z D A B _ _ h.cycles h.original h.reduced h.equal hx he
  · rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left h.lower (norm_nonneg _)).trans_lt hsmall
  · rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left h.upper (norm_nonneg _)).trans_lt hsmall

end Fruit.Nuclear
end
end

/- NuclearEuler -/
section
open Module Dwork
open scoped Classical
noncomputable section
namespace Fruit.Nuclear

variable {K : Type} [Field K]
variable {X Y U V A B L M : Type}
variable [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
variable [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
variable [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
variable [AddCommGroup L] [Module K L] [AddCommGroup M] [Module K M]

lemma image_dimension (C : Submodule K X) [FiniteDimensional K C] (f : X →ₗ[K] Y) :
    finrank K (C.map f) = finrank K C - finrank K (C ⊓ f.ker : Submodule K X) := by
  let g := f.comp C.subtype
  have hr : g.range = C.map f := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x,x.property,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
  have hk : g.ker.map C.subtype = C ⊓ f.ker := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨v.property,hv⟩
    · rintro ⟨hx,hf⟩
      exact ⟨⟨x,hx⟩,hf,rfl⟩
  have h := g.finrank_range_add_finrank_ker
  rw [← hr,← hk,Submodule.finrank_map_subtype_eq]
  omega

lemma quotient_dimension (C N : Submodule K X) [FiniteDimensional K C] :
    finrank K (C.map N.mkQ) = finrank K C - finrank K (C ⊓ N : Submodule K X) := by
  rw [image_dimension,Submodule.ker_mkQ]

/- Fold the finite complex at one root into the two parities. -/
structure Folded (K X Y : Type) [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] where
  d : X →ₗ[K] Y
  e : Y →ₗ[K] X
  de : ∀ y, d (e y) = 0
  ed : ∀ x, e (d x) = 0

namespace Folded
variable {P : Folded K X Y} {Q : Folded K U V}
variable {S : Folded K A B} {R : Folded K L M}

def flip (P : Folded K X Y) : Folded K Y X := ⟨P.e,P.d,P.ed,P.de⟩

def hdim (P : Folded K X Y) : ℕ := finrank K (P.d.ker.map P.e.range.mkQ)

def Exact (P : Folded K X Y) : Prop :=
  ∀ x, P.d x = 0 → ∃ y, P.e y = x

structure Arrow (P : Folded K X Y) (Q : Folded K U V) where
  f : X →ₗ[K] U
  g : Y →ₗ[K] V
  df : ∀ x, Q.d (f x) = g (P.d x)
  eg : ∀ y, Q.e (g y) = f (P.e y)

def Arrow.flip (a : Arrow P Q) : Arrow P.flip Q.flip := ⟨a.g,a.f,a.eg,a.df⟩

lemma hdim_eq [FiniteDimensional K X] (P : Folded K X Y) :
    P.hdim = finrank K P.d.ker - finrank K P.e.range := by
  have he : P.e.range ≤ P.d.ker := by
    rintro _ ⟨y,rfl⟩
    exact P.de y
  rw [hdim,quotient_dimension,inf_eq_right.mpr he]

theorem euler [FiniteDimensional K X] [FiniteDimensional K Y] (P : Folded K X Y) :
    finrank K X - finrank K Y ≤ P.hdim := by
  have he : P.d.range ≤ P.e.ker := by
    rintro _ ⟨x,rfl⟩
    exact P.ed x
  have h := Submodule.finrank_mono he
  have hd := P.d.finrank_range_add_finrank_ker
  have he' := P.e.finrank_range_add_finrank_ker
  rw [hdim_eq]
  omega

variable [FiniteDimensional K X] [FiniteDimensional K U]

omit [FiniteDimensional K U] in
theorem Arrow.cover (a : Arrow P Q)
    (h : ∀ u, Q.d u = 0 → ∃ x, P.d x = 0 ∧ ∃ v, u = a.f x + Q.e v) :
    Q.hdim ≤ P.hdim := by
  let g := Q.e.range.mkQ.comp a.f
  have hle : Q.d.ker.map Q.e.range.mkQ ≤ P.d.ker.map g := by
    rintro _ ⟨u,hu,rfl⟩
    obtain ⟨x,hx,v,rfl⟩ := h u hu
    have hz : Q.e.range.mkQ (Q.e v) = 0 := by
      rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
      exact ⟨v,rfl⟩
    exact ⟨x,hx,by rw [map_add,hz,add_zero]; rfl⟩
  have hb : P.e.range ≤ P.d.ker ⊓ g.ker := by
    rintro _ ⟨y,rfl⟩
    refine ⟨P.de y,?_⟩
    change Q.e.range.mkQ (a.f (P.e y)) = 0
    rw [← a.eg,← LinearMap.mem_ker,Submodule.ker_mkQ]
    exact ⟨a.g y,rfl⟩
  refine (Submodule.finrank_mono hle).trans ?_
  rw [image_dimension,hdim_eq]
  exact Nat.sub_le_sub_left (Submodule.finrank_mono hb) _

theorem Arrow.reflect (a : Arrow P Q)
    (h : ∀ x, P.d x = 0 → ∀ v, Q.e v = a.f x → ∃ y, P.e y = x) :
    P.hdim ≤ Q.hdim := by
  let g := Q.e.range.mkQ.comp a.f
  have hle : P.d.ker.map g ≤ Q.d.ker.map Q.e.range.mkQ := by
    rintro _ ⟨x,hx,rfl⟩
    have hx' : P.d x = 0 := hx
    exact ⟨a.f x,by change Q.d (a.f x) = 0; rw [a.df,hx',map_zero],rfl⟩
  have hb : P.d.ker ⊓ g.ker ≤ P.e.range := by
    rintro x ⟨hx,hg⟩
    change Q.e.range.mkQ (a.f x) = 0 at hg
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ] at hg
    obtain ⟨v,hv⟩ := hg
    exact h x hx v hv
  refine le_trans ?_ (Submodule.finrank_mono hle)
  rw [image_dimension,hdim_eq]
  exact Nat.sub_le_sub_left (Submodule.finrank_mono hb) _

theorem Arrow.retract (a : Arrow P Q) (r : Arrow Q P) (h : ∀ x, r.f (a.f x) = x) :
    P.hdim ≤ Q.hdim := by
  refine a.reflect fun x _ v hv => ⟨r.g v,?_⟩
  rw [r.eg,hv,h]

/- In a short exact sequence only the adjacent arrows need to be
   surjective or injective.  All arguments take place at one root. -/
omit [FiniteDimensional K U] in
theorem left_cover (i : Arrow P Q) (j : Arrow Q S)
    (hi : Function.Injective i.g) (hj : Function.Surjective j.g)
    (hk : ∀ u, j.f u = 0 → ∃ x, i.f x = u) (he : S.Exact) :
    Q.hdim ≤ P.hdim := by
  refine i.cover fun u hu => ?_
  obtain ⟨b,hb⟩ := he (j.f u) (by rw [j.df,hu,map_zero])
  obtain ⟨v,rfl⟩ := hj b
  obtain ⟨x,hx⟩ := hk (u - Q.e v) (by rw [map_sub,← j.eg,hb,sub_self])
  refine ⟨x,hi ?_,v,?_⟩
  · rw [← i.df,hx,map_sub,hu,Q.de,sub_zero,map_zero]
  · rw [hx,sub_add_cancel]

omit [FiniteDimensional K X] [FiniteDimensional K U] in
theorem right_inject (i : Arrow P Q) (j : Arrow Q S)
    (hi : Function.Injective i.f) (hj : Function.Surjective j.f)
    (hk : ∀ v, j.g v = 0 → ∃ y, i.g y = v) (he : P.flip.Exact)
    [FiniteDimensional K V] [FiniteDimensional K B] :
    Q.flip.hdim ≤ S.flip.hdim := by
  apply j.flip.reflect
  intro v hv a ha
  change Q.e v = 0 at hv
  change S.d a = j.g v at ha
  obtain ⟨u,rfl⟩ := hj a
  obtain ⟨y,hy⟩ := hk (v - Q.d u) (by rw [map_sub,← j.df,ha,sub_self])
  have hy' : P.e y = 0 := hi (by rw [← i.eg,hy,map_sub,hv,Q.ed,sub_zero,map_zero])
  obtain ⟨x,hx⟩ := he y hy'
  change P.d x = y at hx
  refine ⟨i.f x + u,?_⟩
  change Q.d (i.f x + u) = v
  rw [map_add,i.df,hx,hy,sub_add_cancel]

end Folded

section Comparison

variable {p : ℕ} [Fact p.Prime] {z : ℂ_[p]}
variable [Module ℂ_[p] X] [Module ℂ_[p] Y]
variable [Module ℂ_[p] U] [Module ℂ_[p] V]
variable [Module ℂ_[p] A] [Module ℂ_[p] B]
variable [Module ℂ_[p] L] [Module ℂ_[p] M]
variable [FiniteDimensional ℂ_[p] X] [FiniteDimensional ℂ_[p] Y]
variable [FiniteDimensional ℂ_[p] U] [FiniteDimensional ℂ_[p] V]
variable [FiniteDimensional ℂ_[p] A] [FiniteDimensional ℂ_[p] M]

/- Supply one degree zero representative modulo boundaries for each
   class of the fold.  Positive exactness supplies such representatives. -/
omit [FiniteDimensional ℂ_[p] X] [FiniteDimensional ℂ_[p] Y] in
theorem Folded.zero_cover {J : Type} [AddCommGroup J] [Module ℂ_[p] J]
    (P : Folded ℂ_[p] X Y) (C N : Submodule ℂ_[p] J) [FiniteDimensional ℂ_[p] C]
    (f : C →ₗ[ℂ_[p]] X)
    (h : ∀ x, P.d x = 0 → ∃ y, ∃ v, x = f y + P.e v)
    (hb : ∀ y : C, y.val ∈ N → ∃ v, P.e v = f y) :
    P.hdim ≤ finrank ℂ_[p] C - finrank ℂ_[p] (C ⊓ N : Submodule ℂ_[p] J) := by
  let g := P.e.range.mkQ.comp f
  have hle : P.d.ker.map P.e.range.mkQ ≤ g.range := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,v,rfl⟩ := h x hx
    have hv : P.e.range.mkQ (P.e v) = 0 := by
      rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
      exact ⟨v,rfl⟩
    exact ⟨y,by rw [map_add,hv,add_zero]; rfl⟩
  have hi : C ⊓ N ≤ g.ker.map C.subtype := by
    rintro x ⟨hc,hn⟩
    let y : C := ⟨x,hc⟩
    refine ⟨y,?_,rfl⟩
    change P.e.range.mkQ (f y) = 0
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
    exact hb y hn
  have hdim := Submodule.finrank_mono hi
  rw [Submodule.finrank_map_subtype_eq] at hdim
  have he := g.finrank_range_add_finrank_ker
  exact (Submodule.finrank_mono hle).trans (by omega)

/- P is the original spectrum and Q the folded sum of copies.
   S is the left deletion term, R the shifted right term. -/
theorem deleted_compare {P : Folded ℂ_[p] X Y} {Q : Folded ℂ_[p] U V}
    {S : Folded ℂ_[p] A B} {R : Folded ℂ_[p] L M}
    (a : P.Arrow Q) (r : Q.Arrow P) (hf : ∀ x, r.f (a.f x) = x)
    (hg : ∀ y, r.g (a.g y) = y)
    (i : S.Arrow Q) (j : Q.Arrow R)
    (hi : Function.Injective i.f) (hi' : Function.Injective i.g)
    (hj : Function.Surjective j.f) (hj' : Function.Surjective j.g)
    (hk : ∀ u, j.f u = 0 → ∃ x, i.f x = u)
    (hk' : ∀ v, j.g v = 0 → ∃ y, i.g y = v)
    (hl : S.flip.Exact) (hr : R.Exact) :
    finrank ℂ_[p] X - finrank ℂ_[p] Y ≤ S.hdim ∧
    finrank ℂ_[p] Y - finrank ℂ_[p] X ≤ R.flip.hdim :=
  ⟨P.euler.trans ((a.retract r hf).trans (Folded.left_cover i j hi' hj' hk hr)),
   P.flip.euler.trans ((a.flip.retract r.flip hg).trans
     (Folded.right_inject i j hi hj hk' hl))⟩

end Comparison

section Ratios

variable {p : ℕ} [Fact p.Prime]
variable {I J : Type} {w : I → PosReal} {v : J → PosReal}
variable {U : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w}
variable {V : WeightedC0 p J v →L[ℂ_[p]] WeightedC0 p J v}
variable [Module ℂ_[p] X] [Module ℂ_[p] Y]

theorem ordered_both {T : Module.End ℂ_[p] X} {S : Module.End ℂ_[p] Y}
    {R : ℝ} {b : ℕ} (ht : HasBudget T R b) (hs : HasBudget S R b)
    (hr : 0 ≤ R)
    (hw : ∀ z : ℂ_[p], z ≠ 0 → 1 < ‖z⁻¹‖*R →
      ∃ a c : ℕ, Witness T z a ∧ Witness S z c ∧
        finrank ℂ_[p] (roots U z) - finrank ℂ_[p] (roots V z) ≤ a ∧
        finrank ℂ_[p] (roots V z) - finrank ℂ_[p] (roots U z) ≤ c) :
    RootBound U V R (R^b) ∧ RootBound V U R (R^b) := by
  constructor
  · refine root_bound ht hr fun z hz h => ?_
    obtain ⟨_,_,ha,_,hle,_⟩ := hw z hz h
    exact ha.mono hle
  · refine root_bound hs hr fun z hz h => ?_
    obtain ⟨_,_,_,hc,_,hle⟩ := hw z hz h
    exact hc.mono hle

end Ratios

section Characters

variable {p : ℕ} [Fact p.Prime] {G E F : Type} [Group G] [Fintype G]
variable [NormedAddCommGroup E] [NormedSpace ℂ_[p] E]
variable [NormedAddCommGroup F] [NormedSpace ℂ_[p] F]

/- Use the action already twisted by the inverse character.
   The scalar denominator never occurs in the normed estimates. -/
def average (g : G → E →L[ℂ_[p]] E) : E →L[ℂ_[p]] E :=
  (Fintype.card G : ℂ_[p])⁻¹ • ∑ i, g i

def relations (g : G → E →L[ℂ_[p]] E) : Submodule ℂ_[p] E :=
  ⨆ i, (g i - 1).range

omit [Group G] in
lemma average_apply (g : G → E →L[ℂ_[p]] E) (x : E) :
    average g x = (Fintype.card G : ℂ_[p])⁻¹ • ∑ i, g i x := by
  simp only [average,smul_apply,sum_apply]

lemma average_fixed (g : G → E →L[ℂ_[p]] E) {x : E} (hx : ∀ i, g i x = x) :
    average g x = x := by
  have hc : (Fintype.card G : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [average_apply]
  simp only [hx,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ_[p]]
  exact inv_smul_smul₀ hc x

omit [Group G] in
lemma average_commute (g : G → E →L[ℂ_[p]] E) (a : G → F →L[ℂ_[p]] F)
    (D : F →ₗ[ℂ_[p]] E) (he : ∀ i x, g i (D x) = D (a i x)) (x : F) :
    average g (D x) = D (average a x) := by
  simp only [average_apply,map_smul,map_sum,he]

variable {g : G → E →L[ℂ_[p]] E}

lemma average_invariant (hg : ∀ i j x, g i (g j x) = g (i*j) x) (i : G) (x : E) :
    average g (g i x) = average g x := by
  simp only [average_apply,hg]
  exact congrArg (fun y => (Fintype.card G : ℂ_[p])⁻¹ • y)
    (Equiv.sum_comp (Equiv.mulRight i) (fun j => g j x))

lemma average_projector (hg : ∀ i j x, g i (g j x) = g (i*j) x) (x : E) :
    average g (average g x) = average g x := by
  apply average_fixed
  intro i
  simp only [average_apply,map_smul,map_sum,hg]
  exact congrArg (fun y => (Fintype.card G : ℂ_[p])⁻¹ • y)
    (Equiv.sum_comp (Equiv.mulLeft i) (fun j => g j x))

theorem average_ker (hg : ∀ i j x, g i (g j x) = g (i*j) x) :
    (average g).ker = relations g := by
  apply le_antisymm
  · intro x hx
    have hh : ∑ i, (g i x - x) ∈ relations g := by
      apply Submodule.sum_mem
      intro i _
      exact (le_iSup (fun j => (g j - 1).range) i)
        (show g i x - x ∈ (g i - 1).range from ⟨x,rfl⟩)
    have hc : (Fintype.card G : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hv := (relations g).smul_mem (Fintype.card G : ℂ_[p])⁻¹ hh
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,smul_sub,
      ← average_apply,show average g x = 0 from hx,zero_sub,
      ← Nat.cast_smul_eq_nsmul ℂ_[p],inv_smul_smul₀ hc] at hv
    exact (relations g).neg_mem_iff.mp hv
  · refine iSup_le fun i => ?_
    rintro _ ⟨x,rfl⟩
    change average g (g i x - x) = 0
    rw [map_sub,average_invariant hg,sub_self]

theorem projected_roots (T e : E →L[ℂ_[p]] E)
    (hp : ∀ x, e (e x) = e x) (hc : ∀ x, e (T x) = T (e x)) (z : ℂ_[p]) :
    roots (e.comp T) z = roots T z ⊓ (e-1).ker := by
  have hf (n : ℕ) (x : E) (hx : ((1-z • e.comp T)^n) x = 0) : e x = x := by
    induction n generalizing x with
    | zero =>
      rw [pow_zero,one_apply_eq_self] at hx
      rw [hx,map_zero]
    | succ n ih =>
      rw [pow_succ,mul_apply_eq_comp] at hx
      have h := ih _ hx
      change e (x - z • e (T x)) = x - z • e (T x) at h
      rw [map_sub,map_smul,hp] at h
      calc
        e x = e x - z • e (T x) + z • e (T x) := (sub_add_cancel _ _).symm
        _ = x := by rw [h,sub_add_cancel]
  have he (n : ℕ) (x : E) (hx : e x = x) :
      ((1-z • e.comp T)^n) x = ((1-z • T)^n) x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ,pow_succ,mul_apply_eq_comp,mul_apply_eq_comp]
      change ((1-z • e.comp T)^n) (x - z • e (T x)) = ((1-z • T)^n) (x - z • T x)
      rw [hc,hx]
      exact ih _ (by rw [map_sub,map_smul,hc,hx])
  ext x
  constructor
  · rintro ⟨n,hn⟩
    have hx := hf n x hn
    exact ⟨⟨n,(he n x hx).symm.trans hn⟩,show e x - x = 0 from sub_eq_zero.mpr hx⟩
  · rintro ⟨⟨n,hn⟩,hx⟩
    have hx' : e x = x := sub_eq_zero.mp (show e x - x = 0 from hx)
    exact ⟨n,(he n x hx').trans hn⟩

end Characters

section DegreeZero

variable {p : ℕ} [Fact p.Prime] {z : ℂ_[p]}
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ_[p] E]
variable [NormedAddCommGroup F] [NormedSpace ℂ_[p] F]
variable [Module ℂ_[p] X] [Module ℂ_[p] Y]

/- Connect folded cycles to the true quotient by the closed sum of
   boundaries and character relations. -/
theorem folded_witness (P : Folded ℂ_[p] X Y)
    {A : E →L[ℂ_[p]] E} {V : F →L[ℂ_[p]] F}
    (hz : z ≠ 0) (ha : Resolved A z) (hv : Resolved V z)
    (D : F →ₗ[ℂ_[p]] E) (hd : ∀ x, D (V x) = A (D x))
    (e : E →L[ℂ_[p]] E) (a : F →ₗ[ℂ_[p]] F) (he : ∀ x, e (D x) = D (a x))
    (W : Submodule ℂ_[p] E) (hw : ∀ x ∈ W, e x = 0)
    (T : Module.End ℂ_[p] (E ⧸ (D.range ⊔ W).topologicalClosure))
    (hq : ∀ x, (D.range ⊔ W).topologicalClosure.mkQ (A x) =
      T ((D.range ⊔ W).topologicalClosure.mkQ x))
    (C : Submodule ℂ_[p] E) [FiniteDimensional ℂ_[p] C]
    (hC : C ≤ roots A z) (hc : ∀ x ∈ C, A x ∈ C) (hi : ∀ x ∈ C, e x = x)
    (f : C →ₗ[ℂ_[p]] X) (h : ∀ x, P.d x = 0 → ∃ y, ∃ v, x = f y + P.e v)
    (hb : ∀ y : C, y.val ∈ (roots V z).map D → ∃ v, P.e v = f y) :
    Witness T z P.hdim := by
  have hk (x : E) (hx : (D.range ⊔ W).topologicalClosure.mkQ x = 0) :
      x ∈ closure ((D.range ⊔ W : Submodule ℂ_[p] E) : Set E) := by
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ] at hx
    exact hx
  exact (witness_character hz ha hv D hd e a he W hw _ hq hk C hC hc hi).mono
    (P.zero_cover C _ f h hb)

end DegreeZero

section ProjectedExact

variable {p : ℕ} [Fact p.Prime] {z : ℂ_[p]}
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ_[p] E] [CompleteSpace E]
variable [NormedAddCommGroup F] [NormedSpace ℂ_[p] F] [CompleteSpace F]
variable {D : F →ₗ[ℂ_[p]] E} {Z : Submodule ℂ_[p] E}
variable {T A : E →L[ℂ_[p]] E} {S B : F →L[ℂ_[p]] F}

/- Return the boundary inside the projected spectral complex. -/
theorem Transfer.projected_exact_at {R : ℝ} (hr : 0 < R)
    (h : Transfer D D Z Z T A S B (1/R))
    (hin : 1 < ‖z⁻¹‖ * R) (ht : Resolved T z) (hs : Resolved S z)
    (e : E →L[ℂ_[p]] E) (a : F →L[ℂ_[p]] F)
    (he : ∀ x, e (e x) = e x) (ha : ∀ x, a (a x) = a x)
    (het : ∀ x, e (T x) = T (e x)) (has : ∀ x, a (S x) = S (a x))
    (hd : ∀ y, D (a y) = e (D y)) {x : E} (hx : x ∈ Z)
    (hu : x ∈ roots (e.comp T) z) : ∃ y ∈ roots (a.comp S) z, D y = x := by
  rw [projected_roots T e he het] at hu
  obtain ⟨y,hy,rfl⟩ := h.exact_at hr hin ht hs hx hu.1
  have heq : e (D y) = D y :=
    sub_eq_zero.mp (show e (D y) - D y = 0 from hu.2)
  refine ⟨a y,?_,(hd y).trans heq⟩
  rw [projected_roots S a ha has]
  exact ⟨Root.map (f := a.toLinearMap) (V := S) hy has,
    show a (a y) - a y = 0 from sub_eq_zero.mpr (ha y)⟩

end ProjectedExact

section Components

variable {ι : Type} [Fintype ι] {P : Folded K X Y}

theorem Folded.exact_of_components (P : Folded K X Y)
    (piece : ι → X → X) (hs : ∀ x, (∑ i, piece i x) = x)
    (he : ∀ i x, P.d x = 0 → ∃ y, P.e y = piece i x) : P.Exact := by
  intro x hx
  choose y hy using fun i => he i x hx
  exact ⟨∑ i, y i,by rw [map_sum]; simp_rw [hy]; exact hs x⟩

theorem Folded.cover_of_components (P : Folded K X Y)
    (f : U →ₗ[K] X) (zeroPart : X → U) (piece : ι → X → X)
    (hs : ∀ x, f (zeroPart x) + (∑ i, piece i x) = x)
    (he : ∀ i x, P.d x = 0 → ∃ y, P.e y = piece i x) :
    ∀ x, P.d x = 0 → ∃ u, ∃ y, x = f u + P.e y := by
  intro x hx
  choose y hy using fun i => he i x hx
  refine ⟨zeroPart x,∑ i, y i,?_⟩
  rw [map_sum]
  simp_rw [hy]
  exact (hs x).symm

end Components

end Fruit.Nuclear
end
end

/- NuclearComplex -/
section
open Module Dwork Finset
open scoped Classical
noncomputable section
namespace Fruit.Nuclear

variable {p : ℕ} [Fact p.Prime] {R : ℝ} {z : ℂ_[p]}

namespace Block

def mapRoot {A B : Block p} (f : A.space →ₗ[ℂ_[p]] B.space)
    (hf : ∀ x, f (A.op x) = B.op (f x)) (z : ℂ_[p]) :
    roots A.op z →ₗ[ℂ_[p]] roots B.op z :=
  (f.comp (roots A.op z).subtype).codRestrict (roots B.op z)
    (fun x => Root.map (T := A.op) (z := z) (x := x.val) x.property hf)

lemma mapRoot_injective {A B : Block p} (f : A.space →ₗ[ℂ_[p]] B.space)
    (hf : ∀ x, f (A.op x) = B.op (f x)) (hi : Function.Injective f) :
    Function.Injective (mapRoot f hf z) :=
  fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h))

lemma mapRoot_lift {A B : Block p} (hz : z ≠ 0) (f : A.space →ₗ[ℂ_[p]] B.space)
    (hf : ∀ x, f (A.op x) = B.op (f x)) (y : roots B.op z)
    (hy : ∃ x, f x = y.val) : ∃ x, mapRoot f hf z x = y := by
  obtain ⟨x,hx,he⟩ := root_lift (resolved_nuclear A.nuc hz) (resolved_nuclear B.nuc hz)
    hf hy y.property
  exact ⟨⟨x,hx⟩,Subtype.ext he⟩

lemma mapRoot_surjective {A B : Block p} (hz : z ≠ 0) (f : A.space →ₗ[ℂ_[p]] B.space)
    (hf : ∀ x, f (A.op x) = B.op (f x)) (hs : Function.Surjective f) :
    Function.Surjective (mapRoot f hf z) := fun y => mapRoot_lift hz f hf y (hs _)

end Block

/- The two maps are the sums of all even and all odd differentials.
   Commutation is imposed on the initial period maps. -/
structure PeriodComplex (p : ℕ) [Fact p.Prime] where
  even : Block p
  odd : Block p
  chain : Folded ℂ_[p] even.space odd.space
  even_map : ∀ x, chain.d (even.op x) = odd.op (chain.d x)
  odd_map : ∀ y, chain.e (odd.op y) = even.op (chain.e y)

namespace PeriodComplex

variable {P Q L M : PeriodComplex p}

def shift (P : PeriodComplex p) : PeriodComplex p :=
  ⟨P.odd,P.even,P.chain.flip,P.odd_map,P.even_map⟩

def localChain (P : PeriodComplex p) (z : ℂ_[p]) :
    Folded ℂ_[p] (roots P.even.op z) (roots P.odd.op z) where
  d := Block.mapRoot P.chain.d P.even_map z
  e := Block.mapRoot P.chain.e P.odd_map z
  de x := Subtype.ext (P.chain.de x.val)
  ed x := Subtype.ext (P.chain.ed x.val)

structure Map (P Q : PeriodComplex p) where
  chain : P.chain.Arrow Q.chain
  even : ∀ x, chain.f (P.even.op x) = Q.even.op (chain.f x)
  odd : ∀ x, chain.g (P.odd.op x) = Q.odd.op (chain.g x)

def Map.localize (f : Map P Q) (z : ℂ_[p]) :
    (P.localChain z).Arrow (Q.localChain z) where
  f := Block.mapRoot f.chain.f f.even z
  g := Block.mapRoot f.chain.g f.odd z
  df x := Subtype.ext (f.chain.df x.val)
  eg y := Subtype.ext (f.chain.eg y.val)

def Map.shift (f : Map P Q) : Map P.shift Q.shift := ⟨f.chain.flip,f.odd,f.even⟩

/- A coordinate retraction of a permuted sum need not commute with
   the period.  It reflects boundaries before spectral lifting. -/
theorem Map.reflect (f : Map P Q) (r : Q.chain.Arrow P.chain)
    (h : ∀ x, r.f (f.chain.f x) = x) (hz : z ≠ 0) :
    (P.localChain z).hdim ≤ (Q.localChain z).hdim := by
  have hp := (resolved_nuclear P.even.nuc hz).1
  have hq := (resolved_nuclear Q.even.nuc hz).1
  refine (f.localize z).reflect fun x _ v hv => ?_
  have he : Q.chain.e v.val = f.chain.f x.val := congrArg Subtype.val hv
  apply Block.mapRoot_lift hz P.chain.e P.odd_map x
  exact ⟨r.g v.val,by rw [r.eg,he,h]⟩

/- The middle complex M is the permuted sum of copies of P.
   Q is the right endpoint with the parity shift already applied. -/
structure Deletion (P M L Q : PeriodComplex p) where
  diagonal : Map P M
  retract : M.chain.Arrow P.chain
  splitEven : ∀ x, retract.f (diagonal.chain.f x) = x
  splitOdd : ∀ y, retract.g (diagonal.chain.g y) = y
  left : Map L M
  right : Map M Q
  injEven : Function.Injective left.chain.f
  injOdd : Function.Injective left.chain.g
  surjEven : Function.Surjective right.chain.f
  surjOdd : Function.Surjective right.chain.g
  kerEven : ∀ x, right.chain.f x = 0 → ∃ u, left.chain.f u = x
  kerOdd : ∀ y, right.chain.g y = 0 → ∃ v, left.chain.g v = y

/- A piece of a cycle has an algebraic boundary representative.
   This is also used on positive pieces of the even part. -/
def Killed (P : PeriodComplex p) (R : ℝ) (piece : P.even.space → P.even.space) : Prop :=
  ∀ z : ℂ_[p], z ≠ 0 → 1 < ‖z⁻¹‖ * R →
    ∀ x, Root P.even.op z x → P.chain.d x = 0 → ∃ y, P.chain.e y = piece x

theorem Killed.sum {ι : Type} [Fintype ι]
    (f : ι → P.even.space → P.even.space)
    (hf : ∀ i, P.Killed R (f i)) : P.Killed R (fun x => ∑ i, f i x) := by
  intro z hz h x hx hd
  choose y hy using fun i => hf i z hz h x hx hd
  exact ⟨∑ i, y i,by rw [map_sum]; simp_rw [hy]⟩

theorem Killed.local_exact (h : P.Killed R id) (hz : z ≠ 0) (ht : 1 < ‖z⁻¹‖ * R) :
    (P.localChain z).Exact := by
  intro x hx
  have hd : P.chain.d x.val = 0 := congrArg Subtype.val hx
  exact Block.mapRoot_lift hz P.chain.e P.odd_map x (h z hz ht _ x.property hd)

/- One positive summand of either parity, extracted from a cycle of the
   full projected operator.  Only its incoming boundaries are used. -/
structure Piece (P : PeriodComplex p) where
  cur : Block p
  prev : Block p
  D : prev.space →ₗ[ℂ_[p]] cur.space
  Z : Submodule ℂ_[p] cur.space
  proj : cur.space →L[ℂ_[p]] cur.space
  fixed : ∀ x, proj (proj x) = proj x
  commute : ∀ x, proj (cur.op x) = cur.op (proj x)
  get : P.even.space →ₗ[ℂ_[p]] cur.space
  put : cur.space →ₗ[ℂ_[p]] P.even.space
  compatible : ∀ x, get (P.even.op x) = proj (cur.op (get x))
  cycle : ∀ x, P.chain.d x = 0 → get x ∈ Z
  boundary : ∀ y, ∃ v, P.chain.e v = put (D y)

def Piece.part (A : Piece P) (x : P.even.space) := A.put (A.get x)

theorem Piece.killed (A : Piece P)
    (h : ∀ z : ℂ_[p], z ≠ 0 → 1 < ‖z⁻¹‖*R →
      ∀ u ∈ A.Z, Root A.cur.op z u → ∃ y, A.D y = u) : P.Killed R A.part := by
  intro z hz ht x hx hd
  have hu : A.get x ∈ roots (A.proj.comp A.cur.op) z :=
    Root.map (f := A.get) (V := A.proj.comp A.cur.op) hx A.compatible
  rw [projected_roots _ _ A.fixed A.commute] at hu
  obtain ⟨y,hy⟩ := h z hz ht _ (A.cycle _ hd) hu.1
  unfold Piece.part
  rw [← hy]
  exact A.boundary y

theorem Piece.of_transfer (A : Piece P) (hr : 0 < R)
    {U : A.cur.space →L[ℂ_[p]] A.cur.space} {V : A.prev.space →L[ℂ_[p]] A.prev.space}
    (h : Transfer A.D A.D A.Z A.Z A.cur.op U A.prev.op V (1/R)) : P.Killed R A.part := by
  refine A.killed fun z hz ht u hu hx => ?_
  obtain ⟨y,_,hy⟩ := h.exact_at hr ht (resolved_nuclear A.cur.nuc hz)
    (resolved_nuclear A.prev.nuc hz) hu hx
  exact ⟨y,hy⟩

theorem killed_components {ι : Type} [Fintype ι] (A : ι → Piece P)
    (f : P.even.space → P.even.space) (he : ∀ x, ∑ i, (A i).part x = f x)
    (h : ∀ i, P.Killed R (A i).part) : P.Killed R f := by
  rw [← show (fun x => ∑ i, (A i).part x) = f from funext he]
  exact Killed.sum (fun i => (A i).part) h

lemma local_euler (P : PeriodComplex p) (hz : z ≠ 0) :
    P.even.dim z - P.odd.dim z ≤ (P.localChain z).hdim := by
  have he := (resolved_nuclear P.even.nuc hz).1
  have ho := (resolved_nuclear P.odd.nuc hz).1
  exact (P.localChain z).euler

lemma Deletion.left_le (D : Deletion P M L Q) (hq : Q.Killed R id)
    (hz : z ≠ 0) (ht : 1 < ‖z⁻¹‖ * R) :
    (M.localChain z).hdim ≤ (L.localChain z).hdim := by
  have hf := (resolved_nuclear L.even.nuc hz).1
  refine Folded.left_cover (D.left.localize z) (D.right.localize z)
    (Block.mapRoot_injective _ D.left.odd D.injOdd)
    (Block.mapRoot_surjective hz _ D.right.odd D.surjOdd) ?_ (hq.local_exact hz ht)
  intro x hx
  exact Block.mapRoot_lift hz _ D.left.even x (D.kerEven _ (congrArg Subtype.val hx))

lemma Deletion.right_le (D : Deletion P M L Q) (hl : L.shift.Killed R id)
    (hz : z ≠ 0) (ht : 1 < ‖z⁻¹‖ * R) :
    (M.localChain z).flip.hdim ≤ (Q.localChain z).flip.hdim := by
  have hm := (resolved_nuclear M.odd.nuc hz).1
  have hq := (resolved_nuclear Q.odd.nuc hz).1
  refine Folded.right_inject (D.left.localize z) (D.right.localize z)
    (Block.mapRoot_injective _ D.left.even D.injEven)
    (Block.mapRoot_surjective hz _ D.right.even D.surjEven) ?_ (hl.local_exact hz ht)
  intro x hx
  exact Block.mapRoot_lift hz _ D.left.odd x (D.kerOdd _ (congrArg Subtype.val hx))

theorem Deletion.compare (D : Deletion P M L Q)
    (hl : L.shift.Killed R id) (hq : Q.Killed R id)
    (hz : z ≠ 0) (ht : 1 < ‖z⁻¹‖ * R) :
    P.even.dim z - P.odd.dim z ≤ (L.localChain z).hdim ∧
    P.odd.dim z - P.even.dim z ≤ (Q.shift.localChain z).hdim := by
  have hleft := D.diagonal.reflect D.retract D.splitEven hz
  have hright := D.diagonal.shift.reflect D.retract.flip D.splitOdd hz
  exact ⟨(P.local_euler hz).trans (hleft.trans (D.left_le hq hz ht)),
    (P.shift.local_euler hz).trans (hright.trans (D.right_le hl hz ht))⟩

/- Only degree zero needs a normed quotient.  Its comparison with the
   folded complex uses the inclusion and the projection on cycles. -/
structure Bottom (P : PeriodComplex p) where
  zero : Block p
  one : Block p
  D : one.space →ₗ[ℂ_[p]] zero.space
  chain : ∀ y, D (one.op y) = zero.op (D y)
  projector : zero.space →L[ℂ_[p]] zero.space
  above : one.space →ₗ[ℂ_[p]] one.space
  idempotent : ∀ x, projector (projector x) = projector x
  equivariant : ∀ x, projector (zero.op x) = zero.op (projector x)
  lift_projector : ∀ y, projector (D y) = D (above y)
  W : Submodule ℂ_[p] zero.space
  kill : ∀ x ∈ W, projector x = 0
  inc : zero.space →ₗ[ℂ_[p]] P.even.space
  drop : P.even.space →ₗ[ℂ_[p]] zero.space
  inc_eq : ∀ x, inc (projector (zero.op x)) = P.even.op (inc x)
  drop_eq : ∀ x, drop (P.even.op x) = projector (zero.op (drop x))
  boundary : ∀ y, ∃ v, P.chain.e v = inc (D y)

namespace Bottom
variable (B : Bottom P)

def kernel := (B.D.range ⊔ B.W).topologicalClosure
abbrev space := B.zero.space ⧸ B.kernel

def projection : B.zero.space →ₗ[ℂ_[p]] B.space := B.kernel.mkQ

def positive (x : P.even.space) := x - B.inc (B.drop x)

theorem witness (T : Module.End ℂ_[p] B.space)
    (hT : ∀ x, B.projection (B.zero.op x) = T (B.projection x))
    (hpos : P.Killed R B.positive) (hz : z ≠ 0) (ht : 1 < ‖z⁻¹‖*R) :
    Witness T z (P.localChain z).hdim := by
  let A := B.projector.comp B.zero.op
  let C := roots A z
  have hA : IsNuclear A := B.zero.nuc.comp_left B.projector
  have hC : FiniteDimensional ℂ_[p] C := (resolved_nuclear hA hz).1
  have he : C = roots B.zero.op z ⊓ (B.projector-1).ker :=
    projected_roots _ _ B.idempotent B.equivariant _
  have hi (x) (hx : x ∈ C) : B.projector x = x := by
    rw [he] at hx
    exact sub_eq_zero.mp (show B.projector x - x = 0 from hx.2)
  have hs (x) (hx : x ∈ C) : B.zero.op x ∈ C := by
    have hroot : Root A z (A x) := Root.map (T := A) (V := A)
      (z := z) (f := A.toLinearMap) (x := x) hx (fun _ => rfl)
    have hx' : A x = B.zero.op x := (B.equivariant x).trans (by rw [hi x hx])
    rwa [hx'] at hroot
  let f : C →ₗ[ℂ_[p]] roots P.even.op z :=
    (B.inc.comp C.subtype).codRestrict _ fun x =>
      Root.map (T := A) (V := P.even.op) (f := B.inc) (z := z) (x := x.val) x.property B.inc_eq
  refine folded_witness (P.localChain z) hz (resolved_nuclear B.zero.nuc hz)
    (resolved_nuclear B.one.nuc hz) B.D B.chain B.projector B.above B.lift_projector
    B.W B.kill T hT C (by rw [he]; exact inf_le_left) hs hi f ?_ ?_
  · intro x hx
    have hd : P.chain.d x.val = 0 := congrArg Subtype.val hx
    have hdrop : B.drop x.val ∈ C := Root.map (T := P.even.op) (V := A) (f := B.drop)
      (z := z) (x := x.val) x.property B.drop_eq
    let y : C := ⟨_,hdrop⟩
    have heq : ∃ v, P.chain.e v = (x - f y).val := hpos z hz ht x.val x.property hd
    obtain ⟨v,hv⟩ := Block.mapRoot_lift hz P.chain.e P.odd_map (x-f y) heq
    refine ⟨y,v,?_⟩
    change x = f y + Block.mapRoot P.chain.e P.odd_map z v
    rw [hv]
    abel
  · intro y hy
    obtain ⟨x,_,hx⟩ := hy
    apply Block.mapRoot_lift hz P.chain.e P.odd_map (f y)
    change ∃ v, P.chain.e v = B.inc y.val
    rw [← hx]
    exact B.boundary x

end Bottom

theorem Deletion.root_bounds (D : Deletion P M L Q)
    (A : Bottom L) (C : Bottom Q.shift)
    (T : Module.End ℂ_[p] A.space) (S : Module.End ℂ_[p] C.space)
    (ht : ∀ x, A.projection (A.zero.op x) = T (A.projection x))
    (hs : ∀ x, C.projection (C.zero.op x) = S (C.projection x))
    (hl : L.shift.Killed R id) (hq : Q.Killed R id)
    (ha : L.Killed R A.positive) (hc : Q.shift.Killed R C.positive)
    {b : ℕ} (hr : 0 ≤ R) (hT : HasBudget T R b) (hS : HasBudget S R b) :
    RootBound P.even.op P.odd.op R (R^b) ∧ RootBound P.odd.op P.even.op R (R^b) := by
  refine ordered_both hT hS hr fun z hz h => ?_
  have hd := D.compare hl hq hz h
  exact ⟨_,_,A.witness T ht ha hz h,C.witness S hs hc hz h,hd⟩

end PeriodComplex


namespace Block
variable {J : Type} [Fintype J] (F : J → Block p)

lemma by_components {x y : total F} (h : ∀ j, pull F j x = pull F j y) : x = y := by
  conv_lhs => rw [← expand F x]
  conv_rhs => rw [← expand F y]
  exact sum_congr rfl fun j _ => congrArg _ (h j)

/- Arbitrary off-diagonal blocks are allowed before taking a power. -/
theorem trace_components (T : total F →L[ℂ_[p]] total F) (h : IsNuclear T) :
    nuclearTrace T = ∑ j, nuclearTrace (((pull F j).comp T).comp (push F j)) := by
  let g (j : J) := (push F j).comp ((pull F j).comp T)
  have hg (j : J) : IsNuclear (g j) := (h.comp_left _).comp_left _
  have he : ∑ j, g j = T := by
    apply ContinuousLinearMap.ext
    intro x
    rw [sum_apply]
    exact expand F (T x)
  calc
    _ = nuclearTrace (∑ j, g j) := congrArg _ he.symm
    _ = _ := by
      rw [trace_sum univ g hg]
      exact sum_congr rfl fun j _ =>
        (nuclearTrace_comp_comm (h.comp_left (pull F j)) (push F j)).symm

variable (τ : Equiv.Perm J)
variable (A : ∀ j, (F j).space →L[ℂ_[p]] (F (τ j)).space)
variable (hn : ∀ j, IsNuclear (A j))

abbrev transport (hn : ∀ j, IsNuclear (A j)) : Block p where
  index := tags F
  weight := weights F
  op := ∑ j, (push F (τ j)).comp ((A j).comp (pull F j))
  nuc := sum_nuclear _ _ (fun j => ((hn j).comp_right _).comp_left _)

lemma transport_push (j : J) (x : (F j).space) :
    (transport F τ A hn).op (push F j x) = push F (τ j) (A j x) := by
  change (∑ i, (push F (τ i)).comp ((A i).comp (pull F i))) (push F j x) = _
  rw [sum_apply,sum_eq_single j]
  · simp only [ContinuousLinearMap.comp_apply,pull_push]
  · intro k _ hk
    simp only [ContinuousLinearMap.comp_apply,pull_push_other F hk.symm,map_zero]
  · exact fun hj => (hj (mem_univ _)).elim

lemma pull_transport (j : J) (x : total F) :
    pull F (τ j) ((transport F τ A hn).op x) = A j (pull F j x) := by
  change pull F (τ j) ((∑ i, (push F (τ i)).comp ((A i).comp (pull F i))) x) = _
  rw [sum_apply,map_sum,sum_eq_single j]
  · exact pull_push F (τ j) _
  · intro k _ hk
    exact pull_push_other F (τ.injective.ne hk) _
  · exact fun hj => (hj (mem_univ _)).elim

theorem transport_pow (n : ℕ) (j : J) (x : (F j).space) :
    ∃ y, ((transport F τ A hn).op ^ n) (push F j x) = push F (τ^[n] j) y := by
  induction n with
  | zero => exact ⟨x,rfl⟩
  | succ n ih =>
    obtain ⟨y,hy⟩ := ih
    rw [pow_succ',mul_apply_eq_comp,hy,transport_push,Function.iterate_succ_apply']
    exact ⟨_,rfl⟩

theorem transport_trace {n : ℕ} (h : 1 ≤ n) :
    (transport F τ A hn).trace n =
      ∑ j ∈ univ.filter (fun j => τ^[n] j = j),
        nuclearTrace (((pull F j).comp ((transport F τ A hn).op^n)).comp (push F j)) := by
  let T := transport F τ A hn
  unfold trace
  rw [trace_components F _ (T.nuc.pow h)]
  refine (sum_subset (filter_subset _ _) ?_).symm
  intro j hj hj'
  have hne : τ^[n] j ≠ j := fun he => hj' (mem_filter.mpr ⟨hj,he⟩)
  have he : ((pull F j).comp (T.op^n)).comp (push F j) = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    change pull F j (((transport F τ A hn).op^n) (push F j x)) = 0
    obtain ⟨y,hy⟩ := transport_pow F τ A hn n j x
    rw [hy,pull_push_other F hne]
  rw [he,nuclearTrace_zero]

variable (X : Block p)

abbrev copies : Block p :=
  transport (fun _ => X) τ (fun _ => X.op) (fun _ => X.nuc)

def components (F : J → Block p) : total F ≃ₗ[ℂ_[p]] (∀ i, (F i).space) := by
  let g : total F →ₗ[ℂ_[p]] (∀ i, (F i).space) :=
    LinearMap.pi fun i => (pull F i).toLinearMap
  apply LinearEquiv.ofBijective g
  constructor
  · intro x y h
    exact by_components F fun i => congrFun h i
  · intro x
    refine ⟨∑ j, push F j (x j),?_⟩
    funext i
    change pull F i (∑ j, push F j (x j)) = x i
    rw [map_sum,sum_eq_single_of_mem i (mem_univ _)]
    · exact pull_push F i _
    · exact fun j _ hj => pull_push_other F hj _

lemma components_apply (F : J → Block p) (x : total F) (i : J) :
    components F x i = pull F i x := rfl

def coordinates : (copies τ X).space ≃ₗ[ℂ_[p]] (J → X.space) :=
  components (fun _ : J => X)

lemma coord_op (x : (copies τ X).space) (j : J) :
    coordinates τ X ((copies τ X).op x) (τ j) = X.op (coordinates τ X x j) :=
  pull_transport (fun _ => X) τ (fun _ => X.op) (fun _ => X.nuc) j x

end Block

namespace PeriodComplex

open Block

variable {J : Type} [Fintype J] (τ : Equiv.Perm J) (P : PeriodComplex p)

def copyMap {X Y : Block p} (d : X.space →ₗ[ℂ_[p]] Y.space) :
    (copies τ X).space →ₗ[ℂ_[p]] (copies τ Y).space :=
  (coordinates τ Y).symm.toLinearMap.comp
    (LinearMap.pi fun i => d.comp ((LinearMap.proj i).comp (coordinates τ X).toLinearMap))

lemma copyMap_apply {X Y : Block p} (d : X.space →ₗ[ℂ_[p]] Y.space)
    (x : (copies τ X).space) (j : J) :
    coordinates τ Y (copyMap (X := X) (Y := Y) τ d x) j = d (coordinates τ X x j) := by
  change coordinates τ Y ((coordinates τ Y).symm _) j = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

lemma copyMap_chain {X Y : Block p} (d : X.space →ₗ[ℂ_[p]] Y.space)
    (h : ∀ x, d (X.op x) = Y.op (d x)) (x : (copies τ X).space) :
    copyMap (X := X) (Y := Y) τ d ((copies τ X).op x) =
      (copies τ Y).op (copyMap (X := X) (Y := Y) τ d x) := by
  apply (coordinates τ Y).injective
  funext j
  obtain ⟨i,rfl⟩ := τ.surjective j
  rw [copyMap_apply,coord_op,coord_op,copyMap_apply,h]

abbrev repeated : PeriodComplex p where
  even := copies τ P.even
  odd := copies τ P.odd
  chain := {
    d := copyMap (X := P.even) (Y := P.odd) τ P.chain.d
    e := copyMap (X := P.odd) (Y := P.even) τ P.chain.e
    de := by
      intro y
      apply (coordinates τ P.odd).injective
      funext j
      rw [copyMap_apply,copyMap_apply,P.chain.de,map_zero]
      rfl
    ed := by
      intro x
      apply (coordinates τ P.even).injective
      funext j
      rw [copyMap_apply,copyMap_apply,P.chain.ed,map_zero]
      rfl }
  even_map := copyMap_chain τ P.chain.d P.even_map
  odd_map := copyMap_chain τ P.chain.e P.odd_map

def repeatVec (X : Block p) : X.space →ₗ[ℂ_[p]] (copies τ X).space :=
  (coordinates τ X).symm.toLinearMap.comp (LinearMap.pi fun _ => LinearMap.id)

lemma repeat_eq (X : Block p) (x : X.space) :
    coordinates τ X (repeatVec τ X x) = fun _ => x :=
  (coordinates τ X).apply_symm_apply _

lemma repeat_op (X : Block p) (x : X.space) :
    repeatVec τ X (X.op x) = (copies τ X).op (repeatVec τ X x) := by
  apply (coordinates τ X).injective
  funext j
  obtain ⟨i,rfl⟩ := τ.surjective j
  rw [coord_op,repeat_eq,repeat_eq]

def diagonalMap : Map P (repeated τ P) where
  chain := {
    f := repeatVec τ P.even
    g := repeatVec τ P.odd
    df := by
      intro x
      apply (coordinates τ P.odd).injective
      funext j
      change coordinates τ P.odd (copyMap (X := P.even) (Y := P.odd) τ P.chain.d _) j = _
      rw [copyMap_apply,repeat_eq,repeat_eq]
    eg := by
      intro x
      apply (coordinates τ P.even).injective
      funext j
      change coordinates τ P.even (copyMap (X := P.odd) (Y := P.even) τ P.chain.e _) j = _
      rw [copyMap_apply,repeat_eq,repeat_eq] }
  even := repeat_op τ P.even
  odd := repeat_op τ P.odd

def evaluation (j : J) : (repeated τ P).chain.Arrow P.chain where
  f := (LinearMap.proj j).comp (coordinates τ P.even).toLinearMap
  g := (LinearMap.proj j).comp (coordinates τ P.odd).toLinearMap
  df x := (copyMap_apply (X := P.even) (Y := P.odd) τ P.chain.d x j).symm
  eg x := (copyMap_apply (X := P.odd) (Y := P.even) τ P.chain.e x j).symm


section Coordinates
variable {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
variable [Module ℂ_[p] X] [Module ℂ_[p] Y] [Module ℂ_[p] Z]
variable (u : (X × Y) ≃ₗ[ℂ_[p]] Z)

def injFirst : X →ₗ[ℂ_[p]] Z := u.toLinearMap.comp (LinearMap.inl _ _ _)

def projSecond : Z →ₗ[ℂ_[p]] Y := (LinearMap.snd _ _ _).comp u.symm.toLinearMap

lemma injFirst_injective : Function.Injective (injFirst u) :=
  fun _ _ h => congrArg Prod.fst (u.injective h)

lemma projSecond_surjective : Function.Surjective (projSecond u) := by
  intro y
  refine ⟨u (0,y),?_⟩
  change (u.symm (u (0,y))).2 = y
  rw [u.symm_apply_apply]

lemma exact_columns (x : Z) (h : projSecond u x = 0) : ∃ y, injFirst u y = x := by
  refine ⟨(u.symm x).1,?_⟩
  change (u.symm x).2 = 0 at h
  change u ((u.symm x).1,0) = x
  rw [← h,Prod.mk.eta,u.apply_symm_apply]

end Coordinates

variable {L Q : PeriodComplex p}

/- In each parity the isomorphism orders the summands by whether
   the distinguished column occurs.  The cross differential from the
   right to the left needs no hypothesis. -/
structure Partition (τ : Equiv.Perm J) (P L Q : PeriodComplex p) where
  even : (L.even.space × Q.even.space) ≃ₗ[ℂ_[p]] (J → P.even.space)
  odd : (L.odd.space × Q.odd.space) ≃ₗ[ℂ_[p]] (J → P.odd.space)
  d_left : ∀ x j, P.chain.d (even (x,0) j) = odd (L.chain.d x,0) j
  e_left : ∀ x j, P.chain.e (odd (x,0) j) = even (L.chain.e x,0) j
  d_right : ∀ x, Q.chain.d (even.symm x).2 = (odd.symm (fun j => P.chain.d (x j))).2
  e_right : ∀ x, Q.chain.e (odd.symm x).2 = (even.symm (fun j => P.chain.e (x j))).2
  even_left : ∀ x j, even (L.even.op x,0) (τ j) = P.even.op (even (x,0) j)
  odd_left : ∀ x j, odd (L.odd.op x,0) (τ j) = P.odd.op (odd (x,0) j)
  even_right : ∀ x, (even.symm (fun j => P.even.op (x (τ.symm j)))).2 = Q.even.op (even.symm x).2
  odd_right : ∀ x, (odd.symm (fun j => P.odd.op (x (τ.symm j)))).2 = Q.odd.op (odd.symm x).2

namespace Partition
variable {P : PeriodComplex p} {τ : Equiv.Perm J} (A : Partition τ P L Q)

abbrev e := A.even.trans (coordinates τ P.even).symm
abbrev o := A.odd.trans (coordinates τ P.odd).symm

lemma get_op (X : Block p) (x : (copies τ X).space) :
    coordinates τ X ((copies τ X).op x) =
      fun j => X.op (coordinates τ X x (τ.symm j)) := by
  funext j
  simpa only [Equiv.apply_symm_apply] using coord_op τ X x (τ.symm j)

def left : Map L (repeated τ P) where
  chain := {
    f := injFirst A.e
    g := injFirst A.o
    df := by
      intro x
      apply (coordinates τ P.odd).injective
      funext j
      change coordinates τ P.odd (copyMap (X := P.even) (Y := P.odd) τ P.chain.d
        ((coordinates τ P.even).symm (A.even (x,0)))) j =
          coordinates τ P.odd ((coordinates τ P.odd).symm (A.odd (L.chain.d x,0))) j
      rw [copyMap_apply,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,A.d_left]
    eg := by
      intro y
      apply (coordinates τ P.even).injective
      funext j
      change coordinates τ P.even (copyMap (X := P.odd) (Y := P.even) τ P.chain.e
        ((coordinates τ P.odd).symm (A.odd (y,0)))) j =
          coordinates τ P.even ((coordinates τ P.even).symm (A.even (L.chain.e y,0))) j
      rw [copyMap_apply,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,A.e_left] }
  even x := by
    apply (coordinates τ P.even).injective
    funext j
    obtain ⟨i,rfl⟩ := τ.surjective j
    change coordinates τ P.even ((coordinates τ P.even).symm (A.even (L.even.op x,0))) (τ i) =
      coordinates τ P.even ((copies τ P.even).op
        ((coordinates τ P.even).symm (A.even (x,0)))) (τ i)
    rw [coord_op,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,A.even_left]
  odd y := by
    apply (coordinates τ P.odd).injective
    funext j
    obtain ⟨i,rfl⟩ := τ.surjective j
    change coordinates τ P.odd ((coordinates τ P.odd).symm (A.odd (L.odd.op y,0))) (τ i) =
      coordinates τ P.odd ((copies τ P.odd).op
        ((coordinates τ P.odd).symm (A.odd (y,0)))) (τ i)
    rw [coord_op,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,A.odd_left]

def right : Map (repeated τ P) Q where
  chain := {
    f := projSecond A.e
    g := projSecond A.o
    df := by
      intro x
      change Q.chain.d (A.even.symm (coordinates τ P.even x)).2 =
        (A.odd.symm (coordinates τ P.odd
          (copyMap (X := P.even) (Y := P.odd) τ P.chain.d x))).2
      rw [A.d_right]
      exact congrArg (fun t => (A.odd.symm t).2)
        (funext fun j => (copyMap_apply (X := P.even) (Y := P.odd) τ P.chain.d x j).symm)
    eg := by
      intro y
      change Q.chain.e (A.odd.symm (coordinates τ P.odd y)).2 =
        (A.even.symm (coordinates τ P.even
          (copyMap (X := P.odd) (Y := P.even) τ P.chain.e y))).2
      rw [A.e_right]
      exact congrArg (fun t => (A.even.symm t).2)
        (funext fun j => (copyMap_apply (X := P.odd) (Y := P.even) τ P.chain.e y j).symm) }
  even x := by
    change (A.even.symm (coordinates τ P.even ((copies τ P.even).op x))).2 =
      Q.even.op (A.even.symm (coordinates τ P.even x)).2
    rw [get_op,A.even_right]
  odd y := by
    change (A.odd.symm (coordinates τ P.odd ((copies τ P.odd).op y))).2 =
      Q.odd.op (A.odd.symm (coordinates τ P.odd y)).2
    rw [get_op,A.odd_right]

def deletion (j : J) : Deletion P (repeated τ P) L Q where
  diagonal := diagonalMap τ P
  retract := evaluation τ P j
  splitEven x := congrFun (repeat_eq τ P.even x) j
  splitOdd y := congrFun (repeat_eq τ P.odd y) j
  left := A.left
  right := A.right
  injEven := injFirst_injective A.e
  injOdd := injFirst_injective A.o
  surjEven := projSecond_surjective A.e
  surjOdd := projSecond_surjective A.o
  kerEven := exact_columns A.e
  kerOdd := exact_columns A.o

end Partition
end PeriodComplex

/- Column incidence, independently in each parity. The maps into the
   ambient spaces may include the Koszul sign used on the shifted side. -/
namespace Incidence

variable {J I : Type} (cols : I → Finset J) (V : I → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ_[p] (V i)]

abbrev absent := ∀ j, ∀ i : {i // j ∉ cols i}, V i.val
abbrev present := ∀ j, ∀ i : {i // j ∈ cols i}, V i.val

def split :
    (J → ∀ i, V i) ≃ₗ[ℂ_[p]] (absent cols V × present cols V) := by
  let L : (J → ∀ i, V i) →ₗ[ℂ_[p]] absent cols V :=
    LinearMap.pi fun j => LinearMap.pi fun i =>
      (LinearMap.proj i.val).comp (LinearMap.proj j)
  let H : (J → ∀ i, V i) →ₗ[ℂ_[p]] present cols V :=
    LinearMap.pi fun j => LinearMap.pi fun i =>
      (LinearMap.proj i.val).comp (LinearMap.proj j)
  apply LinearEquiv.ofBijective (L.prod H)
  constructor
  · intro x y h
    funext j i
    by_cases hi : j ∈ cols i
    · exact congrFun (congrFun (congrArg Prod.snd h) j) ⟨i,hi⟩
    · exact congrFun (congrFun (congrArg Prod.fst h) j) ⟨i,hi⟩
  · rintro ⟨x,y⟩
    refine ⟨fun j i => if h : j ∈ cols i then y j ⟨i,h⟩ else x j ⟨i,h⟩,?_⟩
    apply Prod.ext
    · funext j i
      change (if h : j ∈ cols i.val then y j ⟨i.val,h⟩ else x j ⟨i.val,h⟩) = x j i
      rw [dite_eq_right i.property]
    · funext j i
      change (if h : j ∈ cols i.val then y j ⟨i.val,h⟩ else x j ⟨i.val,h⟩) = y j i
      rw [dite_eq_left i.property]

variable {X A B : Type} [AddCommGroup X] [Module ℂ_[p] X]
    [AddCommGroup A] [Module ℂ_[p] A] [AddCommGroup B] [Module ℂ_[p] B]
    (c : X ≃ₗ[ℂ_[p]] (∀ i, V i)) (l : A ≃ₗ[ℂ_[p]] absent cols V)
    (q : B ≃ₗ[ℂ_[p]] present cols V)

def combine : (A × B) ≃ₗ[ℂ_[p]] (J → X) :=
  (l.prodCongr q).trans ((split (p := p) cols V).symm.trans
    (LinearEquiv.piCongrRight fun _ : J => c.symm))

lemma absent_apply (x : J → X) (j : J) (i : I) (hi : j ∉ cols i) :
    l ((combine cols V c l q).symm x).1 j ⟨i,hi⟩ = c (x j) i := by
  change l (l.symm ((split (p := p) cols V (fun j => c (x j))).1)) j ⟨i,hi⟩ = _
  rw [l.apply_symm_apply]
  rfl

lemma present_apply (x : J → X) (j : J) (i : I) (hi : j ∈ cols i) :
    q ((combine cols V c l q).symm x).2 j ⟨i,hi⟩ = c (x j) i := by
  change q (q.symm ((split (p := p) cols V (fun j => c (x j))).2)) j ⟨i,hi⟩ = _
  rw [q.apply_symm_apply]
  rfl

lemma left_absent (x : A) (j : J) (i : I) (hi : j ∉ cols i) :
    c (combine cols V c l q (x,0) j) i = l x j ⟨i,hi⟩ := by
  rw [← absent_apply cols V c l q _ j i hi,LinearEquiv.symm_apply_apply]

lemma left_present (x : A) (j : J) (i : I) (hi : j ∈ cols i) :
    c (combine cols V c l q (x,0) j) i = 0 := by
  rw [← present_apply cols V c l q _ j i hi,LinearEquiv.symm_apply_apply]
  exact congrFun (congrFun (map_zero q) j) ⟨i,hi⟩

end Incidence

end Fruit.Nuclear
end
end

/- ThinOrderedLift -/
section
noncomputable section
namespace Fruit.Thin.Ordered

variable {R M N P : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P]

/-- Two consecutive arrows with increasing height filtrations.
Index j contains heights strictly below j. -/
structure FilteredPair (R M N P : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] where
  D : M →ₗ[R] N
  E : N →ₗ[R] P
  F : ℕ → Submodule R M
  G : ℕ → Submodule R N
  U : ℕ → Submodule R P
  zero : ∀ y, E (D y) = 0
  start : G 0 = ⊥
  incF : ∀ j, F j ≤ F (j+1)
  incG : ∀ j, G j ≤ G (j+1)
  downD : ∀ j y, y ∈ F j → D y ∈ G j
  downE : ∀ j x, x ∈ G j → E x ∈ U j

namespace FilteredPair

variable (C : FilteredPair R M N P) {p : R} {L : ℕ}

/-- Exactness of the homogeneous symbols over the residue field,
written before taking the two quotients. -/
def Symbol (p : R) (j : ℕ) : Prop :=
  ∀ x ∈ C.G (j+1), ∀ z ∈ C.U (j+1), C.E x - p • z ∈ C.U j →
    ∃ y ∈ C.F (j+1), ∃ u ∈ C.G (j+1), x - C.D y - p • u ∈ C.G j

def Regular (p : R) : Prop :=
  Function.Injective (fun x : P => p • x) ∧
  ∀ j x, p • x ∈ C.U j → x ∈ C.U j

def Residual (p : R) (L : ℕ) : Prop :=
  ∀ x ∈ C.G L, ∀ z ∈ C.U L, C.E x = p • z →
    ∃ y ∈ C.F L, ∃ u ∈ C.G L, x = C.D y + p • u

lemma residual (hp : C.Regular p) (h : ∀ j < L, C.Symbol p j) :
    C.Residual p L := by
  induction L with
  | zero =>
    intro x hx _ _ _
    rw [C.start, Submodule.mem_bot] at hx
    exact ⟨0, zero_mem _, 0, zero_mem _, by simp [hx]⟩
  | succ j ih =>
    intro x hx z hz he
    obtain ⟨y,hy,u,hu,hx'⟩ := h j (by omega) x hx z hz
      (by rw [he, sub_self]; exact zero_mem _)
    have hE : C.E (x - C.D y - p • u) = p • (z - C.E u) := by
      rw [map_sub, map_sub, C.zero, sub_zero, he, map_smul, smul_sub]
    have hz' := hp.2 j (z - C.E u) (hE ▸ C.downE j _ hx')
    obtain ⟨y',hy',u',hu',hrec⟩ :=
      ih (fun i hi => h i (by omega)) _ hx' _ hz' hE
    refine ⟨y+y', (C.F _).add_mem hy (C.incF j hy'),
      u+u', (C.G _).add_mem hu (C.incG j hu'), ?_⟩
    rw [map_add, smul_add]
    have heq := sub_eq_iff_eq_add.mp hrec
    rw [sub_eq_iff_eq_add.mp heq]
    abel

theorem integral [IsNoetherian R N] (hp : C.Regular p)
    (hj : p ∈ Ring.jacobson R) (h : ∀ j < L, C.Symbol p j)
    (x : N) (hx : x ∈ C.G L) (he : C.E x = 0) :
    ∃ y ∈ C.F L, C.D y = x := by
  let Z := C.G L ⊓ LinearMap.ker C.E
  let B := Submodule.map C.D (C.F L)
  have hz : Z ≤ B ⊔ Ring.jacobson R • Z := by
    intro w hw
    obtain ⟨hwg, hwe⟩ := (Submodule.mem_inf.mp hw)
    have h0 : C.E w = 0 := hwe
    obtain ⟨y,hy,u,hu,hwu⟩ := C.residual hp h w hwg 0 (zero_mem _) (by simpa using h0)
    have heu : C.E u = 0 := by
      apply hp.1
      rw [hwu, map_add, C.zero, zero_add, map_smul] at h0
      simpa using h0
    refine Submodule.mem_sup.mpr ⟨C.D y, ⟨y,hy,rfl⟩, p • u,
      Submodule.smul_mem_smul hj (show u ∈ Z from ⟨hu,heu⟩), hwu.symm⟩
  have hle : Z ≤ B := Submodule.le_of_le_smul_of_le_jacobson
    (IsNoetherian.noetherian Z) le_rfl hz
  exact hle (show x ∈ Z from ⟨hx,he⟩)

/-- If the incoming degree is exact modulo the parameter, the image
of the outgoing map is saturated. At degree one this controls H zero. -/
theorem saturated (hp : C.Regular p) (h : ∀ j < L, C.Symbol p j)
    (z : P) (hz : z ∈ C.U L) (x : N) (hx : x ∈ C.G L) (he : C.E x = p • z) :
    ∃ u ∈ C.G L, C.E u = z := by
  obtain ⟨y,_,u,hu,hxu⟩ := C.residual hp h x hx z hz he
  rw [hxu, map_add, C.zero, zero_add, map_smul] at he
  exact ⟨u,hu,hp.1 he⟩

end FilteredPair
end Fruit.Thin.Ordered
end
end

/- NuclearResidual -/
section
open Dwork Finset Filter Fruit.Thin.Ordered
open scoped Classical Topology
noncomputable section
namespace Fruit.Nuclear

variable {p : ℕ} [Fact p.Prime] {I J : Type} {w : I → PosReal}

section Distance

/- Existence of a best representative modulo a subspace supported
   on finitely many coordinates, also over a nondiscrete value group. -/
set_option maxHeartbeats 1200000 in
theorem best_finite (s : Finset I) (V : Submodule ℂ_[p] (WeightedC0 p I w))
    (hs : ∀ y ∈ V, ∀ i ∉ s, y i = 0) (x : WeightedC0 p I w) :
    ∃ v ∈ V, ∀ y ∈ V, ‖x-v‖ ≤ ‖x-y‖ := by
  induction s using Finset.strongInductionOn generalizing V x
  rename_i s ih
  by_cases hz : ∀ v ∈ V, v = 0
  · exact ⟨0,V.zero_mem,fun y hy => by rw [hz y hy]⟩
  push Not at hz
  obtain ⟨v,hv,hne⟩ := hz
  obtain ⟨i,hi⟩ := WeightedC0.exists_eq_norm hne
  have hn : v i ≠ 0 := by
    intro h
    rw [h,norm_zero,zero_mul] at hi
    exact hne (norm_eq_zero.mp hi.symm)
  have his : i ∈ s := Classical.byContradiction fun h => hn (hs _ hv i h)
  let U := V ⊓ (WeightedC0.coordCLM (p := p) (w := w) i).ker
  have hu : ∀ y ∈ U, ∀ j ∉ s.erase i, y j = 0 := by
    intro y hy j hj
    by_cases he : j = i
    · subst j
      exact hy.2
    exact hs _ hy.1 j (fun h => hj (mem_erase.mpr ⟨he,h⟩))
  let P := fun z : WeightedC0 p I w => z - (z i / v i) • v
  have hp (z) : ‖P z‖ ≤ ‖z‖ := by
    unfold P
    rw [sub_eq_add_neg]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    refine max_le le_rfl ?_
    rw [norm_neg,norm_smul,norm_div,← hi,← mul_assoc,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hn)]
    exact WeightedC0.term_le_norm z i
  have hvp (y) (hy : y ∈ V) : P y ∈ U := by
    refine ⟨V.sub_mem hy (V.smul_mem _ hv),?_⟩
    change (y - (y i / v i) • v) i = 0
    simp only [WeightedC0.sub_apply,WeightedC0.smul_apply,div_mul_cancel₀ _ hn,sub_self]
  obtain ⟨a,ha,hbest⟩ := ih (s.erase i) (erase_ssubset his) U hu (P x)
  refine ⟨(x i / v i) • v + a,V.add_mem (V.smul_mem _ hv) ha.1,fun y hy => ?_⟩
  have he : P x - P y = P (x-y) := by
    unfold P
    rw [WeightedC0.sub_apply,sub_div,sub_smul]
    abel
  rw [← sub_sub]
  exact (hbest _ (hvp y hy)).trans (by rw [he]; exact hp (x-y))

def Improves {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ_[p] E]
    [NormedAddCommGroup F] [NormedSpace ℂ_[p] F]
    (D : F →ₗ[ℂ_[p]] WeightedC0 p I w) (d : WeightedC0 p I w →ₗ[ℂ_[p]] E)
    (L : Submodule ℂ_[p] (WeightedC0 p I w)) : Prop :=
  ∀ x ∈ L, ‖d x‖ < ‖x‖ → ∃ y, D y ∈ L ∧ ‖x - D y‖ < ‖x‖

theorem best_boundary {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ_[p] E]
    [NormedAddCommGroup F] [NormedSpace ℂ_[p] F]
    {D : F →ₗ[ℂ_[p]] WeightedC0 p I w} {d : WeightedC0 p I w →ₗ[ℂ_[p]] E}
    {L : Submodule ℂ_[p] (WeightedC0 p I w)} (h : Improves D d L)
    (hd : ∀ y, d (D y) = 0) (s : Finset I) (hs : ∀ x ∈ L, ∀ i ∉ s, x i = 0)
    (x : WeightedC0 p I w) (hx : x ∈ L) :
    ∃ y, D y ∈ L ∧ ‖x-D y‖ ≤ ‖d x‖ := by
  let V := L ⊓ D.range
  obtain ⟨v,hv,hmin⟩ := best_finite s V (fun y hy => hs y hy.1) x
  obtain ⟨y,hy⟩ := hv.2
  refine ⟨y,hy.symm ▸ hv.1,?_⟩
  rw [hy]
  by_contra! hlt
  have he : d (x-v) = d x := by rw [map_sub,← hy,hd,sub_zero]
  obtain ⟨a,ha,hle⟩ := h (x-v) (L.sub_mem hx hv.1) (by rwa [he])
  rw [sub_sub] at hle
  exact hle.not_ge (hmin (v + D a) (V.add_mem hv ⟨ha,⟨a,rfl⟩⟩))

end Distance

abbrev Plain (p : ℕ) [Fact p.Prime] (I : Type) := WeightedC0 p I (fun _ => PosReal.one)

lemma value_of_norm (x : Plain p I) : ∃ c : ℂ_[p], ‖c‖ = ‖x‖ := by
  by_cases h : x = 0
  · exact ⟨0,by rw [h,norm_zero,norm_zero]⟩
  obtain ⟨i,hi⟩ := WeightedC0.exists_eq_norm h
  rw [PosReal.one_val,mul_one] at hi
  exact ⟨x i,hi⟩

/- The integrality condition on the image of d is used at scale pi.
   A single rescaling handles intermediate values of the dense norm. -/
theorem improves_of_residue {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ_[p] F]
    (D : F →ₗ[ℂ_[p]] Plain p I) (d : Plain p I →ₗ[ℂ_[p]] Plain p J)
    (L : Submodule ℂ_[p] (Plain p I)) {a : ℂ_[p]} (ha : 0 < ‖a‖) (ha' : ‖a‖ < 1)
    (h : ∀ x ∈ L, ‖x‖ ≤ 1 → ‖d x‖ ≤ ‖a‖ → ∃ y, D y ∈ L ∧ ‖x - D y‖ ≤ ‖a‖) :
    Improves D d L := by
  intro x hx hlt
  obtain ⟨u,hu⟩ := value_of_norm x
  obtain ⟨v,hv⟩ := value_of_norm (d x)
  let c := if ‖x‖ ≤ ‖d x‖ / ‖a‖ then v/a else u
  have hc : ‖c‖ = max ‖x‖ (‖d x‖ / ‖a‖) := by
    unfold c
    split
    · rename_i hh
      rw [norm_div,hv,max_eq_right hh]
    · rename_i hh
      rw [hu,max_eq_left (not_le.mp hh).le]
  have hx' : 0 < ‖x‖ := (norm_nonneg _).trans_lt hlt
  have hxmax : ‖x‖ ≤ ‖c‖ := by rw [hc]; exact le_max_left _ _
  have hdmax : ‖d x‖ / ‖a‖ ≤ ‖c‖ := by rw [hc]; exact le_max_right _ _
  have hc' : 0 < ‖c‖ := hx'.trans_le hxmax
  have hc0 := norm_pos_iff.mp hc'
  have hu' : ‖c⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul,norm_inv,← div_eq_inv_mul]
    exact (div_le_one hc').mpr hxmax
  have hv' : ‖d (c⁻¹ • x)‖ ≤ ‖a‖ := by
    rw [map_smul,norm_smul,norm_inv,← div_eq_inv_mul,div_le_iff₀ hc',mul_comm]
    exact (div_le_iff₀ ha).mp hdmax
  obtain ⟨y,hy,hle⟩ := h _ (L.smul_mem c⁻¹ hx) hu' hv'
  refine ⟨c • y,by rw [map_smul]; exact L.smul_mem c hy,?_⟩
  have he : x - D (c • y) = c • (c⁻¹ • x - D y) := by
    rw [map_smul,smul_sub,smul_inv_smul₀ hc0]
  rw [he,norm_smul]
  apply (mul_le_mul_of_nonneg_left hle hc'.le).trans_lt
  rw [hc,max_mul_of_nonneg _ _ ha.le,div_mul_cancel₀ _ ha.ne']
  exact max_lt (mul_lt_of_lt_one_right hx' ha') hlt


section Lift

variable {R : Type} [CommRing R]
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ_[p] Y] [Module R Y]
variable [Module R (Plain p I)] [Module R (Plain p J)]

theorem improves_from_filtered
    (C : FilteredPair R Y (Plain p I) (Plain p J))
    (D : Y →ₗ[ℂ_[p]] Plain p I) (d : Plain p I →ₗ[ℂ_[p]] Plain p J)
    (L : Submodule ℂ_[p] (Plain p I)) {n : ℕ} {t : R} {a : ℂ_[p]}
    (ha : 0 < ‖a‖) (ha' : ‖a‖ < 1)
    (ht : ∀ x : Plain p I, t • x = a • x) (ht' : ∀ x : Plain p J, t • x = a • x)
    (hD : ∀ y, C.D y = D y) (hd : ∀ x, C.E x = d x)
    (hg : ∀ x, x ∈ C.G n ↔ x ∈ L ∧ ‖x‖ ≤ 1)
    (hu : ∀ x ∈ L, ∀ b : ℂ_[p], ‖b • d x‖ ≤ 1 → b • d x ∈ C.U n)
    (hp : C.Regular t) (hs : ∀ j < n, C.Symbol t j) : Improves D d L := by
  refine improves_of_residue D d L ha ha' fun x hx h1 h2 => ?_
  have h₁ := (hg x).mpr ⟨hx,h1⟩
  have h₂ : a⁻¹ • d x ∈ C.U n := by
    apply hu _ hx
    rw [norm_smul,norm_inv,← div_eq_inv_mul]
    exact (div_le_one ha).mpr h2
  have he : C.E x = t • (a⁻¹ • d x) := by
    rw [hd,ht',smul_inv_smul₀ (norm_pos_iff.mp ha)]
  obtain ⟨y,hy,u,hu',hx'⟩ := C.residual hp hs _ h₁ _ h₂ he
  have hmem := (hg _).mp (C.downD n _ hy)
  rw [hD] at hmem
  rw [hD,ht] at hx'
  refine ⟨y,hmem.1,?_⟩
  have hxu : x - D y = a • u := by rw [hx']; abel
  rw [hxu,norm_smul]
  exact mul_le_of_le_one_right ha.le ((hg u).mp hu').2

end Lift

section Shrinking
variable {X Y U V L M : Type}
variable [NormedAddCommGroup X] [NormedSpace ℂ_[p] X]
variable [NormedAddCommGroup Y] [NormedSpace ℂ_[p] Y]
variable [NormedAddCommGroup U] [NormedSpace ℂ_[p] U]
variable [NormedAddCommGroup V] [NormedSpace ℂ_[p] V]
variable [NormedAddCommGroup L] [NormedSpace ℂ_[p] L]
variable [NormedAddCommGroup M] [NormedSpace ℂ_[p] M]

/- One step on cycles modulo algebraic boundaries. -/
structure Shrink (D : Y →ₗ[ℂ_[p]] X) (E : V →ₗ[ℂ_[p]] U)
    (Z : Submodule ℂ_[p] X) (W : Submodule ℂ_[p] U)
    (T : X →L[ℂ_[p]] U) (S : Y →L[ℂ_[p]] V) (c : ℝ) : Prop where
  pos : 0 ≤ c
  chain : ∀ y, E (S y) = T (D y)
  cycles : ∀ x ∈ Z, T x ∈ W
  boundaries : ∀ y, E y ∈ W
  approx : ∀ x ∈ Z, ∃ y, ‖T x - E y‖ ≤ c * ‖x‖

variable {D : Y →ₗ[ℂ_[p]] X} {E : V →ₗ[ℂ_[p]] U} {G : M →ₗ[ℂ_[p]] L}
variable {Z : Submodule ℂ_[p] X} {W : Submodule ℂ_[p] U} {H : Submodule ℂ_[p] L}
variable {T : X →L[ℂ_[p]] U} {S : Y →L[ℂ_[p]] V}
variable {T' : U →L[ℂ_[p]] L} {S' : V →L[ℂ_[p]] M} {c d : ℝ}

theorem Transfer.shrink {A : X →L[ℂ_[p]] U} {B : Y →L[ℂ_[p]] V}
    (h : Transfer D E Z W T A S B c) (hb : ∀ y, E y ∈ W) :
    Shrink D E Z W T S c where
  pos := (norm_nonneg _).trans h.lower
  chain := h.original
  cycles := h.cycles
  boundaries := hb
  approx x hx := by
    obtain ⟨y,hy⟩ := h.equal x hx
    refine ⟨y,?_⟩
    rw [show T x - E y = A x by rw [hy]; abel]
    exact (A.le_opNorm x).trans (mul_le_mul_of_nonneg_right h.lower (norm_nonneg _))

theorem Shrink.comp (g : Shrink E G W H T' S' d) (f : Shrink D E Z W T S c) :
    Shrink D G Z H (T'.comp T) (S'.comp S) (d*c) where
  pos := mul_nonneg g.pos f.pos
  chain y := by simp only [ContinuousLinearMap.comp_apply,g.chain,f.chain]
  cycles x hx := g.cycles _ (f.cycles x hx)
  boundaries := g.boundaries
  approx x hx := by
    obtain ⟨u,hu⟩ := f.approx x hx
    obtain ⟨v,hv⟩ := g.approx _ (W.sub_mem (f.cycles _ hx) (f.boundaries u))
    refine ⟨S' u + v,?_⟩
    rw [ContinuousLinearMap.comp_apply,map_add,g.chain,← sub_sub,← map_sub,mul_assoc]
    exact hv.trans (mul_le_mul_of_nonneg_left hu g.pos)

theorem shrink_of_rows {A : Type} {v : A → PosReal}
    {D : Y →ₗ[ℂ_[p]] WeightedC0 p A v} {E : V →ₗ[ℂ_[p]] WeightedC0 p I w}
    {Z : Submodule ℂ_[p] (WeightedC0 p A v)}
    {F : WeightedC0 p A v →L[ℂ_[p]] WeightedC0 p I w}
    (d : WeightedC0 p I w →ₗ[ℂ_[p]] U)
    (hD : ∀ y, E (S y) = F (D y)) (he : ∀ y, d (E y) = 0)
    (hz : ∀ x ∈ Z, d (F x) = 0) (hd : ∀ y, ‖d y‖ ≤ ‖y‖)
    (s : Finset I) {R : ℝ} (hr : 0 < R) (ht : ∀ i ∉ s, rowSup F i * R ≤ 1)
    (h : Improves E d (truncProj s).range) :
    Shrink D E Z d.ker F S (1/R) where
  pos := by positivity
  chain := hD
  cycles := hz
  boundaries := he
  approx x hx := by
    let u := truncProj s (F x)
    have hlow : u ∈ (truncProj s).range := ⟨F x,rfl⟩
    have hs : ∀ y ∈ (truncProj (p := p) (w := w) s).range, ∀ i ∉ s, y i = 0 := by
      rintro _ ⟨y,rfl⟩ i hi
      change truncProj s y i = 0
      rw [truncProj_apply,ite_eq_right hi]
    obtain ⟨y,_,hy⟩ := best_boundary h he s hs u hlow
    have hl : ‖F x-u‖ ≤ 1/R * ‖x‖ := weighted_tail s hr ht x
    have hu := hd (F x-u)
    rw [map_sub,hz _ hx,zero_sub,norm_neg] at hu
    refine ⟨y,?_⟩
    rw [← sub_add_sub_cancel (F x) u (E y)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hl (hy.trans (hu.trans hl)))

lemma closure_of_improvement (D : Y →ₗ[ℂ_[p]] X) {x : X} (hc : 0 ≤ c) (hc' : c < 1)
    (h : ∀ y, ∃ w, ‖x-D w‖ ≤ c * ‖x-D y‖) : x ∈ closure (D.range : Set X) := by
  have hi (n : ℕ) : ∃ w, ‖x-D w‖ ≤ c^n * ‖x‖ := by
    induction n with
    | zero => exact ⟨0,by simp⟩
    | succ n ih =>
      obtain ⟨y,hy⟩ := ih
      obtain ⟨w,hw⟩ := h y
      refine ⟨w,?_⟩
      rw [pow_succ',mul_assoc]
      exact hw.trans (mul_le_mul_of_nonneg_left hy hc)
  have hlim : Tendsto (fun n : ℕ => c^n * ‖x‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hc hc').mul_const ‖x‖
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  obtain ⟨w,hw⟩ := hi n
  exact ⟨D w,⟨w,rfl⟩,by rw [dist_eq_norm_sub]; exact hw.trans_lt hn⟩

theorem Shrink.exact_at {T : X →L[ℂ_[p]] X} {S : Y →L[ℂ_[p]] Y}
    {z : ℂ_[p]} (h : Shrink D D Z Z T S c) (hc : ‖z‖ * c < 1)
    (ht : Resolved T z) (hs : Resolved S z) {x : X} (hx : x ∈ Z) (hr : Root T z x) :
    ∃ y, Root S z y ∧ D y = x := by
  refine boundary_closed_at_root hs ht h.chain hr ?_
  obtain ⟨n,hn⟩ := hr
  induction n generalizing x with
  | zero =>
    rw [pow_zero,one_apply_eq_self] at hn
    exact subset_closure ⟨0,by rw [map_zero,hn]⟩
  | succ n ih =>
    rw [pow_succ,mul_apply_eq_comp] at hn
    have hZ : (1-z • T) x ∈ Z := Z.sub_mem hx (Z.smul_mem z (h.cycles _ hx))
    obtain ⟨u,_,hu⟩ := boundary_closed_at_root hs ht h.chain ⟨n,hn⟩ (ih hZ hn)
    refine closure_of_improvement D (mul_nonneg (norm_nonneg _) h.pos) hc fun y => ?_
    obtain ⟨w,hw⟩ := h.approx _ (Z.sub_mem hx (h.boundaries y))
    refine ⟨u + z • (S y + w),?_⟩
    have he : x - D (u + z • (S y + w)) = z • (T (x-D y)-D w) := by
      change D u = x - z • T x at hu
      rw [map_add,map_smul,map_add,h.chain,hu,map_sub,smul_sub,smul_sub,smul_add]
      abel
    rw [he,norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left hw (norm_nonneg _)

end Shrinking

end Fruit.Nuclear
end
end
