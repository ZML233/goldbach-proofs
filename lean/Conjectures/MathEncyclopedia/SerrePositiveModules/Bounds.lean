import Conjectures.MathEncyclopedia.SerrePositiveModules.Operations

-- SPDX-License-Identifier: Apache-2.0
namespace SerrePositiveModulesAux

section
open Function Module IsLocalRing
universe u
noncomputable section
namespace Serre.Ch
variable {R K : Type u} [CommRing R] [Field K] {X Y : Ch R} {A B : Ch K}

lemma side_fix (X : Ch R) (s : ℕ) {x : X.V} (h : x ∈ X.side (s % 2)) :
    X.shade s x = x :=
  congrArg (X.side _).subtype (LinearMap.congr_fun (X.toSide_retract _) ⟨x,h⟩)

lemma mem_shade (X : Ch R) (s : ℕ) (x) : X.shade s x ∈ X.side (s % 2) :=
  (X.toSide _ x).property

lemma shade_aux (X : Ch R) (s : ℕ) (x) : X.shade (s+1) (X.shade s x) = 0 := by
  rw [←shade_period X s x,shade_other]

lemma shade_range (X : Ch R) (s : ℕ) : LinearMap.range (X.shade s) = X.side (s % 2) :=
  le_antisymm (by rintro _ ⟨y,rfl⟩;exact mem_shade _ _ _)
    (fun x hx => ⟨x,side_fix X s hx⟩)

def parityEquiv (X : Ch R) : X.V ≃ₗ[R] (X.side 0 × X.side 1) :=
  LinearEquiv.ofLinearMap ((X.toSide 0).prod (X.toSide 1))
    ((X.side 0).subtype.coprod (X.side 1).subtype)
    (by
      apply LinearMap.ext
      rintro ⟨x,y⟩
      have hx : X.shade 0 x = x.val := side_fix X 0 x.property
      have hy : X.shade 1 y = y.val := side_fix X 1 y.property
      have hx' : X.shade 1 x = 0 := by
        have h := X.shade_pair 0 x
        rw [hx] at h
        exact add_left_cancel (h.trans (add_zero _).symm)
      have hy' : X.shade 0 y = 0 := by
        have h := X.shade_pair 0 y
        rw [hy] at h
        exact add_right_cancel (h.trans (zero_add _).symm)
      apply Prod.ext <;> apply Subtype.ext
      · change X.shade 0 (x.val + y.val) = x.val
        rw [map_add,hx,hy',add_zero]
      · change X.shade 1 (x.val + y.val) = y.val
        rw [map_add,hx',hy,zero_add])
    (LinearMap.ext fun x => X.shade_pair 0 x)

lemma Acyclic.side_le (h : A.Acyclic) {n m} (e : n+m=1) :
    finrank K (A.side n) ≤ finrank K (A.side m) := by
  obtain ⟨k,hk,hh⟩ := (Map.id A).null_of_zero (fun _ => h _)
    (fun _ => @Subsingleton.elim _ (h 0) _ _)
  apply LinearMap.finrank_le_finrank_of_injective (f := arrow (X:=A) (h:=k) hk e 1)
  rw [injective_iff_map_eq_zero]
  intro x hx
  have u : (1:K) • A.d x + k x = 0 := congrArg Subtype.val hx
  rw [one_smul] at u
  have hu : A.d x = - k x := eq_neg_of_add_eq_zero_left u
  have w := hh x
  have he : A.d (k x) = 0 := by rw [←neg_eq_iff_eq_neg.mpr hu,map_neg,A.dd,neg_zero]
  rw [he,hu,map_neg,zero_add,LinearMap.id_apply] at w
  suffices ∀ j, A.StartsAfter j x from Subtype.ext ((this _).last (Nat.lt_succ_self _))
  intro j
  induction j with
  | zero => exact fun i h' => False.elim (Nat.not_lt_zero i h')
  | succ j ih =>
    have ha := Raises.incr (h:=k) hk (Raises.incr (h:=k) hk ih)
    intro i hi;rw [←w,map_neg,ha i (by omega),neg_zero]

lemma Same.side_le (h : A.Same B) (s : ℕ) : finrank K (A.side s) ≤ finrank K (B.side s) := by
  obtain ⟨e⟩ := h
  let g : A.side s →ₗ[K] B.side s :=
    (e.e.toLinearMap.comp (A.side s).subtype).codRestrict _ (by
      intro x i hi
      change B.bare.p i (e.e.toLinearMap x.val) = 0
      rw [e.hom.p,show A.bare.p i x.val = 0 from x.property i hi,map_zero])
  exact LinearMap.finrank_le_finrank_of_injective (f:=g) fun x y he =>
    Subtype.ext (e.e.injective (congrArg Subtype.val he))

lemma Balanced.side_dim (h : A.Balanced) (s : ℕ) :
    finrank K (A.side (s % 2)) * 2 = finrank K A.V := by
  obtain ⟨Y,hY,hy⟩ := h
  have h₀ := hY.side_le 0
  have h₁ := hY.side_le 1
  have h₂ := hY.symm.side_le 0
  have h₃ := hY.symm.side_le 1
  have h₄ := hy.side_le (n:=1) (m:=0) (by omega)
  have h₅ := hy.side_le (n:=0) (m:=1) (by omega)
  rw [(parityEquiv A).finrank_eq,finrank_prod]
  rcases show s % 2=0 ∨ s % 2=1 by omega with e|e <;> rw [e] <;> omega

lemma Acyclic.d_dim (h : A.Acyclic) : finrank K (LinearMap.range A.d) * 2 = finrank K A.V := by
  have he : LinearMap.ker A.d = LinearMap.range A.d := by
    obtain ⟨k,hh⟩ := h.contract
    ext x
    constructor
    · intro hx
      have e := hh x
      rw [LinearMap.mem_ker] at hx
      rw [hx,map_zero,add_zero,one_smul] at e
      exact ⟨_,e⟩
    · rintro ⟨y,rfl⟩
      exact A.dd y
  rw [mul_two,←LinearMap.finrank_range_add_finrank_ker A.d,he]

lemma total_free (X : Ch R) [IsLocalRing R] : Free R X.V := by
  obtain ⟨k,⟨e⟩⟩ := exists_fin_equiv_of_projective_local (R := R) (Z := X.V)
  exact Free.of_equiv e

def half (X : Ch R) : ℕ := finrank R X.V / 2

lemma Base.half_dim {σ : R →+* K} [IsLocalRing R] (a : Base σ X A) :
    half A = half X := by
  have := total_free X
  exact congrArg (· / 2) a.free.finrank

end Serre.Ch
end
end

section
open Function Module IsLocalRing Polynomial
universe u
noncomputable section
namespace Serre.Ch
open Stack
variable {R S K : Type u} [CommRing R] [CommRing S] [Field K]
  {X : Ch R} {Y : Ch S} {A : Ch K}

lemma probe_range (X : Ch R) (s : ℕ) (t : R) :
    LinearMap.range (probe X s t) = X.side (s % 2) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x,rfl⟩
    exact mem_shade _ _ _
  intro x hx
  refine ⟨x - t • X.d x,?_⟩
  rw [probe_apply,map_sub,map_smul,X.dd,smul_zero,sub_zero,sub_add_cancel,side_fix _ _ hx]

lemma Base.probe {σ : R →+* S} (a : Base σ X Y) (s : ℕ) (t x) :
    Stack.probe Y s (σ t) (a.f x) = a.f (Stack.probe X s t x) := by
  rw [probe_apply,probe_apply,a.d,←a.shade,map_add a.f,map_smulₛₗ a.f]

namespace Frame
abbrev Which := Option (Fin 2)
def test (X : Ch R) (t : R) : Which → Module.End R X.V
  | none => X.d
  | some s => probe X s t

lemma test_base {σ : R →+* S} (a : Base σ X Y) (t : R) (i x) :
    test Y (σ t) i (a.f x) = a.f (test X t i x) := by
  cases i
  · exact a.d x
  · exact a.probe _ _ _

lemma test_rank (h : A.Acyclic) (t : K) (i) :
    finrank K (LinearMap.range (test A t i)) = half A := by
  have ha : A.Balanced := ⟨A,Same.refl A,h⟩
  unfold half
  cases i with
  | none => rw [test,←h.d_dim];omega
  | some s => rw [test,probe_range,←ha.side_dim s];omega

lemma dim_transform {σ : R →+* K} (a : Base σ X A) (f : Module.End K A.V)
    {n : ℕ} (v : Fin n → X.V) (hv : Submodule.span R (Set.range v) = ⊤) :
    dim K (f ∘ a.f ∘ v) = finrank K (LinearMap.range f) := by
  have he : Submodule.span K (Set.range (a.f ∘ v)) = ⊤ := by
    let W := Submodule.span K (Set.range (a.f ∘ v))
    apply top_unique
    intro x _
    refine a.free.ind (fun x => x ∈ W) W.zero_mem (fun _ _ => W.add_mem)
      (fun r _ => W.smul_mem r) ?_ x
    intro y
    refine Submodule.span_induction (p:=fun y _ => a.f y ∈ W) ?_
      (by rw [map_zero];exact W.zero_mem) (fun _ _ _ _ h k => by rw [map_add];exact W.add_mem h k)
      (fun r _ _ h => by rw [map_smulₛₗ];exact W.smul_mem _ h) (hv.ge Submodule.mem_top)
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span (Set.mem_range_self i)
  unfold dim
  rw [Set.range_comp,←Submodule.map_span,he,Submodule.map_top]

lemma paired (h : A.Balanced) {r : ℕ} (hr : r ≤ half A) :
    ∃ x : Fin r → A.V, ∀ s : ℕ, s ≤ 1 → LinearIndependent K (A.shade s ∘ x) := by
  have hr' (s) : r ≤ finrank K (A.side (s % 2)) := by
    rw [half,←h.side_dim s] at hr
    omega
  obtain ⟨x,hx⟩ := exists_linearIndependent_of_le_finrank (hr' 0)
  obtain ⟨y,hy⟩ := exists_linearIndependent_of_le_finrank (hr' 1)
  let e := parityEquiv A
  let z (i : Fin r) := e.symm (x i,y i)
  refine ⟨z,?_⟩
  intro s hs
  rcases show s=0 ∨ s=1 by omega with rfl|rfl
  · have eq : A.shade 0 ∘ z = (A.side 0).subtype ∘ x := by
      funext i;exact congrArg (fun v => v.1.val) (e.apply_symm_apply (x i,y i))
    rw [eq];exact hx.map' _ (Submodule.ker_subtype _)
  · have eq : A.shade 1 ∘ z = (A.side 1).subtype ∘ y := by
      funext i;exact congrArg (fun v => v.2.val) (e.apply_symm_apply (x i,y i))
    rw [eq];exact hy.map' _ (Submodule.ker_subtype _)

end Frame
end Serre.Ch
end
end

section
open Function Module IsLocalRing Polynomial
universe u
noncomputable section
namespace Serre.Ch.Frame
open Stack
variable {R : Type u} [CommRing R] [IsLocalRing R] {X : Ch R} {r : ℕ}

structure Suitable (X : Ch R) (x : Fin r → X.V) : Prop where
  punctured : ∀ {K : Type u} [Field K] {σ : R →+* K} {A : Ch K} (a : Base σ X A),
    ¬maximalIdeal R ≤ RingHom.ker σ →
    ∀ (t : K) (i : Which), LinearIndependent K (test A t i ∘ a.f ∘ x)
  closed : ∀ s : ℕ, s ≤ 1 → LinearIndependent (ResidueField R)
    ((Base.expand (residue R) X).shade s ∘ (Base.canonical (residue R) X).f ∘ x)

def family {D : Ch (polys R)} (d : Base C X D) (i : Which) :=
  (test D Polynomial.X i).comp d.f

lemma specialize {D : Ch (polys R)} (d : Base C X D) (i : Which)
    {K : Type u} [Field K] {τ : polys R →+* K} {A : Ch K} (b : Base τ D A)
    {σ : R →+* K} (a : Base σ X A) (he : ∀ x, b.f (d.f x) = a.f x)
    (x : Fin r → X.V) :
    b.f ∘ family d i ∘ x = test A (τ Polynomial.X) i ∘ a.f ∘ x := by
  funext j
  simp only [Function.comp_apply,family,LinearMap.comp_apply,←test_base b,he]

lemma suitable [IsNoetherianRing R] (h : X.On (maximalIdeal R)) (b : X.Balanced)
    {m : ℕ} (hd : ringKrullDim R ≤ (m : WithBot ℕ∞)) (he : r + m ≤ half X) :
    ∃ x : Fin r → X.V, Suitable X x := by
  let a := Base.canonical (residue R) X
  obtain ⟨z,hz⟩ := paired (b.base a) (r:=r) (by rw [a.half_dim];omega)
  choose w hw using fun j => a.free.surj residue_surjective (z j)
  have := total_free X
  let v := Module.finBasis R X.V
  let x := Fin.append v w
  have hx : Submodule.span R (Set.range x) = ⊤ := by
    apply top_unique
    rw [←v.span_eq]
    apply Submodule.span_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨_,Fin.append_left _ _ j⟩
  let D := Base.expand (C : R →+* polys R) X
  let d := Base.canonical (C : R →+* polys R) X
  have hg (t : R) (ht : t ∈ maximalIdeal R) (x y : X.V) : a.f (x+t • y) = a.f x := by
    have ht' : residue R t = 0 := by rw [←RingHom.mem_ker,ker_residue];exact ht
    rw [map_add,map_smulₛₗ,ht',zero_smul,add_zero]
  have hb (i) (P : Ideal (polys R)) [P.IsPrime] (hp : ¬along (maximalIdeal R) ≤ P) :
      half X ≤ rk D (family d i ∘ x) P := by
    let τ := algebraMap (polys R) P.ResidueField
    let c := fiber D P
    let g := d.thenBase c
    have hh : ¬maximalIdeal R ≤ RingHom.ker (τ.comp C) := by
      rw [←along_ker,Ideal.ker_algebraMap_residueField];exact hp
    have hv := h _ _ g hh
    change half X ≤ dim _ (c.f ∘ family d i ∘ x)
    rw [specialize d i c g (fun _ => rfl),dim_transform g _ x hx,test_rank hv,g.half_dim]
  obtain ⟨y,hy,hl⟩ := select D (family d) a.f hg hd he x (by omega) hb
  refine ⟨y,⟨?_,?_⟩⟩
  · intro K _ σ A a' hσ t i
    let τ := eval₂RingHom σ t
    haveI : RingHomCompTriple (C : R →+* polys R) τ σ :=
      ⟨RingHom.ext fun x => by simp [τ]⟩
    obtain ⟨c,hc⟩ := d.factor (τ:=τ) a'
    have hh : ¬along (maximalIdeal R) ≤ RingHom.ker τ := by
      rw [along_ker,show τ.comp C = σ by ext; simp [τ]]
      exact hσ
    have hli := hl i τ A c hh
    rw [specialize d i c a' hc,show τ Polynomial.X = t by simp [τ]] at hli
    exact hli
  intro s hs
  have eq : a.f ∘ y = z := by
    funext j
    rw [Function.comp_apply,hy j (Fin.natAdd (finrank R X.V) j) (by simp;omega)]
    exact (congrArg a.f (Fin.append_right v w j)).trans (hw j)
  rw [← eq] at hz
  exact hz s hs

end Serre.Ch.Frame
end
end

section
open Function Module IsLocalRing Finsupp
universe u
noncomputable section
namespace Serre.Ch
open DK
variable {R S K : Type u} [CommRing R] [CommRing S] [Field K] {σ : R →+* S}
  {X Y : Ch R} {A : Ch S} {D : Ch K} {r : ℕ}

structure Columns (X : Ch R) (r : ℕ) where
  vec : Fin r → X.V
  at0 : ∀ i, X.At 0 (vec i)

namespace Columns
variable (c : Columns X r)
abbrev free (R : Type u) [CommRing R] (r : ℕ) := one R (Fin r →₀ R)
lemma arrow : (free R r).Map X (linearCombination R c.vec) := by
  have h (x) : X.At 0 (linearCombination R c.vec x) := by
    change X.p 0 _ = _
    rw [linearCombination_apply,Finsupp.sum,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,show X.p 0 (c.vec i) = c.vec i from c.at0 _]
  constructor
  · rintro (_|n) x hx
    · exact h _
    rw [show x=0 from (show 0=x from hx).symm,map_zero]
    exact at_zero _ _
  · intro x;rw [(h x).d_zero,one_d,map_zero]

abbrev obj := c.arrow.cone

def base (e : Columns A r) (a : Base σ X A) (h : ∀ j, a.f (c.vec j) = e.vec j) :
    Base σ c.obj e.obj :=
  (Base.single ((Spread.ring_ok σ).finsupp (Fin r))).cone a c.arrow e.arrow (by
    have eq : (linearCombination S e.vec).comp (mapRange.linearMap (Spread.ring σ)) =
        a.f.comp (linearCombination R c.vec) := by
      apply Finsupp.lhom_ext
      intro i b
      simp only [LinearMap.comp_apply,mapRange.linearMap_apply,mapRange_single,
        linearCombination_single,map_smulₛₗ,h];rfl
    exact LinearMap.congr_fun eq)

def congr (b : Columns Y r) (e : X.Iso Y) (h : ∀ i, e.e (c.vec i) = b.vec i) :
    c.obj.Iso b.obj :=
  c.arrow.cone_congr b.arrow (Iso.refl _) e (by
    have eq : e.e.toLinearMap.comp (linearCombination R c.vec) = linearCombination R b.vec := by
      apply Finsupp.lhom_ext
      intro i a
      rw [LinearMap.comp_apply,linearCombination_single,linearCombination_single,
        map_smul,LinearEquiv.coe_coe,h]
    exact LinearMap.congr_fun eq)

def onRight (X : Ch R) (b : Columns Y r) : Columns (duo X Y) r :=
  ⟨fun i => (0,b.vec i),fun i => duo_at.mpr ⟨at_zero _ _,b.at0 _⟩⟩

def rightIso (X : Ch R) (b : Columns Y r) : (onRight X b).obj.Iso (duo X b.obj) where
  e := LinearEquiv.prodAssoc _ _ _ _
  hom := by
    constructor
    · intro n x hx
      exact duo_at.mpr ⟨(duo_at.mp (duo_at.mp hx).1).1,duo_at.mpr
        ⟨(duo_at.mp (duo_at.mp hx).1).2,(duo_at.mp hx).2⟩⟩
    have h : linearCombination R (onRight X b).vec =
        (LinearMap.inr R X.V Y.V).comp (linearCombination R b.vec) := by
      apply Finsupp.lhom_ext
      intro i a
      rw [LinearMap.comp_apply,linearCombination_single,linearCombination_single,map_smul]
      rfl
    rintro ⟨⟨x,y⟩,z⟩
    change (X.d x,(Y.d y + linearCombination R b.vec z,_)) =
      (X.d x + (linearCombination R (onRight X b).vec z).1,
        (Y.d y + (linearCombination R (onRight X b).vec z).2,_))
    rw [h];exact Prod.ext (add_zero _).symm rfl

lemma dim_free (K : Type u) [Field K] (r) : finrank K ((free K r).H 0) = r := by
  let e : (Fin r →₀ K) ≃ₗ[K] (Fin r → K) := Finsupp.linearEquivFunOnFinite K K (Fin r)
  rw [(oneRes K (Fin r →₀ K)).e.finrank_eq,e.finrank_eq,finrank_pi,Fintype.card_fin]

lemma tight (c : Columns D r) (h : D.Concentrated)
    (hl : LinearIndependent K (D.eta ∘ c.vec)) :
    c.obj.Concentrated ∧ finrank K (c.obj.H 0) + r = finrank K (D.H 0) := by
  have hi (n) : Injective (c.arrow.onH n) := by
    cases n with
    | zero =>
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨y,rfl⟩ := (free K r).eta_surj x
      rw [Map.onH_eta] at hx
      have eq : D.eta.comp (linearCombination K c.vec) =
          linearCombination K (D.eta ∘ c.vec) := by
        apply Finsupp.lhom_ext
        intro i b
        rw [LinearMap.comp_apply,linearCombination_single,linearCombination_single,map_smul];rfl
      rw [← LinearMap.comp_apply,eq] at hx
      rw [linearIndependent_iff.mp hl _ hx,map_zero]
    | succ n =>
      have := (oneRes K (Fin r →₀ K)).clean n
      exact fun _ _ _ => Subsingleton.elim _ _
  constructor
  · exact fun n => c.arrow.cone_vanish hi (by have := h n;exact fun _ => ⟨0,Subsingleton.elim _ _⟩)
  have he := (LinearMap.range (c.arrow.onH 0)).finrank_quotient_add_finrank
  rw [←c.arrow.cone_zero.finrank_eq,LinearMap.finrank_range_of_inj (hi 0),dim_free] at he
  exact he

end Columns
end Serre.Ch
end
end

section
open Function Module IsLocalRing Finsupp
universe u
noncomputable section
namespace Serre.Ch
open DK
variable {R S K : Type u} [CommRing R] [CommRing S] [Field K] {σ : R →+* S}
  {X : Ch R} {Y : Ch S} {A : Ch K} {r m s : ℕ}

def RankAt (A : Ch K) (m : ℕ) : Prop := A.Concentrated ∧ finrank K (A.H 0) = m

lemma RankAt.high (h : A.RankAt m) : (lam A (m+1)).Acyclic :=
  Concentrated.high h.1 (by rw [h.2];omega)

namespace Stack
def cols (X : Ch R) (s t) (x : Fin r → X.V) : Columns (obj X s t) r :=
  ⟨put X s t 0 ∘ x,fun _ => put_at ..⟩
abbrev stage (X : Ch R) (s t) (x : Fin r → X.V) := (cols X s t x).obj

def stageBase (a : Base σ X Y) (s t) (x : Fin r → X.V) {u : S} {y : Fin r → Y.V}
    (he : σ t = u) (hw : ∀ i, a.f (x i) = y i) : Base σ (stage X s t x) (stage Y s u y) := by
  subst u
  apply Columns.base _ _ (base a s t)
  intro i
  exact (lift_put a s t _ _).trans (congrArg _ (hw i))

lemma lift_independent {M N W : Type u} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [AddCommGroup W] [Module K W]
    {f : M →ₗ[K] N} {g : M →ₗ[K] W} (he : LinearMap.ker f = LinearMap.ker g)
    {x : Fin r → M} (h : LinearIndependent K (g ∘ x)) : LinearIndependent K (f ∘ x) := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro v hv
  have hm : ∑ i, v i • x i ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker,map_sum];simp only [map_smul];exact hv
  rw [he,LinearMap.mem_ker,map_sum] at hm
  simp only [map_smul] at hm
  exact h v hm

lemma stage_rank {x : Fin r → A.V} {t : K} (e : r+m = half A)
    (h : t=0 → A.Acyclic) (f : Module.End K A.V)
    (hk : ∀ z, quotient A s t z = 0 ↔ f z = 0)
    (hd : finrank K (LinearMap.range f) = half A) (hl : LinearIndependent K (f ∘ x)) :
    (stage A s t x).RankAt m := by
  have he : LinearMap.ker (quotient A s t) = LinearMap.ker f :=
    Submodule.ext fun x => hk x
  have hq := LinearMap.finrank_range_add_finrank_ker (quotient A s t)
  rw [LinearMap.range_eq_top.mpr (q_surj A s t),finrank_top,he] at hq
  have hf := f.finrank_range_add_finrank_ker
  have ht := (cols A s t x).tight (clean h _) (lift_independent he hl)
  exact ⟨ht.1,by unfold stage;have := ht.2;omega⟩

lemma stage_zero {x : Fin r → A.V} (hs : s ≤ 1) (e : r+m = half A)
    (h : A.Acyclic) (hl : LinearIndependent K (A.d ∘ x)) : (stage A s 0 x).RankAt m := by
  refine stage_rank e (fun _ => h) A.d ?_ ?_ hl
  · intro z
    rw [q_zero hs (fun _ => h),neg_zero,zero_smul]
  · exact Frame.test_rank h 0 none

lemma stage_unit {x : Fin r → A.V} {t : K} (hs : s ≤ 1) (e : r+m = half A)
    (h : A.Balanced) (ht : t ≠ 0) (hl : LinearIndependent K (probe A s t⁻¹ ∘ x)) :
    (stage A s t x).RankAt m := by
  refine stage_rank e (fun e => (ht e).elim) _ (q_probe hs ht) ?_ hl
  rw [probe_range,half,←h.side_dim s];omega

def scale (X : Ch R) (s : ℕ) (u : R) := X.shade s + u • X.shade (s+1)
lemma scale_val (X : Ch R) (s : ℕ) (u : R) (x) :
    scale X s u x = X.shade s x + u • X.shade (s+1) x := rfl
lemma scale_probe (A : Ch K) (s u x) : probe A s (1:K)⁻¹ (scale A s u x) = probe A s u x := by
  rw [inv_one,probe_apply,probe_apply,one_smul,map_add,map_add,scale_val,map_add,shade_same,
    map_smul,shade_other,smul_zero,add_zero,map_add,map_smul,d_shade,←shade_d,
    map_add,shade_other,map_smul,shade_same,zero_add,map_smul]

lemma scale_one (X : Ch R) (s : ℕ) (x) : scale X s 1 x = x := by
  rw [scale_val,one_smul,shade_pair]
lemma scale_base (a : Base σ X Y) (s : ℕ) (t : R) (x) :
    a.f (scale X s t x) = scale Y s (σ t) (a.f x) := by
  rw [scale_val,scale_val,map_add,map_smulₛₗ,a.shade,a.shade]

lemma scale_rank {x : Fin r → A.V} {u : K} (hs : s ≤ 1) (e : r+m = half A)
    (h : A.Balanced) (hl : LinearIndependent K (probe A s u ∘ x)) :
    (stage A s 1 (scale A s u ∘ x)).RankAt m := by
  apply stage_unit hs e h one_ne_zero
  simpa only [Function.comp_def,scale_probe] using hl

end Stack
end Serre.Ch
end
end

section
open Function Module IsLocalRing Polynomial
universe u
noncomputable section
namespace Serre.Ch
open DK Stack
variable {R S K : Type u} [CommRing R] [CommRing S] [Field K] {σ : R →+* S}
  {X : Ch R} {Y : Ch S} {A : Ch K} {r m s : ℕ} {I : Ideal R}

def Bundle (X : Ch R) (I : Ideal R) (m : ℕ) : Prop :=
  ∀ {K : Type u} [Field K] (σ : R →+* K), ¬ I ≤ RingHom.ker σ →
    ∃ A : Ch K, Nonempty (Base σ X A) ∧ A.RankAt m

lemma Bundle.high (h : X.Bundle I m) : (lam X (m+1)).On I := by
  intro K _ σ A a he
  obtain ⟨Y,⟨b⟩,hy⟩ := h σ he
  exact ((b.exterior _).iso a).acyclic hy.high

lemma Base.acyclic_local [IsLocalRing R] [IsNoetherianRing R] {Y : Ch (ResidueField R)}
    (a : Base (residue R) X Y) (h : Y.Acyclic) : X.Acyclic :=
  acyclic_residue X ((a.iso (Base.canonical _ _)).acyclic h)

namespace Frame.Suitable
variable [IsLocalRing R] {x : Fin r → X.V}
    (hx : Suitable X x) (h : X.On (maximalIdeal R)) (b : X.Balanced)
    (hs : s ≤ 1) (e : r + m = half X)

include hx hs e
lemma local_rank {σ : R →+* K} (a : Base σ X A)
    (hh : ¬maximalIdeal R ≤ RingHom.ker σ) (ha : A.Acyclic) (t : K) :
    (stage A s t (a.f ∘ x)).RankAt m := by
  have he : r + m = half A := e.trans a.half_dim.symm
  by_cases ht : t=0
  · subst t;exact stage_zero hs he ha (hx.punctured a hh 0 none)
  exact stage_unit hs he ⟨A,.refl _,ha⟩ ht (hx.punctured a hh t⁻¹ (some ⟨s,by omega⟩))

include h in
lemma fiber_zero : (stage X s 0 x).Bundle (maximalIdeal R) m := by
  intro K _ σ hh
  let a := Base.canonical σ X
  exact ⟨_,⟨stageBase a s 0 x (map_zero _) (fun _ => rfl)⟩,
    hx.local_rank hs e a hh (h _ _ a hh) 0⟩

include h in
lemma move_stage (v : Index (maximalIdeal R)) :
    v.val (lam (stage X s 0 x) (m+1)) = v.val (lam (stage X s 1 x) (m+1)) := by
  let D := Base.expand (C : R →+* polys R) X
  let d := Base.canonical (C : R →+* polys R) X
  let F := stage D s Polynomial.X (d.f ∘ x)
  have hf : F.Bundle (along (maximalIdeal R)) m := by
    intro K _ σ hh
    let a := Base.canonical σ D
    let c := d.thenBase a
    have hk := mt (along_ker _ _).mpr hh
    exact ⟨_,⟨stageBase a s Polynomial.X (d.f ∘ x) rfl (fun _ => rfl)⟩,
      hx.local_rank hs e c hk (h _ _ c hk) _⟩
  have atv (t : R) : Nonempty (Base (atVal t) F (stage X s t x)) := by
    obtain ⟨a,ha⟩ := d.eval t
    exact ⟨stageBase a s _ _ (by simp [atVal]) (fun i => ha (x i))⟩
  exact v.move ⟨_,hf.high,(atv 0).some.exterior _,(atv 1).some.exterior _⟩

include b in
lemma move_scale (v : Index (maximalIdeal R)) :
    v.val (lam (stage X s 1 (scale X s 0 ∘ x)) (m+1)) =
      v.val (lam (stage X s 1 x) (m+1)) := by
  let D := Base.expand (C : R →+* polys R) X
  let d := Base.canonical (C : R →+* polys R) X
  let y := scale D s Polynomial.X ∘ d.f ∘ x
  let F := stage D s 1 y
  have hf : F.Bundle (along (maximalIdeal R)) m := by
    intro K _ σ hh
    let a := Base.canonical σ D
    let c := d.thenBase a
    have hk := mt (along_ker _ _).mpr hh
    refine ⟨_,⟨stageBase a s 1 y (map_one _) (y:=scale _ s (σ Polynomial.X) ∘ c.f ∘ x)
      (fun _ => scale_base a _ _ _)⟩,?_⟩
    exact scale_rank hs (e.trans c.half_dim.symm) (b.base c)
      (hx.punctured c hk _ (some ⟨s,by omega⟩))
  obtain ⟨a,ha⟩ := d.eval 0
  obtain ⟨c,hc⟩ := d.eval 1
  have h₀ : Base (atVal 0) F (stage X s 1 (scale X s 0 ∘ x)) :=
    stageBase a s 1 y (map_one _) (by
      intro i; refine (scale_base a s Polynomial.X (d.f (x i))).trans ?_
      rw [ha,show atVal (0:R) Polynomial.X = 0 by simp [atVal]];rfl)
  have h₁ : Base (atVal 1) F (stage X s 1 x) := stageBase c s 1 y (map_one _) (by
    intro i;refine (scale_base c s Polynomial.X (d.f (x i))).trans ?_
    rw [hc,show atVal (1:R) Polynomial.X = 1 by simp [atVal],scale_one])
  exact v.move ⟨_,hf.high,h₀.exterior _,h₁.exterior _⟩

include b in
lemma endpoint [IsNoetherianRing R] :
    (lam (stage X s 1 (scale X s 0 ∘ x)) (m+1)).Acyclic := by
  let A := Base.expand (residue R) X
  let a := Base.canonical (residue R) X
  let z := scale A s 0 ∘ a.f ∘ x
  let c := stageBase a s 1 (scale X s 0 ∘ x) (map_one _) (y:=z) (by
    intro i; simp only [z,Function.comp_apply,scale_base,map_zero];rfl)
  apply (c.exterior _).acyclic_local
  apply RankAt.high
  apply scale_rank hs (e.trans a.half_dim.symm) (b.base a)
  simpa only [Function.comp_def,probe_apply,zero_smul,add_zero] using hx.closed s hs

include h b in
lemma vanish [IsNoetherianRing R] (v : Index (maximalIdeal R)) :
    v.val (lam (stage X s 0 x) (m+1)) = 0 := by
  rw [hx.move_stage h hs e v,←hx.move_scale b hs e v,v.zero (hx.endpoint b hs e)]

end Frame.Suitable
end Serre.Ch
end
end

section
open Function Module IsLocalRing Polynomial
universe u
noncomputable section
namespace Serre.Ch
open DK Stack
variable {R S K : Type u} [CommRing R] [CommRing S] [Field K] {σ : R →+* S}
  {X Y : Ch R} {A B : Ch S} {r m : ℕ} {I : Ideal R}

lemma On.append_left (h : X.On I) (k : (lam Y m).On I) : (lam (duo X Y) m).On I := by
  intro K _ σ D d e
  let a := Base.canonical σ X
  let b := Base.canonical σ Y
  have hl := k _ _ (b.exterior _) e
  have hc := (h _ _ a e).rel (Base.expand σ Y) m
  apply (((a.duoBase b).exterior _).iso d).acyclic
  intro n
  have := hl n
  exact ((map_lam m (snd _ _)).bij_of_cone hc n).1.subsingleton

lemma On.append_right (h : Y.On I) (k : (lam X m).On I) : (lam (duo X Y) m).On I :=
  ((duo_swap _ _).exterior _).on (h.append_left k)

def timesIso (X : Ch K) (t : K) (ht : t ≠ 0) : X.Iso X :=
  ⟨LinearEquiv.ofLinearMap (t • LinearMap.id) (t⁻¹ • LinearMap.id)
    (by ext x;simp [smul_inv_smul₀ ht]) (by ext x;simp [inv_smul_smul₀ ht]),X.mult t⟩

namespace Columns
variable (a : Columns X r) (b : Columns Y r)

def change (f : Base σ X A) : Columns A r :=
  ⟨f.f ∘ a.vec,fun i => f.deg (a.at0 i)⟩

def mix (t : R) : Columns (duo X Y) r :=
  ⟨fun i => (t • a.vec i,b.vec i),fun i => duo_at.mpr ⟨(a.at0 i).smul _,b.at0 i⟩⟩

def mixBase {c : Columns A r} {d : Columns B r} (f : Base σ X A) (g : Base σ Y B)
    (e : ∀ i, f.f (a.vec i) = c.vec i) (l : ∀ i, g.f (b.vec i) = d.vec i) (t : R)
    {u : S} (he : σ t = u) :
    Base σ (a.mix b t).obj (c.mix d u).obj :=
  base _ _ (f.duoBase g) (fun i => Prod.ext
    ((map_smulₛₗ f.f t (a.vec i)).trans (by rw [e,he];rfl)) (l i))

def mixZero : (a.mix b 0).obj.Iso (duo X b.obj) :=
  ((a.mix b 0).congr (onRight X b) (Iso.refl _)
    (fun i => Prod.ext (zero_smul _ _) rfl)).trans (rightIso _ _)

def mixUnit {X Y : Ch K} (a : Columns X r) (b : Columns Y r) (t : K) (ht : t ≠ 0) :
    (a.mix b 1).obj.Iso (a.mix b t).obj :=
  (a.mix b 1).congr _ ((timesIso X t ht).prod (Iso.refl _))
    (fun i => Prod.ext (congrArg (t • ·) (one_smul K (a.vec i))) rfl)

lemma eliminate (v : Index I) (h : X.On I) (k : (lam b.obj m).On I)
    (ha : (lam (a.mix b 1).obj m).On I) :
    v.val (lam (duo X b.obj) m) = v.val (lam (a.mix b 1).obj m) := by
  let f := Base.canonical (C : R →+* polys R) X
  let g := Base.canonical (C : R →+* polys R) Y
  let D := ((a.change f).mix (b.change g) Polynomial.X).obj
  have hd : (lam D m).On (along I) := by
    intro K _ σ A l he
    let p := Base.canonical σ (Base.expand (C : R →+* polys R) X)
    let q := Base.canonical σ (Base.expand (C : R →+* polys R) Y)
    let c := f.thenBase p
    let d := g.thenBase q
    have hi := mt (along_ker I σ).mpr he
    let u := a.change c
    let w := b.change d
    let r := (a.change f).mixBase (b.change g) (c:=u) (d:=w) p q
      (fun _ => rfl) (fun _ => rfl) Polynomial.X rfl
    apply ((r.exterior m).iso l).acyclic
    by_cases hx : σ Polynomial.X = 0
    · rw [hx]
      let y := a.mixBase b (c:=u) (d:=w) c d (fun _ => rfl) (fun _ => rfl) 0 (map_zero _)
      exact ((a.mixZero b).symm.exterior m).on (h.append_left k) _ _ (y.exterior _) hi
    · let y := a.mixBase b (c:=u) (d:=w) c d (fun _ => rfl) (fun _ => rfl) 1 (map_one _)
      exact ((u.mixUnit w _ hx).exterior _).acyclic (ha _ _ (y.exterior _) hi)
  have hv (t : R) : Nonempty (Base (atVal t) D (a.mix b t).obj) := by
    obtain ⟨p,hp⟩ := f.eval t
    obtain ⟨q,hq⟩ := g.eval t
    exact ⟨(a.change f).mixBase (b.change g) p q (fun _ => hp _) (fun _ => hq _)
      Polynomial.X (by simp [atVal])⟩
  rw [←v.iso ((a.mixZero b).exterior m)]
  exact v.move ⟨_,hd,(hv 0).some.exterior _,(hv 1).some.exterior _⟩

end Columns
end Serre.Ch
end
end

section
open Function Module IsLocalRing Polynomial
universe u
noncomputable section
namespace Serre.Ch
open DK Stack
variable {R : Type u} [CommRing R] {X Y Z : Ch R} {I : Ideal R} {r m : ℕ}

lemma Index.remove_acyclic (v : Index I) (h : (lam X r).On I) (k : Y.Acyclic) :
    v.val (lam (duo X Y) r) = v.val (lam X r) :=
  v.invariant _ (On.append_right (k.on _) h) h (k.first _ _)

lemma Index.rel_split (v : Index I) (h : X.On I) (k : (lam Y r).Acyclic) (l : Z.Acyclic)
    (q : (lam (duo X Y) r).On I) :
    v.val (rel X (duo Y Z) r) = -v.val (lam (duo X Y) r) := by
  have ha : (lam (duo Y Z) r).On I := On.append_right (l.on _) (k.on _)
  rw [v.cone_val _ (h.append_left ha) ha,v.remove_acyclic (k.on _) l,v.zero k,zero_sub,
    ←v.iso ((duo_assoc X Y Z).exterior _),v.remove_acyclic q l]

lemma Index.rel_shape [IsLocalRing R] (v : Index I) (h : X.On I)
    {K : Type u} [Field K] {σ : R →+* K} {A : Ch K} (a : Base σ Y A) (ha : A.RankAt m) :
    v.val (rel X Y (m+1)) = -v.val (lam (pad X m) (m+1)) := by
  obtain ⟨Z,hz,he⟩ := a.shape ha.1
  rw [ha.2] at he
  have ht : (lam (trivial R m) (m+1)).Acyclic :=
    (oneRes R _).large (by rw [finrank_pi,Fintype.card_fin];omega)
  rw [v.rel_same h he]
  exact v.rel_split h ht hz (h.append_left (ht.on _))

namespace Stack

def front (X : Ch R) (x : Fin r → X.V) : Columns X r :=
  ⟨X.p 0 ∘ x,fun _ => X.at_p _ _⟩

def frontIso (X : Ch R) (x : Fin r → X.V) :
    (stage X 0 0 x).Iso (((front X x).mix (cols X 1 0 x) 1).obj) :=
  (cols X 0 0 x).congr _ (Stack.split X) (by
    intro i
    change splitRows X (put X 0 0 0 (x i)) = (1 • X.p 0 (x i),put X 1 0 0 (x i))
    rw [split_put,one_smul])

end Stack
namespace Frame.Suitable
variable [IsLocalRing R] [IsNoetherianRing R] {x : Fin r → X.V} (hx : Suitable X x)

include hx
lemma relative (v : Index (maximalIdeal R)) (h : X.On (maximalIdeal R)) (b : X.Balanced)
    (e : r + m = half X) : v.val (rel X (stage X 1 0 x) (m+1)) = 0 := by
  have ha : (lam (stage X 0 0 x) (m+1)).On (maximalIdeal R) :=
    Bundle.high (hx.fiber_zero h (by decide) e)
  have hk : (lam (stage X 1 0 x) (m+1)).On (maximalIdeal R) :=
    Bundle.high (hx.fiber_zero h (by decide) e)
  have hv := (front X x).eliminate (cols X 1 0 x) v h hk
    (((frontIso X x).exterior _).on ha)
  rw [v.cone_val _ (h.append_left hk) hk,hx.vanish h b (by decide) e v,
    hv,←v.iso ((frontIso X x).exterior _),hx.vanish h b (by decide) e v,sub_zero]

end Frame.Suitable

namespace Index
variable (v : Index I)

lemma vacuous (he : ∀ {K : Type u} [Field K] (σ : R →+* K), I ≤ RingHom.ker σ)
    (X : Ch R) (Y : Ch R) (e : X.Same Y) (r : ℕ) (hr : 0<r) :
    v.val (lam X r) = v.val (lam Y r) := by
  have hv (Z : Ch R) : v.val (lam Z.bare r) = v.val (lam Z r) := by
    obtain ⟨D,⟨b⟩,⟨c⟩⟩ := varies Z
    have hd : D.On (along I) := by
      intro K _ τ _ _ h
      exact False.elim (h ((along_ker _ τ).mpr (he _)))
    exact v.move ((Family.mk D hd b c).exterior r hr)
  rw [←hv,←hv Y]
  obtain ⟨l⟩ := e
  exact v.iso (l.exterior _)

lemma pad_stable [IsLocalRing R] (h : X.On I) (k : Y.Acyclic) (m : ℕ) :
    v.val (lam (pad (duo X Y) m) (m+1)) = v.val (lam (pad X m) (m+1)) := by
  let e := ((duo_assoc X Y (trivial R m)).trans ((Iso.refl X).prod (duo_swap _ _))).trans
    (duo_assoc X (trivial R m) Y).symm
  have hq : (lam (pad X m) (m+1)).On I := by
    have h' : (lam (pad X m) (0+m+1)).On I := h.pad_lam m 0
    rwa [zero_add] at h'
  exact (v.iso (e.exterior _)).trans (v.remove_acyclic hq k)

end Index
end Serre.Ch
end
end

section
open Function Module IsLocalRing Polynomial
universe u
noncomputable section
namespace Serre.Ch
open DK Stack
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  {X : Ch R} {m : ℕ}

namespace Index
variable (v : Index (maximalIdeal R))

lemma upper_large (h : X.On (maximalIdeal R)) (b : X.Balanced)
    (hd : ringKrullDim R ≤ (m : WithBot ℕ∞)) (hm : m ≤ half X) :
    v.val (lam (pad X m) (m+1)) = 0 := by
  by_cases ht : ∀ (K : Type u) [Field K] (σ : R →+* K), maximalIdeal R ≤ RingHom.ker σ
  · obtain ⟨Y,e,hy⟩ := b
    have he := v.vacuous (fun {_} _ => ht _) _ _ (e.prod (Same.refl (trivial R m))) (m+1) (by omega)
    have hk : (lam (trivial R m) (m+1)).Acyclic :=
      (oneRes R _).large (by rw [finrank_pi,Fintype.card_fin];omega)
    exact he.trans ((v.invariant _ (On.append_left (hy.on _) (hk.on _)) (hk.on _) (hy.rel _ _)).trans
      (v.zero hk))
  push Not at ht
  obtain ⟨K,_,σ,hσ⟩ := ht
  have he : half X - m + m = half X := Nat.sub_add_cancel hm
  obtain ⟨x,hx⟩ := Frame.suitable h b hd he.le
  obtain ⟨A,⟨a⟩,ha⟩ := hx.fiber_zero h (s:=1) (by decide) he σ hσ
  have ht := hx.relative v h b he
  rwa [v.rel_shape h a ha,neg_eq_zero] at ht

theorem upper (hd : ringKrullDim R ≤ (m : WithBot ℕ∞)) : v.Upper m := by
  intro X h b
  let D := (Map.id (trivial R m)).cone
  have k : D.Acyclic := Map.cone_of_id _
  have hm : m ≤ half (duo X D) := by
    have := total_free X
    change m ≤ finrank R (X.V × ((Fin m → R) × (Fin m → R))) / 2
    rw [finrank_prod,finrank_prod,finrank_pi,Fintype.card_fin];omega
  have hl : (duo X D).Balanced := by
    obtain ⟨Y,hy,t⟩ := b
    exact ⟨_,hy.prod (Same.refl D),(duo_seq _ _).acyclic t k⟩
  exact (v.pad_stable h k m).symm.trans (v.upper_large (h.prod (k.on _)) hl hd hm)

end Index

theorem vanishing_index {S : Type u} [CommRing S] [IsRegularLocalRing S]
    {F : Ch S} {Q : Ideal S} [Q.IsPrime] {σ : S →+* R}
    (u : Index (maximalIdeal S)) (hu : Standard u)
    (v : Index (maximalIdeal R)) (h : F.On Q) (a : Base σ F X)
    (e : maximalIdeal R ≤ (Q.map σ).radical)
    (hd : ringKrullDim (S ⧸ Q) + ringKrullDim R < ringKrullDim S) : v.val X = 0 := by
  obtain ⟨d,he⟩ := ringKrullDim_quotient_eq_natCast (⊥ : Ideal R) bot_ne_top
  rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot R)] at he
  rw [he] at hd
  exact (v.upper he.le).vanish u hu h a e hd

end Serre.Ch
end
end

section
open Function Module Submodule
open scoped ENNReal
universe u
noncomputable section
namespace Serre

structure Density (D : Type u) [Ring D] where
  val : ∀ (M : Type u) [AddCommGroup M] [Module D M], ℝ≥0∞
  zero : ∀ (M : Type u) [AddCommGroup M] [Module D M] [Subsingleton M], val M = 0
  sum : ∀ {A B C : Type u} [AddCommGroup A] [Module D A] [AddCommGroup B] [Module D B]
    [AddCommGroup C] [Module D C] (f : A →ₗ[D] B) (g : B →ₗ[D] C),
      Injective f → Surjective g → Exact f g → val B = val A + val C
  exhaust : ∀ {M : Type u} [AddCommGroup M] [Module D M] (p : ℕ → Submodule D M),
    Monotone p → (∀ x, ∃ i, x ∈ p i) → val M ≤ ⨆ i, val (p i)

namespace Density
variable {D : Type u} [Ring D] (v : Density D)
  {A B C : Type u} [AddCommGroup A] [Module D A] [AddCommGroup B] [Module D B]
    [AddCommGroup C] [Module D C]

lemma at_iso (e : A ≃ₗ[D] B) : v.val A = v.val B := by
  have hs := v.sum (⊥ : Submodule D A).subtype e.toLinearMap (subtype_injective _)
    e.surjective (by rw [LinearMap.exact_iff,range_subtype,LinearMap.ker_eq_bot.mpr e.injective])
  rw [v.zero (⊥ : Submodule D A),zero_add] at hs;exact hs

lemma at_top (A : Type u) [AddCommGroup A] [Module D A] :
    v.val (⊤ : Submodule D A) = v.val A := v.at_iso (Submodule.topEquiv)

lemma bound (f : A →ₗ[D] B) (hi : Injective f) : v.val A ≤ v.val B := by
  rw [v.sum f (LinearMap.range f).mkQ hi (mkQ_surjective _) (by
    intro b; exact Quotient.mk_eq_zero _)]
  exact le_self_add

lemma factor (f : A →ₗ[D] B) (hs : Surjective f) : v.val B ≤ v.val A := by
  rw [v.sum (LinearMap.ker f).subtype f (subtype_injective _) hs (by
    rw [LinearMap.exact_iff,range_subtype])]
  exact le_add_self

lemma mono {U V : Submodule D A} (h : U ≤ V) : v.val U ≤ v.val V :=
  v.bound (inclusion h) (inclusion_injective h)

lemma quotient (P : Submodule D A) : v.val A = v.val P + v.val (A ⧸ P) :=
  v.sum _ _ (subtype_injective P) (mkQ_surjective _) (by rw [LinearMap.exact_iff,range_subtype,ker_mkQ])

lemma ker_range (f : A →ₗ[D] B) : v.val A = v.val (LinearMap.ker f) + v.val (LinearMap.range f) :=
  (v.quotient _).trans (by rw [v.at_iso f.quotKerEquivRange])

lemma middle (f : A →ₗ[D] B) (g : B →ₗ[D] C) (ex : Exact f g) :
    v.val B = v.val (LinearMap.range f) + v.val (LinearMap.range g) := by
  rw [v.ker_range g,LinearMap.exact_iff.mp ex]

lemma lower (f : A →ₗ[D] B) : v.val (LinearMap.range f) ≤ v.val A :=
  v.factor f.rangeRestrict (by rintro ⟨_,x,rfl⟩;exact ⟨x,rfl⟩)
lemma upper (f : A →ₗ[D] B) : v.val (LinearMap.range f) ≤ v.val B :=
  v.bound _ (subtype_injective _)
lemma middle_le (f : A →ₗ[D] B) (g : B →ₗ[D] C) (ex : Exact f g) :
    v.val B ≤ v.val A + v.val C := by
  rw [v.middle f g ex]
  exact add_le_add (v.lower _) (v.upper _)

abbrev amt (A : Type u) [AddCommGroup A] [Module D A] : ℝ := (v.val A).toReal

lemma sandwich (f : A →ₗ[D] B) (g : B →ₗ[D] C) (ex : Exact f g)
    (h : v.val B ≠ ∞) :
    v.amt B = v.amt (LinearMap.range f) + v.amt (LinearMap.range g) := by
  unfold amt
  rw [v.middle f g ex]
  exact ENNReal.toReal_add (ne_top_of_le_ne_top h (v.upper f)) (ne_top_of_le_ne_top h (v.lower g))

lemma prod (A B : Type u) [AddCommGroup A] [Module D A] [AddCommGroup B] [Module D B] :
    v.val (A × B) = v.val A + v.val B :=
  v.sum _ _ LinearMap.inl_injective LinearMap.snd_surjective .inl_snd

lemma chain (p : ℕ → Submodule D A) (h : Monotone p) (he : ∀ x, ∃ i, x ∈ p i) :
    v.val A = ⨆ i, v.val (p i) :=
  le_antisymm (v.exhaust _ h he) (iSup_le fun _ => v.bound _ (subtype_injective _))

lemma eventually_max (f : ℕ → ℕ∞) (N : ℕ) (h : ∀ n, f n ≤ N) :
    ∃ n, ∀ i, f i ≤ f n := by
  induction N with
  | zero =>
    exact ⟨0, fun i => (h i).trans (by simp)⟩
  | succ n ih =>
    by_cases he : ∃ i, f i = n+1
    · obtain ⟨i,hi⟩ := he
      exact ⟨i,fun j => by rw [hi,←Nat.cast_succ];exact h j⟩
    apply ih
    intro i
    obtain ⟨x,hx⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by simp) (h i))
    have hw : x ≤ n+1 := by exact_mod_cast hx.trans_le (h i)
    have hn : x ≠ n+1 := fun e => he ⟨i,by rw [←hx,e,Nat.cast_succ]⟩
    rw [←hx];exact_mod_cast Nat.le_of_lt_succ (lt_of_le_of_ne hw hn)

lemma length_exhaust (p : ℕ → Submodule D A) (h : Monotone p) (he : ∀ x, ∃ i, x ∈ p i) :
    (Module.length D A : ℝ≥0∞) ≤ ⨆ i, (Module.length D (p i) : ℝ≥0∞) := by
  let b := ⨆ i, (Module.length D (p i) : ℝ≥0∞)
  by_cases hb : b = ∞
  · exact le_top.trans hb.ge
  obtain ⟨n,hn⟩ := exists_nat_gt b.toReal
  have hm (i) : Module.length D (p i) ≤ n := by
    have hi : (Module.length D (p i) : ℝ≥0∞) ≤ b := le_iSup (fun j => (Module.length D (p j) : ℝ≥0∞)) i
    apply ENat.toENNReal_strictMono.le_iff_le.mp
    apply hi.trans
    apply (ENNReal.toReal_le_toReal hb (by simp)).mp
    simpa using hn.le
  obtain ⟨i,hi⟩ := eventually_max _ n hm
  have hf : p i = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨j,hj⟩ := he x
    let f := inclusion (h (le_max_left i j))
    let U := LinearMap.range f
    have hw := Module.length_eq_add_of_exact f U.mkQ (inclusion_injective _) (mkQ_surjective _)
      (by intro x;exact Quotient.mk_eq_zero _)
    have hg := hi (max i j)
    rw [hw] at hg
    have ht : Module.length D (p i) ≠ ⊤ := ne_top_of_le_ne_top (by simp) (hm i)
    have hz : Module.length D (p (max i j) ⧸ U) = 0 := by
      exact le_zero_iff.mp ((ENat.add_le_add_iff_left ht).mp (by rwa [add_zero]))
    have := Module.length_eq_zero_iff.mp hz
    let y : p (max i j) := ⟨x,h (le_max_right _ _) hj⟩
    obtain ⟨z,hz⟩ := (show y ∈ U from (Quotient.mk_eq_zero U).mp (Subsingleton.elim _ _))
    exact (show z.val = x from congrArg Subtype.val hz) ▸ z.property
  have hle := le_iSup (fun j => (Module.length D (p j) : ℝ≥0∞)) i
  rwa [hf,Module.length_top] at hle

def ordinary (D : Type u) [Ring D] : Density D where
  val M _ _ := Module.length D M
  zero := by intros;simp
  sum := by intros;rw [Module.length_eq_add_of_exact ‹_› ‹_› ‹_› ‹_› ‹_›,ENat.toENNReal_add]
  exhaust := length_exhaust

end Density
end Serre
end
end

section
open Function TensorProduct
universe u
noncomputable section
namespace Serre

structure Plain (R : Type u) [Ring R] where
  V : Type u
  [add : AddCommGroup V]
  [mod : Module R V]
  top : ℕ
  p : ℕ → V →ₗ[R] V
  pp : ∀ i j x, p i (p j x) = if i = j then p j x else 0
  total : ∀ x, ∑ i ∈ Finset.range (top+1), p i x = x
  d : V →ₗ[R] V
  dd : ∀ x, d (d x) = 0
  dz : ∀ x, d (p 0 x) = 0
  ds : ∀ i x, d (p (i+1) x) = p i (d x)

instance Plain.instAdd {R : Type u} [Ring R] (obj : Plain R) : AddCommGroup obj.V := obj.add
instance Plain.instMod {R : Type u} [Ring R] (obj : Plain R) : Module R obj.V := obj.mod

namespace Plain
variable {R : Type u} [Ring R] {X Y Z : Plain R}

def At (X : Plain R) (i : ℕ) (x : X.V) : Prop := X.p i x = x

lemma at_p (X : Plain R) (i : ℕ) (x : X.V) : X.At i (X.p i x) := by
  simp [At,pp]

lemma At.apply {j : ℕ} {x : X.V} (h : X.At j x) (i : ℕ) :
    X.p i x = if i = j then x else 0 := by
  conv => lhs; rhs; rw [← show X.p j x = x from h]
  rw [pp, show X.p j x = x from h]

lemma At.zero_of_ne {i j : ℕ} {x : X.V} (h : X.At j x) (hne : i ≠ j) :
    X.p i x = 0 := by rw [h.apply,if_neg hne]

lemma high (X : Plain R) {i : ℕ} (hi : X.top < i) (x : X.V) : X.p i x = 0 := by
  conv => lhs; rhs; rw [← X.total x]
  rw [map_sum]
  exact Finset.sum_eq_zero fun j hj => (X.at_p j x).zero_of_ne (by
    rw [Finset.mem_range] at hj
    omega)

lemma At.high {j : ℕ} {x : X.V} (h : X.At j x) (hj : X.top < j) : x = 0 :=
  (show X.p j x = x from h).symm.trans (X.high hj x)

lemma at_zero (X : Plain R) (i : ℕ) : X.At i 0 := map_zero _
lemma At.add {i : ℕ} {x y : X.V} (hx : X.At i x) (hy : X.At i y) : X.At i (x+y) := by
  unfold At at *
  rw [map_add,hx,hy]
lemma At.neg {i : ℕ} {x : X.V} (hx : X.At i x) : X.At i (-x) := by
  unfold At at *
  rw [map_neg,hx]
lemma At.sub {i : ℕ} {x y : X.V} (hx : X.At i x) (hy : X.At i y) : X.At i (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg
lemma At.smul {i : ℕ} {x : X.V} (hx : X.At i x) (a : R) : X.At i (a • x) := by
  unfold At at *
  rw [map_smul,hx]
lemma At.d {i : ℕ} {x : X.V} (hx : X.At (i+1) x) : X.At i (X.d x) := by
  unfold At at *
  rw [← ds,hx]
lemma At.d_zero {x : X.V} (hx : X.At 0 x) : X.d x = 0 := by
  exact (congrArg X.d (show X.p 0 x = x from hx)).symm.trans (X.dz x)
lemma At.d_pred {i : ℕ} {x : X.V} (hx : X.At i x) : X.At (i-1) (X.d x) := by
  cases i with
  | zero => rw [hx.d_zero]; exact X.at_zero _
  | succ _ => exact hx.d

lemma induction (X : Plain R) (P : X.V → Prop) (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x+y)) (h : ∀ i x, X.At i x → P x)
    (x : X.V) : P x := by
  rw [← X.total x]
  exact Finset.sum_induction _ _ (fun x y hx hy => hadd x y hx hy) h0
    (fun i _ => h i _ (X.at_p i x))

lemma lin_ext {A : Type u} [AddCommGroup A] [Module R A] (X : Plain R)
    {f g : X.V →ₗ[R] A} (h : ∀ i x, X.At i x → f x = g x) : f = g := by
  ext x
  exact X.induction (fun y => f y = g y) (by simp)
    (fun x y hx hy => by rw [map_add,map_add,hx,hy]) h x

def G (X : Plain R) (i : ℕ) : Submodule R X.V := LinearMap.range (X.p i)
lemma mem_G {i : ℕ} {x : X.V} : x ∈ X.G i ↔ X.At i x := by
  constructor
  · rintro ⟨x,rfl⟩
    exact X.at_p _ _
  · intro h
    exact ⟨x,h⟩

def projG (X : Plain R) (i : ℕ) : X.V →ₗ[R] X.G i := LinearMap.rangeRestrict (X.p i)
lemma retract (X : Plain R) (i : ℕ) : (X.projG i).comp (X.G i).subtype = LinearMap.id := by
  ext x
  exact mem_G.mp x.property
structure Map (X Y : Plain R) (f : X.V →ₗ[R] Y.V) : Prop where
  deg : ∀ i x, X.At i x → Y.At i (f x)
  comm : ∀ x, Y.d (f x) = f (X.d x)

lemma Map.p {f : X.V →ₗ[R] Y.V} (hf : X.Map Y f) (i : ℕ) (x : X.V) :
    Y.p i (f x) = f (X.p i x) := by
  refine X.induction (fun y => Y.p i (f y) = f (X.p i y)) (by simp)
    (fun a b ha hb => by simp only [map_add,ha,hb]) ?_ x
  intro j y hy
  rw [(hf.deg j y hy).apply,hy.apply]
  split <;> simp

lemma Map.comp {f : X.V →ₗ[R] Y.V} {g : Y.V →ₗ[R] Z.V}
    (hg : Y.Map Z g) (hf : X.Map Y f) : X.Map Z (g.comp f) := by
  exact ⟨fun i x h => hg.deg _ _ (hf.deg _ _ h),fun x => by simp [hg.comm,hf.comm]⟩

lemma Map.id (X : Plain R) : X.Map X LinearMap.id := ⟨fun _ _ h => h,fun _ => rfl⟩
lemma Map.zero (X Y : Plain R) : X.Map Y 0 := ⟨fun i _ _ => Y.at_zero i,fun _ => (map_zero _).trans
    (LinearMap.zero_apply _).symm⟩

lemma Map.add {f g : X.V →ₗ[R] Y.V} (hf : X.Map Y f) (hg : X.Map Y g) : X.Map Y (f+g) :=
  ⟨fun i x h => (hf.deg i x h).add (hg.deg i x h),fun _ => by simp [hf.comm,hg.comm]⟩
lemma Map.sub {f g : X.V →ₗ[R] Y.V} (hf : X.Map Y f) (hg : X.Map Y g) : X.Map Y (f-g) :=
  ⟨fun i x h => (hf.deg i x h).sub (hg.deg i x h),fun _ => by simp [hf.comm,hg.comm]⟩
lemma Map.inv {e : X.V ≃ₗ[R] Y.V} (hf : X.Map Y e.toLinearMap) : Y.Map X e.symm.toLinearMap := by
  constructor
  · intro i x hx
    apply e.injective
    change e (X.p i (e.symm x)) = e (e.symm x)
    rw [show e (X.p i _) = Y.p i (e (e.symm x)) from (hf.p i (e.symm x)).symm,
      LinearEquiv.apply_symm_apply]
    exact hx
  · intro x
    apply e.injective
    change e (X.d (e.symm x)) = e (e.symm _)
    rw [show e (X.d _) = _ from (hf.comm (e.symm x)).symm]
    simp

structure Iso (X Y : Plain R) where
  e : X.V ≃ₗ[R] Y.V
  hom : X.Map Y e.toLinearMap

def Iso.refl (X : Plain R) : X.Iso X := ⟨LinearEquiv.refl _ _, Map.id X⟩
def Iso.symm (e : X.Iso Y) : Y.Iso X := ⟨e.e.symm,e.hom.inv⟩
def Iso.trans (e : X.Iso Y) (f : Y.Iso Z) : X.Iso Z :=
  ⟨e.e.trans f.e,f.hom.comp e.hom⟩
def cycles (X : Plain R) (n : ℕ) : Submodule R X.V := X.G n ⊓ LinearMap.ker X.d

lemma mem_cycles {i : ℕ} {x : X.V} : x ∈ X.cycles i ↔ X.At i x ∧ X.d x = 0 := by
  rw [cycles,Submodule.mem_inf,mem_G,LinearMap.mem_ker]

lemma cyc_at {i : ℕ} (x : X.cycles i) : X.At i x.val := (mem_cycles.mp x.property).1
lemma cyc_d {i : ℕ} (x : X.cycles i) : X.d x.val = 0 := (mem_cycles.mp x.property).2

def bdy (X : Plain R) (n : ℕ) : Submodule R (X.cycles n) :=
  (LinearMap.range X.d).comap (X.cycles n).subtype

abbrev H (X : Plain R) (n : ℕ) := X.cycles n ⧸ X.bdy n

def cl (X : Plain R) (n : ℕ) : X.cycles n →ₗ[R] X.H n := (X.bdy n).mkQ

lemma cl_surj (X : Plain R) (n : ℕ) : Surjective (X.cl n) := (X.bdy n).mkQ_surjective

lemma cl_zero {n : ℕ} (x : X.cycles n) : X.cl n x = 0 ↔ ∃ y, X.d y = x.val :=
  Submodule.Quotient.mk_eq_zero _

lemma cl_eq {n : ℕ} (x y : X.cycles n) : X.cl n x = X.cl n y ↔ ∃ z, X.d z = x.val - y.val := by
  rw [← sub_eq_zero,← map_sub,cl_zero]
  rfl

lemma cl_zero_at {n : ℕ} (x : X.cycles n) :
    X.cl n x = 0 ↔ ∃ y, X.At (n+1) y ∧ X.d y = x.val := by
  rw [cl_zero]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨_, X.at_p (n+1) y, by rw [ds,hy]; exact cyc_at x⟩
  · rintro ⟨y,_,hy⟩
    exact ⟨y,hy⟩

lemma H_subsingleton_iff (X : Plain R) (n : ℕ) :
    Subsingleton (X.H n) ↔ ∀ x, X.At n x → X.d x = 0 → ∃ y, X.d y = x := by
  constructor
  · intro h x hx hd
    exact (cl_zero (X := X) (n := n) ⟨x,mem_cycles.mpr ⟨hx,hd⟩⟩).mp (Subsingleton.elim _ _)
  · intro h
    refine (subsingleton_iff_forall_eq 0).mpr ?_
    intro x
    obtain ⟨z,rfl⟩ := X.cl_surj n x
    exact (cl_zero z).mpr (h z.val (cyc_at z) (cyc_d z))

lemma H_high (X : Plain R) {n : ℕ} (hn : X.top < n) : Subsingleton (X.H n) :=
  (X.H_subsingleton_iff n).mpr fun x hx _ => ⟨0, by rw [map_zero,hx.high hn]⟩

def Acyclic (X : Plain R) : Prop := ∀ n, Subsingleton (X.H n)
def Map.onCycles {f : X.V →ₗ[R] Y.V} (hf : X.Map Y f) (n : ℕ) :
    X.cycles n →ₗ[R] Y.cycles n :=
  (f.comp (X.cycles n).subtype).codRestrict (Y.cycles n) fun x =>
    mem_cycles.mpr ⟨hf.deg _ _ (cyc_at x), by
      change Y.d (f x.val) = 0
      rw [hf.comm,cyc_d,map_zero]⟩

@[simp] lemma Map.onCycles_val {f : X.V →ₗ[R] Y.V} (hf : X.Map Y f) (n : ℕ)
    (x : X.cycles n) : (hf.onCycles n x).val = f x.val := rfl

def Map.onH {f : X.V →ₗ[R] Y.V} (hf : X.Map Y f) (n : ℕ) : X.H n →ₗ[R] Y.H n :=
  (X.bdy n).liftQ ((Y.cl n).comp (hf.onCycles n)) (by
    intro x hx
    obtain ⟨y,hy⟩ := (show ∃ y, X.d y = x.val from hx)
    rw [LinearMap.mem_ker,LinearMap.comp_apply,cl_zero,hf.onCycles_val]
    exact ⟨f y, by rw [hf.comm,hy]⟩)

@[simp] lemma Map.onH_cl {f : X.V →ₗ[R] Y.V} (hf : X.Map Y f) (n : ℕ) (x : X.cycles n) :
    hf.onH n (X.cl n x) = Y.cl n (hf.onCycles n x) := rfl

lemma Map.onH_comp {f : X.V →ₗ[R] Y.V} {g : Y.V →ₗ[R] Z.V}
    (hf : X.Map Y f) (hg : Y.Map Z g) (n : ℕ) (x : X.H n) :
    (hg.comp hf).onH n x = hg.onH n (hf.onH n x) := by
  obtain ⟨y,rfl⟩ := X.cl_surj n x
  rfl

lemma Map.onH_congr {f g : X.V →ₗ[R] Y.V} (hf : X.Map Y f) (hg : X.Map Y g)
    (h : ∀ x, f x = g x) (n : ℕ) (x : X.H n) : hf.onH n x = hg.onH n x := by
  obtain ⟨y,rfl⟩ := X.cl_surj n x
  rw [hf.onH_cl,hg.onH_cl]
  exact congrArg (Y.cl n) (Subtype.ext (h _))

lemma Map.onH_id (X : Plain R) (n : ℕ) (x : X.H n) : (Map.id X).onH n x = x := by
  obtain ⟨y,rfl⟩ := X.cl_surj n x
  rfl

lemma Map.onH_zero (X Y : Plain R) (n : ℕ) (x : X.H n) : (Map.zero X Y).onH n x = 0 := by
  obtain ⟨y,rfl⟩ := X.cl_surj n x
  exact map_zero (Y.cl n)

def Iso.onH (e : X.Iso Y) (n : ℕ) : X.H n ≃ₗ[R] Y.H n :=
  LinearEquiv.ofLinearMap (e.hom.onH n) (e.symm.hom.onH n)
    (by
      apply LinearMap.ext
      intro x
      rw [LinearMap.comp_apply,← Map.onH_comp]
      exact (Map.onH_congr _ (Map.id Y) (fun y => e.e.apply_symm_apply y) n x).trans
        (Map.onH_id _ _ _))
    (by
      apply LinearMap.ext
      intro x
      rw [LinearMap.comp_apply,← Map.onH_comp]
      exact (Map.onH_congr _ (Map.id X) (fun y => e.e.symm_apply_apply y) n x).trans
        (Map.onH_id _ _ _))

lemma Iso.acyclic (e : X.Iso Y) (h : X.Acyclic) : Y.Acyclic := by
  intro n
  have := h n
  exact (e.onH n).symm.toEquiv.subsingleton

structure SE (X Y Z : Plain R) (f : X.V →ₗ[R] Y.V) (g : Y.V →ₗ[R] Z.V) : Prop where
  F : X.Map Y f
  G : Y.Map Z g
  inj : Injective f
  sur : Surjective g
  ex : Exact f g

namespace SE
variable {f : X.V →ₗ[R] Y.V} {g : Y.V →ₗ[R] Z.V} (e : SE X Y Z f g)

include e

lemma gf (x : X.V) : g (f x) = 0 := (e.ex _).mpr ⟨x,rfl⟩

lemma lift_at {i : ℕ} {z : Z.V} (hz : Z.At i z) : ∃ y, Y.At i y ∧ g y = z := by
  obtain ⟨y,rfl⟩ := e.sur z
  exact ⟨_,Y.at_p i y,(e.G.p _ _).symm.trans hz⟩

lemma lift_ker {i : ℕ} {y : Y.V} (hy : Y.At i y) (h : g y = 0) :
    ∃ x, X.At i x ∧ f x = y := by
  obtain ⟨x,rfl⟩ := (e.ex y).mp h
  exact ⟨x,e.inj ((e.F.p _ _).symm.trans hy),rfl⟩

lemma lift_cycles {i : ℕ} {y : Y.cycles i} (h : g y.val = 0) :
    ∃ x : X.cycles i, f x.val = y.val := by
  obtain ⟨x,hx,he⟩ := e.lift_ker (cyc_at y) h
  have hd : X.d x = 0 := e.inj (by rw [← e.F.comm,he,cyc_d,map_zero])
  exact ⟨⟨x,mem_cycles.mpr ⟨hx,hd⟩⟩,he⟩

lemma ex_mid (n : ℕ) : Exact (e.F.onH n) (e.G.onH n) := by
  intro u
  constructor
  · obtain ⟨y,rfl⟩ := Y.cl_surj n u
    rw [Map.onH_cl,cl_zero_at]
    rintro ⟨z,hz,h⟩
    obtain ⟨w,hw,rfl⟩ := e.lift_at hz
    let y' : Y.cycles n := ⟨y.val - Y.d w,mem_cycles.mpr ⟨(cyc_at y).sub hw.d, by
      rw [map_sub,dd,cyc_d,sub_zero]⟩⟩
    have h' : g y'.val = 0 := by
      change g (y.val-Y.d w) = 0
      rw [map_sub,← e.G.comm,h,Map.onCycles_val,sub_self]
    obtain ⟨x,hx⟩ := e.lift_cycles h'
    refine ⟨X.cl n x, ?_⟩
    rw [Map.onH_cl,cl_eq,Map.onCycles_val,hx]
    exact ⟨-w,by change Y.d (-w) = y.val - Y.d w - y.val; rw [map_neg]; abel⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨x,rfl⟩ := X.cl_surj n a
    rw [Map.onH_cl,Map.onH_cl,cl_zero,Map.onCycles_val,Map.onCycles_val,e.gf]
    exact ⟨0,map_zero _⟩

lemma sur_zero : Surjective (e.G.onH 0) := by
  intro u
  obtain ⟨z,rfl⟩ := Z.cl_surj _ u
  obtain ⟨y,hy,h⟩ := e.lift_at (cyc_at z)
  let y' : Y.cycles 0 := ⟨y,mem_cycles.mpr ⟨hy,hy.d_zero⟩⟩
  exact ⟨Y.cl 0 y',congrArg (Z.cl 0) (show e.G.onCycles 0 y' = z from Subtype.ext h)⟩

def relates (e : SE X Y Z f g) {n : ℕ} (u : Z.H (n+1)) (v : X.H n) : Prop :=
  ∃ (z : Z.cycles (n+1)) (x : X.cycles n) (y : Y.V),
    Z.cl (n+1) z = u ∧ X.cl n x = v ∧ g y = z.val ∧ f x.val = Y.d y

lemma total {n : ℕ} (u : Z.H (n+1)) : ∃ v, e.relates u v := by
  obtain ⟨z,rfl⟩ := Z.cl_surj _ u
  obtain ⟨y,hy,he⟩ := e.lift_at (cyc_at z)
  let b : Y.cycles n := ⟨Y.d y,mem_cycles.mpr ⟨hy.d,Y.dd _⟩⟩
  have hb : g b.val = 0 := by
    change g (Y.d y) = 0
    rw [← e.G.comm,he,cyc_d]
  obtain ⟨x,hx⟩ := e.lift_cycles hb
  exact ⟨_,z,x,y,rfl,rfl,he,hx⟩

lemma unique {n : ℕ} {u : Z.H (n+1)} {v w : X.H n}
    (hv : e.relates u v) (hw : e.relates u w) : v = w := by
  obtain ⟨z,x,y,rfl,rfl,hgy,hfx⟩ := hv
  obtain ⟨z',x',y',he,rfl,hgy',hfx'⟩ := hw
  obtain ⟨a,ha⟩ := (cl_eq z' z).mp he
  obtain ⟨b,rfl⟩ := e.sur a
  have hb : g (y'-y-Y.d b) = 0 := by
    rw [map_sub,map_sub,hgy',hgy,← e.G.comm,ha,sub_self]
  obtain ⟨c,hc⟩ := (e.ex _).mp hb
  symm
  apply (cl_eq _ _).mpr
  refine ⟨c,e.inj ?_⟩
  rw [← e.F.comm,hc,map_sub,map_sub,dd,sub_zero,map_sub,hfx',hfx]

def delta (e : SE X Y Z f g) (n : ℕ) : Z.H (n+1) →ₗ[R] X.H n where
  toFun u := (e.total u).choose
  map_add' u v := by
    apply e.unique (e.total (u+v)).choose_spec
    obtain ⟨z,x,y,hz,hx,hg,hf⟩ := (e.total u).choose_spec
    obtain ⟨z',x',y',hz',hx',hg',hf'⟩ := (e.total v).choose_spec
    exact ⟨z+z',x+x',y+y', by rw [map_add,hz,hz'], by rw [map_add,hx,hx'],
      by rw [map_add,hg,hg'];rfl, by simp [map_add,hf,hf']⟩
  map_smul' r u := by
    apply e.unique (e.total (r • u)).choose_spec
    obtain ⟨z,x,y,hz,hx,hg,hf⟩ := (e.total u).choose_spec
    exact ⟨r • z,r • x,r • y,by rw [map_smul,hz],by rw [map_smul,hx];rfl,
      by rw [map_smul,hg];rfl,by simp [hf]⟩

lemma delta_spec {n : ℕ} (u : Z.H (n+1)) : e.relates u (e.delta n u) :=
  (e.total u).choose_spec

lemma delta_eq {n : ℕ} (z : Z.cycles (n+1)) (x : X.cycles n) (y : Y.V)
    (hg : g y = z.val) (hf : f x.val = Y.d y) : e.delta n (Z.cl (n+1) z) = X.cl n x :=
  e.unique (e.delta_spec _) ⟨z,x,y,rfl,rfl,hg,hf⟩

lemma ex_left (n : ℕ) : Exact (e.delta n) (e.F.onH n) := by
  intro u
  constructor
  · obtain ⟨x,rfl⟩ := X.cl_surj _ u
    rw [Map.onH_cl,cl_zero_at]
    rintro ⟨y,hy,he⟩
    let z : Z.cycles (n+1) := ⟨g y,mem_cycles.mpr ⟨e.G.deg _ _ hy,by
      rw [e.G.comm,he,Map.onCycles_val,e.gf]⟩⟩
    exact ⟨_,e.delta_eq z x y rfl he.symm⟩
  · rintro ⟨v,rfl⟩
    obtain ⟨z,x,y,_,he,_,hf⟩ := e.delta_spec v
    rw [← he,Map.onH_cl,cl_zero,Map.onCycles_val]
    exact ⟨y,hf.symm⟩

lemma ex_right (n : ℕ) : Exact (e.G.onH (n+1)) (e.delta n) := by
  intro u
  constructor
  · intro hu
    obtain ⟨z,x,y,hz,hx,hg,hf⟩ := e.delta_spec u
    obtain ⟨a,ha,he⟩ := (cl_zero_at x).mp (hx.trans hu)
    let y' : Y.cycles (n+1) := ⟨Y.p (n+1) (y-f a),mem_cycles.mpr
      ⟨Y.at_p _ _,by rw [ds,map_sub,e.F.comm,he,hf,sub_self,map_zero]⟩⟩
    have h : e.G.onCycles (n+1) y' = z := by
      apply Subtype.ext
      change g (Y.p (n+1) (y-f a)) = z.val
      rw [← e.G.p,map_sub,e.gf,sub_zero,hg]
      exact cyc_at z
    exact ⟨Y.cl (n+1) y',by rw [Map.onH_cl,h,hz]⟩
  · rintro ⟨v,rfl⟩
    obtain ⟨y,rfl⟩ := Y.cl_surj _ v
    rw [Map.onH_cl, e.delta_eq _ (0 : X.cycles n) y.val rfl (by simp [cyc_d]),map_zero]

end SE
abbrev up (X : Plain R) : Plain R where
  V := X.V
  top := X.top+1
  p
    | 0 => 0
    | n+1 => X.p n
  d := -X.d
  pp i j x := by
    cases i <;> cases j <;> simp [pp]
  total x := by rw [Finset.sum_range_succ']; simp [total]
  dd x := by simp [dd]
  dz x := by simp
  ds i x := by
    cases i <;> simp [dz,ds]

lemma up_d (X : Plain R) (x : X.V) : X.up.d x = -X.d x := rfl
lemma up_at (X : Plain R) (i : ℕ) (x : X.V) : X.up.At (i+1) x ↔ X.At i x := Iff.rfl

lemma up_sub (X : Plain R) : Subsingleton (X.up.H 0) :=
  (X.up.H_subsingleton_iff 0).mpr fun x hx _ => ⟨0,(map_zero _).trans (show 0 = x from hx)⟩

def upCyc (X : Plain R) (n : ℕ) : X.cycles n ≃ₗ[R] X.up.cycles (n+1) :=
  LinearEquiv.ofEq _ _ (by
    ext x
    rw [mem_cycles,mem_cycles,up_at,up_d,neg_eq_zero])

lemma upCyc_val (X : Plain R) (n : ℕ) (x : X.cycles n) : (X.upCyc n x).val = x.val := rfl

def upH (X : Plain R) (n : ℕ) : X.H n ≃ₗ[R] X.up.H (n+1) :=
  Submodule.Quotient.equiv (X.bdy n) (X.up.bdy (n+1)) (X.upCyc n) (by
    rw [Submodule.map_equiv_eq_comap_symm]
    ext x
    obtain ⟨x,rfl⟩ := (X.upCyc n).surjective x
    rw [Submodule.mem_comap,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
    change (∃ y, X.d y = x.val) ↔ ∃ y, -X.d y = x.val
    constructor <;> rintro ⟨y,hy⟩ <;> exact ⟨-y,by simp [hy]⟩)

lemma upH_cl (X : Plain R) (n : ℕ) (x : X.cycles n) :
    X.upH n (X.cl n x) = X.up.cl (n+1) (X.upCyc n x) := rfl

lemma large_sum (X : Plain R) {n : ℕ} (h : X.top ≤ n) (x : X.V) :
    ∑ i ∈ Finset.range (n+1), X.p i x = x := by
  refine Eq.trans (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h)) ?_).symm (X.total x)
  intro i _ hi
  exact X.high (by rw [Finset.mem_range] at hi; omega) _

namespace Map
variable {f : X.V →ₗ[R] Y.V} (hf : X.Map Y f)

abbrev cone (hf : X.Map Y f) : Plain R where
  V := Y.V × X.V
  top := max Y.top X.up.top
  p i := (Y.p i).prodMap (X.up.p i)
  d := ((Y.d.comp (LinearMap.fst _ _ _)) + (f.comp (LinearMap.snd _ _ _))).prod
    (X.up.d.comp (LinearMap.snd _ _ _))
  pp i j a := by
    simp only [LinearMap.prodMap_apply,Y.pp,X.up.pp]
    split <;> rfl
  total a := by
    apply Prod.ext
    · simp only [Prod.fst_sum, LinearMap.prodMap_apply]
      exact Y.large_sum (le_max_left _ _) _
    · simp only [Prod.snd_sum, LinearMap.prodMap_apply]
      exact X.up.large_sum (le_max_right _ _) _
  dd a := by
    apply Prod.ext
    · change Y.d (Y.d a.1 + f a.2) + f (-X.d a.2) = 0
      rw [map_add,Y.dd,hf.comm,map_neg,zero_add,add_neg_cancel]
    · exact X.up.dd _
  dz a := by
    apply Prod.ext
    · change Y.d (Y.p 0 a.1) + f 0 = 0
      rw [Y.dz,map_zero,add_zero]
    · exact X.up.dz a.2
  ds i a := by
    apply Prod.ext
    · change Y.d (Y.p (i+1) a.1) + f (X.p i a.2) = Y.p i (Y.d a.1 + f a.2)
      rw [Y.ds,map_add,hf.p]
    · exact X.up.ds _ _

def incl (hf : X.Map Y f) : Y.V →ₗ[R] hf.cone.V := LinearMap.inl _ _ _
def onto (hf : X.Map Y f) : hf.cone.V →ₗ[R] X.up.V := LinearMap.snd _ _ _

lemma cone_d (a : Y.V × X.V) : hf.cone.d a = (Y.d a.1 + f a.2,-X.d a.2) := rfl

lemma cone_seq : SE Y hf.cone X.up hf.incl hf.onto where
  F := by
    constructor
    · intro i x h
      change (Y.p i x,X.up.p i 0) = (x,0)
      rw [map_zero,show Y.p i x = x from h]
    · intro x
      change (Y.d x + f 0, -X.d 0) = (Y.d x,0)
      simp
  G := by
    refine ⟨?_,fun _ => rfl⟩
    intro i y hy
    exact congrArg Prod.snd (show hf.cone.p i y = y from hy)
  inj := fun _ _ h => congrArg Prod.fst h
  sur := fun x => ⟨(0,x),rfl⟩
  ex := by
    rintro ⟨y,x⟩
    change x = 0 ↔ ∃ v, (v,(0:X.V)) = (y,x)
    simp [eq_comm]

end Map
end Plain
end Serre
end
end

section
open Function
open scoped ENNReal
universe u
noncomputable section
namespace Serre

lemma Density.small {D A B C : Type u} [Ring D] (v : Density D)
    [AddCommGroup A] [Module D A] [AddCommGroup B] [Module D B] [AddCommGroup C] [Module D C]
    {f : A →ₗ[D] B} {g : B →ₗ[D] C} (e : Exact f g)
    (ha : v.val A ≠ ∞) (hc : v.val C ≠ ∞) : v.val B ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_lt_top.mpr ⟨ha.lt_top,hc.lt_top⟩).ne (v.middle_le _ _ e)

namespace Plain
variable {R : Type u} [Ring R] {X Y Z : Plain R} {v : Density R}

def Closed (X : Plain R) (v : Density R) := ∀ i, v.val (X.H i) ≠ ∞
def euler (X : Plain R) (v : Density R) : ℝ :=
  ∑ᶠ i : ℕ, (-1:ℝ)^i * v.amt (X.H i)

lemma Acyclic.closed (h : X.Acyclic) (v : Density R) : X.Closed v := by
  intro i;have := h i;rw [v.zero];exact ENNReal.zero_ne_top

lemma euler_range (X : Plain R) (v : Density R) (d : ℕ) (hd : X.top ≤ d) :
    X.euler v = ∑ i ∈ Finset.range (d+1), (-1:ℝ)^i * v.amt (X.H i) := by
  apply finsum_eq_sum_of_support_subset
  intro n hn
  rw [Finset.mem_coe,Finset.mem_range]
  by_contra hne
  have := X.H_high (show X.top < n by omega)
  exact hn (by simp [Density.amt,v.zero])

lemma Acyclic.euler (h : X.Acyclic) (v : Density R) : X.euler v = 0 := by
  rw [X.euler_range v _ le_rfl]
  exact Finset.sum_eq_zero fun i _ => by have := h i;simp [Density.amt,v.zero]

lemma Iso.closed (e : X.Iso Y) (h : X.Closed v) : Y.Closed v := by
  intro i;rw [←v.at_iso (e.onH i)];exact h i

lemma Iso.euler (e : X.Iso Y) (v : Density R) : X.euler v = Y.euler v := by
  unfold Plain.euler
  congr 1
  ext i
  rw [Density.amt,Density.amt,v.at_iso (e.onH i)]

namespace SE
variable {f : X.V →ₗ[R] Y.V} {g : Y.V →ₗ[R] Z.V} (e : SE X Y Z f g)
include e

lemma closed (hx : X.Closed v) (hz : Z.Closed v) : Y.Closed v :=
  fun n => v.small (e.ex_mid n) (hx n) (hz n)
lemma closed_left (hy : Y.Closed v) (hz : Z.Closed v) : X.Closed v :=
  fun n => v.small (e.ex_left n) (hz _) (hy n)
lemma closed_right (hx : X.Closed v) (hy : Y.Closed v) : Z.Closed v := by
  rintro (_|i)
  · exact ne_top_of_le_ne_top (hy 0) (v.factor _ e.sur_zero)
  exact v.small (e.ex_right i) (hy _) (hx i)

lemma acyclic (hX : X.Acyclic) (hZ : Z.Acyclic) : Y.Acyclic := by
  intro n
  have := hZ n
  have := hX n
  refine (subsingleton_iff_forall_eq 0).mpr ?_
  intro x
  obtain ⟨y,rfl⟩ := (e.ex_mid n x).mp (Subsingleton.elim _ _)
  rw [Subsingleton.elim y 0,map_zero]

lemma bij_left (h : Z.Acyclic) (n : ℕ) : Bijective (e.F.onH n) := by
  have := h n
  have := h (n+1)
  refine ⟨?_,fun y => (e.ex_mid n y).mp (Subsingleton.elim _ _)⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨z,rfl⟩ := (e.ex_left n x).mp hx
  rw [Subsingleton.elim z 0,map_zero]

lemma bij_right (h : X.Acyclic) (n : ℕ) : Bijective (e.G.onH n) := by
  have := h n
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨z,rfl⟩ := (e.ex_mid n x).mp hx
    rw [Subsingleton.elim z 0,map_zero]
  cases n with
  | zero => exact e.sur_zero
  | succ n =>
    have := h n
    exact fun y => (e.ex_right n y).mp (Subsingleton.elim _ _)

lemma euler (hX : X.Closed v) (hZ : Z.Closed v) : Y.euler v = X.euler v + Z.euler v := by
  have hY := e.closed hX hZ
  let d := X.top + Y.top + Z.top
  let a (i : ℕ) := v.amt (X.H i)
  let b (i : ℕ) := v.amt (Y.H i)
  let c (i : ℕ) := v.amt (Z.H i)
  let r (i : ℕ) := v.amt (LinearMap.range (e.delta i))
  have eqA (n : ℕ) := v.sandwich _ _ (e.ex_left n) (hX _)
  have eqB (n : ℕ) := v.sandwich _ _ (e.ex_mid n) (hY _)
  have eqC (n : ℕ) := v.sandwich _ _ (e.ex_right n) (hZ _)
  have h0 : b 0 - (a 0 + c 0) = - r 0 := by
    have hA := eqA 0
    have hB := eqB 0
    rw [LinearMap.range_eq_top.mpr e.sur_zero,show v.amt (⊤ : Submodule R (Z.H 0)) = v.amt (Z.H 0) from congrArg ENNReal.toReal (v.at_top _)] at hB
    dsimp only [a,b,c,r]
    linarith
  have hstep (m : ℕ) : b (m+1) - (a (m+1) + c (m+1)) = -r (m+1) - r m := by
    have hA := eqA (m+1)
    have hB := eqB (m+1)
    have hC := eqC m
    dsimp only [a,b,c,r]
    linarith
  have htele (k : ℕ) :
      ∑ n ∈ Finset.range (k+1), (-1 : ℝ)^n * (b n - (a n+c n)) = (-1 : ℝ)^(k+1) * r k := by
    induction k with
    | zero => simpa using h0
    | succ m ih =>
      rw [Finset.sum_range_succ,ih,hstep m,pow_succ (-1:ℝ) (m+1)]
      ring
  have hr : r d = 0 := by
    have := Z.H_high (show Z.top < d+1 by omega)
    have he : e.delta d = 0 := LinearMap.ext (fun x => by
      rw [Subsingleton.elim x 0,map_zero,LinearMap.zero_apply])
    dsimp only [r]
    rw [he,LinearMap.range_zero]
    simp [Density.amt,v.zero]
  have hh := htele d
  rw [hr,mul_zero] at hh
  rw [Y.euler_range v d (by omega), X.euler_range v d (by omega), Z.euler_range v d (by omega)]
  apply sub_eq_zero.mp
  rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  simpa only [mul_sub,mul_add] using hh

end SE
end Plain
end Serre
end
end

section
open Function Module LinearMap
open scoped ENNReal
universe u
noncomputable section
namespace Serre.Density
variable {D : Type u} [Ring D] {A B C : Type u} [AddCommGroup A] [Module D A]
  [AddCommGroup B] [Module D B] [AddCommGroup C] [Module D C]
  {f : Module.End D A} {g : Module.End D B} {k : Module.End D C}

def Links (f : Module.End D A) (g : Module.End D B) (i : A →ₗ[D] B) :=
  ∀ x, g (i x) = i (f x)
lemma Links.comp {i : A →ₗ[D] B} {j : B →ₗ[D] C} (h : Links f g i) (l : Links g k j) :
    Links f k (j.comp i) := fun x => (l _).trans (congrArg j (h x))
lemma Links.sub {i : A →ₗ[D] B} (h : Links f g i) :
    Links (f - LinearMap.id) (g - LinearMap.id) i := fun x => by
  simp only [LinearMap.sub_apply,id_apply,map_sub,h x]

abbrev point (f : Module.End D A) : Plain D where
  V := A × A
  top := 1
  p
    | 0 => (fst _ _ _).prod 0
    | 1 => LinearMap.prod 0 (snd _ _ _)
    | _+2 => 0
  d := (f.comp (snd _ _ _)).prod 0
  pp := by
    rintro (_|_|i) (_|_|j) ⟨x,y⟩ <;> simp
  total := by rintro ⟨x,y⟩;simp [Finset.sum_range_succ]
  dd := by intro x;simp
  dz := by intro x;simp
  ds := by rintro (_|_|i) x <;> simp

lemma point_bot (f : Module.End D A) :
    Nonempty ((point f).H 0 ≃ₗ[D] (A ⧸ LinearMap.range f)) := by
  let l : A →ₗ[D] (point f).cycles 0 := (inl D A A).codRestrict _ (by
    intro x
    exact Plain.mem_cycles.mpr ⟨rfl,Prod.ext (map_zero f) rfl⟩)
  let q := ((point f).cl 0).comp l
  have hs : Surjective q := by
    intro y
    obtain ⟨z,rfl⟩ := (point f).cl_surj 0 y
    exact ⟨z.val.1,congrArg ((point f).cl 0) (Subtype.ext (Plain.cyc_at z))⟩
  have he : LinearMap.ker q = LinearMap.range f := by
    ext x
    rw [LinearMap.mem_ker,show q x = _ from rfl]
    change (point f).cl 0 (l x) = _ ↔ _
    rw [Plain.cl_zero]
    exact ⟨fun ⟨y,hy⟩ => ⟨y.2,congrArg Prod.fst hy⟩,fun ⟨y,hy⟩ => ⟨(0,y),Prod.ext hy rfl⟩⟩
  exact ⟨(q.quotKerEquivOfSurjective hs).symm.trans (Submodule.quotEquivOfEq _ _ he)⟩

lemma point_top (f : Module.End D A) :
    Nonempty ((point f).H 1 ≃ₗ[D] LinearMap.ker f) := by
  let l : LinearMap.ker f →ₗ[D] (point f).cycles 1 :=
    ((inr D A A).comp (LinearMap.ker f).subtype).codRestrict _ (by
      intro x;exact Plain.mem_cycles.mpr ⟨rfl,Prod.ext x.property rfl⟩)
  let q := ((point f).cl 1).comp l
  have hs : Surjective q := by
    intro y
    obtain ⟨z,rfl⟩ := (point f).cl_surj 1 y
    exact ⟨⟨z.val.2,congrArg Prod.fst (Plain.cyc_d z)⟩,
      congrArg ((point f).cl 1) (Subtype.ext (Plain.cyc_at z))⟩
  have hi : Injective q := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y,hy⟩ := (Plain.cl_zero (l x)).mp hx
    exact Subtype.ext (congrArg Prod.snd hy.symm)
  exact ⟨(LinearEquiv.ofBijective q ⟨hi,hs⟩).symm⟩

lemma point_map {i : A →ₗ[D] B} (h : Links f g i) :
    (point f).Map (point g) (i.prodMap i) := by
  constructor
  · intro n x hx
    have he : (point g).p n (i.prodMap i x) = i.prodMap i ((point f).p n x) := by
      cases n with
      | zero => exact Prod.ext rfl (map_zero i).symm
      | succ n =>
        cases n
        · exact Prod.ext (map_zero i).symm rfl
        exact (map_zero _).symm
    exact he.trans (congrArg _ hx)
  exact fun x => Prod.ext (h _) (map_zero i).symm

lemma point_seq {i : A →ₗ[D] B} {j : B →ₗ[D] C}
    (h : Links f g i) (l : Links g k j)
    (hi : Injective i) (hj : Surjective j) (he : Exact i j) :
    Plain.SE (point f) (point g) (point k) (i.prodMap i) (j.prodMap j) := by
  refine ⟨point_map h,point_map l,fun x y e => Prod.ext (hi (congrArg Prod.fst e))
    (hi (congrArg Prod.snd e)),?_,?_⟩
  · rintro ⟨x,y⟩
    obtain ⟨a,rfl⟩ := hj x
    obtain ⟨b,rfl⟩ := hj y
    exact ⟨(a,b),rfl⟩
  rintro ⟨x,y⟩
  constructor
  · intro e
    obtain ⟨a,rfl⟩ := (he x).mp (congrArg Prod.fst e)
    obtain ⟨b,rfl⟩ := (he y).mp (congrArg Prod.snd e)
    exact ⟨(a,b),rfl⟩
  rintro ⟨z,hz⟩;rw [←hz]
  exact Prod.ext ((he _).mpr ⟨_,rfl⟩) ((he _).mpr ⟨_,rfl⟩)

variable (v : Density D)

lemma point_closed (f : Module.End D A) : (point f).Closed v ↔
    v.val (A ⧸ LinearMap.range f) ≠ ∞ ∧ v.val (LinearMap.ker f) ≠ ∞ := by
  rw [←v.at_iso (point_bot f).some,←v.at_iso (point_top f).some]
  refine ⟨fun h => ⟨h 0,h 1⟩,?_⟩
  rintro ⟨a,b⟩ (_|_|i)
  · exact a
  · exact b
  have := (point f).H_high (n:=i+2) (by change 1 < i+2;omega)
  rw [v.zero];exact ENNReal.zero_ne_top

lemma point_euler (f : Module.End D A) : (point f).euler v =
    v.amt (A ⧸ LinearMap.range f) - v.amt (LinearMap.ker f) := by
  rw [Plain.euler_range _ _ 1 le_rfl,Finset.sum_range_succ,Finset.sum_range_one]
  simp only [amt,pow_zero,pow_one,one_mul,neg_one_mul,sub_eq_add_neg,
    v.at_iso (point_bot f).some,v.at_iso (point_top f).some]

end Serre.Density
end
end

section
open Function Module LinearMap
open scoped ENNReal
universe u
noncomputable section
namespace Serre.Density
variable {D : Type u} [Ring D] {A B C : Type u} [AddCommGroup A] [Module D A]
  [AddCommGroup B] [Module D B] [AddCommGroup C] [Module D C]
  {f : Module.End D A} {g : Module.End D B} {k : Module.End D C}
  {i : A →ₗ[D] B} {j : B →ₗ[D] C}

structure Uniform (v : Density D) (f : Module.End D A) : Prop where
  a : (point f).Closed v
  b : (point (f - LinearMap.id)).Closed v
  eq : (point f).euler v = (point (f - LinearMap.id)).euler v

def Good (v : Density D) (f : Module.End D A) :=
  ∀ {N : Type u} [AddCommGroup N] [Module D N] (q : Module.End D N) (t : N →ₗ[D] A),
    Injective t → Links q f t → v.Uniform q

variable {v : Density D}
lemma Uniform.extends (u : v.Uniform f) (w : v.Uniform k) (h : Links f g i) (l : Links g k j)
    (hi : Injective i) (hj : Surjective j) (he : Exact i j) : v.Uniform g := by
  have s := point_seq h l hi hj he
  have t := point_seq h.sub l.sub hi hj he
  exact ⟨s.closed u.a w.a,t.closed u.b w.b,by rw [s.euler u.a w.a,t.euler u.b w.b,u.eq,w.eq]⟩

lemma Links.ker (h : Links f g i) :
    ∃ l : Module.End D (LinearMap.ker i), Links l f (LinearMap.ker i).subtype := by
  refine ⟨f.restrict (p:=LinearMap.ker i) ?_,fun _ => rfl⟩
  intro x hx
  rw [mem_ker,←h,mem_ker.mp hx,map_zero]

lemma Links.range (h : Links f g i) :
    ∃ l : Module.End D (LinearMap.range i), Links l g (LinearMap.range i).subtype ∧
      Links f l i.rangeRestrict := by
  refine ⟨g.restrict (p:=LinearMap.range i) ?_,fun _ => rfl,fun x => Subtype.ext (h x)⟩
  rintro x ⟨y,rfl⟩;exact ⟨_,(h y).symm⟩

lemma Good.uniform (u : v.Good f) : v.Uniform f :=
  u f LinearMap.id injective_id (fun _ => rfl)

lemma Good.of_sub (w : v.Good g) (h : Links f g i) (hi : Injective i) : v.Good f :=
  fun _ t ht l => w _ (i.comp t) (hi.comp ht) (l.comp h)

lemma Good.quot (u : v.Good f) (h : Links f g i) (hi : Surjective i) : v.Uniform g := by
  obtain ⟨l,hl⟩ := h.ker
  have w := u _ _ (Submodule.subtype_injective _) hl
  have he : Exact (LinearMap.ker i).subtype i := by rw [LinearMap.exact_iff,Submodule.range_subtype]
  have s := point_seq hl h (Submodule.subtype_injective _) hi he
  have t := point_seq hl.sub h.sub (Submodule.subtype_injective _) hi he
  have a := s.closed_right w.a u.uniform.a
  have b := t.closed_right w.b u.uniform.b
  refine ⟨a,b,?_⟩
  have e := u.uniform.eq
  rw [s.euler w.a a,t.euler w.b b,w.eq] at e
  exact add_left_cancel e

lemma Good.of_surj (u : v.Good f) (h : Links f g i) (hi : Surjective i) : v.Good g := by
  intro N _ _ q t ht l
  let d : A × N →ₗ[D] B := i.comp (fst _ _ _) - t.comp (snd _ _ _)
  have a : Links (f.prodMap q) g d := fun x => by
    change g (i x.1 - t x.2) = i (f x.1) - t (q x.2);rw [map_sub,h _,l _]
  obtain ⟨s,hs⟩ := a.ker
  let m : LinearMap.ker d →ₗ[D] A := (fst D A N).comp (LinearMap.ker d).subtype
  let n : LinearMap.ker d →ₗ[D] N := (snd D A N).comp (LinearMap.ker d).subtype
  have hm : Injective m := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨x,y⟩,e⟩ (rfl : x = 0)
    apply Subtype.ext
    refine Prod.ext rfl ?_
    apply ht
    have b : i 0 = t y := sub_eq_zero.mp e
    exact b.symm.trans ((map_zero _).trans (map_zero _).symm)
  have hn : Surjective n := by
    intro y
    obtain ⟨x,hx⟩ := hi (t y)
    exact ⟨⟨(x,y),sub_eq_zero.mpr hx⟩,rfl⟩
  exact Good.quot (u.of_sub (show Links s f m from fun x => congrArg Prod.fst (hs x)) hm)
    (show Links s q n from fun x => congrArg Prod.snd (hs x)) hn

lemma Good.middle (u : v.Good f) (w : v.Good k)
    (h : Links f g i) (l : Links g k j) (e : Exact i j) : v.Good g := by
  intro N _ _ q t ht r
  obtain ⟨a,ha,ha'⟩ := h.range
  have H : v.Good a := u.of_surj ha' (by rintro ⟨_,x,rfl⟩;exact ⟨x,rfl⟩)
  obtain ⟨b,hb,hb'⟩ := (r.comp l).range
  obtain ⟨c,hc⟩ := (r.comp l).ker
  let z := (LinearMap.ker (j.comp t)).subtype
  let m := (t.comp z).codRestrict (LinearMap.range i) (fun x => (e _).mp x.property)
  have hm : Injective m := fun x y hxy => Subtype.ext (ht (congrArg Subtype.val hxy))
  have hl : Links c a m := by
    intro x
    exact Subtype.ext ((ha _).symm.trans ((hc.comp r) _))
  refine (H _ _ hm hl).extends (w _ _ (Submodule.subtype_injective _) hb) hc hb'
    (Submodule.subtype_injective _) (by rintro ⟨_,x,rfl⟩;exact ⟨x,rfl⟩) ?_
  rw [LinearMap.exact_iff,Submodule.range_subtype,LinearMap.ker_rangeRestrict]

end Serre.Density
end
end

section
open Function Module Submodule
open scoped ENNReal
universe u
noncomputable section
namespace Serre.Density
variable {D : Type u} [Ring D] {A B : Type u} [AddCommGroup A] [Module D A]
  [AddCommGroup B] [Module D B] {v : Density D}

lemma point_height (f : Module.End D A) (p : ℕ → Submodule D A)
    (hp : Monotone p) (he : ∀ x, ∃ i, x ∈ p i) (hz : p 0 = ⊥)
    (l : ℕ → ℝ≥0∞) (hl : ∀ i, v.val (p (i+1)) = v.val (p i) + l i)
    (hu : (⨆ i, l i) ≠ ∞) (h : ∀ i x, f x ∈ p (i+1) ↔ x ∈ p i) :
    (point f).Closed v ∧ (point f).euler v = (⨆ i, l i).toReal := by
  have hi : Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have e := (h 0 x).mp (by rw [hx];exact zero_mem _)
    rwa [hz,mem_bot] at e
  have ht (i) : v.val (p i) ≠ ∞ := by
    induction i with
    | zero => rw [hz,v.zero];exact ENNReal.zero_ne_top
    | succ i ih =>
      rw [hl];exact (ENNReal.add_lt_top.mpr ⟨ih.lt_top,(lt_of_le_of_lt (le_iSup l i) hu.lt_top)⟩).ne
  let q := (LinearMap.range f).mkQ
  let P (n) := (p (n+1)).map q
  have hs : v.val (A ⧸ LinearMap.range f) = ⨆ i, v.val (P i) := by
    apply v.chain _ (fun i j hij => map_mono (hp (Nat.succ_le_succ hij)))
    intro y
    obtain ⟨x,rfl⟩ := mkQ_surjective (LinearMap.range f) y
    obtain ⟨i,hx⟩ := he x
    exact ⟨i,x,hp (Nat.le_succ i) hx,rfl⟩
  have hl' (n) : v.val (P n) = l n := by
    let m := (f.comp (p n).subtype).codRestrict (p (n+1)) (fun x => (h _ _).mpr x.property)
    let t := (q.comp (p (n+1)).subtype).codRestrict (P n) (fun x => ⟨_,x.property,rfl⟩)
    have hm : Injective m := fun _ _ e => Subtype.ext (hi (congrArg Subtype.val e))
    have ht' : Surjective t := by
      rintro ⟨_,x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
    have ha : Exact m t := by
      rintro ⟨x,hx⟩
      rw [Subtype.ext_iff]
      change q x = 0 ↔ _
      rw [show q x = Submodule.Quotient.mk x from rfl,Submodule.Quotient.mk_eq_zero]
      constructor
      · rintro ⟨y,rfl⟩;exact ⟨⟨y,(h _ _).mp hx⟩,rfl⟩
      rintro ⟨y,hy⟩
      exact ⟨y,congrArg Subtype.val hy⟩
    exact (ENNReal.add_right_inj (ht n)).mp ((v.sum m t hm ht' ha).symm.trans (hl n))
  rw [funext hl'] at hs
  have hb : v.val (LinearMap.ker f) = 0 := by rw [LinearMap.ker_eq_bot.mpr hi,v.zero]
  rw [point_closed,point_euler,amt,amt,hs,hb,ENNReal.toReal_zero,sub_zero]
  exact ⟨⟨hu,ENNReal.zero_ne_top⟩,rfl⟩

lemma good_shift {f : Module.End D A} (c : ℕ → A →ₗ[D] B)
    (hc : ∀ x, ∃ n : ℕ, ∀ j ≥ n, c j x = 0)
    (hz : ∀ x, (∀ j, c j x = 0) → x = 0)
    (hd : ∀ j x, c (j+1) (f x) = c j x) (hv : v.val B ≠ ∞) : v.Good f := by
  intro N _ _ g t ht e
  let a j := (c j).comp t
  let p (n : ℕ) := ⨅ j, ⨅ (_ : n ≤ j), LinearMap.ker (a j)
  have pm (n : ℕ) (x : N) : x ∈ p n ↔ ∀ j ≥ n, c j (t x) = 0 := by
    simp [p,a,Submodule.mem_iInf]
  have hp : Monotone p := fun i j h _ hx =>
    (pm _ _).mpr fun k hk => (pm _ _).mp hx _ (h.trans hk)
  have he (x : N) : ∃ n, x ∈ p n := (hc (t x)).imp fun n => (pm _ _).mpr
  have pz : p 0 = ⊥ := bot_unique fun x hx => ht ((hz _ (fun j =>
    (pm _ _).mp hx j (Nat.zero_le _))).trans (map_zero _).symm)
  let l (i) := v.val (LinearMap.range ((a i).comp (p (i+1)).subtype))
  have hl (i) : v.val (p (i+1)) = v.val (p i) + l i := by
    let w := inclusion (hp (Nat.le_succ i))
    let r := (a i).comp (p (i+1)).subtype
    have hex : Exact w r.rangeRestrict := by
      rintro ⟨x,hx⟩
      rw [Subtype.ext_iff]
      constructor
      · intro h
        refine ⟨⟨x,(pm _ _).mpr ?_⟩,rfl⟩
        intro j hj
        rcases hj.eq_or_lt with rfl|hj
        · exact h
        exact (pm _ _).mp hx j hj
      rintro ⟨y,hy⟩
      rw [←hy];exact (pm _ _).mp y.property i le_rfl
    exact v.sum w r.rangeRestrict (inclusion_injective _)
      (by rintro ⟨_,y,rfl⟩;exact ⟨y,rfl⟩) hex
  have hu : (⨆ i, l i) ≠ ∞ := ne_top_of_le_ne_top hv (iSup_le fun i => v.upper _)
  have H (i : ℕ) (x : N) : g x ∈ p (i+1) ↔ x ∈ p i := by
    rw [pm,pm,←e]
    constructor
    · intro h j hj;rw [←hd];exact h (j+1) (Nat.succ_le_succ hj)
    rintro h (_|j) hj
    · omega
    rw [hd];exact h j (Nat.le_of_succ_le_succ hj)
  have K (i : ℕ) (x : N) : g x - x ∈ p (i+1) ↔ x ∈ p i := by
    refine ⟨fun hx => ?_,fun hx => sub_mem ((H _ _).mpr hx) (hp (Nat.le_succ _) hx)⟩
    obtain ⟨n,hn⟩ := he x
    suffices ∀ n, x ∈ p n → x ∈ p i from this _ hn
    intro n
    induction n with
    | zero => exact fun h => hp (Nat.zero_le _) h
    | succ n ih =>
      intro h
      by_cases w : n < i
      · exact hp w h
      apply ih
      apply (H _ _).mp
      exact (sub_mem_iff_left _ h).mp (hp (Nat.succ_le_succ (not_lt.mp w)) hx)
  obtain ⟨a,ha⟩ := point_height g p hp he pz l hl hu H
  obtain ⟨b,hb⟩ := point_height (g - LinearMap.id) p hp he pz l hl hu K
  exact ⟨a,b,ha.trans hb.symm⟩

end Serre.Density
end
end

section
open Function Module
open scoped ENNReal
universe u
noncomputable section
namespace Serre.Plain
variable {D : Type u} [Ring D] {X Y Z : Plain D}
  {f : X.V →ₗ[D] X.V} {i : X.V →ₗ[D] Y.V} {j : X.V →ₗ[D] Z.V}
  {v : Density D}
open Density

lemma SE.fibre (s : SE X X Y f i)
    (h : ∀ n, (point (s.F.onH n)).Closed v) (d : ℕ) (hd' : Y.top ≤ d) :
    Y.Closed v ∧ Y.euler v = ∑ n ∈ Finset.range (d+1), (-1:ℝ)^n * (point (s.F.onH n)).euler v := by
  let a (n) := v.val (X.H n ⧸ LinearMap.range (s.F.onH n))
  let b (n) := v.val (LinearMap.ker (s.F.onH n))
  have ha (n) : a n ≠ ∞ := ((v.point_closed _).mp (h n)).1
  have hb (n) : b n ≠ ∞ := ((v.point_closed _).mp (h n)).2
  have eq (n) : v.val (LinearMap.range (s.G.onH n)) = a n := by
    unfold a;rw [←v.at_iso (s.G.onH n).quotKerEquivRange,LinearMap.exact_iff.mp (s.ex_mid n)]
  have eq0 : v.val (Y.H 0) = a 0 := by
    have e := eq 0; rwa [LinearMap.range_eq_top.mpr s.sur_zero,v.at_top] at e
  have eqs (n) : v.val (Y.H (n+1)) = a (n+1) + b n := by
    rw [v.middle _ _ (s.ex_right n),eq,←LinearMap.exact_iff.mp (s.ex_left n)]
  constructor
  · rintro (_|n)
    · rw [eq0];exact ha _
    rw [eqs];exact (ENNReal.add_lt_top.mpr ⟨(ha _).lt_top,(hb _).lt_top⟩).ne
  have tele (m) : ∑ n ∈ Finset.range (m+1), (-1:ℝ)^n *
      (v.amt (Y.H n) - (point (s.F.onH n)).euler v) = (-1:ℝ)^m * (b m).toReal := by
    simp only [point_euler,Density.amt]
    change ∑ n ∈ Finset.range (m+1), (-1:ℝ)^n *
      ((v.val (Y.H n)).toReal - ((a n).toReal - (b n).toReal)) = _
    induction m with
    | zero => simp [eq0]
    | succ n ih =>
      rw [Finset.sum_range_succ,ih,eqs,ENNReal.toReal_add (ha _) (hb _),pow_succ];ring
  have hz : b d = 0 := by
    unfold b
    rw [LinearMap.exact_iff.mp (s.ex_left d)]
    have := Y.H_high (show Y.top < d+1 by omega)
    have hw : s.delta d = 0 := LinearMap.ext fun x => by rw [Subsingleton.elim x 0,map_zero];rfl
    rw [hw,LinearMap.range_zero,v.zero]
  rw [Y.euler_range v _ hd']
  apply sub_eq_zero.mp
  rw [←Finset.sum_sub_distrib]
  simpa only [mul_sub,hz,ENNReal.toReal_zero,mul_zero] using tele d

lemma specialize (s : SE X X Y f i) (t : SE X X Z (f - LinearMap.id) j)
    (h : ∀ n, v.Good (s.F.onH n)) : Y.Closed v ∧ Z.Closed v ∧ Y.euler v = Z.euler v := by
  let d := X.top + Y.top + Z.top
  have hi (n) := Good.uniform (h n)
  have hw (n) : t.F.onH n = s.F.onH n - LinearMap.id := by
    apply LinearMap.ext;intro x
    obtain ⟨z,rfl⟩ := X.cl_surj n x
    rw [LinearMap.sub_apply,LinearMap.id_apply,Map.onH_cl,Map.onH_cl,←map_sub]
    exact congrArg (X.cl _) (Subtype.ext rfl)
  obtain ⟨a,ha⟩ := s.fibre (fun n => (hi n).a) d (by omega)
  obtain ⟨b,hb⟩ := t.fibre (v:=v) (fun n => by rw [hw];exact (hi n).b) d (by omega)
  refine ⟨a,b,ha.trans ((Finset.sum_congr rfl ?_).trans hb.symm)⟩
  intro n _
  rw [hw,(hi n).eq]

end Serre.Plain
end
end

section
open Function TensorProduct
universe u
noncomputable section
namespace Serre.Plain
variable {R : Type u} [CommRing R] (D : Type u) [Ring D]
  (M : Type u) [AddCommGroup M] [Module R M] [Module D M] [SMulCommClass R D M]
  {X Y Z : Plain R} {A B C : Type u} [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]

def extend (f : A →ₗ[R] B) : M ⊗[R] A →ₗ[D] M ⊗[R] B where
  toFun := f.lTensor M
  map_add' := map_add _
  map_smul' := by
    intro d x
    induction x using TensorProduct.inductionOn with
    | add x y h k => rw [smul_add,map_add,map_add,h,k,smul_add]
    | tmul m a => rfl

lemma extend_pure (f : A →ₗ[R] B) (m : M) (x : A) :
    extend D M f (m ⊗ₜ[R] x) = m ⊗ₜ[R] f x := rfl

lemma extend_comp (f : A →ₗ[R] B) (g : B →ₗ[R] C) (x) :
    extend D M g (extend D M f x) = extend D M (g.comp f) x := by
  induction x using TensorProduct.inductionOn with
  | add x y h k => rw [map_add,map_add,map_add,h,k]
  | tmul => rfl

lemma extend_id (x : M ⊗[R] A) : extend D M LinearMap.id x = x := by
  induction x using TensorProduct.inductionOn with
  | add _ _ h k => rw [map_add,h,k]
  | tmul => rfl

lemma extend_retract (f : A →ₗ[R] B) (g : B →ₗ[R] A) (h : ∀ x, g (f x) = x)
    (x : M ⊗[R] A) : extend D M g (extend D M f x) = x := by
  rw [extend_comp,show g.comp f = LinearMap.id from LinearMap.ext h,extend_id]

abbrev coeff (X : Plain R) : Plain D where
  V := M ⊗[R] X.V
  top := X.top
  p i := extend D M (X.p i)
  d := extend D M X.d
  pp := by
    intro i j z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy];split <;> simp
    | tmul m x => rw [extend_pure,extend_pure,pp];split <;> simp
  total := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,Finset.sum_add_distrib,hx,hy]
    | tmul m x => simp only [extend_pure,←tmul_sum,X.total]
  dd := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy,add_zero]
    | tmul m x => rw [extend_pure,extend_pure,dd,tmul_zero]
  dz := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy,add_zero]
    | tmul m x => rw [extend_pure,extend_pure,dz,tmul_zero]
  ds := by
    intro i z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul m x => simp only [extend_pure,ds]

variable {f : X.V →ₗ[R] Y.V} {g : Y.V →ₗ[R] Z.V}

lemma Map.coeff (h : X.Map Y f) :
    (X.coeff D M).Map (Y.coeff D M) (extend D M f) := by
  constructor
  · intro i x hx
    change extend D M _ (extend D M f x) = _
    rw [extend_comp,show (Y.p i).comp f = f.comp (X.p i) from LinearMap.ext (h.p i),
      ←extend_comp,show extend D M (X.p i) x = x from hx]
  intro x
  change extend D M _ (extend D M f x) = extend D M f (extend D M _ x)
  rw [extend_comp,extend_comp,show Y.d.comp f = f.comp X.d from LinearMap.ext h.comm]

def Iso.coeff (e : X.Iso Y) : (X.coeff D M).Iso (Y.coeff D M) where
  e := LinearEquiv.ofLinearMap (extend D M e.e.toLinearMap) (extend D M e.e.symm.toLinearMap)
    (LinearMap.ext (extend_retract D M _ _ e.e.apply_symm_apply))
    (LinearMap.ext (extend_retract D M _ _ e.e.symm_apply_apply))
  hom := e.hom.coeff D M

lemma SE.coeff (s : SE X Y Z f g) (r : Y.V →ₗ[R] X.V) (hr : ∀ x, r (f x) = x) :
    SE (X.coeff D M) (Y.coeff D M) (Z.coeff D M) (extend D M f) (extend D M g) :=
  ⟨s.F.coeff D M,s.G.coeff D M,(show LeftInverse (extend D M r) (extend D M f)
    from extend_retract D M _ _ hr).injective,LinearMap.lTensor_surjective M s.sur,
    lTensor_exact M s.ex s.sur⟩

def coeff_up (X : Plain R) : (X.up.coeff D M).Iso (X.coeff D M).up where
  e := LinearEquiv.refl _ _
  hom := by
    constructor
    · rintro (_|i) x hx
      · have h : x = 0 := by
          have e : extend D M (0 : Module.End R X.V) x = 0 := by
            clear hx
            induction x using TensorProduct.inductionOn with
            | add x y h k => rw [map_add,h,k,add_zero]
            | tmul m x => rw [extend_pure,LinearMap.zero_apply,tmul_zero]
          exact (show extend D M (0 : Module.End R X.V) x = x from hx).symm.trans e
        rw [h,map_zero];exact at_zero _ _
      exact hx
    intro z
    change -extend D M X.d z = extend D M (-X.d) z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,neg_add,hx,hy,map_add]
    | tmul m x => simp [extend_pure,tmul_neg]

end Serre.Plain
end
end

section
open Function TensorProduct
universe u
noncomputable section
namespace Serre

lemma retract_of_surj {R A B C : Type u} [Ring R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] [Module.Projective R C]
    {i : A →ₗ[R] B} {j : B →ₗ[R] C} (hi : Injective i) (hj : Surjective j) (h : Exact i j) :
    ∃ t : B →ₗ[R] A, ∀ x, t (i x) = x := by
  obtain ⟨s,hs⟩ := Module.projective_lifting_property j LinearMap.id hj
  obtain ⟨e,he,_⟩ := h.splitSurjectiveEquiv hi ⟨s,hs⟩
  refine ⟨(LinearMap.fst R A C).comp e.toLinearMap,fun x => ?_⟩
  rw [he,LinearMap.comp_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply];rfl

namespace Ch
variable {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S)
  {X Y Z : Ch S} {f : X.V →ₗ[S] Y.V} {g : Y.V →ₗ[S] Z.V}

def restrictLin (f : X.V →ₗ[S] Y.V) :
    letI := Module.compHom X.V σ
    letI := Module.compHom Y.V σ
    X.V →ₗ[R] Y.V :=
  letI := Module.compHom X.V σ
  letI := Module.compHom Y.V σ
  { toFun := f, map_add' := map_add _, map_smul' := fun r x => map_smul f (σ r) x }

abbrev restrict (X : Ch S) : Plain R where
  V := X.V
  mod := Module.compHom X.V σ
  top := X.top
  p i := restrictLin σ (X.p i)
  d := restrictLin σ X.d
  pp := X.pp
  total := X.total
  dd := X.dd
  dz := X.dz
  ds := X.ds

lemma Map.restrict (h : X.Map Y f) :
    (X.restrict σ).Map (Y.restrict σ) (restrictLin σ f) := ⟨h.deg,h.comm⟩

variable (D : Type u) [Ring D] (M : Type u) [AddCommGroup M] [Module R M] [Module D M]
  [SMulCommClass R D M]

abbrev thru (X : Ch S) := (X.restrict σ).coeff D M
abbrev dropLin (f : X.V →ₗ[S] Y.V) : (X.thru σ D M).V →ₗ[D] (Y.thru σ D M).V :=
  letI := Module.compHom X.V σ; letI := Module.compHom Y.V σ; Plain.extend D M (restrictLin σ f)

lemma Map.thru (h : X.Map Y f) : (X.thru σ D M).Map (Y.thru σ D M) (dropLin σ D M f) :=
  (h.restrict σ).coeff D M

lemma SE.thru (s : SE X Y Z f g) :
    Plain.SE (X.thru σ D M) (Y.thru σ D M) (Z.thru σ D M) (dropLin σ D M f) (dropLin σ D M g) := by
  obtain ⟨t,ht⟩ := retract_of_surj s.inj s.sur s.ex
  have e : Plain.SE (X.restrict σ) (Y.restrict σ) (Z.restrict σ)
      (restrictLin σ f) (restrictLin σ g) :=
    ⟨s.F.restrict σ,s.G.restrict σ,s.inj,s.sur,s.ex⟩
  exact e.coeff D M (restrictLin σ t) ht

lemma acyclic_thru (h : X.Acyclic) : (X.thru σ D M).Acyclic := by
  obtain ⟨k,hk⟩ := h.contract
  letI := Module.compHom X.V σ
  let L := dropLin σ D M k
  let A := X.thru σ D M
  have e (x : A.V) : A.d (L x) + L (A.d x) = x := by
    induction x using TensorProduct.inductionOn with
    | tmul m x =>
      change m ⊗ₜ[R] (X.d (k x) : (X.restrict σ).V) + m ⊗ₜ[R] (k (X.d x) : (X.restrict σ).V) = _
      rw [←tmul_add]
      exact congrArg (fun y : (X.restrict σ).V => m ⊗ₜ[R] y) ((hk x).trans (one_smul S x))
    | add x y hx hy => simp only [map_add];rw [add_add_add_comm,hx,hy]
  intro n
  exact (A.H_subsingleton_iff n).mpr fun x _ hx => ⟨L x,by
    have hw := e x; rwa [hx,map_zero,add_zero] at hw⟩

def Iso.thru (e : X.Iso Y) : (X.thru σ D M).Iso (Y.thru σ D M) :=
  letI := Module.compHom X.V σ
  letI := Module.compHom Y.V σ
  let a : (X.restrict σ).Iso (Y.restrict σ) :=
    ⟨LinearEquiv.ofLinearMap (restrictLin σ e.e.toLinearMap) (restrictLin σ e.e.symm.toLinearMap)
      (LinearMap.ext e.e.apply_symm_apply) (LinearMap.ext e.e.symm_apply_apply),e.hom.restrict σ⟩
  a.coeff D M

abbrev rotation (X : Ch S) (r : S) := (X.mult r).thru σ D M

lemma Map.links (h : X.Map Y f) (r : S) (n) :
    Density.Links ((X.rotation σ D M r).onH n) ((Y.rotation σ D M r).onH n)
      ((h.thru σ D M).onH n) := by
  intro z
  letI := Module.compHom Y.V σ
  rw [←Plain.Map.onH_comp,←Plain.Map.onH_comp]
  apply Plain.Map.onH_congr
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul m x => exact congrArg (fun y : (Y.restrict σ).V => m ⊗ₜ[R] y) (map_smul f r x).symm
  | add x y hx hy => rw [map_add,map_add,hx,hy]

lemma Map.retract_thru {p : Y.V →ₗ[S] X.V} (h : X.Map Y f) (k : Y.Map X p)
    (e : ∀ x, p (f x) = x) (n : ℕ) : Injective ((h.thru σ D M).onH n) := by
  letI := Module.compHom X.V σ
  letI := Module.compHom Y.V σ
  refine LeftInverse.injective (g:=(k.thru σ D M).onH n) ?_
  intro x
  rw [←Plain.Map.onH_comp]
  exact (Plain.Map.onH_congr _ (Plain.Map.id _) (Plain.extend_retract D M (restrictLin σ f) (restrictLin σ p) e) _ _).trans
    (Plain.Map.onH_id _ _ _)

end Ch
end Serre
end
end

section
open Function TensorProduct
universe u
noncomputable section
namespace Serre.Ch
variable {R : Type u} [CommRing R] {X Y Z : Ch R} {P : Ch R → Prop}

structure Stable (P : Ch R → Prop) : Prop where
  part : ∀ {X Y : Ch R} {i j}, X.Map Y i → Y.Map X j → (∀ x, j (i x) = x) → P Y → P X
  middle : ∀ {X Y Z : Ch R} {f g}, SE X Y Z f g → P X → P Z → P Y
  up : ∀ {X}, P X → P X.up

namespace Stable
variable (h : Stable P)
include h
lemma iso (e : X.Iso Y) (q : P X) : P Y :=
  h.part e.symm.hom e.hom e.e.apply_symm_apply q
lemma right (K : Ch R) : Stable (fun X => P (X.tens K)) where
  part i j hi q := by
    refine h.part (i.tens (Map.id K)) (j.tens (Map.id K)) ?_ q
    intro z
    induction z using TensorProduct.inductionOn with
    | add _ _ a b => rw [map_add,map_add,a,b]
    | tmul x y => rw [map_tmul,map_tmul,hi];rfl
  middle s a b := h.middle (s.tens_right K) a b
  up {X} q := h.iso (upTens X K).symm (h.up q)
lemma left (K : Ch R) : Stable (fun X => P (K.tens X)) where
  part i j hi q := by
    refine h.part ((Map.id K).tens i) ((Map.id K).tens j) ?_ q
    intro z
    induction z using TensorProduct.inductionOn with
    | add _ _ a b => rw [map_add,map_add,a,b]
    | tmul x y => rw [map_tmul,map_tmul,hi];rfl
  middle s a b := h.middle (s.tens_left K) a b
  up {X} q := h.iso (X.up.flip K) ((h.right K).up (h.iso (K.flip X) q))

lemma nil (q : P Y) [Subsingleton X.V] : P X :=
  h.part (Map.zero X Y) (Map.zero Y X) (fun _ => Subsingleton.elim _ _) q

omit h in
lemma at_one {A B : Type u} [AddCommGroup A] [Module R A] [Module.Finite R A] [Module.Projective R A]
    [AddCommGroup B] [Module R B] [Module.Finite R B] [Module.Projective R B]
    (f : A →ₗ[R] B) : (one R A).Map (one R B) f where
  deg := by
    rintro (_|n) x hx
    · exact one_at _ _ _
    have hw : 0 = x := hx
    rw [←hw,map_zero];exact at_zero _ _
  comm _ := (map_zero _).symm

lemma single (q : P (one R R)) (A : Type u) [AddCommGroup A] [Module R A]
    [Module.Finite R A] [Module.Projective R A] : P (one R A) := by
  obtain ⟨n,f,hf⟩ := exists_finite_free_surj (R:=R) A
  obtain ⟨i,hi⟩ := Module.projective_lifting_property f LinearMap.id hf
  refine h.part (at_one i) (at_one f) (LinearMap.congr_fun hi) ?_
  clear i hi f hf
  induction n with
  | zero => exact h.nil q
  | succ n ih =>
    let e : (R × (Fin n → R)) ≃ₗ[R] (Fin (n+1) → R) := Fin.consLinearEquiv R (fun _ : Fin (n+1) => R)
    have he : (one R (R × (Fin n → R))).Iso (one R (Fin (n+1) → R)) := ⟨e,at_one _⟩
    exact h.iso he (h.middle (f:=LinearMap.inl R R (Fin n → R)) (g:=LinearMap.snd R R (Fin n → R))
      ⟨at_one _,at_one _,LinearMap.inl_injective,LinearMap.snd_surjective,.inl_snd⟩ q ih)
end Stable

section
variable (R) (A : Type u) [AddCommGroup A] [Module R A] [Module.Finite R A] [Module.Projective R A]
abbrev atN (n : ℕ) : Ch R where
  V := A
  top := n
  p i := if i = n then LinearMap.id else 0
  pp := by intro i j x; split_ifs <;> simp_all
  total := by
    intro x
    rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (Nat.lt_succ_self n)),ite_eq_left rfl]; rfl
    intro i _ hi;rw [ite_eq_right hi];rfl
  d := 0
  dd _ := rfl
  dz _ := rfl
  ds _ _ := (map_zero _).symm

lemma atN_iff (n i) (x : A) : (atN R A n).At i x ↔ i = n ∨ x = 0 := by
  simp only [At,atN];split <;> simp_all [eq_comm]

lemma Stable.atN (h : Stable P) (q : P (one R R)) (n) : P (Ch.atN R A n) := by
  induction n with
  | zero =>
    refine h.iso (X:=one R A) ⟨LinearEquiv.refl _ _,⟨?_,fun _ => rfl⟩⟩ (h.single q A)
    rintro (_|i) x hx
    · exact (atN_iff _ _ _ _ _).mpr (.inl rfl)
    exact (atN_iff _ _ _ _ _).mpr (.inr (show 0 = x from hx).symm)
  | succ n ih =>
    refine h.iso (X:=(Ch.atN R A n).up) ⟨LinearEquiv.refl _ _,⟨?_,fun _ => ?_⟩⟩ (h.up ih)
    · rintro (_|i) x hx
      · exact (atN_iff _ _ _ _ _).mpr (.inr (show 0 = x from hx).symm)
      rw [up_at,atN_iff] at hx
      exact (atN_iff _ _ _ _ _).mpr (hx.imp (congrArg Nat.succ) id)
    exact (neg_zero : -(0:A) = 0).symm
end

end Serre.Ch
end
end

section
open Function TensorProduct
universe u
noncomputable section
namespace Serre.Ch
variable {R : Type u} [CommRing R] {X Y Z : Ch R} {P : Ch R → Prop}

def Below (X : Ch R) (n : ℕ) := ∀ i, n ≤ i → ∀ x, X.p i x = 0

def trim {n} (h : X.Below (n+1)) : Part X where
  f := LinearMap.id - X.p n
  deg := by
    intro i x
    simp only [LinearMap.sub_apply,LinearMap.id_apply,map_sub,pp]
    by_cases he : i = n
    · subst i;simp
    rw [ite_eq_right he,ite_eq_right (Ne.symm he)]
  idem x := by simp [pp]
  stable x := by
    rw [LinearMap.sub_apply,LinearMap.id_apply,←ds,h _ le_rfl,map_zero,sub_zero]

lemma trim_seq {n} (h : X.Below (n+1)) :
    SE (trim h).obj X (atN R (X.G n) n) (trim h).i (X.projG n) := by
  refine ⟨(trim h).inclusion,⟨?_,?_⟩,(trim h).inj,fun x =>
    ⟨x,LinearMap.congr_fun (X.retract n) x⟩,?_⟩
  · intro i x hx
    apply (atN_iff _ _ _ _ _).mpr
    exact or_iff_not_imp_left.mpr fun e => Subtype.ext (hx.zero_of_ne (Ne.symm e))
  · intro x
    apply Subtype.ext
    change 0 = X.p n (X.d x)
    rw [←ds,h _ le_rfl,map_zero]
  intro x
  have he : X.projG n x = 0 ↔ X.p n x = 0 := Subtype.ext_iff
  rw [he]
  constructor
  · intro hx
    exact ⟨(trim h).q x,by change x - X.p n x = x;rw [hx,sub_zero]⟩
  rintro ⟨y,rfl⟩
  exact sub_eq_self.mp ((trim h).fix y)

lemma trim_below {n} (h : X.Below (n+1)) : (trim h).obj.Below n := by
  intro i hi x
  apply (trim h).inj
  rw [←(trim h).inclusion.p,map_zero]
  rcases hi.eq_or_lt with rfl | e
  · exact sub_eq_self.mp ((trim h).fix x)
  exact h i e _

namespace Stable
variable (s : Stable P)
include s
lemma all (q : P (one R R)) (X : Ch R) : P X := by
  suffices ∀ n, ∀ Y : Ch R, Y.Below n → P Y from
    this (X.top+1) X fun i hi => X.high hi
  intro n
  induction n with
  | zero =>
    intro Y h
    have : Subsingleton Y.V := (subsingleton_iff_forall_eq 0).mpr fun x => by
      rw [←Y.total x];exact Finset.sum_eq_zero fun i _ => h i (by omega) _
    exact s.nil q
  | succ n ih =>
    intro Y h
    exact s.middle (trim_seq h) (ih _ (trim_below h)) (s.atN _ _ q n)

lemma tensor (q : P X) (Y : Ch R) : P (X.tens Y) :=
  (s.left X).all (s.iso (unitR X).symm q) Y

lemma build (xs : List R) (q : P (koszul xs)) (Y : Ch R) : P (Y.kos xs) :=
  s.iso (kosIso Y xs) (s.tensor q Y)

end Stable
end Serre.Ch
end
end

section
open Function TensorProduct
universe u
noncomputable section
namespace Serre.Ch
variable {R : Type u} [CommRing R] {X Y : Ch R} {P : Ch R → Prop} {I : Ideal R}

lemma Contract.null {r : R} (h : X.Contract r) : X.Null X (r • LinearMap.id) := by
  obtain ⟨k,hk⟩ := h
  let t := ∑ i ∈ Finset.range (X.top+1), (X.p (i+1)).comp (k.comp (X.p i))
  have ht {i x} (hx : X.At i x) : t x = X.p (i+1) (k x) := by
    by_cases h : X.top < i
    · rw [hx.high h];simp
    rw [show t = _ from rfl]
    unfold t
    rw [LinearMap.sum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega))]
    · simp only [LinearMap.comp_apply,show X.p i x = x from hx]
    intro j _ hj
    simp only [LinearMap.comp_apply,hx.zero_of_ne hj,map_zero]
  refine ⟨t,fun _ _ hx => by rw [ht hx];exact at_p _ _ _,fun x => ?_⟩
  refine X.induction (fun y => X.d (t y) + t (X.d y) = r • y) (by simp)
    (fun a b ha hb => by rw [map_add,map_add,map_add,map_add,smul_add,←ha,←hb];abel) ?_ x
  intro i y hy
  have e : t (X.d y) = X.p i (k (X.d y)) := by
    cases i with
    | zero => rw [hy.d_zero];simp
    | succ i => exact ht hy.d
  rw [ht hy,e,ds,←map_add,hk,map_smul,show X.p i y = y from hy]

namespace Stable
variable (s : Stable P)
include s

lemma cut_pow {r : R} (q : P (X.cut r)) (n : ℕ) : P (X.cut (r^(n+1))) := by
  induction n with
  | zero => simpa using q
  | succ n ih =>
    let a := (X.mult (r^(n+1))).comp (X.mult r)
    let b := X.mult (r^(n+1+1))
    have e : a.cone.Iso b.cone := a.cone_congr b (.refl _) (.refl _) (by
      intro x
      change r^(n+1) • r • x = r^(n+1+1) • x
      rw [smul_smul,pow_succ r (n+1)])
    exact s.iso e (s.part (inl _ _) (fst _ _) (fun _ => rfl)
      (s.middle ((X.mult r).oct_seq (X.mult _)) q ih))

lemma uncut {r : R} (q : P (X.cut r)) (h : X.Contract r) : P X := by
  obtain ⟨t,ht,he⟩ := h.null
  let g := (LinearMap.fst R X.V X.V) + t.comp (LinearMap.snd _ _ _)
  have hg : (X.cut r).Map X g := by
    constructor
    · intro i x hx
      have ha : X.At i x.1 := congrArg Prod.fst (show (X.cut r).p i x = x from hx)
      have hb : X.up.At i x.2 := congrArg Prod.snd (show (X.cut r).p i x = x from hx)
      refine ha.add ?_
      cases i with
      | zero =>
        change X.At 0 (t x.2)
        rw [←show 0 = x.2 from hb,map_zero];exact at_zero _ _
      | succ i => exact ht _ _ hb
    rintro ⟨x,y⟩
    change X.d (x + t y) = X.d x + (r • LinearMap.id : Module.End R X.V) y + t (-X.d y)
    rw [map_add,map_neg,←he];abel
  exact s.part (X.mult r).cone_seq.F hg (fun x => by change x + t 0 = x;simp) q

lemma recover [IsNoetherianRing R] (h : X.On I) (xs : List R) (hi : ∀ x ∈ xs, x ∈ I)
    (q : P (X.kos xs)) : P X := by
  induction xs generalizing X with
  | nil => exact q
  | cons r xs ih =>
    have a := ih (h.lineTens r le_sup_left) (fun x hx => hi x (List.mem_cons_of_mem _ hx)) q
    obtain ⟨n,k,hk⟩ := h.supported.contract (hi r List.mem_cons_self)
    exact s.uncut (s.cut_pow (s.iso (lineCut r X) a) n)
      ⟨r • k,fun x => by simp only [LinearMap.smul_apply,map_smul,←smul_add,hk,pow_succ',smul_smul]⟩

lemma generate [IsNoetherianRing R] (xs : List R) (hi : ∀ x ∈ xs, x ∈ I)
    (q : P (koszul xs)) (h : X.On I) : P X :=
  s.recover h xs hi (s.build xs q X)

end Stable
end Serre.Ch
end
end

section
open Function TensorProduct
universe u
noncomputable section
namespace Serre.Ch
variable {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S)
  {D : Type u} [Ring D] (v : Density D) (M : Type u) [AddCommGroup M] [Module R M]
  [Module D M] [SMulCommClass R D M]

def up_thru (X : Ch S) : (X.up.thru σ D M).Iso (X.thru σ D M).up :=
  letI := Module.compHom X.V σ
  let a : (X.up.restrict σ).Iso (X.restrict σ).up :=
    ⟨LinearEquiv.refl _ _,⟨by rintro (_|i) x hx <;> exact hx,fun _ => rfl⟩⟩
  (a.coeff D M).trans (Plain.coeff_up D M (X.restrict σ))

def Controlled (r : S) (X : Ch S) := ∀ n, v.Good ((X.rotation σ D M r).onH n)

lemma stable_controlled (r : S) : Stable (Controlled σ v M r) where
  part h k e q n :=
    Density.Good.of_sub (q n) (h.links σ D M r n) (h.retract_thru σ D M k e n)
  middle s a b n := Density.Good.middle (a n) (b n) (s.F.links σ D M r n)
    (s.G.links σ D M r n) ((s.thru σ D M).ex_mid n)
  up {X} q := by
    let e : (X.up.thru σ D M).Iso (X.thru σ D M).up := X.up_thru σ M (D:=D)
    rintro (_|n)
    · have := (X.thru σ D M).up_sub
      have := (e.onH 0).toEquiv.subsingleton
      intro N _ _ k t hi l
      exact Density.Good.of_surj (g:=(X.up.rotation σ D M r).onH 0) (q 0) (i:=0) (fun _ => Subsingleton.elim _ _)
        (fun _ => ⟨0,Subsingleton.elim _ _⟩) k t hi l
    intro N _ _ k t hi l
    let j := ((X.thru σ D M).upH n).trans (e.onH (n+1)).symm
    refine Density.Good.of_surj (g:=(X.up.rotation σ D M r).onH (n+1)) (q n) (i:=j.toLinearMap) ?_ j.surjective k t hi l
    intro x
    obtain ⟨y,rfl⟩ := (X.thru σ D M).cl_surj n x
    letI := Module.compHom X.V σ
    have he (x : (X.thru σ D M).V) : e.e.symm x = x := Plain.extend_id D M x
    apply congrArg ((X.up.thru σ D M).cl _)
    apply Subtype.ext
    change dropLin σ D M (X:=X.up) (Y:=X.up) (r • LinearMap.id) (e.e.symm y.val) =
      e.e.symm (dropLin σ D M (X:=X) (Y:=X) (r • LinearMap.id) y.val)
    rw [he,he];rfl

lemma stable_closed : Stable (fun X : Ch S => (X.thru σ D M).Closed v) where
  part h k e q n := ne_top_of_le_ne_top (q n) (v.bound _ (h.retract_thru σ D M k e n))
  middle s a b := (s.thru σ D M).closed a b
  up {X} q := by
    let e : (X.up.thru σ D M).Iso (X.thru σ D M).up := X.up_thru σ M (D:=D)
    apply e.symm.closed
    rintro (_|n)
    · have := (X.thru σ D M).up_sub
      rw [v.zero];exact ENNReal.zero_ne_top
    rw [←v.at_iso ((X.thru σ D M).upH n)];exact q n

abbrev withModule (D : Type u) [Ring D] (M : Type u) [AddCommGroup M] [Module R M]
    [Module D M] [SMulCommClass R D M] (X : Ch R) := X.thru (RingHom.id R) D M

def BoundedBy (I : Ideal R) := ∀ {X : Ch R}, X.On I → (X.withModule D M).Closed v

lemma bound_kos [IsNoetherianRing R] {I : Ideal R} (xs : List R) (hi : ∀ x ∈ xs, x ∈ I)
    (q : ((koszul xs).withModule D M).Closed v) : BoundedBy v M I :=
  fun h => (stable_closed (RingHom.id R) v M).generate xs hi q h

end Serre.Ch
end
end

section
open Function TensorProduct
universe u
noncomputable section
namespace Serre.Plain
variable {D : Type u} [Ring D] {X Y : Plain D} {v : Density D}

lemma good_polynomial {f : Y.V →ₗ[D] Y.V} (hf : Y.Map Y f)
    {p : ℕ → Y.V →ₗ[D] X.V} {i : ℕ → X.V →ₗ[D] Y.V}
    (hp : ∀ n, Y.Map X (p n)) (hi : ∀ n, X.Map Y (i n))
    (he : ∀ n m x, p n (i m x) = if m = n then x else 0)
    (h : ∀ n y, p (n+1) (f y) = p n y)
    (gen : ∀ Q : Y.V → Prop, (∀ n x, Q (i n x)) →
      (∀ x y, Q x → Q y → Q (x+y)) → ∀ z, Q z)
    (hv : X.Closed v) (d) : v.Good (hf.onH d) := by
  have dec (y : Y.V) : ∃ N, ∀ k ≥ N, (∀ j ≥ k, p j y = 0) ∧
      ∑ n ∈ Finset.range k, i n (p n y) = y := by
    refine gen (fun z => ∃ N, ∀ k ≥ N, (∀ j ≥ k, p j z = 0) ∧
      ∑ n ∈ Finset.range k, i n (p n z) = z) ?_ ?_ y
    · intro n x
      refine ⟨n+1,fun k hk => ⟨fun j hj => by rw [he,ite_eq_right (by omega)],?_⟩⟩
      rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr hk),he,ite_eq_left rfl]
      intro j _ hj
      rw [he,ite_eq_right (Ne.symm hj),map_zero]
    intro x y hx hy
    obtain ⟨m,hm⟩ := hx
    obtain ⟨n,hn⟩ := hy
    refine ⟨max m n,fun k hk => ?_⟩
    obtain ⟨a,b⟩ := hm k (by omega)
    obtain ⟨c,d⟩ := hn k (by omega)
    exact ⟨fun j hj => by rw [map_add,a _ hj,c _ hj,zero_add],by
      simp only [map_add,Finset.sum_add_distrib,b,d]⟩
  intro N _ _ l t ht hl
  refine Density.good_shift (f:=hf.onH d) (fun n => (hp n).onH d) ?_ ?_ ?_ (hv d) l t ht hl
  · intro y
    obtain ⟨z,rfl⟩ := Y.cl_surj d y
    obtain ⟨N,a⟩ := dec z
    exact ⟨N,fun j hj => by
      rw [Map.onH_cl,show (hp j).onCycles d z = 0 from Subtype.ext ((a N le_rfl).1 j hj),map_zero]⟩
  · intro y hy
    obtain ⟨z,rfl⟩ := Y.cl_surj d y
    obtain ⟨N,a⟩ := dec z
    have hz : ∑ n ∈ Finset.range N, (hi n).onCycles d ((hp n).onCycles d z) = z := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      exact (a N le_rfl).2
    have e := congrArg (Y.cl d) hz
    rw [map_sum] at e
    exact e.symm.trans (Finset.sum_eq_zero fun n _ => by
      rw [←Map.onH_cl,←Map.onH_cl,hy n,map_zero])
  intro j y
  rw [←Map.onH_comp]
  exact Map.onH_congr _ _ (h j) _ _

end Serre.Plain
end
end

section
open Function TensorProduct Polynomial
universe u
noncomputable section
namespace Serre.Ch
variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* S}

namespace Base
def pushIso {X : Ch R} {A B : Ch S} (a : Base σ X A) (e : A.Iso B) : Base σ X B where
  f := e.e.toLinearMap.comp a.f
  free := a.free.of_equiv e.e
  p n x := by rw [LinearMap.comp_apply,e.hom.p,a.p];rfl
  d x := by rw [LinearMap.comp_apply,e.hom.comm,a.d];rfl

def kos {X : Ch R} {A : Ch S} (a : Base σ X A) (xs : List R) :
    Base σ (X.kos xs) (A.kos (xs.map σ)) :=
  match xs with
  | [] => a
  | x::xs => Base.kos (((a.cut x).transport (lineCut x X).symm).pushIso (lineCut (σ x) A).symm) xs

variable {F : Ch R} {A : Ch (polys R)} (a : Base C F A)
local instance polyV (G : Ch (polys R)) : Module R G.V := Module.compHom G.V C

def insertAt (n : ℕ) : F.V →ₗ[R] A.V where
  toFun x := (Polynomial.X : polys R)^n • a.f x
  map_add' x y := by rw [map_add,smul_add]
  map_smul' r x := by
    rw [map_smulₛₗ]
    exact smul_comm _ _ _

lemma insert_p (i n x) : A.p i (a.insertAt n x) = a.insertAt n (F.p i x) := by
  change A.p i ((Polynomial.X : polys R)^n • a.f x) = (Polynomial.X : polys R)^n • a.f (F.p i x)
  rw [map_smul,a.p]
lemma insert_d (n x) : A.d (a.insertAt n x) = a.insertAt n (F.d x) := by
  change A.d ((Polynomial.X : polys R)^n • a.f x) = (Polynomial.X : polys R)^n • a.f (F.d x)
  rw [map_smul,a.d]

lemma insert_map (n) : (F.restrict (RingHom.id R)).Map (A.restrict C) (a.insertAt n) :=
  ⟨fun i x h => (a.insert_p i n x).trans (congrArg _ h),a.insert_d _⟩

lemma insert_ind (P : A.V → Prop) (h : ∀ i x, P (a.insertAt i x))
    (add : ∀ x y, P x → P y → P (x+y)) (y : A.V) : P y := by
  suffices ∀ z : A.V, ∀ p : polys R, P (p • z) by simpa using this y 1
  apply a.free.ind
  · intro p;rw [smul_zero,←map_zero (a.insertAt 0)];exact h _ _
  · intro x y hx hy p;rw [smul_add];exact add _ _ (hx p) (hy p)
  · intro r x hx p;rw [smul_smul];exact hx _
  intro x p
  induction p using Polynomial.induction_on' with
  | add _ _ hx hy => rw [add_smul];exact add _ _ hx hy
  | monomial n r =>
    rw [←C_mul_X_pow_eq_monomial,mul_comm,mul_smul,←map_smulₛₗ]
    exact h n (r • x)

def polyConst (F : Ch R) : F.V →ₛₗ[(C : R →+* polys R)] PolynomialModule R F.V where
  toFun := PolynomialModule.lsingle R 0
  map_add' := map_add _
  map_smul' r x := (map_smul (PolynomialModule.lsingle R 0) r x).trans
    (IsScalarTower.algebraMap_smul (polys R) r _).symm

def pick (n : ℕ) : A.V →ₗ[R] F.V where
  toFun x := (a.free.lift (polyConst F) x).coeff n
  map_add' := by intros;simp
  map_smul' r x := by
    change (a.free.lift (polyConst F) (C r • x)).coeff n = r • _
    rw [map_smul,show C r = Polynomial.monomial 0 r from rfl,PolynomialModule.monomial_smul_apply]
    simp

lemma pick_insert (n m x) : a.pick n (a.insertAt m x) = if m = n then x else 0 := by
  change (a.free.lift (polyConst F) ((Polynomial.X : polys R)^m • a.f x)).coeff n = _
  rw [map_smul,a.free.apply,X_pow_eq_monomial]
  change (Polynomial.monomial m (1:R) • PolynomialModule.lsingle R 0 x).coeff n = _
  rw [PolynomialModule.monomial_smul_lsingle,one_smul,add_zero,PolynomialModule.lsingle_apply]

lemma pick_p (i n) (y) : F.p i (a.pick n y) = a.pick n (A.p i y) := by
  refine a.insert_ind (fun y => F.p i (a.pick n y) = a.pick n (A.p i y)) ?_ ?_ y
  · intro m x;rw [insert_p,pick_insert,pick_insert];split <;> simp
  intro x y hx hy;rw [map_add,map_add,map_add,map_add,hx,hy]
lemma pick_d (n) (y) : F.d (a.pick n y) = a.pick n (A.d y) := by
  refine a.insert_ind (fun y => F.d (a.pick n y) = a.pick n (A.d y)) ?_ ?_ y
  · intro m x;rw [insert_d,pick_insert,pick_insert];split <;> simp
  intro x y hx hy;rw [map_add,map_add,map_add,map_add,hx,hy]

lemma pick_map (n) : (A.restrict C).Map (F.restrict (RingHom.id R)) (a.pick n) :=
  ⟨fun i x h => (a.pick_p i n x).trans (congrArg _ h),a.pick_d _⟩

lemma pick_rotate (n) (x : A.V) : a.pick (n+1) ((Polynomial.X : polys R) • x) = a.pick n x := by
  change (a.free.lift (polyConst F) ((Polynomial.X : polys R) • x)).coeff (n+1) = _
  rw [map_smul,←pow_one (Polynomial.X : polys R),X_pow_eq_monomial,PolynomialModule.monomial_smul_apply]
  simp only [Nat.le_add_left,ite_true,one_smul,Nat.add_sub_cancel];rfl

end Base
end Serre.Ch
end
end

section
open Function TensorProduct Polynomial
universe u
noncomputable section
namespace Serre.Ch
variable {R : Type u} [CommRing R] {D : Type u} [Ring D] {v : Density D}
  {M : Type u} [AddCommGroup M] [Module R M] [Module D M] [SMulCommClass R D M]
  {A : Ch (polys R)} {F : Ch R} {I : Ideal R}

local instance polyV (G : Ch (polys R)) : Module R G.V := Module.compHom G.V C

lemma Base.control (a : Base C F A) (h : (F.withModule D M).Closed v) :
    Controlled C v M Polynomial.X A := by
  intro n N _ _ k t ht l
  refine Plain.good_polynomial (A.rotation C D M Polynomial.X)
    (fun j => (a.pick_map j).coeff D M) (fun j => (a.insert_map j).coeff D M)
    ?_ ?_ ?_ h n k t ht l
  · intro i j z
    induction z using TensorProduct.inductionOn with
    | tmul m x =>
      rw [Plain.extend_pure,Plain.extend_pure,a.pick_insert];split <;> simp
    | add x y hx hy => rw [map_add,map_add,hx,hy];split <;> simp
  · intro i z
    induction z using TensorProduct.inductionOn with
    | tmul m x => exact congrArg (fun u : F.V => m ⊗ₜ[R] u) (a.pick_rotate _ x)
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
  intro Q hi ha z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => exact ha _ _ hx hy
  | tmul m y =>
    exact a.insert_ind (fun y => Q (m ⊗ₜ[R] y)) (fun i x => hi i (m ⊗ₜ[R] x))
      (fun x y hx hy => by rw [tmul_add];exact ha _ _ hx hy) y

lemma Controlled.of_kos [IsNoetherianRing R] (xs : List R) (hi : ∀ x ∈ xs, x ∈ I)
    (h : ((koszul xs).withModule D M).Closed v) (b : A.On (along I)) :
    Controlled C v M Polynomial.X A := by
  refine (stable_controlled C v M Polynomial.X).generate (xs.map C) ?_
    (((Base.unit C).kos xs).control h) b
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact Ideal.mem_map_of_mem C (hi _ hy)

namespace Base
variable {r : R} (a : Base (atVal r) A F)

def toAt : A.V →ₗ[R] F.V where
  toFun := a.f
  map_add' := map_add _
  map_smul' s x := by
    change a.f (C s • x) = s • a.f x
    rw [map_smulₛₗ];simp [atVal]

lemma toAt_surj : Surjective a.toAt := by
  apply a.free.ind (fun x => ∃ y : A.V, a.toAt y = x)
  · exact ⟨0,map_zero _⟩
  · rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩;exact ⟨x+y,map_add _ _ _⟩
  · rintro s _ ⟨x,rfl⟩;exact ⟨s • x,map_smul _ _ _⟩
  intro x;exact ⟨x,rfl⟩

abbrev divOp (A : Ch (polys R)) (r : R) :=
  restrictLin (C : R →+* polys R) (X:=A) (Y:=A)
    ((Polynomial.X - C r) • (LinearMap.id : Module.End (polys R) A.V))

lemma div_inj (A : Ch (polys R)) (r : R) : Injective (divOp A r) :=
  Module.Flat.isSMulRegular_of_nonZeroDivisors (M:=A.V) (monic_X_sub_C r).mem_nonZeroDivisors

lemma div_exact : Exact (divOp A r) a.toAt := by
  let P := LinearMap.range (divOp A r)
  let q : A.V →ₛₗ[atVal r] A.V ⧸ P :=
    { toFun := P.mkQ
      map_add' := map_add _
      map_smul' := by
        intro p x
        change P.mkQ (p • x) = Polynomial.eval r p • P.mkQ x
        rw [←map_smul,←sub_eq_zero,←map_sub]
        apply (Submodule.Quotient.mk_eq_zero P).mpr
        change p • x - C (Polynomial.eval r p) • x ∈ P
        obtain ⟨s,hs⟩ := X_sub_C_dvd_sub_C_eval (p:=p) (a:=r)
        rw [←sub_smul,hs,mul_smul]
        exact ⟨s • x,rfl⟩ }
  intro x
  constructor
  · intro hx
    have h := a.free.apply q x
    rw [show a.f x = 0 from hx,map_zero] at h
    exact (Submodule.Quotient.mk_eq_zero P).mp h.symm
  rintro ⟨y,rfl⟩
  change a.f ((Polynomial.X - C r) • y) = 0
  rw [map_smulₛₗ];simp [atVal]

lemma div_seq : Plain.SE (A.restrict C) (A.restrict C) (F.restrict (RingHom.id R))
    (divOp A r) a.toAt :=
  ⟨(A.mult (Polynomial.X - C r)).restrict C,
    ⟨fun i x hx => (a.p i x).trans (congrArg a.f hx),a.d⟩,div_inj A r,a.toAt_surj,a.div_exact⟩

lemma spec_seq (D : Type u) [Ring D] (M : Type u) [AddCommGroup M] [Module R M] [Module D M]
    [SMulCommClass R D M] :
    Plain.SE (A.thru C D M) (A.thru C D M) (F.withModule D M)
      (Plain.extend D M (divOp A r)) (Plain.extend D M a.toAt) := by
  obtain ⟨t,ht⟩ := retract_of_surj (div_inj A r) a.toAt_surj a.div_exact
  exact a.div_seq.coeff D M t ht

end Base
end Serre.Ch
end
end

section
open Function TensorProduct Polynomial
universe u
noncomputable section
namespace Serre.Ch
variable {R : Type u} [CommRing R] {D : Type u} [Ring D] {v : Density D}
  {M : Type u} [AddCommGroup M] [Module R M] [Module D M] [SMulCommClass R D M]
  {A : Ch (polys R)} {F G : Ch R} {I : Ideal R}

local instance polyVDensity (G : Ch (polys R)) : Module R G.V := polyV G

abbrev polOp (A : Ch (polys R)) :=
  restrictLin (C : R →+* polys R) (X:=A) (Y:=A)
    ((Polynomial.X : polys R) • (LinearMap.id : Module.End (polys R) A.V))

lemma pol_zero (A : Ch (polys R)) : Base.divOp A 0 = polOp A := by
  unfold Base.divOp
  rw [map_zero,sub_zero]

lemma pol_one (A : Ch (polys R)) (D : Type u) [Ring D] (M : Type u) [AddCommGroup M]
    [Module R M] [Module D M] [SMulCommClass R D M] :
    Plain.extend D M (Base.divOp A 1) = Plain.extend D M (polOp A) - LinearMap.id := by
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add,hx,hy,map_add]
  | tmul m x =>
    change m ⊗ₜ[R] ((Polynomial.X - C (1:R)) • x) = m ⊗ₜ[R] ((Polynomial.X : polys R) • x) - m ⊗ₜ[R] x
    rw [map_one,sub_smul,one_smul,tmul_sub]

lemma Controlled.euler (h : Controlled C v M Polynomial.X A)
    (a : Base (atVal 0) A F) (b : Base (atVal 1) A G) :
    (F.withModule D M).euler v = (G.withModule D M).euler v := by
  have s := a.spec_seq D M
  have t := b.spec_seq D M
  rw [pol_zero] at s
  rw [pol_one] at t
  exact (Plain.specialize s t h).2.2

variable [IsNoetherianRing R]
def measured {xs : List R} (hi : ∀ x ∈ xs, x ∈ I)
    (h : ((koszul xs).withModule D M).Closed v) : Index I where
  val X := (X.withModule D M).euler v
  zero e := (acyclic_thru (RingHom.id R) D M e).euler _
  iso e := (e.thru (RingHom.id R) D M).euler _
  plus e a b := (e.thru (RingHom.id R) D M).euler (bound_kos v M xs hi h a) (bound_kos v M xs hi h b)
  move fam := (Controlled.of_kos xs hi h fam.bound).euler fam.start fam.stop

lemma ofList_exists (I : Ideal R) : ∃ xs : List R, Ideal.ofList xs = I := by
  classical
  obtain ⟨s,hs⟩ := IsNoetherian.noetherian I
  exact ⟨s.toList,by simpa [Ideal.ofList] using hs⟩

def BoundedBy.index (h : BoundedBy v M I) : Index I :=
  let xs := (ofList_exists I).choose
  have e : Ideal.ofList xs = I := (ofList_exists I).choose_spec
  measured (xs:=xs) (I:=I) (fun x hx => by rw [←e];exact Ideal.subset_span hx)
    (h (On.kos (On.bottom (one R R)) xs (by rw [bot_sup_eq,e];exact Ideal.le_radical)))

end Serre.Ch
end
end

section
open Function TensorProduct IsLocalRing
open scoped ENNReal
universe u
noncomputable section
namespace Serre
variable {R : Type u} [CommRing R]

def Plain.scalar (Y : Plain R) : (Y.coeff R R).Iso Y where
  e := TensorProduct.lid R Y.V
  hom := by
    have he (f : Module.End R Y.V) (z : R ⊗[R] Y.V) :
        f (TensorProduct.lid R Y.V z) = TensorProduct.lid R Y.V (extend R R f z) := by
      induction z using TensorProduct.inductionOn with
      | add _ _ hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
      | tmul r x => rw [lid_tmul,map_smul,extend_pure,lid_tmul]
    exact ⟨fun i x hx => (he (Y.p i) x).trans (congrArg _ hx),he _⟩

namespace Ch
variable {X : Ch R}
lemma ordinary_closed (h : X.Closed) :
    (X.withModule R R).Closed (Density.ordinary R) := by
  apply (Plain.scalar (X.restrict (RingHom.id R))).symm.closed
  intro i
  exact ENat.toENNReal_ne_top.mpr (Module.length_ne_top_iff.mpr (h i))

lemma real_cast_length (n : ℕ∞) : (n : ℝ≥0∞).toReal = (n.toNat : ℝ) := by
  by_cases e : n = ⊤
  · simp [e]
  obtain ⟨k,rfl⟩ := ENat.ne_top_iff_exists.mp e
  simp

lemma ordinary_val (X : Ch R) :
    (X.withModule R R).euler (Density.ordinary R) = (X.euler : ℝ) := by
  rw [(Plain.scalar (X.restrict (RingHom.id R))).euler,
    Plain.euler_range _ _ X.top le_rfl,euler_range _ _ le_rfl,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro n _
  change (-1:ℝ)^n * (Module.length R (X.H n) : ℝ≥0∞).toReal = _
  rw [real_cast_length];push_cast;rfl

variable (R) [IsRegularLocalRing R]
def ordinaryIndex : Index (maximalIdeal R) :=
  BoundedBy.index (show BoundedBy (Density.ordinary R) R (maximalIdeal R) from
    fun h => ordinary_closed (On.closed h))
lemma ordinary_standard : Standard (ordinaryIndex R) := ordinary_val

end Ch
end Serre
end
end

end SerrePositiveModulesAux
