import Conjectures.MathEncyclopedia.SerrePositiveModules.Comparison

-- SPDX-License-Identifier: Apache-2.0
namespace SerrePositiveModulesAux

section
open Function Module TensorProduct IsLocalRing PowerSeries
open scoped ENNReal
universe u
noncomputable section
namespace Serre
variable {R H : Type u} [CommRing R] [IsLocalRing R] [CommRing H] [Algebra (PowerSeries R) H]
    {p : ℕ} [hp : Fact p.Prime]
    {w : Room (PowerSeries R) H} (e : Piece w p)
    {U : Type u} [AddCommGroup U] [Module H U] [Module w.D U] [Module R U]

structure Ground (q : e.V →ₗ[w.D] U) : Prop where
  lin : ∀ a : H, ∀ z, q (a • z) = a • q z
  sur : Surjective q
  ker : ∀ z, q z = 0 ↔ ∃ y, z = tau R H • y
  act : ∀ (r:R) (u:U), fromBase R H r • u = r • u

lemma ground : ∃ (U : Type u) (_ : AddCommGroup U) (_ : Module H U) (_ : Module w.D U)
    (_ : Module R U) (_ : SMulCommClass H w.D U) (_ : SMulCommClass R w.D U)
    (q : e.V →ₗ[w.D] U), Ground e q := by
  let L := Ideal.span {tau R H}
  let Y := Fibre e.V L
  letI := twist (fromBase R H) Y
  exact ⟨Y,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,twist_comm (fromBase R H),
    toFibre w.D e.V L,fun _ _ => rfl,fibre_sur _ _ _,fun z => (fibre_ker _ _ _ z).trans times_one,
    fun _ _ => rfl⟩

namespace Ground
variable {e} {q : e.V →ₗ[w.D] U} (b : Ground e q)

include b

lemma kills {a : H} (ha : a ∈ e.x.blot (tau R H)) (u : U) : a • u = 0 := by
  obtain ⟨z,rfl⟩ := b.sur u
  rw [←b.lin]
  exact (b.ker _).mpr (Sprout.div_ray ha z)

lemma drops (a : (PowerSeries R)) (z : e.V) : q (a • z) = constantCoeff a • q z := by
  rw [←b.act,←b.lin,←IsScalarTower.algebraMap_smul H,b.lin,b.lin,←sub_eq_zero,←sub_smul]
  apply b.kills
  obtain ⟨v,hv⟩ := (X_dvd_iff (φ:=a-C (constantCoeff a))).mpr (by
    rw [map_sub,constantCoeff_C,sub_self])
  intro i
  change tau R H ∣ (algebraMap (PowerSeries R) H a - algebraMap (PowerSeries R) H (C (constantCoeff a))) * _
  rw [←map_sub,hv,map_mul]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

lemma from_ker {z : e.V} (h : q z = 0) : ∃ y, z = (X:(PowerSeries R)) • y := by
  obtain ⟨y,hy⟩ := (b.ker _).mp h
  exact ⟨y,hy.trans (IsScalarTower.algebraMap_smul H X _)⟩

lemma flat [IsNoetherianRing R] : Module.Flat R U := by
  have : Module.Flat (PowerSeries R) e.V := e.flat
  exact image_flat (f:=constantCoeff) (fun r => ⟨C r,constantCoeff_C r⟩) constantCoeff_X
    q b.sur b.drops (fun _ hz => b.from_ker hz)

lemma finite [SMulCommClass R w.D U] : mass w.v (maximalIdeal R) U ≠ ∞ := by
  have he : mass w.v (maximalIdeal (PowerSeries R)) e.V = mass w.v (maximalIdeal R) U := by
    refine mass_change _ q b.sur ?_ ?_ ?_
    · intro a ha x;exact ⟨_,(mem_ps_max _).mp ha,b.drops a x⟩
    · intro a ha;exact ⟨C a,(mem_ps_max _).mpr (by rwa [constantCoeff_C]),
        fun x => by rw [b.drops,constantCoeff_C]⟩
    intro z hz
    obtain ⟨y,rfl⟩ := b.from_ker hz
    exact Submodule.smul_mem_smul ps_X_mem_max Submodule.mem_top
  rw [←he];exact e.finite

lemma pane {T S : Type u} [CommRing T] [CommRing S] [SMulCommClass H w.D U]
    {f : T →+* S} {r : T} {α : T →+* H}
    (hf : Surjective f) (hk : RingHom.ker f = Ideal.span {r})
    (hs : Switch (tau R H) (α r) e.x.u) :
    ∃ _ : Module S U, SMulCommClass S w.D U ∧ SMulCommClass S H U ∧ Pane f r α q := by
  refine pane_module hf hk α q b.lin b.sur (fun z => ?_)
  rw [b.ker]
  exact ⟨fun ⟨y,hy⟩ => hy.symm ▸ Sprout.div_ray (fun n => (hs n).2) y,
    fun ⟨y,hy⟩ => hy.symm ▸ Sprout.div_ray (fun n => (hs n).1) y⟩

end Ground
end Serre
end
end

section
open Function Module IsLocalRing
universe u
noncomputable section
namespace Serre
variable {R C H : Type u} [CommRing R] [IsLocalRing R] [CommRing C] [Algebra R C]
    [CommRing H] [Algebra (PowerSeries R) H] {p : ℕ} [hp : Fact p.Prime]
    {w : Room (PowerSeries R) H} {e : Piece w p} {J : Ideal C}
    {l : C →+* face R H}

def ActionAt (l : C →+* face R H) (J : Ideal C) (U : Type u) [AddCommGroup U]
    [Module H U] [Module (C ⧸ J) U] :=
  ∀ y x, drop R H x = l y → ∀ u : U, Ideal.Quotient.mk J y • u = x • u

structure OnComponent (e : Piece w p) (J : Ideal C) (l : C →+* face R H) : Prop where
  coeff : ∀ r, l (algebraMap R C r) = faceBase R H r
  kill : ∀ y ∈ J, ∀ i, l y * drop R H (e.x.u i) = 0

namespace OnComponent
variable {U : Type u} [AddCommGroup U] [Module H U] [Module w.D U] [Module R U]
    [SMulCommClass H w.D U] {q : e.V →ₗ[w.D] U}

lemma action (b : OnComponent e J l) (d : Ground e q) :
    ∃ _ : Module (C ⧸ J) U, SMulCommClass (C ⧸ J) w.D U ∧
      IsScalarTower R (C ⧸ J) U ∧ ActionAt l J U := by
  have hs : Surjective (drop R H) := Ideal.Quotient.mk_surjective
  obtain ⟨m,hd,_,h⟩ := factor_module (D:=w.D) (W:=U) hs (RingHom.id H) (by
    intro x hx
    apply d.kills
    intro n;exact dvd_mul_of_dvd_left ((drop_zero R H).mp hx) _)
  have hd' (x : H) (u : U) : drop R H x • u = x • u := h x u
  have hq : Surjective (Ideal.Quotient.mk J) := Ideal.Quotient.mk_surjective
  obtain ⟨n,hn,_,hn'⟩ := factor_module (D:=w.D) (W:=U) hq l (by
    intro y hy u
    obtain ⟨x,hx⟩ := hs (l y)
    rw [←hx,hd']
    apply d.kills
    apply Sprout.blot_drop (f:=drop R H) (fun _ => drop_zero R H)
    intro i
    rw [hx]
    exact b.kill _ (Ideal.Quotient.eq_zero_iff_mem.mp hy) i)
  have hr : ActionAt l J U := by
    intro y x hx u;rw [hn',←hx,hd']
  refine ⟨n,hn,IsScalarTower.of_algebraMap_smul ?_,hr⟩
  intro r u
  exact (hr (algebraMap R C r) (fromBase R H r) (b.coeff r).symm u).trans (d.act r u)

variable {T S : Type u} [CommRing T] [CommRing S]
    {f : T →+* S} {P : Ideal S} [Algebra R (S ⧸ P)] {s : (S ⧸ P) →ₐ[R] (C ⧸ J)}
    {α : T →+* H} {ρ : T →+* C}

lemma binds (b : OnComponent e J l)
    (red : ∀ x, drop R H (α x) = l (ρ x))
    (he : ∀ x, Ideal.Quotient.mk J (ρ x) = s (Ideal.Quotient.mk P (f x))) :
    Binds P f (algebraMap R (S ⧸ P)) α e.x := by
  intro y a ha
  have hy : ρ y - algebraMap R C a ∈ J := by
    apply Ideal.Quotient.eq.mp;rw [he,ha,s.commutes];rfl
  apply Sprout.blot_drop (f:=drop R H) (fun _ => drop_zero R H)
  intro i
  rw [map_sub,red,show drop R H (fromBase R H a) = _ from (b.coeff a).symm,←map_sub]
  exact b.kill _ hy _

end OnComponent
end Serre
end
end

section
open Function Module IsLocalRing
universe u
noncomputable section
namespace Serre
open Wt

structure Setting (V : Type u) [CommRing V] [IsLocalRing V]
    {S : Type u} [CommRing S] [IsLocalRing S] (P Q : Ideal S)
    (n m p : ℕ) [Fact p.Prime] [Algebra (IterPS V m) (S ⧸ P)] [IsLocalRing (S ⧸ P)] where
  φ : FrobeniusLift V p
  bij : Bijective φ.map
  uniform : maximalIdeal V = Ideal.span {(p:V)}
  f : IterPS V n →+* S
  r : IterPS V n
  sur : Surjective f
  ker : RingHom.ker f = Ideal.span {r}
  quad : (p:IterPS V n)-r ∈ maximalIdeal (IterPS V n)^2
  meet : (P ⊔ Q).radical = maximalIdeal S
  dim : ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) ≤ ringKrullDim S
  plane : (n:WithBot ℕ∞) ≤ ringKrullDim (S ⧸ Q) + ((m+1:ℕ) : WithBot ℕ∞)
  inj : Injective (algebraMap (IterPS V m) (S ⧸ P))
  rad : maximalIdeal (S ⧸ P) ≤ (origin (IterPS V m) (S ⧸ P)).radical
  coeff : ∀ c, Ideal.Quotient.mk P (f (iterC V n c)) = algebraMap (IterPS V m) (S ⧸ P) (iterC V m c)

namespace Setting
variable {V S : Type u} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [IsAdicComplete (maximalIdeal V) V] [CommRing S] [IsRegularLocalRing S]
    {P Q : Ideal S} [P.IsPrime] [Q.IsPrime] {n m p : ℕ} [hp : Fact p.Prime]
    [Algebra (IterPS V m) (S ⧸ P)] [IsLocalRing (S ⧸ P)]
    [IsLocalHom (algebraMap (IterPS V m) (S ⧸ P))]
    (a : Setting V P Q n m p)

variable {C H : Type u} [CommRing C] [Algebra (IterPS V m) C]
    [CommRing H] [Algebra (PowerSeries (IterPS V m)) H]
    {J : Ideal C} {w : Room (PowerSeries (IterPS V m)) H} {e : Piece w p}
    {l : C →+* face (IterPS V m) H}

structure Lift (s : (S ⧸ P) →ₐ[(IterPS V m)] (C ⧸ J)) where
  ρ : (IterPS V n) →+* C
  hc : ∀ c, ρ (iterC V n c) = algebraMap (IterPS V m) C (iterC V m c)
  hx : ∀ i, ρ (iterX V (n:=n) i) ∈ (origin (IterPS V m) C).radical
  red : ∀ y, Ideal.Quotient.mk J (ρ y) = s (Ideal.Quotient.mk P (a.f y))

variable {a}
lemma charge {U : Type u} [AddCommGroup U] [Module H U] [Module w.D U] [Module (IterPS V m) U]
    [SMulCommClass H w.D U] [Module (C ⧸ J) U] [SMulCommClass (C ⧸ J) w.D U]
    {q : e.V →ₗ[w.D] U} {s : (S ⧸ P) →ₐ[(IterPS V m)] (C ⧸ J)}
    (b : OnComponent e J l) (d : Ground e q) (ha : ActionAt l J U)
    (j : a.Lift s) {α : IterPS V n →+* H}
    (hc : ∀ c, α (iterC V n c) = fromBase (IterPS V m) H (iterC V m c))
    (hx : ∀ i, α (iterX V (n:=n) i) ∈ (origin (PowerSeries (IterPS V m)) H).radical)
    (red : ∀ y, drop (IterPS V m) H (α y) = l (j.ρ y))
    (hs : Switch (tau (IterPS V m) H) (α a.r) e.x.u)
    {F : Ch S} (u : F.Resolves (S ⧸ Q)) {G : Ch (S ⧸ P)}
    (g : Ch.Base (Ideal.Quotient.mk P) F G) : G.Charge w.v U s.toRingHom := by
  obtain ⟨_,_,_,hq⟩ := d.pane a.sur a.ker hs
  refine Ch.charge_of g _ ?_ (plane_positive (e:=e) a.uniform a.φ.nz a.sur a.ker
    a.meet a.plane hc hx hs (b.binds red j.red) hq u)
  intro y z
  obtain ⟨t,rfl⟩ := a.sur y
  change s (Ideal.Quotient.mk P (a.f t)) • z = _
  rw [←j.red,hq.act];exact ha _ _ (red _) z

end Setting
end Serre
end
end

section
open Function Module IsLocalRing
universe u
noncomputable section
namespace Serre
open Wt

namespace Setting
variable {V S : Type u} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [IsAdicComplete (maximalIdeal V) V] [CommRing S] [IsRegularLocalRing S]
    {P Q : Ideal S} [P.IsPrime] [Q.IsPrime] {n m p : ℕ} [hp : Fact p.Prime]
    [Algebra (IterPS V m) (S ⧸ P)] [IsLocalRing (S ⧸ P)]
    [IsLocalHom (algebraMap (IterPS V m) (S ⧸ P))]
    (a : Setting V P Q n m p)

variable {C H : Type u} [CommRing C] [Algebra (IterPS V m) C]
    [CommRing H] [Algebra (PowerSeries (IterPS V m)) H]
    {J : Ideal C} {w : Room (PowerSeries (IterPS V m)) H} {e : Piece w p}
    {l : C →+* face (IterPS V m) H}

structure Division (J : Ideal C) where
  count : ℕ
  s : Fin count → (S ⧸ P) →ₐ[(IterPS V m)] (C ⧸ J)
  sep : Separating s
  lift : ∀ i, a.Lift (s i)

variable {a} [Module.Finite (IterPS V m) (S ⧸ P)]

theorem divided_sign [Module.Finite (IterPS V m) C] [J.IsPrime]
    (d : a.Division J) (b : OnComponent e J l)
    (h : ∀ i, ∃ α : (IterPS V n) →+* H,
      (∀ c, α (iterC V n c) = fromBase (IterPS V m) H (iterC V m c)) ∧
      (∀ j, α (iterX V (n:=n) j) ∈ (origin (PowerSeries (IterPS V m)) H).radical) ∧
      (∀ y, drop (IterPS V m) H (α y) = l ((d.lift i).ρ y)) ∧
      Switch (tau (IterPS V m) H) (α a.r) e.x.u) :
    0 < intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) := by
  obtain ⟨U,_,_,_,_,_,_,q,hq⟩ := ground e
  obtain ⟨_,_,_,hu⟩ := b.action hq
  have := hq.flat
  have : Module.Finite (IterPS V m) (C ⧸ J) := Module.Finite.trans C _
  obtain ⟨F,⟨hF⟩,_⟩ := Ch.exists_computing S (S ⧸ Q)
  let g := Ch.Base.canonical (Ideal.Quotient.mk P) F
  apply Ch.descent hF d.sep a.inj a.rad a.meet a.dim hq.finite g
  intro i
  obtain ⟨α,hc,hx,hred,hs⟩ := h i
  exact charge b hq hu (d.lift i) hc hx hred hs hF g

end Setting
end Serre
end
end

section
open Function Module IsLocalRing
universe u
noncomputable section
namespace Serre
open Wt

namespace Setting
variable {V S : Type u} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [IsAdicComplete (maximalIdeal V) V] [CommRing S] [IsRegularLocalRing S]
    {P Q : Ideal S} [P.IsPrime] [Q.IsPrime] {n m p : ℕ} [hp : Fact p.Prime]
    [Algebra (IterPS V m) (S ⧸ P)] [IsLocalRing (S ⧸ P)]
    [IsLocalHom (algebraMap (IterPS V m) (S ⧸ P))]
    (a : Setting V P Q n m p)

variable {C H : Type u} [CommRing C] [Algebra (IterPS V m) C]
    [CommRing H] [Algebra (PowerSeries (IterPS V m)) H]
    {J : Ideal C} {w : Room (PowerSeries (IterPS V m)) H} {e : Piece w p}
    {l : C →+* face (IterPS V m) H}

variable {a} [Module.Finite (IterPS V m) (S ⧸ P)]

lemma Lift.vanish {s : (S ⧸ P) →ₐ[(IterPS V m)] (C ⧸ J)} (j : a.Lift s) : j.ρ a.r ∈ J := by
  have hr : a.f a.r = 0 := RingHom.mem_ker.mp (by rw [a.ker]; exact Ideal.subset_span rfl)
  rw [←Ideal.Quotient.eq_zero_iff_mem,j.red,hr,map_zero,map_zero]

variable {ι : Type u} [Finite ι] {L : Ladder (IterPS V m) ι p}
    {o : L.Output H} {i : ι} {K : Ideal (L.A 0)}

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 600000 in
theorem ladder_sign [primeK : K.IsPrime] (d : a.Division K)
    (b : Ladder.Branch o i)
    (hK : ∀ y ∈ K, IsNilpotent (y * (L.atN 0).val i))
    (hy : ∀ j, ∃ ix : Fin n → ι, ∀ k, (d.lift j).ρ (iterX V k) = (L.atN 0).val (ix k)) :
    0 < intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) := by
  have hm := (iter_uniformizer V p a.uniform m).1
  obtain ⟨hm',hn⟩ := iter_uniformizer V p a.uniform n
  have h : OnComponent b.toPiece K (o.map 0) :=
    ⟨o.coeff,fun y he => b.kill hm (hK y he)⟩
  apply divided_sign d h
  intro j
  obtain ⟨ix,hix⟩ := hy j
  obtain ⟨g⟩ := Ladder.graft (F:=a.φ) (σ:=iterC V m) o hm a.bij
    (fun _ hc => iterC_mem_max m hc) (d.lift j).ρ (d.lift j).hc ix hix (d.lift j).hx
  exact ⟨g.hom,g.coeff,fun k => g.small hm' _ (iterX_mem_max k),g.red,
    g.exchange_at hm hm' hn a.quad i b.lift b.x.step (hK _ (d.lift j).vanish)⟩

end Setting
end Serre
end
end

section
open Function Module IsLocalRing
universe u
noncomputable section
namespace Serre
open Wt

namespace Setting
variable {V S : Type u} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [IsAdicComplete (maximalIdeal V) V] [CommRing S] [IsRegularLocalRing S]
    {P Q : Ideal S} [P.IsPrime] [Q.IsPrime] {n m p : ℕ} [hp : Fact p.Prime]
    [Algebra (IterPS V m) (S ⧸ P)] [IsLocalRing (S ⧸ P)]
    [IsLocalHom (algebraMap (IterPS V m) (S ⧸ P))]
    (a : Setting V P Q n m p)

variable {ι : Type u} [Fintype ι] [Module.Finite (IterPS V m) (S ⧸ P)]

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 800000 in
theorem tower_sign (b : Stage (IterPS V m)) (J : ι → Ideal b.Ring) [hJ : ∀ j, (J j).IsPrime]
    (d : ∀ j, a.Division (J j)) (c : ι → b.Ring)
    (ho : ∀ i j, i ≠ j → IsNilpotent (c i*c j))
    {g : (IterPS V m)} (hg : g ≠ 0) (hs : ∑ j, c j = algebraMap (IterPS V m) b.Ring g)
    (hk : ∀ j y, y ∈ J j → IsNilpotent (y*c j)) :
    0 < intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) := by
  let X := ι ⊕ (Σ j, Fin (d j).count × Fin n)
  let val : X → b.Ring := Sum.elim c fun x => ((d x.1).lift x.2.1).ρ (iterX V x.2.2)
  let L : Ladder (IterPS V m) X p := ⟨a.φ.many m,⟨b,val⟩⟩
  obtain ⟨H,_,_,⟨o⟩⟩ := L.realize (a.φ.many_ff (FF.bij a.bij) m)
  have hm := (iter_uniformizer V p a.uniform m).1
  let sel : ι → X := Sum.inl
  obtain ⟨j,⟨e⟩⟩ := Ladder.choose_branch o hm sel ho hg hs
  apply ladder_sign (L:=L) (o:=o) (i:=sel j) (K:=J j) (primeK:=hJ j) (d j) e (hk j)
  exact fun k => ⟨fun l => Sum.inr ⟨j,k,l⟩,fun _ => rfl⟩

end Setting
end Serre
end
end

section
open Function Module
universe u
noncomputable section
namespace Serre
variable {R C : Type u} [CommRing R] [CommRing C]

lemma minimum_injective [IsDomain R] [Algebra R C] [Module.Flat R C]
    {J : Ideal C} (hJ : J ∈ minimalPrimes C) :
    Injective (algebraMap R (C ⧸ J)) := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  by_contra h
  have hn : algebraMap R C r ∈ nonZeroDivisors C := by
    apply mem_nonZeroDivisors_iff_left.mpr
    intro x hx
    apply isSMulRegular_iff_right_eq_zero_of_smul.mp
      (Module.Flat.isSMulRegular_of_nonZeroDivisors (M:=C) (mem_nonZeroDivisors_of_ne_zero h))
    rwa [Algebra.smul_def]
  exact notMem_nonZeroDivisors_of_mem_mem_minimalPrimes (Ideal.Quotient.eq_zero_iff_mem.mp
    (show Ideal.Quotient.mk J (algebraMap R C r) = 0 from hr)) hJ hn

lemma min_prime_nil {x : C} (h : ∀ j : minimalPrimes C, x ∈ j.val) : IsNilpotent x := by
  have ht : x ∈ sInf (⊥ : Ideal C).minimalPrimes := Ideal.mem_sInf.mpr fun j hj => h ⟨j,hj⟩
  rw [Ideal.sInf_minimalPrimes] at ht
  obtain ⟨n,hn⟩ := ht
  exact ⟨n,hn⟩

lemma min_prime_separate [Fintype (minimalPrimes C)] (j : minimalPrimes C) :
    ∃ c : C, c ∉ j.val ∧ ∀ i : minimalPrimes C, i ≠ j → c ∈ i.val := by
  classical
  have hs (i : minimalPrimes C) : ∃ x ∈ i.val, i ≠ j → x ∉ j.val := by
    by_cases h : i = j
    · exact ⟨0,i.val.zero_mem,fun he => False.elim (he h)⟩
    have hn : ¬ i.val ≤ j.val := fun he => h (Subtype.ext (le_antisymm he
      (j.property.2 i.property.1 he)))
    obtain ⟨x,hx,hy⟩ := Set.not_subset.mp hn
    exact ⟨x,hx,fun _ => hy⟩
  choose f hf hn using hs
  have : j.val.IsPrime := j.property.1.1
  refine ⟨∏ i ∈ Finset.univ.erase j, f i,?_,?_⟩
  · intro h
    obtain ⟨i,hi,he⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact hn _ (Finset.mem_erase.mp hi).1 he
  intro i hij
  have : i.val.IsPrime := i.property.1.1
  exact Ideal.IsPrime.prod_mem_iff.mpr ⟨i,Finset.mem_erase.mpr ⟨hij,Finset.mem_univ i⟩,hf i⟩

variable [IsDomain R] [Algebra R C] [Module.Finite R C]
lemma min_denominator (R : Type u) [CommRing R] [IsDomain R] [Algebra R C] [Module.Finite R C]
    {x : C} (hx : ∀ j : minimalPrimes C, x ∉ j.val) :
    ∃ r : R, r ≠ 0 ∧ x ∣ algebraMap R C r := by
  let I := Ideal.span {x}
  have hi : I.under R ≠ ⊥ := by
    intro he
    obtain ⟨J,hj,hp,hu⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (⊥ : Ideal R) I he.le
    have hm := Ideal.IsIntegral.mem_minimalPrimes_map_under (R:=R) J
    rw [hu,Ideal.map_bot] at hm
    exact hx ⟨J,hm⟩ ((Ideal.span_singleton_le_iff_mem J).mp hj)
  obtain ⟨r,hr,hn⟩ := (Submodule.ne_bot_iff _).mp hi
  exact ⟨r,hn,Ideal.mem_span_singleton.mp hr⟩

lemma component_partition [Fintype (minimalPrimes C)] :
    ∃ (c : minimalPrimes C → C) (r : R), r ≠ 0 ∧ ∑ j, c j = algebraMap R C r ∧
      (∀ i j, i ≠ j → IsNilpotent (c i * c j)) ∧
      ∀ j y, y ∈ j.val → IsNilpotent (y * c j) := by
  classical
  choose f hn hf using min_prime_separate (C:=C)
  have hs (j : minimalPrimes C) : ∑ i, f i ∉ j.val := by
    intro he
    rw [←Finset.add_sum_erase _ _ (Finset.mem_univ j)] at he
    exact hn j ((j.val.add_mem_iff_left (j.val.sum_mem fun i hi =>
      hf i j (Finset.mem_erase.mp hi).1.symm)).mp he)
  obtain ⟨r,hr,b,hb⟩ := min_denominator R hs
  let c := fun j => f j * b
  have hc (j : minimalPrimes C) (y : C) (hy : y ∈ j.val) : IsNilpotent (y*c j) := by
    apply min_prime_nil;intro k
    by_cases h : k = j
    · subst k;exact j.val.mul_mem_right _ hy
    exact k.val.mul_mem_left _ (k.val.mul_mem_right _ (hf _ _ h))
  exact ⟨c,r,hr,by rw [hb,Finset.sum_mul],
    fun i j hij => hc j _ (j.val.mul_mem_right _ (hf _ _ hij.symm)),hc⟩

end Serre
end
end

section
open Function Module IsLocalRing
universe u
noncomputable section
namespace Serre
variable {R C B : Type u} [CommRing R] [CommRing C] [CommRing B]

lemma artin_lift {I : Ideal C} [IsArtinianRing (C ⧸ I)] {f : C →+* B} (hf : Surjective f)
    {z : B} (hz : z ∈ (I.map f).radical) : ∃ x ∈ I.radical, f x = z := by
  obtain ⟨x,rfl⟩ := hf z
  obtain ⟨n,hn⟩ := hz
  rw [←map_pow] at hn
  obtain ⟨a,ha,he⟩ := (Ideal.mem_map_iff_of_surjective f hf).mp hn
  let t := x^n-a
  have ht : f t = 0 := by unfold t;rw [map_sub,he,sub_self]
  let q := Ideal.Quotient.mk I
  have hq : q t = (q x)^n := by
    unfold t;rw [map_sub,map_pow,show q a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha,sub_zero]
  obtain ⟨m,y,hy⟩ := IsArtinian.exists_pow_succ_smul_dvd (q t) (1:C ⧸ I)
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective y
  have hv : (q t)^m * q (1-t*v) = 0 := by
    rw [map_sub q 1 (t*v),map_one,map_mul,mul_sub,mul_one,←mul_assoc,←pow_succ,sub_eq_zero]
    rw [smul_eq_mul,smul_eq_mul,mul_one] at hy
    exact hy.symm
  refine ⟨x*(1-t*v),⟨n*m+1,?_⟩,by rw [map_mul,map_sub,map_mul,ht,zero_mul,
    map_one,sub_zero,mul_one]⟩
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q _ = _
  rw [map_pow,map_mul,mul_pow,pow_succ,pow_succ,pow_mul,←hq]
  linear_combination q x * q (1-t*v)^(n*m) * hv

variable [IsLocalRing R] [IsNoetherianRing R] [Algebra R C] [Module.Finite R C]
lemma artin_origin : IsArtinianRing (C ⧸ origin R C) := by
  let I := origin R C
  have : Module.Finite R (C ⧸ I) := Module.Finite.trans C _
  have h : Over (maximalIdeal R) (C ⧸ I) := by
    apply le_trans _ Ideal.le_radical
    intro r hr
    have hi : algebraMap R C r ∈ Module.annihilator C (C ⧸ I) := by
      rw [Ideal.annihilator_quotient];exact Ideal.mem_map_of_mem _ hr
    exact Module.mem_annihilator.mpr fun z => (IsScalarTower.algebraMap_smul C r z).symm.trans
      (Module.mem_annihilator.mp hi z)
  have he : IsFiniteLength R (C ⧸ I) := by
    apply isFiniteLength_iff_supportDim_le_zero.mpr
    refine h.dim.trans ?_
    change ringKrullDim (ResidueField R) ≤ 0
    exact (ringKrullDimZero_iff_ringKrullDim_eq_zero.mp inferInstance).le
  exact isArtinian_of_tower R (isFiniteLength_iff_isNoetherian_isArtinian.mp he).2

lemma origin_lift (J : Ideal C) {z : C ⧸ J} (hz : z ∈ (origin R (C ⧸ J)).radical) :
    ∃ x ∈ (origin R C).radical, Ideal.Quotient.mk J x = z := by
  have : IsArtinianRing (C ⧸ origin R C) := artin_origin
  apply artin_lift Ideal.Quotient.mk_surjective
  unfold origin;rw [Ideal.map_map];exact hz

end Serre
end
end

section
open Function Module IsLocalRing
universe u
noncomputable section
namespace Serre
open Wt

lemma origin_move {R A C : Type u} [CommRing R] [IsLocalRing R]
    [CommRing A] [CommRing C] [Algebra R A] [Algebra R C]
    (s : A →ₐ[R] C) {x : A} (h : x ∈ (origin R A).radical) : s x ∈ (origin R C).radical := by
  obtain ⟨n,hn⟩ := h
  refine ⟨n,?_⟩
  have he := Ideal.mem_map_of_mem s.toRingHom hn
  have e : s.toRingHom.comp (algebraMap R A) = algebraMap R C := RingHom.ext s.commutes
  unfold origin at he
  rw [Ideal.map_map,e] at he
  rw [←map_pow];exact he

namespace Setting
variable {V S : Type u} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [IsAdicComplete (maximalIdeal V) V] [CommRing S] [IsRegularLocalRing S]
    {P Q : Ideal S} [P.IsPrime] [Q.IsPrime] {n m p : ℕ} [hp : Fact p.Prime]
    [Algebra (IterPS V m) (S ⧸ P)] [IsLocalRing (S ⧸ P)]
    [IsLocalHom (algebraMap (IterPS V m) (S ⧸ P))]
    (a : Setting V P Q n m p)

variable {C : Type u} [CommRing C] [Algebra (IterPS V m) C] [Module.Finite (IterPS V m) C]
    [Module.Free (IterPS V m) C] {J : Ideal C}

lemma recover_lift (s : (S ⧸ P) →ₐ[(IterPS V m)] (C ⧸ J)) : Nonempty (a.Lift s) := by
  let q := (Ideal.Quotient.mk P).comp a.f
  have hq : Surjective q := Ideal.Quotient.mk_surjective.comp a.sur
  have hx (i : Fin n) : s (q (iterX V i)) ∈ (origin (IterPS V m) (C ⧸ J)).radical := by
    apply origin_move
    apply a.rad
    exact (show iterX V i ∈ (maximalIdeal (S ⧸ P)).comap q by rw [max_sur hq];exact iterX_mem_max i)
  choose x hu hv using fun i => origin_lift J (hx i)
  have : IsAdicComplete (origin (IterPS V m) C) C := finite_complete
  have : Module.Finite (IterPS V m) (C ⧸ J) := Module.Finite.trans C _
  have : IsHausdorff (origin (IterPS V m) (C ⧸ J)) (C ⧸ J) := IsHausdorff.map_algebraMap_iff.mpr inferInstance
  obtain ⟨ρ,hc,he⟩ := rad_eval ((algebraMap (IterPS V m) C).comp (iterC V m)) x hu
  have eq : s.toRingHom.comp q = (Ideal.Quotient.mk J).comp ρ := by
    apply iter_unique (I:=origin (IterPS V m) (C ⧸ J)) _ _ _ _ hx
    · intro c
      change s (Ideal.Quotient.mk P (a.f _)) = Ideal.Quotient.mk J (ρ _)
      rw [a.coeff,hc,s.commutes];rfl
    intro i;rw [RingHom.comp_apply, RingHom.comp_apply (Ideal.Quotient.mk J),he,hv];rfl
  exact ⟨⟨ρ,hc,fun i => by rw [he];exact hu i,fun y => (DFunLike.congr_fun eq y).symm⟩⟩

lemma division {k} {s : Fin k → (S ⧸ P) →ₐ[(IterPS V m)] (C ⧸ J)} (e : Separating s) :
    Nonempty (a.Division J) :=
  ⟨⟨k,s,e,fun i => (a.recover_lift (s i)).some⟩⟩

variable [Module.Finite (IterPS V m) (S ⧸ P)]
include a in
lemma use_stage (b : Stage (IterPS V m)) (h : ∀ J ∈ minimalPrimes b.Ring,
    ∃ (k : ℕ) (s : Fin k → (S ⧸ P) →ₐ[(IterPS V m)] (b.Ring ⧸ J)), Nonempty (Separating (R:=(IterPS V m)) (A:=S ⧸ P) (B:=b.Ring ⧸ J) s)) :
    0 < intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) := by
  have : IsNoetherianRing b.Ring := IsNoetherianRing.of_finite (IterPS V m) _
  letI := (minimalPrimes.finite_of_isNoetherianRing b.Ring).fintype
  obtain ⟨c,g,hg,hs,ho,hk⟩ := component_partition (C:=b.Ring) (R:=(IterPS V m))
  apply a.tower_sign b (fun j : minimalPrimes b.Ring => j.val) (hJ:=fun j => j.property.1.1)
    _ c ho hg hs hk
  intro j
  apply Nonempty.some
  obtain ⟨k,s,⟨e⟩⟩ := h _ j.property
  exact a.division e

end Setting
end Serre
end
end

section
open Function Module
universe u
noncomputable section
namespace Serre

variable {R A : Type u} [CommRing R] [IsDomain R] [CommRing A] [IsDomain A]
    [Algebra R A] [Module.Finite R A] [IsTorsionFree R A]
    (K L : Type u) [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
    [Algebra A L] [IsFractionRing A L] [Algebra R L] [Algebra K L]
    [IsScalarTower R A L] [IsScalarTower R K L] [Module.Finite K L]

include R in
lemma basis_in_ring : ∃ b : Module.Basis (Fin (finrank K L)) K L,
    ∃ z : Fin (finrank K L) → A, ∀ i, algebraMap A L (z i) = b i := by
  classical
  have h := span_eq_top_localization_localization K (nonZeroDivisors R) L
    (Submodule.span_univ (R:=R) (M:=A))
  rw [Set.image_univ] at h
  let b₀ := Module.Basis.ofSpan h.ge
  have := Module.Finite.finite_basis b₀
  letI := @Fintype.ofFinite _ this
  let e := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b₀).symm
  have hz (i : Fin (finrank K L)) : ∃ a : A, algebraMap A L a = b₀.reindex e i := by
    rw [Module.Basis.reindex_apply]
    exact Module.Basis.ofSpan_subset h.ge ⟨_,rfl⟩
  choose z he using hz
  exact ⟨_,z,he⟩

lemma basis_clearing {k : ℕ} (b : Module.Basis (Fin k) K L) {z : Fin k → A}
    (hz : ∀ i, algebraMap A L (z i) = b i) (a : A) :
    ∃ r : R, r ≠ 0 ∧ ∃ c : Fin k → R, r • a = ∑ i, c i • z i := by
  let f i := b.repr (algebraMap A L a) i
  obtain ⟨r,hr⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) f
  have h (i : Fin k) : ∃ d : R, algebraMap R K d = (r:R) • f i := hr i
  choose c hc using h
  refine ⟨r,nonZeroDivisors.ne_zero r.property,c,IsFractionRing.injective A L ?_⟩
  have hs (x : A) (d : R) : algebraMap A L (d • x) = algebraMap R K d • algebraMap A L x := by
    rw [Algebra.smul_def,map_mul,←IsScalarTower.algebraMap_apply R A L,Algebra.smul_def,
      IsScalarTower.algebraMap_apply R K L]
  rw [hs,map_sum]
  calc
    _ = algebraMap R K r • (∑ i, f i • b i) := by rw [show (∑ i, f i • b i) = _ from b.sum_repr _]
    _ = _ := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hs,hc,hz,Algebra.smul_def (R:=R),mul_smul]

end Serre
end
end

section
open Function Module Polynomial
universe u
noncomputable section
namespace Serre
open Wt

def Captures (R A B : Type u) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] : Prop :=
  ∀ (E : Type u) [Field E] (μ : B →+* E), Injective μ → ∀ (t : A →+* E),
    (∀ r, t (algebraMap R A r) = μ (algebraMap R B r)) →
    ∃ s : A →ₐ[R] B, ∀ x, μ (s x) = t x

variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

lemma captures_of_splits [IsDomain B] {k : ℕ} {x : Fin k → A}
    (hx : Submodule.span R (Set.range x) = ⊤) (P : Fin k → Polynomial R)
    (hm : ∀ i, (P i).Monic) (hz : ∀ i, aeval (x i) (P i) = 0)
    (hs : ∀ i, ((P i).map (algebraMap R B)).Splits) : Captures R A B := by
  intro E _ μ hi t ht
  have he : t.comp (algebraMap R A) = μ.comp (algebraMap R B) := RingHom.ext ht
  have h (a : A) : ∃ b, μ b = t a := by
    have ha : a ∈ Submodule.span R (Set.range x) := by rw [hx];trivial
    induction ha using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      have hrt : t (x i) ∈ (((P i).map (algebraMap R B)).map μ).roots := by
        apply (mem_roots (((hm i).map _).map _).ne_zero).mpr
        rw [IsRoot.def,Polynomial.map_map,←he,←Polynomial.map_map,Polynomial.eval_map,
          Polynomial.eval₂_at_apply,Polynomial.eval_map,←aeval_def,hz,map_zero]
      rw [(hs i).roots_map_of_injective hi] at hrt
      obtain ⟨b,_,hb⟩ := Multiset.mem_map.mp hrt
      exact ⟨b,hb⟩
    | zero => exact ⟨0,by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨c,hc⟩ := ha
      obtain ⟨d,hd⟩ := hb
      exact ⟨c+d,by rw [map_add,map_add,hc,hd]⟩
    | smul r a _ ha =>
      obtain ⟨c,hc⟩ := ha
      exact ⟨r • c,by rw [Algebra.smul_def,Algebra.smul_def,map_mul,map_mul,hc,ht]⟩
  choose s hs using h
  exact ⟨{ toFun := s
           map_zero' := hi (by rw [hs,map_zero,map_zero])
           map_one' := hi (by rw [hs,map_one,map_one])
           map_add' := fun x y => hi (by rw [hs,map_add,map_add,hs,hs])
           map_mul' := fun x y => hi (by rw [hs,map_mul,map_mul,hs,hs])
           commutes' := fun r => hi (by rw [hs,ht]) },hs⟩

lemma captures_stage (R A : Type u) [CommRing R] [Nontrivial R] [CommRing A]
    [Algebra R A] [Module.Finite R A] :
    ∃ b : Stage R, ∀ J ∈ minimalPrimes b.Ring, Captures R A (b.Ring ⧸ J) := by
  classical
  obtain ⟨k,x,hx⟩ := Module.Finite.exists_fin (R:=R) (M:=A)
  have hi (i : Fin k) : ∃ P : Polynomial R, P.Monic ∧ aeval (x i) P = 0 :=
    Algebra.IsIntegral.isIntegral (R:=R) (x i)
  choose P hm hz using hi
  obtain ⟨b,hb⟩ := Stage.split_set (Finset.univ.image P) (by
    rintro Q hQ
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hQ
    exact hm i)
  refine ⟨b,?_⟩
  intro J hJ
  have : J.IsPrime := hJ.1.1
  apply captures_of_splits hx P hm hz
  intro i
  have h := (hb _ (Finset.mem_image_of_mem P (Finset.mem_univ i))).map (Ideal.Quotient.mk J)
  rw [Polynomial.map_map] at h
  exact h

end Serre
end
end

section
open Function Module
universe u
noncomputable section
namespace Serre
variable {R A B : Type u} [CommRing R] [IsDomain R] [CommRing A] [IsDomain A]
    [Algebra R A] [Module.Finite R A] [IsTorsionFree R A] [CommRing B] [Algebra R B]
    (K L : Type u) [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
    [Algebra A L] [IsFractionRing A L] [Algebra R L] [Algebra K L]
    [IsScalarTower R A L] [IsScalarTower R K L] [Module.Finite K L] [Algebra.IsSeparable K L]

include K L in
lemma separating_of_capture (E : Type u) [Field E] [IsAlgClosed E]
    (μ : B →+* E) (hi : Injective μ) (hb : Injective (algebraMap R B))
    (h : Captures R A B) :
    ∃ (k : ℕ) (s : Fin k → A →ₐ[R] B), Nonempty (Separating s) := by
  classical
  have ht : Injective (μ.comp (algebraMap R B)) := hi.comp hb
  letI := (IsFractionRing.lift (K:=K) ht).toAlgebra
  obtain ⟨b,z,hz⟩ := basis_in_ring (R:=R) (A:=A) K L
  let e : Fin (finrank K L) ≃ (L →ₐ[K] E) :=
    (Fintype.equivFinOfCardEq (AlgHom.card K L E)).symm
  have hall (i : Fin (finrank K L)) : ∃ s : A →ₐ[R] B,
      ∀ x, μ (s x) = e i (algebraMap A L x) := by
    apply h E μ hi ((e i).toRingHom.comp (algebraMap A L))
    intro r
    change e i (algebraMap A L (algebraMap R A r)) = _
    rw [←IsScalarTower.algebraMap_apply R A L,IsScalarTower.algebraMap_apply R K L,
      AlgHom.commutes]
    exact IsFractionRing.lift_algebraMap ht r
  choose s hs using hall
  refine ⟨_,s,⟨⟨Module.finrank_pos,z,basis_clearing K L b hz,?_⟩⟩⟩
  let M := Matrix.of fun i j => s i (z j)
  have he : Algebra.embeddingsMatrixReindex K E b e = (μ.mapMatrix M).transpose := by
    ext i j
    change e j (b i) = μ (s j (z i))
    rw [hs,hz]
  intro hd
  have hdet := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two K E b e
  rw [he,Matrix.det_transpose,←RingHom.map_det,show M.det = 0 from hd,map_zero,zero_pow
    (by decide : (2:ℕ) ≠ 0)] at hdet
  exact Algebra.discr_not_zero_of_basis K b ((algebraMap K E).injective (by rwa [map_zero]))

end Serre
end
end

section
open Function Module IsLocalRing
universe u
noncomputable section
namespace Serre
open Wt

lemma closed_field_embedding (B : Type u) [CommRing B] [IsDomain B] :
    ∃ (E : Type u) (_ : Field E) (_ : IsAlgClosed E) (μ : B →+* E), Injective μ := by
  let E := AlgebraicClosure (FractionRing B)
  refine ⟨E,inferInstance,inferInstance,
    (algebraMap (FractionRing B) E).comp (algebraMap B (FractionRing B)),?_⟩
  exact (algebraMap (FractionRing B) E).injective.comp
    (IsFractionRing.injective B (FractionRing B))

section
local instance liftFrac (R K : Type u) [CommRing R] [Field K] [Algebra R K] [FaithfulSMul R K] :
    Algebra (FractionRing R) K := FractionRing.liftAlgebra R K

lemma separating_stage {R A : Type u} [CommRing R] [IsDomain R] [CharZero R]
    [CommRing A] [IsDomain A] [Algebra R A] [Module.Finite R A]
    (h : Injective (algebraMap R A)) :
    ∃ b : Stage R, ∀ J ∈ minimalPrimes b.Ring, ∃ (k : ℕ)
      (s : Fin k → A →ₐ[R] (b.Ring ⧸ J)), Nonempty (Separating (R:=R) (A:=A) (B:=b.Ring ⧸ J) s) := by
  obtain ⟨b,hb⟩ := captures_stage R A
  refine ⟨b,?_⟩
  intro J hJ
  have : J.IsPrime := hJ.1.1
  have : IsTorsionFree R A := isTorsionFree_iff_algebraMap_injective.mpr h
  obtain ⟨E,_,_,μ,hi⟩ := closed_field_embedding (b.Ring ⧸ J)
  exact separating_of_capture (FractionRing R) (FractionRing A) E μ hi
    (minimum_injective hJ) (hb _ hJ)

end

namespace Setting
variable {V S : Type u} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [CharZero V]
    [IsAdicComplete (maximalIdeal V) V] [CommRing S] [IsRegularLocalRing S]
    {P Q : Ideal S} [P.IsPrime] [Q.IsPrime] {n m p : ℕ} [hp : Fact p.Prime]
    [Algebra (IterPS V m) (S ⧸ P)] [IsLocalRing (S ⧸ P)]
    [IsLocalHom (algebraMap (IterPS V m) (S ⧸ P))] [Module.Finite (IterPS V m) (S ⧸ P)]
    (a : Setting V P Q n m p)

include a in
lemma sign : 0 < intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) := by
  have : CharZero (IterPS V m) := ⟨fun i j he => Nat.cast_injective (R:=V)
    (by simpa using congrArg (iterConst V m) he)⟩
  obtain ⟨b,hb⟩ := separating_stage a.inj
  exact a.use_stage b hb

end Setting
end Serre
end
end

section
open Function IsLocalRing Ideal
universe u
noncomputable section
namespace Serre
open Wt

lemma finite_algebra_inj {R A : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsNoetherianRing R] [CommRing A] [Nontrivial A] [Algebra R A] [Module.Finite R A]
    (hd : ringKrullDim A = ringKrullDim R) : Injective (algebraMap R A) := by
  let f := algebraMap R A
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra hk
  let I := RingHom.ker f
  letI := (RingHom.kerLift f).toAlgebra
  have : IsScalarTower R (R ⧸ I) A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite (R ⧸ I) A := Module.Finite.of_restrictScalars_finite R _ _
  have he : ringKrullDim A = ringKrullDim (R ⧸ I) :=
    dim_integral_injective (RingHom.kerLift_injective f)
  exact (dim_drop_quot hk (RingHom.ker_ne_top f)).ne (he.symm.trans hd)

variable {V A : Type u} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [IsAdicComplete (maximalIdeal V) V] [CommRing A] [IsDomain A]
    [IsLocalRing A] [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A]

lemma normalize_horizontal (p : ℕ) (hp : (p:V) ∈ maximalIdeal V)
    (φ : V →+* A) (hl : ∀ c ∈ maximalIdeal V, φ c ∈ maximalIdeal A)
    (hs : Surjective ((residue A).comp φ)) (hn : (p:A) ≠ 0) :
    ∃ (m : ℕ) (_ : Algebra (IterPS V m) A)
      (_ : IsLocalHom (algebraMap (IterPS V m) A)) (_ : Module.Finite (IterPS V m) A),
      ringKrullDim A = ((m+1:ℕ) : WithBot ℕ∞) ∧
      Injective (algebraMap (IterPS V m) A) ∧
      maximalIdeal A ≤ (origin (IterPS V m) A).radical ∧
      ∀ c, φ c = algebraMap (IterPS V m) A (iterC V m c) := by
  have hm : (p:A) ∈ maximalIdeal A := by simpa using hl p hp
  let I := Ideal.span {(p:A)}
  let π := Ideal.Quotient.mk I
  have hnt : I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top
    ((span_singleton_le_iff_mem _).mpr hm)
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hnt
  have : IsLocalRing (A ⧸ I) := local_quot I
  obtain ⟨m,hdi⟩ := ringKrullDim_quotient_eq_natCast I hnt
  have hd : ringKrullDim A = ((m+1:ℕ) : WithBot ℕ∞) := by
    rw [←ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim
      (IsSMulRegular.of_ne_zero hn) hm,hdi,Nat.cast_add,Nat.cast_one]
  obtain ⟨x,hx,hr⟩ := exists_parameters m (A ⧸ I) hdi
  choose y hy using fun i => (show Surjective π from Ideal.Quotient.mk_surjective) (x i)
  have eq : (maximalIdeal (A ⧸ I)).comap π = maximalIdeal A :=
    eq_maximalIdeal (comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
  have hym (i : Fin m) : y i ∈ maximalIdeal A := by
    rw [←eq,mem_comap,hy];exact hx i
  obtain ⟨f,hc,hv,hf⟩ := iter_eval φ hl m y hym
  let R := IterPS V m
  let J := (maximalIdeal R).map f
  have hi : I ≤ J := by
    rw [show I = _ from rfl,span_singleton_le_iff_mem]
    simpa using Ideal.mem_map_of_mem f (iterC_mem_max m hp)
  have hj : J.radical = maximalIdeal A := by
    refine le_antisymm ?_ ?_
    · rw [←(maximalIdeal.isMaximal A).isPrime.radical]
      exact Ideal.radical_mono (map_le_iff_le_comap.mpr hf)
    have hle : Ideal.span (Set.range x) ≤ J.map π := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      rw [←hy,←hv]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (iterX_mem_max i))
    intro a ha
    have ha' : π a ∈ (Ideal.span (Set.range x)).radical := by
      rw [hr,←mem_comap,eq];exact ha
    obtain ⟨t,ht⟩ := ha'
    rw [←map_pow] at ht
    obtain ⟨b,hb,he⟩ := (mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).mp (hle ht)
    exact ⟨t,by simpa using J.sub_mem hb (hi (Ideal.Quotient.eq.mp he))⟩
  have hsur : Surjective ((residue A).comp f) := by
    intro a
    obtain ⟨c,h⟩ := hs a
    exact ⟨iterC V m c,by rw [RingHom.comp_apply,hc];exact h⟩
  letI := f.toAlgebra
  have : Module.Finite R A := finite_of_primary hf hsur hj
  have : IsLocalHom f := ((local_hom_tfae f).out 4 1).mp hf
  refine ⟨m,f.toAlgebra,‹IsLocalHom f›,‹Module.Finite R A›,hd,finite_algebra_inj ?_,hj.ge,
    fun c => (hc c).symm⟩
  rw [hd,iter_regular_dim,IsDiscreteValuationRing.ringKrullDim_eq_one,Nat.cast_add,Nat.cast_one, add_comm]

end Serre
end
end

section
open Function IsLocalRing Ideal TensorProduct
universe u
noncomputable section
namespace Serre
open Wt

lemma residue_of_series_surjective {V A : Type u} [CommRing V] [IsLocalRing V]
    [CommRing A] [IsLocalRing A] {n : ℕ} {f : IterPS V n →+* A} (hs : Surjective f) :
    Surjective ((residue A).comp (f.comp (iterC V n))) := by
  intro a
  obtain ⟨x,rfl⟩ := residue_surjective a
  obtain ⟨y,rfl⟩ := hs x
  obtain ⟨c,hc⟩ := iter_residue_surj n (residue (IterPS V n) y)
  refine ⟨c,?_⟩
  rw [RingHom.comp_apply,RingHom.comp_apply,←sub_eq_zero,←map_sub,←map_sub,residue_eq_zero_iff,
    ←map_maximalIdeal_of_surjective f hs]
  apply Ideal.mem_map_of_mem
  rwa [←residue_eq_zero_iff,map_sub,sub_eq_zero]

def Lifted (S : Type u) [CommRing S] [IsRegularLocalRing S] (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (V : Type u) (_ : CommRing V) (_ : IsDomain V) (_ : IsDiscreteValuationRing V)
    (_ : CharZero V) (_ : IsAdicComplete (maximalIdeal V) V)
    (φ : FrobeniusLift V p) (n : ℕ) (f : IterPS V n →+* S) (r : IterPS V n),
    Bijective φ.map ∧ maximalIdeal V = Ideal.span {(p:V)} ∧
    (maximalIdeal S).spanFinrank = n ∧ Surjective f ∧ RingHom.ker f = Ideal.span {r} ∧
    (p:IterPS V n)-r ∈ maximalIdeal (IterPS V n)^2

lemma horizontal_sign {S : Type u} [CommRing S] [IsRegularLocalRing S]
    [IsAdicComplete (maximalIdeal S) S] {p : ℕ} [Fact p.Prime] (h : Lifted S p)
    {P Q : Ideal S} [P.IsPrime] [Q.IsPrime]
    (ht : IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)))
    (he : ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) = ringKrullDim S) (hp : (p:S) ∉ P) :
    0 < intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) := by
  obtain ⟨V,_,_,_,_,_,φ,n,f,r,hbij,hv,hd,hs,hk,hq⟩ := h
  have : IsLocalRing (S ⧸ P) := local_quot _
  have : IsAdicComplete (maximalIdeal (S ⧸ P)) (S ⧸ P) := complete_quotient _
  let g := (Ideal.Quotient.mk P).comp f
  have hg : Surjective g := Ideal.Quotient.mk_surjective.comp hs
  have hm : (p:V) ∈ maximalIdeal V := hv.symm ▸ Ideal.subset_span rfl
  have hl (c : V) (hc : c ∈ maximalIdeal V) : g (iterC V n c) ∈ maximalIdeal (S ⧸ P) :=
    (map_maximalIdeal_of_surjective g hg).le (mem_map_of_mem _ (iterC_mem_max n hc))
  have hn : (p:S ⧸ P) ≠ 0 := by
    rw [←map_natCast (Ideal.Quotient.mk P)]
    exact mt Ideal.Quotient.eq_zero_iff_mem.mp hp
  obtain ⟨m,_,_,_,hdim,hi,hr,hc⟩ := normalize_horizontal p hm (g.comp (iterC V n)) hl
    (residue_of_series_surjective hg) hn
  have hpq := radical_of_finite P Q ‹P.IsPrime›.ne_top ‹Q.IsPrime›.ne_top ht
  have hm' : (n:WithBot ℕ∞) ≤ ringKrullDim (S ⧸ Q) + ((m+1:ℕ) : WithBot ℕ∞) := by
    rw [←hd,IsRegularLocalRing.spanFinrank_maximalIdeal,←hdim,add_comm,he]
  let a : Setting V P Q n m p := ⟨φ,hbij,hv,f,r,hs,hk,hq,hpq,he.le,hm',hi,hr,hc⟩
  exact a.sign

end Serre
end
end

section
open Function IsLocalRing Ideal TensorProduct
universe u
noncomputable section
namespace Serre

lemma thin_pair {S : Type u} [CommRing S] [IsRegularLocalRing S]
    {P Q : Ideal S} [P.IsPrime] [Q.IsPrime]
    (ht : IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)))
    (hd : ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) < ringKrullDim S) :
    intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0 := by
  have : IsLocalRing (S ⧸ P) := local_quot _
  obtain ⟨F,⟨e⟩,_⟩ := Ch.exists_computing S (S ⧸ Q)
  let a := Ch.Base.canonical (Ideal.Quotient.mk P) F
  let A := S ⧸ P
  have hb : Ch.BoundedBy (Density.ordinary A) A (maximalIdeal A) :=
    fun h => Ch.ordinary_closed (Ch.On.closed h)
  have he := radical_of_finite P Q ‹P.IsPrime›.ne_top ‹Q.IsPrime›.ne_top ht
  rw [add_comm] at hd
  have h := Ch.vanishing_index (Ch.ordinaryIndex S) (Ch.ordinary_standard S) hb.index
    (e.on (Over.self Q)) a (Ch.on_quot he) hd
  rw [interMult_comm,←e.base_euler a]
  apply Int.cast_injective (α:=ℝ)
  rw [Int.cast_zero,←Ch.ordinary_val]
  exact h

lemma lifted_strong {S : Type u} [CommRing S] [IsRegularLocalRing S]
    [IsAdicComplete (maximalIdeal S) S] {p : ℕ} [Fact p.Prime]
    (hc : ringChar (ResidueField S) = p) (h : Lifted S p) : Strong S := by
  by_cases hr : (ringChar (ResidueField S) : S) ∈ maximalIdeal S ^ 2
  case neg => exact unramified_strong S hr
  by_cases hz : (ringChar (ResidueField S) : S) = 0
  · exact equal_strong_of_cast_zero S hz
  have hr' : Ramified S := ⟨hz,hr⟩
  apply strong_of_primeSign S biadditive
  intro P Q _ _ ht
  rcases (ramified_dim_bound hr' P Q ht).lt_or_eq with hd|hd
  · rw [thin_pair ht hd]
    exact ⟨le_rfl,fun he => False.elim (hd.ne he)⟩
  suffices e : 0 < intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) from ⟨e.le,fun _ => e⟩
  by_cases ha : (p:S) ∈ P
  case neg => exact horizontal_sign h ht hd ha
  by_cases hb : (p:S) ∈ Q
  · exact (sign_vertical_pair hr' P Q ht (by rwa [hc]) (by rwa [hc])).2 hd
  rw [interMult_comm]
  rw [add_comm] at hd
  exact horizontal_sign h ((TensorProduct.comm S (S ⧸ P) (S ⧸ Q)).isFiniteLength ht) hd hb

end Serre
end
end

section
open IsLocalRing Ideal Function TensorProduct
universe u
namespace Serre
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

lemma flat_quotient_map [Module.Flat A B] (I : Ideal A) :
    Module.Flat (A ⧸ I) (B ⧸ I.map (algebraMap A B)) := by
  have := Module.Flat.baseChange A (A ⧸ I) B
  exact Module.Flat.of_linearEquiv
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I).toLinearEquiv

variable [IsLocalRing A] [IsLocalRing B]
omit [Algebra A B] in
lemma local_of_map_eq {f : A →+* B} (h : (maximalIdeal A).map f = maximalIdeal B) :
    IsLocalHom f := ((local_hom_tfae f).out 3 1).mp h.le

lemma closed_quot (h : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B)
    (I : Ideal A) [IsLocalRing (A ⧸ I)] [IsLocalRing (B ⧸ I.map (algebraMap A B))] :
    (maximalIdeal (A ⧸ I)).map (algebraMap (A ⧸ I) (B ⧸ I.map (algebraMap A B))) =
      maximalIdeal (B ⧸ I.map (algebraMap A B)) := by
  rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective,
    ← map_maximalIdeal_of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective,
    ← h,Ideal.map_map,Ideal.map_map]
  rfl

lemma closed_dim [IsNoetherianRing A] [IsNoetherianRing B] [Module.Flat A B]
    (h : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B) :
    ringKrullDim B = ringKrullDim A := by
  have hcom : (maximalIdeal B).comap (algebraMap A B) = maximalIdeal A :=
    ((local_hom_tfae (algebraMap A B)).out 3 5).mp h.le
  have : (maximalIdeal B).LiesOver (maximalIdeal A) := ⟨hcom.symm⟩
  rw [← maximalIdeal_height_eq_ringKrullDim,← maximalIdeal_height_eq_ringKrullDim (R:=A),
    height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal A) (maximalIdeal B),
    h,(map_eq_bot_iff_le_ker _).mpr (le_of_eq Ideal.mk_ker.symm),height_bot,add_zero]

omit [Algebra A B] in
lemma proper_map_closed {f : A →+* B} (h : (maximalIdeal A).map f = maximalIdeal B)
    {I : Ideal A} (hi : I ≠ ⊤) : I.map f ≠ ⊤ :=
  ne_top_of_le_ne_top (maximalIdeal.isMaximal B).ne_top
    ((map_mono (le_maximalIdeal hi)).trans h.le)

lemma closed_dim_quot [IsNoetherianRing A] [IsNoetherianRing B] [Module.Flat A B]
    (h : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B) (I : Ideal A)
    (hi : I ≠ ⊤) : ringKrullDim (B ⧸ I.map (algebraMap A B)) = ringKrullDim (A ⧸ I) := by
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hi
  have : Nontrivial (B ⧸ I.map (algebraMap A B)) :=
    Ideal.Quotient.nontrivial_iff.mpr (proper_map_closed h hi)
  have : IsLocalRing (A ⧸ I) := local_quot _
  have : IsLocalRing (B ⧸ I.map (algebraMap A B)) := local_quot _
  have := flat_quotient_map (B:=B) I
  exact closed_dim (closed_quot h I)

lemma parameter_map [Module.Flat A B]
    (h : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B) {x : A}
    (hx : x ∉ maximalIdeal A ^ 2) : algebraMap A B x ∉ maximalIdeal B ^ 2 := by
  have : IsLocalHom (algebraMap A B) := local_of_map_eq h
  have : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  rw [← h,← Ideal.map_pow,← mem_comap,comap_map_eq_self_of_faithfullyFlat]
  exact hx

lemma closed_quot_ascent [Module.Flat A B]
    (h : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B)
    {I J : Ideal A} (ht : IsFiniteLength A ((A ⧸ I) ⊗[A] (A ⧸ J))) :
    let f := algebraMap A B
    IsFiniteLength B ((B ⧸ I.map f) ⊗[B] (B ⧸ J.map f)) ∧
    intersectionMultiplicity B (B ⧸ I.map f) (B ⧸ J.map f) =
      intersectionMultiplicity A (A ⧸ I) (A ⧸ J) := by
  have : IsLocalHom (algebraMap A B) := local_of_map_eq h
  let e (K : Ideal A) := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B K).symm.toLinearEquiv
  exact ⟨(flat_baseChange_isFiniteLength_tensor_iff A B h _ _ _ _ (e I) (e J)).2 ht,
    flat_baseChange_interMult A B h _ _ _ _ (e I) (e J)⟩

lemma closed_iter {V D : Type u} [CommRing V] [CommRing D] [IsLocalRing V]
    [IsLocalRing D] (f : V →+* D) (hf : (maximalIdeal V).map f = maximalIdeal D)
    (n : ℕ) : (maximalIdeal (IterPS V n)).map (iterMap f n) =
      maximalIdeal (IterPS D n) := by
  have h₁ : (iterMap f n).comp (iterC V n) = (iterC D n).comp f :=
    RingHom.ext (fun a => iterMap_C f n a)
  have h₂ : iterMap f n '' Set.range (iterX V (n:=n)) = Set.range (iterX D (n:=n)) := by
    rw [← Set.range_comp, show iterMap f n ∘ iterX V = iterX D (n:=n) from
      funext (fun i => iterMap_X f i)]
  rw [iter_maximalIdeal,iter_maximalIdeal,Ideal.map_sup,Ideal.map_map,h₁,map_span,h₂,← hf,Ideal.map_map]

lemma ringChar_dvd {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) :
    ringChar B ∣ ringChar A := by
  have ha := (ringChar.spec A (ringChar A)).mpr (dvd_refl _)
  rw [← ringChar.spec,← map_natCast f,ha,map_zero]

lemma residue_char_eq {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    [Algebra A B] [IsLocalHom (algebraMap A B)] :
    ringChar (ResidueField B) = ringChar (ResidueField A) := by
  let f := ResidueField.map (algebraMap A B)
  refine Nat.dvd_antisymm (ringChar_dvd f) ?_
  rw [← ringChar.spec]
  apply f.injective
  rw [map_natCast,map_zero,ringChar.spec]

lemma ramified_prime {R : Type u} [CommRing R] [IsRegularLocalRing R] (hr : Ramified R) :
    Nat.Prime (ringChar (ResidueField R)) :=
  (CharP.char_is_prime_or_zero (ResidueField R) (ringChar (ResidueField R))).resolve_right
    (fun he => hr.1 (by rw [he,Nat.cast_zero]))

lemma strong_of_closed [IsRegularLocalRing A] [IsRegularLocalRing B] [Module.Flat A B]
    (h : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B)
    (hs : Strong B) : Strong A := by
  apply strong_of_primeSign A biadditive
  intro P Q _ _ ht
  obtain ⟨ht',he⟩ := closed_quot_ascent h ht
  rw [←he]
  obtain ⟨hn,hp⟩ := hs _ _ ht'
  refine ⟨hn,fun hd => hp ?_⟩
  rw [Module.supportDim_quotient_eq_ringKrullDim,Module.supportDim_quotient_eq_ringKrullDim,
    closed_dim_quot h _ ‹P.IsPrime›.ne_top,closed_dim_quot h _ ‹Q.IsPrime›.ne_top,closed_dim h,hd]

end Serre
end

section
open Function IsLocalRing Ideal
universe u
noncomputable section
namespace Serre
open Wt

lemma quadratic_lift {T R : Type u} [CommRing T] [IsRegularLocalRing T]
    [CommRing R] [IsRegularLocalRing R] (φ : T →+* R) (hs : Surjective φ)
    (p : ℕ) (hp : (p:T) ∈ maximalIdeal T) (hp' : (p:T) ∉ maximalIdeal T ^ 2)
    (hr : (p:R) ∈ maximalIdeal R ^ 2)
    (hd : (maximalIdeal T).spanFinrank = (maximalIdeal R).spanFinrank+1) :
    ∃ h : T, h ∈ maximalIdeal T ∧ h ∉ maximalIdeal T ^ 2 ∧ RingHom.ker φ = Ideal.span {h} ∧
      (p:T)-h ∈ maximalIdeal T ^ 2 := by
  have hmap : (maximalIdeal T ^ 2).map φ = maximalIdeal R ^ 2 := by
    rw [Ideal.map_pow,map_maximalIdeal_of_surjective φ hs]
  obtain ⟨f,hf,he⟩ := (Ideal.mem_map_iff_of_surjective φ hs).mp (hmap.symm ▸ hr)
  have hf' : f ∈ maximalIdeal T := (maximalIdeal.isMaximal T).isPrime.mem_of_pow_mem 1
    (by rw [pow_one]; exact (Ideal.pow_le_self (by decide : (2:ℕ) ≠ 0)) hf)
  have h : (p:T)-f ∈ maximalIdeal T := (maximalIdeal T).sub_mem hp hf'
  have hn : (p:T)-f ∉ maximalIdeal T ^ 2 := fun hu =>
    hp' (by simpa using (maximalIdeal T ^ 2).add_mem hu hf)
  exact ⟨_, h, hn, parameter_kernel φ hs _ h hn (by rw [map_sub,map_natCast,he,sub_self]) hd,
    by simpa using hf⟩

lemma strong_specialize {T B R : Type u} [CommRing T] [IsRegularLocalRing T]
    [CommRing B] [IsRegularLocalRing B] [IsAdicComplete (maximalIdeal B) B]
    [CommRing R] [IsRegularLocalRing R] [Algebra T B] [Module.Flat T B]
    (hmap : (maximalIdeal T).map (algebraMap T B) = maximalIdeal B)
    (φ : T →+* R) (hφ : Surjective φ) {x : T} (hx : x ∈ maximalIdeal T)
    (hx' : x ∉ maximalIdeal T ^ 2) (hk : RingHom.ker φ = span {x})
    (p : ℕ) (hq : (p:T)-x ∈ maximalIdeal T ^ 2)
    (n : ℕ) (hb : (maximalIdeal B).spanFinrank = n+1)
    (hpass : ∀ (S : Type u) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S],
      ringChar (ResidueField S) = ringChar (ResidueField R) →
      (maximalIdeal S).spanFinrank = (maximalIdeal R).spanFinrank →
      ∀ (f : B →+* S) (r : B), Surjective f → RingHom.ker f = Ideal.span {r} →
        (p:B)-r ∈ maximalIdeal B ^ 2 → Strong S) : Strong R := by
  let I := RingHom.ker φ
  let J := I.map (algebraMap T B)
  let S := B ⧸ J
  let A := T ⧸ I
  have : IsRegularLocalRing S := by
    change IsRegularLocalRing (B ⧸ (RingHom.ker φ).map (algebraMap T B))
    rw [hk,map_span,Set.image_singleton]
    exact (isRegularLocalRing_quotient_span_singleton hb (hmap ▸ mem_map_of_mem _ hx)
      (parameter_map hmap hx')).1
  have : IsAdicComplete (maximalIdeal S) S := complete_quotient J
  let e : A ≃+* R := RingHom.quotientKerEquivOfSurjective hφ
  have : Nontrivial A := e.toEquiv.nontrivial
  have : IsLocalRing A := local_quot I
  have : Module.Flat A S := flat_quotient_map (B:=B) I
  let g := (algebraMap A S).comp e.symm.toRingHom
  letI := g.toAlgebra
  have : Module.Flat R S := flat_congr e.symm (RingEquiv.refl S) (fun _ => rfl)
  have hm : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S := by
    change (maximalIdeal R).map ((algebraMap A S).comp e.symm.toRingHom) = _
    rw [←Ideal.map_map,map_maximalIdeal_of_surjective _ e.symm.surjective]
    exact closed_quot hmap I
  have : IsLocalHom (algebraMap R S) := local_of_map_eq hm
  have hd : (maximalIdeal S).spanFinrank = (maximalIdeal R).spanFinrank := by
    have he := closed_dim hm
    rw [←IsRegularLocalRing.spanFinrank_maximalIdeal,←IsRegularLocalRing.spanFinrank_maximalIdeal] at he
    exact_mod_cast he
  apply strong_of_closed hm
  apply hpass S (residue_char_eq (A:=R) (B:=S)) hd (Ideal.Quotient.mk J) (algebraMap T B x)
    Ideal.Quotient.mk_surjective
  · rw [Ideal.mk_ker]
    unfold J I
    rw [hk,Ideal.map_span,Set.image_singleton]
  have hq' := Ideal.mem_map_of_mem (algebraMap T B) hq
  rwa [map_sub,map_natCast,Ideal.map_pow,hmap] at hq'

end Serre
end
end

section
/-
Cohen presentation in the ramified case. This extends the proof in CohenMap.lean
using the full cotangent basis, including one additional variable.
-/

open Function IsLocalRing Ideal TensorProduct
universe u
namespace Serre

lemma charZero_of_parameter {W : Type u} [CommRing W] [IsDomain W] [IsLocalRing W]
    {p : ℕ} [hp : Fact p.Prime] (hm : (p:W) ∈ maximalIdeal W) (hn : (p:W) ≠ 0) : CharZero W := by
  have : CharP (ResidueField W) p :=
    (CharP.charP_iff_prime_eq_zero hp.out).mpr (by rw [←map_natCast (residue W),residue_eq_zero_iff];exact hm)
  have hz : ringChar W = 0 := by
    have hd : p ∣ ringChar W := by
      rw [←CharP.cast_eq_zero_iff (ResidueField W) p,←map_natCast (residue W),
        CharP.cast_eq_zero W (ringChar W),map_zero]
    exact (CharP.char_is_prime_or_zero W (ringChar W)).resolve_left fun h =>
      hn (by rw [(Nat.prime_dvd_prime_iff_eq hp.out h).mp hd];exact CharP.cast_eq_zero W _)
  have : CharP W 0 := hz ▸ ringChar.charP W
  exact CharP.charP_to_charZero _

theorem ramified_strong (R : Type u) [CommRing R] [IsRegularLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] (hr : Ramified R) :
    Strong R := by
  classical
  let p := ringChar (ResidueField R)
  let d := (maximalIdeal R).spanFinrank
  let k := ResidueField R
  have hp : p ≠ 0 := fun he => hr.1 (by change (p:R) = 0; rw [he,Nat.cast_zero])
  have pr : p.Prime := (CharP.char_is_prime_or_zero k p).resolve_right hp
  have : Fact p.Prime := ⟨pr⟩
  have : CharP k p := ringChar.charP k
  have hm : (p:R) ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff,map_natCast]
    exact CharP.cast_eq_zero k p
  obtain ⟨B, hb, hb'⟩ := exists_pBasis k p
  let V : Type u := Cohen k p B
  have : IsDiscreteValuationRing V := cohen_max k p B hb hb'
  have : IsAdicComplete (maximalIdeal V) V := cohen_const_exists k p B hb hb'
  have hV : maximalIdeal V = Ideal.span {(p:V)} := cohen_complete k p B hb hb'
  obtain ⟨φ,hφ⟩ := z220 R p hm B hb hb'
  have hloc : ∀ c ∈ maximalIdeal V, φ c ∈ maximalIdeal R := by
    intro c hc
    rw [← residue_eq_zero_iff,hφ c,← RingHom.mem_ker,congr_map_sum k p B hb hb']
    exact hc
  obtain ⟨xs,hxs⟩ := minimal_generators R
  have hx : ∀ i, xs i ∈ maximalIdeal R := by
    intro i
    exact hxs.symm ▸ Ideal.subset_span ⟨i,rfl⟩
  obtain ⟨f,hc,hf,hl⟩ := iter_eval φ hloc d xs hx
  have hs : Surjective ((residue R).comp f) := by
    intro x
    obtain ⟨c,h'⟩ := cohenResidue_ker k p B hb hb' x
    exact ⟨iterC V d c, by rw [RingHom.comp_apply,hc,hφ,h']⟩
  have hs' := z221 f hl hs xs hxs (fun i => ⟨iterX V i,iterX_mem_max i,hf i⟩)
  have hd : (maximalIdeal (IterPS V d)).spanFinrank = d+1 := by
    have he := IsRegularLocalRing.spanFinrank_maximalIdeal (R := IterPS V d)
    rw [iter_regular_dim,IsDiscreteValuationRing.ringKrullDim_eq_one,add_comm] at he
    exact_mod_cast he
  obtain ⟨hm', hn⟩ := iter_uniformizer V p hV d
  obtain ⟨h, hh, hh', hk, hq⟩ := quadratic_lift f hs' p hm' hn hr.2 hd
  let W := KWitt k p
  have hW : maximalIdeal W = Ideal.span {(p:W)} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp (WittVector.irreducible p)
  have : IsAdicComplete (maximalIdeal W) W := by rw [hW]; infer_instance
  have : CharZero W := charZero_of_parameter (p:=p) (by rw [hW];exact subset_span rfl)
    (WittVector.irreducible p).ne_zero
  let g : V →+* W := (cohenSubring k p B).subtype
  have hg : (maximalIdeal V).map g = maximalIdeal W := by
    rw [hV,hW,map_span,Set.image_singleton,map_natCast]
  letI := (iterMap g d).toAlgebra
  have : Module.Flat (IterPS V d) (IterPS W d) :=
    flat_iter_dvr g p hV (by rw [map_natCast,hW];exact subset_span rfl)
      (by rw [map_natCast];exact (WittVector.irreducible p).ne_zero) d
  have hw : (maximalIdeal (IterPS W d)).spanFinrank = d+1 := by
    have he := IsRegularLocalRing.spanFinrank_maximalIdeal (R := IterPS W d)
    rw [iter_regular_dim,IsDiscreteValuationRing.ringKrullDim_eq_one,add_comm] at he
    exact_mod_cast he
  apply strong_specialize (B:=IterPS W d) (closed_iter g hg d) f hs' hh hh' hk p hq d hw
  intro S _ _ _ hchar hdim ψ r hψ he hquad
  apply lifted_strong (p:=p) hchar
  exact ⟨W,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    Wt.FrobeniusLift.witt p (Kperf k p),d,ψ,r,Wt.FrobeniusLift.witt_bij _ _,hW,
    hdim,hψ,he,hquad⟩

theorem all_positive (R : Type u) [CommRing R] [IsRegularLocalRing R] : Positive R :=
  reduction (fun S _ _ _ hr => (ramified_strong S hr).positive) R

end Serre
end

end SerrePositiveModulesAux
