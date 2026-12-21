import Conjectures.MathEncyclopedia.SerrePositiveModules.Bounds

-- SPDX-License-Identifier: Apache-2.0
namespace SerrePositiveModulesAux

section
open Function
open scoped ENNReal
universe u
noncomputable section
namespace Serre

structure Gauge (D : Type u) [Ring D] where
  cost : D → ℝ≥0∞
  unit : cost 1 = 0
  joint : ∃ a b c d : D, a*c = 1 ∧ a*d = 0 ∧ b*c = 0 ∧ b*d = 1
  sub : ∀ a b, cost (a*b) ≤ cost a + cost b
  cut : ∀ a b, ∃ c d i j k : D, cost b = cost c + cost d ∧ c = i*a + j*b ∧ d*a = k*b

namespace Gauge
variable {D : Type u} [Ring D] (v : Gauge D)
  {A B C : Type u} [AddCommGroup A] [Module D A] [AddCommGroup B] [Module D B]
  [AddCommGroup C] [Module D C]

def size (x : A) := ⨅ a : {a : D // a • x = 0}, v.cost a.val
def mass (A : Type u) [AddCommGroup A] [Module D A] := ⨆ x : A, v.size x

lemma size_le {x : A} {a : D} (e : a • x = 0) : v.size x ≤ v.cost a :=
  iInf_le (fun t : {a : D // a • x = 0} => v.cost t.val) ⟨a,e⟩
lemma le_mass (x : A) : v.size x ≤ v.mass A := le_iSup _ _
lemma size_zero : v.size (0:A) = 0 := le_zero_iff.mp ((v.size_le (one_smul D (0:A))).trans v.unit.le)
lemma size_inj (f : A →ₗ[D] B) (h : Injective f) (x : A) : v.size (f x) = v.size x := by
  apply le_antisymm
  · exact le_iInf fun t => v.size_le (by rw [←map_smul,t.property,map_zero])
  exact le_iInf fun t => v.size_le (h (by rw [map_smul,t.property,map_zero]))

lemma size_cut (x : A) (a : D) (g : A →ₗ[D] B) (h : a • g x = 0) :
    v.size (a • x) + v.size (g x) ≤ v.size x := by
  refine le_iInf fun b => ?_
  obtain ⟨c,d,i,j,k,e,z,w⟩ := v.cut a b.val
  rw [e,add_comm (v.cost c)]
  exact add_le_add (v.size_le (a:=d) (by rw [←mul_smul,w,mul_smul,b.property,smul_zero]))
    (v.size_le (a:=c) (by rw [z,add_smul,mul_smul,mul_smul,h,←map_smul,b.property,map_zero,
      smul_zero,smul_zero,zero_add]))

lemma size_smul (x : A) (a : D) : v.size (a • x) ≤ v.size x :=
  le_self_add.trans (v.size_cut x a (0 : A →ₗ[D] A) (smul_zero _))

lemma size_over (x : B) (i : A →ₗ[D] B) (j : B →ₗ[D] C) (e : Exact i j) (hi : Injective i) :
    v.size x ≤ v.mass A + v.mass C := by
  apply le_trans _ (add_le_add le_rfl (v.le_mass (j x)))
  unfold size
  rw [ENNReal.add_iInf]
  refine le_iInf fun b => ?_
  obtain ⟨y,hy⟩ := (e (b.val • x)).mp (by rw [map_smul,b.property])
  apply le_trans _ (add_le_add ((v.size_inj i hi y).le.trans (v.le_mass y)) le_rfl)
  rw [hy]
  unfold size
  rw [ENNReal.iInf_add]
  exact le_iInf fun a => (v.size_le (a:=a.val * b.val) (by rw [mul_smul,a.property])).trans
    (v.sub _ _)

include v in
lemma join (x y : A) : ∃ (z : A) (a b : D), a • z = x ∧ b • z = y := by
  obtain ⟨a,b,c,d,h,k,l,m⟩ := v.joint
  exact ⟨c • x + d • y,a,b,by simp [smul_add,←mul_smul,h,k],by simp [smul_add,←mul_smul,l,m]⟩

lemma exact_sum (i : A →ₗ[D] B) (j : B →ₗ[D] C)
    (hi : Injective i) (hj : Surjective j) (e : Exact i j) :
    v.mass B = v.mass A + v.mass C := by
  refine le_antisymm (iSup_le fun x => v.size_over x _ _ e hi) ?_
  unfold mass
  rw [ENNReal.iSup_add]
  refine iSup_le fun x => ?_
  rw [ENNReal.add_iSup]
  refine iSup_le fun z => ?_
  obtain ⟨y,rfl⟩ := hj z
  obtain ⟨w,a,b,ha,rfl⟩ := v.join (i x) y
  rw [map_smul,←v.size_inj i hi x,←ha]
  exact (add_le_add le_rfl (v.size_smul _ b)).trans ((v.size_cut _ _ j
    (by rw [←map_smul,ha];exact (e _).mpr ⟨x,rfl⟩)).trans (v.le_mass _))

def density : Density D where
  val := v.mass
  zero A _ _ _ := le_zero_iff.mp (iSup_le fun x => by rw [Subsingleton.elim x 0,v.size_zero])
  sum := v.exact_sum
  exhaust p _ he := iSup_le fun x => by
    obtain ⟨i,hi⟩ := he x
    let z : p i := ⟨x,hi⟩
    apply le_trans _ (le_iSup (fun j => v.mass (p j)) i)
    exact (v.size_inj _ (Submodule.subtype_injective _) z).le.trans (v.le_mass z)

end Gauge
end Serre
end
end

section
open Function Filter
open scoped ENNReal Topology
universe u
noncomputable section
namespace Serre

structure Scale (ι : Type u) where
  U : Ultrafilter ι
  rank : ι → ℕ
  pos : ∀ i, 0 < rank i

namespace Scale
variable {ι D : Type u} [Ring D] (s : Scale ι)

def val (a : ι → ℝ≥0∞) := (s.U.map fun i => a i / s.rank i).lim

lemma tends (a : ι → ℝ≥0∞) :
    Tendsto (fun i => a i / s.rank i) s.U (𝓝 (s.val a)) :=
  Ultrafilter.le_nhds_lim _

lemma sum (a b : ι → ℝ≥0∞) : s.val (fun i => a i + b i) = s.val a + s.val b :=
  tendsto_nhds_unique (s.tends _) (((s.tends a).add (s.tends b)).congr' (Eventually.of_forall
    fun _ => ENNReal.div_add_div_same))

lemma mono {a b : ι → ℝ≥0∞} (e : ∀ᶠ i in (s.U : Filter ι), a i ≤ b i) : s.val a ≤ s.val b :=
  le_of_tendsto_of_tendsto (s.tends _) (s.tends _) <| e.mono fun _ h => ENNReal.div_le_div_right h _

lemma cong {a b : ι → ℝ≥0∞} (e : ∀ᶠ i in (s.U : Filter ι), a i = b i) : s.val a = s.val b :=
  le_antisymm (s.mono (e.mono fun _ h => h.le)) (s.mono (e.mono fun _ h => h.ge))

lemma zero : s.val (fun _ => 0) = 0 :=
  tendsto_nhds_unique (s.tends _) (tendsto_const_nhds.congr' (Eventually.of_forall
    fun _ => ENNReal.zero_div.symm))

lemma exact (b : ℝ≥0∞) : s.val (fun i => b * s.rank i) = b := by
  refine tendsto_nhds_unique (s.tends _) (tendsto_const_nhds.congr' (Eventually.of_forall ?_))
  intro i
  change b = b * (s.rank i : ℝ≥0∞) / _
  rw [div_eq_mul_inv,mul_assoc,ENNReal.mul_inv_cancel (by exact_mod_cast (s.pos i).ne') (by simp),mul_one]

def product (g : Gauge D) : Gauge (ι → D) where
  cost a := s.val (fun i => g.cost (a i))
  unit := by simp only [Pi.one_apply,g.unit,s.zero]
  joint := by
    obtain ⟨a,b,c,d,h,k,l,m⟩ := g.joint
    exact ⟨fun _ => a,fun _ => b,fun _ => c,fun _ => d,funext fun _ => h,funext fun _ => k,
      funext fun _ => l,funext fun _ => m⟩
  sub a b := by
    rw [←s.sum]
    exact s.mono (Eventually.of_forall fun _ => g.sub _ _)
  cut a b := by
    choose c d x y z he hv hw using fun i => g.cut (a i) (b i)
    exact ⟨c,d,x,y,z,by rw [←s.sum,funext he],funext hv,funext hw⟩

end Scale
end Serre
end
end

section
open Function Cardinal LinearMap Submodule MulOpposite
open scoped ENNReal
universe u
noncomputable section
namespace Serre
namespace MatrixCost
variable {R : Type u} [CommRing R] {L B : Type u} [AddCommGroup L] [Module R L]
  [AddCommGroup B] [Module R B]

def cost (w : Density R) (a : Module.End R L) := w.val (L ⧸ LinearMap.range a)

lemma cost_eq (w : Density R) {a : Module.End R L} (f : L →ₗ[R] B) (hf : Surjective f)
    (e : LinearMap.range a = LinearMap.ker f) : cost w a = w.val B := by
  unfold cost;rw [e];exact w.at_iso (f.quotKerEquivOfSurjective hf)

lemma sub (w : Density R) (a b : Module.End R L) :
    cost w (b.comp a) ≤ cost w a + cost w b := by
  let i := (LinearMap.range a).mapQ (LinearMap.range (b.comp a)) b
    (by rintro _ ⟨x,rfl⟩;exact ⟨x,rfl⟩)
  let j := (LinearMap.range (b.comp a)).mapQ (LinearMap.range b) LinearMap.id
    (by rintro _ ⟨x,rfl⟩;exact ⟨a x,rfl⟩)
  apply w.middle_le i j
  intro y
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  change Submodule.Quotient.mk x = (0 : L ⧸ LinearMap.range b) ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨z,rfl⟩;exact ⟨Submodule.Quotient.mk z,rfl⟩
  rintro ⟨t,ht⟩
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ t
  have h : Submodule.Quotient.mk (b z) = (Submodule.Quotient.mk x : L ⧸ LinearMap.range (b.comp a)) := ht
  obtain ⟨p,hp⟩ := (Submodule.Quotient.eq _).mp h
  exact ⟨z - a p,by rw [map_sub,←show (b.comp a) p = b (a p) from rfl,hp];abel⟩

def Wide (R : Type u) [CommRing R] (L : Type u) [AddCommGroup L] [Module R L] :=
  ∀ (B : Type u) [AddCommGroup B] [Module R B], #B ≤ #L → ∃ f : L →ₗ[R] B, Surjective f

variable (w : Density R) (hw : Wide R L)

include hw in
lemma realize (U : Submodule R L) : ∃ t : Module.End R L, LinearMap.range t = U := by
  obtain ⟨a,ha⟩ := hw U (mk_subtype_le _)
  exact ⟨U.subtype.comp a,by rw [range_comp,range_eq_top.mpr ha,Submodule.map_top,range_subtype]⟩

lemma lift [Module.Projective R L] (f : L →ₗ[R] B) (g : L →ₗ[R] B)
    (h : ∀ x, g x ∈ LinearMap.range f) : ∃ t : Module.End R L, f.comp t = g := by
  obtain ⟨t,ht⟩ := Module.projective_lifting_property f.rangeRestrict
    (g.codRestrict _ h) f.surjective_rangeRestrict
  exact ⟨t,LinearMap.ext fun x => congrArg Subtype.val (LinearMap.congr_fun ht x)⟩

include hw in
lemma cut [Module.Projective R L] (a b : Module.End R L) :
    ∃ c d i j k : Module.End R L, cost w b = cost w c + cost w d ∧
      c = a.comp i + b.comp j ∧ a.comp d = b.comp k := by
  let p := (LinearMap.range b).mkQ
  let m := p.comp a
  let q := (LinearMap.range m).mkQ
  obtain ⟨c,hc⟩ := realize hw (LinearMap.ker (q.comp p))
  obtain ⟨d,hd⟩ := realize hw (LinearMap.ker m)
  have he (x) : p (c x) ∈ LinearMap.range m :=
    (Submodule.Quotient.mk_eq_zero _).mp (show q (p (c x)) = 0 from
      (LinearMap.mem_ker (f:=q.comp p)).mp (hc ▸ (show c x ∈ LinearMap.range c from ⟨x,rfl⟩)))
  obtain ⟨i,hi⟩ := lift m (p.comp c) he
  obtain ⟨j,hj⟩ := lift b (c - a.comp i) (by
    intro x
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change p (c x - a (i x)) = 0
    rw [map_sub,show p (a (i x)) = p (c x) from LinearMap.congr_fun hi x,sub_self])
  obtain ⟨k,hk⟩ := lift b (a.comp d) (fun x =>
    (Submodule.Quotient.mk_eq_zero _).mp (show m (d x) = 0 from
      LinearMap.mem_ker.mp (hd ▸ (show d x ∈ LinearMap.range d from ⟨x,rfl⟩))))
  refine ⟨c,d,i,j,k,?_,by rw [hj];abel,hk.symm⟩
  have hp : Surjective p := Submodule.mkQ_surjective _
  have hq : Surjective q := Submodule.mkQ_surjective _
  rw [cost_eq w (q.comp p) (hq.comp hp) hc,add_comm]
  have hh : cost w d = w.val (LinearMap.range m) := by
    unfold cost;rw [hd];exact w.at_iso m.quotKerEquivRange
  rw [hh]
  exact w.quotient _

include hw in
def matrix [Module.Projective R L] [Infinite L] : Gauge (Module.End R L)ᵐᵒᵖ where
  cost a := cost w a.unop
  unit := by
    have h : LinearMap.range (1 : Module.End R L) = LinearMap.ker (0 : Module.End R L) :=
      by rw [ker_zero];exact range_eq_top.mpr surjective_id
    unfold cost;change w.val (L ⧸ LinearMap.range (1 : Module.End R L)) = _
    rw [h,ker_zero];exact w.zero _
  joint := by
    obtain ⟨p,hp⟩ := hw (L × L) (by
      rw [mk_prod,lift_id,mul_eq_max (aleph0_le_mk _) (aleph0_le_mk _),max_self])
    obtain ⟨a,ha⟩ := Module.projective_lifting_property p (LinearMap.inl R L L) hp
    obtain ⟨b,hb⟩ := Module.projective_lifting_property p (LinearMap.inr R L L) hp
    let c := (LinearMap.fst R L L).comp p
    let d := (LinearMap.snd R L L).comp p
    refine ⟨op a,op b,op c,op d,?_⟩
    suffices c.comp a = LinearMap.id ∧ d.comp a = 0 ∧ c.comp b = 0 ∧ d.comp b = 1 from
      ⟨congrArg op this.1,congrArg op this.2.1,congrArg op this.2.2.1,congrArg op this.2.2.2⟩
    unfold c d
    rw [LinearMap.comp_assoc,LinearMap.comp_assoc,LinearMap.comp_assoc,LinearMap.comp_assoc,ha,hb]
    exact ⟨rfl,rfl,rfl,rfl⟩
  sub a b := sub w a.unop b.unop
  cut a b := by
    obtain ⟨c,d,i,j,k,e,h,l⟩ := cut w hw a.unop b.unop
    exact ⟨op c,op d,op i,op j,op k,e,congrArg op h,congrArg op l⟩

end MatrixCost
end Serre
end
end

section
open Function Cardinal LinearMap Submodule MulOpposite
open scoped ENNReal
universe u
noncomputable section
namespace Serre
namespace Amp

abbrev FreeL (R : Type u) [CommRing R] := (ℕ × R) →₀ R
abbrev Big (R ι : Type u) [CommRing R] := ι → (Module.End R (FreeL R))ᵐᵒᵖ
variable (R : Type u) [CommRing R] {ι : Type u}

lemma wide [Nontrivial R] : MatrixCost.Wide R (FreeL R) := by
  intro B _ _ h
  have he : #R ≤ #(ℕ × R) := mk_le_of_injective (show Injective fun r : R => ((0:ℕ),r)
    from fun _ _ e => congrArg Prod.snd e)
  rw [FreeL,mk_finsupp_of_infinite,max_eq_left he] at h
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp h
  refine ⟨Finsupp.linearCombination R (invFun e),fun x => ⟨Finsupp.single (e x) 1,?_⟩⟩
  rw [Finsupp.linearCombination_single,leftInverse_invFun e.injective x,one_smul]

lemma cover [Nontrivial R] (B : Type u) [AddCommGroup B] [Module R B] [Module.Finite R B] :
    ∃ f : FreeL R →ₗ[R] B, Surjective f := by
  obtain ⟨n,f,hf⟩ := exists_finite_free_surj (R:=R) B
  apply wide
  refine (mk_le_of_surjective hf).trans ?_
  simp only [mk_arrow,mk_fintype (Fin n),Cardinal.lift_uzero,Cardinal.lift_natCast,Fintype.card_fin]
  exact power_nat_le_max.trans (max_le (mk_le_of_injective
    (Finsupp.single_injective (0,(0:R)))) (aleph0_le_mk _))

abbrev Space (W : ι → Type u) [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] :=
  ∀ i, FreeL R →ₗ[R] W i

variable {W B C : ι → Type u} [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]
  [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)]
  [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]

instance moduleBig : Module (Big R ι) (Space R W) :=
  { smul a g i := (g i).comp (a i).unop
    one_smul _ := rfl
    mul_smul _ _ _ := rfl
    smul_zero _ := rfl
    smul_add _ _ _ := rfl, add_smul a b g := funext fun i => LinearMap.ext fun x => map_add (g i) _ _
    zero_smul g := funext fun i => LinearMap.ext fun x => map_zero (g i) }

lemma smul (a : Big R ι) (g : Space R W) (i) (x) : (a • g) i x = g i ((a i).unop x) := rfl

instance commBig {S : Type u} [CommRing S] [∀ i, Module S (W i)]
    [∀ i, SMulCommClass R S (W i)] : SMulCommClass S (Big R ι) (Space R W) :=
  ⟨fun _ _ _ => rfl⟩

def map (f : ∀ i, W i →ₗ[R] B i) : Space R W →ₗ[Big R ι] Space R B where
  toFun g i := (f i).comp (g i)
  map_add' g h := funext fun i => LinearMap.ext fun _ => map_add (f i) _ _
  map_smul' _ _ := rfl

lemma map_inj {f : ∀ i, W i →ₗ[R] B i} (h : ∀ i, Injective (f i)) : Injective (map R f) :=
  fun _ _ e => funext fun i => LinearMap.ext fun x => h i (LinearMap.congr_fun (congrFun e i) x)

lemma map_surj {f : ∀ i, W i →ₗ[R] B i} (h : ∀ i, Surjective (f i)) : Surjective (map R f) := by
  intro x
  choose y hy using fun i => Module.projective_lifting_property (f i) (x i) (h i)
  exact ⟨y,funext hy⟩

lemma map_exact {f : ∀ i, W i →ₗ[R] B i} {g : ∀ i, B i →ₗ[R] C i}
    (h : ∀ i, Exact (f i) (g i)) : Exact (map R f) (map R g) := by
  intro x
  constructor
  · intro hx
    have e (i) : ∃ t : FreeL R →ₗ[R] W i, (f i).comp t = x i := by
      let l := (x i).codRestrict (LinearMap.range (f i)) (fun y =>
        (h i _).mp (LinearMap.congr_fun (congrFun hx i) y))
      obtain ⟨t,ht⟩ := Module.projective_lifting_property (f i).rangeRestrict l
        (f i).surjective_rangeRestrict
      exact ⟨t,LinearMap.ext fun y => congrArg Subtype.val (LinearMap.congr_fun ht y)⟩
    choose y hy using e
    exact ⟨y,funext hy⟩
  rintro ⟨y,rfl⟩
  exact funext fun i => LinearMap.ext fun x => (h i _).mpr ⟨y i x,rfl⟩

variable [Nontrivial R]

def gauge (s : Scale ι) : Gauge (Big R ι) :=
  s.product (MatrixCost.matrix (Density.ordinary R) (wide R))
def measure (s : Scale ι) : Density (Big R ι) := (gauge R s).density
end Amp
end Serre
end
end

section
open Function Filter LinearMap Submodule MulOpposite
open scoped ENNReal
universe u
noncomputable section
namespace Serre.Amp
variable {ι : Type u} (R : Type u) [CommRing R] [Nontrivial R] (s : Scale ι)
  {W : ι → Type u} [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]

lemma cost (a : Big R ι) : (gauge R s).cost a =
    s.val (fun i => (Module.length R (FreeL R ⧸ LinearMap.range (a i).unop) : ℝ≥0∞)) := rfl

lemma size (x : Space R W) : (gauge R s).size x =
    s.val (fun i => (Module.length R (LinearMap.range (x i)) : ℝ≥0∞)) := by
  apply le_antisymm
  · choose t ht using fun i => MatrixCost.realize (wide R) (LinearMap.ker (x i))
    let a : Big R ι := fun i => op (t i)
    have ha : a • x = 0 := by
      refine funext fun i => LinearMap.ext fun y => ?_
      change x i (t i y) = 0
      rw [←LinearMap.mem_ker,←ht];exact ⟨y,rfl⟩
    refine ((gauge R s).size_le ha).trans ?_
    rw [cost]
    apply s.mono
    refine Eventually.of_forall fun i => ?_
    change (Module.length R (FreeL R ⧸ LinearMap.range (t i)) : ℝ≥0∞) ≤ _
    rw [ht,(x i).quotKerEquivRange.length_eq]
  refine le_iInf fun a => ?_
  rw [cost]
  apply s.mono
  exact Eventually.of_forall fun i => by
    let p := LinearMap.range (a.val i).unop
    have e : p ≤ LinearMap.ker (x i).rangeRestrict := by
      rw [ker_rangeRestrict]
      rintro _ ⟨y,rfl⟩
      exact LinearMap.congr_fun (congrFun a.property i) y
    apply (Density.ordinary R).factor (p.liftQ _ e)
    intro z
    obtain ⟨y,hy⟩ := (x i).surjective_rangeRestrict z
    exact ⟨Submodule.Quotient.mk y,hy⟩

lemma measure_le (W : ι → Type u) [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] :
    (measure R s).val (Space R W) ≤ s.val (fun i => (Module.length R (W i) : ℝ≥0∞)) := by
  refine iSup_le fun x => ?_
  change (gauge R s).size x ≤ _
  rw [size]
  exact s.mono (Eventually.of_forall fun i => (Density.ordinary R).upper (x i))

lemma measured (W : ι → Type u) [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]
    (h : ∀ᶠ i in (s.U : Filter ι), Module.Finite R (W i)) :
    (measure R s).val (Space R W) = s.val (fun i => (Module.length R (W i) : ℝ≥0∞)) := by
  refine le_antisymm (measure_le R s W) ?_
  classical
  let t : Space R W := fun i => if h : Module.Finite R (W i) then (cover R (W i)).choose else 0
  apply le_trans _ ((gauge R s).le_mass t)
  rw [size]
  apply s.mono
  exact h.mono fun i hi => by
    have he : Surjective (t i) := by
      unfold t;rw [dif_pos hi]
      exact (cover R (W i)).choose_spec
    rw [range_eq_top.mpr he,Module.length_top]

lemma on_tail (x : Space R W) (h : ∀ᶠ i in (s.U : Filter ι), x i = 0) :
    (gauge R s).size x = 0 := by
  rw [size,←s.zero]
  exact s.cong (h.mono fun i hi => by rw [hi,range_zero];simp)

end Serre.Amp
end
end

section
open MvPolynomial Finsupp Module
universe u
noncomputable section
namespace Serre.Wt
variable {R ι : Type u} [CommRing R] {w : ι → ℕ} {F G : MvPolynomial ι R}
  {d e : ℕ} {a b : ι →₀ ℕ}

abbrev wt (w : ι → ℕ) : (ι →₀ ℕ) →+ ℕ := Finsupp.weight w
def Low (w : ι → ℕ) (d : ℕ) (F : MvPolynomial ι R) := ∀ a ∈ F.support, wt w a < d
def Lead (w : ι → ℕ) (a : ι →₀ ℕ) (F : MvPolynomial ι R) :=
  Low w (wt w a) (F - monomial a 1)

lemma Low.mono (h : Low w d F) (l : d ≤ e) : Low w e F := fun _ ha => lt_of_lt_of_le (h _ ha) l
lemma Low.zero : Low w d (0 : MvPolynomial ι R) := by intro a ha;simp at ha
lemma Low.mono_term (r : R) (h : wt w a < d) : Low w d (monomial a r) := by
  intro b hb
  rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
  exact h
lemma Low.add (h : Low w d F) (g : Low w d G) : Low w d (F+G) := by
  classical
  intro a ha
  exact (Finset.mem_union.mp (MvPolynomial.support_add ha)).elim (h _) (g _)
lemma Low.sub (h : Low w d F) (g : Low w d G) : Low w d (F-G) := by
  classical
  intro a ha
  exact (Finset.mem_union.mp (support_sub _ _ _ ha)).elim (h _) (g _)
lemma Low.sum {α : Type*} {s : Finset α} {p : α → MvPolynomial ι R}
    (h : ∀ i ∈ s, Low w d (p i)) : Low w d (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact .zero
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih fun i hi => h _ (Finset.mem_insert_of_mem hi))
lemma Low.mul (h : Low w d F) (g : Low w e G) : Low w (d+e-1) (F*G) := by
  classical
  intro a ha
  obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp (support_mul _ _ ha)
  rw [map_add]
  have := h _ hu;have := g _ hv;omega
lemma Low.mul_right (h : Low w d F) (g : Low w (e+1) G) : Low w (d+e) (F*G) :=
  (h.mul g).mono (by omega)
lemma Low.mul_left (h : Low w (d+1) F) (g : Low w e G) : Low w (d+e) (F*G) :=
  (h.mul g).mono (by omega)
lemma Low.coeff (h : Low w d F) (ha : d ≤ wt w a) : F.coeff a = 0 :=
  by_contra fun hn => (h _ (MvPolynomial.mem_support_iff.mpr hn)).not_ge ha

lemma Lead.degree (h : Lead w a F) : Low w (wt w a+1) F :=
  (sub_add_cancel F (monomial a 1)) ▸
    (Low.mono h (Nat.le_succ _)).add (Low.mono_term _ (Nat.lt_succ_self _))
lemma Lead.term (w : ι → ℕ) (a : ι →₀ ℕ) : Lead w a (monomial a (1:R)) :=
  by unfold Lead;rw [sub_self];exact .zero
lemma Lead.minus (h : Lead w a F) (l : Low w (wt w a) G) : Lead w a (F-G) := by
  unfold Lead at *
  rw [sub_right_comm];exact h.sub l
lemma Lead.plus (h : Lead w a F) (l : Low w (wt w a) G) : Lead w a (F+G) := by
  unfold Lead at *
  rw [add_sub_right_comm];exact h.add l
lemma Lead.mul (h : Lead w a F) (g : Lead w b G) : Lead w (a+b) (F*G) := by
  have l : Low w (wt w a + wt w b)
      ((F - monomial a 1)*G + monomial a 1*(G - monomial b 1)) :=
    (Low.mul_right h g.degree).add (Low.mul_left (Lead.term w a).degree g)
  unfold Lead
  rw [map_add]
  rwa [sub_mul,mul_sub,monomial_mul_monomial,one_mul,sub_add_sub_cancel] at l

lemma Lead.pow (h : Lead w a F) (n : ℕ) : Lead w (n • a) (F^n) := by
  induction n with
  | zero =>
    rw [zero_smul,pow_zero]
    simpa only [monomial_zero',map_one] using (Lead.term (R:=R) w 0)
  | succ n ih => rw [pow_succ,succ_nsmul];exact ih.mul h

lemma Lead.coeff [DecidableEq ι] (h : Lead w a F) (l : wt w a ≤ wt w b) :
    F.coeff b = if a = b then 1 else 0 := by
  have e := Low.coeff h l
  rw [coeff_sub,coeff_monomial] at e
  exact sub_eq_zero.mp e

lemma Lead.indep {t : (ι →₀ ℕ) → MvPolynomial ι R} (h : ∀ a, Lead w a (t a)) :
    LinearIndependent R t := by
  classical
  rw [linearIndependent_iff']
  intro s g he i hi
  by_contra hn
  let u := s.filter fun j => g j ≠ 0
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image u (wt w) ⟨i,Finset.mem_filter.mpr ⟨hi,hn⟩⟩
  have eq := congrArg (fun p : MvPolynomial ι R => p.coeff j) he
  rw [coeff_sum,Finset.sum_eq_single_of_mem j (Finset.mem_filter.mp hj).1] at eq
  · rw [coeff_smul,(h j).coeff le_rfl,ite_eq_left rfl,smul_eq_mul,mul_one] at eq
    exact (Finset.mem_filter.mp hj).2 eq
  intro k hk hkj
  by_cases hz : g k = 0
  · rw [hz,zero_smul];rfl
  rw [coeff_smul,(h k).coeff (hmax k (Finset.mem_filter.mpr ⟨hk,hz⟩)),ite_eq_right hkj,smul_zero]

lemma Lead.span {t : (ι →₀ ℕ) → MvPolynomial ι R} (h : ∀ a, Lead w a (t a)) :
    ⊤ ≤ Submodule.span R (Set.range t) := by
  let U := Submodule.span R (Set.range t)
  have hm (n : ℕ) (a : ι →₀ ℕ) (ha : wt w a < n) (c : R) : monomial a c ∈ U := by
    induction n generalizing a c with
    | zero => omega
    | succ n ih =>
      have hl : t a - monomial a 1 ∈ U := by
        rw [as_sum (t a - monomial a 1)]
        exact Submodule.sum_mem _ fun b hb => ih b
          (lt_of_lt_of_le (h a _ hb) (Nat.le_of_lt_succ ha)) _
      have hu : t a ∈ U := Submodule.subset_span ⟨_,rfl⟩
      have hp := U.smul_mem c (U.sub_mem hu hl)
      simpa only [sub_sub_cancel,smul_monomial,smul_eq_mul,mul_one] using hp
  intro f _
  rw [as_sum f]
  exact Submodule.sum_mem _ fun a _ => hm _ a (Nat.lt_succ_self _) _

def Lead.basis {t : (ι →₀ ℕ) → MvPolynomial ι R} (h : ∀ a, Lead w a (t a)) :
    Basis (ι →₀ ℕ) R (MvPolynomial ι R) := Basis.mk (Lead.indep h) (Lead.span h)

end Serre.Wt
end
end

section
open MvPolynomial Finsupp Module
universe u
noncomputable section
namespace Serre.Wt

structure Sys (R ι : Type u) [CommRing R] where
  w : ι → ℕ
  d : ι → ℕ
  pos : ∀ i, 0 < w i
  deg : ∀ i, 0 < d i
  f : ι → MvPolynomial ι R
  lead : ∀ i, Lead w (single i (d i)) (f i)

variable {R ι : Type u} [CommRing R] {w : ι → ℕ}
lemma Lead.prod {α : Type*} (s : Finset α) {a : α → (ι →₀ ℕ)}
    {t : α → MvPolynomial ι R} (h : ∀ i ∈ s, Lead w (a i) (t i)) :
    Lead w (∑ i ∈ s, a i) (∏ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.prod_empty]
    simpa only [monomial_zero',map_one] using (Lead.term (R:=R) w 0)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).mul (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

namespace Sys
variable (b : Sys R ι)
def relations := Ideal.span (Set.range b.f)
abbrev Ring := MvPolynomial ι R ⧸ b.relations
abbrev π : MvPolynomial ι R →+* b.Ring := Ideal.Quotient.mk _
abbrev x (i : ι) : b.Ring := b.π (X i)
lemma van (i) : b.π (b.f i) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)

def Normal (a : ι →₀ ℕ) := ∀ i, a i < b.d i
abbrev Box := {a // b.Normal a}
instance nonempty : Nonempty b.Box := ⟨⟨0,b.deg⟩⟩
instance finite [Finite ι] : Finite b.Box := Finite.of_injective
  (fun x : b.Box => fun i => (⟨x.val i,x.property i⟩ : Fin (b.d i)))
  (fun _ _ h => Subtype.ext (Finsupp.ext (fun i => congrArg Fin.val (congrFun h i))))

variable [Fintype ι]

def gen (a : ι →₀ ℕ) := ∏ i, b.f i^(a i / b.d i) * X i^(a i % b.d i)

lemma gen_lead (a) : Lead b.w a (b.gen a) := by
  have e : ∑ i, single i (a i) = a :=
    (Finsupp.sum_fintype a single (by simp)).symm.trans a.sum_single
  conv => arg 2; rw [←e]
  unfold gen
  refine Lead.prod _ fun i _ => ?_
  have h : Lead b.w (single i (a i % b.d i)) ((X i : MvPolynomial ι R)^(a i % b.d i)) := by
    rw [X_pow_eq_monomial];exact .term _ _
  have l := ((b.lead i).pow (a i / b.d i)).mul h
  rw [Finsupp.smul_single,smul_eq_mul,mul_comm,←single_add,Nat.div_add_mod] at l
  exact l

lemma gen_succ (a : ι →₀ ℕ) (i : ι) :
    b.gen (a + single i (b.d i)) = b.gen a * b.f i := by
  classical
  unfold gen
  rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ i),←Finset.prod_erase_mul Finset.univ
    (fun j => b.f j^(a j / b.d j)*X j^(a j % b.d j)) (Finset.mem_univ i)]
  have h : ∏ j ∈ Finset.univ.erase i,
      b.f j^((a + single i (b.d i)) j / b.d j)*X j^((a + single i (b.d i)) j % b.d j) =
      ∏ j ∈ Finset.univ.erase i,b.f j^(a j / b.d j)*X j^(a j % b.d j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finsupp.add_apply,single_eq_of_ne (Finset.mem_erase.mp hj).1,add_zero]
  rw [h,Finsupp.add_apply,single_eq_same,Nat.add_div_right _ (b.deg _),Nat.add_mod_right,pow_succ]
  ring

lemma gen_normal {a : ι →₀ ℕ} (h : b.Normal a) : b.gen a = monomial a 1 := by
  rw [monomial_eq,map_one,one_mul,Finsupp.prod_fintype a _ (by simp)]
  unfold gen
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Nat.div_eq_of_lt (h i),Nat.mod_eq_of_lt (h i),pow_zero,one_mul]

lemma bad_vanish {a : ι →₀ ℕ} (h : ¬ b.Normal a) : b.π (b.gen a) = 0 := by
  unfold Normal at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  have e := b.gen_succ (a - single i (b.d i)) i
  rw [tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)] at e
  rw [e,map_mul,b.van,mul_zero]

def base : Basis (ι →₀ ℕ) R (MvPolynomial ι R) := Lead.basis b.gen_lead
lemma base_gen (a) : b.base a = b.gen a := by simp [base,Lead.basis]

end Sys
end Serre.Wt
end
end

section
open MvPolynomial Finsupp Module
universe u
noncomputable section
namespace Serre.Wt.Sys
variable {R ι : Type u} [CommRing R] [Fintype ι] (b : Sys R ι)

def component (a : b.Box) : MvPolynomial ι R →ₗ[R] R :=
  (Finsupp.lapply a.val).comp b.base.repr.toLinearMap

lemma component_gen (a : b.Box) (u : ι →₀ ℕ) [DecidableEq ι] :
    b.component a (b.gen u) = if u = a.val then 1 else 0 := by
  change b.base.repr (b.gen u) a.val = _
  rw [←b.base_gen,b.base.repr_self,Finsupp.single_apply]

lemma comp_rel (a : b.Box) {F : MvPolynomial ι R} (h : F ∈ b.relations) :
    b.component a F = 0 := by
  classical
  suffices ∀ G, b.component a (G*F) = 0 by simpa using this 1
  refine Submodule.span_induction (p:=fun F _ => ∀ G, b.component a (G*F) = 0)
    ?_ (by simp) ?_ ?_ h
  · rintro _ ⟨i,rfl⟩ G
    refine Submodule.span_induction (p:=fun G _ => b.component a (G*b.f i) = 0)
      ?_ (by simp) ?_ ?_ (Lead.span b.gen_lead (Submodule.mem_top (x:=G)))
    · rintro _ ⟨u,rfl⟩
      rw [←b.gen_succ,component_gen,ite_eq_right]
      intro he
      have hl := a.property i
      rw [←he,Finsupp.add_apply,Finsupp.single_eq_same] at hl
      omega
    · intro x y _ _ hx hy;rw [add_mul,map_add,hx,hy,add_zero]
    intro r x _ hx;rw [smul_mul_assoc,map_smul,hx,smul_zero]
  · intro x y _ _ hx hy g;rw [mul_add,map_add,hx,hy,add_zero]
  intro r x _ hx g
  rw [smul_eq_mul,←mul_assoc,hx]

abbrev term (a : b.Box) : b.Ring := b.π (b.gen a.val)
abbrev proj : MvPolynomial ι R →ₗ[R] b.Ring := (Ideal.Quotient.mkₐ R b.relations).toLinearMap
lemma indep : LinearIndependent R b.term := by
  classical
  rw [linearIndependent_iff']
  intro s g e a ha
  let z := ∑ t ∈ s, g t • b.gen t.val
  have hz : b.π z = 0 := by
    change b.proj (∑ t ∈ s, g t • b.gen t.val) = 0
    simp only [map_sum,map_smul];exact e
  have he := b.comp_rel a (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  unfold z at he
  rw [map_sum,Finset.sum_eq_single_of_mem a ha] at he
  · rw [map_smul,component_gen,ite_eq_left rfl,smul_eq_mul,mul_one] at he
    exact he
  intro j _ hj
  rw [map_smul,component_gen,ite_eq_right (fun h => hj (Subtype.ext h)),smul_zero]

lemma span : ⊤ ≤ Submodule.span R (Set.range b.term) := by
  let U := Submodule.span R (Set.range b.term)
  intro z _
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective z
  change b.proj y ∈ U
  refine Submodule.span_induction (p:=fun G _ => b.proj G ∈ U)
    ?_ (by rw [map_zero];exact U.zero_mem) ?_ ?_ (Lead.span b.gen_lead (Submodule.mem_top (x:=y)))
  · rintro _ ⟨a,rfl⟩
    by_cases h : b.Normal a
    · exact Submodule.subset_span ⟨⟨a,h⟩,rfl⟩
    change b.π (b.gen a) ∈ U
    rw [b.bad_vanish h];exact U.zero_mem
  · intro x y _ _ hx hy;rw [map_add];exact U.add_mem hx hy
  intro r x _ hx;rw [map_smul];exact U.smul_mem _ hx

def basis : Basis b.Box R b.Ring := Basis.mk b.indep b.span
lemma basis_apply (a : b.Box) : b.basis a = b.π (monomial a.val 1) := by
  rw [basis,Basis.mk_apply,term,b.gen_normal a.property]

instance free : Module.Free R b.Ring := Module.Free.of_basis b.basis
instance finite_ring : Module.Finite R b.Ring := Module.Finite.of_basis b.basis
instance nontrivial [Nontrivial R] : Nontrivial b.Ring :=
  b.basis.repr.toEquiv.nontrivial

end Serre.Wt.Sys
end
end

section
open MvPolynomial Finsupp Module
universe u
noncomputable section
namespace Serre.Wt
variable {R S ι κ : Type u} [CommRing R] [CommRing S]
  {w : ι → ℕ} {v : κ → ℕ} {F : MvPolynomial ι R} {d k : ℕ}

def move (σ : R →+* S) (f : ι → κ) (m : ℕ) : MvPolynomial ι R →+* MvPolynomial κ S :=
  eval₂Hom (C.comp σ) (fun i => X (f i)^m)

lemma move_x (σ : R →+* S) (f : ι → κ) (m : ℕ) (i) :
    move σ f m (X i) = X (f i)^m := eval₂Hom_X' _ _ _
lemma move_c (σ : R →+* S) (f : ι → κ) (m : ℕ) (c) :
    move σ f m (C c) = C (σ c) := eval₂Hom_C _ _ _

def moved (f : ι → κ) (m : ℕ) (a : ι →₀ ℕ) :=
  a.sum (fun i r => single (f i) (m*r))

lemma move_mono (σ : R →+* S) (f : ι → κ) (m : ℕ) (a : ι →₀ ℕ) (c : R) :
    move σ f m (monomial a c) = monomial (moved f m a) (σ c) := by
  rw [move,eval₂Hom_monomial,RingHom.comp_apply]
  unfold moved Finsupp.sum Finsupp.prod
  rw [←mul_one (σ c),←C_mul_monomial,monomial_sum_one,mul_one]
  simp only [←pow_mul,←X_pow_eq_monomial]

lemma moved_single (f : ι → κ) (m : ℕ) (i) (d) :
    moved f m (single i d) = single (f i) (m*d) := by
  unfold moved;rw [Finsupp.sum_single_index (by simp)]

lemma wt_move {f : ι → κ} (e : ∀ i, v (f i) = k * w i) (m : ℕ) (a : ι →₀ ℕ) :
    wt v (moved f m a) = m*k*wt w a := by
  unfold moved
  rw [Finsupp.sum,map_sum,wt,Finsupp.weight_apply,Finsupp.sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.weight_single,e,smul_eq_mul,smul_eq_mul];ring

lemma Low.move {f : ι → κ} (h : Low w d F) (e : ∀ i, v (f i) = k * w i)
    (σ : R →+* S) {m} (hm : 0 < m) (hk : 0 < k) :
    Low v (m*k*d) (Wt.move σ f m F) := by
  rw [as_sum F,map_sum]
  refine Low.sum fun a ha => ?_
  rw [move_mono]
  apply Low.mono_term
  rw [wt_move e]
  exact Nat.mul_lt_mul_of_pos_left (h a ha) (Nat.mul_pos hm hk)

lemma Lead.move {f : ι → κ} {a} (h : Lead w a F) (e : ∀ i, v (f i) = k * w i)
    (σ : R →+* S) {m} (hm : 0 < m) (hk : 0 < k) :
    Lead v (moved f m a) (Wt.move σ f m F) := by
  unfold Lead
  have hl := Low.move h e σ hm hk
  rwa [map_sub,move_mono,map_one,←wt_move e] at hl

lemma Lead.power_var (w : ι → ℕ) (i) (n) :
    Lead w (single i n) ((X i : MvPolynomial ι R)^n) := by
  rw [X_pow_eq_monomial];exact .term _ _

lemma Lead.diff {a} {G : MvPolynomial ι R} (h : Lead w a F) (k : Lead w a G) :
    Low w (wt w a) (F-G) := by
  have := Low.sub h k
  rwa [sub_sub_sub_cancel_right] at this

lemma Low.of_factor [IsDomain R] {c : R} (hc : c ≠ 0) (h : Low w d (C c * F)) :
    Low w d F := by
  intro a ha
  apply h
  rw [MvPolynomial.mem_support_iff,←MvPolynomial.smul_eq_C_mul,coeff_smul,smul_eq_mul]
  exact mul_ne_zero hc (MvPolynomial.mem_support_iff.mp ha)

lemma Low.exists (w : ι → ℕ) (F : MvPolynomial ι R) : ∃ n, Low w n F := by
  exact ⟨F.support.sup (wt w) + 1,fun _ ha => Nat.lt_succ_of_le (Finset.le_sup ha)⟩

end Serre.Wt
end
end

section
open MvPolynomial Finsupp Module
universe u
noncomputable section
namespace Serre.Wt

structure FrobeniusLift (R : Type u) [CommRing R] (p : ℕ) where
  map : R →+* R
  lifts : ∀ x, (p:R) ∣ x^p - map x
  nz : (p:R) ≠ 0

namespace FrobeniusLift
variable {R ι : Type u} [CommRing R] {p : ℕ} [hp : Fact p.Prime] (φ : FrobeniusLift R p)
  {w : ι → ℕ} {a : ι →₀ ℕ} {F : MvPolynomial ι R}

abbrev raise : MvPolynomial ι R →+* MvPolynomial ι R := move φ.map id p

lemma raises (F : MvPolynomial ι R) : C (p:R) ∣ F^p - φ.raise F := by
  let I := Ideal.span ({C (p:R)} : Set (MvPolynomial ι R))
  let q := Ideal.Quotient.mk I
  rw [←Ideal.mem_span_singleton,←Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero]
  change q _ = q _
  rcases subsingleton_or_nontrivial (MvPolynomial ι R ⧸ I) with ht|ht
  · exact Subsingleton.elim _ _
  have hz : q (C p) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have : CharP (MvPolynomial ι R ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rwa [map_natCast,map_natCast] at hz)
  have he : (frobenius _ p).comp q = q.comp φ.raise := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change q (C c) ^ p = q (move φ.map id p (C c))
      rw [←map_pow,move_c,←sub_eq_zero,←map_sub,←map_pow,←map_sub]
      obtain ⟨x,hx⟩ := φ.lifts c
      rw [hx,map_mul,map_mul,hz,zero_mul]
    intro i
    change q (X i)^p = q (move φ.map id p (X i))
    rw [move_x,←map_pow];rfl
  rw [map_pow];exact DFunLike.congr_fun he F

def diff (F : MvPolynomial ι R) := (φ.raises F).choose

lemma formula (F : MvPolynomial ι R) :
    F^p - φ.raise F = C (p:R) * φ.diff F := (φ.raises F).choose_spec

lemma low [IsDomain R] {i : ι} {d : ℕ} (h : Lead w (single i d) F) :
    Low w (p * (d*w i)) (φ.diff F) := by
  apply Low.of_factor φ.nz
  rw [←φ.formula]
  have e := h.move (f:=id) (v:=w) (k:=1) (fun i => (one_mul _).symm) φ.map hp.out.pos Nat.one_pos
  rw [moved_single,id_eq,←smul_eq_mul,←Finsupp.smul_single] at e
  have hlow := (h.pow p).diff e
  rw [map_nsmul,wt,Finsupp.weight_single,smul_eq_mul,smul_eq_mul] at hlow
  exact hlow

end FrobeniusLift
end Serre.Wt
end
end

section
open MvPolynomial Finsupp Module
universe u
noncomputable section
namespace Serre.Wt
variable {R ι κ : Type u} [CommRing R] {w : ι → ℕ} {v : κ → ℕ}

lemma Low.shift {f : ι → κ} {k d s} {F : MvPolynomial ι R} (h : Low w d F)
    (e : ∀ i, v (f i) = k * w i) (hk : k*d < s + k) : Low v s (Wt.move (RingHom.id R) f 1 F) := by
  rw [as_sum F,map_sum]
  refine Low.sum fun a ha => ?_
  rw [move_mono]
  apply Low.mono_term
  rw [wt_move e,one_mul]
  have hw := Nat.mul_le_mul_left k (show wt w a + 1 ≤ d from h _ ha)
  rw [mul_add,mul_one] at hw;omega

lemma Low.const (c : R) {n} (h : 0 < n) : Low w n (C c) := by
  rw [←show monomial (0:ι →₀ ℕ) c = C c from rfl]
  exact .mono_term c (by rw [map_zero];exact h)

lemma Low.var (w : ι → ℕ) (i : ι) : Low w (w i + 1) (X i : MvPolynomial ι R) := by
  have e := (Lead.power_var (R:=R) w i 1).degree
  rwa [wt,Finsupp.weight_single,one_smul,pow_one] at e

namespace Sys

abbrev More (ι : Type u) := Option (ι ⊕ ι)
abbrev y (i : ι) : More ι := Option.some (.inl i)
abbrev z (i : ι) : More ι := Option.some (.inr i)
abbrev put : MvPolynomial ι R →+* MvPolynomial (More ι) R := move (RingHom.id _) y 1

variable {p : ℕ} [hp : Fact p.Prime] (φ : FrobeniusLift R p) (b : Sys R ι)

def deltaW (p : ℕ) (b : Sys R ι) : More ι → ℕ
  | none => 1
  | Option.some (.inl i) => (2*p+1)*b.w i
  | Option.some (.inr i) => (2*p+1)*(b.d i*b.w i)-2

lemma expand_pos (i) : 2 < (2*p+1)*(b.d i*b.w i) := by
  have h := Nat.mul_le_mul_left (2*p+1) (show 1 ≤ b.d i*b.w i from Nat.mul_pos (b.deg i) (b.pos i))
  have := hp.out.two_le
  omega

def deltaD (p : ℕ) (b : Sys R ι) : More ι → ℕ
  | none => p
  | Option.some (.inl i) => b.d i
  | Option.some (.inr _) => p

def deltaF : More ι → MvPolynomial (More ι) R
  | none => X none ^ p - C (p:R)
  | Option.some (.inl i) => put (b.f i) - X none * X (z i)
  | Option.some (.inr i) => X (z i) ^ p - put (φ.diff (b.f i))

lemma y_lead (i : ι) :
    Lead (deltaW p b) (single (y i) (b.d i)) (deltaF φ b (y i)) := by
  have l := (b.lead i).move (v:=deltaW p b) (f:=y) (k:=2*p+1) (fun _ => rfl)
    (RingHom.id R) (m:=1) (by omega) (by omega)
  rw [moved_single,one_mul] at l
  refine l.minus ?_
  refine ((Low.var (R:=R) (deltaW p b) none).mul (Low.var _ (z i))).mono ?_
  simp only [deltaW,y]
  rw [wt,Finsupp.weight_single,smul_eq_mul,deltaW,mul_left_comm (b.d i) (2*p+1)]
  have := b.expand_pos (p:=p) i
  omega

lemma z_lead [IsDomain R] (i : ι) :
    Lead (deltaW p b) (single (z i) p) (deltaF φ b (z i)) := by
  refine (Lead.power_var _ _ _).minus ?_
  refine (φ.low (b.lead i)).shift (f:=y) (k:=2*p+1) (fun _ => rfl) ?_
  rw [wt,Finsupp.weight_single,smul_eq_mul]
  change _ < p*((2*p+1)*(b.d i*b.w i)-2)+(2*p+1)
  rw [mul_left_comm (2*p+1) p,Nat.mul_sub,mul_comm p 2];omega

def next [IsDomain R] : Sys R (More ι) where
  w := deltaW p b
  d := deltaD p b
  pos := by
    rintro (_|⟨i|i⟩)
    · exact Nat.one_pos
    · exact Nat.mul_pos (Nat.succ_pos _) (b.pos i)
    exact Nat.sub_pos_of_lt (b.expand_pos i)
  deg := by
    rintro (_|⟨i|i⟩)
    · exact hp.out.pos
    · exact b.deg i
    exact hp.out.pos
  f := deltaF φ b
  lead := by
    rintro (_|⟨i|i⟩)
    · refine (Lead.power_var _ _ _).minus (Low.const _ ?_)
      change 0 < wt _ (single _ p)
      rw [wt,Finsupp.weight_single,smul_eq_mul]
      exact Nat.mul_pos hp.out.pos Nat.one_pos
    · exact y_lead φ b i
    exact z_lead φ b i

end Sys
end Serre.Wt
end
end

section
open Function MvPolynomial Finsupp Module
universe u
noncomputable section
namespace Serre.Wt.Sys
variable {R S ι κ : Type u} [CommRing R] [CommRing S]
  (b : Sys R ι) {d : Sys S κ}

lemma π_c (x : R) : b.π (C x) = algebraMap R b.Ring x := rfl
lemma sur : Surjective b.π := Ideal.Quotient.mk_surjective

lemma descends (f : MvPolynomial ι R →+* S) (h : ∀ i, f (b.f i) = 0) :
    b.relations ≤ RingHom.ker f := Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩;exact h i)
def induce (f : MvPolynomial ι R →+* S) (h : ∀ i, f (b.f i) = 0) : b.Ring →+* S :=
  Ideal.Quotient.lift _ f (fun _ ha => b.descends f h ha)
lemma induce_π (f : MvPolynomial ι R →+* S) (h : ∀ i, f (b.f i) = 0) (p) :
    b.induce f h (b.π p) = f p := rfl

lemma image_rel {J : Ideal S} {f : MvPolynomial ι R →+* S}
    (h : ∀ i, f (b.f i) ∈ J) {p} (e : b.π p = 0) : f p ∈ J :=
  (show b.relations ≤ J.comap f from Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩;exact h i))
    (Ideal.Quotient.eq_zero_iff_mem.mp e)

lemma hom_ext {f g : b.Ring →+* S} (hc : ∀ c, f (algebraMap R b.Ring c) = g (algebraMap R b.Ring c))
    (hx : ∀ i, f (b.x i) = g (b.x i)) : f = g := by
  have e : f.comp b.π = g.comp b.π := MvPolynomial.ringHom_ext hc hx
  apply RingHom.ext;intro x
  obtain ⟨y,rfl⟩ := b.sur x
  exact DFunLike.congr_fun e y

lemma scalar_torsion [IsDomain R] [Fintype ι] (c : R) (hc : c ≠ 0) :
    IsSMulRegular b.Ring c :=
  Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hc)

lemma reg_nat [IsDomain R] [Fintype ι] (p : ℕ) (hp : (p:R) ≠ 0) :
    IsSMulRegular b.Ring (p:b.Ring) := by
  intro x y e
  apply b.scalar_torsion (p:R) hp
  change (p:R) • x = (p:R) • y
  change (p:b.Ring) • x = (p:b.Ring) • y at e
  simpa only [Nat.cast_smul_eq_nsmul] using e

end Serre.Wt.Sys
end
end

section
open Function MvPolynomial Module
universe u
noncomputable section
namespace Serre.Wt.Sys
variable {R ι : Type u} [CommRing R] [IsDomain R]
  {p : ℕ} [hp : Fact p.Prime] (φ : FrobeniusLift R p) (b : Sys R ι)

abbrev root := (next φ b).x none
abbrev row : MvPolynomial ι R →+* (next φ b).Ring := (next φ b).π.comp put

lemma root_pow : root φ b ^ p = (p : (next φ b).Ring) := by
  have h := (next φ b).van none
  change (next φ b).π (X none ^ p - C (p:R)) = 0 at h
  rw [map_sub,map_pow,map_natCast,map_natCast] at h
  exact sub_eq_zero.mp h

lemma row_y (i) : row φ b (b.f i) = root φ b * (next φ b).x (z i) := by
  have h := (next φ b).van (y i)
  change (next φ b).π (put (b.f i) - X none * X (z i)) = 0 at h
  rw [map_sub,map_mul] at h
  exact sub_eq_zero.mp h

lemma row_z (i) : row φ b (φ.diff (b.f i)) = (next φ b).x (z i) ^ p := by
  have h := (next φ b).van (z i)
  change (next φ b).π (X (z i)^p - put (φ.diff (b.f i))) = 0 at h
  rw [map_sub,map_pow] at h
  exact (sub_eq_zero.mp h).symm

lemma row_raise (F : MvPolynomial ι R) :
    row φ b (φ.raise F) = row φ b F ^ p - p * row φ b (φ.diff F) := by
  have h := congrArg (row φ b) (φ.formula F)
  rw [map_sub,map_mul,map_pow,map_natCast,map_natCast] at h
  exact eq_sub_iff_add_eq.mpr (by rw [←h];abel)

lemma next_ok (i) : (row φ b).comp φ.raise (b.f i) = 0 := by
  rw [RingHom.comp_apply,row_raise,row_y,mul_pow,root_pow,row_z,sub_self]

def toNext : b.Ring →+* (next φ b).Ring :=
  b.induce ((row φ b).comp φ.raise) (b.next_ok φ)

lemma next_π (F : MvPolynomial ι R) :
    toNext φ b (b.π F) = row φ b F ^ p - p * row φ b (φ.diff F) := row_raise _ _ _

lemma next_c (x : R) : toNext φ b (algebraMap R b.Ring x) =
    algebraMap R (next φ b).Ring (φ.map x) := by
  change (next φ b).π (put (move φ.map id p (C x))) = _
  rw [move_c,put,move_c];rfl

lemma divides_next (a : b.Ring) (h : (p:b.Ring) ∣ a^p) :
    root φ b ∣ toNext φ b a := by
  obtain ⟨F,rfl⟩ := b.sur a
  obtain ⟨g,hg⟩ := h
  obtain ⟨G,rfl⟩ := b.sur g
  have eq : b.π (F^p-C (p:R)*G) = 0 := by
    rw [map_sub,map_pow,map_mul,map_natCast,map_natCast,hg,sub_self]
  have hq : root φ b ∣ row φ b (F^p-C (p:R)*G) :=
    Ideal.mem_span_singleton.mp (b.image_rel (f:=row φ b) (fun i =>
      Ideal.mem_span_singleton.mpr ⟨_,b.row_y φ i⟩) eq)
  rw [map_sub,map_pow,map_mul,map_natCast,map_natCast] at hq
  have hd : root φ b ∣ (p : (next φ b).Ring) :=
    (root_pow φ b) ▸ dvd_pow_self _ hp.out.ne_zero
  rw [next_π]
  exact dvd_sub ((dvd_sub_left (dvd_mul_of_dvd_left hd _)).mp hq) (dvd_mul_of_dvd_left hd _)

lemma root_step [Fintype ι] :
    ∃ (t : (next φ b).Ring), t^p = (p: (next φ b).Ring) ∧
      ∀ a : b.Ring, (p:b.Ring) ∣ a^p → t ∣ toNext φ b a :=
  ⟨_,root_pow φ b,divides_next φ b⟩

end Serre.Wt.Sys
end
end

section
open MvPolynomial Finsupp Module
universe u
noncomputable section
namespace Serre.Wt

structure Stage (R : Type u) [CommRing R] where
  idx : Type u
  finite : Fintype idx
  eqs : Sys R idx

instance Stage.instFinite {R : Type u} [CommRing R] (obj : Stage R) : Fintype obj.idx := obj.finite

namespace Stage
variable {R : Type u} [CommRing R] (b : Stage R)

abbrev Ring := b.eqs.Ring

def empty (R : Type u) [CommRing R] : Stage R :=
  ⟨PEmpty, inferInstance, ⟨fun _ => 1,fun _ => 1,fun _ => Nat.one_pos,fun _ => Nat.one_pos,
    PEmpty.elim,fun i => i.elim⟩⟩

def wtPlus (k : ℕ) : Option b.idx → ℕ
  | none => k
  | Option.some i => b.eqs.w i

abbrev includeX := move (RingHom.id R) (@some b.idx) 1

def lower (n : ℕ) (c : ℕ → MvPolynomial b.idx R) :=
  ∑ j ∈ Finset.range n, b.includeX (c j) * X none ^ j

lemma low_lower (n : ℕ) (c : ℕ → MvPolynomial b.idx R) :
    ∃ k, 0 < k ∧ Low (b.wtPlus k) (n*k) (b.lower n c) := by
  choose g hg using fun i => Low.exists b.eqs.w (c i)
  let k := (Finset.range n).sup g + 1
  refine ⟨k,Nat.succ_pos _,Low.sum fun i hi => ?_⟩
  have l : Low (b.wtPlus k) k (b.includeX (c i)) := by
    apply Low.mono ((hg i).move (v:=b.wtPlus k) (k:=1) (f:=some)
      (fun j => (one_mul (b.eqs.w j)).symm) (RingHom.id R) Nat.one_pos Nat.one_pos)
    simp only [one_mul]
    exact (Finset.le_sup (f:=g) hi).trans (Nat.le_succ _)
  refine (l.mul_right (Lead.power_var (b.wtPlus k) none i).degree).mono ?_
  rw [wt,weight_single,smul_eq_mul,show b.wtPlus k none = k from rfl,add_comm,←Nat.succ_mul]
  exact Nat.mul_le_mul_right k (Finset.mem_range.mp hi)

abbrev larger {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    {c : ℕ → MvPolynomial b.idx R} (h : Low (b.wtPlus k) (n*k) (b.lower n c)) : Stage R where
  idx := Option b.idx
  finite := inferInstance
  eqs := {
    w := b.wtPlus k
    d := fun i => i.elim n b.eqs.d
    pos := by rintro (_|i);exact hk;exact b.eqs.pos _
    deg := by rintro (_|i);exact hn;exact b.eqs.deg _
    f := fun i => i.elim (X none ^ n + b.lower n c) (fun j => b.includeX (b.eqs.f j))
    lead := by
      rintro (_|i)
      · apply (Lead.power_var (b.wtPlus k) none n).plus
        rw [wt,weight_single,smul_eq_mul]
        exact h
      · have l := (b.eqs.lead i).move (v:=b.wtPlus k) (k:=1) (f:=some)
          (fun j => (one_mul (b.eqs.w j)).symm) (RingHom.id R) Nat.one_pos Nat.one_pos
        rw [moved_single,one_mul] at l
        exact l
  }

lemma root (P : Polynomial b.Ring) (hp : P.Monic) (hn : 0 < P.natDegree) :
    ∃ (d : Stage R) (f : b.Ring →ₐ[R] d.Ring) (r : d.Ring),
      Polynomial.eval r (P.map f.toRingHom) = 0 := by
  choose c hc using fun i => b.eqs.sur (P.coeff i)
  obtain ⟨k,hk,h⟩ := b.low_lower P.natDegree c
  let d := b.larger hk hn h
  let g := b.eqs.induce (d.eqs.π.comp b.includeX) (fun i => d.eqs.van (some i))
  have hgc (x : R) : g (algebraMap R b.Ring x) = algebraMap R d.Ring x := by
    change d.eqs.π (b.includeX (C x)) = _
    rw [includeX,move_c];rfl
  let f : b.Ring →ₐ[R] d.Ring := { g with commutes' := hgc }
  refine ⟨d,f,d.eqs.x none,?_⟩
  rw [Polynomial.eval_map,Polynomial.eval₂_eq_sum_range,Finset.sum_range_succ,
    hp.coeff_natDegree,map_one,one_mul,add_comm]
  have he := d.eqs.van none
  change d.eqs.π (X none ^ P.natDegree + b.lower P.natDegree c) = 0 at he
  rw [map_add,map_pow,lower,map_sum] at he
  refine Eq.trans (congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)) he
  rw [map_mul,map_pow,←hc i];rfl

end Stage
end Serre.Wt
end
end

section
open Polynomial
universe u
noncomputable section
namespace Serre.Wt.Stage
variable {R : Type u} [CommRing R] [Nontrivial R] (b : Stage R)

lemma split (P : Polynomial b.Ring) (hp : P.Monic) :
    ∃ (d : Stage R) (f : b.Ring →ₐ[R] d.Ring), (P.map f.toRingHom).Splits := by
  suffices ∀ n (b : Stage R) (P : Polynomial b.Ring), P.Monic → P.natDegree = n →
      ∃ (d : Stage R) (f : b.Ring →ₐ[R] d.Ring), (P.map f.toRingHom).Splits from
    this _ _ _ hp rfl
  intro n
  induction n with
  | zero =>
    intro b P _ e
    exact ⟨_,AlgHom.id R b.Ring,(Splits.of_natDegree_eq_zero e).map _⟩
  | succ n ih =>
    intro b P hp e
    obtain ⟨d,f,r,hr⟩ := b.root P hp (by omega)
    obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr (show IsRoot (P.map f.toRingHom) r from hr)
    have hmon := hp.map f.toRingHom
    rw [hQ] at hmon
    have hq := (monic_X_sub_C r).of_mul_monic_left hmon
    have hdeg := hp.natDegree_map f.toRingHom
    rw [hQ,(monic_X_sub_C r).natDegree_mul hq,natDegree_X_sub_C] at hdeg
    obtain ⟨l,g,hg⟩ := ih d Q hq (by omega)
    refine ⟨l,g.comp f,?_⟩
    change (P.map (g.toRingHom.comp f.toRingHom)).Splits
    rw [←Polynomial.map_map,hQ,Polynomial.map_mul]
    exact ((Splits.X_sub_C r).map _).mul hg

lemma split_set (s : Finset (Polynomial R)) (h : ∀ P ∈ s, P.Monic) :
    ∃ (d : Stage R), ∀ P ∈ s, (P.map (algebraMap R d.Ring)).Splits := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨empty _,by simp⟩
  | @insert P s hp ih =>
    obtain ⟨d,hd⟩ := ih fun Q hq => h Q (Finset.mem_insert_of_mem hq)
    obtain ⟨l,g,hg⟩ := d.split _ ((h P (Finset.mem_insert_self _ _)).map (algebraMap R d.Ring))
    have e : g.toRingHom.comp (algebraMap R d.Ring) = algebraMap R l.Ring :=
      RingHom.ext g.commutes
    refine ⟨l,fun Q hq => ?_⟩
    rw [←e,←Polynomial.map_map]
    rcases Finset.mem_insert.mp hq with rfl|hq
    · exact hg
    · exact (hd Q hq).map _

lemma roots {ι : Type u} [Finite ι] (a : ι → b.Ring) (p : ℕ) (hp : p ≠ 0) :
    ∃ (d : Stage R) (f : b.Ring →ₐ[R] d.Ring) (r : ι → d.Ring), ∀ i, r i ^ p = f (a i) := by
  classical
  letI := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ∃ (d : Stage R) (f : b.Ring →ₐ[R] d.Ring),
      ∀ i ∈ s, ∃ r : d.Ring, r ^ p = f (a i) by
    obtain ⟨d,f,h⟩ := this Finset.univ
    choose r hr using fun i => h i (Finset.mem_univ _)
    exact ⟨d,f,r,hr⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨_,AlgHom.id R b.Ring,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨d,f,hf⟩ := ih
    obtain ⟨l,g,r,hr⟩ := d.root _ (monic_X_pow_sub_C (f (a i)) hp)
      (by rw [natDegree_X_pow_sub_C];omega)
    refine ⟨l,g.comp f,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rw [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,eval_sub,
        eval_pow,eval_X,eval_C] at hr
      exact ⟨_,sub_eq_zero.mp hr⟩
    obtain ⟨x,hx⟩ := hf j hj
    exact ⟨g x,by rw [←map_pow,hx];rfl⟩

end Serre.Wt.Stage
end
end

section
open Function MvPolynomial Module
universe u
noncomputable section
namespace Serre.Wt.Sys
variable {R ι : Type u} [CommRing R] (b : Sys R ι)

abbrev up : MvPolynomial ι R →+* MvPolynomial ι (PowerSeries R) := move PowerSeries.C id 1
abbrev down : MvPolynomial ι (PowerSeries R) →+* MvPolynomial ι R := move PowerSeries.constantCoeff id 1

lemma down_up (F : MvPolynomial ι R) : down (up F) = F := by
  have e : (down (R:=R) (ι:=ι)).comp up = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply,up,move_c,down,PowerSeries.constantCoeff_C,RingHom.id_apply]
    intro i
    simp only [RingHom.comp_apply,up,move_x,down,pow_one,id_eq,RingHom.id_apply]
  exact DFunLike.congr_fun e F

def deform (j : ι) [DecidableEq ι] : Sys (PowerSeries R) ι where
  w := b.w
  d := b.d
  pos := b.pos
  deg := b.deg
  f := fun i => up (b.f i) + C (if j = i then ((PowerSeries.X : (PowerSeries R))) else 0)
  lead := by
    intro i
    have l := (b.lead i).move (f:=id) (k:=1) (v:=b.w) (fun _ => (one_mul _).symm)
      PowerSeries.C Nat.one_pos Nat.one_pos
    rw [moved_single,id_eq,one_mul] at l
    refine l.plus (Low.const _ ?_)
    rw [wt,Finsupp.weight_single,smul_eq_mul]
    exact Nat.mul_pos (b.deg _) (b.pos _)

variable (j : ι) [DecidableEq ι]
lemma down_van (i) : b.π.comp down ((b.deform j).f i) = 0 := by
  change b.π (down (up (b.f i) + C (if j = i then ((PowerSeries.X : (PowerSeries R))) else 0))) = 0
  rw [map_add,down_up]
  simp [down,move_c,apply_ite PowerSeries.constantCoeff,b.van]

def reduce : (b.deform j).Ring →+* b.Ring :=
  (b.deform j).induce (b.π.comp down) (b.down_van j)

lemma reduce_c (c : (PowerSeries R)) : b.reduce j (algebraMap (PowerSeries R) (b.deform j).Ring c) =
    algebraMap R b.Ring (PowerSeries.constantCoeff c) := by
  change b.π (down (C c)) = _
  rw [down,move_c];rfl
lemma reduce_x (i) : b.reduce j ((b.deform j).x i) = b.x i := by
  change b.π (down (X i)) = _
  rw [down,move_x,pow_one];rfl

lemma reduce_sur : Surjective (b.reduce j) := by
  intro x
  obtain ⟨F,rfl⟩ := b.sur x
  refine ⟨(b.deform j).π (up F),?_⟩
  change b.π (down _) = _
  rw [down_up]

abbrev τ := algebraMap (PowerSeries R) (b.deform j).Ring ((PowerSeries.X : (PowerSeries R)))

lemma down_ker {D : Type u} [CommRing D] (q : MvPolynomial ι (PowerSeries R) →+* D)
    (hz : q (C ((PowerSeries.X : (PowerSeries R)))) = 0) : q = (q.comp up).comp down := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply,down,move_c,up]
    have hd : ((PowerSeries.X : (PowerSeries R))) ∣ c - PowerSeries.C (PowerSeries.constantCoeff c) := by
      rw [PowerSeries.X_dvd_iff,map_sub,PowerSeries.constantCoeff_C,sub_self]
    obtain ⟨a,ha⟩ := hd
    rw [←sub_eq_zero,←map_sub,←map_sub,ha,map_mul,map_mul,hz,zero_mul]
  intro i
  simp only [RingHom.comp_apply,down,move_x,up,pow_one,id_eq]

lemma reduce_ker {x} (h : b.reduce j x = 0) : b.τ j ∣ x := by
  let d := b.deform j
  let J := Ideal.span ({b.τ j} : Set d.Ring)
  let q := Ideal.Quotient.mk J
  have hz : q (d.π (C ((PowerSeries.X : (PowerSeries R))))) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have he := down_ker (R:=R) (ι:=ι) (D:=d.Ring ⧸ J) (q.comp d.π) hz
  obtain ⟨F,rfl⟩ := d.sur x
  have hl : ∀ i, (d.π.comp up) (b.f i) ∈ J := by
    intro i
    have eq := d.van i
    change d.π (up (b.f i) + C (if j = i then ((PowerSeries.X : (PowerSeries R))) else 0)) = 0 at eq
    rw [map_add,add_eq_zero_iff_eq_neg] at eq
    rw [RingHom.comp_apply,eq]
    apply J.neg_mem
    split
    · exact Ideal.subset_span rfl
    rw [map_zero,map_zero];exact J.zero_mem
  rw [←Ideal.mem_span_singleton,←Ideal.Quotient.eq_zero_iff_mem]
  exact (DFunLike.congr_fun he F).trans (Ideal.Quotient.eq_zero_iff_mem.mpr (b.image_rel hl
    (show b.π (down F) = 0 from h)))

end Serre.Wt.Sys
end
end

section
open Function Module
universe u
noncomputable section
namespace Serre.Wt
variable {R ι : Type u} [CommRing R] [IsDomain R]
  {p : ℕ} [hp : Fact p.Prime] (φ : FrobeniusLift R p)

lemma Sys.deroot (b : Sys R ι) [DecidableEq ι] :
    ((b.next φ).deform none).x none ^ p = (p:((b.next φ).deform none).Ring) -
      (b.next φ).τ none := by
  let d := (b.next φ).deform none
  have he := d.van none
  change d.π (up (MvPolynomial.X none ^ p - MvPolynomial.C (p:R)) +
    MvPolynomial.C (if (none : More ι) = none then (PowerSeries.X : PowerSeries R) else 0)) = 0 at he
  rw [ite_eq_left rfl,up,map_sub,map_pow,move_x,pow_one,id_eq,map_natCast,map_natCast,
    map_add,map_sub,map_pow,map_natCast] at he
  change d.π (MvPolynomial.X none)^p = p - d.π (MvPolynomial.C PowerSeries.X)
  exact sub_eq_zero.mp (by rw [sub_sub_eq_add_sub,add_sub_right_comm];exact he)

structure State (R ι : Type u) [CommRing R] where
  b : Stage R
  val : ι → b.Ring

abbrev State.Ring (s : State R ι) := s.b.Ring

structure Step (s : State R ι) where
  out : State R ι
  tr : s.Ring →+* out.Ring
  coeff : ∀ c, tr (algebraMap R s.Ring c) = algebraMap R out.Ring (φ.map c)
  compat : ∀ i, out.val i ^ p = tr (s.val i)
  B : Stage (PowerSeries R)
  red : B.Ring →+* out.Ring
  onto : Surjective red
  red_c : ∀ c, red (algebraMap (PowerSeries R) B.Ring c) =
    algebraMap R out.Ring (PowerSeries.constantCoeff c)
  ker : ∀ x, red x = 0 → algebraMap (PowerSeries R) B.Ring PowerSeries.X ∣ x
  π : B.Ring
  pow : π ^ p = (p:B.Ring) - algebraMap (PowerSeries R) B.Ring PowerSeries.X
  divides : ∀ a, (p:s.Ring) ∣ a^p → red π ∣ tr a

lemma step_aux [Finite ι] (s : State R ι) : Nonempty (Step φ s) := by
  classical
  obtain ⟨b,f,r,hr⟩ := s.b.roots s.val p hp.out.ne_zero
  let d : Stage R := ⟨_,inferInstance, b.eqs.next φ⟩
  let g := b.eqs.toNext φ
  refine ⟨⟨⟨d,fun i => g (r i)⟩,g.comp f.toRingHom,?_,?_,
    ⟨_,inferInstance,(b.eqs.next φ).deform none⟩,(b.eqs.next φ).reduce none,
    (b.eqs.next φ).reduce_sur none,(b.eqs.next φ).reduce_c none,
    fun _ => (b.eqs.next φ).reduce_ker none,_,b.eqs.deroot φ,?_⟩⟩
  · intro c
    change g (f (algebraMap R s.Ring c)) = _
    rw [f.commutes]
    exact b.eqs.next_c φ c
  · intro i
    change g (r i) ^ p = g (f (s.val i))
    rw [←map_pow,hr]
  intro a ha
  rw [(b.eqs.next φ).reduce_x]
  apply b.eqs.divides_next φ
  have hm := map_dvd f.toRingHom ha
  rw [map_pow,map_natCast] at hm
  exact hm

def step [Finite ι] (s : State R ι) : Step φ s := (step_aux φ s).some

end Serre.Wt
end
end

section
open Filter
universe u
noncomputable section
namespace Serre.Wt
variable {R ι : Type u} [CommRing R] [IsDomain R] [Finite ι]
  {p : ℕ} [hp : Fact p.Prime]

structure Ladder (R ι : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] where
  φ : FrobeniusLift R p
  s : State R ι

lemma map_p_sub {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) (x y : A) (p : ℕ)
    (h : x^p = (p:A) - y) (e : f y = 0) : f x ^ p = (p:B) := by
  rw [←map_pow,h,map_sub,map_natCast,e,sub_zero]

lemma Step.root_pow {φ : FrobeniusLift R p} {s : State R ι} (e : Step φ s) :
    e.red e.π ^ p = (p:e.out.Ring) := by
  have h := e.red_c PowerSeries.X
  rw [PowerSeries.constantCoeff_X,map_zero] at h
  exact map_p_sub e.red _ _ p e.pow h

namespace Ladder
variable (L : Ladder R ι p)

def atN : ℕ → State R ι
  | 0 => L.s
  | n+1 => (step L.φ (atN n)).out

abbrev A (n) := (L.atN n).Ring
abbrev aux (n) := step L.φ (L.atN n)
abbrev B (n) := (L.aux n).B.Ring
abbrev tr (n) : L.A n →+* L.A (n+1) := (L.aux n).tr
abbrev π (n) := (L.aux n).π
abbrev red (n) : L.B n →+* L.A (n+1) := (L.aux n).red
abbrev r (n) := L.red n (L.π n)

lemma coeff (n) (c : R) :
    L.tr n (algebraMap R (L.A n) c) = algebraMap R (L.A (n+1)) (L.φ.map c) :=
  (L.aux n).coeff c
lemma compat (n i) : (L.atN (n+1)).val i ^ p = L.tr n ((L.atN n).val i) := (L.aux n).compat i
lemma root_pow (n) : L.r n ^ p = (p : L.A (n+1)) := (L.aux n).root_pow
lemma divides (n) (x : L.A n) (h : (p:L.A n) ∣ x ^ p) : L.r n ∣ L.tr n x :=
  (L.aux n).divides x h
lemma regular (n) : IsSMulRegular (L.A n) (p:L.A n) :=
  (L.atN n).b.eqs.reg_nat p L.φ.nz

abbrev Seq := ∀ n, L.A n
def Compatible (x : L.Seq) := ∀ᶠ n in atTop, L.tr n (x n) = x (n+1)

lemma step_div {x : L.Seq} (hx : L.Compatible x) {m : ℕ}
    (hm : ∀ᶠ n in atTop, (p:L.A n)^m ∣ x n ^ p) :
    ∀ᶠ n in atTop, ∃ s : L.A n, s ^ p = (p:L.A n) ∧ s ^ m ∣ x n := by
  induction m with
  | zero =>
    filter_upwards [eventually_ge_atTop 1] with n hn
    cases n with
    | zero => omega
    | succ i => exact ⟨_,L.root_pow i,by rw [pow_zero];exact one_dvd _⟩
  | succ m ih =>
    obtain ⟨i,hi⟩ := eventually_atTop.1 (hx.and (hm.and (ih
      (hm.mono fun n h => dvd_trans (pow_dvd_pow _ (Nat.le_succ m)) h))))
    filter_upwards [eventually_ge_atTop (i+1)] with n hn
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨he,⟨z,hz⟩,s,hs,y,hy⟩ := hi n (by omega)
      rw [hy,mul_pow,pow_right_comm,hs,pow_succ] at hz
      have hreg : IsSMulRegular (L.A n) ((p:L.A n)^m) := (L.regular n).pow m
      have hd : (p:L.A n) ∣ y ^ p := ⟨z,hreg (by change (p:L.A n)^m * y^p = _ * (p*z);rwa [←mul_assoc])⟩
      refine ⟨_,L.root_pow n,?_⟩
      rw [pow_succ,←he,hy,map_mul,map_pow]
      exact mul_dvd_mul (pow_dvd_pow_of_dvd (L.divides n s (dvd_of_eq hs.symm)) _) (L.divides n y hd)

lemma div_p {x : L.Seq} (hx : L.Compatible x)
    (hm : ∀ m : ℕ, ∀ᶠ n in atTop, (p:L.A n)^m ∣ x n ^ p) (k : ℕ) :
    ∀ᶠ n in atTop, (p:L.A n)^k ∣ x n := by
  filter_upwards [L.step_div hx (hm (p*k))] with n hn
  obtain ⟨s,hs,h⟩ := hn
  rwa [pow_mul,hs] at h

lemma kill {x : L.Seq} (hx : L.Compatible x) {d : ℕ}
    (hd : ∀ᶠ n in atTop, x n ^ d = 0) (k : ℕ) :
    ∀ᶠ n in atTop, (p:L.A n)^k ∣ x n := by
  have he : ∀ᶠ n in atTop, x n ^ (p ^ d) = 0 :=
    hd.mono fun n h => pow_eq_zero_of_le (Nat.lt_pow_self hp.out.one_lt).le h
  clear hd
  induction d generalizing x k with
  | zero =>
    filter_upwards [he] with n hn
    rw [pow_zero,pow_one] at hn
    rw [hn];exact dvd_zero _
  | succ d ih =>
    apply L.div_p hx
    intro m
    apply ih (x:=fun n => x n ^ p) _ m _
    · exact hx.mono fun n h => by rw [map_pow,h]
    exact he.mono fun n h => by rw [←pow_mul,←pow_succ'];exact h

end Ladder
end Serre.Wt
end
end

section
open Function Module
universe u
noncomputable section
namespace Serre
variable {R α M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  {I J : Ideal R} {l : α → ℕ}

abbrev times (J : Ideal R) (M : Type u) [AddCommGroup M] [Module R M] : Submodule R M :=
  J • (⊤ : Submodule R M)

def Fades (I : Ideal R) (l : α → ℕ) (x : α → R) :=
  ∀ n : ℕ, ∃ k : ℕ, ∀ a, k ≤ l a → x a ∈ I ^ n

structure Model (I : Ideal R) (M : Type u) [AddCommGroup M] [Module R M] where
  idx : Type u
  level : idx → ℕ
  q : (idx → R) →ₗ[R] M
  sur : Surjective q
  ker : ∀ x, q x = 0 ↔ Fades I level x

namespace Model
variable {ι : Type*}
lemma test {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (f : M →ₗ[R] N) {x} (h : x ∈ J • (⊤ : Submodule R M)) :
    f x ∈ J • (⊤ : Submodule R N) := by
  have e : f x ∈ Submodule.map f (J • (⊤ : Submodule R M)) := ⟨x,h,rfl⟩
  rw [Submodule.map_smul''] at e
  exact Submodule.smul_mono le_rfl le_top e

lemma eval {x : ι → R} (h : x ∈ J • (⊤ : Submodule R (ι → R))) (i : ι) : x i ∈ J := by
  have h' := test (LinearMap.proj (R:=R) (φ:=fun _ : ι => R) i) h
  rw [Ideal.smul_eq_mul,Ideal.mul_top] at h'
  exact h'

lemma coords [IsNoetherianRing R] {x : ι → R} (h : ∀ i, x i ∈ J) :
    x ∈ J • (⊤ : Submodule R (ι → R)) := by
  obtain ⟨n,g,hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian J)
  choose c hc using fun i => Ideal.mem_span_range_iff_exists_fun.mp
    (show x i ∈ Ideal.span (Set.range g) from show x i ∈ Submodule.span R (Set.range g) by rw [hg];exact h i)
  have e : x = ∑ j, g j • (fun i => c i j) := by
    ext i;rw [Finset.sum_apply]
    exact (hc i).symm.trans (Finset.sum_congr rfl (fun _ _ => mul_comm _ _))
  rw [e]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem_smul
    (hg ▸ (Submodule.subset_span ⟨j,rfl⟩ : g j ∈ Submodule.span R (Set.range g))) Submodule.mem_top

variable [Fintype ι]

def form (f : ι → R) : (ι → R) →ₗ[R] R :=
  ∑ i, f i • LinearMap.proj i
lemma form_eq (f x : ι → R) : form f x = ∑ i, f i * x i := by
  simp only [form,LinearMap.sum_apply];rfl

lemma adjust [IsNoetherianRing R] (f : ι → R) (x : α → ι → R)
    (h : Fades I l fun a => form f (x a)) :
    ∃ y : α → ι → R, (∀ a, form f (y a) = 0) ∧ ∀ i, Fades I l fun a => x a i - y a i := by
  classical
  let L := form f
  obtain ⟨c,hc⟩ := I.exists_pow_inf_eq_pow_smul (LinearMap.range L)
  let good := fun (a : α) (n : ℕ) => ∃ z : ι → R, L z = L (x a) ∧ ∀ i, z i ∈ I^n
  have hg (n : ℕ) : ∃ k : ℕ, ∀ a, k ≤ l a → good a n := by
    obtain ⟨k,hk⟩ := h (n+c)
    refine ⟨k,fun a ha => ?_⟩
    have hh : L (x a) ∈ I^(n+c) • (⊤ : Ideal R) ⊓ LinearMap.range L :=
      ⟨by rw [Ideal.smul_eq_mul,Ideal.mul_top];exact hk a ha,⟨_,rfl⟩⟩
    rw [hc (n+c) (by omega),Nat.add_sub_cancel] at hh
    have hm : L (x a) ∈ Submodule.map L (I^n • (⊤ : Submodule R (ι → R))) := by
      rw [Submodule.map_smul'',Submodule.map_top]
      exact Submodule.smul_mono le_rfl inf_le_right hh
    obtain ⟨z,hz,he⟩ := hm
    exact ⟨z,he,eval hz⟩
  let N := fun a => Nat.findGreatest (good a) (l a)
  choose z hz hi using fun a => (show good a (N a) from Nat.findGreatest_spec
    (Nat.zero_le _) (show good a 0 from ⟨x a,rfl,fun i => by rw [pow_zero,Ideal.one_eq_top];trivial⟩))
  refine ⟨fun a => x a - z a,fun a => by change L _ = _;rw [map_sub,hz,sub_self],fun i n => ?_⟩
  obtain ⟨k,hk⟩ := hg n
  refine ⟨max k n,fun a ha => ?_⟩
  change x a i - (x a i - z a i) ∈ _
  rw [sub_sub_cancel]
  exact Ideal.pow_le_pow_right (Nat.le_findGreatest (le_of_max_le_right ha)
    (hk a (le_of_max_le_left ha))) (hi a i)

end Model
end Serre
end
end

section
open Function Module
universe u
noncomputable section
namespace Serre.Model
variable {R M : Type u} [CommRing R] [IsNoetherianRing R]
  [AddCommGroup M] [Module R M] {I : Ideal R} (b : Model I M)

include b
lemma flat : Module.Flat R M := by
  rw [Module.Flat.iff_forall_isTrivialRelation]
  intro l f x hx
  choose t ht using fun i => b.sur (x i)
  have hf : Fades I b.level (fun a => form f (fun i => t i a)) := by
    have he : (fun a => form f (fun i => t i a)) = ∑ i, f i • t i := by
      funext a;rw [form_eq,Finset.sum_apply];rfl
    rw [←b.ker,he,map_sum];simpa only [map_smul,ht] using hx
  obtain ⟨y,hy,hg⟩ := adjust f (fun a i => t i a) hf
  obtain ⟨n,s,hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (LinearMap.ker (form f)))
  choose c hc using fun a => (Submodule.mem_span_range_iff_exists_fun R).mp
    (show y a ∈ Submodule.span R (Set.range s) by rw [hs];exact hy a)
  refine ⟨n,fun i j => s j i,fun j => b.q (fun a => c a j),fun i => ?_,fun j => ?_⟩
  · have he : b.q (t i - fun a => y a i) = 0 := (b.ker _).mpr (hg i)
    rw [map_sub,ht,sub_eq_zero] at he
    have eq : (fun a => y a i) = ∑ j, s j i • (fun a => c a j) := by
      funext a
      rw [←hc a,Finset.sum_apply,Finset.sum_apply]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [he,eq,map_sum];simp only [map_smul]
  rw [←form_eq,←LinearMap.mem_ker,←hs]
  exact Submodule.subset_span ⟨j,rfl⟩

lemma small (x : b.idx → R) (n : ℕ) : b.q x ∈ times (I^n) M ↔
    ∃ k : ℕ, ∀ a, k ≤ b.level a → x a ∈ I ^ n := by
  classical
  constructor
  · intro hx
    have he : b.q x ∈ Submodule.map b.q (I^n • (⊤ : Submodule R (b.idx → R))) := by
      rw [Submodule.map_smul'',Submodule.map_top,LinearMap.range_eq_top.mpr b.sur]
      exact hx
    obtain ⟨z,hz,h⟩ := he
    obtain ⟨k,hk⟩ := (b.ker (x-z)).mp (by rw [map_sub,h,sub_self]) n
    refine ⟨k,fun a ha => ?_⟩
    have h' : x a - z a ∈ I^n := hk a ha
    exact (Submodule.sub_mem_iff_left _ (eval hz a)).mp h'
  rintro ⟨k,hk⟩
  let z := fun a => if k ≤ b.level a then x a else 0
  have hz : b.q x = b.q z := by
    rw [←sub_eq_zero,←map_sub,b.ker]
    exact fun m => ⟨k,fun a ha => by simp [z,ha]⟩
  rw [hz]
  refine test b.q (coords fun a => ?_)
  unfold z;split
  · exact hk a ‹_›
  exact Ideal.zero_mem _

end Serre.Model
end
end

section
open Function Module
universe u
noncomputable section
namespace Serre
variable {R α M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  {I : Ideal R} {l : α → ℕ}

lemma finite_bounds {ι : Type*} {s : Finset ι} {p : ι → α → Prop}
    (h : ∀ i ∈ s, ∃ k, ∀ a, k ≤ l a → p i a) :
    ∃ k, ∀ a, k ≤ l a → ∀ i ∈ s, p i a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨m,hm⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨n,hn⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine ⟨max m n,fun a ha j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hm a (le_of_max_le_left ha)
    exact hn a (le_of_max_le_right ha) _ hj

lemma Model.complete [IsNoetherianRing R] (b : Model I M) : IsAdicComplete I M := by
  classical
  refine { haus' := ?_,prec' := ?_ }
  ·
    intro x hx
    obtain ⟨y,rfl⟩ := b.sur x
    exact (b.ker _).mpr fun n => (b.small y n).mp (SModEq.zero.mp (hx n))
  intro f hf
  choose t ht using fun n => b.sur (f n)
  let good := fun a n => ∀ m ≤ n, t m a - t n a ∈ I^m
  have ready (n : ℕ) : ∃ k, ∀ a, k ≤ b.level a → good a n := by
    obtain ⟨k,hk⟩ := finite_bounds (l:=b.level) (s:=Finset.range (n+1))
      (p:=fun m a => t m a - t n a ∈ I^m) (fun m hm => (b.small (t m - t n) m).mp
        (by rw [map_sub,ht,ht];exact SModEq.sub_mem.mp (hf (Nat.le_of_lt_succ (Finset.mem_range.mp hm)))))
    exact ⟨k,fun a ha m hm => hk a ha m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))⟩
  let N := fun a => Nat.findGreatest (good a) (b.level a)
  have valid (a) : good a (N a) :=
    Nat.findGreatest_spec (Nat.zero_le _) (show good a 0 from fun m hm =>
      by rw [Nat.eq_zero_of_le_zero hm,sub_self];exact Ideal.zero_mem _)
  refine ⟨b.q (fun a => t (N a) a),fun n => SModEq.sub_mem.mpr ?_⟩
  rw [←ht n,←map_sub]
  apply (b.small _ n).mpr
  obtain ⟨k,hk⟩ := ready n
  exact ⟨max k n,fun a ha => valid a n
    (Nat.le_findGreatest (le_of_max_le_right ha) (hk a (le_of_max_le_left ha)))⟩

end Serre
end
end

section
open Module Function IsLocalRing
universe u
noncomputable section
namespace Serre

abbrev Ix := ULift.{u} ℕ
variable {R : Type u} [CommRing R] (I : Ideal R)
  (B : Ix.{u} → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]

lemma times_mul {A : Type*} [CommRing A] [Algebra R A] {x : A}
    (hx : x ∈ I • (⊤ : Submodule R A)) (a : A) : a*x ∈ I • (⊤ : Submodule R A) :=
  Model.test (LinearMap.mul R A a) hx

lemma times_ideal {A : Type*} [CommRing A] [Algebra R A] {x : A} :
    x ∈ I • (⊤ : Submodule R A) ↔ x ∈ I.map (algebraMap R A) := by
  constructor
  · intro h
    refine Submodule.smul_induction_on h ?_ ?_
    · intro a ha y _
      rw [Algebra.smul_def]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ha)
    exact fun _ _ h g => Ideal.add_mem _ h g
  rw [Ideal.map]
  intro h
  refine Submodule.span_induction (p:=fun y _ => y ∈ I • (⊤ : Submodule R A)) ?_ (Submodule.zero_mem _)
    (fun _ _ _ _ hy hz => Submodule.add_mem _ hy hz) (fun a _ _ hy => times_mul I hy a) h
  rintro _ ⟨a,ha,rfl⟩
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem_smul ha Submodule.mem_top

namespace Hull

def gone : Ideal (∀ i, B i) :=
  { carrier := {x | ∀ n : ℕ, ∃ k : ℕ, ∀ i : Ix, k ≤ i.down → x i ∈ times (I^n) (B i)}
    zero_mem' := fun _ => ⟨0,fun _ _ => Submodule.zero_mem _⟩, add_mem' := fun {x y} h g n => by
      obtain ⟨k,hk⟩ := h n
      obtain ⟨l,hl⟩ := g n
      exact ⟨max k l,fun i hi => Submodule.add_mem _ (hk i (le_of_max_le_left hi))
        (hl i (le_of_max_le_right hi))⟩
    smul_mem' := fun a _ h n => by
      obtain ⟨k,hk⟩ := h n
      exact ⟨k,fun i hi => times_mul _ (hk i hi) (a i)⟩ }

abbrev H := (∀ i, B i) ⧸ gone I B
abbrev q : (∀ i, B i) →+* H I B := Ideal.Quotient.mk _
lemma sur : Surjective (q I B) := Ideal.Quotient.mk_surjective

lemma zero {x} : q I B x = 0 ↔ ∀ n : ℕ, ∃ k : ℕ,
    ∀ i : Ix, k ≤ i.down → x i ∈ times (I^n) (B i) := Ideal.Quotient.eq_zero_iff_mem

lemma tail {x} (h : ∃ k : ℕ, ∀ i : Ix, k ≤ i.down → x i = (0:B i)) : q I B x = 0 := by
  obtain ⟨k,hk⟩ := h
  exact (zero I B).mpr fun n => ⟨k,fun i hi => by rw [hk i hi];exact Submodule.zero_mem _⟩

variable [IsNoetherianRing R] [Nontrivial R] [∀ i, Module.Free R (B i)] [∀ i, Module.Finite R (B i)]

def base (i) := (finBasis R (B i)).equivFun

def model : Model I (H I B) where
  idx := Σ i, Fin (finrank R (B i))
  level := fun z => z.1.down
  q := ((Ideal.Quotient.mkₐ R (gone I B)).toLinearMap).comp
    (((LinearEquiv.piCurry R (fun (i : Ix) (_ : Fin (finrank R (B i))) => R)).trans
      (LinearEquiv.piCongrRight (fun i => (base (R:=R) B i).symm))).toLinearMap)
  sur := (sur I B).comp ((LinearEquiv.piCurry R
    (fun (i : Ix) (_ : Fin (finrank R (B i))) => R)).trans
      (LinearEquiv.piCongrRight (fun i => (base (R:=R) B i).symm))).surjective
  ker := by
    intro x
    change q I B (fun i => (base (R:=R) B i).symm (fun j => x ⟨i,j⟩)) = 0 ↔ _
    rw [zero]
    constructor
    · intro h n
      obtain ⟨k,hk⟩ := h n
      refine ⟨k,fun ⟨i,j⟩ ha => ?_⟩
      have he := Model.test (base (R:=R) B i).toLinearMap (hk i ha)
      rw [LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply] at he
      exact Model.eval he j
    intro h n
    obtain ⟨k,hk⟩ := h n
    exact ⟨k,fun i hi => Model.test (base (R:=R) B i).symm.toLinearMap
      (Model.coords fun j => hk ⟨i,j⟩ hi)⟩

end Hull
end Serre
end
end

section
open Function Module
universe u
noncomputable section
namespace Serre
def moduleAction {S R E : Type u} [Ring S] [CommRing R] [AddCommGroup E] [Module R E]
    [Module S E] [SMulCommClass R S E] : S →+* Module.End R E where
  toFun a := {
    toFun := (a • ·)
    map_add' := smul_add a
    map_smul' := fun r x => smul_comm r a x |>.symm }
  map_one' := LinearMap.ext (one_smul _)
  map_mul' a b := LinearMap.ext (mul_smul a b)
  map_zero' := LinearMap.ext (zero_smul _)
  map_add' a b := LinearMap.ext (add_smul a b)

def quotientAction {S R E : Type u} [Ring S] [CommRing R] [AddCommGroup E] [Module R E]
    (N : Submodule R E) (f : S →+* Module.End R E) (h : ∀ a x, x ∈ N → f a x ∈ N) :
    S →+* Module.End R (E ⧸ N) where
  toFun a := N.mapQ N (f a) (h a)
  map_one' := by
    apply LinearMap.ext;intro z
    obtain ⟨x,rfl⟩ := N.mkQ_surjective z
    change N.mkQ (f 1 x) = N.mkQ x
    rw [map_one];rfl
  map_mul' a b := by
    apply LinearMap.ext;intro z
    obtain ⟨x,rfl⟩ := N.mkQ_surjective z
    change N.mkQ (f (a*b) x) = N.mkQ (f a (f b x))
    rw [map_mul];rfl
  map_zero' := by
    apply LinearMap.ext;intro z
    obtain ⟨x,rfl⟩ := N.mkQ_surjective z
    change N.mkQ (f 0 x) = 0
    rw [map_zero,LinearMap.zero_apply,map_zero]
  map_add' a b := by
    apply LinearMap.ext;intro z
    obtain ⟨x,rfl⟩ := N.mkQ_surjective z
    change N.mkQ (f (a+b) x) = N.mkQ (f a x) + N.mkQ (f b x)
    rw [map_add,LinearMap.add_apply,map_add]

namespace Hull
open Amp
variable {R : Type u} [CommRing R] (I : Ideal R)
  (B : Ix.{u} → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]

abbrev D (R : Type u) [CommRing R] := Big R Ix.{u}
def null : Submodule R (Space R B) :=
  { carrier := {x | ∀ n : ℕ, ∃ k : ℕ, ∀ i : Ix, k ≤ i.down → ∀ y, x i y ∈ times (I^n) (B i)}
    zero_mem' := fun _ => ⟨0,fun _ _ _ => Submodule.zero_mem _⟩, add_mem' := fun {x y} h g n => by
      obtain ⟨k,hk⟩ := h n
      obtain ⟨l,hl⟩ := g n
      exact ⟨max k l,fun i hi a => Submodule.add_mem _ (hk i (le_of_max_le_left hi) a)
        (hl i (le_of_max_le_right hi) a)⟩
    smul_mem' := fun d _ h n => by
      obtain ⟨k,hk⟩ := h n
      exact ⟨k,fun i hi y => Submodule.smul_mem _ d (hk i hi y)⟩ }

abbrev W := Space R B ⧸ null I B
abbrev wr : Space R B →ₗ[R] W I B := (null I B).mkQ
def matrix : D R →+* Module.End R (W I B) :=
  quotientAction (null I B) (moduleAction (S:=D R)) (by
    intro d x hx n
    obtain ⟨k,hk⟩ := hx n
    exact ⟨k,fun i hi y => hk i hi ((d i).unop y)⟩)

instance wBig : Module (D R) (W I B) := Module.compHom _ (matrix I B)
instance wComm : SMulCommClass R (D R) (W I B) :=
  ⟨fun r d x => (map_smul (matrix I B d) r x).symm⟩

def w : Space R B →ₗ[D R] W I B where
  toFun := wr I B
  map_add' := map_add _
  map_smul' _ _ := rfl

lemma w_sur : Surjective (w I B) := (null I B).mkQ_surjective

lemma w_zero {x} : w I B x = 0 ↔ ∀ n : ℕ, ∃ k : ℕ,
    ∀ i : Ix, k ≤ i.down → ∀ y, x i y ∈ times (I^n) (B i) := Submodule.Quotient.mk_eq_zero (x:=x) (null I B)

def prodOp : (∀ i, B i) →+* Module.End R (Space R B) where
  toFun a := {
    toFun := fun x i => (LinearMap.mul R (B i) (a i)).comp (x i)
    map_add' := fun x y => funext fun i => LinearMap.ext fun z => mul_add _ _ _
    map_smul' := fun r x => funext fun i => LinearMap.ext fun z => mul_smul_comm _ _ _ }
  map_one' := LinearMap.ext fun x => funext fun i => LinearMap.ext fun y => one_mul (x i y)
  map_mul' a b := LinearMap.ext fun x => funext fun i => LinearMap.ext fun y =>
    mul_assoc (a i) (b i) (x i y)
  map_zero' := LinearMap.ext fun x => funext fun i => LinearMap.ext fun y => zero_mul (x i y)
  map_add' a b := LinearMap.ext fun x => funext fun i => LinearMap.ext fun y => add_mul (a i) (b i) (x i y)

def prodAction : (∀ i, B i) →+* Module.End R (W I B) :=
  quotientAction (null I B) (prodOp B) (by
    intro a x hx n
    obtain ⟨k,hk⟩ := hx n
    exact ⟨k,fun i hi y => times_mul _ (hk i hi y) (a i)⟩)

def action : H I B →+* Module.End R (W I B) :=
  Ideal.Quotient.lift _ (prodAction I B) (by
    intro a ha
    apply LinearMap.ext;intro z
    obtain ⟨x,rfl⟩ := w_sur I B z
    refine (w_zero I B (x:=prodOp B a x)).mpr fun n => ?_
    obtain ⟨k,hk⟩ := ha n
    refine ⟨k,fun i hi y => ?_⟩
    change a i * x i y ∈ _
    rw [mul_comm];exact times_mul _ (hk i hi) _)

instance hullModule : Module (H I B) (W I B) := Module.compHom _ (action I B)
lemma act (a : H I B) (x : W I B) : a • x = action I B a x := rfl
lemma act_w (a : ∀ i, B i) (x : Space R B) :
    q I B a • w I B x = w I B (prodOp B a x) := rfl

instance hullComm : SMulCommClass (H I B) (D R) (W I B) :=
  by
    constructor
    intro a d x
    obtain ⟨r,rfl⟩ := sur I B a
    obtain ⟨z,rfl⟩ := w_sur I B x
    rfl

instance hullTower : IsScalarTower R (H I B) (W I B) := by
  constructor
  intro a c z
  obtain ⟨r,rfl⟩ := sur I B c
  obtain ⟨x,rfl⟩ := w_sur I B z
  change wr I B (prodOp B (a • r) x) = wr I B (a • prodOp B r x)
  exact congrArg (wr I B) (funext fun i => LinearMap.ext fun y => smul_mul_assoc a (r i) (x i y))

end Hull
end Serre
end
end

section
open Function Module
universe u
noncomputable section
namespace Serre.Hull
open Amp
variable {R : Type u} [CommRing R] (I : Ideal R)
  (B : Ix.{u} → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]
  [IsNoetherianRing R] [Nontrivial R] [∀ i, Module.Free R (B i)] [∀ i, Module.Finite R (B i)]

abbrev Block (R : Type u) [CommRing R] (B : Ix.{u} → Type u)
    [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)] (i : Ix.{u}) :=
  Σ _ : ℕ × R, Fin (finrank R (B i))

def encode : ((Σ i, Block R B i) → R) ≃ₗ[R] Space R B :=
  (LinearEquiv.piCurry R (fun (i : Ix) (_ : Block R B i) => R)).trans
    (LinearEquiv.piCongrRight fun i =>
     ((LinearEquiv.piCurry R (fun (_ : ℕ × R) (_ : Fin (finrank R (B i))) => R)).trans
       (LinearEquiv.piCongrRight fun _ => (base (R:=R) B i).symm)).trans
         (Finsupp.basisSingleOne.constr R))

lemma encode_apply (x) (i : Ix) (j : ℕ × R) :
    encode (R:=R) B x i (Finsupp.basisSingleOne j) =
      (base (R:=R) B i).symm (fun a => x ⟨i,j,a⟩) :=
  Basis.constr_basis Finsupp.basisSingleOne R (fun j => (base (R:=R) B i).symm (fun a => x ⟨i,j,a⟩)) j

lemma block (x : (Σ i, Block R B i) → R) (i : Ix) :
    (∀ y, encode B x i y ∈ times I (B i)) ↔ ∀ j, x ⟨i,j⟩ ∈ I := by
  constructor
  · rintro h ⟨j,k⟩
    have e := h (Finsupp.basisSingleOne j)
    rw [encode_apply] at e
    have he := Model.test (base (R:=R) B i).toLinearMap e
    rw [LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply] at he
    exact Model.eval he k
  intro h y
  let b : Basis (ℕ × R) R (FreeL R) := Finsupp.basisSingleOne
  rw [← b.linearCombination_repr y,Finsupp.linearCombination_apply,Finsupp.sum,map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul]
  apply Submodule.smul_mem
  rw [show b = _ from (rfl : b = Finsupp.basisSingleOne),encode_apply]
  exact Model.test (base (R:=R) B i).symm.toLinearMap (Model.coords fun a => h ⟨j,a⟩)

abbrev wModel : Model I (W I B) where
  idx := Σ i, Block R B i
  level := fun z => z.1.down
  q := (wr I B).comp (encode B).toLinearMap
  sur := (w_sur I B).comp (encode B (R:=R)).surjective
  ker := by
    intro x
    change w I B (encode B x) = 0 ↔ _
    rw [w_zero]
    constructor
    · intro h n
      obtain ⟨k,hk⟩ := h n
      exact ⟨k,fun ⟨i,j⟩ ha => (block (I^n) B x i).mp (hk i ha) j⟩
    intro h n
    obtain ⟨k,hk⟩ := h n
    exact ⟨k,fun i hi => (block (I^n) B x i).mpr fun j => hk ⟨i,j⟩ hi⟩

lemma w_small (x : Space R B) (n : ℕ) :
    w I B x ∈ times (I^n) (W I B) ↔
      ∃ k : ℕ, ∀ i : Ix, k ≤ i.down → ∀ y, x i y ∈ times (I^n) (B i) := by
  obtain ⟨y,rfl⟩ := (encode (R:=R) B).surjective x
  rw [show w I B (encode B y) = (wModel I B).q y from rfl,(wModel I B).small]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k,fun i hi => (block (I^n) B y i).mpr fun j => hk ⟨i,j⟩ hi⟩
  rintro ⟨k,hk⟩
  exact ⟨k,fun ⟨i,j⟩ ha => (block (I^n) B y i).mp (hk i ha) j⟩

end Serre.Hull
end
end

section
open Function Module TensorProduct
open scoped ENNReal
universe u
noncomputable section
namespace Serre
variable {R D E X Y : Type u} [CommRing R] [Ring D] [AddCommGroup E] [Module D E]
  [AddCommGroup X] [Module D X] [AddCommGroup Y] [Module D Y]

lemma Gauge.common (v : Gauge D) (f : E →ₗ[D] X) (g : E →ₗ[D] Y)
    (hf : Surjective f) (hg : Surjective g) (h : ∀ e, f e = 0 → g e = 0)
    (k : ∀ e, g e = 0 → v.size (f e) = 0) : v.density.val Y = v.density.val X := by
  let l : X →ₗ[D] Y := (LinearMap.liftOfSurjective hf) ⟨g,fun x hx => h x hx⟩
  have hl (e) : l (f e) = g e := LinearMap.equivOfSurjective_apply hf _
  have hs : Surjective l := fun y => by
    obtain ⟨e,rfl⟩ := hg y
    exact ⟨_,hl e⟩
  have hz : v.density.val (LinearMap.ker l) = 0 := by
    apply le_zero_iff.mp
    refine iSup_le fun x => ?_
    change v.size x ≤ _
    rw [←v.size_inj (LinearMap.ker l).subtype (Submodule.subtype_injective _)]
    obtain ⟨e,he⟩ := hf x.val
    exact (k e (by rw [←hl,he];exact x.property)).le.trans' (le_of_eq (congrArg v.size he.symm))
  rw [v.density.sum (LinearMap.ker l).subtype l (Submodule.subtype_injective _) hs
    (by rw [LinearMap.exact_iff,Submodule.range_subtype]),hz,zero_add]

variable (D) (M : Type u) [AddCommGroup M] [Module R M] [Module D M] [SMulCommClass R D M]
  (I : Ideal R)

abbrev Fibre := M ⊗[R] (R ⧸ I)

def toFibre : M →ₗ[D] Fibre M I where
  toFun x := x ⊗ₜ[R] (1:R ⧸ I)
  map_add' _ _ := add_tmul _ _ _
  map_smul' _ _ := rfl

def fibreEquiv : Fibre M I ≃ₗ[R] M ⧸ times I M :=
  (TensorProduct.comm R _ _).trans (quotTensorEquivQuotSMul M I)

lemma fibre_apply (x) : fibreEquiv M I (toFibre D M I x) = (times I M).mkQ x := by
  change quotTensorEquivQuotSMul M I (Ideal.Quotient.mk I 1 ⊗ₜ[R] x) = _
  rw [quotTensorEquivQuotSMul_mk_tmul,one_smul];rfl

lemma fibre_sur : Surjective (toFibre D M I) := by
  intro y
  obtain ⟨x,hx⟩ := (times I M).mkQ_surjective (fibreEquiv M I y)
  exact ⟨x,(fibreEquiv M I).injective ((fibre_apply D M I x).trans hx)⟩

lemma fibre_ker (x) : toFibre D M I x = 0 ↔ x ∈ times I M := by
  rw [←(fibreEquiv M I).injective.eq_iff,fibre_apply,map_zero]
  exact Submodule.Quotient.mk_eq_zero _

abbrev mass {D : Type u} [Ring D] (v : Density D) (I : Ideal R) (M : Type u) [AddCommGroup M] [Module R M]
    [Module D M] [SMulCommClass R D M] := v.val (Fibre M I)

end Serre
end
end

section
open Function Module IsLocalRing Filter
open scoped ENNReal
universe u
noncomputable section
namespace Serre.Hull
open Amp
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
  (B : Ix.{u} → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]
  [∀ i, Module.Free R (B i)] [∀ i, Module.Finite R (B i)] [∀ i, Nontrivial (B i)]

def scale (R : Type u) [CommRing R] [IsDomain R]
    (B : Ix.{u} → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]
    [∀ i, Module.Free R (B i)] [∀ i, Module.Finite R (B i)] [∀ i, Nontrivial (B i)] :
    Scale Ix.{u} where
  U := Ultrafilter.map ULift.up (Ultrafilter.of atTop)
  rank i := finrank R (B i)
  pos i := Module.finrank_pos

lemma scale_tail {P : Ix.{u} → Prop} (h : ∃ k : ℕ, ∀ i : Ix, k ≤ i.down → P i) :
    ∀ᶠ i in ((scale R B).U : Filter Ix), P i := by
  obtain ⟨k,hk⟩ := h
  exact (eventually_ge_atTop k).filter_mono (Ultrafilter.of_le atTop) |>.mono fun n hn =>
    hk ⟨n⟩ hn

abbrev Points (R : Type u) [CommRing R] [IsLocalRing R]
    (B : Ix.{u} → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)] (i) :=
  Fin (finrank R (B i)) → ResidueField R

def proj (i) : B i →ₗ[R] Points R B i :=
  (LinearMap.piMap (fun _ : Fin (finrank R (B i)) => (maximalIdeal R).mkQ)).comp
    (base (R:=R) B i).toLinearMap

lemma proj_sur (i) : Surjective (proj (R:=R) B i) := by
  intro x
  choose y hy using fun j => (maximalIdeal R).mkQ_surjective (x j)
  obtain ⟨z,hz⟩ := (base (R:=R) B i).surjective y
  exact ⟨z,by change (fun j => (maximalIdeal R).mkQ (base B i z j)) = _;rw [hz];exact funext hy⟩

lemma proj_ker (i) (x : B i) : proj (R:=R) B i x = 0 ↔ x ∈ times (maximalIdeal R) (B i) := by
  change (fun j => residue R (base B i x j)) = (fun _ => (0:ResidueField R)) ↔ _
  rw [funext_iff]
  simp only [residue_eq_zero_iff]
  constructor
  · intro h
    have ht := Model.test (base (R:=R) B i).symm.toLinearMap (Model.coords (J:=maximalIdeal R) (x:=base (R:=R) B i x) h)
    rwa [LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply] at ht
  intro h
  exact Model.eval (Model.test (base (R:=R) B i).toLinearMap h)

lemma norm : (measure R (scale R B)).val (Space R (Points R B)) = 1 := by
  rw [measured R _ _ (Eventually.of_forall fun i => inferInstance)]
  apply Eq.trans _ ((scale R B).exact 1)
  congr 1
  funext i
  have e : Module.length R (ResidueField R) = 1 := by
    rw [Module.length_eq_of_surjective (R:=ResidueField R) residue_surjective,Module.length_eq_one]
  rw [Module.length_pi,e,mul_one,one_mul]
  simp [scale,ENat.card_eq_coe_fintype_card]

lemma unit : mass (measure R (scale R B)) (maximalIdeal R) (W (maximalIdeal R) B) = 1 := by
  let m := maximalIdeal R
  let f := Amp.map R (proj (R:=R) B)
  let g := (toFibre (D R) (W m B) m).comp (w m B)
  have hk (x) : g x = 0 ↔ ∃ k : ℕ, ∀ i : Ix, k ≤ i.down → f x i = 0 := by
    rw [show g x = toFibre (D R) (W m B) m (w m B x) from rfl,fibre_ker]
    have he := w_small m B x 1
    rw [pow_one] at he
    rw [he]
    refine exists_congr fun k => forall_congr' fun i => imp_congr_right fun _ => ?_
    exact ⟨fun h => LinearMap.ext fun y => (proj_ker (R:=R) B i _).mpr (h y),
      fun h y => (proj_ker (R:=R) B i _).mp (LinearMap.congr_fun h y)⟩
  apply Eq.trans _ (norm (R:=R) B)
  exact (gauge R (scale R B)).common f g (Amp.map_surj R (proj_sur B))
    ((fibre_sur (D R) (W m B) m).comp (w_sur m B)) (fun x hx => (hk x).mpr ⟨0,fun i _ => congrFun hx i⟩)
    (fun x hx => on_tail R _ _ (scale_tail B ((hk x).mp hx)))

end Serre.Hull
end
end

section
open Module Function PowerSeries
universe u
noncomputable section
namespace Serre.Wt
variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]

structure FF (f : A →+* B) : Prop where
  fin : f.Finite
  flat : f.Flat

namespace FF
variable {f : A →+* B} {g : B →+* C}

lemma comp (hg : FF g) (hf : FF f) : FF (g.comp f) :=
  ⟨hg.fin.comp hf.fin,hf.flat.comp hg.flat⟩

lemma id (A : Type u) [CommRing A] : FF (RingHom.id A) := ⟨.id _,.id _⟩

lemma alg [Algebra A B] [Module.Finite A B] [Module.Flat A B] : FF (algebraMap A B) :=
  ⟨RingHom.finite_algebraMap.mpr inferInstance,RingHom.flat_algebraMap_iff.mpr inferInstance⟩

lemma bij (h : Bijective f) : FF f :=
  ⟨RingHom.Finite.of_surjective _ h.2,RingHom.Flat.of_bijective h⟩

lemma free [IsLocalRing A] (h : FF f) :
    letI := f.toAlgebra
    Module.Free A B := by
  letI := f.toAlgebra
  have : Module.Finite A B := h.fin
  have : Module.Flat A B := h.flat
  exact Module.free_of_flat_of_isLocalRing

lemma grid {ι : Type*} [Fintype ι] (u : B → (ι → A)) (h : Bijective u)
    (ha : ∀ x y, u (x+y) = u x + u y)
    (hs : ∀ r x, u (f r*x) = r • u x) : FF f := by
  letI := f.toAlgebra
  let l : B →ₗ[A] (ι → A) := {
    toFun := u
    map_add' := ha
    map_smul' := hs }
  let e := LinearEquiv.ofBijective l h
  exact ⟨show Module.Finite A B from Module.Finite.equiv e.symm,
    show Module.Flat A B from Module.Flat.of_linearEquiv e⟩

def digits {ι : Type*} [Algebra A B] (e : B ≃ₗ[A] (ι → A)) (x : PowerSeries B) (i : ι) :
    PowerSeries A := PowerSeries.mk (fun n => e (coeff n x) i)

lemma digits_coeff {ι : Type*} [Algebra A B] (e : B ≃ₗ[A] (ι → A))
    (x : PowerSeries B) (i n) : coeff n (digits e x i) = e (coeff n x) i :=
  coeff_mk _ _

lemma series_aux {ι : Type*} [Fintype ι] [Algebra A B] (e : B ≃ₗ[A] (ι → A)) :
    FF (PowerSeries.map (algebraMap A B)) := by
  apply grid (digits e)
  · constructor
    · intro x y h
      apply PowerSeries.ext;intro n
      apply e.injective;funext i
      rw [←digits_coeff,←digits_coeff,h]
    intro a
    refine ⟨PowerSeries.mk fun n => e.symm (fun i => coeff n (a i)),?_⟩
    funext i;apply PowerSeries.ext;intro n
    rw [digits_coeff,coeff_mk,LinearEquiv.apply_symm_apply]
  · intro x y;funext i;apply PowerSeries.ext;intro n
    simp only [digits_coeff,Pi.add_apply,map_add]
  intro r x;funext i;apply PowerSeries.ext;intro n
  change _ = coeff n (r * digits e x i)
  rw [digits_coeff,coeff_mul,coeff_mul,map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [coeff_map,←Algebra.smul_def,map_smul,digits_coeff];rfl

lemma series [IsLocalRing A] (h : FF f) : FF (PowerSeries.map f) := by
  letI := f.toAlgebra
  have : Module.Finite A B := h.fin
  have : Module.Free A B := h.free
  exact series_aux (finBasis A B).equivFun

end FF
end Serre.Wt
end
end

section
open Module Function PowerSeries
universe u
noncomputable section
namespace Serre.Wt.FF
variable {A : Type u} [CommRing A] (p : ℕ) (hp : p ≠ 0)

def join (x : Fin p → PowerSeries A) : PowerSeries A :=
  ∑ i, expand p hp (x i) * X ^ i.val

lemma join_coeff (x : Fin p → PowerSeries A) (i : Fin p) (n : ℕ) :
    coeff (p*n+i.val) (join p hp x) = coeff n (x i) := by
  unfold join
  rw [map_sum,Finset.sum_eq_single i]
  · rw [coeff_mul_X_pow',if_pos (Nat.le_add_left _ _),Nat.add_sub_cancel,coeff_expand_mul]
  · intro j _ hji
    rw [coeff_mul_X_pow']
    split
    · rename_i hj
      apply coeff_expand_of_not_dvd
      rintro ⟨m,hm⟩
      have h : p*n+i.val = p*m+j.val := by omega
      have he := congrArg (· % p) h
      simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at he
      exact hji (Fin.ext he.symm)
    rfl
  simp

lemma join_inj : Injective (join (A:=A) p hp) := by
  intro x y he
  funext i;apply PowerSeries.ext;intro n
  rw [←join_coeff p hp _ i,he,join_coeff]

lemma join_bij : Bijective (join (A:=A) p hp) := by
  refine ⟨join_inj _ _,fun x => ⟨fun i => PowerSeries.mk (fun n => coeff (p*n+i.val) x),?_⟩⟩
  apply PowerSeries.ext;intro m
  let i := (⟨m % p,Nat.mod_lt _ (Nat.pos_of_ne_zero hp)⟩ : Fin p)
  have he : p*(m/p)+i.val = m := (Nat.add_comm _ _).trans (Nat.mod_add_div _ _)
  conv => lhs; rw [←he]
  rw [join_coeff,coeff_mk,he]

lemma expand_ff : FF (expand (R:=A) p hp).toRingHom := by
  let f := (expand (R:=A) p hp).toRingHom
  let e := Equiv.ofBijective _ (join_bij (A:=A) p hp)
  apply grid e.symm e.symm.bijective
  · intro x y
    apply e.injective
    rw [Equiv.apply_symm_apply]
    change _ = join p hp _
    unfold join
    simp only [Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (e.apply_symm_apply x).symm (e.apply_symm_apply y).symm
  intro r x
  apply e.injective
  rw [Equiv.apply_symm_apply]
  have h : x = join p hp (e.symm x) := (e.apply_symm_apply x).symm
  change expand p hp r * x = join p hp _
  conv => lhs;rw [h]
  unfold join
  simp only [Finset.mul_sum,Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc]

end Serre.Wt.FF
end
end

section
open PowerSeries IsLocalRing
universe u
noncomputable section
namespace Serre.Wt.FrobeniusLift
variable {R : Type u} [CommRing R] {p : ℕ} [hp : Fact p.Prime] (φ : FrobeniusLift R p)

def extend : PowerSeries R →+* PowerSeries R :=
  (PowerSeries.map φ.map).comp (expand p hp.out.ne_zero).toRingHom

lemma extend_ff [IsLocalRing R] (h : FF φ.map) : FF φ.extend :=
  h.series.comp (FF.expand_ff _ _)

lemma extend_c (x) : φ.extend (PowerSeries.C x) = PowerSeries.C (φ.map x) := by
  change PowerSeries.map φ.map (expand _ _ (PowerSeries.C x)) = _
  rw [expand_C,map_C]

lemma extend_x : φ.extend PowerSeries.X = PowerSeries.X ^ p := by
  change PowerSeries.map φ.map (expand _ _ PowerSeries.X) = _
  rw [expand_X,map_pow,map_X]

lemma extend_frob {S : Type u} [CommRing S] [CharP S p] (q : R →+* S)
    (x : PowerSeries R) : PowerSeries.map q (φ.extend x) = PowerSeries.map q x ^ p := by
  have h : q.comp φ.map = (frobenius S p).comp q := by
    apply RingHom.ext;intro r
    change q (φ.map r) = q r ^ p
    obtain ⟨y,hy⟩ := φ.lifts r
    have e := congrArg q hy
    rw [map_sub,map_pow,map_mul,map_natCast,CharP.cast_eq_zero S p,zero_mul] at e
    exact (sub_eq_zero.mp e).symm
  change (PowerSeries.map q).comp (PowerSeries.map φ.map) (expand p hp.out.ne_zero x) = _
  rw [←PowerSeries.map_comp,h,PowerSeries.map_comp,RingHom.comp_apply,map_expand,map_frobenius_expand]

lemma extend_mod (x : PowerSeries R) :
    (p:PowerSeries R) ∣ x ^ p - φ.extend x := by
  let J := Ideal.span ({(p:R)} : Set R)
  let q := Ideal.Quotient.mk J
  have e : PowerSeries.map q (x^p - φ.extend x) = 0 := by
    rcases subsingleton_or_nontrivial (R ⧸ J) with ht|ht
    · apply PowerSeries.ext;intro n;exact Subsingleton.elim _ _
    have : CharP (R ⧸ J) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
      rw [←map_natCast q];exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl))
    rw [map_sub,map_pow,φ.extend_frob,sub_self]
  have hd (n) : (p:R) ∣ coeff n (x^p - φ.extend x) := by
    rw [←Ideal.mem_span_singleton,←Ideal.Quotient.eq_zero_iff_mem]
    change q _ = _
    rw [←coeff_map,e,map_zero]
  choose a ha using hd
  refine ⟨PowerSeries.mk a,?_⟩
  apply PowerSeries.ext;intro n
  rw [←map_natCast PowerSeries.C,coeff_C_mul,coeff_mk,ha]

def series : FrobeniusLift (PowerSeries R) p where
  map := φ.extend
  lifts := φ.extend_mod
  nz := fun h => φ.nz (by simpa using congrArg PowerSeries.constantCoeff h)

variable (p) (K : Type u) [Field K] [CharP K p] [PerfectRing K p]

def witt : FrobeniusLift (WittVector p K) p where
  map := (WittVector.frobeniusEquiv p K).toRingHom
  lifts x := by
    rw [←Ideal.mem_span_singleton,←WittVector.ker_constantCoeff,RingHom.mem_ker,map_sub,map_pow,
      sub_eq_zero,WittVector.constantCoeff_apply,WittVector.constantCoeff_apply]
    exact (WittVector.coeff_frobenius_charP p x 0).symm
  nz := (WittVector.irreducible p).ne_zero

lemma witt_bij : Function.Bijective (witt p K).map := (WittVector.frobeniusEquiv p K).bijective

end Serre.Wt.FrobeniusLift
end
end

section
open Function IsLocalRing
universe u
noncomputable section
namespace Serre.Wt.FrobeniusLift
variable {R : Type u} [CommRing R] {p : ℕ} [hp : Fact p.Prime] (φ : FrobeniusLift R p)

def many : ∀ n, FrobeniusLift (IterPS R n) p
  | 0 => φ
  | n+1 => (many n).series

lemma many_ff [IsLocalRing R] (h : FF φ.map) : ∀ n, FF (φ.many n).map
  | 0 => h
  | n+1 => (φ.many n).extend_ff (many_ff h n)

lemma many_c : ∀ n x, (φ.many n).map (iterC R n x) = iterC R n (φ.map x)
  | 0,_ => rfl
  | n+1,x => by
    change (φ.many n).extend (PowerSeries.C (iterC R n x)) = PowerSeries.C (iterC R n (φ.map x))
    rw [extend_c,many_c n]

lemma many_x : ∀ {n} (i : Fin n), (φ.many n).map (iterX R i) = (iterX R i)^p
  | 0,i => Fin.elim0 i
  | n+1,i => by
    refine Fin.lastCases ?_ ?_ i
    · simp only [iterX,Fin.lastCases_last]
      exact (φ.many n).extend_x
    intro j
    simp only [iterX,Fin.lastCases_castSucc]
    change (φ.many n).extend (PowerSeries.C (iterX R j)) = _
    rw [extend_c,many_x j,map_pow]

def repeatMap : ℕ → R →+* R
  | 0 => RingHom.id R
  | n+1 => φ.map.comp (repeatMap n)

lemma repeat_ff (h : FF φ.map) : ∀ n, FF (φ.repeatMap n)
  | 0 => FF.id R
  | n+1 => h.comp (repeat_ff h n)

lemma local_map [IsLocalRing R] (hm : (p:R) ∈ maximalIdeal R)
    (x : R) (hx : x ∈ maximalIdeal R) : φ.map x ∈ maximalIdeal R := by
  have h := Ideal.mem_of_dvd _ (φ.lifts x) hm
  exact (Submodule.sub_mem_iff_right _ (Ideal.pow_mem_of_mem _ hx _ hp.out.pos)).mp h

lemma error_small [IsLocalRing R] (hm : (p:R) ∈ maximalIdeal R)
    (hn : (p:R) ∉ maximalIdeal R ^ 2) (x : R) (hx : x ∈ maximalIdeal R ^ 2) :
    ∃ e ∈ maximalIdeal R, φ.map x = x^p + p*e := by
  obtain ⟨e,he⟩ := φ.lifts x
  have h : (maximalIdeal R).map φ.map ≤ maximalIdeal R :=
    Ideal.map_le_iff_le_comap.mpr (fun a ha => φ.local_map hm a ha)
  have hw : φ.map x ∈ maximalIdeal R ^ 2 := by
    have hi := Ideal.mem_map_of_mem φ.map hx
    rw [Ideal.map_pow] at hi
    exact Ideal.pow_right_mono h _ hi
  have hpe : (p:R)*e ∈ maximalIdeal R ^ 2 := he ▸
    Ideal.sub_mem _ (Ideal.pow_mem_of_mem _ hx _ hp.out.pos) hw
  have em : e ∈ maximalIdeal R := by
    by_contra ho
    obtain ⟨a,ha⟩ := isUnit_iff_exists_inv.mp (notMem_maximalIdeal.mp ho)
    apply hn
    simpa only [mul_assoc,ha,mul_one] using Ideal.mul_mem_right a _ hpe
  refine ⟨-e,Submodule.neg_mem _ em,?_⟩
  rw [mul_neg,←he];abel

end Serre.Wt.FrobeniusLift
end
end

section
open Function IsLocalRing
universe u
noncomputable section
namespace Serre.Wt.Ladder
variable {R ι : Type u} [CommRing R] [IsDomain R] [Finite ι]
  {p : ℕ} [hp : Fact p.Prime] (L : Ladder R ι p)

structure Layer (n : ℕ) where
  E : Type u
  cr : CommRing E
  alg : Algebra (PowerSeries R) E
  nt : Nontrivial E
  fin : Module.Finite (PowerSeries R) E
  free : Module.Free (PowerSeries R) E
  reduce : E →+* L.A (n+1)
  onto : Surjective reduce
  coeff : ∀ c : (PowerSeries R), reduce (algebraMap (PowerSeries R) E c) =
    algebraMap R (L.A (n+1)) (L.φ.repeatMap (n+1) (PowerSeries.constantCoeff c))
  ker : ∀ a, reduce a = 0 → algebraMap (PowerSeries R) E PowerSeries.X ∣ a
  root : E
  pow : root ^ p = (p:E) - algebraMap (PowerSeries R) E PowerSeries.X
  divides : ∀ a, (p:L.A n) ∣ a^p → reduce root ∣ L.tr n a

instance Layer.instCr {L : Ladder R ι p} {n : ℕ} (obj : L.Layer n) : CommRing obj.E := obj.cr
instance Layer.instAlg {L : Ladder R ι p} {n : ℕ} (obj : L.Layer n) : Algebra (PowerSeries R) obj.E := obj.alg
instance Layer.instNt {L : Ladder R ι p} {n : ℕ} (obj : L.Layer n) : Nontrivial obj.E := obj.nt
instance Layer.instFin {L : Ladder R ι p} {n : ℕ} (obj : L.Layer n) : Module.Finite (PowerSeries R) obj.E := obj.fin
instance Layer.instFree {L : Ladder R ι p} {n : ℕ} (obj : L.Layer n) : Module.Free (PowerSeries R) obj.E := obj.free

lemma exists_layer [IsLocalRing R] (h : FF L.φ.map) (n : ℕ) : Nonempty (L.Layer n) := by
  let f := (algebraMap (PowerSeries R) (L.B n)).comp (PowerSeries.map (L.φ.repeatMap (n+1)))
  have hf : FF f := FF.alg.comp (L.φ.repeat_ff h (n+1)).series
  have he : f PowerSeries.X = algebraMap (PowerSeries R) (L.B n) PowerSeries.X := by
    rw [RingHom.comp_apply,PowerSeries.map_X]
  refine ⟨⟨L.B n,inferInstance,f.toAlgebra,inferInstance,hf.fin,hf.free,L.red n,(L.aux n).onto,
    ?_,?_,L.π n,?_,(L.aux n).divides⟩⟩
  · intro c
    change (L.aux n).red (algebraMap (PowerSeries R) (L.B n) (PowerSeries.map (L.φ.repeatMap (n+1)) c)) = _
    have eq := (L.aux n).red_c (PowerSeries.map (L.φ.repeatMap (n+1)) c)
    rw [←PowerSeries.coeff_zero_eq_constantCoeff,PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff] at eq
    exact eq
  · intro a ha
    change f PowerSeries.X ∣ a
    rw [he];exact (L.aux n).ker a ha
  change L.π n ^ p = (p:L.B n) - f PowerSeries.X
  rw [he];exact (L.aux n).pow

end Serre.Wt.Ladder
end
end

section
open Function Filter
universe u
noncomputable section
namespace Serre.Wt.Ladder
variable {R ι : Type u} [CommRing R] [IsDomain R] [Finite ι]
  {p : ℕ} [hp : Fact p.Prime] (L : Ladder R ι p)
  {m n k : ℕ}

def walk (h : m ≤ n) : L.A m →+* L.A n :=
  Nat.leRec (motive:=fun i _ => L.A m →+* L.A i)
    (RingHom.id _) (fun ⦃i⦄ _ g => (L.tr i).comp g) h

lemma walk_self (n) : L.walk (le_refl n) = RingHom.id _ := Nat.leRec_self _ _

lemma walk_succ (h : m ≤ n) : L.walk (Nat.le_succ_of_le h) = (L.tr n).comp (L.walk h) :=
  Nat.leRec_succ _ _ h

lemma walk_trans (h : m ≤ n) (e : n ≤ k) :
    L.walk (h.trans e) = (L.walk e).comp (L.walk h) := by
  induction k, e using Nat.le_induction with
  | base => rw [walk_self]; rfl
  | succ k e ih =>
    rw [L.walk_succ (h.trans e),L.walk_succ e,ih,RingHom.comp_assoc]

lemma walk_one (n) : L.walk (Nat.le_succ n) = L.tr n := by
  rw [L.walk_succ le_rfl,L.walk_self];rfl

lemma walk_c (n : ℕ) (x : R) : L.walk (Nat.zero_le n) (algebraMap R (L.A 0) x) =
    algebraMap R (L.A n) (L.φ.repeatMap n x) := by
  induction n with
  | zero => rw [walk_self];rfl
  | succ n ih =>
    rw [walk_succ (L:=L) (Nat.zero_le n),RingHom.comp_apply,ih,L.coeff];rfl

def path (m : ℕ) (x : L.A m) : L.Seq :=
  fun n => if e : m ≤ n then L.walk e x else 0

lemma path_compat (m) (x : L.A m) : L.Compatible (L.path m x) := by
  filter_upwards [eventually_ge_atTop m] with n hn
  rw [path,dif_pos hn,path,dif_pos (Nat.le_succ_of_le hn),L.walk_succ hn];rfl

lemma nil (m) (x : L.A m) (hx : IsNilpotent x) (k : ℕ) :
    ∃ l, ∀ n, l ≤ n → ∀ h : m ≤ n, (p:L.A n)^k ∣ L.walk h x := by
  obtain ⟨d,hd⟩ := hx
  have e : ∀ᶠ n in atTop, L.path m x n ^ d = 0 := by
    filter_upwards [eventually_ge_atTop m] with n hn
    rw [path,dif_pos hn,←map_pow,hd,map_zero]
  obtain ⟨l,hl⟩ := eventually_atTop.mp (L.kill (L.path_compat m x) e k)
  exact ⟨l,fun n hn h => by simpa only [path,dif_pos h] using hl n hn⟩

lemma near (m) (x y : L.A m) (h : IsNilpotent (x ^ p - p*y)) :
    ∃ l, ∀ n, l ≤ n → ∀ e : m ≤ n, (p:L.A n) ∣ (L.walk e x) ^ p := by
  obtain ⟨l,hl⟩ := L.nil m _ h 1
  refine ⟨l,fun n hn e => ?_⟩
  have hh := hl n hn e
  rw [pow_one,map_sub,map_pow,map_mul,map_natCast] at hh
  exact (dvd_sub_left (dvd_mul_right _ _)).mp hh

lemma later (m) (i : ι) :
    (L.atN m).val i ^ (p^m) = L.walk (Nat.zero_le m) (L.atN 0 |>.val i) := by
  induction m with
  | zero => rw [pow_zero,pow_one,L.walk_self];rfl
  | succ m ih =>
    rw [pow_succ',pow_mul,L.compat,←map_pow,ih,L.walk_succ (Nat.zero_le m)];rfl

end Serre.Wt.Ladder
end
end

section
open Function IsLocalRing
universe u
noncomputable section
namespace Serre
variable (R : Type u) [CommRing R]
variable (H : Type u) [CommRing H] [Algebra (PowerSeries R) H]

abbrev tau := algebraMap (PowerSeries R) H PowerSeries.X
abbrev face := H ⧸ Ideal.span ({tau R H} : Set H)
abbrev drop : H →+* face R H := Ideal.Quotient.mk _
abbrev fromBase : R →+* H := (algebraMap (PowerSeries R) H).comp PowerSeries.C
abbrev faceBase : R →+* face R H := (drop R H).comp (fromBase R H)
lemma drop_zero {x} : drop R H x = 0 ↔ tau R H ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
lemma drop_tau : drop R H (tau R H) = 0 := (drop_zero R H).mpr dvd_rfl

namespace Wt.Ladder
variable {R ι : Type u} [CommRing R] [IsDomain R] [Finite ι] [IsLocalRing R]
  {p : ℕ} [hp : Fact p.Prime] {L : Ladder R ι p}
variable (B : ∀ n, L.Layer n)

abbrev Fam (i : Ix.{u}) := (B i.down).E
abbrev raw := ∀ i, Fam B i
abbrev Home := Hull.H (maximalIdeal (PowerSeries R)) (Fam B)
abbrev Out := face R (Home B)
abbrev outMap : raw B →+* Out B :=
  (drop R (Home B)).comp (Hull.q (maximalIdeal (PowerSeries R)) (Fam B))

def ModEq (a b : raw B) := ∃ k : ℕ, ∀ i : Ix, k ≤ i.down →
  (B i.down).reduce (a i) = (B i.down).reduce (b i)

lemma out_eq {a b : raw B} (h : ModEq B a b) : outMap B a = outMap B b := by
  classical
  obtain ⟨k,hk⟩ := h
  have he (i : Ix) : ∃ x : Fam B i, k ≤ i.down →
      (a-b) i = algebraMap (PowerSeries R) (Fam B i) PowerSeries.X * x := by
    by_cases e : k ≤ i.down
    · obtain ⟨x,hx⟩ := (B i.down).ker (a i - b i) (by rw [map_sub,hk i e,sub_self])
      exact ⟨x,fun _ => hx⟩
    exact ⟨0,fun g => (e g).elim⟩
  choose x hx using he
  have ht : (a-b) - algebraMap (PowerSeries R) (raw B) PowerSeries.X * x ∈
      Hull.gone (maximalIdeal (PowerSeries R)) (Fam B) := by
    intro n
    refine ⟨k,fun i hi => ?_⟩
    rw [Pi.sub_apply,hx i hi,Pi.mul_apply]
    change _ - algebraMap (PowerSeries R) (Fam B i) PowerSeries.X * x i ∈ _
    rw [sub_self];exact Submodule.zero_mem _
  let q := Hull.q (maximalIdeal (PowerSeries R)) (Fam B)
  have hz : q _ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ht
  rw [map_sub,map_mul,sub_eq_zero] at hz
  rw [←sub_eq_zero,←map_sub]
  exact (drop_zero R _).mpr ⟨q x,hz⟩

def Represents {m} (x : L.A m) (a : raw B) :=
  ∃ k : ℕ, ∀ i : Ix, k ≤ i.down → ∀ h : m ≤ i.down + 1,
    (B i.down).reduce (a i) = L.walk h x

def rep (m) (x : L.A m) : raw B :=
  fun i => ((B i.down).onto (L.path m x (i.down+1))).choose

lemma represents (m) (x : L.A m) : Represents B x (rep B m x) := by
  refine ⟨m,fun i _ h => ?_⟩
  have e := ((B i.down).onto (L.path m x (i.down+1))).choose_spec
  exact e.trans (by rw [path,dite_eq_left h])

lemma Represents.eq {m} {x : L.A m} {a b : raw B}
    (h : Represents B x a) (g : Represents B x b) : outMap B a = outMap B b := by
  obtain ⟨j,hj⟩ := h
  obtain ⟨k,hk⟩ := g
  refine out_eq B ⟨max m (max j k),fun i hi => ?_⟩
  have e : m ≤ i.down+1 := by omega
  exact (hj i (by omega) e).trans (hk i (by omega) e).symm

end Wt.Ladder
end Serre
end
end

section
open Function IsLocalRing
universe u
noncomputable section
namespace Serre.Wt.Ladder
variable {R ι : Type u} [CommRing R] [IsDomain R] [Finite ι] [IsLocalRing R]
  {p : ℕ} [hp : Fact p.Prime] {L : Ladder R ι p}
variable (B : ∀ n, L.Layer n)

def embed (m) : L.A m →+* Out B where
  toFun x := outMap B (rep B m x)
  map_one' := by
    rw [←map_one (outMap B)]
    apply Represents.eq B (represents B _ _)
    exact ⟨0,fun i _ h => by rw [Pi.one_apply,map_one,map_one]⟩
  map_mul' x y := by
    rw [←map_mul]
    apply Represents.eq B (represents B _ _)
    obtain ⟨j,hj⟩ := represents B m x
    obtain ⟨k,hk⟩ := represents B m y
    refine ⟨max j k,fun i hi h => ?_⟩
    rw [Pi.mul_apply,map_mul,hj i (by omega) h,hk i (by omega) h,map_mul]
  map_zero' := by
    rw [←map_zero (outMap B)]
    apply Represents.eq B (represents B _ _)
    exact ⟨0,fun i _ h => by rw [Pi.zero_apply,map_zero,map_zero]⟩
  map_add' x y := by
    rw [←map_add]
    apply Represents.eq B (represents B _ _)
    obtain ⟨j,hj⟩ := represents B m x
    obtain ⟨k,hk⟩ := represents B m y
    refine ⟨max j k,fun i hi h => ?_⟩
    rw [Pi.add_apply,map_add,hj i (by omega) h,hk i (by omega) h,map_add]

lemma embed_eq {m} {x : L.A m} {a : raw B} (h : Represents B x a) :
    embed B m x = outMap B a := Represents.eq B (represents B m x) h

lemma embed_walk {m n} (h : m ≤ n) (x : L.A m) :
    embed B n (L.walk h x) = embed B m x := by
  apply Eq.symm
  change _ = outMap B (rep B n (L.walk h x))
  apply embed_eq
  obtain ⟨k,hk⟩ := represents B n (L.walk h x)
  refine ⟨max k n,fun i hi e => ?_⟩
  have l : n ≤ i.down+1 := by omega
  rw [hk i (by omega) l,L.walk_trans h l];rfl

lemma embed_coeff (c : R) : embed B 0 (algebraMap R (L.A 0) c) = faceBase R (Home B) c := by
  change _ = outMap B (algebraMap (PowerSeries R) (raw B) (PowerSeries.C c))
  refine embed_eq B ⟨0,fun i _ h => ?_⟩
  change (B i.down).reduce (algebraMap (PowerSeries R) (Fam B i) _) = _
  rw [(B i.down).coeff,PowerSeries.constantCoeff_C,L.walk_c]

def pivot : Home B :=
  Hull.q (maximalIdeal (PowerSeries R)) (Fam B) (fun i => (B i.down).root)

lemma pivot_pow : pivot B ^ p = (p:Home B) - tau R (Home B) := by
  let q := Hull.q (maximalIdeal (PowerSeries R)) (Fam B)
  change q _ ^ p = p - q (algebraMap (PowerSeries R) (raw B) PowerSeries.X)
  rw [←map_pow,←map_natCast q,←map_sub]
  exact congrArg q (funext fun i => (B i.down).pow)

lemma embed_div {m} {x y : L.A m} (h : IsNilpotent (x ^ p - p*y)) :
    drop R (Home B) (pivot B) ∣ embed B m x := by
  obtain ⟨k,hk⟩ := L.near m x y h
  have hd (i : Ix) : ∃ u : Fam B i, max k m ≤ i.down → ∀ e : m ≤ i.down+1,
      (B i.down).reduce ((B i.down).root * u) = L.walk e x := by
    by_cases he : max k m ≤ i.down
    · have hm := le_of_max_le_right he
      obtain ⟨v,hv⟩ := (B i.down).divides _ (hk _ (le_of_max_le_left he) hm)
      obtain ⟨u,rfl⟩ := (B i.down).onto v
      exact ⟨u,fun _ _ => by rw [map_mul,L.walk_succ hm,RingHom.comp_apply,hv]⟩
    exact ⟨0,fun h' => (he h').elim⟩
  choose u hu using hd
  refine ⟨outMap B u,?_⟩
  change _ = outMap B (fun i => (B i.down).root) * outMap B u
  rw [←map_mul]
  exact embed_eq B ⟨_,hu⟩

end Serre.Wt.Ladder
end
end

section
open Function Module
universe u
noncomputable section
namespace Serre
variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  {I J : Ideal R}

lemma Model.lift_member (b : Model I M) {x} (h : x ∈ times J M) :
    ∃ y : b.idx → R, (∀ a, y a ∈ J) ∧ b.q y = x := by
  have he : x ∈ Submodule.map b.q (J • (⊤ : Submodule R (b.idx → R))) := by
    rw [Submodule.map_smul'',Submodule.map_top,LinearMap.range_eq_top.mpr b.sur]
    exact h
  obtain ⟨y,hy,he⟩ := he
  exact ⟨y,Model.eval hy,he⟩

lemma Model.closed [IsNoetherianRing R] (b : Model I M) {x : M}
    (h : ∀ n : ℕ, ∃ y ∈ times J M, x - y ∈ times (I^n) M) : x ∈ times J M := by
  classical
  obtain ⟨z,rfl⟩ := b.sur x
  choose u hu hv using h
  choose y hy he using fun n => b.lift_member (hu n)
  let good := fun a n => z a - y n a ∈ I^n
  have hgood (n : ℕ) : ∃ k, ∀ a, k ≤ b.level a → good a n :=
    (b.small (z-y n) n).mp (by rw [map_sub,he];exact hv n)
  let N := fun a => Nat.findGreatest (good a) (b.level a)
  have ready (a) : good a (N a) :=
    Nat.findGreatest_spec (Nat.zero_le _) (show good a 0 from
      by unfold good;rw [pow_zero,Ideal.one_eq_top];trivial)
  have eq : b.q z = b.q (fun a => y (N a) a) := by
    rw [←sub_eq_zero,←map_sub,b.ker]
    intro n
    obtain ⟨k,hk⟩ := hgood n
    exact ⟨max k n, fun a ha => Ideal.pow_le_pow_right
      (Nat.le_findGreatest (le_of_max_le_right ha) (hk a (le_of_max_le_left ha))) (ready a)⟩
  rw [eq]
  exact Model.test b.q (Model.coords fun a => hy _ a)

lemma Model.quot [IsNoetherianRing R] (b : Model I M)
    {N : Type u} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    (hs : Surjective f) (hk : ∀ x, f x = 0 ↔ x ∈ times J M) : IsHausdorff I N := by
  constructor
  intro y hy
  obtain ⟨x,rfl⟩ := hs y
  apply (hk x).mpr
  apply b.closed
  intro n
  have he : f x ∈ Submodule.map f (I^n • (⊤ : Submodule R M)) := by
    rw [Submodule.map_smul'',Submodule.map_top,LinearMap.range_eq_top.mpr hs]
    exact SModEq.zero.mp (hy n)
  obtain ⟨z,hz,eq⟩ := he
  exact ⟨x-z,(hk _).mp (by rw [map_sub,eq,sub_self]),by rwa [sub_sub_cancel]⟩

lemma times_one {r : R} {x : M} :
    x ∈ times (Ideal.span {r}) M ↔ ∃ y : M, x = r • y := by
  constructor
  · intro h
    refine Submodule.smul_induction_on h ?_ ?_
    · intro a ha y _
      obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp ha
      exact ⟨_,mul_smul r c y⟩
    rintro _ _ ⟨y,rfl⟩ ⟨z,rfl⟩
    exact ⟨y+z,(smul_add _ _ _).symm⟩
  rintro ⟨y,rfl⟩
  exact Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top

lemma Model.face_sep {A H : Type u} [CommRing A] [IsNoetherianRing (PowerSeries A)]
    [CommRing H] [Algebra (PowerSeries A) H] {K : Ideal (PowerSeries A)}
    (b : Model K H) : IsHausdorff K (face A H) := by
  refine b.quot (J:=Ideal.span {PowerSeries.X})
    (Ideal.Quotient.mkₐ (PowerSeries A) (Ideal.span {tau A H})).toLinearMap
    Ideal.Quotient.mk_surjective (fun x => ?_)
  change drop A H x = 0 ↔ _
  rw [drop_zero,times_one]
  simp only [Algebra.smul_def,tau,dvd_def]

end Serre
end
end

section
open Function Module IsLocalRing
universe u
noncomputable section
namespace Serre

structure Room (R H : Type u) [CommRing R] [IsLocalRing R] [CommRing H] [Algebra R H] where
  model : Model (maximalIdeal R) H
  D : Type u
  ring : Ring D
  v : Density D
  W : Type u
  group : AddCommGroup W
  base : Module R W
  space : Module H W
  height : IsScalarTower R H W
  action : Module D W
  commute : SMulCommClass R D W
  commuteH : SMulCommClass H D W
  wModel : Model (maximalIdeal R) W
  unit : mass v (maximalIdeal R) W = 1

instance Room.instRing {R H : Type u} [CommRing R] [IsLocalRing R] [CommRing H] [Algebra R H] (obj : Room R H) : Ring obj.D := obj.ring
instance Room.instGroup {R H : Type u} [CommRing R] [IsLocalRing R] [CommRing H] [Algebra R H] (obj : Room R H) : AddCommGroup obj.W := obj.group
instance Room.instBase {R H : Type u} [CommRing R] [IsLocalRing R] [CommRing H] [Algebra R H] (obj : Room R H) : Module R obj.W := obj.base
instance Room.instSpace {R H : Type u} [CommRing R] [IsLocalRing R] [CommRing H] [Algebra R H] (obj : Room R H) : Module H obj.W := obj.space
instance Room.instHeight {R H : Type u} [CommRing R] [IsLocalRing R] [CommRing H] [Algebra R H] (obj : Room R H) : IsScalarTower R H obj.W := obj.height
instance Room.instAction {R H : Type u} [CommRing R] [IsLocalRing R] [CommRing H] [Algebra R H] (obj : Room R H) : Module obj.D obj.W := obj.action
instance Room.instCommute {R H : Type u} [CommRing R] [IsLocalRing R] [CommRing H] [Algebra R H] (obj : Room R H) : SMulCommClass R obj.D obj.W := obj.commute
instance Room.instCommuteh {R H : Type u} [CommRing R] [IsLocalRing R] [CommRing H] [Algebra R H] (obj : Room R H) : SMulCommClass H obj.D obj.W := obj.commuteH

namespace Wt.Ladder
variable {R ι : Type u} [CommRing R] [IsDomain R] [Finite ι] [IsLocalRing R]
  [IsNoetherianRing R] {p : ℕ} [hp : Fact p.Prime] (L : Ladder R ι p)
variable (H : Type u) [CommRing H] [Algebra (PowerSeries R) H]

structure Output where
  space : Room (PowerSeries R) H
  π : H
  pow : π ^ p = (p:H) - tau R H
  map : ∀ n, L.A n →+* face R H
  coeff : ∀ c, map 0 (algebraMap R (L.A 0) c) = faceBase R H c
  transit : ∀ {m n} (h : m ≤ n) (x : L.A m), map n (L.walk h x) = map m x
  div : ∀ {m} {x y : L.A m}, IsNilpotent (x^p - p*y) → drop R H π ∣ map m x

lemma realize (hf : FF L.φ.map) :
    ∃ (H : Type u) (_ : CommRing H) (_ : Algebra (PowerSeries R) H), Nonempty (L.Output H) := by
  let B : ∀ n, L.Layer n := fun n => (L.exists_layer hf n).some
  let m := maximalIdeal (PowerSeries R)
  let T := Fam B
  let X := Home B
  let Q : Room (PowerSeries R) X := {
    model := Hull.model m T
    D := Hull.D (PowerSeries R)
    ring := inferInstance
    v := Amp.measure (PowerSeries R) (Hull.scale (PowerSeries R) T)
    W := Hull.W m T
    group := inferInstance
    base := inferInstance
    space := inferInstance
    height := inferInstance
    action := inferInstance
    commute := inferInstance
    commuteH := inferInstance
    wModel := Hull.wModel m T
    unit := Hull.unit T }
  exact ⟨X,inferInstance,inferInstance,⟨⟨Q,pivot B,pivot_pow B,embed B,embed_coeff B,
    fun h x => embed_walk B h x,fun h => embed_div B h⟩⟩⟩

namespace Output
variable {L H} (w : L.Output H)

lemma zero (hm : (p:R) ∈ maximalIdeal R) {m} {x : L.A m} (hx : IsNilpotent x) :
    w.map m x = 0 := by
  have h : IsHausdorff (maximalIdeal (PowerSeries R)) (face R H) := w.space.model.face_sep
  refine h.haus _ fun k => ?_
  obtain ⟨l,hl⟩ := L.nil m x hx k
  obtain ⟨a,ha⟩ := hl (max l m) (le_max_left _ _) (le_max_right _ _)
  rw [SModEq.zero,←w.transit (le_max_right l m),ha,map_mul,map_pow,map_natCast]
  have h' : (p:(PowerSeries R)) ∈ maximalIdeal (PowerSeries R) := by
    rw [mem_ps_max,map_natCast];exact hm
  have e : (p:face R H)^k = algebraMap (PowerSeries R) (face R H) ((p:(PowerSeries R))^k) := by rw [map_pow,map_natCast]
  rw [e,←Algebra.smul_def]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow h' k) Submodule.mem_top

def val (n : ℕ) (i : ι) := w.map n ((L.atN n).val i)
lemma next (n) (i : ι) : w.val (n+1) i ^ p = w.val n i := by
  rw [val,←map_pow,L.compat,←L.walk_one,w.transit];rfl
lemma first (n) (i : ι) : w.val n i ^ (p^n) = w.val 0 i := by
  rw [val,←map_pow,L.later,w.transit];rfl
lemma orth (hm : (p:R) ∈ maximalIdeal R) {i j}
    (h : IsNilpotent ((L.atN 0).val i * (L.atN 0).val j)) (n) :
    w.val n i * w.val n j = 0 := by
  rw [val,val,←map_mul]
  apply w.zero hm
  obtain ⟨d,hd⟩ := h
  refine ⟨p^n*d,?_⟩
  rw [pow_mul,mul_pow,L.later,L.later,←map_mul,←map_pow,hd,map_zero]

end Output
end Wt.Ladder
end Serre
end
end

section
open Function Module IsLocalRing
universe u
noncomputable section
namespace Serre
variable {A B : Type u} [CommRing A] [CommRing B] {I : Ideal A} {J : Ideal B}
  {p : ℕ} [hp : Fact p.Prime]

abbrev origin (R H : Type u) [CommRing R] [IsLocalRing R] [CommRing H] [Algebra R H] :=
  (maximalIdeal R).map (algebraMap R H)

lemma adic_zero (I : Ideal A) [IsHausdorff I A] {x : A} (h : ∀ n : ℕ, x ∈ I^n) : x = 0 := by
  apply IsHausdorff.haus' (I:=I)
  intro n;rw [SModEq.zero,Ideal.smul_eq_mul,Ideal.mul_top];exact h n

lemma adic_limit (I : Ideal A) [IsAdicComplete I A] (x : ℕ → A)
    (h : ∀ m n, m ≤ n → x m - x n ∈ I^m) : ∃ a, ∀ n : ℕ, x n - a ∈ I^n := by
  obtain ⟨a,ha⟩ := IsPrecomplete.prec' (I:=I) (M:=A) x (by
    intro m n e;rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top];exact h _ _ e)
  exact ⟨a,fun n => by
    have e := ha n;rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top] at e;exact e⟩

lemma pow_tower {α : Type*} [Monoid α] (x : ℕ → α) (h : ∀ n, x (n+1) ^ p = x n)
    (m n) : x (m+n) ^ (p^n) = x m := by
  induction n with
  | zero => rw [pow_zero,pow_one,Nat.add_zero]
  | succ n ih => rw [←Nat.add_assoc,pow_succ',pow_mul,h,ih]

lemma sharp [IsAdicComplete I A] [IsHausdorff J B] (q : A →+* B)
    (h : Surjective q) (hk : RingHom.ker q ≤ I) (hi : I.map q ≤ J)
    (hm : (p:A) ∈ I) (x : ℕ → B) (hx : ∀ n, x (n+1) ^ p = x n) :
    ∃ y : ℕ → A, (∀ n, q (y n) = x n) ∧ ∀ n, y (n+1)^p = y n := by
  choose a ha using fun n => h (x n)
  let t := fun i n => a (i+n) ^ (p^n)
  have et (i n) : q (t i n) = x i := by
    unfold t;rw [map_pow,ha,pow_tower x hx]
  have hc (i m n) (e : m ≤ n) : t i m - t i n ∈ I^m := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le e
    have he : a (i+m) - t (i+m) k ∈ I :=
      hk (show _ ∈ RingHom.ker q from RingHom.mem_ker.mpr (by rw [map_sub,ha,et,sub_self]))
    have hh := Ideal.pow_le_pow_right (Nat.le_succ m) (residueLift A p hm m he)
    unfold t at *
    rwa [←Nat.add_assoc,pow_add,mul_comm (p^m),pow_mul]
  choose y hy using fun i => adic_limit I (t i) (hc i)
  refine ⟨y,fun i => sub_eq_zero.mp (adic_zero J fun n => ?_),fun i =>
    sub_eq_zero.mp (adic_zero I fun n => ?_)⟩
  · have hh := Ideal.mem_map_of_mem q (hy i n)
    rw [Ideal.map_pow,map_sub,et] at hh
    rw [←neg_sub]
    exact (J^n).neg_mem (Ideal.pow_right_mono hi _ hh)
  have he : t (i+1) n ^ p = t i (n+1) := by
    unfold t;rw [show i+1+n=i+(n+1) by omega,pow_succ,pow_mul]
  have h1 : t (i+1) n ^ p - y (i+1)^p ∈ I^n :=
    Ideal.mem_of_dvd _ ((Commute.all _ _).sub_dvd_pow_sub_pow p) (hy (i+1) n)
  rw [he] at h1
  have h2 := Ideal.pow_le_pow_right (Nat.le_succ n) (hy i (n+1))
  simpa only [sub_sub_sub_cancel_left] using (I^n).sub_mem h2 h1

lemma orth_sharp [IsHausdorff I A] (q : A →+* B) (hk : RingHom.ker q ≤ I)
    {x y : ℕ → A} (hx : ∀ n, x (n+1)^p = x n) (hy : ∀ n, y (n+1)^p = y n)
    (ho : ∀ n, q (x n) * q (y n) = 0) (m : ℕ) : x m*y m = 0 := by
  apply adic_zero I
  intro n
  have hxy := hk (show x (m+n)*y (m+n) ∈ RingHom.ker q from
    RingHom.mem_ker.mpr (by rw [map_mul,ho]))
  rw [← pow_tower x hx m n,← pow_tower y hy m n,←mul_pow]
  exact Ideal.pow_le_pow_right (Nat.lt_pow_self hp.out.one_lt).le (Ideal.pow_mem_pow hxy _)

end Serre
end
end

section
open Function Module
universe u
noncomputable section
namespace Serre
variable {A B : Type u} [CommRing A] [CommRing B] {I : Ideal A}
  {p : ℕ} {t : A}

lemma fall_pow (hm : (p:A) ∈ I) (ht : t ∈ I) {x y : A} (h : t ∣ x - y) :
    ∃ e ∈ I, x^p - y^p = t*e := by
  let s := ∑ i ∈ Finset.range p, x^i * y^(p-1-i)
  have hs : s ∈ I := by
    let q := Ideal.Quotient.mk I
    have he : q x = q y := (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
      (Ideal.mem_of_dvd I h ht)
    have hp : (p:A ⧸ I) = 0 := by
      rw [←map_natCast q];exact Ideal.Quotient.eq_zero_iff_mem.mpr hm
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q s = 0
    unfold s
    rw [map_sum,Finset.sum_congr rfl (g:=fun _ => q y ^ (p-1)) (by
      intro i hi
      have := Finset.mem_range.mp hi
      rw [map_mul,map_pow,map_pow,he,←pow_add,show i+(p-1-i)=p-1 by omega])]
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,hp,zero_mul]
  obtain ⟨r,hr⟩ := h
  refine ⟨s*r,Ideal.mul_mem_right _ _ hs,?_⟩
  rw [←geom_sum₂_mul,hr]
  unfold s;ring

lemma correction (q : A →+* B) (hs : Surjective q) (hk : ∀ z, q z = 0 ↔ t ∣ z)
    (hr : IsSMulRegular B (p:B)) (hm : (p:A) ∈ I) (ht : t ∈ I)
    {π x g h u a : A} (he : π^p = p-t) (hu : x^p = u)
    (hd : q π ∣ q (g*x)) (hz : q (h*u) = 0) (hf : h = p*a - g^p) :
    ∃ e ∈ I, h*u = t*(a*u - e) := by
  obtain ⟨c,hc⟩ := hd
  obtain ⟨b,rfl⟩ := hs c
  have hv : t ∣ g*x - π*b := (hk _).mp (by rw [map_sub,map_mul q π,sub_eq_zero];exact hc)
  obtain ⟨e,em,ee⟩ := fall_pow hm ht hv
  rw [mul_pow,mul_pow,he,hu] at ee
  have hh : h*u = p*(a*u-b^p)+t*(b^p-e) := by
    rw [hf,sub_mul,show g^p*u = t*e + (p-t)*b^p from sub_eq_iff_eq_add.mp ee]
    ring
  have ha : t ∣ a*u - b^p := by
    apply (hk _).mp
    have te : q t = 0 := (hk _).mpr dvd_rfl
    rw [hh,map_add,map_mul,map_mul q t,te,zero_mul,add_zero,map_natCast] at hz
    exact hr (show (p:B) * q (a*u-b^p) = (p:B) * 0 by rw [hz,mul_zero])
  obtain ⟨d,had⟩ := ha
  refine ⟨e-(p-t)*d,I.sub_mem em (Ideal.mul_mem_right _ _ (I.sub_mem hm ht)),?_⟩
  rw [hh,had,show a*u=t*d+b^p from sub_eq_iff_eq_add.mp had]
  ring

end Serre
end
end

section
open Function Module
universe u
noncomputable section
namespace Serre
variable {A : Type u} [CommRing A] {I : Ideal A} {t h : A}
  {p : ℕ} [hp : Fact p.Prime]

lemma unwind [IsAdicComplete I A] (u : ℕ → A)
    (he : ∀ i, ∃ b d : A, d ∈ I ∧ t*u i = h*b + t*d*u (i+1)) : h ∣ t*u 0 := by
  choose b d hd eq using he
  let D := fun n => ∏ i ∈ Finset.range n, d i
  let F := fun n => ∑ i ∈ Finset.range n, D i*b i
  have power (n) : D n ∈ I^n := by
    induction n with
    | zero => rw [pow_zero,Ideal.one_eq_top];trivial
    | succ n ih =>
      rw [pow_succ]
      rw [show D (n+1) = D n*d n from Finset.prod_range_succ _ _]
      exact Ideal.mul_mem_mul ih (hd n)
  have err (n) : t*u 0 = h*F n + t*D n*u n := by
    induction n with
    | zero => simp [D,F]
    | succ n ih =>
      have e : D (n+1) = D n*d n := Finset.prod_range_succ _ _
      have l : F (n+1) = F n + D n*b n := Finset.sum_range_succ _ _
      rw [ih,e,l,show t * D n * u n = D n * (t * u n) from by ring,eq]
      ring
  have hc (m n) (e : m ≤ n) : F m - F n ∈ I^m := by
    induction n,e using Nat.le_induction with
    | base => rw [sub_self];exact Ideal.zero_mem _
    | succ n e ih =>
      have l : F (n+1) = F n + D n*b n := Finset.sum_range_succ _ _
      rw [l,←sub_sub]
      exact (I^m).sub_mem ih (Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right e (power n)))
  obtain ⟨y,hy⟩ := adic_limit I F hc
  refine ⟨y,sub_eq_zero.mp (adic_zero I fun n => ?_)⟩
  rw [err n,show h*F n+t*D n*u n-h*y = h*(F n-y)+D n*(t*u n) from by ring]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hy n)) (Ideal.mul_mem_right _ _ (power n))

def Switch (t h : A) (u : ℕ → A) :=
  ∀ n, t ∣ h*u n ∧ h ∣ t*u n

lemma exchange [IsAdicComplete I A] {a : A} (ha : IsUnit a)
    {u : ℕ → A} (hu : ∀ i, u (i+1)^p = u i)
    (he : ∀ i, ∃ e ∈ I, h*u i = t*(a*u i-e)) : Switch t h u := by
  obtain ⟨c,hc⟩ := isUnit_iff_exists_inv.mp ha
  intro n
  constructor
  · obtain ⟨e,_,eq⟩ := he n;exact ⟨_,eq⟩
  change h ∣ t*u (n+0)
  apply unwind (I:=I) (fun i => u (n+i))
  intro i
  let k := n+i
  obtain ⟨e,em,eq⟩ := he (k+1)
  let z := c * u (k+1)^(p-2)
  refine ⟨u (k+1)*z*u (k+1),e*z,Ideal.mul_mem_right _ _ em,?_⟩
  have hz : a*u (k+1)*z*u (k+1) = u k := by
    unfold z
    rw [← hu k,show a*u (k+1)*(c*u (k+1)^(p-2))*u (k+1) =
      a*c*(u (k+1)^(p-2)*u (k+1)^2) from by ring,hc,one_mul,←pow_add,
      Nat.sub_add_cancel hp.out.two_le]
  change t*u k = h*(u (k+1)*z*u (k+1))+t*(e*z)*u (k+1)
  rw [←mul_assoc,←mul_assoc,eq,←hz]
  ring

end Serre
end
end

end SerrePositiveModulesAux
