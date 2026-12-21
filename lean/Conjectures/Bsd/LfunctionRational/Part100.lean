import Conjectures.Bsd.LfunctionRational.Part11
import Conjectures.Bsd.LfunctionRational.Part91
import Conjectures.Bsd.LfunctionRational.Part93
import Conjectures.Bsd.LfunctionRational.Part95
import Conjectures.Bsd.LfunctionRational.Part96
import Conjectures.Bsd.LfunctionRational.Part97
import Conjectures.Bsd.LfunctionRational.Part98
import Conjectures.Bsd.LfunctionRational.Part99
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.LT.Geo.Scope -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open XL.Auto Kernel GL2 MeasureTheory Filter Topology Set
open scoped CompactlySupported

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
variable {K : Type} [Field K] [NumberField K]
variable {t : Flight F E}

abbrev scope (K : Type) [Field K] [NumberField K] (S : Finset Row) :=
  (Ade.rowG K).window (S : Set Row)

variable (S : Finset Row)

theorem scope_map (f : F →+* K) (x) : Ade.mapG f x ∈ scope K S ↔ x ∈ scope F S := by
  simp only [scope,Bank.mem_window]
  change (∀ r, _ → Ade.getG r _ ∈ B.ballG K r) ↔ (∀ r, _ → Ade.getG r _ ∈ B.ballG F r)
  simp only [Ade.getG_mapG,B.mapG_ballG]

private theorem scope_tail (x : (GL2 (Ade K))) : x ∈ (Ade.rowG K).tail S ↔
    x ∈ scope K S ∧ head K S x = 1 := by
  rw [Bank.mem_tail]
  constructor
  · rintro ⟨e,h⟩
    exact ⟨fun r _ => h r,funext fun r => e r r.2⟩
  · rintro ⟨h,e⟩
    have e' (r) (hr : r ∈ S) : (Ade.rowG K).get r x = 1 := congrFun e ⟨r,hr⟩
    refine ⟨e',fun r => ?_⟩
    by_cases hr : r ∈ S
    · rw [e' r hr]
      exact one_mem _
    · exact h r hr

theorem continuous_head : Continuous (head K S) := (Ade.rowG K).continuous_view S

variable {S}

theorem scope_zone (K : Type) [Field K] [NumberField K] :
    ∀ᶠ S in atTop, Zone (scope K S) (head K S) := by
  filter_upwards [(Ade.rowG K).eventually_open_window] with S ho
  refine ⟨ho,continuous_head S,?_,?_⟩
  · have e := Set.ext (fun x : GL2 (Ade K) => show x ∈ ((Ade.rowG K).tail S : Set _) ↔
      x ∈ {x ∈ scope K S | head K S x = 1} from scope_tail S x)
    rw [← e]
    exact (Ade.rowG K).compact_patch _
  · let i := (Ade.rowG K).zoneView S.finite_toSet
    exact ⟨fun x => i.symm x,continuous_subtype_val.comp i.symm.continuous,fun x =>
      ⟨(Ade.rowG K).zone_le_window _ (i.symm x).2,i.apply_symm_apply _⟩⟩

theorem scope_large {D : Set (GL2 (Ade K))} (hd : IsCompact D) :
    ∀ᶠ S in atTop, D ⊆ scope K S := (Ade.rowG K).eventually_window hd

theorem scope_small (x : (GL2 (Ade K))) {D} (hd : D ∈ 𝓝 x) :
    ∀ᶠ S in atTop, ∀ y ∈ scope K S, head K S y = head K S x → y ∈ D := by
  have hu : {z | x*z ∈ D} ∈ 𝓝 1 := (continuous_const.mul continuous_id').continuousAt
    (by simpa using hd)
  filter_upwards [scope_large (isCompact_singleton (x := x)),(Ade.rowG K).eventually_tail hu]
    with S hx hs y hy e
  have hz : x * (x⁻¹ * y) ∈ D := hs ((scope_tail S _).mpr
    ⟨(scope K S).mul_mem ((scope K S).inv_mem (hx rfl)) hy,by simp [e]⟩)
  rwa [mul_inv_cancel_left] at hz

theorem scope_level {p : (GL2 (Ade K)) → Prop} (h : Ade.level K p) :
    ∀ᶠ S in atTop, ∀ x ∈ scope K S, head K S x = 1 → p x := by
  let u := {x | Ade.getG none x = 1 → p x}
  filter_upwards [scope_small 1 (show u ∈ 𝓝 1 from h),eventually_finset_mem_atTop none]
    with S hs hS x hx e
  exact hs x hx (by rwa [map_one]) (congrFun e ⟨none,hS⟩)

namespace Side

variable (s : Side t K) (S)

theorem orbit_scope {δ} (h : Ade.diagG δ ∈ scope K S) {x} (hx : x ∈ scope K S) :
    s.orbit δ x ∈ scope K S :=
  mul_mem (mul_mem (inv_mem hx) h) ((scope_map S s.σ _).mpr hx)

theorem head_orbit (δ x) :
    head K S (s.orbit δ x) = s.orbitH S δ (head K S x) := by
  funext r
  change Ade.getG _ (x⁻¹ * _ * Ade.mapG s.σ x) = _
  rw [map_mul,map_mul,map_inv,Ade.getG_diagG,Ade.getG_mapG]
  rfl

end Side

variable (S)

def readout (p : Ade E × Ade E) : Param E S := fun r => (p.1 r,p.2 r)

theorem continuous_readout : Continuous (readout (E := E) S) :=
  continuous_pi fun r => ((Ade.continuous_get r.1).comp continuous_fst).prodMk ((Ade.continuous_get r.1).comp continuous_snd)

namespace Side

variable (s : Side t K)

theorem head_cast (x) : s.castH S (head K S x) = readout S (s.cast x) := by
  funext r
  change s.castB _ (Ade.getG _ x) = _
  have h := glmap_bfold (Ade.map s.σ) (τ := B.map r s.σ) (Ade.get r)
    (fun y => Ade.map_apply ..) s.n x
  rw [castB,← h,traceDet_map]
  simp only [readout,cast,Prod.map_apply',Ade.get_apply,Ade.map_apply]

end Side

end OAI.NumberTheory.RankCircuits.LT.Geo
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Geo.Lattice -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open XL.Auto Kernel GL2 MeasureTheory Filter Topology Set
open scoped CompactlySupported

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
variable {K : Type} [Field K] [NumberField K]
variable {t : Flight F E}

variable (q : Token t) (S : Finset Row) (a : ℝ)

def post : Subgroup q.p.torus :=
  (scope F S).comap (Ade.diagG.comp q.p.torus.subtype)

abbrev Dock := post q S × Step

def release (p : Dock q S) : Mast q := (p.1,p.2)

theorem release_injective : Function.Injective (release q S) :=
  fun _ _ e => Prod.ext (Subtype.ext (congrArg Prod.fst e)) (congrArg (fun x : Mast q => x.2) e)

def hawse : Dock q S →* GL2 (Ade F) :=
  (wall F a).comp ((q.p.torus.subtype.comp (post q S).subtype).prodMap (MonoidHom.id _))

theorem hawse_eq (z m) :
    hawse q S a (z,m) = boom F a m * Ade.diagG z.val.val := wall_eq a (z.val.val,m)

def lattice : Dock q S →* Deck q S :=
  MonoidHom.pi fun r => ((Ade.getG r).comp (hawse q S a)).codRestrict _ (by
    rintro ⟨z,m⟩
    rw [Reed.mem,Token.loc,← Reed.map_mat,← Ade.getG_diagG, MonoidHom.comp_apply]
    refine Commute.map ?_ (Ade.getG _)
    rw [hawse_eq]
    exact (boom_comm ..).mul_left ((q.p.mem.mp z.val.property).map _))

namespace Side

variable (s : Side t K)

theorem line_map (r : Mast q) :
    s.line a q r = Ade.mapG s.i (wall F a (r.1.val,r.2)) := (map_wall s.i a (r.1.val,r.2)).symm

theorem line_lat (p : Dock q S) :
    head K S (s.line a q (release q S p)) = s.inc S q (lattice q S a p) := by
  rw [s.line_map]
  funext r
  exact Ade.getG_mapG s.i r (hawse q S a p)

theorem line_range :
    ∀ᶠ T in atTop, ∀ r, s.line a q r ∈ scope K T ↔ ∃ p, release q T p = r := by
  filter_upwards [scope_large (isCompact_singleton (x := scalar (Ade.dial F a)))] with T h r
  have hz : boom F a r.2 ∈ scope F T := by
    change scalar (Ade.dial F a ^ r.2.toAdd) ∈ scope F T
    rw [map_zpow]
    exact (scope F T).zpow_mem (h rfl) _
  rw [s.line_map,scope_map,wall_eq,(scope F T).mul_mem_cancel_left hz]
  constructor
  · intro hx
    exact ⟨(⟨_,hx⟩,r.2),rfl⟩
  · rintro ⟨p,rfl⟩
    exact p.1.2

end Side

theorem lattice_scale (n : ℕ) (z m) :
    lattice q S (n*a) (z,m) = lattice q S a (z,m^n) := by
  funext r
  apply Subtype.ext
  change Ade.getG _ (hawse _ _ _ _) = Ade.getG _ (hawse _ _ _ _)
  rw [hawse_eq,hawse_eq]
  simp only [boom,MonoidHom.comp_apply,map_pow,knob_scale]

private theorem tracks {X : Type} {n : ℕ} [NeZero n] :
    Function.Bijective (fun p : (X × Step) × Fin n =>
      (p.1.1, Multiplicative.ofAdd (p.2.val : ℤ) * p.1.2 ^ n)) := by
  let e : Step × Fin n ≃ Step :=
    (Multiplicative.toAdd.prodCongr (Equiv.refl _)).trans
      ((Int.divModEquiv n).symm.trans Multiplicative.ofAdd)
  let g := (Equiv.prodAssoc X Step (Fin n)).trans ((Equiv.refl _).prodCongr e)
  convert g.bijective using 1
  funext p
  refine Prod.ext rfl ?_
  apply Multiplicative.toAdd.injective
  simp [g,e]
  ring

instance {R : Type} [CommRing R] [TopologicalSpace R]
    [SecondCountableTopology (GL2 R)] (p : Reed R) :
    SecondCountableTopology p.torus :=
  IsInducing.subtypeVal.secondCountableTopology

theorem lattice_transfer (n : ℕ) [NeZero n] {w} (hw : Curtain (lattice q S a) w)
    (μ : Measure (Deck q S)) [μ.IsHaarMeasure] :
    ∃ v, Curtain (lattice q S (n*a)) v ∧ (∫ z, v z ∂μ) = n * ∫ z, w z ∂μ := by
  let t' (i : Fin n) := lattice q S a (1, Multiplicative.ofAdd (i.val : ℤ))
  refine hw.transfer μ t' _ tracks ?_
  rintro ⟨z,m⟩ i
  rw [lattice_scale]
  unfold t'
  rw [← map_mul]
  congr 1
  exact Prod.ext (one_mul z).symm rfl

end OAI.NumberTheory.RankCircuits.LT.Geo
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Geo.Gauge -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open XL.Auto Kernel GL2 MeasureTheory Filter Topology Set
open scoped CompactlySupported

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
variable {K : Type} [Field K] [NumberField K]
variable {t : Flight F E}

def Leveled (f : C_c((GL2 (Ade K)), ℂ)) := Ade.level K (fun a => ∀ x, f (x*a) = f x)

theorem Leveled.shift {f : C_c((GL2 (Ade K)), ℂ)} (h : Leveled f) (a m) : Leveled (shift a m f) :=
  Ade.level_mono h fun _ e x => by rw [shift_apply,← mul_assoc,e,shift_apply]

theorem leveled {A : Amp (GL2 (Ade K))} {f : C_c((GL2 (Ade K)), ℂ)} (h : A.Has f) (l : Ade.rightLevel K A) :
    Leveled f := by
  refine Ade.level_mono l fun a e x => ?_
  have d := h.mul_point a
  rw [e] at d
  simpa using congrFun (h.unique d) (x*a)

namespace Side

variable (s : Side t K) (S : Finset Row) (a : ℝ) (m : Step)

def gauge (f : C_c((GL2 (Ade K)), ℂ)) (p : Param E S → ℂ) : ℂ :=
  ∫ x, shift a m f x * p (s.castH S (head K S x)) ∂Measure.haar

private theorem gauge_eq {A : Amp (GL2 (Ade K))} {f : C_c((GL2 (Ade K)), ℂ)} (hf : A.Has f)
    {p : Param E S → ℂ} (hp : Continuous p) :
    s.gauge S a m f p = A (fun x =>
      p (readout S (expand (knob E (s.n*a) m⁻¹) (s.cast x)))) := by
  rw [hf.eval (show Continuous (fun x => p (readout S (expand (knob E (s.n*a) m⁻¹) (s.cast x)))) from hp.comp ((continuous_readout S).comp ((continuous_expand _).comp s.continuous_cast))),gauge]
  rw [← integral_mul_left_eq_self _ (boom K a m⁻¹)]
  simp_rw [head_cast,cast_boom,shift_apply,map_inv,mul_inv_cancel_left]

theorem gauge_same {A B}
    (matchup : t.Matches A B)
    {f : C_c(GL2 (Ade E), ℂ)} {g : C_c(GL2 (Ade F), ℂ)}
    (hf : A.Has f) (hg : B.Has g) {p : Param E S → ℂ} (hp : Continuous p) :
    (up t).gauge S a m f p = (down t).gauge S (t.d*a) m g p := by
  rw [gauge_eq _ _ _ _ hf hp,gauge_eq _ _ _ _ hg hp,cast_up,cast_down]
  rw [show (down t).n = 1 from rfl,Nat.cast_one,one_mul]
  exact matchup.eval (f := fun y => p (readout S (expand (knob E (t.d*a) m⁻¹) y))) (hp.comp ((continuous_readout S).comp (continuous_expand _)))

theorem gauge_missing {q : Token t} {r : Row}
    (no : ¬∃ δ, s.SolvesB q r δ) (hr : r ∈ S) (f : C_c((GL2 (Ade K)), ℂ)) :
    ∃ U ∈ 𝓝 (radial q S 1), ∀ p, Function.support p ⊆ U → s.gauge S a m f p = 0 := by
  let u x := s.castH S (head K S x)
  have c : Continuous u := by simp only [u,head_cast]; exact (continuous_readout S).comp s.continuous_cast
  let D := u '' tsupport (shift a m f)
  refine ⟨Dᶜ,((shift a m f).hasCompactSupport.image c).isClosed.isOpen_compl.mem_nhds ?_,?_⟩
  · rintro ⟨x,-,e⟩
    exact no (s.solvesB_of_cast q r (x := Ade.getG r x) (congrFun e ⟨r,hr⟩))
  · intro p hp
    have e (x) : shift a m f x * p (u x) = 0 := by
      rw [mul_eq_zero]
      refine or_iff_not_imp_left.mpr fun hx => ?_
      by_contra h
      exact hp h ⟨x,subset_tsupport _ hx,rfl⟩
    unfold gauge
    unfold u at e
    simp_rw [e]
    exact integral_zero ..

end Side

end OAI.NumberTheory.RankCircuits.LT.Geo
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Geo.Total -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open MeasureTheory Filter Topology Set
open scoped CompactlySupported

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

omit [TopologicalSpace G] in
private theorem sum_compare {Γ Δ : Type} [Group Γ] (V : Subgroup G)
    (w : Γ →* G) (j : Δ → Γ) (inj : Function.Injective j)
    (range : ∀ γ, w γ ∈ V ↔ ∃ d, j d = γ)
    {b f : G → ℂ} (sb : Function.support b ⊆ (V : Set G))
    (per : ∀ γ x, f (w γ * x) = f x)
    (cover : ∀ x, f x ≠ 0 → ∃ γ, w γ * x ∈ V)
    (small : ∀ x ∈ V, HasSum (fun d => b (w (j d) * x)) (f x)) (x) :
    HasSum (fun γ => b (w γ * x)) (f x) := by
  by_cases h : ∃ γ, w γ * x ∈ V
  · obtain ⟨γ,hx⟩ := h
    rw [← per γ x]
    apply (Equiv.mulRight γ).hasSum_iff.mp
    simp only [Function.comp_def, Equiv.coe_mulRight, map_mul,mul_assoc]
    exact (inj.hasSum_iff fun y hn => not_not.mp fun hy =>
      hn ((range y).mp ((V.mul_mem_cancel_right hx).mp (sb hy)))).mp (small _ hx)
  · have z : f x = 0 := not_not.mp (mt (cover x) h)
    have bz (γ) : b (w γ * x) = 0 := not_not.mp fun hb => h ⟨γ,sb hb⟩
    simp [bz,z]

variable {L P Γ Δ : Type} [CommGroup L] [TopologicalSpace L]
    [TopologicalSpace P] [T2Space P] [Group Γ] [Group Δ]
    [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [T2Space G]

variable [IsTopologicalGroup L] [T2Space L] [LocallyCompactSpace L]
    [SecondCountableTopology L] [MeasurableSpace L] [BorelSpace L]
    [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

theorem Zone.density
    {V : Subgroup G} {π : G →* H} (z : Zone V π)
    {μ : Measure G} [μ.IsHaarMeasure] (ν : Measure L) [ν.IsHaarMeasure]
    {χ : H → P} {o : H → H} {i : L →* H} {r : L → P}
    (rib : Ribbon (projMeasure V π μ) χ o i r 1)
    {w : Γ →* G} (thin : Thin w)
    (j : Δ → Γ) (inj : Function.Injective j)
    (range : ∀ γ, w γ ∈ V ↔ ∃ d, j d = γ)
    {ℓ : Δ →* L} (lat : ∀ d, π (w (j d)) = i (ℓ d))
    {O : G → G} (stab : ∀ γ x, O (w γ * x) = O x)
    (moves : ∀ x ∈ V, O x ∈ V)
    (proj : ∀ x, π (O x) = o (π x))
    (f : C_c(G, ℂ)) (level : ∀ a ∈ V, π a = 1 → ∀ x, f (x*a) = f x)
    (sf : Function.support f ⊆ (V : Set G))
    {C K : Set G} (k : IsCompact K) (sub : K ⊆ (V : Set G))
    (cover : ∀ x, O x ∈ C → ∃ γ, w γ * x ∈ K)
    (supp : Function.support f ⊆ C)
    (near : ∀ y ∈ V, π y = o 1 → y ∈ C) :
    (∃ b, Curtain ℓ b) ∧
    ∀ b, Curtain ℓ b → ∃ g : C_c(G, ℂ), (∀ x, HasSum (fun γ => g (w γ * x)) (f (O x))) ∧
      Radial ν r (fun p => (∫ y, b y ∂ν) * ∫ x, f x * p (χ (π x)) ∂μ) (∫ x, g x ∂μ) := by
  have jv (d) : w (j d) ∈ V := (range _).mpr ⟨d,rfl⟩
  constructor
  · have th : Thin ℓ := by
      intro S hS
      refine ((thin (z.precompact (hS.image rib.inc_cont))).preimage inj.injOn).subset ?_
      intro d hd
      exact ⟨jv d,_,hd,(lat d).symm⟩
    refine th.curtain (rib.compact_preimage (k.image z.cont)) fun t => ?_
    obtain ⟨x,xv,e⟩ := z.surj (i t)
    obtain ⟨γ,hγ⟩ := cover x (near _ (moves _ xv) (by simpa [proj,e] using rib.act t 1))
    obtain ⟨d,rfl⟩ := (range γ).mp ((V.mul_mem_cancel_right xv).mp (sub hγ))
    exact ⟨d, _, hγ, by rw [map_mul,e,lat,map_mul]⟩
  intro b hb
  have := z.haar μ
  obtain ⟨F,ef⟩ := z.descend f level
  obtain ⟨g',hs,dens⟩ := rib.density ν hb F
  obtain ⟨g,sg,eg⟩ := z.lift g'
  refine ⟨g, sum_compare V w j inj range (f := f ∘ O) sg (fun γ x => congrArg f (stab γ x))
    (fun x hx => (cover x (supp hx)).imp fun _ h => sub h) ?_, ?_⟩
  · intro x xv
    simp only [Function.comp_apply, ef _ (moves x xv),proj]
    have e (d) : g (w (j d) * x) = g' (i (ℓ d) * π x) := by
      rw [eg _ (V.mul_mem (jv d) xv), map_mul, lat]
    simp_rw [e]
    exact hs _
  · rw [z.integral μ sg g'.continuous eg]
    refine dens.congr fun p pc => ?_
    exact congrArg (_ * ·) (z.integral μ
      (g := fun x => f x * p (χ (π x))) (fun _ h => sf (left_ne_zero_of_mul h))
      (F.continuous.mul (pc.comp rib.cast_cont)) (fun x xv => by rw [ef _ xv]; rfl)).symm

end OAI.NumberTheory.RankCircuits.LT.Geo
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Geo.Hasse -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open XL.Auto
open scoped Matrix

variable {R S : Type} [CommRing R] [CommRing S]


private theorem solve_root {σ : R →+* R} {τ : S →+* S}
    (p : Reed R) (j : R →+* S) (hj : ∀ x, τ (j x) = j (σ x))
    {z} (hz : z*z = j p.a + j p.b*z) (fixz : τ z = z)
    {n δ} (h : bfold (GL2.map σ) n δ = p.mat) (cm : Commute δ p.mat) :
    ∃ x, bfold τ n x = z := by
  let L (y : GL2 R) := j y.a + z * j y.c
  have σL (y) : L (GL2.map σ y) = τ (L y) := by simp [L, hj, fixz]
  obtain ⟨hb,hd⟩ := p.column (cm.map GL2.mat)
  change δ.b = p.a * δ.c at hb
  change δ.d = δ.a + p.b * δ.c at hd
  have prod (y) : L (δ*y) = L δ * L y := by
    simp [L,hb,hd]
    linear_combination -(j δ.c * j y.c) * hz
  have map (m) : bfold τ m (L δ) = L (bfold (GL2.map σ) m δ) := by
    induction m with
    | zero => simp [bfold_zero,L]
    | succ m ih => rw [bfold_succ',bfold_succ',bfold_map_self,bfold_map_self,prod,σL,ih]
  exact ⟨L δ,by rw [map,h]; simp [L,Reed.mat]⟩

open QuadraticAlgebra

private def regular (p : Reed R) : QuadraticAlgebra R p.a p.b →* Pane R where
  toFun x := !![x.re,p.a*x.im; x.im,x.re+p.b*x.im]
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_two] <;> ring


private theorem regular_solves (p : Reed R) {σ : R →+* R}
    (ha : σ p.a = p.a) (hb : σ p.b = p.b)
    (τ : QuadraticAlgebra R p.a p.b →+* QuadraticAlgebra R p.a p.b)
    (ht : ∀ u, τ u = ⟨σ u.re,σ u.im⟩)
    {n u} (hu : IsUnit u) (h : bfold τ n u = ω) :
    ∃ δ, bfold (GL2.map σ) n δ = p.mat := by
  obtain ⟨c,hc⟩ := hu.map (regular p)
  refine ⟨GL2.ofGL c, GL2.mat_injective ?_⟩
  have e (x) : regular p (τ x) = σ.mapMatrix (regular p x) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [regular,ht,RingHom.mapMatrix_apply,ha,hb]
  rw [map_bfold GL2.mat (τ := σ.mapMatrix) (fun _ => GL2.mat_map ..),GL2.mat_ofGL,hc,
    ← map_bfold _ e,h]
  simp [regular,Reed.mat,GL2.mat_eq]

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    {t : Flight F E} (q : Token t)

namespace Aux

local instance (K : Type) [Field K] [NumberField K] {a b : K}
    [Fact (∀ x, x ^ 2 ≠ a + b*x)] : NumberField (QuadraticAlgebra K a b) :=
  NumberField.of_module_finite K _

private abbrev lo (q : Token t) := QuadraticAlgebra F q.p.a q.p.b
private abbrev hi (q : Token t) := QuadraticAlgebra E (t.i q.p.a) (t.i q.p.b)

local instance : Fact (∀ x, x ^ 2 ≠ t.i q.p.a + t.i q.p.b * x) := ⟨q.irreducible⟩
local instance : Fact (∀ x, x ^ 2 ≠ q.p.a + q.p.b * x) :=
  ⟨fun x h => q.irreducible (t.i x) (by rw [← map_pow,h,map_add,map_mul])⟩

private def inc : lo q →+* hi q where
  toFun u := ⟨t.i u.re,t.i u.im⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_mul' x y := by ext <;> simp
  map_add' x y := by ext <;> simp

private def rot : hi q ≃+* hi q where
  toFun u := ⟨t.σ u.re,t.σ u.im⟩
  invFun u := ⟨t.σ.symm u.re,t.σ.symm u.im⟩
  left_inv _ := by ext <;> simp
  right_inv _ := by ext <;> simp
  map_mul' x y := by ext <;> simp
  map_add' x y := by ext <;> simp

private theorem order : orderOf (rot q) = t.d := by
  have eq (n : ℕ) (u) :
      (rot q ^ n) u = ⟨(t.σ ^ n) u.re,(t.σ ^ n) u.im⟩ := by
    induction n with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ',pow_succ']
      change rot q ((rot q ^ n) u) = _
      rw [ih]; rfl
  rw [← t.order]
  apply Nat.dvd_antisymm <;> rw [orderOf_dvd_iff_pow_eq_one]
  · exact RingEquiv.ext fun u => by rw [eq,pow_orderOf_eq_one]; rfl
  · exact RingEquiv.ext fun x => by
      have h := eq (orderOf (rot q)) ⟨x,0⟩
      rw [pow_orderOf_eq_one] at h
      exact congrArg re h.symm

private def trip : Flight (lo q) (hi q) where
  i := inc q
  σ := rot q
  d := t.d
  prime := t.prime
  order := order q
  fixed x := by
    constructor
    · intro h
      obtain ⟨a,ha⟩ := (t.fixed x.re).mp (congrArg re h)
      obtain ⟨b,hb⟩ := (t.fixed x.im).mp (congrArg im h)
      exact ⟨⟨a,b⟩,QuadraticAlgebra.ext ha hb⟩
    · rintro ⟨u,rfl⟩
      exact QuadraticAlgebra.ext (t.σ_i u.re) (t.σ_i u.im)

private theorem omega_map : (trip q).i ω = ω :=
  QuadraticAlgebra.ext (map_zero t.i) (map_one t.i)

private theorem local_sol (r) {δ} (sol : (Side.up t).SolvesB q r δ) :
    ∃ x, (trip q).NB r x = B.diag r ω := by
  let p := (q.loc r).map (B.map r t.i)
  have h : bfold (GL2.map (B.map r t.job)) t.d δ = p.mat :=
    sol.trans ((q.loc r).map_mat _)
  have cm : Commute δ p.mat := by
    unfold p
    rw [← Reed.map_mat]
    exact ((Side.up t).sailB r).comm sol
  let j := algebraMap E (hi q)
  have hj (x) : (trip q).σ (j x) = j (t.σ x) :=
    QuadraticAlgebra.ext rfl (map_zero t.σ)
  have hj' (x) : B.map r (trip q).job (B.map r j x) = B.map r j (B.map r t.job x) := by
    apply B.ext; intro a
    simp
    congr 1
    apply XL.Seed.Emb.ext; intro y
    simp [hj]
  let z : B (hi q) r := B.diag r ω
  have e : z*z = B.map r j p.a + B.map r j p.b * z := by
    simp only [p,Token.loc,z,Reed.map_a, Reed.map_b,B.map_diag]
    rw [← map_mul, ← map_mul, ← map_add]
    congr 1
    ext <;> simp [j]
  have fixz : B.map r (trip q).job z = z := by
    unfold z
    rw [B.map_diag]
    rw [← omega_map q, Flight.job_i]
  obtain ⟨x,hx⟩ := solve_root p _ hj' e fixz h cm
  use x
  apply (B.map_isometry r (trip q).i).injective
  rw [Flight.i_NB, B.map_diag, omega_map, ← bfold_comm]
  exact hx

private theorem global_sol [CFT.Global] (loc : ∀ r, ∃ δ, (Side.up t).SolvesB q r δ) :
    ∃ δ, (Side.up t).Solves q δ := by
  obtain ⟨u,hu⟩ := CFT.Global.hasse (trip q) ω fun r => (loc r).elim fun _ => local_sol q r
  have cert : bfold (trip q).job t.d u = ω := by
    change bfold (trip q).job (trip q).d u = ω
    rw [bfold_comm, ← Flight.i_N, hu, omega_map]
  have un : IsUnit u := isUnit_iff_ne_zero.mpr fun h => by
    obtain ⟨n,en⟩ := Nat.exists_eq_succ_of_ne_zero t.prime.ne_zero
    rw [en,bfold_succ', h, zero_mul] at cert
    exact zero_ne_one (congrArg im cert)
  obtain ⟨δ,hδ⟩ := regular_solves (q.p.map t.i) (t.job_i _) (t.job_i _) (trip q).job
    (fun _ => rfl) un cert
  exact ⟨δ,hδ.trans (q.p.map_mat _).symm⟩

end Aux

theorem hasse [CFT.Global] (loc : ∀ r, ∃ δ, (Side.up t).SolvesB q r δ) :
    ∃ δ, (Side.up t).Solves q δ := Aux.global_sol q loc

end OAI.NumberTheory.RankCircuits.LT.Geo
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Geo.Comparison -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open XL.Auto Kernel GL2 MeasureTheory Filter Topology Set
open scoped CompactlySupported

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
variable {K : Type} [Field K] [NumberField K]
variable {t : Flight F E}

namespace Side

variable (s : Side t K)

theorem record {a} (ground : FloorAt K a) {q δ} (sol : s.Solves q δ)
    {f : C_c((GL2 (Ade K)), ℂ)} (lev : Leveled f) (m : Step) :
    ∀ᶠ S in atTop,
      Continuous (radial q S) ∧
      (∃ w, Curtain (lattice q S a) w) ∧
      ∀ w, Curtain (lattice q S a) w →
        Integrable (s.page a f (q,m)) (room K a) ∧
        Radial Measure.haar (radial q S)
          (fun p => (∫ z, w z ∂Measure.haar) * s.gauge S a m f p)
          (s.contribution a f (q,m)) := by
  obtain ⟨C,compact,n,supp⟩ : ∃ C, IsCompact C ∧ C ∈ 𝓝 (Ade.diagG δ) ∧
      Function.support (shift a m f) ⊆ C := by
    obtain ⟨U,c,h⟩ := exists_compact_mem_nhds (Ade.diagG δ)
    exact ⟨_,c.union (shift a m f).hasCompactSupport,mem_of_superset h subset_union_left,
      (subset_tsupport _).trans subset_union_right⟩
  obtain ⟨D,hd,cover⟩ := s.capture ground sol compact
  filter_upwards [scope_zone K,s.ribbon sol,s.line_range q a,
      scope_level (lev.shift a m),scope_large compact,scope_large hd,scope_small _ n]
    with S z rib range level hC hD small
  have moves x := s.orbit_scope S (hC (mem_of_mem_nhds n)) (x := x)
  have o1 := s.head_orbit S δ 1
  rw [orbit,whirl_one,map_one] at o1
  rw [o1] at small
  have := z.haar Measure.haar
  obtain ⟨ex,apply⟩ := z.density (μ := Measure.haar) Measure.haar (rib _)
    (s.line_thin ground q) (release q S) (release_injective q S) range
    (s.line_lat q S a) (s.stab sol a) moves (s.head_orbit S δ)
    (shift a m f) level (supp.trans hC) hd hD cover supp small
  refine ⟨(rib Measure.haar).rad_cont,ex,fun w hw => ?_⟩
  obtain ⟨g,hg,r⟩ := apply w hw
  obtain ⟨int,e⟩ := s.turn_page f ground sol g hg
  rw [e]
  exact ⟨int,r⟩

theorem trace {a} (ground : FloorAt K a) {f : C_c((GL2 (Ade K)), ℂ)} (lev : Leveled f)
    (esc : ∀ x, f x ≠ 0 → Escapes (s.cast x)) :
    HasSum (s.contribution a f) (Kernel.tr a (Ade.mapG s.σ) f) := by
  apply s.collect f ground esc
  rintro ⟨q,m⟩
  by_cases h : ∃ δ, s.Solves q δ
  · obtain ⟨δ,sol⟩ := h
    obtain ⟨_,_,⟨w,hw⟩,app⟩ := (s.record ground sol lev m).exists
    exact (app w hw).1
  · exact (s.missing a f h m).1

theorem compare_contribution [CFT.Global] {a : ℝ}
    (ground : FloorAt E a) (further : FloorAt F (t.d*a))
    {A B} (matchup : t.Matches A B)
    {f : C_c(GL2 (Ade E), ℂ)} {g : C_c(GL2 (Ade F), ℂ)}
    (hf : A.Has f) (hg : B.Has g) (lf : Leveled f) (lg : Leveled g)
    (l) :
    (down t).contribution (t.d*a) g l = t.d * (up t).contribution a f l := by
  obtain ⟨q,m⟩ := l
  have d := (down t).record further (solves_down q) lg m
  by_cases h : ∃ δ, (up t).Solves q δ
  · obtain ⟨δ,sol⟩ := h
    have u := (up t).record ground sol lf m
    obtain ⟨S,⟨c,_,ad⟩,_,⟨w,hw⟩,au⟩ := (d.and u).exists

    have : NeZero t.d := ⟨t.prime.ne_zero⟩
    obtain ⟨v,hv,e⟩ := lattice_transfer q S a t.d hw Measure.haar
    refine (ad v hv).2.unique (((au w hw).2.scale t.d).congr ?_) c
    intro p hp
    rw [e,gauge_same S a m matchup hf hg hp,mul_assoc]
  · obtain ⟨r,no⟩ := not_forall.mp (mt (hasse q) h)
    obtain ⟨S,⟨c,⟨v,hv⟩,ad⟩,hS⟩ := (d.and (eventually_finset_mem_atTop r)).exists
    obtain ⟨_,hu,e⟩ := (up t).gauge_missing S a m no hS f
    rw [((up t).missing a f h m).2,mul_zero]
    refine Radial.eq_zero ((ad v hv).2.congr_near hu ?_) c
    intro p hp sp
    rw [← gauge_same S a m matchup hf hg hp,e p sp,mul_zero]

theorem twist_down (t : Flight F E) : ⇑(Ade.mapG (down t).σ) = id := by
  funext x
  rw [show (down t).σ = RingHom.id _ from rfl]
  apply GL2.ext <;> exact Geo.map_id _

end Side

open Side

theorem law [GroundFloor] [CFT.Global] : Law := by
  constructor
  intro F E _ _ _ _ t A B f g a ha matchup hf hg levelUp levelDown escUp escDown
  let f' : C_c(_, ℂ) := ⟨⟨f,hf.cont⟩,hf.compact⟩
  let g' : C_c(_, ℂ) := ⟨⟨g,hg.cont⟩,hg.compact⟩
  have lf : Leveled f' := leveled hf levelUp
  have lg : Leveled g' := leveled hg levelDown
  have ground := floorAt E ha
  have further := floorAt F (mul_pos (Nat.cast_pos.mpr t.prime.pos) ha)
  have u := (up t).trace ground lf (by rw [cast_up]; exact escUp)
  have d := (down t).trace further lg (by rw [cast_down]; exact escDown)
  rw [twist_down] at d
  rw [funext (compare_contribution ground further matchup hf hg lf lg)] at d
  exact d.unique (u.mul_left (t.d : ℂ))

end OAI.NumberTheory.RankCircuits.LT.Geo
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Base.Haar -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
namespace Ade
open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

open scoped Pointwise

private def rest (K : Type) [Field K] [NumberField K] (r : Row) : AddSubgroup (Ade K) where
        carrier := {x | x r = 0}
  /- -/ add_mem' := by intro x y hx hy; exact (add_apply ..).trans (by rw [hx,hy,add_zero])
        zero_mem' := zero_apply _
        neg_mem' := by intro x hx; exact (neg_apply ..).trans (by rw [hx,neg_zero])

private local instance : LocallyCompactSpace (rest K r) :=
  (show IsClosed (rest K r : Set (Ade K)) from
    isClosed_eq (continuous_ap _) continuous_const).locallyCompactSpace

private lemma rest_zero (x : rest K r) : x.val r = 0 := x.property

private def join (r : Row) : ContinuousAddEquiv (B K r × rest K r) (Ade K) where
  toFun x := send r x.1 + x.2.val
  invFun y := (y r, ⟨y - send r (y r), (sub_apply ..).trans (by simp)⟩)
  left_inv x := by simp [rest_zero]
  right_inv y := by simp
  map_add' _ _ := by simp [add_add_add_comm]
  continuous_toFun := ((Ade.continuous_send r).comp continuous_fst).add (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := (Ade.continuous_get r).prodMk ((continuous_id.sub ((Ade.continuous_send r).comp (Ade.continuous_get r))).subtype_mk _)

private lemma smul_join (x b : B K r) (t : rest K r) :
    post r x * join r (b,t) = join r (x*b,t) := by
  change post r x * (send r b + t.val) = send r (x*b) + t.val
  apply Ade.ext; intro q
  by_cases h : q = r
  · subst q; simp [rest_zero]
  simp [post_apply_of_ne h, send_apply_of_ne h]

private lemma delta_post (x : (B K r)ˣ) :
    (distribHaarChar (Ade K) (postU r x) : ℝ) = x.val.mass := by
  let μ : Measure (B K r) := addHaar
  let ν : Measure (rest K r) := addHaar
  let ρ := (μ.prod ν).map (join r)
  have : SecondCountableTopology (rest K r) :=
    IsEmbedding.subtypeVal.secondCountableTopology
  have : IsAddHaarMeasure ρ :=
    (join r).toAddEquiv.isAddHaarMeasure_map _ (join r).continuous (join r).symm.continuous
  obtain ⟨s,hs,hs'⟩ := exists_compact_mem_nhds (0 : B K r)
  obtain ⟨t,ht,ht'⟩ := exists_compact_mem_nhds (0 : rest K r)
  have box (a) : ρ (join r '' (a ×ˢ t)) = μ a * ν t := by
    have e : MeasurableEmbedding (join (K:=K) r) :=
      (join r).toHomeomorph.measurableEmbedding
    rw [show ρ = _ from rfl, e.map_apply, Set.preimage_image_eq _ e.injective, prod_prod]
  have move : postU r x • (join r '' (s ×ˢ t)) =
      join r '' (((x.val * ·) '' s) ×ˢ t) := by
    ext
    constructor
    · rintro ⟨_,⟨⟨b,y⟩,⟨hb,hy⟩,rfl⟩,rfl⟩
      exact ⟨(x.val*b,y), ⟨⟨_,hb,rfl⟩,hy⟩, (smul_join ..).symm⟩
    · rintro ⟨⟨_,y⟩,⟨⟨b,hb,rfl⟩,hy⟩,rfl⟩
      exact ⟨_,⟨(b,y),⟨hb,hy⟩,rfl⟩, smul_join ..⟩
  have e := distribHaarChar_mul ρ (postU r x) (join r '' (s ×ˢ t))
  rw [move, box, box, B.measure_mul μ x.isUnit, mul_assoc] at e
  apply (ENNReal.ofReal_eq_ofReal_iff (by positivity) (B.mass_nonneg _)).mp
  rw [ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.mul_left_inj
    (mul_ne_zero (μ.measure_pos_of_mem_nhds hs').ne' (ν.measure_pos_of_mem_nhds ht').ne')
    (ENNReal.mul_lt_top hs.measure_lt_top ht.measure_lt_top).ne).mp e


def box (K : Type) [Field K] [NumberField K] : Set (Ade K) :=
  {x | ∀ r, x r ∈ Metric.closedBall 0 1}

lemma box_compact : IsCompact (box K) :=
  compact_box _ (fun _ => isCompact_closedBall ..)
    (cofinite_row.mpr (Eventually.of_forall (by simp [Metric.mem_closedBall])))

lemma box_mem : box K ∈ 𝓝 (0 : Ade K) :=
  rip.box_mem (fun r => by simpa using Metric.closedBall_mem_nhds (0 : B K r) one_pos)
    (cofinite_row.mpr (Eventually.of_forall fun _ => B.int_ball.le))

lemma box_iff {x : Ade K} : x ∈ box K ↔ ∀ r, ‖x r‖ ≤ 1 := by
  simp [box, Metric.mem_closedBall]

lemma box_mul {x y : Ade K} (hx : x ∈ box K) (hy : y ∈ box K) : x*y ∈ box K := by
  rw [box_iff] at *
  intro r
  rw [mul_apply]
  exact (norm_mul_le _ _).trans (OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (hx _) (norm_nonneg _) (hy _))

private lemma delta_box (x : (Ade K)ˣ) (hx : x.val ∈ box K) (hi : x⁻¹.val ∈ box K) :
    distribHaarChar (Ade K) x = 1 := by
  have e : x • box K = box K :=
    Set.Subset.antisymm (by rintro _ ⟨_,hy,rfl⟩; exact box_mul hx hy)
      (fun _ hy => ⟨_, box_mul hi hy, smul_inv_smul x _⟩)
  exact distribHaarChar_eq_of_measure_smul_eq_mul
    (addHaar.measure_pos_of_mem_nhds box_mem).ne' box_compact.measure_lt_top.ne (by simp [e])

lemma head_getU_post (r : Row) (x : (B K r)ˣ) : getU r (postU r x) = x :=
  Units.ext (post_apply _)

lemma head_getU_post_of_ne {q : Row} (h : q ≠ r) (x : (B K r)ˣ) :
    getU q (postU r x) = 1 :=
  Units.ext (post_apply_of_ne h _)

lemma getU_prod_post (x : ∀ r, (B K r)ˣ) (s : Finset Row) (r : Row) :
    getU r (∏ q ∈ s, postU q (x q)) = if r ∈ s then x r else 1 := by
  rw [map_prod]
  split
  · rename_i hr
    rw [Finset.prod_eq_single_of_mem r hr (fun _ _ h => head_getU_post_of_ne h.symm _), head_getU_post]
  · rename_i hr
    exact Finset.prod_eq_one fun _ h => head_getU_post_of_ne (by rintro rfl; contradiction) _

lemma delta (x : (Ade K)ˣ) : (distribHaarChar (Ade K) x : ℝ) = mass x := by
  have h := eventually_cofinite.mp (lateU x)
  obtain ⟨s,e,ha,hs⟩ := ((mass_head x).and ((eventually_finset_mem_atTop none).and
    (eventually_ge_atTop h.toFinset))).exists
  let y := ∏ r ∈ s, postU r (getU r x)
  let z := x / y
  have hz (r : Row) : ‖(getU r z).val‖ ≤ 1 ∧ ‖(getU r z)⁻¹.val‖ ≤ 1 := by
    rw [show z = x / y from rfl, map_div, show getU r y = _ from getU_prod_post _ _ _]
    split
    · simp
    · rename_i hr
      have hi : getU r x ∈ B.intU K r := by
        by_contra he; exact hr (hs (h.mem_toFinset.mpr he))
      cases r
      · contradiction
      simpa [B.mem_intU] using hi
  have hd := delta_box z (box_iff.mpr fun r => (hz r).1) (box_iff.mpr fun r => (hz r).2)
  rw [e]
  nth_rw 1 [show x = z*y from (div_mul_cancel ..).symm]
  rw [map_mul, hd, one_mul, show y = (∏ r ∈ s, _) from rfl, map_prod, NNReal.coe_prod]
  exact Finset.prod_congr rfl (fun _ _ => delta_post _)

variable (μ : Measure (Ade K)) [IsAddHaarMeasure μ]

lemma measure_smul (x : (Ade K)ˣ) (s : Set (Ade K)) :
    μ (x • s) = ENNReal.ofReal (mass x) * μ s := by
  rw [← distribHaarChar_mul, ← delta, ENNReal.ofReal_coe_nnreal]

lemma measure_mul (x : (Ade K)ˣ) (s : Set (Ade K)) :
    μ ((x.val * ·) '' s) = ENNReal.ofReal (mass x) * μ s :=
  measure_smul μ x s

lemma map_mul_measure (x : (Ade K)ˣ) :
    μ.map (x.val * ·) = ENNReal.ofReal ((mass x)⁻¹) • μ := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs, Measure.smul_apply, smul_eq_mul, ← mass_inv,
    ← measure_smul]
  exact congrArg μ (Set.preimage_smul x s)
end Ade
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Base.Tight -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
namespace Ade
open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

open scoped Pointwise

private lemma blichfeldt {c s : Set (Ade K)} (hc : IsCompact c)
    (h : ∀ x, ∃ a, x + diag a ∈ c)
    (hs : IsCompact s)
    (hμ : addHaar c < addHaar s) :
    ∃ a : Kˣ, diag a.val ∈ s - s := by
  have : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  by_contra! hn
  let t (a : K) := c ∩ (· - diag a) ⁻¹' s
  have hp : Pairwise (Function.onFun Disjoint t) := by
    intro a b e
    refine Set.disjoint_left.mpr fun x ha hb => hn (Units.mk0 (a-b) (sub_ne_zero.mpr e))
      ⟨_, hb.2, _, ha.2, ?_⟩
    rw [Units.val_mk0, map_sub]
    exact sub_sub_sub_cancel_left ..
  have cover : s ⊆ ⋃ a : K, (· + diag a) ⁻¹' t a := by
    intro x hx
    obtain ⟨a,ha⟩ := h x
    exact Set.mem_iUnion.mpr ⟨a,ha,by simpa⟩
  apply hμ.not_ge
  refine (measure_mono cover).trans ((measure_iUnion_le _).trans ?_)
  simp_rw [measure_preimage_add_right]
  rw [← measure_iUnion hp (fun _ => hc.measurableSet.inter (hs.measurableSet.preimage (by fun_prop)))]
  exact measure_mono (Set.iUnion_subset fun _ => Set.inter_subset_left)

lemma dial_mass_limit (K : Type) [Field K] [NumberField K] :
    Tendsto (fun t => mass (dial K t)) atTop atTop := by
  simp_rw [mass_dial]
  exact (tendsto_pow_atTop (Module.finrank_pos (R:=ℚ) (M:=K)).ne').comp Real.tendsto_exp_atTop

lemma big_compact (K : Type) [Field K] [NumberField K]
    (r : ℝ≥0∞) (hr : r < ∞) :
    ∃ s : Set (Ade K), IsCompact s ∧ r < addHaar s := by
  have hp : addHaar (box K) ≠ 0 := (addHaar.measure_pos_of_mem_nhds box_mem).ne'
  have hl := ENNReal.tendsto_ofReal_atTop.comp (dial_mass_limit K)
  obtain ⟨t,ht⟩ := (hl.eventually (lt_mem_nhds (ENNReal.div_lt_top hr.ne hp))).exists
  refine ⟨_, box_compact.smul (dial K t), ?_⟩
  rw [measure_smul]
  exact (ENNReal.div_lt_iff (.inl hp) (.inr hr.ne)).mp ht

lemma reduce (K : Type) [Field K] [NumberField K] (R : ℝ) :
    ∃ s : Set (Ade K), IsCompact s ∧ ∀ x : (Ade K)ˣ, mass x ≤ R →
      ∃ a : Kˣ, (x * diagU a).val ∈ s := by
  obtain ⟨c,hc,h⟩ := cocompact K
  obtain ⟨s,hs,hμ⟩ := big_compact K (ENNReal.ofReal R * addHaar c)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hc.measure_lt_top)
  refine ⟨s-s, by rw [sub_eq_add_neg]; exact hs.add hs.neg, fun x hx => ?_⟩
  have hv : addHaar c < addHaar (x⁻¹ • s) := by
    by_contra! hn
    apply hμ.not_ge
    calc
      _ = ENNReal.ofReal (mass x) * addHaar (x⁻¹ • s) := by rw [← measure_smul, smul_inv_smul]
      _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal hx) hn
  obtain ⟨a,_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,e⟩ := blichfeldt hc h (hs.smul x⁻¹) hv
  refine ⟨a,u,hu,v,hv,?_⟩
  change u-v = x • diag _
  rw [← e, smul_sub, smul_inv_smul, smul_inv_smul]

lemma cocompactU (K : Type) [Field K] [NumberField K] {r : ℝ} (hr : 0 < r) (R : ℝ) :
    ∃ c : Set (Ade K)ˣ, IsCompact c ∧ ∀ x : (Ade K)ˣ, mass x ∈ Set.Icc r R →
      ∃ a : Kˣ, x * diagU a ∈ c := by
  obtain ⟨s,hs,h⟩ := reduce K R
  obtain ⟨t,ht,g⟩ := reduce K r⁻¹
  let d := (fun y : K => diag (y⁻¹)) '' (diag ⁻¹' (s * t))
  have hd : IsCompact d := ((finite_diag (hs.mul ht)).image _).isCompact
  refine ⟨_, Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (hs.prod ((ht.mul hd).image MulOpposite.opHomeomorph.continuous)), fun x hx => ?_⟩
  obtain ⟨a,ha⟩ := h x hx.2
  obtain ⟨b,hb⟩ := g x⁻¹ (by rw [mass_inv]; simpa using one_div_le_one_div_of_le hr hx.1)
  have hd' : (diagU ((a*b)⁻¹)).val ∈ d := by
    refine ⟨(a*b).val, ⟨_,ha,_,hb,?_⟩, (congrArg diag (Units.val_inv_eq_inv_val _).symm)⟩
    exact congrArg Units.val (show x * diagU a * (x⁻¹ * diagU b) = diagU (a*b) by
      rw [mul_mul_mul_comm, mul_inv_cancel, one_mul, map_mul])
  refine ⟨a,ha,(x * diagU a)⁻¹.val, ⟨_,hb,_,hd',?_⟩,rfl⟩
  exact congrArg Units.val (show x⁻¹ * diagU b * diagU ((a*b)⁻¹) = (x * diagU a)⁻¹ by
    rw [map_inv, map_mul, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right, mul_inv])
end Ade
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Match.Dome -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Ade

variable {K : Type} [Field K] [NumberField K]

lemma dome_high (K : Type) [Field K] [NumberField K] {s} (hs : 0 < s) :
    1 < mass (dial K s) := by
  rw [mass_dial]
  exact one_lt_pow₀ (Real.one_lt_exp_iff.mpr hs) Module.finrank_pos.ne'

lemma dome_zpow (x : (Ade K)ˣ) (j : ℤ) : mass (x^j) = mass x ^ j := by
  induction j using Int.induction_on with
  | zero => simp
  | succ j ih =>
    rw [zpow_add, mass_mul, ih, zpow_add₀ (mass_pos x).ne', zpow_one, zpow_one]
  | pred j ih =>
    rw [sub_eq_add_neg,zpow_add,mass_mul,ih,zpow_add₀ (mass_pos x).ne']
    simp

lemma dome (K : Type) [Field K] [NumberField K] {s} (hs : 0 < s) :
    ∃ c : Set (Ade K)ˣ, IsCompact c ∧
      ∀ x, ∃ a, ∃ j : ℤ, diagU a * dial K s ^ j * x ∈ c := by
  let d := dial K s
  obtain ⟨c,hc,k⟩ := cocompactU K zero_lt_one (mass d)
  refine ⟨c,hc,fun x => ?_⟩
  obtain ⟨j,hj,hj'⟩ := exists_mem_Ico_zpow (mass_pos x) (dome_high K hs)
  have e : mass (x / d^j) ∈ Set.Icc 1 (mass d) := by
    have m : 0 < mass d ^ j := zpow_pos (mass_pos _) _
    rw [mass_div,dome_zpow]
    refine ⟨(one_le_div m).mpr hj, (div_le_iff₀ m).mpr ?_⟩
    rw [mul_comm, ← zpow_add_one₀ (mass_pos d).ne']
    exact hj'.le
  obtain ⟨a,ha⟩ := k _ e
  refine ⟨a,-j,?_⟩
  rw [mul_assoc,mul_comm _ x,zpow_neg,mul_comm,←div_eq_mul_inv]
  exact ha

end OAI.NumberTheory.RankCircuits.LT.Ade
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Kernel.Spacing -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Kernel

open XL.Auto GL2 Filter Topology MeasureTheory

variable {K : Type} [Field K] [NumberField K] {s : ℝ}


open scoped Pointwise


lemma collision {X : Type*} [TopologicalSpace X] {C : Set X}
    (hC : IsCompact C) (R : X → X → Prop)
    (h : ∀ x, ∀ᶠ y : X × X in 𝓝 (x,x), R y.1 y.2) :
    ∃ N : ℕ, ∀ f : Fin N → X, (∀ i, f i ∈ C) →
      ∃ i j, i ≠ j ∧ R (f i) (f j) := by
  simp only [nhds_prod_eq] at h
  choose T hT mem using fun x => mem_prod_same_iff.mp (h x)
  obtain ⟨s, -, cover⟩ := hC.elim_nhds_subcover T (fun x _ => hT x)
  refine ⟨s.card + 1, fun f hf => ?_⟩
  have hits i : ∃ x : s, f i ∈ T x := by
    obtain ⟨x, hx, hxi⟩ := Set.mem_iUnion₂.mp (cover (hf i))
    exact ⟨⟨x,hx⟩, hxi⟩
  choose g hg using hits
  obtain ⟨i, j, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
  refine ⟨i,j,ne,mem (g i) (a := (f i, f j)) ⟨hg i, ?_⟩⟩
  rw [e]; exact hg j

variable (K)

lemma rear_dial (n : ℕ) :
    (Ade.dial K s ^ n)⁻¹ = Ade.dial K (-(n*s)) := by
  rw [Ade.base_dial_pow, inv_eq_of_mul_eq_one_right
    (show _ * Ade.dial K (-(n*s)) = 1 by rw [← Ade.dial_add, add_neg_cancel, Ade.dial_zero])]

lemma dial_none (t : ℝ) :
    (Ade.dial K t).val none = algebraMap ℝ (B K none) (Real.exp t) := by
  simp [Ade.dial, Ade.postU]

lemma dial_some (t : ℝ) (p) : (Ade.dial K t).val (some p) = 1 := by
  simp [Ade.dial, Ade.postU, Ade.post_apply_of_ne]

lemma rear_box (n i : ℕ) (hi : (i : ℝ) ≤ Real.exp s ^ n) :
    (Ade.dial K s ^ n)⁻¹.val * Ade.diag (i : K) ∈ Ade.box K := by
  rw [rear_dial]
  apply Ade.box_iff.mpr
  rintro (_|p)
  · rw [Ade.mul_apply, Ade.diag_apply, map_natCast, dial_none,
      ← map_natCast (algebraMap ℝ (B K none)), ← map_mul, norm_algebraMap, norm_one, mul_one,
      Real.norm_eq_abs, abs_of_nonneg (by positivity),
      Real.exp_neg, Real.exp_nat_mul]
    exact (inv_mul_le_one₀ (by positivity)).mpr hi
  · rw [Ade.mul_apply, Ade.diag_apply, map_natCast, dial_some, one_mul]
    exact IsUltrametricDist.norm_natCast_le_one _ _

lemma rear_box_one (hs : 0 < s) (n : ℕ) :
    (Ade.dial K s ^ n)⁻¹.val ∈ Ade.box K := by
  simpa using rear_box K n 1 (s := s)
    (by simpa using one_le_pow₀ (n := n) (Real.one_lt_exp_iff.mpr hs).le)

variable {K}


lemma rear_family (hs : 0 < s) (N : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      ∀ i : Fin N, (Ade.dial K s ^ n)⁻¹.val * Ade.diag (i.val : K) ∈ Ade.box K := by
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_exp_iff.mpr hs)).eventually
    (eventually_ge_atTop (N : ℝ))] with n hn i
  exact rear_box K n i ((Nat.cast_le.mpr i.isLt.le).trans hn)



lemma dial_depart (hs : 0 < s) {C : Set (Ade K)} (hC : IsCompact C) :
    ∀ᶠ n : ℕ in atTop, ∀ y : K,
      (Ade.dial K s : Ade K) ^ n * Ade.diag y ∈ C → y = 0 := by
  let S := Ade.diag ⁻¹' (Ade.box K * C)
  have := (Ade.finite_diag (Ade.box_compact.mul hC)).fintype
  let N := Fintype.card S + 1
  filter_upwards [rear_family (K := K) hs N] with n hn y hy
  have mem (i : Fin N) : (i.val : K) * y ∈ S := by
    refine ⟨_, hn i, _, hy, ?_⟩
    beta_reduce
    rw [mul_mul_mul_comm, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, one_mul, map_mul]
  obtain ⟨i,j,hij,e⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => (⟨_, mem i⟩ : S)) (by simp [N])
  by_contra h
  exact hij (Fin.ext (Nat.cast_injective (mul_right_cancel₀ h (congrArg Subtype.val e))))

variable (K)

private lemma wall_id (hs : 0 < s) :
    ∀ᶠ x : (GL2 (Ade K)) in 𝓝 1, ∀ γ, wall K s γ = x → γ = 1 := by
  
  let r := Ade.mass (Ade.dial K s)
  have hr : 1 < r := Ade.dome_high K hs
  have hm : ∀ᶠ x : (GL2 (Ade K)) in 𝓝 1, Ade.mass x.det ∈ Set.Ioo (r ^ (-1:ℤ)) (r ^ (1:ℤ)) := by
    apply (Ade.continuous_mass.comp continuous_det).continuousAt.eventually
    exact Ioo_mem_nhds (by simpa using inv_lt_one_of_one_lt₀ hr) (by simpa)
  have aux {f : (GL2 (Ade K)) → Ade K} (hf : Continuous f) :
      ∀ᶠ x : (GL2 (Ade K)) in 𝓝 1, ∀ y, Ade.diag y = f x - f 1 → y = 0 := by
    have h := (hf.sub (continuous_const (y := f 1))).tendsto 1
    simp only [Pi.sub_apply, sub_self] at h
    exact h.eventually (Ade.isolated K)
  filter_upwards [hm, aux continuous_a, aux continuous_b, aux continuous_c,
    aux continuous_d]
  rintro _ hm ha hb hc hd ⟨g,j⟩ rfl
  let k := Multiplicative.toAdd j
  rw [wall_apply, map_mul, det_scalar, det_map, Ade.mass_mul] at hm
  change Ade.mass ((Ade.dial K s ^ k)^2) * Ade.mass (Ade.diagU g.det) ∈ _ at hm
  rw [Ade.mass_diag, mul_one, sq, ← zpow_add, Ade.dome_zpow] at hm
  have h1 : -1 < k + k := (zpow_right_strictMono₀ hr).lt_iff_lt.mp hm.1
  have h2 : k + k < 1 := (zpow_right_strictMono₀ hr).lt_iff_lt.mp hm.2
  have : j = 1 := show k = 0 by omega
  subst j
  rw [wall_main] at ha hb hc hd
  refine Prod.ext (show g = 1 from GL2.ext ?_ ?_ ?_ ?_) rfl
  · exact sub_eq_zero.mp (ha _ (by simp))
  · exact sub_eq_zero.mp (hb _ (by simp))
  · exact sub_eq_zero.mp (hc _ (by simp))
  · exact sub_eq_zero.mp (hd _ (by simp))

lemma wall_injective (hs : 0 < s) : Function.Injective (wall K s) := by
  intro γ δ h
  exact div_eq_one.mp ((wall_id K hs).self_of_nhds _ (by rw [map_div, h, div_self']))

variable {K}

lemma wall_discrete (hs : 0 < s) {C : Set (GL2 (Ade K))} (hC : IsCompact C) :
    (wall K s ⁻¹' C).Finite := by
  obtain ⟨N, hN⟩ := collision hC
    (fun x y => ∀ γ, wall K s γ = x / y → γ = 1) (by
      intro x
      have h := (continuous_fst.div' continuous_snd).tendsto (x,x)
      simp only [Pi.div_apply, div_self'] at h
      exact h.eventually (wall_id K hs))
  by_contra hi
  let f := Set.Infinite.natEmbedding _ hi
  obtain ⟨i, j, ne, h⟩ := hN (fun i => wall K s (f i)) (fun i => (f i).property)
  exact ne (Fin.ext (f.injective (Subtype.ext (div_eq_one.mp (h _ (map_div ..))))))


end OAI.NumberTheory.RankCircuits.LT.Kernel
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Kernel.Tower -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Kernel

open XL.Auto GL2 Filter Topology MeasureTheory

variable {K : Type} [Field K] [NumberField K] {s : ℝ}


open scoped Pointwise

lemma through (x : Ade K) (u : (Ade K)ˣ) :
    upper x * diagA u = diagA u * upper (u⁻¹.val * x) := by
  apply GL2.ext <;> simp



private def ladder (s : ℝ) (x : Ade K) (n : ℤ) : (GL2 (Ade K)) :=
  upper x * diagA (Ade.dial K s ^ n)

private lemma weak (K : Type) [Field K] [NumberField K] {s : ℝ} (hs : 0 < s) :
    ∃ C : Set (GL2 (Ade K)), IsCompact C ∧
      ∀ g, ∃ γ n x, ∃ c ∈ C, g = wall K s γ * ladder s x n * c ∧
        ∃ z, ∃ ρ : Kˣ, wall K s γ = scalar z * diagA (Ade.diagU ρ) := by
  let d := Ade.dial K s
  obtain ⟨B, hB, dome⟩ := Ade.dome K hs
  have scale u : ∃ ρ, ∃ n : ℤ, ∃ v ∈ B, u = Ade.diagU ρ * d ^ n * v := by
    obtain ⟨r, j, h⟩ := dome u
    refine ⟨r⁻¹,-j,_,h, ?_⟩
    rw [map_inv, zpow_neg, ← mul_inv, inv_mul_cancel_left]
  obtain ⟨A, hA, spin⟩ := Ade.weak_iwasawa K
  refine ⟨_, ((hB.image continuous_diagA).mul
    (hB.image continuous_scalar)).mul hA.inv, fun g => ?_⟩
  obtain ⟨k,hk,e⟩ := spin g
  obtain ⟨t,u,m,tri⟩ := GL.triangular e
  obtain ⟨ρ,n,v,hv,rfl⟩ := scale u
  obtain ⟨p,j,w,hw,rfl⟩ := scale m
  let z := Ade.diagU p * d ^ j
  let γ : Latch K := (scalar p * diagA ρ, Multiplicative.ofAdd j)
  have wall_eq : wall K s γ = scalar z * diagA (Ade.diagU ρ) := by
    dsimp [γ,z]
    rw [wall_apply]
    dsimp
    rw [map_mul, map_scalar, map_diagA, ← mul_assoc, ← map_mul, mul_comm _ (d ^ j)]
    rfl
  let x := (Ade.diagU ρ)⁻¹.val * t
  refine ⟨γ,n,x,diagA v * scalar w * k⁻¹,
    Set.mul_mem_mul (Set.mul_mem_mul ⟨_,hv,rfl⟩ ⟨_,hw,rfl⟩) (Set.inv_mem_inv.mpr hk),
    ?_, z,ρ,wall_eq⟩
  rw [wall_eq, ladder, ← mul_assoc _ _ k⁻¹, ← mul_assoc _ _ (scalar w),
      eq_mul_inv_iff_mul_eq, tri, mul_assoc _ (upper t), map_mul, mul_assoc,
      (scalar_commute _ w).eq, map_mul diagA, map_mul diagA]
  simp only [← mul_assoc]
  rw [mul_assoc _ (upper t), through, ← mul_assoc]



private lemma tiny_row (hs : 0 < s) {P : Ade K × Ade K → Prop}
    (h : ∀ᶠ v in 𝓝 0, P v) :
    ∀ᶠ j : ℕ in atTop,
      ∀ x, ∃ R : GL2 K,
        P (((GL2.map (Ade.diag (K := K))) R * ladder s x (-j)).c, ((GL2.map (Ade.diag (K := K))) R * ladder s x (-j)).d) := by
  obtain ⟨B,hB,b⟩ := Ade.cocompact K
  obtain ⟨N, col⟩ := collision (Ade.box_compact.prod hB) (fun u v => P (u-v)) (by
    intro x
    have q := (continuous_fst.sub continuous_snd).tendsto (x,x)
    simp only [Pi.sub_apply, sub_self] at q
    exact q.eventually h)
  filter_upwards [rear_family (K := K) hs N] with j hj x
  let a (i : Fin N) := (i.val : K)
  choose r hr using fun i => b (Ade.diag (a i) * x)
  let d := (Ade.dial K s ^ j)⁻¹.val
  obtain ⟨i,k,ne,hit⟩ := col (fun i =>
    (d * Ade.diag (a i), Ade.diag (a i) * x + Ade.diag (r i))) (fun i => ⟨hj i, hr i⟩)
  have ha : a i ≠ a k := fun e => ne (Fin.ext (Nat.cast_injective e))
  let R : GL2 K := ⟨0, -1, a i - a k, r i - r k, by simp [sub_ne_zero.mpr ha]⟩
  refine ⟨R, ?_⟩
  convert hit using 1
  rw [ladder, zpow_neg, zpow_natCast]
  unfold d
  generalize (Ade.dial K s ^ j)⁻¹ = e
  ext1 <;> simp [R] <;> ring


private def guardVal (v : Ade K × Ade K) (b : (GL2 (Ade K)) × Ade K) : Ade K :=
  (v.1 * b.1.b + v.2 * b.1.d)^2 * b.2 * b.1.det⁻¹.val

private lemma guarded {S : Set ((GL2 (Ade K)) × Ade K)} (hS : IsCompact S) :
    ∀ᶠ v : Ade K × Ade K in 𝓝 0,
      ∀ b ∈ S, ∀ y : K, Ade.diag y = guardVal v b → y = 0 := by
  apply hS.eventually_forall_of_forall_eventually
  intro b _
  have c : Continuous (fun p : _ × _ => guardVal (K := K) p.1 p.2) := by
    unfold guardVal
    exact Continuous.mul ((((continuous_fst.fst.mul (GL2.continuous_b.comp continuous_snd.fst)).add (continuous_fst.snd.mul (GL2.continuous_d.comp continuous_snd.fst))).pow 2).mul continuous_snd.snd)
      (Units.continuous_val.comp (continuous_det.comp continuous_snd.fst).inv)
  have h := c.tendsto (0,b)
  rw [show guardVal 0 b = 0 by simp [guardVal]] at h
  exact h.eventually (Ade.isolated K)


private lemma guard_identity {n m : ℤ} {x y : Ade K} {R : GL2 K} {b : (GL2 (Ade K))} {ρ : Kˣ} {z}
    (eqn : (GL2.map (Ade.diag (K := K))) R * ladder s x n * b =
      scalar z * diagA (Ade.diagU ρ) * ladder s y m) :
    Ade.diag (R.det / ρ).val =
      guardVal (((GL2.map (Ade.diag (K := K))) R * ladder s x n).c, ((GL2.map (Ade.diag (K := K))) R * ladder s x n).d)
        (b, (Ade.dial K s ^ (m-n)).val) := by
  have hz : (scalar z * diagA (Ade.diagU ρ) * ladder s y m).d = z.val := by
    rw [ladder]
    generalize Ade.dial K s ^ m = t
    simp
  dsimp only [guardVal]
  rw [← GL2.mul_d, eqn, hz]
  let a := Ade.dial K s
  refine congrArg Units.val (show Ade.diagU (R.det / ρ) = z^2 * a^(m-n) * b.det⁻¹ from ?_)
  have e : Ade.diagU R.det * a^n * b.det = z^2 * Ade.diagU ρ * a^m := by
    have h := congrArg (⇑GL2.det) eqn
    simp only [ladder, map_mul, det_map, det_upper, det_diagA, one_mul, det_scalar] at h
    exact h
  rw [map_div, div_eq_iff_eq_mul, zpow_sub]
  calc
    _ = z^2 * Ade.diagU ρ * a^m * b.det⁻¹ * (a^n)⁻¹ := by rw [← e]; group
    _ = _ := by
      rw [mul_right_comm _ b.det⁻¹, mul_assoc, mul_assoc, mul_assoc,
        mul_comm (Ade.diagU ρ)]
      simp only [mul_assoc]


set_option maxHeartbeats 600000 in
private lemma improved (hs : 0 < s) :
    ∃ C : Set (GL2 (Ade K)), ∃ L : ℕ, IsCompact C ∧
      ∀ g, ∃ n ≥ -(L : ℤ), ∃ γ x, ∃ c ∈ C,
        g = wall K s γ * ladder s x n * c := by
  obtain ⟨C,hC,weakRep⟩ := weak K hs
  obtain ⟨L,hL⟩ := eventually_atTop.mp
    (tiny_row hs (guarded ((hC.mul hC.inv).prod Ade.box_compact)))
  refine ⟨C,L,hC,fun g => ?_⟩
  let P (n : ℤ) := ∃ γ x, ∃ c ∈ C, g = wall K s γ * ladder s x n * c
  change ∃ n ≥ -(L : ℤ), P n
  by_contra! bad
  have bound (n) (h : P n) : n ≤ -(L : ℤ) :=
    (not_le.mp fun e => bad n e h).le
  have existsP : ∃ n, P n := by
    obtain ⟨γ,n,x,c,hc,e,-⟩ := weakRep g
    exact ⟨n,γ,x,c,hc,e⟩
  obtain ⟨n,hn,maximal⟩ := Int.exists_greatest_of_bdd ⟨_,bound⟩ existsP
  have low := bound n hn
  obtain ⟨γ,x,c,hc,e⟩ := hn
  have get := hL (-n).toNat (by omega) x
  rw [show -((-n).toNat : ℤ) = n by omega] at get
  obtain ⟨R,hR⟩ := get
  obtain ⟨δ,m,y,c',hc',e',z,ρ,w⟩ := weakRep ((GL2.map (Ade.diag (K := K))) R * ladder s x n * c)
  have pm : P m := by
    refine ⟨γ * (R,1)⁻¹ * δ, y, c', hc', ?_⟩
    rw [map_mul, map_mul, map_inv, wall_main, mul_assoc _ (wall K s δ),
      mul_assoc _ _ c', ← e', e]
    group
  have lower := maximal m pm
  have box : (Ade.dial K s ^ (m-n)).val ∈ Ade.box K := by
    rw [show m-n = -((n-m).toNat : ℤ) by omega, zpow_neg, zpow_natCast]
    exact rear_box_one K hs _
  rw [w, ← mul_inv_eq_iff_eq_mul, mul_assoc _ c] at e'
  exact (R.det / ρ).ne_zero (hR _
    ⟨Set.mul_mem_mul hc (Set.inv_mem_inv.mpr hc'), box⟩
    _ (guard_identity e'))

variable (K)

lemma tower (hs : 0 < s) :
    ∃ C : Set (GL2 (Ade K)), IsCompact C ∧ ∀ g,
      ∃ γ, ∃ n : ℕ, ∃ c ∈ C, g = wall K s γ * diagA (Ade.dial K s ^ n) * c := by
  obtain ⟨C,L,hC,rep⟩ := improved (K := K) hs
  obtain ⟨B,hB,pick⟩ := Ade.cocompact K
  let d := Ade.dial K s
  let shift := diagA (d ^ (-(L : ℤ)))
  refine ⟨_, (((Ade.box_compact.mul hB).image continuous_upper).mul
    (isCompact_singleton (x := shift))).mul hC, fun g => ?_⟩
  obtain ⟨m,hm,γ,x,c,hc,e⟩ := rep g
  let n := (m+L).toNat
  obtain ⟨a,ha⟩ := pick x
  let y := (d^n)⁻¹.val * (x + Ade.diag a)
  have pass : ladder s x m =
      upper (Ade.diag (-a)) * ((diagA (d^n) * upper y) * shift) := by
    rw [ladder, ← through, ← mul_assoc, ← mul_assoc, ← upper_add, map_neg,
/- -/ add_comm x, neg_add_cancel_left, mul_assoc]
    rw [show m = (n : ℤ) + (-(L : ℤ)) by dsimp [n]; omega,
      zpow_add, zpow_natCast, map_mul]
  refine ⟨γ * (upper (-a), 1), n, upper y * shift * c,
    Set.mul_mem_mul (Set.mul_mem_mul
      ⟨_,Set.mul_mem_mul (rear_box_one K hs n) ha,rfl⟩ rfl) hc, ?_⟩
  rw [e, pass, map_mul, wall_main, map_upper]
  simp only [d, mul_assoc]

end OAI.NumberTheory.RankCircuits.LT.Kernel
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Kernel.Carpet -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Kernel

open Filter Topology MeasureTheory
open scoped ENNReal

variable {G Γ : Type} [Group Γ] [Group G] [TopologicalSpace G]
  [MeasurableSpace G]


structure Carpet (p : Γ →* G) where
  w : G → ℝ≥0∞
  meas : Measurable w
  pos (x : G) : w x ≠ 0
  total (x : G) : ∑' γ, w (p γ * x) = 1

variable [Countable Γ] [BorelSpace G] [IsTopologicalGroup G]

namespace Carpet

lemma exists_carpet [T2Space G] [SigmaCompactSpace G] (p : Γ →* G)
    (hd : ∀ C : Set G, IsCompact C → (p ⁻¹' C).Finite) : Nonempty (Carpet p) := by
  
  let T (f : G → ℝ≥0∞) x := ∑' γ, f (p γ * x)
  let N (f : G → ℝ≥0∞) x := f x / T f x
  have nm (f) (h : Measurable f) : Measurable (N f) :=
    h.div (Measurable.tsum fun γ =>
      h.comp (continuous_const.mul continuous_id').measurable)
  have total f x : T (N f) x = T f x / T f x := by
    have eqn (γ : Γ) : T f (p γ * x) = T f x := by
      simpa [T, mul_assoc] using (Equiv.mulRight γ).tsum_eq (fun δ => f (p δ * x))
    change (∑' γ, f (p γ * x) / _) = _
    simp only [eqn, div_eq_mul_inv, ENNReal.tsum_mul_right]
    rfl

  
  obtain ⟨C, hc, hall⟩ := isSigmaCompact_univ (X := G)
  let I i := (C i).indicator (fun _ => (1 : ℝ≥0∞))
  have fin (i) (x) : T (I i) x ≠ ∞ := by
    have h := hd _ ((hc i).image (f := fun y => y * x⁻¹) (by fun_prop))
    unfold T
    rw [tsum_eq_sum (s := h.toFinset)]
    · rw [ENNReal.sum_ne_top]
      intro γ _
      by_cases hγ : p γ * x ∈ C i <;> simp [I, hγ]
    · intro γ hγ
      apply Set.indicator_of_notMem
      intro hi
      exact hγ (h.mem_toFinset.mpr ⟨_, hi, mul_inv_cancel_right _ _⟩)

  
  let r : ℝ≥0∞ := 2⁻¹
  let f x := ∑' i : ℕ, N (I i) x * r ^ i
  have mf : Measurable f := Measurable.tsum fun i =>
    (nm _ (measurable_const.indicator (hc i).measurableSet)).mul_const _
  have pf x : 0 < f x := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hall.symm ▸ Set.mem_univ x)
    refine lt_of_lt_of_le ?_ (ENNReal.le_tsum i)
    exact ENNReal.mul_pos (ENNReal.div_pos (by simp [I, hi]) (fin i x)).ne' (by simp [r])
  have ff x : T f x ≠ ∞ := by
    simp only [T, f]
    rw [ENNReal.tsum_comm]
    simp_rw [ENNReal.tsum_mul_right]
    change (∑' i, T (N (I i)) x * r ^ i) ≠ ∞
    refine ne_top_of_le_ne_top (b := ∑' i : ℕ, r ^ i) ?_ (ENNReal.tsum_le_tsum ?_)
    · simp [ENNReal.tsum_geometric, r]
    · intro i
      rw [total]
      exact mul_le_of_le_one_left' ENNReal.div_self_le_one
  refine ⟨N f, nm f mf, fun x => (ENNReal.div_pos (pf x).ne' (ff x)).ne', fun x => ?_⟩
  change T (N f) x = 1
  rw [total, ENNReal.div_self _ (ff x)]
  exact (lt_of_lt_of_le (pf _) (ENNReal.le_tsum (f := fun γ => f (p γ * x)) 1)).ne'

variable {p : Γ →* G} (c : Carpet p) (μ : Measure G)

def area : Measure G := μ.withDensity c.w

omit [Countable Γ] [BorelSpace G] [IsTopologicalGroup G] in
lemma positive [μ.IsOpenPosMeasure] : (c.area μ).IsOpenPosMeasure := by
  have hab : μ ≪ c.area μ := withDensity_absolutelyContinuous' c.meas.aemeasurable
    (Eventually.of_forall c.pos)
  exact ⟨fun U ho hne hz => (ho.measure_pos μ hne).ne' (hab hz)⟩

variable [μ.IsMulLeftInvariant]

lemma sum_lintegral {f : G → ℝ≥0∞} (hf : Measurable f) :
    (∑' γ, ∫⁻ x, f (p γ * x) ∂(c.area μ)) = ∫⁻ x, f x ∂μ := by
  have term γ :
      (∫⁻ x, f (p γ * x) ∂(c.area μ)) = ∫⁻ x, c.w (p (γ⁻¹) * x) * f x ∂μ := by
    rw [area, lintegral_withDensity_eq_lintegral_mul _ c.meas (by fun_prop)]
    rw [← lintegral_mul_left_eq_self (μ := μ) _ (p γ)⁻¹]
    simp
  simp_rw [term]
  refine ((Equiv.inv Γ).tsum_eq fun γ => ∫⁻ x, c.w (p γ * x) * f x ∂μ).trans ?_
  rw [← lintegral_tsum]
  · simp_rw [ENNReal.tsum_mul_right, c.total, one_mul]
  · intro γ
    have := c.meas
    fun_prop

lemma unfold_nonneg {f : G → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, ∑' γ, f (p γ * x) ∂(c.area μ)) = ∫⁻ x, f x ∂μ := by
  rw [lintegral_tsum, c.sum_lintegral μ hf]
  exact fun γ => by fun_prop

set_option maxHeartbeats 600000 in
lemma unfolds {f : G → ℂ} (hf : Measurable f) (hi : Integrable f μ) :
    Integrable (fun x => ∑' γ, f (p γ * x)) (c.area μ) ∧
    (∫ x, ∑' γ, f (p γ * x) ∂(c.area μ)) = ∫ x, f x ∂μ := by
  have habs : (∫⁻ x, ∑' γ, ‖f (p γ * x)‖ₑ ∂(c.area μ)) < ∞ :=
    lt_of_eq_of_lt (c.unfold_nonneg μ (f := fun x => ‖f x‖ₑ) hf.enorm) hi.2
  refine ⟨⟨(Measurable.tsum (fun γ => by fun_prop)).aestronglyMeasurable,
    lt_of_le_of_lt (lintegral_mono fun _ => enorm_tsum_le_tsum_enorm) habs⟩, ?_⟩
  rw [lintegral_tsum (fun _ => by fun_prop)] at habs
  rw [integral_tsum (fun _ => Measurable.aestronglyMeasurable (by fun_prop)) habs.ne]
  let ν γ := Measure.map (p γ * ·) (c.area μ)
  have eqn : Measure.sum ν = μ := by
    refine Measure.ext_of_lintegral _ (fun F hF => ?_)
    rw [lintegral_sum_measure, ← c.sum_lintegral μ hF]
    exact tsum_congr (fun _ => lintegral_map hF (by fun_prop))
  calc
    _ = ∑' γ, ∫ x, f x ∂(ν γ) := tsum_congr fun _ =>
      (integral_map (by fun_prop) hf.aestronglyMeasurable).symm
    _ = _ := by rw [← integral_sum_measure (by simpa [eqn] using hi), eqn]

variable [μ.IsMulRightInvariant]

lemma right_nonneg {f : G → ℝ≥0∞} (hf : Measurable f)
    (hp : ∀ γ x, f (p γ * x) = f x) (g : G) :
    (∫⁻ x, f (x * g) ∂(c.area μ)) = ∫⁻ x, f x ∂(c.area μ) := by
  have := c.meas
  calc
    _ = ∫⁻ x, c.w x * f (x * g) ∂μ := lintegral_withDensity_eq_lintegral_mul μ c.meas (by fun_prop)
    _ = ∫⁻ x, c.w (x * g⁻¹) * f x ∂μ := by
      rw [← lintegral_mul_right_eq_self _ g⁻¹]
      simp
    _ = _ := by
      rw [← c.unfold_nonneg μ (by fun_prop)]
      simp_rw [hp, mul_assoc, ENNReal.tsum_mul_right, c.total, one_mul]

lemma right {f : G → ℂ} (hf : Measurable f) (hp : ∀ γ x, f (p γ * x) = f x) (g : G) :
    (∫ x, f (x * g) ∂(c.area μ)) = ∫ x, f x ∂(c.area μ) := by
  have hf' : Measurable (fun x => f (x * g)) := by fun_prop
  have eqn : Measure.map (fun x => f (x * g)) (c.area μ) = Measure.map f (c.area μ) := by
    refine Measure.ext_of_lintegral _ (fun F hF => ?_)
    rw [lintegral_map hF hf', lintegral_map hF hf]
    exact c.right_nonneg μ (hF.comp hf) (fun γ x => congrArg F (hp γ x)) g
  refine (integral_map hf'.aemeasurable measurable_id.aestronglyMeasurable).symm.trans ?_
  rw [eqn]
  exact integral_map hf.aemeasurable measurable_id.aestronglyMeasurable

end Carpet

end OAI.NumberTheory.RankCircuits.LT.Kernel
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Kernel.Floor -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Kernel

open XL.Auto GL2 Filter Topology MeasureTheory

variable {K : Type} [Field K] [NumberField K] {s : ℝ}


open scoped ENNReal Pointwise



private lemma majorant (hs : 0 < s) :
    ∃ F : (GL2 (Ade K)) → ℝ≥0∞, Measurable F ∧ (∫⁻ x, F x ∂Measure.haar) < ∞ ∧
      ∀ x, 1 ≤ ∑' γ, F (wall K s γ * x) := by
  obtain ⟨C,hC,rep⟩ := tower K hs
  let D := (upper '' Ade.box K) * C
  have hD : IsCompact D := (Ade.box_compact.image continuous_upper).mul hC
  let q := ENNReal.ofReal (Real.exp s)⁻¹
  have hq : q < 1 := ENNReal.ofReal_lt_one.mpr
    (inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr hs))
  let a := Ade.dial K s
  let I (n : ℕ) := D.indicator (fun _ => q ^ n)
  let f (n : ℕ) x := I n ((diagA (a^n))⁻¹ * x)
  have mf n : Measurable (f n) :=
    (measurable_const.indicator hD.measurableSet).comp
      (measurable_const.mul measurable_id')
  let F x := ∑' n, f n x
  refine ⟨F, Measurable.tsum mf, ?_, fun x => ?_⟩
  · have mass n : (∫⁻ x, f n x ∂Measure.haar) = q ^ n * Measure.haar D :=
      (lintegral_mul_left_eq_self (I n) _).trans
        (lintegral_indicator_const hD.measurableSet _)
    unfold F
    rw [lintegral_tsum (fun n => (mf n).aemeasurable)]
    simp_rw [mass]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hq))
      hD.measure_lt_top
  obtain ⟨γ,n,c,hc,e⟩ := rep x
  let M := ⌈Real.exp s ^ n⌉₊
  let lift (i : Fin M) : Latch K := (upper (i.val : K), 1) * γ⁻¹
  have inj : Function.Injective lift := by
    intro i j h
    exact Fin.ext (Nat.cast_injective
      (show (i.val : K) = j.val by
        simpa using congrArg (fun p : Latch K => p.1.b) (mul_right_cancel h)))
  calc
    1 ≤ M * q ^ n := by
      have h : 1 ≤ (M : ℝ) * (Real.exp s)⁻¹ ^ n := by
        rw [inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
        exact Nat.le_ceil _
      have r := ENNReal.ofReal_le_ofReal h
      rw [ENNReal.ofReal_one, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
        ENNReal.ofReal_pow (by positivity)] at r
      exact r
    _ = ∑' _ : Fin M, q ^ n := by simp
    _ ≤ ∑' i, F (wall K s (lift i) * x) := ENNReal.tsum_le_tsum fun i => by
      refine le_trans ?_ (ENNReal.le_tsum n)
      unfold f I
      rw [Set.indicator_of_mem]
      dsimp only [lift]
      rw [e, map_mul, wall_main, map_upper, map_inv]
      simp only [mul_assoc, inv_mul_cancel_left]
      rw [← mul_assoc _ _ c, through, mul_assoc _ _ c, inv_mul_cancel_left]
      exact Set.mul_mem_mul
        ⟨_, rear_box K n i.val (Nat.lt_ceil.mp i.isLt).le, rfl⟩ hc
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective inj (fun δ => F (wall K s δ * x))

theorem groundFloor : GroundFloor := by
  constructor
  intro K _ _ s hs
  refine {
    toRoomSpec := room_spec K ?_
    discrete := wall_discrete hs
    injective := wall_injective K hs
    siegel := tower K hs
    depart := dial_depart hs }
  have := countableLatch K
  obtain ⟨c⟩ := Carpet.exists_carpet (wall K s) (fun _ => wall_discrete hs)
  refine ⟨c.area Measure.haar, {
    light := ⟨?_⟩
    openPos := c.positive _
    unfolds := fun hc h => c.unfolds _ hc.measurable (hc.integrable_of_hasCompactSupport h)
    right := fun hc hp _ => c.right _ hc.measurable hp }⟩
  obtain ⟨F,hF,h,dom⟩ := majorant (K := K) hs
  rw [← c.unfold_nonneg _ hF] at h
  have := lt_of_le_of_lt (lintegral_mono dom) h
  simpa using this

end OAI.NumberTheory.RankCircuits.LT.Kernel
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Holo.Halo -/
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Amp
open Filter Topology
open scoped BigOperators
open scoped Classical
open Finset

section

structure Arc {X : Type*} [TopologicalSpace X] (m : X → X → X)
    (A : Amp X) (P : (X → ℂ) → Prop) : Prop where
  bound : ∃ C, IsCompact C ∧ A.Bound 1 C
  mirror : A.mirror = A
  mass : A (fun _ => 1) = 1
  shift : ∀ {f}, Continuous f → P f → ∀ g : X, A (fun x => f (m g x)) = A f
  pos : ∀ {f}, Continuous f → P f → (∀ x, 0 ≤ (f x).re) →
    (∃ x, 0 < (f x).re) → 0 < (A f).re
  nonneg : ∀ {f}, Continuous f → (∀ x, 0 ≤ (f x).re) → 0 ≤ (A f).re

abbrev Halo {X : Type*} [Mul X] [TopologicalSpace X] (A : Amp X) (P : (X → ℂ) → Prop) : Prop := @Arc X _ (· * ·) A P
abbrev Holo {X : Type*} [Add X] [TopologicalSpace X] (A : Amp X) (P : (X → ℂ) → Prop) : Prop := @Arc X _ (· + ·) A P

end

variable {X : Type*} [CommGroup X]

lemma eb {I : Type} [Fintype I] [Nonempty I] {f : I → ℂ} {B : ℝ} (h : ∀ i, ‖f i‖ ≤ B) :
    ‖𝔼 i, f i‖ ≤ B :=
  (RCLike.norm_expect_le (K := ℂ)).trans (expect_le univ_nonempty fun i _ => h i)

lemma cube (n : ℕ) (s : Finset X) :
    ∃ (I : Type) (_ : Nonempty I) (_ : Fintype I) (r : I → X),
      ∀ x ∈ s, ∀ (f : X → ℂ) B, (∀ y, ‖f y‖ ≤ B) →
        ‖𝔼 i, (f (x * r i) - f (r i))‖ ≤ (B+B)/↑(n+1) := by
  induction s using Finset.induction_on with
  | empty =>
      exact ⟨Unit, inferInstance, inferInstance, 1, by simp⟩
  | @insert g s _ ih =>
      obtain ⟨I, hI, eI, r, h⟩ := ih
      refine ⟨Fin (n+1) × I, inferInstance, inferInstance, fun i => g^i.1.val * r i.2, ?_⟩
      intro x hx f B hb
      rw [← univ_product_univ, expect_product]
      rcases mem_insert.mp hx with rfl|hx
      · rw [expect_comm]; apply eb; intro i
        simp only [← mul_assoc, ← pow_succ']
        rw [expect_eq_sum_div_card, card_univ, Fintype.card_fin]
        rw [Fin.sum_univ_eq_sum_range (fun k => f (x^(k+1) * r i) - f (x^k * r i)), sum_range_sub (fun k => f (x^k * r i))]
        rw [norm_div, Complex.norm_natCast]
        gcongr
        exact (norm_sub_le ..).trans (add_le_add (hb _) (hb _))
      apply eb; intro i; simp only [mul_left_comm x (g^i.val)]
      exact h x hx (fun y => f (g^i.val * y)) B (fun _ => hb _)

variable [TopologicalSpace X] [IsTopologicalGroup X]

lemma exists_halo {P : (X → ℂ) → Prop}
    (C : Set X) (hc : IsCompact C)
    (cover : ∀ x, ∃ y ∈ C, ∀ f, P f → ∀ z, f (z*x)=f (z*y)) :
    ∃ A : Amp X, A.Halo P := by
  choose p hp he using cover
  let D := ℕ × Finset X
  choose I hI eI r hr using fun d : D => cube d.1 d.2
  let l := Ultrafilter.of (atTop (α := D))
  let m (f : X → ℂ) (d : D) := 𝔼 i, f (p (r d i))
  have bnd {f : X → ℂ} (hf : Continuous f) :=
    hc.exists_bound_of_continuousOn hf.continuousOn
  have conv (f) (hf : Continuous f) : ∃ z, Tendsto (m f) l (𝓝 z) := by
    obtain ⟨B, hB⟩ := bnd hf
    have u (d) : m f d ∈ Metric.closedBall 0 B := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact eb fun _ => hB _ (hp _)
    obtain ⟨z, _, e⟩ := (isCompact_closedBall (0:ℂ) B).ultrafilter_le_nhds (l.map (m f))
      (le_principal_iff.mpr (show _ ∈ Filter.map _ _ from mem_map.mpr
        (Eventually.of_forall u)))
    exact ⟨z, e⟩
  choose! Z hZ using conv
  have bd : Estimate Z 1 C := by
    refine ⟨zero_le_one, ?_⟩
    intro _ hf B _ hB; rw [one_mul]
    exact le_of_tendsto (hZ _ hf).norm (Eventually.of_forall fun d => eb fun _ => hB _ (hp _))
  let A := build Z (by
    refine ⟨?_, ?_, 1, C, hc, bd⟩
    · intro _ _ hf hg; apply tendsto_nhds_unique (hZ _ (by fun_prop))
      simpa only [m, expect_add_distrib] using (hZ _ hf).add (hZ _ hg)
    · intro c _ hf; apply tendsto_nhds_unique (hZ _ (by fun_prop))
      simpa only [m, ← mul_expect] using (hZ _ hf).const_mul c)
  have hA {f} (hf : Continuous f) : Tendsto (m f) l (𝓝 (A f)) := by
    rw [show A f = Z f from build_apply _ hf]
    exact hZ _ hf
  have shift {f} (hf : Continuous f) (hP : P f) (g) :
      A (fun x => f (g*x)) = A f := by
    obtain ⟨B, hB⟩ := bnd hf
    have left (d) : m (fun x => f (g*x)) d = 𝔼 i, f (g*r d i) :=
      by simp only [m, ← he _ f hP g]
    have e (x) : f (p x) = f x := by simpa using (he x f hP 1).symm
    have ht : Tendsto (fun d : D => d.1+1) l (atTop (α := ℕ)) := by
      rw [tendsto_atTop]
      intro n
      apply Ultrafilter.of_le
      filter_upwards [eventually_ge_atTop ((n, ∅): D)] with d hd
      exact hd.1.trans (Nat.le_succ _)
    apply sub_eq_zero.mp; apply norm_le_zero_iff.mp
    apply le_of_tendsto_of_tendsto
      ((hA (by fun_prop)).sub (hA hf)).norm
      (tendsto_const_nhds.div_atTop (a := B+B) (tendsto_natCast_atTop_atTop.comp ht))
    apply Ultrafilter.of_le
    filter_upwards [eventually_ge_atTop ((0, {g}):D)] with d hd
    rw [left]
    simp only [m, e, ← expect_sub_distrib]
    refine hr d g (hd.2 (mem_singleton_self _)) f B fun y => ?_
    rw [← e y]; exact hB _ (hp _)
  refine ⟨A, ⟨C, hc, zero_le_one, ?_⟩, ?_, ?_, shift, ?_, ?_⟩
  · intro _ hf B hB hh; rw [show A _ = _ from build_apply _ hf]
    exact bd.le hf hB hh
  · apply Amp.ext; intro f hf; rw [mirror_apply _ hf]; symm
    apply tendsto_nhds_unique (hA hf)
    simpa only [m, expect_eq_sum_div_card, star_div₀, star_sum, star_natCast, star_star] using (hA (show Continuous (fun x => star (f x)) from hf.star)).star
  · apply tendsto_nhds_unique (hA continuous_const)
    simp [m]
  · intro f hf hP hn h
    obtain ⟨x, hx⟩ := h
    obtain ⟨b, hb, hx⟩ := exists_between hx
    obtain ⟨s, hs⟩ := hc.elim_finite_subcover (fun g => {y | b < (f (g*y)).re})
      (fun _ => isOpen_lt continuous_const (by fun_prop))
      (fun y _ => Set.mem_iUnion.mpr ⟨x*y⁻¹, by simp [hx]⟩)
    by_contra! hang
    let F (y) := ∑ g ∈ s, f (g*y)
    have hy y (yc : y ∈ C) : b ≤ (F y).re := by
      obtain ⟨g, hg, h⟩ := Set.mem_iUnion₂.mp (hs yc)
      unfold F; rw [Complex.re_sum]
      exact le_trans (show b < (f (g*y)).re from h).le (single_le_sum (fun g _ => hn (g*y)) hg)
    have hpos : b ≤ (A F).re := by
      apply ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp
        (hA (by unfold F; fun_prop)))
      apply Eventually.of_forall; intro d
      simp only [Function.comp_apply, m, Complex.re_expect]
      exact le_expect univ_nonempty fun _ _ => hy _ (hp _)
    apply (hb.trans_le hpos).not_ge
    unfold F
    rw [eval_sum (F := fun g x => f (g*x)) _ _ (fun _ _ => by fun_prop), Complex.re_sum]
    exact sum_nonpos fun g _ => by rw [shift hf hP]; exact hang
  · intro f hf hp
    apply ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp (hA hf))
    apply Eventually.of_forall; intro d
    simp only [Function.comp_apply, m, Complex.re_expect]
    exact le_expect univ_nonempty fun _ _ => hp _

lemma exists_holo {Y : Type*} [AddCommGroup Y]
    [TopologicalSpace Y] [IsTopologicalAddGroup Y] {P : (Y → ℂ) → Prop}
    (C : Set Y) (hc : IsCompact C)
    (cover : ∀ x, ∃ y ∈ C, ∀ f, P f → ∀ z, f (z+x)=f (z+y)) :
    ∃ A : Amp Y, A.Holo P :=
  exists_halo (X := Multiplicative Y) (P := P) C hc cover
end OAI.NumberTheory.RankCircuits.LT.Amp
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Holo.Ade -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL.Auto

variable {K : Type} [Field K] [NumberField K]

def HoloPeriodic (f : Ade K → ℂ) : Prop :=
  ∀ (a : K) x, f (Ade.diag a + x) = f x

def holoMean (K : Type) [Field K] [NumberField K] : Amp (Ade K) :=
  Classical.epsilon fun A => A.Holo HoloPeriodic

def Cuspidal (f : GL2 (Ade K) → ℂ) : Prop :=
  ∀ g, holoMean K (fun x => f (GL2.upper x * g)) = 0

lemma holoMean_of_compact
    (hc : ∃ s : Set (Ade K), IsCompact s ∧ ∀ x, ∃ a, x + Ade.diag a ∈ s) :
    (holoMean K).Holo HoloPeriodic := by
  obtain ⟨s, c, h⟩ := hc
  refine Classical.epsilon_spec (Amp.exists_holo s c ?_)
  intro x
  obtain ⟨a, ha⟩ := h x
  refine ⟨_, ha, fun f hf z => ?_⟩
  rw [← add_assoc, add_comm (z+x), hf]
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Kernel.Tape -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Kernel

open XL.Auto GL2 Filter Topology MeasureTheory

variable {K : Type} [Field K] [NumberField K] {s : ℝ}





def Kills (s : ℝ) (D : Amp (GL2 (Ade K))) : Prop :=
  ∀ f : (GL2 (Ade K)) → ℂ, Continuous f →
    (∀ t x, f (upper t * x) = f x) →
    (∀ u x, f (diagA (Ade.diagU u) * x) = f x) →
    (∀ u x, f (scalar (Ade.diagU u) * x) = f x) →
    (∀ x, f (scalar (Ade.dial K s) * x) = f x) →
    D.act f = 0




structure Tape (s : ℝ) (σ : (GL2 (Ade K)) → (GL2 (Ade K))) (D : Amp (GL2 (Ade K))) (S : Set (Amp (GL2 (Ade K)))) (N : ℕ) where
  
  τ : Amp (GL2 (Ade K)) →ₗ[ℂ] ℂ
  read {B : Amp (GL2 (Ade K))} {φ : (GL2 (Ade K)) → ℂ} (h : (B * D ^ N).Has φ) :
    τ B = tr s σ φ
  cyclic {A : Amp (GL2 (Ade K))} (hc : Commute A D) (hσ : A.push σ = A) (B : Amp (GL2 (Ade K))) :
    τ (A * B) = τ (B * A)

  
  I : Type
  v : I → (GL2 (Ade K)) → ℂ
  
  t : I → ℂ
  
  ξ : I → ℂ

  cont (i) : Continuous (v i)
  bounded (i) : ∃ b : ℝ, ∀ x, ‖v i x‖ ≤ b
  periodic (i) : Periodic s (v i)
  cusp (i) : Cuspidal (v i)
  nonzero (i) : v i ≠ 0
  separate {i j} {c : ℂ} (h : v i = c • v j) : i = j
  tone (i) : D.act (v i) = t i • v i
  tone_ne (i) : t i ≠ 0
  eigen {A : Amp (GL2 (Ade K))} (hA : A ∈ S) (i) :
    ∃ b : ℂ, A.act (v i) = b • v i ∧ (star A).act (v i) = star b • v i
  fixed {i} (h : ∀ x, v i (σ x) = v i x) : ξ i = 1

  
  covers {f : (GL2 (Ade K)) → ℂ} {u : ℂ} (hc : Continuous f) (hb : ∃ b : ℝ, ∀ x, ‖f x‖ ≤ b)
    (hp : Periodic s f) (hne : f ≠ 0) (he : D.act f = u • f) (hu : u ≠ 0) :
    ∃ i, t i = u ∧ ∀ A ∈ S, ∀ b : ℂ, A.act f = b • f → A.act (v i) = b • v i

  
  plays {B : Amp (GL2 (Ade K))} {b : I → ℂ} (h : ∀ i, B.act (v i) = b i • v i) :
    HasSum (fun i => ξ i * t i ^ N * b i) (τ B)

variable {σ : GL2 (Ade K) → GL2 (Ade K)} {D : Amp (GL2 (Ade K))} {S : Set (Amp (GL2 (Ade K)))} {N : ℕ}

lemma Tape.summable (w : Tape s σ D S N) :
    Summable (fun i : w.I => w.ξ i * w.t i ^ N) := by
  have h := w.plays (B := 1) (b := fun _ => 1) (fun i => by rw [Amp.one_act (w.cont i), one_smul])
  simpa using h.summable

lemma response_bound (A : Amp (GL2 (Ade K))) :
    ∃ C : ℝ, ∀ f : (GL2 (Ade K)) → ℂ, Continuous f → (∃ b : ℝ, ∀ x, ‖f x‖ ≤ b) →
      f ≠ 0 → ∀ a : ℂ, A.act f = a • f → ‖a‖ ≤ C := by
  obtain ⟨C, B, -, h⟩ := A.bounded
  refine ⟨C, ?_⟩
  rintro f hc ⟨b, hb⟩ hn a he
  let m := ⨆ x, ‖f x‖
  have hm x : ‖f x‖ ≤ m := le_ciSup (f := fun x => ‖f x‖) ⟨b, by rintro _ ⟨y, rfl⟩; exact hb y⟩ x
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := Function.ne_iff.mp hn
  have hp := lt_of_lt_of_le (norm_pos_iff.mpr hx) (hm x)
  by_cases ha : a = 0
  · simpa [ha] using h.nonneg
  apply le_of_mul_le_mul_right _ hp
  rw [mul_comm ‖a‖, ← le_div_iff₀ (norm_pos_iff.mpr ha)]
  refine ciSup_le fun y => ?_
  rw [le_div_iff₀' (norm_pos_iff.mpr ha), ← norm_smul, ← Pi.smul_apply, ← he]
  exact h.le (by fun_prop) hp.le (fun _ _ => hm _)

end OAI.NumberTheory.RankCircuits.LT.Kernel
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Kernel.Sheet -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Kernel

open XL.Auto GL2 Filter Topology MeasureTheory

variable {K : Type} [Field K] [NumberField K] {s : ℝ}


open scoped Pointwise


def sheet (s : ℝ) (A : Amp (GL2 (Ade K))) : (GL2 (Ade K)) → (GL2 (Ade K)) → ℂ :=
  kernel s A.kernel

variable {A : Amp (GL2 (Ade K))}
variable (s)

lemma sheet_row (A : Amp (GL2 (Ade K))) (x : (GL2 (Ade K))) :
    Periodic s (sheet s A x) := by
  intro δ y
  simpa [sheet, kernel, mul_assoc] using (Equiv.mulRight δ).tsum_eq
    (fun γ => A.kernel (x⁻¹ * wall K s γ * y))

lemma sheet_col (A : Amp (GL2 (Ade K))) (y : (GL2 (Ade K))) :
    Periodic s (fun x => sheet s A x y) := by
  intro δ x
  simpa [sheet, kernel, mul_assoc] using (Equiv.mulLeft δ⁻¹).tsum_eq
    (fun γ => A.kernel (x⁻¹ * wall K s γ * y))

lemma sheet_star (h : A.Smooth) (x y : (GL2 (Ade K))) :
    sheet s (star A) x y = star (sheet s A y x) := by
  unfold sheet kernel
  rw [Amp.Has.kernel_eq h.has.star, tsum_star]
  simpa [mul_assoc] using (Equiv.inv (Latch K)).tsum_eq
    (fun γ => star (A.kernel (y⁻¹ * wall K s γ * x)))

variable [Fact (0 < s)]

variable (K)

lemma slab : FloorAt K s := @floorAt groundFloor K _ _ s Fact.out

lemma room_light : IsFiniteMeasure (room K s) := (slab K s).light
lemma room_open : (room K s).IsOpenPosMeasure := (slab K s).openPos

variable {K}

private lemma dom (A : Amp (GL2 (Ade K))) {T : Type} [TopologicalSpace T]
    {x y : T → (GL2 (Ade K))} (hx : Continuous x) (hy : Continuous y)
    (U : Set T) (hU : IsCompact U) :
    ∃ b, Summable b ∧ ∀ γ, ∀ t ∈ U,
      ‖A.kernel ((x t)⁻¹ * wall K s γ * y t)‖ ≤ b γ := by
  let C := wall K s ⁻¹' (x '' U * tsupport A.kernel * (y '' U)⁻¹)
  have hC : C.Finite := (slab K s).discrete
    (((hU.image hx).mul A.compact_kernel).mul (hU.image hy).inv)
  obtain ⟨b, hb⟩ := A.compact_kernel.exists_bound_of_continuous A.continuous_kernel
  refine ⟨C.indicator (fun _ => b),
    summable_of_hasFiniteSupport (hC.subset (fun γ h => by
      by_contra hn; exact h (Set.indicator_of_notMem hn _))),
    fun γ t ht => ?_⟩
  by_cases h : γ ∈ C
  · rw [Set.indicator_of_mem h]
    exact hb _
  rw [Set.indicator_of_notMem h, norm_le_zero_iff]
  by_contra hn
  refine h ⟨_, Set.mul_mem_mul ⟨t,ht,rfl⟩ (subset_tsupport _ hn),
    _, Set.inv_mem_inv.mpr ⟨t,ht,rfl⟩, ?_⟩
  beta_reduce
  group

lemma continuous_sheet_pair (A : Amp (GL2 (Ade K))) :
    Continuous (fun p : (GL2 (Ade K)) × (GL2 (Ade K)) => sheet s A p.1 p.2) :=
  Amp.continuous_tsum_of_compact_dom (fun _ => A.continuous_kernel.comp ((continuous_fst.inv.mul continuous_const).mul continuous_snd))
    (dom s A continuous_fst continuous_snd)

lemma continuous_sheet (A : Amp (GL2 (Ade K))) {T : Type*} [TopologicalSpace T]
    {x y : T → (GL2 (Ade K))} (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun t => sheet s A (x t) (y t)) := by
  have h1 : Continuous (fun p : (GL2 (Ade K)) × (GL2 (Ade K)) => sheet s A p.1 p.2) :=
    continuous_sheet_pair s A
  exact continuous_def.mpr fun U hU => (hx.prodMk hy).isOpen_preimage _ (h1.isOpen_preimage U hU)

lemma sheet_left (h : A.Smooth) (B : Amp (GL2 (Ade K))) (x y : (GL2 (Ade K))) :
    sheet s (B*A) x y = B (fun g => sheet s A (x*g) y) := by
  unfold sheet kernel
  have d := dom s A (show Continuous (fun g => x * g) from by fun_prop)
    (continuous_const (y := y))
  rw [Amp.Has.kernel_eq (h.has.mul_left B), B.eval_tsum (fun γ => show Continuous (fun g => A.kernel ((x * g)⁻¹ * wall K s γ * y)) from A.continuous_kernel.comp (((continuous_const.mul continuous_id).inv.mul continuous_const).mul continuous_const)) d]
  simp [mul_assoc]

lemma sheet_right (h : A.Smooth) (B : Amp (GL2 (Ade K))) (x y : (GL2 (Ade K))) :
    sheet s (A*B) x y = B (fun g => sheet s A x (y*g⁻¹)) := by
  unfold sheet kernel
  have d := dom s A (continuous_const (y := x))
    (show Continuous (fun g => y * g⁻¹) from by fun_prop)
  rw [Amp.Has.kernel_eq (h.has.mul_right B), B.eval_tsum (fun γ => show Continuous (fun g => A.kernel (x⁻¹ * wall K s γ * (y * g⁻¹))) from A.continuous_kernel.comp ((continuous_const.mul continuous_const).mul (continuous_const.mul continuous_inv))) d]
  simp [mul_assoc]

lemma sheet_acts (h : A.Smooth) {f : (GL2 (Ade K)) → ℂ} (hc : Continuous f) (hp : Periodic s f) (x : (GL2 (Ade K))) :
    (∫ y, sheet s A x y * f y ∂room K s) = A.act f x := by
  let F (y : (GL2 (Ade K))) := A.kernel (x⁻¹ * y) * f y
  have c : Continuous F := (A.continuous_kernel.comp (continuous_const.mul continuous_id)).mul hc
  have k : HasCompactSupport F := (A.compact_kernel.comp_homeomorph
    (Homeomorph.mulLeft x⁻¹)).mul_right
  have periodize y : (∑' γ, F (wall K s γ * y)) = sheet s A x y * f y := by
    unfold Periodic at hp
    simp only [F, hp, tsum_mul_right, sheet, kernel, mul_assoc]
  simp_rw [← periodize]
  rw [((slab K s).unfolds c k).2, ← integral_mul_left_eq_self F x, Amp.act_eq,
    h.has.eval (show Continuous (fun y => f (x * y)) from hc.comp (continuous_const.mul continuous_id))]
  simp [F]

lemma sheet_product {B : Amp (GL2 (Ade K))} (h : A.Smooth) (b : B.Smooth) (x y : (GL2 (Ade K))) :
    sheet s (A*B) x y = ∫ t, sheet s A x t * sheet s B t y ∂room K s := by
  rw [sheet_left s b]
  exact (sheet_acts s h (continuous_sheet s B continuous_id continuous_const)
    (sheet_col s B y) x).symm

end OAI.NumberTheory.RankCircuits.LT.Kernel
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Kernel.Swing -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Kernel

open XL.Auto GL2 Filter Topology MeasureTheory

variable {K : Type} [Field K] [NumberField K] {s : ℝ}


local instance {K : Type} [Field K] [NumberField K] {s : ℝ} [Fact (0 < s)] : IsFiniteMeasure (room K s) := room_light K s


lemma exchange (s : ℝ) [Fact (0 < s)] (F : (GL2 (Ade K)) → (GL2 (Ade K)) → ℂ)
    (c : Continuous (fun z : (GL2 (Ade K)) × (GL2 (Ade K)) => F z.1 z.2))
    (b : ∃ M : ℝ, ∀ g x, ‖F g x‖ ≤ M) (A : Amp (GL2 (Ade K))) :
    A (fun g => ∫ x, F g x ∂room K s) =
      ∫ x, A (fun g => F g x) ∂room K s := by
  obtain ⟨M,h⟩ := b
  exact A.integral_swap (Amp.dominated_of_bound c (fun _ _ => ⟨M,fun g _ => h g⟩))



lemma swing [Fact (0 < s)] (F : (GL2 (Ade K)) → (GL2 (Ade K)) → ℂ)
    (c : Continuous (fun z : (GL2 (Ade K)) × (GL2 (Ade K)) => F z.1 z.2))
    (p : ∀ γ x y, F (wall K s γ * x) (wall K s γ * y) = F x y)
    (b : ∃ M : ℝ, ∀ x y, ‖F x y‖ ≤ M) (A : Amp (GL2 (Ade K))) :
    (∫ x, A (fun g => F (x*g) x) ∂room K s) =
      ∫ x, A (fun g => F x (x*g⁻¹)) ∂room K s := by
  obtain ⟨M,h⟩ := b
  rw [← exchange s (fun g x => F (x*g) x)
      (c.comp ((continuous_snd.mul continuous_fst).prodMk continuous_snd))
      ⟨M,fun _ _ => h _ _⟩,
      ← exchange s (fun g x => F x (x*g⁻¹))
      (c.comp (continuous_snd.prodMk (continuous_snd.mul continuous_fst.inv)))
      ⟨M,fun _ _ => h _ _⟩]
  refine congrArg A (funext fun g => ?_)
  have c' : Continuous (fun x => F x (x*g⁻¹)) :=
    c.comp (continuous_id.prodMk (continuous_id.mul continuous_const))
  simpa using (slab K s).right c' (fun γ x => by rw [mul_assoc, p]) ⟨M,fun _ => h _ _⟩ g


structure Soft (s : ℝ) (A : Amp (GL2 (Ade K))) : Prop where
  smooth : A.Smooth
  bound : ∃ M : ℝ, ∀ x y, ‖sheet s A x y‖ ≤ M

variable {A : Amp (GL2 (Ade K))}

lemma Soft.left [Fact (0 < s)] (a : Soft s A) (B : Amp (GL2 (Ade K))) : Soft s (B*A) := by
  obtain ⟨M,h⟩ := a.bound
  obtain ⟨b,S,-,e⟩ := B.bounded
  refine ⟨a.smooth.mul_left B, b*M, fun x y => ?_⟩
  rw [sheet_left s a.smooth]
  exact e.le (continuous_sheet s A (continuous_const.mul continuous_id) continuous_const)
    (le_trans (norm_nonneg _) (h 1 1)) (fun _ _ => h _ _)


structure Spin (s : ℝ) (σ : (GL2 (Ade K)) → (GL2 (Ade K))) : Prop where
  cont : Continuous σ
  mul (x y) : σ (x*y) = σ x * σ y
  inv (x) : σ x⁻¹ = (σ x)⁻¹
  stable (γ) : ∃ δ, σ (wall K s γ) = wall K s δ

variable {σ : GL2 (Ade K) → GL2 (Ade K)}

lemma spin_of (s : ℝ) (e : σ = id ∨ ∃ j : K →+* K, σ = GL2.map (Ade.map j)) :
    Spin s σ := by
  rcases e with rfl|⟨j,rfl⟩
  · exact ⟨continuous_id,fun _ _ => rfl, fun _ => rfl, fun γ => ⟨γ,rfl⟩⟩
  let J := GL2.map (Ade.map j)
  refine ⟨continuous_map (Ade.continuous_map j), map_mul J, map_inv J,
    fun γ => ⟨(GL2.map j γ.1, γ.2), ?_⟩⟩
  rw [wall_apply, wall_apply, map_mul, map_scalar]
  have h : (Units.map (Ade.map j).toMonoidHom) (Ade.dial K s) = Ade.dial K s :=
    Ade.base_mapU_dial j s
  rw [map_zpow]
  refine congrArg₂ (· * ·)
    (congrArg (fun u => scalar (u ^ Multiplicative.toAdd γ.2)) h)
    (by apply GL2.ext <;> simp)


def response (s : ℝ) (σ : (GL2 (Ade K)) → (GL2 (Ade K))) (A : Amp (GL2 (Ade K))) : Amp (GL2 (Ade K)) →ₗ[ℂ] ℂ :=
  Amp.atTest (fun g => ∫ x, sheet s A (x*g) (σ x) ∂room K s)

variable [Fact (0 < s)]

lemma response_eq (t : Spin s σ) (a : Soft s A) (B : Amp (GL2 (Ade K))) :
    response s σ A B = ∫ x, sheet s (B*A) x (σ x) ∂room K s := by
  obtain ⟨M,h⟩ := a.bound
  simp_rw [sheet_left s a.smooth]
  exact exchange s (fun g x => sheet s A (x*g) (σ x))
    (continuous_sheet s A (continuous_snd.mul continuous_fst) (t.cont.comp continuous_snd))
    ⟨M,fun _ _ => h _ _⟩ B

lemma response_read (t : Spin s σ) (a : Soft s A)
    {B : Amp (GL2 (Ade K))} {φ} (h : (B*A).Has φ) :
    response s σ A B = tr s σ φ := by
  rw [response_eq t a, tr, ← h.kernel_eq]
  rfl

lemma Spin.swing_sheet (t : Spin s σ) (a : Soft s A) {B : Amp (GL2 (Ade K))}
    (hB : B.push σ = B) :
    (∫ x, sheet s (B*A) x (σ x) ∂room K s) =
      ∫ x, sheet s (A*B) x (σ x) ∂room K s := by
  obtain ⟨M,h⟩ := a.bound
  simp_rw [sheet_left s a.smooth, sheet_right s a.smooth]
  have p γ x y : sheet s A (wall K s γ * x) (σ (wall K s γ * y)) =
      sheet s A x (σ y) := by
    obtain ⟨δ,e⟩ := t.stable γ
    rw [t.mul, e, sheet_row s A _ δ]
    exact sheet_col s A _ γ x
  rw [swing (s := s) (fun x y => sheet s A x (σ y))
    (continuous_sheet s A continuous_fst (t.cont.comp continuous_snd))
    p ⟨M,fun _ _ => h _ _⟩]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have c := continuous_sheet s A (continuous_const (y := x))
    ((continuous_const (y := σ x)).mul continuous_id'.inv)
  have eqn := B.push_apply t.cont c
  rw [hB] at eqn
  simp only [t.mul, t.inv]
  exact eqn.symm

lemma response_cyclic (t : Spin s σ) (a : Soft s A) {B : Amp (GL2 (Ade K))}
    (hc : Commute B A) (hB : B.push σ = B) (C : Amp (GL2 (Ade K))) :
    response s σ A (B*C) = response s σ A (C*B) := by
  rw [response_eq t a, response_eq t a, mul_assoc, mul_assoc, hc.eq, ← mul_assoc C]
  exact t.swing_sheet (a.left C) hB

end OAI.NumberTheory.RankCircuits.LT.Kernel
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Kernel.VoiceSpace -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Kernel

open XL.Auto GL2 Filter Topology MeasureTheory

variable {K : Type} [Field K] [NumberField K] {s : ℝ}


open scoped InnerProductSpace

structure Audible (s : ℝ) (f : (GL2 (Ade K)) → ℂ) : Prop where
  cont : Continuous f
  periodic : Periodic s f
  bound : ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M

variable (K)

def voices (s : ℝ) : Submodule ℂ ((GL2 (Ade K)) → ℂ) where
        carrier := {f | Audible s f}
        zero_mem' := ⟨continuous_const, fun _ _ => rfl, 0, by simp⟩
  /- -/ add_mem' := by
          rintro f g ⟨cf,pf,M,bf⟩ ⟨cg,pg,N,bg⟩
          exact ⟨cf.add cg, fun γ x => congrArg₂ (· + ·) (pf γ x) (pg γ x),
            M+N, fun x => (norm_add_le ..).trans (add_le_add (bf x) (bg x))⟩
        smul_mem' := by
          rintro c f ⟨cf,pf,M,bf⟩
          exact ⟨continuous_const.smul cf, fun γ x => congrArg (c • ·) (pf γ x),
            ‖c‖*M, fun x => (norm_smul_le c (f x)).trans
              (mul_le_mul_of_nonneg_left (bf x) (norm_nonneg _))⟩

abbrev Ear (s : ℝ) := ↥(Lp ℂ 2 (room K s))

variable {K}

lemma audible (f : voices K s) : Audible s f.val := f.property

lemma Audible.act {f : (GL2 (Ade K)) → ℂ} (h : Audible s f) (A : Amp (GL2 (Ade K))) :
    Audible s (A.act f) := by
  obtain ⟨M,hM⟩ := h.bound
  obtain ⟨N,S,-,b⟩ := A.bounded
  refine ⟨A.continuous_act h.cont, fun γ x => ?_, N*M, fun x => ?_⟩
  · refine congrArg A (funext (fun g => ?_))
    rw [mul_assoc, h.periodic]
  · exact b.le (h.cont.comp (continuous_const.mul continuous_id))
      ((norm_nonneg _).trans (hM 1)) (fun _ _ => hM _)

def sound (s : ℝ) : Amp (GL2 (Ade K)) →* Module.End ℂ (voices K s) where
  toFun A := {
    toFun := fun f => ⟨_, (audible f).act A⟩
    map_add' := fun f g => Subtype.ext (A.act_add (audible f).cont (audible g).cont)
    map_smul' := fun c f => Subtype.ext (A.act_smul c (audible f).cont)
  }
  map_one' := LinearMap.ext fun f => Subtype.ext (Amp.one_act (audible f).cont)
  map_mul' A B := LinearMap.ext fun f => Subtype.ext (A.mul_act B (audible f).cont)

lemma sound_val (A : Amp (GL2 (Ade K))) (f : voices K s) :
    (sound s A f).val = A.act f.val := by simp [sound]

local instance {K : Type} [Field K] [NumberField K] {s : ℝ} [Fact (0 < s)] : IsFiniteMeasure (room K s) := room_light K s
local instance {K : Type} [Field K] [NumberField K] {s : ℝ} [Fact (0 < s)] : (room K s).IsOpenPosMeasure := room_open K s

variable [Fact (0 < s)]

private lemma lp (f : voices K s) : MemLp f.val 2 (room K s) := by
  obtain ⟨M,h⟩ := (audible f).bound
  exact MemLp.of_bound (audible f).cont.aestronglyMeasurable M (Eventually.of_forall h)


def mic : voices K s →ₗ[ℂ] Ear K s where
  toFun f := (lp f).toLp _
  map_add' f g := (lp f).toLp_add (lp g)
  map_smul' c f := (lp f).toLp_const_smul c

lemma mic_val (f : voices K s) : mic f =ᵐ[room K s] f.val :=
  (lp f).coeFn_toLp

lemma mic_inj : Function.Injective (mic (K := K) (s := s)) :=
  fun f g e => Subtype.ext
    (((audible f).cont.ae_eq_iff_eq (room K s) (audible g).cont).mp
      (((lp f).toLp_eq_toLp_iff (lp g)).mp e))

lemma mic_inner (f g : voices K s) :
    ⟪mic f, mic g⟫_ℂ = ∫ x, star (f.val x) * g.val x ∂room K s := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mic_val f, mic_val g] with x ef eg
  rw [ef,eg]
  simp [mul_comm]

lemma sound_adjoint (A : Amp (GL2 (Ade K))) (f g : voices K s) :
    ⟪mic f, mic (sound s A g)⟫_ℂ = ⟪mic (sound s (star A) f), mic g⟫_ℂ := by
  obtain ⟨cf,pf,M,bf⟩ := audible f
  obtain ⟨cg,pg,N,bg⟩ := audible g
  let F (x y : (GL2 (Ade K))) := star (f.val y) * g.val x
  have b : ∃ b : ℝ, ∀ x y, ‖F x y‖ ≤ b := by
    refine ⟨M*N, fun x y => ?_⟩
    unfold F
    rw [norm_mul, norm_star]
    exact mul_le_mul (bf y) (bg x) (norm_nonneg _) ((norm_nonneg _).trans (bf y))
  have e x : star (f.val x) * (sound s A g).val x = A (fun k => F (x*k) x) := by
    rw [sound_val]
    exact (A.eval_left _ (cg.comp (continuous_const.mul continuous_id))).symm
  rw [mic_inner,mic_inner]
  simp_rw [e]
  rw [swing (s := s) F ((cf.comp continuous_snd).star.mul (cg.comp continuous_fst))
    (fun γ x y => by unfold F; rw [pf,pg]) b A]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [sound_val, Amp.act_eq, A.star_apply (by fun_prop), star_star]
  exact A.eval_right _ (cf.comp (continuous_const.mul continuous_id.inv)).star

end OAI.NumberTheory.RankCircuits.LT.Kernel
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Kernel.Listen -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Kernel

open XL.Auto GL2 Filter Topology MeasureTheory

variable {K : Type} [Field K] [NumberField K] {s : ℝ}


open scoped InnerProductSpace
local instance {K : Type} [Field K] [NumberField K] {s : ℝ} [Fact (0 < s)] : IsFiniteMeasure (room K s) := room_light K s
local instance {K : Type} [Field K] [NumberField K] {s : ℝ} [Fact (0 < s)] : (room K s).IsOpenPosMeasure := room_open K s
variable [Fact (0 < s)]
variable {A T D : Amp (GL2 (Ade K))}

private def row (a : Soft s A) (x : (GL2 (Ade K))) : voices K s :=
  ⟨fun y => star (sheet s A x y), by
    obtain ⟨M,h⟩ := a.bound
    exact ⟨(continuous_sheet s A continuous_const continuous_id).star,
      fun γ y => congrArg star (sheet_row s A x γ y),
      M,fun y => (norm_star _).trans_le (h x y)⟩⟩

namespace Soft

variable (a : Soft s A)


def tap (x : (GL2 (Ade K))) : Ear K s := mic (row a x)

lemma tap_test (x : (GL2 (Ade K))) (f : voices K s) :
    ⟪a.tap x, mic f⟫_ℂ = (sound s A f).val x := by
  rw [tap, mic_inner, sound_val]
  simpa only [row, star_star] using sheet_acts s a.smooth
    (audible f).cont (audible f).periodic x

lemma tap_mic (x : (GL2 (Ade K))) : ∃ f, a.tap x = mic f := by
  exact ⟨row a x, by rw [tap]⟩

lemma tap_pair (b : Soft s T) (x y : (GL2 (Ade K))) :
    ⟪a.tap x, b.tap y⟫_ℂ = sheet s (A * star T) x y := by
  rw [tap, tap, mic_inner, sheet_product s a.smooth b.smooth.star]
  simp only [row, star_star, sheet_star s b.smooth]

lemma tap_period (γ) (x : (GL2 (Ade K))) : a.tap (wall K s γ * x) = a.tap x := by
  unfold tap
  exact congrArg mic (Subtype.ext (funext fun y => congrArg star (sheet_col s A y γ x)))

lemma tap_cont : Continuous a.tap := by
  rw [continuous_iff_continuousAt]
  intro y
  have c : Continuous (fun x => ⟪a.tap x - a.tap y,a.tap x - a.tap y⟫_ℂ) := by
    simp_rw [inner_sub_left, inner_sub_right, tap_pair]
    exact ((continuous_sheet s _ continuous_id continuous_id).sub
      (continuous_sheet s _ continuous_id continuous_const)).sub
      ((continuous_sheet s _ continuous_const continuous_id).sub continuous_const)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa [inner_self_eq_norm_sq_to_K] using c.norm.sqrt.tendsto y

lemma tap_sq : ∃ M : ℝ, ∀ x, ‖a.tap x‖^2 ≤ M := by
  have both : Soft s (star A) := by
    obtain ⟨M,h⟩ := a.bound
    exact ⟨a.smooth.star,M,fun x y => by rw [sheet_star s a.smooth, norm_star]; exact h y x⟩
  obtain ⟨M,h⟩ := (both.left A).bound
  refine ⟨M, fun x => ?_⟩
  have b := h x x
  rw [← tap_pair a a] at b
  simpa [inner_self_eq_norm_sq_to_K] using b

end Soft

end OAI.NumberTheory.RankCircuits.LT.Kernel
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Kernel.Gram -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Kernel

open XL.Auto GL2 Filter Topology MeasureTheory

variable {K : Type} [Field K] [NumberField K] {s : ℝ}


open scoped InnerProductSpace
local instance {K : Type} [Field K] [NumberField K] {s : ℝ} [Fact (0 < s)] : IsFiniteMeasure (room K s) := room_light K s
local instance {K : Type} [Field K] [NumberField K] {s : ℝ} [Fact (0 < s)] : (room K s).IsOpenPosMeasure := room_open K s
variable [Fact (0 < s)]
variable {A T D : Amp (GL2 (Ade K))}

open InnerProductSpace

private lemma closed_integral {X E : Type} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (S : Submodule ℂ E) (cl : IsClosed (S : Set E))
    {f : X → E} (hi : Integrable f μ) (h : ∀ x, f x ∈ S) :
    (∫ x, f x ∂μ) ∈ S := by
  have : IsClosed (S : Set E) := cl
  have eqn y : S.mkQL y = 0 ↔ y ∈ S := Submodule.Quotient.mk_eq_zero S
  rw [← eqn, ← S.mkQL.integral_comp_comm hi]
  simp [show ∀ x, S.mkQL (f x) = 0 from fun x => (eqn _).mpr (h x)]

private lemma bochner_gram {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {u : (GL2 (Ade K)) → H} (c : Continuous u) (b : ∃ M : ℝ, ∀ x, ‖u x‖^2 ≤ M)
    (μ : Measure (GL2 (Ade K))) [IsFiniteMeasure μ] :
    ∃ P : H →L[ℂ] H, IsCompactOperator P ∧
      ∀ v w, ⟪v, P w⟫_ℂ = ∫ x, star ⟪u x, v⟫_ℂ * ⟪u x, w⟫_ℂ ∂μ := by
  let S := compactOperator (RingHom.id ℂ) H H
  have cl : IsClosed (S : Set (H →L[ℂ] H)) := isClosed_setOfPred_isCompactOperator
  have mem (v : H) : rankOne ℂ v v ∈ S := by
    rw [rankOne_def']
    exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ v)).clm_comp
      (ContinuousLinearMap.toSpanSingleton ℂ v)
  let f x := rankOne ℂ (u x) (u x)
  have cf : Continuous f := by
    exact ((ContinuousLinearMap.smulRightL ℂ H H).continuous.comp
      ((innerSL ℂ).continuous.comp c)).clm_apply c
  obtain ⟨M,h⟩ := b
  have hi : Integrable f μ := (integrable_const M).mono' cf.aestronglyMeasurable
    (Eventually.of_forall fun x => by
      change ‖rankOne ℂ (u x) (u x)‖ ≤ M
      rw [norm_rankOne, ← sq]; exact h x)
  let p := ∫ x, f x ∂μ
  refine ⟨p, closed_integral S cl hi (fun x => mem (u x)), fun v w => ?_⟩
  let test : (H →L[ℂ] H) →L[ℂ] ℂ := innerSL ℂ v ∘L ContinuousLinearMap.apply ℂ H w
  have e := test.integral_comp_comm (𝕜 := ℂ) (Fₗ := ℂ) hi
  calc
    _ = ∫ x, test (f x) ∂μ := e.symm
    _ = _ := integral_congr_ae (Eventually.of_forall fun x => by
      change ⟪v, rankOne ℂ (u x) (u x) w⟫_ℂ = _
      rw [rankOne_apply, inner_smul_right, mul_comm, ← inner_conj_symm]
      rfl)

private def pickup (a : Soft s A) (v : Ear K s) : voices K s :=
  ⟨fun x => ⟪a.tap x,v⟫_ℂ, by
    obtain ⟨M,h⟩ := a.tap_sq
    refine ⟨a.tap_cont.inner continuous_const, fun γ x => ?_, √M * ‖v‖, fun x => ?_⟩
    · exact congrArg (fun z => ⟪z,v⟫_ℂ) (a.tap_period γ x)
    · exact (norm_inner_le_norm ..).trans
        (mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (h x)) (norm_nonneg _))⟩




lemma Soft.gram (a : Soft s A) :
    ∃ P : Ear K s →L[ℂ] Ear K s,
      IsCompactOperator P ∧ P.IsSymmetric ∧
      (∀ v, ∃ f, mic f = P v) ∧
      (∀ f, P (mic f) = mic (sound s (star A * A) f)) ∧
      (∀ v, P v = 0 → ∀ x, ⟪a.tap x,v⟫_ℂ = 0) := by
  obtain ⟨P,c,h⟩ := bochner_gram a.tap_cont a.tap_sq (room K s)
  let R := pickup a
  have pairs v w : ⟪v,P w⟫_ℂ = ⟪mic (R v), mic (R w)⟫_ℂ := by
    rw [h,mic_inner]
    rfl
  have testmic (f : voices K s) : R (mic f) = sound s A f :=
    Subtype.ext (funext fun x => a.tap_test x f)

  have formula w : P w = mic (sound s (star A) (R w)) := by
    let g := sound s (star A) (R w)
    let z := P w - mic g
    have perp f : ⟪mic f,z⟫_ℂ = 0 := by
      rw [show z = P w - mic (sound s (star A) (R w)) from rfl,
        inner_sub_right, pairs, testmic, sound_adjoint (star A), star_star, sub_self]
    have rz : R z = 0 := by
      refine Subtype.ext (funext fun x => ?_)
      change ⟪a.tap x,z⟫_ℂ = 0
      obtain ⟨f,e⟩ := a.tap_mic x
      rw [e,perp]
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    change ⟪z,P w - mic g⟫_ℂ = 0
    rw [inner_sub_right, pairs, rz, map_zero, inner_zero_left,
      inner_eq_zero_symm.mp (perp g), sub_zero]
  refine ⟨P,c,fun v w => ?_, fun w => ⟨_,(formula w).symm⟩,fun f => ?_,fun v hv x => ?_⟩
  · change ⟪P v,w⟫_ℂ = ⟪v,P w⟫_ℂ
    rw [← inner_conj_symm,pairs,inner_conj_symm,pairs]
  · rw [formula,testmic,map_mul,mul_apply_eq_comp]
  · have e := pairs v v
    rw [hv, inner_zero_right] at e
    have rz : R v = 0 := mic_inj (by rw [map_zero]; exact inner_self_eq_zero.mp e.symm)
    change (R v).val x = 0
    rw [rz]
    rfl

end OAI.NumberTheory.RankCircuits.LT.Kernel
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Kernel.Chorus -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Kernel

open Filter Topology
open scoped InnerProductSpace

variable {E H J : Type} [AddCommGroup E] [Module ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open Module Module.End


private lemma common {B : J → End ℂ E} {S : Set J}
    (comm : ∀ i ∈ S, ∀ j ∈ S, ∀ x, B i (B j x) = B j (B i x))
    (W : Submodule ℂ E) [FiniteDimensional ℂ W] (ne : ∃ x ∈ W, x ≠ 0)
    (stable : ∀ i ∈ S, ∀ x ∈ W, B i x ∈ W) :
    ∃ x ∈ W, x ≠ 0 ∧ ∀ i ∈ S, ∃ c : ℂ, B i x = c • x := by
  let candidates : Set (Submodule ℂ E) :=
    {M | M ≤ W ∧ (∃ x ∈ M, x ≠ 0) ∧ ∀ i ∈ S, ∀ x ∈ M, B i x ∈ M}
  obtain ⟨M,⟨sub,⟨x,hx,nx⟩,st⟩,minimal⟩ :=
    (measure (fun M : Submodule ℂ E => finrank ℂ M)).wf.has_min candidates
      ⟨W,le_rfl,ne,stable⟩
  have := Submodule.finiteDimensional_of_le sub
  have : Nontrivial M := ⟨⟨⟨x,hx⟩, 0, fun e => nx (congrArg Subtype.val e)⟩⟩
  refine ⟨x, sub hx, nx, fun i hi => ?_⟩
  let A : End ℂ M := (B i).restrict (fun {y} => st i hi y)
  obtain ⟨c,hc⟩ := exists_eigenvalue A
  obtain ⟨z,hz,nz⟩ := hc.exists_hasEigenvector
  let N := M ⊓ eigenspace (B i) c
  have candidate : N ∈ candidates := by
    refine ⟨inf_le_left.trans sub,
      ⟨z, ⟨z.2, mem_eigenspace_iff.mpr
        (congrArg Subtype.val (mem_eigenspace_iff.mp hz))⟩, fun e => nz (Subtype.ext e)⟩,
      fun j hj y hy => ⟨st j hj y hy.1, mem_eigenspace_iff.mpr ?_⟩⟩
    rw [comm i hi j hj, mem_eigenspace_iff.mp hy.2, map_smul]
  have eqn : N = M := Submodule.eq_of_le_of_finrank_le inf_le_left
    (le_of_not_gt (minimal N candidate))
  exact ⟨c, mem_eigenspace_iff.mp (show x ∈ N from eqn.symm ▸ hx).2⟩


structure Chorus (L : E →ₗ[ℂ] H) (B : J → End ℂ E) (S : Set J) (P : H →L[ℂ] H) where
  I : Type
  v : I → E
  orth : Orthonormal ℂ (fun i => L (v i))
  sing (i) (j : J) (h : j ∈ S) : ∃ c : ℂ, B j (v i) = c • v i
  live (i) : P (L (v i)) ≠ 0
  full (x : H) (h : ∀ i, ⟪L (v i), x⟫_ℂ = 0) : P x = 0

private lemma maximal_family {α : Type} (U : Set α) (rel : α → α → Prop) :
    ∃ s ⊆ U, s.Pairwise rel ∧
      ∀ x ∈ U, (∀ y ∈ s, rel x y ∧ rel y x) → x ∈ s := by
  obtain ⟨s,⟨sub,pw⟩,h⟩ := zorn_subset {s | s ⊆ U ∧ s.Pairwise rel} (by
    intro c sub chain
    refine ⟨⋃₀ c, ⟨Set.sUnion_subset (fun _ h => (sub h).1), ?_⟩,
      fun _ h => Set.subset_sUnion_of_mem h⟩
    rintro x ⟨s,hs,hx⟩ y ⟨t,ht,hy⟩ ne
    obtain st | ts := chain.total hs ht
    · exact (sub ht).2 (st hx) hy ne
    · exact (sub hs).2 hx (ts hy) ne)
  refine ⟨s,sub,pw,fun x hx e =>
    h ⟨Set.insert_subset hx sub, pw.insert (fun y hy _ => e y hy)⟩
      (Set.subset_insert _ _) (Set.mem_insert _ _)⟩



lemma chorus {L : E →ₗ[ℂ] H} (inj : Function.Injective L)
    {P : H →L[ℂ] H} (compact : IsCompactOperator P) (symm : P.IsSymmetric)
    (rg : ∀ y, ∃ x, L x = P y)
    {B : J → End ℂ E} {S : Set J}
    (comm : ∀ i ∈ S, ∀ j ∈ S, ∀ x, B i (B j x) = B j (B i x))
    (adj : ∀ i ∈ S, ∃ j ∈ S, ∀ x y,
      ⟪L x, L (B i y)⟫_ℂ = ⟪L (B j x), L y⟫_ℂ)
    {p : J} (pm : p ∈ S) (pull : ∀ x, P (L x) = L (B p x)) :
    Nonempty (Chorus L B S P) := by
  let U := {x : E | ‖L x‖ = 1 ∧ P (L x) ≠ 0 ∧ ∀ i ∈ S, ∃ c : ℂ, B i x = c • x}
  obtain ⟨s,u,orth,maximal⟩ := maximal_family U (fun x y => ⟪L x,L y⟫_ℂ = 0)
  refine ⟨s, Subtype.val,
    ⟨fun x => (u x.2).1, fun x y ne => orth x.2 y.2 (fun e => ne (Subtype.ext e))⟩,
    fun x => (u x.2).2.2, fun x => (u x.2).2.1, ?_⟩

  
  let V := ⨅ x : s, (ℂ ∙ L x.val)ᗮ
  have mem y : y ∈ V ↔ ∀ x : s, ⟪L x.val, y⟫_ℂ = 0 := by
    simp [V, Submodule.mem_orthogonal_singleton_iff_inner_right]
  have cl : IsClosed (V : Set H) := by
    simp only [V, Submodule.coe_iInf]
    exact isClosed_iInter fun _ => Submodule.isClosed_orthogonal _
  have := cl.completeSpace_coe
  have stable y (hy : y ∈ V) : P y ∈ V := by
    refine (mem _).mpr fun x => ?_
    obtain ⟨c,e⟩ := (u x.2).2.2 p pm
    calc
      _ = ⟪P (L x.val), y⟫_ℂ := (symm _ _).symm
      _ = 0 := by rw [pull, e, map_smul, inner_smul_left, (mem _).mp hy x, mul_zero]
  let T := P.restrict stable
  have ct : IsCompactOperator T :=
    IsCompactOperator.restrict (f := P.toLinearMap) compact stable cl
  have st : T.IsSymmetric := fun x y => symm x.val y.val
  suffices T = 0 by
    intro y hy
    exact congrArg Subtype.val (DFunLike.congr_fun this ⟨y,(mem _).mpr hy⟩)
  apply (ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero ct st).mp
  intro μ hμ
  by_contra nz

  
  let R := eigenspace P.toLinearMap μ
  let W := (V ⊓ R).comap L
  have memR z : z ∈ R ↔ P z = μ • z := mem_eigenspace_iff
  have : FiniteDimensional ℂ R :=
    ContinuousLinearMap.finite_dimensional_eigenspace compact μ nz
  have : FiniteDimensional ℂ W :=
    FiniteDimensional.of_injective
      (L.restrict (p := W) (q := R) (fun _ hx => hx.2))
      (fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e)))
  have stableW i (hi : i ∈ S) x (hx : x ∈ W) : B i x ∈ W := by
    refine ⟨(mem _).mpr (fun y => ?_), (memR _).mpr ?_⟩
    · obtain ⟨j,hj,a⟩ := adj i hi
      obtain ⟨c,e⟩ := (u y.2).2.2 j hj
      rw [a,e,map_smul,inner_smul_left,(mem _).mp hx.1 y,mul_zero]
    · have eigen : B p x = μ • x := inj (by
        rw [← pull,map_smul]
        exact (memR _).mp hx.2)
      rw [pull, comm p pm i hi, eigen, map_smul, map_smul]
  have nonzero : ∃ x ∈ W, x ≠ 0 := by
    obtain ⟨y,ym,yn⟩ := hμ.exists_hasEigenvector
    have e : P y.val = μ • y.val :=
      congrArg Subtype.val (mem_eigenspace_iff.mp ym)
    obtain ⟨x,hx⟩ := rg y.val
    rw [e] at hx
    refine ⟨x,⟨hx.symm ▸ V.smul_mem μ y.2, hx.symm ▸ R.smul_mem μ ((memR _).mpr e)⟩, ?_⟩
    intro xe
    rw [xe, map_zero] at hx
    exact yn (Subtype.ext ((smul_eq_zero.mp hx.symm).resolve_left nz))

  
  obtain ⟨x,xm,xn,eigen⟩ := common comm W nonzero stableW
  let c := (‖L x‖ : ℂ)⁻¹
  let w := c • x
  have wm : w ∈ W := W.smul_mem _ xm
  have unit : ‖L w‖ = 1 := by
    have lx : L x ≠ 0 := (map_ne_zero_iff L inj).mpr xn
    simp [w,c,norm_smul,lx]
  have wn : L w ≠ 0 := norm_ne_zero_iff.mp (unit.symm ▸ one_ne_zero)
  have ort y (hy : y ∈ s) : ⟪L y,L w⟫_ℂ = 0 := (mem _).mp wm.1 ⟨y,hy⟩
  have ws : w ∈ s := by
    refine maximal w ⟨unit, ?_, fun i hi => ?_⟩
      (fun y hy => ⟨inner_eq_zero_symm.mp (ort y hy), ort y hy⟩)
    · rw [(memR _).mp wm.2]; exact smul_ne_zero nz wn
    · obtain ⟨b,e⟩ := eigen i hi
      exact ⟨b, by unfold w; rw [map_smul,e,smul_comm]⟩
  exact wn (inner_self_eq_zero.mp (ort w ws))


lemma listen_sum {v : J → H} (hv : Orthonormal ℂ v) (x y : H)
    (h : ∀ z, (∀ i, ⟪v i,z⟫_ℂ = 0) → ⟪y,z⟫_ℂ = 0) :
    HasSum (fun i => ⟪x,v i⟫_ℂ * ⟪v i,y⟫_ℂ) ⟪x,y⟫_ℂ := by
  let a i := ⟪v i,x⟫_ℂ
  obtain ⟨w,sum⟩ : Summable (fun i => a i • v i) :=
    (hv.orthogonalFamily.summable_iff_norm_sq_summable a).mpr
      (hv.inner_products_summable x)
  have hw : ⟪x,y⟫_ℂ = ⟪w,y⟫_ℂ := by
    rw [← sub_eq_zero, ← inner_sub_left]
    refine inner_eq_zero_symm.mp (h (x-w) (fun i => ?_))
    rw [inner_sub_right, sub_eq_zero]
    have t := ((show Continuous (fun z => ⟪v i,z⟫_ℂ) by fun_prop).tendsto w).comp sum
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) t
    filter_upwards [eventually_finset_mem_atTop i] with s hs
    exact (hv.inner_right_sum a hs).symm
  rw [hw]
  have t := ((show Continuous (fun z => ⟪z,y⟫_ℂ) by fun_prop).tendsto w).comp sum
  simp only [Function.comp_def,sum_inner,inner_smul_left,a,inner_conj_symm] at t
  exact t

omit [CompleteSpace H] in
lemma listen_bound {v : J → H} (hv : Orthonormal ℂ v) (x y : H)
    (s : Finset J) :
    ‖∑ i ∈ s, ⟪x,v i⟫_ℂ * ⟪v i,y⟫_ℂ‖ ≤ ‖x‖^2 + ‖y‖^2 := by
  calc
    _ ≤ ∑ i ∈ s, (‖⟪v i,x⟫_ℂ‖^2 + ‖⟪v i,y⟫_ℂ‖^2) := by
      refine norm_sum_le_of_le _ (fun i _ => ?_)
      rw [norm_mul, norm_inner_symm]
      nlinarith [sq_nonneg (‖⟪v i,x⟫_ℂ‖ - ‖⟪v i,y⟫_ℂ‖)]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (hv.sum_inner_products_le x) (hv.sum_inner_products_le y)

omit [CompleteSpace H] in
lemma listen_countable {v : J → H} (hv : Orthonormal ℂ v)
    {X : Type} [TopologicalSpace X] [TopologicalSpace.SeparableSpace X]
    {f : X → H} (c : Continuous f) (detect : ∀ i, ¬ ∀ x, ⟪f x, v i⟫_ℂ = 0) :
    Countable J := by
  obtain ⟨s,cs,dense⟩ := TopologicalSpace.exists_countable_dense X
  let g i x := ‖⟪v i, f x⟫_ℂ‖^2
  have cover := cs.biUnion (t := fun x _ => Function.support (fun i => g i x))
    (fun x _ => (hv.inner_products_summable (f x)).countable_support)
  apply Set.countable_univ_iff.mp
  refine cover.mono (fun i _ => ?_)
  by_contra e
  apply detect i
  intro x
  refine inner_eq_zero_symm.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ?_))
  have cl : IsClosed {z | g i z = 0} := isClosed_eq (by unfold g; fun_prop) continuous_const
  exact cl.closure_subset (closure_mono
    (fun y hy => not_ne_iff.mp (fun ne => e (Set.mem_iUnion₂.mpr ⟨y,hy,ne⟩)))
    (dense x))

end OAI.NumberTheory.RankCircuits.LT.Kernel
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Kernel.Playback -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Kernel

open XL.Auto GL2 Filter Topology MeasureTheory

variable {K : Type} [Field K] [NumberField K] {s : ℝ}



structure DeckReady (s : ℝ) (D : Amp (GL2 (Ade K))) : Prop where
  pos : 0 < s
  selfadj : star D = D
  kills : Kills s D
  smooth : D.Smooth
  level : Ade.leftLevel K D
  rough : ∀ v : Spot K none, D.Rough v.place.postG


structure PanelReady (D : Amp (GL2 (Ade K))) (S : Set (Amp (GL2 (Ade K)))) : Prop where
  compatible : ∀ A ∈ S, Commute A D
  commute : ∀ A ∈ S, ∀ B ∈ S, Commute A B
  stable : ∀ A ∈ S, star A ∈ S



class Playback : Prop where
  records {K : Type} [Field K] [NumberField K] {s : ℝ}
    {σ : GL2 (Ade K) → GL2 (Ade K)}
    {D : Amp (GL2 (Ade K))} {S : Set (Amp (GL2 (Ade K)))}
    (d : DeckReady s D) (p : PanelReady D S)
    (hσ : σ = id ∨ ∃ j : K →+* K, σ = GL2.map (Ade.map j)) :
    ∀ᶠ m : ℕ in atTop, Nonempty (Tape s σ D S (2 * m))

export Playback (records)

end OAI.NumberTheory.RankCircuits.LT.Kernel
end
end
end

