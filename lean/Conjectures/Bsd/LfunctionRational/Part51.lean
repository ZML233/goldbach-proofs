import Conjectures.Bsd.LfunctionRational.Part03
import Conjectures.Bsd.LfunctionRational.Part11
import Conjectures.Bsd.LfunctionRational.Part15
import Conjectures.Bsd.LfunctionRational.Part17
import Conjectures.Bsd.LfunctionRational.Part19
import Conjectures.Bsd.LfunctionRational.Part50
import Mathlib.Algebra.Module.ZMod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Module.Compact
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.MetricSpace.Ultra.Pi

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.Gal.Lode.Dusk -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Gal.Lode

open North Filter
open scoped Matrix

open Topology

variable {p q : Nat.Primes}

variable (hp : 3 ≤ p.val) (hq : q.val = 2)
include hp hq

lemma apart : q ≠ p := by rintro rfl; omega

omit hp in
lemma odd_period (r : LRes p q) : ∃ n : ℕ, Odd n ∧ r.rho (tau q)^n = 1 := by
  obtain ⟨n,hn,h⟩ := tau_period r
  rw [hq] at hn
  exact ⟨n, Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hn), h⟩

lemma dusk_trace (r : LRes p q) : r.tr (tau q) ≠ -2 := by
  obtain ⟨n,hn,h⟩ := odd_period hq r
  intro t
  have e := Two.trace_pow ((Two.det_neg _).trans (det (apart hp hq) r (tau_mem q)))
    (by rw [Matrix.trace_neg, ← Resid.tr, t, neg_neg, Two.t_one] : _ = Two.t 1) n
  rw [hn.neg_pow,h,Matrix.trace_neg,Two.tr_one,one_pow,Two.t_one] at e
  exact two_ne_neg hp e.symm

variable {r : LRes p q} (hs : r.ScalarW)
include hs

lemma dusk_sign {w} (hw : w ∈ wild q) : r.rho w = 1 ∨ r.rho w = -1 :=
  Two.signed (det (apart hp hq) r (wild_le_inertia q hw)) (hs _ hw)

lemma dusk_form {i} (hi : i ∈ inertia q) :
    ∃ a : ℕ, r.rho i = r.rho (tau q)^a ∨ r.rho i = -(r.rho (tau q)^a) := by
  have hc := isClosed_discrete {x | ∃ a : ℕ, x = r.rho (tau q)^a ∨ x = -(r.rho (tau q)^a)}
  refine spread hi (hc.preimage r.continuous) (fun n w hw => ⟨n,?_⟩)
  rcases dusk_sign hp hq hs hw with e|e <;> simp [e]

lemma dusk_comm {i j} (hi : i ∈ inertia q) (hj : j ∈ inertia q) :
    Commute (r.rho i) (r.rho j) := by
  obtain ⟨a,ha⟩ := dusk_form hp hq hs hi
  obtain ⟨b,hb⟩ := dusk_form hp hq hs hj
  have c := Commute.pow_pow_self (r.rho (tau q)) a b
  rcases ha with e|e <;> rcases hb with f|f <;> rw [e,f]
  · exact c
  · exact c.neg_right
  · exact c.neg_left
  · exact c.neg_left.neg_right

lemma dusk_char :
    ∃ f : GLoc q →* Mat (ZMod p), Continuous f ∧ (∀ g, f g = 1 ∨ f g = -1) ∧
      ∀ w ∈ wild q, f w = r.rho w := by
  obtain ⟨n,o,t⟩ := odd_period hq r
  obtain ⟨b,c,_,k,m⟩ := projection q
  let F g := (r.rho (g / b g))^n
  have sign (g) : F g = 1 ∨ F g = -1 := by
    unfold F
    obtain ⟨a,e|e⟩ := dusk_form hp hq hs (m g)
    · left; rw [e,pow_right_comm,t,one_pow]
    · right; rw [e,o.neg_pow,pow_right_comm,t,one_pow]
  have mul g l : F (g*l) = F g * F l := by
    have eq : g*l / b (g*l) = g / b g * (b g * (l / b l) * (b g)⁻¹) := by
      rw [map_mul]; simp [div_eq_mul_inv,mul_assoc]
    have hi := (inferInstance : (inertia q).Normal).conj_mem _ (m l) (b g)
    have comm := dusk_comm hp hq hs (m g) hi
    unfold F
    rw [eq,map_mul,comm.mul_pow, ← map_pow _ (b g * _ * _), conj_pow,
      map_mul, map_mul, map_pow]
    change F g * (r.rho (b g) * F l * r.rho ((b g)⁻¹)) = F g * F l
    have e : r.rho (b g) * r.rho ((b g)⁻¹) = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    rcases sign l with h|h
    · rw [h,mul_one,e]
    · rw [h,mul_neg_one,neg_mul,e]
  refine ⟨⟨⟨F, by simp [F]⟩,mul⟩,(r.continuous.comp (continuous_id.div' c)).pow n,sign,
    fun w hw => ?_⟩
  change F w = _
  unfold F
  rw [k w (wild_le_inertia q hw),div_one]
  rcases dusk_sign hp hq hs hw with e|e
  · rw [e,one_pow]
  · rw [e,o.neg_pow,one_pow]

lemma dusk_root (ht : ¬r.Tame) :
    ∃ (y : QL q) (a : ℚ_[q]), y ≠ 0 ∧ y ^ 2 = algebraMap _ _ a ∧
      ∀ w ∈ wild q, (r.rho w = 1 ∧ w y = y) ∨ (r.rho w = -1 ∧ w y = -y) := by
  obtain ⟨f,c,sign,e⟩ := dusk_char hp hq hs
  unfold LRes.Tame at ht
  push Not at ht
  obtain ⟨w,hw,hn⟩ := ht
  rw [← e w hw] at hn
  have hn' : w ∉ (IntermediateField.fixedField f.ker).fixingSubgroup := by
    have hc : IsClosed (f.ker : Set (GLoc q)) := isClosed_eq c continuous_const
    have eq := InfiniteGalois.fixingSubgroup_fixedField ⟨f.ker,hc⟩
    change (IntermediateField.fixedField f.ker).fixingSubgroup = f.ker at eq
    rw [eq]; exact hn
  rw [IntermediateField.mem_fixingSubgroup_iff] at hn'
  push Not at hn'
  obtain ⟨x,hx,ne⟩ := hn'
  let y := w x - x
  have pos (g) (hg : f g = 1) : g x = x := (IntermediateField.mem_fixedField_iff _ _).mp hx g hg
  have fw := (sign w).resolve_left hn
  have ww : w (w x) = x := pos (w*w) (by rw [map_mul,fw,neg_one_mul,neg_neg])
  have neg (g) (hg : f g = -1) : g x = w x := by
    apply w.injective
    rw [ww]
    exact pos (w*g) (by rw [map_mul,hg,fw,neg_one_mul,neg_neg])
  have acts (g) : (f g = 1 ∧ g y = y) ∨ (f g = -1 ∧ g y = -y) := by
    unfold y
    rw [map_sub,← AlgEquiv.mul_apply]
    rcases sign g with h|h
    · exact .inl ⟨h, by rw [pos g h, neg _ (by rw [map_mul,h,one_mul,fw])]⟩
    · exact .inr ⟨h, by rw [neg g h, pos _ (by rw [map_mul,h,fw,neg_one_mul,neg_neg]), neg_sub]⟩
  have fix (g : GLoc q) : g (y^2) = y^2 := by
    rcases acts g with h|h
    · rw [map_pow,h.2]
    · rw [map_pow,h.2,neg_sq]
  obtain ⟨a,ha⟩ := gloc_fixed q fix
  exact ⟨y,a,sub_ne_zero.mpr ne,ha.symm,fun w hw => by rw [← e w hw]; exact acts w⟩
end OAI.NumberTheory.RankCircuits.XL.Gal.Lode
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Gal.Lode.Pale -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Gal.Lode

open North Filter
open scoped Matrix

open Topology

variable {p q : Nat.Primes}

variable (hq : q.val = 2)
include hq

lemma binary (u : ℤ_[q]) : PadicInt.toZMod u = 0 ∨ PadicInt.toZMod u = 1 := by
  suffices ∀ x : ZMod q, x = 0 ∨ x = 1 by exact this _
  obtain ⟨_,_⟩ := q; cases hq
  exact (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide)

lemma binary_even {u : ℤ_[q]} (h : PadicInt.toZMod u = 0) : (2 : ℤ_[q]) ∣ u := by
  have e : (q.val : ℤ_[q]) = 2 := by rw [congrArg (Nat.cast : ℕ → ℤ_[q]) hq]; norm_num
  rw [← e]
  exact (PadicInt.norm_lt_one_iff_dvd _).mp (padic_zero_iff.mp h)

lemma binary_split {u : ℤ_[q]} (h : ‖u‖ = 1) :
    ∃ b : ℤ_[q], u = 1 + 4*b ∨ -u = 1 + 4*b := by
  have odd := (binary hq u).resolve_left fun e => (padic_zero_iff.mp e).ne h
  obtain ⟨a,ha⟩ := binary_even hq (u := u-1) (by rw [map_sub,odd,map_one,sub_self])
  rcases binary hq a with e|e
  · obtain ⟨b,rfl⟩ := binary_even hq e
    exact ⟨b,.inl (by linear_combination ha)⟩
  · obtain ⟨b,hb⟩ := binary_even hq (u := a-1) (by rw [map_sub,e,map_one,sub_self])
    exact ⟨-b-1, .inr (by linear_combination -ha - 2*hb)⟩

omit hq in
lemma pale {u : ℤ_[q]} (hu : ‖u‖ = 1) {b : ℤ_[q]} (h : u = 1 + 4*b)
    {x : QL q} (hx : x^2 = ink q u) {g} (hg : g ∈ inertia q) : g x = x := by
  let a := (x-1)/2
  have e : a^2 = ink q b + -a := by
    rw [h,map_add,map_one,map_mul,map_ofNat] at hx
    unfold a; linear_combination hx/4
  have ha : ‖a‖ ≤ 1 := by
    by_contra! hn
    have hh := IsUltrametricDist.norm_add_le_max (ink q b) (-a)
    rw [← e,norm_pow,ink_norm,norm_neg,max_eq_right ((PadicInt.norm_le_one b).trans hn.le)] at hh
    nlinarith
  have hs : (g x)^2 = x^2 := by
    rw [← map_pow,hx,ink,IsScalarTower.algebraMap_apply _ ℚ_[q],AlgEquiv.commutes]
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_right fun ne => ?_
  have diff : g a - a = -x := by
    unfold a; rw [map_div₀,map_sub,map_one,map_ofNat,ne]; ring
  have hlt := (mem_inertia_iff q).mp hg a ha
  rw [diff,norm_neg] at hlt
  have t := congrArg norm hx
  rw [norm_pow,ink_norm,hu] at t
  nlinarith [norm_nonneg x]

lemma align_rat {a : ℚ_[q]} (ha : a ≠ 0) :
    ∃ d : ℚ, d ≠ 0 ∧ (∀ l : Nat.Primes, 3 ≤ l.val → ‖(d : QL l)‖ = 1) ∧
      ∀ x : QL q, x^2 = algebraMap _ _ a / d → ∀ g ∈ inertia q, g x = x := by
  let D := (q.val : ℚ)^a.valuation
  have hD : D ≠ 0 := zpow_ne_zero _ (Nat.cast_ne_zero.mpr q.2.ne_zero)
  have odd (l : Nat.Primes) (hl : 3 ≤ l.val) : ‖(D : QL l)‖ = 1 := by
    unfold D
    rw [Rat.cast_zpow,Rat.cast_natCast,norm_zpow,
      norm_nat_unit l (not_dvd (apart hl hq)),one_zpow]
  have norm : ‖a/D‖ = 1 := by
    rw [norm_div,div_eq_one_iff_eq
      (norm_ne_zero_iff.mpr (Rat.cast_ne_zero.mpr hD)),Padic.norm_eq_zpow_neg_valuation ha]
    unfold D
    rw [Rat.cast_zpow,Rat.cast_natCast,norm_zpow,Padic.norm_p,zpow_neg,inv_zpow]
  let u : ℤ_[q] := ⟨a/D,norm.le⟩
  have hu : ‖u‖ = 1 := norm
  have eq : ink q u = algebraMap _ _ a / D := by
    rw [ink,IsScalarTower.algebraMap_apply _ ℚ_[q]]
    change algebraMap _ _ (a / D) = _
    rw [map_div₀,map_ratCast]
  obtain ⟨b,e|e⟩ := binary_split hq hu
  · exact ⟨D,hD,odd,fun x h _ => pale hu e (h.trans eq.symm)⟩
  · refine ⟨-D,neg_ne_zero.mpr hD,fun l hl => by rw [Rat.cast_neg,norm_neg,odd l hl],
      fun x h _ => pale ((norm_neg u).trans hu) e ?_⟩
    rw [h,Rat.cast_neg,div_neg,map_neg,eq]

lemma adjust_two (hp : 3 ≤ p.val) (V : GRep p) (hv : Settled V) :
    ∃ W, Spun V W ∧ Settled W ∧ (W.bar.here q).Mild := by
  by_cases hm : (V.bar.here q).Mild
  · exact ⟨V,self V,hv,hm⟩
  unfold LRes.Mild at hm
  obtain ⟨hs,h⟩ := Classical.not_imp.mp hm
  obtain ⟨y,a,hy,ha,acts⟩ := dusk_root hp hq hs (fun ht => h ⟨ht,dusk_trace hp hq _⟩)
  have han : a ≠ 0 := by
    rintro rfl; rw [map_zero] at ha; exact hy (sq_eq_zero_iff.mp ha)
  obtain ⟨d,hd,odd,fix⟩ := align_rat hq han
  obtain ⟨W,z,hz,sp⟩ := spin V hd
  refine ⟨W,spun_of sp, fun l hl => by rw [sp.unit_trace hl hz (odd l hl)]; exact hv l hl,
    fun _ => ⟨?_,dusk_trace hp hq _⟩⟩
  intro w hw
  have ex := fix (y / via q z) (by rw [div_pow,ha,via_sq hz]) w (wild_le_inertia q hw)
  rw [map_div₀,
    div_eq_div_iff ((map_ne_zero w).mpr sp.local_ne) sp.local_ne] at ex
  rcases acts w hw with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [h₂] at ex
    rw [sp.plus (mul_left_cancel₀ hy ex.symm),h₁]
  · rw [h₂,neg_mul,← mul_neg] at ex
    rw [sp.minus (mul_left_cancel₀ hy ex.symm),h₁,neg_neg]

omit hq

theorem twist_law : Twist where
  find hp V hu := by
    obtain ⟨U,h₁,su⟩ := adjust_odd hp V hu
    let q : Nat.Primes := ⟨2,Nat.prime_two⟩
    obtain ⟨W,h₂,sw,m⟩ := adjust_two (q := q) rfl hp U su
    obtain ⟨z,sp⟩ := h₁.trans h₂
    obtain ⟨d,hd⟩ := sp.rat
    have hn : d ≠ 0 := by
      rintro rfl; rw [Rat.cast_zero] at hd; exact sp.ne (sq_eq_zero_iff.mp hd)
    refine ⟨W,d,hn,?_,sp.adequate,fun y hy => sp.rule' (hy.trans hd.symm)⟩
    intro l hl
    rcases l.2.two_le.eq_or_lt with e|e
    · rwa [show l = q from Subtype.ext e.symm]
    · exact odd_mild e hl (sw _ e)
end OAI.NumberTheory.RankCircuits.XL.Gal.Lode
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Gal.Range -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North


open Filter Topology IntermediateField

variable {p : Nat.Primes}


lemma near_field (x : QL p) :
    ∀ᶠ y in 𝓝 x, ∀ E : IntermediateField ℚ_[p] (QL p), y ∈ E → x ∈ E := by
  have h : ∀ᶠ y in 𝓝 x, ∀ z ∈ Set.range (fun g : GLoc p => g x),
      ‖z - y‖ = ‖x - y‖ → z = x := by
    rw [((locally_eval ℚ_[p] x).range_finite).eventually_all]
    intro z _
    by_cases hz : z = x
    · exact Eventually.of_forall fun _ _ => hz
    have hn : ‖x - x‖ < ‖z - x‖ := by simpa [sub_eq_zero] using hz
    filter_upwards [((continuous_const.sub continuous_id').norm.continuousAt).eventually_lt
      ((continuous_const.sub continuous_id').norm.continuousAt) hn] with y hy
    exact fun he => (hy.ne he.symm).elim
  filter_upwards [h] with y hy
  intro E he
  rw [← InfiniteGalois.fixedField_fixingSubgroup E, mem_fixedField_iff]
  intro g hg
  apply hy (g x) ⟨g, rfl⟩
  simpa only [map_sub, (E.mem_fixingSubgroup_iff g).mp hg y he] using norm_gloc g (x - y)

lemma ql_field_closed (E : IntermediateField ℚ_[p] (QL p)) : IsClosed (E : Set (QL p)) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨y, hy, he⟩ := mem_closure_iff_nhds.mp hx _ (near_field x)
  exact hy E he

lemma ql_patch {X : Type*} [TopologicalSpace X] [Nonempty X] [BaireSpace X] [CompactSpace X]
    {ι : Type*} [Finite ι] {f : X → ι → QL p} (hf : Continuous f) :
    ∃ S : Set (QL p), S.Finite ∧
      (interior {x | ∀ i, f x i ∈ adjoin ℚ_[p] S}).Nonempty := by
  obtain ⟨d, hd, h⟩ := (isCompact_range hf).isSeparable
  have := hd.to_subtype
  let cover (y : d) := {x | ∀ i, f x i ∈ adjoin ℚ_[p] (Set.range y.val)}
  have closed (y : d) : IsClosed (cover y) := by
    simp only [cover, Set.ofPred_forall]
    exact isClosed_iInter fun i =>
      (ql_field_closed _).preimage ((continuous_apply i).comp hf)
  have all : ⋃ y, cover y = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    have hv : ∀ᶠ y in 𝓝 (f x), ∀ i, ∀ E : IntermediateField ℚ_[p] (QL p),
        y i ∈ E → f x i ∈ E :=
      eventually_all.mpr fun i =>
        ((continuous_apply i).continuousAt (x := f x)).eventually (near_field (f x i))
    obtain ⟨y, hy, hd⟩ := mem_closure_iff_nhds.mp (h (Set.mem_range_self x)) _ hv
    exact Set.mem_iUnion.mpr ⟨⟨y, hd⟩, fun i => hy i _ (subset_adjoin _ _ (Set.mem_range_self i))⟩
  obtain ⟨y, hy⟩ := nonempty_interior_of_iUnion_of_closed closed all
  exact ⟨Set.range y.val, Set.finite_range _, hy⟩



lemma ql_matrix_range {G n : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] [BaireSpace G] [CompactSpace G]
    [Fintype n] [DecidableEq n] (ρ : G →* Matrix n n (QL p)) (hc : Continuous ρ) :
    ∃ E : IntermediateField ℚ_[p] (QL p), FiniteDimensional ℚ_[p] E ∧
      ∀ g i j, ρ g i j ∈ E := by
  obtain ⟨S, hS, x, hx⟩ := ql_patch (f := fun g (ij : n×n) => ρ g ij.1 ij.2)
    (continuous_pi fun _ => hc.matrix_elem ..)
  let U := interior {g | ∀ ij : n × n, ρ g ij.1 ij.2 ∈ adjoin ℚ_[p] S}
  let W (u : G) := {g : G | u⁻¹ * g ∈ U}
  have cover : Set.univ ⊆ ⋃ u, W u := by
    refine fun g _ => Set.mem_iUnion.mpr ⟨g*x⁻¹, ?_⟩
    change _ * g ∈ U
    simpa using (show x ∈ U from hx)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W
    (fun _ => isOpen_interior.preimage (continuous_const.mul continuous_id)) cover
  let T := S ∪ Set.range (fun k : t × n × n => ρ k.1 k.2.1 k.2.2)
  have : Finite T := hS.union (Set.finite_range _)
  refine ⟨adjoin ℚ_[p] T, finiteDimensional_adjoin (fun _ _ =>
    Algebra.IsIntegral.isIntegral _), fun g i j => ?_⟩
  obtain ⟨u, hu, h⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ g))
  change u⁻¹ * g ∈ U at h
  rw [← mul_inv_cancel_left u g, map_mul, Matrix.mul_apply]
  refine sum_mem fun k _ => mul_mem ?_ ?_
  · exact subset_adjoin _ _ (Or.inr ⟨(⟨u, hu⟩, i, k), rfl⟩)
  · exact adjoin.mono ℚ_[p] S T Set.subset_union_left (interior_subset h (k,j))

end OAI.NumberTheory.RankCircuits.XL.Gal
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Gal.Metal -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North


open Module
variable {p : Nat.Primes}

lemma ball_lattice {p : ℕ} [Fact p.Prime] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    (E : Submodule ℚ_[p] V) [FiniteDimensional ℚ_[p] E] :
    ∃ M : Submodule ℤ_[p] V, M.FG ∧ ∀ x ∈ E, ‖x‖ ≤ 1 → x ∈ M := by
  let b := finBasis ℚ_[p] E
  let f i := LinearMap.toContinuousLinearMap (b.coord i)
  choose c hc using fun i => NormedField.exists_lt_norm ℚ_[p] ‖f i‖
  refine ⟨Submodule.span _ (Set.range fun i => c i • (b i).val),
    Submodule.fg_span (Set.finite_range _), fun x hx h => ?_⟩
  let y : E := ⟨x,hx⟩
  change y.val ∈ _
  rw [← b.sum_repr y, Submodule.coe_sum]
  refine Submodule.sum_mem _ (fun i _ => ?_)
  have hn : 0 < ‖c i‖ := (norm_nonneg (f i)).trans_lt (hc i)
  have ha : ‖f i y / c i‖ ≤ 1 := by
    rw [norm_div, div_le_one hn]
    exact ((f i).le_opNorm y).trans
      ((mul_le_of_le_one_right (norm_nonneg (f i)) h).trans (hc i).le)
  let a : ℤ_[p] := ⟨_, ha⟩
  have e : f i y = algebraMap ℤ_[p] ℚ_[p] a * c i := by
    rw [PadicInt.algebraMap_apply]
    exact (div_mul_cancel₀ _ (norm_pos_iff.mp hn)).symm
  change f i y • (b i).val ∈ _
  rw [e, mul_smul, algebraMap_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

open IsUltrametricDist

variable {ι : Type*}


def mint (E : ι → IntermediateField ℚ_[p] (QL p)) :
          Subalgebra ℤ_[p] (ι → QL p) where
        carrier := {x | ∀ i, x i ∈ E i ∧ ‖x i‖ ≤ 1}
        algebraMap_mem' a i := by
          change ink p a ∈ E i ∧ ‖ink p a‖ ≤ 1
          rw [ink_norm, ink, IsScalarTower.algebraMap_apply _ ℚ_[p]]
          exact ⟨(E i).algebraMap_mem _, PadicInt.norm_le_one _⟩
  /- -/ add_mem' {x y} hx hy i :=
          ⟨(E i).add_mem (hx i).1 (hy i).1,
            (norm_add_le_max ..).trans (max_le (hx i).2 (hy i).2)⟩
        mul_mem' {x y} hx hy i :=
          ⟨(E i).mul_mem (hx i).1 (hy i).1,
            (norm_mul_le ..).trans (OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (hx i).2 (norm_nonneg _) (hy i).2)⟩

lemma mem_mint {E : ι → IntermediateField ℚ_[p] (QL p)} {x : ι → QL p} :
    x ∈ mint E ↔ ∀ i, x i ∈ E i ∧ ‖x i‖ ≤ 1 := Iff.rfl

lemma mint_fg [Finite ι] (E : ι → IntermediateField ℚ_[p] (QL p))
    (h : ∀ i, FiniteDimensional ℚ_[p] (E i)) :
    (mint E).toSubmodule.FG := by
  let F i := (E i).toSubalgebra.toSubmodule
  have (i : ι) : FiniteDimensional ℚ_[p] (F i) := h i
  choose M hM hx using fun i => ball_lattice (F i)
  refine (Submodule.fg_pi hM).of_le fun x hm i _ => ?_
  have hi := mem_mint.mp hm i
  exact hx i _ hi.1 hi.2

lemma sample_fg [Finite ι] {s : Set (ι → QL p)}
    (hs : s.Finite) (h : ∀ x ∈ s, ∀ i, ‖x i‖ ≤ 1) :
    (Algebra.adjoin ℤ_[p] s).toSubmodule.FG := by
  let E i := IntermediateField.adjoin ℚ_[p] ((fun x => x i) '' s)
  have fin (i) : FiniteDimensional ℚ_[p] (E i) := by
    have : Finite ((fun x => x i) '' s) := hs.image _
    exact IntermediateField.finiteDimensional_adjoin fun _ _ => Algebra.IsIntegral.isIntegral _
  apply (mint_fg E fin).of_le
  change Algebra.adjoin ℤ_[p] s ≤ mint E
  exact Algebra.adjoin_le (fun x hx => mem_mint.mpr fun i =>
    ⟨IntermediateField.subset_adjoin _ _ ⟨x, hx, rfl⟩, h x hx i⟩)

lemma sample_compact {R : Subalgebra ℤ_[p] (ι → QL p)} (h : R.toSubmodule.FG) :
    IsCompact (R : Set (ι → QL p)) := by
  exact Submodule.isCompact_of_fg h

end OAI.NumberTheory.RankCircuits.XL.Gal
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Gal.Tap -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North


variable {p : Nat.Primes} {ι : Type*}


def Dry (R : Subalgebra ℤ_[p] (ι → QL p)) : Prop :=
  ∀ x ∈ R, ∃ a, ∀ i, Reduces (x i) a



structure Tap (R : Subalgebra ℤ_[p] (ι → QL p)) where
  dry : Dry R
  d : (ι → QL p) → ZMod p
  continuous : ContinuousOn d R
  ink (u : ℤ_[p]) : d (algebraMap _ _ u) = 0
  add {x y} (hx : x ∈ R) (hy : y ∈ R) : d (x + y) = d x + d y
  mul {x y} (hx : x ∈ R) (hy : y ∈ R)
      {a b} (ex : ∀ i, Reduces (x i) a) (ey : ∀ i, Reduces (y i) b) :
    d (x * y) = d x * b + a * d y

open IsUltrametricDist Filter Topology

namespace Tap








lemma nonzero_additive {M : Type*} [AddCommGroup M] [Module (ZMod p) M]
    {x : M} (hx : x ≠ 0) : ∃ f : M →+ ZMod p, f x ≠ 0 := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero (ZMod p) hx
  exact ⟨f.toAddMonoidHom, hf⟩

lemma detect {M : Type*} [AddCommGroup M] (N : AddSubgroup M)
    (hp : ∀ x, (p : ℕ) • x ∈ N) {x : M} (hx : x ∉ N) :
    ∃ f : M →+ ZMod p, f x ≠ 0 ∧ ∀ y ∈ N, f y = 0 := by
  let q := QuotientAddGroup.mk' N
  have ker (y) : q y = 0 ↔ y ∈ N := QuotientAddGroup.eq_zero_iff _
  let inst := QuotientAddGroup.zmodModule hp
  obtain ⟨f, hf⟩ := nonzero_additive (p := p) ((ker x).not.mpr hx)
  exact ⟨f.comp q, hf, fun y hy =>
    show f (q y) = 0 by rw [(ker y).mpr hy, map_zero]⟩

section

variable {A : Type*} [NormedCommRing A] [IsUltrametricDist A] [CompactSpace A]

private lemma peak (hp : ‖((p : ℕ) : A)‖ < 1)
    (dry : ∀ x : A, ∃ a : ℕ, ‖x - a‖ < 1)
    (B : Subring A) (hb : IsCompact (B : Set A)) (hn : ∃ x, x ∉ B) :
    ∃ f : A →+ ZMod p,
      Continuous f ∧ (∃ x, f x ≠ 0) ∧ (∀ x ∈ B, f x = 0) ∧
      ∀ x y, ‖x‖ < 1 → ‖y‖ < 1 → f (x * y) = 0 := by
  have ne : (B : Set A).Nonempty := ⟨0, B.zero_mem⟩

  obtain ⟨t, _, ht⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (Metric.continuous_infDist_pt (B : Set A)).continuousOn
  let d := Metric.infDist t (B : Set A)
  have top (b : A) (hm : b ∈ B) : d ≤ ‖t - b‖ := by
    rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hm
  have approx (x : A) : ∃ b ∈ B, ‖x - b‖ ≤ d := by
    obtain ⟨b, hm, e⟩ := hb.exists_infDist_eq_dist ne x
    exact ⟨b, hm, by rw [← dist_eq_norm, ← e]; exact ht (Set.mem_univ _)⟩
  have hd : 0 < d := by
    obtain ⟨x, hx⟩ := hn
    obtain ⟨b, hm, e⟩ := approx x
    exact (norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_mem_of_not_mem hm hx).symm)).trans_le e
  have lt : d < 1 := by
    obtain ⟨a, ha⟩ := dry t
    exact (top _ (natCast_mem B a)).trans_lt ha

  let N : AddSubgroup A :=
    { carrier := {x | ∃ b ∈ B, ‖x - b‖ < d}
      zero_mem' := ⟨0, B.zero_mem, by simpa⟩
/- -/ add_mem' := by
        rintro _ _ ⟨a, ha, ea⟩ ⟨b, hb, eb⟩
        refine ⟨_, B.add_mem ha hb, ?_⟩
        rw [add_sub_add_comm]
        exact (norm_add_le_max ..).trans_lt (max_lt ea eb)
      neg_mem' := by
        rintro _ ⟨a, ha, ea⟩
        exact ⟨_, B.neg_mem ha, by rw [neg_sub_neg, norm_sub_rev]; exact ea⟩ }
  have hout : t ∉ N := by rintro ⟨b, hm, e⟩; exact e.not_ge (top b hm)
  have shrink {x y : A} (hx : ‖x‖ < 1) (hy : ‖y‖ ≤ d) : ‖x*y‖ < d :=
    (norm_mul_le ..).trans_lt ((mul_le_mul_of_nonneg_left hy (norm_nonneg _)).trans_lt
      (mul_lt_of_lt_one_left hd hx))
  have pn (x : A) : (p : ℕ) • x ∈ N := by
    obtain ⟨b, hm, e⟩ := approx x
    refine ⟨_, B.mul_mem (natCast_mem B (p : ℕ)) hm, ?_⟩
    rw [nsmul_eq_mul, ← mul_sub]
    exact shrink hp e
  obtain ⟨f, hf, hN⟩ := detect N pn hout
  refine ⟨f, ?_, ⟨t,hf⟩, fun x h => hN x ⟨x,h,by simpa⟩, fun x y hx hy => hN _ ?_⟩
  · refine ((IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_).continuous
    filter_upwards [Metric.ball_mem_nhds x hd] with y e
    rw [← sub_eq_zero, ← map_sub]
    exact hN _ ⟨0, B.zero_mem, by rwa [sub_zero, ← dist_eq_norm]⟩
  · obtain ⟨a, ha, ea⟩ := approx x
    obtain ⟨b, hb, eb⟩ := approx y
    have hla : ‖a‖ < 1 := by
      rw [← sub_sub_self x a]
      rw [sub_eq_add_neg]
      exact (norm_add_le_max ..).trans_lt (max_lt hx (by rw [norm_neg]; exact ea.trans_lt lt))
    refine ⟨_, B.mul_mem ha hb, ?_⟩
    rw [show x*y - a*b = y*(x-a) + a*(y-b) by ring]
    exact (norm_add_le_max ..).trans_lt (max_lt (shrink hy ea) (shrink hla eb))

end

variable {R : Subalgebra ℤ_[p] (ι → QL p)}

private lemma sub_close [Fintype ι] (x : R) (a : ZMod p)
    (h : ∀ i, Reduces (x.val i) a) : ‖x - (a.val : R)‖ < 1 := by
  change ‖R.val (x - (a.val : R))‖ < 1
  rw [map_sub, map_natCast]
  exact (pi_norm_lt_iff one_pos).mpr h


theorem separation [Finite ι] (hR : R.toSubmodule.FG) (hd : Dry R)
    (S : Subalgebra ℤ_[p] (ι → QL p)) (hn : ¬ R ≤ S) :
    ∃ T : Tap R, (∃ x ∈ R, T.d x ≠ 0) ∧ (∀ x ∈ R, x ∈ S → T.d x = 0) := by
  classical
  cases nonempty_fintype ι
  let B := S.comap R.val
  have : Module.Finite ℤ_[p] R := Module.Finite.iff_fg.mpr hR
  have : CompactSpace R := isCompact_iff_compactSpace.mp (sample_compact hR)
  have hb : IsCompact (B : Set R) :=
    Submodule.isCompact_of_fg (IsNoetherian.noetherian B.toSubmodule)
  have hn' : ∃ x : R, x ∉ B := by
    by_contra! h
    exact hn (fun x hx => h ⟨x,hx⟩)
  have hp : ‖((p : ℕ) : R)‖ < 1 := by
    change ‖R.val ((p : ℕ) : R)‖ < 1
    rw [map_natCast]
    exact (pi_norm_lt_iff one_pos).mpr fun _ => North.norm_p_lt_one _

  have dry (x : R) : ∃ a : ℕ, ‖x - a‖ < 1 := by
    obtain ⟨a, ha⟩ := hd x x.property
    exact ⟨a.val, sub_close x a ha⟩
  obtain ⟨f, hc, ⟨t, ht⟩, hf, hxy⟩ := peak hp dry B.toSubring hb hn'
  let d x := if h : x ∈ R then f ⟨x,h⟩ else 0
  have eq (x) (hx : x ∈ R) : d x = f ⟨x,hx⟩ := dite_eq_left hx
  have zero (x) (hx : x ∈ R) (hs : x ∈ S) : d x = 0 := (eq ..).trans (hf ⟨x,hx⟩ hs)
  have leib (x y : R) (a b : ZMod p) (ha : ∀ i, Reduces (x.val i) a)
      (hb : ∀ i, Reduces (y.val i) b) :
      f (x*y) = f x * b + a * f y := by
    have h := hxy _ _ (sub_close x a ha) (sub_close y b hb)
    have hz := hf ((a.val : R)*(b.val : R)) (mul_mem (natCast_mem _ _) (natCast_mem _ _))
    rw [sub_mul, mul_sub, mul_sub, map_sub, map_sub, map_sub, hz, mul_comm x (b.val : R),
        ← nsmul_eq_mul, ← nsmul_eq_mul a.val, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_zero, mul_comm b,
        sub_sub, sub_eq_zero] at h
    exact h
  refine ⟨⟨hd, d, ?_, ?_, ?_, ?_⟩, ⟨t,t.property,(eq _ t.property).trans_ne ht⟩, zero⟩
  · exact continuousOn_iff_continuous_domRestrict.mpr (hc.congr fun x => (eq _ x.property).symm)
  · exact fun u => zero _ (R.algebraMap_mem _) (S.algebraMap_mem _)
  · intro x y hx hy
    rw [eq _ (R.add_mem hx hy), eq _ hx, eq _ hy]
    exact map_add f ⟨x,hx⟩ ⟨y,hy⟩
  · intro x y hx hy a b ha hb
    rw [eq _ (R.mul_mem hx hy), eq _ hx, eq _ hy]
    exact leib ⟨x,hx⟩ ⟨y,hy⟩ a b ha hb

variable (T : Tap R)

lemma d_zero : T.d 0 = 0 := by simpa using T.ink 0

lemma neg {x} (hx : x ∈ R) : T.d (-x) = -T.d x := by
  have h := T.add (R.neg_mem hx) hx
  rw [neg_add_cancel, d_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm


def ker : Subalgebra ℤ_[p] (ι → QL p) where
        carrier := {x | x ∈ R ∧ T.d x = 0}
        algebraMap_mem' u := ⟨R.algebraMap_mem u, T.ink _⟩
  /- -/ add_mem' := by
          rintro x y ⟨hx,ex⟩ ⟨hy,ey⟩
          exact ⟨R.add_mem hx hy, by rw [T.add hx hy, ex, ey, add_zero]⟩
        mul_mem' := by
          rintro x y ⟨hx,ex⟩ ⟨hy,ey⟩
          obtain ⟨a,ha⟩ := T.dry x hx
          obtain ⟨b,hb⟩ := T.dry y hy
          exact ⟨R.mul_mem hx hy, by rw [T.mul hx hy ha hb, ex, ey, zero_mul, mul_zero, add_zero]⟩

lemma mem_ker {x} : x ∈ T.ker ↔ x ∈ R ∧ T.d x = 0 := Iff.rfl

lemma ker_le : T.ker ≤ R := fun _ hx => hx.1

end Tap

end OAI.NumberTheory.RankCircuits.XL.Gal
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Gal.Gauge -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North

variable {p q : Nat.Primes} {ι : Type}

lemma sample_ink (R : Subalgebra ℤ_[p] (ι → QL p)) (a : ℤ_[p]) :
    (fun _ => ink p a) ∈ R := R.algebraMap_mem a

def MatIn (R : Subalgebra ℤ_[p] (ι → QL p)) (X : ι → Mat (QL p)) : Prop :=
  ∀ i j, (fun k => X k i j) ∈ R

namespace MatIn

variable {R : Subalgebra ℤ_[p] (ι → QL p)} {X Y : ι → Mat (QL p)}

lemma ink_map (R : Subalgebra ℤ_[p] (ι → QL p)) (X : Mat ℤ_[p]) :
    MatIn R (fun _ => (ink p).mapMatrix X) := fun _ _ => sample_ink _ _

protected lemma one : MatIn R (fun _ => 1) := by
  simpa only [map_one] using ink_map R 1

lemma trace (h : MatIn R X) : (fun k => (X k).trace) ∈ R := by
  simp only [Matrix.trace_fin_two]
  exact R.add_mem (h 0 0) (h 1 1)

protected lemma add (h : MatIn R X) (k : MatIn R Y) : MatIn R (fun i => X i + Y i) :=
  fun _ _ => R.add_mem (h ..) (k ..)

protected lemma mul (h : MatIn R X) (k : MatIn R Y) : MatIn R (fun i => X i * Y i) := by
  intro i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact R.add_mem (R.mul_mem (h i 0) (k 0 j)) (R.mul_mem (h i 1) (k 1 j))

end MatIn

variable {G : Type} [Group G] [TopologicalSpace G] {χ : G →* ℤ_[p]ˣ} {r : Resid χ}



def EntriesIn (R : Subalgebra ℤ_[p] (ι → QL p)) (z : ι → Lifting r) : Prop :=
  ∀ g, MatIn R (fun i => (z i).rho g)

def TracesIn (R : Subalgebra ℤ_[p] (ι → QL p)) (z : ι → Lifting r) : Prop :=
  ∀ g, (fun i => (z i).tr g) ∈ R

lemma EntriesIn.traces {R : Subalgebra ℤ_[p] (ι → QL p)} {z : ι → Lifting r}
    (h : EntriesIn R z) : TracesIn R z := fun g => (h g).trace



structure Gauge (r : Resid χ) where
  spin : Lifting r → Mat (QL p)
  back : Lifting r → Mat (QL p)
  spin_back (V) : spin V * back V = 1
  back_spin (V) : back V * spin V = 1
  spin_reduction (V) : MatRed (spin V) 1
  back_reduction (V) : MatRed (back V) 1
  generate {ι : Type} [Finite ι] {R : Subalgebra ℤ_[p] (ι → QL p)} {z} :
    EntriesIn R z → MatIn R (spin ∘ z) ∧ MatIn R (back ∘ z)

namespace Gauge

variable (b : Gauge r)


def slice (V : Lifting r) : Lifting r where
  rho :=
    { toFun := fun g => b.spin V * V.rho g * b.back V
      map_one' := by rw [map_one, mul_one, b.spin_back]
      map_mul' g h := by
        rw [map_mul]
        simp only [mul_assoc]
        rw [← mul_assoc (b.back V), b.back_spin, one_mul] }
  continuous := (continuous_const.mul V.continuous).mul continuous_const
  det g := by
    change (b.spin V * V.rho g * b.back V).det = _
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm (b.spin V).det, mul_assoc, ← Matrix.det_mul,
        spin_back, Matrix.det_one, mul_one, V.det]
  reduction g := by
    change MatRed (b.spin V * V.rho g * b.back V) _
    simpa only [one_mul, mul_one] using
      ((b.spin_reduction V).mul (V.reduction g)).mul (b.back_reduction V)

lemma slice_rho (V : Lifting r) (g : G) :
    (b.slice V).rho g = b.spin V * V.rho g * b.back V := rfl

lemma unslice_rho (V : Lifting r) (g : G) :
    b.back V * (b.slice V).rho g * b.spin V = V.rho g := by
  rw [slice_rho, ← mul_assoc, ← mul_assoc, back_spin, one_mul, mul_assoc, back_spin, mul_one]

lemma slice_tr (V : Lifting r) (g : G) : (b.slice V).tr g = V.tr g := by
  rw [Lifting.tr, slice_rho, Matrix.trace_mul_cycle, back_spin, one_mul]
  rfl

lemma entries_slice [Finite ι] {R : Subalgebra ℤ_[p] (ι → QL p)} {z}
    (h : EntriesIn R z) : EntriesIn R (b.slice ∘ z) :=
  fun g => ((b.generate h).1.mul (h g)).mul (b.generate h).2

lemma traces_of_slice {R : Subalgebra ℤ_[p] (ι → QL p)} {z}
    (h : EntriesIn R (b.slice ∘ z)) : TracesIn R z := by
  intro g
  have h' : (fun i => (b.slice (z i)).tr g) ∈ R := h.traces g
  simpa only [b.slice_tr] using h'

lemma slice_rho_eq_one (V : Lifting r) (g : G) :
    (b.slice V).rho g = 1 ↔ V.rho g = 1 := by
  constructor
  · intro h; rw [← b.unslice_rho, h, mul_one, back_spin]
  · intro h; rw [slice_rho, h, mul_one, spin_back]

end Gauge


lemma isInk_iff_unit {x : QL p} :
    IsInk x ↔ (fun _ : Unit => x) ∈ (⊥ : Subalgebra ℤ_[p] (Unit → QL p)) := by
  constructor
  · rintro ⟨a, rfl⟩
    exact sample_ink _ _
  · rintro ⟨a, ha⟩
    exact ⟨a, congrFun ha ()⟩

lemma solid_iff_unit {V : Lifting r} :
    V.Solid ↔ EntriesIn ⊥ (fun _ : Unit => V) :=
  ⟨fun h _ _ _ => isInk_iff_unit.mp (h ..), fun h _ _ _ => isInk_iff_unit.mpr (h ..)⟩

lemma Gauge.slice_solid (b : Gauge r) {V : Lifting r} (h : V.Solid) : (b.slice V).Solid :=
  solid_iff_unit.mpr (b.entries_slice (solid_iff_unit.mp h))


def Gauge.Generates (b : Gauge r) (f : Lifting r → QL p) : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] ⦃R : Subalgebra ℤ_[p] (ι → QL p)⦄
    ⦃z : ι → Lifting r⦄, EntriesIn R (b.slice ∘ z) → f ∘ z ∈ R

lemma Gauge.Generates.ink {b : Gauge r} {f : Lifting r → QL p}
    (h : b.Generates f) {V : Lifting r} (hv : V.Solid) : IsInk (f V) :=
  isInk_iff_unit.mpr (h (b.entries_slice (solid_iff_unit.mp hv)))

namespace Gauge

variable {r : LRes p q} (b : Gauge r)

lemma slice_profile (V : Lifting r) : (b.slice V).profile = V.profile :=
  funext fun _ => b.slice_tr V _

lemma slice_ur (V : Lifting r) : (b.slice V).Ur ↔ V.Ur := by
  simp only [Lifting.Ur, slice_rho_eq_one]

lemma slice_stSign (V : Lifting r) (s : ℤˣ) :
    (b.slice V).StSign s ↔ V.StSign s := by
  rw [Lifting.StSign, Lifting.StSign, slice_profile, slice_tr]

end Gauge

end OAI.NumberTheory.RankCircuits.XL.Gal
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Gal.Tick -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North


namespace Tap

variable {p : Nat.Primes} {ι : Type} {R : Subalgebra ℤ_[p] (ι → QL p)}


structure Tick (T : Tap R) (x : ι → QL p) (a d : ZMod p) : Prop where
  mem : x ∈ R
  reduction (i) : Reduces (x i) a
  eq : T.d x = d

variable {T : Tap R}

namespace Tick

variable {x y : ι → QL p} {a b d e : ZMod p}

lemma match_d (h : T.Tick x a d) (k : T.Tick y b e) (w : ∀ i, x i = y i) : d = e := by
  rw [← h.eq, ← k.eq, funext w]

lemma zero_d (h : T.Tick x a d) (hx : x ∈ T.ker) : d = 0 :=
  h.eq.symm.trans hx.2

protected lemma add (h : T.Tick x a d) (k : T.Tick y b e) :
    T.Tick (fun i => x i + y i) (a+b) (d+e) :=
  ⟨R.add_mem h.mem k.mem, fun i => (h.reduction i).add (k.reduction i),
    (T.add h.mem k.mem).trans (by rw [h.eq, k.eq])⟩

protected lemma neg (h : T.Tick x a d) :
    T.Tick (fun i => -x i) (-a) (-d) :=
  ⟨R.neg_mem h.mem, fun i => (h.reduction i).neg, (T.neg h.mem).trans (by rw [h.eq])⟩

protected lemma sub (h : T.Tick x a d) (k : T.Tick y b e) :
    T.Tick (fun i => x i - y i) (a-b) (d-e) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

protected lemma mul (h : T.Tick x a d) (k : T.Tick y b e) :
    T.Tick (fun i => x i * y i) (a*b) (d*b + a*e) :=
  ⟨R.mul_mem h.mem k.mem, fun i => (h.reduction i).mul (k.reduction i),
    (T.mul h.mem k.mem h.reduction k.reduction).trans (by rw [h.eq, k.eq])⟩

end Tick

variable (T) in
lemma ink_tick (u : ℤ_[p]) :
    T.Tick (fun _ => Gal.ink p u) (PadicInt.toZMod u) 0 :=
  ⟨sample_ink R u, fun _ => ink_reduces _, T.ink u⟩

variable (T) in
lemma zero_tick : T.Tick (fun _ => 0) 0 0 := by simpa using T.ink_tick 0

variable (T) in
lemma one_tick : T.Tick (fun _ => 1) 1 0 := by simpa using T.ink_tick 1

def MTick (T : Tap R) (X : ι → Mat (QL p)) (A D : Mat (ZMod p)) : Prop :=
  ∀ i j, T.Tick (fun k => X k i j) (A i j) (D i j)

def md (T : Tap R) (X : ι → Mat (QL p)) : Mat (ZMod p) :=
  Matrix.of fun i j => T.d (fun k => X k i j)

namespace MTick

variable {X Y : ι → Mat (QL p)} {A B D E : Mat (ZMod p)}

lemma match_d (h : T.MTick X A D) (k : T.MTick Y B E) (w : ∀ i, X i = Y i) : D = E :=
  Matrix.ext fun i j => (h i j).match_d (k i j) (fun _ => by rw [w])

lemma mem (h : T.MTick X A D) : MatIn R X := fun _ _ => (h ..).mem

lemma zero_iff (h : T.MTick X A D) : D = 0 ↔ MatIn T.ker X := by
  constructor
  · rintro rfl i j
    exact ⟨(h i j).mem, (h i j).eq⟩
  · exact fun k => Matrix.ext fun i j => (h i j).zero_d (k ..)

protected lemma add (h : T.MTick X A D) (k : T.MTick Y B E) :
    T.MTick (fun i => X i + Y i) (A+B) (D+E) :=
  fun i j => (h i j).add (k i j)

protected lemma sub (h : T.MTick X A D) (k : T.MTick Y B E) :
    T.MTick (fun i => X i - Y i) (A-B) (D-E) :=
  fun i j => (h i j).sub (k i j)

lemma trace (h : T.MTick X A D) : T.Tick (fun i => (X i).trace) A.trace D.trace := by
  simp only [Matrix.trace_fin_two]
  exact (h 0 0).add (h 1 1)

protected lemma mul (h : T.MTick X A D) (k : T.MTick Y B E) :
    T.MTick (fun i => X i * Y i) (A*B) (D*B + A*E) := by
  intro i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
  rw [add_add_add_comm (D i 0 * _)]
  exact ((h i 0).mul (k 0 j)).add ((h i 1).mul (k 1 j))

protected lemma smul {x : ι → QL p} {a d : ZMod p}
    (hx : T.Tick x a d) (h : T.MTick X A D) :
    T.MTick (fun i => x i • X i) (a • A) (d • A + a • D) :=
  fun i j => hx.mul (h i j)

lemma det_one (h : T.MTick X 1 D) : T.Tick (fun i => (X i).det) 1 D.trace := by
  simp only [Matrix.det_fin_two, Matrix.trace_fin_two]
  simpa using ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))

end MTick

variable (T)

lemma mat_tick {X : ι → Mat (QL p)} (h : MatIn R X) {A}
    (e : ∀ i, MatRed (X i) A) : T.MTick X A (T.md X) :=
  fun i j => ⟨h i j, fun k => e k i j, rfl⟩

lemma mat_ink (u : Mat ℤ_[p]) :
    T.MTick (fun _ => (Gal.ink p).mapMatrix u) (PadicInt.toZMod.mapMatrix u) 0 :=
  fun _ _ => T.ink_tick _

lemma mat_one : T.MTick (fun _ => 1) 1 0 := by simpa only [map_one] using T.mat_ink 1

end Tap

end OAI.NumberTheory.RankCircuits.XL.Gal
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Gal.Adj -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North


def sl (p : Nat.Primes) : Submodule (ZMod p) (Mat (ZMod p)) :=
  LinearMap.ker (Matrix.traceLinearMap _ _ _)

variable {p q : Nat.Primes}

lemma mem_sl (x : Mat (ZMod p)) : x ∈ sl p ↔ x.trace = 0 := Iff.rfl

lemma sl_trace (x : sl p) : x.1.trace = 0 := x.property

lemma finrank_sl (p : Nat.Primes) : Module.finrank (ZMod p) (sl p) = 3 := by
  let f := Matrix.traceLinearMap (Fin 2) (ZMod p) (ZMod p)
  have surj : Function.Surjective f := fun c =>
    ⟨Matrix.single 0 0 c, Matrix.trace_single_eq_same (0 : Fin 2) c⟩
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj, finrank_top, Module.finrank_matrix,
      Fintype.card_fin, Module.finrank_self] at h
  change Module.finrank (ZMod p) f.ker = 3
  omega


def slAdj (p : Nat.Primes) : (Mat (ZMod p))ˣ →* Module.End (ZMod p) (sl p) where
  toFun g :=
    { toFun x := ⟨g.val * x.val * (g⁻¹).val, (mem_sl _).mpr ((Matrix.trace_units_conj g x.val).trans (sl_trace x))⟩
      map_add' x y := by
        apply Subtype.ext
        simp only [Submodule.coe_add, mul_add, add_mul]
      map_smul' a x := by
        apply Subtype.ext
        simp only [Submodule.coe_smul_of_tower, mul_smul_comm, smul_mul_assoc, RingHom.id_apply] }
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (1 : (Mat (ZMod p))ˣ).val * x.val * ((1 : (Mat (ZMod p))ˣ)⁻¹).val = x.val
    rw [inv_one, Units.val_one, one_mul, mul_one]
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (g*h).val * x.val * ((g*h)⁻¹).val = g.val * (h.val * x.val * (h⁻¹).val) * (g⁻¹).val
    simp only [mul_inv_rev, Units.val_mul, mul_assoc]

lemma slAdj_val (g : (Mat (ZMod p))ˣ) (x : sl p) :
    (slAdj p g x).val = g.val * x.val * (g⁻¹).val := rfl

variable {G : Type} [Group G] [TopologicalSpace G] {χ : G →* ℤ_[p]ˣ}

namespace Resid

variable (r : Resid χ)

def adj : G →* Module.End (ZMod p) (sl p) := (slAdj p).comp r.rho.toHomUnits

lemma adj_val (g : G) (x : sl p) :
    (r.adj g x).val = r.rho g * x.val * r.rho g⁻¹ := rfl

lemma adj_val_mul (g : G) (x : sl p) :
    (r.adj g x).val * r.rho g = r.rho g * x.val := by
  rw [adj_val, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]


def fixSl : Submodule (ZMod p) (sl p) where
        carrier := {x | ∀ g, r.adj g x = x}
        zero_mem' := fun _ => map_zero _
  /- -/ add_mem' {x y} hx hy g := by rw [map_add, hx, hy]
        smul_mem' a x hx g := by rw [map_smul, hx]

lemma mem_fixSl {x : sl p} : x ∈ r.fixSl ↔ ∀ g, r.adj g x = x := Iff.rfl

lemma mem_fixSl_comm {x : sl p} :
    x ∈ r.fixSl ↔ ∀ g, r.rho g * x.val = x.val * r.rho g := by
  constructor
  · intro h g
    rw [← adj_val_mul, r.mem_fixSl.mp h g]
  · intro h g
    apply Subtype.ext
    rw [adj_val, h, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

def h0 : ℕ := Module.finrank (ZMod p) r.fixSl

lemma h0_le : r.h0 ≤ 3 := r.fixSl.finrank_le.trans (finrank_sl p).le

def IsCocycle (c : G → sl p) : Prop :=
  Continuous c ∧ ∀ g h, c (g*h) = c g + r.adj g (c h)

def cocycles : Submodule (ZMod p) (G → sl p) where
        carrier := {c | r.IsCocycle c}
        zero_mem' := by
          refine ⟨continuous_const, fun g h => ?_⟩
          rw [Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, map_zero, add_zero]
  /- -/ add_mem' {c d} hc hd := by
          refine ⟨hc.1.add hd.1, fun g h => ?_⟩
          simp only [Pi.add_apply]
          rw [hc.2, hd.2, map_add, add_add_add_comm]
        smul_mem' a c hc := by
          refine ⟨hc.1.const_smul _, fun g h => ?_⟩
          rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, hc.2, smul_add, map_smul]

lemma mem_cocycles {c : G → sl p} : c ∈ r.cocycles ↔ r.IsCocycle c := Iff.rfl

def cobd : sl p →ₗ[ZMod p] (G → sl p) where
  toFun x g := r.adj g x - x
  map_add' x y := by
    funext g
    rw [Pi.add_apply, map_add, add_sub_add_comm]
  map_smul' a x := by
    funext g
    rw [RingHom.id_apply, Pi.smul_apply, map_smul, smul_sub]

lemma cobd_apply (x : sl p) (g : G) : r.cobd x g = r.adj g x - x := rfl

lemma ker_cobd : r.cobd.ker = r.fixSl := by
  apply Submodule.ext
  intro x
  simp only [LinearMap.mem_ker, funext_iff, cobd_apply, Pi.zero_apply, sub_eq_zero, mem_fixSl]

lemma finrank_cobd_add : Module.finrank (ZMod p) r.cobd.range + r.h0 = 3 := by
  rw [h0, ← ker_cobd, r.cobd.finrank_range_add_finrank_ker, finrank_sl]

lemma adj_continuous [IsTopologicalGroup G] (x : sl p) :
    Continuous (fun g => r.adj g x) :=
  ((r.continuous.mul continuous_const).mul (r.continuous.comp continuous_inv)).subtype_mk _

lemma cobd_isCocycle [IsTopologicalGroup G] (x : sl p) : r.IsCocycle (r.cobd x) := by
  refine ⟨(r.adj_continuous x).sub continuous_const, fun g h => ?_⟩
  rw [cobd_apply, cobd_apply, cobd_apply, map_mul, mul_apply_eq_comp, map_sub]
  abel

end Resid

end OAI.NumberTheory.RankCircuits.XL.Gal
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Gal.Motion -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North


variable {p q : Nat.Primes} {ι : Type}
variable {G : Type} [Group G] [TopologicalSpace G] {χ : G →* ℤ_[p]ˣ} {r : Resid χ}

namespace Resid


structure Jet (r : Resid χ) (d : G → Mat (ZMod p)) : Prop where
  continuous : Continuous d
  mul (g h) : d (g*h) = d g * r.rho h + r.rho g * d h
  det (g) : (d g * r.rho g⁻¹).trace = 0

def tangent (r : Resid χ) : Submodule (ZMod p) (G → Mat (ZMod p)) where
        carrier := {d | r.Jet d}
        zero_mem' := by
          refine ⟨continuous_const, ?_, ?_⟩ <;> simp
  /- -/ add_mem' {x y} hx hy := by
          refine ⟨hx.continuous.add hy.continuous, fun g h => ?_, fun g => ?_⟩
          · rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, hx.mul, hy.mul,
        /- -/ add_mul, mul_add, add_add_add_comm]
          · rw [Pi.add_apply, add_mul, Matrix.trace_add, hx.det, hy.det, add_zero]
        smul_mem' a x hx := by
          refine ⟨hx.continuous.const_smul a, fun g h => ?_, fun g => ?_⟩
          · rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, hx.mul,
              smul_mul_assoc, mul_smul_comm, smul_add]
          · rw [Pi.smul_apply, smul_mul_assoc, Matrix.trace_smul, hx.det, smul_zero]

variable {d : G → Mat (ZMod p)}

lemma mem_tangent : d ∈ r.tangent ↔ r.Jet d := Iff.rfl

namespace Jet

variable (hd : r.Jet d)

include hd

lemma one : d 1 = 0 := by
  have e := hd.mul 1 1
  rw [one_mul, map_one, one_mul, mul_one] at e
  exact add_left_cancel (e.symm.trans (add_zero _).symm)

def coc (hd : r.Jet d) (g : G) : sl p :=
  ⟨d g * r.rho g⁻¹, (mem_sl _).mpr (hd.det g)⟩

lemma coc_val (g : G) : (hd.coc g).val = d g * r.rho g⁻¹ := rfl

lemma coc_mul_rho (g : G) : (hd.coc g).val * r.rho g = d g := by
  rw [coc_val, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]

lemma coc_mul (g h : G) : hd.coc (g*h) = hd.coc g + r.adj g (hd.coc h) := by
  apply Subtype.ext
  rw [Submodule.coe_add, adj_val, coc_val, coc_val, coc_val,
    hd.mul, add_mul, mul_inv_rev, map_mul]
  simp only [mul_assoc]
  rw [← mul_assoc (r.rho h), ← map_mul, mul_inv_cancel, map_one, one_mul]

lemma isCocycle [ContinuousInv G] : r.IsCocycle hd.coc :=
  ⟨(hd.continuous.mul (r.continuous.comp continuous_inv)).subtype_mk _, hd.coc_mul⟩

end Jet

variable (r)

def cocMap [ContinuousInv G] (d : r.tangent) : r.cocycles :=
  let hd := mem_tangent.mp d.property
  ⟨hd.coc, hd.isCocycle⟩

lemma cocMap_injective [ContinuousInv G] : Function.Injective r.cocMap := by
  intro d e h
  have hd := mem_tangent.mp d.property
  have he := mem_tangent.mp e.property
  have hc : hd.coc = he.coc := congrArg Subtype.val h
  apply Subtype.ext
  funext g
  rw [← hd.coc_mul_rho, ← he.coc_mul_rho, hc]

def motion : Mat (ZMod p) →ₗ[ZMod p] (G → Mat (ZMod p)) where
  toFun x g := x * r.rho g - r.rho g * x
  map_add' x y := by
    funext g
    rw [Pi.add_apply, add_mul, mul_add, add_sub_add_comm]
  map_smul' a x := by
    funext g
    rw [RingHom.id_apply, Pi.smul_apply, smul_mul_assoc, mul_smul_comm, smul_sub]

lemma motion_apply (x : Mat (ZMod p)) (g) :
    r.motion x g = x * r.rho g - r.rho g * x := rfl

lemma motion_trace (x : Mat (ZMod p)) (g) : (r.motion x g).trace = 0 := by
  rw [motion_apply, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

lemma motion_jet (x : Mat (ZMod p)) : r.Jet (r.motion x) := by
  refine ⟨(continuous_const.mul r.continuous).sub (r.continuous.mul continuous_const),
    fun g h => ?_, fun g => ?_⟩
  · rw [motion_apply, motion_apply, motion_apply, map_mul, sub_mul, mul_sub,
      mul_assoc, mul_assoc, mul_assoc, sub_add_sub_cancel]
  · rw [motion_apply, sub_mul, Matrix.trace_sub, mul_assoc, ← map_mul, mul_inv_cancel,
      Matrix.trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, mul_one, one_mul, sub_self]

def swing : sl p →ₗ[ZMod p] (G → Mat (ZMod p)) := r.motion.comp (sl p).subtype

lemma swing_def (x : sl p) : r.swing x = r.motion x.val := rfl

lemma swing_jet (x : sl p) : r.Jet (r.swing x) := r.motion_jet _

lemma swing_le : r.swing.range ≤ r.tangent := by rintro _ ⟨x,rfl⟩; exact r.swing_jet x

lemma swing_ker : r.swing.ker = r.fixSl := by
  apply Submodule.ext
  intro x
  rw [LinearMap.mem_ker, mem_fixSl_comm, funext_iff]
  exact forall_congr' fun g => (sub_eq_zero.trans eq_comm)

lemma swing_finrank : Module.finrank (ZMod p) r.swing.range + r.h0 = 3 := by
  rw [h0, ← swing_ker, LinearMap.finrank_range_add_finrank_ker, finrank_sl]

lemma motion_swing (ht : (2 : ZMod p) ≠ 0) (x : Mat (ZMod p)) :
    r.motion x ∈ r.swing.range := by
  have h : x - (x.trace/2) • 1 ∈ sl p := by
    rw [mem_sl, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      Nat.cast_ofNat, smul_eq_mul, div_mul_cancel₀ _ ht, sub_self]
  refine ⟨⟨_, h⟩, ?_⟩
  change r.motion (_ - _) = _
  have he : r.motion 1 = 0 := by ext; simp [motion_apply]
  rw [map_sub, map_smul, he, smul_zero, sub_zero]

lemma swing_coc (x : sl p) (g) :
    (r.swing_jet x).coc g = x - r.adj g x := by
  apply Subtype.ext
  rw [Submodule.coe_sub, adj_val, Jet.coc_val, swing_def, motion_apply, sub_mul,
    mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

end Resid

end OAI.NumberTheory.RankCircuits.XL.Gal
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Gal.Pool -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North


variable {p q : Nat.Primes} {ι : Type}
variable {G : Type} [Group G] [TopologicalSpace G] {χ : G →* ℤ_[p]ˣ} {r : Resid χ}

def pool (z : ι → Lifting r) : Subalgebra ℤ_[p] (ι → QL p) :=
  Algebra.adjoin ℤ_[p] {f | ∃ g i j, f = fun k => (z k).rho g i j}

lemma pool_le {z : ι → Lifting r} {R : Subalgebra ℤ_[p] (ι → QL p)} :
    pool z ≤ R ↔ EntriesIn R z := by
  rw [pool, Algebra.adjoin_le_iff]
  exact ⟨fun h g i j => h ⟨g,i,j,rfl⟩, by rintro h _ ⟨g,i,j,rfl⟩; exact h g i j⟩

lemma pool_in (z : ι → Lifting r) : EntriesIn (pool z) z := pool_le.mp le_rfl

lemma pool_dry (z : ι → Lifting r) : Dry (pool z) := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨g,i,j,rfl⟩
    exact ⟨_, fun k => (z k).reduction g i j⟩
  | algebraMap u => exact ⟨_, fun _ => ink_reduces u⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨_, fun i => (ha i).add (hb i)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨_, fun i => (ha i).mul (hb i)⟩

lemma pool_fg [Finite ι] [ContinuousMul G] [BaireSpace G] [CompactSpace G]
    (z : ι → Lifting r) : (pool z).toSubmodule.FG := by
  choose E hfin he using fun i => ql_matrix_range (z i).rho (z i).continuous
  apply (mint_fg E hfin).of_le
  change pool z ≤ mint E
  exact pool_le.mpr fun g i j => mem_mint.mpr fun k =>
    ⟨he k g i j, ((z k).reduction g i j).norm_le⟩

lemma pool_compact [Finite ι] [ContinuousMul G] [BaireSpace G] [CompactSpace G]
    (z : ι → Lifting r) : IsCompact (pool z : Set (ι → QL p)) :=
  sample_compact (pool_fg z)

namespace Tap

variable {z : ι → Lifting r} (T : Tap (pool z))


def jet (g : G) : Mat (ZMod p) := T.md (fun i => (z i).rho g)

lemma jet_tick (g : G) : T.MTick (fun i => (z i).rho g) (r.rho g) (T.jet g) :=
  T.mat_tick (pool_in z g) (fun i => (z i).reduction g)

lemma jet_trace (g : G) : T.Tick (fun i => (z i).tr g) (r.tr g) ((T.jet g).trace) :=
  (T.jet_tick g).trace

lemma jet_zero : T.jet = 0 ↔ EntriesIn T.ker z :=
  funext_iff.trans (forall_congr' fun g => (T.jet_tick g).zero_iff)

theorem isJet : r.Jet T.jet := by
  refine ⟨continuous_matrix (fun i j => ?_), fun g h => ?_, fun g => ?_⟩
  · exact T.continuous.comp_continuous
      (continuous_pi fun k => (z k).continuous.matrix_elem i j) (fun g => pool_in z g i j)
  · exact (T.jet_tick _).match_d ((T.jet_tick g).mul (T.jet_tick h))
      (fun _ => map_mul ..)
  · let u := matLift (r.rho g⁻¹)
    have h := (T.jet_tick g).mul (T.mat_ink u)
    have hu : PadicInt.toZMod.mapMatrix u = r.rho g⁻¹ := matLift_red _
    rw [hu, ← map_mul, mul_inv_cancel, map_one, mul_zero, add_zero] at h
    apply h.det_one.match_d (T.ink_tick ((χ g : ℤ_[p]) * u.det))
    intro i
    rw [Matrix.det_mul, (z i).det, map_mul, RingHom.map_det]

end Tap


theorem pool_test [Finite ι] [ContinuousMul G] [BaireSpace G] [CompactSpace G]
    {z : ι → Lifting r} {R : Subalgebra ℤ_[p] (ι → QL p)}
    (h : ∀ T : Tap (pool z), pool z ⊓ R ≤ T.ker → T.jet = 0) :
    EntriesIn R z := by
  rw [← pool_le]
  by_contra hn
  obtain ⟨T, ⟨x,hx,ne⟩, hd⟩ := Tap.separation (pool_fg z) (pool_dry z) R hn
  have hj := h T (fun y hy => ⟨hy.1, hd y hy.1 hy.2⟩)
  have he : pool z ≤ T.ker := pool_le.mpr (T.jet_zero.mp hj)
  exact ne (he hx).2

end OAI.NumberTheory.RankCircuits.XL.Gal
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Gal.Trace -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North

variable {p : Nat.Primes} {ι : Type}

open Polynomial in
lemma integral_family [Finite ι] {x : ι → QL p} (h : ∀ i, ‖x i‖ ≤ 1) :
    IsIntegral ℤ_[p] x := by
  cases nonempty_fintype ι
  have hroot (i) : ∃ f : ℤ_[p][X], f.Monic ∧ aeval (x i) f = 0 :=
    (North.integral_iff ..).mpr (h i)
  choose f hf hr using hroot
  refine ⟨∏ i, f i, monic_prod_of_monic _ _ (fun i _ => hf i), ?_⟩
  change aeval x _ = 0
  funext i
  change (Pi.evalAlgHom ℤ_[p] _ i) (aeval x _) = 0
  rw [← aeval_algHom_apply, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hr i)

open Polynomial in

lemma mem_of_integral_inv {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {S : Subalgebra R A} {x y : A} (hx : x ∈ S) (hm : x * y = 1) (hi : IsIntegral R y) :
    y ∈ S := by
  obtain ⟨f, mf, hy⟩ := hi
  let : Invertible y := ⟨x,hm,by rw [mul_comm, hm]⟩
  have hz : aeval x f.reverse = 0 :=
    (eval₂_reverse_eq_zero_iff _ y f).mpr hy
  rw [← X_mul_divX_add f.reverse, coeff_zero_reverse, mf.leadingCoeff,
      map_add, map_mul, aeval_X, map_one, map_one] at hz
  have hxy := congrArg (· * y) hz
  rw [add_mul, mul_right_comm, hm, one_mul, one_mul, zero_mul, ← neg_eq_iff_add_eq_zero] at hxy
  rw [← hxy]
  apply neg_mem
  rw [show x = S.val ⟨x,hx⟩ from rfl, aeval_algHom_apply]
  exact Subtype.coe_prop _

lemma inv_mem_sample [Finite ι] {R : Subalgebra ℤ_[p] (ι → QL p)} {x : ι → QL p}
    (hx : x ∈ R) (hu : ∀ i, ‖x i‖ = 1) :
    (fun i => (x i)⁻¹) ∈ R := by
  apply mem_of_integral_inv hx
  · exact funext fun i => mul_inv_cancel₀ (norm_ne_zero_iff.mp ((hu i).trans_ne one_ne_zero))
  · exact integral_family fun i => by simp [hu]

lemma residue_two (hp : 3 ≤ (p : ℕ)) : (2 : ZMod p) ≠ 0 := by
  simpa using mt (CharP.cast_eq_zero_iff (ZMod p) p 2).mp
    (Nat.not_dvd_of_pos_of_lt (by decide) hp)

lemma mem_half [Finite ι] (hp : 3 ≤ (p : ℕ)) (R : Subalgebra ℤ_[p] (ι → QL p)) :
    (fun _ => (2 : QL p)⁻¹) ∈ R := by
  have h : (fun _ => (2 : QL p)) ∈ R := by simpa only [map_ofNat] using sample_ink R 2
  have hred : Reduces (2 : QL p) (2 : ZMod p) := by simpa using Reduces.natCast (p := p) 2
  exact inv_mem_sample h fun _ => hred.norm_eq (residue_two hp)

namespace Packet

variable {a : Anchor p}

lemma entry00 (V : Packet a) (g : GQ) :
    V.rho g 0 0 = (V.tr g + V.tr (conjInf * g)) * 2⁻¹ := by
  simp only [Lifting.tr, map_mul, sigma, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  simp
  ring

lemma entry11 (V : Packet a) (g : GQ) :
    V.rho g 1 1 = V.tr g - V.rho g 0 0 := by
  simp [Lifting.tr, Matrix.trace_fin_two]

lemma entry_cross (V : Packet a) (g h : GQ) :
    V.rho g 0 1 * V.rho h 1 0 = V.rho (g*h) 0 0 - V.rho g 0 0 * V.rho h 0 0 := by
  simp [map_mul, Matrix.mul_apply, Fin.sum_univ_two]

lemma entry10 (V : Packet a) (g : GQ) :
    V.rho g 1 0 = V.rho (a.h*g) 0 0 - V.rho a.h 0 0 * V.rho g 0 0 := by
  rw [← entry_cross, upper, one_mul]

lemma entry01 (V : Packet a) (g : GQ) :
    V.rho g 0 1 = (V.rho (g*a.h) 0 0 - V.rho g 0 0 * V.rho a.h 0 0) * (V.rho a.h 1 0)⁻¹ := by
  rw [← entry_cross, mul_assoc, mul_inv_cancel₀ V.lower, mul_one]

theorem ext_tr {V W : Packet a} (h : ∀ g, V.tr g = W.tr g) : V = W := by
  have h00 (g) : V.rho g 0 0 = W.rho g 0 0 := by rw [entry00, entry00, h, h]
  have h10 (g) : V.rho g 1 0 = W.rho g 1 0 := by rw [entry10, entry10, h00, h00, h00]
  apply ext
  intro g
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00 _
  · change V.rho g 0 1 = W.rho g 0 1
    rw [entry01, entry01, h00, h00, h00, h10]
  · exact h10 _
  · change V.rho g 1 1 = W.rho g 1 1
    rw [entry11, entry11, h, h00]


theorem trace_gen [Finite ι] (z : ι → Packet a)
    {R : Subalgebra ℤ_[p] (ι → QL p)} (ht : ∀ g, (fun i => (z i).tr g) ∈ R) :
    EntriesIn R (fun i => (z i).toLifting) := by
  have h00 (g) : (fun i => (z i).rho g 0 0) ∈ R := by
    simp only [entry00]
    exact R.mul_mem (R.add_mem (ht g) (ht (conjInf*g))) (mem_half a.three_le R)
  have h10 (g) : (fun i => (z i).rho g 1 0) ∈ R := by
    simp only [entry10]
    exact R.sub_mem (h00 (a.h*g)) (R.mul_mem (h00 a.h) (h00 g))
  have hu : (fun i => ((z i).rho a.h 1 0)⁻¹) ∈ R :=
    inv_mem_sample (h10 a.h) fun i => ((z i).reduction _ _ _).norm_eq a.lower
  intro g i j
  fin_cases i <;> fin_cases j
  · exact h00 _
  · change (fun i => (z i).rho g 0 1) ∈ R
    simp only [entry01]
    exact R.mul_mem (R.sub_mem (h00 (g*a.h)) (R.mul_mem (h00 g) (h00 a.h))) hu
  · exact h10 _
  · change (fun i => (z i).rho g 1 1) ∈ R
    simp only [entry11]
    exact R.sub_mem (ht g) (h00 g)

end Packet

end OAI.NumberTheory.RankCircuits.XL.Gal
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Gal.Polish -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North


variable {p q : Nat.Primes} {ι : Type}
variable {G : Type} [Group G] [TopologicalSpace G] {χ : G →* ℤ_[p]ˣ} {r : Resid χ}

open scoped Matrix

lemma adjugate_eq {A : Type*} [CommRing A] (x : Mat A) :
    x.adjugate = x.trace • 1 - x := by
  rw [Matrix.adjugate_fin_two, Matrix.trace_fin_two]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp

namespace MatRed

variable {X : Mat (QL p)} {A : Mat (ZMod p)}

lemma adjugate (h : MatRed X A) : MatRed X.adjugate A.adjugate := by
  rw [adjugate_eq, adjugate_eq]
  exact (MatRed.smul h.trace .one).sub h

protected lemma inv (h : MatRed X A) (hne : A.det ≠ 0) : MatRed X⁻¹ A⁻¹ := by
  rw [Matrix.inv_def, Matrix.inv_def, Ring.inverse_eq_inv, Ring.inverse_eq_inv]
  exact MatRed.smul (h.det.inv hne) h.adjugate

lemma det_one (h : MatRed X 1) : Reduces X.det 1 := by
  simpa only [Matrix.det_one] using h.det

lemma inv_one (h : MatRed X 1) : MatRed X⁻¹ 1 := by
  simpa using h.inv (by simp)

end MatRed

namespace MatIn

variable {R : Subalgebra ℤ_[p] (ι → QL p)} {X Y : ι → Mat (QL p)}

protected lemma sub (h : MatIn R X) (k : MatIn R Y) : MatIn R (fun i => X i - Y i) :=
  fun i j => R.sub_mem (h i j) (k i j)

protected lemma smul {x} (hx : x ∈ R) (h : MatIn R X) : MatIn R (fun i => x i • X i) :=
  fun i j => R.mul_mem hx (h i j)

lemma det (h : MatIn R X) : (fun i => (X i).det) ∈ R := by
  simp only [Matrix.det_fin_two]
  exact R.sub_mem (R.mul_mem (h 0 0) (h 1 1)) (R.mul_mem (h 0 1) (h 1 0))

lemma adjugate (h : MatIn R X) : MatIn R (fun i => (X i).adjugate) := by
  simp only [adjugate_eq]
  exact (MatIn.smul h.trace .one).sub h

protected lemma inv [Finite ι] (h : MatIn R X) (hn : ∀ i, ‖(X i).det‖ = 1) :
    MatIn R (fun i => (X i)⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact .smul (inv_mem_sample h.det hn) h.adjugate

protected lemma sum {J : Type*} {s : Finset J} {x : J → ι → Mat (QL p)}
    (h : ∀ k ∈ s, MatIn R (x k)) : MatIn R (fun i => ∑ k ∈ s, x k i) := by
  intro i j
  convert R.sum_mem (fun k hk => h k hk i j) using 1
  funext a
  simp only [Matrix.sum_apply, Finset.sum_apply]

end MatIn


structure Spot (G : Type) where
  g : G
  i : Fin 2
  j : Fin 2

def Spot.atMat {G A : Type} (s : Spot G) (D : G → Mat A) : A := D s.g s.i s.j

def Spot.see (s : Spot G) : (G → Mat (ZMod p)) →ₗ[ZMod p] ZMod p where
  toFun := s.atMat
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

namespace Polish

open IsUltrametricDist

variable {J : Type} [Fintype J] [DecidableEq J]


structure Kit (r : Resid χ) (J : Type) [DecidableEq J] where
  spot : J → Spot G
  target : J → ℤ_[p]
  residue (j) : PadicInt.toZMod (target j) = (spot j).atMat r.rho
  coeff : J → Mat (ZMod p)
  cut (i j) : (spot i).atMat (r.motion (coeff j)) = if j = i then 1 else 0

namespace Kit

variable (k : Kit r J)

def base (j : J) : Mat (QL p) :=
  (ink p).mapMatrix (matLift (k.coeff j))

omit [Fintype J] in
lemma base_red (j) : MatRed (k.base j) (k.coeff j) := by
  simpa only [base, matLift_red] using MatRed.ink_map (matLift (k.coeff j))

def spin (u : J → QL p) : Mat (QL p) :=
  1 + ∑ j, u j • k.base j

def changeRho (V : Lifting r) (u : J → QL p) (g : G) : Mat (QL p) :=
  k.spin u * V.rho g * (k.spin u)⁻¹

def step (V : Lifting r) (u : J → QL p) (j : J) : QL p :=
  u j + (ink p (k.target j) - (k.spot j).atMat (k.changeRho V u))

variable {u v : J → QL p}

lemma spin_red (hu : ∀ j, Reduces (u j) 0) : MatRed (k.spin u) 1 := by
  suffices h : MatRed (∑ j, u j • k.base j) 0 by
    simpa only [spin, add_zero] using MatRed.one.add h
  intro i j
  rw [Matrix.sum_apply]
  have each (a) : MatRed (u a • k.base a) 0 := by
    simpa only [zero_smul] using MatRed.smul (hu a) (k.base_red a)
  simpa using Reduces.sum (s := Finset.univ) (fun a _ => each a i j)

lemma spin_unit (hu : ∀ j, Reduces (u j) 0) : IsUnit (k.spin u).det :=
  isUnit_iff_ne_zero.mpr ((k.spin_red hu).det_one.ne one_ne_zero)

variable (V : Lifting r)

lemma change_red (hu : ∀ j, Reduces (u j) 0) (g) :
    MatRed (k.changeRho V u g) (r.rho g) := by
  have h := k.spin_red hu
  simpa only [changeRho, one_mul, mul_one] using (h.mul (V.reduction g)).mul h.inv_one

lemma step_red (hu : ∀ j, Reduces (u j) 0) (j) : Reduces (k.step V u j) 0 := by
  have hs : Reduces ((k.spot j).atMat (k.changeRho V u)) ((k.spot j).atMat r.rho) :=
    k.change_red V hu _ _ _
  simpa only [step, k.residue, sub_self, add_zero] using
    (hu j).add ((ink_reduces (k.target j)).sub hs)


def coefM (u v : J → QL p) (g : G) (j : J) : Mat (QL p) :=
  (k.base j * V.rho g - k.changeRho V u g * k.base j) * (k.spin v)⁻¹

lemma coef_red (hu : ∀ j, Reduces (u j) 0) (hv : ∀ j, Reduces (v j) 0) (g) (j) :
    MatRed (k.coefM V u v g j) (r.motion (k.coeff j) g) := by
  rw [Resid.motion_apply, ← mul_one (_ - _)]
  have h := k.base_red j
  exact ((h.mul (V.reduction g)).sub ((k.change_red V hu g).mul h)).mul
    (k.spin_red hv).inv_one

lemma slide (hu : ∀ j, Reduces (u j) 0) (g) :
    k.changeRho V u g * k.spin u = k.spin u * V.rho g := by
  rw [changeRho, mul_assoc, Matrix.nonsing_inv_mul _ (k.spin_unit hu), mul_one]

lemma change_diff (hu : ∀ j, Reduces (u j) 0) (hv : ∀ j, Reduces (v j) 0) (g) :
    k.changeRho V u g - k.changeRho V v g =
      ∑ j, (u j - v j) • k.coefM V u v g j := by
  let d := k.spin u - k.spin v
  have hd : d = ∑ j, (u j - v j) • k.base j := by
    simp only [d, spin, add_sub_add_left_eq_sub, sub_smul, Finset.sum_sub_distrib]
  calc
    _ = (d * V.rho g - k.changeRho V u g * d) * (k.spin v)⁻¹ := by
      dsimp only [d]
      rw [sub_mul (k.spin u), mul_sub, slide _ _ hu,
        sub_sub_sub_cancel_left, sub_mul, mul_assoc,
        Matrix.mul_nonsing_inv _ (k.spin_unit hv), mul_one]
      rfl
    _ = _ := by
      rw [hd, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_mul_assoc]
      rfl

lemma step_close (hu : ∀ j, Reduces (u j) 0) (hv : ∀ j, Reduces (v j) 0)
    {s : ℝ} (hs : 0 < s) (h : ∀ j, ‖u j - v j‖ ≤ s) (i) :
    ‖k.step V u i - k.step V v i‖ < s := by
  let t := k.spot i
  let c (j) := k.coefM V u v t.g j t.i t.j
  have small (j) : ‖(if j = i then 1 else 0) - c j‖ < 1 := by
    have rj : Reduces (c j) (if j = i then 1 else 0) := by
      rw [← k.cut i j]
      exact k.coef_red V hu hv t.g j t.i t.j
    refine Reduces.close ?_ rj
    split
    · exact .one
    · exact .zero
  have diff :
      t.atMat (k.changeRho V u) - t.atMat (k.changeRho V v) =
        ∑ j, (u j - v j) * c j := by
    change (k.changeRho V u t.g - k.changeRho V v t.g) t.i t.j = _
    rw [change_diff _ _ hu hv, Matrix.sum_apply]
    rfl
  have e : k.step V u i - k.step V v i =
      ∑ j, (u j - v j) * ((if j = i then 1 else 0) - c j) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← diff]
    have hit : (∑ j, (u j - v j) * (if j = i then 1 else 0)) = u i - v i := by simp
    rw [hit, step, step]
    dsimp only [t]
    abel
  rw [e]
  obtain ⟨j, _, le⟩ := exists_norm_finsetSum_le_of_nonempty ⟨i,Finset.mem_univ i⟩
    (fun j => (u j - v j) * ((if j = i then 1 else 0) - c j))
  refine le.trans_lt ?_
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (h j) (norm_nonneg _)).trans_lt
    (mul_lt_of_lt_one_right hs (small j))

private lemma fixed {X : Type*} [MetricSpace X] (s : Set X)
    (hc : IsCompact s) (hn : s.Nonempty)
    (f : X → X) (hm : Set.MapsTo f s s)
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → dist (f x) (f y) < dist x y) :
    ∃ x ∈ s, x = f x := by
  have hl : LipschitzOnWith 1 f s := by
    refine .of_dist_le_mul fun x hx y hy => ?_
    rw [NNReal.coe_one, one_mul]
    by_cases he : x = y
    · simp [he]
    exact (h x hx y hy he).le
  have cd : ContinuousOn (fun x => dist x (f x)) s :=
    continuous_dist.comp_continuousOn (continuous_id.continuousOn.prodMk hl.continuousOn)
  obtain ⟨x, hx, he⟩ := hc.exists_isMinOn hn cd
  exact ⟨x, hx, of_not_not fun ne => (h _ hx _ (hm hx) ne).not_ge (he (hm hx))⟩

def Solution (u : J → QL p) : Prop := (∀ j, Reduces (u j) 0) ∧ u = k.step V u

lemma unique (hu : k.Solution V u) (hv : k.Solution V v) : u = v := by
  by_contra ne
  have pos := dist_pos.mpr ne
  apply lt_irrefl (dist u v)
  nth_rw 1 [hu.2, hv.2]
  rw [dist_pi_lt_iff pos]
  intro i
  rw [dist_eq_norm]
  exact k.step_close V hu.1 hv.1 pos (fun j => by rw [← dist_eq_norm]; exact dist_le_pi_dist ..) i

lemma exact_target (hu : k.Solution V u) (i) :
    (k.spot i).atMat (k.changeRho V u) = ink p (k.target i) := by
  have h := congrFun hu.2 i
  rw [step, eq_comm, add_eq_left, sub_eq_zero] at h
  exact h.symm

lemma spin_in {R : Subalgebra ℤ_[p] (ι → QL p)}
    (s : ι → J → QL p) (hs : ∀ j, (fun i => s i j) ∈ R) :
    MatIn R (fun i => k.spin (s i)) := by
  unfold spin
  exact MatIn.one.add (MatIn.sum fun j _ => MatIn.smul (hs j) (MatIn.ink_map _ _))

lemma step_in [Finite ι] (z : ι → Lifting r) (s : ι → J → QL p)
    (hs : ∀ j, (fun i => s i j) ∈ pool z)
    (hr : ∀ i j, Reduces (s i j) 0) (j) :
    (fun i => k.step (z i) (s i) j) ∈ pool z := by
  have h := k.spin_in s hs
  have hb := h.inv (fun i => ((k.spin_red (hr i)).det_one).norm_eq one_ne_zero)
  have hc := (h.mul (pool_in z (k.spot j).g)).mul hb
  exact (pool z).add_mem (hs j) ((pool z).sub_mem (sample_ink _ _) (hc (k.spot j).i (k.spot j).j))

variable [ContinuousMul G] [CompactSpace G] [BaireSpace G]

lemma sample_solution [Finite ι] (z : ι → Lifting r) :
    ∃ s : ι → J → QL p, (∀ i, k.Solution (z i) (s i)) ∧
      ∀ j, (fun i => s i j) ∈ pool z := by
  cases nonempty_fintype ι
  let P : Set (ι → QL p) := {x | x ∈ pool z ∧ ∀ i, Reduces (x i) 0}
  have hc : IsCompact P := by
    have he : P = (pool z : Set (ι → QL p)) ∩ Metric.ball 0 1 :=
      Set.ext fun _ => and_congr_right fun _ => by
        simp only [reduces_zero, Metric.mem_ball, dist_zero_right, pi_norm_lt_iff one_pos]
    rw [he]
    exact (pool_compact z).inter_right (isClosed_ball _ _)
  let S : Set (J → ι → QL p) := {x | ∀ j, x j ∈ P}
  have hs : IsCompact S := isCompact_pi_infinite fun _ => hc
  have hn : S.Nonempty := ⟨0, fun _ => ⟨(pool z).zero_mem, fun _ => .zero⟩⟩
  let f (x : J → ι → QL p) j i := k.step (z i) (fun a => x a i) j
  have hm : Set.MapsTo f S S := fun x hx j =>
    ⟨k.step_in z (fun i a => x a i) (fun a => (hx a).1) (fun i a => (hx a).2 i) j,
      fun i => k.step_red (z i) (u := fun a => x a i) (fun a => (hx a).2 i) j⟩
  have close : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist (f x) (f y) < dist x y := by
    intro x hx y hy ne
    have pos := dist_pos.mpr ne
    refine (dist_pi_lt_iff pos).mpr fun j => (dist_pi_lt_iff pos).mpr fun i => ?_
    rw [dist_eq_norm]
    refine k.step_close (z i) (fun a => (hx a).2 i) (fun a => (hy a).2 i) pos (fun a => ?_) j
    rw [← dist_eq_norm]
    exact (dist_le_pi_dist (x a) (y a) i).trans (dist_le_pi_dist ..)
  obtain ⟨x, hx, e⟩ := fixed S hs hn f hm close
  exact ⟨fun i j => x j i, fun i =>
    ⟨fun j => (hx j).2 i, funext fun j => congrFun (congrFun e j) i⟩,
    fun j => (hx j).1⟩

lemma solution : ∃ u, k.Solution V u := by
  obtain ⟨s, hs, _⟩ := k.sample_solution (fun _ : Unit => V)
  exact ⟨_, hs ()⟩

lemma gauge :
    ∃ b : Gauge r, ∀ V j, (k.spot j).atMat (b.slice V).rho = ink p (k.target j) := by
  choose u hu using k.solution
  refine ⟨{ spin := fun V => k.spin (u V)
            back := fun V => (k.spin (u V))⁻¹
            spin_back := fun V => Matrix.mul_nonsing_inv _ (k.spin_unit (hu V).1)
            back_spin := fun V => Matrix.nonsing_inv_mul _ (k.spin_unit (hu V).1)
            spin_reduction := fun V => k.spin_red (hu V).1
            back_reduction := fun V => (k.spin_red (hu V).1).inv_one
            generate := ?_ }, fun V => k.exact_target V (hu V)⟩
  intro ι _ R z hz
  obtain ⟨s, hs, he⟩ := k.sample_solution z
  have eq : s = fun i => u (z i) := funext fun i => k.unique _ (hs i) (hu _)
  rw [eq] at he
  have h := k.spin_in (fun i => u (z i)) (fun j => pool_le.mpr hz (he j))
  exact ⟨h, h.inv (fun i => ((k.spin_red (hu _).1).det_one).norm_eq one_ne_zero)⟩

end Kit
end Polish




theorem gauge_selector [ContinuousMul G] [CompactSpace G] [BaireSpace G]
    (r : Resid χ) {J : Type} [Finite J] (s : J → Spot G) (t : J → ℤ_[p])
    (ht : ∀ j, PadicInt.toZMod (t j) = (s j).atMat r.rho)
    (h : Function.Surjective fun x j => (s j).atMat (r.motion x)) :
    ∃ b : Gauge r, ∀ V j, (s j).atMat (b.slice V).rho = ink p (t j) := by
  classical
  cases nonempty_fintype J
  choose c hc using fun j => h (fun i => if j = i then 1 else 0)
  exact Polish.Kit.gauge ⟨s, t, ht, c, fun i j => congrFun (hc j) i⟩

end OAI.NumberTheory.RankCircuits.XL.Gal
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Patch.Wash -/
section
section
namespace OAI.NumberTheory.RankCircuits.XL.Wash


abbrev Line (α : Type) := List (Option α)

structure Weight (α : Type) where
  val : α → ℕ
  pos : ∀ i, 0 < val i

structure Tone (α β : Type) extends Weight α where
  color : α → β → ℤ

variable (p : Nat.Primes) {α β : Type} (w : Weight α) (t : Tone α β)
variable {A : Type} [CommRing A] (f : α → A)


def Weight.weight (i : Option α) : ℕ := i.elim 6 w.val

def Weight.mass (l : Line α) : ℕ := (l.map w.weight).sum

def Tone.paint (i : Option α) : β → ℤ := i.elim 0 t.color
def Tone.tail (l : Line α) : β → ℤ := (l.map t.paint).sum

def drop (i : Option α) : A := i.elim (p.val : A) f

def stain (l : Line α) : A := (l.map (drop p f)).prod

section
variable [Algebra ℤ_[p] A]


noncomputable def Weight.deep (n : ℕ) : Submodule ℤ_[p] A :=
  Submodule.span ℤ_[p] {x | ∃ l, n ≤ w.mass l ∧ stain p f l = x}



def Dye (l m : Line α) : Prop :=
  w.mass l = w.mass m ∧
  ∃ u : ℤ_[p]ˣ, stain p f l - (u : ℤ_[p]) • stain p f m ∈ w.deep p f (w.mass l + 1)

def Ties : Prop :=
  ∀ ⦃l m : Line α⦄, t.mass l = t.mass m → t.tail l = t.tail m → Dye p t.toWeight f l m
end


def Tone.Clear : Prop :=
  ∀ ⦃l m : Line α⦄, none ∉ l → none ∉ m → t.tail l = t.tail m → t.mass l = t.mass m

@[simp] theorem Weight.weight_none : w.weight none = 6 := rfl
@[simp] theorem Weight.weight_some (i) : w.weight (some i) = w.val i := rfl
@[simp] theorem Weight.mass_nil : w.mass [] = 0 := rfl
@[simp] theorem Weight.mass_cons (i l) : w.mass (i :: l) = w.weight i + w.mass l := rfl
@[simp] theorem Weight.mass_append (l m) :
    w.mass (l ++ m) = w.mass l + w.mass m := by
  simp [Weight.mass]
@[simp] theorem Weight.mass_replicate (n : ℕ) (i : Option α) :
    w.mass (List.replicate n i) = n * w.weight i := by
  simp [Weight.mass]
theorem Weight.mass_perm {l m : Line α} (h : List.Perm l m) : w.mass l = w.mass m :=
  (h.map _).sum_eq

@[simp] theorem Tone.paint_none : t.paint none = 0 := rfl
@[simp] theorem Tone.paint_some (i) : t.paint (some i) = t.color i := rfl
@[simp] theorem Tone.tail_nil : t.tail [] = 0 := rfl
@[simp] theorem Tone.tail_cons (i l) : t.tail (i :: l) = t.paint i + t.tail l := rfl
@[simp] theorem Tone.tail_append (l m) :
    t.tail (l ++ m) = t.tail l + t.tail m := by
  simp [Tone.tail]
@[simp] theorem Tone.tail_replicate (n : ℕ) (i : Option α) :
    t.tail (List.replicate n i) = n • t.paint i := by
  simp [Tone.tail]
theorem Tone.tail_perm {l m : Line α} (h : List.Perm l m) : t.tail l = t.tail m :=
  (h.map _).sum_eq

@[simp] theorem drop_none : drop p f none = (p.val : A) := rfl
@[simp] theorem drop_some (i) : drop p f (some i) = f i := rfl
@[simp] theorem stain_nil : stain p f [] = 1 := rfl
@[simp] theorem stain_cons (i l) : stain p f (i :: l) = drop p f i * stain p f l := rfl
@[simp] theorem stain_append (l m) :
    stain p f (l ++ m) = stain p f l * stain p f m := by
  simp [stain]
@[simp] theorem stain_replicate (n : ℕ) (i : Option α) :
    stain p f (List.replicate n i) = drop p f i ^ n := by
  simp [stain]
theorem stain_perm {l m : Line α} (h : List.Perm l m) : stain p f l = stain p f m :=
  (h.map _).prod_eq

namespace Weight

theorem weight_pos (i) : 0 < w.weight i := by
  cases i with
  | none => exact Nat.succ_pos 5
  | some i => exact w.pos i

theorem length_le_mass (l : Line α) : l.length ≤ w.mass l := by
  induction l with
  | nil => simp
  | cons i _ ih =>
    rw [List.length_cons, Nat.add_comm, mass_cons]
    exact Nat.add_le_add (w.weight_pos i) ih

variable [Algebra ℤ_[p] A]

theorem stain_mem_deep {n} {l : Line α} (h : n ≤ w.mass l) :
    stain p f l ∈ w.deep p f n :=
  Submodule.subset_span ⟨l, h, rfl⟩

theorem drop_mem_deep {n} {i : Option α} (h : n ≤ w.weight i) :
    drop p f i ∈ w.deep p f n := by
  simpa using w.stain_mem_deep p f (n := n) (l := [i]) (by simpa using h)

theorem var_mem_deep {n} {i : α} (h : n ≤ w.val i) : f i ∈ w.deep p f n :=
  w.drop_mem_deep p f (i := some i) h

theorem prime_mem_deep {n} (h : n ≤ 6) : (p.val : A) ∈ w.deep p f n :=
  w.drop_mem_deep p f (i := none) h

theorem one_mem_deep : (1 : A) ∈ w.deep p f 0 :=
  w.stain_mem_deep p f (l := []) (Nat.zero_le _)

variable {p w f}

theorem deep_le {n} {S : Submodule ℤ_[p] A}
    (h : ∀ l, n ≤ w.mass l → stain p f l ∈ S) :
    w.deep p f n ≤ S := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨l, hl, rfl⟩
  exact h l hl

variable (p w f) in
theorem deep_anti : Antitone (w.deep p f) :=
  fun _ _ h => deep_le fun _ hl => w.stain_mem_deep p f (h.trans hl)

theorem deep_mul {n m} {x y : A} (hx : x ∈ w.deep p f n) (hy : y ∈ w.deep p f m) :
    x * y ∈ w.deep p f (n + m) := by
  let z := w.deep p f (n + m)
  change x ∈ z.comap (LinearMap.mulRight ℤ_[p] y)
  refine deep_le ?_ hx
  intro l hl
  change y ∈ z.comap (LinearMap.mulLeft ℤ_[p] (stain p f l))
  refine deep_le ?_ hy
  intro k hk
  change stain p f l * stain p f k ∈ w.deep p f (n + m)
  rw [← stain_append]
  exact w.stain_mem_deep p f (by rw [mass_append]; exact Nat.add_le_add hl hk)

theorem deep_mul_of_le {k n m} (hk : k ≤ n + m) {x y : A}
    (hx : x ∈ w.deep p f n) (hy : y ∈ w.deep p f m) :
    x * y ∈ w.deep p f k :=
  w.deep_anti p f hk (deep_mul hx hy)

theorem deep_pow {n} {x : A} (hx : x ∈ w.deep p f n) (m : ℕ) :
    x ^ m ∈ w.deep p f (n*m) := by
  induction m with
  | zero => rw [mul_zero, pow_zero]; exact w.one_mem_deep p f
  | succ m ih => rw [Nat.mul_succ, pow_succ]; exact deep_mul ih hx

variable (p w f)

theorem algebraMap_mem_deep (a : ℤ_[p]) : algebraMap ℤ_[p] A a ∈ w.deep p f 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ _ (w.one_mem_deep p f)

theorem deep_zero :
    w.deep p f 0 = (Algebra.adjoin ℤ_[p] (Set.range f)).toSubmodule := by
  apply le_antisymm
  · refine deep_le fun l _ => ?_
    change stain p f l ∈ Algebra.adjoin ℤ_[p] (Set.range f)
    induction l with
    | nil => rw [stain_nil]; exact one_mem _
    | cons i l ih =>
      rw [stain_cons]
      refine mul_mem ?_ (ih (Nat.zero_le _))
      cases i with
      | none => rw [drop_none]; exact natCast_mem _ _
      | some i => exact Algebra.subset_adjoin ⟨i, rfl⟩
  intro x hx
  refine Algebra.adjoin_induction ?_
    (w.algebraMap_mem_deep p f) (fun _ _ _ _ => add_mem) (fun _ _ _ _ => deep_mul) hx
  rintro _ ⟨_, rfl⟩
  exact w.var_mem_deep p f (Nat.zero_le _)

end Weight

namespace Dye
variable [Algebra ℤ_[p] A] {p w f} {l m k : Line α}

theorem of_eq (hm : w.mass l = w.mass m) (h : stain p f l = stain p f m) :
    Dye p w f l m :=
  ⟨hm, 1, by rw [Units.val_one, one_smul, h, sub_self]; exact zero_mem _⟩

theorem refl (l) : Dye p w f l l := of_eq rfl rfl

theorem perm (h : List.Perm l m) : Dye p w f l m :=
  of_eq (w.mass_perm h) (stain_perm p f h)

theorem symm (h : Dye p w f l m) : Dye p w f m l := by
  obtain ⟨h, u, hu⟩ := h
  refine ⟨h.symm, u⁻¹, ?_⟩
  have h' := neg_mem (Submodule.smul_mem _ (↑u⁻¹ : ℤ_[p]) hu)
  rwa [h, smul_sub, neg_sub, smul_smul, Units.inv_mul, one_smul] at h'

theorem trans (h : Dye p w f l m) (g : Dye p w f m k) : Dye p w f l k := by
  obtain ⟨h, u, hu⟩ := h
  obtain ⟨g, v, hv⟩ := g
  refine ⟨h.trans g, u*v, ?_⟩
  rw [← h] at hv
  have h' := add_mem hu (Submodule.smul_mem _ (u : ℤ_[p]) hv)
  rwa [smul_sub, sub_add_sub_cancel, smul_smul] at h'

instance : Trans (Dye p w f) (Dye p w f) (Dye p w f) := ⟨trans⟩

theorem append_right (h : Dye p w f l m) (k) :
    Dye p w f (l ++ k) (m ++ k) := by
  obtain ⟨h, u, hu⟩ := h
  refine ⟨by rw [w.mass_append, w.mass_append, h], u, ?_⟩
  rw [stain_append, stain_append, ← smul_mul_assoc, ← sub_mul, w.mass_append, add_right_comm]
  exact Weight.deep_mul hu (w.stain_mem_deep p f le_rfl)

theorem append_left (h : Dye p w f l m) (k) :
    Dye p w f (k ++ l) (k ++ m) :=
  (perm List.perm_append_comm).trans ((h.append_right _).trans (perm List.perm_append_comm))

theorem cons (h : Dye p w f l m) (i) : Dye p w f (i :: l) (i :: m) :=
  h.append_left [i]

theorem append {l' m'} (h : Dye p w f l m) (h' : Dye p w f l' m') :
    Dye p w f (l ++ l') (m ++ m') :=
  (h.append_right _).trans (h'.append_left _)
end Dye

end OAI.NumberTheory.RankCircuits.XL.Wash
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Gal.Chart -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North

variable {p q : Nat.Primes} {r : LRes p q}



structure Chart (b : Gauge r) (c : Set (Lifting r)) where
  Index : Type
  Labels : Type
  finiteIndex : Finite Index
  finiteLabels : Finite Labels
  dim : Nat.card Labels = r.h0 + (if q = p then 3 else 0)
  tone : Wash.Tone Index Labels
  clear : q ≠ p → tone.Clear
  coord : Index → Lifting r → QL p
  small {V} (hv : V ∈ c) (i) : ‖coord i V‖ < 1
  generation {ι : Type} [Finite ι] {z : ι → Lifting r} (hz : ∀ i, z i ∈ c)
      {R : Subalgebra ℤ_[p] (ι → QL p)} :
    EntriesIn R (b.slice ∘ z) ↔ ∀ i, coord i ∘ z ∈ R
  ties {ι : Type} [Finite ι] {z : ι → Lifting r} (hz : ∀ i, z i ∈ c) :
    Wash.Ties p tone (fun i => coord i ∘ z)

instance {p q : Nat.Primes} {r : LRes p q} {b : Gauge r} {c} (ch : Chart b c) : Finite ch.Index := ch.finiteIndex
instance {p q : Nat.Primes} {r : LRes p q} {b : Gauge r} {c} (ch : Chart b c) : Finite ch.Labels := ch.finiteLabels

lemma Chart.ink {b : Gauge r} {c} (ch : Chart b c) {V : Lifting r}
    (hv : V ∈ c) (hs : V.Solid) (i) : IsInk (ch.coord i V) :=
  isInk_iff_unit.mpr ((ch.generation (z := fun _ : Unit => V) (fun _ => hv)).mp
    (b.entries_slice (solid_iff_unit.mp hs)) i)


class AtP : Prop where
  chart {p : Nat.Primes} (hp : (p : ℕ) = 3 ∨ (p : ℕ) = 5) (r : LRes p p) :
    ∃ b : Gauge r, Nonempty (Chart b Set.univ)

end OAI.NumberTheory.RankCircuits.XL.Gal
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Patch.WashFree -/
section
section
namespace OAI.NumberTheory.RankCircuits.XL.Wash
noncomputable section

variable {α : Type}



namespace Tone

open Classical in
def free (α : Type) : Tone α α where
  val _ := 6
  pos _ := by decide
  color i j := if i = j then 1 else 0

theorem mass_free (l : Line α) : (free α).mass l = l.length * 6 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [Weight.mass_cons, ih, List.length_cons, add_mul, one_mul, add_comm]
    cases i <;> rfl

theorem tail_free [DecidableEq α] (l : Line α) (i : α) :
    (free α).tail l i = l.count (some i) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [tail_cons, Pi.add_apply, ih, List.count_cons, add_comm]
    cases x with
    | none => simp
    | some j =>
      by_cases h : j = i <;> simp [h, free]

private theorem counts_free [DecidableEq α] {l m : Line α}
    (h : (free α).tail l = (free α).tail m) (i : α) :
    l.count (some i) = m.count (some i) := by
  simpa [tail_free] using congrFun h i

theorem clear_free (α : Type) : (free α).Clear := by
  classical
  intro l m hl hm h
  apply Weight.mass_perm
  rw [List.perm_iff_count]
  rintro (_ | i)
  · rw [List.count_eq_zero_of_not_mem hl, List.count_eq_zero_of_not_mem hm]
  · exact counts_free h i


end Tone

theorem ties_free (p : Nat.Primes) {A : Type} [CommRing A] [Algebra ℤ_[p] A] (f : α → A) :
    Ties p (Tone.free α) f := by
  classical
  intro l m h h'
  rw [Tone.mass_free, Tone.mass_free] at h
  apply Dye.perm
  have aux {l m : Line α} (h : m.length ≤ l.length)
      (h' : (Tone.free α).tail l = (Tone.free α).tail m)
      (hn : l.count none ≤ m.count none) : l.Perm m := by
    refine List.Subperm.perm_of_length_le (List.subperm_ext_iff.mpr ?_) h
    rintro (_ | i) -
    · exact hn
    · exact (Tone.counts_free h' i).le
  rcases le_total (l.count none) (m.count none) with hx | hx
  · exact aux (by omega) h' hx
  · exact (aux (by omega) h'.symm hx).symm

end
end OAI.NumberTheory.RankCircuits.XL.Wash
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Gal.Thin -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North


variable {p : Nat.Primes}


def Thin (p : Nat.Primes) (n : ℕ) (X : Type) : Prop := Finite X ∧ Nat.card X ≤ (p : ℕ)^n

namespace Thin

variable {X Y : Type} {m n : ℕ}

lemma inj (h : Thin p n Y) (f : X → Y) (hf : Function.Injective f) : Thin p n X :=
  have := h.1
  ⟨Finite.of_injective f hf, (Nat.card_le_card_of_injective _ hf).trans h.2⟩

lemma cancel [Nonempty Y] (h : Thin p n (X × Y)) (hy : (p : ℕ)^m ≤ Nat.card Y)
    {r : ℕ} (hn : n ≤ r + m) : Thin p r X := by
  have := h.1
  refine ⟨Finite.of_injective (fun x => (x, (Classical.ofNonempty : Y)))
    (fun _ _ e => congrArg Prod.fst e), ?_⟩
  apply le_of_mul_le_mul_right _ (pow_pos p.2.pos m)
  rw [← pow_add]
  exact (Nat.mul_le_mul_left _ hy).trans ((Nat.card_prod X Y).ge.trans
    (h.2.trans (Nat.pow_le_pow_right p.2.pos hn)))

lemma card_p : Nat.card (ZMod p) = (p : ℕ) := by
  rw [Nat.card_eq_fintype_card, ZMod.card]

lemma card_module (p : Nat.Primes) (V : Type) [AddCommGroup V] [Module (ZMod p) V]
    [Finite V] : Nat.card V = (p : ℕ)^Module.finrank (ZMod p) V :=
  (Module.natCard_eq_pow_finrank (K := ZMod p)).trans (by rw [card_p])


lemma detect {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (h : Thin p n V) {J : Type} [Nonempty J] (f : J → V →ₗ[ZMod p] ZMod p)
    (sep : ∀ v, (∀ i, f i v = 0) → v = 0) :
    ∃ g : Fin n → J, ∀ v, (∀ j, f (g j) v = 0) → v = 0 := by
  induction n generalizing V with
  | zero =>
    have := h.1
    cases nonempty_fintype V
    have hc := h.2
    rw [Nat.card_eq_fintype_card, pow_zero, Fintype.card_le_one_iff] at hc
    exact ⟨Fin.elim0, fun v _ => hc v 0⟩
  | succ n ih =>
    by_cases e : ∀ v i, f i v = 0
    · exact ⟨Classical.ofNonempty, fun v _ => sep v (e v)⟩
    push Not at e
    obtain ⟨v, i, hi⟩ := e
    have hd : Thin p (n+1) ((f i).ker × ZMod p) := by
      refine h.inj (fun t => t.1.val + t.2 • v) ?_
      rintro ⟨x,a⟩ ⟨y,b⟩ (e : x.val + a • v = y.val + b • v)
      have e' := congrArg (f i) e
      rw [map_add, map_add, LinearMap.mem_ker.mp x.property, LinearMap.mem_ker.mp y.property,
        map_smul, map_smul, zero_add, zero_add] at e'
      obtain rfl : a = b := mul_right_cancel₀ hi e'
      exact Prod.ext (Subtype.ext (add_right_cancel e)) rfl
    have hk : Thin p n (f i).ker :=
      hd.cancel (m := 1) (by rw [pow_one, card_p]) le_rfl
    obtain ⟨g,hg⟩ := ih hk (fun j => (f j).comp (f i).ker.subtype)
      (fun x hx => Subtype.ext (sep _ hx))
    refine ⟨Fin.cons i g, fun x hx => ?_⟩
    exact congrArg Subtype.val (hg ⟨x, hx 0⟩ (fun j => hx j.succ))

lemma coordinates {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    {J : Type} [Nonempty J] (f : J → V →ₗ[ZMod p] ZMod p)
    (sep : ∀ v, (∀ i, f i v = 0) → v = 0) :
    ∃ g : Fin (Module.finrank (ZMod p) V) → J,
      Function.Bijective fun v j => f (g j) v := by
  obtain ⟨g,hg⟩ := detect ⟨inferInstance,(card_module p V).le⟩ f sep
  cases nonempty_fintype V
  refine ⟨g, (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩⟩
  · intro x y h
    apply sub_eq_zero.mp
    apply hg
    intro j
    rw [map_sub, sub_eq_zero]
    exact congrFun h j
  · rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, card_module p V,
      Nat.card_fun, Nat.card_fin, card_p]

end Thin

end OAI.NumberTheory.RankCircuits.XL.Gal
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Gal.Spray -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North


variable {p q : Nat.Primes} {ι : Type}
variable {G : Type} [Group G] [TopologicalSpace G] {χ : G →* ℤ_[p]ˣ} {r : Resid χ}

namespace Tap

variable {z : ι → Lifting r}

def empty (z : ι → Lifting r) : Tap (pool z) where
  dry := pool_dry _
  d _ := 0
  continuous := continuous_const.continuousOn
  ink _ := rfl
  add _ _ := (add_zero _).symm
  mul _ _ _ _ := by simp

def plus (T U : Tap (pool z)) : Tap (pool z) where
  dry := T.dry
  d x := T.d x + U.d x
  continuous := T.continuous.add U.continuous
  ink u := by rw [T.ink, U.ink, add_zero]
  add hx hy := by rw [T.add hx hy, U.add hx hy, add_add_add_comm]
  mul hx hy a' _ ex ey := by rw [T.mul hx hy ex ey, U.mul hx hy ex ey, add_mul, mul_add, add_add_add_comm]

def scale (a : ZMod p) (T : Tap (pool z)) : Tap (pool z) where
  dry := T.dry
  d x := a * T.d x
  continuous := continuousOn_const.mul T.continuous
  ink u := by rw [T.ink, mul_zero]
  add hx hy := by rw [T.add hx hy, mul_add]
  mul hx hy a' _ ex ey := by rw [T.mul hx hy ex ey, mul_add, mul_assoc, mul_left_comm a a']

variable {κ : Type}

lemma proj {x} (hx : x ∈ pool z) (f : κ → ι) : x ∘ f ∈ pool (z ∘ f) := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨g,i,j,rfl⟩
    exact pool_in (z ∘ f) g i j
  | algebraMap u => exact sample_ink _ _
  | add _ _ _ _ hx hy => exact add_mem hx hy
  | mul _ _ _ _ hx hy => exact mul_mem hx hy

def extend (f : κ → ι) (T : Tap (pool (z ∘ f))) : Tap (pool z) where
  dry := pool_dry _
  d x := T.d (x ∘ f)
  continuous := T.continuous.comp
    (continuous_pi (fun _ => continuous_apply _)).continuousOn (fun _ hx => proj hx f)
  ink u := T.ink u
  add hx hy := T.add (proj hx f) (proj hy f)
  mul hx hy _ _ ex ey := T.mul (proj hx f) (proj hy f) (fun _ => ex _) (fun _ => ey _)

end Tap

variable {A : Type}






def spray (c : Set A) (f : A → Lifting r) (kills : Set (A → QL p)) :
          Submodule (ZMod p) (G → Mat (ZMod p)) where
        carrier := {D | ∃ (ι : Type) (_ : Finite ι) (z : ι → A) (_ : ∀ i, z i ∈ c)
          (T : Tap (pool (f ∘ z))), (∀ x ∈ kills, T.d (x ∘ z) = 0) ∧ T.jet = D}
        zero_mem' :=
          ⟨Empty, inferInstance, Empty.elim, fun i => i.elim, .empty _, fun _ _ => rfl, rfl⟩
        smul_mem' := by
          rintro a _ ⟨ι, fin, z, hz, T, hT, rfl⟩
          refine ⟨ι, fin, z, hz, T.scale a, fun x hx => ?_, rfl⟩
          change a * T.d (x ∘ z) = 0
          rw [hT x hx, mul_zero]
  /- -/ add_mem' := by
          rintro _ _ ⟨ι, fin, z, hz, T, hT, rfl⟩ ⟨κ, fin', w, hw, U, hU, rfl⟩
          let y := Sum.elim z w
          have hy : ∀ i, y i ∈ c := by rintro (i|i); exact hz i; exact hw i
          refine ⟨ι ⊕ κ, inferInstance, y, hy,
            .plus (.extend Sum.inl T) (.extend Sum.inr U), fun x hx => ?_, rfl⟩
          change T.d (x ∘ z) + U.d (x ∘ w) = 0
          rw [hT x hx, hU x hx, add_zero]

lemma spray_le (c : Set A) (f : A → Lifting r) (kills : Set (A → QL p)) :
    spray c f kills ≤ r.tangent := by
  rintro _ ⟨_,_,_,_,T,_,rfl⟩
  exact T.isJet

def Gauge.spray (b : Gauge r) (c : Set (Lifting r)) :=
  Gal.spray c b.slice ∅

lemma Gauge.mem_spray (b : Gauge r) {c : Set (Lifting r)} {d} :
    d ∈ b.spray c ↔
    ∃ (ι : Type) (_ : Finite ι) (z : ι → Lifting r) (_ : ∀ i, z i ∈ c)
      (T : Tap (pool (b.slice ∘ z))), T.jet = d := by
  constructor
  · rintro ⟨ι,fin,z,hz,T,_,e⟩
    exact ⟨ι,fin,z,hz,T,e⟩
  · rintro ⟨ι,fin,z,hz,T,e⟩
    exact ⟨ι,fin,z,hz,T,by simp,e⟩

lemma Gauge.spray_le (b : Gauge r) (c) : b.spray c ≤ r.tangent :=
  Gal.spray_le ..

end OAI.NumberTheory.RankCircuits.XL.Gal
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Gal.Smooth -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North


variable {p q : Nat.Primes} {ι : Type}
variable {G : Type} [Group G] [TopologicalSpace G] {χ : G →* ℤ_[p]ˣ} {r : Resid χ}

open Module Wash

instance spot_nonempty (G : Type) [Nonempty G] : Nonempty (Spot G) :=
  ⟨⟨Classical.ofNonempty, 0, 0⟩⟩

omit [Group G] [TopologicalSpace G] in
lemma spot_zero {d : G → Mat (ZMod p)} (h : ∀ s : Spot G, s.atMat d = 0) :
    d = 0 :=
  funext fun g => Matrix.ext fun i j => h ⟨g,i,j⟩

lemma Resid.finite_swing (r : Resid χ) : Finite r.swing.range :=
  Set.finite_range _

namespace Gauge


def Sharp (b : Gauge r) : Prop :=
  ∀ (c : Set (Lifting r)) d, d ∈ b.spray c → d ∈ r.swing.range → d = 0


theorem exists_sharp [ContinuousMul G] [CompactSpace G] [BaireSpace G] (r : Resid χ) :
    ∃ b : Gauge r, b.Sharp := by
  have := r.finite_swing
  obtain ⟨s, hinj, hsurj⟩ := Thin.coordinates
    (fun u : Spot G => u.see.comp r.swing.range.subtype)
    (fun d h => Subtype.ext (spot_zero h))
  let t j : ℤ_[p] := ((s j).atMat r.rho).val
  have ht (j) : PadicInt.toZMod (t j) = (s j).atMat r.rho := by simp [t]
  have surj : Function.Surjective (fun x j => (s j).atMat (r.motion x)) := by
    intro z
    obtain ⟨⟨_, x, rfl⟩, e⟩ := hsurj z
    exact ⟨x.val,e⟩

  obtain ⟨b,hb⟩ := gauge_selector r s t ht surj
  refine ⟨b, fun c d hm hd => ?_⟩
  obtain ⟨ι, _, z, _, T, rfl⟩ := b.mem_spray.mp hm
  suffices (⟨T.jet,hd⟩ : r.swing.range) = 0 from congrArg Subtype.val this
  apply hinj
  funext j
  change (s j).atMat T.jet = 0
  exact (T.jet_tick (s j).g (s j).i (s j).j).match_d (T.ink_tick (t j)) (fun _ => hb ..)

lemma Sharp.add_inj {b : Gauge r} (h : b.Sharp) (c) :
    Function.Injective (fun x : b.spray c × r.swing.range => x.1.val + x.2.val) := by
  rintro ⟨d,x⟩ ⟨e,y⟩ (he : d.val + x.val = e.val + y.val)
  have he' : d.val - e.val = y.val - x.val := by
    rw [sub_eq_sub_iff_add_eq_add, he, add_comm]
  have hd := h c (d.val - e.val) (sub_mem d.property e.property)
    (he'.symm ▸ sub_mem y.property x.property)
  obtain rfl : d = e := Subtype.ext (sub_eq_zero.mp hd)
  exact Prod.ext rfl (Subtype.ext (add_left_cancel he))

lemma Sharp.thin {b : Gauge r} (h : b.Sharp) (c) {n : ℕ}
    (ht : Thin p (n+3) r.tangent) : Thin p (r.h0+n) (b.spray c) := by
  have hall : Thin p (n+3) (b.spray c × r.swing.range) :=
    ht.inj (fun x => ⟨_, add_mem (b.spray_le _ x.1.property) (r.swing_le x.2.property)⟩)
      (fun _ _ he => h.add_inj c (congrArg Subtype.val he))
  have := r.finite_swing
  have := r.swing_finrank
  exact hall.cancel (Thin.card_module p _).ge (by omega)

section

variable {r : LRes p q}


theorem chart_smooth (b : Gauge r) (c)
    (h : Thin p (r.h0 + (if q = p then 3 else 0)) (b.spray c)) :
    Nonempty (Chart b c) := by
  obtain ⟨s,hs⟩ := h.detect (fun u => (Spot.see u).comp (b.spray c).subtype)
    (fun _ hd => Subtype.ext (spot_zero hd))
  let t j : ℤ_[p] := ((s j).atMat r.rho).val
  let J := Fin (r.h0 + (if q = p then 3 else 0))
  refine ⟨{ Index := J
            Labels := J
            finiteIndex := inferInstance
            finiteLabels := inferInstance
            dim := Nat.card_fin _
            tone := Tone.free J
            clear := fun _ => Tone.clear_free J
            coord := fun j V => (s j).atMat (b.slice V).rho - ink p (t j)
            small := ?_
            generation := ?_
            ties := fun _ => ties_free .. }⟩
  · intro V _ j
    exact ((b.slice V).reduction (s j).g (s j).i (s j).j).near_ink
  · intro ι _ z hz R
    constructor
    · exact fun he j => R.sub_mem (he (s j).g (s j).i (s j).j) (sample_ink _ _)
    intro hall
    refine pool_test fun T hk => ?_
    have hm : T.jet ∈ b.spray c := b.mem_spray.mpr ⟨ι,inferInstance,z,hz,T,rfl⟩
    refine congrArg Subtype.val (hs ⟨_,hm⟩ (fun j => ?_))
    have htick := T.jet_tick (s j).g (s j).i (s j).j
    apply htick.zero_d
    apply hk
    refine ⟨htick.mem, ?_⟩
    let x i := (s j).atMat (b.slice (z i)).rho
    change x ∈ R
    rw [← sub_add_cancel x (fun _ => ink p (t j))]
    exact R.add_mem (hall j) (sample_ink _ _)

end
end Gauge


def HasChart (r : LRes p p) : Prop :=
  ∃ b : Gauge r, Nonempty (Chart b Set.univ)

theorem HasChart.of_cocycles (r : LRes p p) (h : Thin p 6 r.cocycles) : HasChart r := by
  obtain ⟨b, hb⟩ := Gauge.exists_sharp r
  refine ⟨b, b.chart_smooth _ ?_⟩
  rw [ite_eq_left rfl]
  exact hb.thin _ (h.inj _ r.cocMap_injective)

end OAI.NumberTheory.RankCircuits.XL.Gal
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Gal.Still -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North


namespace Still

variable {p q : Nat.Primes} {r : LRes p q} {b : Gauge r}
  {d e : GLoc q → Mat (ZMod p)}

lemma inv {P : GLoc q → Prop} (closed : IsClosed {g | P g}) (one : P 1)
    (mul : ∀ g h, P g → P h → P (g*h))
    {g} (hg : P g) : P g⁻¹ := by
  have pow (n : ℕ) : P (g^n) := by
    induction n with
    | zero => rwa [pow_zero]
    | succ n ih => rw [pow_succ]; exact mul _ _ ih hg
  have mem : g⁻¹ ∈ closure (Set.range (g^· : ℕ → GLoc q)) := by
    rw [← closure_range_zpow_eq_pow]
    exact subset_closure ⟨-1,zpow_neg_one g⟩
  exact closure_minimal (Set.range_subset_iff.mpr pow) closed mem

private def subgroup {P : GLoc q → Prop} (closed : IsClosed {g | P g}) (one : P 1)
    (mul : ∀ g h, P g → P h → P (g*h)) : Subgroup (GLoc q) where
  carrier := {g | P g}
  one_mem' := one
  mul_mem' := mul _ _
  inv_mem' := inv closed one mul

lemma inertia_ind (P : GLoc q → Prop) (w : ∀ g ∈ wild q, P g)
    (t : P (tau q)) (closed : IsClosed {g | P g})
    (mul : ∀ g h, P g → P h → P (g*h)) :
    ∀ g ∈ inertia q, P g :=
  fun _ hg => inertia_generates q (subgroup closed (w 1 (one_mem _)) mul)
    closed (fun _ => w _) t hg

lemma gloc_ind (P : GLoc q → Prop) (w : ∀ g ∈ wild q, P g)
    (t : P (tau q)) (f : P (frob q)) (closed : IsClosed {g | P g})
    (mul : ∀ g h, P g → P h → P (g*h)) :
    ∀ g, P g :=
  fun g => (gloc_generates q (subgroup closed (w 1 (one_mem _)) mul)
    closed (fun _ => w _) t f).ge (Subgroup.mem_top g)

lemma jet_ext (hd : r.Jet d) (he : r.Jet e)
    (w : ∀ g ∈ wild q, d g = e g)
    (t : d (tau q) = e (tau q)) (f : d (frob q) = e (frob q)) :
    d = e := by
  apply funext
  exact gloc_ind _ w t f (isClosed_eq hd.continuous he.continuous)
    (fun _ _ a b => by rw [hd.mul, he.mul, a, b])


def calm (r : LRes p q) : Submodule (ZMod p) (sl p) where
        carrier := {x | ∀ g ∈ inertia q, r.adj g x = x}
        zero_mem' _ _ := map_zero _
  /- -/ add_mem' hx hy g hg := by rw [map_add, hx g hg, hy g hg]
        smul_mem' a x hx g hg := by rw [map_smul, hx g hg]

lemma calm_swing (x : calm r) {g} (hg : g ∈ inertia q) :
    r.swing x.val g = 0 := by
  rw [r.swing_def, r.motion_apply, ← r.adj_val_mul, x.property g hg, sub_self]

def Unram (d : GLoc q → Mat (ZMod p)) : Prop :=
  ∀ g ∈ inertia q, d g = 0

lemma unram_coc (hd : r.Jet d) (hu : Unram d) {g} (hg : g ∈ inertia q) : hd.coc g = 0 :=
  Subtype.ext (by rw [hd.coc_val, hu _ hg, zero_mul]; rfl)

lemma unram_calm (hd : r.Jet d) (hu : Unram d) (g : GLoc q) :
    hd.coc g ∈ calm r := by
  intro i hi
  have hm : g⁻¹ * i * g ∈ inertia q := Subgroup.Normal.conj_mem' inferInstance i hi g
  calc
    _ = hd.coc (i*g) := by rw [hd.coc_mul, unram_coc hd hu hi, zero_add]
    _ = hd.coc (g*(g⁻¹ * i * g)) := by rw [← mul_assoc, mul_inv_cancel_left]
    _ = _ := by rw [hd.coc_mul, unram_coc hd hu hm, map_zero, add_zero]

lemma unram_ext (hd : r.Jet d) (hu : Unram d) (he : r.Jet e) (hv : Unram e)
    (h : hd.coc (frob q) = he.coc (frob q)) : d = e := by
  have I g (hg : g ∈ inertia q) : d g = e g := (hu g hg).trans (hv g hg).symm
  exact jet_ext hd he (fun g hg => I g (wild_le_inertia q hg)) (I _ (tau_mem q))
    (by rw [← hd.coc_mul_rho, h, he.coc_mul_rho])


def Fixed (r : LRes p q) (d : GLoc q → Mat (ZMod p)) : Prop :=
  ∃ t, ∀ g ∈ inertia q, d g = r.swing t g

private lemma fixSl_retract (r : LRes p q) :
    ∃ π : ↥(sl p) →ₗ[ZMod p] ↥r.fixSl, ∀ v : ↥r.fixSl, π v.val = v := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl r.fixSl
  exact ⟨Submodule.linearProjOfIsCompl r.fixSl W hW,
    fun v => Submodule.linearProjOfIsCompl_apply_left hW v⟩

private lemma prod_thin_aux (r : LRes p q) :
    Thin p (r.h0 + Module.finrank (ZMod p) (calm r)) (↥r.fixSl × ↥(calm r)) :=
  ⟨inferInstance, le_of_eq (by
    rw [pow_add, Resid.h0]
    exact (Nat.card_prod _ _).trans
      (congrArg₂ (· * ·) (Thin.card_module p ↥r.fixSl) (Thin.card_module p ↥(calm r))))⟩

lemma count (hb : b.Sharp) (c)
    (h : ∀ d ∈ b.spray c, Fixed r d) :
    Thin p r.h0 (b.spray c) := by
  obtain ⟨π, hπ⟩ := fixSl_retract r
  choose t ht using fun d : b.spray c => h d.val d.property
  let w (x : b.spray c × calm r) := x.2.val - t x.1
  let m (x : b.spray c × calm r) := x.1.val + r.swing (w x)
  have hm (x) : r.Jet (m x) :=
    r.tangent.add_mem (b.spray_le c x.1.property) (r.swing_jet _)
  have hu (x) : Unram (m x) := by
    intro g hg
    dsimp only [m, w]
    rw [Pi.add_apply, map_sub, Pi.sub_apply, ht x.1 g hg, calm_swing x.2 hg]
    abel
  let f (x : b.spray c × calm r) : ↥r.fixSl × ↥(calm r) :=
    (π (w x), ⟨_, unram_calm (hm x) (hu x) (frob q)⟩)
  have inj : Function.Injective f := by
    intro x y he
    have hpw : π (w x) = π (w y) := congrArg Prod.fst he
    have eq := unram_ext (hm x) (hu x) (hm y) (hu y) (congrArg (fun z => z.2.val) he)
    have e : (x.1, r.swing.rangeRestrict (w x)) = (y.1, r.swing.rangeRestrict (w y)) :=
      hb.add_inj c eq
    have e1 := congrArg Prod.fst e
    have e2 : r.swing (w x) = r.swing (w y) := congrArg (fun z => z.2.val) e
    have hz : w x - w y ∈ r.fixSl := by
      rw [← r.swing_ker, LinearMap.mem_ker, map_sub, e2, sub_self]
    have ez : (⟨w x - w y, hz⟩ : r.fixSl) = 0 := by
      rw [← hπ ⟨w x - w y, hz⟩, map_sub, hpw, sub_self]
    have ew : w x = w y := sub_eq_zero.mp (congrArg Subtype.val ez)
    dsimp only [w] at ew
    change x.1 = y.1 at e1
    rw [e1] at ew
    exact Prod.ext e1 (Subtype.ext (sub_left_inj.mp ew))
  exact ((prod_thin_aux r).inj f inj).cancel (Thin.card_module p ↥(calm r)).ge le_rfl

lemma chart (hne : q ≠ p) (hb : b.Sharp) (c)
    (h : ∀ d ∈ b.spray c, Fixed r d) :
    Nonempty (Chart b c) := by
  apply b.chart_smooth
  rw [ite_eq_right hne, add_zero]
  exact count hb c h

theorem ur_chart (hne : q ≠ p) (hb : b.Sharp) :
    Nonempty (Chart b {V | V.Ur}) := by
  apply chart hne hb
  intro d hd
  obtain ⟨_, _, z, hz, T, rfl⟩ := b.mem_spray.mp hd
  refine ⟨0, fun g hg => ?_⟩
  rw [map_zero]
  exact (T.jet_tick g).match_d T.mat_one (fun i => (b.slice_ur _).mpr (hz i) g hg)

end Still

end OAI.NumberTheory.RankCircuits.XL.Gal
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Gal.Winds -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North

namespace Still

section

variable {K : Type*} [Field K]

def Scalar (A : Mat K) : Prop := ∃ c : K, A = c • 1

lemma scalar_one : Scalar (1 : Mat K) := ⟨1,(one_smul _ _).symm⟩

lemma Scalar.mul {A B : Mat K} (ha : Scalar A) (hb : Scalar B) : Scalar (A*B) := by
  obtain ⟨a,rfl⟩ := ha
  obtain ⟨b,rfl⟩ := hb
  exact ⟨a*b, by rw [smul_mul_assoc, one_mul, smul_smul]⟩

def cut (A : Mat K) : Mat K := A - (A.trace/2) • 1

lemma trace_cut (h : (2 : K) ≠ 0) (A : Mat K) : (cut A).trace = 0 := by
  rw [cut, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    Nat.cast_ofNat, smul_eq_mul, div_mul_cancel₀ _ h, sub_self]

lemma cut_ne {A : Mat K} (h : ¬Scalar A) : cut A ≠ 0 := fun e => h ⟨_, sub_eq_zero.mp e⟩

lemma commute_cut (A : Mat K) : A * cut A = cut A * A := by
  rw [cut, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

lemma dual (h : (2 : K) ≠ 0) {A : Mat K} (ha : ¬Scalar A) :
    ∃ B : Mat K, B.trace = 0 ∧ (B*A).trace = 1 := by
  obtain ⟨i,j,e⟩ : ∃ i j, cut A i j ≠ 0 := by
    by_contra! hh
    exact cut_ne ha (Matrix.ext hh)
  let B := Matrix.single j i (cut A i j)⁻¹
  refine ⟨cut B, trace_cut h _, ?_⟩
  calc
    _ = (B * cut A).trace := by
      rw [cut, cut, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
        Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
        smul_eq_mul, smul_eq_mul]
      ring
    _ = _ := by rw [Matrix.trace_single_mul, smul_eq_mul, inv_mul_cancel₀ e]

lemma triple {X Y : Mat K} (hx : X.trace = 0) (hy : Y.trace = 0) (A : Mat K) :
    X*Y*A - A*(X*Y) = (Y*A).trace • X - (X*A).trace • Y := by
  have x : X 1 1 = -X 0 0 := eq_neg_of_add_eq_zero_right (by rwa [Matrix.trace_fin_two] at hx)
  have y : Y 1 1 = -Y 0 0 := eq_neg_of_add_eq_zero_right (by rwa [Matrix.trace_fin_two] at hy)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, x, y] <;> ring

end

variable {p : Nat.Primes} {G : Type} [Group G] [TopologicalSpace G]
  {χ : G →* ℤ_[p]ˣ} {r : Resid χ} {d : G → Mat (ZMod p)}



lemma regular (h : (2 : ZMod p) ≠ 0) (hd : r.Jet d)
    {g} (hg : ¬Scalar (r.rho g)) (ht : (d g).trace = 0) :
    ∃ x, r.swing x g = d g := by
  obtain ⟨B, tr, pair⟩ := dual h hg
  have e := triple (sl_trace (hd.coc g)) tr (r.rho g)
  rw [pair, hd.coc_mul_rho, ht, one_smul, zero_smul, sub_zero] at e
  obtain ⟨x, hx⟩ := r.motion_swing h ((hd.coc g).val * B * r.rho g)
  exact ⟨x, by
    rw [hx, r.motion_apply, ← mul_assoc (r.rho g), ← sub_mul, e, hd.coc_mul_rho]⟩

end Still

end OAI.NumberTheory.RankCircuits.XL.Gal
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Gal.WildFixed -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North

namespace Still

open Resid Filter

variable {p q : Nat.Primes} {r : LRes p q} {d : GLoc q → Mat (ZMod p)}
variable (hd : r.Jet d)


def act (g : GLoc q) (x : sl p) := hd.coc g + r.adj g x

lemma act_mul (g h : GLoc q) (x : sl p) :
    act hd (g*h) x = act hd g (act hd h x) := by
  simp only [act, hd.coc_mul, map_mul, mul_apply_eq_comp, map_add, add_assoc]

lemma act_one (x : sl p) : act hd 1 x = x := by
  have : hd.coc 1 = 0 := Subtype.ext (by rw [Jet.coc_val, hd.one, zero_mul]; rfl)
  rw [act, this, zero_add, map_one]
  rfl

lemma act_continuous (x : sl p) : Continuous (fun g => act hd g x) :=
  hd.isCocycle.1.add (r.adj_continuous x)

def permutations : GLoc q →* Equiv.Perm (sl p) where
  toFun g :=
    { toFun := act hd g
      invFun := act hd g⁻¹
      left_inv x := by rw [← act_mul, inv_mul_cancel, act_one]
      right_inv x := by rw [← act_mul, mul_inv_cancel, act_one] }
  map_one' := Equiv.ext (act_one hd)
  map_mul' g h := Equiv.ext (act_mul hd g h)

lemma wild_p_group : IsPGroup (q : ℕ) ((wild q).map (permutations hd)) := by
  rintro ⟨_,g,hg,rfl⟩
  have : ∀ᶠ n : ℕ in atTop, ∀ x, act hd (g ^ (q : ℕ)^n) x = x :=
    eventually_all.mpr fun x =>
      (((act_continuous hd x).tendsto 1).comp (wild_tendsto hg))
        ((isOpen_discrete {x}).mem_nhds (act_one hd x))
  obtain ⟨n,hn⟩ := this.exists
  refine ⟨n, Subtype.ext ?_⟩
  change (permutations hd g) ^ (q : ℕ)^n = 1
  rw [← map_pow]
  exact Equiv.ext hn

lemma wild_card (hne : q ≠ p) :
    (Nat.card ((wild q).map (permutations hd)) : ZMod p) ≠ 0 := by
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp (wild_p_group hd)
  rw [hn, Nat.cast_pow]
  exact pow_ne_zero _ fun h => hne (Subtype.ext
    ((Nat.prime_dvd_prime_iff_eq p.2 q.2).mp ((ZMod.natCast_eq_zero_iff ..).mp h)).symm)

lemma fix_average {ι : Type} [Fintype ι] (u : ι → sl p) (hc : (Fintype.card ι : ZMod p) ≠ 0)
    (g : GLoc q) (e : ι → ι) (he : Function.Injective e)
    (h : ∀ i, act hd g (u i) = u (e i)) :
    act hd g ((Fintype.card ι : ZMod p)⁻¹ • (∑ i, u i)) =
      (Fintype.card ι : ZMod p)⁻¹ • (∑ i, u i) := by
  have hs := Fintype.sum_bijective e (Finite.injective_iff_bijective.mp he) _ _ h
  simp only [act, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← map_sum] at hs
  apply smul_right_injective _ hc
  dsimp only
  rw [act, smul_add, ← map_smul, smul_inv_smul₀ hc, Nat.cast_smul_eq_nsmul]
  exact hs

lemma wild_fix (hne : q ≠ p) {g : GLoc q} {x} (hx : act hd g x = x) :
    ∃ y, act hd g y = y ∧ ∀ w ∈ wild q, act hd w y = y := by
  let π := permutations hd
  let H := (wild q).map π
  cases nonempty_fintype H
  let u (a : H) := a.val x
  have hc : (Fintype.card H : ZMod p) ≠ 0 := by
    rw [← Nat.card_eq_fintype_card]
    exact wild_card hd hne
  refine ⟨(Fintype.card H : ZMod p)⁻¹ • (∑ a, u a), ?_, fun w hw => ?_⟩
  · have conj (a) (ha : a ∈ H) : π g * a * (π g)⁻¹ ∈ H := by
      obtain ⟨v,hv,rfl⟩ := ha
      exact ⟨_, (inferInstance : (wild q).Normal).conj_mem v hv g, by rw [map_mul, map_mul, map_inv]⟩
    let e (a : H) : H := ⟨_, conj _ a.property⟩
    apply fix_average hd u hc g e
      (fun _ _ h => Subtype.ext (mul_left_cancel (mul_right_cancel (congrArg Subtype.val h))))
    intro a
    change π g (a.val x) = (π g * a.val * (π g)⁻¹) x
    have ex : (π g)⁻¹ x = x := by
      apply (π g).injective
      exact ((π g).apply_symm_apply x).trans hx.symm
    rw [Equiv.Perm.mul_apply, ex]; rfl
  · let v : H := ⟨π w, w, hw, rfl⟩
    exact fix_average hd u hc w (v * ·) (fun _ _ => mul_left_cancel) (fun _ => rfl)

lemma fix_iff (g : GLoc q) (x : sl p) :
    act hd g x = x ↔ d g = r.swing x g := by
  rw [act, ← eq_sub_iff_add_eq, ← r.swing_coc]
  constructor
  · intro h
    rw [← hd.coc_mul_rho, h, Jet.coc_mul_rho]
  · intro h
    apply Subtype.ext
    rw [Jet.coc_val, Jet.coc_val, h]

lemma regular_tau (h : ¬r.ScalarI) :
    ∃ w ∈ wild q, ¬Scalar (r.rho (tau q * w)) := by
  by_contra! hall
  let P g := Scalar (r.rho g)
  have closed : IsClosed {g | P g} := (isClosed_discrete {A | Scalar A}).preimage r.continuous
  have mul g k (hg : Scalar (r.rho g)) (hk : Scalar (r.rho k)) :
      Scalar (r.rho (g*k)) := by rw [map_mul]; exact hg.mul hk
  have ht : P (tau q) := by simpa using hall 1 (one_mem _)
  have h1 : Scalar (r.rho 1) := (map_one r.rho).symm ▸ scalar_one
  have hinv := inv closed h1 mul ht
  refine h (inertia_ind P (fun w hw => ?_) ht closed mul)
  simpa using mul _ _ hinv (hall w hw)

include hd in
lemma fixed_profile (hne : q ≠ p) (hp : (2 : ZMod p) ≠ 0)
    (h : ¬r.ScalarI) (ht : ∀ g ∈ inertia q, (d g).trace = 0) :
    Fixed r d := by
  obtain ⟨w,hw,hn⟩ := regular_tau h
  have hi := (inertia q).mul_mem (tau_mem q) (wild_le_inertia q hw)
  obtain ⟨x,hx⟩ := regular hp hd hn (ht _ hi)
  obtain ⟨y,hy,hwy⟩ := wild_fix hd hne ((fix_iff hd _ _).mpr hx.symm)
  rw [act_mul, hwy w hw] at hy
  exact ⟨y, fun g hg => (fix_iff hd _ _).mp
    (inertia_ind _ hwy hy (isClosed_eq (act_continuous hd y) continuous_const)
      (fun _ _ a b => by rw [act_mul, b, a]) g hg)⟩

theorem profile_chart (hne : q ≠ p) (hp : (2 : ZMod p) ≠ 0)
    {b : Gauge r} (hb : b.Sharp) (h : ¬r.ScalarI)
    {V : Lifting r} (hv : V.Solid) :
    Nonempty (Chart b {W | W.profile = V.profile}) := by
  apply chart hne hb
  intro e he
  obtain ⟨_,_,z,hz,T,rfl⟩ := b.mem_spray.mp he
  apply fixed_profile T.isJet hne hp h
  intro g hg
  obtain ⟨a,ha⟩ := hv.tr g
  apply (T.jet_trace g).match_d (T.ink_tick a)
  intro i
  rw [Function.comp_apply, b.slice_tr, ha]
  exact congrFun (hz i) ⟨g,hg⟩

end Still

end OAI.NumberTheory.RankCircuits.XL.Gal
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Gal.RegSign -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North

namespace Still

variable {p q : Nat.Primes} {r : LRes p q} {b : Gauge r}

lemma fix_ur (hur : r.Ur) {x : sl p}
    (hx : r.rho (frob q) * x.val = x.val * r.rho (frob q)) :
    x ∈ r.fixSl := by
  rw [← r.swing_ker, LinearMap.mem_ker]
  have hi g (hg : g ∈ inertia q) : r.swing x g = 0 := by
    rw [r.swing_def, r.motion_apply, hur g hg, mul_one, one_mul, sub_self]
  exact jet_ext (r.swing_jet x) r.tangent.zero_mem
    (fun g hg => hi g (wild_le_inertia q hg)) (hi _ (tau_mem q))
    (by rw [r.swing_def, r.motion_apply, hx, sub_self]; rfl)

lemma h0_regular (hp : (2 : ZMod p) ≠ 0) (hur : r.Ur)
    (hn : ¬Scalar (r.rho (frob q))) : 0 < r.h0 := by
  let x : sl p := ⟨_, trace_cut hp (r.rho (frob q))⟩
  let y : r.fixSl := ⟨x, fix_ur hur (commute_cut _)⟩
  have : Nontrivial r.fixSl :=
    ⟨y, 0, fun he => cut_ne hn (congrArg (fun z => z.val.val) he)⟩
  exact Module.finrank_pos (R := ZMod p) (M := r.fixSl)

lemma h0_scalar (hur : r.Ur) (hs : Scalar (r.rho (frob q))) : r.h0 = 3 := by
  obtain ⟨c,hc⟩ := hs
  have : r.fixSl = ⊤ := top_unique (fun x _ => fix_ur hur (by rw [hc]; simp))
  rw [Resid.h0, this, finrank_top, finrank_sl]

lemma kill_detect {K : Type*} [Field K] {A : Mat K} (h : A ≠ 0) :
    ∃ i j : Fin 2, ∀ D : Mat K, A * D = 0 → D.trace = 0 → D i j = 0 → D = 0 := by
  obtain ⟨r,j,hj⟩ : ∃ r j, A r j ≠ 0 := by
    by_contra! hh
    exact h (Matrix.ext hh)
  obtain ⟨i,pair⟩ : ∃ i : Fin 2, (j = 0 ∧ i = 1) ∨ (j = 1 ∧ i = 0) := by
    rcases (show j = 0 ∨ j = 1 by omega) with e|e
    · exact ⟨1,.inl ⟨e,rfl⟩⟩
    · exact ⟨0,.inr ⟨e,rfl⟩⟩
  refine ⟨i,j,fun D kill ht hi => ?_⟩
  have step (k) (hk : D i k = 0) : D j k = 0 := by
    have e : (A * D) r k = 0 := by rw [kill]; rfl
    rw [Matrix.mul_apply, Fin.sum_univ_two] at e
    apply (mul_eq_zero.mp (show A r j * D j k = 0 from ?_)).resolve_left hj
    rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simpa [hk] using e
  have hd : D i i = 0 := by
    rw [Matrix.trace_fin_two] at ht
    rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simpa [step _ hi] using ht
  ext k l
  have hl : D i l = 0 := by rcases (show l = i ∨ l = j by omega) with e|e <;> rwa [e]
  rcases (show k = i ∨ k = j by omega) with e|e <;> rw [e]
  · exact hl
  · exact step _ hl

lemma tap_wild (L : LodeLaw r) (hur : r.Ur) {ι : Type} {z : ι → Lifting r}
    (T : Tap (pool z)) (g) (hg : g ∈ wild q) : T.jet g = 0 :=
  (T.jet_tick g).match_d T.mat_one (fun _ =>
    (L.wild_iff _ hg).mpr (hur g (wild_le_inertia q hg)))

variable {s : ℤˣ}

lemma tap_column (L : LodeLaw r) (hur : r.Ur) {ι : Type} {z : ι → Lifting r}
    (T : Tap (pool z)) (hz : ∀ i, (z i).StSign s) :
    (r.rho (frob q) - (((s : ℤ) : ZMod p) * q.val) • 1) * T.jet (tau q) = 0 := by
  have n := (T.jet_tick (tau q)).sub T.mat_one
  rw [hur _ (tau_mem q), sub_self, sub_zero] at n
  have u := T.ink_tick (((s : ℤ) : ℤ_[p]) * q.val)
  simp only [map_mul, map_intCast, map_natCast] at u
  have h := ((T.jet_tick (frob q)).mul n).match_d (n.smul u)
    (fun i => L.st_column _ (hz i))
  rw [mul_zero, zero_smul, zero_add, zero_add] at h
  rw [sub_mul, h, smul_mul_assoc, one_mul, sub_self]

theorem st_regular (L : LodeLaw r) (hne : q ≠ p) (hp : (2 : ZMod p) ≠ 0)
    (hb : b.Sharp) (hur : r.Ur) (hn : ¬Scalar (r.rho (frob q))) :
    Nonempty (Chart b {V | V.StSign s}) := by
  obtain ⟨i,j,detect⟩ := kill_detect
    (show (r.rho (frob q) - (((s : ℤ) : ZMod p) * q.val) • 1) ≠ 0 from
      fun e => hn ⟨_, sub_eq_zero.mp e⟩)
  have bound : Thin p r.h0 (ZMod p) :=
    ⟨inferInstance, by
      rw [Thin.card_p]
      simpa using Nat.pow_le_pow_right p.2.pos (show 1 ≤ r.h0 from h0_regular hp hur hn)⟩
  let c : Set (Lifting r) := {V | V.StSign s}
  apply b.chart_smooth c
  rw [ite_eq_right hne, add_zero]
  apply bound.inj (fun d => d.val (tau q) i j)
  suffices ∀ d ∈ b.spray c, d (tau q) i j = 0 → d = 0 from
    fun x y h => Subtype.ext (sub_eq_zero.mp
      (this _ (sub_mem x.property y.property) (sub_eq_zero.mpr h)))
  intro d hd hij
  apply hb c d hd
  obtain ⟨_,_,z,hz,T,rfl⟩ := b.mem_spray.mp hd
  have hs (k) := (b.slice_stSign _ s).mpr (hz k)
  have ht : T.jet (tau q) = 0 :=
    detect _ (tap_column L hur T hs) (by
      simpa [hur _ (inv_mem (tau_mem q))] using T.isJet.det (tau q)) hij
  have tr : (T.jet (frob q)).trace = 0 :=
    (T.jet_trace _).match_d (T.ink_tick (((s : ℤ) : ℤ_[p]) * (q.val+1)))
      (fun k => by rw [map_mul, map_intCast, map_add, map_natCast, map_one]; exact (hs k).2)
  obtain ⟨x,hx⟩ := regular hp T.isJet hn tr
  have hi g (hg : g ∈ inertia q) : r.swing x g = 0 := by
    rw [r.swing_def, r.motion_apply, hur g hg, mul_one, one_mul, sub_self]
  exact ⟨x, jet_ext (r.swing_jet x) T.isJet
    (fun g hg => by rw [hi g (wild_le_inertia q hg), tap_wild L hur T g hg])
    (by rw [hi _ (tau_mem q), ht]) hx⟩

end Still

end OAI.NumberTheory.RankCircuits.XL.Gal
end
end
end

