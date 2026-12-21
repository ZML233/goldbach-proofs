import Conjectures.Bsd.LfunctionRational.Part91
import Conjectures.Bsd.LfunctionRational.Part92
import Conjectures.Bsd.LfunctionRational.Part93
import Conjectures.Bsd.LfunctionRational.Part94
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Maps.Proper.Basic

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.LT.Amp.WeakIwa -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
variable {p : Nat.Primes}

private lemma clear_aux {F : Type*} [NormedField F] (a b : F) (t : ℝ) (ht : 1 ≤ t)
    (h : 2 ≤ t ∨ IsUltrametricDist F) :
    ∃ x y : F, ‖x‖ ≤ t ∧ ‖y‖ ≤ t ∧ a + (a*x+b)*y = 0 := by
  have u : 0 ≤ t := by linarith
  by_cases e : b = 0
  · exact ⟨1,-1,by simpa,by simpa, by rw [e]; ring⟩
  have eb : 0 < ‖b‖ := norm_pos_iff.mpr e
  by_cases ha : ‖a‖ ≤ t * ‖b‖
  · refine ⟨0,-a/b,by simpa,?_,by rw [mul_zero, zero_add, mul_div_cancel₀ _ e]; ring⟩
    rwa [norm_div, norm_neg, div_le_iff₀ eb]
  have eb' : ‖b‖ < ‖a‖ := lt_of_le_of_lt (le_mul_of_one_le_left eb.le ht) (lt_of_not_ge ha)
  have tri : ‖a‖ ≤ ‖a+b‖ + ‖b‖ := by simpa using norm_add_le (a+b) (-b)
  have ea : 0 < ‖a+b‖ := by linarith
  have ea' := norm_pos_iff.mp ea
  refine ⟨1,-a/(a+b),by simpa,?_,by rw [mul_one, mul_div_cancel₀ _ ea']; ring⟩
  rw [norm_div, norm_neg, div_le_iff₀ ea]
  rcases h with h|h
  · nlinarith
  · have ultra : ‖a‖ ≤ max ‖a+b‖ ‖b‖ := by
      simpa using IsUltrametricDist.norm_add_le_max (a+b) (-b)
    exact ((le_max_iff.mp ultra).resolve_right eb'.not_ge).trans
      (le_mul_of_one_le_left ea.le ht)

lemma Spot.iwasawa (v : Spot K (some p)) (g : GL2 v.F) :
    ∃ k ∈ v.ballG, (g*k).c = 0 := by
  obtain ⟨x,y,a,b,h⟩ := clear_aux g.c g.d 1 le_rfl (Or.inr inferInstance)
  exact ⟨_,v.ballG.mul_mem (upper_mem_ballG.mpr a) (lower_mem_ballG.mpr b),
    (GL.clear_iff ..).mpr h⟩

namespace B

private def radius (r : Row) : ℝ := if r = none then 2 else 1

private lemma clear (a b : B K r) :
    ∃ x y : B K r, ‖x‖ ≤ radius r ∧ ‖y‖ ≤ radius r ∧ a + (a*x+b)*y = 0 := by
  have t : 1 ≤ radius r := by unfold radius; split <;> norm_num
  choose X Y hx hy e using fun v : Spot K r =>
    clear_aux (v.read a) (v.read b) (radius r) t (by
      cases r
      · left; simp [radius]
      · right; infer_instance)
  obtain ⟨x,ex⟩ := spot_surjective X
  obtain ⟨y,ey⟩ := spot_surjective Y
  exact ⟨x,y,norm_le_spots.mpr (by simpa [ex]), norm_le_spots.mpr (by simpa [ey]),
    ext_spot (by simp [ex,ey,e])⟩

instance : GL.Pivot (B K r) where
  clear g := by
    obtain ⟨x,y,_,_,e⟩ := clear g.c g.d
    exact ⟨x,y,(GL.clear_iff ..).mpr e⟩

lemma iwasawa (g : GL2 (B K (some p))) :
    ∃ k ∈ ballG K (some p), (g*k).c = 0 := by
  obtain ⟨x,y,a,b,h⟩ := clear g.c g.d
  rw [ballG_some]
  simp only [radius, reduceCtorEq, ↓reduceIte] at a b
  refine ⟨_,?_,(GL.clear_iff ..).mpr h⟩
  exact mul_mem (by simpa) (by simpa)

end B

namespace Ade

private lemma clear :
    ∃ s : Set (Ade K), IsCompact s ∧
      ∀ g : GL2 (Ade K), ∃ x ∈ s, ∃ y ∈ s, (g * (upper x * lower y)).c = 0 := by
  let S (r) := Metric.closedBall (0 : B K r) (B.radius r)
  have late : ∀ᶠ r in cofinite, ∀ x ∈ S r, x ∈ B.int K r :=
    cofinite_row.mpr (Eventually.of_forall (by simp [S, Metric.mem_closedBall, B.radius]))
  refine ⟨_,compact_box S (fun _ => isCompact_closedBall ..) late, fun g => ?_⟩
  choose X Y hx hy e using fun r => B.clear (g.c r) (g.d r)
  have x (r) : X r ∈ S r := by simpa [S, Metric.mem_closedBall] using hx r
  have y (r) : Y r ∈ S r := by simpa [S, Metric.mem_closedBall] using hy r
  refine ⟨mk X (late.mono fun r h => h _ (x r)), fun r => ?_,
    mk Y (late.mono fun r h => h _ (y r)), fun r => ?_, ?_⟩
  · rw [mk_apply]; exact x r
  · rw [mk_apply]; exact y r
  · rw [GL.clear_iff]; exact ext (by simp [e])

instance : GL.Pivot (Ade K) where
  clear g := by
    obtain ⟨_,_,h⟩ := clear (K := K)
    obtain ⟨x,_,y,_,e⟩ := h g
    exact ⟨x,y,e⟩

lemma weak_iwasawa (K : Type) [Field K] [NumberField K] :
    ∃ s : Set (GL2 (Ade K)), IsCompact s ∧
      ∀ g, ∃ k ∈ s, (g*k).c = 0 := by
  obtain ⟨s,c,h⟩ := clear (K := K)
  refine ⟨_,(c.prod c).image (f := fun p => upper p.1 * lower p.2) ((GL2.continuous_upper.comp continuous_fst).mul (GL2.continuous_lower.comp continuous_snd)), fun g => ?_⟩
  obtain ⟨x,a,y,b,e⟩ := h g
  exact ⟨_, ⟨(x,y),⟨a,b⟩,rfl⟩, e⟩

end Ade

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.Upper -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

open GL2

lemma same_row_upper {R : Type*} [CommRing R] {x y : GL2 R}
    (ht : det x = det y) (hc : x.c = y.c) (hd : x.d = y.d) :
    ∃ t, x = upper t * y := by
  let z := x / y
  have c : z.c = 0 := by
    simpa [z, div_eq_mul_inv, -mul_inv_cancel, ← hc, ← hd] using (congrArg c (mul_inv_cancel y))
  have d : z.d = 1 := by
    simpa [z, div_eq_mul_inv, -mul_inv_cancel, ← hc, ← hd] using (congrArg d (mul_inv_cancel y))
  have a : z.a = 1 := by
    have e : det z = 1 := by simp [z, ht]
    simpa [val_det, c, d] using congrArg Units.val e
  have e : z = upper z.b := by apply GL2.ext <;> simp [a,c,d]
  exact ⟨z.b, by rw [← e]; exact (div_mul_cancel ..).symm⟩

namespace Spot
open GL2 Amp

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
    (v : Spot K (some p))

variable {f : GL2 (Ade K) → ℂ}
    (up : ∀ x g, f (upper x * g) = f g)
include up

private lemma slide (g : GL2 (Ade K)) (x y : GL2 v.F)
    (ht : det x = det y)
    (hc : (v.place.readG g * x).c = (y * v.place.readG g).c)
    (hd : (v.place.readG g * x).d = (y * v.place.readG g).d) :
    f (g * v.place.postG x) = f (v.place.postG y * g) := by
  obtain ⟨t,h⟩ := same_row_upper (by rw [map_mul, map_mul, ht, mul_comm]) hc hd
  have : g * v.place.postG x =
      v.place.postG (upper t) * (v.place.postG y * g) := by
    apply Ade.ext_readG
    intro w
    rw [map_mul, map_mul, map_mul]
    by_cases hw : w = v.place
    · subst w
      rwa [Place.readG_postG, Place.readG_postG, Place.readG_postG]
    · rw [Place.readG_postG_of_ne hw, Place.readG_postG_of_ne hw, Place.readG_postG_of_ne hw,
        mul_one, one_mul, one_mul]
  rw [this, Place.postG_upper, up]

private lemma rising (good : Good K p) (hf : Continuous f)
    (fixed : v.eK.act f = f) (g) (hc : (v.place.readG g).c = 0) :
    v.T.act f g = v.rootQ * f (diagA v.P * g) +
      v.rootQ⁻¹ * f (diagD v.P * g) := by
  rw [v.T_act good hf fixed, P, ← Place.postG_diagA, ← Place.postG_diagD]
  have a (x) :
      f (g * v.place.postG (upper x) * v.place.postG (diagA v.pi)) =
      f (v.place.postG (diagA v.pi) * g) := by
    rw [mul_assoc, ← map_mul]
    exact v.slide up _ _ _ (by simp) (by simp [hc]) (by simp [hc])
  rw [v.slide up _ (diagD v.pi) _ rfl (by simp [hc]) (by simp [mul_comm])]
  simp_rw [a, Finset.sum_const]
  rw [nsmul_eq_mul, v.card_reps good, mul_add, ← mul_assoc,
    ← v.rootQ_sq, sq, inv_mul_cancel_left₀ v.rootQ_ne_zero]

lemma T_act_upper (good : Good K p) (hf : Continuous f)
    (fixed : v.eK.act f = f) (g) :
    v.T.act f g = v.rootQ * f (diagA v.P * g) +
      v.rootQ⁻¹ * f (diagD v.P * g) := by
  obtain ⟨k,hk,h⟩ := v.iwasawa (v.place.readG g)
  have r := v.rising up good hf fixed (g * v.place.postG k)
    (by rwa [map_mul, Place.readG_postG])
  have fr : v.eK.act (v.T.act f) = v.T.act f := by rw [← mul_act _ _ hf, eK_mul_T]
  have i := (v.eK_act_fixed hf).mp fixed
  rwa [(v.eK_act_fixed (v.T.continuous_act hf)).mp fr g k hk,
      ← mul_assoc (diagA _), ← mul_assoc (diagD _), i _ k hk, i _ k hk] at r

omit up in
lemma iw_triangular (g : GL2 v.F) : ∃ k ∈ v.iw, (g*k).c = 0 ∨ (g*k).d = 0 := by
  obtain ⟨k,hk,h⟩ := v.iwasawa g
  obtain ⟨i,e⟩ := v.rail_cover _ (v.ballG.inv_mem hk)
  rw [← mul_inv_rev, Subgroup.inv_mem_iff] at e
  refine ⟨_,e,?_⟩
  rw [← mul_assoc]
  rcases i with _ | i
  · exact Or.inl (by simpa only [rail, mul_one])
  · right
    rw [mul_d, h]
    simp [rail, weft]

lemma iw_upper_diagA
    (fixed : ∀ g, ∀ k ∈ v.iw, f (g * v.place.postG k) = f g)
    (x : v.Fˣ) (hx : ‖(x : v.F)‖ = 1) (g) :
    f (v.place.postG (diagA x) * g) = f g := by
  obtain ⟨k,hk,h⟩ := v.iw_triangular (v.place.readG g)
  rw [← v.place.readG_postG k, ← map_mul] at h
  rw [← fixed _ k hk, mul_assoc]
  rcases h with hc | hd
  · rw [← v.slide up _ _ _ rfl (by rw [mul_c, mul_c, hc]; simp) (by simp),
      fixed _ _ (v.diagA_mem_iw.mpr hx), fixed _ k hk]
  · rw [← v.slide up _ (diagD x) _ (by simp) (by simp) (by rw [mul_d, mul_d, hd]; simp),
      fixed _ _ (v.diagD_mem_iw.mpr hx), fixed _ k hk]

end Spot

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Base.IntU -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
variable {p : Nat.Primes}

namespace Spot

variable (v : Spot K r)

def intU : Subgroup v.Fˣ := v.int.toSubmonoid.units

variable {v} in
lemma mem_intU {x : v.Fˣ} : x ∈ v.intU ↔ x.val ∈ v.int ∧ x⁻¹.val ∈ v.int :=
  Submonoid.mem_units_iff _ _

@[simp] lemma intU_none (v : Spot K none) : v.intU = ⊤ := by
  ext; simp [mem_intU]

@[simp] lemma intU_iff {v : Spot K (some p)} {x : v.Fˣ} : x ∈ v.intU ↔ ‖x.val‖ = 1 := by
  simp only [mem_intU, mem_int, Units.val_inv_eq_inv_val, norm_inv,
    inv_le_one₀ (norm_pos_iff.mpr x.ne_zero)]
  exact le_antisymm_iff.symm

lemma intU_open : IsOpen (v.intU : Set v.Fˣ) :=
  (v.int_open.preimage Units.continuous_val).inter
    (v.int_open.preimage (Units.continuous_val.comp continuous_inv))

lemma intU_compact (v : Spot K (some p)) : IsCompact (v.intU : Set v.Fˣ) :=
  Submonoid.units_isCompact v.int_compact

@[simp] lemma map_intU {w : Spot L r} (f : K →+* L) (h : w.under f = v) (x : v.Fˣ) :
    mapU f h x ∈ w.intU ↔ x ∈ v.intU := by
  cases r <;> simp [mapU]
end Spot

abbrev Place.intU (v : Place K) := v.spot.intU

namespace B

def intU (K : Type) [Field K] [NumberField K] (r : Row) : Subgroup (B K r)ˣ :=
  (int K r).toSubmonoid.units

lemma mem_intU {x : (B K r)ˣ} :
    x ∈ intU K r ↔ x.val ∈ int K r ∧ x⁻¹.val ∈ int K r :=
  Submonoid.mem_units_iff _ _

@[simp] lemma intU_none : intU K none = ⊤ := by
  ext; simp [mem_intU]

lemma intU_open : IsOpen (intU K r : Set (B K r)ˣ) :=
  (int_open.preimage Units.continuous_val).inter
    (int_open.preimage (Units.continuous_val.comp continuous_inv))

lemma intU_compact : IsCompact (intU K (some p) : Set (B K (some p))ˣ) :=
  Submonoid.units_isCompact int_compact

lemma intU_iff {x : (B K r)ˣ} :
    x ∈ intU K r ↔ ∀ v : Spot K r, v.readU x ∈ v.intU := by
  simp only [mem_intU, int_iff, Spot.mem_intU, forall_and]
  rfl

@[simp] lemma map_intU (f : K →+* L) (x : (B K r)ˣ) :
    mapU r f x ∈ intU L r ↔ x ∈ intU K r := by
  rw [mem_intU, mem_intU, ← map_int f (x:=x.val), ← map_int f (x:=x⁻¹.val)]
  rfl

end B

namespace Ade

lemma lateU (x : (Ade K)ˣ) : ∀ᶠ r in cofinite, getU r x ∈ B.intU K r :=
  (x.val.late.and x⁻¹.val.late).mono fun _ h => B.mem_intU.mpr h

lemma lateU_place (x : (Ade K)ˣ) :
    ∀ᶠ v : Place K in cofinite, v.readU x ∈ v.intU :=
  Place.cofinite_iff.mpr ((lateU x).mono fun _ => B.intU_iff.mp)
end Ade
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Base.Approx -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
namespace Ade
variable {p q : Nat.Primes}

private lemma padic_limit (u : ℕ → ℤ) (h : ∀ k : ℕ, ∀ᶠ n in atTop, (p.val : ℤ)^k ∣ u n) :
    Tendsto (fun n => (u n : ℚ_[p])) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hε (Padic.norm_p_lt_one (p:=p))
  filter_upwards [h k] with n hn
  obtain ⟨z,hz⟩ := hn
  rw [hz, dist_zero_right]
  push_cast
  rw [norm_mul, norm_pow]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity)
    (IsUltrametricDist.norm_intCast_le_one _ _)) hk

private lemma isolate (h : p ≠ q) :
    Tendsto (fun n : ℕ => 1 - (p.val : ℚ_[q]) ^ n.factorial) atTop (𝓝 0) := by
  have hc := (Nat.coprime_primes p.prop q.prop).mpr (mt Subtype.ext h)
  simpa using padic_limit (p:=q) (fun n : ℕ => 1 - (p.val : ℤ)^n.factorial) (by
    intro k
    filter_upwards [eventually_ge_atTop (q.val ^ k).totient] with n hn
    obtain ⟨j,hj⟩ := Nat.dvd_factorial (Nat.totient_pos.mpr (pow_pos q.prop.pos k)) hn
    have e := Nat.modEq_iff_dvd.mp ((Nat.ModEq.pow_totient (hc.pow_right k)).pow j)
    simpa [← pow_mul, ← hj] using e)

private lemma target (p : Nat.Primes) :
    Tendsto (fun n : ℕ => (1 - (p.val : Ade K)^n.factorial) * (1 - send none 1))
      atTop (𝓝 (send (some p) 1)) := by
  apply tendsto.mpr
  constructor
  · rintro (_|q)
    · simp [send_apply_of_ne]
    simp only [mul_apply, sub_apply, pow_apply, natCast_apply, one_apply,
      send_apply_of_ne (show some q ≠ (none : Row) by simp), sub_zero, mul_one]
    by_cases h : p = q
    · subst q
      rw [send_apply]
      have he := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p:=p))).comp
        factorial_tendsto_atTop
      simpa [Function.comp_def] using
        ((continuous_algebraMap ℚ_[p] (B K (some p))).tendsto _).comp (he.const_sub 1)
    · rw [send_apply_of_ne (by simpa using Ne.symm h)]
      simpa [Function.comp_def] using
        ((continuous_algebraMap ℚ_[q] (B K (some q))).tendsto _).comp (isolate h)
  · filter_upwards [tendsto_snd.eventually (eventually_cofinite_ne (none : Row))] with nr h
    simp only [mul_apply, sub_apply, pow_apply, natCast_apply, one_apply, send_apply_of_ne h,
      sub_zero, mul_one]
    exact sub_mem (one_mem _) (pow_mem (natCast_mem _ _) _)

lemma send_mul (x : B K r) (y : Ade K) : send r x * y = send r (x * y r) := by
  apply ext; intro q
  by_cases h : q = r
  · subst q; simp
  simp [send_apply_of_ne h]

lemma apply_send_sum (x : ∀ r, B K r) (s : Finset Row) (r : Row) :
    (∑ q ∈ s, send q (x q)) r = if r ∈ s then x r else 0 := by
  rw [sum_apply]
  split
  · rename_i h
    rw [Finset.sum_eq_single_of_mem r h (fun _ _ e => send_apply_of_ne e.symm _), send_apply]
  · rename_i h
    exact Finset.sum_eq_zero fun _ hq => send_apply_of_ne (by rintro rfl; contradiction) _

lemma send_sum (x : Ade K) :
    Tendsto (fun s : Finset Row => ∑ r ∈ s, send r (x r)) atTop (𝓝 x) := by
  rw [tendsto]
  simp only [apply_send_sum]
  constructor
  · intro r
    exact tendsto_const_nhds.congr' ((eventually_finset_mem_atTop r).mono fun _ h => (ite_eq_left h).symm)
  · filter_upwards [tendsto_snd.eventually x.late] with sr h
    split
    · exact h
    · exact zero_mem _

private lemma closure_all (S : AddSubmonoid (Ade K))
    (hd : ∀ a, diag a ∈ S) (ha : ∀ x, send none x ∈ S) (x : Ade K) :
    x ∈ S.topologicalClosure := by
  refine S.isClosed_topologicalClosure.mem_of_tendsto (send_sum x)
    (Eventually.of_forall fun s => sum_mem (fun r _ => ?_))
  cases r with
  | none => exact S.le_topologicalClosure (ha _)
  | some p =>
    refine (B.dense K (some p)).induction_on (x (some p))
      (S.isClosed_topologicalClosure.preimage (continuous_send _)) (fun a => ?_)
    have he := (target p).mul_const (diag a)
    rw [send_mul, one_mul, diag_apply] at he
    refine S.isClosed_topologicalClosure.mem_of_tendsto he
      (Eventually.of_forall fun n => S.le_topologicalClosure ?_)
    rw [mul_comm _ (1 - send none 1), mul_assoc, sub_mul, one_mul, send_mul, sub_eq_add_neg,
      ← map_neg]
    exact add_mem (by simpa using hd ((1-(p.val : K)^n.factorial) * a)) (ha _)

lemma strong (K : Type) [Field K] [NumberField K] :
    DenseRange (fun y : K × B K none => diag y.1 + send none y.2) := by
  let S : AddSubmonoid (Ade K) :=
    { carrier := Set.range (fun y : K × B K none => diag y.1 + send none y.2)
      zero_mem' := ⟨0,by simp⟩
/- -/ add_mem' := by rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨a+b, by simp [add_add_add_comm]⟩ }
  exact closure_all S (fun a => ⟨(a,0), by simp⟩) (fun x => ⟨(0,x), by simp⟩)

private lemma mist (x : K) :
    Tendsto (fun n : ℕ => (diag ((1 - (1 + (n.factorial : ℚ))⁻¹) • x)).ap)
      atTop (𝓝 (send none (B.diag none x)).ap) := by
  rw [tendsto_pi_nhds]
  rintro (_|p) <;> simp only [diag_apply, B.diag_qsmul, Rat.cast_sub, Rat.cast_one,
    Rat.cast_inv, Rat.cast_add, Rat.cast_natCast]
  · rw [send_apply]
    have he : Tendsto (fun n : ℕ => 1 + (n.factorial : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.comp factorial_tendsto_atTop)
    simpa using (he.inv_tendsto_atTop.const_sub 1).smul_const (B.diag none x)
  · rw [send_apply_of_ne (by simp)]
    have he : Tendsto (fun n : ℕ => (n.factorial : ℚ_[p])) atTop (𝓝 0) := by
      simpa using padic_limit (p:=p) (fun n => n.factorial) (fun k =>
        (eventually_ge_atTop (p.val ^ k)).mono fun _ h => by
          exact_mod_cast Nat.dvd_factorial (pow_pos p.prop.pos k) h)
    simpa using (((he.const_add 1).inv₀ (by simp)).const_sub 1).smul_const (B.diag (some p) x)

lemma dense_ap : DenseRange (ap (K:=K)) := by
  intro x
  apply mem_closure_of_tendsto (f:=fun s : Finset Row => (∑ r ∈ s, send r (x r)).ap) (b:=atTop)
  · rw [tendsto_pi_nhds]
    simp only [apply_send_sum]
    intro r
    exact tendsto_const_nhds.congr' ((eventually_finset_mem_atTop r).mono fun _ h => (ite_eq_left h).symm)
  · exact Eventually.of_forall fun _ => ⟨_,rfl⟩

lemma weak (K : Type) [Field K] [NumberField K] :
    DenseRange (fun x : K => fun r => B.diag r x) := by
  intro z
  have hc : Continuous (ap (K:=K)) := continuous_pi (fun r => continuous_ap r)
  refine (dense_ap.comp (strong K) hc).induction_on z isClosed_closure ?_
  rintro ⟨x,y⟩
  change (diag x + send none y).ap ∈ _
  refine (B.dense K none).induction_on y
    (isClosed_closure.preimage (hc.comp (continuous_const.add (continuous_send _)))) (fun a => ?_)
  have e (u : Ade K) : (diag x + u).ap = (diag x).ap + u.ap := funext fun _ => add_apply ..
  rw [e]
  refine mem_closure_of_tendsto ((mist a).const_add _) (Eventually.of_forall fun n => ?_)
  rw [← e, ← map_add]
  exact ⟨_, funext fun _ => (diag_apply ..).symm⟩

private def wrap (K : Type) [Field K] [NumberField K] (x : ℝ) : Ade K :=
  send none (algebraMap _ _ x) - (⌊x⌋ : Ade K)

private lemma wrap_le (x : ℝ) (r : Row) : ‖wrap K x r‖ ≤ 1 := by
  cases r with
  | none =>
    rw [wrap, sub_apply, send_apply, intCast_apply, ← map_intCast (algebraMap ℝ (B K none)),
      ← map_sub, norm_algebraMap', Real.norm_eq_abs, ← Int.fract, abs_of_nonneg (Int.fract_nonneg x)]
    exact (Int.fract_lt_one x).le
  | some p =>
    rw [wrap, sub_apply, send_apply_of_ne (by simp), zero_sub, norm_neg, intCast_apply]
    exact IsUltrametricDist.norm_intCast_le_one _ _

private lemma arch_cube (K : Type) [Field K] [NumberField K] :
    ∃ s : Set (Ade K), IsCompact s ∧ ∀ y, ∃ a, send none y - diag a ∈ s := by
  let c := {x : Ade K | ∀ r, x r ∈ Metric.closedBall 0 1}
  have hc : CompactSpace c := isCompact_iff_compactSpace.mp (compact_box _ (fun _ => isCompact_closedBall ..)
    (cofinite_row.mpr (Eventually.of_forall (by simp [Metric.mem_closedBall]))))
  let b := Module.finBasis ℚ K
  let f (x : Fin (Module.finrank ℚ K) → c) := ∑ i, (x i).val * diag (b i)
  refine ⟨_, isCompact_range (f:=f) (by unfold f; fun_prop), fun y => ?_⟩
  let z (i) : ℝ := (B.basis none b).repr y i
  refine ⟨∑ i, (⌊z i⌋ : K) * b i, fun i => ⟨wrap K (z i), fun _ =>
    mem_closedBall_zero_iff.mpr (wrap_le ..)⟩, ?_⟩
  have he : (∑ i, algebraMap ℝ (B K none) (z i) * B.diag none (b i)) = y := by
    simp_rw [← Algebra.smul_def, ← B.basis_apply]
    exact (B.basis none b).sum_repr y
  simp only [f, wrap, sub_mul, send_mul, diag_apply, Finset.sum_sub_distrib, ← map_sum, he]
  simp

open scoped Pointwise in
lemma cocompact (K : Type) [Field K] [NumberField K] :
    ∃ s : Set (Ade K), IsCompact s ∧ ∀ x, ∃ a, x + diag a ∈ s := by
  obtain ⟨s,hs,ha⟩ := arch_cube K
  obtain ⟨u,hu,hn⟩ := exists_compact_mem_nhds (0 : Ade K)
  refine ⟨_, hu.add hs, fun x => ?_⟩
  have hx := ((continuous_const.sub continuous_id).tendsto x)
    (show u ∈ 𝓝 (x - x) by simpa)
  obtain ⟨⟨b,y⟩,he⟩ := (strong K).mem_nhds hx
  change x - (diag b + send none y) ∈ u at he
  obtain ⟨a,hy⟩ := ha y
  exact ⟨-(b+a), _, he, _, hy, by rw [map_neg, map_add]; abel_nf⟩
end Ade
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Base.Units -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}

lemma Ade.continuous_getU (r : Row) : Continuous (getU r (K:=K)) :=
  Units.continuous_map (continuous_get _)

lemma Ade.continuous_postU (r : Row) : Continuous (postU r (K:=K)) :=
  Units.continuous_map (continuous_post _)

lemma Ade.continuous_mapU (f : K →+* L) : Continuous (mapU f) :=
  Units.continuous_map (continuous_map _)

lemma Place.continuous_readU (v : Place K) : Continuous v.readU :=
  Units.continuous_map v.continuous_read

lemma Place.continuous_postU (v : Place K) : Continuous v.postU :=
  Units.continuous_map v.continuous_post

lemma Spot.continuous_readU (v : Spot K r) : Continuous v.readU :=
  Units.continuous_map v.continuous_read

lemma Spot.continuous_postU (v : Spot K r) : Continuous v.postU :=
  Units.continuous_map v.continuous_post

lemma Spot.continuous_mapU {v : Spot K r} {w : Spot L r} (f : K →+* L)
    (h : w.under f = v) : Continuous (mapU f h) :=
  Units.continuous_map (continuous_map _ _)

lemma B.continuous_mapU (r : Row) (f : K →+* L) : Continuous (mapU r f) :=
  Units.continuous_map (continuous_map _ _)

variable {ι : Type*} {l : Filter ι}

lemma units_tendsto {M : Type*} [Monoid M] [TopologicalSpace M] {f : ι → Mˣ} {x : Mˣ} :
    Tendsto f l (𝓝 x) ↔ Tendsto (fun i => (f i).val) l (𝓝 x.val) ∧
      Tendsto (fun i => (f i)⁻¹.val) l (𝓝 x⁻¹.val) := by
  rw [Units.isEmbedding_embedProduct.tendsto_nhds_iff, nhds_prod_eq, tendsto_prod_iff',
    MulOpposite.opHomeomorph.symm.isEmbedding.tendsto_nhds_iff]
  rfl

namespace B

lemma tendstoU {f : ι → (B K r)ˣ} {x : (B K r)ˣ} :
    Tendsto f l (𝓝 x) ↔ ∀ v : Spot K r, Tendsto (fun i => v.readU (f i)) l (𝓝 (v.readU x)) := by
  simp only [units_tendsto, tendsto_spot, forall_and]
  rfl

lemma mkU (x : ∀ v : Spot K r, v.Fˣ) : ∃ y : (B K r)ˣ, ∀ v, v.readU y = x v := by
  obtain ⟨y,hy⟩ := spot_surjective (fun v => (x v).val)
  obtain ⟨z,hz⟩ := spot_surjective (fun v => (x v)⁻¹.val)
  have : y*z = 1 := ext_spot (by simp [hy,hz])
  exact ⟨⟨y,z,this,mul_comm z y |>.trans this⟩, fun v => Units.ext (hy v)⟩

end B
namespace Ade

lemma tendstoU {f : ι → (Ade K)ˣ} {x : (Ade K)ˣ} :
    Tendsto f l (𝓝 x) ↔
    (∀ r, Tendsto (fun i => getU r (f i)) l (𝓝 (getU r x))) ∧
      ∀ᶠ ir : ι × Row in l ×ˢ cofinite, getU ir.2 (f ir.1) ∈ B.intU K ir.2 := by
  simp only [units_tendsto, tendsto, forall_and, B.mem_intU, eventually_and]
  exact and_and_and_comm

lemma tendstoU_place {f : ι → (Ade K)ˣ} {x : (Ade K)ˣ} :
    Tendsto f l (𝓝 x) ↔
    (∀ v : Place K, Tendsto (fun i => v.readU (f i)) l (𝓝 (v.readU x))) ∧
      ∀ᶠ iv : ι × Place K in l ×ˢ cofinite, iv.2.readU (f iv.1) ∈ iv.2.intU := by
  simp only [units_tendsto, tendsto_place, forall_and, Place.intU, Spot.mem_intU, eventually_and]
  exact and_and_and_comm

lemma extU {x y : (Ade K)ˣ} (h : ∀ r, getU r x = getU r y) : x = y :=
  Units.ext (ext fun r => congrArg Units.val (h r))

lemma extU_place {x y : (Ade K)ˣ} (h : ∀ v : Place K, v.readU x = v.readU y) : x = y :=
  Units.ext (ext_place fun v => congrArg Units.val (h v))

lemma mkU (x : ∀ r, (B K r)ˣ) (h : ∀ᶠ r in cofinite, x r ∈ B.intU K r) :
    ∃ y : (Ade K)ˣ, ∀ r, getU r y = x r := by
  let y := mk (fun r => (x r).val) (h.mono fun _ hx => (B.mem_intU.mp hx).1)
  let z := mk (fun r => (x r)⁻¹.val) (h.mono fun _ hx => (B.mem_intU.mp hx).2)
  have : y*z = 1 := ext (by simp [y,z])
  exact ⟨⟨y,z,this,mul_comm z y |>.trans this⟩, fun r => Units.ext (by simp [y, getU])⟩

lemma mkU_place (x : ∀ v : Place K, v.Fˣ) (h : ∀ᶠ v in cofinite, x v ∈ v.intU) :
    ∃ y : (Ade K)ˣ, ∀ v, v.readU y = x v := by
  obtain ⟨y,hy⟩ := mk_place (fun v => (x v).val) (h.mono fun _ hx => (Spot.mem_intU.mp hx).1)
  obtain ⟨z,hz⟩ := mk_place (fun v => (x v)⁻¹.val) (h.mono fun _ hx => (Spot.mem_intU.mp hx).2)
  have : y*z = 1 := ext_place (by simp [hy,hz])
  exact ⟨⟨y,z,this,mul_comm z y |>.trans this⟩, fun v => Units.ext (hy v)⟩

lemma weakU (K : Type) [Field K] [NumberField K] :
    DenseRange (fun x : Kˣ => fun r => B.diagU r x) := by
  intro x
  let D (a : K) := fun r => B.diag r a
  let y := fun r => (x r).val
  let l := comap D (𝓝 y)
  have : l.NeBot := comap_neBot fun _ h => (weak K).mem_nhds h
  have hd := tendsto_pi_nhds.mp (show Tendsto D l (𝓝 y) from tendsto_comap)
  have h : ∀ᶠ a in l, a ≠ 0 := by
    filter_upwards [(hd none).eventually_ne (x none).ne_zero] with a ha
    rintro rfl
    exact ha (map_zero _)
  let g (a : K) : Kˣ := if ha : a ≠ 0 then Units.mk0 a ha else 1
  have ht : Tendsto (fun a => fun r => B.diagU r (g a)) l (𝓝 x) := by
    rw [tendsto_pi_nhds]
    intro r
    refine Units.isOpenEmbedding_val.isEmbedding.tendsto_nhds_iff.mpr ((hd r).congr' (h.mono ?_))
    intro a ha
    simp [D,g,B.diagU,ha]
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun a => ⟨g a,rfl⟩)
end Ade
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Base.Boxes -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

section
variable {I X : Type} [TopologicalSpace X] {Y : I → Type} [∀ i, TopologicalSpace (Y i)]


def Rip (r : ∀ i, X → Y i) (C : ∀ i, Set (Y i)) : Prop :=
  ∀ {α : Type} {l : Filter α} {f : α → X} {x : X}, Tendsto f l (𝓝 x) ↔
    (∀ i, Tendsto (fun a => r i (f a)) l (𝓝 (r i x))) ∧
    ∀ᶠ ai : α × I in l ×ˢ cofinite, r ai.2 (f ai.1) ∈ C ai.2

namespace Rip

variable {r : ∀ i, X → Y i} {C : ∀ i, Set (Y i)} (h : Rip r C)
include h

lemma compact_late {s : Set X} (hs : IsCompact s) :
    ∀ᶠ i in cofinite, ∀ x ∈ s, r i x ∈ C i := by
  have hp : ∀ᶠ xi in 𝓝ˢ s ×ˢ cofinite, r xi.2 xi.1 ∈ C xi.2 :=
    hs.mem_nhdsSet_prod_of_forall (fun x _ => (h.mp (tendsto_id (x:=𝓝 x))).2)
  obtain ⟨u,hu,t,ht,hut⟩ := mem_prod_iff.mp hp
  exact mem_of_superset ht fun i hi x hx => hut (a:=(x,i)) ⟨subset_of_mem_nhdsSet hu hx,hi⟩

lemma late (x : X) : ∀ᶠ i in cofinite, r i x ∈ C i := by
  simpa using h.compact_late (isCompact_singleton (x:=x))

lemma box_mem {s : ∀ i, Set (Y i)} {x : X} (hs : ∀ i, s i ∈ 𝓝 (r i x))
    (he : ∀ᶠ i in cofinite, C i ⊆ s i) : {x | ∀ i, r i x ∈ s i} ∈ 𝓝 x := by
  obtain ⟨ht,hf⟩ := h.mp (tendsto_id (x:=𝓝 x))
  exact eventually_all_cofinite (l:=𝓝 x) (P:=fun x i => r i x ∈ s i)
    (fun i => ht i (hs i))
    ((hf.and (tendsto_snd.eventually he)).mono fun _ h => h.2 h.1)

lemma open_box (s : ∀ i, Set (Y i)) (hs : ∀ i, IsOpen (s i))
    (he : ∀ᶠ i in cofinite, C i ⊆ s i) : IsOpen {x | ∀ i, r i x ∈ s i} :=
  isOpen_iff_mem_nhds.mpr fun _ hx => h.box_mem (fun i => (hs i).mem_nhds (hx i)) he

lemma refine_box {x : X} (hc : ∀ᶠ i in cofinite, IsOpen (C i)) {s : Set X} (hs : s ∈ 𝓝 x) :
    ∃ u : ∀ i, Set (Y i),
      (∀ i, IsOpen (u i)) ∧ (∀ i, r i x ∈ u i) ∧
      (∀ᶠ i in cofinite, u i = C i) ∧ {x | ∀ i, r i x ∈ u i} ⊆ s := by
  let D := {i | IsOpen (C i) ∧ r i x ∈ C i}
  have hd : D ∈ cofinite := hc.and (h.late x)
  let t := {y : X | ∀ i ∈ D, r i y ∈ C i}
  let f (x : X) := fun i => r i x
  have hl : comap f (𝓝 (f x)) ⊓ 𝓟 t ≤ 𝓝 x := by
    rw [← tendsto_id']
    exact h.mpr ⟨tendsto_pi_nhds.mp (tendsto_comap.mono_left inf_le_left),
      mem_prod_iff.mpr ⟨t, mem_inf_of_right (mem_principal_self _), D, hd, fun _ hi => hi.1 _ hi.2⟩⟩
  obtain ⟨u,hu,hus⟩ := mem_comap.mp (mem_inf_principal.mp (hl hs))
  rw [nhds_pi, mem_pi] at hu
  obtain ⟨J,hj,a,ha,hau⟩ := hu
  refine ⟨fun i => (if i ∈ J then interior (a i) else Set.univ) ∩
    (if i ∈ D then C i else Set.univ), ?_, ?_, ?_, ?_⟩
  · intro i
    apply IsOpen.inter
    · split; exact isOpen_interior; exact isOpen_univ
    · split; rename_i hi; exact hi.1
      exact isOpen_univ
  · intro i
    constructor
    · split; exact mem_interior_iff_mem_nhds.mpr (ha i); trivial
    · split; rename_i hi; exact hi.2
      trivial
  · filter_upwards [show Jᶜ ∈ cofinite by simpa, hd] with i hi hi'
    rw [ite_eq_right hi, ite_eq_left hi', Set.univ_inter]
  · intro y hy
    apply hus
    · apply hau
      intro i hi
      exact interior_subset (by simpa only [ite_eq_left hi] using (hy i).1)
    · exact fun i hi => by simpa only [ite_eq_left hi] using (hy i).2


lemma ext [T2Space X] {x y : X} (he : ∀ i, r i x = r i y) : x = y := by
  refine tendsto_nhds_unique (tendsto_id (x:=𝓝 x)) (h.mpr ?_)
  simp only [← he]
  exact h.mp tendsto_id

lemma compact_box [T2Space X]
    (lift : ∀ a : ∀ i, Y i, (∀ᶠ i in cofinite, a i ∈ C i) → ∃ x, ∀ i, r i x = a i)
    (s : ∀ i, Set (Y i)) (hs : ∀ i, IsCompact (s i)) (he : ∀ᶠ i in cofinite, s i ⊆ C i) :
    IsCompact {x | ∀ i, r i x ∈ s i} := by
  have hc (i) : CompactSpace (s i) := isCompact_iff_compactSpace.mp (hs i)
  choose f hf using fun y : ∀ i, s i => lift (fun i => y i) (he.mono fun i hi => hi (y i).property)
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun y => h.mpr (by
    simp only [hf]
    exact ⟨fun i => (continuous_subtype_val.comp (continuous_apply i)).tendsto y,
      (tendsto_snd.eventually he).mono fun yi hi => hi (yi.1 yi.2).property⟩)
  have heq : {x | ∀ i, r i x ∈ s i} = Set.range f := by
    ext x
    exact ⟨fun hx => ⟨fun i => ⟨_, hx i⟩, h.ext (hf _)⟩, by
      rintro ⟨y, rfl⟩ i; rw [hf]; exact (y i).property⟩
  rw [heq]; exact isCompact_range cf

end Rip
end

namespace Ade
variable {K : Type} [Field K] [NumberField K]

lemma rip : Rip (fun r x => get (K:=K) r x) (fun r => B.int K r) :=
  fun {_ _ _ _} => tendsto

lemma rip_place : Rip (fun v : Place K => ⇑v.read) (fun v => v.int) :=
  fun {_ _ _ _} => tendsto_place

lemma ripU : Rip (fun r => ⇑(getU (K:=K) r)) (fun r => B.intU K r) :=
  fun {_ _ _ _} => tendstoU

lemma ripU_place : Rip (fun v : Place K => ⇑v.readU) (fun v => v.intU) :=
  fun {_ _ _ _} => tendstoU_place

lemma compactU_box (s : ∀ r, Set (B K r)ˣ) (hs : ∀ r, IsCompact (s r))
    (he : ∀ᶠ r in cofinite, s r ⊆ B.intU K r) :
    IsCompact {x | ∀ r, getU r x ∈ s r} :=
  ripU.compact_box mkU s hs he

lemma nhdsU {x : (Ade K)ˣ} {s : Set (Ade K)ˣ} :
    s ∈ 𝓝 x ↔ ∃ u : ∀ r, Set (B K r)ˣ,
        (∀ r, IsOpen (u r)) ∧ (∀ r, getU r x ∈ u r) ∧
        (∀ᶠ r in cofinite, u r = B.intU K r) ∧
        {x | ∀ r, getU r x ∈ u r} ⊆ s := by
  refine ⟨ripU.refine_box (Eventually.of_forall fun _ => B.intU_open), ?_⟩
  rintro ⟨u,ho,hx,he,h⟩
  exact mem_of_superset (ripU.box_mem (fun r => (ho r).mem_nhds (hx r))
    (he.mono fun _ e => e.ge)) h
end Ade
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Base.Product -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
variable {p : Nat.Primes}

namespace B

lemma mass_one : (1 : B K r).mass = 1 := by simp [mass]
lemma mass_mul (x y : B K r) : (x*y).mass = x.mass * y.mass := by
  simp [mass, Finset.prod_mul_distrib]

lemma mass_nonneg (x : B K r) : 0 ≤ x.mass := by
  rw [mass_norm]; exact norm_nonneg _

lemma mass_algebraMap (x : Ground r) :
    (algebraMap _ (B K r) x).mass = ‖x‖ ^ Module.finrank ℚ K := by
  simp [mass, Emb.card]

lemma mass_le_one {x : B K (some p)} (hx : x ∈ int K (some p)) : x.mass ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => norm_le_iff.mp (mem_int.mp hx) _)

lemma mass_intU {x : (B K (some p))ˣ} (hx : x ∈ intU K (some p)) :
    x.val.mass = 1 := by
  rw [mass_spots]
  refine Finset.prod_eq_one fun v _ => ?_
  have h1 : ‖v.read x.val‖ ≤ 1 := Spot.mem_int.mp (int_iff.mp (mem_intU.mp hx).1 v)
  have h2 : ‖v.read x⁻¹.val‖ ≤ 1 := Spot.mem_int.mp (int_iff.mp (mem_intU.mp hx).2 v)
  have hm : ‖v.read x.val‖ * ‖v.read x⁻¹.val‖ = 1 := by
    rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
  have e : ‖v.read x.val‖ = 1 := le_antisymm h1 (by nlinarith [norm_nonneg (v.read x.val), norm_nonneg (v.read x⁻¹.val)])
  simp [Spot.mass, e]

end B

namespace Ade

lemma mass_late (x : (Ade K)ˣ) : ∀ᶠ r in cofinite, (x.val r).mass = 1 :=
  cofinite_row.mpr ((cofinite_row.mp (lateU x)).mono fun p h => by
    have hm := B.mass_intU h
    rw [getU, Units.coe_map] at hm
    exact hm)

lemma mass_head (x : (Ade K)ˣ) :
    ∀ᶠ s : Finset Row in atTop, mass x = ∏ r ∈ s, (x.val r).mass := by
  have h := eventually_cofinite.mp (mass_late x)
  filter_upwards [eventually_ge_atTop h.toFinset] with s hs
  exact finprod_eq_prod_of_mulSupport_subset _ (fun _ hr => hs (h.mem_toFinset.mpr hr))

lemma mass_mul (x y : (Ade K)ˣ) : mass (x*y) = mass x * mass y := by
  simp only [mass, Units.val_mul, mul_apply, B.mass_mul]
  exact finprod_mul_distrib (mass_late x) (mass_late y)

@[simp] lemma mass_one : mass (1 : (Ade K)ˣ) = 1 := by simp [mass, B.mass_one]

lemma mass_pos (x : (Ade K)ˣ) : 0 < mass x := by
  obtain ⟨s,e⟩ := (mass_head x).exists
  rw [e]
  exact Finset.prod_pos fun r _ => B.mass_pos (getU r x).isUnit

@[simp] lemma mass_inv (x : (Ade K)ˣ) : mass x⁻¹ = (mass x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← mass_mul]; simp)

lemma mass_div (x y : (Ade K)ˣ) : mass (x / y) = mass x / mass y := by
  simp [div_eq_mul_inv, mass_mul]

lemma mass_post (x : (B K r)ˣ) : mass (postU r x) = x.val.mass := by
  simp only [mass, postU, Units.coe_map]
  rw [finprod_eq_single _ r (fun _ h => by rw [post_apply_of_ne h, B.mass_one]), post_apply]

lemma mass_spot (v : Spot K r) (x : v.Fˣ) : mass (v.place.postU x) = v.mass x.val :=
  (mass_post (v.postU x)).trans (B.mass_post v _)

lemma mass_near_one :
    ∀ᶠ x in 𝓝 (1 : (Ade K)ˣ), mass x = (x.val none).mass := by
  have h : ∀ᶠ x in 𝓝 (1 : (Ade K)ˣ), ∀ r, getU r x ∈ B.intU K r :=
    ripU.box_mem (fun r => B.intU_open.mem_nhds (by simp)) (Eventually.of_forall fun _ => le_rfl)
  exact h.mono fun _ hx => finprod_eq_single _ _ (by
    rintro (_|p) h
    · contradiction
    have hm := B.mass_intU (hx (some p))
    rw [getU, Units.coe_map] at hm
    exact hm)

lemma continuous_mass : Continuous (mass (K:=K)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have h : Tendsto (fun y => y / x) (𝓝 x) (𝓝 1) := by simpa using (continuous_id.div_const x).tendsto x
  have g : Continuous (fun y => ((y / x).val none).mass * mass x) :=
    (B.continuous_mass.comp ((Ade.continuous_get none).comp (Units.continuous_val.comp (continuous_id.div_const x)))).mul continuous_const
  have l := g.tendsto x
  simp only [div_self', Units.val_one, one_apply, B.mass_one, one_mul] at l
  refine l.congr' ((h.eventually mass_near_one).mono fun y e => ?_)
  rw [← e, ← mass_mul, div_mul_cancel]

lemma mass_places (x : (Ade K)ˣ) :
    mass x = ∏ᶠ v : Place K, v.spot.mass (v.read x.val) := by
  have hp : ∀ᶠ r in cofinite, ∀ v : Spot K r, v.mass (v.place.read x.val) = 1 :=
    cofinite_row.mpr ((cofinite_row.mp (lateU x)).mono fun p h v => by
      have h1 : ‖v.place.read x.val‖ ≤ 1 := by
        have hu := (B.mem_intU.mp h).1; rw [getU, Units.coe_map] at hu
        exact Spot.mem_int.mp (B.int_iff.mp hu v)
      have h2 : ‖v.place.read x⁻¹.val‖ ≤ 1 := by
        have hu := (B.mem_intU.mp h).2; rw [← map_inv, getU, Units.coe_map] at hu
        exact Spot.mem_int.mp (B.int_iff.mp hu v)
      have hm : ‖v.place.read x.val‖ * ‖v.place.read x⁻¹.val‖ = 1 := by
        rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
      have he : ‖v.place.read x.val‖ = 1 := le_antisymm h1 (by nlinarith [norm_nonneg (v.place.read x.val), norm_nonneg (v.place.read x⁻¹.val)])
      simp [Spot.mass, he])
  have hc := eventually_cofinite.mp hp
  obtain ⟨s,e,hs⟩ := ((mass_head x).and (eventually_ge_atTop hc.toFinset)).exists
  let t := s.sigma (fun r => Finset.univ (α:=Spot K r))
  let f (y : Σ r, Spot K r) := y.2.place
  have inj : Function.Injective f := Function.LeftInverse.injective
    (g:=fun v => ⟨v.row,v.spot⟩) (fun _ => rfl)
  rw [e, finprod_eq_prod_of_mulSupport_subset _ (s:=t.image f), Finset.prod_image inj.injOn]
  · rw [Finset.prod_sigma]
    exact Finset.prod_congr rfl fun _ _ => B.mass_spots _
  · intro v hv
    have : v.row ∈ s := hs (hc.mem_toFinset.mpr fun h => hv (h v.spot))
    exact Finset.mem_image.mpr ⟨⟨v.row,v.spot⟩, Finset.mem_sigma.mpr ⟨this,Finset.mem_univ _⟩,rfl⟩

private lemma prime_pf (p : Nat.Primes) :
    ∀ᶠ s : Finset Row in atTop, ∏ r ∈ s, ‖(p.val : Ground r)‖ = 1 := by
  filter_upwards [eventually_finset_mem_atTop none, eventually_finset_mem_atTop (some p)]
    with s ha hb
  rw [← Finset.mul_prod_erase _ _ ha,
    Finset.prod_eq_single_of_mem (some p) (Finset.mem_erase.mpr ⟨by simp,hb⟩)]
  · change ‖(p.val : ℝ)‖ * ‖(p.val : ℚ_[p])‖ = 1
    rw [Real.norm_natCast, Padic.norm_p, mul_inv_cancel₀]
    exact Nat.cast_ne_zero.mpr p.prop.ne_zero
  · rintro (_|q) h e
    · simp at h
    exact Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes q.prop p.prop).mpr
      (fun h => e (congrArg some (Subtype.ext h))))

private lemma nat_pf {n : ℕ} (hn : n ≠ 0) :
    ∀ᶠ s : Finset Row in atTop, ∏ r ∈ s, ‖(n : Ground r)‖ = 1 := by
  induction n using Nat.recOnMul with
  | zero => contradiction
  | one => simp
  | prime p hp => exact prime_pf ⟨p,hp⟩
  | mul a b ih jh =>
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
    filter_upwards [ih ha,jh hb] with _ hi hj
    simp [Finset.prod_mul_distrib, hi, hj]

private lemma int_pf {n : ℤ} (hn : n ≠ 0) :
    ∀ᶠ s : Finset Row in atTop, ∏ r ∈ s, ‖(n : Ground r)‖ = 1 := by
  cases n with
  | ofNat n => simpa using nat_pf (n:=n) (by simpa using hn)
  | negSucc n => simpa [-neg_add_rev] using nat_pf (Nat.succ_ne_zero n)

lemma rational_pf {q : ℚ} (hq : q ≠ 0) :
    ∀ᶠ s : Finset Row in atTop, ∏ r ∈ s, ‖(q : Ground r)‖ = 1 := by
  filter_upwards [int_pf (mt Rat.num_eq_zero.mp hq),nat_pf q.den_ne_zero] with _ hi hj
  simp [Rat.cast_def, Finset.prod_div_distrib, hi, hj]

lemma mass_diag (x : Kˣ) : mass (diagU x) = 1 := by
  have h := rational_pf (Algebra.norm_ne_zero_iff.mpr x.ne_zero)
  obtain ⟨s,e,hs⟩ := ((mass_head (diagU x)).and h).exists
  rw [e]
  simpa [diagU, B.mass_diag]

variable (K)

@[simp] lemma dial_zero : dial K 0 = 1 := by
  simp [dial]

lemma dial_add (s t : ℝ) : dial K (s + t) = dial K s * dial K t := by
  rw [dial, dial, dial, ← map_mul, ← map_mul]
  congr 2
  exact Units.ext (by simp [Real.exp_add])

lemma mass_dial (t : ℝ) :
    mass (dial K t) = Real.exp t ^ Module.finrank ℚ K := by
  rw [dial, mass_post]
  exact (B.mass_algebraMap _).trans (by simp)

lemma continuous_dial : Continuous (dial K) := by
  unfold dial
  apply (continuous_postU _).comp
  apply (Units.continuous_map (continuous_algebraMap ℝ (B K none))).comp
  exact Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr Real.continuous_exp

variable {K}

lemma mass_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 (0 : Ade K), ∀ u : (Ade K)ˣ, u.val = x → mass u < ε := by
  have h : ∀ᶠ x in 𝓝 (0 : Ade K), ∀ r, x r ∈ B.int K r :=
    rip.box_mem (fun r => B.int_open.mem_nhds (by simp)) (Eventually.of_forall fun _ => le_rfl)
  have ha : ∀ᶠ x in 𝓝 (0 : Ade K), (x none).mass < ε :=
    (B.continuous_mass.comp (continuous_ap none)).continuousAt.eventually
      (gt_mem_nhds (by simp [B.mass]; exact hε))
  filter_upwards [h,ha]
  rintro _ h ha u rfl
  obtain ⟨s,e,hs⟩ := ((mass_head u).and (eventually_finset_mem_atTop none)).exists
  rw [e, ← Finset.mul_prod_erase _ _ hs]
  refine lt_of_le_of_lt (mul_le_of_le_one_right (B.mass_nonneg _) ?_) ha
  apply Finset.prod_le_one₀ (fun _ _ => B.mass_nonneg _)
  rintro (_|p) he
  · simp at he
  · exact B.mass_le_one (h _)

lemma isolated (K : Type) [Field K] [NumberField K] :
    ∀ᶠ x in 𝓝 (0 : Ade K), ∀ a : K, diag a = x → a = 0 := by
  filter_upwards [mass_small (K:=K) one_pos]
  rintro _ h a rfl
  by_contra ha
  have := h (diagU (Units.mk0 a ha)) rfl
  rw [mass_diag] at this
  exact lt_irrefl _ this

lemma finite_diag {s : Set (Ade K)} (hs : IsCompact s) : (diag ⁻¹' s).Finite := by
  refine hs.induction_on (p:=fun s => (diag ⁻¹' s).Finite) (by simp)
    (fun _ _ h h' => h'.subset (Set.preimage_mono h)) (fun _ _ h h' => h.union h') ?_
  intro x _
  have h := ((continuous_fst.sub continuous_snd).tendsto (x,x))
  simp only [nhds_prod_eq, Pi.sub_apply, sub_self] at h
  obtain ⟨t,ht,ht'⟩ := mem_prod_same_iff.mp (h (isolated K))
  refine ⟨t, mem_nhdsWithin_of_mem_nhds ht, Set.Subsingleton.finite fun a ha b hb => ?_⟩
  exact sub_eq_zero.mp (ht' (a:=(diag a,diag b)) ⟨ha,hb⟩ _ (map_sub ..))

lemma finite_diagU {s : Set (Ade K)ˣ} (hs : IsCompact s) : (diagU ⁻¹' s).Finite :=
  ((finite_diag (hs.image Units.continuous_val)).preimage Units.val_injective.injOn).subset
    (fun _ h => ⟨_, h, rfl⟩)
end Ade
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Arch.MeasureRest -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

namespace Chimes

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}

variable (S : Set Nat.Primes) (w : Windows K)


structure Level (f : GL2 (Ade K) → ℂ) : Prop where
  continuous : Continuous f
  up : ∀ u g, f (upper u * g) = f g
  diag : ∀ x : Kˣ, ∀ g, f (diagA (Ade.diagU x) * g) = f g
  good : ∀ q ∈ S, ∀ y : Spot K (some q), ∀ k ∈ y.iw, ∀ g, f (g * y.place.postG k) = f g
  bad : ∀ q ∉ S, ∀ y : Spot K (some q), ∀ k ∈ w.atPlace q y, ∀ g, f (g * y.place.postG k) = f g


def rest : Subgroup (Ade K)ˣ where
  carrier := {x | Ade.mass x = 1 ∧ ∀ f, Level S w f → ∀ g, f (diagA x * g) = f g}
  one_mem' := by simp
  mul_mem' {x y} hx hy :=
    ⟨by rw [Ade.mass_mul,hx.1,hy.1,mul_one],
      fun f L g => by rw [map_mul,mul_assoc,hx.2 _ L,hy.2 _ L]⟩
  inv_mem' {x} hx :=
    ⟨by rw [Ade.mass_inv,hx.1,inv_one],
      fun f L g => by rw [← hx.2 _ L, map_inv, mul_inv_cancel_left]⟩

lemma rest_closed : IsClosed (rest S w : Set (Ade K)ˣ) := by
  change IsClosed {x | Ade.mass x = 1 ∧ ∀ f, Level S w f → ∀ g, f (diagA x * g) = f g}
  simp only [Set.ofPred_and, ofPred_forall]
  exact (isClosed_eq Ade.continuous_mass continuous_const).inter (isClosed_iInter fun f =>
    isClosed_iInter fun hf => isClosed_iInter fun g => isClosed_eq
      (hf.continuous.comp (GL2.continuous_diagA.mul continuous_const)) continuous_const)

lemma rest_diag (x : Kˣ) : Ade.diagU x ∈ rest S w :=
  ⟨Ade.mass_diag x, fun _ L => L.diag _⟩

lemma rest_good (hp : p ∈ S) (v : Spot K (some p)) (x : v.Fˣ) (hx : ‖(x:v.F)‖ = 1) :
    v.place.postU x ∈ rest S w := by
  refine ⟨by rw [Ade.mass_spot,Spot.mass,hx,one_pow], fun f L g => ?_⟩
  rw [← Place.postG_diagA]
  exact v.iw_upper_diagA L.up (fun g k hk => L.good p hp v k hk g) x hx g


lemma commute_post {v : Place K} {x y : GL2 v.F} {g : GL2 (Ade K)}
    (e : v.readG g * x = y * v.readG g) :
    g * v.postG x = v.postG y * g := by
  refine Ade.ext_readG fun w => ?_
  rcases eq_or_ne w v with rfl|ne
  · simpa
  · simp [Place.readG_postG_of_ne ne]

lemma rest_bad (hp : p ∉ S) (v : Spot K (some p)) :
    ∀ᶠ x : v.Fˣ in 𝓝 1, v.place.postU x ∈ rest S w := by
  obtain ⟨s,cs,iwa⟩ := Ade.weak_iwasawa K
  let k (x : v.Fˣ) a := v.place.readG a * diagA x * (v.place.readG a)⁻¹
  have n : ∀ᶠ x in 𝓝 1, ∀ a ∈ s, k x a ∈ w.atPlace p v := by
    apply cs.eventually_forall_of_forall_eventually
    intro a _
    have h : Continuous (fun z => k z.1 z.2 : v.Fˣ × _ → _) :=
      ((v.place.continuous_readG.comp continuous_snd).mul (GL2.continuous_diagA.comp continuous_fst)).mul (v.place.continuous_readG.comp continuous_snd).inv
    exact (h.tendsto (1,a)) (by simpa [k] using w.nhds p v)
  filter_upwards [n, v.intU_open.mem_nhds v.intU.one_mem] with x hx hu
  refine ⟨by rw [Ade.mass_spot, Spot.mass, Spot.intU_iff.mp hu, one_pow], fun f L g => ?_⟩
  obtain ⟨a,ha,c⟩ := iwa g
  let d := diagA (v.place.postU x)
  obtain ⟨t,e⟩ := same_row_upper (x := d * (g * a)) (y := g * a * d)
    (by rw [map_mul,map_mul _ (g*a),mul_comm])
    (by rw [mul_c,mul_c (g*a),c]; simp [d])
    (by rw [mul_d,mul_d]; simp [d])
  have m : a * d = v.place.postG (k x a) * a := by
    unfold d
    rw [← Place.postG_diagA]
    exact commute_post (by simp [k])
  rw [mul_assoc g,m, ← mul_assoc g, ← mul_assoc (upper _), ← mul_assoc d] at e
  rw [mul_right_cancel e,L.up,L.bad _ hp v _ (hx a ha)]
end Chimes
end Arch
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Arch.Slope -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

variable {𝕜 : Type} [RCLike 𝕜]

open Amp

lemma slide {R : Type*} [CommRing R] (a : Rˣ) (u : R) :
    diagA a * upper u = upper ((a:R) * u) * diagA a := by apply GL2.ext <;> simp

lemma peel (g : GL2 𝕜) :
    ∃ (a : 𝕜ˣ) (z : ℝ) (u : 𝕜) (k : rots 𝕜),
      g = diagA a * scalar (ray 𝕜 z) * upper u * k := by
  have hg : diagA (det g) * g ∈ pos 𝕜 := by
    rw [pos_iff, map_mul, det_diagA, Units.val_mul]
    exact ⟨_, rfl⟩
  obtain ⟨z,t,u,k,hk,e⟩ := exists_tri_rots hg
  refine ⟨(det g)⁻¹ * ray 𝕜 t, z-t/2, u, ⟨k,hk⟩, ?_⟩
  rw [map_mul, map_inv, mul_assoc _ (diagA _), ← (scalar_commute _ _).eq]
  simp only [mul_assoc]
  rw [tri] at e
  simp only [mul_assoc] at e
  rw [← e, inv_mul_cancel_left]



def Side {F : Type} [NormedField F]
    (A B : Amp (GL2 F)) (s : ℝ) (x : Fˣ) : Prop :=
  ∀ ⦃f : GL2 F → ℂ⦄, Continuous f → (∀ u g, f (upper u * g) = f g) →
    (∀ z : Fˣ, IsSquare (z:F) → ∀ g, f (scalar z * g) = f g) →
    ∀ g, A.act f g = (fee s * B.act f (diagA x * g) +
      fee (-s) * B.act f (diagA x⁻¹ * g)) / 2

lemma Side.add {F : Type} [NormedField F] {A B C D : Amp (GL2 F)} {s : ℝ} {x : Fˣ}
    (h : Side A B s x) (k : Side C D s x) : Side (A+C) (B+D) s x := by
  intro f hf hu hz g
  simp only [add_act, Pi.add_apply, h hf hu hz g, k hf hu hz g]
  ring

namespace Shade
variable [MeasureSpace 𝕜] [Components 𝕜] [BorelSpace 𝕜]
  [Measure.IsAddHaarMeasure (volume (α := 𝕜))] [(Measure.haar (G := GL2 𝕜)).IsMulRightInvariant]

lemma side_core (q : Shade 𝕜) {s : ℝ} {h' h : Knob} (sh : Shifted h' h s)
    {p : rots 𝕜} (hp : q.χ p = 1) {x : 𝕜ˣ}
    (e : diagA x = diagA (ray 𝕜 s) * p) :
    Side (q.out h') (q.out h) s x := by
  intro f hf hu hz g
  have reduce (a : 𝕜ˣ) z u b :
      f (diagA a * scalar (ray 𝕜 z) * upper u * b) = f (diagA a * b) := by
    rw [← (scalar_commute _ _).eq, mul_assoc (scalar _), slide, mul_assoc (scalar _),
      hz _ (square_ray _), mul_assoc, hu]
  obtain ⟨a,z,u,k,rfl⟩ := peel g
  let g₀ := diagA a * scalar (ray 𝕜 z) * upper u
  have pe (j : Knob) (b : 𝕜ˣ) :
      (q.out j).act f (diagA b * (g₀ * k)) =
        q.χ k * (q.out j).act f (diagA a * diagA b) := by
    rw [← mul_assoc, q.act_rotate _ _ hf]
    unfold g₀
    rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_comm b a]
    simp only [act, reduce]
  have pe₀ := pe h' 1
  rw [map_one, one_mul, mul_one] at pe₀
  rw [pe₀, pe, pe]
  have e' : diagA x⁻¹ = diagA (ray 𝕜 (-s)) * (p⁻¹:rots 𝕜) := by
    have m : (p:GL2 𝕜) = diagA ((ray 𝕜 s)⁻¹ * x) := by
      rw [map_mul, map_inv, e, inv_mul_cancel_left]
    rw [ray_neg, Subgroup.coe_inv, m, ← map_inv, ← map_mul]
    rw [mul_inv_rev, inv_inv, mul_comm x⁻¹, inv_mul_cancel_left]
  rw [e, e', ← mul_assoc (diagA _), ← mul_assoc (diagA _) _ ((p⁻¹:rots 𝕜):GL2 𝕜),
    q.act_rotate _ _ hf, q.act_rotate _ _ hf, χ_inv, hp, inv_one, one_mul, one_mul]
  rw [act, q.eval h' (by fun_prop), q.show_shift sh (by fun_prop)]
  · rw [← q.eval h (by fun_prop)]
    simp only [div_eq_mul_inv, ← mul_assoc (diagA _)]
    rw [eval_right _ _ (by fun_prop), eval_add _ (by fun_prop) (by fun_prop),
      eval_left _ _ (by fun_prop), eval_left _ _ (by fun_prop)]
    simp only [act]
    ring
  · intro b z' t v
    have m (z : ℝ) (v : 𝕜) :
        f (diagA a * (tri z t v * b)) = f (diagA (a * ray 𝕜 t) * b) := by
      rw [tri, (scalar_commute _ (ray 𝕜 (z - t/2))).eq]
      simp only [← mul_assoc, ← map_mul, reduce]
    rw [m,m]

lemma side_ray (q : Shade 𝕜) {s : ℝ} {h' h : Knob} (sh : Shifted h' h s) :
    Side (q.out h') (q.out h) s (ray 𝕜 s) :=
  q.side_core sh q.χ_one (by simp)

end Shade

lemma Shifted.side_real [(Measure.haar (G := GL2 ℝ)).IsMulRightInvariant]
    {s : ℝ} {h' h : Knob} (sh : Shifted h' h s)
    {x : ℝˣ} (hx : IsSquare (x:ℝ)) (e : Real.log ‖(x:ℝ)‖ = s) :
    Side h'.real h.real s x := by
  have ex : ray ℝ s = x := by
    ext
    rw [val_real_ray, ← e, Real.exp_log (norm_pos_iff.mpr x.ne_zero),
      Real.norm_eq_abs, abs_of_nonneg hx.nonneg]
  rw [← ex]
  exact (day.side_ray sh).add (night.side_ray sh)

lemma Shifted.side_complex [(Measure.haar (G := GL2 ℂ)).IsMulRightInvariant]
    {s : ℝ} {h' h : Knob} (sh : Shifted h' h s)
    {x : ℂˣ} (e : 2 * Real.log ‖(x:ℂ)‖ = s) :
    Side h'.complex h.complex s x := by
  let u := (ray ℂ s)⁻¹ * x
  have n := norm_pos_iff.mpr x.ne_zero
  have hu : ‖(u:ℂ)‖ = 1 := by
    rw [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, norm_ray,
      dim_complex, ← e, mul_div_cancel_left₀ _ (by norm_num), Real.exp_log n,
      inv_mul_cancel₀ n.ne']
  let p : rots ℂ := ⟨diagA u, orth_diagA _ hu, mem_pos_complex _⟩
  exact sphere.side_core (x := x) sh (sphere_χ p) (by simp [p,u,← map_mul])

lemma Side.push {F E : Type} [NormedField F] [NormedField E]
    {A B : Amp (GL2 F)} {s : ℝ} {x : Fˣ} (h : Side A B s x)
    {e : F ≃+* E} (he : Continuous e) :
    Side (A.push (GL2.map (e:F →+* E))) (B.push (GL2.map (e:F →+* E)))
      s (Units.map e.toMonoidHom x) := by
  let m := GL2.map (e:F →+* E)
  have cm := GL2.continuous_map (f := (e:F →+* E)) he
  intro f cf hu hz g
  obtain ⟨g,rfl⟩ : ∃ z, m z = g := ⟨GL2.map (e.symm:E →+* F) g, by apply GL2.ext <;> simp [m]⟩
  have act (C : Amp (GL2 F)) (k : GL2 F) :
      (C.push m).act f (m k) = C.act (f ∘ m) k := by
    rw [Amp.act, Amp.push_apply _ cm (by fun_prop)]
    simp only [Amp.act, Function.comp_apply, map_mul, m]
  have ed (u : Fˣ) : m (diagA u) = diagA (Units.map e.toMonoidHom u) := map_diagA _ _
  rw [act, ← map_inv, ← ed, ← ed, ← map_mul, ← map_mul, act, act]
  apply h (cf.comp cm)
  · intro u g; simp [hu]
  · intro z hs g
    simp only [Function.comp_apply, map_mul, map_scalar]
    exact hz _ (hs.map e) _

end Arch
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Arch.Tilt -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

namespace Chimes

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}

open Amp

def logSize (x : (Ade K)ˣ) := Real.log (Ade.mass x)

lemma logSize_zpow (x : (Ade K)ˣ) (n : ℤ) : logSize (x^n) = n * logSize x := by
  let f : (Ade K)ˣ →* ℝ := ⟨⟨Ade.mass,Ade.mass_one⟩,Ade.mass_mul⟩
  have pow : Ade.mass (x^n) = (Ade.mass x)^n := by
    cases n with
    | ofNat n => exact map_pow f x n
    | negSucc n =>
      rw [zpow_negSucc,Ade.mass_inv,zpow_negSucc]
      exact congrArg _ (map_pow f x _)
  rw [logSize,pow, Real.log_zpow]; rfl

def tilt (x : (Ade K)ˣ) (f : GL2 (Ade K) → ℂ) : GL2 (Ade K) → ℂ :=
  fun g => fee (logSize x) * f (diagA x * g)

lemma tilt_one (f : GL2 (Ade K) → ℂ) : tilt 1 f = f :=
  funext fun g => by simp [tilt,logSize,fee_zero]

lemma tilt_mul (x y : (Ade K)ˣ) (f : GL2 (Ade K) → ℂ) :
    tilt (x*y) f = tilt x (tilt y f) :=
  funext fun g => by
    rw [tilt,tilt,tilt,logSize,Ade.mass_mul,
      Real.log_mul (Ade.mass_pos _).ne' (Ade.mass_pos _).ne',
      fee_add,mul_comm x y,map_mul,mul_assoc,mul_assoc]
    rfl

lemma continuous_tilt {f : GL2 (Ade K) → ℂ} (hf : Continuous f)
    (x : (Ade K)ˣ) : Continuous (tilt x f) := by unfold tilt; fun_prop

lemma tilt_add (x : (Ade K)ˣ) (f h : GL2 (Ade K) → ℂ) :
    tilt x (f+h) = tilt x f + tilt x h :=
  funext fun _ => mul_add ..

lemma tilt_smul (x : (Ade K)ˣ) (c : ℂ) (f : GL2 (Ade K) → ℂ) :
    tilt x (c • f) = c • tilt x f :=
  funext fun _ => mul_left_comm ..

variable {f : GL2 (Ade K) → ℂ} {S : Set Nat.Primes} {w : Windows K}

lemma tilt_act (x : (Ade K)ˣ) (A : Amp (GL2 (Ade K))) (hf : Continuous f) :
    A.act (tilt x f) = tilt x (A.act f) := by
  funext g
  simp only [tilt,act,mul_assoc]
  exact eval_left _ _ (by fun_prop)

lemma Level.tilt_eq (L : Level S w f) {x y : (Ade K)ˣ}
    (e : x / y ∈ rest S w) : tilt x f = tilt y f := by
  have h : tilt (x/y) f = f := funext fun g => by
    rw [tilt,logSize,e.1,Real.log_one,fee_zero,one_mul,e.2 f L]
  calc
    _ = tilt (y*(x/y)) f := by rw [mul_div_cancel _ _]
    _ = _ := by rw [tilt_mul,h]

lemma fee_inv (x : (Ade K)ˣ) : fee (logSize x⁻¹) = (fee (logSize x))⁻¹ := by
  simp [fee,logSize,neg_div,Real.exp_neg]

lemma fee_P (v : Spot K (some p)) : fee (logSize v.P) = v.rootQ := by
  have m : Ade.mass v.P = (v.size : ℝ)⁻¹ := by
    rw [Spot.P, Ade.mass_spot]
    simp [Spot.mass, v.norm_p, Spot.size]
  have pos := Ade.mass_pos v.P
  rw [m, inv_pos] at pos
  rw [fee,logSize,m,Real.log_inv,neg_div,neg_neg,Spot.rootQ,Real.sqrt_eq_rpow,
    Real.rpow_def_of_pos pos, div_eq_mul_one_div]

lemma beat_act (L : Level S w f) {v : Spot K (some p)}
    (good : Good K p) (cent : ∀ g, f (scalar v.P * g) = f g)
    (ball : ∀ k ∈ v.ballG, ∀ g, f (g * v.place.postG k) = f g)
    {x : (Ade K)ˣ} (h : x * v.P ∈ rest S w) :
    (beat v).act f = tilt x f + tilt x⁻¹ f := by
  have cf := L.continuous
  have z : v.Z.act f = f := funext fun g => by
    rw [Spot.Z, point_act _ cf, ← (scalar_commute ..).eq, cent]
  have t : (star v.T).act f = v.T.act f := by
    calc
      _ = (star v.T * v.Z).act f := by rw [mul_act _ _ cf, z]
      _ = _ := by rw [← (v.Z_commute _).eq, v.Z_mul_star_T]
  have k := (v.eK_act_fixed cf).mpr (fun g a ha => ball a ha g)
  have d : diagD v.P = scalar v.P * diagA v.P⁻¹ := by
    rw [map_inv, (scalar_commute ..).eq, ← diagA_mul_diagD, inv_mul_cancel_left]
  rw [L.tilt_eq (x:=x) (y:=v.P⁻¹) (by rwa [div_inv_eq_mul]),
      ← L.tilt_eq (x:=v.P) (y:=x⁻¹) (by rwa [div_inv_eq_mul,mul_comm]),
      beat, smul_act, add_act, t]
  funext g
  rw [Pi.smul_apply, Pi.add_apply,v.T_act_upper L.up good cf k,
    d,mul_assoc (scalar _),cent,Pi.add_apply,tilt,tilt,fee_inv,fee_P,smul_eq_mul]
  ring

lemma side_loc {v : Spot K none} {x : v.Fˣ} (sq : IsSquare x)
    {h' h : Knob} (sh : Shifted h' h (logSize (v.place.postU x))) :
    Side (h'.loc v) (h.loc v) (logSize (v.place.postU x)) x := by
  let s := logSize (v.place.postU x)
  have log : v.deg * Real.log ‖(x:v.F)‖ = s := by
    rw [← Real.log_pow]; unfold s
    rw [logSize, Ade.mass_spot, Spot.mass]
  rcases v.arch_cases with d|d
  · let y := Units.map (v.real d).toMonoidHom x
    have n : ‖(y:ℝ)‖ = ‖(x:v.F)‖ := by
      have e := (v.real_isometry d).dist_eq (x:v.F) 0
      rw [map_zero, dist_zero_right, dist_zero_right] at e
      exact e
    have sy : IsSquare (y:ℝ) := sq.map ((v.real d).toMonoidHom.comp (Units.coeHom _))
    have lo : Real.log ‖(y:ℝ)‖ = s := by rw [n]; simpa [d] using log
    have side := (sh.side_real sy lo).push (iso_symm (v.real_isometry d)).continuous
    rw [show Units.map (v.real d).symm.toMonoidHom y = x from
      Units.ext ((v.real d).symm_apply_apply _)] at side
    rw [h'.loc_real _ d,h.loc_real _ d]; exact side
  · let y := Units.map (v.cplx d).toMonoidHom x
    have n : ‖(y:ℂ)‖ = ‖(x:v.F)‖ := by
      have e := (v.cplx_isometry d).dist_eq (x:v.F) 0
      rw [map_zero, dist_zero_right, dist_zero_right] at e
      exact e
    have lo : 2 * Real.log ‖(y:ℂ)‖ = s := by rw [n]; simpa [d] using log
    have side := (sh.side_complex lo).push (iso_symm (v.cplx_isometry d)).continuous
    rw [show Units.map (v.cplx d).symm.toMonoidHom y = x from
      Units.ext ((v.cplx d).symm_apply_apply _)] at side
    rw [h'.loc_complex _ d,h.loc_complex _ d]; exact side

lemma side_ade (L : Level S w f) {v : Spot K none}
    (cent : ∀ z : v.Fˣ, IsSquare (z:v.F) → ∀ g, f (scalar (v.place.postU z) * g) = f g)
    {x : v.Fˣ} (sq : IsSquare x) {h' h : Knob} (sh : Shifted h' h (logSize (v.place.postU x))) :
    (h'.ade v).act f = (2:ℂ)⁻¹ • (tilt (v.place.postU x) ((h.ade v).act f) +
      tilt (v.place.postU x)⁻¹ ((h.ade v).act f)) := by
  have cf := L.continuous
  funext g
  let r := v.place.readG g
  let g' := (v.place.postG r)⁻¹ * g
  have rg : v.place.readG g' = 1 := by simp [g', r]
  have e : g = v.place.postG r * g' := (mul_inv_cancel_left ..).symm
  let F a := f (v.place.postG a * g')
  have act (h : Knob) (a : GL2 v.F) :
      (h.ade v).act f (v.place.postG a * g') = (h.loc v).act F a := by
    have rot b : g' * v.place.postG b = v.place.postG b * g' :=
      commute_post (by rw [rg,one_mul,mul_one])
    rw [Knob.ade,Amp.act,push_apply _ v.place.continuous_postG (by fun_prop)]
    simp only [F,Amp.act,map_mul,mul_assoc,rot]
  have up u a : F (upper u * a) = F a := by
    unfold F
    rw [map_mul,Place.postG_upper,mul_assoc,L.up]
  have ct (z : v.Fˣ) (hz : IsSquare (z:v.F)) a : F (scalar z * a) = F a := by
    unfold F
    rw [map_mul,Place.postG_scalar,mul_assoc,cent _ hz]
  have log : logSize (v.place.postU x)⁻¹ = - logSize (v.place.postU x) := by simp [logSize]
  rw [e,act,side_loc sq sh (show Continuous F from cf.comp (v.place.continuous_postG.mul continuous_const)) up ct r,
    ← act,← act,map_mul,map_mul,mul_assoc,mul_assoc,Place.postG_diagA,Place.postG_diagA,
    Pi.smul_apply,smul_eq_mul,Pi.add_apply,tilt,tilt,map_inv,log]
  ring

end Chimes
end Arch
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Arch.Combo -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

namespace Chimes

variable {ι : Type}

private theorem product_aux (l : List (ι → ℤ)) :
    ∃ (J : Type) (_ : Fintype J) (c : J → ℝ) (n : J → ℕ) (x : J → (ι → ℤ)),
      ∑ j, (c j : ℂ) * (-2)^n j ≠ 0 ∧
      ∀ s ∈ l, ∀ Z : ℕ → (ι → ℤ) → ℂ,
        (∀ m a, Z (m+1) a = Z m (a+s) + Z m (a-s)) →
        ∑ j, c j * Z (n j) (x j) = 0 := by
  induction l with
  | nil => exact ⟨Unit,inferInstance, fun _ => 1,fun _ => 0,fun _ => 0,by simp⟩
  | cons e l ih =>
    obtain ⟨J,f,c,n,x,nz,h⟩ := ih
    refine ⟨J ⊕ J ⊕ J, inferInstance, Sum.elim c (Sum.elim (-c) (-c)),
      Sum.elim (fun j => n j + 1) (Sum.elim n n),
      Sum.elim x (Sum.elim (fun j => x j + e) (fun j => x j - e)), ?_, ?_⟩
    · refine ne_of_eq_of_ne ?_ (mul_ne_zero nz (show (-4:ℂ) ≠ 0 by norm_num))
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
        Complex.ofReal_neg, ← Finset.sum_add_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · intro s hs Z recur
      let D m a := Z (m+1) a - (Z m (a+e) + Z m (a-e))
      suffices ∑ j, c j * D (n j) (x j) = 0 by
        rw [← this]
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
          Complex.ofReal_neg, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by unfold D; ring
      rcases List.mem_cons.mp hs with rfl | hs
      · exact Finset.sum_eq_zero fun _ _ => by simp [D,recur]
      refine h s hs D (fun m a => ?_)
      unfold D
      rw [recur (m+1),recur m (a+e),recur m (a-e)]
      simp only [sub_eq_add_neg]
      rw [add_right_comm a e, add_right_comm a e, add_right_comm a (-e),
  /- -/ add_right_comm a (-e)]
      ring

open Classical in
def tooth (i : ι) (m : ℤ) : ι → ℤ := fun j => if j = i then m else 0



def Killer (b : Chimes ι) (step : ι → ℝ) : Prop :=
  ∀ {M : Type} [Monoid M] (B : M) (A : ι × Knob → M) (Z : M → (ι → ℤ) → ℂ),
    (∀ k, Commute B (A k)) → (∀ k j, Commute (A k) (A j)) →
    (∀ P x, Z (P * B) x = Z P (x+1) + Z P (x-1)) →
    (∀ P x i (m : ℤ) h' h, Shifted h' h (m * step i) →
      Z (P * A (i,h')) x = (Z (P * A (i,h)) (x + tooth i m) +
        Z (P * A (i,h)) (x - tooth i m)) / 2) →
    ∑ j, b.coeff j * Z (B ^ b.exponent j * ((b.plays j).map A).prod) 0 = 0

lemma exists_killer [Finite ι] (step : ι → ℝ) :
    ∃ b : Chimes ι, b.response ≠ 0 ∧ b.Killer step := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨J,f,c,n,y,nz,H⟩ := product_aux
    (Finset.univ.toList.map (fun s : ι → Bool => fun i => if s i then 1 else -1))
  obtain ⟨bound, hb⟩ := (finite_range (fun t : J × ι => |y t.1 t.2 * step t.2|)).bddAbove
  obtain ⟨h,h'⟩ := exists_knob_shift bound
  have hh j i : ∃ k, Shifted k h (y j i * step i) := h' _ (hb ⟨(j,i),rfl⟩)
  choose k ek using hh
  let plays (l : List ι) j := l.reverse.map (fun i => (i,k j i))
  let e := (Fintype.equivFin J).symm
  refine ⟨⟨_,fun j => c (e j),fun j => n (e j),fun j => plays Finset.univ.toList (e j)⟩,
    ne_of_eq_of_ne (e.sum_comp (fun j => (c j:ℂ) * (-2)^n j)) nz, ?_⟩
  intro M _ B A Z cb ca beat sh
  let word P l j := P * B ^ n j * ((plays l j).map A).prod
  let Valid (l : List ι) (s : ι → ℤ) :=
    (∀ i ∈ l, s i = 0) ∧ ∀ i ∉ l, s i = 1 ∨ s i = -1
  suffices main : ∀ l, l.Nodup → ∀ s, Valid l s → ∀ P,
      ∑ j, c j * Z (word P l j) (y j * s) = 0 by
    specialize main Finset.univ.toList Finset.univ.nodup_toList 0 (by simp [Valid]) 1
    simp only [word,one_mul,mul_zero] at main
    exact (e.sum_comp _).trans main
  intro l
  induction l with
  | nil =>
    intro _ s hs P
    simp only [Valid] at hs
    have sign i := hs.2 i (by simp)
    have sqr : s * s = 1 := funext fun i => by rcases sign i with h|h <;> simp [h]
    simp only [word, plays, List.reverse_nil, List.map_nil, List.prod_nil, mul_one]
    refine H s (List.mem_map.mpr ⟨fun i => decide (s i = 1), by simp, funext fun i => by
      rcases sign i with h|h <;> norm_num [h]⟩) (fun m x => Z (P * B^m) (x * s)) ?_
    intro m x
    rw [pow_succ, ← mul_assoc, beat, add_mul, sub_mul, sqr]
  | cons i l ih =>
    intro nd s hs P
    obtain ⟨ni,nd⟩ := List.nodup_cons.mp nd
    have plus (q : ℤ) (hq : q = 1 ∨ q = -1) : Valid l (s + tooth i q) := by
      constructor
      · intro j hj
        have ne : j ≠ i := by rintro rfl; contradiction
        simp [tooth,ne, hs.1 j (List.mem_cons_of_mem i hj)]
      · intro j hj
        rcases eq_or_ne j i with rfl|ne
        · simpa [tooth,hs.1 j (by simp)]
        · simpa [tooth,ne] using hs.2 j (by simp [ne,hj])
    have hp := ih nd _ (plus 1 (.inl rfl)) (P * A (i,h))
    have hm := ih nd _ (plus (-1) (.inr rfl)) (P * A (i,h))
    refine Eq.trans ?_ ((congrArg (fun x : ℂ => x/2) (congrArg₂ (·+·) hp hm)).trans (by ring))
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have rot : word P l j * A (i,h) = word (P * A (i,h)) l j := by
      have comm : Commute (B ^ n j * ((plays l j).map A).prod) (A (i,h)) :=
        ((cb _).pow_left _).mul_left (Commute.list_prod_left _ _ (by
          intro x hx; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx; exact ca ..))
      unfold word
      rw [mul_assoc P, mul_assoc P, comm.eq]
      simp only [mul_assoc]
    have tooth₁ : y j * (s + tooth i 1) = y j * s + tooth i (y j i) := by
      ext v
      rcases eq_or_ne v i with rfl|ne
      · simp [tooth,mul_add]
      · simp [tooth,ne]
    have tooth₂ : y j * (s + tooth i (-1)) = y j * s - tooth i (y j i) := by
      ext v
      rcases eq_or_ne v i with rfl|ne
      · simp [tooth,mul_add,sub_eq_add_neg]
      · simp [tooth,ne]
    rw [show word P (i::l) j = word P l j * A (i,k j i) by simp [word,plays,mul_assoc],
      sh _ _ _ _ _ _ (ek j i), rot, tooth₁,tooth₂]
    ring

end Chimes
end Arch
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Amp.BankDefs -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology


structure Bank (G : Type) [Group G] [TopologicalSpace G]
    {ι : Type} (X : ι → Type) [∀ i, Group (X i)] [∀ i, TopologicalSpace (X i)] where
  get (i : ι) : G →* X i
  std (i : ι) : Subgroup (X i)
  send (i : ι) : X i →* G
  compact_std (i) : IsCompact (std i : Set (X i))
  open_std : ∀ᶠ i in cofinite, IsOpen (std i : Set (X i))
  get_send (i) (x) : get i (send i x) = x
  get_send_of_ne {i j} (h : i ≠ j) (x) : get i (send j x) = 1
  ext {g h} : (∀ i, get i g = get i h) → g = h
  fill (x : ∀ i, X i) : (∀ᶠ i in cofinite, x i ∈ std i) → ∃ g, ∀ i, get i g = x i
  tendsto' {α : Type} {l : Filter α} {f : α → G} {g : G} : Tendsto f l (𝓝 g) ↔
    (∀ i, Tendsto (fun a => get i (f a)) l (𝓝 (get i g))) ∧
    ∀ᶠ p in l ×ˢ cofinite, get p.2 (f p.1) ∈ std p.2

namespace Bank
variable {G : Type} [Group G] [TopologicalSpace G]
variable {ι : Type} {X : ι → Type} [∀ i, Group (X i)] [∀ i, TopologicalSpace (X i)]
variable (b : Bank G X) {s t : Set ι}

@[simp] lemma _s_get_send (i) (x) : b.get i (b.send i x) = x := b.get_send i x

lemma tendsto {α : Type*} {l : Filter α} {f : α → G} {g : G} :
    Tendsto f l (𝓝 g) ↔
    (∀ i, Tendsto (fun a => b.get i (f a)) l (𝓝 (b.get i g))) ∧
    ∀ᶠ p in l ×ˢ cofinite, b.get p.2 (f p.1) ∈ b.std p.2 := by
  rw [show Tendsto f l (𝓝 g) ↔ Tendsto id (map f l) (𝓝 g) by rw [tendsto_map'_iff]; rfl,
      b.tendsto']
  simp only [tendsto_map'_iff]
  have h := prod_map_map_eq (f₁ := l) (m₁ := f) (f₂ := (cofinite : Filter ι)) (m₂ := id)
  rw [Filter.map_id] at h
  rw [h, eventually_map]
  rfl

lemma continuous_get (i) : Continuous (b.get i) :=
  continuous_iff_continuousAt.mpr fun _ => (b.tendsto.mp tendsto_id).1 i

lemma late_nhds (g : G) :
    ∀ᶠ p in 𝓝 g ×ˢ cofinite, b.get p.2 p.1 ∈ b.std p.2 :=
  (b.tendsto.mp tendsto_id).2

lemma compact_late {S : Set G} (h : IsCompact S) :
    ∀ᶠ i in cofinite, ∀ g ∈ S, b.get i g ∈ b.std i := by
  have hp : ∀ᶠ p in 𝓝ˢ S ×ˢ cofinite, b.get p.2 p.1 ∈ b.std p.2 :=
    h.mem_nhdsSet_prod_of_forall (fun g _ => b.late_nhds g)
  obtain ⟨u,hu,t,ht,hut⟩ := mem_prod_iff.mp hp
  exact mem_of_superset ht fun i hi g hg => hut (a:=(g,i)) ⟨subset_of_mem_nhdsSet hu hg,hi⟩

lemma late (g : G) : ∀ᶠ i in cofinite, b.get i g ∈ b.std i := by
  simpa using b.compact_late (isCompact_singleton (x := g))

lemma continuous_of_late {α : Type*} [TopologicalSpace α] {f : α → G}
    (h : ∀ i, Continuous (fun x => b.get i (f x)))
    (e : ∀ᶠ i in cofinite, ∀ x, b.get i (f x) ∈ b.std i) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x => b.tendsto.mpr
    ⟨fun i => (h i).tendsto x, (tendsto_snd.eventually e).mono fun _ hi => hi _⟩

lemma continuous_send (i) : Continuous (b.send i) := by
  refine b.continuous_of_late (fun j => ?_) ?_
  · by_cases h : j = i
    · subst j; simp only [get_send]; exact continuous_id
    simp only [b.get_send_of_ne h]; exact continuous_const
  exact (eventually_cofinite_ne i).mono fun j h => by simp [b.get_send_of_ne h]

lemma surjective_get (i) : Function.Surjective (b.get i) := fun x => ⟨_, b.get_send i x⟩

lemma embedding_send (i) : IsEmbedding (b.send i) :=
  .of_leftInverse (b.get_send i) (b.continuous_get i) (b.continuous_send i)


def box (W : ∀ i, Set (X i)) : Set G := {g | ∀ i, b.get i g ∈ W i}

lemma mem_box {W : ∀ i, Set (X i)} {g : G} : g ∈ b.box W ↔ ∀ i, b.get i g ∈ W i := .rfl

lemma closed_box {W : ∀ i, Set (X i)} (h : ∀ i, IsClosed (W i)) :
    IsClosed (b.box W) := by
  rw [box, Set.ofPred_forall]
  exact isClosed_iInter fun i => (h i).preimage (b.continuous_get i)

lemma compact_box {W : ∀ i, Set (X i)} (h : ∀ i, IsCompact (W i))
    (e : ∀ᶠ i in cofinite, ∀ x ∈ W i, x ∈ b.std i) : IsCompact (b.box W) := by
  have l (i) : CompactSpace (W i) := isCompact_iff_compactSpace.mp (h i)
  choose f hf using fun x : ∀ i, W i =>
    b.fill (fun i => x i) (e.mono fun i hi => hi _ (x i).property)
  have c : Continuous f := by
    apply b.continuous_of_late
    · simp only [hf]
      exact fun i => continuous_subtype_val.comp (continuous_apply i)
    · exact e.mono fun i hi x => by rw [hf]; exact hi _ (x i).property
  have : b.box W = Set.range f := by
    ext x
    rw [mem_box]
    refine ⟨fun hx => ⟨fun i => ⟨_,hx i⟩, b.ext fun i => hf _ i⟩, ?_⟩
    rintro ⟨y,rfl⟩ i
    rw [hf]
    exact (y i).property
  rw [this]
  exact isCompact_range c

lemma box_mem_nhds {g : G} {W : ∀ i, Set (X i)}
    (h : ∀ i, W i ∈ 𝓝 (b.get i g))
    (e : ∀ᶠ i in cofinite, ∀ x ∈ b.std i, x ∈ W i) :
    b.box W ∈ 𝓝 g := by
  have late : ∀ᶠ p in 𝓝 g ×ˢ cofinite, b.get p.2 p.1 ∈ W p.2 := by
    filter_upwards [b.late_nhds g, tendsto_snd.eventually e] with _ m l using l _ m
  obtain ⟨s,hs,t,ht,hst⟩ := mem_prod_iff.mp late
  have l : ∀ᶠ x in 𝓝 g, ∀ i ∈ tᶜ, b.get i x ∈ W i :=
    (eventually_all_finite (show tᶜ.Finite from ht)).mpr
      (fun i _ => (b.continuous_get i).tendsto g (h i))
  filter_upwards [hs,l] with x hx hx' i
  by_cases hi : i ∈ t
  · exact hst (a := (x,i)) ⟨hx,hi⟩
  exact hx' i hi

lemma open_box {W : ∀ i, Set (X i)}
    (h : ∀ i, IsOpen (W i))
    (e : ∀ᶠ i in cofinite, ∀ x ∈ b.std i, x ∈ W i) :
    IsOpen (b.box W) :=
  isOpen_iff_mem_nhds.mpr fun _ hg => b.box_mem_nhds (fun i => (h i).mem_nhds (hg i)) e

lemma basis_box (g : G) : (𝓝 g).HasBasis
    (fun W => (∀ i, W i ∈ 𝓝 (b.get i g)) ∧ ∀ᶠ i in cofinite, W i = (b.std i : Set (X i))) b.box := by
  classical
  rw [hasBasis_iff]
  intro S
  refine ⟨fun h => ?_, ?_⟩
  · let T := {i | (b.std i : Set (X i)) ∈ 𝓝 (b.get i g)}
    have t : T ∈ cofinite := by
      filter_upwards [b.late g,b.open_std] with i hg hi using hi.mem_nhds hg
    let U := {x | ∀ i ∈ T, b.get i x ∈ b.std i}
    let p (x : G) := fun i => b.get i x
    let L := comap p (𝓝 (p g)) ⊓ 𝓟 U
    have tp : Tendsto p L (𝓝 (p g)) := tendsto_comap.mono_left inf_le_left
    have l : L ≤ 𝓝 g := tendsto_id'.mp <| b.tendsto.mpr
      ⟨tendsto_pi_nhds.mp tp, mem_prod_iff.mpr
        ⟨U,mem_inf_of_right (mem_principal_self _),T,t,fun _ h => h.1 _ h.2⟩⟩
    obtain ⟨V,hv,v⟩ := mem_comap.mp (mem_inf_principal.mp (l h))
    rw [nhds_pi] at hv
    obtain ⟨I,fi,W,w,i⟩ := Filter.mem_pi.mp hv
    let W' (j) := {x | (j ∈ T → x ∈ b.std j) ∧ (j ∈ I → x ∈ W j)}
    refine ⟨W',⟨fun j => ?_, ?_⟩, fun x hx => ?_⟩
    · by_cases hj : j ∈ T
      · filter_upwards [show (b.std j : Set (X j)) ∈ _ from hj, w j]
          with _ a c using ⟨fun _ => a,fun _ => c⟩
      · filter_upwards [w j] with _ c using ⟨fun u => (hj u).elim,fun _ => c⟩
    · filter_upwards [t, (show ∀ᶠ j in cofinite, j ∉ I by simpa using fi)]
        with j a c
      ext
      simp [W',a,c]
    · exact v (show p x ∈ V from i (fun j hj => (hx j).2 hj)) (fun j hj => (hx j).1 hj)
  · rintro ⟨W,⟨w,t⟩,s⟩
    exact mem_of_superset (b.box_mem_nhds w (t.mono fun _ e => by rw [e]; exact fun _ => id)) s

lemma compact_of_closed {S : Set G} (h : IsClosed S)
    (c : ∀ i, IsCompact (closure (b.get i '' S)))
    (e : ∀ᶠ i in cofinite, ∀ x ∈ S, b.get i x ∈ b.std i)
    [∀ i, T2Space (X i)] : IsCompact S := by
  have cp := b.compact_box c (e.mono fun i hi x hx =>
    closure_minimal (Set.image_subset_iff.mpr hi) (b.compact_std i).isClosed hx)
  exact cp.of_isClosed_subset h (fun g hg _ => subset_closure ⟨g,hg,rfl⟩)

end Bank
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Amp.Display -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2

structure Display (R : Type) [CommRing R] [TopologicalSpace R]
    {ι : Type} (S : ι → Type) [∀ i, CommRing (S i)] [∀ i, TopologicalSpace (S i)] where
  get (i : ι) : R →+* S i
  int (i : ι) : Subring (S i)
  ext {x y} : (∀ i, get i x = get i y) → x = y
  fill (x : ∀ i, S i) : (∀ᶠ i in cofinite, x i ∈ int i) → ∃ g, ∀ i, get i g = x i
  tendsto {α : Type} {l : Filter α} {f : α → R} {g : R} : Tendsto f l (𝓝 g) ↔
    (∀ i, Tendsto (fun a => get i (f a)) l (𝓝 (get i g))) ∧
    ∀ᶠ p in l ×ˢ cofinite, get p.2 (f p.1) ∈ int p.2

namespace Display

variable {R : Type} [CommRing R] [TopologicalSpace R]
    {ι : Type} {S : ι → Type} [∀ i, CommRing (S i)] [∀ i, TopologicalSpace (S i)]
    (d : Display R S)

section

variable {U : ∀ i, Subgroup (GL2 (S i))}
  (e : ∀ᶠ i in cofinite, U i = GL.integral (d.int i))
include e

lemma fillG (x : ∀ i, GL2 (S i)) (h : ∀ᶠ i in cofinite, x i ∈ U i) :
    ∃ g, ∀ i, GL2.map (d.get i) g = x i := by
  have p : ∀ᶠ i in cofinite, x i ∈ GL.integral (d.int i) :=
    (h.and e).mono fun i hi => hi.2 ▸ hi.1
  simp only [GL.mem_integral, eventually_and] at p
  obtain ⟨a,ha⟩ := d.fill _ p.1
  obtain ⟨b,hb⟩ := d.fill _ p.2.1
  obtain ⟨c,hc⟩ := d.fill _ p.2.2.1
  obtain ⟨z,hz⟩ := d.fill _ p.2.2.2.1
  obtain ⟨j,hj⟩ := d.fill _ p.2.2.2.2
  have det : (a*z-b*c)*j = 1 :=
    d.ext fun i => by simp [ha, hb, hc, hz, hj, GL.det_invdet]
  exact ⟨⟨a,b,c,z,⟨⟨_,j,det,(mul_comm ..).trans det⟩,rfl⟩⟩,
    fun i => GL2.ext (ha i) (hb i) (hc i) (hz i)⟩

lemma tendstoG [IsTopologicalRing R] [∀ i, IsTopologicalRing (S i)]
    {α : Type} {l : Filter α} {f : α → GL2 R} {g : GL2 R} : Tendsto f l (𝓝 g) ↔
    (∀ i, Tendsto (fun a => GL2.map (d.get i) (f a)) l (𝓝 (GL2.map (d.get i) g))) ∧
    ∀ᶠ p in l ×ˢ cofinite, GL2.map (d.get p.2) (f p.1) ∈ U p.2 := by
  rw [eventually_congr (q := fun p => GL2.map (d.get p.2) (f p.1) ∈ GL.integral (d.int p.2)) ?_]
  · simp only [GL.tendsto, d.tendsto, map_a, map_b, map_c, map_d, GL.invdet_map, forall_and,
      GL.mem_integral, eventually_and]
    exact ⟨fun ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩,⟨g,h⟩,i,j⟩ => ⟨⟨a,c,e,g,i⟩,b,d,f,h,j⟩,
      fun ⟨⟨a,c,e,g,i⟩,b,d,f,h,j⟩ => ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩,⟨g,h⟩,i,j⟩⟩
  · exact (tendsto_snd.eventually e).mono fun _ h => by rw [h]

end

open Multiplicative

variable {U : ∀ i, Subgroup (Multiplicative (S i))}
  (e : ∀ᶠ i in cofinite, U i = AddSubgroup.toSubgroup (d.int i).toAddSubgroup)

abbrev getA (i) := AddMonoidHom.toMultiplicative (d.get i).toAddMonoidHom

lemma extA {x y : Multiplicative R} (h : ∀ i, d.getA i x = d.getA i y) : x = y :=
  d.ext h

include e

lemma fillA (x : ∀ i, Multiplicative (S i)) (h : ∀ᶠ i in cofinite, x i ∈ U i) :
    ∃ g, ∀ i, d.getA i g = x i :=
  d.fill (fun i => toAdd (x i)) ((h.and e).mono fun i hi =>
    show x i ∈ AddSubgroup.toSubgroup _ from hi.2 ▸ hi.1)

lemma tendstoA {α : Type} {l : Filter α} {f : α → Multiplicative R} {g} : Tendsto f l (𝓝 g) ↔
    (∀ i, Tendsto (fun a => d.getA i (f a)) l (𝓝 (d.getA i g))) ∧
    ∀ᶠ p in l ×ˢ cofinite, d.getA p.2 (f p.1) ∈ U p.2 :=
  (d.tendsto (f := fun i => toAdd (f i)) (g := toAdd g)).trans <|
    and_congr Iff.rfl (eventually_congr ((tendsto_snd.eventually e).mono fun _ h => by rw [h]; rfl))

end Display
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Amp.Zone -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Bank

open Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G]
variable {ι : Type} {X : ι → Type} [∀ i, Group (X i)] [∀ i, TopologicalSpace (X i)]
variable (b : Bank G X) {s t : Set ι}

def grid (H : ∀ i, Subgroup (X i)) : Subgroup G where
  carrier := b.box (fun i => H i)
  mul_mem' hx hy i := by rw [map_mul]; exact mul_mem (hx i) (hy i)
  one_mem' i := by rw [map_one]; exact one_mem _
  inv_mem' hx i := by rw [map_inv]; exact inv_mem (hx i)

lemma mem_grid {H : ∀ i, Subgroup (X i)} {x} : x ∈ b.grid H ↔ ∀ i, b.get i x ∈ H i := .rfl


def zone (s : Set ι) : Subgroup G where
  carrier := {x | ∀ i, i ∉ s → b.get i x = 1}
  mul_mem' hx hy i h := by rw [map_mul, hx i h, hy i h, one_mul]
  one_mem' _ _ := map_one _
  inv_mem' hx i h := by rw [map_inv, hx i h, inv_one]


def window (s : Set ι) : Subgroup G where
  carrier := {x | ∀ i, i ∉ s → b.get i x ∈ b.std i}
  mul_mem' hx hy i h := by rw [map_mul]; exact mul_mem (hx i h) (hy i h)
  one_mem' _ _ := by rw [map_one]; exact one_mem _
  inv_mem' hx i h := by rw [map_inv]; exact inv_mem (hx i h)


def patch (s : Set ι) : Subgroup G := b.zone s ⊓ b.grid b.std

abbrev tail (s : Set ι) := b.patch sᶜ

lemma mem_zone {x} : x ∈ b.zone s ↔ ∀ i, i ∉ s → b.get i x = 1 := .rfl
lemma mem_window {x} : x ∈ b.window s ↔ ∀ i, i ∉ s → b.get i x ∈ b.std i := .rfl
lemma mem_patch {x} : x ∈ b.patch s ↔ x ∈ b.zone s ∧ ∀ i, b.get i x ∈ b.std i := .rfl
lemma mem_tail {x} : x ∈ b.tail s ↔
    (∀ i ∈ s, b.get i x = 1) ∧ ∀ i, b.get i x ∈ b.std i := by simp [mem_patch, mem_zone]

lemma zone_mono (h : s ⊆ t) : b.zone s ≤ b.zone t :=
  fun _ hx i hi => hx i (mt (@h _) hi)
lemma window_mono (h : s ⊆ t) : b.window s ≤ b.window t :=
  fun _ hx i hi => hx i (mt (@h _) hi)
lemma patch_mono (h : s ⊆ t) : b.patch s ≤ b.patch t :=
  fun _ hx => ⟨b.zone_mono h hx.1,hx.2⟩

lemma zone_le_window (s) : b.zone s ≤ b.window s :=
  fun _ hx i hi => by rw [hx i hi]; exact one_mem _
lemma patch_le_zone (s) : b.patch s ≤ b.zone s := inf_le_left
lemma patch_le_window (s t) : b.patch s ≤ b.window t := fun _ hx i _ => hx.2 i

lemma commute (h : Disjoint s t) {g k} (hg : g ∈ b.zone s) (hk : k ∈ b.zone t) :
    Commute g k := by
  refine b.ext (fun i => ?_)
  by_cases hi : i ∈ s
  · simp [hk i (Set.disjoint_left.mp h hi)]
  simp [hg i hi]

lemma send_mem {i} (hi : i ∈ s) (x) : b.send i x ∈ b.zone s :=
  fun j hj => b.get_send_of_ne (fun (e : j = i) => hj (e ▸ hi)) x

lemma send_mem_patch {i} (hi : i ∈ s) {x} (hx : x ∈ b.std i) : b.send i x ∈ b.patch s := by
  refine ⟨b.send_mem hi _,fun j => ?_⟩
  by_cases e : j = i
  · subst j; simpa
  simp [b.get_send_of_ne e]

lemma commute_send {i j} (h : i ≠ j) (x y) : Commute (b.send i x) (b.send j y) :=
  b.commute (s := {i}) disjoint_compl_right (b.send_mem (s := {i}) rfl x) (b.send_mem (s := {i}ᶜ) h.symm y)

@[simp] lemma zone_univ : b.zone Set.univ = ⊤ := by ext; simp [mem_zone]
@[simp] lemma window_univ : b.window Set.univ = ⊤ := by ext; simp [mem_window]

@[simp] lemma zone_empty : b.zone ∅ = ⊥ :=
  bot_unique fun _ hx => Subgroup.mem_bot.mpr (b.ext fun i => by simp [hx i (by simp)])
@[simp] lemma patch_empty : b.patch ∅ = ⊥ := by simp [patch]

lemma window_empty : b.window ∅ = b.patch Set.univ := by ext; simp [mem_window, mem_patch]

lemma send_get {i} {g} (h : g ∈ b.zone {i}) : b.send i (b.get i g) = g := by
  refine b.ext fun j => ?_
  by_cases e : j = i
  · subst j; simp
  rw [b.get_send_of_ne e, h j e]

lemma zone_singleton (i) : b.zone {i} = (b.send i).range := by
  ext x
  refine ⟨fun h => ⟨_,b.send_get h⟩, ?_⟩
  rintro ⟨y,rfl⟩; exact b.send_mem (s := {i}) rfl y

lemma patch_singleton (i) : b.patch {i} = (b.std i).map (b.send i) := by
  ext x
  refine ⟨fun h => ⟨_,h.2 i,b.send_get h.1⟩, ?_⟩
  rintro ⟨y,hy,rfl⟩; exact b.send_mem_patch (s := {i}) rfl hy

lemma window_box (s) :
    (b.window s : Set G) = b.box (fun i => {x | i ∉ s → x ∈ b.std i}) := rfl

lemma open_window (h : ∀ i, i ∉ s → IsOpen (b.std i : Set (X i))) :
    IsOpen (b.window s : Set G) := by
  rw [b.window_box]
  refine b.open_box (fun i => ?_) (Eventually.of_forall fun _ _ hx _ => hx)
  by_cases hi : i ∈ s
  · simp [hi]
  simpa [hi] using h i hi

lemma closed_window [∀ i, T2Space (X i)] (s) : IsClosed (b.window s : Set G) := by
  rw [b.window_box]
  refine b.closed_box (fun i => ?_)
  by_cases hi : i ∈ s
  · simp [hi]
  simpa [hi] using (b.compact_std i).isClosed

lemma closed_zone [∀ i, T1Space (X i)] (s) : IsClosed (b.zone s : Set G) := by
  change IsClosed (b.box (fun i => {x | i ∉ s → x = 1}))
  refine b.closed_box fun i => ?_
  by_cases hi : i ∈ s
  · simp [hi]
  simp [hi]

lemma compact_patch (s) : IsCompact (b.patch s : Set G) := by
  have : (b.patch s : Set G) = b.box (fun i => {x | (i ∉ s → x = 1) ∧ x ∈ b.std i}) := by
    ext; simp [mem_patch, mem_zone, mem_box, forall_and]
  rw [this]
  refine b.compact_box (fun i => ?_) (Eventually.of_forall fun _ _ hx => hx.2)
  by_cases hi : i ∈ s
  · simpa [hi] using b.compact_std i
  have heq : {x : X i | (i ∉ s → x = 1) ∧ x ∈ b.std i} = {1} := by
    ext x; simp [hi]; rintro rfl; exact one_mem _
  rw [heq]; exact isCompact_singleton

lemma closedEmbedding_send [∀ i, T1Space (X i)] (i) : IsClosedEmbedding (b.send i) := by
  refine ⟨b.embedding_send i,?_⟩
  have := b.closed_zone {i}
  rw [b.zone_singleton] at this
  exact this

lemma eventually_outside {P : ι → Prop} (h : ∀ᶠ i in cofinite, P i) :
    ∀ᶠ s : Finset ι in atTop, ∀ i ∉ s, P i := by
  have f := eventually_cofinite.mp h
  filter_upwards [eventually_ge_atTop f.toFinset] with s hs i hi
  by_contra hn
  exact hi (hs (f.mem_toFinset.mpr hn))

lemma eventually_open_window :
    ∀ᶠ s : Finset ι in atTop, IsOpen (b.window s : Set G) :=
  (eventually_outside b.open_std).mono fun _ => b.open_window

lemma eventually_window {S : Set G} (h : IsCompact S) :
    ∀ᶠ s : Finset ι in atTop, S ⊆ b.window s :=
  (eventually_outside (b.compact_late h)).mono fun _ hs _ hx i hi => hs i hi _ hx

lemma eventually_tail {S : Set G} (h : S ∈ 𝓝 (1 : G)) :
    ∀ᶠ s : Finset ι in atTop, (b.tail s : Set G) ⊆ S := by
  obtain ⟨W,⟨w,e⟩,u⟩ := (b.basis_box _).mem_iff.mp h
  filter_upwards [eventually_outside e] with s hs g hg
  obtain ⟨a,c⟩ := b.mem_tail.mp hg
  refine u (fun i => ?_)
  by_cases hi : i ∈ s
  · rw [a i hi, ← map_one (b.get i)]
    exact mem_of_mem_nhds (w i)
  rw [hs i hi]; exact c i

end OAI.NumberTheory.RankCircuits.LT.Bank
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Amp.Clip -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Bank

open Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G]
variable {ι : Type} {X : ι → Type} [∀ i, Group (X i)] [∀ i, TopologicalSpace (X i)]
variable (b : Bank G X) {s t : Set ι}

open scoped Classical

private lemma clip_spec (s : Set ι) (g : G) :
    ∃ y, ∀ i, b.get i y = if i ∈ s then b.get i g else 1 :=
  b.fill _ ((b.late g).mono fun i h => by split; exact h; exact one_mem _)

def clip (s : Set ι) : G →* G where
  toFun g := (b.clip_spec s g).choose
  map_one' := b.ext fun i => by rw [(b.clip_spec ..).choose_spec]; simp
  map_mul' x y := b.ext fun i => by
    rw [(b.clip_spec ..).choose_spec, map_mul, map_mul, (b.clip_spec ..).choose_spec,
      (b.clip_spec ..).choose_spec]
    split <;> simp

lemma get_clip (s : Set ι) (i) (g) :
    b.get i (b.clip s g) = if i ∈ s then b.get i g else 1 := (b.clip_spec ..).choose_spec i

lemma get_clip_of_mem {i} (hi : i ∈ s) (g) :
    b.get i (b.clip s g) = b.get i g := by rw [get_clip, ite_eq_left hi]

lemma get_clip_of_notMem {i} (hi : i ∉ s) (g) :
    b.get i (b.clip s g) = 1 := by rw [get_clip, ite_eq_right hi]

lemma clip_mem (s) (g) : b.clip s g ∈ b.zone s := fun _ hi => b.get_clip_of_notMem hi g

lemma clip_of_mem {g} (h : g ∈ b.zone s) : b.clip s g = g :=
  b.ext fun i => by rw [get_clip]; split; rfl; exact (h i ‹_›).symm

lemma clip_of_disjoint (d : Disjoint s t) {g} (h : g ∈ b.zone t) : b.clip s g = 1 := by
  refine b.ext fun i => ?_
  rw [map_one,get_clip]
  split
  · exact h i (Set.disjoint_left.mp d ‹_›)
  · rfl

@[simp] lemma clip_empty (g) : b.clip ∅ g = 1 := b.ext fun _ => by simp [get_clip]
@[simp] lemma clip_univ (g) : b.clip Set.univ g = g := b.ext fun _ => by simp [get_clip]

lemma clip_clip (s t) (g) : b.clip s (b.clip t g) = b.clip (s ∩ t) g :=
  b.ext fun i => by by_cases h : i ∈ s <;> simp [get_clip,h]

lemma clip_union (d : Disjoint s t) (g) :
    b.clip (s ∪ t) g = b.clip s g * b.clip t g := by
  refine b.ext fun i => ?_
  by_cases h : i ∈ s
  · simp [get_clip,h,Set.disjoint_left.mp d h]
  simp [get_clip,h]

lemma clip_singleton (i) (g) : b.clip {i} g = b.send i (b.get i g) := by
  rw [← b.get_clip_of_mem (s := {i}) rfl, b.send_get (b.clip_mem _ _)]

lemma clip_mul_compl (s) (g) : b.clip s g * b.clip sᶜ g = g := by
  rw [← b.clip_union disjoint_compl_right, Set.union_compl_self, clip_univ]

lemma clip_tail {g} (h : g ∈ b.window s) : b.clip sᶜ g ∈ b.tail s := by
  refine ⟨b.clip_mem _ _, fun i => ?_⟩
  rw [get_clip]
  split
  · exact h i ‹_›
  exact one_mem _

lemma clip_patch (s) {g} (h : g ∈ b.patch t) : b.clip s g ∈ b.patch (s ∩ t) := by
  rw [← b.clip_of_mem h.1, clip_clip]
  refine ⟨b.clip_mem _ _, fun i => ?_⟩
  rw [get_clip]
  split
  · exact h.2 i
  exact one_mem _

lemma map_clip_patch (s t) : (b.patch t).map (b.clip s) = b.patch (s ∩ t) := by
  ext x
  constructor
  · rintro ⟨y,h,rfl⟩; exact b.clip_patch s h
  · intro h
    exact ⟨x, b.patch_mono Set.inter_subset_right h,
      b.clip_of_mem (b.zone_mono Set.inter_subset_left h.1)⟩

lemma tendsto_clip {α : Type*} {l : Filter α} {S : α → Set ι}
    {x : α → G} {g : G} (h : ∀ i, ∀ᶠ a in l, i ∈ S a ↔ i ∈ s)
    (t : Tendsto x l (𝓝 g)) : Tendsto (fun a => b.clip (S a) (x a)) l (𝓝 (b.clip s g)) := by
  rw [b.tendsto] at *
  constructor
  · intro i
    rw [get_clip]
    split
    · exact (t.1 i).congr' ((h i).mono fun _ hi => (b.get_clip_of_mem (hi.mpr ‹_›) _).symm)
    · exact tendsto_const_nhds.congr' ((h i).mono fun _ hi =>
        (b.get_clip_of_notMem (mt hi.mp ‹_›) _).symm)
  · filter_upwards [t.2] with p hp
    rw [get_clip]; split; exact hp; exact one_mem _

lemma continuous_clip (s) : Continuous (b.clip s) :=
  continuous_iff_continuousAt.mpr fun _ => b.tendsto_clip
    (S := fun _ => s) (s := s) (fun _ => Eventually.of_forall fun _ => Iff.rfl) tendsto_id

lemma finite_clip (g) :
    Tendsto (fun s : Finset ι => b.clip s g) atTop (𝓝 g) := by
  conv_rhs => rw [← b.clip_univ g]
  exact b.tendsto_clip (fun i => (eventually_ge_atTop ({i} : Finset ι)).mono
    fun _ h => iff_of_true (h (Finset.mem_singleton_self i)) trivial) tendsto_const_nhds

lemma induct {P : G → Prop} (one : P 1)
    (send : ∀ i x, P (b.send i x))
    (mul : ∀ x y, P x → P y → P (x*y))
    (closed : IsClosed {x | P x}) (g : G) : P g := by
  refine closed.mem_of_tendsto (b.finite_clip g) (Eventually.of_forall fun s => ?_)
  change P _
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s h ih =>
    rw [Finset.coe_insert, ← Set.singleton_union, b.clip_union (by simpa), clip_singleton]
    exact mul _ _ (send ..) ih

end OAI.NumberTheory.RankCircuits.LT.Bank
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Amp.Split -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Bank

open Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G]
variable {ι : Type} {X : ι → Type} [∀ i, Group (X i)] [∀ i, TopologicalSpace (X i)]
variable (b : Bank G X) {s t : Set ι}

lemma agree_zone {x y} (hx : x ∈ b.zone s) (hy : y ∈ b.zone s)
    (h : ∀ i ∈ s, b.get i x = b.get i y) : x = y := by
  refine b.ext fun i => ?_
  by_cases hi : i ∈ s
  · exact h i hi
  rw [hx i hi,hy i hi]

lemma clip_smaller (h : s ⊆ t) (x) : b.clip s (b.clip t x) = b.clip s x := by
  rw [clip_clip, Set.inter_eq_left.mpr h]

def localZone (i) : b.zone {i} ≃ₜ* X i where
  toFun g := b.get i g
  invFun x := ⟨b.send i x,b.send_mem (s := {i}) rfl _⟩
  left_inv g := Subtype.ext (b.send_get g.property)
  right_inv := b.get_send i
  map_mul' _ _ := map_mul _ _ _
  continuous_toFun := (b.continuous_get i).comp continuous_subtype_val
  continuous_invFun := (b.continuous_send i).subtype_mk _

variable [ContinuousMul G]

def split (s : Set ι) : G ≃ₜ* (b.zone s × b.zone sᶜ) where
  toFun g := (⟨b.clip s g,b.clip_mem _ _⟩,⟨b.clip sᶜ g,b.clip_mem _ _⟩)
  invFun z := z.1 * (z.2 : G)
  left_inv g := b.clip_mul_compl s g
  right_inv z := by
    rcases z with ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    simp [b.clip_of_mem hx, b.clip_of_mem hy,
      b.clip_of_disjoint disjoint_compl_right hy,
      b.clip_of_disjoint disjoint_compl_left hx]
  map_mul' x y := by ext <;> simp
  continuous_toFun := ((b.continuous_clip s).subtype_mk _).prodMk ((b.continuous_clip sᶜ).subtype_mk _)
  continuous_invFun := by fun_prop

lemma split_symm (s) (z) : (b.split s).symm z = z.1 * (z.2 : G) := rfl

def splitWithin {H A B : Subgroup G} (d : Disjoint s t)
    (hz : H ≤ b.zone (s ∪ t)) (az : A ≤ b.zone s) (bz : B ≤ b.zone t)
    (a : A ≤ H) (c : B ≤ H)
    (ha : ∀ x ∈ H, b.clip s x ∈ A) (hc : ∀ x ∈ H, b.clip t x ∈ B) :
    H ≃ₜ* (A × B) where
  toFun g := (⟨_,ha _ g.property⟩,⟨_,hc _ g.property⟩)
  invFun z := ⟨_,mul_mem (a z.1.property) (c z.2.property)⟩
  left_inv g := Subtype.ext ((b.clip_union d g).symm.trans
    (b.clip_of_mem (hz g.property)))
  right_inv z := by
    rcases z with ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    simp [b.clip_of_mem (az hx), b.clip_of_mem (bz hy),
      b.clip_of_disjoint d (bz hy), b.clip_of_disjoint d.symm (az hx)]
  map_mul' x y := by ext <;> simp
  continuous_toFun := (((b.continuous_clip s).comp continuous_subtype_val).subtype_mk _).prodMk (((b.continuous_clip t).comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := by fun_prop

def splitZone (d : Disjoint s t) : b.zone (s ∪ t) ≃ₜ* (b.zone s × b.zone t) :=
  b.splitWithin d le_rfl le_rfl le_rfl
    (b.zone_mono Set.subset_union_left) (b.zone_mono Set.subset_union_right)
    (fun _ _ => b.clip_mem _ _) (fun _ _ => b.clip_mem _ _)

def splitWindow (s) : b.window s ≃ₜ* (b.zone s × b.tail s) :=
  b.splitWithin disjoint_compl_right (by simp) le_rfl (b.patch_le_zone sᶜ)
    (b.zone_le_window _) (b.patch_le_window _ _)
    (fun _ _ => b.clip_mem _ _) (fun _ => b.clip_tail)

def splitPatch (d : Disjoint s t) : b.patch (s ∪ t) ≃ₜ* (b.patch s × b.patch t) :=
  b.splitWithin d (b.patch_le_zone _) (b.patch_le_zone _) (b.patch_le_zone _)
    (b.patch_mono Set.subset_union_left) (b.patch_mono Set.subset_union_right)
    (fun _ h => b.patch_mono Set.inter_subset_left (b.clip_patch _ h))
    (fun _ h => b.patch_mono Set.inter_subset_left (b.clip_patch _ h))

lemma splitZone_symm (d : Disjoint s t) (z) :
    ((b.splitZone d).symm z : G) = z.1 * (z.2 : G) := rfl

lemma splitWindow_symm (s) (z) :
    ((b.splitWindow s).symm z : G) = z.1 * (z.2 : G) := rfl

lemma splitPatch_symm (d : Disjoint s t) (z) :
    ((b.splitPatch d).symm z : G) = z.1 * (z.2 : G) := rfl

lemma openMap_get (i) : IsOpenMap (b.get i) := by
  have e : (b.get i : G → X i) = b.localZone i ∘ Prod.fst ∘ b.split {i} :=
    funext fun g => (b.get_clip_of_mem (s := {i}) rfl g).symm
  rw [e]
  exact (b.localZone i).toHomeomorph.isOpenMap.comp
    (isOpenMap_fst.comp (b.split _).toHomeomorph.isOpenMap)

end OAI.NumberTheory.RankCircuits.LT.Bank
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Amp.Finite -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Bank

open Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G]
variable {ι : Type} {X : ι → Type} [∀ i, Group (X i)] [∀ i, TopologicalSpace (X i)]
variable (b : Bank G X) {s t : Set ι}

section Batch
variable {α : Type} (f : α → ι) (hf : Function.Injective f)

def read : G →* (∀ a, X (f a)) where
  toFun x a := b.get (f a) x
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

lemma read_apply (x a) : b.read f x a = b.get (f a) x := rfl

lemma continuous_read : Continuous (b.read f) :=
  continuous_pi fun _ => b.continuous_get _

variable (l : Finset α) (x : ∀ a, X (f a))

variable {f}
include hf

def batch : G :=
  l.noncommProd (fun a => b.send (f a) (x a)) (fun _ _ _ _ h => b.commute_send (hf.ne h) _ _)

lemma batch_mem : b.batch hf l x ∈ b.zone (f '' (l : Set α)) :=
  l.noncommProd_induction _ _ (· ∈ b.zone _) (fun _ _ => mul_mem) (one_mem _)
    (fun a ha => b.send_mem (s := f '' (l : Set α)) ⟨a,ha,rfl⟩ _)

lemma batch_insert [DecidableEq α] {a} (ha : a ∉ l) :
    b.batch hf (insert a l) x = b.send (f a) (x a) * b.batch hf l x :=
  Finset.noncommProd_insert_of_notMem _ _ _ _ ha

lemma get_batch {a} (ha : a ∈ l) : b.get (f a) (b.batch hf l x) = x a := by
  classical
  have h : f a ∉ f '' (l.erase a : Set α) := by
    rintro ⟨c,hc,e⟩
    exact (Finset.mem_erase.mp hc).1 (hf e)
  rw [← Finset.insert_erase ha, b.batch_insert _ _ _ (Finset.notMem_erase _ _),
    map_mul, get_send, b.batch_mem hf _ x _ h, mul_one]

lemma batch_clip (g) : b.batch hf l (b.read f g) = b.clip (f '' (l : Set α)) g := by
  refine b.agree_zone (b.batch_mem _ _ _) (b.clip_mem _ _) ?_
  intro i hi
  rw [b.get_clip_of_mem hi]
  obtain ⟨a,ha,rfl⟩ := hi
  rw [b.get_batch _ _ _ ha, b.read_apply]

lemma continuous_batch : Continuous (b.batch hf l) := by
  refine b.continuous_of_late (fun i => ?_) ?_
  · by_cases h : i ∈ f '' (l : Set α)
    · obtain ⟨a,ha,rfl⟩ := h
      simp only [b.get_batch _ _ _ ha]
      exact continuous_apply _
    · simp only [fun x => b.batch_mem hf l x i h]; exact continuous_const
  · have : ∀ᶠ i in cofinite, i ∉ f '' (l : Set α) := by simpa only [eventually_cofinite, not_not, Set.ofPred_mem_eq] using (l.finite_toSet.image f)
    exact this.mono fun i hi x => by rw [b.batch_mem _ _ x i hi]; exact one_mem _

variable [Finite α] {s : Set ι}

def zoneBatch (e : Set.range f = s) : b.zone s ≃ₜ* (∀ a, X (f a)) := by
  letI := Fintype.ofFinite α
  exact {
    toFun := fun g => b.read f g
    invFun := fun x => ⟨b.batch hf Finset.univ x, by simpa [e] using b.batch_mem hf Finset.univ x⟩
    left_inv := fun g => Subtype.ext (by
      dsimp only
      rw [b.batch_clip, Finset.coe_univ, Set.image_univ, e, b.clip_of_mem g.property])
    right_inv := fun x => funext fun _ => b.get_batch hf _ _ (Finset.mem_univ _)
    map_mul' := fun _ _ => map_mul _ _ _
    continuous_toFun := (b.continuous_read f).comp continuous_subtype_val
    continuous_invFun := (b.continuous_batch hf Finset.univ).subtype_mk (fun x => by simpa [e] using b.batch_mem hf Finset.univ x) }

lemma zoneBatch_apply (e : Set.range f = s) (g) : b.zoneBatch hf e g = b.read f g := rfl

lemma surjective_read : Function.Surjective (b.read f) := by
  intro x
  obtain ⟨g,h⟩ := (b.zoneBatch hf rfl).surjective x
  exact ⟨g,h⟩

variable [ContinuousMul G]

lemma openMap_read : IsOpenMap (b.read f) := by
  have e : (b.read f : G → _) = b.zoneBatch hf rfl ∘ Prod.fst ∘ b.split (Set.range f) :=
    funext fun g => funext fun a => (b.get_clip_of_mem (Set.mem_range_self a) _).symm
  rw [e]
  exact (b.zoneBatch hf rfl).toHomeomorph.isOpenMap.comp
    (isOpenMap_fst.comp (b.split _).toHomeomorph.isOpenMap)

lemma proper_read (e : Set.range f = s) :
    IsProperMap (fun g : b.window s => b.read f g) := by
  subst s
  have e : (fun g : b.window (Set.range f) => b.read f g) =
      b.zoneBatch hf rfl ∘ Prod.fst ∘ b.splitWindow (Set.range f) :=
    funext fun g => funext fun a => (b.get_clip_of_mem (Set.mem_range_self a) _).symm
  rw [e]
  have : CompactSpace (b.tail (Set.range f)) :=
    isCompact_iff_compactSpace.mp (b.compact_patch _)
  exact (b.zoneBatch hf rfl).toHomeomorph.isProperMap.comp
    (isProperMap_fst_of_compactSpace.comp (b.splitWindow _).toHomeomorph.isProperMap)

end Batch

lemma clip_noncommProd (s : Finset ι) (g) :
    b.clip s g = s.noncommProd (fun i => b.send i (b.get i g))
      (fun _ _ _ _ h => b.commute_send h _ _) := by
  simpa only [Set.image_id] using! (b.batch_clip Function.injective_id s g).symm

abbrev view (s : Set ι) : G →* (∀ i : s, X i) := b.read Subtype.val

lemma view_apply (s : Set ι) (g i) : b.view s g i = b.get i g := rfl

def zoneView (h : s.Finite) : b.zone s ≃ₜ* (∀ i : s, X i) :=
  letI : Finite s := h
  b.zoneBatch Subtype.val_injective Subtype.range_val

lemma zoneView_apply (h : s.Finite) (g) : b.zoneView h g = b.view s g := rfl

lemma continuous_view (s) : Continuous (b.view s) := b.continuous_read _

lemma surjective_view (h : s.Finite) : Function.Surjective (b.view s) :=
  letI : Finite s := h
  b.surjective_read Subtype.val_injective

variable [ContinuousMul G]

lemma openMap_view (h : s.Finite) : IsOpenMap (b.view s) :=
  letI : Finite s := h
  b.openMap_read Subtype.val_injective

lemma proper_view (h : s.Finite) :
    IsProperMap (fun g : b.window s => b.view s g) :=
  letI : Finite s := h
  b.proper_read Subtype.val_injective Subtype.range_val

end OAI.NumberTheory.RankCircuits.LT.Bank
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Amp.Ledger -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2

variable (K : Type) [Field K] [NumberField K] (r : Row)

def B.spotDisplay : Display (B K r) (fun v : Spot K r => v.F) where
  get v := v.read
  int v := v.int
  ext := B.ext_spot
  fill x _ := B.spot_surjective x
  tendsto := by
    intro α l f g
    rw [B.tendsto_spot]
    simp

def Ade.rowDisplay : Display (Ade K) (B K) where
  get := Ade.get
  int := B.int K
  ext := Ade.ext
  fill x h := ⟨Ade.mk x h, fun r => Ade.mk_apply x h r⟩
  tendsto := Ade.tendsto

def Ade.placeDisplay : Display (Ade K) (fun v : Place K => v.F) where
  get v := v.read
  int v := v.int
  ext := Ade.ext_place
  fill := Ade.mk_place
  tendsto := Ade.tendsto_place

abbrev B.spotG : Bank (GL2 (B K r)) (fun v : Spot K r => GL2 v.F) where
  get v := v.readG
  send v := v.postG
  std v := v.ballG
  compact_std := Spot.ballG_compact
  open_std := by simp
  get_send := Spot.readG_postG
  get_send_of_ne := Spot.readG_postG_of_ne
  ext := B.ext_readG
  fill := (B.spotDisplay K r).fillG (by simp)
  tendsto' := (B.spotDisplay K r).tendstoG (by simp)

namespace Ade

abbrev rowG : Bank (GL2 (Ade K)) (fun r : Row => GL2 (B K r)) where
  get := getG
  send := postG
  std := B.ballG K
  compact_std _ := B.ballG_compact
  open_std := cofinite_row.mpr (Eventually.of_forall fun _ => B.ballG_open)
  get_send _ := getG_postG
  get_send_of_ne := getG_postG_of_ne
  ext := ext_getG
  fill := (rowDisplay K).fillG (cofinite_row.mpr (Eventually.of_forall fun _ => B.ballG_some))
  tendsto' := (rowDisplay K).tendstoG (cofinite_row.mpr (Eventually.of_forall fun _ => B.ballG_some))

abbrev placeG : Bank (GL2 (Ade K)) (fun v : Place K => GL2 v.F) where
  get v := v.readG
  send v := v.postG
  std v := v.ballG
  compact_std := Place.ballG_compact
  open_std := Place.cofinite_iff.mpr <| cofinite_row.mpr
    (Eventually.of_forall fun _ v => v.ballG_open)
  get_send := Place.readG_postG
  get_send_of_ne := Place.readG_postG_of_ne
  ext := ext_readG
  fill := (placeDisplay K).fillG <| Place.cofinite_iff.mpr <| cofinite_row.mpr
    (Eventually.of_forall fun _ v => v.ballG_some)
  tendsto' := (placeDisplay K).tendstoG <| Place.cofinite_iff.mpr <| cofinite_row.mpr
    (Eventually.of_forall fun _ v => v.ballG_some)

variable {K}

lemma lateG (g : GL2 (Ade K)) :
    ∀ᶠ r in cofinite, getG r g ∈ B.ballG K r := (rowG K).late g

lemma late_placeG (g : GL2 (Ade K)) :
    ∀ᶠ v : Place K in cofinite, v.readG g ∈ v.ballG := (placeG K).late g

end Ade
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Amp.AddBank -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
variable {p : Nat.Primes}

open Multiplicative

def Spot.ballA (v : Spot K r) : Subgroup (Multiplicative v.F) :=
  if r = none then ⊥ else AddSubgroup.toSubgroup v.int.toAddSubgroup

def B.ballA (K : Type) [Field K] [NumberField K] (r : Row) :
    Subgroup (Multiplicative (B K r)) :=
  if r = none then ⊥ else AddSubgroup.toSubgroup (int K r).toAddSubgroup

abbrev Place.ballA (v : Place K) := v.spot.ballA



private lemma group_compact {R : Type} [Ring R] [TopologicalSpace R] (s : Subring R)
    (h : IsCompact (s : Set R)) :
    IsCompact (AddSubgroup.toSubgroup s.toAddSubgroup : Set (Multiplicative R)) := h

private lemma group_open {R : Type} [Ring R] [TopologicalSpace R] (s : Subring R)
    (h : IsOpen (s : Set R)) :
    IsOpen (AddSubgroup.toSubgroup s.toAddSubgroup : Set (Multiplicative R)) := h

private lemma group_mem {R : Type} [Ring R] (s : Subring R) (x : R) :
    ofAdd x ∈ AddSubgroup.toSubgroup s.toAddSubgroup ↔ x ∈ s := Iff.rfl

namespace Spot

@[simp] lemma ballA_none (v : Spot K none) : v.ballA = ⊥ := by simp [ballA]

lemma ballA_some (v : Spot K (some p)) :
    v.ballA = AddSubgroup.toSubgroup v.int.toAddSubgroup := by simp [ballA]

lemma ballA_compact (v : Spot K r) : IsCompact (v.ballA : Set (Multiplicative v.F)) := by
  cases r
  · simp
  rw [ballA_some]; exact group_compact _ v.int_compact

lemma ballA_open (v : Spot K (some p)) : IsOpen (v.ballA : Set (Multiplicative v.F)) := by
  rw [ballA_some]; exact group_open _ v.int_open

end Spot

namespace B

@[simp] lemma ballA_none : ballA K none = ⊥ := by simp [ballA]
lemma ballA_some :
    ballA K (some p) = AddSubgroup.toSubgroup (int K (some p)).toAddSubgroup := by simp [ballA]

lemma ballA_compact : IsCompact (ballA K r : Set (Multiplicative (B K r))) := by
  cases r
  · simp
  rw [ballA_some]; exact group_compact _ int_compact

lemma ballA_open : IsOpen (ballA K (some p) : Set (Multiplicative (B K (some p)))) := by
  rw [ballA_some]; exact group_open _ int_open

abbrev spotA (K : Type) [Field K] [NumberField K] (r : Row) :
    Bank (Multiplicative (B K r)) (fun v : Spot K r => Multiplicative v.F) where
  get v := AddMonoidHom.toMultiplicative v.read.toAddMonoidHom
  send v := AddMonoidHom.toMultiplicative v.send.toAddMonoidHom
  std v := v.ballA
  compact_std := Spot.ballA_compact
  open_std := by simp
  get_send v x := v.read_send (toAdd x)
  get_send_of_ne h x := Spot.read_send_of_ne h (toAdd x)
  ext := (spotDisplay K r).extA
  fill := (spotDisplay K r).fillA (by simp)
  tendsto' := (spotDisplay K r).tendstoA (by simp)

lemma ballA_iff {x : B K r} :
    ofAdd x ∈ ballA K r ↔ ∀ v : Spot K r, ofAdd (v.read x) ∈ v.ballA := by
  cases r
  · simp only [ballA_none, Spot.ballA_none, Subgroup.mem_bot, ofAdd_eq_one]
    exact ⟨by rintro rfl; simp, fun h => ext_spot (by simp [h])⟩
  simp only [ballA_some, Spot.ballA_some, group_mem]; exact int_iff

lemma ballA_late : ∀ᶠ r in cofinite, ballA K r =
    AddSubgroup.toSubgroup (int K r).toAddSubgroup :=
  cofinite_row.mpr (Eventually.of_forall fun _ => ballA_some)

end B

lemma Place.ballA_late : ∀ᶠ v : Place K in cofinite, v.ballA =
    AddSubgroup.toSubgroup v.int.toAddSubgroup :=
  Place.cofinite_iff.mpr (cofinite_row.mpr (Eventually.of_forall fun _ v => v.ballA_some))

namespace Ade

variable (K)

abbrev rowA : Bank (Multiplicative (Ade K)) (fun r => Multiplicative (B K r)) where
  get r := AddMonoidHom.toMultiplicative (get r).toAddMonoidHom
  send r := AddMonoidHom.toMultiplicative (send r).toAddMonoidHom
  std := B.ballA K
  compact_std _ := B.ballA_compact
  open_std := cofinite_row.mpr (Eventually.of_forall fun _ => B.ballA_open)
  get_send _ x := send_apply (toAdd x)
  get_send_of_ne h x := send_apply_of_ne h (toAdd x)
  ext := (rowDisplay K).extA
  fill := (rowDisplay K).fillA B.ballA_late
  tendsto' := (rowDisplay K).tendstoA B.ballA_late

abbrev placeA : Bank (Multiplicative (Ade K)) (fun v : Place K => Multiplicative v.F) where
  get v := AddMonoidHom.toMultiplicative v.read.toAddMonoidHom
  send v := AddMonoidHom.toMultiplicative v.send.toAddMonoidHom
  std v := v.ballA
  compact_std v := v.spot.ballA_compact
  open_std := Place.cofinite_iff.mpr (cofinite_row.mpr
    (Eventually.of_forall fun _ v => v.ballA_open))
  get_send v x := v.read_send (toAdd x)
  get_send_of_ne h x := Place.read_send_of_ne h (toAdd x)
  ext := (placeDisplay K).extA
  fill := (placeDisplay K).fillA Place.ballA_late
  tendsto' := (placeDisplay K).tendstoA Place.ballA_late

end Ade
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Amp.UnitBank -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
variable {p : Nat.Primes}

def Spot.ballU (v : Spot K r) : Subgroup v.Fˣ :=
  if r = none then ⊥ else v.intU

def B.ballU (K : Type) [Field K] [NumberField K] (r : Row) : Subgroup (B K r)ˣ :=
  if r = none then ⊥ else intU K r

abbrev Place.ballU (v : Place K) := v.spot.ballU

namespace Spot

@[simp] lemma ballU_none (v : Spot K none) : v.ballU = ⊥ := by simp [ballU]
lemma ballU_some (v : Spot K (some p)) : v.ballU = v.intU := by simp [ballU]

lemma ballU_compact (v : Spot K r) : IsCompact (v.ballU : Set v.Fˣ) := by
  cases r
  · simp
  rw [ballU_some]; exact v.intU_compact

lemma ballU_open (v : Spot K (some p)) : IsOpen (v.ballU : Set v.Fˣ) := by
  rw [ballU_some]; exact v.intU_open

end Spot

namespace B

@[simp] lemma ballU_none : ballU K none = ⊥ := by simp [ballU]
lemma ballU_some : ballU K (some p) = intU K (some p) := by simp [ballU]

lemma ballU_compact : IsCompact (ballU K r : Set (B K r)ˣ) := by
  cases r
  · simp
  rw [ballU_some]; exact intU_compact

lemma ballU_open : IsOpen (ballU K (some p) : Set (B K (some p))ˣ) := by
  rw [ballU_some]; exact intU_open

abbrev spotU (K : Type) [Field K] [NumberField K] (r : Row) :
    Bank (B K r)ˣ (fun v : Spot K r => v.Fˣ) where
  get v := v.readU
  send v := v.postU
  std v := v.ballU
  compact_std := Spot.ballU_compact
  open_std := by simp
  get_send v x := Units.ext (v.read_post x.val)
  get_send_of_ne h x := Units.ext (Spot.read_post_of_ne h x.val)
  ext h := Units.ext (ext_spot fun v => congrArg Units.val (h v))
  fill x _ := mkU x
  tendsto' := by
    intro α l f g
    rw [tendstoU]; simp

lemma ballU_iff {x : (B K r)ˣ} :
    x ∈ ballU K r ↔ ∀ v : Spot K r, v.readU x ∈ v.ballU := by
  cases r
  · simp only [ballU_none, Spot.ballU_none, Subgroup.mem_bot]
    exact ⟨by rintro rfl; simp, fun h => (spotU K none).ext fun v => by rw [map_one]; exact h v⟩
  simp only [ballU_some, Spot.ballU_some, intU_iff]

lemma ballU_late : ∀ᶠ r in cofinite, ballU K r = intU K r :=
  cofinite_row.mpr (Eventually.of_forall fun _ => ballU_some)

end B

lemma Place.ballU_late : ∀ᶠ v : Place K in cofinite, v.ballU = v.intU :=
  Place.cofinite_iff.mpr (cofinite_row.mpr (Eventually.of_forall fun _ v => v.ballU_some))

namespace Ade
variable (K)

abbrev rowU : Bank (Ade K)ˣ (fun r => (B K r)ˣ) where
  get := getU
  send := postU
  std := B.ballU K
  compact_std _ := B.ballU_compact
  open_std := cofinite_row.mpr (Eventually.of_forall fun _ => B.ballU_open)
  get_send _ x := Units.ext (post_apply x.val)
  get_send_of_ne h x := Units.ext (post_apply_of_ne h x.val)
  ext := extU
  fill x h := mkU x ((h.and B.ballU_late).mono fun _ p => p.2 ▸ p.1)
  tendsto' := tendstoU.trans <| and_congr Iff.rfl <| eventually_congr <|
    (tendsto_snd.eventually B.ballU_late).mono fun _ h => by rw [h]

abbrev placeU : Bank (Ade K)ˣ (fun v : Place K => v.Fˣ) where
  get v := v.readU
  send v := v.postU
  std v := v.ballU
  compact_std v := v.spot.ballU_compact
  open_std := Place.cofinite_iff.mpr (cofinite_row.mpr
    (Eventually.of_forall fun _ v => v.ballU_open))
  get_send v x := Units.ext (v.read_post x.val)
  get_send_of_ne h x := Units.ext (Place.read_post_of_ne h x.val)
  ext := extU_place
  fill x h := mkU_place x ((h.and Place.ballU_late).mono fun _ p => p.2 ▸ p.1)
  tendsto' := tendstoU_place.trans <| and_congr Iff.rfl <| eventually_congr <|
    (tendsto_snd.eventually Place.ballU_late).mono fun _ h => by rw [h]

end Ade
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Amp.Net -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Amp

open Filter Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {α : Type*} {l : Filter α}

lemma tendsto_eval (A : Amp X) {f : α → X → ℂ} {g : X → ℂ}
    (hf : ∀ a, Continuous (f a)) (hg : Continuous g)
    (t : ∀ x, Tendsto (fun z => f z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 (g x))) :
    Tendsto (fun a => A (f a)) l (𝓝 (A g)) := by
  obtain ⟨c,s,k,h⟩ := A.bounded
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  let d := ε / (c+1)
  have c1 : 0 < c+1 := add_pos_of_nonneg_of_pos h.nonneg zero_lt_one
  have hd : 0 < d := div_pos e c1
  have hcd : c*d < ε :=
    (mul_lt_mul_of_pos_right (show c < c+1 by linarith) hd).trans_eq
      (mul_div_cancel₀ _ c1.ne')
  have hs : ∀ᶠ z in 𝓝ˢ s ×ˢ l, dist (f z.2 z.1) (g z.1) < d := by
    refine k.mem_nhdsSet_prod_of_forall (fun x _ => ?_)
    exact (((t x).comp (tendsto_snd.prodMk tendsto_fst)).dist ((hg.tendsto x).comp tendsto_fst)).eventually
      (gt_mem_nhds (by simpa))
  obtain ⟨_,u,_,v,p⟩ := mem_prod_iff.mp hs
  filter_upwards [v] with a ha
  refine (h.dist (hf a) hg hd.le ?_).trans_lt hcd
  exact fun x hx => le_of_lt (p (a := (x,a)) ⟨subset_of_mem_nhdsSet u hx,ha⟩)

def Converges (l : Filter α) (u : α → Amp X) (A : Amp X) :=
  ∀ (f : X → ℂ), Continuous f → Tendsto (fun a => u a f) l (𝓝 (A f))

variable {u : α → Amp X} {A B : Amp X}

lemma Converges.unique [l.NeBot] (h : Converges l u A) (g : Converges l u B) : A = B :=
  ext fun f hf => tendsto_nhds_unique (h f hf) (g f hf)

lemma Converges.congr {v : α → Amp X} (h : Converges l u A) (e : u =ᶠ[l] v) :
    Converges l v A :=
  fun f hf => (h f hf).congr' (e.mono fun _ eq => by rw [eq])

lemma converges_const (A : Amp X) : Converges l (fun _ => A) A :=
  fun _ _ => tendsto_const_nhds

lemma Converges.push {p : X → Y} (h : Converges l u A) (c : Continuous p) :
    Converges l (fun a => (u a).push p) (A.push p) := by
  intro f hf
  simp only [push_apply _ c hf]
  exact h _ (hf.comp c)

lemma converges_push (A : Amp X) {p : α → X → Y} {q : X → Y}
    (hp : ∀ a, Continuous (p a)) (hq : Continuous q)
    (t : ∀ x, Tendsto (fun z => p z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 (q x))) :
    Converges l (fun a => A.push (p a)) (A.push q) := by
  intro f hf
  simp only [push_apply _ (hp _) hf, push_apply _ hq hf]
  exact A.tendsto_eval (fun a => hf.comp (hp a)) (hf.comp hq)
    (fun x => (hf.tendsto _).comp (t x))

lemma Converges.within [l.NeBot] {s : Set X} (h : Converges l u A)
    (e : ∀ᶠ a in l, (u a).Within s) : A.Within s :=
  fun _ _ hf hg eq => tendsto_nhds_unique_of_eventuallyEq (h _ hf) (h _ hg)
    (e.mono fun _ ha => ha hf hg eq)

variable [Group X] [IsTopologicalGroup X]

lemma Converges.mul_right (h : Converges l u A) (D : Amp X) :
    Converges l (fun a => u a * D) (A * D) := by
  intro f hf
  simp only [mul_apply _ _ hf]
  exact h _ (D.continuous (hf.comp continuous_mul))

lemma Converges.mul_left (h : Converges l u A) (D : Amp X) :
    Converges l (fun a => D * u a) (D * A) := by
  intro f hf
  simp only [mul_apply _ _ hf]
  simp_rw [D.swap _ (F := fun x y => f (x*y)) (by fun_prop)]
  exact h _ (D.continuous (hf.comp (continuous_snd.mul continuous_fst)))

lemma Converges.commute [l.NeBot] (h : Converges l u A) (e : ∀ᶠ a in l, Commute (u a) B) :
    Commute A B :=
  ((h.mul_right B).congr (v := fun a => B * u a) e).unique (h.mul_left B)

end OAI.NumberTheory.RankCircuits.LT.Amp
end
end
end

