import Conjectures.Bsd.LfunctionRational.Part08
import Conjectures.Bsd.LfunctionRational.Part91
import Conjectures.Bsd.LfunctionRational.Part92
import Conjectures.Bsd.LfunctionRational.Part93
import Conjectures.Bsd.LfunctionRational.Part94
import Conjectures.Bsd.LfunctionRational.Part97
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.Pad.Couple -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Pad

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    {s : Finset Nat.Primes}

namespace Tandem
open Bin

variable {t : Flight K L} {C : Carpet K s} {D : Carpet L s}
    (P : Tandem t C D)

def mask (z : C.grid × D.grid × D.grid) : D.grid × D.grid :=
  (P.up.col z.2.2 z.2.1, P.up.col z.2.2 (P.up.col (P.stitch z.1) (P.spin z.2.1)))

lemma continuous_mask : Continuous P.mask := by
  have h1 : Continuous (fun z : C.grid × D.grid × D.grid => P.up.col z.2.2 z.2.1) := by
    rw [continuous_induced_rng]
    simp only [Function.comp_def, Surface.col, AddSubgroup.coe_add, Carpet.Clip.val_times]
    fun_prop
  have h3 : Continuous (fun z : C.grid × D.grid × D.grid => P.up.col z.2.2 (P.up.col (P.stitch z.1) (P.spin z.2.1))) := by
    have hst := P.continuous_stitch
    have hsp := P.continuous_spin
    rw [continuous_induced_rng]
    simp only [Function.comp_def, Surface.col, AddSubgroup.coe_add, Carpet.Clip.val_times]
    fun_prop
  exact h1.prodMk h3

def derivative (z : C.grid × D.grid × D.grid) : D.grid × D.grid :=
  (z.2.2 + z.2.1, z.2.2 + (P.stitch z.1 + P.spin z.2.1))

lemma tilt_mask : Tilt (pitch s) P.mask P.derivative := by
  unfold mask derivative
  refine Tilt.pair (P.up.tilt_col ?_ ?_) (P.up.tilt_col ?_ (P.up.tilt_col ?_ ?_))
  · exact .of_add (fun _ _ => rfl)
  · exact .of_add (fun _ _ => rfl)
  · exact .of_add (fun _ _ => rfl)
  · exact .of_add (fun _ _ => P.stitch_add ..)
  · exact .of_add (fun _ _ => P.spin_add ..)

lemma derivative_surjective : Function.Surjective P.derivative := by
  rintro ⟨a,b⟩
  obtain ⟨x,y,h⟩ := P.cover (b-a)
  refine ⟨(x,y,a-y), ?_⟩
  simp only [derivative, sub_add_cancel, Prod.mk.injEq]
  refine ⟨trivial, ?_⟩
  rw [show (a-y)+(P.stitch x + P.spin y) = (P.stitch x + (P.spin y-y)) + a by abel,
      h, sub_add_cancel]

lemma cast_mask (z : C.grid × D.grid × D.grid) :
    t.castUp ((P.up.aim (P.mask z).1)⁻¹ * P.up.aim (P.mask z).2) =
      t.castDown (P.down.aim (P.round z.1)) := by
  simp only [mask, Surface.aim_col]
  rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left,t.castUp_mul,map_inv,
    P.aim_spin,mul_inv_cancel_right,P.cast]

lemma χ_mask (z : C.grid × D.grid × D.grid) :
    P.up.χ (P.mask z).1 * star (P.up.χ (P.mask z).2) =
      star (P.down.χ (P.round z.1)) := by
  have e : P.up.χ (P.mask z).2 = P.up.χ (P.mask z).1 * P.down.χ (P.round z.1) := by
    simp only [mask,Surface.χ_col,P.χ_spin,P.χ_stitch,P.χ_round]
    rw [mul_assoc,mul_comm (P.down.χ z.1)]
  rw [e, star_mul', ← mul_assoc, Surface.χ_unit, one_mul]

theorem matches_pair : t.Matches P.up.W P.down.W := by
  refine Flight.Matches.iff.mpr fun f hf => ?_
  have hup : Continuous (fun g => f (t.castUp g)) := hf.comp t.continuous_castUp
  have hdn : Continuous (fun g => f (t.castDown g)) := hf.comp t.continuous_castDown
  have hpair : Continuous (fun z : D.grid × D.grid => P.up.χ z.1 * (star (P.up.χ z.2) * f (t.castUp ((P.up.aim z.1)⁻¹ * P.up.aim z.2)))) :=
    (P.up.continuous_χ.comp continuous_fst).mul ((P.up.continuous_χ.comp continuous_snd).star.mul
      (hup.comp ((P.up.continuous_aim.comp continuous_fst).inv.mul (P.up.continuous_aim.comp continuous_snd))))
  have hdn2 : Continuous (fun x : C.grid => star (P.down.χ x) * f (t.castDown (P.down.aim x))) :=
    P.down.continuous_χ.star.mul (hdn.comp P.down.continuous_aim)
  have hflat : Continuous (fun z : C.grid × D.grid × D.grid => star (P.down.χ (P.round z.1)) * f (t.castDown (P.down.aim (P.round z.1)))) :=
    (P.down.continuous_χ.comp (P.continuous_round.comp continuous_fst)).star.mul
      (hdn.comp (P.down.continuous_aim.comp (P.continuous_round.comp continuous_fst)))
  rw [Surface.pair _ hup, Surface.eval _ hdn,
    ← P.tilt_mask.eval (D.contract.prod D.contract) P.continuous_mask P.derivative_surjective hpair,
    ← P.tilt_round.eval C.contract P.continuous_round (fun x => ⟨x,rfl⟩) hdn2]
  simp only [← mul_assoc, P.cast_mask, P.χ_mask]
  rw [flat_pair hflat]
  simp_rw [flat_const]

end Tandem

end Pad

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.Pad.Pin -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Pad

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    {s : Finset Nat.Primes}

namespace Surface
open GL2 Amp

variable {C : Carpet K s} (S : Surface C) {f : GL2 (Ade K) → ℂ}

open scoped Matrix

def curl (b : Bin K s) (hb : b ∈ C.weft) : C.grid :=
  ⟨!![0,b;0,0], (C.mem_grid _).mpr fun i j => by
    fin_cases i <;> fin_cases j <;> simp [Carpet.cell, hb]⟩

lemma chart_curl (b : Bin K s) (hb : b ∈ C.weft) :
    S.chart (curl b hb) = upper ((S.u⁻¹).val * b) := by
  apply GL2.ext <;> simp [chart_entries,curl]

lemma eigen_upper (b : Bin K s) (hb : b ∈ C.weft) :
    point (upper (Bin.send ((S.u⁻¹).val * b))) * S.W =
      Bin.ψ ((S.u⁻¹).val * b) • S.W := by
  have h := S.eigen (curl b hb)
  rw [aim,χ_chart,chart_curl,Bin.postG_upper,upper_b] at h
  exact h

lemma eigen_diag (t : (Bin K s)ˣ) (ht : (S.u⁻¹).val * (t.val - 1) ∈ C.warp) :
    point (Bin.postG (diagA t)) * S.W = S.W := by
  let x : C.grid := ⟨!![(S.u⁻¹).val * (t.val - 1), 0;0,0],
    (C.mem_grid _).mpr fun i j => by fin_cases i <;> fin_cases j <;> simp [Carpet.cell, ht]⟩
  have e : S.chart x = diagA t := by
    apply GL2.ext <;> simp [chart_entries,x]
  have h := S.eigen x
  rw [aim,χ_chart,e,diagA_b,AddChar.map_zero_eq_one,one_smul] at h
  exact h

lemma pad : Pad (s : Set Nat.Primes)ᶜ S.W where
  idem := S.idem
  selfadj := S.selfadj
  rooted := S.rooted
  level := S.level
  pin := by
    intro f hf he t ht
    refine or_iff_not_imp_left.mpr fun hne => ?_
    rw [← Bin.postG_read ht, map_diagA]
    refine S.eigen_diag _ ((C.dual _).mpr fun b hb => ?_)
    have e := congrArg (fun A : Amp (GL2 (Ade K)) => A (fun g => f (diagA t * g)))
      (S.eigen_upper b hb)
    rw [point_mul_apply _ _ (by fun_prop), Amp.smul_apply] at e
    have through (z : Bin K s) (g : GL2 (Ade K)) :
        f (diagA t * (upper (Bin.send z) * g)) =
          Bin.ψ (Bin.read s t.val * z) * f (diagA t * g) := by
      rw [← mul_assoc, diagA_mul_upper, mul_assoc, he, Bin.mul_send, Bin.ψ_def]
    simp_rw [through] at e
    rw [eval_left _ _ (by fun_prop)] at e
    have hψ := mul_right_cancel₀ hne e
    change Bin.ψ ((S.u⁻¹).val * (Bin.read s t.val - 1) * b) = 1
    rw [mul_comm (S.u⁻¹).val, mul_assoc, sub_mul, one_mul, AddChar.map_sub_eq_div, hψ]
    exact div_self (Bin.ψ.val_isUnit _).ne_zero

end Surface

end Pad

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.Pad.Limit -/
section
section
noncomputable section


namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Pad

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    {s : Finset Nat.Primes}

namespace Surface
open GL2 Amp

variable {C : Carpet K s} (S : Surface C) {f : GL2 (Ade K) → ℂ}

def head (x : C.grid) : C.grid := curl _ (C.entry x 0 1)

lemma continuous_head : Continuous (head (C := C)) := by
  rw [continuous_induced_rng]
  simp only [Function.comp_def, head, curl]
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp
  all_goals try exact continuous_const
  exact continuous_subtype_val.matrix_elem _ _

lemma head_add (x y : C.grid) : head (x+y) = head x + head y := by
  apply Subtype.ext
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [head,curl]

lemma clear (x : C.grid) : (x - head x).val 0 1 = 0 := by
  simp [head,curl]

lemma eval_whit (hf : Continuous f)
    (he : ∀ z g, f (upper z * g) = Ade.ψ z * f g) :
    S.W f = flat C.grid (fun x => f (S.aim (x - head x))) := by
  have ht : Tilt (pitch s) (fun x => S.col (head x) (x - head x)) (fun x => x) :=
    (S.tilt_col (.of_add head_add)
      (.of_add (F := fun x => x - head x) (by
        intro x y; rw [head_add]; abel))).change_linear fun x => by abel
  have hc1 : Continuous (fun x : C.grid => S.col (head x) (x - head x)) := by
    have hh := continuous_head (C := C)
    rw [continuous_induced_rng]
    simp only [Function.comp_def, Surface.col, AddSubgroup.coe_add, AddSubgroup.coe_sub, Carpet.Clip.val_times]
    fun_prop
  have hc2 : Continuous (fun x : C.grid => star (S.χ x) * f (S.aim x)) :=
    S.continuous_χ.star.mul (hf.comp S.continuous_aim)
  rw [eval _ hf, ← ht.eval C.contract hc1 (fun y => ⟨y,rfl⟩) hc2]
  refine flat_congr fun x => ?_
  have hχ : S.χ (x - head x) = 1 := by simp [χ,clear]
  rw [aim_col,χ_col,hχ,mul_one]
  have e (g) : f (S.aim (head x) * g) = S.χ (head x) * f g := by
    rw [aim, χ_chart, head, S.chart_curl _ (C.entry x 0 1), Bin.postG_upper, he, upper_b, Bin.ψ_def]
  rw [e, ← mul_assoc, mul_comm (star _), χ_unit, one_mul]

variable (seq : ℕ → Surface C)
    (ht : Tendsto (fun n => (seq n).u.val) atTop (𝓝 0))

include ht

lemma tail_tends (x : C.grid) :
    Tendsto (fun z => (seq z.1).chart (z.2 - head z.2)) (atTop ×ˢ 𝓝 x) (𝓝 1) := by
  have hc : Continuous (fun x : C.grid => (x - head x).val) :=
    continuous_subtype_val.comp (continuous_id'.sub continuous_head)
  have ha : Tendsto (fun z => (seq z.1).u.val) (atTop ×ˢ 𝓝 x) (𝓝 0) :=
    ht.comp tendsto_fst
  have hb (i j) : Tendsto (fun z : ℕ × C.grid => (z.2 - head z.2).val i j) (atTop ×ˢ 𝓝 x)
      (𝓝 ((x - head x).val i j)) :=
    ((hc.matrix_elem i j).tendsto x).comp tendsto_snd
  rw [openEmbedding_mat.isInducing.tendsto_nhds_iff]
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Function.comp_apply, Fin.zero_eta, Fin.isValue, Fin.mk_one,
      mat_00, mat_01, mat_10, mat_11, one_a, one_b, one_c, one_d, chart_entries]
  · simpa using (ha.mul (hb 0 0)).const_add 1
  · simp [clear]
  · simpa using (ha.pow 3).mul (hb 1 0)
  · simpa using (ha.mul (hb 1 1)).const_add 1

lemma pads : Pads (s : Set Nat.Primes)ᶜ (fun n => (seq n).W) where
  pad n := (seq n).pad
  limit := by
    intro f hf he
    simp only [eval_whit _ hf he]
    rw [← flat_const (X := C.grid) (f 1)]
    refine flat_tendsto (fun n => hf.comp ((seq n).continuous_aim.comp (continuous_id.sub continuous_head))) continuous_const fun x => ?_
    apply (hf.tendsto _).comp
    have h := (Bin.continuous_postG.tendsto _).comp (tail_tends seq ht x)
    rw [map_one] at h
    exact h

end Surface

end Pad

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.Pad.Law -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Pad

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    {s : Finset Nat.Primes}

lemma tandems {t : Flight K L} (r : Rod t) (C : Carpet K s) :
    ∃ seq : ℕ → Tandem t C (r.lift C),
      Tendsto (fun n => (seq n).down.u.val) atTop (𝓝 0) ∧
      Tendsto (fun n => (seq n).up.u.val) atTop (𝓝 0) := by
  have ht := tendsto_pitch K s
  have hm := ((Bin.continuous_map s t.i).tendsto _).comp ht
  rw [map_zero] at hm
  have hr := ht.const_mul (Bin.diag s (t.N r.e))
  rw [mul_zero] at hr
  have h : ∀ᶠ n : ℕ in atTop, ∃ P : Tandem t C (r.lift C),
      P.down.u.val = (pitch s : Bin K s)^n := by
    filter_upwards [ht.eventually (eventually_surface C),
      hm.eventually (eventually_surface (r.lift C)),
      hr.eventually C.eventually_clip] with n hd hu hc
    have un := (pitch_unit K s).pow n
    obtain ⟨d,hd⟩ := hd un
    obtain ⟨u,hu⟩ := hu (un.map (Bin.map s t.i))
    exact ⟨⟨r,d,u,r.links_warp C,r.links_weft C,by rw [hd,hu,Function.comp_apply],by rwa [hd]⟩,hd⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  choose P hP using fun n => hN (n+N) (Nat.le_add_left _ _)
  refine ⟨P,?_,?_⟩
  · simp_rw [hP]
    exact ht.comp (tendsto_add_atTop_nat N)
  · simp_rw [← Tandem.scale,hP]
    exact hm.comp (tendsto_add_atTop_nat N)

end Pad

theorem padLaw : PadLaw where
  paired := by
    intro K L _ _ _ _ t hg S hs
    have hf : Sᶜ.Finite := hs
    let s := hf.toFinset
    rw [show S = (s : Set Nat.Primes)ᶜ from by rw [show (s : Set _) = Sᶜ from hf.coe_toFinset,
      compl_compl]]
    obtain ⟨C⟩ := Pad.carpet_exists K s
    obtain ⟨r⟩ := Pad.rod_exists t hg
    obtain ⟨seq,hd,hu⟩ := Pad.tandems r C
    exact ⟨_,_,Pad.Surface.pads (fun n => (seq n).up) hu,
      Pad.Surface.pads (fun n => (seq n).down) hd,
      fun n => (seq n).matches_pair, fun n => (seq n).stable⟩

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.Flap -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Spot
open GL2 Amp

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
    (v : Spot K (some p))

lemma iw_diagonal {x} (hx : x ∈ v.iw) : ‖x.a‖ = 1 ∧ ‖x.d‖ = 1 := by
  obtain ⟨ha,hb,_,hd,ht⟩ := mem_ballG.mp hx.1
  have l := IsUltrametricDist.norm_add_le_max (x.a*x.d) (-(x.b*x.c))
  rw [← sub_eq_add_neg, ← val_det, ht, le_max_iff, norm_neg, norm_mul, norm_mul] at l
  have ad := l.resolve_right ((lt_of_le_of_lt
    (mul_le_of_le_one_left (norm_nonneg _) hb) hx.2).not_ge)
  exact ⟨ha.antisymm (ad.trans (mul_le_of_le_one_right (norm_nonneg _) hd)),
         hd.antisymm (ad.trans (mul_le_of_le_one_left (norm_nonneg _) ha))⟩

def flap (r : ℝ) : Subgroup (GL2 v.F) where
  carrier := {x | x ∈ v.iw ∧ ‖x.b‖ ≤ max r 0}
  one_mem' := ⟨v.iw.one_mem, by simp⟩
  mul_mem' := by
    rintro x y ⟨hx,bx⟩ ⟨hy,by'⟩
    refine ⟨v.iw.mul_mem hx hy, ?_⟩
    rw [mul_b]
    apply (IsUltrametricDist.norm_add_le_max ..).trans
    rw [norm_mul, norm_mul, (v.iw_diagonal hx).1, (v.iw_diagonal hy).2, one_mul, mul_one]
    exact max_le by' bx
  inv_mem' := by
    rintro x ⟨hx,bx⟩
    exact ⟨v.iw.inv_mem hx, by simpa [inv_b, (mem_ballG.mp hx.1).2.2.2.2] using bx⟩

lemma mem_flap {x} {r} : x ∈ v.flap r ↔ x ∈ v.iw ∧ ‖x.b‖ ≤ max r 0 := Iff.rfl

lemma flap_compact (r : ℝ) : IsCompact (v.flap r : Set (GL2 v.F)) :=
  v.iw_compact.inter_right (isClosed_le
    GL2.continuous_b.norm (continuous_const (y := max r 0)))

lemma flap_mono : Monotone v.flap := fun _ _ h _ hx =>
  ⟨hx.1,hx.2.trans (max_le_max h le_rfl)⟩

lemma flap_one : v.flap 1 = v.iw := by
  ext x
  rw [mem_flap,max_eq_left zero_le_one]
  exact ⟨fun hx => hx.1, fun hx => ⟨hx,(mem_ballG.mp hx.1).2.1⟩⟩

lemma flap_zero {x} : x ∈ v.flap 0 ↔ x ∈ v.iw ∧ x.b = 0 := by simp [mem_flap]

lemma flap_clear {r : ℝ} (r0 : 0 ≤ r) {x} (hx : x ∈ v.flap r) :
    ∃ b : v.F, ‖b‖ ≤ r ∧ ∃ y ∈ v.flap 0, x = upper b * y := by
  let b := x.b / x.d
  have hd := (v.iw_diagonal hx.1).2
  have nb : ‖b‖ = ‖x.b‖ := by simp [b,hd]
  have bi : upper b ∈ v.iw := v.upper_mem_iw.mpr
    (nb.le.trans (mem_ballG.mp hx.1.1).2.1)
  refine ⟨b,by simpa [nb, max_eq_left r0] using (nb.le.trans hx.2),
    (upper b)⁻¹ * x, v.flap_zero.mpr ⟨v.iw.mul_mem (v.iw.inv_mem bi) hx.1, ?_⟩,
    (mul_inv_cancel_left ..).symm⟩
  have d0 : x.d ≠ 0 := norm_pos_iff.mp (hd.symm ▸ one_pos)
  rw [← upper_neg]
  simp [b,d0]

lemma flap_inter {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) (x) :
    x ∈ v.flap 0 ↔ ∀ i : ℕ, x ∈ v.flap (q^i) := by
  refine ⟨fun hx i => v.flap_mono (pow_nonneg q0 i) hx, fun hx => ⟨(hx 0).1, ?_⟩⟩
  rw [max_self]
  exact ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one q0 q1)
    (fun i => by simpa [max_eq_left (pow_nonneg q0 i)] using (hx i).2)


def leadD (m k : ℕ) : GL2 v.F := scalar (v.pi ^ k) * diagA (v.pi ^ m)

lemma leadD_mul (m k m' k' : ℕ) :
    v.leadD m k * v.leadD m' k' = v.leadD (m+m') (k+k') := by
  unfold leadD
  rw [mul_assoc, (scalar_commute ..).symm.left_comm, ← mul_assoc, ← map_mul, ← map_mul,
    pow_add, pow_add]

lemma norm_pi_pow_le (m : ℕ) : ‖(v.pi : v.F)‖ ^ m ≤ 1 :=
  pow_le_one₀ (norm_nonneg _) (by simpa using v.norm_p_lt_one.le)

lemma leadD_front {m k} {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1)
    {x} (hx : x ∈ v.flap r) :
    ∃ y ∈ v.flap (‖(v.pi : v.F)‖ ^ m * r), ∃ z ∈ v.flap 0,
      v.leadD m k * x = y * v.leadD m k * z := by
  obtain ⟨b,hb,z,hz,rfl⟩ := v.flap_clear r0 hx
  let c := (v.pi : v.F)^m * b
  have hc : ‖c‖ ≤ ‖(v.pi : v.F)‖ ^ m * r := by
    rw [show ‖c‖ = _ from norm_mul _ _, norm_pow]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  have hi := hc.trans ((mul_le_of_le_one_left r0 (v.norm_pi_pow_le _)).trans r1)
  refine ⟨upper c, ⟨v.upper_mem_iw.mpr hi, hc.trans (le_max_left ..)⟩, z,hz,?_⟩
  rw [← mul_assoc]
  refine congrArg (· * z) ?_
  unfold leadD
  rw [mul_assoc, (scalar_commute ..).symm.left_comm]
  congr 1
  apply GL2.ext <;> simp [c,-map_pow]

lemma leadD_back (m k : ℕ) {z} (hz : z ∈ v.flap 0) :
    ∃ w ∈ v.iw, z * v.leadD m k = v.leadD m k * w := by
  let w : GL2 v.F :=
    { z with c := z.c * (v.pi : v.F)^m
             unit := by simpa [(v.flap_zero.mp hz).2] using z.unit }
  obtain ⟨⟨hz,hc⟩,b0⟩ := v.flap_zero.mp hz
  have e : z * v.leadD m k = v.leadD m k * w := by
    unfold leadD
    rw [(scalar_commute ..).symm.left_comm, mul_assoc]
    congr 1
    apply GL2.ext <;> simp [w,b0,mul_comm,-map_pow]
  have dw := congrArg det e
  rw [map_mul, map_mul, mul_comm (det z), mul_right_inj] at dw
  obtain ⟨ha,hb,_,hd,ht⟩ := mem_ballG.mp hz
  have l : ‖w.c‖ < 1 := by
    change ‖_ * _‖ < _
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (v.norm_pi_pow_le _)).trans_lt hc
  exact ⟨w,⟨mem_ballG.mpr ⟨ha,hb,l.le,hd,dw ▸ ht⟩,l⟩,e⟩

end Spot

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.Sluice -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open Filter Topology

namespace Amp

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K J : Subgroup G}

lemma eval_inter [T2Space G]
    (hk : IsCompact (K : Set G)) (H : ℕ → Subgroup G)
    (desc : ∀ i, H (i+1) ≤ H i) (compact : ∀ i, IsCompact (H i : Set G))
    (core : ∀ x, x ∈ K ↔ ∀ i, x ∈ H i)
    {f : G → ℂ} (hf : Continuous f)
    (c : ℂ) (e : ∀ i, sub (H i) f = c) :
    sub K f = c := by
  let g x := (sub K).act f x - sub K f
  have cg : Continuous g := ((sub K).continuous_act hf).sub continuous_const
  let r := ‖c - sub K f‖
  let s := {x | r ≤ ‖g x‖}
  have hs : IsClosed s := isClosed_le continuous_const cg.norm
  have step (i) : ((H i : Set G) ∩ s).Nonempty := by
    obtain ⟨x,hx,m⟩ := (compact i).exists_isMaxOn ⟨_,(H i).one_mem⟩ cg.norm.continuousOn
    refine ⟨x,hx,?_⟩
    have z := (sub_bound (H i)).le cg (norm_nonneg (g x)) (fun _ hy => m hy)
    have le : K ≤ H i := fun y hy => (core y).mp hy i
    unfold g at z
    rwa [eval_sub _ ((sub K).continuous_act hf) continuous_const, ← mul_apply_act _ _ hf,
         sub_mul_smaller hk le, e, eval_const, mass_sub_of_compact (compact i),
         one_mul, one_mul] at z
  obtain ⟨x,h⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun i => (H i : Set G) ∩ s)
    (fun i y hy => ⟨desc i hy.1,hy.2⟩) step ((compact 0).inter_right hs)
    (fun i => (compact i).isClosed.inter hs)
  rw [Set.mem_iInter] at h
  have hx : x ∈ K := (core x).mpr (fun i => (h i).1)
  have m : ‖c - sub K f‖ ≤ ‖(sub K).act f x - sub K f‖ := (h 0).2
  rw [← point_mul_apply_act _ _ hf, sub_left hx] at m
  symm
  simpa [sub_eq_zero] using m



lemma sluice {A B : Amp G} (hk : IsCompact (K : Set G)) (d : G)
    (h : ∀ x ∈ K, ∃ y z, d * x = y * d * z ∧
        A * point y = A ∧ point z * B = B) :
    A * point d * sub K * B = A * point d * B := by
  have e (x) (hx : x ∈ K) : A * point d * point x * B = A * point d * B := by
    obtain ⟨y,z,r,l,t⟩ := h x hx
    rw [mul_assoc A, ← point_mul, r, point_mul, point_mul,
      ← mul_assoc, ← mul_assoc, l, mul_assoc, t]
  rw [(sub_within K).sandwich e, mass_sub_of_compact hk, one_smul]

variable {M : Type*}

lemma sluice_rotate (τ : Amp G → M)
    (hk : IsCompact (K : Set G)) (hj : IsCompact (J : Set G)) (le : J ≤ K)
    (rot : ∀ x, τ (sub J * x) = τ (x * sub J))
    (d : G)
    (h : ∀ x ∈ K, ∃ y ∈ J, ∃ z ∈ J, d * x = y * d * z) :
    τ (point d * sub K) = τ (point d * sub J) := by
  have e : sub J * point d * sub K * sub J = sub J * point d * sub J :=
    sluice hk d (by
      intro x hx
      obtain ⟨y,hy,z,hz,he⟩ := h x hx
      exact ⟨y,z,he,sub_right hy,sub_left hz⟩)
  have he := congrArg τ e
  rwa [mul_assoc, sub_mul_smaller hj le,
       mul_assoc, rot, mul_assoc, sub_mul_smaller hj le,
       mul_assoc, rot, mul_assoc, sub_idem] at he

end Amp

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.Bright -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open Filter Topology

namespace Amp

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

structure Bright (A : Amp X) : Prop where
  mass : A.mass = 1
  bound : A.Bound 1 Set.univ

lemma Bright.reflect [T4Space Y] {A : Amp X} (b : A.Bright)
    {p : X → Y} (hp : Continuous p)
    {s : Set Y} (hs : IsClosed s) (w : (A.push p).Within s) :
    A.Within (p ⁻¹' s) := by
  refine within_iff_zero.mpr ?_
  intro f hf e
  by_contra ne
  obtain ⟨k,hk,u⟩ := A.exists_within
  obtain ⟨c,hc⟩ := (hk.image hf.norm).bddAbove
  obtain ⟨r,hr⟩ := exists_gt (max c 0)
  have hr' : 0 < r := (le_max_right ..).trans_lt hr
  obtain ⟨ε,hε,lo⟩ := exists_between (norm_pos_iff.mpr ne)
  let t := p '' (k ∩ {x | ε ≤ ‖f x‖})
  have ht : IsClosed t :=
    ((hk.inter_right (isClosed_le continuous_const hf.norm)).image hp).isClosed
  have dis : Disjoint t s := by
    rw [Set.disjoint_left]
    rintro _ ⟨x,⟨-,(hx : ε ≤ ‖f x‖)⟩,rfl⟩ xs
    rw [e x xs, norm_zero] at hx
    exact hε.not_ge hx
  obtain ⟨g,gt,gs,hg⟩ := exists_continuous_zero_one_of_isClosed ht hs dis
  let a := r / ‖A f‖
  have ha : 0 < a := div_pos hr' (hε.trans lo)
  have ar : a * ‖A f‖ = r := div_mul_cancel₀ _ (hε.trans lo).ne'
  let v := a • A f
  have nv : ‖v‖ = r := by rw [norm_smul, Real.norm_of_nonneg ha.le, ar]
  let φ (y : Y) := g y • v
  have cp : Continuous φ := by unfold φ; fun_prop
  have h : A (fun x => φ (p x)) = v := by
    rw [← push_apply _ hp cp, w cp (continuous_const (y := v)) (fun y hy => by
      unfold φ
      rw [show g y = 1 from gs hy, one_smul]), eval_const, mass_push _ hp, b.mass, one_mul]
  have l : ‖A (fun x => f x + φ (p x))‖ ≤ 1 * (ε+r) := by
    refine (b.bound.restrict u).le (hf.add (cp.comp hp)) (add_nonneg hε.le hr'.le) ?_
    intro x hx
    change ‖f x + g (p x) • v‖ ≤ _
    rcases le_total ‖f x‖ ε with he|he
    · apply (norm_add_le ..).trans
      rw [norm_smul, nv, Real.norm_of_nonneg (hg _).1]
      exact add_le_add he (mul_le_of_le_one_left hr'.le (hg _).2)
    · rw [show g (p x) = 0 from gt ⟨x, ⟨hx,he⟩, rfl⟩, zero_smul, add_zero]
      exact (hc ⟨x,hx,rfl⟩).trans (((le_max_left ..).trans hr.le).trans
        (le_add_of_nonneg_left hε.le))
  rw [A.eval_add hf (by fun_prop), h, show A f + v = (1 + a) • A f by
      rw [add_smul, one_smul],
    norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul, ar, one_mul] at l
  exact lo.not_ge (by simpa using l)

lemma bright_point (x : X) : (point x).Bright :=
  ⟨mass_point _, (bound_point x).mono le_rfl (Set.subset_univ _)⟩

variable [Group X] [IsTopologicalGroup X]

lemma Bright.mul {A B : Amp X} (a : A.Bright) (b : B.Bright) : (A*B).Bright :=
  ⟨by rw [mass_mul, a.mass, b.mass, one_mul],
   (a.bound.mul b.bound).mono (by simp) (Set.subset_univ _)⟩

end Amp

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.Sprint -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Spot
open GL2 Amp

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
    (v : Spot K (some p))

def sprint (m k : ℕ) : Amp (GL2 v.F) :=
  Amp.sub v.iw * point (v.leadD m k) * Amp.sub v.iw

lemma sprint_bright (m k : ℕ) : (v.sprint m k).Bright := by
  have a : (Amp.sub v.iw).Bright :=
    ⟨mass_sub_of_compact v.iw_compact, (sub_bound _).mono le_rfl (Set.subset_univ _)⟩
  exact (a.mul (bright_point _)).mul a

lemma sprint_mul (m k m' k' : ℕ) :
    v.sprint m k * v.sprint m' k' = v.sprint (m+m') (k+k') := by
  unfold sprint
  rw [← leadD_mul, point_mul, ← mul_assoc, ← mul_assoc, mul_assoc _ (Amp.sub v.iw) (Amp.sub _),
    sub_idem, mul_assoc _ (point (v.leadD m' k')), ← mul_assoc (Amp.sub v.iw) (point _) (point _),
    mul_assoc _ (point (v.leadD m' k'))]
  refine sluice v.iw_compact (v.leadD m k) (fun x hx => ?_)
  obtain ⟨y,hy,z,hz,e⟩ := v.leadD_front (m := m) (k := k)
    zero_le_one le_rfl (show x ∈ v.flap 1 by rwa [flap_one])
  obtain ⟨w,hw,u⟩ := v.leadD_back m' k' hz
  exact ⟨y,z,e,sub_right hy.1, by rw [← mul_assoc, ← point_mul, u, point_mul, mul_assoc,
    sub_left hw]⟩

def liftSprint (m k : ℕ) : Amp (GL2 (Ade K)) :=
  (v.sprint m k).push v.place.postG

private lemma liftSprint_mul (m k m' k' : ℕ) :
    v.liftSprint m k * v.liftSprint m' k' = v.liftSprint (m+m') (k+k') := by
  simp only [liftSprint, ← push_mul _ _ v.place.continuous_postG, sprint_mul]

lemma liftSprint_eq (m k : ℕ) :
    v.Z ^ k * v.U ^ m * v.eI = v.rootQ^m • v.liftSprint m k := by
  have eq (i j) :
      v.liftSprint i j = v.eI *
        point (scalar (v.P ^ j) * diagA (v.P ^ i)) * v.eI := by
    rw [liftSprint, sprint, push_mul _ _ v.place.continuous_postG,
      push_mul _ _ v.place.continuous_postG, push_point v.place.continuous_postG,
      leadD, map_mul, Place.postG_scalar, Place.postG_diagA, map_pow, map_pow v.place.postU, P, eI]
  have one : v.U = v.rootQ • v.liftSprint 1 0 := by
    rw [eq, pow_zero, pow_one, map_one, one_mul, U]
  induction m with
  | zero =>
    have e : v.Z ^ k = point (scalar (v.P ^ k)) := by
      rw [map_pow]
      exact (map_pow pointHom _ _).symm
    rw [pow_zero, pow_zero, mul_one, one_smul, eq, pow_zero, map_one, mul_one, ← e,
      ((v.Z_commute v.eI).pow_left k).symm.eq, mul_assoc, eI_mul_self]
  | succ m ih =>
    have step : v.Z ^ k * v.U ^ (m+1) * v.eI = v.Z ^ k * v.U ^ m * v.eI * v.U := by
      rw [pow_succ]
      simp only [mul_assoc, U_mul_eI, eI_mul_U]
    rw [step, ih, one, smul_mul_assoc, mul_smul_comm, smul_smul,
      liftSprint_mul, Nat.add_zero k, pow_succ]

lemma CI_lift (k n : ℕ) :
    v.CI k n =
      v.rootQ^(k*(n+2)) • v.liftSprint (k*(n+2)) 0 -
      ((v.size : ℂ)⁻¹^k * v.rootQ^(k*n)) • v.liftSprint (k*n) k := by
  rw [← liftSprint_eq, ← smul_smul, ← liftSprint_eq,
    pow_zero, one_mul, CI, sub_mul, smul_mul_assoc]


structure Ratchet (s : v.F →+* v.F) (d : ℕ) : Prop where
  pos : 0 < d
  norm : ∀ x, ‖s x‖ = ‖x‖
  per : ∀ x, s^[d] x = x

namespace Ratchet
variable {v} {s : v.F →+* v.F} {d : ℕ} (h : v.Ratchet s d)
include h

lemma cont : Continuous s := (AddMonoidHomClass.isometry_of_norm _ h.norm).continuous

lemma flap_invariant (r) : (Amp.sub (v.flap r)).push (GL2.map s) = Amp.sub (v.flap r) := by
  rw [sub_push_map (v.flap_compact r) (GL2.continuous_map h.cont)]
  congr 1
  have f (x) : GL2.map s x ∈ v.flap r ↔ x ∈ v.flap r := by
    simp [mem_flap, mem_iw, mem_ballG, h.norm]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (f _).mpr hy
  · intro hx
    let y := (GL2.map s)^[d.pred] x
    have e : GL2.map s y = x := by
      rw [← Function.iterate_succ_apply' (GL2.map s) (d.pred) x,
          Nat.succ_pred_eq_of_pos h.pos, iterate_glmap_fixed s h.per]
    exact ⟨y,(f y).mp (e.symm ▸ hx),e⟩

private lemma flap_rotate (r) (A : Amp (GL2 v.F)) :
    (Amp.sub (v.flap r) * A).push (stamp s d) =
    (A * Amp.sub (v.flap r)).push (stamp s d) := by
  rw [stamp_rotate s d h.cont h.per, h.flap_invariant]



lemma sprint_reduce (m k : ℕ) (hm : 0 < m) :
    (v.sprint m k).push (stamp s d) =
      (point (v.leadD m k) * Amp.sub (v.flap 0)).push (stamp s d) := by
  let q := ‖(v.pi : v.F)‖ ^ m
  have q0 : 0 ≤ q := pow_nonneg (norm_nonneg _) _
  have q1 : q < 1 := pow_lt_one₀ (norm_nonneg _) (by simpa using v.norm_p_lt_one) hm.ne'
  let H i := v.flap (q^(i : ℕ))
  have desc (i) : H (i+1) ≤ H i :=
    v.flap_mono (by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg q0 _) q1.le)

  have step (i) : (v.sprint m k).push (stamp s d) =
      (point (v.leadD m k) * Amp.sub (H i)).push (stamp s d) := by
    induction i with
    | zero =>
      rw [sprint, ← flap_one, mul_assoc, h.flap_rotate, mul_assoc, sub_idem]
      simp [H]
    | succ i ih =>
      refine ih.trans (sluice_rotate (Amp.push (stamp s d))
        (v.flap_compact _) (v.flap_compact _) (desc i) (h.flap_rotate _) _ ?_)
      intro x hx
      rw [pow_succ']
      obtain ⟨y,hy,z,hz,e⟩ := v.leadD_front (m := m) (k := k)
        (pow_nonneg q0 i) (pow_le_one₀ q0 q1.le) hx
      exact ⟨y,hy,z,v.flap_mono (mul_nonneg q0 (pow_nonneg q0 i)) hz,e⟩
  have cs := continuous_stamp _ d h.cont
  symm
  apply Amp.ext; intro f hf
  rw [push_apply _ cs hf, point_mul_apply _ _ (by fun_prop)]
  refine eval_inter (v.flap_compact _) H desc (fun i => v.flap_compact _)
    (v.flap_inter q0 q1) (by fun_prop) _ (fun i => ?_)
  rw [step i, push_apply _ cs hf, point_mul_apply _ _ (by fun_prop)]

end Ratchet
end Spot

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.Brass -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Amp

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {K : Subgroup G} {J : Subgroup H}
    {A : Amp G} {B : Amp H} {X : Type*} [Mul X] [TopologicalSpace X] [ContinuousMul X]

lemma Avg.push_common (a : A.Avg K) (b : B.Avg J)
    {p : G → X} (cp : Continuous p) (mp : ∀ x ∈ K, ∀ y ∈ K, p (x*y) = p x * p y)
    {q : H → X} (cq : Continuous q) (mq : ∀ x ∈ J, ∀ y ∈ J, q (x*y) = q x * q y)
    (e : p '' K = q '' J) :
    A.push p = B.push q := by
  apply Amp.ext; intro f hf
  rw [push_apply _ cp hf, push_apply _ cq hf]
  trans B (fun y => A fun x => f (p x * q y))
  · symm
    refine Eq.trans (b.within (A.continuous (hf.comp ((cp.comp continuous_snd).mul (cq.comp continuous_fst)))) (continuous_const
      (y := A (fun x => f (p x)))) (fun y hy => ?_)) (by rw [eval_const, b.mass, one_mul])
    obtain ⟨z,hz,h⟩ := e.symm.subset ⟨y,hy,rfl⟩
    refine Eq.trans (a.within (by fun_prop)
      (show Continuous (fun x => f (p (x*z))) by fun_prop)
      (fun x hx => by rw [mp x hx z hz, h])) ?_
    rw [← mul_point_apply (f := fun x => f (p x)) _ _ (by fun_prop), a.right z hz]
  rw [B.swap A (by fun_prop)]
  refine Eq.trans (a.within (B.continuous (hf.comp ((cp.comp continuous_fst).mul (cq.comp continuous_snd)))) (continuous_const
    (y := B (fun y => f (q y)))) (fun x hx => ?_)) (by rw [eval_const, a.mass, one_mul])
  obtain ⟨z,hz,h⟩ := e.subset ⟨x,hx,rfl⟩
  refine Eq.trans (b.within (by fun_prop)
    (show Continuous (fun y => f (q (z*y))) by fun_prop)
    (fun y hy => by rw [mq z hz y hy, h])) ?_
  rw [← point_mul_apply (f := fun y => f (q y)) _ _ (by fun_prop), b.left z hz]

end Amp

open GL2

private lemma fold_lower {R : Type*} [CommRing R] (s : R →+* R) (n : ℕ) (x : GL2 R)
    (xb : x.b = 0) :
    (bfold (GL2.map s) n x).a = bfold s n x.a ∧ (bfold (GL2.map s) n x).b = 0 ∧
    (bfold (GL2.map s) n x).d = bfold s n x.d := by
  induction n generalizing x with
  | zero => simp [bfold_zero]
  | succ n ih =>
    obtain ⟨ha,hb,hd⟩ := ih (GL2.map s x) (by simp [xb])
    simp [bfold_succ', xb, ha, hb, hd]

namespace Spot
open GL2 Amp

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
    (v : Spot K (some p))

private def skins (x : GL2 v.F) : v.F := det x

private lemma skins_cont : Continuous v.skins := Units.continuous_val.comp GL2.continuous_det

private lemma toskins :
    (Amp.sub (v.flap 0)).push (fun x => (x.a,x.d)) =
      ((Amp.sub v.ballG).prod (Amp.sub v.ballG)).push (Prod.map v.skins v.skins) := by
  have ball := avg_sub v.ballG_compact
  refine (avg_sub (v.flap_compact 0)).push_common (ball.prod ball) (GL2.continuous_a.prodMk GL2.continuous_d) ?_
    (v.skins_cont.prodMap v.skins_cont) ?_ ?_
  · intro x hx y hy
    simp [(v.flap_zero.mp hx).2, (v.flap_zero.mp hy).2]
  · rintro ⟨x,y⟩ _ ⟨a,b⟩ _; simp [skins]
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨ha,hd⟩ := v.iw_diagonal hx.1
    refine ⟨(diagA (Units.mk0 x.a (norm_pos_iff.mp (ha.symm ▸ one_pos))),
      diagA (Units.mk0 x.d (norm_pos_iff.mp (hd.symm ▸ one_pos)))),
      ⟨diagA_mem_ballG.mpr ha, diagA_mem_ballG.mpr hd⟩, ?_⟩
    simp [skins]
  · rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    exact ⟨diagA (det x) * diagD (det y), v.flap_zero.mpr
      ⟨v.iw.mul_mem (v.diagA_mem_iw.mpr (mem_ballG.mp hx).2.2.2.2)
        (v.diagD_mem_iw.mpr (mem_ballG.mp hy).2.2.2.2), by simp⟩, by simp [skins]⟩



def brass (m k : ℕ) (z : v.F × v.F) : v.F × v.F :=
  let a := (p.val : v.F) ^ k * (p.val : v.F) ^ m * z.1
  let b := (p.val : v.F) ^ k * z.2
  (a+b, a*b)

lemma brass_cont (m k : ℕ) : Continuous (v.brass m k) := by unfold brass; fun_prop

def dye (s : v.F →+* v.F) (d : ℕ) : Amp v.F :=
  (Amp.sub v.ballG).push (fun x => (stamp s d x).2)

private lemma fdet (s : v.F →+* v.F) (d : ℕ) (x : GL2 v.F) :
    bfold s d (v.skins x) = (stamp s d x).2 :=
  (map_bfold ((Units.coeHom _).comp det)
    (σ := GL2.map s) (τ := s) (by simp) _ _).symm

private lemma lower_stamp (s : v.F →+* v.F) (d m k : ℕ)
    {x : GL2 v.F} (xb : x.b = 0) :
    stamp s d (v.leadD m k * x) =
      v.brass (d*m) (d*k) (bfold s d x.a, bfold s d x.d) := by
  obtain ⟨ha,hb,hd⟩ := fold_lower s d (v.leadD m k * x) (by simp [leadD,xb,-map_pow])
  have mul (a b) : bfold s d (a*b) = bfold s d a * bfold s d b :=
    bfold_mul s a b (fun _ _ => Commute.all _ _) d
  have fixed (n : ℕ) : bfold s d ((p.val : v.F)^n) = (p.val : v.F)^(d*n) := by
    rw [bfold_fixed (by simp), ← pow_mul, mul_comm n]
  rw [stamp, traceDet, val_det, ha, hd, hb]
  simp [leadD,brass,-map_pow,mul,fixed]

lemma ratchet_id : v.Ratchet (RingHom.id v.F) 1 := ⟨one_pos,fun _ => rfl, fun _ => rfl⟩

namespace Ratchet
variable {v} {s : v.F →+* v.F} {d : ℕ} (h : v.Ratchet s d)
include h

lemma sprint_stamp (m k : ℕ) (hm : 0 < m) :
    (v.sprint m k).push (stamp s d) =
      ((v.dye s d).prod (v.dye s d)).push (v.brass (d*m) (d*k)) := by
  have c := h.cont
  have hst : Continuous (stamp s d) := continuous_stamp s d c
  have stamp_det : Continuous fun x => (stamp s d x).2 := continuous_snd.comp hst
  have pair : ((Amp.sub (v.flap 0)).push (fun x => (x.a,x.d))).push
        (Prod.map (bfold s d) (bfold s d)) = (v.dye s d).prod (v.dye s d) := by
    rw [dye, prod_push _ _ stamp_det stamp_det, v.toskins,
      push_push _ (v.skins_cont.prodMap v.skins_cont)
        ((continuous_bfold c d).prodMap (continuous_bfold c d))]
    refine congrArg (fun p => ((Amp.sub v.ballG).prod (Amp.sub v.ballG)).push p) ?_
    ext z <;> exact v.fdet ..
  have hbr : Continuous (v.brass (d*m) (d*k)) := v.brass_cont (d*m) (d*k)
  have had : Continuous (fun x : GL2 v.F => (x.a, x.d)) := GL2.continuous_a.prodMk GL2.continuous_d
  have hbf : Continuous (Prod.map (bfold s d) (bfold s d)) := (continuous_bfold c d).prodMap (continuous_bfold c d)
  have hmul : Continuous (fun x : GL2 v.F => v.leadD m k * x) := continuous_const.mul continuous_id
  rw [h.sprint_reduce _ _ hm, point_mul_push,
    push_push _ hmul hst,
    ← pair, push_push _ hbf hbr,
    push_push _ had (show Continuous (fun x => v.brass (d*m) (d*k) (Prod.map (bfold s d) (bfold s d) x)) from hbr.comp hbf)]
  exact (sub_within _).push_eq
    (show Continuous (fun x => stamp s d (v.leadD m k * x)) from hst.comp hmul)
    (show Continuous (fun x : GL2 v.F => v.brass (d*m) (d*k) (Prod.map (bfold s d) (bfold s d) (x.a, x.d))) from (hbr.comp hbf).comp had)
    (fun x hx => v.lower_stamp _ _ _ _ (v.flap_zero.mp hx).2)

end Ratchet

lemma sprint_plain (m k : ℕ) (hm : 0 < m) :
    (v.sprint m k).push traceDet =
      ((v.dye (RingHom.id _) 1).prod (v.dye (RingHom.id _) 1)).push (v.brass m k) := by
  simpa only [funext (stamp_one _), one_mul] using v.ratchet_id.sprint_stamp m k hm

end Spot

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.Spindle -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Threader

variable {H : Type*} [Group H]

private theorem count_flip [Finite H] (f g : H →* H)
    (exact_f : f.ker ≤ g.range) (complex : f.range ≤ g.ker) :
    g.ker ≤ f.range := by
  have size (h : H →* H) : Nat.card H = Nat.card h.range * Nat.card h.ker := by
    simpa only [Nat.card_congr (QuotientGroup.quotientKerEquivRange h).toEquiv] using
      h.ker.card_eq_card_quotient_mul_card_subgroup
  refine (Subgroup.eq_of_le_of_card_ge complex ?_).ge
  apply (mul_le_mul_iff_right₀ (Nat.card_pos (α := g.range))).mp
  rw [← size, size f, mul_comm _ (Nat.card f.ker)]
  exact mul_le_mul_left (Subgroup.card_le_of_le exact_f) _

abbrev spool (s : H →* H) := s.eqLocus (.id H)


def Natural {s : H →* H} (X : spool s → H) : Prop :=
  ∀ (x y : spool s) (w : H), SemiconjBy w x.val y.val → SemiconjBy w (X x) (X y)

variable {s : H →* H} {X Y : spool s → H}

private theorem commutes (h : Natural X) (k : Natural Y) (x) : Commute (X x) (Y x) :=
  k x x _ (h x x x.val rfl).symm

theorem Natural.shift (h : Natural X) (hs : Function.Bijective s) : Natural (s ∘ X) := by
  intro x y w hw
  obtain ⟨w, rfl⟩ := hs.2 w
  refine (h x y w (hs.1 ?_)).map s
  have key (z : spool s) : s z = z := z.property
  simpa only [map_mul, key] using hw.eq

theorem Natural.fold (h : Natural X) (hs : Function.Bijective s) (n : ℕ) :
    Natural (fun x => bfold s n (X x)) := by
  induction n with
  | zero => intro x y w hw; simp [bfold_zero]
  | succ n ih =>
    simp only [bfold_succ', bfold_map_self]
    intro x y w hw
    exact (h x y _ hw).mul_right (ih.shift hs x y _ hw)

variable (s)


def Shuttle (d : ℕ) : Prop :=
  ∀ X : spool s → H, Natural X → (∀ x, bfold s d (X x) = 1) →
    ∃ Y : spool s → H, Natural Y ∧ ∀ x, X x * s (Y x) = Y x

variable [Finite H] {d : ℕ}

private theorem pick (hs : Function.Bijective s) (cycle : ∀ x, s^[d] x = x)
    (h : Shuttle s d) :
    ∃ X : spool s → H, Natural X ∧ ∀ x, bfold s d (X x) = x := by
  let K : Subgroup (spool s → H) :=
    { carrier := Set.ofPred Natural
      one_mem' := fun _ _ _ _ => SemiconjBy.one_right _
      mul_mem' := fun hx hy a b w hw => (hx a b w hw).mul_right (hy a b w hw)
      inv_mem' := fun hx a b w hw => (hx a b w hw).inv_right }
  let diff : K →* K :=
    { toFun := fun x =>
        ⟨x.val * (s ∘ x.val)⁻¹, K.mul_mem x.property (K.inv_mem (Natural.shift x.property hs))⟩
      map_one' := Subtype.ext (funext fun a =>
        show 1 * (s 1)⁻¹ = 1 from by simp)
      map_mul' := fun x y => Subtype.ext (funext fun a => by
        change (x.val a * y.val a) * (s (x.val a * y.val a))⁻¹ =
          x.val a * (s (x.val a))⁻¹ * (y.val a * (s (y.val a))⁻¹)
        rw [map_mul, ((commutes x.property y.property a).map s).eq, mul_inv_rev]
        exact (commutes y.property (Natural.shift x.property hs) a).inv_right.mul_mul_mul_comm _ _) }
  let norm : K →* K :=
    { toFun := fun x => ⟨_, Natural.fold x.property hs d⟩
      map_one' := Subtype.ext (funext fun a =>
        show bfold s d 1 = 1 from (bfold_fixed (map_one s) d).trans (one_pow _))
      map_mul' := fun x y => Subtype.ext (funext fun a => by
        have nat (z : K) (i : ℕ) : Natural (s^[i] ∘ z.val) := by
          induction i with
          | zero => exact z.property
          | succ i ih => rw [Function.iterate_succ']; exact ih.shift hs
        exact bfold_mul s (x.val a) (y.val a)
          (fun i j => commutes (nat _ i) (nat _ j) a) d) }

  have lap : diff.ker ≤ norm.range := by
    refine count_flip norm diff ?_ ?_
    · intro x hx
      obtain ⟨Y, hY, e⟩ := h x x.property (fun a =>
        congrArg (fun z : K => z.val a) (show norm x = 1 from hx))
      exact ⟨⟨Y,hY⟩, Subtype.ext (funext fun a => (eq_mul_inv_iff_mul_eq.mpr (e a)).symm)⟩
    · rintro _ ⟨x, rfl⟩
      change diff (norm x) = 1
      refine Subtype.ext (funext fun a => ?_)
      apply mul_inv_eq_one.mpr
      have z := bfold_rotate s d (x.val a)
      rw [cycle] at z
      exact (mul_left_cancel (z.trans (commutes (norm x).property x.property a).eq)).symm

  let target : K := ⟨Subtype.val, fun _ _ _ => id⟩
  have yes : diff target = 1 := Subtype.ext (funext fun a => mul_inv_eq_one.mpr a.property.symm)
  obtain ⟨x,hx⟩ := lap yes
  exact ⟨x, x.property, fun a => congrArg (fun z : K => z.val a) hx⟩


theorem spindle (hs : Function.Bijective s) (cycle : ∀ x, s^[d] x = x)
    (h : Shuttle s d) :
    ∃ π : Equiv.Perm (spool s × H), ∀ a,
      bfold s d (π a).2 = a.2⁻¹ * a.1.val * a.2 := by
  obtain ⟨X, nat, norm⟩ := pick s hs cycle h
  let f (a : spool s × H) := a.2⁻¹ * X a.1 * s a.2
  have result (a : spool s × H) : bfold s d (f a) = a.2⁻¹ * a.1.val * a.2 := by
    unfold f
    rw [bfold_action, norm, cycle]

  
  have collide (a b : spool s × H) (hab : f a = f b) :
      b.2 * a.2⁻¹ ∈ spool s := by
    have inter : SemiconjBy (b.2 * a.2⁻¹) a.1.val b.1.val := by
      unfold SemiconjBy
      calc
        _ = b.2 * bfold s d (f a) * a.2⁻¹ := by rw [result]; group
        _ = _ := by rw [hab, result]; group
    change s _ = b.2 * a.2⁻¹
    apply mul_left_cancel (a := X b.1)
    rw [← (nat _ _ _ inter).eq, map_mul, map_inv]
    calc
      _ = b.2 * f b * (s a.2)⁻¹ := by unfold f; group
      _ = _ := by rw [← hab]; unfold f; group

  
  
  let rep := Function.invFun f
  let φ (a : spool s × H) : spool s × H :=
    (⟨_, collide (rep (f a)) a (Function.invFun_eq ⟨a, rfl⟩)⟩, f a)
  have injective : Function.Injective φ := by
    intro a b hab
    have e : f a = f b := congrArg Prod.snd hab
    have h₂ : a.2 = b.2 := by
      have z : a.2 * (rep (f a)).2⁻¹ = b.2 * (rep (f b)).2⁻¹ :=
        congrArg Subtype.val (congrArg Prod.fst hab)
      rw [e] at z
      exact mul_right_cancel z
    refine Prod.ext (Subtype.ext ?_) h₂
    have z := congrArg (bfold s d) e
    rw [result, result, h₂] at z
    exact mul_left_cancel (mul_right_cancel z)
  exact ⟨Equiv.ofBijective φ ⟨injective, Finite.surjective_of_injective injective⟩, result⟩

end Threader

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.Shuttle -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Threader

variable {R : Type*} [CommRing R] (s : R →+* R)
private abbrev Mat (R : Type*) := Matrix (Fin 2) (Fin 2) R

variable (locality : ∀ x y : R, IsUnit (x + y) → IsUnit x ∨ IsUnit y)

include locality in
private theorem polar (A B : Mat R) (t : R) (h : IsUnit (A - t • B).det) :
    IsUnit A.det ∨ IsUnit B.det ∨ IsUnit (A+B).det := by
  have e : (A - t • B).det =
      (1 + t) * A.det + ((t^2 + t) * B.det + (-t) * (A+B).det) := by
    simp [Matrix.det_fin_two]
    ring
  rcases locality _ _ (e ▸ h) with a | a
  · exact .inl (IsUnit.mul_iff.mp a).2
  rcases locality _ _ a with b | b
  · exact .inr (.inl (IsUnit.mul_iff.mp b).2)
  · exact .inr (.inr (IsUnit.mul_iff.mp b).2)

private def sweep (m : ℕ) (X : ℕ → Mat R) (a : R) :=
  ∑ i ∈ Finset.range m, (s^i) a • X i

variable {d : ℕ}
variable (sep : ∀ i ∈ Set.Ioo 0 d, ∃ t, IsUnit (t - (s^i) t))



include sep locality in
private theorem hit (m : ℕ) (hm : 0 < m) (hmd : m ≤ d)
    (X : ℕ → Mat R) (hx : IsUnit (X 0).det) :
    ∃ a, IsUnit (sweep s m X a).det := by
  induction m generalizing X with
  | zero => exact (Nat.lt_irrefl _ hm).elim
  | succ m ih =>
    by_cases h : m = 0
    · subst m
      exact ⟨1, by simpa [sweep]⟩
    have hm : 0 < m := Nat.pos_of_ne_zero h
    obtain ⟨t, ht⟩ := sep m ⟨hm, hmd⟩
    let r := (s^m) t
    let Y (i) := ((s^i) t - r) • X i
    obtain ⟨a, ha⟩ := ih hm (Nat.le_of_succ_le hmd) Y (by
      dsimp [Y]
      rw [Matrix.det_smul]
      exact (ht.pow _).mul hx)
    have e : sweep s (m+1) X (a*t) - r • sweep s (m+1) X a = sweep s m Y a := by
      have z : ∀ i, (s^i) (a*t) • X i - r • (s^i) a • X i = (s^i) a • Y i := by
        intro i
        dsimp only [Y]
        rw [map_mul, smul_comm r, sub_smul, smul_sub, mul_smul]
      unfold sweep
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      simp only [z, Finset.sum_range_succ]
      simp [Y, r]
    rw [← e] at ha
    rcases polar locality _ _ _ ha with h | h | h
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
    · exact ⟨a*t+a, by simpa only [sweep, map_add, add_smul, Finset.sum_add_distrib]⟩

private def traceMat (d : ℕ) (x : GL2 R) :=
  sweep s d (fun i => GL2.mat (bfold (GL2.map s) i x))


private theorem solve (cyc : ∀ a, (s^d) a = a) (x : GL2 R)
    (hx : bfold (GL2.map s) d x = 1) (a : R) :
    GL2.mat x * s.mapMatrix (traceMat s d x a) = traceMat s d x a := by
  let T (i : ℕ) := (s^i) a • GL2.mat (bfold (GL2.map s) i x)
  have shift (i) : GL2.mat x * s.mapMatrix (T i) = T (i+1) := by
    dsimp only [T]
    rw [pow_succ', bfold_succ', bfold_map_self, map_mul, GL2.mat_map,
      RingHom.mapMatrix_apply, Matrix.map_smulₛₗ _ s _ (fun _ => map_mul s _ _), mul_smul_comm]
    rfl
  have wrap : T d = T 0 := by dsimp only [T]; rw [cyc, hx, bfold_zero, pow_zero]; rfl
  change GL2.mat x * s.mapMatrix (∑ i ∈ Finset.range d, T i) = ∑ i ∈ Finset.range d, T i
  rw [map_sum, Finset.mul_sum]
  simp only [shift]
  apply add_right_cancel (b := T 0)
  rw [← Finset.sum_range_succ', Finset.sum_range_succ, wrap]

include locality sep in
theorem shuttle (dpos : 0 < d) (cyc : ∀ a, (s^d) a = a)
    (bij : Function.Bijective (GL2.map s)) :
    Shuttle (GL2.map s) d := by
  intro X nat norm
  let T x := traceMat s d (X x)
  let a x := Classical.epsilon (fun t => IsUnit (T x t).det)
  have det (x) : IsUnit (T x (a x)).det := Classical.epsilon_spec
    (hit s locality sep d dpos le_rfl (fun i => GL2.mat (bfold (GL2.map s) i (X x)))
      (by simp [bfold_zero]))
  let Y x := GL2.ofGL ((Matrix.isUnit_iff_isUnit_det _).mpr (det x)).unit
  have out (x) : GL2.mat (Y x) = T x (a x) := GL2.mat_ofGL _
  have sol (x) : X x * GL2.map s (Y x) = Y x := by
    apply GL2.mat_injective
    rw [map_mul, GL2.mat_map, out]
    exact solve s cyc (X x) (norm x) (a x)

  refine ⟨Y, ?_, sol⟩
  intro x y w hw
  have inter (t) : GL2.mat w * T x t = T y t * GL2.mat w := by
    unfold T traceMat sweep
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm, smul_mul_assoc]
    rw [((nat.fold bij i x y w hw).map GL2.mat).eq]
  have dets (t) : (T x t).det = (T y t).det := by
    have z := congrArg Matrix.det (inter t)
    rw [Matrix.det_mul, Matrix.det_mul, GL2.det_mat, mul_comm _ (T x t).det] at z
    exact (GL2.det w).isUnit.mul_right_cancel z
  have same : a x = a y := by dsimp only [a]; simp only [dets]
  apply GL2.mat_injective
  rw [map_mul, map_mul, out, out, same]
  exact inter _




theorem loom [Finite R] (dpos : 0 < d) (cyc : ∀ a, s^[d] a = a)
    (locality : ∀ x y : R, IsUnit (x + y) → IsUnit x ∨ IsUnit y)
    (sep : ∀ i ∈ Set.Ioo 0 d, ∃ t, IsUnit (t - s^[i] t)) :
    ∃ π : Equiv.Perm (spool (GL2.map s) × GL2 R), ∀ x,
      traceDet (bfold (GL2.map s) d (π x).2) = traceDet x.1.val := by
  have loop := iterate_glmap_fixed s cyc
  have inj : Function.Injective (GL2.map s) := by
    intro x y h
    rw [← loop x, ← loop y, ← Nat.succ_pred_eq_of_pos dpos,
      Function.iterate_succ_apply, Function.iterate_succ_apply, h]
  have bij := (Finite.injective_iff_bijective).mp inj
  have got := shuttle s locality (d := d) (by simpa only [RingHom.coe_pow]) dpos
    (by simpa [RingHom.coe_pow]) bij
  obtain ⟨π,hπ⟩ := spindle _ bij loop got
  exact ⟨π, fun x => by rw [hπ, traceDet_conj]⟩

end Threader

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.CompactLoom -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Threader



private theorem sample {G H J : Type*} [Group G] [Group H] [Group J] [Fintype J]
    [TopologicalSpace G] [IsTopologicalGroup G]
    (A : Amp G) (mass : A.mass = 1) (inv : ∀ x, Amp.point x * A = A)
    (q : G →* H) (p : J →* H) (hp : Function.Surjective p)
    (lift : J → G) (hl : ∀ i, q (lift i) = p i)
    {f : G → ℂ} (hf : Continuous f)
    (factor : ∀ x y, q x = q y → f x = f y) :
    (Fintype.card J : ℂ) * A f = ∑ i, f (lift i) := by
  have e : (fun x => ∑ i, f (lift i * x)) = (fun _ => ∑ i, f (lift i)) := by
    funext x
    obtain ⟨j,hj⟩ := hp (q x)
    refine Fintype.sum_equiv (Equiv.mulRight j) _ _ (fun i => factor _ _ ?_)
    rw [map_mul, hl, hl, ← hj, ← map_mul]
    rfl
  have z := congrArg (fun g => A g) e
  rw [Amp.eval_const, mass, Amp.eval_sum] at z
  · simpa only [← Amp.point_mul_apply _ A hf, inv, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, one_mul] using z
  · intro i hi; fun_prop

section
open GL2
variable {R S : Type*} [CommRing R] [CommRing S]
  (s : R →+* R) (t : S →+* S)
  (q : R →+* S)


private theorem able {d : ℕ} (hc : ∀ x, s^[d] x = x)
    (link : Function.Semiconj q s t)
    (onto : Function.Surjective q)
    (unit : IsUnit (d : R))
    (lift_unit : ∀ x, IsUnit (q x) → IsUnit x)
    (X : GL2 S) : ∃ Y : GL2 R, GL2.map q Y = X ∧
      (GL2.map t X = X → GL2.map s Y = Y) := by
  have take (y : S) : ∃ x, q x = y ∧ (t y = y → s x = x) := by
    obtain ⟨x,hx⟩ := onto y
    by_cases h : t y = y
    · let z := ∑ i ∈ Finset.range d, s^[i] x
      let w := (unit.unit⁻¹ : Rˣ) * z
      have dw : d * w = z := Units.mul_inv_cancel_left unit.unit z
      refine ⟨w, (unit.map q).mul_left_cancel ?_, fun _ => unit.mul_left_cancel ?_⟩
      · rw [← map_mul, dw]
        unfold z
        simp only [map_sum, fun i => link.iterate_right i x, hx, Function.iterate_fixed h, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, map_natCast]
      · rw [dw, ← map_natCast s, ← map_mul, dw]
        apply add_right_cancel (b := x)
        conv_rhs => rhs; rw [← hc x]
        unfold z
        rw [← Finset.sum_range_succ (fun i => s^[i] x), Finset.sum_range_succ']
        simp only [map_sum, Function.iterate_succ_apply', Function.iterate_zero_apply]
    · exact ⟨x,hx, fun e => (h e).elim⟩
  choose a qx fix using take
  refine ⟨⟨a X.a, a X.b, a X.c, a X.d, lift_unit _ ?_⟩, ?_, ?_⟩
  · simpa only [map_sub, map_mul, qx] using X.unit
  · exact GL2.ext (qx _) (qx _) (qx _) (qx _)
  · intro h
    exact GL2.ext (fix _ (congrArg GL2.a h)) (fix _ (congrArg GL2.b h))
      (fix _ (congrArg GL2.c h)) (fix _ (congrArg GL2.d h))

private theorem finite_stage [TopologicalSpace R] [IsTopologicalRing R] [Finite S]
    {d : ℕ} (dpos : 0 < d) (hc : ∀ x, s^[d] x = x) (cs : Continuous s)
    (link : Function.Semiconj q s t)
    (onto : Function.Surjective q)
    (unit : IsUnit (d : R))
    (lift_unit : ∀ x, IsUnit (q x) → IsUnit x)
    (locality : ∀ x y : R, IsUnit (x + y) → IsUnit x ∨ IsUnit y)
    (sep : ∀ i ∈ Set.Ioo 0 d, ∃ a, IsUnit (a - s^[i] a))
    (A : Amp (GL2 R)) (B : Amp (spool (GL2.map s)))
    (ma : A.mass = 1) (ia : ∀ x, Amp.point x * A = A)
    (mb : B.mass = 1) (ib : ∀ x, Amp.point x * B = B)
    {f : R × R → ℂ} (hf : Continuous f)
    (fin : ∀ x y, Prod.map q q x = Prod.map q q y → f x = f y) :
    B (fun x => f (traceDet x.1)) =
      A (fun x => f (traceDet (bfold (GL2.map s) d x))) := by
  let J := spool (GL2.map t) × GL2 S
  let : Fintype J := Fintype.ofFinite _
  choose lift lifted fixed using able s t q hc link onto unit lift_unit
  let a (j : J) := lift j.2
  let b (j : J) : spool (GL2.map s) := ⟨lift j.1, fixed _ j.1.2⟩

  have per : ∀ x, t^[d] x = x := by
    rintro x; obtain ⟨x,rfl⟩ := onto x
    rw [← link.iterate_right d, hc]
  have sep' : ∀ i ∈ Set.Ioo 0 d, ∃ a, IsUnit (a - t^[i] a) := by
    intro i hi
    obtain ⟨x,h⟩ := sep i hi
    exact ⟨q x, by rw [← link.iterate_right i, ← map_sub]; exact h.map q⟩
  have locality' : ∀ x y : S, IsUnit (x+y) → IsUnit x ∨ IsUnit y := by
    intro x y
    obtain ⟨x,rfl⟩ := onto x
    obtain ⟨y,rfl⟩ := onto y
    rw [← map_add]
    intro h
    exact (locality x y (lift_unit _ h)).imp (·.map q) (·.map q)
  obtain ⟨π,hπ⟩ := loom t dpos per locality' sep'

  let qB : spool (GL2.map s) →* spool (GL2.map t) :=
    MonoidHom.codRestrict ((GL2.map q).comp (spool _).subtype) _ (by
      intro x
      change GL2.map t (GL2.map q x.val) = GL2.map q x.val
      calc
        _ = GL2.map q (GL2.map s x.val) := by
          apply GL2.ext <;> exact (link _).symm
        _ = _ := congrArg (GL2.map q) x.property)
  have cfa : Continuous (fun x => f (traceDet (bfold (GL2.map s) d x))) :=
    hf.comp (continuous_traceDet.comp (continuous_bfold (GL2.continuous_map cs) d))
  have cfb : Continuous (fun x : spool (GL2.map s) => f (traceDet x.val)) :=
    hf.comp (continuous_traceDet.comp continuous_subtype_val)

  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := J)))
  rw [sample (J := J) A ma ia (GL2.map q) (.snd _ _) (fun y => ⟨(1,y),rfl⟩) a
        (fun _ => lifted _) cfa,
      sample (J := J) B mb ib qB (.fst _ _) (fun x => ⟨(x,1),rfl⟩) b
        (fun _ => Subtype.ext (lifted _)) cfb]
  · refine Fintype.sum_equiv π _ _ fun i => fin _ _ ?_
    unfold a b
    rw [← traceDet_map, ← traceDet_map, glmap_bfold _ q link]
    simp only [lifted]
    exact (hπ i).symm
  · intro x y e
    refine fin _ _ ?_
    rw [← traceDet_map, ← traceDet_map]
    exact congrArg traceDet (congrArg Subtype.val e)
  · intro x y e
    refine fin _ _ ?_
    rw [← traceDet_map, ← traceDet_map, glmap_bfold _ q link, glmap_bfold _ q link, e]

end


private theorem amp_coarse {X : Type*} [MetricSpace X] [IsUltrametricDist X]
    (A B : Amp X)
    (h : ∀ f : X → ℂ, Continuous f → ∀ r : ℝ, 0 < r →
      (∀ x y, dist x y < r → f x = f y) → A f = B f) :
    A = B := by
  let P (f : X → ℂ) := ∃ r > 0, ∀ x y, dist x y < r → f x = f y
  have T : Amp.Tests P := by
    constructor
    · rintro f ⟨r,hr,p⟩
      exact Metric.continuous_iff.mpr (fun x ε e => ⟨r,hr,fun y h' => by
        rw [p y x h', dist_self]; exact e⟩)
    · exact ⟨1, one_pos, fun _ _ _ => rfl⟩
    · rintro f g ⟨r,hr,p⟩ ⟨s,hs,q⟩
      exact ⟨min r s, lt_min hr hs, fun x y h' =>
        congrArg₂ _ (p x y (lt_min_iff.mp h').1) (q x y (lt_min_iff.mp h').2)⟩
    · rintro f ⟨r,hr,p⟩
      exact ⟨r,hr,fun x y h' => congrArg star (p x y h')⟩
  refine T.ext_amp ?_ ?_
  · intro x y he
    by_contra hne
    let f (z : X) : ℂ := if dist z y < dist x y then 1 else 0
    have ok : P f := by
      refine ⟨_, dist_pos.mpr hne, fun z w zw => ?_⟩
      have e : dist z y < dist x y ↔ dist w y < dist x y :=
        ⟨fun l => (dist_triangle_max w z y).trans_lt (max_lt (by rwa [dist_comm]) l),
         fun l => (dist_triangle_max z w y).trans_lt (max_lt zw l)⟩
      simp only [f, e]
    simpa [f, hne] using he f ok
  · intro f p
    have c := T.cont p
    obtain ⟨r,hr,z⟩ := p
    exact h f c r hr z


theorem compact_loom {R : Type*} [NormedCommRing R] [IsUltrametricDist R]
    [CompactSpace R]
    (ball : ∀ x : R, ‖x‖ ≤ 1)
    (locality : ∀ x : R, IsUnit x ↔ ‖x‖ = 1)
    (s : R →+* R) (isom : Isometry s) {d : ℕ} (dpos : 0 < d)
    (hc : ∀ x, s^[d] x = x)
    (unit : IsUnit (d : R))
    (sep : ∀ i ∈ Set.Ioo 0 d, ∃ a, IsUnit (a - s^[i] a))
    (A : Amp (GL2 R)) (B : Amp (spool (GL2.map s)))
    (ma : A.mass = 1) (ia : ∀ x, Amp.point x * A = A)
    (mb : B.mass = 1) (ib : ∀ x, Amp.point x * B = B) :
    B.push (fun x => traceDet x.1) =
      A.push (fun x => traceDet (bfold (GL2.map s) d x)) := by
  have : IsUltrametricDist (R × R) := ⟨fun x y z => by
    simp only [Prod.dist_eq]
    rw [max_max_max_comm (dist x.1 y.1)]
    exact max_le_max (dist_triangle_max ..) (dist_triangle_max ..)⟩
  have cs := isom.continuous
  refine amp_coarse _ _ fun f hf r hr coarse => ?_
  rw [Amp.push_apply _ (show Continuous (fun x : spool (GL2.map s) => traceDet x.1) from continuous_traceDet.comp continuous_subtype_val) hf,
      Amp.push_apply _ (show Continuous (fun x : GL2 R => traceDet (bfold (GL2.map s) d x)) from continuous_traceDet.comp (continuous_bfold (GL2.continuous_map cs) d)) hf]

  
  let r' := min 1 r
  have r'pos : 0 < r' := lt_min one_pos hr
  let I : Ideal R :=
    { carrier := {x | ‖x‖ < r'}
/- -/ add_mem' := fun {x y} xh yh =>
        (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt xh yh)
      zero_mem' := by simpa
      smul_mem' := fun a x xh =>
        (norm_mul_le a x).trans_lt ((mul_le_of_le_one_left (norm_nonneg x) (ball a)).trans_lt xh) }
  let q := Ideal.Quotient.mk I
  let t : R ⧸ I →+* R ⧸ I :=
    Ideal.Quotient.lift I (q.comp s) (by
      intro x xh
      change q (s x) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      change ‖s x‖ < r'
      rwa [isom.norm_map_of_map_zero (map_zero s)])
  have : Finite (R ⧸ I) :=
    AddSubgroup.quotient_finite_of_isOpen I.toAddSubgroup
      (isOpen_lt continuous_norm continuous_const)
  have link : Function.Semiconj q s t := fun x => by rfl

  have loc (x y : R) : IsUnit (x+y) → IsUnit x ∨ IsUnit y := by
    simp only [locality]
    intro h
    rcases le_max_iff.mp (h ▸ IsUltrametricDist.norm_add_le_max x y) with l | l
    · exact .inl ((ball x).antisymm l)
    · exact .inr ((ball y).antisymm l)
  refine finite_stage s t q dpos hc cs link Ideal.Quotient.mk_surjective unit ?_ loc sep
    A B ma ia mb ib hf ?_
  · intro x hx
    obtain ⟨y',hy⟩ := hx.exists_right_inv
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y'
    have small : ‖1 - x*y‖ < r' :=
      Ideal.Quotient.eq.mp (show q 1 = q (x*y) by rw [map_mul, map_one]; exact hy.symm)
    rcases loc (x*y) (1-x*y) (by simp) with h | h
    · exact (IsUnit.mul_iff.mp h).1
    · exact ((lt_min_iff.mp small).1.ne ((locality _).mp h)).elim
  · intro x y he
    refine coarse _ _ (lt_of_lt_of_le ?_ (min_le_right 1 _))
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    exact max_lt (Ideal.Quotient.eq.mp (congrArg Prod.fst he))
      (Ideal.Quotient.eq.mp (congrArg Prod.snd he))

end Threader

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.Orb -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Spot
open GL2 Amp

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
    (v : Spot K (some p))

open Threader

private lemma int_unit (x : v.int) : IsUnit x ↔ ‖(x : v.F)‖ = 1 := by
  rw [isUnit_iff_exists_inv]
  constructor
  · rintro ⟨y,e⟩
    refine (mem_int.mp x.property).antisymm ?_
    calc
      1 = ‖(x : v.F) * (y : v.F)‖ :=
        (congrArg norm (congrArg Subtype.val e) |>.trans norm_one).symm
      _ ≤ _ := by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (mem_int.mp y.property)
  · intro h
    exact ⟨⟨(x : v.F)⁻¹, mem_int.mpr (by simp [h])⟩, Subtype.ext
      (mul_inv_cancel₀ (norm_pos_iff.mp (h.symm ▸ one_pos)))⟩

private lemma from_int (x : GL2 v.F) :
    (∃ y, GL2.map v.int.subtype y = x) ↔ x ∈ v.ballG := by
  rw [mem_ballG]
  constructor
  · rintro ⟨y,rfl⟩
    rw [det_map]
    exact ⟨mem_int.mp y.a.property, mem_int.mp y.b.property,
      mem_int.mp y.c.property, mem_int.mp y.d.property,
      (v.int_unit _).mp (det y).isUnit⟩
  · rintro ⟨ha,hb,hc,hd,ht⟩
    exact ⟨⟨⟨x.a,mem_int.mpr ha⟩, ⟨x.b,mem_int.mpr hb⟩, ⟨x.c,mem_int.mpr hc⟩,
      ⟨x.d,mem_int.mpr hd⟩, (v.int_unit _).mpr ht⟩, rfl⟩

lemma orb (s : v.F →+* v.F) (hn : ∀ x, ‖s x‖ = ‖x‖) {d : ℕ}
    (unit : ‖(d : v.F)‖ = 1) (pos : 0 < d) (per : ∀ x, s^[d] x = x)
    (sep : ∀ i ∈ Set.Ioo 0 d, ∃ x, ‖x‖ = 1 ∧ ‖x - s^[i] x‖ = 1)
    {J : Subgroup (GL2 v.F)}
    (j : ∀ x, x ∈ J ↔ x ∈ v.ballG ∧ GL2.map s x = x)
    {B : Amp (GL2 v.F)} (b : B.Avg J) :
    (Amp.sub v.ballG).push (stamp s d) = B.push traceDet := by
  let r : v.int →+* v.int :=
    (s.comp v.int.subtype).codRestrict v.int (fun x =>
      mem_int.mpr ((hn x).le.trans (mem_int.mp x.property)))
  let q := v.int.subtype
  have link : Function.Semiconj q r s := fun _ => rfl
  have qi : Function.Injective q := Subtype.val_injective
  have iso : Isometry s := AddMonoidHomClass.isometry_of_norm _ hn
  have ir : Isometry r := fun x y => iso (q x) (q y)
  have lock (x) : GL2.map q (GL2.map r x) = GL2.map s (GL2.map q x) := rfl
  have cq : Continuous q := continuous_subtype_val
  have : CompactSpace v.int := isCompact_iff_compactSpace.mp v.int_compact
  have : CompactSpace (GL2 v.int) :=
    GL.closedEmbedding_coords.compactSpace
  let H := spool (GL2.map r)
  have : CompactSpace H := isCompact_iff_compactSpace.mp
    (show IsClosed (H : Set (GL2 v.int)) from
      isClosed_eq (GL2.continuous_map ir.continuous) continuous_id).isCompact

  have a : Amp.sub v.ballG = (haar _).push (GL2.map q) := by
    have eq : Subgroup.map (GL2.map q) ⊤ = v.ballG := by
      ext
      rw [← v.from_int, Subgroup.mem_map]
      simp [q]
    exact (avg_sub v.ballG_compact).unique
      (eq ▸ avg_haar.push (GL2.continuous_map cq))

  let down := (GL2.map q).comp H.subtype
  have cd : Continuous down := (GL2.continuous_map cq).comp continuous_subtype_val
  have be : B = (haar _).push down := by
    have eq : Subgroup.map down ⊤ = J := by
      ext y
      rw [j, ← v.from_int]
      constructor
      · rintro ⟨⟨x,(hx : GL2.map r _ = _)⟩,-,rfl⟩
        refine ⟨⟨x,rfl⟩, (lock x).symm.trans ?_⟩
        rw [hx]; rfl
      · rintro ⟨⟨x,rfl⟩,hx⟩
        exact ⟨⟨x, GL2.map_injective _ qi ((lock x).trans hx)⟩, trivial, rfl⟩
    exact b.unique (eq ▸ avg_haar.push cd)

  have loom : (haar H).push (fun x => traceDet x.1) =
      (haar _).push (stamp r d) := by
    have ju y : IsUnit y ↔ ‖q y‖ = 1 := v.int_unit _
    refine compact_loom (R := v.int) (fun x => (mem_int (v := v)).mp x.property) v.int_unit r ir pos
      (fun x => qi ((link.iterate_right d x).trans (per _))) ?_ ?_ _ _
      avg_haar.mass (fun x => avg_haar.left x trivial)
      avg_haar.mass (fun x => avg_haar.left x trivial)
    · rw [ju]
      rwa [map_natCast]
    · intro i hi
      obtain ⟨x,hx,ex⟩ := sep i hi
      refine ⟨⟨x,mem_int.mpr hx.le⟩,(ju _).mpr ?_⟩
      rw [map_sub, link.iterate_right i]
      exact ex

  have l := congrArg (Amp.push (Prod.map q q)) loom.symm
  have cp : Continuous (Prod.map q q) := cq.prodMap cq
  rw [push_push _ (continuous_stamp _ _ ir.continuous) cp,
      push_push _ (show Continuous (fun x : spool (GL2.map r) => traceDet x.1) from continuous_traceDet.comp continuous_subtype_val) cp] at l
  simp_rw [stamp, ← traceDet_map, glmap_bfold _ q link] at l
  rw [a, be, push_push _ (GL2.continuous_map cq) (continuous_stamp _ _ iso.continuous),
    push_push _ cd continuous_traceDet]
  exact l

end Spot

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.Kerf -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology

namespace Flight

open IsUltrametricDist
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (t : Flight K L) {p : Nat.Primes} (good : Good L p) {v : Spot K (some p)}
include good

lemma lt_of_good : t.d < p.val :=
  lt_of_le_of_lt (by rw [t.finrank]; exact Nat.le_mul_of_pos_left _ Module.finrank_pos)
    good.large

lemma norm_d_of_good (w : Spot L (some p)) : ‖(t.d : w.F)‖ = 1 := by
  rw [← map_natCast (algebraMap (Ground (some p)) w.F), norm_algebraMap']
  exact Padic.norm_natCast_eq_one_iff.mpr
    ((p.prop.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt t.prime.pos (t.lt_of_good good))))

private lemma separates (w : Spot L (some p)) (s : w.F ≃+* w.F)
    (per : s ^ t.d = 1) (hne : s ≠ 1) (norm : ∀ x, ‖s x‖ = ‖x‖) :
    ∃ x, ‖x‖ = 1 ∧ ‖x - s x‖ = 1 := by
  obtain ⟨x, hx⟩ : ∃ x, ‖x - s x‖ = 1 := by
    obtain ⟨x,hx⟩ := not_forall.mp (mt RingEquiv.ext hne)
    obtain ⟨n,en⟩ := good.norm_zpow w (sub_ne_zero.mpr (show x ≠ s x from Ne.symm hx))
    refine ⟨x / (p.val : w.F)^n, ?_⟩
    rw [map_div₀, map_zpow₀, map_natCast, ← sub_div, norm_div, norm_zpow, en,
      div_self (ne_of_gt (zpow_pos w.norm_p_pos _))]
  let y := x - s x
  refine ⟨y, hx, le_antisymm ?_ ?_⟩
  · rw [sub_eq_add_neg]
    exact (norm_add_le_max ..).trans (max_le hx.le (by rw [norm_neg, norm]; exact hx.le))
  by_contra! hy
  have step (n : ℕ) : ‖x - (s^n) x - n * y‖ < 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have e :
          x - (s^(n+1)) x - n.succ * y =
            s (x - (s^n) x - n*y) + -(n * (y - s y)) := by
        rw [map_sub, map_mul, map_natCast, map_sub, Nat.cast_succ, pow_succ']
        change x - s ((s^n) x) - _ = _
        dsimp only [y]
        ring
      rw [e]
      refine (norm_add_le_max ..).trans_lt (max_lt (by rwa [norm]) ?_)
      rw [norm_neg, norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_le_one _ _)) hy
  have := step t.d
  simp [per, y, t.norm_d_of_good good, hx] at this

lemma localJob_separates {w : Spot L (some p)} (h : w.under t.i = v) (hs : ¬ t.Split v)
    (i : ℕ) (hi : i ∈ Set.Ioo 0 t.d) :
    ∃ x : w.F, ‖x‖ = 1 ∧ ‖x - (t.localJob h hs)^[i] x‖ = 1 := by
  let s := t.localσ h hs
  have hp (j : ℕ) (x : w.F) :
      (t.localJob h hs)^[j] x = (s^j) x := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ']
      exact (t.localσ_apply h hs _).symm
  simp_rw [hp]
  have ord : orderOf s = t.d := t.localσ_order h hs
  apply t.separates good
  · rw [pow_right_comm, ← ord, pow_orderOf_eq_one, one_pow]
  · intro e
    exact Nat.not_dvd_of_pos_of_lt hi.1 hi.2 (ord ▸ orderOf_dvd_of_pow_eq_one e)
  · intro x
    rw [← hp]
    exact (Function.Semiconj.iterate_right
      (show Function.Semiconj norm (t.localJob h hs) id from fun _ => Spot.map_norm ..) i x).trans (by simp)

end Flight

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.OrbMatch -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Flight
open GL2 Amp

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (t : Flight K L) {p : Nat.Primes} (good : Good L p)
    {v : Spot K (some p)} {w : Spot L (some p)}
    (h : w.under t.i = v) (hs : ¬ t.Split v)

private lemma gl_fix (x : GL2 w.F) :
    GL2.map (t.localJob h hs) x = x ↔ ∃ y, Spot.mapG t.i h y = x := by
  constructor
  · intro hx
    obtain ⟨a,ha⟩ := (t.localJob_fixed h hs _).mp (congrArg a hx)
    obtain ⟨b,hb⟩ := (t.localJob_fixed h hs _).mp (congrArg b hx)
    obtain ⟨c,hc⟩ := (t.localJob_fixed h hs _).mp (congrArg c hx)
    obtain ⟨d,hd⟩ := (t.localJob_fixed h hs _).mp (congrArg GL2.d hx)
    refine ⟨⟨a,b,c,d,?_⟩, GL2.ext ha hb hc hd⟩
    rw [isUnit_iff_ne_zero, ← map_ne_zero (Spot.map t.i h),
      map_sub, map_mul, map_mul, ha, hb, hc, hd]
    exact x.unit.ne_zero
  · rintro ⟨x,rfl⟩
    apply GL2.ext <;> exact t.localJob_i ..

include good

lemma orb :
    (Amp.sub w.ballG).push (stamp (t.localJob h hs) t.d) =
      (Amp.sub v.ballG).push (fun x => traceDet (Spot.mapG t.i h x)) := by
  rw [← push_push _ (Spot.continuous_mapG ..) continuous_traceDet]
  refine w.orb _ (fun _ => Spot.map_norm ..) (t.norm_d_of_good good w)
    t.prime.pos (t.localJob_d h hs) (t.localJob_separates good h hs)
    (fun x => ?_) ((avg_sub v.ballG_compact).push (Spot.continuous_mapG ..))
  rw [t.gl_fix h hs, Subgroup.mem_map]
  exact ⟨by rintro ⟨y,hy,rfl⟩; exact ⟨(Spot.mapG_ballG t.i h).mpr hy,y,rfl⟩,
    by rintro ⟨hy,y,rfl⟩; exact ⟨y,(Spot.mapG_ballG t.i h).mp hy,rfl⟩⟩

include h hs in
theorem eK_inert : t.Matches w.eK v.eK :=
  t.matches_nonsplit h hs (t.orb good h hs)

end Flight

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.Paired -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Flight
open GL2 Amp

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (t : Flight K L) {p : Nat.Primes} (good : Good L p)
    {v : Spot K (some p)} {w : Spot L (some p)}
    (h : w.under t.i = v) (hs : ¬ t.Split v)

lemma inert_ratchet : w.Ratchet (t.localJob h hs) t.d :=
  ⟨t.prime.pos,fun _ => Spot.map_norm ..,t.localJob_d h hs⟩

include good h hs

lemma match_dye : w.dye (t.localJob h hs) t.d =
    (v.dye (RingHom.id _) 1).push (Spot.map t.i h) := by
  have z := congrArg (Amp.push Prod.snd) (t.orb good h hs)
  rw [push_push _ (continuous_stamp _ _ (t.inert_ratchet h hs).cont) continuous_snd,
    push_push _ (show Continuous (fun x => traceDet (Spot.mapG t.i h x)) from continuous_traceDet.comp (Spot.continuous_mapG t.i h)) continuous_snd] at z
  simp only [Spot.dye, stamp_one]
  rw [z, push_push _ (show Continuous (fun x : GL2 v.F => (traceDet x).2) from continuous_snd.comp continuous_traceDet) (Spot.continuous_map t.i h)]
  simp only [traceDet_map, Prod.map_snd]

lemma match_sprint (m k : ℕ) (hm : 0 < m) :
    t.Matches (w.liftSprint m k) (v.liftSprint (t.d*m) (t.d*k)) := by
  apply t.matches_nonsplit h hs
  let f := Spot.map t.i h
  have c : Continuous f := Spot.continuous_map t.i h
  simp only [traceDet_map]
  rw [(t.inert_ratchet h hs).sprint_stamp m k hm, t.match_dye good h hs,
      prod_push _ _ c c, push_push _ (show Continuous (fun z : v.F × v.F => (f z.1, f z.2)) from c.prodMap c) (w.brass_cont (t.d*m) (t.d*k)),
      ← push_push _ continuous_traceDet (c.prodMap c),
      v.sprint_plain _ _ (Nat.mul_pos t.prime.pos hm), push_push _ (v.brass_cont (t.d*m) (t.d*k)) (c.prodMap c)]
  congr 1
  ext <;> simp [Spot.brass]

lemma match_CI (n : ℕ) (hn : 0 < n) : t.Matches (w.CI 1 n) (v.CI t.d n) := by
  have e : w.size = v.size ^ t.d := by
    rw [Spot.size, Spot.size, t.deg h, stretch, ite_eq_right hs, pow_mul]
  have r : w.rootQ = v.rootQ ^ t.d := by
    rw [Spot.rootQ, Spot.rootQ, e, Nat.cast_pow, ← Complex.ofReal_pow]
    congr 1
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), pow_right_comm, Real.sq_sqrt (by positivity)]
  rw [Spot.CI_lift, Spot.CI_lift, one_mul, one_mul, pow_one, r, e, Nat.cast_pow,
    ← inv_pow, ← pow_mul, ← pow_mul]
  exact Matches.sub
    (Matches.smul _ (by simpa using t.match_sprint good h hs (n+2) 0 (by omega)))
    (Matches.smul _ (by simpa using t.match_sprint good h hs n 1 hn))

end Flight

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.Within -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Spot
open GL2 Amp

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
    (v : Spot K (some p))

private lemma post_local (A : Amp (GL2 v.F)) :
    (A.push v.place.postG).Local {v.place} :=
  (A.within_univ.push _).mono (by
    rintro _ ⟨x,-,rfl⟩ w h
    exact Place.readG_postG_of_ne h x)

lemma eK_local : v.eK.Local {v.place} := v.post_local _

lemma eI_local : v.eI.Local {v.place} := v.post_local _

lemma Z_local : v.Z.Local {v.place} := by
  apply Local.point
  rw [P, ← Place.postG_scalar]
  exact fun w h => Place.readG_postG_of_ne h _

private lemma diag_local : (point (diagA v.P)).Local {v.place} := by
  apply Local.point
  rw [P, ← Place.postG_diagA]
  exact fun w h => Place.readG_postG_of_ne h _

lemma T_local : v.T.Local {v.place} :=
  ((v.eK_local.mul v.diag_local).mul v.eK_local).smul _

lemma U_local : v.U.Local {v.place} :=
  ((v.eI_local.mul v.diag_local).mul v.eI_local).smul _

lemma CI_local (k n : ℕ) : (v.CI k n).Local {v.place} :=
  ((v.U_local.pow _).sub (((v.Z_local.pow _).mul (v.U_local.pow _)).smul _)).mul v.eI_local

lemma adams_local (n : ℕ) : (adams n v.T v.Z).Local {v.place} := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [adams_zero, show (2 : Amp (GL2 (Ade K))) = 1 + 1 from one_add_one_eq_two.symm]
    exact (Local.one _).add (Local.one _)
  | one => rw [adams_one]; exact v.T_local
  | more n h h' =>
    rw [adams_add_two]
    exact (v.T_local.mul h').sub (v.Z_local.mul h)

lemma CS_local (k n : ℕ) : (v.CS k n).Local {v.place} :=
  ((v.adams_local _).sub (((v.Z_local.pow _).mul (v.adams_local _)).smul _)).mul v.eK_local

end Spot

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.Law -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

def Spot.Far {p : Nat.Primes} (w : Spot E (some p)) (n : ℕ) (x : Ade E × Ade E) : Prop :=
  (p.val : ℝ)^n * ‖w.place.read x.2‖ ≤ ‖w.place.read x.1‖^2

structure Flight.FinitePair (t : Flight F E) {p : Nat.Primes}
    (v : Spot F (some p)) (w : Spot E (some p)) : Prop where
  eK : t.Matches w.eK v.eK
  CI (n : ℕ) (hn : 0 < n) : t.Matches (w.CI 1 n) (v.CI t.d n)
  CS (n : ℕ) (hn : 0 < n) : t.Matches (w.CS 1 n) (v.CS t.d n)
  escapeUp (n : ℕ) (hn : 0 < n) :
    (w.CI 1 n).Within {g | Rooted {w.place} g ∧ w.Far n (t.castUp g)}
  escapeDown (n : ℕ) (hn : 0 < n) :
    (v.CI t.d n).Within {g | Rooted {v.place} g ∧ w.Far n (t.castDown g)}

class FiniteLaw : Prop where
  pair {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (t : Flight K L) {p : Nat.Primes}
    (good : Good L p) {v : Spot K (some p)} {w : Spot L (some p)}
    (h : w.under t.i = v) (hs : ¬ t.Split v) :
    t.FinitePair v w

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.Exit -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Spot
open GL2 Amp

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
    (v : Spot K (some p))

lemma oe_dye : (v.dye (RingHom.id _) 1).Within {x | ‖x‖ = 1} := by
  simp only [dye, stamp_one]
  refine ((sub_within _).push _).mono ?_
  rintro _ ⟨x,hx,rfl⟩
  exact (mem_ballG.mp hx).2.2.2.2

private lemma far_brass (m k n : ℕ) (hm : 0 < m) (le : n ≤ m)
    (x y : v.F) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (p.val : ℝ)^n * ‖(v.brass m k (x,y)).2‖ ≤ ‖(v.brass m k (x,y)).1‖^2 := by
  let a := (p.val : v.F)^k * (p.val : v.F)^m * x
  let b := (p.val : v.F)^k * y
  have na : ‖a‖ = ‖(p.val : v.F)‖^k * ‖(p.val : v.F)‖^m := by simp [a,hx]
  have nb : ‖b‖ = ‖(p.val : v.F)‖^k := by simp [b,hy]
  have lt : ‖a‖ < ‖b‖ := by
    rw [na,nb]
    exact mul_lt_of_lt_one_right (pow_pos v.norm_p_pos _)
      (pow_lt_one₀ v.norm_p_pos.le v.norm_p_lt_one hm.ne')
  have ge : ‖b‖ ≤ ‖a+b‖ := by
    have := IsUltrametricDist.norm_add_le_max (-a) (a+b)
    rw [neg_add_cancel_left, norm_neg, le_max_iff] at this
    exact this.resolve_left lt.not_ge
  change _ * ‖a * b‖ ≤ ‖a+b‖^2
  have lp : (1 : ℝ) < p.val := by exact_mod_cast p.prop.one_lt
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ lp.le le) (norm_nonneg _)).trans
    (le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) ge 2))
  rw [norm_mul, sq, ← mul_assoc, na, nb, mul_comm (_^k) (_^m), ← mul_assoc,
    norm_p, inv_pow, mul_inv_cancel₀ (pow_pos (one_pos.trans lp) _).ne', one_mul]

lemma far_traceDet (m k n : ℕ) (hm : 0 < m) (le : n ≤ m) :
    ((v.sprint m k).push traceDet).Within {z | (p.val : ℝ)^n * ‖z.2‖ ≤ ‖z.1‖^2} := by
  rw [v.sprint_plain m k hm]
  apply ((v.oe_dye.prod v.oe_dye).push _).mono
  rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
  exact v.far_brass m k n hm le x y hx hy

lemma closed_far (n) : IsClosed {z | v.Far n z} :=
  isClosed_le (continuous_const.mul (v.place.continuous_read.comp continuous_snd).norm)
    ((v.place.continuous_read.comp continuous_fst).norm.pow 2)

lemma sprint_escape {X : Type*} [TopologicalSpace X] [T4Space X]
    {p : GL2 (Ade K) → X} (cp : Continuous p)
    {s : Set X} (hs : IsClosed s) {m k : ℕ}
    (u : ((v.liftSprint m k).push p).Within s) :
    (v.liftSprint m k).Within {g | Rooted {v.place} g ∧ p g ∈ s} := by
  rw [liftSprint, push_push _ v.place.continuous_postG cp] at u
  apply (((v.sprint_bright m k).reflect (cp.comp v.place.continuous_postG) hs u).push _).mono
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨fun z hz => Place.readG_postG_of_ne hz _,hx⟩

end Spot

namespace Flight
open GL2 Amp

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (t : Flight K L) {p : Nat.Primes} (good : Good L p)
    {v : Spot K (some p)} {w : Spot L (some p)}
    (h : w.under t.i = v) (hs : ¬ t.Split v)

include h hs

private lemma sprint_down (m k n : ℕ) (hm : 0 < m) (le : n ≤ m) :
    ((v.liftSprint m k).push t.castDown).Within {z | w.Far n z} := by
  rw [Spot.liftSprint, push_push _ v.place.continuous_postG t.continuous_castDown]
  let f (x : v.F × v.F) :=
    w.place.plate (Prod.map (Spot.map t.i h) (Spot.map t.i h) x)
  have eq (x) : t.castDown (v.place.postG x) = f (traceDet x) :=
    (t.castDown_post h hs x).trans (congrArg _ (traceDet_map ..))
  simp_rw [eq]
  rw [← push_push _ continuous_traceDet (show Continuous f from w.place.plate_cont.comp ((Spot.continuous_map t.i h).prodMap (Spot.continuous_map t.i h)))]
  apply ((v.far_traceDet m k n hm le).push _).mono
  rintro _ ⟨⟨a,b⟩,hx,rfl⟩
  simpa [Spot.Far,f,Place.plate] using hx

lemma escape_down (n : ℕ) (hn : 0 < n) :
    (v.CI t.d n).Within {g | Rooted {v.place} g ∧ w.Far n (t.castDown g)} := by
  have u (m k) (le : n ≤ m) := v.sprint_escape t.continuous_castDown (w.closed_far n)
    (t.sprint_down h hs m k n (hn.trans_le le) le)
  rw [Spot.CI_lift]
  have a (m) : m ≤ t.d * m := Nat.le_mul_of_pos_left _ t.prime.pos
  exact ((u _ _ ((Nat.le_add_right n 2).trans (a _))).smul _).sub
    ((u _ _ (a _)).smul _)

include good

lemma escape_up (n : ℕ) (hn : 0 < n) :
    (w.CI 1 n).Within {g | Rooted {w.place} g ∧ w.Far n (t.castUp g)} := by
  have u (m k) (le : n ≤ m) :
      (w.liftSprint m k).Within {g | Rooted {w.place} g ∧ w.Far n (t.castUp g)} := by
    apply w.sprint_escape t.continuous_castUp (w.closed_far n)
    have eq := t.match_sprint good h hs m k (hn.trans_le le)
    rw [Matches] at eq
    rw [eq]
    exact t.sprint_down h hs _ _ _ (Nat.mul_pos t.prime.pos (hn.trans_le le))
      (le.trans (Nat.le_mul_of_pos_left _ t.prime.pos))
  rw [Spot.CI_lift, one_mul, one_mul]
  exact ((u _ _ (Nat.le_add_right n 2)).smul _).sub ((u _ _ le_rfl).smul _)

end Flight

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.Reel -/
section
section

namespace OAI.NumberTheory.RankCircuits.LT

variable {R : Type*} [Ring R]

private abbrev Law (t z : R) (P : ℕ → R) : Prop :=
  ∀ n, P (n+2) = t * P (n+1) - z * P n

private theorem diffLaw {t z r : R} {P : ℕ → R} (h : Law t z P)
    (hr : ∀ x, Commute r x) : Law t z (fun n => P (n+2) - r * P n) := by
  intro n
  dsimp only
  rw [h (n+2)]
  change t * P (n+3) - z * P (n+2) - r * P (n+2) =
    t * (P (n+3) - _) - _
  conv => lhs; rhs; rw [h, mul_sub, (hr t).left_comm, (hr z).left_comm]
  rw [mul_sub, mul_sub, sub_sub_sub_comm]

private theorem relate {e t z b : R} (hz : ∀ x, Commute z x) (hb : ∀ x, Commute b x)
    (P C : ℕ → R) (p : Law t z P) (c : Law t z C)
    (p0 : P 0 = (1 + b) * e) (c0 : C 0 = 2 * e)
    (p1 : P 1 = t * e) (c1 : C 1 = t * e) (n : ℕ) :
    P (n+2) - z * P n = C (n+2) - z * b * C n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [p, c, p0, c0, Nat.zero_add, p1, c1, mul_assoc z b]
    simp only [two_mul, add_mul, one_mul, mul_add]
    abel
  | one =>
    rw [p, c, p 0, c 0, p0, c0, p1, c1,
      mul_sub, mul_sub, (hz t).symm.left_comm, (hz t).symm.left_comm,
      mul_assoc z b, (hb t).left_comm]
    simp only [two_mul, add_mul, one_mul, mul_add]
    abel
  | more n h h' =>
    refine (diffLaw p hz n).trans (Eq.trans ?_
      (diffLaw c (fun x => (hz x).mul_left (hb x)) n).symm)
    dsimp only
    rw [h, h']

variable {M : Type*} [AddCommGroup M]

private theorem telescope (τ : R →+ M) (D E : ℕ → R) (r : R) (hr : ∀ x, Commute r x)
    (h : ∀ c, (∀ x, Commute c x) → ∀ n, τ (c * (D (n+2) - r * D n)) =
      τ (c * (E (n+2) - r * E n)))
    (n k : ℕ) :
    τ (D (n+2*k) - r ^ k * D n) = τ (E (n+2*k) - r ^ k * E n) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [show n + 2 * (k+1) = n + 2 + 2*k by omega]
    have factor (a b d : R) : τ (a - r ^ (k+1) * d) =
        τ (a - r ^ k * b) + τ (r ^ k * (b - r * d)) := by
      rw [← map_add, mul_sub, pow_succ, mul_assoc, ← add_sub_assoc, sub_add_cancel]
    rw [factor _ (D (n+2)), factor _ (E (n+2)), ih, h _ (fun x => (hr x).pow_left k)]







theorem cocenter_reel (τ : R →+ M) (e f t u z b : R)
    (hz : ∀ x, Commute z x) (hb : ∀ x, Commute b x)
    (ee : e * e = e) (ef : e * f = e) (uf : u * f = u)
    (compress : ((1 + b) * e) * u * e = t * e)
    (rank : u * u - z * b * f = u * ((1 + b) * e) * u - z * ((1 + b) * e))
    (cyce : ∀ x, τ (e * x) = τ (x * e))
    (cycu : ∀ x, τ (u * x) = τ (x * u))
    (n k : ℕ) :
    τ ((u ^ (n+2*k) - (z * b)^k * u^n) * f) =
      τ ((adams (n+2*k) t z - (z * b)^k * adams n t z) * e) := by
  rw [sub_mul, sub_mul, mul_assoc, mul_assoc ((z*b)^k)]
  refine telescope τ (fun i => u^i * f) (fun i => adams i t z * e)
    _ (fun x => (hz x).mul_left (hb x)) ?_ n k
  let a := (1 + b) * e
  have ae : a * e = a := by unfold a; rw [mul_assoc, ee]
  have qa (x) : Commute (1 + b) x := (Commute.one_left x).add_left (hb x)
  change a * _ * _ = _ at compress
  
  have half : a * (u * u) = t * (a * u) - z * a := by
    have qa' : a * a = (1 + b) * a := (qa a).symm.left_comm e |>.trans (by rw [ae])
    have tu : a * u * a = t * a := (qa (a*u)).symm.left_comm e |>.trans (by
      rw [compress]
      exact (qa t).left_comm e)
    rw [sub_eq_iff_eq_add.mp rank, mul_add, mul_sub]
    change a * (u * a * u) - a * (z * a) + _ = _
    rw [← mul_assoc a, ← mul_assoc a, tu, (hz a).symm.left_comm, qa',
      mul_assoc z b, (hz a).symm.left_comm, (hb a).symm.left_comm]
    have af : a * f = a := by unfold a; rw [mul_assoc, ef]
    rw [af, mul_assoc, add_mul, one_mul, mul_add]
    abel

  
  
  let P (i) := a * u^i * e
  have p : Law t z P := by
    intro i
    dsimp only [P]
    rw [add_comm i 2, pow_add, sq, ← mul_assoc a, half, pow_succ']
    simp only [mul_assoc, sub_mul]
  have q := relate hz hb P (fun i => adams i t z * e) p
    (by intro i; dsimp; rw [adams_add_two, sub_mul, mul_assoc, mul_assoc])
    (by simp [P, ae]; rfl) (by simp) (by simpa [P] using compress) (by simp)

  
  have cycle (d : R) (hd : ∀ x, Commute d x) (i : ℕ) :
      τ (d * u^i * a) = τ (d * P i) := by
    have slide (x : R) : τ (x * e) = τ (e * (x * e)) := by
      rw [cyce, mul_assoc, ee]
    dsimp only [P, a]
    rw [← mul_assoc, slide, ← mul_assoc e, mul_assoc d, (hd e).symm.left_comm,
      (qa _).symm.eq, (qa e).symm.left_comm]
    simp only [mul_assoc]
  intro c hc i
  rw [← q i]
  have pair :
      u^(i+2) * f - z * b * (u^i * f) =
      u^i * u * a * u - z * (u^i * a) := by
    rw [pow_add, sq, mul_assoc, mul_assoc, uf,
      ((hz _).mul_left (hb _)).left_comm,
      ← mul_sub, rank, mul_sub,
      (hz _).symm.left_comm, ← mul_assoc, ← mul_assoc]
  rw [pair, mul_sub, map_sub, mul_sub, map_sub]
  congr 1
  · rw [← mul_assoc c, ← cycu, (hc u).symm.left_comm, ← mul_assoc u,
      ← pow_succ, ← pow_succ', ← mul_assoc, cycle _ hc]
  · rw [← mul_assoc c, ← mul_assoc, cycle _ (fun x => (hc x).mul_left (hz x)), mul_assoc]

end OAI.NumberTheory.RankCircuits.LT
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.Reed -/
section
section

namespace OAI.NumberTheory.RankCircuits.LT

variable {R : Type*} [Ring R] [Algebra ℂ R]
variable {M : Type*} [AddCommGroup M]







theorem cocenter_reed (τ : R →+ M) (e f t u z d w s : R) (r q : ℂ)
    (hr : r ≠ 0) (sq : r^2 = q)
    (hz : ∀ x, Commute z x)
    (ee : e * e = e) (ef : e * f = e) (fe : f * e = e) (ff : f * f = f)
    (fw : Commute f w) (ww : w * w = z) (sw : s * w = d)
    (es : e * s = e)
    (ut : u = r • (f * d * f))
    (tt : t = (r + r⁻¹) • (e * d * e))
    (cosets : (q + 1) • e = f + q • (f * s * f))
    (cyce : ∀ x, τ (e * x) = τ (x * e))
    (cycu : ∀ x, τ (u * x) = τ (x * u))
    (k n : ℕ) :
    τ ((u ^ (k*(n+2)) - q⁻¹^k • (z^k * u^(k*n))) * f) =
      τ ((adams (k*(n+2)) t z - q⁻¹^k • (z^k * adams (k*n) t z)) * e) := by
  have q0 : q ≠ 0 := sq ▸ pow_ne_zero _ hr
  let b := algebraMap ℂ R q⁻¹
  have br (x : R) : b * x = q⁻¹ • x := (Algebra.smul_def ..).symm
  have ar : (1 + b) * e = (q⁻¹ + 1) • e := by rw [add_mul, one_mul, br, add_smul, one_smul, add_comm]
  have zr (x : R) : q⁻¹^k • (z^k * x) = (z*b)^k * x := by
    rw [(hz b).eq, (hz b).symm.mul_pow, Algebra.smul_def, map_pow, mul_assoc]
  have uf : u * f = u := by rw [ut, smul_mul_assoc, mul_assoc, ff]
  rw [show k*(n+2) = k*n+2*k by rw [mul_add, mul_comm k 2], zr, zr]
  refine cocenter_reel _ _ _ _ _ _ _ hz (Algebra.commutes q⁻¹) ee ef uf ?_ ?_ cyce cycu _ _
  · rw [ar, ut, tt, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, mul_assoc _ e e, ee,
      mul_smul_comm, smul_mul_assoc, smul_smul,
      show (q⁻¹ + 1) * r = r + r⁻¹ by rw [← sq]; field_simp; ring,
      ← mul_assoc e, ← mul_assoc e, ef, mul_assoc _ f, fe]
  let a := (1+b)*e
  let h := f*s*f
  have ah : a - b*f = h := by
    unfold a
    rw [ar, br, show q⁻¹+1 = q⁻¹*(q+1) by field_simp; ring,
      ← smul_smul, cosets, ← smul_sub, add_sub_cancel_left, inv_smul_smul₀ q0]
  have uh : u = r • (h * w) := by
    unfold h
    rw [ut, mul_assoc _ f, fw.eq, ← mul_assoc, mul_assoc f s w, sw]
  have aa : a*h = a := by
    unfold h a
    rw [mul_assoc, ← mul_assoc e, ← mul_assoc e, ef, es, ef]
  have step : a*u-u = r⁻¹ • (f*w) := by
    rw [uh, mul_smul_comm, ← mul_assoc, aa, ← smul_sub, ← sub_mul,
      sub_eq_of_eq_add' (sub_eq_iff_eq_add.mp ah), br, smul_mul_assoc, smul_smul,
      show r*q⁻¹ = r⁻¹ by rw [← sq]; field_simp]
  change u * u - z * b * f = u * a * u - z * a
  symm
  rw [sub_eq_sub_iff_sub_eq_sub, mul_assoc, ← mul_sub, step, mul_smul_comm,
    ← mul_assoc u, uf, uh, smul_mul_assoc, inv_smul_smul₀ hr, mul_assoc, ww,
    mul_assoc z, ← mul_sub, ah, (hz h).eq]

end OAI.NumberTheory.RankCircuits.LT
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.Natural -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Spot
open GL2 Amp

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    {p : Nat.Primes} {v : Spot K (some p)}

section
variable {w : Spot L (some p)} (f : K →+* L) (h : w.under f = v) (e : v.deg = w.deg)

lemma map_pi : mapU f h v.pi = w.pi := by ext; simp

section
variable (ρ : GL2 (Ade K) →* GL2 (Ade L)) (c : Continuous ρ)
    (k : ∀ x, ρ (v.place.postG x) = w.place.postG (mapG f h x))

include k in
private lemma diag_nat : ρ (diagA v.P) = diagA w.P := by
  rw [P, ← Place.postG_diagA, k, map_diagA]
  change w.place.postG (diagA (mapU f h _)) = _
  rw [map_pi, Place.postG_diagA, P]

include c k e

private lemma sub_nat {S : Subgroup (GL2 v.F)} {J : Subgroup (GL2 w.F)}
    (compact : IsCompact (S : Set (GL2 v.F)))
    (j : ∀ x, mapG f h x ∈ J ↔ x ∈ S) :
    ((Amp.sub S).push v.place.postG).push ρ =
      (Amp.sub J).push w.place.postG := by
  have eq : S.map (mapG f h) = J := by
    ext y
    exact ⟨by rintro ⟨x,hx,rfl⟩; exact (j x).mpr hx,
      by obtain ⟨x,rfl⟩ := mapG_surj_deg f h e y; exact fun hy => ⟨x, (j x).mp hy, rfl⟩⟩
  rw [← eq, ← sub_push_map compact (continuous_mapG ..),
    push_push _ v.place.continuous_postG c,
    push_push _ (continuous_mapG ..) w.place.continuous_postG]
  simp only [k]

lemma eK_nat : v.eK.push ρ = w.eK :=
  sub_nat f h e ρ c k v.ballG_compact (fun _ => mapG_ballG ..)

lemma T_nat : v.T.push ρ = w.T := by
  have a : v.rootQ = w.rootQ := by simp [rootQ, size, e]
  rw [T, push_smul, push_mul _ _ c, push_mul _ _ c, push_point c,
    eK_nat f h e ρ c k, diag_nat f h ρ k, a, T]

lemma eI_nat : v.eI.push ρ = w.eI :=
  sub_nat f h e ρ c k v.iw_compact (fun x => by rw [mem_iw, mem_iw, mapG_ballG]; simp)

lemma U_nat : v.U.push ρ = w.U := by
  have a : v.rootQ = w.rootQ := by simp [rootQ, size, e]
  rw [U, push_smul, push_mul _ _ c, push_mul _ _ c, push_point c,
    eI_nat f h e ρ c k, diag_nat f h ρ k, a, U]

end

include e

lemma eK_split_push :
    v.eK.push (fun x => w.place.postG (mapG f h (v.place.readG x))) = w.eK :=
  eK_nat f h e (w.place.postG.comp ((mapG f h).comp v.place.readG))
    (w.place.continuous_postG.comp ((continuous_mapG ..).comp v.place.continuous_readG))
    (fun x => congrArg w.place.postG (congrArg (mapG f h) (v.place.readG_postG x)))

lemma T_split_push :
    v.T.push (fun x => w.place.postG (mapG f h (v.place.readG x))) = w.T :=
  T_nat f h e (w.place.postG.comp ((mapG f h).comp v.place.readG))
    (w.place.continuous_postG.comp ((continuous_mapG ..).comp v.place.continuous_readG))
    (fun x => congrArg w.place.postG (congrArg (mapG f h) (v.place.readG_postG x)))

end

variable {w : Spot K (some p)} (f : K →+* K) (h : w.under f = v)
include h

lemma eK_auto : v.eK.push (Ade.mapG f) = w.eK :=
  eK_nat f h (deg_endo f h) _ (Ade.continuous_mapG f) (mapG_post_endo f h)

lemma T_auto : v.T.push (Ade.mapG f) = w.T :=
  T_nat f h (deg_endo f h) _ (Ade.continuous_mapG f) (mapG_post_endo f h)

lemma eI_auto : v.eI.push (Ade.mapG f) = w.eI :=
  eI_nat f h (deg_endo f h) _ (Ade.continuous_mapG f) (mapG_post_endo f h)

lemma U_auto : v.U.push (Ade.mapG f) = w.U :=
  U_nat f h (deg_endo f h) _ (Ade.continuous_mapG f) (mapG_post_endo f h)

end Spot

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.Cocenter -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Spot
open GL2 Amp

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
    (v : Spot K (some p))

variable {M : Type*} [AddCommGroup M]

theorem reel (good : Good K p) (τ : Amp (GL2 (Ade K)) →+ M)
    (cyce : ∀ x, τ (v.eK * x) = τ (x * v.eK))
    (cycu : ∀ x, τ (v.U * x) = τ (x * v.U))
    (k n : ℕ) :
    τ (v.CI k n) = τ (v.CS k n) :=
  cocenter_reed τ _ _ _ _ _ _ _ _ _ _
    v.rootQ_ne_zero v.rootQ_sq v.Z_commute
    v.eK_mul_self v.eK_mul_eI v.eI_mul_eK v.eI_mul_self
    (v.eI_gate good) v.gate_sq_global v.weft_gate_global
    (v.eK_mul_point v.weft_mem) rfl rfl (v.iw_cosets good)
    cyce cycu k n

theorem cocenter (good : Good K p) (τ : Amp (GL2 (Ade K)) →ₗ[ℂ] ℂ)
    (σ : K →+* K) (stable : v.under σ = v)
    (cyc : ∀ A B, A.Local {v.place} → A * v.eI = A → v.eI * A = A →
      A.push (Ade.mapG σ) = A → τ (A*B) = τ (B*A))
    (k n : ℕ) :
    τ (v.CI k n) = τ (v.CS k n) :=
  v.reel good τ.toAddMonoidHom
    (fun x => cyc _ x v.eK_local v.eK_mul_eI v.eI_mul_eK (eK_auto σ stable))
    (fun x => cyc _ x v.U_local v.U_mul_eI v.eI_mul_U (U_auto σ stable)) k n

end Spot

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.Proven -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Flight
open GL2 Amp

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (t : Flight K L) {p : Nat.Primes} (good : Good L p)
    {v : Spot K (some p)} {w : Spot L (some p)}
    (h : w.under t.i = v) (hs : ¬ t.Split v)

include good h hs

lemma match_CS (n : ℕ) (hn : 0 < n) :
    t.Matches (w.CS 1 n) (v.CS t.d n) := by
  have cycu (A B : Amp (GL2 (Ade L))) (e : A.push (Ade.mapG t.job) = A) :
      (A*B).push t.castUp = (B*A).push t.castUp := by
    rw [push_rotate t.continuous_castUp (Ade.continuous_mapG _) t.castUp_mul, e]
  have cycd := push_cyclic t.continuous_castDown t.castDown_mul
  have u := t.nonsplit_job h hs
  unfold Matches
  refine Eq.trans
    (w.reel good (pushLinear t.castUp).toAddMonoidHom
      (fun x => cycu _ x (Spot.eK_auto _ u)) (fun x => cycu _ x (Spot.U_auto _ u)) _ _).symm
    (Eq.trans (t.match_CI good h hs n hn) ?_)
  exact v.reel (good.under t.i) (pushLinear t.castDown).toAddMonoidHom (cycd _) (cycd _) _ _

theorem finite_pair : t.FinitePair v w where
  eK := t.eK_inert good h hs
  CI := t.match_CI good h hs
  CS := t.match_CS good h hs
  escapeUp := t.escape_up good h hs
  escapeDown := t.escape_down h hs

end Flight

theorem finiteLaw : FiniteLaw where
  pair t _ good _ _ h hs := t.finite_pair good h hs

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Geo.Reed -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open XL.Auto
open scoped Matrix

variable {R S : Type} [CommRing R] [CommRing S]

abbrev Pane (R : Type) := Matrix (Fin 2) (Fin 2) R


structure Reed (R : Type) [CommRing R] where
  a : R
  b : R
  unit : IsUnit a
  sep : IsUnit (b^2 + 4*a)

theorem Reed.ext {R : Type} [CommRing R] {x y : Reed R} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; congr
theorem Reed.ext_iff {R : Type} [CommRing R] {x y : Reed R} : x = y ↔ x.a = y.a ∧ x.b = y.b :=
  ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun h => Reed.ext h.1 h.2⟩


namespace Reed

variable (p : Reed R)

def map (j : R →+* S) : Reed S where
  a := j p.a
  b := j p.b
  unit := p.unit.map j
  sep := by simpa [map_ofNat] using p.sep.map j

@[simp] theorem map_a (j : R →+* S) : (p.map j).a = j p.a := rfl
@[simp] theorem map_b (j : R →+* S) : (p.map j).b = j p.b := rfl

def mat : GL2 R := ⟨0,p.a,1,p.b, by simpa using p.unit⟩

theorem traceDet_mat : traceDet p.mat = (p.b,-p.a) := by
  simp [traceDet,GL2.val_det,mat]

theorem map_mat (j : R →+* S) : GL2.map j p.mat = (p.map j).mat := by
  apply GL2.ext <;> simp [mat]


theorem column {x : Pane R} (h : Commute x (GL2.mat p.mat)) :
    x 0 1 = p.a * x 1 0 ∧ x 1 1 = x 0 0 + p.b * x 1 0 := by
  constructor
  · simpa [Matrix.mul_apply,Fin.sum_univ_two,mat] using congrArg (fun y => y 0 0) h.eq
  · simpa [Matrix.mul_apply,Fin.sum_univ_two,mat] using congrArg (fun y => y 1 0) h.eq

theorem commute {x y : GL2 R} (hx : Commute x p.mat) (hy : Commute y p.mat) :
    Commute x y := by
  obtain ⟨xb,xd⟩ := p.column (hx.map GL2.mat)
  obtain ⟨yb,yd⟩ := p.column (hy.map GL2.mat)
  simp only [GL2.mat_01,GL2.mat_10,GL2.mat_11,GL2.mat_00] at *
  unfold Commute SemiconjBy
  apply GL2.ext <;> simp [xb,xd,yb,yd] <;> ring

theorem zero_of_trace {x : Pane R} (h : Commute x (GL2.mat p.mat))
    (ht : x.trace = 0) (hs : (x * GL2.mat p.mat).trace = 0) : x = 0 := by
  obtain ⟨xb,xd⟩ := p.column h
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, mat, xb,xd] at ht hs
  have xa : x 0 0 = 0 := p.sep.mul_right_inj.mp (by
    linear_combination (2*p.a+p.b^2) * ht - p.b * hs)
  have xc : x 1 0 = 0 := p.sep.mul_right_inj.mp (by
    linear_combination 2 * hs - p.b * ht)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [xa,xb,xc,xd]

def torus : Subgroup (GL2 R) where
  carrier := {x | Commute x p.mat}
  one_mem' := Commute.one_left _
  mul_mem' := Commute.mul_left
  inv_mem' := Commute.inv_left

theorem mem {x} : x ∈ p.torus ↔ Commute x p.mat := Iff.rfl

instance : CommGroup p.torus :=
  { (inferInstance : Group p.torus) with
    mul_comm := fun x y => Subtype.ext (p.commute x.2 y.2).eq }

def inc (j : R →+* S) : p.torus →* GL2 S :=
  (GL2.map j).comp p.torus.subtype

theorem closed [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] :
    IsClosed (p.torus : Set (GL2 R)) :=
  isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)

instance [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] [LocallyCompactSpace R] :
    LocallyCompactSpace p.torus := p.closed.locallyCompactSpace

end Reed

end OAI.NumberTheory.RankCircuits.LT.Geo
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Geo.Prism -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open XL.Auto
open scoped Matrix

variable {R S : Type} [CommRing R] [CommRing S]

open Polynomial


def Prism (R : Type) [CommRing R] : Prop :=
  ∃ (K ι : Type) (_ : Field K) (_ : CharZero K) (_ : Finite ι) (f : ι → R →+* K),
    ∀ x, (∀ i, f i x ≠ 0) → IsUnit x

namespace Prism

theorem of_field (F : Type) [Field F] [CharZero F] : Prism F :=
  ⟨F,Unit,inferInstance,inferInstance,inferInstance,
    fun _ => RingHom.id _, fun _ h => isUnit_iff_ne_zero.mpr (h ())⟩

theorem unitNat (r : Prism R) {n : ℕ} (hn : 0 < n) : IsUnit (n : R) := by
  obtain ⟨K,ι,_,_,_,f,h⟩ := r
  exact h _ (fun i => by simpa using hn.ne')

open Filter

theorem sample (r : Prism R) (p : R[X])
    (h : ∀ (K : Type) [Field K] [CharZero K] (f : R →+* K),
      (∀ x, f (p.eval x) = 0) → False) :
    ∃ n : ℕ, IsUnit (p.eval (n : R)) := by
  obtain ⟨K,ι,_,_,_,f,u⟩ := r
  have ev : ∀ᶠ n : ℕ in cofinite, ∀ i, f i (p.eval (n : R)) ≠ 0 := by
    rw [eventually_all]
    intro i
    have fin : {x | (p.map (f i)).IsRoot x}.Finite := by
      by_contra hi
      have eq := eq_zero_of_infinite_isRoot _ hi
      exact h K (f i) fun x => by rw [← eval_map_apply, eq, eval_zero]
    have e : ∀ᶠ n : ℕ in cofinite, ¬ (p.map (f i)).IsRoot n :=
      (fin.preimage (Nat.cast_injective (R := K)).injOn).compl_mem_cofinite
    filter_upwards [e] with n hn
    rwa [← eval_map_apply,map_natCast]
  obtain ⟨n,hn⟩ := ev.exists
  exact ⟨n,u _ hn⟩

theorem cyclic (r : Prism R) (p : Reed R) (y : GL2 R)
    (hy : traceDet y = traceDet p.mat) :
    ∃ g, g⁻¹ * y * g = p.mat := by
  rw [p.traceDet_mat,traceDet,GL2.val_det,Prod.mk.injEq] at hy
  have et : p.b = y.a + y.d := hy.1.symm
  have ea : p.a = -(y.a*y.d - y.b*y.c) := by rw [hy.2, neg_neg]
  let P := C y.c + C y.d * X - (C y.a + C y.b * X) * X
  have sampleP : ∃ n : ℕ, IsUnit (P.eval (n : R)) := by
    apply r.sample
    intro K _ _ f van
    have hc : f y.c = 0 := by simpa [P] using van 0
    have h1 := van 1
    have h2 := van (-1)
    simp [P,hc] at h1 h2
    have hd : f y.d = f y.a := mul_left_cancel₀ (by norm_num : (2 : K) ≠ 0) (by
      linear_combination h1 - h2)
    apply (p.sep.map f).ne_zero
    rw [et,ea]
    simp only [map_add,map_mul,map_sub,map_neg,map_ofNat,map_pow,hc,hd]
    ring
  obtain ⟨n,hn⟩ := sampleP
  let g : GL2 R := ⟨1,y.a + y.b*n,n,y.c + y.d*n, by simpa [P] using hn⟩
  use g
  rw [mul_assoc,inv_mul_eq_iff_eq_mul]
  apply GL2.ext <;> simp [g, Reed.mat, et,ea] <;> ring

end Prism

end OAI.NumberTheory.RankCircuits.LT.Geo
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Geo.Sail -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open XL.Auto
open scoped Matrix

variable {R S : Type} [CommRing R] [CommRing S]

variable {i : S →+* R} {σ : R →+* R} {n : ℕ}


structure Sail (i : S →+* R) (σ : R →+* R) (n : ℕ) : Prop where
  inj : Function.Injective i
  fixed : ∀ x, σ x = x ↔ ∃ y, i y = x
  period : ∀ x, σ^[n] x = x
  free : ∃ u, ∀ j, 0 < j → j < n → IsUnit (u - σ^[j] u)
  pos : 0 < n
  prism : Prism R

open Polynomial

private theorem matrix_sample (r : Prism R) (n : ℕ) (M : ℕ → Pane R) (P : ℕ → R[X]) (u : R)
    (h : IsUnit (∑ j ∈ Finset.range n, (P j).eval u • M j)) :
    ∃ t : ℕ, IsUnit (∑ j ∈ Finset.range n, (P j).eval (t : R) • M j) := by
  let B := ∑ j ∈ Finset.range n, P j • C.mapMatrix (M j)
  have e (t : R) :
      IsUnit (B.det.eval t) ↔ IsUnit (∑ j ∈ Finset.range n, (P j).eval t • M j) := by
    change IsUnit (evalRingHom t B.det) ↔ _
    rw [RingHom.map_det, ← Matrix.isUnit_iff_isUnit_det]
    apply iff_of_eq; congr 1
    unfold B
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ext; simp [RingHom.mapMatrix_apply]
  obtain ⟨t,ht⟩ := r.sample B.det fun _ _ _ f v => (((e u).mpr h).map f).ne_zero (v u)
  exact ⟨t, (e _).mp ht⟩

namespace Sail

variable (s : Sail i σ n)
include s

private theorem averageUnit (M : ℕ → Pane R) (hu : IsUnit (M 0)) :
    ∃ x : R, IsUnit (∑ j ∈ Finset.range n, σ^[j] x • M j) := by
  obtain ⟨u,h⟩ := s.free
  let P (j : ℕ) := ∏ k ∈ Finset.Ioo 0 n, (X - C (σ^[j] (σ^[k] u)))
  have ev (j : ℕ) (x) :
      (P j).eval x = ∏ k ∈ Finset.Ioo 0 n, (x - σ^[j] (σ^[k] u)) := by simp [P,eval_prod]
  have unit : IsUnit ((P 0).eval u) := by
    rw [ev]
    exact Finset.prod_induction _ _ (fun _ _ => IsUnit.mul) isUnit_one fun k hk =>
      h k (Finset.mem_Ioo.mp hk).1 (Finset.mem_Ioo.mp hk).2
  have v : IsUnit (∑ j ∈ Finset.range n, (P j).eval u • M j) := by
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr s.pos)]
    · rw [Algebra.smul_def]; exact (unit.map _).mul hu
    intro j hj hn
    rw [Finset.mem_range] at hj
    rw [ev, Finset.prod_eq_zero (i := n-j) (Finset.mem_Ioo.mpr (by omega)),zero_smul]
    rw [← Function.iterate_add_apply,Nat.add_sub_of_le hj.le,s.period,sub_self]
  obtain ⟨t,ht⟩ := matrix_sample s.prism n M P u v
  have e (j) : σ^[j] ((P 0).eval (t : R)) = (P j).eval (t : R) := by
    rw [ev, ev]
    change (σ ^ j) _ = _
    rw [map_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [map_sub,map_natCast]; rfl
  exact ⟨(P 0).eval (t : R), by simp_rw [e]; exact ht⟩


theorem hilbert {x y : GL2 R}
    (h : bfold (GL2.map σ) n x = bfold (GL2.map σ) n y) :
    ∃ g, g⁻¹ * x * GL2.map σ g = y := by
  let c (j) := bfold (GL2.map σ) j x * (bfold (GL2.map σ) j y)⁻¹
  have step (j) : x * GL2.map σ (c j) = c (j+1) * y := by
    simp [c,bfold_succ',bfold_map_self,mul_assoc]
  let M (j) := GL2.mat (c j)
  obtain ⟨z,hz⟩ := s.averageUnit M ((Group.isUnit _).map GL2.mat)
  let B (j) := σ^[j] z • M j
  have shift (j) : GL2.mat x * σ.mapMatrix (B j) = B (j+1) * GL2.mat y := by
    have e : σ.mapMatrix (B j) = σ^[j+1] z • GL2.mat (GL2.map σ (c j)) := by
      rw [Function.iterate_succ_apply', GL2.mat_map]
      ext; simp [RingHom.mapMatrix_apply, B,M]
    rw [e,mul_smul_comm,← map_mul, step, map_mul, ← smul_mul_assoc]
  have loop : B n = B 0 := by simp [B,M,c,h,bfold_zero,s.period,-map_mul]
  have sum : ∑ j ∈ Finset.range n, B (j+1) = ∑ j ∈ Finset.range n, B j := by
    apply add_right_cancel (b := B 0)
    rw [← Finset.sum_range_succ', Finset.sum_range_succ, loop]
  use GL2.ofGL hz.unit
  rw [mul_assoc,inv_mul_eq_iff_eq_mul]
  apply GL2.mat_injective
  rw [map_mul,map_mul,GL2.mat_map,GL2.mat_ofGL]
  change GL2.mat x * σ.mapMatrix (∑ j ∈ Finset.range n, B j) =
    (∑ j ∈ Finset.range n, B j) * GL2.mat y
  rw [map_sum,Finset.mul_sum]
  simp_rw [shift]
  rw [← Finset.sum_mul,sum]

theorem base (x) : σ (i x) = i x := (s.fixed _).mpr ⟨_,rfl⟩

theorem baseGL (x) : GL2.map σ (GL2.map i x) = GL2.map i x := by
  apply GL2.ext <;> simp [s.base]

theorem unit {x} (h : IsUnit (i x)) : IsUnit x := by
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp h
  have e : σ b = b := h.mul_right_inj.mp (by
    rw [hb, ← s.base, ← map_mul, hb, map_one])
  obtain ⟨y,rfl⟩ := (s.fixed _).mp e
  exact isUnit_iff_exists_inv.mpr ⟨y,s.inj (by rw [map_mul,hb,map_one])⟩

theorem fixedGL {x} (h : GL2.map σ x = x) : ∃ y, GL2.map i y = x := by
  obtain ⟨a,ha⟩ := (s.fixed x.a).mp (congrArg GL2.a h)
  obtain ⟨b,hb⟩ := (s.fixed x.b).mp (congrArg GL2.b h)
  obtain ⟨c,hc⟩ := (s.fixed x.c).mp (congrArg GL2.c h)
  obtain ⟨d,hd⟩ := (s.fixed x.d).mp (congrArg GL2.d h)
  exact ⟨⟨a,b,c,d,s.unit (by simpa [ha,hb,hc,hd] using x.unit)⟩,
    GL2.ext ha hb hc hd⟩

end Sail

section

variable (σ)


def whirl (δ g : GL2 R) : GL2 R := g⁻¹ * δ * GL2.map σ g

theorem whirl_one (δ) : whirl σ δ 1 = δ := by simp [whirl]

theorem whirl_mul (δ x y) : whirl σ δ (x*y) = whirl σ (whirl σ δ x) y := by
  simp [whirl,mul_assoc]

theorem whirl_map {τ : S →+* S} (j : R →+* S) (h : ∀ x, j (σ x) = τ (j x)) (δ g) :
    GL2.map j (whirl σ δ g) = whirl τ (GL2.map j δ) (GL2.map j g) := by
  have : GL2.map j (GL2.map σ g) = GL2.map τ (GL2.map j g) := by apply GL2.ext <;> simp [h]
  rw [whirl,whirl,map_mul,map_mul,map_inv,this]

theorem continuous_whirl [TopologicalSpace R] [IsTopologicalRing R] (h : Continuous σ) (δ) :
    Continuous (whirl σ δ) :=
  (continuous_inv.mul continuous_const).mul (GL2.continuous_map h)

end

namespace Sail

variable (s : Sail i σ n)
include s

theorem center (p : Reed S) {y}
    (h : traceDet (bfold (GL2.map σ) n y) = traceDet (GL2.map i p.mat)) :
    ∃ g, bfold (GL2.map σ) n (whirl σ y g) = GL2.map i p.mat := by
  rw [p.map_mat] at h ⊢
  obtain ⟨g,hg⟩ := s.prism.cyclic _ _ h
  exact ⟨g, by rw [whirl,bfold_action,iterate_glmap_fixed σ s.period,hg]⟩

variable {p : Reed S} {δ} (hδ : bfold (GL2.map σ) n δ = GL2.map i p.mat)
include hδ

theorem fiber (y) :
    traceDet (bfold (GL2.map σ) n y) = traceDet (GL2.map i p.mat) ↔ ∃ g, whirl σ δ g = y := by
  constructor
  · intro h
    obtain ⟨g,hg⟩ := s.center _ h
    obtain ⟨b,hb⟩ := s.hilbert (hδ.trans hg.symm)
    change whirl σ δ b = _ at hb
    exact ⟨b * g⁻¹, by rw [whirl_mul,hb,← whirl_mul,mul_inv_cancel,whirl_one]⟩
  · rintro ⟨g,rfl⟩
    rw [whirl,bfold_traceDet_action σ s.period,hδ]

theorem comm : Commute δ (GL2.map i p.mat) := by
  simpa only [hδ,s.baseGL,iterate_glmap_fixed σ s.period] using! bfold_rotate (GL2.map σ) n δ

theorem comm' {x} (h : Commute x (GL2.map i p.mat)) : Commute δ x := by
  have hx := s.comm hδ
  rw [p.map_mat] at hx h
  exact (p.map i).commute hx h

theorem fixed_whirl (x) : whirl σ δ x = δ ↔ ∃ t, p.inc i t = x := by
  rw [whirl,mul_assoc,inv_mul_eq_iff_eq_mul]
  constructor
  · intro h
    have cm : Commute x (GL2.map i p.mat) := by
      simpa only [hδ,iterate_glmap_fixed σ s.period] using! bfold_intertwine (GL2.map σ) h.symm n
    obtain ⟨t,rfl⟩ := s.fixedGL (mul_left_cancel (h.trans (s.comm' hδ cm).eq.symm))
    have ht : Commute t p.mat := GL2.map_injective _ s.inj (by rw [map_mul,map_mul,cm.eq])
    exact ⟨⟨t,ht⟩,rfl⟩
  · rintro ⟨t,rfl⟩
    rw [show p.inc i t = GL2.map i t from rfl, s.baseGL]
    exact s.comm' hδ ((p.mem.mp t.2).map _)

theorem stabilizer (x y) : whirl σ δ x = whirl σ δ y ↔ ∃ t, p.inc i t * x = y := by
  constructor
  · intro h
    have f : whirl σ δ (y*x⁻¹) = δ := by rw [whirl_mul, ← h, ← whirl_mul,mul_inv_cancel,whirl_one]
    obtain ⟨t,e⟩ := (s.fixed_whirl hδ _).mp f
    exact ⟨t,by rw [e, inv_mul_cancel_right]⟩
  · rintro ⟨t,rfl⟩
    rw [whirl_mul,(s.fixed_whirl hδ _).mpr ⟨t,rfl⟩]

theorem radial (t : p.torus) (k) :
    bfold (GL2.map σ) n (p.inc i t ^ k * δ) = GL2.map i ((t : GL2 S) ^ (k*n) * p.mat) := by
  let b := p.inc i t ^ k
  have c (m : ℕ) : δ * GL2.map σ (b^m) = b^m * δ := by
    rw [← inv_mul_eq_iff_eq_mul, ← mul_assoc]
    exact (s.fixed_whirl hδ _).mpr ⟨(t^k)^m, by rw [map_pow,map_pow]⟩
  have f (m : ℕ) : bfold (GL2.map σ) m (b*δ) = b^m * bfold (GL2.map σ) m δ := by
    induction m with
    | zero => simp [bfold_zero]
    | succ m ih =>
      rw [bfold_succ', bfold_succ', bfold_map_self, bfold_map_self, ih, map_mul, pow_succ']
      simp only [← mul_assoc]
      rw [mul_assoc b δ, c, ← mul_assoc]
  rw [f,hδ,map_mul,pow_mul,map_pow,map_pow]; rfl

end Sail

end OAI.NumberTheory.RankCircuits.LT.Geo
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Geo.Side -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open XL.Auto

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

variable {K : Type} [Field K] [NumberField K]

structure Token (t : Flight F E) where
  p : Reed F
  irreducible : ∀ x, x^2 ≠ t.i p.a + t.i p.b * x

theorem Token.ext {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] {t : Flight F E}
    {x y : Token t} (hp : x.p = y.p) : x = y := by cases x; cases y; congr
theorem Token.ext_iff {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] {t : Flight F E}
    {x y : Token t} : x = y ↔ x.p = y.p := ⟨fun h => h ▸ rfl, Token.ext⟩


structure Side (t : Flight F E) (K : Type) [Field K] [NumberField K] where
  i : F →+* K
  j : K →+* E
  σ : K →+* K
  n : ℕ
  k : ℕ
  base : ∀ x, j (i x) = t.i x
  kn : k * n = t.d
  sail : Sail i σ n
  sailB : ∀ r, Sail (B.map r i) (B.map r σ) n

namespace Side

variable (t : Flight F E)

theorem free : ∃ u : E, ∀ j, 0 < j → j < t.d → IsUnit (u - t.job^[j] u) := by
  have : ∃ u, t.σ u ≠ u := by
    by_contra! h
    have e : t.σ = 1 := RingEquiv.ext h
    exact t.prime.ne_one (by rw [← t.order,e,orderOf_one])
  obtain ⟨u,h⟩ := this
  have pt : Function.IsPeriodicPt t.job t.d u := t.job_d u
  rcases (Nat.dvd_prime t.prime).mp pt.minimalPeriod_dvd with p|p
  · exact (h (by simpa only [p, Function.iterate_one] using! Function.iterate_minimalPeriod (f := t.job) (x := u))).elim
  refine ⟨u,fun j pos lt => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun e => ?_)⟩
  have dj := (show Function.IsPeriodicPt t.job j u from e.symm).minimalPeriod_dvd
  exact lt.not_ge (Nat.le_of_dvd pos (p ▸ dj))

theorem prismB (K : Type) [Field K] [NumberField K] (r : Row) : Prism (B K r) :=
  ⟨Air r,XL.Seed.Emb K,inferInstance,inferInstance,inferInstance,B.eval r,fun x => (B.unit_iff x).mpr⟩

def up : Side t E where
  i := t.i
  j := RingHom.id _
  σ := t.job
  n := t.d
  k := 1
  base _ := rfl
  kn := one_mul _
  sail := ⟨t.i.injective,t.fixed,t.job_d,free t,t.prime.pos,.of_field _⟩
  sailB r := ⟨(B.map_isometry _ _).injective,t.fixedB,t.jobB_d,by
    obtain ⟨u,h⟩ := free t
    refine ⟨B.diag r u,fun j hj hd => ?_⟩
    rw [← t.deckB,B.map_diag,t.deck_iterate,← map_sub]
    exact (h j hj hd).map _,t.prime.pos,prismB _ _⟩

theorem sail_id {R : Type} [CommRing R] (r : Prism R) :
    Sail (RingHom.id R) (RingHom.id R) 1 :=
  ⟨Function.injective_id, by simp, fun _ => rfl, ⟨0, fun j hj h => by omega⟩, Nat.one_pos,r⟩

theorem block_id (r : Row) : B.map r (RingHom.id K) = RingHom.id _ := by
  ext x; apply B.ext; intro a; simp; congr 1

def down : Side t F where
  i := RingHom.id _
  j := t.i
  σ := RingHom.id _
  n := 1
  k := t.d
  base _ := rfl
  kn := mul_one _
  sail := sail_id (.of_field _)
  sailB r := by rw [block_id]; exact sail_id (prismB _ _)

end Side

variable {t : Flight F E}

def Token.loc (q : Token t) (r : Row) : Reed (B F r) := q.p.map (B.diag r)

namespace Side

variable (s : Side t K)

theorem kpos : 0 < s.k := Nat.pos_of_ne_zero fun h => t.prime.ne_zero (by rw [← s.kn,h,zero_mul])

def Solves (q : Token t) (δ : GL2 K) : Prop :=
  bfold (GL2.map s.σ) s.n δ = GL2.map s.i q.p.mat

def Tagged (q : Token t) (δ : GL2 K) : Prop :=
  traceDet (bfold (GL2.map s.σ) s.n δ) = traceDet (GL2.map s.i q.p.mat)

theorem tagged_fiber {q δ} (h : s.Solves q δ) (x) :
    s.Tagged q x ↔ ∃ g, whirl s.σ δ g = x := s.sail.fiber h x

theorem tagged_solves {q δ} (h : s.Tagged q δ) : ∃ y, s.Solves q y := by
  obtain ⟨_,hy⟩ := s.sail.center q.p h
  exact ⟨_,hy⟩

theorem tagged_whirl (q δ x) : s.Tagged q (whirl s.σ δ x) ↔ s.Tagged q δ := by
  simp only [Tagged, whirl, bfold_traceDet_action s.σ s.sail.period]

theorem tagged_unique {q q' δ} (h : s.Tagged q δ) (h' : s.Tagged q' δ) : q = q' := by
  have e := h.symm.trans h'
  simp only [traceDet_map, Reed.traceDet_mat, Prod.map_apply, Prod.mk.injEq] at e
  exact Token.ext (Reed.ext (neg_injective (s.i.injective e.2)) (s.i.injective e.1))

theorem solves_down (q : Token t) : (down t).Solves q q.p.mat := by
  simp only [Solves, down, bfold_one]
  rfl

def SolvesB (q : Token t) (r : Row) (δ : GL2 (B K r)) : Prop :=
  bfold (GL2.map (B.map r s.σ)) s.n δ = GL2.map (B.map r s.i) (q.loc r).mat

theorem solves_block {q δ} (h : s.Solves q δ) (r) :
    s.SolvesB q r (GL2.map (B.diag r) δ) := by
  unfold Solves at h
  unfold SolvesB
  rw [← glmap_bfold s.σ _ (fun x => (B.map_diag ..).symm),h,Token.loc,← Reed.map_mat]
  apply GL2.ext <;> simp

end Side

end OAI.NumberTheory.RankCircuits.LT.Geo
end
end
end

