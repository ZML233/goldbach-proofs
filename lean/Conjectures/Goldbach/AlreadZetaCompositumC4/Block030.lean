import Conjectures.Goldbach.AlreadZetaCompositumC4.Block029
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block022
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ReadBaseline

section FileRieszLensSlice
/-!
SPDX-License-Identifier: Apache-2.0

# Retaining the overlap on the common low rectangle

Only the old taps and marking hypotheses use the high reading. The probe
that is sent to the next stage may be restricted to U, with exactly the
same incremental capacity. This also bounds the gain independently of the
number of old digits.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Reserve

open ProbeCalculus Cone NumberField ProbeCalculus.BProbe
variable {ι : Type} {w : Ultrafilter ι} {L : Series w} {I : Sector}
variable {K B : Type} [Field K] [NumberField K] [Fintype B]
variable {m n : ℕ} [NeZero m] [NeZero n] {U H : ℝ}
variable (hm : m ∣ n) (Q : BProbe L I (fun _ => B → ModO K n))

theorem meet_old (hu : 0 ≤ U) (hh : U ≤ H) :
    (tupleCut K B hm H : BProbe L I (fun _ => B → ModO K n)) ⊓
      tupleCut K B (dvd_refl n) U = tupleCut K B hm U := by
  refine le_antisymm (prefix_max hm hu (inf_le_right.trans (prefix_le _ hu)) ?_)
    (le_inf (prefix_mono hm hm dvd_rfl hu hh) (prefix_mono hm _ hm hu le_rfl))
  exact le_bot_iff.mp ((pull_mono _ inf_le_left).trans_eq (prefix_clear hm H))

theorem keep_low (hu : 0 ≤ U) (hh : U ≤ H) (hlo : tupleCut K B hm H ≤ Q)
    (hhi : Q ≤ tupleCut K B hm H ⊔ tupleCut K B (dvd_refl n) U) :
    Q.cap - (tupleCut K B hm H : BProbe L I (fun _ => B → ModO K n)).cap =
      (Q ⊓ tupleCut K B (dvd_refl n) U).cap -
        (tupleCut K B hm U : BProbe L I (fun _ => B → ModO K n)).cap := by
  let V : BProbe L I (fun _ => B → ModO K n) := tupleCut K B (dvd_refl n) U
  let Z : BProbe L I (fun _ => B → ModO K n) := tupleCut K B hm H
  have hj : Q ⊔ V = Z ⊔ V := le_antisymm (sup_le hhi le_sup_right) (sup_le_sup_right hlo _)
  have hi : Z ⊓ V = tupleCut K B hm U := meet_old hm hu hh
  have h₁ := cap_modular Q V
  have h₂ := cap_modular Z V
  rw [hj] at h₁
  rw [hi] at h₂
  change Q.cap - Z.cap = (Q ⊓ V).cap - _
  linarith only [h₁,h₂]

end OAI.NumberTheory.Beal.Jets.Reserve
end

noncomputable section
namespace Goldbach.Arithmetic.Schedule
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone NumberField Finset Sum
open ProbeCalculus.BProbe
open FlagOverlap (Gets reduceTuple)
open OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic.Period.Family
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable {B E : Type} [Fintype B] [Fintype E]
variable {M : Mixer B} {S : Finset Nat.Primes} {R : ℝ} {r j : ℕ} {δ : B → ℝ}
variable {A : Layout M R r j δ} {a : ℕ} {u : E → Goldbach.Cubic.Period.Band Gal(K/ℚ)}
variable {q : B → E → ℕ} {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {hk : 0 < κ} {C : Cut} {d : ℝ} {c : ℕ} {price : ℝ}

namespace Layout

theorem window (A : Layout M R r j δ) (hR : 0 < R) (a : ℕ) :
    0 ≤ A.U ∧ A.U ≤ A.ceiling a :=
  ⟨(mul_nonneg (by positivity) hR.le).trans A.top,
   sub_nonneg.mp ((mul_nonneg (by positivity) hR.le).trans (A.rise a))⟩

def allowance (K : Type) [Field K] [NumberField K] (S : Finset Nat.Primes)
    (A : Layout M R r j δ) :=
  (Fintype.card (B ⊕ B) : ℝ) * (A.U *
    (Module.finrank ℚ K * (A.stepSize * ∑ p ∈ S, Real.log p.val)))

end Layout

namespace Acquired
variable (X : Acquired M S A a u q L hk C d c price)

def low : BProbe L.series C.J (fun _ => B ⊕ B → ModO K (prior S A.stepSize (a+1))) :=
  X.probe ⊓ tupleCut K (B ⊕ B) (dvd_refl _) A.U

theorem low_known (hR : 0 < R) :
    tupleCut K (B ⊕ B) (prior_dvd S A.stepSize a) A.U ≤ X.low := by
  obtain ⟨hu,hh⟩ := A.window hR a
  exact le_inf ((prefix_mono _ _ dvd_rfl hu hh).trans X.known)
    (prefix_mono _ _ (prior_dvd ..) hu le_rfl)

theorem low_ceil (hR : 0 < R) : X.low.Ceil A.U := by
  have hu := (A.window hR a).1
  exact (le_tap hu).mp (inf_le_right.trans (prefix_le _ hu))

theorem low_gain_eq (hR : 0 < R) :
    X.low.cap - Fintype.card (B ⊕ B) *
      (A.U * (Module.finrank ℚ K * Real.log (prior S A.stepSize a))) =
    X.probe.cap - Fintype.card (B ⊕ B) *
      (A.ceiling a * (Module.finrank ℚ K * Real.log (prior S A.stepSize a))) := by
  obtain ⟨hu,hh⟩ := A.window hR a
  have he := Reserve.keep_low (prior_dvd S A.stepSize a) X.probe hu hh X.known X.upper
  rw [Reserve.old_cap _ (hu.trans hh),Reserve.old_cap _ hu] at he
  exact he.symm

theorem low_gain (hR : 0 < R) :
    price ≤ X.low.cap - Fintype.card (B ⊕ B) *
      (A.U * (Module.finrank ℚ K * Real.log (prior S A.stepSize a))) :=
  X.gain.trans_eq (X.low_gain_eq hR).symm

theorem gain_upper (hR : 0 < R) :
    X.probe.cap - Fintype.card (B ⊕ B) *
      (A.ceiling a * (Module.finrank ℚ K * Real.log (prior S A.stepSize a))) ≤
      A.allowance K S := by
  rw [← X.low_gain_eq hR]
  have hu := (A.window hR a).1
  have hm : X.low.cap ≤ (tupleCut K (B ⊕ B) (dvd_refl (prior S A.stepSize (a+1))) A.U :
      BProbe L.series C.J (fun _ => B ⊕ B → ModO K (prior S A.stepSize (a+1)))).cap :=
    cap_mono inf_le_right
  rw [Reserve.old_cap _ hu] at hm
  refine (sub_le_sub hm le_rfl).trans_eq ?_
  rw [Layout.allowance,log_prior,log_prior]
  push_cast
  ring

include X in
theorem bounded (hR : 0 < R) : price ≤ A.allowance K S :=
  X.gain.trans (X.gain_upper hR)

theorem low_supplied {W : World L.series} {x y : B ⊕ B → W.Val (fun _ => 𝓞 K)}
    (hx : ∀ i, W.HasTapMod C d 0 (x i)) (hy : ∀ i, W.HasTapMod C d 0 (y i))
    (hm : ∀ i, W.HasTapMod C (d+A.ceiling a) (prior S A.stepSize a) (x i))
    (hn : ∀ i, W.HasTapMod C (d+A.ceiling a) (prior S A.stepSize a) (y i))
    (hmark : ∀ i, markedOn u (q i) L W C hk (A.ceiling a+d) (x (inl i)))
    (ht : ∀ i, W.HasTapMod C (d+Mixer.height A.U A.t i) 0 (M.test (c^j) (x+y) i)) :
    Gets W C d X.low (reduceTuple _ W y) :=
  (X.supplied hx hy hm hn hmark ht).mono inf_le_left

end Acquired

section Total
open Goldbach.Carry.Cyc.Fiber Goldbach.Cubic.Period
variable [LinearOrder Gal(K/ℚ)] {D : RealBook.Schedule} {x : ℝ}
variable {P : ∀ w : FinPlace K, Prism w.resPrime K}
variable {k p T : ℕ} {Z : Labs K (Book.run k p T)}
variable (Q : receipts (Book.run k p T) D x M u q P A c a Z)

theorem netCaps_low (hR : 0 < R) :
    netCaps Q =
      (∑ v : Places K (Book.run k p T), v.val.place.weight * (Q v).low.cap) -
        (Book.run k p T).card * (Fintype.card (B ⊕ B) *
          (A.U * (Module.finrank ℚ K * Real.log (prior (support (Book.run k p T)) A.stepSize a)))) := by
  have hw : (∑ v : Places K (Book.run k p T), v.val.place.weight) =
      ((Book.run k p T).card:ℝ) :=
    (Finset.sum_attach (Book.above K (Book.run k p T)) (fun v => v.place.weight)).trans
      (Book.weight K k p T)
  rw [← hw,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sub]
  exact congrArg (i.val.place.weight * ·) ((Q i).low_gain_eq hR).symm

theorem netCaps_upper (hR : 0 < R) :
    netCaps Q ≤ (Book.run k p T).card * A.allowance K (support (Book.run k p T)) := by
  have hw : (∑ v : Places K (Book.run k p T), v.val.place.weight) =
      ((Book.run k p T).card:ℝ) :=
    (Finset.sum_attach (Book.above K (Book.run k p T)) (fun v => v.place.weight)).trans
      (Book.weight K k p T)
  rw [← hw,Finset.sum_mul]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ i.val.place.weight_pos.le
  exact (Q i).gain_upper hR

end Total
end Goldbach.Arithmetic.Schedule
end
end FileRieszLensSlice

section FileGBBack
/-!
# 整列回读

已知原各包的高位余数。把变换后的每行从自身顶抬到本组最大顶，
只计整数商的读数。整系数张量逆恢复各包原读数，给出平移用的下界。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Batch
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField WindowPrice Finset Board Mixer Module
open Real (log exp)
open scoped Classical BigOperators

variable {K B J Y : Type} [Field K] [NumberField K]
  [Fintype B] [Fintype J] [DecidableEq J] [Fintype Y] {I : Sector} {b : ℕ}
  (M : Mixer B) (c : J → ℕ) (F : (J → Row B) → Pack K b I)
  (β : Basis Y ℤ (𝓞 K)) (P : ℕ) [NeZero P] (H t : ℝ)
  (h : (J → Row B) → ℝ) {R : ℝ}
  {v : FinPlace K} {δ : ℝ} (L : ScaledModel v δ)

theorem advance_paid :
    (prepaid F P H).read L ≤ (finish M c F P H h).read L := by
  rw [read_finish,tops]
  exact le_sup_left

theorem advance_row (a : J → Row B) :
    Read.tap (up (h a)) (fun _ => transformed M c (raw F) a) ≤
      (finish M c F P H h).read L := by
  rw [read_finish,tops]
  exact le_sup_of_le_right (Finset.le_sup
    (f := fun i => Read.tap (up (h i)) (fun _ => transformed M c (raw F) i)) (mem_univ _))

theorem advance_high (a : J → Row B) :
    Read.tap (up H) (fun _ y i => modO P (raw F a y i)) ≤
      (finish M c F P H h).read L := by
  refine Read.le_iff.mpr fun W z hz => ?_
  have he := pick F L (g := fun a => (F a).all + Plain.prior (F a) P H)
    (hz.mono (advance_paid M c F P H h L)) a
  rw [Test.read_add,Plain.read_prior,World.sees_sup,World.sees_tap] at he
  exact World.sees_tap.mpr ⟨hz.assigns,he.2.2⟩

theorem undo_row (old : Read L.series (fun _ => env F))
    (hout : ∀ a, Read.tap (up t) (fun _ => transformed M c (raw F) a) ≤ old)
    (a : J → Row B) :
    Read.tap (up t) (fun _ => raw F a) ≤ old := by
  refine vector_read fun i => Read.le_iff.mpr fun W z hz => ?_
  have hv : W.At (up t) (fun d v j => transformed M c (raw F) j (z d v) i) :=
    World.at_pi.mpr fun j => (World.sees_tap.mp (hz.mono (coordinate (hout j) i))).2
  refine World.sees_tap.mpr ⟨hz.assigns,(hv.map (fun _ y => M.backward c y a)).congr ?_⟩
  refine .of_forall fun d => funext fun v => ?_
  exact congrFun (M.undo c (fun j => raw F j (z d v) i)) a

theorem unpack (old : Read L.series (fun _ => env F))
    (hp : (prepaid F P H).read L ≤ old)
    (hout : ∀ a, Read.tap (up t) (fun _ => transformed M c (raw F) a) ≤ old) :
    (inspect F P H t).read L ≤ old := by
  rw [inspect,read_group]
  refine Read.le_iff.mpr fun W z hz => ?_
  refine World.sees_finset_sup.mpr ⟨hz.assigns,fun a _ => ?_⟩
  refine (World.sees_comap (.of_forall fun _ => project F a)).mpr ⟨hz.assigns,?_⟩
  have he := pick F L (g := fun a => (F a).all + Plain.prior (F a) P H) (hz.mono hp) a
  rw [Plain.read_assay,World.sees_sup,World.sees_tap]
  rw [Test.read_add,Plain.read_prior] at he
  exact ⟨he,he.assigns,(World.sees_tap.mp (hz.mono (undo_row M c F t L old hout a))).2⟩

set_option maxHeartbeats 770000 in
theorem last_read (hr : log P ≤ R) (hh : ∀ a, h a ≤ t) (hH : t ≤ H)
    (hx : ∀ a z i j, |coord β j ((result M c F a).out z i)| ≤ exp R) :
    ((inspect F P H t).read L).cost ≤ ((finish M c F P H h).read L).cost +
      Asymptotic.const L.U (I.mass*b*∑ a, (t-h a)*(Fintype.card Y*(R-log P+log 7))) := by
  let out (a : J → Row B) : Read L.series (fun _ => env F) :=
    Read.tap (up t) (fun _ => transformed M c (raw F) a)
  let fee (a : J → Row B) := I.mass*b*((t-h a)*(Fintype.card Y*(R-log P+log 7)))
  let D := (finish M c F P H h).read L
  rw [Finset.mul_sum]
  refine (Read.cost_mono (unpack M c F P H t L (D ⊔ univ.sup out)
    ((advance_paid M c F P H h L).trans le_sup_left)
    (fun a => le_sup_of_le_right (Finset.le_sup (f := out) (mem_univ a))))).trans ?_
  refine read_all D out (fun _ => 0) fee ?_
  intro old ho a _
  refine advance β old (result M c F a).out (NeZero.pos P) hr (hh a)
    (result M c F a).typed (hx a) ((advance_row M c F P H h L a).trans ho) ?_
  exact fun i => lower_tap hH ((residue_signal M c (raw F) H D a
    (advance_high M c F P H h L) i).trans ho)

set_option maxHeartbeats 550000 in
theorem last_price {Ξ : TestPrice K} (hΞ : Ξ.At v δ)
    (hr : log P ≤ R) (hh : ∀ a, h a ≤ t) (hH : t ≤ H)
    (hx : ∀ a z i j, |coord β j ((result M c F a).out z i)| ≤ exp R) :
    (∑ a, Ξ.cost (Plain.assay (F a) P H t)) ≤ Ξ.cost (finish M c F P H h) +
      I.mass*b*∑ a, (t-h a)*(Fintype.card Y*(R-log P+log 7)) := by
  let _ : Profiles := @profiles (@bose Cone.costs)
  rw [← group_cost F hΞ (fun a => Plain.assay (F a) P H t)]
  let charge := I.mass*b*∑ a, (t-h a)*(Fintype.card Y*(R-log P+log 7))
  refine hΞ.le (.cost (inspect F P H t))
    ((TestPrice.Aff.cost (finish M c F P H h)).add (.const charge)) fun L => ?_
  rw [← Asymptotic.const_le (u := L.U),map_add,L.const_testPrice,L.const_testPrice]
  exact last_read M c F β P H t h L hr hh hH hx

end Goldbach.Arithmetic.Terminal.Batch
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open ProbeCalculus Cone NumberField WindowPrice Finset Board Mixer Module Fan Batch
open Real (log exp)
open scoped Classical BigOperators

theorem reverse_average {D : Type} [Fintype D] [Nonempty D] (A B F G : D → ℝ)
    (y s : ℝ) (hs : 0 < s) (h : ∑ a, A a ≤ y + s*∑ a, G a) :
    (𝔼 a : D, ((A a - B a) / s - F a)) ≤
      (y - ∑ a, B a) / (s*Fintype.card D) - (𝔼 a, F a) + (𝔼 a, G a) := by
  have hd : 0 < (Fintype.card D : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [expect_sub_distrib,← expect_div,Fintype.expect_eq_sum_div_card,sum_sub_distrib,
    Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]
  field_simp
  linarith only [h]

theorem lower_mean {A : Type} [Fintype A] [Nonempty A]
    (t : A → ℝ) (P : ℕ) (W e d D l : ℝ) (hl : 0 ≤ l)
    (he : 0 ≤ e) (ht : ∀ a, d ≤ t a) :
    (𝔼 a, (d+D-t a)*(e*((W+l)-log P+log 7))) + (𝔼 a, t a)*(e*(W-log P)) ≤
      (d+D)*(e*(W-log P)) + D*(e*(l+log 7)) := by
  have hp := mul_nonneg he (add_nonneg hl (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 7)))
  have hq : d ≤ 𝔼 a, t a := le_expect univ_nonempty (fun a _ => ht a)
  rw [← expect_mul,expect_sub_distrib,Fintype.expect_const]
  linarith only [mul_le_mul_of_nonneg_right hq hp]

namespace Inputs

variable {K B J E : Type} [Field K] [NumberField K]
  [Fintype B] [Fintype J] [DecidableEq J] [Fintype E]
  {n k l j : ℕ} {η C ℓ H h d W z ρ : ℝ}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ}
  (A : Inputs u q J n k C ℓ η W z)
  (M : Mixer B) (m : J → Bool) (Y : Schedule.Layout M ρ l j (M.notch u q))
  (Ξ : PriceSystem K) (P : ℕ) [NeZero P]

def single (H h t : ℝ) (i : J → Row B) :=
  let F := packets A.R A.S A.β C ℓ H A.V A.g A.hk A.T A.a
  (Ξ.C.cost (Plain.assay (F i) P h t) - Ξ.C.cost (F i).base) / (A.I.mass*A.b) -
    fixed H A.V A.g A.hk A.a P h i

def shortage (H h t : ℝ) :=
  t*(finrank ℚ K*(W-log P)) - (𝔼 i, A.single Ξ P H h t i)

set_option maxHeartbeats 1300000 in
theorem backward_bound (hρ : 0 < ρ) (hh : d + Fintype.card J*Y.U ≤ h)
    (hP : log P ≤ W) (hz : 0 ≤ z) (H : ℝ) :
    (d + center (board M u q m Y))*(finrank ℚ K*(W-log P)) - A.nominal M m Y Ξ P H h d ≤
      rough M J C ℓ z (Fintype.card J*Y.U) (finrank ℚ K) n k +
        A.shortage Ξ P H h (d + Fintype.card J*Y.U) := by
  let _ : Nonempty B := ⟨M.root⟩
  let F := packets A.R A.S A.β C ℓ H A.V A.g A.hk A.T A.a
  let i₀ : J → Row B := fun _ => .inl M.root
  let t := height (board M u q m Y) d
  let D : ℝ := Fintype.card J*Y.U
  let L := excessWidth M J z C ℓ n k
  have hl : 0 ≤ L := positive_width M (A.hbox i₀).pos (A.hbox i₀).margin hz
  have hbounded (i) : RangeBound.Bounded (A.R i) C ℓ n (F i) :=
    bounded (A.hbox i) A.V (windows A.V A.g n A.hk) (A.T i) (live A.V ∘ A.a i)
  have hread (i) (x') (s) (j) : |coord A.β j ((result M A.c F i).out x' s)| ≤ exp (W+L) := by
    rw [result_out]
    exact (pack_length M A.c A.β F (fun i (x : Domain F) => x i)
      A.hbox hbounded A.hsize A.hc A.hs i x' s j).trans (Real.exp_le_exp.mpr (upper_radius M hz i))
  have ht := height_limits M u q m Y hρ d
  have hb := last_price M A.c F A.β P h (d+D) t Ξ.C_transfer
    (hP.trans (le_add_of_nonneg_right hl)) (fun a => (ht a).2) hh hread
  rw [Embeddings.card] at hb
  let e := (finrank ℚ K : ℝ)
  let g := fun i => (d+D-t i)*(e*(W+L-log P+log 7))
  have hu : (𝔼 i, A.single Ξ P H h (d+D) i) ≤
      A.nominal M m Y Ξ P H h d + (𝔼 i, g i) :=
    reverse_average (fun i => Ξ.C.cost (Plain.assay (F i) P h (d+D)))
      (fun i => Ξ.C.cost (F i).base) (fixed H A.V A.g A.hk A.a P h) g _
      (A.I.mass*A.b) (mul_pos A.I.mass_pos (Nat.cast_pos.mpr A.hb)) hb
  have hv : (𝔼 i, g i) + (𝔼 i, t i)*(e*(W-log P)) ≤
      (d+D)*(e*(W-log P)) + rough M J C ℓ z D e n k :=
    lower_mean t P W e d D L hl (Nat.cast_nonneg _) (fun a => (ht a).1)
  dsimp only [t] at hv
  rw [mean_height] at hv
  change _ ≤ rough M J C ℓ z D e n k +
    ((d+D)*(e*(W-log P)) - (𝔼 i, A.single Ξ P H h (d+D) i))
  linarith only [hv,hu]

theorem two_sided (hρ : 0 < ρ) (hd : 0 ≤ d) (hh : d + Fintype.card J*Y.U ≤ h)
    (hH : 3^n*h ≤ H) (hn : 4*(n:ℝ)*η ≤ 1) (hP : log P ≤ W) (hz : 0 ≤ z)
    (hx : ∀ i, src u q i = finrank ℚ K*z) :
    |A.value M m Y Ξ P H h d - (d + center (board M u q m Y))*(finrank ℚ K*(W-log P))| ≤
      rough M J C ℓ z (Fintype.card J*Y.U) (finrank ℚ K) n k +
        max (A.shortage Ξ P H h (d + Fintype.card J*Y.U) + margin J E n H A.step)
          (4*n*η*d*(finrank ℚ K*W)) := by
  have hu := (Y.bot M.root).trans (M.peak u q Y hρ _)
  have hh₀ := (add_nonneg hd (mul_nonneg (Nat.cast_nonneg _) hu)).trans hh
  have hH₀ := (mul_nonneg (by positivity : (0:ℝ) ≤ 3^n) hh₀).trans hH
  rw [abs_sub_le_iff]
  refine ⟨(A.midway_value M m Y Ξ P hρ hd hh hH hn hP hz hx).trans
    (add_le_add le_rfl (le_max_right _ _)),?_⟩
  refine le_trans ?_ (add_le_add le_rfl (le_max_left _ _))
  linarith only [(A.compare M m Y Ξ P hH₀ h d).2,
    A.backward_bound M m Y Ξ P hρ hh hP hz H]

end Inputs
end Goldbach.Arithmetic.Terminal
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Inputs
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open WindowPrice NumberField Finset Board Mixer Module Moving
open Real (log)
open scoped Classical BigOperators

variable {K B E : Type} [Field K] [NumberField K] [Fintype B] [Fintype E]
  {n k l j N : ℕ} {η C ℓ H h W z ρ y : ℝ}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ}
  (A : Inputs u q (Fin 0) n k C ℓ η W z)
  (M : Mixer B) (m : Fin 0 → Bool) (Y : Schedule.Layout M ρ l j (M.notch u q))
  (Ξ : PriceSystem K) (P : ℕ → ℕ) [∀ t, NeZero (P t)] (d : ℕ → ℝ)

theorem start_from_shortage (hρ : 0 < ρ) (hh : ∀ i < N, d i ≤ h)
    (hP : ∀ t < N, log (P t) ≤ W) (hz : 0 ≤ z)
    (hy : table N (fun i t => A.shortage Ξ (P t) H h (d i)) ≤ y) :
    table N (fun i t => d i * prices K W P t) ≤
      table N (fun i t => A.nominal M m Y Ξ (P t) H h (d i)) + y := by
  refine (le_trans ?_ (add_le_add le_rfl hy))
  rw [← Moving.add]
  refine Moving.mono N fun i hi t ht => ?_
  have he := A.backward_bound M m Y Ξ (P t) (d := d i) hρ (by simpa using hh i hi)
    (hP t ht) hz H
  simpa [Board.center,rough,prices] using (sub_le_iff_le_add'.mp he)

end Goldbach.Arithmetic.Terminal.Inputs
end
end FileGBBack

section FileGBTravel
/-!
# 历史的平移

每一格只用本包的共同顶缺额和整系数宽度。两次移动在同一长方形比较。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open WindowPrice NumberField Finset Board Mixer Module Moving
open Real (log)
open scoped Classical BigOperators

variable {K B J E : Type} [Field K] [NumberField K] [Fintype B] [Fintype E] [Fintype J]
  {n k l j r : ℕ} {η C ℓ H h W z ρ x w d : ℝ} {M : Mixer B}

namespace Deep
variable (F : Deep M K E r n k x C ℓ η W z h)
include F

theorem fixed_margin (hJ : Fintype.card J ≤ r) (hH : 0 ≤ H) (hH' : H ≤ (r:ℝ)^300)
    {s : ℝ} (hs : s ≤ ((r:ℝ)^360)⁻¹) :
    margin J E n H s ≤ 1 := by
  have hR := F.time.oneR
  have hr := F.time.pos
  have hj : (Fintype.card J:ℝ) ≤ r := by exact_mod_cast hJ
  have hbound : H*(2:ℝ)^n*(Fintype.card J*Fintype.card E:ℝ)*4 ≤ (r:ℝ)^360 := by
    calc
      _ ≤ (r:ℝ)^300*r*(r*r)*4 := by
        have he := F.cardE
        have hn := F.mult
        gcongr
      _ = 4*(r:ℝ)^303 := by ring
      _ ≤ _ := grow hR (by decide) _ (by linarith only [F.time.minR])
  rw [margin,show H*((2:ℝ)^n*(Fintype.card J*Fintype.card E:ℝ)*(4*s)) =
    H*(2:ℝ)^n*(Fintype.card J*Fintype.card E:ℝ)*4*s by ring]
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans
    ((mul_le_mul_of_nonneg_right hbound (by positivity)).trans_eq
      (mul_inv_cancel₀ (by positivity)))

theorem rough_bound (hJ : Fintype.card J ≤ r) {U : ℝ} (hu : 0 ≤ U) (hU : 1+U ≤ x) :
    rough M J C ℓ z (Fintype.card J*U) (finrank ℚ K) n k ≤ (r:ℝ)^3 := by
  have hv := F.time
  have hx := hv.xpos
  have hj : (Fintype.card J:ℝ) ≤ r := by exact_mod_cast hJ
  have hp := (payment_le M (n := n) (Nat.cast_nonneg (finrank ℚ K)) F.c0 F.l0
    (hj.trans F.gain)).trans F.cap
  have h₁ : finrank ℚ K * (excessWidth M J z C ℓ n k + log 7) ≤ x + r*x := by
    calc
      _ = payment M C ℓ n k (Fintype.card J) (finrank ℚ K) +
          (Fintype.card J:ℝ) * (finrank ℚ K*z) := by
        unfold payment excessWidth drift
        ring
      _ ≤ _ := add_le_add hp (mul_le_mul hj F.axis
        (mul_nonneg (Nat.cast_nonneg _) F.z0) (Nat.cast_nonneg _))
  have h₂ : Fintype.card J*U ≤ (r:ℝ)*x :=
    mul_le_mul hj (by linarith only [hU]) hu (Nat.cast_nonneg _)
  have h₃ : x + r*x ≤ 2*((r:ℝ)*x) := by
    linarith only [le_mul_of_one_le_left hx.le hv.oneR]
  have h₄ : 2*x^2 ≤ r :=
    (mul_le_mul_of_nonneg_right
      (by linarith only [Real.add_one_le_exp 1,hv.exp] : 2 ≤ x) (sq_nonneg x)).trans
        ((pow_succ' x 2).symm.le.trans ((pow_le_pow_right₀ hv.one (by decide : 3 ≤ 8)).trans hv.power))
  calc
    _ ≤ (r:ℝ)*x*(2*(r*x)) :=
      (mul_le_mul_of_nonneg_left (h₁.trans h₃) (mul_nonneg (Nat.cast_nonneg _) hu)).trans
        (mul_le_mul_of_nonneg_right h₂ (by positivity))
    _ = (r:ℝ)^2*(2*x^2) := by ring
    _ ≤ (r:ℝ)^2*r := mul_le_mul_of_nonneg_left h₄ (sq_nonneg _)
    _ = _ := (pow_succ _ 2).symm

variable [DecidableEq J] {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ}
  (A : Inputs u q J n k C ℓ η W z) (m : J → Bool)
  (Y : Schedule.Layout M ρ l j (M.notch u q)) (Ξ : PriceSystem K)

theorem remainder (P : ℕ) [NeZero P]
    (hJ : Fintype.card J ≤ r) (hρ : 0 < ρ) (hU : 1+Y.U ≤ x)
    (hd : 0 ≤ d) (hh : d + Fintype.card J*Y.U ≤ h)
    (hH : 3^n*h ≤ H) (hH' : H ≤ (r:ℝ)^300)
    (hs : A.step ≤ ((r:ℝ)^360)⁻¹) (hP : log P ≤ W)
    (hx : ∀ i, src u q i = finrank ℚ K*z)
    (hl : A.shortage Ξ P H h (d+Fintype.card J*Y.U) ≤ (r:ℝ)^2) :
    |A.value M m Y Ξ P H h d - (d + center (board M u q m Y))*(finrank ℚ K*(W-log P))| ≤
      2*(r:ℝ)^3 := by
  have hu : 0 ≤ Y.U := (Y.bot M.root).trans (M.peak u q Y hρ _)
  have hdh := (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg (Fintype.card J)) hu)).trans hh
  have hH₀ := (mul_nonneg (by positivity : (0:ℝ) ≤ 3^n) (hd.trans hdh)).trans hH
  have hm := F.fixed_margin hJ hH₀ hH' hs
  have ht := F.loss hd hdh
  have ha : (r:ℝ)^2+1 ≤ (r:ℝ)^3 := by
    refine le_trans ?_ (grow F.time.oneR (by decide : 2 < 3) 2 (by linarith only [F.time.minR]))
    linarith only [one_le_pow₀ (n := 2) F.time.oneR]
  rw [two_mul]
  exact (A.two_sided M m Y Ξ P hρ hd hh hH F.size hP F.z0 hx).trans
    (add_le_add (F.rough_bound hJ hu hU)
      (max_le ((add_le_add hl hm).trans ha) (ht.trans (one_le_pow₀ F.time.oneR))))

end Deep
end Goldbach.Arithmetic.Terminal.Scale
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open WindowPrice NumberField Finset Board Mixer Module Moving
open Real (log)
open scoped Classical BigOperators

variable {K B J E : Type} [Field K] [NumberField K] [Fintype B] [Fintype E]
  [Fintype J] [DecidableEq J] {n k l j r : ℕ} {η C ℓ H h W z ρ x w d : ℝ}
  {M : Mixer B} {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ}
  (A : Inputs u q J n k C ℓ η W z) (m : J → Bool)
  (Y : Schedule.Layout M ρ l j (M.notch u q)) (Ξ : PriceSystem K)
  (P : ℕ → ℕ) [∀ t, NeZero (P t)]

def entry (H h d w : ℝ) (i t : ℕ) := A.value M m Y Ξ (P t) H h (d + (i:ℝ)*w)

structure Box (r a b : ℕ) (x H h d w : ℝ) : Prop where
  length : Fintype.card J ≤ r
  base : 0 < ρ
  peak : 1+Y.U ≤ x
  main : 3^n*h ≤ H
  high : H ≤ (r:ℝ)^300
  step : A.step ≤ ((r:ℝ)^360)⁻¹
  width : ∀ i, src u q i = finrank ℚ K*z
  range : ∀ i < r^6+a, 0 ≤ d + (i:ℝ)*w ∧ d + (i:ℝ)*w + Fintype.card J*Y.U ≤ h
  px : ∀ t < r^6+b, log (P t) ≤ W
  lower : ∀ i < r^6+a, ∀ t < r^6+b, A.shortage Ξ (P t) H h
    (d + (i:ℝ)*w + Fintype.card J*Y.U) ≤ (r:ℝ)^2

variable {A m Y Ξ P} {a b : ℕ} (F : Deep M K E r n k x C ℓ η W z h)
include F

theorem Box.residual (G : Box A Y Ξ P r a b x H h d w) :
    ∀ i < r^6+a, ∀ t < r^6+b, |entry A m Y Ξ P H h d w i t -
      Moving.floor (d+center (board M u q m Y)) w (prices K W P) i t| ≤ 2*(r:ℝ)^3 := by
  intro i hi t ht
  have hu := F.remainder A m Y Ξ (P t) G.length G.base G.peak (G.range i hi).1
    (G.range i hi).2 G.main G.high G.step (G.px t ht) G.width (G.lower i hi t ht)
  unfold entry Moving.floor prices
  rw [add_right_comm d]
  exact hu

theorem Box.ascend (G : Box A Y Ξ P r a 0 x H h d w) (ha : (a:ℝ) ≤ x*r^2) :
    let v := entry A m Y Ξ P H h d w
    |table (r^6) (move a 0 v) - table (r^6) v -
      (a*w) * (𝔼 t ∈ Finset.range (r^6), prices K W P t)| ≤ 4/x^7 := by
  exact (Moving.height_step (r^6) a (d+center (board M u q m Y)) w (prices K W P)
    (entry A m Y Ξ P H h d w) (pow_pos F.time.pos _) (G.residual (m := m) F)).trans
      (both_small F.time.pos F.time.one F.time.power ha)

theorem Box.paid (G : Box A Y Ξ P r 0 1 x H h d w) {p : ℝ}
    (hp : ∀ t, log (P (1+t)) - log (P t) = p) :
    let v := entry A m Y Ξ P H h d w
    |table (r^6) v - table (r^6) (move 0 1 v) -
      finrank ℚ K*p * (𝔼 i ∈ Finset.range (r^6), (d + center (board M u q m Y) + (i:ℝ)*w))| ≤
        4/x^7 := by
  have h₁ (t) : prices K W P t - prices K W P (1+t) = finrank ℚ K*p := by
    rw [prices,prices,← hp t]
    ring
  have ht : ((1:ℕ):ℝ) ≤ x*r^2 := by
    rw [Nat.cast_one]
    exact F.time.one.trans (le_mul_of_one_le_right F.time.xpos.le (one_le_pow₀ F.time.oneR))
  exact (Moving.prefix_step (r^6) (d+center (board M u q m Y)) w (prices K W P)
    (entry A m Y Ξ P H h d w) (pow_pos F.time.pos _) h₁ (G.residual (m := m) F)).trans
      (both_small F.time.pos F.time.one F.time.power ht)

end Goldbach.Arithmetic.Terminal.Scale
end
end FileGBTravel

section FileGBSeason
/-!
# 同一列参数上的终端资源

b₀ 先固定，ν 可沿任一趋于无穷的子列。校准中另取 r = 2^ν，
批量 b = b₀·2^(ν²)，前缀顶 r^250，标记顶 r^300。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open WindowPrice NumberField Finset Board Mixer Module Moving Filter Topology
open Real (log)
open scoped Classical BigOperators

variable {K B E : Type} [Field K] [NumberField K] [Fintype B] [Fintype E]
  {n ν b : ℕ} {C ℓ W z : ℝ}

def blocks (b ν : ℕ) := b * 2^(ν^2)
def mesh (b ν : ℕ) := 1 / (16*(blocks b ν:ℝ))
def slack (b ν : ℕ) := ((blocks b ν:ℝ)^4)⁻¹
def box (b ν : ℕ) := 64 * log (blocks b ν)

structure Season (M : Mixer B) (K E : Type) [Field K] [NumberField K] [Fintype E]
    (b ν : ℕ) : Prop where
  base : 0 < b
  large : 400 ≤ ν
  logbase : log b ≤ ν
  time : Clock (2^ν) ((ν:ℝ)^10)
  deg : 15*(finrank ℚ K:ℝ) ≤ ν
  rankB : (Fintype.card B:ℝ) ≤ ν
  rankE : (Fintype.card E:ℝ) ≤ ν
  bad : log (NumberField.discr K).natAbs ≤ ν
  cheb : Warm.fixedCost+1 ≤ ν
  extra : M.excess + log 7 ≤ ν

theorem seasons (M : Mixer B) (K E : Type) [Field K] [NumberField K] [Fintype E]
    (hb : 0 < b) : ∀ᶠ ν in atTop, Season M K E b ν := by
  have hs (x : ℝ) : ∀ᶠ ν : ℕ in atTop, x ≤ (ν:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x)
  filter_upwards [eventually_ge_atTop 400,hs (log b),clocks,hs (15*(finrank ℚ K:ℝ)),
    hs (Fintype.card B),hs (Fintype.card E),hs (log (NumberField.discr K).natAbs),
    hs (Warm.fixedCost+1),hs (M.excess + log 7)]
    with ν hl hb' ht hd hB hE ha hc hm
  exact ⟨hb,hl,hb',ht,hd,hB,hE,ha,hc,hm⟩

namespace Season
variable {M : Mixer B} (F : Season M K E b ν)
include F

theorem big : (400:ℝ) ≤ ν := by exact_mod_cast F.large

theorem one : (1:ℝ) ≤ ν := by linarith only [F.big]

theorem one_nat : 1 ≤ ν := by exact_mod_cast F.one

theorem degree : (finrank ℚ K:ℝ) ≤ ν := by
  linarith only [F.deg,Nat.cast_nonneg (α := ℝ) (finrank ℚ K)]

theorem up {a : ℕ} (ha : a ≤ 10) : (ν:ℝ)^a ≤ ((2^ν:ℕ):ℝ) :=
  (pow_le_pow_right₀ F.one ha).trans F.time.le

theorem start : (ν:ℝ) ≤ ((2^ν:ℕ):ℝ) :=
  (le_self_pow₀ F.one (by decide : (10:ℕ) ≠ 0)).trans F.time.le

theorem growth : ((2^ν:ℕ):ℝ)^400 ≤ blocks b ν := by
  have hp : ν*400 ≤ ν^2 := by simpa only [sq] using Nat.mul_le_mul_left ν F.large
  rw [blocks,Nat.cast_pow,Nat.cast_ofNat,← pow_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hp).trans
    (le_mul_of_one_le_left (by positivity) (by exact_mod_cast F.base : (1:ℝ) ≤ b))

theorem gain : ((2^ν:ℕ):ℝ) ≤ (2:ℝ)^(ν^2) := by
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact pow_le_pow_right₀ (by norm_num) (le_self_pow₀ F.one_nat (by decide))

theorem positive : 1 ≤ (blocks b ν:ℝ) := (one_le_pow₀ F.time.oneR).trans F.growth

theorem fine : mesh b ν ≤ (((2^ν:ℕ):ℝ)^360)⁻¹ := by
  rw [mesh,← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (((pow_le_pow_right₀ F.time.oneR (by decide : 360 ≤ 400)).trans F.growth).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)))

theorem tiny {a : ℕ} (ha : a ≤ 400) : slack b ν ≤ (((2^ν:ℕ):ℝ)^a)⁻¹ := by
  rw [slack,← one_div,← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (((pow_le_pow_right₀ F.time.oneR ha).trans F.growth).trans
      (le_self_pow₀ F.positive (by decide)))

theorem box_nonneg : 0 ≤ box b ν := mul_nonneg (by norm_num) (Real.log_nonneg F.positive)

theorem box_le : box b ν ≤ (ν:ℝ)^3 := by
  have hb := F.base
  have h₂ : log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [box,blocks,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Nat.cast_pow]
  have h₁ : log b ≤ (ν:ℝ)^2 := F.logbase.trans (le_self_pow₀ F.one (by decide))
  have h₃ := mul_le_of_le_one_right (sq_nonneg (ν:ℝ)) h₂
  exact le_trans (by linarith only [h₁,h₃])
    (grow F.one (by decide : 2 < 3) 128 (by linarith only [F.big]))

theorem cap_bound (hn : (2:ℝ)^n ≤ (ν:ℝ)^5) (hC : C ≤ (ν:ℝ)^3) (hl : ℓ ≤ (ν:ℝ)^3) :
    Terminal.cap M C ℓ (finrank ℚ K) n ≤ (ν:ℝ)^10 := by
  have h₀ : 11*C+3*ℓ ≤ 14*(ν:ℝ)^3 := by linarith only [hC,hl]
  have hx := mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ (2:ℝ)^n)
  have hy := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 14*(ν:ℝ)^3)
  have hz := F.extra.trans (le_self_pow₀ F.one (by decide : (8:ℕ) ≠ 0))
  calc
    _ ≤ (finrank ℚ K:ℝ)*(15*(ν:ℝ)^8) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      linarith only [hx,hy,hz]
    _ = 15*(finrank ℚ K:ℝ)*(ν:ℝ)^8 := by ring
    _ ≤ _ := grow F.one (by decide) _ F.deg

set_option maxHeartbeats 950000 in
theorem supply (hn : (2:ℝ)^n ≤ (ν:ℝ)^5) (hc : 0 ≤ C) (hC : C ≤ (ν:ℝ)^3)
    (hz : 0 ≤ z) (hz' : z ≤ (ν:ℝ)^5) (hL : ((2^ν:ℕ):ℝ)^12 ≤ W)
    (hW : W ≤ ((2^ν:ℕ):ℝ)^101) :
    Deep M K E (2^ν) n (ν^2) ((ν:ℝ)^10) C (box b ν) (slack b ν) W z (((2^ν:ℕ):ℝ)^250) := by
  refine ⟨⟨F.time,F.degree.trans F.start,F.rankB.trans F.start,F.rankE.trans F.start,
    F.bad.trans F.start,F.cheb.trans F.start,hC.trans (F.up (by decide)),hc,F.box_nonneg,
    hz,hz'.trans (F.up (by decide)),?_,hn.trans (F.up (by decide)),F.gain,
    F.cap_bound hn hC F.box_le,by unfold slack; positivity,F.tiny (by decide),
    by positivity,hL,hW⟩,F.tiny le_rfl,le_rfl⟩
  exact (mul_le_mul_of_nonneg_left hz' (Nat.cast_nonneg _)).trans
    (grow F.one (by decide) _ F.degree)

end Season
end Goldbach.Arithmetic.Terminal.Scale
end

/-!
# 同一长方形上的量化数据

取两条自然数轴，升顶用 H* / r²，前缀乘子用固定整数幂。
等宽费用选取固定步长的下整点，剩余宽度小于一步。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open WindowPrice NumberField Finset Board Mixer Module Moving Filter
open Real (log)
open scoped Classical BigOperators

variable {B E K : Type} [Field K] [NumberField K] [Fintype B] [Fintype E]
  {r n k m a : ℕ} {x s t H w U W : ℝ}

def rounded (r : ℕ) (s t : ℝ) := s + (⌊(r:ℝ)^100/t⌋₊:ℝ)*t

def powers (m a i : ℕ) := m^(1+i*a)

instance powers_ne (m a i : ℕ) [NeZero m] : NeZero (powers m a i) :=
  ⟨pow_ne_zero _ (NeZero.ne m)⟩

theorem rate (m a i : ℕ) :
    log (powers m a (1+i)) - log (powers m a i) = a*log m := by
  rw [powers,powers,Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow]
  push_cast
  ring

theorem pay (m a i : ℕ) :
    log (powers m a i) = log m + (i:ℝ)*(a*log m) := by
  rw [powers,Nat.cast_pow,Real.log_pow]
  push_cast
  ring

set_option maxRecDepth 4500 in
theorem rounding (r : ℕ) (s : ℝ) (ht : 0 < t) :
    rounded r s t ≤ s + (r:ℝ)^100 ∧ s + (r:ℝ)^100 < rounded r s t + t := by
  have hl := (le_div_iff₀ ht).mp (Nat.floor_le (div_nonneg (by positivity : 0 ≤ (r:ℝ)^100) ht.le))
  have hu := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one ((r:ℝ)^100/t))
  unfold rounded
  refine ⟨add_le_add le_rfl hl,?_⟩
  rw [add_mul,one_mul] at hu
  exact (add_lt_add_right hu s).trans_eq (add_assoc s _ _).symm

namespace Clock
variable (F : Clock r x)
include F

set_option maxRecDepth 4500 in
theorem round (h₀ : 0 ≤ s) (hs : s ≤ r) (ht : 0 < t) (ht' : t ≤ r) :
    (r:ℝ)^12 ≤ rounded r s t ∧ rounded r s t ≤ (r:ℝ)^101 := by
  obtain ⟨hl,hu⟩ := rounding r s ht
  have h₂ : 2 ≤ (r:ℝ) := by linarith only [F.minR]
  have h₁ := F.oneR
  refine ⟨?_,hl.trans ?_⟩
  · have he := grow h₁ (by decide : 12 < 100) _ h₂
    have hx := le_self_pow₀ h₁ (by decide : (12:ℕ) ≠ 0)
    have hw : (r:ℝ)^12 + t ≤ s + (r:ℝ)^100 := by
      refine le_trans (add_le_add le_rfl (ht'.trans hx)) ?_
      rw [← two_mul]
      exact he.trans (le_add_of_nonneg_left h₀)
    exact le_of_add_le_add_right (hw.trans hu.le)
  · refine le_trans ?_ (grow h₁ (by decide : 100 < 101) _ h₂)
    rw [two_mul]
    exact add_le_add (hs.trans (le_self_pow₀ h₁ (by decide : (100:ℕ) ≠ 0))) le_rfl

theorem right {i a : ℕ} (ha : (a:ℝ) ≤ x*r^2) (hi : i < r^6+a) :
    (i:ℝ) ≤ (r:ℝ)^7 := by
  have hj : (i:ℝ) ≤ (r:ℝ)^6+a := by exact_mod_cast hi.le
  have hb : x*(r:ℝ)^2 ≤ (r:ℝ)^6 := grow F.oneR (by decide) _ F.le
  refine hj.trans (le_trans ?_
    (grow F.oneR (by decide : 6 < 7) 2 (by linarith only [F.minR])))
  linarith only [ha,hb]

theorem right_one {i : ℕ} (hi : i < r^6+1) : (i:ℝ) ≤ (r:ℝ)^7 := by
  refine F.right ?_ hi
  rw [Nat.cast_one]
  exact F.one.trans (le_mul_of_one_le_right F.xpos.le (one_le_pow₀ F.oneR))

theorem price {i : ℕ} (hm : log m ≤ r) (ha : a*log m ≤ r) (hi : i < r^6+1) :
    log (powers m a i) ≤ (r:ℝ)^10 := by
  rw [pay]
  have h₁ : i*(a*log m) ≤ (r:ℝ)^8 :=
    (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right (F.right_one hi) (Nat.cast_nonneg _)).trans_eq
        (pow_succ (r:ℝ) 7).symm)
  exact (add_le_add (hm.trans (le_self_pow₀ F.oneR (by decide : (8:ℕ) ≠ 0))) h₁).trans
    ((two_mul _).symm.le.trans (grow F.oneR (by decide) _ (by linarith only [F.minR])))

theorem price_le {i : ℕ} (hm : log m ≤ r) (ha : a*log m ≤ r) (hi : i < r^6+1)
    (hW : (r:ℝ)^12 ≤ W) : log (powers m a i) ≤ W :=
  (F.price hm ha hi).trans ((pow_le_pow_right₀ F.oneR (by decide)).trans hW)

theorem ceiling {i a j : ℕ} (hj : j ≤ r) (hU : 1+U ≤ x)
    (hw : w ≤ r) (ha : (a:ℝ) ≤ x*r^2) (hi : i < r^6+a) :
    (r:ℝ)^6 + i*w + j*U ≤ (r:ℝ)^9 := by
  have h₀ : (j:ℝ) ≤ r := by exact_mod_cast hj
  have h₁ : U ≤ r := by linarith only [hU,F.le]
  have h₂ : (i:ℝ)*w ≤ (r:ℝ)^8 :=
    (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right (F.right ha hi) (Nat.cast_nonneg _)).trans_eq
        (pow_succ (r:ℝ) 7).symm)
  have h₃ : (j:ℝ)*U ≤ (r:ℝ)^8 :=
    (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right h₀ (Nat.cast_nonneg _)).trans
        ((sq (r:ℝ)).symm.le.trans (pow_le_pow_right₀ F.oneR (by decide))))
  refine le_trans ?_ (grow F.oneR (by decide : 8 < 9) 3 (by linarith only [F.minR]))
  linarith only [h₂,h₃,pow_le_pow_right₀ F.oneR (by decide : 6 ≤ 8)]

theorem height {i a : ℕ} (hU : 1+U ≤ x) (hw : w ≤ r)
    (ha : (a:ℝ) ≤ x*r^2) (hi : i < r^6+a) :
    (r:ℝ)^6 + i*w + r*U ≤ (r:ℝ)^9 := F.ceiling le_rfl hU hw ha hi

theorem scale {V : ℝ} (hv : V ≤ x) : V/(r:ℝ)^2 ≤ r := by
  have hr := F.pos
  exact (div_le_iff₀ (by positivity)).mpr
    ((hv.trans F.le).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ F.oneR)))

theorem width {q : ℕ} (hq : (q:ℝ) ≤ x) : ((q*r^2:ℕ):ℝ) ≤ x*r^2 := by
  rw [Nat.cast_mul,Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right hq (sq_nonneg _)

theorem rise {q : ℕ} (V : ℝ) : ((q*r^2:ℕ):ℝ) * (V/(r:ℝ)^2) = q*V := by
  have hr := F.pos
  rw [Nat.cast_mul,Nat.cast_pow,mul_assoc,mul_div_cancel₀ _ (by positivity)]

end Clock
end Goldbach.Arithmetic.Terminal.Scale
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open WindowPrice NumberField Finset Board Mixer Module Moving Filter
open Real (log)
open scoped Classical BigOperators

variable {K B E J D : Type} [Field K] [NumberField K] [Fintype B] [Fintype E]
  [Fintype J] {n k l j r m a : ℕ} {η C ℓ W z ρ x w : ℝ}
  {M : Mixer B} {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ}
  (Y : Schedule.Layout M ρ l j (M.notch u q)) (Ξ : PriceSystem K)
  [NeZero m]

def depth (r : ℕ) (w : ℝ) (i : ℕ) := (r:ℝ)^6 + i*w

theorem Clock.corridor {b i g : ℕ} {U : ℝ}
    (F : Clock r x) (hj : g ≤ r) (hu : 0 ≤ U) (hU : 1+U ≤ x)
    (hw : 0 ≤ w) (hw' : w ≤ r) (hb : (b:ℝ) ≤ x*r^2) (hi : i < r^6+b) :
    (r:ℝ)^6 ≤ depth r w i + g*U ∧ depth r w i + g*U ≤ (r:ℝ)^9 := by
  unfold depth
  exact ⟨(le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)),
    F.ceiling hj hU hw' hb hi⟩

variable (F : Deep M K E r n k x C ℓ η W z ((r:ℝ)^250))

include F in
theorem rectangle (A : Inputs u q J n k C ℓ η W z)
    (hJ : Fintype.card J ≤ r) (hρ : 0 < ρ) (hU : 1+Y.U ≤ x)
    (hw : 0 ≤ w) (hw' : w ≤ r)
    (hm : log m ≤ r) (ha : a*log m ≤ r)
    (hx : ∀ i, src u q i = finrank ℚ K*z)
    (hs : A.step ≤ ((r:ℝ)^360)⁻¹)
    (hl : ∀ t ≤ r^6, ∀ d : ℝ, (r:ℝ)^6 ≤ d → d ≤ (r:ℝ)^9 →
      A.shortage Ξ (powers m a t) ((r:ℝ)^300) ((r:ℝ)^250) d ≤ (r:ℝ)^2)
    {b c : ℕ} (hb : (b:ℝ) ≤ x*r^2) (hc : c ≤ 1) :
    Box A Y Ξ (powers m a) r b c x ((r:ℝ)^300) ((r:ℝ)^250) ((r:ℝ)^6) w := by
  have hu : 0 ≤ Y.U := (Y.bot M.root).trans (M.peak u q Y hρ _)
  refine ⟨hJ,hρ,hU,F.markers,le_rfl,hs,hx,?_,?_,?_⟩
  · intro i hi
    exact ⟨by positivity,(F.time.ceiling hJ hU hw' hb hi).trans (pow_le_pow_right₀ F.time.oneR (by decide))⟩
  · intro t ht
    exact F.time.price_le hm ha (by omega : t < r^6+1) F.lo
  · intro i hi t ht
    obtain ⟨hd,he⟩ := F.time.corridor hJ hu hU hw hw' hb hi
    exact hl t (by omega) _ hd he

variable (mix : D → Bool) (live : List D → Prop)
  (A : ∀ s : List D, live s → s.length ≤ r → Inputs u q (Fin s.length) n k C ℓ η W z)
  [IsGalois ℚ K]

set_option maxHeartbeats 1280000 in
theorem launch (F : Deep M K E r n k x C ℓ η W z ((r:ℝ)^250))
    (hρ : 0 < ρ) (hU : 1+Y.U ≤ x) (hw : 0 ≤ w) (hw' : w ≤ r)
    (hm : log m ≤ r) (ha : a*log m ≤ r)
    (hx : ∀ i, src u q i = finrank ℚ K*z)
    (hlm : ∀ s : List D, ∀ hs : live s, ∀ hr : s.length = r,
      let Z := (A s hs hr.le).V
      (∀ i, bottom r ≤ (Z i).lo) ∧ (∀ i, (Z i).hi ≤ room r) ∧ Period.Arch.DisjointTags Z)
    (ok : List D → D → Prop) (h0 : live [])
    (next : ∀ s : List D, live s → s.length < r → ∀ c, ok s c → live (c::s))
    (base : List D → D → Cell)
    (start : table (r^6) (fun i t => (A [] h0 (Nat.zero_le _)).shortage Ξ (powers m a t)
      ((r:ℝ)^300) ((r:ℝ)^250) (depth r w i)) ≤ 1)
    (step : ∀ s : List D, live s → s.length < r → ∀ c, ok s c →
      table (r^6) (actual M Y Ξ (powers m a) (depth r w) mix live A ((r:ℝ)^300) ((r:ℝ)^250) s) ≤
        table (r^6) (base s c) + 1/x) :
    ∃ s : List D, live s ∧ s.length < r ∧ ∀ c, ok s c →
      shortfall (r^6) (actual M Y Ξ (powers m a) (depth r w) mix live A
        ((r:ℝ)^300) ((r:ℝ)^250)) base
        (M.fees u q Y mix (prices K W (powers m a))) (Board.scale B) s c ≤
          Board.scale B * (125/x) := by
  have hN : (↑(0:ℕ):ℝ) ≤ x*r^2 := by rw [Nat.cast_zero]; exact mul_nonneg F.time.xpos.le (sq_nonneg _)
  have he (i) (hi : i < r^6) : depth r w i + r*Y.U ≤ (r:ℝ)^250 :=
    (F.time.height hU hw' hN hi).trans (pow_le_pow_right₀ F.time.oneR (by decide))
  have hu : 0 ≤ Y.U := (Y.bot M.root).trans (M.peak u q Y hρ _)
  refine deep_select M Y Ξ (powers m a) (depth r w) mix live A F hρ hU
    (fun _ _ => le_add_of_nonneg_right (by positivity)) he F.markers hx
    (fun t ht => F.time.price hm ha (Nat.lt_succ_of_lt ht)) hlm ok h0 next base
    (e₀ := 1) (e₁ := 1/x) le_rfl (div_mul_cancel₀ _ F.time.xpos.ne').le ?_ step
  exact (A [] h0 (Nat.zero_le _)).start_from_shortage M (fun j => mix ([].get j)) Y Ξ
    (powers m a) (depth r w) hρ
    (fun i hi => (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hu)).trans (he i hi))
    (fun t ht => F.time.price_le hm ha (Nat.lt_succ_of_lt ht) F.lo) F.z0 start

end Goldbach.Arithmetic.Terminal.Scale
end
end FileGBSeason

section FileGBSmallLedger
/-!
# 小素位的前缀与三项差额

一列使用所有被测有理素数之积，指数从一开始。每个地方按剩余素数
读同一指数。总账中旧前缀的对数费用与剩余宽度正好补足母格宽度。
-/
noncomputable section
namespace Goldbach.Cubic.Period.Book
open Goldbach.Arithmetic Goldbach.Arithmetic.Terminal Goldbach.Arithmetic.Terminal.Scale
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets NumberField Finset Module
open Real (log)
open scoped Classical BigOperators

variable (A p N : ℕ)

def primeIndex : ↥(run A p N) ↪ Nat.Primes where
  toFun q := ⟨q.val,prime_run q.val q.property⟩
  inj' := by
    intro q r h
    apply Subtype.ext
    exact congrArg (fun v : Nat.Primes => v.val) h

def bag : Finset Nat.Primes := (run A p N).attach.map (primeIndex A p N)

theorem in_bag (q : Nat.Primes) : q ∈ bag A p N ↔ q.val ∈ run A p N := by
  unfold bag
  constructor
  · intro h
    obtain ⟨a,_,rfl⟩ := mem_map.mp h
    exact a.property
  · intro h
    exact mem_map.mpr ⟨⟨q.val,h⟩,mem_attach _ _,Subtype.ext rfl⟩

def modulus := Schedule.base (bag A p N)

instance modulus_ne : NeZero (modulus A p N) :=
  ⟨(Schedule.base_pos _).ne'⟩

theorem modulus_prod : modulus A p N = ∏ q ∈ run A p N, q := by
  rw [modulus,Schedule.base,bag,prod_map]
  exact prod_attach _ (fun q => q)

variable (f i : ℕ) {K : Type} [Field K] [NumberField K]

def digitCost (v : FinPlace K) := ((1+i*f:ℕ):ℝ)*log v.resPrime.val

theorem digit_sum (x : ℝ) :
    total (K := K) (run A p N) (fun v => digitCost f i v*x) =
      log (powers (modulus A p N) f i)*x := by
  have hn : ∀ q ∈ run A p N, (q:ℝ) ≠ 0 :=
    fun q h => Nat.cast_ne_zero.mpr (prime_run _ h).ne_zero
  rw [powers,Nat.cast_pow,Real.log_pow,modulus_prod,Nat.cast_prod,Real.log_prod hn]
  exact (prime_above (K := K) (run A p N) (fun q => ((1+i*f:ℕ):ℝ)*log q*x)
    prime_run).trans (by rw [Finset.mul_sum,Finset.sum_mul])

set_option maxHeartbeats 600000 in
theorem digit_local (v : FinPlace K) (h : v ∈ above K (run A p N)) :
    -log (v.abv (powers (modulus A p N) f i)) = digitCost f i v := by
  have hn : ∀ q ∈ bag A p N, v.abv q.val ≠ 0 :=
    fun q _ => (v.abv.pos (show (q.val:K) ≠ 0 from Nat.cast_ne_zero.mpr q.property.ne_zero)).ne'
  have hs : -log (v.abv (modulus A p N)) = log v.resPrime.val := by
    rw [modulus,Schedule.base,Nat.cast_prod,map_prod,Real.log_prod hn,← sum_neg_distrib]
    simp_rw [log_base]
    have hq : v.resPrime ∈ bag A p N := (in_bag _ _ _ _).mpr (above_iff.mp h)
    rw [sum_eq_single_of_mem v.resPrime hq,if_pos rfl]
    intro q _ hne
    exact if_neg (fun he => hne (Subtype.ext he.symm))
  rw [powers,Nat.cast_pow,map_pow,Real.log_pow,← mul_neg,hs]
  rfl

theorem width_recovery [IsGalois ℚ K] (W x : ℝ) :
    total (K := K) (run A p N) (fun v => digitCost f i v*x) +
      prices K W (powers (modulus A p N) f) i * (x / Fintype.card Gal(K/ℚ)) =
      x*W := by
  have he : Fintype.card Gal(K/ℚ) = finrank ℚ K := by
    rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]
  have hp : (Fintype.card Gal(K/ℚ):ℝ) ≠ 0 := by positivity
  rw [digit_sum,prices,← he]
  field_simp <;> ring

end Goldbach.Cubic.Period.Book
end

/-!
# 每格先作有符号抵消

所有冷、温读数都已乘整组大小。混合读数没有抬储备，原顶有抬储备，
所以比较两者时在温差内补回一份储备费。两相邻前缀允许用不同格的价格。
-/
noncomputable section
namespace Goldbach.Arithmetic.Small
open Goldbach.Cubic.Period Goldbach.Cubic.Period.Book
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Jets
open NumberField Finset
open scoped Classical BigOperators

structure Costs (K : Type) [Field K] [NumberField K] where
  old : ℝ
  start : ℝ
  left : ℝ
  right : ℝ
  warm : FinPlace K → ℝ
  mixed : FinPlace K → ℝ

namespace Costs
variable {K : Type} [Field K] [NumberField K] (C : Costs K)
  (A p N : ℕ) (prior fee : FinPlace K → ℝ) (H Z l r : ℝ)

def saving (V : Finset ℕ) :=
  total V (fun v => C.start - C.warm v) + C.start - C.left

def gap := C.start - C.old - (H+Z)
def pureGap := C.left - C.old - (H+Z+l)
def mixGap := C.right - C.old - (H+r)

def contact (v : FinPlace K) := prior v - (C.right - C.mixed v)
def overlap (v : FinPlace K) := fee v - (C.mixed v - C.warm v + Z)

theorem residue :
    C.contact prior + C.overlap fee Z =
      prior + fee - (fun v => C.start - C.warm v) +
        (fun _ => C.start - C.right - Z) := by
  funext v
  simp only [Pi.add_apply,Pi.sub_apply,contact,overlap]
  ring

set_option maxHeartbeats 450000 in
theorem balance (x : ℝ) :
    total (run A p N) fee - (run A p N).card*r - l - x =
      C.saving (run A p N) - (total (run A p N) prior + x) +
        C.pureGap H Z l + (run A p N).card*C.mixGap H r -
        (((run A p N).card:ℝ)+1)*C.gap H Z +
        total (run A p N) (C.contact prior + C.overlap fee Z) := by
  rw [C.residue,map_add,map_sub,map_add,Book.total_const]
  unfold saving gap pureGap mixGap
  ring

theorem bound (x y a b c z : ℝ) {d e : FinPlace K → ℝ}
    (hs : C.saving (run A p N) ≤ y)
    (hw : z = total (run A p N) prior + x)
    (hl : C.pureGap H Z l ≤ a)
    (hr : C.mixGap H r ≤ b)
    (hz : -C.gap H Z ≤ c)
    (hd : ∀ v ∈ above K (run A p N), C.contact prior v ≤ d v)
    (he : ∀ v ∈ above K (run A p N), C.overlap fee Z v ≤ e v) :
    total (run A p N) fee - (run A p N).card*r - l - x ≤
      y-z+a+(run A p N).card*b+(((run A p N).card:ℝ)+1)*c+total (run A p N) (d+e) := by
  rw [C.balance A p N prior fee H Z l r,hw,sub_eq_add_neg _ (_*C.gap H Z),← mul_neg]
  refine add_le_add (add_le_add (add_le_add (add_le_add (sub_le_sub hs le_rfl) hl)
    (mul_le_mul_of_nonneg_left hr (by positivity)))
    (mul_le_mul_of_nonneg_left hz (by positivity))) ?_
  change (∑ v ∈ above K (run A p N),
    v.place.weight*(C.contact prior v+C.overlap fee Z v)) ≤
      ∑ v ∈ above K (run A p N), v.place.weight*(d v+e v)
  exact Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left
    (add_le_add (hd v hv) (he v hv)) v.place.weight_pos.le

end Costs
end Goldbach.Arithmetic.Small
end
end FileGBSmallLedger

section FileRieszClockPrism
/-!
SPDX-License-Identifier: Apache-2.0

# 改用可实施的局部模型

固定原表与参考读数。在所有位置同时选择可实施模型。改用这些模型后，
每处的标量费用、总扣款、各叶读数都保持原值，故参考表本身无需可实施。
-/

noncomputable section
namespace Goldbach.Arithmetic.Diagonal

open Goldbach.Cubic.Period Goldbach.Cubic.Period.Family
open Goldbach.Cubic.Period.LatticeData
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open NumberField Finset Filter Mixer
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [LinearOrder Gal(K/ℚ)]
  {B H U : Type} [Fintype B] [Fintype H] [Fintype U]
  (u : H → Band Gal(K/ℚ)) (q : B → H → ℕ) (R : Mixer B)
  (L : ∀ p : Nat.Primes, ℝ → LatticeData p)
  (P Q : ∀ v : FinPlace K, Prism v.resPrime K)
  (F : FormData K) (p : Nat.Primes) (T : ℕ) (x : ℝ)

theorem amount_eq (a : H → ℕ) (v : FinPlace K) :
    amount L P x u a v = amount L Q x u a v :=
  (scalar_amount v (P v) (P v) (L v.resPrime x) u a).trans
    (scalar_amount v (Q v) (P v) (L v.resPrime x) u a).symm

theorem rem_eq (a : H → ℕ) (hc : ∀ l, (L l x).covers u) :
    (Book.data L P F p.val).rem x (withOrders u a) =
      (Book.data L Q F p.val).rem x (withOrders u a) := by
  let z := Book.enum K (Book.above K (Book.small F.cutoff p.val))
  let w := fun i => (z i).place.weight
  have h : ∀ l, (L l x).covers (withOrders u a) := hc
  have ha : ∀ i, (withOrders u a i).amp = a i := fun _ => rfl
  refine (LatticeData.remainder (withOrders u a) a L P z w F x ha h).trans ?_
  refine Eq.trans ?_ (LatticeData.remainder (withOrders u a) a L Q z w F x ha h).symm
  exact sum_congr rfl fun i _ =>
    congrArg (fun y => w i * y) (amount_eq (withOrders u a) L P Q x a (z i))

theorem leaf_eq (a : H → ℕ) (hc : ∀ l, (L l x).covers u) :
    (Book.data L P F p.val).W x (withOrders u a) =
      (Book.data L Q F p.val).W x (withOrders u a) := by
  rw [Reading.W,Reading.W,rem_eq u L P Q F p x a hc]
  rfl

def sheets (s : B → U → H → ℕ) :=
  ∑ i, ∑ l, (Book.data L P F p.val).W x (withOrders u (s i l))

theorem sheets_eq (s : B → U → H → ℕ) (hc : ∀ l, (L l x).covers u) :
    sheets u L P F p x s = sheets u L Q F p x s := by
  exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => leaf_eq u L P Q F p x (s i l) hc

theorem assessed_eq (hs : Arch.DisjointTags u) (hc : ∀ l, (L l x).covers u)
    (c j : ℕ) (t : B → ℝ) :
    R.assessed L P x u q c j t = R.assessed L Q x u q c j t := by
  funext v
  exact (R.assessed_price v (P v) u L P x q c j t hs hc).trans
    (R.assessed_price v (P v) u L Q x q c j t hs hc).symm

theorem balance_eq (hs : Arch.DisjointTags u) (hc : ∀ l, (L l x).covers u)
    (A j : ℕ) (b H₀ : ℝ) (t : B → ℝ) :
    R.atTwo u q L P F p T x A j b H₀ t = R.atTwo u q L Q F p T x A j b H₀ t := by
  let S := Book.run F.cutoff p.val T
  let f := inflate q A
  exact congrArg (fun h : FinPlace K → ℝ =>
    Book.total S h - S.card * R.rightOff u f b H₀ t - R.leftOff u f b H₀ t -
      b * (depthSum u f / Fintype.card Gal(K/ℚ)))
    (assessed_eq u f R L P Q x hs hc 2 j t)

/-- 两种写法列出的底素数完全一致。 -/
theorem bag_eq (a p n : ℕ) : Book.bag a p n = Schedule.support (Book.run a p n) := by
  ext l
  exact (Book.in_bag a p n l).trans mem_subtype.symm

omit [IsGalois ℚ K] [LinearOrder Gal(K/ℚ)] in
/-- 精度在选择副本数之前给定。 -/
theorem reserve (z : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : ℝ, 0 < e ∧ depthSum u q * z * e ≤ ε := by
  have hn : 0 ≤ depthSum u q := sum_nonneg fun i _ => (Mixer.nonneg u (q i)).2
  have hz : 0 ≤ depthSum u q * z := mul_nonneg hn (Nat.cast_nonneg _)
  refine ⟨ε/(depthSum u q * z + 1),by positivity,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [hε]

omit [IsGalois ℚ K] [LinearOrder Gal(K/ℚ)] in
theorem amplified {A n z : ℕ} (hn : 2^n = A*z) {e ε : ℝ}
    (he : depthSum u q * z * e ≤ ε) (W : ℝ) :
    (2:ℝ)^n*A*W + depthSum u (inflate q A)*(2^n*e) ≤ (A:ℝ)^2*(z*W+ε) := by
  have hn' : (2:ℝ)^n = (A:ℝ)*z := by exact_mod_cast hn
  rw [hn',depth_inflated]
  calc
    _ = (A:ℝ)^2*(z*W + depthSum u q*z*e) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl he) (sq_nonneg _)

/-- 这一目标只用可实施坐标。误差常数可依赖精度，不依赖放大次数。 -/
def Realized (s : B → U → H → ℕ) (z : ℕ) (e : ℝ) : Prop :=
  ∃ c : ℝ, ∃ᶠ d : ℕ in atTop, ∀ j, Fits p z (digits d) (copies d) j →
    ∃ n, 2^n = copies d * z ∧ ∃ b h t,
      R.atTwo u q L Q F p T x (copies d) j b h t ≤
      (2:ℝ)^n * copies d * sheets u L Q F p x s +
        depthSum u (inflate q (copies d)) * (2^n*e) + (copies d:ℝ)*digits d*c

theorem payment (s : B → U → H → ℕ) (z : ℕ) (hs : Arch.DisjointTags u)
    (hc : ∀ l, (L l x).covers u) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ Q : ∀ v : FinPlace K, Prism v.resPrime K,
      (∀ v, Available v (Q v)) → ∀ e : ℝ, 0 < e →
        Realized u q R L Q F p T x s z e) :
    Bills u q R L P F p T x z (z * sheets u L P F p x s + ε) := by
  obtain ⟨Q,hQ⟩ := all_places K
  obtain ⟨e,he,hcap⟩ := reserve u q z hε
  obtain ⟨c,hc'⟩ := h Q hQ e he
  refine ⟨c,hc'.mono fun d hd j hj => ?_⟩
  obtain ⟨n,hn,b,h,t,hl⟩ := hd j hj
  refine ⟨b,h,t,?_⟩
  rw [balance_eq u q R L P Q F p T x hs hc,sheets_eq u L P Q F p x s hc]
  exact hl.trans (add_le_add (amplified u q hn hcap _) le_rfl)

end Goldbach.Arithmetic.Diagonal
end
end FileRieszClockPrism

section FileGBHeight
/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
The local PriceTangent file supplies the scalar, stability, and final
amplification arguments from Price/Height/Obstruction.lean.
Goldbach change. Permit a different cheap error at each infinite place,
subtract the two high parts, and charge both rates at the same power.
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.TwoSided

open Real NumberField Filter Topology
open OAI.NumberTheory.Transcendence Tensor Arith Gauge

variable {K X : Type} [Field K] [Finite X]
  {H : ColdPrice K} {L : Layout Plane X} {S : Finset Plane}
  {T Z : X → K} {r : Place K → ℝ} {h g θ μ : ℝ}

private lemma val_smul_eq (H : ColdPrice K) (L : Layout Plane X)
    {c : K} (hc : c ≠ 0) (T) : H.val L (c • T) = H.val L T := by
  rw [H.val_smul, trivAV_eq_one hc, logBot_one, zero_add]

private lemma val_smul_le (H : ColdPrice K) (L : Layout Plane X)
    (c : K) (T) : H.val L (c • T) ≤ H.val L T := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · exact (val_smul_eq _ _ hc _).le

theorem val_tpow_eq (n : ℕ) (hp : H.val L T = ↑h) :
    H.val (L.pow n) (tpow T n) = ↑(n * h) := by
  rw [H.val_tpow, hp, ← WithBot.coe_nsmul, nsmul_eq_mul]

theorem arch_tpow_le (n : ℕ) {w : InfinitePlace K} {a : ℝ} (ha : archEu w T ≤ exp a) :
    archEu w (tpow T n) ≤ exp (n * a) := by
  rw [archEu_tpow, exp_nat_mul]
  exact pow_le_pow_left₀ (archEu_nonneg ..) ha _

-- Threshold condition used in both amplifications, so that
-- the price saving absorbs the costs of binary sums.
private lemma gap_gt (hθ : θ ∈ Set.Ioo 0 1) {b : ℝ} (hb : 0 ≤ b)
    (hg : 2 * b + 1 ≤ θ * g) : b < g :=
  lt_of_mul_lt_mul_left (by
    linarith only [hg, hb, mul_le_mul_of_nonneg_right hθ.2.le hb]) hθ.1.le

/- Subtracting a tensor with price cheaper by more than
the binary toll changes price by at most that toll. -/
private lemma stability (hs : S.Nonempty) (hL : L.supp ⊆ S) (hb : 0 ≤ toll S)
    (hp : H.val L T = ↑h) (hz : H.val L Z ≤ ↑(h - g)) (hg : toll S < g) :
    ↑(h - toll S) ≤ H.val L (T - Z) ∧ H.val L (T - Z) ≤ ↑(h + toll S) := by
  constructor
  · have hbound : ↑(h - toll S) ≤ max (H.val L (T - Z)) (H.val L Z) := by
      have h' := H.val_add_le hs hL (T - Z) Z
      rw [sub_add_cancel, hp] at h'
      apply WithBot.le_of_add_le_add_right (z := ↑(toll S)) (by simp)
      rw [← WithBot.coe_add, sub_add_cancel]
      exact h'
    have hlt : H.val L Z < ↑(h - toll S) :=
      hz.trans_lt (WithBot.coe_lt_coe.mpr (by linarith only [hg]))
    exact (le_max_iff.mp hbound).resolve_right hlt.not_ge
  · rw [sub_eq_add_neg, ← neg_one_smul K Z, WithBot.coe_add]
    refine (H.val_add_le hs hL ..).trans (add_le_add (max_le hp.le ?_) le_rfl)
    exact (val_smul_le ..).trans (hz.trans (WithBot.coe_le_coe.mpr (by linarith only [hg, hb])))

variable [NumberField K]

/- A tensor under consideration, with a cheap perturbation Z.
Finite-place bounds are estimated *with* the perturbation. -/
private structure Pair (H : ColdPrice K) (L : Layout Plane X)
    (T Z : X → K) (r : Place K → ℝ) (h g : ℝ) : Prop where
  price : H.val L T = ↑h
  cheap : H.val L Z ≤ ↑(h - g)
  fin (v : FinPlace K) (x : X) : v.abv ((T - Z) x) ≤ exp (r (.fin v))
  arch (w : InfinitePlace K) : archEu w T ≤ exp (r (.inf w))

/- The final contradiction. Z is under some control at infinity too
(with a penalty D on rates). We require the mean of the rates negative
with a margin to cover:
* the θ-fraction of this penalty;
* a bit of summation;
* one nat saved;
* cost of rescaling. -/
private lemma Pair.endgame (p : Pair H L T Z r h g) (ho : ArchOnly H)
    (hs : S.Nonempty) (hL : L.supp ⊆ S)
    (hθ : θ ∈ Set.Ioo 0 1) (hgap : 2 * toll S + 1 ≤ θ * g)
    {D : ℝ} (hD : 0 ≤ D) (hz : ∀ w, archEu w Z ≤ exp (r (.inf w) + D))
    (hr : HasMean r μ) (hμ : μ + (θ * D + log 2 + 1) < -cost K) : False := by
  have hb : 0 ≤ toll S := mul_nonneg (H.width_nonneg _ hs) (log_nonneg (by norm_num))
  have hg := gap_gt hθ hb hgap
  have hexpensive := (stability hs hL hb p.price p.cheap hg).1
  have hnz : T - Z ≠ 0 := fun e => by simp [e] at hexpensive
  -- Allocate extra saving at infinity.
  let extra := θ * D + log 2 + 1
  obtain ⟨c, hc, hi, hw⟩ := rescale hnz (hr.add (hasMean_arch extra)) hμ (by
    simpa [Gauge.arch] using p.fin)
  let Y := c • (T - Z)
  have hy : h - toll S ≤ H.real L Y := by
    refine WithBot.coe_le_coe.mp (le_trans ?_ (H.val_le_real L Y))
    rwa [val_smul_eq H L hc]
  -- Violate ArchOnly by amplifying Y = cT + (-cZ).
  apply ho L (T := Y) (smul_ne_zero hc hnz) hi
  intro n
  refine ⟨_, _, (show Y = c • T + (-c) • Z by simp [Y, smul_sub, sub_eq_add_neg]) ▸
    tpow_split (c • T) ((-c) • Z) n θ, ?_, ?_⟩
  · intro w
    have hc' : w c ≤ exp (-(r (.inf w) + extra)) := by simpa [Gauge.arch] using hw w
    have he : archEu w (c • T) ≤ exp (-extra) := by
      rw [archEu_smul]
      refine (mul_le_mul hc' (p.arch w) (archEu_nonneg ..) (exp_pos _).le).trans_eq ?_
      rw [← exp_add]
      congr 1
      ring
    have he' : archEu w ((-c) • Z) ≤ exp (-extra + D) := by
      rw [neg_smul, archEu_neg, archEu_smul]
      refine (mul_le_mul hc' (hz w) (archEu_nonneg ..) (exp_pos _).le).trans_eq ?_
      rw [← exp_add]
      congr 1
      ring
    exact (arch_low n θ w hD he he').trans_eq (congrArg exp (by dsimp [extra]; ring))
  · refine (val_high n θ hs hL (hb.trans hg.le)
      ((val_smul_le ..).trans p.price.le) ((val_smul_le ..).trans p.cheap)).trans ?_
    exact WithBot.coe_le_coe.mpr
      (mul_le_mul_of_nonneg_left (by linarith only [hy, hgap]) (Nat.cast_nonneg n))

-- Small thresholds and large powers.
theorem small (hμ : μ < 0) (x : ℝ) : ∃ t ∈ Set.Ioo (0 : ℝ) 1, μ + t * x < 0 := by
  have h₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  have ht : Tendsto (fun t => μ + t * x) (𝓝[>] 0) (𝓝 (μ + 0 * x)) :=
    (continuous_const.add (continuous_id'.mul continuous_const)).continuousAt.continuousWithinAt
  rw [zero_mul, add_zero] at ht
  exact (h₁.and (ht.eventually (gt_mem_nhds hμ))).exists

theorem large {a : ℝ} (ha : 0 < a) (b : ℝ) : ∀ᶠ n : ℕ in atTop, b < n * a :=
  (tendsto_natCast_atTop_atTop.atTop_mul_const ha).eventually_gt_atTop b

omit [Finite X] in
theorem arch_bound (r : Place K → ℝ) (E Z : X → K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ w,
      max (archEu w E) (archEu w Z) ≤ exp (r (.inf w) + D) := by
  obtain ⟨d, hd⟩ := (Set.finite_range fun w =>
    max (archEu w E) (archEu w Z) - r (.inf w)).bddAbove
  refine ⟨max d 0, le_max_right .., fun w => le_trans ?_ (add_one_le_exp _)⟩
  linarith only [hd (Set.mem_range_self w), le_max_left d 0]

theorem sub_eu (w : InfinitePlace K) (E A : X → K) :
    archEu w (E - A) ≤ archEu w E + archEu w A := by
  simpa [Fintype.sum_bool,sub_eq_add_neg,add_comm] using
    archEu_sum_le w Finset.univ (fun i : Bool => cond i E (-A))

private lemma sub_log (w : InfinitePlace K) {E A : X → K} {a : ℝ}
    (he : archEu w E ≤ exp a) (ha : archEu w A ≤ exp a) :
    archEu w (E - A) ≤ exp (a + log 2) := by
  rw [exp_add,exp_log (by norm_num : (0:ℝ) < 2),mul_two]
  exact (sub_eu w E A).trans (add_le_add he ha)

omit [NumberField K] in
theorem sub_val (hs : S.Nonempty) (hL : L.supp ⊆ S)
    (ht : H.val L T ≤ ↑h) (hz : H.val L Z ≤ ↑h) :
    H.val L (T - Z) ≤ ↑(h + toll S) := by
  rw [sub_eq_add_neg, ← neg_one_smul K Z, WithBot.coe_add]
  exact (H.val_add_le hs hL ..).trans
    (add_le_add (max_le ht ((val_smul_le ..).trans hz)) le_rfl)

theorem save (hs : S.Nonempty) (hL : L.supp ⊆ S)
    (hp : H.val L T = ↑h) (hz : H.val L Z ≤ ↑(h - g))
    (hθ : θ ∈ Set.Ioo 0 1) (hgap : 2 * toll S + 1 ≤ θ * g) (n : ℕ) :
    H.val (L.pow n) (high (T - Z) Z n θ) ≤ ↑((n:ℝ) * (h - 1)) := by
  have hb : 0 ≤ toll S := mul_nonneg (H.width_nonneg _ hs) (log_nonneg (by norm_num))
  have hg := gap_gt hθ hb hgap
  have hu := (stability hs hL hb hp hz hg).2
  have hz' : H.val L Z ≤ ↑(h + toll S - g) :=
    hz.trans (WithBot.coe_le_coe.mpr (by linarith only [hb]))
  refine (val_high n θ hs hL (hb.trans hg.le) hu hz').trans (WithBot.coe_le_coe.mpr ?_)
  linarith only [mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg n)]

private lemma local_bound (hi : ∀ x, IsIntegral ℤ (T x)) (v : FinPlace K)
    {a : ℝ} (hf : ∀ x, v.abv ((T - Z) x) ≤ exp a) (n : ℕ) (x : Fin n → X) :
    v.abv ((tpow T n - high (T - Z) Z n θ) x) ≤ exp (n * (a + θ * |a|)) := by
  have he := tpow_split (T - Z) Z n θ
  rw [sub_add_cancel] at he
  rw [he, add_sub_cancel_right]
  refine fin_low _ _ _ (abs_nonneg _) hf (fun y => ?_) _
  rw [show Z y = T y + -((T - Z) y) by simp]
  refine (v.isNonarchimedean ..).trans (max_le ?_ ?_)
  · exact ((FinPlace.isIntegral_iff _).mp (hi y) v).trans
      (one_le_exp_iff.mpr (by linarith only [neg_le_abs a]))
  · rw [map_neg_eq_map]
    exact (hf y).trans (exp_le_exp.mpr (le_add_of_nonneg_right (abs_nonneg _)))

variable {A : X → K} {D : ℝ}

/- Both expansions live on the same power. The reference tensor is the
small archimedean low part. Subtracting the difference of the high parts
turns it into the small finite low part exactly. -/
private lemma merge_pair (hs : S.Nonempty) (hL : L.supp ⊆ S)
    (hi : ∀ x, IsIntegral ℤ (T x)) (hp : H.val L T = ↑h)
    (hz : H.val L Z ≤ ↑(h - g)) (ha : H.val L A ≤ ↑(h - g))
    (hf : ∀ v : FinPlace K, ∀ x, v.abv ((T - Z) x) ≤ exp (r (.fin v)))
    (hw : ∀ w : InfinitePlace K, archEu w (T - A) ≤ exp (r (.inf w)))
    (hD : 0 ≤ D) (hA : ∀ w, archEu w A ≤ exp (r (.inf w) + D))
    (hθ : θ ∈ Set.Ioo 0 1) (hgap : 2 * toll S + 1 ≤ θ * g)
    (n : ℕ) (hn : toll S < n) :
    let E := tpow T n - high (T - A) A n θ
    let Y := high (T - Z) Z n θ - high (T - A) A n θ
    Pair H (L.pow n) E Y
      (fun v => n * (r v + θ * |r v| + Gauge.arch v (θ * D + log 2)))
      (H.real (L.pow n) E) (n - 2 * toll S) := by
  intro E Y
  have hb : 0 ≤ toll S := mul_nonneg (H.width_nonneg _ hs) (log_nonneg (by norm_num))
  have hL' := (L.supp_pow n).trans hL
  have sa := save hs hL hp ha hθ hgap n
  have sf := save hs hL hp hz hθ hgap n
  have hx : ↑((n:ℝ) * h - toll S) ≤ H.val (L.pow n) E :=
    (stability hs hL' hb (val_tpow_eq n hp)
      (sa.trans (WithBot.coe_le_coe.mpr (by linarith only))) hn).1
  have he : E ≠ 0 := fun e => by simp [e] at hx
  refine ⟨H.val_eq_real _ he, ?_, ?_, ?_⟩
  · have hr := WithBot.coe_le_coe.mp (hx.trans (H.val_le_real _ E))
    refine (sub_val hs hL' sf sa).trans (WithBot.coe_le_coe.mpr ?_)
    linarith only [hr]
  · intro v x
    unfold E Y
    rw [sub_sub_sub_cancel_right]
    simpa [Gauge.arch] using local_bound (θ := θ) hi v (hf v) n x
  · intro w
    have ht := tpow_split (T - A) A n θ
    rw [sub_add_cancel] at ht
    unfold E
    rw [ht,add_sub_cancel_right]
    refine (arch_low n θ w hD (hw w) (hA w)).trans (exp_le_exp.mpr ?_)
    rw [show Gauge.arch (Place.inf w) (θ * D + log 2) = θ * D + log 2 by simp [Gauge.arch]]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
    linarith only [mul_nonneg hθ.1.le (abs_nonneg (r (.inf w)))]

private lemma diff_bound (r' : Place K → ℝ) (T Z A : X → K) (θ : ℝ) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ (n : ℕ) (_ : 1 ≤ (n:ℝ)) (w : InfinitePlace K),
      archEu w (high (T - Z) Z n θ - high (T - A) A n θ) ≤ exp (n * r' (.inf w) + n * d) := by
  obtain ⟨d,hd,fd⟩ := arch_bound r' (T - Z) Z
  obtain ⟨e,he,fe⟩ := arch_bound r' (T - A) A
  have hl : 0 ≤ log 2 := log_nonneg (by norm_num)
  refine ⟨d + e + 2 * log 2,by positivity,?_⟩
  intro n hn w
  obtain ⟨u,v⟩ := max_le_iff.mp (fd w)
  obtain ⟨u',v'⟩ := max_le_iff.mp (fe w)
  have hd' := mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ _) hd
  have he' := mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ _) he
  have hl' := le_mul_of_one_le_left hl hn
  let b := n * r' (.inf w) + n * (d + e + 2 * log 2) - log 2
  refine (sub_log (a := b) w ?_ ?_).trans_eq (by unfold b; rw [sub_add_cancel])
  · refine (arch_high n θ w u v).trans (exp_le_exp.mpr ?_)
    unfold b
    linarith only [he',hl']
  · refine (arch_high n θ w u' v').trans (exp_le_exp.mpr ?_)
    unfold b
    linarith only [hd',hl']

/- Quantitative version. The two errors may be chosen independently.
Only the original tensor T has to be integral. -/
theorem balance (ho : ArchOnly H) (hs : S.Nonempty) (hL : L.supp ⊆ S)
    (hi : ∀ x, IsIntegral ℤ (T x)) (hp : H.val L T = ↑h)
    (hz : H.val L Z ≤ ↑(h - g)) (ha : H.val L A ≤ ↑(h - g))
    (hf : ∀ v : FinPlace K, ∀ x, v.abv ((T - Z) x) ≤ exp (r (.fin v)))
    (hw : ∀ w : InfinitePlace K, archEu w (T - A) ≤ exp (r (.inf w)))
    (hD : 0 ≤ D) (hA : ∀ w, archEu w A ≤ exp (r (.inf w) + D))
    (hθ : θ ∈ Set.Ioo 0 1) (hgap : 2 * toll S + 1 ≤ θ * g)
    (hr : HasMean r μ) :
    0 ≤ μ + θ * mean (fun v => |r v|) + (θ * D + log 2) := by
  apply le_of_not_gt
  intro hneg
  let q (v : Place K) := r v + θ * |r v| + Gauge.arch v (θ * D + log 2)
  have hq : HasMean q (μ + θ * mean (fun v => |r v|) + (θ * D + log 2)) :=
    (hr.add (hr.light.abs.hasMean.const_mul θ)).add (hasMean_arch _)
  obtain ⟨d,hd,hbound⟩ := diff_bound q T Z A θ
  obtain ⟨u,hu,hsmall⟩ := small hneg d
  obtain ⟨n,hg,hbig,hb,hn⟩ :=
    ((large hu.1 (2 * toll S + 1 + u * (2 * toll S))).and
    ((large (neg_pos.mpr hsmall) (cost K + log 2 + 1)).and
    ((large one_pos (toll S)).and (eventually_ge_atTop 1)))).exists
  have hb' : toll S < (n:ℝ) := by simpa using hb
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have gap : 2 * toll S + 1 ≤ u * ((n:ℝ) - 2 * toll S) := by linarith only [hg]
  have huge : (n:ℝ) * (μ + θ * mean (fun v => |r v|) + (θ * D + log 2)) +
      (u * ((n:ℝ) * d) + log 2 + 1) < -cost K := by linarith only [hbig]
  have p := merge_pair hs hL hi hp hz ha hf hw hD hA hθ hgap n hb'
  exact p.endgame ho hs ((L.supp_pow n).trans hL) hu gap
    (mul_nonneg (Nat.cast_nonneg n) hd) (hbound n hn') (hq.const_mul n) huge

private lemma weak (y : InfinitePlace K → K) {ρ : InfinitePlace K → ℝ}
    (hρ : ∀ w, 0 < ρ w) : ∃ d : K, ∀ w, w (d - y w) < ρ w := by
  let z : (w : InfinitePlace K) → WithAbs w.val := fun w => WithAbs.toAbs w.val (y w)
  have hf : ∀ᶠ u : (w : InfinitePlace K) → WithAbs w.val in 𝓝 z,
      ∀ w, dist (u w) (z w) < ρ w :=
    eventually_all.mpr fun w => by
      have hf : Tendsto (fun u : (v : InfinitePlace K) → WithAbs v.val => u w)
          (𝓝 z) (𝓝 (z w)) := (continuous_apply w).continuousAt
      exact Metric.tendsto_nhds.mp hf _ (hρ w)
  obtain ⟨u,hu,⟨d,rfl⟩⟩ :=
    mem_closure_iff_nhds.mp (InfinitePlace.denseRange_algebraMap_pi K z) _ hf
  refine ⟨d, fun w => ?_⟩
  have ht := hu w
  rw [dist_eq_norm,WithAbs.norm_eq_apply_ofAbs] at ht
  exact ht

/- Approximate each column of the identity at all infinite places.
The radius is allowed to depend on the whole finite table. -/
theorem glue_arch {b : InfinitePlace K → ℝ} (Z : InfinitePlace K → X → K)
    (hb : ∀ w, archEu w (T - Z w) ≤ exp (b w)) :
    ∃ d : InfinitePlace K → K, ∀ w,
      archEu w (T - ∑ u, d u • Z u) ≤ exp (b w + log 2) := by
  classical
  let W (w : InfinitePlace K) := ∑ u, archEu w (Z u)
  have hW (w) : 0 < W w + 1 := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun _ _ => archEu_nonneg ..) one_pos
  let ρ (w) := exp (b w) / (W w + 1)
  have hρ (w) : 0 < ρ w := div_pos (exp_pos _) (hW w)
  choose d hd using fun u : InfinitePlace K =>
    weak (fun w => if w = u then 1 else 0) hρ
  refine ⟨d,fun w => ?_⟩
  rw [← sub_sub_sub_cancel_right T _ (Z w)]
  refine sub_log w (hb w) ?_
  have eq : (∑ u, d u • Z u) - Z w =
      ∑ u, (d u - if w = u then 1 else 0) • Z u := by
    simp_rw [sub_smul,Finset.sum_sub_distrib]
    simp [ite_smul]
  rw [eq]
  refine (archEu_sum_le w _ _).trans ?_
  calc
    _ ≤ ∑ u, ρ w * archEu w (Z u) := by
      refine Finset.sum_le_sum fun u _ => ?_
      rw [archEu_smul]
      exact mul_le_mul_of_nonneg_right (hd u w).le (archEu_nonneg ..)
    _ = ρ w * W w := (Finset.mul_sum ..).symm
    _ ≤ ρ w * (W w + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right one_pos.le) (hρ w).le
    _ = exp (b w) := div_mul_cancel₀ _ (hW w).ne'

private lemma aux_toll (H : ColdPrice K) (hs : S.Nonempty) (hL : L.supp ⊆ S)
    {ι : Type} [Fintype ι] (d : ι → K) {Z : ι → X → K}
    {c : ℝ} (hc : Flat.width S * log (Fintype.card ι) ≤ c)
    {a : ℝ} (hz : ∀ i, H.val L (Z i) ≤ ↑a) :
    H.val L (∑ i, d i • Z i) ≤ ↑(a + c) := by
  refine (H.val_sum_le hs hL (fun i => (val_smul_le ..).trans (hz i))).trans ?_
  rw [← WithBot.coe_add]
  exact WithBot.coe_le_coe.mpr (add_le_add le_rfl hc)

/- At the same unbounded sequence of powers, keep every local error
independent. The finite set of finite places may be empty. -/
def Valid (H : ColdPrice K) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) {T : X → K},
    T ≠ 0 → (∀ x, IsIntegral ℤ (T x)) →
    ∀ (s : Finset (FinPlace K)) (a : s → ℝ) (b : InfinitePlace K → ℝ) {δ : ℝ}, 0 < δ →
    (∃ᶠ n : ℕ in atTop,
      (∀ v : s, ∃ Z, H.val (L.pow n) Z ≤ ↑((n:ℝ) * (H.real L T - δ)) ∧
        ∀ x, v.val.abv ((tpow T n - Z) x) ≤ exp (n * a v)) ∧
      (∀ w : InfinitePlace K, ∃ A, H.val (L.pow n) A ≤ ↑((n:ℝ) * (H.real L T - δ)) ∧
        archEu w (tpow T n - A) ≤ exp (n * b w))) →
    0 ≤ (∑ v : s, v.val.place.weight * a v) +
      ∑ w : InfinitePlace K, (Place.inf w).weight * b w

theorem arch_lift (r : Place K → ℝ) (T : X → K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, 1 ≤ (n:ℝ) → ∀ A,
      (∀ w, archEu w (tpow T n - A) ≤ exp (n * r (.inf w))) →
      ∀ w, archEu w A ≤ exp (n * r (.inf w) + n * D) := by
  obtain ⟨d,hd,hw⟩ := arch_bound r T T
  have hl : 0 ≤ log 2 := log_nonneg (by norm_num)
  refine ⟨d + log 2,add_nonneg hd hl,?_⟩
  intro n hn A hA w
  have ht := arch_tpow_le n (max_le_iff.mp (hw w)).1
  have hu : archEu w (tpow T n - A) ≤ exp (n * (r (.inf w) + d)) :=
    (hA w).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right hd) (Nat.cast_nonneg n)))
  have hv := sub_log w ht hu
  rw [sub_sub_cancel] at hv
  refine hv.trans (exp_le_exp.mpr ?_)
  linarith only [le_mul_of_one_le_left hl hn]

set_option maxHeartbeats 1380000 in
theorem height (ho : ArchOnly H) : Valid H := by
  classical
  intro X _ L T hT hi s a b δ hδ hfreq
  let r : Place K → ℝ
    | .inf w => b w
    | .fin v => if hv : v ∈ s then a ⟨v,hv⟩ else 0
  have rin (v : s) : r (.fin v) = a v := dite_eq_left v.property
  have rout (v : FinPlace K) (hv : v ∉ s) : r (.fin v) = 0 := dite_eq_right hv
  let μ := (∑ v : s, v.val.place.weight * a v) +
    ∑ w : InfinitePlace K, (Place.inf w).weight * b w
  have hr : HasMean r μ := by
    have ht := hasMean_of_support s (r := r) rout
    simp_rw [rin] at ht
    exact ht
  change 0 ≤ μ
  apply le_of_not_gt
  intro hneg
  obtain ⟨u,hu,hu'⟩ := exists_between (neg_pos.mpr hneg)
  let q (v : Place K) := r v + Gauge.arch v u
  have hq : HasMean q (μ + u) := hr.add (hasMean_arch u)
  have qin (v : s) : q (.fin v) = a v := by simp [q, Gauge.arch, rin]
  have qout (v : FinPlace K) (hv : v ∉ s) : q (.fin v) = 0 := by
    simp [q,Gauge.arch,rout v hv]
  have qinf (w : InfinitePlace K) : q (.inf w) = b w + u := by simp [q,Gauge.arch,r]
  obtain ⟨D,hD,hlift⟩ := arch_lift q T
  let m := mean (fun v => |q v|)
  obtain ⟨θ,hθ,hsmall⟩ := small (show μ + u < 0 by linarith only [hu']) (m + D)
  let S := insert 0 L.finite_supp.toFinset
  have hs : S.Nonempty := Finset.insert_nonempty ..
  have hL : L.supp ⊆ S := by simp [S]
  let C := max (Flat.width S * log (Fintype.card s))
    (Flat.width S * log (Fintype.card (InfinitePlace K)))
  have he : ∀ᶠ n : ℕ in atTop, 2 * toll S + 1 ≤ θ * (n * δ - C) := by
    filter_upwards [large (mul_pos hθ.1 hδ) (2 * toll S + 1 + θ * C)] with n hn
    linarith only [hn]
  obtain ⟨n,⟨ha,hb⟩,hgap,harch,hfee,hn⟩ := (hfreq.and_eventually (he.and
    ((large hu (log 2)).and ((large (neg_pos.mpr hsmall) (log 2)).and
    (eventually_ge_atTop 1))))).exists
  have hL' := (L.supp_pow n).trans hL
  have hi' (x) : IsIntegral ℤ (tpow T n x) := IsIntegral.prod _ (fun i _ => hi (x i))
  choose Z hz hf using ha
  obtain ⟨d,hd⟩ := glue (Z := Z) (r := fun v => n * q (.fin v))
    (fun v hv => by rw [qout v hv, mul_zero]) hi' (by simpa only [qin] using hf)
  choose A hA hw using hb
  obtain ⟨e,he'⟩ := glue_arch (b := fun w => n * b w) A hw
  have harch' (w : InfinitePlace K) :
      archEu w (tpow T n - ∑ i, e i • A i) ≤ exp (n * q (.inf w)) := by
    refine (he' w).trans (exp_le_exp.mpr ?_)
    rw [qinf,mul_add]
    exact add_le_add le_rfl harch.le
  have haux := hlift n (by exact_mod_cast hn) _ harch'
  have heq : (n:ℝ) * (H.real L T - δ) + C = n * H.real L T - (n * δ - C) := by ring
  have hz' := aux_toll H hs hL' d (c := C) (le_max_left ..) hz
  have ha' := aux_toll H hs hL' e (c := C) (le_max_right ..) hA
  rw [heq] at hz' ha'
  have hm := balance (r := fun v => (n:ℝ) * q v) (g := (n:ℝ)*δ-C) (D := (n:ℝ)*D)
    (μ := (n:ℝ)*(μ+u)) ho hs hL' hi' (val_tpow_eq n (H.val_eq_real L hT)) hz' ha'
    hd harch' (mul_nonneg (Nat.cast_nonneg n) hD) haux hθ hgap (hq.const_mul n)
  have hm' : mean (fun v => |(n:ℝ) * q v|) = n * m := by
    simp_rw [abs_mul,Nat.abs_cast]
    exact (hq.light.abs.hasMean.const_mul n).eq
  rw [hm'] at hm
  linarith only [hm,hfee]

theorem supply (K : Subfield ℂ) [NumberField K] (h : Complex.I ∈ K) :
    ∃ H : ColdPrice K, Valid H ∧ H.height ∧ H.tpUpper := by
  obtain ⟨H,ho,ht⟩ := exists_of_heightObstruction heightObstruction K h
  exact ⟨H,height ho,archOnly_height ho,ht⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.TwoSided
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
PriceTangent and ReadBaseline provide the original wire and thermalization
arguments. Here every local score may use its own archimedean residual,
while the cold price and the point space are fixed.
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.TwoSided
open OAI.NumberTheory.Transcendence Tensor Arith
open Real Filter NumberField

variable {K X Y : Type} [Field K] [NumberField K] [Finite X] [Finite Y]
variable {H : ColdPrice K} {S : Finset Plane} {L : Layout Plane X} {M : Layout Plane Y}
  {T Z : X → K} {U A : Y → K} {a b : InfinitePlace K → ℝ}

/- A fixed exponent can be used at every sufficiently large power. -/
def Fits (H : ColdPrice K) (L : Layout Plane X) (T : X → K)
    (a : InfinitePlace K → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ w : InfinitePlace K, ∃ Z, H.val (L.pow n) Z ≤ ↑((n:ℝ) * (H.real L T - δ)) ∧
      archEu w (tpow T n - Z) ≤ exp (n * a w)

theorem usual (H : ColdPrice K) (L : Layout Plane X) (hT : T ≠ 0) :
    Fits H L T (fun w => log (archEu w T)) := by
  refine ⟨1,one_pos,Eventually.of_forall fun n w => ⟨0,by simp,?_⟩⟩
  rw [sub_zero,archEu_tpow,exp_nat_mul,exp_log (archEu_pos w hT)]

theorem Fits.translate (h : Fits H L T a) (z : Plane) :
    Fits H (L.map (· + z)) T a := by
  obtain ⟨d,hd,he⟩ := h
  refine ⟨d, hd, ?_⟩
  filter_upwards [he] with n hn
  intro w
  obtain ⟨Z,hz,hw⟩ := hn w
  refine ⟨Z,?_,hw⟩
  rw [H.translation]
  change H.val (Layout.pi fun _ : Fin n => L.map (· + z)) Z ≤ _
  rw [← Layout.map_pi,H.val_translation]
  exact hz

omit [NumberField K] in
theorem box_sub (hs : S.Nonempty) (hL : L.supp ⊆ S) (hM : M.supp ⊆ S)
    {h k d : ℝ} (hd : 0 ≤ d) (ht : H.val L T ≤ ↑h) (hu : H.val M U ≤ ↑k)
    (hz : H.val L Z ≤ ↑(h - d)) (ha : H.val M A ≤ ↑(k - d)) :
    H.val (L.prod M) (tmul T U - tmul (T - Z) (U - A)) ≤ ↑(h + k - d + 2 * toll S) := by
  have hb : 0 ≤ toll S := mul_nonneg (H.width_nonneg _ hs) (log_nonneg (by norm_num))
  have he : tmul T U - tmul (T - Z) (U - A) = tmul Z U + tmul (T - Z) A := by
    funext p
    simp only [Pi.sub_apply,Pi.add_apply,tmul_apply]
    ring
  have hl : (L.prod M).supp ⊆ S := L.supp_prod M |>.trans (Set.union_subset hL hM)
  have ht' := sub_val hs hL ht (hz.trans (WithBot.coe_le_coe.mpr (sub_le_self h hd)))
  rw [he]
  refine (H.val_add_le hs hl _ _).trans ?_
  rw [H.val_tmul,H.val_tmul,show h + k - d + 2 * toll S =
    h + k - d + toll S + toll S by ring, WithBot.coe_add]
  refine add_le_add (max_le ?_ ?_) le_rfl
  · refine (add_le_add hz hu).trans ?_
    rw [← WithBot.coe_add,WithBot.coe_le_coe]
    linarith only [hb]
  · refine (add_le_add ht' ha).trans ?_
    rw [← WithBot.coe_add,WithBot.coe_le_coe]
    exact le_of_eq (by ring)

omit [NumberField K] in
private lemma eu_read (w : InfinitePlace K) (e : Y ≃ X) (T : X → K) :
    archEu w (T ∘ e) = archEu w T := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  unfold archEu
  simp only [finsum_eq_sum_of_fintype]
  exact congrArg Real.sqrt (Fintype.sum_equiv e _ _ fun _ => rfl)

omit [NumberField K] in
theorem cross (hs : S.Nonempty) (hL : L.supp ⊆ S) (hM : M.supp ⊆ S)
    (hT : T ≠ 0) (hU : U ≠ 0) (n : ℕ)
    {d e : ℝ} (hd : 0 < d) (he : 2 * toll S ≤ (n:ℝ) * (d - e))
    {P : (Fin n → X) → K} {Q : (Fin n → Y) → K}
    (hp : H.val (L.pow n) P ≤ ↑((n:ℝ) * (H.real L T - d)))
    (hq : H.val (M.pow n) Q ≤ ↑((n:ℝ) * (H.real M U - d)))
    : ∃ V, H.val ((L.prod M).pow n) V ≤ ↑((n:ℝ) * (H.real (L.prod M) (tmul T U) - e)) ∧
      ∀ w : InfinitePlace K, archEu w (tpow (tmul T U) n - V) =
        archEu w (tpow T n - P) * archEu w (tpow U n - Q) := by
  let f := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => X) (fun _ => Y)
  let Y₀ := tmul (tpow T n) (tpow U n)
  let Y₁ := tmul (tpow T n - P) (tpow U n - Q)
  have hsplit : tpow (tmul T U) n = Y₀ ∘ f := by
    funext x
    simp only [tpow_apply,tmul_apply,Finset.prod_mul_distrib]
    rfl
  refine ⟨(Y₀ - Y₁) ∘ f,?_,?_⟩
  · have hl : ((L.prod M).pow n).Local ((L.pow n).prod (M.pow n)) f :=
      fun _ _ _ h => ⟨fun i => (h i).1, fun i => (h i).2⟩
    rw [H.val_equiv (M := (L.pow n).prod (M.pow n)) (T := (Y₀ - Y₁) ∘ f) (U := Y₀ - Y₁) f hl
      (fun _ => rfl),H.real_tmul _ _ hT hU]
    rw [mul_sub] at hp hq
    refine (box_sub hs ((L.supp_pow n).trans hL) ((M.supp_pow n).trans hM)
      (mul_nonneg (Nat.cast_nonneg n) hd.le)
      (val_tpow_eq n (H.val_eq_real _ hT)).le (val_tpow_eq n (H.val_eq_real _ hU)).le
      hp hq).trans (WithBot.coe_le_coe.mpr ?_)
    linarith only [he]
  · intro w
    have hr : tpow (tmul T U) n - (Y₀ - Y₁) ∘ f = Y₁ ∘ f := by
      rw [hsplit]
      exact funext fun x => sub_sub_cancel (Y₀ (f x)) (Y₁ (f x))
    rw [hr,eu_read,show Y₁ = tmul (tpow T n - P) (tpow U n - Q) from rfl,
      archEu_tmul]

theorem Fits.mul (ht : Fits H L T a) (hu : Fits H M U b) (hT : T ≠ 0) (hU : U ≠ 0) :
    Fits H (L.prod M) (tmul T U) (a + b) := by
  classical
  obtain ⟨r,hr,hp⟩ := ht
  obtain ⟨s,hs,hq⟩ := hu
  let S := insert 0 (L.finite_supp.toFinset ∪ M.finite_supp.toFinset)
  have hL : L.supp ⊆ S := by intro z hz; simp [S,hz]
  have hM : M.supp ⊆ S := by intro z hz; simp [S,hz]
  let d := min r s
  have hd : 0 < d := lt_min hr hs
  refine ⟨d/2,half_pos hd,?_⟩
  filter_upwards [hp,hq,large (sub_pos.mpr (half_lt_self hd)) (2 * toll S)] with n hn hm hc
  intro w
  obtain ⟨P,hP,wp⟩ := hn w
  obtain ⟨Q,hQ,wq⟩ := hm w
  obtain ⟨V,hv,he⟩ := cross (S := S) (Finset.insert_nonempty ..) hL hM hT hU n hd hc.le
    (hP.trans (WithBot.coe_le_coe.mpr (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (min_le_left ..) _) (Nat.cast_nonneg _))))
    (hQ.trans (WithBot.coe_le_coe.mpr (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (min_le_right ..) _) (Nat.cast_nonneg _))))
  refine ⟨V,hv,?_⟩
  rw [he,Pi.add_apply,mul_add,exp_add]
  exact mul_le_mul wp wq (archEu_nonneg ..) (exp_pos _).le

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.TwoSided
end

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
open OAI.NumberTheory.Transcendence Tensor Arith
open NumberField Filter Topology
open Price.Height.TwoSided
variable {K : Type} [Field K]
variable {v : AbsoluteValue K ℝ} {H : ColdPrice K}

private lemma joint_admissible {p : FlexPrice Plane v} (hp : Admissible H p)
    (z : Plane) : Admissible H (p.onSites (· + z)) := by
  apply admissible_of_crude
  · intro X _ L T
    rw [← H.val_translation L T z]
    exact hp.1 (L.map _) T
  · intro s hs
    let t := s.image (· + z)
    have ht : t.Nonempty := hs.image _
    apply FlexPrice.Fold.crude _ (H.width_nonneg t ht)
    intro X I _ _ L hL T
    have hl : (L.map (· + z)).supp ⊆ t := by
      rw [Layout.supp_map]
      exact fun _ ⟨_, hx, he⟩ => Finset.mem_image.mpr ⟨_, hL hx, he⟩
    exact hp.2 t ht hl T

namespace Setting
open Schanuel.ThermalPrice

variable [NumberField K] (C : Setting K) {X Y : Type} [Finite X] [Finite Y]

def jointScore (L : Layout Plane X) (T : X → K) (a : InfinitePlace K → ℝ) (p : C.Space) :=
  C.balance L T p + C.t * ∑ w, (Place.inf w).weight * a w

lemma continuous_joint (L : Layout Plane X) (T : X → K) (a : InfinitePlace K → ℝ) :
    Continuous (C.jointScore L T a) :=
  (C.continuous_balance ..).add continuous_const

lemma joint_mul (L : Layout Plane X) (M : Layout Plane Y)
    {T : X → K} {U : Y → K} (hT : T ≠ 0) (hU : U ≠ 0) (a b : InfinitePlace K → ℝ) :
    C.jointScore (L.prod M) (tmul T U) (a + b) =
      C.jointScore L T a + C.jointScore M U b := by
  funext p
  have ad (v) : C.gap (L.prod M) (tmul T U) v p = C.gap L T v p + C.gap M U v p := by
    unfold gap
    rw [(p v).val.real_tmul L M hT hU, C.H.real_tmul L M hT hU, add_sub_add_comm]
  simp only [Pi.add_apply, jointScore, Setting.balance, ad, mul_add, Finset.sum_add_distrib]
  exact add_add_add_comm ..

def jointScores : AddSubmonoid (C.Space → ℝ) := {
  carrier := {f | ∃ (X : Type) (_ : Finite X) (L : Layout Plane X) (T : X → K)
      (a : InfinitePlace K → ℝ), T ≠ 0 ∧ (∀ x, IsIntegral ℤ (T x)) ∧
      Fits C.H L T a ∧ C.jointScore L T a = f}, add_mem' := by
    rintro _ _ ⟨X,_,L,T,a,hT,ht,ha,rfl⟩ ⟨Y,_,M,U,b,hU,hu,hb,rfl⟩
    exact ⟨_,inferInstance,L.prod M,tmul T U,a+b,tmul_ne_zero hT hU,
      fun _ => (ht _).mul (hu _),ha.mul hb hT hU,C.joint_mul L M hT hU a b⟩
  zero_mem' := by
    obtain ⟨X,_,L,T,hT,ht,he⟩ := C.scores.zero_mem
    exact ⟨X,inferInstance,L,T,_,hT,ht,usual _ L hT,he⟩ }

lemma ordinary_mem (L : Layout Plane X) {T : X → K} (hT : T ≠ 0)
    (ht : ∀ x, IsIntegral ℤ (T x)) : C.score L T ∈ C.jointScores :=
  ⟨X,inferInstance,L,T,_,hT,ht,usual _ L hT,rfl⟩

private lemma joint_bound (v : C.s) {x : K} {b : ℝ} (h : logBot (C.av v x) ≤ ↑b) :
    v.val.abv x ≤ Real.exp (b / C.t) := by
  rw [← Real.rpow_le_rpow_iff (v.val.abv.nonneg _) (Real.exp_pos _).le C.pos,
    ← Real.exp_mul, div_mul_cancel₀ _ C.pos.ne', ← C.av_apply]
  rwa [← logBot_le_logBot ((C.av v).nonneg _) (Real.exp_pos _).le, logBot_exp]

theorem joint_win (good : Valid C.H) {f : C.Space → ℝ} (hf : f ∈ C.jointScores) :
    ∃ p, 0 ≤ f p := by
  obtain ⟨X,_,L,T,b,hT,ht,⟨d,hd,hb⟩,rfl⟩ := hf
  choose p hp using fun v => exists_approx C.H (C.ultra v) L hT
  refine ⟨p, ?_⟩
  let g := C.gap L T
  let a (δ : ℝ) (v : C.s) := (g v p + 2 * δ) / C.t
  let z (δ : ℝ) := (∑ v : C.s, v.val.place.weight * a δ v) +
    ∑ w, (Place.inf w).weight * b w
  have eq : C.jointScore L T b p = C.t * z 0 := by
    unfold jointScore Setting.balance z
    rw [mul_add]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [a,g]
    rw [mul_zero,add_zero,mul_left_comm,mul_div_cancel₀ _ C.pos.ne']
  rw [eq]
  have cb : Continuous z := by unfold z a; fun_prop
  refine mul_nonneg C.pos.le (ge_of_tendsto (cb.continuousWithinAt (s := Set.Ioi 0)) ?_)
  filter_upwards [Ioo_mem_nhdsGT hd] with δ hδ
  apply good L hT ht C.s (a δ) b hδ.1
  refine Eventually.frequently (Eventually.and (eventually_all.mpr fun v => ?_) ?_)
  · filter_upwards [hp v δ hδ.1] with n hn
    obtain ⟨Z,hZ,he⟩ := hn
    refine ⟨Z,hZ,fun x => ?_⟩
    dsimp only [a]
    rw [← mul_div_assoc]
    exact C.joint_bound v ((entry_le_logSup ..).trans he)
  · filter_upwards [hb] with n hn
    intro w
    obtain ⟨A,hA,hw⟩ := hn w
    exact ⟨A,hA.trans (WithBot.coe_le_coe.mpr (mul_le_mul_of_nonneg_left
      (sub_le_sub_left hδ.2.le _) (Nat.cast_nonneg n))),hw⟩

private def jointShift (z : Plane) (p : C.Space) : C.Space :=
  fun v => ⟨(p v).val.onSites (· + z), joint_admissible (p v).property z⟩

private lemma joint_balance_shift (L : Layout Plane X) (T : X → K) (p : C.Space) (z : Plane) :
    C.balance L T (C.jointShift z p) = C.balance (L.map (· + z)) T p := by
  unfold Setting.balance gap
  rw [C.H.translation]
  rfl

private def jointSystem (good : Valid C.H) : ScoreSystem Plane C.Space where
  shift := C.jointShift
  base p := by
    funext v
    apply Subtype.ext
    apply FlexPrice.isEmbedding_pointwise.injective
    funext T
    simp [jointShift, FlexPrice.pointwise, FlexPrice.onSites, show (fun x : Plane => x) = id from rfl,
      Layout.map_id]
  compose a b p := by
    funext v
    apply Subtype.ext
    apply FlexPrice.isEmbedding_pointwise.injective
    funext T
    simp [jointShift, FlexPrice.pointwise, FlexPrice.onSites, ← Layout.map_comp,
      Function.comp_def, add_assoc]
  score := C.jointScores
  stable hf z := by
    obtain ⟨X, _, L, T, a, hT, ht, ha, rfl⟩ := hf
    refine ⟨X, inferInstance, L.map (· + z), T, a, hT, ht, ha.translate z, ?_⟩
    funext p
    rw [Function.comp_apply, jointScore, jointScore, C.joint_balance_shift]
  win := C.joint_win good

variable (X) [Nonempty X]

private lemma joint_wire_nonpos (a b : Plane) (p : C.Space) (v : C.s) :
    C.gap (Layout.wire a b X) (wire X K) v p ≤ 0 := by
  unfold gap
  rw [sub_nonpos, ← WithBot.coe_le_coe, ← (p v).val.val_eq_real _ (wire_ne_zero X),
    ← C.H.val_eq_real _ (wire_ne_zero X)]
  exact upper (p v).property.1 _ fun _ => by unfold wire; split <;> simp

private abbrev jointWireBal (a b : Plane) := C.balance (Layout.wire a b X) (wire X K)

private lemma jointWireBal_nonpos (a b : Plane) (p : C.Space) : C.jointWireBal X a b p ≤ 0 :=
  Finset.sum_nonpos fun _ _ => mul_nonpos_of_nonneg_of_nonpos
    (Arith.Place.weight_pos _).le (C.joint_wire_nonpos ..)

private lemma joint_wire_triangle {a b c : Plane} (h : dist a c = dist a b + dist b c)
    (p : C.Space) :
    C.jointWireBal X a c p ≤ C.jointWireBal X a b p + C.jointWireBal X b c p := by
  have he (x y : Plane) : C.H.real (Layout.wire x y X) (wire X K) =
      dist x y * Real.log (Nat.card X) := by rw [FlexPrice.real, val_wire]; rfl
  unfold jointWireBal Setting.balance
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ v.val.place.weight_pos.le
  unfold gap
  rw [he, he, he, h, add_mul, ← add_sub_add_comm]
  exact sub_le_sub ((p v).val.wire_triangle ..) le_rfl

private lemma joint_wire_chain (a d : Plane) (p : C.Space) (n : ℕ) :
    C.jointWireBal X a (a + n • d) p ≤
      ∑ i : Fin n, C.jointWireBal X a (a + d) (C.jointShift (i.val • d) p) := by
  induction n with
  | zero => rw [Fintype.sum_empty]; exact C.jointWireBal_nonpos ..
  | succ n ih =>
    have he : a + d + n • d = a + (n + 1) • d := by rw [succ_nsmul']; abel
    have h : dist a (a + (n + 1) • d) =
        dist a (a + n • d) + dist (a + n • d) (a + (n + 1) • d) := by
      have hnorm (m : ℕ) : ‖m • d‖ = m * ‖d‖ := by
        simpa only [Nat.cast_smul_eq_nsmul] using norm_smul_of_nonneg (Nat.cast_nonneg m) d
      rw [dist_self_add_right, dist_self_add_right, ← he, dist_add_right, dist_self_add_right,
        hnorm, hnorm]
      push_cast
      rw [add_mul, one_mul]
    rw [Fin.sum_univ_castSucc]
    refine (C.joint_wire_triangle X h p).trans (add_le_add ih (le_of_eq ?_))
    unfold jointWireBal
    rw [C.joint_balance_shift]
    simp [Layout.wire, he]

private lemma joint_wire_penalty (good : Valid C.H) (a b : Plane) :
    C.jointWireBal X a b ∈ (C.jointSystem good).penalties := by
  refine ⟨?_, C.continuous_balance .., C.jointWireBal_nonpos X a b⟩
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨_, (add_sub_cancel a b).symm⟩
  intro ε hε
  obtain ⟨n, hn, h⟩ := exists_nat_gt (max 0 (C.t * Price.arch (wire X K) / ε))
    |>.imp (fun _ hn => max_lt_iff.mp hn)
  have : NeZero n := ⟨(show 0 < n from by exact_mod_cast hn).ne'⟩
  refine ⟨Fin n, inferInstance, inferInstance, (fun i => i.val • d), _,
    C.ordinary_mem (Layout.wire a (a + n • d) X) (wire_ne_zero X) ?_, fun p => ?_⟩
  · intro x
    unfold wire
    split
    · exact isIntegral_one
    · exact isIntegral_zero
  · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact add_le_add (C.joint_wire_chain X a d p n) ((div_lt_iff₀ hε).mp h).le


theorem joint_tight (good : Valid C.H) {Y : Type} [Finite Y] (L : Layout Plane Y)
    {T : Y → K} (hT : T ≠ 0) (ht : ∀ y, IsIntegral ℤ (T y))
    {b : InfinitePlace K → ℝ} (hb : Fits C.H L T b) :
    ∃ p : C.Space, 0 ≤ C.jointScore L T b p ∧ ∀ v, WireTight C.H (p v).val := by
  have hs : C.jointScore L T b ∈ C.jointScores := ⟨Y,inferInstance,L,T,b,hT,ht,hb,rfl⟩
  obtain ⟨p,hp,sat⟩ := (C.jointSystem good).saturate (C.continuous_joint L T b)
    ((C.jointSystem good).score_approx hs)
  refine ⟨p, hp, fun v a b J _ _ => ?_⟩
  rw [(p v).val.val_eq_real _ (wire_ne_zero J), C.H.val_eq_real _ (wire_ne_zero J),
    WithBot.coe_eq_coe]
  have h := sat _ (C.joint_wire_penalty J good a b)
  unfold jointWireBal Setting.balance at h
  rw [Finset.sum_eq_zero_iff_of_nonpos (fun w _ =>
    mul_nonpos_of_nonneg_of_nonpos w.val.place.weight_pos.le (C.joint_wire_nonpos ..))] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp (h v (Finset.mem_univ _))).resolve_left
    v.val.place.weight_pos.ne')

end Setting

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

open OAI.NumberTheory.Transcendence.Tensor

variable {K : Subfield ℂ}

/- Wire-tight admissible prices have the full direct sum law. -/
private def jointUpgrade {H : ColdPrice K} {v : AbsoluteValue K ℝ} (htp : H.tpUpper)
    (p : Points H v) (hw : WireTight H p.val) : PlanePrice v where
  toFlexPrice := p.val
  width_nonneg := H.width_nonneg
  width_singleton := H.width_singleton
  direct hs hL hb := le_antisymm
    (p.property.2 _ hs hL _)
    (p.val.le_block_of_shared hs (H.width_nonneg _ hs)
      (fun I _ _ => le_shared I htp p.property.1 hw hs) hL hb)

variable [NumberField K]

private def Setting.jointSamples (C : Setting K) (htp : C.H.tpUpper)
    (p : C.Space) (hw : ∀ v, WireTight C.H (p v).val) (v : C.s) :
    C.H.Sample (RingHom.id K) C.t v where
  av := C.av v
  price := jointUpgrade htp (p v) (hw v)
  av_map := C.av_apply v
  upper L _ h := upper (p v).property.1 L h

open Price.Height.TwoSided NumberField OAI.NumberTheory.Transcendence.Arith

theorem joint_thermal (H : ColdPrice K) (height : H.height) (htp : H.tpUpper)
    (good : Valid H) {X : Type} [Finite X] (L : Layout Plane X) {T : X → K}
    (hT : T ≠ 0) (h : ∀ x, IsIntegral ℤ (T x)) {b : InfinitePlace K → ℝ}
    (hb : Fits H L T b) (s : Finset (FinPlace K)) {t : ℝ} (ht : 0 < t) :
    ∃ P : ∀ v : s, H.Sample (RingHom.id K) t v,
      0 ≤ (∑ v : s, v.val.place.weight * ((P v).price.real L T - H.real L T)) +
        t * ∑ w, (Place.inf w).weight * b w := by
  let C : Setting K := ⟨H,height,s,t,ht⟩
  obtain ⟨p,hp,hw⟩ := C.joint_tight good L hT h hb
  exact ⟨C.jointSamples htp p hw,hp⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end

/-!
# 只需在一个指定的大幂上传递有限个无穷处见证

阶段域的冷价无需在所有张量幂上一致收敛。对每个误差先选定一次幂，
再在该幂本身上做二项放大。单次样本取回原张量后仍然是同一组样本。
-/
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.TwoSided
open OAI.NumberTheory.Transcendence Tensor Arith
open NumberField Filter Real

variable {K X : Type} [Field K] [NumberField K] [Finite X]
variable {H : ColdPrice K} {S : Finset Plane} {L : Layout Plane X}
  {T : X → K} {a : InfinitePlace K → ℝ} {δ D ε θ : ℝ}

theorem amplify (hs : S.Nonempty) (hL : L.supp ⊆ S)
    (hT : T ≠ 0) (hθ : θ ∈ Set.Ioo 0 1) (hg : 2 * toll S + 1 ≤ θ * δ)
    (hD : 0 ≤ D) (hu : ∀ w, archEu w T ≤ exp (a w + D))
    (ht : ∀ w : InfinitePlace K, ∃ Z,
      H.val L Z ≤ ↑(H.real L T - δ) ∧ archEu w (T - Z) ≤ exp (a w)) :
    Fits H L T (fun w => a w + θ * (D + log 2) + log 2) := by
  refine ⟨1,one_pos,Eventually.of_forall fun n w => ?_⟩
  obtain ⟨Z,hz,he⟩ := ht w
  have h1 := sub_eu w T (T - Z)
  have h2 : archEu w Z ≤ exp (a w + (D + log 2)) := by
    rw [sub_sub_cancel] at h1
    have h3 := he.trans (exp_le_exp.mpr (le_add_of_nonneg_right hD))
    rw [← add_assoc,exp_add (a w + D),exp_log (by norm_num : (0:ℝ) < 2),mul_two]
    exact h1.trans (add_le_add (hu w) h3)
  refine ⟨_,save hs hL (H.val_eq_real _ hT) hz hθ hg n,?_⟩
  have ht' := tpow_split (T - Z) Z n θ
  rw [sub_add_cancel] at ht'
  rw [ht',add_sub_cancel_right]
  exact arch_low n θ w (add_nonneg hD (log_nonneg (by norm_num))) he h2

theorem monotone {b : InfinitePlace K → ℝ} (h : Fits H L T a)
    (hle : ∀ w, a w ≤ b w) : Fits H L T b := by
  obtain ⟨d,hd,hp⟩ := h
  refine ⟨d,hd,?_⟩
  filter_upwards [hp] with n hn
  intro w
  obtain ⟨Z,hz,hw⟩ := hn w
  exact ⟨Z,hz,hw.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (hle w) (Nat.cast_nonneg n)))⟩

omit [NumberField K] in
theorem real_power {v : AbsoluteValue K ℝ} (P : FlexPrice Plane v)
    (hT : T ≠ 0) (n : ℕ) :
    P.real (L.pow n) (tpow T n) = n * P.real L T := by
  rw [← WithBot.coe_eq_coe,← P.val_eq_real _ (tpow_ne_zero hT n),
    P.val_tpow,P.val_eq_real _ hT,← WithBot.coe_nsmul,nsmul_eq_mul]

/- The threshold and size bound are independent of the stage field,
of the base tensor, and of the choice of the residuals. -/
theorem threshold (S : Finset Plane) (hδ : 0 < δ) (hε : 0 < ε) (hD : 0 ≤ D) :
    ∃ θ ∈ Set.Ioo (0:ℝ) 1, ∀ᶠ n : ℕ in atTop, 0 < n ∧
      2 * toll S + 1 ≤ θ * ((n:ℝ) * δ) ∧ θ * (n * D + log 2) + log 2 ≤ n * ε := by
  obtain ⟨θ,hθ,hθ'⟩ := small (neg_neg_of_pos hε) D
  refine ⟨θ,hθ,?_⟩
  have hp : 0 < ε - θ*D := by linarith only [hθ']
  filter_upwards [eventually_gt_atTop 0,large (mul_pos hθ.1 hδ) (2*toll S + 1),
    large hp (θ * log 2 + log 2)] with n hn hg hf
  exact ⟨hn,by linarith only [hg],by linarith only [hf]⟩

theorem lift_fit (hs : S.Nonempty) (hL : L.supp ⊆ S)
    (hT : T ≠ 0) (hθ : θ ∈ Set.Ioo 0 1) (n : ℕ)
    (hg : 2 * toll S + 1 ≤ θ * ((n:ℝ) * δ))
    (hf : θ * (n * D + log 2) + log 2 ≤ n * ε)
    (hD : 0 ≤ D) (hu : ∀ w, archEu w T ≤ exp (a w + D))
    (ht : ∀ w : InfinitePlace K, ∃ Z,
      H.val (L.pow n) Z ≤ ↑((n:ℝ) * (H.real L T - δ)) ∧
        archEu w (tpow T n - Z) ≤ exp (n * a w)) :
    Fits H (L.pow n) (tpow T n) (fun w => n * (a w + ε)) := by
  refine monotone (amplify (H := H) (a := fun w => n * a w) hs ((L.supp_pow n).trans hL)
    (tpow_ne_zero hT n) hθ hg (mul_nonneg (Nat.cast_nonneg n) hD) ?_ ?_) ?_
  · intro w
    rw [← mul_add]
    exact arch_tpow_le n (hu w)
  · intro w
    rw [real_power _ hT,← mul_sub]
    exact ht w
  · intro w
    linarith only [hf]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.TwoSided
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
The query and descent steps use PriceJoint and PriceTangent, with a
separate real exponent at each infinite place in the same extension.
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.TwoSided
open OAI.NumberTheory.Transcendence Tensor Arith
open NumberField Filter Real
open scoped BigOperators

variable {K X : Type} [Field K] [NumberField K] [Finite X]
variable {F : Subfield ℂ} [NumberField F] {H : ColdPrice F}
variable {L : Layout Plane X} {T : X → F} {a : InfinitePlace F → ℝ}
variable {t : ℝ}

theorem one (height : H.height) (htp : H.tpUpper) (good : Valid H)
    (hT : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x))
    {n : ℕ} (hn : 0 < n) (hf : Fits H (L.pow n) (tpow T n) (fun w => n * a w))
    (s : Finset (FinPlace F)) (ht : 0 < t) :
    ∃ P : ∀ v : s, H.Sample (RingHom.id F) t v,
      0 ≤ (∑ v : s, v.val.place.weight * ((P v).price.real L T - H.real L T)) +
        t * ∑ w, (Place.inf w).weight * a w := by
  have hi' (x) : IsIntegral ℤ (tpow T n x) :=
    IsIntegral.prod _ (fun j _ => hi (x j))
  obtain ⟨P,hp⟩ := Envelope.joint_thermal H height htp good _ (tpow_ne_zero hT n) hi' hf s ht
  refine ⟨P, (mul_nonneg_iff_of_pos_left (Nat.cast_pos.mpr hn : (0:ℝ) < _)).mp ?_⟩
  rw [mul_add,mul_left_comm _ t,Finset.mul_sum,Finset.mul_sum]
  simp_rw [mul_left_comm (n:ℝ) (Place.weight _),mul_sub]
  simpa only [real_power _ hT,mul_sub] using hp

theorem query (height : H.height) (htp : H.tpUpper) (good : Valid H)
    (hT : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x))
    {n : ℕ} (hn : 0 < n) (hf : Fits H (L.pow n) (tpow T n) (fun w => n * a w))
    {I : Type} [Fintype I] {v : I → FinPlace F} (hv : Function.Injective v) (ht : 0 < t) :
    ∃ P : ∀ j, H.Sample (RingHom.id F) t (v j),
      0 ≤ (∑ j, (v j).place.weight * ((P j).price.real L T - H.real L T)) +
        t * ∑ w, (Place.inf w).weight * a w := by
  classical
  let s := Finset.univ.image v
  obtain ⟨P,hP⟩ := one height htp good hT hi hn hf s ht
  let e : I ≃ s := .ofBijective (fun j => ⟨v j, by simp [s]⟩) ⟨
    fun _ _ h => hv (congrArg Subtype.val h),
    by
      rintro ⟨_,hx⟩
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨j,rfl⟩⟩
  rw [← e.sum_comp] at hP
  exact ⟨fun j => P (e j),hP⟩

private lemma weight_above (i : K →+* F) (v : FinPlace K) :
    ∑ w : FinPlace.Above i v, w.val.place.weight = v.place.weight := by
  rw [← Place.sum_weight_above i v.place, ← (FinPlace.aboveEquiv i v).sum_comp]
  rfl

theorem below (height : H.height) (htp : H.tpUpper) (good : Valid H)
    (hT : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x))
    {n : ℕ} (hn : 0 < n) (hf : Fits H (L.pow n) (tpow T n) (fun w => n * a w))
    (i : K →+* F) (s : Finset (FinPlace K)) (ht : 0 < t) :
    ∃ P : s → Tower.Local H t,
      (∀ v : s, ∀ x, (P v).2.av (i x) = v.val.abv x ^ t) ∧
      0 ≤ (∑ v : s, v.val.place.weight * ((P v).2.price.real L T - H.real L T)) +
        t * ∑ w, (Place.inf w).weight * a w := by
  have hinj : Function.Injective
      (fun k : (Σ v : s, FinPlace.Above i v) => k.2.val) := by
    rintro ⟨v,w⟩ ⟨v',w'⟩ (e : w.val = w'.val)
    have ev : v = v' := Subtype.ext (by rw [← w.property,← w'.property,e])
    subst v'
    cases Subtype.ext e
    rfl
  obtain ⟨P,hP⟩ := query height htp good hT hi hn hf hinj ht
  rw [Fintype.sum_sigma] at hP
  choose w hw using fun v : s => Finite.exists_max (fun w => (P ⟨v,w⟩).price.real L T)
  refine ⟨fun v => ⟨_,P ⟨v,w v⟩⟩,fun v x => ?_,?_⟩
  · refine ((P ⟨v,w v⟩).av_map _).trans ?_
    change (w v).val.abv (i x) ^ t = _
    rw [← FinPlace.abv_comap, (w v).property]
  · refine hP.trans (add_le_add (Finset.sum_le_sum fun v _ => ?_) le_rfl)
    rw [← weight_above i v,Finset.sum_mul]
    exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
      (sub_le_sub (hw v z) le_rfl) z.val.place.weight_pos.le

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.TwoSided
end
end FileGBHeight
