import Conjectures.Bsd.LfunctionRational.Part21
import Conjectures.Bsd.LfunctionRational.Part39

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Cross -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

open Auto.GL2

lemma Reach.repeat_all {R : Span X} {x : X} {d : ℕ}
    {ι : Type*} [Fintype ι] (f : ι → X)
    (r : Box R) (st : ∀ i, Stiff R x (f i)) (h : ∀ i, Reach R x (f i) d) :
    Reach R x (∏ i, f i) (Fintype.card ι * d) := by
  simpa using Reach.prod r Finset.univ f (fun _ => d)
    (fun i _ => st i) (fun i _ => h i)

lemma third_units {n : ℕ} (nz : n ≠ 0)
    {g : Kq q} {u : (Dig q n)ˣ} (h : line n g = line n (third u)) :
    IsUnit g.a ∧ IsUnit g.c := by
  let k := (third u)⁻¹*g
  have z : residue q n k.c = 0 := line_eq.mp h
  rw [← isUnit_residue q n nz,← isUnit_residue q n nz g.c,
    show g = third u * k from (mul_inv_cancel_left ..).symm,
    mul_a,mul_c (third u) k,map_add,map_mul,map_mul,z,third_digit,map_add,map_mul,map_mul,
    z,third_c,map_one,mul_zero,mul_zero,add_zero,add_zero,one_mul]
  exact ⟨u.isUnit.mul (a_unit z),a_unit z⟩

namespace Page


def sheets (A : Page q) := Fintype.card (Labels q A.n)
def width (A : Page q) := Fintype.card (Dig q A.n)ˣ

lemma sheets_pos (A : Page q) : 0 < A.sheets :=
  Fintype.card_pos_iff.mpr ⟨label A.n 1⟩
lemma width_pos (A : Page q) : 0 < A.width := Fintype.card_pos

namespace Point

variable [FiberAPI] {A : Page q} {x : A.Point} {t f : X} {d : ℕ}

lemma Clear.cap (c : x.Clear) : x.Cap (A.sheets * (A.width * q.val ^ A.n)) := by
  refine x.cap ?_ (fun a i => encode A.n (wind a q) = i)
    (fun _ _ => ⟨_,rfl⟩)
    (fun _ h _ k _ e g => A.wind_res (c.posts_le h) (c.posts_le k)
      (encode_separates (Deck.wind_det (stop_le h) _)
        (Deck.wind_det (stop_le k) _) (e.trans g.symm)))
  rw [Fintype.card_prod,Fintype.card_prod,ZMod.card]
  exact le_rfl

lemma from_base (p : Needle q t f) (mf : f ∈ x.m)
    {b} (h : b ∈ x.m) (quiet : Quiet (deck (plinth q)) b) :
    b ∈ x.R * ((OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)) + (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f))) := by
  have l := ((perch p.param (p.chart mf)).localize (p.generates mf))
    (mem_hush.mpr ⟨h,fun _ k => quiet (stop_le k)⟩)
  exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_add (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)); let _d1 := Weave.s_mul x.1 _d0; let _d2 := Weave.s_mul (hush x.posts x.R) _d0; (fun h_1 ↦ h (Weave.memForward b _d1 h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)) (Weave.s_one X) _d1 _d2 (Weave.memBackward b _d2 l) (Weave.m_prod _d2 (Weave.s_one X) _d1 (hush x.posts x.R) _d0 x.1 (Weave.ident _d2) (Weave.backward (hush x.posts x.R) x.1 (have this := fun x_1 b ↦ (mem_hush.mp b).left; this)) (Weave.m_swap x.1 _d0 _d1 (Weave.ident _d1)))))

namespace Knot
variable (k : x.Knot)
include k

lemma rotate (g : Reel q) {f b} (r : Reach x.R f b d) :
    Reach x.R (helm g • f) (helm g • b) d :=
  r.slide _ (k.spin g) (Deck.inverse (helm_mem g) (k.spin g))

variable (m : A.Minimal)
include m

lemma through (g : Reel q)
    (r : Reach x.R (A.rib 1) (A.rib turn) d)
    (h : g.1.c = 0) :
    Reach x.R (A.rib 1) (A.rib (g.1*turn)) d := by
  have b := (k.bar m g.1).eq (k.bar m 1)
    (fun _ => by rw [(line_eq_one (g := g.1)).mpr (by rw [h,map_zero])])
  have t := k.rotate g r
  rw [rib_spin,rib_spin,mul_one] at t
  exact (t.swap.move (by exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_add (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib (g.val * turn))) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib g.val)); let _d1 := Weave.s_mul x.1 _d0; let _d2 := Weave.s_mul x.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib (OfNat.ofNat 1))); let _d3 := Weave.s_mul x.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib g.val)); (fun h_1 ↦ h (Weave.memForward (A.rib (OfNat.ofNat 1)) _d1 h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib (OfNat.ofNat 1))) (Weave.s_one X) _d1 _d2 (Weave.m_swap (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib (OfNat.ofNat 1))) _d2 (Weave.m_pre (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib (OfNat.ofNat 1))) _d2 x.1 (Weave.backward (Weave.s_one X) x.1 (Local.prime (ring x)).1.1) (Weave.ident _d2))) (Weave.m_pre _d2 (Weave.s_one X) _d1 _d3 (Weave.backward _d2 _d3 (Weave.eqR _d3 _d2 b)) (Weave.m_prod' _d3 (Weave.s_one X) _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib g.val)) x.1 _d0 (Weave.ident _d3) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib g.val)) _d0 (Weave.addRight (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib (g.val * turn))) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib g.val)))) (Weave.ident _d1))))))).swap

lemma third_reach (r : Reach x.R (A.rib 1) (A.rib turn) d) :
    Reach x.R (A.rib 1) (∏ u : (Dig q A.n)ˣ, A.rib (third u)) (A.width*d) := by
  have : Nontrivial (Dig q A.n) :=
    letI : Fact (1 < q.val ^ A.n) := ⟨one_lt_pow₀ q.2.one_lt k.pos⟩
    inferInstance
  refine Reach.repeat_all _ x.ring.box (fun u => ?_) (fun u => ?_)
  · refine (k.bar m 1).stiff_pair (k.bar m _) fun g h z => ?_
    simpa [third_c] using line_eq_one.mp (z.symm.trans h)
  exact k.through m (Reel.upper _) r rfl

variable (p : Needle q t f) (mf : f ∈ x.m)
include p mf

lemma yin_factor :
    A.yin f ∈ x.m ∧ f ∈ x.R * ((OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib 1)) + (OAI.NumberTheory.RankCircuits.XL.Silk.atom ((A.yin f) ^ (q.val ^ A.n)))) :=
  (k.bar m 1).yin p mf (k.rib _) k.pos k.clear (fun _ _ h => h)



lemma across :
    A.yin f ∈ x.R * ((OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib 1)) + (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.yin f - A.yang f))) := by
  have bar := k.bar m 1
  have e := k.rib 1
  have z := bar.divides
  have l := x.ring
  obtain ⟨i,r⟩ := k.yin_factor m p mf
  have j := ((k.spin Reel.turn).reflect (helm_harbor _) (p.yang_mem A k.clear)).mp
    (by rw [← yin_turn]; exact i)
  have b := p.shade_mem A k.clear
  have rel := bar.cuts
    (show A.yang f - (A.shade f) ^ (q.val ^ A.n) ∈ x.R by exact (Classical.byContradiction fun h ↦ let _d0 := Weave.pow (A.shade f) (q.val ^ A.n); let _d1 := Weave.minus (A.yang f) _d0; have _d2 := Local.prime l; let _d3 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.shade f)) (q.val ^ A.n); (fun h_1 ↦ h (Weave.memForward _d1 x.1 h_1)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_one X) x.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.yang f)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.triangleX _d1 _d0 (A.yang f) (Weave.minus_eq (A.yang f) _d0)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.yang f)) (Weave.s_one X) x.1 x.2 (Weave.memBackward (A.yang f) x.2 j) (Weave.backward x.2 x.1 _d2.2.2)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one X) x.1 _d3 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) _d3 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) _d3 (atom_pow (A.shade f) (q.val ^ A.n)))) (Weave.m_swap (Weave.s_one X) _d3 x.1 (Weave.m_pre (Weave.s_one X) _d3 x.1 x.1 (Weave.backward (Weave.s_one X) x.1 _d2.1.1) (Weave.m_swap _d3 x.1 x.1 (Weave.m_diag _d3 x.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.shade f)) (Weave.powerDiag (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.shade f)) (q.val ^ A.n)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.shade f)) x.1 x.1 x.1 (Weave.memBackward (A.shade f) x.1 b) _d2.1.2)))))))))
    (fun _ _ => p.yang_power A)
  have s := from_base p mf
    (by exact (Classical.byContradiction fun h ↦ have _d0 := Local.prime l; let _d1 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.shade f)) (q.val ^ A.n); let _d2 := Weave.pow (A.shade f) (q.val ^ A.n); let _d3 := Weave.minus (A.yang f) _d2; let _d4 := Weave.s_mul x.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib (OfNat.ofNat 1))); (fun h_1 ↦ (fun h_2 ↦ h (Weave.memForward (A.shade f) x.2 h_2)) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.shade f)) x.2 (Weave.prime_pow x.1 x.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.shade f)) (q.val ^ A.n) _d0 (Weave.forward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.shade f)) x.1 (Weave.memBackward (A.shade f) x.1 b)) (Weave.forward _d1 x.2 h_1)))) (Weave.m_pre _d1 (Weave.s_one X) x.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.backward _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) _d1 (atom_pow (A.shade f) (q.val ^ A.n)))) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.s_one X) x.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.yang f)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.triangleY _d3 _d2 (A.yang f) (Weave.minus_eq (A.yang f) _d2)) (Weave.memBackward (A.yang f) x.2 j) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.s_one X) x.2 _d4 (Weave.memBackward _d3 _d4 rel) (Weave.m_prod' _d4 (Weave.s_one X) x.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib (OfNat.ofNat 1))) x.1 x.2 (Weave.ident _d4) (Weave.memBackward (A.rib (OfNat.ofNat 1)) x.2 e) _d0.2.1)))))) (p.shade_quiet A)
  
  obtain ⟨d,D⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne (q.val ^ A.n))
  have pos : 0 < d := by have := one_lt_pow₀ q.2.one_lt k.pos; omega
  rw [D, pow_succ] at rel r
  refine x.ring.nak (M := x.R * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.yin f))) (FG.atom ..)
    (N := x.R * ((OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib 1)) + (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.yin f - A.yang f)))) (by exact (let _d0 := Weave.s_add (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib (OfNat.ofNat 1))) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.minus (A.yin f) (A.yang f))); let _d1 := Weave.s_mul x.1 _d0; have _d2 := Weave.ident _d1; Weave.m_swap _d1 x.1 _d1 (Weave.m_prod _d1 x.1 _d1 x.1 _d0 x.1 _d2 (Local.prime l).1.2 (Weave.m_swap x.1 _d0 _d1 _d2)))) ?_ (by exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul x.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.yin f)); (fun h_1 ↦ h (Weave.memForward (A.yin f) _d0 h_1)) (Weave.m_swap (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.yin f)) _d0 (Weave.m_pre (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.yin f)) _d0 x.1 (Weave.backward (Weave.s_one X) x.1 (Local.prime l).1.1) (Weave.ident _d0)))))
  exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul x.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.yin f)); let _d1 := Weave.s_add (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib (OfNat.ofNat 1))); let _d2 := Weave.minus (A.yin f) (A.yang f); let _d3 := _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)); let _d4 := Weave.s_mul x.1 _d3; let _d5 := Weave.s_mul x.2 _d0; let _d6 := Weave.s_add _d4 _d5; have _d7 := Weave.ident _d0; have _d8 := Weave.m_post _d3 x.1 _d6 _d4 (Weave.m_swap x.1 _d3 _d4 (Weave.ident _d4)) (Weave.backward _d4 _d6 (Weave.addLeft _d4 _d5)); let _d9 := Weave.pow (A.yin f) d; let _d10 := _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times _d9 (A.yin f))); let _d11 := Weave.s_mul x.1 _d10; let _d12 := Weave.pow (A.shade f) d; let _d13 := Weave.times _d12 (A.shade f); let _d14 := Weave.minus (A.yang f) _d13; let _d15 := Weave.s_mul x.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib (OfNat.ofNat 1))); have _d16 := Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib (OfNat.ofNat 1))); have _d17 := Weave.addLeft (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib (OfNat.ofNat 1))); have _d18 := Weave.ident _d11; have _d19 := Weave.m_prod' _d15 (Weave.s_one X) _d11 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib (OfNat.ofNat 1))) x.1 _d10 (Weave.ident _d15) (_d16 _d10 (_d17 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times _d9 (A.yin f))))) _d18; let _d20 := Weave.s_add (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)); let _d21 := Weave.s_mul x.1 _d20; let _d22 := Weave.ghost (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.shade f)) d; let _d23 := Weave.s_mul _d22 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.shade f)); let _d24 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.shade f)) d; have _d25 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.shade f)); have _d26 := Weave.memBackward (A.shade f); have _d27 := _d26 x.1 b; have _d28 := _d25 x.1; have _d29 := Local.prime l; have _d30 := Weave.ident _d21; have _d31 := Weave.m_prod _d11 x.1; let _d32 := Weave.ghost (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.yin f)) d; let _d33 := Weave.s_mul _d32 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.yin f)); let _d34 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.yin f)) d; have _d35 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.yin f)); have _d36 := Weave.memBackward (A.yin f) x.2 i; have _d37 := Weave.ident _d5; have _d38 := Weave.m_prod _d5 x.1 _d5 x.2 _d0 x.2 _d37 (Weave.m_swap x.1 x.2 x.2 _d29.2.1) (Weave.m_swap x.2 _d0 _d5 _d37); (fun h_1 ↦ h (Weave.forward _d0 _d6 h_1)) (Weave.m_prod _d0 (Weave.s_one X) _d6 x.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.yin f)) x.1 _d7 (Weave.m_refl x.1) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.yin f)) x.1 _d6 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.yang f)) (Weave.triangleZ _d2 (A.yang f) (A.yin f) (Weave.minus_eq (A.yin f) (A.yang f))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) x.1 _d6 _d3 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) _d3 (Weave.addRight (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib (OfNat.ofNat 1))) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)))) _d8) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.yang f)) x.1 _d6 _d11 (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.yang f)) (Weave.s_one X) _d11 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d14)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d13)) (Weave.triangleZ _d14 _d13 (A.yang f) (Weave.minus_eq (A.yang f) _d13)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d14)) (Weave.s_one X) _d11 _d15 (Weave.memBackward _d14 _d15 rel) _d19) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d13)) (Weave.s_one X) _d11 _d21 (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d13)) (Weave.s_one X) _d21 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d12)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.shade f)) _d23 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d13)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d12)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.shade f))) (atom_mul _d12 (A.shade f))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d12)) (Weave.s_one X) _d23 _d24 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d12)) _d24 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d12)) _d24 (atom_pow (A.shade f) d))) (Weave.backward _d24 _d23 (Weave.splitLE (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.shade f)) d pos))) (_d25 _d23 _d21 x.1 _d27 (Weave.m_swap _d23 x.1 _d21 (Weave.m_prod _d23 x.1 _d21 _d22 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.shade f)) x.1 (Weave.ident _d23) (Weave.m_diag _d22 x.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.shade f)) (Weave.ghostDiag (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.shade f)) d) (_d28 x.1 x.1 _d27 _d29.1.2)) (_d28 _d21 _d21 (_d26 _d21 s) (Weave.m_prod _d21 x.1 _d21 x.1 _d20 x.1 _d30 _d29.1.2 (Weave.m_swap x.1 _d20 _d21 _d30))))))) (Weave.m_prod' _d21 (Weave.s_one X) _d11 _d20 x.1 _d11 _d30 (Weave.m_join _d20 (Weave.s_one X) _d11 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (Weave.ident _d20) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)) (Weave.s_one X) _d11 _d15 (Weave.memBackward A.z _d15 z) _d19) (Weave.memBackward f _d11 r)) (Weave.m_swap _d11 x.1 _d11 (_d31 _d11 x.1 _d10 x.1 _d18 _d29.1.2 (Weave.m_swap x.1 _d10 _d11 _d18)))))) (_d31 _d6 x.1 _d10 x.1 _d18 _d29.1.2 (Weave.m_join _d10 x.1 _d6 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib (OfNat.ofNat 1))) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times _d9 (A.yin f))) (Weave.ident _d10) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib (OfNat.ofNat 1))) x.1 _d6 _d3 (_d16 _d3 (_d17 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)))) _d8) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times _d9 (A.yin f))) x.1 _d6 _d5 (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times _d9 (A.yin f))) (Weave.s_one X) _d5 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d9)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.yin f)) _d33 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.times _d9 (A.yin f))) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d9)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.yin f))) (atom_mul _d9 (A.yin f))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d9)) (Weave.s_one X) _d33 _d34 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d9)) _d34 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d9)) _d34 (atom_pow (A.yin f) d))) (Weave.backward _d34 _d33 (Weave.splitLE (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.yin f)) d pos))) (Weave.m_swap _d33 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.yin f)) _d5 (Weave.m_prod' _d33 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.yin f)) _d5 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.yin f)) _d32 _d5 (Weave.ident _d33) (_d35 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.yin f)) _d5 _d0 (Weave.m_swap (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.yin f)) _d0 (Weave.m_pre (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.yin f)) _d0 x.1 (Weave.backward (Weave.s_one X) x.1 _d29.1.1) _d7)) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.yin f)) _d0 _d5 (_d35 _d0 _d5 x.2 _d36 _d37))) (Weave.m_diag _d32 _d5 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.yin f)) (Weave.ghostDiag (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.yin f)) d) (_d35 _d5 _d5 x.1 (_d35 (Weave.s_one X) x.1 x.2 _d36 (Weave.backward x.2 x.1 _d29.2.2)) (Weave.m_swap _d5 x.1 _d5 _d38)))))) (Weave.m_post _d5 x.1 _d6 _d5 _d38 (Weave.backward _d5 _d6 (Weave.addRight _d4 _d5))))))))))

lemma factor_φ (r : Reach x.R (A.rib 1) (A.rib turn) d) :
    Reach x.R (A.rib 1) (A.yin f) (A.width * d) := by
  refine ((k.third_reach m r).move ?_).move (k.across m p mf)
  have u := (k.cover m (fun z : (Dig q A.n)ˣ => third z)
    (fun _ _ => third_distinct)).cuts
    (sub_mem (p.yin_mem A k.clear) (p.yang_mem A k.clear)) (by
      rintro g _ ⟨_,e⟩
      obtain ⟨a,b⟩ := third_units k.pos e
      exact p.across A a b)
  exact (Classical.byContradiction fun h ↦ let _d0 := Weave.minus (A.yin f) (A.yang f); let _d1 := Weave.s_add (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib (OfNat.ofNat 1))) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (∏ u, A.rib (third u))); let _d2 := Weave.s_mul x.1 _d1; let _d3 := Weave.s_mul x.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (∏ u, A.rib (third u))); (fun h_1 ↦ h (Weave.memForward _d0 _d2 h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one X) _d2 _d3 (Weave.memBackward _d0 _d3 u) (Weave.m_prod' _d3 (Weave.s_one X) _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (∏ u, A.rib (third u))) x.1 _d1 (Weave.ident _d3) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (∏ u, A.rib (third u))) _d1 (Weave.addRight (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib (OfNat.ofNat 1))) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (∏ u, A.rib (third u))))) (Weave.ident _d2))))

lemma factor_q (r : Reach x.R (A.rib 1) (A.yin f) d) :
    Reach x.R (A.rib 1) f (q.val ^ A.n * d) :=
  (r.pow x.ring.box ((k.bar m 1).stiff_shine (p.yin_shine A) (p.yin_mem A k.clear)) _).move
    (k.yin_factor m p mf).2

lemma factor_sheets (r : Reach x.R (A.rib 1) f d) :
    Reach x.R A.z f (A.sheets * d) := by
  have z := (k.cover m (fun i : Labels q A.n => i.rep) (by
    intro i j e; simpa using label_eq.mpr e)).divides
  refine ((Reach.repeat_all (fun i : Labels q A.n => A.rib i.rep)
    x.ring.box
    (fun i => (k.bar m _).stiff_against p.shine (x.ring.pocket.le mf))
    (fun i => ?_)).move (by rw [mul_add]; exact Span.mem_add.mpr ⟨0, zero_mem _, _, z, zero_add _⟩)).swap
  let g : Reel q := ⟨i.rep,i.det_rep⟩
  have j := k.rotate g r.swap
  rwa [p.quiet (helm_mem _),rib_spin,mul_one] at j

omit p mf in
lemma limit (r : Reach x.R (A.rib 1) (A.rib turn) d) : d ≤ 1 := by
  obtain ⟨_,_,n,h⟩ := x.pin
  have z := k.factor_sheets m n h (k.factor_q m n h (k.factor_φ m n h r))
  have w := (mul_le_mul_iff_right₀ A.sheets_pos).mp (k.clear.cap n h z)
  rw [← mul_assoc,mul_comm (q.val ^ A.n)] at w
  exact (mul_le_mul_iff_right₀ (mul_pos A.width_pos (NeZero.pos (q.val ^ A.n)))).mp
    (by simpa)

omit p mf in
theorem join (g : Reel q) :
    x.m = x.R * ((OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib g.1)) + (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib (g.1 * turn)))) :=
  Reach.sharp x.ring (k.rib _) (k.rib _) fun w => by
    have j := k.rotate g⁻¹ w
    rw [rib_spin,rib_spin,Subgroup.coe_inv,inv_mul_cancel,inv_mul_cancel_left] at j
    exact (by decide : ¬2 ≤ 1) (k.limit m j)

omit p mf in
theorem axes :
    x.m = x.R * ((OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.peg e₁)) + (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.peg e₂))) := by
  simpa [Page.rib, act_e₁,e₁,e₂,act] using k.join m 1

end Knot


theorem regular (x : A.Point) (m : A.Minimal) :
    ∃ a b, x.m = x.R * ((OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) + (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b))) := by
  classical exact if h : x.Knot then ⟨_,_,h.axes m⟩ else ⟨_,(trim h).gen⟩

end Point
end Page
end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Grooves -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

open Auto.GL2

namespace Page

variable [FiberAPI] (A : Page q)

lemma panel_line {g h : Reel q}
    (e : A.panel (whirl g) = A.panel (whirl h)) :
    line A.n g.1 = line A.n h.1 := by
  rw [line_eq_iff,← A.peg_small,← (A.same ..).mp e (A.peg_mem _),A.peg_small]
  exact col_in_line

lemma knot_exists (p : A.n ≠ 0) : ∃ x : A.Point, x.Knot := by
  by_contra! t
  have := A.connected fun x _ _ => (Point.trim (t x)).unique
  exact Point.e₂_out p (by
    have e := A.panel_line (g := Reel.turn) (h := 1) (Subsingleton.elim ..)
    simpa [Reel.turn,act_e₁,e₂] using line_eq_iff.mp e)

variable {A}

namespace Point.Knot

variable {x : A.Point} (k : x.Knot)
include k

lemma bottom : (A.bottom.land x.seat).Knot :=
  Knot.back (x.lands.symm ▸ k) A.bottom_le k.pos

omit k in
lemma base_le : (A.bottom.land x.seat).R ≤ x.R :=
  (mono_land A.bottom_le x.seat).trans (le_of_eq (congrArg Point.R x.lands))

lemma gen (g : Reel q) :
    x.m = x.R * ((OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib g.1)) + (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib (g.1*turn))) + (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z))) := by
  have h := extend_m A.bottom_le rfl x.seat
  have e : (A.bottom.land x.seat).m =
      (A.bottom.land x.seat).R * ((OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib g.1)) + (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib (g.1*turn)))) :=
    k.bottom.join A.bottom_min g
  rw [x.lands,e] at h
  focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.s_add (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib g.val)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib (g.val * turn))); let _d1 := Weave.s_add _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)); let _d2 := Weave.s_mul x.1 _d1; have _d3 := Weave.ident _d2; have _d4 := rib k; have _d5 := Local.prime (kit x).1; let _d6 := Weave.s_mul (A.bottom.land x.seat).1 _d0; let _d7 := Weave.s_add _d6 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)); let _d8 := Weave.s_mul x.1 _d7; have _d9 := Weave.m_swap x.1 _d1 _d2 _d3; (fun h ↦ h_1 (Weave.eqSpan x.2 _d2 (Weave.forward x.2 _d2 h) (Weave.forward _d2 x.2 (Weave.m_prod' _d2 (Weave.s_one X) x.2 _d1 x.1 x.2 _d3 (Weave.m_join _d1 (Weave.s_one X) x.2 _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)) (Weave.ident _d1) (Weave.m_join _d0 (Weave.s_one X) x.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib g.val)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib (g.val * turn))) (Weave.ident _d0) (Weave.memBackward (A.rib g.val) x.2 (_d4 g.val)) (Weave.memBackward (A.rib (g.val * turn)) x.2 (_d4 (g.val * turn)))) (Weave.memBackward A.z x.2 (kit x).2.2.1)) _d5.2.1)))) (Weave.m_pre x.2 (Weave.s_one X) _d2 _d8 (Weave.backward x.2 _d8 h) (Weave.m_prod _d8 (Weave.s_one X) _d2 x.1 _d7 x.1 (Weave.ident _d8) (Weave.m_refl x.1) (Weave.m_join _d7 x.1 _d2 _d6 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)) (Weave.ident _d7) (Weave.m_prod _d6 x.1 _d2 (A.bottom.land x.seat).1 _d0 x.1 (Weave.ident _d6) (Weave.m_pre (A.bottom.land x.seat).1 x.1 x.1 x.1 (Weave.backward (A.bottom.land x.seat).1 x.1 base_le) _d5.1.2) (Weave.m_pre _d0 x.1 _d2 _d1 (Weave.backward _d0 _d1 (Weave.addLeft _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)))) _d9)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)) x.1 _d2 _d1 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)) _d1 (Weave.addRight _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)))) _d9))))))

lemma pair (g : Reel q) :
    ∃ I, Pocket x.R I ∧ Slender x.R x.m I ∧
      ∀ h : Reel q, line A.n h.1 = line A.n g.1 →
        I ≤ (A.panel (whirl h)).W * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)) := by
  have l := x.kit
  have m := k.rib g.1
  refine ⟨x.R * ((OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib g.1)) + (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z))), by exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_add (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib g.val)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)); let _d1 := Weave.s_mul x.1 _d0; have _d2 := Weave.ident _d1; have _d3 := Local.prime l.1; (fun h_1 ↦ h (Pocket.mk (Weave.m_swap _d1 x.1 _d1 (Weave.m_prod _d1 x.1 _d1 x.1 _d0 x.1 _d2 _d3.1.2 (Weave.m_swap x.1 _d0 _d1 _d2))) (Weave.forward _d1 x.1 h_1))) (Weave.m_prod' _d1 (Weave.s_one X) x.1 _d0 x.1 x.2 _d2 (Weave.m_join _d0 (Weave.s_one X) x.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib g.val)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)) (Weave.ident _d0) (Weave.memBackward (A.rib g.val) x.2 m) (Weave.memBackward A.z x.2 l.2.2.1)) (Weave.m_post x.1 x.2 x.1 x.2 _d3.2.1 (Weave.backward x.2 x.1 _d3.2.2)))),
    ⟨_,k.rib (g.1*turn),by focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_add (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib g.val)); let _d1 := _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)); let _d2 := Weave.s_mul x.1 _d1; let _d3 := Weave.s_mul x.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib (g.val * turn))); let _d4 := Weave.s_add _d2 _d3; let _d5 := _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib (g.val * turn))); let _d6 := Weave.s_add _d5 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)); let _d7 := Weave.s_mul x.1 _d6; have _d8 := Weave.m_post _d1 x.1 _d4 _d2 (Weave.m_swap x.1 _d1 _d2 (Weave.ident _d2)) (Weave.backward _d2 _d4 (Weave.addLeft _d2 _d3)); (fun h_1 ↦ h (Weave.forward x.2 _d4 h_1)) (Weave.m_pre x.2 (Weave.s_one X) _d4 _d7 (Weave.backward x.2 _d7 (Weave.eqL x.2 _d7 (gen k g))) (Weave.m_prod _d7 (Weave.s_one X) _d4 x.1 _d6 x.1 (Weave.ident _d7) (Weave.m_refl x.1) (Weave.m_join _d6 x.1 _d4 _d5 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)) (Weave.ident _d6) (Weave.m_join _d5 x.1 _d4 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib g.val)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib (g.val * turn))) (Weave.ident _d5) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib g.val)) x.1 _d4 _d1 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib g.val)) _d1 (Weave.addLeft (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib g.val)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)))) _d8) (Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib (g.val * turn))) x.1 _d4 _d3 (Weave.m_swap x.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib (g.val * turn))) _d3 (Weave.ident _d3)) (Weave.backward _d3 _d4 (Weave.addRight _d2 _d3)))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)) x.1 _d4 _d1 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)) _d1 (Weave.addRight (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib g.val)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)))) _d8))))))⟩, fun h e => ?_⟩
  have i := (x.on_panel (whirl h)).mp (k.on _)
  have b := (A.tick (whirl h)).vanishes.mpr ⟨A.peg_mem _,rib_small e⟩
  change A.rib g.1 ∈ _ at b
  focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.s_add (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib g.val)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)); let _d1 := Weave.s_mul x.1 _d0; let _d2 := Weave.s_mul (A.panel (whirl h)).1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)); have _d3 := Weave.m_swap (A.panel (whirl h)).1; (fun h ↦ h_1 (Weave.forward _d1 _d2 h)) (Weave.m_prod _d1 (Weave.s_one X) _d2 x.1 _d0 (A.panel (whirl h)).1 (Weave.ident _d1) (Weave.backward x.1 (A.panel (whirl h)).1 i) (Weave.m_join _d0 (A.panel (whirl h)).1 _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib g.val)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)) (Weave.ident _d0) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.rib g.val)) (A.panel (whirl h)).1 _d2 _d2 (Weave.memBackward (A.rib g.val) _d2 b) (_d3 _d2 _d2 (Local.prime (Tick.ring (tick A (whirl h)))).2.1)) (_d3 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)) _d2 (Weave.ident _d2))))))

lemma slit (i : A.Panel) : x.Slit i := by
  obtain ⟨g,l⟩ := A.whirling i.sail
  have e := (A.same ..).mpr l
  rw [i.back] at e
  rw [e]
  obtain ⟨_,p,⟨_,m,_⟩,v⟩ := k.pair g
  exact ⟨_,m,by focus (rename_i _ri0 _ri1 _ri2; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul (A.panel (whirl g)).1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)); let _d1 := Weave.s_inf x.1 _d0; let _d2 := Weave.s_mul x.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_ri1)); let _d3 := Weave.s_add _d1 _d2; let _d4 := Weave.s_add _ri0 _d2; (fun h_1 ↦ h (Weave.forward x.2 _d3 h_1)) (Weave.m_pre x.2 (Weave.s_one X) _d3 _d4 (Weave.backward x.2 _d4 _ri2) (Weave.m_join _d4 (Weave.s_one X) _d3 _ri0 _d2 (Weave.ident _d4) (Weave.m_pre _ri0 (Weave.s_one X) _d3 _d1 (Weave.m_meet _ri0 (Weave.s_one X) _d1 x.1 _d0 (Weave.ident _d1) (Weave.backward _ri0 x.1 p.2) (Weave.backward _ri0 _d0 (v g rfl))) (Weave.backward _d1 _d3 (Weave.addLeft _d1 _d2))) (Weave.backward _d2 _d3 (Weave.addRight _d1 _d2))))))⟩

end Point.Knot

variable (A)

lemma line_panel (g h : Reel q) :
    line A.n g.1 = line A.n h.1 ↔ A.panel (whirl g) = A.panel (whirl h) := by
  refine ⟨fun e => ?_,A.panel_line⟩
  by_cases z : A.n = 0
  · exact (A.tame_panel z).allEq ..
  obtain ⟨x,k⟩ := A.knot_exists z
  obtain ⟨_,p,t,v⟩ := k.pair h
  exact A.fabric.unique ((x.on_panel _).mp (k.on _)) ((x.on_panel _).mp (k.on _))
    p t (v g e) (v h rfl)

lemma smooth : A.fabric.Smooth := by
  intro x i h
  by_cases k : x.Knot
  · exact k.slit i
  exact (Point.trim k).slit h

end Page

lemma knot_seat [FiberAPI] (q : Primes) :
    ∃ r : Seat q, r.OverKnot :=
  let ⟨x,k⟩ := (Page.first q 1).knot_exists one_ne_zero
  ⟨x.seat,_, x.lands.symm ▸ k⟩

end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Spires -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

open Auto.GL2

namespace Sail

variable (s : Sail q)

lemma push_one : s.push (one_mem _) = s := Sail.ext (slide_one _)

lemma push_mul {a b} (g : a ∈ harbor q) (h : b ∈ harbor q) :
    s.push (mul_mem g h) = (s.push h).push g :=
  Sail.ext (slide_mul ..)

lemma push_pull {a} (g : a ∈ harbor q) :
    (s.push (inv_mem g)).push g = s :=
  Sail.ext (slide_slide_inv ..)

lemma pull_push {a} (g : a ∈ harbor q) :
    (s.push g).push (inv_mem g) = s :=
  Sail.ext (slide_inv_slide ..)

end Sail

namespace Mast

variable [FiberAPI]

lemma unique (s : Sail q) (e : s.push (helm_harbor (Reel.upper 1)) = s) :
    s = mast q := by
  apply Sail.ext; ext x
  obtain ⟨A,h⟩ := Page.cover q x
  obtain ⟨B,a,b⟩ := exists_ge_ge A (Page.first q (2*A.n))
  obtain ⟨g,l⟩ := B.whirling s
  let C := Page.first q (2*A.n)
  let u := Reel.upper (q := q) 1
  have hline : line C.n (u*g).1 = line C.n g.1 := by
    apply C.panel_line
    refine (C.same ..).mpr fun y k => ?_
    have z := Page.mono b k
    have t := B.staysF _ (inv_mem (helm_mem u)) z
    rw [← push_whirl,Sail.push_w,← l t,← l z]
    exact congrArg (fun s : Sail q => s.w y) e
  have gu : line A.n g.1 = line A.n 1 :=
    line_eq_one.mpr (fixed_upper_line (Reel.det g) hline)
  rw [l (Page.mono a h),
    (A.same ..).mp ((A.line_panel g 1).mp gu) h,whirl_one]

omit [FiberAPI] in
private lemma weave {g : Gq q} (h : g.c = 0) :
    ∃ z, SemiconjBy g (upper z) (upper 1) := by
  obtain ⟨z,e⟩ := (units_of_c_zero g h).1.dvd (a := g.d)
  exact ⟨z,by unfold SemiconjBy; apply GL2.ext <;> simp [h,← e, add_comm]⟩

lemma pinned {a} (g : a ∈ harbor q) (h : (evG q a.ga).c = 0) :
    (mast q).push g = mast q := by
  let b := helm (Reel.upper (q := q) 1)
  obtain ⟨z,e⟩ := weave h
  have w : (a⁻¹*b*a).ga = hereG q (upper z) := by
    have r : b.ga = hereG q (upper 1) := by rw [upper_helm]; simp
    rw [Duo.mul_ga,Duo.mul_ga,Duo.inv_ga,r,mul_assoc,← (semiconj_hereG q e).eq,
      inv_mul_cancel_left]
  have k : (a⁻¹*b*a).base = 1 := by simp [b,helm_base]
  apply unique
  apply Sail.ext; ext x
  rw [Sail.push_w,Sail.push_w,Sail.push_w]
  have y := gauss_upper (reduces q).nonarch w k (a⁻¹ • b⁻¹ • x)
  rw [← glow_eq,mul_smul,smul_inv_smul,mul_smul,smul_inv_smul] at y
  exact y.symm

end Mast

lemma ev_helm (g : Reel q) : evG q (helm g).ga = kin q g.1 := by
  rw [helm_ga, ← hereG_kin, evG_hereG]

open Glacier (Agree)

lemma chart_gust (x : Gq q) :
    ∃ a ∈ harbor q, Agree (evG q a.ga) x :=
  let ⟨k,d,h⟩ := Glacier.kin_cover x
  ⟨_, helm_harbor ⟨k,d⟩, by rw [ev_helm]; exact h⟩


def pennon (x : Gq q) : Sail q :=
  (mast q).push (chart_gust x).choose_spec.1

variable {x y z : Gq q}

lemma agree_trans (h : Agree x y) (k : Agree y z) : Agree x z := by
  unfold Agree at *
  rw [← mul_inv_cancel_left y z,← mul_assoc,mul_c,h,k,zero_mul,mul_zero,add_zero]

variable [FiberAPI]

lemma pennon_gust {a} (g : a ∈ harbor q) (h : Agree (evG q a.ga) x) :
    pennon x = (mast q).push g := by
  have k := (chart_gust x).choose_spec
  unfold pennon
  rw [← Sail.push_pull ((mast q).push k.1) g, ← Sail.push_mul _ (inv_mem g) k.1,
    Mast.pinned (mul_mem (inv_mem g) k.1) (by
      rw [Duo.mul_ga,Duo.inv_ga,map_mul,map_inv]
      exact agree_trans h k.2.symm)]

lemma pennon_eq (h : Agree x y) : pennon x = pennon y :=
  let k := (chart_gust y).choose_spec
  pennon_gust k.1 (agree_trans k.2 h.symm)

lemma push_pennon {a} (g : a ∈ harbor q) (x) :
    (pennon x).push g = pennon (evG q a.ga * x) := by
  obtain ⟨b,k,h⟩ := chart_gust x
  rw [pennon_gust k h, ← Sail.push_mul]
  exact (pennon_gust _ (by
    rw [Duo.mul_ga,map_mul, Agree,mul_inv_rev,mul_assoc,inv_mul_cancel_left]
    exact h)).symm

lemma pennon_cover (s : Sail q) : ∃ x, pennon x = s :=
  let ⟨_,g,e⟩ := s.gust
  ⟨_,(pennon_gust g (.refl _)).trans (Sail.ext e)⟩

lemma whirl_cover (s : Sail q) : ∃ g, whirl g = s := by
  obtain ⟨x,rfl⟩ := pennon_cover s
  obtain ⟨k,d,e⟩ := Glacier.kin_cover x
  exact ⟨⟨k,d⟩,(pennon_gust (helm_harbor ⟨k,d⟩) (by rw [ev_helm]; exact e)).symm⟩

lemma push_same {a} (g : a ∈ harbor q) (e : evG q a.ga = 1) (s : Sail q) :
    s.push g = s :=
  let ⟨_,h⟩ := pennon_cover s
  by rw [← h,push_pennon,e,one_mul]

end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Anchor -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
open Auto North
open Nat (Primes)
open Filter
open scoped Topology

open Auto.GL2

variable {q : Primes}
variable {W : Type} [AddCommGroup W] [DistribMulAction Link W]
variable {R C J : AddSubgroup W} {b : ℕ} {w : W}
variable (h : Shelf q R C b)

section

variable (q)

@[simp] lemma slot_ga (x hx) : (slot q x hx).ga = hereG q x := rfl
@[simp] lemma slot_base (x hx) : (slot q x hx).base = 1 := rfl

@[simp] lemma tab_ga (k hk) : (tab q k hk).ga = hereK q k := rfl
@[simp] lemma tab_base (k hk) : (tab q k hk).base = 1 := rfl

@[simp] lemma tie_ga (t ht k e) : (tie q t ht k e).ga = hereK q k := rfl
@[simp] lemma tie_base (t ht k e) : (tie q t ht k e).base = loc q t := rfl

@[simp] lemma bow_ga (t ht) : (bow q t ht).ga = hereK q (mirror q t) := rfl
@[simp] lemma bow_base (t ht) : (bow q t ht).base = loc q t := rfl

@[simp] lemma skid_ga : (skid q).ga = (hereG q (diagA (uniformizer q)))⁻¹ := rfl
@[simp] lemma skid_base : (skid q).base = loc q (glide q) := rfl

@[simp] lemma tab_one : tab q 1 (map_one _) = 1 := Duo.ext (map_one _) rfl

end

lemma mem_invisible :
    w ∈ invisible q R ↔ ∀ k (e : k.det = 1), tab q k e • w ∈ R := Iff.rfl

lemma mem_ice :
    w ∈ ice q R C ↔ w ∈ C ∧ w ∈ invisible q R := Iff.rfl

namespace Anchored

variable (a : Anchored q J)
include a

lemma plain (hw : w ∈ J) {g : Link} (e : g.base = 1) : g • w ∈ J :=
  a g ⟨1, by simp [e]⟩ w hw

lemma slot_mem (hw : w ∈ J) (x hx) : slot q x hx • w ∈ J := a.plain hw rfl

lemma tab_mem (hw : w ∈ J) (k hk) : tab q k hk • w ∈ J := a.plain hw rfl

lemma bow_mem (hw : w ∈ J) (t ht) : bow q t ht • w ∈ J :=
  a _ ⟨t, rfl⟩ w hw

lemma skid_mem (hw : w ∈ J) : skid q • w ∈ J :=
  a _ ⟨glide q, rfl⟩ w hw

end Anchored

namespace Held

lemma top (hw : Held q ⊤ w) (k hk) : tab q k hk • w = w :=
  hw k hk (Subgroup.mem_top _)

lemma sub {U v} (hv : Held q U v) (hw : Held q U w) : Held q U (v-w) :=
  fun k e hk => by rw [smul_sub, hv k e hk, hw k e hk]

lemma invisible_of (hw : Held q ⊤ w) (hr : w ∈ R) : w ∈ invisible q R :=
  mem_invisible.mpr fun _ _ => by rwa [hw.top]

lemma move (hw : Held q ⊤ w) {a : Link} (ha : evG q a.ga ∈ integral q) :
    Held q ⊤ (a • w) := by
  obtain ⟨k, hk⟩ := ha
  intro s hs _
  let l := k⁻¹ * (s * k)
  have hl : l.det = 1 := by simp [l, hs]
  have e : a⁻¹ * (tab q s hs * a) = tab q l hl := by
    refine Duo.ext ?_ (by simp)
    have z := conjugate_hereG q a.ga⁻¹ (kin q s)
    simpa [l, mul_assoc, ← hk] using z
  rw [← inv_smul_eq_iff, ← mul_smul, ← mul_smul, mul_assoc, e, hw.top]

end Held

namespace Shelf

include h


lemma covered (a : Link) (t) (e : a.base = loc q t)
    (hw : w ∈ invisible q R) :
    a • w ∈ R := by
  obtain ⟨k, hk, line⟩ := kin_cover (evG q a.ga)⁻¹
  let u := tab q k⁻¹ (by simp [hk])
  have z : (evG q (a * u⁻¹).ga).c = 0 := by
    simpa [Agree, u] using Agree.symm line
  have s := h.residue (a * u⁻¹) t (by simp [u, e]) z
    (u • w) (mem_invisible.mp hw _ _)
  rwa [mul_smul, inv_smul_smul] at s

lemma covered_anchor : Anchored q (invisible q R) := by
  rintro a ⟨t,e⟩ w hw
  refine mem_invisible.mpr fun k hk => ?_
  rw [← mul_smul]
  exact h.covered _ t (by simp [e]) hw

lemma ice_anchor : Anchored q (ice q R C) :=
  fun a e w hw => ⟨h.anchor a e w hw.1, h.covered_anchor a e w hw.2⟩
end Shelf
end OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Cleat -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
open Auto North
open Nat (Primes)
open Filter
open scoped Topology

variable {q : Primes}

lemma clean_det {g : GA} (e : dpos g = 1)
    (away : ∃ l, (evG l g).det = 1) (q) :
    (evG q g).det = 1 := by
  obtain ⟨l, hl⟩ := away
  have r : drat g = 1 := by
    have f : fieldUnit l (drat g) = 1 := by simpa [e, hl] using drat_mul_dpos g l
    have t := congrArg Units.val f
    rw [val_fieldUnit, Units.val_one] at t
    ext
    exact (Rat.cast_injective (α:=ℚ_[l])) (t.trans (by simp))
  simp [← drat_mul_dpos, e, r]

lemma fixedD (x : Gq q) (h : dpos (hereG q x) = 1) :
    x.det = 1 := by
  obtain ⟨l, hl⟩ := exists_ne q
  simpa using clean_det h ⟨l, by simp [hl]⟩ q


lemma slot_bow {a : Link} {g : Gq q} {t : GLoc q}
    (hg : a.ga = hereG q g) (hb : a.base = loc q t) (ht : t ∈ inertia q) :
    ∃ x hx, a = slot q x hx * bow q t ht ∧ g = x * kin q (mirror q t) := by
  let c := a * (bow q t ht)⁻¹
  have cb : c.base = 1 := by simp [c, hb]
  let x := g * (kin q (mirror q t))⁻¹
  have cg : c.ga = hereG q x := by simp [c, hg, x]
  have hx := fixedD x (by rw [← cg, c.eqn, cb, map_one])
  exact ⟨x, hx, (mul_inv_eq_iff_eq_mul.mp (Duo.ext cg cb)), by simp [x]⟩
end OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Croon -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

open Auto.GL2


def croon (q) : GLoc q →* CX :=
  (Duo.diag cyclC).comp (rise q)

lemma croon_base (τ : GLoc q) : (croon q τ).base = rise q τ := rfl

lemma croon_mem (τ : GLoc q) : croon q τ ∈ harbor q :=
  mem_harbor.mpr ⟨τ,rfl⟩

lemma croon_ga {τ : GLoc q} (h : τ ∈ inertia q) :
    (croon q τ).ga = hereK q (mirror q τ) := by
  change (Duo.diag cyclC (rise q τ)).ga = _
  rw [Duo.diag_ga]
  change ig (KA.diagA (cyclHat (resC (rise q τ)))) = _
  rw [resC_rise, Glacier.inertia_cyclHat h,← ig_single]
  congr 1
  funext l
  by_cases e : l = q
  · subst l; simp [mirror]
  simp [e]

lemma croon_cv {τ : GLoc q} (h : τ ∈ inertia q) :
    cxCV (croon q τ) = Glacier.bow q τ h :=
  Duo.ext (croon_ga h) (resC_rise ..)


structure Verse (a : CX) (τ : GLoc q) (k : Kq q) : Prop where
  inert : τ ∈ inertia q
  base : a.base = rise q τ
  ga : a.ga = hereK q k

variable {a : CX} {τ : GLoc q} {k : Kq q}

lemma croon_verse (h : τ ∈ inertia q) : Verse (croon q τ) τ (mirror q τ) :=
  ⟨h,rfl,croon_ga h⟩

lemma Verse.make (h : τ ∈ inertia q) (e : k.det = cycl q (North.loc q τ)) :
    ∃ a, Verse a τ k ∧ cxCV a = Glacier.tie q τ h k e :=
  ⟨gust _ τ rfl, ⟨h,rfl,rfl⟩, gust_cv (Glacier.tie q τ h k e) τ rfl⟩

lemma Verse.inv (h : Verse a τ k) : Verse a⁻¹ τ⁻¹ k⁻¹ :=
  ⟨inv_mem h.inert,by rw [map_inv, Duo.inv_base,h.base],by rw [map_inv,Duo.inv_ga,h.ga]⟩

lemma Verse.mem (h : Verse a τ k) : a ∈ harbor q :=
  mem_harbor.mpr ⟨τ,h.base.symm⟩

lemma Verse.factor (h : Verse a τ k) :
    ∃ g : Reel q, a = helm g * croon q τ := by
  let b := a * (croon q τ)⁻¹
  have z : b.base = 1 := by simp [b,croon_base,h.base]
  let l := k * (mirror q τ)⁻¹
  have t : b.ga = hereK q l := by simp [b,h.ga,croon_ga h.inert,l]
  have e : dpos (hereK q l) = 1 := by rw [← t,b.eqn,z,map_one]
  have d : l.det = 1 := by
    rw [dpos_hereK] at e
    simpa using congrFun e q
  exact ⟨⟨l,d⟩,mul_inv_eq_iff_eq_mul.mp (show b = _ from Duo.ext t z)⟩

variable [FiberAPI]

lemma croon_small (h : τ ∈ inertia q) {x} (b : glow q x ≤ 1) :
    glow q (croon q τ • x - x) < 1 := by
  rw [glow_eq] at *
  refine residue_inertia (v_nonarch q) (v_rise _ _) (fun c u => ?_) b
  rw [← rem_eq_iff _ ((v_rise ..).trans_le u) u,rem_inertia q h]

namespace Verse

variable (h : Verse a τ k)
include h

lemma keeps (A : Page q) : Sends a A.F A.F :=
  fun _ => A.keep ⟨_,(ig_single ..).trans h.ga.symm⟩ (by rw [h.base]; exact A.inert h.inert)

lemma peg (A : Page q) (T) :
    a • A.peg T = A.peg (act k T) := by
  rw [A.peg_act (h.ga.trans (ig_single ..).symm),KA.single_self]
  rw [Level.single_mem_ka,Level.full_of_not_dvd (tame_plinth q)]
  trivial

variable {A : Page q} {x : A.Point} (z : x.Knot)
include z

lemma knot : Sends a x.R x.R := by
  obtain ⟨g,e⟩ := h.factor
  rw [e]
  refine (z.spin g).mul
    (z.clear.by_power (croon_mem τ) ((croon_verse h.inert).keeps A)
      le_rfl (z.on (mast q)) one_ne_zero (k := 1) ?_)
  intro f m
  rw [pow_one,pow_one]
  exact croon_small h.inert (x.cuts.bound (z.on (mast q)) m)

lemma echo : Echo a x.R x.m := by
  intro f m
  obtain ⟨c,s,_,e⟩ := x.residue m
  have b := (h.knot z).m h.mem e
  rw [smul_sub,smul_constX,h.base,rise_fix q h.inert s] at b
  exact (Classical.byContradiction fun h ↦ let _d0 := Weave.minus (a • f); let _d1 := _d0 f; let _d2 := _d0 (DFunLike.coe constX c); let _d3 := Weave.minus f (DFunLike.coe constX c); have _d4 := Weave.chord0 (a • f); (fun h_1 ↦ h (Weave.memForward _d1 x.2 h_1)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_one X) x.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.chordThird (a • f) (DFunLike.coe constX c) f (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (_d4 (DFunLike.coe constX c)) (Weave.chordFlip f (DFunLike.coe constX c) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.chord0 f (DFunLike.coe constX c))) (_d4 f)) (Weave.memBackward _d2 x.2 b) (Weave.memBackward _d3 x.2 e)))

end Verse


abbrev FullReel (q) := ↥(det.ker : Subgroup (Gq q))

def stride : FullReel q →* CX where
  toFun g := ⟨hereG q g.1,1,by rw [map_one, Glacier.dpos_local q g.property]⟩
  map_one' := Duo.ext (map_one _) rfl
  map_mul' _ _ := Duo.ext (map_mul (hereG q) _ _) (mul_one _).symm

omit [FiberAPI] in
lemma stride_mem (g : FullReel q) : stride g ∈ harbor q := harbor_base rfl

omit [FiberAPI] in
lemma stride_cv (g : FullReel q) :
    cxCV (stride g) = Glacier.slot q g.1 g.2 := Duo.ext rfl (map_one resC)

def leeward (x : ℚ_[q]) := stride (q := q) ⟨_,det_upper x⟩

omit [FiberAPI] in
lemma leeward_mem (x : ℚ_[q]) : leeward x ∈ harbor q := stride_mem _

lemma leeward_small (x : ℚ_[q]) {f} (b : glow q f ≤ 1) :
    glow q (leeward x • f - f) < 1 := by
  rw [glow_eq] at *
  exact residue_upper (reduces q) (t := x) rfl rfl b


omit [FiberAPI] in
lemma stride_induct (P : CX → Prop)
    (k : ∀ g : Reel q, P (helm g))
    (u : ∀ x : ℚ_[q], P (leeward x))
    (mul : ∀ ⦃a b⦄, P a → P b → P (a*b)) (g : FullReel q) :
    P (stride g) := by
  have low (x : ℚ_[q]) : P (stride (q := q) ⟨_,det_lower x⟩) := by
    let t := Reel.turn (q := q)
    suffices stride (q := q) ⟨_,det_lower x⟩ = helm t * leeward (-x) * helm t⁻¹ from
      this ▸ mul (mul (k _) (u _)) (k _)
    rw [map_inv,eq_mul_inv_iff_mul_eq]
    refine Duo.ext ?_ ((one_mul _).trans (one_mul _).symm)
    have e : (helm t).ga = hereG q turn := by
      rw [helm_ga,← hereG_kin]
      exact congrArg _ (kin_turn _)
    rw [Duo.mul_ga,Duo.mul_ga,e]
    change hereG q (lower x) * _ = _ * hereG q (upper (-x))
    rw [← map_mul,← map_mul,turn_mul_upper,neg_neg]
  obtain ⟨w,x,y,z,e⟩ := factor_SL _ g.property
  rw [show g = (⟨_,det_lower w⟩ : FullReel q) *
    ((⟨_,det_upper x⟩ : FullReel q) * ⟨_,det_lower y⟩ * ⟨_,det_upper z⟩)
    from Subtype.ext e, map_mul,map_mul,map_mul]
  exact mul (low w) (mul (mul (u x) (low y)) (u z))

end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Heart -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

open Filter


def stably {P : Type*} [Preorder P] (F : P → Span X) : Span X :=
  Span.ofPred (fun x => ∀ᶠ i in atTop, x ∈ F i)
    (Eventually.of_forall fun _ => zero_mem _)
    (fun _ _ h k => (h.and k).mono fun _ e => sub_mem e.1 e.2)

lemma mem_stably {P : Type*} [Preorder P] {F : P → Span X} {x} :
    x ∈ stably F ↔ ∀ᶠ i in atTop, x ∈ F i :=
  Span.mem_ofPred ..

namespace Seat

variable [FiberAPI] (r : Seat q)


def heart : Span X := stopDelta (stably fun A : Page q => (A.land r).R)


def dust : Span X := stopDelta (stably fun A : Page q => (A.land r).m)

lemma mem_heart {x} : x ∈ r.heart ↔ ∀ᶠ A : Page q in atTop, x ∈ (A.land r).R := by
  rw [heart,stopDelta_eq,mem_stably]

lemma mem_dust {x} : x ∈ r.dust ↔ ∀ᶠ A : Page q in atTop, x ∈ (A.land r).m := by
  rw [dust,stopDelta_eq,mem_stably]

lemma heart_le (A : Page q) : (A.land r).R ≤ r.heart :=
  fun _ h => r.mem_heart.mpr <|
    (eventually_ge_atTop _).mono fun _ e => Page.mono_land e r h

lemma dust_le (A : Page q) : (A.land r).m ≤ r.dust :=
  fun _ h => r.mem_dust.mpr <|
    (eventually_ge_atTop _).mono fun _ e => Page.mono_m e r h

lemma center_ring : Local r.heart r.dust where
  box := ⟨Span.one_le.mpr (r.mem_heart.mpr (Eventually.of_forall fun _ =>
    (Page.Point.ring _).box.one_mem)), Span.mul_le.mpr fun _ _ h k =>
      r.mem_heart.mpr (((r.mem_heart.mp h).and (r.mem_heart.mp k)).mono fun _ e =>
        (Page.Point.ring _).box.mul_mem e.1 e.2)⟩
  pocket := ⟨Span.mul_le.mpr fun _ _ h k =>
      r.mem_dust.mpr (((r.mem_heart.mp h).and (r.mem_dust.mp k)).mono fun _ e =>
        (Page.Point.ring _).pocket.over.mul_mem e.1 e.2), fun _ h =>
      r.mem_heart.mpr ((r.mem_dust.mp h).mono fun _ e => (Page.Point.ring _).pocket.le e)⟩
  proper h := by
    obtain ⟨_,e⟩ := (r.mem_dust.mp (Span.one_le.mp h)).exists
    exact (Page.Point.ring _).proper (Span.one_le.mpr e)
  inv _ h n :=
    r.mem_heart.mpr ((r.mem_heart.mp h).mono fun _ e =>
      (Page.Point.ring _).inv e fun k => n (r.dust_le _ k))

lemma heart_root : RootClosed ⊤ r.heart :=
  fun _ _ _ p h =>
    r.mem_heart.mpr (((r.mem_heart.mp h).and (Page.eventual ..)).mono fun _ e =>
      (Page.Point.cuts _).cancel_pow p e.2 e.1)

end Seat

namespace Sail

variable (s : Sail q)


abbrev heart := disk s.w


abbrev dust := core s.w

variable [FiberAPI]

lemma mem_heart {x} : x ∈ s.heart ↔ s.w x ≤ 1 := mem_disk s.na

lemma mem_dust {x} : x ∈ s.dust ↔ s.w x < 1 := mem_core s.na

lemma center_ring : Local s.heart s.dust := local_disk s.na

lemma heart_root : RootClosed ⊤ s.heart :=
  fun _ _ _ p h => s.mem_heart.mpr (by focus (rename_i _ri0 _ri1 _ _ri3; open scoped OAI.NumberTheory.RankCircuits.Tropic in exact (Classical.byContradiction fun h_1 ↦ let _d0 := Tropic.Basis.mk 9 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h ↦ Tropic.Op.sub Mist.kit (Real.log (s.w _ri1)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.fork Mist.kit 1 (fun h ↦ Real.log (Tropic.Step.one Mist.kit)) fun h ↦ Real.log (s.w _ri1))) (Tropic.fork Mist.kit 3 (fun h ↦ Tropic.Op.sub Mist.kit (Real.log (s.w (_ri1 ^ _ri3))) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.fork Mist.kit 4 (fun h ↦ Real.log (s.w (_ri1 ^ _ri3))) fun h ↦ Real.log (s.w _ri1 ^ _ri3)))); have _d1 := Tropic.Lin.finish Mist.kit _d0 true; have _d2 := Tropic.spot_intro Mist.kit _d0; have _d3 := _d2 0 (Tropic.Op.sub Mist.kit (Real.log (s.w _ri1)) (Real.log (Tropic.Step.one Mist.kit))) 9 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (s.w _ri1)) (Real.log (Tropic.Step.one Mist.kit)))) (Eq.refl 9); have _d4 := Tropic.Lin.plus Mist.kit _d0 true; have _d5 := _d4 (Tropic.Op.sub Mist.kit (Real.log (s.w _ri1)) (Real.log (Tropic.Step.one Mist.kit))); have _d6 := Tropic.Lin.ofZero Mist.kit _d0 true; have _d7 := Tropic.Lin.radd Mist.kit _d0; have _d8 := _d2 1 (Real.log (Tropic.Step.one Mist.kit)) 9 (Eq.refl (Real.log (Tropic.Step.one Mist.kit))) (Eq.refl 9); have _d9 := _d2 2 (Real.log (s.w _ri1)) 9 (Eq.refl (Real.log (s.w _ri1))) (Eq.refl 9); have _d10 := Tropic.Lin.rzNeg Mist.kit _d0 (((Tropic.Pack.spot (Nat.pow 9 0)).plus (Tropic.Pack.spot (Nat.pow 9 1))).plus (Tropic.Pack.spot (Nat.pow 9 2)).swap) (_d7 (Tropic.Op.sub Mist.kit (Real.log (s.w _ri1)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 9 0)) _d3 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 9 1)) _d8 (Real.log (s.w _ri1)) (Tropic.Pack.spot (Nat.pow 9 2)) _d9 (Tropic.Op.subRow Mist.kit (Real.log (s.w _ri1)) (Real.log (Tropic.Step.one Mist.kit)))); have _d11 := Tropic.Lin.ofGood Mist.kit _d0 true; have _d12 := _d11 (Tropic.Op.sub Mist.kit (Real.log (s.w _ri1)) (Real.log (Tropic.Step.one Mist.kit))); have _d13 := Tropic.checked Mist.kit _d0; have _d14 := Eq.refl (Tropic.Op.mul Mist.kit (↑_ri3) (Real.log (s.w _ri1))); have _d15 := _d4 (Real.log (s.w _ri1)); have _d16 := _d11 (Real.log (s.w _ri1)) false; have _d17 := Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) false Real.log_one; have _d18 := (fun h h_2 ↦ h ((Tropic.Op.leSub Mist.kit (s.w _ri1) (Tropic.Step.one Mist.kit)).mpr h_2)) h_1; have _d19 := (Tropic.Op.leSub Mist.kit (s.w (_ri1 ^ _ri3)) (Tropic.Step.one Mist.kit)).mp ((mem_heart s).mp h); have _d20 := Mist.Rule.eq_sign (s.w (_ri1 ^ _ri3)) (s.w _ri1 ^ _ri3); have _d21 := Mist.Abs.pow s.w _ri1 _ri3; have _d22 := (Mist.Abs.basic s.w (_ri1 ^ _ri3)).left; have _d23 := Mist.powFacts (s.w _ri1) _ri3; have _d24 := (fun h h_2 ↦ h ((_d20 true _d21).mp h_2)) ((fun h h_2 h_3 ↦ h_2 (Tropic.Step.sign_zero Mist.kit (s.w _ri1 ^ _ri3) h h_3)) ((_d20 false _d21).mp _d22) ((fun h h_2 h_3 ↦ h_2 (h.mp h_3)) _d23.left ((fun h h_2 ↦ h h_2.left) ((fun h h_2 ↦ h (Tropic.Step.of_zero Mist.kit (s.w _ri1) true h_2)) (Mist.Rule.bridge_pn (s.w _ri1) (Tropic.Step.one Mist.kit) false _d18 ((fun h h_2 ↦ Classical.byContradiction fun h_3 ↦ Mist.Rule.bridge_np (s.w (_ri1 ^ _ri3)) (Tropic.Step.one Mist.kit) true h h_3 h_2) _d19 _d22)))))); have _d25 := Mist.Rule.bridge_s (s.w _ri1) (Tropic.Step.one Mist.kit) false _d18 ((fun h h_2 h_3 ↦ h_2 (Mist.Rule.bridge_nn (s.w (_ri1 ^ _ri3)) (Tropic.Step.one Mist.kit) true h h_3)) _d19 _d24); have _d26 := _d2 5 (Real.log (s.w _ri1 ^ _ri3)) 9 (Eq.refl (Real.log (s.w _ri1 ^ _ri3))) (Eq.refl 9); have _d27 := _d4 (Real.log (s.w _ri1 ^ _ri3)); have _d28 := _d2 3 (Tropic.Op.sub Mist.kit (Real.log (s.w (_ri1 ^ _ri3))) (Real.log (Tropic.Step.one Mist.kit))) 9 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (s.w (_ri1 ^ _ri3))) (Real.log (Tropic.Step.one Mist.kit)))) (Eq.refl 9); have _d29 := _d2 4 (Real.log (s.w (_ri1 ^ _ri3))) 9 (Eq.refl (Real.log (s.w (_ri1 ^ _ri3)))) (Eq.refl 9); have _d30 := _d11 (Real.log (s.w _ri1 ^ _ri3)) true; (fun h h_2 h_3 ↦ _d1 (Tropic.Op.sub Mist.kit (Real.log (s.w _ri1)) (Real.log (Tropic.Step.one Mist.kit))) true (Tropic.Pack.spot (Nat.pow 9 0)) _d3 ((((Tropic.Pack.spot (Nat.pow 9 0)).plus (Tropic.Pack.spot (Nat.pow 9 1))).plus (Tropic.Pack.spot (Nat.pow 9 2)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 9 2)).swap.plus (Tropic.Pack.spot (Nat.pow 9 1)))) (_d5 (((Tropic.Pack.spot (Nat.pow 9 0)).plus (Tropic.Pack.spot (Nat.pow 9 1))).plus (Tropic.Pack.spot (Nat.pow 9 2)).swap).swap (_d6 (Tropic.Op.sub Mist.kit (Real.log (s.w _ri1)) (Real.log (Tropic.Step.one Mist.kit))) (((Tropic.Pack.spot (Nat.pow 9 0)).plus (Tropic.Pack.spot (Nat.pow 9 1))).plus (Tropic.Pack.spot (Nat.pow 9 2)).swap).swap _d10) ((Tropic.Pack.spot (Nat.pow 9 2)).swap.plus (Tropic.Pack.spot (Nat.pow 9 1))) (_d5 (Tropic.Pack.spot (Nat.pow 9 2)).swap (_d12 true (Real.log (s.w _ri1)) (Tropic.Pack.spot (Nat.pow 9 2)) _d9 h) (Tropic.Pack.spot (Nat.pow 9 1)) (_d12 false (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 9 1)) _d8 h_2))) 0 (_d13 (((((Tropic.Pack.spot (Nat.pow 9 0)).plus (Tropic.Pack.spot (Nat.pow 9 1))).plus (Tropic.Pack.spot (Nat.pow 9 2)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 9 2)).swap.plus (Tropic.Pack.spot (Nat.pow 9 1)))).plus ((Tropic.Pack.spot (Nat.pow 9 0)).swap.times 1).swap) 9 (Eq.refl 9) (Eq.refl true)) h_3) (Tropic.Step.of_zero Mist.kit (Real.log (s.w _ri1)) true ((fun h h_2 ↦ Classical.byContradiction fun h_3 ↦ Tropic.Step.prod_nz Mist.kit (↑_ri3) (Real.log (s.w _ri1)) (Tropic.Op.mul Mist.kit (↑_ri3) (Real.log (s.w _ri1))) _d14 h h_3 h_2) ((fun h h_2 ↦ h (Tropic.Step.of_zero Mist.kit (↑_ri3) true h_2)) (Mist.Rule.bridge_pn (↑_ri3) (Mist.Rule.nat 0) false ((fun h h_2 ↦ h ((Tropic.Op.leSub Mist.kit (↑_ri3) (Mist.Rule.nat 0)).mpr h_2)) ((Tropic.Op.ltNot Mist.kit (Mist.Rule.nat 0) ↑_ri3).mp ((Mist.DiscreteLift.lt Mist.liftN 0 _ri3).mp p))) (Tropic.Step.of_zero Mist.kit (Mist.Rule.nat 0) false Mist.Rule.nat_zero))) (Tropic.Step.sign_zero Mist.kit (Tropic.Op.mul Mist.kit (↑_ri3) (Real.log (s.w _ri1))) (Tropic.Step.prod_sign Mist.kit (↑_ri3) (Real.log (s.w _ri1)) (Tropic.Op.mul Mist.kit (↑_ri3) (Real.log (s.w _ri1))) _d14 false false (Mist.nnonneg _ri3) (Classical.byContradiction fun h ↦ (fun h ↦ (fun h h_2 h_3 ↦ _d1 (Real.log (s.w _ri1)) false (Tropic.Pack.spot (Nat.pow 9 2)) _d9 ((((Tropic.Pack.spot (Nat.pow 9 0)).plus (Tropic.Pack.spot (Nat.pow 9 1))).plus (Tropic.Pack.spot (Nat.pow 9 2)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 9 1)).plus (Tropic.Pack.spot (Nat.pow 9 0)))) (_d15 (((Tropic.Pack.spot (Nat.pow 9 0)).plus (Tropic.Pack.spot (Nat.pow 9 1))).plus (Tropic.Pack.spot (Nat.pow 9 2)).swap).swap (_d6 (Real.log (s.w _ri1)) (((Tropic.Pack.spot (Nat.pow 9 0)).plus (Tropic.Pack.spot (Nat.pow 9 1))).plus (Tropic.Pack.spot (Nat.pow 9 2)).swap).swap _d10) ((Tropic.Pack.spot (Nat.pow 9 1)).plus (Tropic.Pack.spot (Nat.pow 9 0))) (_d15 (Tropic.Pack.spot (Nat.pow 9 1)) (_d16 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 9 1)) _d8 h) (Tropic.Pack.spot (Nat.pow 9 0)) (_d16 (Tropic.Op.sub Mist.kit (Real.log (s.w _ri1)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 9 0)) _d3 h_2))) 0 (_d13 (((((Tropic.Pack.spot (Nat.pow 9 0)).plus (Tropic.Pack.spot (Nat.pow 9 1))).plus (Tropic.Pack.spot (Nat.pow 9 2)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 9 1)).plus (Tropic.Pack.spot (Nat.pow 9 0)))).plus ((Tropic.Pack.spot (Nat.pow 9 2)).times 1).swap) 9 (Eq.refl 9) (Eq.refl true)) h_3) _d17 ((fun h ↦ Classical.byContradiction fun h_2 ↦ h (Tropic.Step.sign_cover Mist.kit (Tropic.Op.sub Mist.kit (Real.log (s.w _ri1)) (Real.log (Tropic.Step.one Mist.kit))) h_2)) _d25) h) h)) ((fun h h_2 ↦ Classical.byContradiction fun h_3 ↦ Mist.Rule.bridge_np (Real.log (s.w _ri1 ^ _ri3)) (Tropic.Op.mul Mist.kit (↑_ri3) (Real.log (s.w _ri1))) false h h_3 h_2) (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log (s.w _ri1 ^ _ri3)) (Tropic.Op.mul Mist.kit (↑_ri3) (Real.log (s.w _ri1)))) false ((Tropic.Op.eqSub Mist.kit (Real.log (s.w _ri1 ^ _ri3)) (Tropic.Op.mul Mist.kit (↑_ri3) (Real.log (s.w _ri1)))).mp _d23.right.right.right)) (Classical.byContradiction fun h ↦ (fun h ↦ (fun h h_2 h_3 ↦ _d1 (Real.log (s.w _ri1 ^ _ri3)) true (Tropic.Pack.spot (Nat.pow 9 5)) _d26 (((((Tropic.Pack.spot (Nat.pow 9 3)).plus (Tropic.Pack.spot (Nat.pow 9 1))).plus (Tropic.Pack.spot (Nat.pow 9 4)).swap).plus ((Tropic.Pack.spot (Nat.pow 9 4)).plus (Tropic.Pack.spot (Nat.pow 9 5)).swap)).plus ((Tropic.Pack.spot (Nat.pow 9 1)).swap.plus (Tropic.Pack.spot (Nat.pow 9 3)).swap)) (_d27 ((((Tropic.Pack.spot (Nat.pow 9 3)).plus (Tropic.Pack.spot (Nat.pow 9 1))).plus (Tropic.Pack.spot (Nat.pow 9 4)).swap).plus ((Tropic.Pack.spot (Nat.pow 9 4)).plus (Tropic.Pack.spot (Nat.pow 9 5)).swap)) (_d6 (Real.log (s.w _ri1 ^ _ri3)) ((((Tropic.Pack.spot (Nat.pow 9 3)).plus (Tropic.Pack.spot (Nat.pow 9 1))).plus (Tropic.Pack.spot (Nat.pow 9 4)).swap).plus ((Tropic.Pack.spot (Nat.pow 9 4)).plus (Tropic.Pack.spot (Nat.pow 9 5)).swap)) (Tropic.Lin.rzPlus Mist.kit _d0 (((Tropic.Pack.spot (Nat.pow 9 3)).plus (Tropic.Pack.spot (Nat.pow 9 1))).plus (Tropic.Pack.spot (Nat.pow 9 4)).swap) (_d7 (Tropic.Op.sub Mist.kit (Real.log (s.w (_ri1 ^ _ri3))) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 9 3)) _d28 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 9 1)) _d8 (Real.log (s.w (_ri1 ^ _ri3))) (Tropic.Pack.spot (Nat.pow 9 4)) _d29 (Tropic.Op.subRow Mist.kit (Real.log (s.w (_ri1 ^ _ri3))) (Real.log (Tropic.Step.one Mist.kit)))) ((Tropic.Pack.spot (Nat.pow 9 4)).plus (Tropic.Pack.spot (Nat.pow 9 5)).swap) (Tropic.Lin.req Mist.kit _d0 (Real.log (s.w (_ri1 ^ _ri3))) (Tropic.Pack.spot (Nat.pow 9 4)) _d29 (Real.log (s.w _ri1 ^ _ri3)) (Tropic.Pack.spot (Nat.pow 9 5)) _d26 (Mist.Rule.eq_log (s.w (_ri1 ^ _ri3)) (s.w _ri1 ^ _ri3) _d21)))) ((Tropic.Pack.spot (Nat.pow 9 1)).swap.plus (Tropic.Pack.spot (Nat.pow 9 3)).swap) (_d27 (Tropic.Pack.spot (Nat.pow 9 1)).swap (_d30 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 9 1)) _d8 h) (Tropic.Pack.spot (Nat.pow 9 3)).swap (_d30 (Tropic.Op.sub Mist.kit (Real.log (s.w (_ri1 ^ _ri3))) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 9 3)) _d28 h_2))) 0 (_d13 ((((((Tropic.Pack.spot (Nat.pow 9 3)).plus (Tropic.Pack.spot (Nat.pow 9 1))).plus (Tropic.Pack.spot (Nat.pow 9 4)).swap).plus ((Tropic.Pack.spot (Nat.pow 9 4)).plus (Tropic.Pack.spot (Nat.pow 9 5)).swap)).plus ((Tropic.Pack.spot (Nat.pow 9 1)).swap.plus (Tropic.Pack.spot (Nat.pow 9 3)).swap)).plus ((Tropic.Pack.spot (Nat.pow 9 5)).swap.times 1).swap) 9 (Eq.refl 9) (Eq.refl true)) h_3) (Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) true Real.log_one) (Mist.Rule.bridge_lr (s.w (_ri1 ^ _ri3)) (Tropic.Step.one Mist.kit) false _d19 _d24) h) h))))) _d17 _d25)))

lemma dust_move {a} (g : a ∈ harbor q) :
    Sends a s.dust (s.push g).dust := by
  simp [Sends,mem_dust,push_w]

end Sail

variable [FiberAPI]

namespace Seat.OverKnot

variable {r : Seat q} (k : r.OverKnot)
include k

lemma le (s : Sail q) : r.heart ≤ s.heart :=
  fun _ h =>
    let ⟨_,e⟩ := (r.mem_heart.mp h).exists
    ((k.all _).2 s).2 e

lemma edge (s : Sail q) : Local (r.heart + s.dust) (r.dust + s.dust) :=
  edge_local r.center_ring s.center_ring (k.le s)

lemma root (s : Sail q) : RootClosed ⊤ (r.heart + s.dust) := by
  intro x _ n p h
  obtain ⟨a,h,j,e⟩ := Span.mem_add.mp h
  obtain ⟨A,b,f⟩ := ((r.mem_heart.mp h).and (Page.eventual q x)).exists
  have i := ((A.land r).on_panel s).mp ((k.all A).2 s)
  have : x ∈ (A.land r).R + (A.panel s).W * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)) := by
    refine A.fabric.edge_root A.smooth i f p ?_
    change x ^ n ∈ (A.land r).R + (A.panel s).W * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z))
    refine Span.mem_add.mpr ⟨_,b,j,(A.tick s).vanishes.mpr
      ⟨?_,s.mem_dust.mp e.1⟩,e.2⟩
    focus (rename_i _ri0 _; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.ghost (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) n; let _d1 := Weave.s_mul _d0 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)); let _d2 := Weave.minus (Weave.plus a j) (Weave.pow x n); let _d3 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) n; have _d4 := Weave.memBackward x A.F f; (fun h_1 ↦ h (Weave.memForward j A.F h_1)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (j)) (Weave.s_one X) A.F (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.plus a j)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (Weave.triangleY a j (Weave.plus a j) (Weave.plus_eq a j)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.plus a j)) (Weave.s_one X) A.F _d1 (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.plus a j)) (Weave.s_one X) _d1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) (Weave.triangleZ _d2 (Weave.pow x n) (Weave.plus a j) (Weave.minus_eq (Weave.plus a j) (Weave.pow x n))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.s_one X) _d1 (Weave.s_zero X) (Weave.memBackward _d2 (Weave.s_zero X) ((Weave.van_iff _d2).mpr ((Weave.eqEl (Weave.plus a j) (Weave.pow x n)).mpr e.2))) (Weave.m_zero (Weave.s_one X) _d1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) (Weave.s_one X) _d1 _d3 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) _d3 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow x n)) _d3 (atom_pow x n))) (Weave.backward _d3 _d1 (Weave.splitLE (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) n p)))) (Weave.m_prod' _d1 (Weave.s_one X) A.F (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) _d0 A.F (Weave.ident _d1) _d4 (Weave.m_diag _d0 A.F (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (Weave.ghostDiag (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) n) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) A.F A.F A.F _d4 (Page.safe A).1.2)))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (Weave.s_one X) A.F (A.land r).1 (Weave.memBackward a (A.land r).1 b) (Weave.backward (A.land r).1 A.F (Page.Point.le (A.land r)))))))
  exact (add_le_add (r.heart_le A)
    (show (A.panel s).W * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)) ≤ s.dust from fun _ h =>
      s.mem_dust.mpr ((A.tick s).vanishes.mp h).2)) this

lemma power {a} (g : a ∈ harbor q) {n : ℕ}
    (law : ∀ x, glow q x ≤ 1 → glow q (a • x - x ^ n) < 1) :
    Sends a r.dust r.dust := by
  intro x h
  obtain ⟨A,m⟩ := (r.mem_dust.mp h).exists
  obtain ⟨B,l,f⟩ := ((eventually_ge_atTop A).and (Page.raise g A)).exists
  have s := (k.all B).1.by_power g f (Page.mono_land l r) ((k.all B).2 (mast q))
    one_ne_zero (k := n) (fun x hx => by
      rw [pow_one]
      exact law x ((A.land r).cuts.bound ((k.all _).2 (mast q)) hx))
  exact r.dust_le B (s.m g m)

lemma dawn_dust : Sends (dawn q) r.dust r.dust :=
  k.power (dawn_mem _) (fun _ => Dawn.power)

lemma croon_dust {τ : GLoc q} (i : τ ∈ inertia q) :
    Sends (croon q τ) r.dust r.dust :=
  k.power (croon_mem τ) (n := 1) fun _ => by rw [pow_one]; exact croon_small i

lemma stride_dust (g : FullReel q) :
    Sends (stride g) r.dust r.dust := by
  refine stride_induct (fun a => Sends a r.dust r.dust) (fun h => ?_)
    (fun x => k.power (leeward_mem x) (n := 1) (fun _ => by rw [pow_one]; exact leeward_small x))
    (fun _ _ s t => s.mul t) g
  intro x m
  obtain ⟨A,f⟩ := (r.mem_dust.mp m).exists
  obtain ⟨B,k⟩ := k
  obtain ⟨C,t,u⟩ := exists_ge_ge A B
  exact r.dust_le C (((k.up u).spin h).m (helm_harbor _) (Page.mono_m t r f))

end Seat.OverKnot


lemma gust_dust {a : CV} {g : Gq q} (ga : a.ga = hereG q g) {τ : GLoc q}
    (b : a.base = North.loc q τ) (i : τ ∈ inertia q)
    {r : Seat q} (k : r.OverKnot) :
    Sends (gust a τ b) r.dust r.dust := by
  obtain ⟨x,d,e,_⟩ := Glacier.slot_bow ga b i
  let c := stride (q := q) ⟨x,d⟩
  have h : a = cxCV (c * croon q τ) := by
    simpa only [map_mul,c,stride_cv,croon_cv i] using e
  have eq : gust a τ b = c * croon q τ :=
    Duo.ext (by have := congrArg Duo.ga h; exact this) (one_mul _).symm
  rw [eq]
  exact (k.stride_dust _).mul (k.croon_dust i)

end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end


