import Conjectures.Bsd.LfunctionRational.Part02
import Conjectures.Bsd.LfunctionRational.Part03
import Conjectures.Bsd.LfunctionRational.Part04
import Conjectures.Bsd.LfunctionRational.Part07
import Conjectures.Bsd.LfunctionRational.Part08
import Conjectures.Bsd.LfunctionRational.Part09
import Conjectures.Bsd.LfunctionRational.Part11
import Conjectures.Bsd.LfunctionRational.Part12
import Conjectures.Bsd.LfunctionRational.Part13
import Conjectures.Bsd.LfunctionRational.Part14
import Mathlib.Algebra.Module.Injective
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.ModularForms.Bounds
import Mathlib.NumberTheory.ModularForms.NormTrace
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.Topology.Instances.Matrix

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Dream -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto Cross
open Analytic North

open Quasi Duet

variable {p : Primes} {t : Primes → ℤ_[p]} {A : Atlas}
variable {M B N r d : ℕ} {s : SymH p t}

theorem normalize_coin (y : Divs p) (hr : 0 < r) (hy : p.val^r • y = 0)
    (h : p.val^(r-1) • y ≠ 0) : ∃ a : ℤ_[p], a • y = Divs.coin p r := by
  obtain ⟨b,rfl⟩ := Divs.exists_coins _ _ _ hy
  rw [Divs.coins_eq] at *
  have u : IsUnit (b.val : ℤ_[p]) := by
    rw [padic_isUnit_natCast]
    rintro ⟨n,hn⟩
    apply h
    rw [← mul_smul, hn, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hr,
      mul_comm, mul_smul, ← Divs.addOrderOf_coin, addOrderOf_nsmul_eq_zero, smul_zero]
  exact ⟨↑u.unit⁻¹, by rw [← Nat.cast_smul_eq_nsmul ℤ_[p], ← mul_smul,
    u.val_inv_mul, one_smul]⟩

theorem Short.smul (hs : Short p M d s) (a : ℤ_[p]) : Short p M d (a • s) :=
  ⟨fun q n => (hs.1 q n).smul a, hs.2.imp (·.smul a) (·.smul a)⟩

theorem readPage (P : Page p t M B N)
    (hs : Short p M d s)
    (he : ∀ q : Primes, B < q.val → A.good q ∧ Sph q s ∧ Hec q s = A.trace q • s)
    (h : P.b 1 s = Divs.coin p r) :
    Nonempty (Probe p (A.cut B) N r (10*d)) := by
  have eq (n : ℕ) : P.b n s = A.cut B n • Divs.coin p r := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [P.zero]
    by_cases hr : Rough B n
    · rw [Atlas.cut, ite_eq_left hr, ← h]
      refine A.hear (fun n => P.b n s) ?_ hn hr
      intro q hq m _ _
      rw [← map_zsmul, ← (he q hq).2.2, P.hecke q hq, Atlas.det, ite_eq_left (he q hq).1]
      simp
    · simp [P.sparse n hr, Atlas.cut, hr]
  choose f dg _ lift using P.approx hs
  refine ⟨⟨(fun x => P.weight x s), ?_, ?_, f, dg, (fun u hu x => lift _ x rfl u hu)⟩⟩
  · intro n
    rw [← P.expand s (fun q hq => (he q hq).2.1), Double, eq]
    split <;> simp
  · intro x hx
    push Not at hx
    rw [P.vanish x hx, LinearMap.zero_apply]

theorem reverie [Lantern] [Criterion] [Fan] : Reverie := by
  constructor
  intro A p t hp hs ht
  obtain ⟨D,M,K,C,hM,sig⟩ := hs
  obtain ⟨K',hK⟩ := large_iff.mp
    (A.often.and (ht.and ((large_not_dvd hM).and (large_val K))))
  let B := max p.val K'
  have ge : p.val ≤ B := le_max_left ..
  have gt : K' ≤ B := le_max_right ..
  obtain ⟨N,hN,F⟩ := Fan.detect hp M ge
  refine A.probed (B := B) (C := 10*C) p (by omega)
    (fun q hq => (hK q (gt.trans_lt hq)).1) (Nat.pos_of_ne_zero hN) ?_
  intro r hr
  obtain ⟨s,short,kill,ne,eig⟩ := sig r hr
  obtain ⟨P,hP⟩ := F D _ ne
  rw [map_nsmul] at hP
  obtain ⟨a,h⟩ := normalize_coin _ hr
    (by rw [← map_nsmul, kill, map_zero]) hP
  rw [mul_assoc]
  refine readPage P (short.smul a) ?_ (by rwa [map_smul])
  intro q hq
  obtain ⟨g,e,u,v⟩ := hK q (gt.trans_lt hq)
  refine ⟨g, ?_, ?_⟩
  · have l := (short.smul a).1 q (fun he => (ge.trans_lt hq).ne (congrArg Subtype.val he.symm))
    rwa [Level.full_of_not_dvd u] at l
  · rw [Hec_smul, eig q v, e, Int.cast_smul_eq_zsmul, smul_comm]

end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Action -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open CongruenceSubgroup ModularForm UpperHalfPlane MatrixGroups
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
open Auto

def rational : QG →* G := GL2.toGL.toMonoidHom.comp QG.toGL2

def arch : QG →* GL (Fin 2) ℝ := toReal.comp rational

section
variable (g : QG)

theorem rational_apply : rational g = GL2.toGL g.m := rfl

open Matrix in
theorem rational_val : (rational g).val = !![g.m.a,g.m.b;g.m.c,g.m.d] := rfl

theorem rational_pos : 0 < (rational g).det.val := by
  rw [rational_apply, GL2.det_toGL]; exact g.pos

@[simp]
theorem rational_sgQ (γ : SG) : rational (sgQ γ) = qsl γ := by
  apply Units.ext
  rw [val_qsl, rational_val]
  simp

theorem arch_apply : arch g = toReal (rational g) := rfl

theorem arch_pos : 0 < (arch g).det.val := toReal_pos (rational_pos g)

@[simp]
theorem arch_sgQ (γ : SG) :
    arch (sgQ γ) = Matrix.SpecialLinearGroup.mapGL ℝ γ := by
  rw [arch_apply, rational_sgQ, toReal_qsl]

end

namespace Tone
open SlashAction

instance : SMul QG Tone := ⟨fun g f => f.slash (rational g⁻¹)⟩

variable (g : QG) (f : Tone)

theorem smul_def : g • f = f.slash (rational g⁻¹) := rfl
theorem inv_smul_def : g⁻¹ • f = f.slash (rational g) := by rw [smul_def, inv_inv]
theorem val_inv_smul : val (g⁻¹ • f) = f.val ∣[(2:ℤ)] rational g := by rw [inv_smul_def, val_slash]
theorem val_inv_sgQ (γ : SG) : val ((sgQ γ)⁻¹ • f) = f.val ∣[(2:ℤ)] γ := by
  rw [val_inv_smul, rational_sgQ, slash_qsl]

instance : DistribMulAction QG Tone where
  one_smul f := val_inj (by rw [smul_def, inv_one, map_one, val_slash, slash_one])
  mul_smul g h f := val_inj (by simp only [smul_def, mul_inv_rev, map_mul, val_slash, slash_mul])
  smul_zero g := val_inj (by rw [smul_def, val_slash, map_zero, zero_slash])
  smul_add g f f' := val_inj (by simp only [smul_def, val_slash, map_add, add_slash])

instance : SMulCommClass QG ℂ Tone :=
  ⟨fun g a f => val_inj <| by
    simp only [smul_def, val_slash, map_smul, rat_smul_slash (rational_pos g⁻¹)]⟩

instance : SMulCommClass ℂ QG Tone := .symm ..

theorem Cusp.move {f : Tone} (hf : f.Cusp) (g : QG) : (g • f).Cusp := hf.slash _

theorem at_iff {Γ : Subgroup SG} : f.At Γ ↔ ∀ γ ∈ Γ, sgQ γ • f = f := by
  unfold At InvAt
  refine forall_congr' fun γ => forall_congr' fun _ => ?_
  rw [← val_inv_sgQ, val_inj.eq_iff, inv_smul_eq_iff, eq_comm]

theorem cusp_iff_lim : f.Cusp ↔ ∀ g : QG, lim (g • f) = 0 := by
  refine ⟨fun h g => zeroAt_iff.mp (h.move g).infty, fun h => cusp_iff.mpr fun γ => ?_⟩
  rw [← val_inv_sgQ]
  exact zeroAt_iff.mpr (h _)

end Tone

@[simp]
theorem rational_scalar (u : ℚˣ) : rational (QG.scalar u) = Zmat u := by
  apply Units.ext; rw [val_Z u.ne_zero, rational_val]; simp

@[simp]
theorem Tone.scalar_smul (u : ℚˣ) (f : Tone) : QG.scalar u • f = f := by
  apply Tone.val_inj
  rw [Tone.smul_def, ← map_inv, Tone.val_slash, rational_scalar, slash_Z u⁻¹.ne_zero]
  simp

section
variable (g : QG) {a b d : ℚ}

theorem tri_pos (h : g.m.c = 0) : 0 < g.m.a * g.m.d := by
  simpa [h] using (show 0 < g.m.a * g.m.d - g.m.b * g.m.c from g.pos)

theorem tri_B (h : g.m.c = 0) : rational g = Bmat g.m.a g.m.b g.m.d := by
  apply Units.ext; rw [rational_val, val_B (tri_pos g h), h]

theorem Tone.lim_tri (h : g.m.c = 0) (f : Tone) :
    lim (g⁻¹ • f) = lim f * g.m.a / g.m.d := by
  rw [inv_smul_def, tri_B g h, lim_slash_B _ (tri_pos g h)]

@[simp] theorem rational_upper (b : ℚ) : rational (QG.upper b) = Umat b := by
  apply Units.ext; rw [rational_val, val_U]; simp

@[simp] theorem rational_diagA (ha : 0 < a) : rational (QG.diagA a ha) = Bmat a 0 1 := by
  apply Units.ext; rw [rational_val, val_B (by simpa)]; simp

@[simp] theorem rational_diagD (hd : 0 < d) : rational (QG.diagD d hd) = Bmat 1 0 d := by
  apply Units.ext; rw [rational_val, val_B (by simpa)]; simp

end

end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Music -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open CongruenceSubgroup ModularForm UpperHalfPlane MatrixGroups
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
open Auto

abbrev Music := Sect Tone

namespace Music
variable {f t : Music}

def Cusp (f : Music) : Prop := ∀ k : GA, (f k).Cusp

namespace Cusp

theorem zero : Cusp 0 := fun _ => Tone.Cusp.zero
theorem add (hf : Cusp f) (ht : Cusp t) : Cusp (f+t) := fun k => (hf k).add (ht k)
theorem sub (hf : Cusp f) (ht : Cusp t) : Cusp (f-t) := fun k => (hf k).sub (ht k)
theorem smul (hf : Cusp f) (c : ℂ) : Cusp (c • f) := fun k => (hf k).smul c
theorem move (hf : Cusp f) (g : GA) : Cusp (g • f) := fun _ => hf _

end Cusp

def cuspSpace : Submodule ℂ Music where
        carrier := {f | Cusp f}
        zero_mem' := Cusp.zero
  /- -/ add_mem' := Cusp.add
        smul_mem' c _ h := Cusp.smul h c

theorem Cusp.sum {ι : Type*} (s : Finset ι) {f : ι → Music} (hf : ∀ i ∈ s, Cusp (f i)) :
    Cusp (∑ i ∈ s, f i) :=
  cuspSpace.sum_mem hf

theorem cusp_iff_lim : Cusp f ↔ ∀ k, Tone.lim (f k) = 0 := by
  refine ⟨fun h k => Tone.zeroAt_iff.mp (h k).infty, fun h k => (Tone.cusp_iff_lim _).mpr ?_⟩
  intro g
  rw [← f.equiv, h]

end Music
end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Sheet -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open CongruenceSubgroup ModularForm UpperHalfPlane MatrixGroups
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
open Auto

namespace Music

def notes : Music →ₗ[ℂ] (ℕ → ℂ) := Tone.notes ∘ₗ Sect.evalL ℂ 1
def note (n : ℕ) := LinearMap.proj n ∘ₗ notes

theorem notes_apply (f : Music) : notes f = (f 1).notes := rfl
theorem note_eq (n : ℕ) (f : Music) : note n f = notes f n := rfl

abbrev Sheet (N : ℕ) (f : Music) : Prop := Fixed (Level.gamma1 N) f
abbrev Flagged (N : ℕ) (f : Music) : Prop := Fixed (Level.gamma0 N) f

variable {f : Music} {N : ℕ}

theorem Flagged.sheet (h : Flagged N f) : Sheet N f := h.mono (Level.gamma1_le_gamma0 N)
theorem Sheet.full (h : Sheet N f) : Fixed (Level.full N) f := h.mono (Level.full_le_gamma1 N)

theorem Sheet.sphere (h : Sheet N f) {q : Nat.Primes} (hq : ¬ q.val ∣ N) : Sph q f :=
  h.sph (Level.gamma1_of_not_dvd hq)

theorem atLevel {L : Level} {Γ : Subgroup SG}
    (h : Fixed L f) (le : ∀ γ ∈ Γ, sgK γ ∈ L.ka) : (f 1).At Γ := by
  rw [Tone.at_iff]
  intro γ hγ
  rw [← f.equiv, irat_sgQ, mul_one, ← one_mul (ig _), ← Sect.shift_apply, h.eq_ig (le γ hγ)]

variable [NeZero N]

theorem Flagged.tone (h : Flagged N f) : (f 1).At (Gamma0 N) :=
  atLevel h (fun γ => (sgK_mem_gamma0 N γ).mpr)

theorem Sheet.tone (h : Sheet N f) : (f 1).At (Gamma1 N) :=
  atLevel h (fun γ => (sgK_mem_gamma1 N γ).mpr)

theorem Sheet.score (h : Sheet N f) : Score (f 1).val (notes f) := Tone.score h.tone

theorem Sheet.note_zero (h : Sheet N f) : note 0 f = Tone.lim (f 1) :=
  Tone.notes_zero h.tone

theorem Sheet.note_zero_cusp (h : Sheet N f) (hc : Cusp f) : note 0 f = 0 :=
  h.note_zero.trans (cusp_iff_lim.mp hc _)

end Music
end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Pitch -/
section
section
noncomputable section


namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto
namespace Music

open OAI.NumberTheory.Transcendence.MixedTate.Modular

open Auto.Hecke

variable {f : Music} {N : ℕ}

theorem Sheet.Z (hf : Sheet N f) (q : Primes) : Sheet N (Zq q • f) := by
  intro _ g hg
  rw [← mul_smul, Subgroup.mem_center_iff.mp (Zq_mem_center q) _, mul_smul, hf _ g hg]

variable [NeZero N]

theorem up_note (hf : Sheet N f) (q : Primes) (n : ℕ) :
    note n (Up q f) = note (q.val*n) f := by
  suffices Score ((Up q f) 1).val (fun n => note (q.val*n) f) from
    congrFun (Tone.plays this) n
  rw [Sect.Up_one q hf, map_sum]
  refine (congrArg (fun g => Score g _) ?_).mpr (hf.score.mean q.prop.pos)
  apply Finset.sum_congr rfl
  intro i _
  rw [Tone.smul_def, Tone.val_slash, map_inv, tri_B _ (by simp [stepA, QG.primeA, QG.diagA])]
  simp [stepA, QG.primeA, QG.diagA]

theorem hec_note (hf : Sheet N f) (q : Primes) (n : ℕ) :
    note n (Hec q f) = note (q.val*n) f +
      if q.val ∣ n then (q : ℂ) * note (n/q.val) (Zq q • f) else 0 := by
  rw [note_eq, notes_apply, Sect.Hec_one q hf, map_add, Pi.add_apply]
  change note n (Up q f) + _ = _
  rw [up_note hf]
  congr 1
  refine congrFun (Tone.plays (a := fun n =>
    if q.val ∣ n then (q : ℂ) * note (n/q.val) (Zq q • f) else 0) ?_) n
  rw [Tone.val_inv_smul, tri_B _ rfl]
  exact (score_v q.prop.pos).mpr (hf.Z q).score

end Music
end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.One -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


lemma Level.FullDet.cover_one {L : Level} (h : L.FullDet) :
    Cover L (fun _ : Unit => 1) :=
  fun g => by
    obtain ⟨x,k,m,e⟩ := h.factor g
    exact ⟨(),x,k,m,by rwa [mul_one]⟩

namespace Sect

variable {X : Type*} [MulAction QG X] {L : Level}


def OneFixed (L : Level) (x : X) : Prop :=
  ∀ γ, sgK γ ∈ L.ka → sgQ γ • x = x

lemma oneFixed_iff_rat (x : X) :
    OneFixed L x ↔ ∀ γ, irat γ ∈ L.ga → γ • x = x := by
  constructor
  · intro h γ m
    obtain ⟨δ,rfl⟩ := Level.exists_sgQ m
    apply h
    rwa [irat_sgQ,Level.ig_mem_ga] at m
  · intro h γ m
    exact h _ (by rwa [irat_sgQ,Level.ig_mem_ga])

lemma oneFixed {s : Sect X} (h : Fixed L s) : OneFixed L (s 1) :=
  (oneFixed_iff_rat _).mpr fun γ m => h.stabilizer _ γ (by simpa)

lemma ext_one (d : L.FullDet) {s t : Sect X}
    (hs : Fixed L s) (ht : Fixed L t) (e : s 1 = t 1) : s = t :=
  d.cover_one.ext hs ht (fun _ => e)

lemma exists_one (d : L.FullDet) {x : X} (h : OneFixed L x) :
    ∃ s : Sect X, Fixed L s ∧ s 1 = x := by
  obtain ⟨s,f,e⟩ := d.cover_one.exists_sect d.toGood (fun _ => x)
    (fun _ _ γ m => (oneFixed_iff_rat _).mp h γ (by simpa using m))
  exact ⟨s,f,e ()⟩

def ofOne (d : L.FullDet) (x : X) (h : OneFixed L x) : Sect X :=
  (exists_one d h).choose

lemma fixed_ofOne (d : L.FullDet) (x : X) (h : OneFixed L x) :
    Fixed L (ofOne d x h) := (exists_one d h).choose_spec.1

@[simp] lemma ofOne_one (d : L.FullDet) (x : X) (h : OneFixed L x) :
    ofOne d x h 1 = x := (exists_one d h).choose_spec.2

lemma fixed_larger (d : L.FullDet) {M : Level} (d' : M.FullDet)
    (m : L ≤ M) {s : Sect X} (h : Fixed L s) :
    Fixed M s ↔ OneFixed M (s 1) := by
  refine ⟨oneFixed, fun t => ?_⟩
  obtain ⟨u,f,e⟩ := exists_one d' t
  rwa [← ext_one d (f.mono m) h e]

end Sect

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Central -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


lemma exists_res_of_primeHat (H : Subgroup UnitHat)
    (N : ℕ) [NeZero N] (m : ∀ q : Primes, (¬ q.val ∣ N) → primeHat q ∈ H)
    (u : (ZMod N)ˣ) : ∃ x ∈ H, UnitHat.res N x = u := by
  have claim (n : ℕ) (hn : n ≠ 0) (c : n.Coprime N) :
      ∃ x ∈ H, (UnitHat.res N x : ZMod N) = n := by
    induction n using Nat.recOnMul with
    | zero => contradiction
    | one => exact ⟨1,H.one_mem,by simp⟩
    | prime n p =>
      have t := p.coprime_iff_not_dvd.mp c
      exact ⟨_,m ⟨n,p⟩ t,primeHat_res t⟩
    | mul a b i j =>
      obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
      obtain ⟨ca,cb⟩ := Nat.coprime_mul_iff_left.mp c
      obtain ⟨x,hx,e⟩ := i ha ca
      obtain ⟨y,hy,f⟩ := j hb cb
      exact ⟨_,H.mul_mem hx hy,by rw [map_mul,Units.val_mul,e,f,Nat.cast_mul]⟩
  let n := (u : ZMod N).val + N
  have hn : n ≠ 0 := by have := NeZero.ne N; unfold n; omega
  have e : (n : ZMod N) = u := by simp [n]
  obtain ⟨x,hx,t⟩ := claim n hn ((ZMod.isUnit_iff_coprime ..).mp (by rw [e]; exact u.isUnit))
  exact ⟨x,hx,Units.ext (t.trans e)⟩

lemma dense_of_primeHat (H : Subgroup UnitHat)
    (m : ∀ᶠ q in cofinite, primeHat q ∈ H) : Dense (H : Set UnitHat) := by
  obtain ⟨B,m⟩ := large_iff.mp m
  intro u
  rw [mem_closure_iff_nhds]
  intro U h
  obtain ⟨N,i,h⟩ := UnitHat.exists_res_mem h
  let M := N * B.factorial
  have : NeZero M := ⟨mul_ne_zero i.out (Nat.factorial_ne_zero B)⟩
  have m' (q : Primes) (n : ¬ q.val ∣ M) : primeHat q ∈ H := by
    apply m q
    by_contra! e
    exact n ((Nat.dvd_factorial q.property.pos e).trans (dvd_mul_left ..))
  obtain ⟨x,hx,e⟩ := exists_res_of_primeHat H M m' (UnitHat.res M u)
  have d : N ∣ M := dvd_mul_right ..
  exact ⟨x,h x (by rw [← UnitHat.cast_res d,e,UnitHat.cast_res]),hx⟩

section

variable {X : Type*} [MulAction GA X] {x : X}

lemma centered_of_rat_integral
    (h : ∀ z, irat (QG.scalar z) • x = x)
    (h' : ∀ u, ig (KA.scalar u) • x = x) : Centered x := by
  intro g m
  obtain ⟨z,_,u,rfl⟩ := GA.factor_center m
  rw [mul_smul,h',h]

lemma primeHat_smul (h : ∀ z, irat (QG.scalar z) • x = x)
    (q : Primes) : ig (KA.scalar (primeHat q)) • x = (Zq q)⁻¹ • x := by
  rw [eq_inv_smul_iff,← mul_smul,Zq,← irat_primeScalar,h]

lemma Centered.Zq_smul (h : Centered x) (q : Primes) : Zq q • x = x :=
  h _ (Zq_mem_center q)

lemma centered_of_Zq [AdSmooth X]
    (h : ∀ z, irat (QG.scalar z) • x = x)
    (m : ∀ᶠ q in cofinite, Zq q • x = x) : Centered x := by
  apply centered_of_rat_integral h
  let H := (MulAction.stabilizer GA x).comap (ig.comp KA.scalar)
  have c : IsClosed (H : Set UnitHat) :=
    (Subgroup.isClosed_of_isOpen _ (AdSmooth.isOpen x)).preimage
      (continuous_ig.comp KA.continuous_scalar)
  have d : Dense (H : Set UnitHat) := by
    apply dense_of_primeHat
    filter_upwards [m] with q e
    change ig (KA.scalar (primeHat q)) • x = x
    rw [primeHat_smul h, inv_smul_eq_iff,e]
  intro u
  exact closure_minimal (Set.Subset.refl _) c (d u)

lemma Fixed.centered [AdSmooth X] {L : Level} (h : Fixed L x) (c : L.Central)
    (rat : ∀ z, irat (QG.scalar z) • x = x) : Centered x :=
  centered_of_rat_integral rat (fun u =>
    h.eq_ig (c.le_ka ((KA.mem_center_iff _).mpr ⟨u,rfl⟩)))

end

lemma Sect.scalar_apply {X : Type*} [MulAction QG X] (s : Sect X)
    (z : ℚˣ) (g : GA) :
    (irat (QG.scalar z) • s) g = QG.scalar z • s g := by
  rw [Sect.shift_apply, Subgroup.mem_center_iff.mp (irat_scalar_center z) g, Sect.equiv]

lemma Sect.scalar_fix {X : Type*} [MulAction QG X] (s : Sect X)
    (h : ∀ z (x : X), QG.scalar z • x = x) (z : ℚˣ) :
    irat (QG.scalar z) • s = s :=
  Sect.ext fun g => by rw [Sect.scalar_apply,h]

lemma Symb.scalar_fix {W : Type*} [AddCommGroup W] (s : Symb W)
    (z : ℚˣ) : irat (QG.scalar z) • s = s := by
  apply Sect.scalar_fix
  intro u v
  exact Paths.ext fun _ _ => by rw [Paths.shift_apply, ← map_inv]; simp only [QG.scalar_smul]

lemma Level.gamma1_plus (N : ℕ) : (gamma1 N).plus = gamma0 N :=
  funext fun _ => flagOne_sup_center ..

lemma fixed_gamma0_iff {X : Type*} [MulAction GA X] [AdSmooth X]
    {x : X} (rat : ∀ z, irat (QG.scalar z) • x = x) (N : ℕ) :
    Fixed (Level.gamma0 N) x ↔ Fixed (Level.gamma1 N) x ∧ Centered x :=
  ⟨fun h => ⟨h.mono (Level.gamma1_le_gamma0 N), h.centered (Level.central_gamma0 N) rat⟩,
   fun h => Level.gamma1_plus N ▸ h.1.plus h.2⟩

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Engrave -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto
namespace Music

open CongruenceSubgroup

theorem scalar (f : Music) (u : ℚˣ) : irat (QG.scalar u) • f = f :=
  Sect.scalar_fix f Tone.scalar_smul u

variable {N : ℕ} {t : Tone}

theorem Flagged.center {f : Music} (h : Flagged N f) : Centered f :=
  ((fixed_gamma0_iff (scalar f) N).mp h).2

theorem Sheet.flag {f : Music} (h : Sheet N f)
    (hz : ∀ᶠ q in cofinite, Zq q • f = f) : Flagged N f :=
  (fixed_gamma0_iff (scalar f) N).mpr ⟨h, centered_of_Zq (scalar f) hz⟩

theorem detectSheet {f} (hf : Sheet N f) (h : f 1 = 0) : f = 0 :=
  Sect.ext_one (Level.fullDet_gamma1 N) hf Fixed.zero h

variable [NeZero N]

theorem liftSheet (h : t.At (Gamma1 N)) : ∃ f, Sheet N f ∧ f 1 = t :=
  Sect.exists_one (Level.fullDet_gamma1 N) fun γ hγ =>
    (t.at_iff).mp h γ ((sgK_mem_gamma1 ..).mp hγ)

theorem liftFlag (h : t.At (Gamma0 N)) : ∃ f, Flagged N f ∧ f 1 = t :=
  Sect.exists_one (Level.fullDet_gamma0 N) fun γ hγ =>
    (t.at_iff).mp h γ ((sgK_mem_gamma0 ..).mp hγ)

end Music
end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Wash -/
section
section
noncomputable section


namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto
namespace Music

variable {f : Music} {N : ℕ} {q : Primes}

theorem cusp_of_lim_K (h : ∀ k : KA, Tone.lim (f (ig k)) = 0) : Cusp f := by
  intro g
  obtain ⟨a,k,rfl⟩ := factor_irat_ig g
  rw [Sect.equiv]
  apply Tone.Cusp.move
  rw [Tone.cusp_iff]
  intro γ
  rw [← Tone.val_inv_sgQ, Tone.zeroAt_iff, ← Sect.equiv, map_inv, irat_sgQ,
    ← map_inv, ← map_mul]
  exact h _

open Hecke

private theorem lim_alpha (q : Primes) (i : ℕ) (t : Tone) :
    Tone.lim (stepA q i • t) = Tone.lim t / q := by
  have h := Tone.lim_tri (stepA q i) (by simp [stepA, QG.primeA, QG.diagA]) (stepA q i • t)
  rw [inv_smul_smul] at h
  simp [stepA, QG.primeA, QG.diagA] at h
  exact (eq_div_iff (Nat.cast_ne_zero.mpr q.prop.ne_zero)).mpr h.symm

private theorem lim_beta (q : Primes) (t : Tone) :
    Tone.lim (QG.primeD q • t) = Tone.lim t * q := by
  have h := Tone.lim_tri (QG.primeD q) rfl (QG.primeD q • t)
  simp [QG.primeD, QG.diagD] at h
  exact ((eq_div_iff (Nat.cast_ne_zero.mpr q.prop.ne_zero)).mp h).symm

theorem wash_full (hf : Fixed (Level.full N) f) (h : q.val ≡ 1 [MOD N]) :
    Cusp (Hec q f - ((q : ℂ)+1) • f) := by
  apply cusp_of_lim_K
  intro k
  rw [Sect.sub_apply, Sect.smul_apply, map_sub, map_smul, smul_eq_mul, Sect.Hec_congr hf h,
    Fintype.sum_option, map_add, map_sum]
  simp only [step, lim_beta, lim_alpha,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.prop.ne_zero)]
  ring

end Music
end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Scale -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto

namespace Music

variable {N : ℕ} {f : Music} {q : Primes}

theorem Sheet.hec (hf : Sheet N f) (hq : ¬ q.val ∣ N) : Sheet N (Hec q f) :=
  Fixed.hec hf (hf.sphere hq)

theorem Flagged.hec (hf : Flagged N f) (hq : ¬ q.val ∣ N) : Flagged N (Hec q f) :=
  Fixed.hec hf (hf.sheet.sphere hq)

variable [NeZero N]

theorem Flagged.pitch (hf : Flagged N f) (q : Primes) (n : ℕ) :
    note n (Hec q f) = note (q.val*n) f +
      if q.val ∣ n then (q : ℂ) * note (n/q.val) f else 0 := by
  rw [hec_note hf.sheet, Flagged.center hf _ (Zq_mem_center _)]

theorem ofRecords {a : ℕ → ℂ} (ha : Records N a) : ∃ f, Sheet N f ∧ notes f = a := by
  obtain ⟨t,h,e⟩ := records_iff.mp ha
  obtain ⟨f,hf,rfl⟩ := liftSheet h
  exact ⟨f,hf,e⟩

end Music
end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Sturm -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic


theorem finite_tests {ι V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (l : ι → (V →ₗ[ℂ] ℂ)) (sep : ∀ v, (∀ i, l i v = 0) → v = 0) :
    ∃ s : Finset ι, ∀ v, (∀ i ∈ s, l i v = 0) → v = 0 := by
  
  classical
  let K (s : Finset ι) : Submodule ℂ V := ⨅ i ∈ s, LinearMap.ker (l i)
  have mem (s) (v) : v ∈ K s ↔ ∀ i ∈ s, l i v = 0 := by simp [K]
  let d (s) := Module.finrank ℂ (K s)
  obtain ⟨s, hs⟩ := Nat.sInf_mem (Set.range_nonempty d)
  refine ⟨s, fun v hv => sep v (fun i => ?_)⟩
  have e : K (insert i s) = K s := by
    apply Submodule.eq_of_le_of_finrank_le
    · intro w hw
      rw [mem] at hw ⊢
      exact fun j hj => hw j (Finset.mem_insert_of_mem hj)
    · change d s ≤ d _
      rw [hs]
      exact Nat.sInf_le (Set.mem_range_self _)
  exact (mem _ v).mp (e.symm ▸ (mem s v).mpr hv) i (Finset.mem_insert_self ..)

open CongruenceSubgroup ModularForm UpperHalfPlane MatrixGroups
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

namespace Tone

def stage (Γ : Subgroup SL(2, ℤ)) : Submodule ℂ Tone where
        carrier := { f | f.At Γ }
        zero_mem' := at_zero
  /- -/ add_mem' := At.add
        smul_mem' c _ h := At.smul h c

theorem finite (Γ : Subgroup SL(2, ℤ)) [(Γ : Subgroup (GL (Fin 2) ℝ)).IsArithmetic] :
    FiniteDimensional ℂ (stage Γ) := by
  let i : stage Γ →ₗ[ℂ] ModularForm Γ 2 :=
    { toFun := fun f => f.val.form f.property
      map_add' := fun _ _ => DFunLike.coe_injective rfl
      map_smul' := fun _ _ => DFunLike.coe_injective rfl }
  have := OAI.NumberTheory.Transcendence.MixedTate.Elliptic.finiteDim_ModularForm Γ 2
  exact FiniteDimensional.of_injective i fun _ _ h =>
    Subtype.ext (val_inj (congrArg DFunLike.coe h))

theorem const {f : Tone} {c : ℂ} (h : ∀ z, f.val z = c) : f = 0 := by
  suffices c = 0 by exact val_inj (by rw [map_zero]; ext; simp [h, this])
  obtain ⟨N,hN,hi⟩ := f.level
  let γ : SL(2, ℤ) := ⟨!![1,0;N,1], by simp [Matrix.det_fin_two]⟩
  have hg : γ ∈ Γ(N) := Gamma_mem.mpr (by simp [γ])
  have he := (slash_action_eq'_iff _ _ γ UpperHalfPlane.I).mp (congrFun (hi γ hg) _)
  rw [h, h, coe_I] at he
  by_contra hc
  rw [eq_comm, mul_eq_right₀ hc] at he
  have him := congrArg Complex.im he
  simp [γ, zpow_ofNat, pow_two, Complex.mul_im, Complex.mul_re] at him
  exact NeZero.ne N him

theorem mute {f : Tone} {N : ℕ} (hi : f.At (Gamma1 N))
    (h : ∀ n, 0 < n → f.notes n = 0) : f = 0 := by
  refine const (c := f.notes 0) fun z => ?_
  rw [← (score hi z).tsum_eq, tsum_eq_single 0]
  · simp
  exact fun n hn => by rw [h n (Nat.pos_of_ne_zero hn), zero_mul]

theorem sturm (N : ℕ) [NeZero N] :
    ∃ B : ℕ, ∀ f : Tone, f.At (Gamma1 N) →
      (∀ n, 0 < n → n ≤ B → f.notes n = 0) → f = 0 := by
  have := finite (Gamma1 N)
  let l (n : ℕ) : stage (Gamma1 N) →ₗ[ℂ] ℂ :=
    (LinearMap.proj (n+1)).comp (notes.comp (stage _).subtype)
  obtain ⟨s,h⟩ := finite_tests l (fun f hf => Subtype.ext
    (mute f.property (by
      rintro (_|n) hn
      · omega
      · exact hf n)))
  refine ⟨s.sup (·+1), fun f hi hf => ?_⟩
  exact congrArg Subtype.val (h ⟨f,hi⟩ fun n hn =>
    hf (n+1) (by omega) (Finset.le_sup (f := (·+1)) hn))

end Tone
end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Baton -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto
namespace Music



structure Crisp (N : ℕ) (q : Primes) : Prop where
  away : ¬ q.val ∣ N
  pitch {f g} : Sheet N f → Sheet N g →
    (∀ n, 0 < n → note n g = note (q.val*n) f +
      if q.val ∣ n then (q : ℂ) * note (n/q.val) f else 0) →
    Hec q f = g ∧ Zq q • f = f

variable {N : ℕ} [NeZero N]

theorem unique {f g} (hf : Sheet N f) (hg : Sheet N g)
    (a : ∀ n, 0 < n → note n f = note n g) : f = g := by
  have hd : Sheet N (f-g) := hf.sub hg
  apply sub_eq_zero.mp
  apply detectSheet hd
  apply Tone.mute hd.tone
  intro n hn
  change note n (f-g) = 0
  rw [map_sub, sub_eq_zero, a n hn]

theorem crisp (N : ℕ) [NeZero N] : ∀ᶠ q in cofinite, Crisp N q := by
  obtain ⟨B,hB⟩ := Tone.sturm N
  filter_upwards [large_not_dvd (NeZero.ne N), large_val B] with q hq hqB
  refine ⟨hq, ?_⟩
  intro f g hf hg h
  have e : Hec q f = g := by
    have hd : Sheet N (Hec q f - g) := (hf.hec hq).sub hg
    apply sub_eq_zero.mp
    apply detectSheet hd
    apply hB _ hd.tone
    intro n hn hB
    have nd : ¬ q.val ∣ n := fun d => hqB.not_ge ((Nat.le_of_dvd hn d).trans hB)
    change note n (Hec q f - g) = 0
    rw [map_sub, sub_eq_zero, hec_note hf, h n hn, ite_eq_right nd, ite_eq_right nd]
  refine ⟨e, unique (hf.Z q) hf ?_⟩
  intro n hn
  have h1 := h (q.val*n) (Nat.mul_pos q.prop.pos hn)
  rw [← e, hec_note hf, ite_eq_left (dvd_mul_right ..), ite_eq_left (dvd_mul_right ..),
    Nat.mul_div_cancel_left _ q.prop.pos] at h1
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr q.prop.ne_zero) (add_left_cancel h1)

end Music
end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Lead -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto
namespace Music

def Riff (A : Atlas) (f : Music) : Prop :=
  ∀ᶠ q in cofinite, Hec q f = (A.trace q : ℂ) • f

structure Lead (A : Atlas) (N : ℕ) (f : Music) : Prop where
  level : Flagged N f
  riff : Riff A f
  min {M g} : 0 < M → M < N → Flagged M g → Riff A g → g = 0

variable {A : Atlas} {N : ℕ} {f g : Music}

namespace Riff

theorem zero : Riff A 0 := Eventually.of_forall fun q => by simp

theorem add (hf : Riff A f) (hg : Riff A g) : Riff A (f+g) := by
  filter_upwards [hf,hg] with q h k
  rw [Hec_add, h, k, smul_add]

theorem sub (hf : Riff A f) (hg : Riff A g) : Riff A (f-g) := by
  filter_upwards [hf,hg] with q h k
  rw [Hec_sub, h, k, smul_sub]

theorem smul (hf : Riff A f) (c : ℂ) : Riff A (c • f) := by
  filter_upwards [hf] with q h
  rw [Hec_smul, h, smul_comm]

theorem move (hf : Riff A f) (g : GA) : Riff A (g • f) := by
  filter_upwards [hf, eventually_sph f, g.eventually_integral] with q h s e
  rw [← s.shift_hec g e, h, smul_comm]

theorem batch (hf : Riff A f) {q : Primes} (b : Batch q) : Riff A (b.act f) := by
  rw [Batch.act_eq]
  exact Finset.sum_induction _ _ (fun _ _ => add) zero (fun i _ => hf.move _)

end Riff

namespace Lead

theorem add (hf : Lead A N f) (hg : Lead A N g) : Lead A N (f+g) :=
  ⟨hf.level.add hg.level, hf.riff.add hg.riff, hf.min⟩

theorem sub (hf : Lead A N f) (hg : Lead A N g) : Lead A N (f-g) :=
  ⟨hf.level.sub hg.level, hf.riff.sub hg.riff, hf.min⟩

theorem smul (hf : Lead A N f) (c : ℂ) : Lead A N (c • f) :=
  ⟨hf.level.smul c, hf.riff.smul c, hf.min⟩

theorem move (hf : Lead A N f) (g : GA) (h : Flagged N (g • f)) : Lead A N (g • f) :=
  ⟨h, hf.riff.move g, hf.min⟩

theorem cusp [NeZero N] (hf : Lead A N f) : Cusp f := by
  obtain ⟨B,hB⟩ := large_iff.mp hf.riff
  obtain ⟨q,hq,l,d⟩ := Nat.exists_prime_gt_modEq_one B (NeZero.ne N)
  have h := hB ⟨q,hq⟩ l
  have c := wash_full (q := ⟨q,hq⟩) hf.level.sheet.full d
  rw [h, ← sub_smul] at c
  exact (cuspSpace.smul_mem_iff (sub_ne_zero.mpr
    (by exact_mod_cast A.trace_excludes ⟨q,hq⟩))).mp c

end Lead

theorem lead (ha : A.WeakMod) : ∃ N, NeZero N ∧ ∃ f, Lead A N f ∧ f ≠ 0 := by
  classical
  have h : ∃ N, NeZero N ∧ ∃ f, Flagged N f ∧ Riff A f ∧ f ≠ 0 := by
    obtain ⟨B,N,hN,F⟩ := ha
    have : NeZero N := ⟨hN.ne'⟩
    obtain ⟨f,hf,e⟩ := ofRecords F
    have hi (n : ℕ) : note n f = A.cut B n := by rw [note_eq, e]
    have h : ∀ᶠ q in cofinite, Hec q f = (A.trace q : ℂ) • f ∧ Zq q • f = f := by
      filter_upwards [large_val B, crisp N, A.often] with q hq c g
      apply c.pitch hf (hf.smul _)
      intro n _
      rw [map_smul, smul_eq_mul, hi, hi, hi]
      rw [A.cut_rec_good q hq g]
      push_cast
      abel
    refine ⟨N, this, f, Sheet.flag hf (h.mono fun _ => And.right), h.mono fun _ => And.left, ?_⟩
    intro he
    simpa [he] using hi 1
  obtain ⟨hp,f,l,r,nz⟩ := Nat.find_spec h
  refine ⟨_, hp, f, ⟨l,r,?_⟩, nz⟩
  intro M g pos lt level riff
  by_contra ne
  exact Nat.find_min h lt ⟨⟨pos.ne'⟩, g, level, riff, ne⟩

end Music
end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Lowering -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


namespace Hecke

variable (q : Primes) (n : ℕ)

lemma lower_mem (i : Fin q.val) : lower q n i ∈ flag q n := by
  rw [mem_flag, lower, GL2.lower_c, residue_eq_zero_iff]
  exact dvd_mul_left ..

lemma inv_lower_mem (k : Kq q) (c : ℤ_[q]) (hc : k.c = c * q.val ^ n)
    (i : Fin q.val) :
    (lower q n i)⁻¹ * k ∈ flag q (n+1) ↔
      PadicInt.toZMod c = i.val * PadicInt.toZMod k.a := by
  have hp : (q.val : ℤ_[q]) ≠ 0 := by exact_mod_cast q.property.ne_zero
  have e : ((lower q n i)⁻¹ * k).c =
      (q.val : ℤ_[q]) ^ n * (c - i.val * k.a) := by
    simp [lower,← GL2.lower_neg,hc]; ring
  rw [mem_flag,e,residue_eq_zero_iff,pow_succ,
    mul_dvd_mul_iff_left (pow_ne_zero _ hp), ← toZMod_eq_zero,
    map_sub,map_mul,map_natCast,sub_eq_zero]

lemma lower_reps (hn : n ≠ 0) :
    Reps (flag q n) (flag q (n+1)) (lower q n) where
  mem := lower_mem q n
  cover k hk := by
    change k ∈ flag q n at hk
    have a := (padic_isUnit _ _).mp (units_of_flag hn hk).1
    rw [mem_flag,residue_eq_zero_iff] at hk
    obtain ⟨c,e⟩ := hk
    let z := PadicInt.toZMod c / PadicInt.toZMod k.a
    refine ⟨⟨z.val,z.val_lt⟩, (inv_lower_mem q n k c (e.trans (mul_comm ..)) _).mpr ?_⟩
    rw [Fin.val_mk,ZMod.natCast_zmod_val,div_mul_cancel₀ _ a]
  unique i j m := by
    rw [inv_lower_mem q n _ j.val rfl] at m
    apply fin_injective q
    simpa [lower] using m.symm

lemma lower_mul_w (i : Fin q.val) :
    kin q (lower q n i) * w q (n+1) =
      w q n * (GL2.upper (-(i.val : ℚ_[q])) * A q) := by
  apply GL2.ext <;> simp [lower,A,pow_succ,mul_comm]

end Hecke

variable {X : Type*} [AddCommGroup X] [DistribMulAction GA X]
    {q : Primes} {n : ℕ} {x : X}

lemma Stable.lower (h : Stable q (flag q (n+1)) x) :
    Stable q (flag q n) (Lower q (n+1) x) := by
  cases n with
  | zero => simpa using h.sph_lower_one
  | succ n =>
    rw [Lower_succ_succ]
    exact (Hecke.lower_reps q _ n.succ_ne_zero).stable h

lemma Stable.lower_succ_succ (h : Stable q (flag q (n+1)) x) :
    Lower q (n+2) x = q.val • x := by
  rw [Lower_succ_succ]
  simp_rw [h _ (Hecke.lower_mem ..)]
  simp

lemma Stable.lower_W (h : Stable q (flag q (n+2)) x) :
    Lower q (n+2) (Wq q (n+2) • x) = Wq q (n+1) • Up q x := by
  rw [Lower_succ_succ, Hecke.Up_lifts (Hecke.lifts_fin q).neg
    (h.mono (flagOne_le_flag ..)), Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Wq,Wq,← hereG_kin,← mul_smul,← mul_smul,
    ← map_mul,← map_mul,Hecke.lower_mul_w,PadicInt.coe_neg,PadicInt.coe_natCast]

lemma New.up_succ_succ (h : New q (n+2) x) : Up q x = 0 := by
  simpa [h.stable.lower_W,smul_eq_zero_iff_eq] using h.right

lemma new_succ_succ_iff (h : Stable q (flag q (n+2)) x) :
    New q (n+2) x ↔ Lower q (n+2) x = 0 ∧ Up q x = 0 :=
  ⟨fun t => ⟨t.left,t.up_succ_succ⟩, fun ⟨l,u⟩ => ⟨h,l,by simp [h.lower_W,u]⟩⟩

lemma stable_center_shift_iff {U : Subgroup (Kq q)} {z : GA}
    (m : z ∈ Subgroup.center GA) :
    Stable q U (z • x) ↔ Stable q U x := by
  unfold Stable
  simp_rw [← mul_smul, Subgroup.mem_center_iff.mp m, mul_smul,
    (MulAction.injective z).eq_iff]

lemma stable_W_iff :
    Stable q (flag q n) (Wq q n • x) ↔ Stable q (flag q n) x :=
  ⟨fun h => (stable_center_shift_iff (Wq_sq_center q n)).mp (by rw [mul_smul]; exact h.W),
   Stable.W⟩

lemma Stable.upper_lower (h : Stable q (flag q (n+2)) x) :
    Stable q (flag q (n+1)) (Up q x) :=
  stable_W_iff.mp (by rw [← h.lower_W]; exact h.W.lower)

lemma Fixed.lower {L : Level} (h : Fixed L x)
    (v : Stable q (flag q (n+1)) x) :
    Fixed (L.set q (flag q n)) (Lower q (n+1) x) :=
  fixed_set_iff.mpr ⟨v.lower, fun l ne => (h l).Lower_away _ ne⟩

lemma Fixed.upper_lower {L : Level} (h : Fixed L x)
    (v : Stable q (flag q (n+2)) x) :
    Fixed (L.set q (flag q (n+1))) (Up q x) :=
  fixed_set_iff.mpr ⟨v.upper_lower, fun l ne => (h l).Up_away ne⟩

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Debut -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto
namespace Music

namespace Lead

variable {A : Atlas} {N : ℕ} {f : Music} {q : Primes} {n : ℕ}

theorem stable (hf : Lead A N f) (he : N.factorization q.val = n) :
    Stable q (flag q n) f := by
  subst n; exact hf.level q

theorem W (hf : Lead A N f) (he : N.factorization q.val = n) :
    Lead A N (Wq q n • f) :=
  hf.move _ (hf.level.W (by rw [Level.gamma0_apply, he]))

theorem W2 (hf : Lead A N f) (q : Primes) (n : ℕ) :
    Wq q n • Wq q n • f = f := by
  rw [← mul_smul]
  exact Flagged.center hf.level _ (Wq_sq_center q n)

variable [NeZero N]

theorem lower (hf : Lead A N f) (he : N.factorization q.val = n) :
    Lower q n f = 0 := by
  cases n with
  | zero => exact Lower_zero_idx q f
  | succ n =>
    have d := (q.prop.dvd_iff_one_le_factorization (NeZero.ne N)).mpr (by omega)
    have hp := Nat.pos_of_ne_zero (NeZero.ne N)
    refine hf.min (Nat.div_pos (Nat.le_of_dvd hp d) q.prop.pos)
      (Nat.div_lt_self hp q.prop.one_lt) ?_ (hf.riff.batch (Hecke.lowerBatch ..))
    intro r
    rw [Level.gamma0_apply, Nat.factorization_div d, Finsupp.tsub_apply,
      q.prop.factorization]
    by_cases eq : r = q
    · subst r; rw [Finsupp.single_eq_same, he, Nat.add_sub_cancel]
      exact Stable.lower (hf.stable he)
    · rw [Finsupp.single_eq_of_ne (fun h => eq (Subtype.ext h)), Nat.sub_zero]
      exact (hf.stable (q := r) rfl).Lower_away _ eq

theorem fresh (hf : Lead A N f) (he : N.factorization q.val = n) :
    New q n f :=
  ⟨hf.stable he, hf.lower he, (hf.W he).lower he⟩

end Lead

end Music
end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Gal.GRep -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North
open scoped Matrix


abbrev Mat (A : Type*) := Matrix (Fin 2) (Fin 2) A

variable {p q : Nat.Primes} {G : Type} [Group G] [TopologicalSpace G]


structure Resid (χ : G →* ℤ_[p]ˣ) where
  rho : G →* Mat (ZMod p)
  continuous : Continuous rho
  det (g : G) : (rho g).det = PadicInt.toZMod (χ g : ℤ_[p])


structure GRep (p : Nat.Primes) where
  rho : GQ →* Mat ℤ_[p]
  continuous : Continuous rho
  det (g : GQ) : (rho g).det = (cycl p g : ℤ_[p])

def locCyc (p q : Nat.Primes) : GLoc q →* ℤ_[p]ˣ :=
  (cycl p).comp (loc q)

abbrev GRes (p : Nat.Primes) := Resid (cycl p)
abbrev LRes (p q : Nat.Primes) := Resid (locCyc p q)

variable {χ : G →* ℤ_[p]ˣ}

theorem Resid.ext {r s : Resid χ} (h : ∀ g, r.rho g = s.rho g) : r = s := by
  have he := DFunLike.ext _ _ h
  cases r; cases s; cases he; rfl

theorem GRep.ext {V W : GRep p} (h : ∀ g, V.rho g = W.rho g) : V = W := by
  have he := DFunLike.ext _ _ h
  cases V; cases W; cases he; rfl

theorem map_mat_trace {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (m : Mat A) :
    f m.trace = (f.mapMatrix m).trace := by
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two, map_add]
  rfl

namespace Resid

variable (r : Resid χ)

def tr (g : G) : ZMod p := (r.rho g).trace

lemma continuous_tr : Continuous r.tr := r.continuous.matrix_trace

lemma tr_mul_comm (g h : G) : r.tr (g * h) = r.tr (h * g) := by
  rw [tr, tr, map_mul, map_mul, Matrix.trace_mul_comm]

lemma tr_conj (g h : G) : r.tr (g * h * g⁻¹) = r.tr h := by
  rw [tr_mul_comm, inv_mul_cancel_left]


def Irred : Prop := Submodule.span (ZMod p) (Set.range r.rho) = ⊤

end Resid

namespace LRes

variable (r : LRes p q)

def Ur : Prop := ∀ g ∈ inertia q, r.rho g = 1

def Tame : Prop := ∀ g ∈ wild q, r.rho g = 1

def ScalarI : Prop := ∀ g ∈ inertia q, ∃ a : ZMod p, r.rho g = a • 1

def ScalarW : Prop := ∀ g ∈ wild q, ∃ a : ZMod p, r.rho g = a • 1

def Mild : Prop := r.ScalarW → r.Tame ∧ r.tr (tau q) ≠ -2

end LRes

namespace GRes

variable (r : GRes p)

def here (q : Nat.Primes) : LRes p q where
  rho := r.rho.comp (loc q)
  continuous := r.continuous.comp (continuous_loc q)
  det _ := r.det _

lemma det_rho (g : GQ) : (r.rho g).det = (cycl₁ p g : ZMod p) :=
  (r.det g).trans (cycl₁_val p g).symm

lemma here_rho (g : GLoc q) : (r.here q).rho g = r.rho (loc q g) := rfl
lemma here_tr (g : GLoc q) : (r.here q).tr g = r.tr (loc q g) := rfl

def trFr (q : Nat.Primes) : ZMod p := r.tr (loc q (frob q))


def Adequate : Prop :=
  Submodule.span (ZMod p) (r.rho '' {g | cycl₁ p g = 1}) = ⊤

theorem Adequate.irred {r : GRes p} (h : r.Adequate) : r.Irred := by
  exact top_unique (h.ge.trans (Submodule.span_mono (Set.image_subset_range _ _)))

abbrev Ur (q : Nat.Primes) : Prop := (r.here q).Ur
abbrev Tame (q : Nat.Primes) : Prop := (r.here q).Tame
abbrev ScalarI (q : Nat.Primes) : Prop := (r.here q).ScalarI
abbrev ScalarW (q : Nat.Primes) : Prop := (r.here q).ScalarW
def Mild : Prop := ∀ q ≠ p, (r.here q).Mild

end GRes

namespace GRep

variable (V : GRep p)

def tr (g : GQ) : ℤ_[p] := (V.rho g).trace

def trFr (q : Nat.Primes) : ℤ_[p] := V.tr (loc q (frob q))

lemma continuous_tr : Continuous V.tr := V.continuous.matrix_trace

lemma tr_mul_comm (g h : GQ) : V.tr (g * h) = V.tr (h * g) := by
  rw [tr, tr, map_mul, map_mul, Matrix.trace_mul_comm]

lemma tr_conj (g h : GQ) : V.tr (g * h * g⁻¹) = V.tr h := by
  rw [tr_mul_comm, inv_mul_cancel_left]

def bar : GRes p where
  rho := PadicInt.toZMod.mapMatrix.toMonoidHom.comp V.rho
  continuous := V.continuous.matrix_map continuous_toZMod
  det g := by rw [← V.det, RingHom.map_det]; rfl

lemma bar_rho (g : GQ) : V.bar.rho g = PadicInt.toZMod.mapMatrix (V.rho g) := rfl

lemma bar_rho_apply (g : GQ) (i j : Fin 2) :
    V.bar.rho g i j = PadicInt.toZMod (V.rho g i j) := rfl

lemma bar_tr (g : GQ) : V.bar.tr g = PadicInt.toZMod (V.tr g) :=
  (map_mat_trace _ _).symm

lemma bar_trFr (q : Nat.Primes) : V.bar.trFr q = PadicInt.toZMod (V.trFr q) := V.bar_tr _

abbrev Irred : Prop := V.bar.Irred
abbrev Adequate : Prop := V.bar.Adequate
abbrev Mild : Prop := V.bar.Mild

def Ur (q : Nat.Primes) : Prop := ∀ g ∈ inertia q, V.rho (loc q g) = 1

def Tame (q : Nat.Primes) : Prop := ∀ g ∈ wild q, V.rho (loc q g) = 1

def FiniteAt (q : Nat.Primes) : Prop :=
  (Set.range fun g : inertia q => V.rho (loc q g)).Finite

def HasInv (q : Nat.Primes) : Prop :=
  ∃ v : Fin 2 → ℤ_[p], v ≠ 0 ∧ ∀ g ∈ inertia q, V.rho (loc q g) *ᵥ v = v

variable {V}

lemma Ur.bar (h : V.Ur q) : V.bar.Ur q := by
  intro g hg
  rw [GRes.here_rho, bar_rho, h g hg, map_one]

lemma Tame.bar (h : V.Tame q) : V.bar.Tame q := by
  intro g hg
  rw [GRes.here_rho, bar_rho, h g hg, map_one]

lemma Ur.tame (h : V.Ur q) : V.Tame q :=
  fun g hg => h g (wild_le_inertia q hg)

lemma Ur.finiteAt (h : V.Ur q) : V.FiniteAt q :=
  (Set.finite_singleton 1).subset (Set.range_subset_iff.mpr fun g =>
    Set.mem_singleton_iff.mpr (h _ g.property))

lemma Ur.hasInv (h : V.Ur q) : V.HasInv q := by
  refine ⟨1, one_ne_zero, fun g hg => ?_⟩
  rw [h g hg, Matrix.one_mulVec]

end GRep

end OAI.NumberTheory.RankCircuits.XL.Gal
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Match -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

open Gal Filter

namespace Atlas
variable (A : Atlas) {p : Nat.Primes}

structure Here (q : Nat.Primes) (V : GRep p) : Prop where
  ur : A.good q ↔ V.Ur q
  good : A.good q → V.trFr q = A.trace q
  inv : V.HasInv q ↔ A.good q ∨ A.trace q ≠ 0
  mult : ¬A.good q → A.trace q ≠ 0 → V.trFr q = (q.val + 1 : ℤ_[p]) * A.trace q

def Everywhere (V : GRep p) : Prop := ∀ q, q ≠ p → A.Here q V

def Pervasive : Prop :=
  ∀ q : Nat.Primes, ∃ p : Nat.Primes, p ≠ q ∧ 2 < p.val ∧
    ∃ V : GRep p, V.Irred ∧ A.Everywhere V

theorem Everywhere.traces {A : Atlas} {V : GRep p} (h : A.Everywhere V) :
    ∀ᶠ q in cofinite, V.trFr q = A.trace q := by
  filter_upwards [A.often, eventually_cofinite_ne p] with q hg hq
  exact (h q hq).good hg

end Atlas
end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Sys.Bell -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology


class Bell : Prop where
  diagnostic {p : Primes} (V : GRep p) (hp : 2 < p.val) (h : V.Irred) :
    Diagnostic p V.trFr
end OAI.NumberTheory.RankCircuits.XL.Sys
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Sys.Euler -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology

variable {p : Primes}


structure Plays (V : GRep p) (x : QL p →ₗ[ℤ_[p]] Symb (Divs p)) : Prop where
  odd : 2 < p.val
  irred : V.Irred
  centered (b) : Centered (x b)
  level : ∃ L : Level, L.Good ∧ ∀ b, Fixed L (x b)
  nonzero : x ≠ 0
  hecke : ∀ᶠ q in cofinite, ∀ b, Hec q (x b) = V.trFr q • x b



structure Clause (V : GRep p) (x : QL p →ₗ[ℤ_[p]] Symb (Divs p)) (q : Primes) : Prop where
  good : (∀ b, Sph q (x b)) →
    V.Ur q ∧ ∀ b, Hec q (x b) = V.trFr q • x b
  one : (∀ b, New q 1 (x b)) →
    ∀ s : ℤˣ, (∀ b, Wq q 1 • x b = -(s : ℤ) • x b) →
      V.HasInv q ∧ V.trFr q = ((s : ℤ) : ℤ_[p]) * ((q : ℕ) + 1)
  higher (n : ℕ) : 2 ≤ n → (∀ b, New q n (x b)) → ¬ V.HasInv q

class Euler : Prop where
  clause {p : Primes} {V : GRep p} {x} (h : Plays V x)
    (q : Primes) (hq : q ≠ p) : Clause V x q
end OAI.NumberTheory.RankCircuits.XL.Sys
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Injective -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


lemma baer_of_divisible {R M : Type*} [Ring R] [IsPrincipalIdealRing R]
    [AddCommGroup M] [Module R M]
    (h : ∀ a : R, a ≠ 0 → ∀ x : M, ∃ y, a • y = x) :
    Module.Baer R M := by
  intro I f
  obtain ⟨a,e⟩ := Submodule.IsPrincipal.principal I
  have ha : a ∈ I := by rw [e]; exact Submodule.mem_span_singleton_self a
  have : ∃ y, a • y = f (⟨a,ha⟩ : I) := by
    rcases eq_or_ne a 0 with rfl|hn
    · exact ⟨0, (smul_zero _).trans (map_zero f).symm⟩
    exact h a hn _
  obtain ⟨y,hy⟩ := this
  refine ⟨LinearMap.toSpanSingleton R M y, fun x hx => ?_⟩
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp (e.le hx)
  rw [LinearMap.toSpanSingleton_apply, smul_assoc, hy, ← map_smul]
  rfl

namespace Divs

variable (p : Primes)

instance : Module.Injective ℤ_[p] (Divs p) :=
  (baer_of_divisible (divisible p)).injective

instance : Module.Injective ℤ (Divs p) :=
  (baer_of_divisible fun (a : ℤ) h (x : Divs p) => by
    simpa only [Int.cast_smul_eq_zsmul] using divisible p (a : ℤ_[p]) (by exact_mod_cast h) x).injective

variable {X Y : Type*} [AddCommGroup X] [Module ℤ_[p] X]
  [AddCommGroup Y] [Module ℤ_[p] Y]

lemma extend (f : X →ₗ[ℤ_[p]] Y) (g : X →ₗ[ℤ_[p]] Divs p)
    (h : ∀ x, f x = 0 → g x = 0) :
    ∃ w : Y →ₗ[ℤ_[p]] Divs p, ∀ x, w (f x) = g x := by
  obtain ⟨w,hw⟩ := Module.Injective.extension_property ℤ_[p] (Divs p)
    (X ⧸ LinearMap.ker f) Y
    ((LinearMap.range f).subtype.comp f.quotKerEquivRange.toLinearMap)
    (Subtype.val_injective.comp f.quotKerEquivRange.injective)
    ((LinearMap.ker f).liftQ g fun x hx => h x hx)
  exact ⟨w, fun x => DFunLike.congr_fun hw ((LinearMap.ker f).mkQ x)⟩

lemma extend_single (x : X) (b : Divs p)
    (h : ∀ a : ℤ_[p], a • x = 0 → a • b = 0) :
    ∃ w : X →ₗ[ℤ_[p]] Divs p, w x = b := by
  obtain ⟨w,hw⟩ := extend p (LinearMap.toSpanSingleton _ _ x)
    (LinearMap.toSpanSingleton _ _ b) h
  exact ⟨w, by simpa [LinearMap.toSpanSingleton_apply] using hw 1⟩

lemma cogenerates (x : X)
    (h : ∀ w : X →ₗ[ℤ_[p]] Divs p, w x = 0) :
    x = 0 := by
  by_contra hx
  have d (a : ℤ_[p]) (h : a • x = 0) : a • coin p 1 = 0 := by
    rw [smul_coin_eq_zero, residue_eq_zero_iff, pow_one, ← padic_not_isUnit]
    intro u
    exact hx (u.smul_eq_zero.mp h)
  obtain ⟨w,hw⟩ := extend_single p x _ d
  exact coin_one_ne_zero p (hw.symm.trans (h w))

lemma mem (M : Submodule ℤ_[p] X) (x : X)
    (h : ∀ w : X →ₗ[ℤ_[p]] Divs p, (∀ y ∈ M, w y = 0) → w x = 0) :
    x ∈ M := by
  rw [← Submodule.Quotient.mk_eq_zero]
  exact cogenerates p _ fun w => h (w.comp M.mkQ) fun y hy => by
    rw [← Submodule.Quotient.mk_eq_zero] at hy
    simp [hy]

lemma surjective (f : X →ₗ[ℤ_[p]] Y)
    (h : ∀ w : Y →ₗ[ℤ_[p]] Divs p, (∀ x, w (f x) = 0) → ∀ y, w y = 0) :
    Function.Surjective f :=
  fun y => mem p (LinearMap.range f) y (fun w hw => h w (fun x => hw _ ⟨x,rfl⟩) y)

end Divs

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Ear -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto
open North

variable (p : Primes)

def tuning : ℤ_[p] →+* ℂ :=
  (beam p).symm.toAlgHom.toRingHom.comp (algebraMap _ _)

@[simp] theorem beam_tuning (a : ℤ_[p]) : beam p (tuning p a) = algebraMap _ _ a :=
  (beam p).apply_symm_apply _

@[simp] theorem unbeam_int (a : ℤ_[p]) : (beam p).symm (algebraMap _ _ a) = tuning p a := rfl

abbrev Ear := QL p →ₗ[ℤ_[p]] Divs p

def listen {p} (l : Ear p) : ℂ →+ Divs p :=
  l.toAddMonoidHom.comp (beam p).toRingEquiv.toAddMonoidHom

theorem listen_tuning {p} (l : Ear p) (a : ℤ_[p]) (z : ℂ) :
    listen l (tuning p a * z) = a • listen l z := by
  change l (beam p _) = _
  rw [map_mul, beam_tuning, ← Algebra.smul_def, map_smul]; rfl

theorem norm_algebra (a : ℤ_[p]) : ‖(algebraMap _ (QL p)) a‖ = ‖a‖ := by
  rw [IsScalarTower.algebraMap_apply _ ℚ_[p] _, norm_algebraMap']; rfl

theorem exists_ear (r : ℕ) : ∃ l : Ear p, l 1 = Divs.coin p r ∧
          ∀ z, ‖z‖ ≤ (p : ℝ)⁻¹ ^ r → l z = 0 := by
        let M : Submodule ℤ_[p] (QL p) := {
          carrier := {z | ‖z‖ ≤ (p : ℝ)⁻¹ ^ r}
          zero_mem' := by rw [Set.mem_ofPred_eq, norm_zero]; positivity
    /- -/ add_mem' := fun hx hy => (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)
          smul_mem' := by
            intro a z h
            rw [Set.mem_ofPred_eq, Algebra.smul_def, norm_mul, norm_algebra]
            exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans h }
        have hu (a : ℤ_[p]) (h : a • M.mkQ 1 = 0) : a • Divs.coin p r = 0 := by
          rw [← map_smul, Algebra.smul_def, mul_one, ← LinearMap.mem_ker, Submodule.ker_mkQ] at h
          change ‖_‖ ≤ _ at h
          rwa [Divs.smul_coin_eq_zero, ← map_zero (residue p r), residue_eq_iff_norm, sub_zero,
            zpow_neg, zpow_natCast, ← inv_pow, ← norm_algebra]
        obtain ⟨l,hl⟩ := Divs.extend_single p _ _ hu
        refine ⟨l ∘ₗ M.mkQ, hl, fun z h => ?_⟩
        have hk : M.mkQ z = 0 := by rw [← LinearMap.mem_ker, Submodule.ker_mkQ]; exact h
        rw [LinearMap.comp_apply, hk, map_zero]

end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Primitive -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open CongruenceSubgroup ModularForm UpperHalfPlane MatrixGroups
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

open Filter Topology
open scoped Manifold

namespace Tone

def Primit (f : Tone) (F : ℍ → ℂ) : Prop :=
  ∀ z : ℍ, HasDerivAt (F ∘ ofComplex) (f.val z) (z : ℂ)

def Based (f : Tone) (F : ℍ → ℂ) : Prop :=
  Primit f F ∧ Tendsto F atImInfty (𝓝 0)

variable {f : Tone}

variable {F F' : ℍ → ℂ}

theorem Primit.const (hf : Primit f F) (hf' : Primit f F') : ∃ a, ∀ z, F z = a + F' z := by
  have d {z} (h : z ∈ upperHalfPlaneSet) : HasDerivAt ((F - F') ∘ ofComplex) 0 z := by
    have d := (hf ⟨z,h⟩).sub (hf' ⟨z,h⟩)
    rw [sub_self] at d
    exact d
  obtain ⟨a, ha⟩ := isOpen_upperHalfPlaneSet.exists_is_const_of_deriv_eq_zero
    (convex_halfSpace_im_gt 0).isPreconnected
    (fun z hz => (d hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (d hz).deriv)
  refine ⟨a, fun z => sub_eq_iff_eq_add.mp ?_⟩
  simpa only [Function.comp_apply, ofComplex_apply, Pi.sub_apply] using ha z z.im_pos

theorem Based.unique (hf : Based f F) (hf' : Based f F') : F = F' := by
  obtain ⟨a, ha⟩ := hf.1.const hf'.1
  have h := tendsto_nhds_unique (hf.2.congr ha) (hf'.2.const_add a)
  rw [add_zero] at h
  funext z; rw [ha, ← h, zero_add]

open Function

theorem Cusp.based (hf : f.Cusp) : ∃ F, Based f F := by
  obtain ⟨h, hh, hp⟩ : ∃ h : ℝ, 0 < h ∧ Periodic (f.val ∘ ofComplex) (h : ℂ) := by
    obtain ⟨N,hN,hi⟩ := f.level
    refine ⟨N, Nat.cast_pos.mpr (NeZero.pos N),
      SlashInvariantFormClass.periodic_comp_ofComplex (f.form hi) ?_⟩
    rw [strictPeriods_Gamma]; exact AddSubgroup.mem_zmultiples _
  have d := differentiableOn_cuspFunction_ball hh hp f.tuned.holo hf.infty.isBoundedAtImInfty
  obtain ⟨g, hg0, hg⟩ := ((Complex.differentiableOn_dslope (Metric.ball_mem_nhds _ zero_lt_one)).mpr
    d).isExactOn_ball.with_val_at 0 0
  let c : ℂ := 2 * Real.pi * Complex.I / h
  have hc : c ≠ 0 := by unfold c; simp [hh.ne', Real.pi_ne_zero]
  refine ⟨fun z => g (Periodic.qParam h z) / c, ?_, ?_⟩
  · intro z
    have hm : Periodic.qParam h z ∈ Metric.ball (0 : ℂ) 1 := by
      simpa using Periodic.norm_qParam_lt_one hh z.im_pos
    have q' : HasDerivAt (Periodic.qParam h) (Periodic.qParam h z * c) z := by
      simpa only [Periodic.qParam, mul_one] using!
        (((hasDerivAt_id' (z : ℂ)).const_mul (2 * Real.pi * Complex.I)).div_const (h:ℂ)).cexp
    have hz := ((hg _ hm).comp (z : ℂ) q').div_const c
    have hq : Periodic.qParam h z ≠ 0 := Complex.exp_ne_zero _
    rw [dslope_of_ne _ hq, slope_def_field, hf.infty.cuspFunction_apply_zero hh,
      eq_cuspFunction z hh.ne' hp, sub_zero, sub_zero, ← mul_assoc, div_mul_cancel₀ _ hq,
      mul_div_cancel_right₀ _ hc] at hz
    refine hz.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    simp only [comp_apply, ofComplex_apply_of_im_pos hw]
  · have hlim := ((hg 0 (by simp)).continuousAt.tendsto.comp
      (qParam_tendsto_atImInfty hh)).div_const c
    rw [hg0, zero_div] at hlim
    exact hlim

open scoped Classical in
def prim (f : Tone) : ℍ → ℂ := if h : f.Cusp then h.based.choose else 0

namespace Cusp

theorem prim_spec (hf : f.Cusp) : Based f f.prim := by
  rw [prim, dite_eq_left hf]; exact hf.based.choose_spec

theorem prim_add {g : Tone} (hf : f.Cusp) (hg : g.Cusp) :
    (f+g).prim = f.prim + g.prim :=
  (hf.add hg).prim_spec.unique ⟨fun z => (hf.prim_spec.1 z).add (hg.prim_spec.1 z),
    by simpa only [add_zero] using! hf.prim_spec.2.add hg.prim_spec.2⟩

theorem prim_smul (hf : f.Cusp) (c : ℂ) :
    (c • f).prim = c • f.prim :=
  (hf.smul c).prim_spec.unique ⟨fun z => (hf.prim_spec.1 z).const_mul c,
    by simpa only [smul_zero] using! hf.prim_spec.2.const_smul c⟩

end Cusp
end Tone
end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Period -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open CongruenceSubgroup ModularForm UpperHalfPlane MatrixGroups
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
open Auto

open Filter Topology
open scoped Manifold OnePoint

namespace Tone
variable {f : Tone}

private theorem comp_deriv_aux {ψ φ : ℂ → ℂ} {ψ' φ' x : ℂ}
    (hφ : HasDerivAt φ φ' x) (hψ : HasDerivAt ψ ψ' (φ x)) :
    HasDerivAt (ψ ∘ φ) (ψ' * φ') x :=
  hψ.comp x hφ

theorem Primit.pull {F : ℍ → ℂ} (h : Primit f F) (g : QG) :
    Primit (g⁻¹ • f) (fun z => F (arch g • z)) := by
  intro z
  have hpos : 0 < (arch g).val.det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]; exact arch_pos g
  have inner : HasDerivAt (fun w : ℂ => ((arch g • ofComplex w : ℍ) : ℂ))
      (((arch g).val.det : ℂ) / denom (arch g) z ^ 2) (z : ℂ) :=
    (hasStrictDerivAt_smul (g := arch g) hpos z).hasDerivAt
  have h1 : HasDerivAt (F ∘ ofComplex) (f.val (arch g • z))
      ((arch g • ofComplex (z : ℂ) : ℍ) : ℂ) := by
    rw [ofComplex_apply]; exact h (arch g • z)
  have d := comp_deriv_aux inner h1
  have hfun : (F ∘ ofComplex) ∘ (fun w : ℂ => ((arch g • ofComplex w : ℍ) : ℂ)) =
      (fun w : ℍ => F (arch g • w)) ∘ ofComplex := by
    funext w; exact congrArg F (ofComplex_apply (arch g • ofComplex w))
  rw [hfun] at d
  refine d.congr_deriv ?_
  have hdet : ((arch g).val.det : ℂ) = ((rational g).det.val : ℂ) := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, arch_apply, toReal_det, Complex.ofReal_ratCast]
  rw [val_inv_smul, rat_slash_apply (rational_pos g), ← arch_apply, hdet]
  rw [show (2:ℤ)-1 = 1 by rfl, zpow_one, zpow_neg, zpow_ofNat]
  ring

def mark (f : Tone) (g : QG) :=
  f.prim (arch g • UpperHalfPlane.I) - (g⁻¹ • f).prim UpperHalfPlane.I

def edge (f : Tone) (x : P) : ℂ :=
  mark f (sgQ (exists_sgQ_infty x).choose)

namespace Cusp

theorem mark_shift (hf : f.Cusp) (g : QG) (z : ℍ) :
    f.prim (arch g • z) = mark f g + (g⁻¹ • f).prim z := by
  obtain ⟨a,ha⟩ := (hf.prim_spec.1.pull g).const (hf.move _).prim_spec.1
  rw [ha, mark, ha, add_sub_cancel_right]

theorem mark_mul (hf : f.Cusp) (g h : QG) :
    mark f (g * h) = mark f g + mark (g⁻¹ • f) h := by
  rw [mark, map_mul, mul_smul, hf.mark_shift, (hf.move _).mark_shift, mul_inv_rev, mul_smul,
    ← add_assoc, add_sub_cancel_right]

theorem mark_infty (hf : f.Cusp) {g : QG} (h : g • (∞ : P) = ∞) : mark f g = 0 := by
  have hc : (arch g).val 1 0 = 0 := by
    rw [arch_apply, toReal_apply, rational_val]; simp [(g.smul_infty_eq).mp h]
  have h0 := hf.prim_spec.2.comp (tendsto_smul_atImInfty hc)
  have h1 := ((hf.move g⁻¹).prim_spec.2.const_add (mark f g))
  rw [add_zero] at h1
  exact tendsto_nhds_unique h1 (h0.congr (hf.mark_shift g))

theorem edge_mark (hf : f.Cusp) (g : QG) : edge f (g • ∞) = mark f g := by
  generalize hx : g • (∞ : P) = x
  let h := sgQ (exists_sgQ_infty x).choose
  change mark f h = _
  have k : (g⁻¹ * h) • (∞ : P) = ∞ := by
    rw [mul_smul, inv_smul_eq_iff, hx]
    exact (exists_sgQ_infty x).choose_spec
  rw [← mul_inv_cancel_left g h, hf.mark_mul, (hf.move _).mark_infty k, add_zero]

theorem edge_infty (hf : f.Cusp) : edge f ∞ = 0 := by
  rw [← one_smul QG (∞ : P), hf.edge_mark, hf.mark_infty (one_smul ..)]

theorem edge_move (hf : f.Cusp) (g : QG) (x : P) :
    edge f (g • x) = edge f (g • ∞) + edge (g⁻¹ • f) x := by
  obtain ⟨γ, rfl⟩ := exists_sgQ_infty x
  rw [← mul_smul, hf.edge_mark, hf.edge_mark, (hf.move _).edge_mark, hf.mark_mul]

theorem edge_add {t : Tone} (hf : f.Cusp) (ht : t.Cusp) : edge (f+t) = edge f + edge t := by
  ext x
  simp only [Pi.add_apply, edge, mark, smul_add,
    hf.prim_add ht, (hf.move _).prim_add (ht.move _)]
  abel

theorem edge_smul (hf : f.Cusp) (c : ℂ) : edge (c • f) = c • edge f := by
  ext x
  simp only [Pi.smul_apply, edge, mark, smul_comm _ c f, hf.prim_smul, (hf.move _).prim_smul,
    smul_sub]

theorem eq_zero (hf : f.Cusp) (he : edge f = 0) : f = 0 := by
  obtain ⟨N,hN,hi⟩ := f.level
  have hs (γ : SG) :
      f.prim ∣[(0:ℤ)] γ = ((sgQ γ)⁻¹ • f).prim := by
    rw [← slash_qsl, ← rational_sgQ]
    ext z
    rw [rat_slash_apply (rational_pos _), ← arch_apply, hf.mark_shift,
      ← hf.edge_mark, he, rational_sgQ, qsl_det]
    simp
  have hinv : InvAt 0 Γ(N) f.prim := by
    intro γ hγ
    have e : (sgQ γ)⁻¹ • f = f := inv_smul_eq_iff.mpr (((f.at_iff).mp hi) γ hγ).symm
    rw [hs, e]
  have hmd : MDiff f.prim := fun z => mdifferentiableAt_iff.mpr <|
    (hf.prim_spec.1 z).differentiableAt
  have hb : Bounded 0 f.prim := by
    intro γ
    rw [hs]
    exact IsZeroAtImInfty.isBoundedAtImInfty (hf.move _).prim_spec.2
  obtain ⟨c,hc⟩ := (bundle hinv hmd hb).eq_const_of_weight_zero
  change f.prim = Function.const ℍ c at hc
  apply val_inj
  rw [map_zero]
  funext z
  have d := hf.prim_spec.1 z
  rw [hc] at d
  exact d.unique (hasDerivAt_const _ c)

end Cusp

theorem exists_etudes : ∃ L : Tone →ₗ[ℂ] (P → ℂ), ∀ f : Tone, f.Cusp → L f = edge f := by
  let l : cuspSpace →ₗ[ℂ] (P → ℂ) := {
    toFun := fun f => edge f
    map_add' := fun x y => Cusp.edge_add x.2 y.2
    map_smul' := fun a x => Cusp.edge_smul x.2 a }
  obtain ⟨L,h⟩ := l.exists_extend
  exact ⟨L, fun f hf => DFunLike.congr_fun h ⟨f,hf⟩⟩


def etudes : Tone →ₗ[ℂ] (P → ℂ) := exists_etudes.choose

theorem Cusp.etudes_eq (hf : f.Cusp) : etudes f = edge f := exists_etudes.choose_spec f hf

end Tone
end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Integral -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open CongruenceSubgroup ModularForm UpperHalfPlane MatrixGroups
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
open Auto

namespace Tone

def bars : Tone →ₗ[ℂ] Paths ℂ where
  toFun f := Paths.of (etudes f)
  map_add' f g := by apply Paths.ext; intro _ _; simp; abel
  map_smul' c f := by apply Paths.ext; intro _ _; simp [mul_sub]

theorem bars_apply (f : Tone) (x y : P) : bars f x y = etudes f y - etudes f x := rfl

theorem Cusp.bars_move {f : Tone} (hf : f.Cusp) (g : QG) :
    bars (g • f) = g • bars f := by
  apply Paths.ext; intro x y
  rw [Paths.shift_apply, bars_apply, bars_apply, hf.etudes_eq, (hf.move g).etudes_eq,
    hf.edge_move, hf.edge_move _ x, inv_inv, add_sub_add_left_eq_sub]

open scoped OnePoint in
theorem Cusp.bars_detect {f : Tone} (hf : f.Cusp) (h : bars f = 0) : f = 0 := by
  apply hf.eq_zero; funext x
  simpa [bars_apply, hf.etudes_eq, hf.edge_infty] using congrFun (DFunLike.congr_fun h ∞) x

end Tone

namespace Music

theorem exists_periods : ∃ l : Music →ₗ[ℂ] Symb ℂ, ∀ f : Music, Cusp f →
    ∀ k, l f k = Tone.bars (f k) := by
  let l : cuspSpace →ₗ[ℂ] Symb ℂ := {
    toFun f := {
      toFun k := Tone.bars ((f:Music) k)
      equivariance g k := by
        rw [Sect.equiv, Tone.Cusp.bars_move (f.2 k)]
      smooth := (f:Music).smooth.mono fun _ h k => congrArg Tone.bars (h k)
    }
    map_add' f g := Sect.ext fun _ => map_add Tone.bars _ _
    map_smul' c f := Sect.ext fun _ => map_smul Tone.bars _ _ }
  obtain ⟨l',h⟩ := l.exists_extend
  exact ⟨l', fun f hf k => DFunLike.congr_fun (DFunLike.congr_fun h ⟨f,hf⟩) k⟩


def periods : Music →ₗ[ℂ] Symb ℂ := exists_periods.choose

namespace Cusp
variable {f : Music}

theorem periods_apply (hf : Cusp f) (k) : periods f k = Tone.bars (f k) :=
  exists_periods.choose_spec f hf k

theorem periods_move (hf : Cusp f) (k : GA) : periods (k • f) = k • periods f :=
  Sect.ext fun g => by rw [(hf.move k).periods_apply, Sect.shift_apply, Sect.shift_apply, hf.periods_apply]

theorem periods_detect (hf : Cusp f) (h : periods f = 0) : f = 0 :=
  Sect.ext fun k => (hf k).bars_detect (by rw [← hf.periods_apply, h]; rfl)

end Cusp
end Music
end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Echo -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto
open North

namespace Music
variable {p q : Primes} {f : Music} (l : Ear p)

def echo : Music →+ Symb (Divs p) :=
  (Symb.push (listen l)).comp periods.toAddMonoidHom

theorem echo_tuning (a : ℤ_[p]) (f : Music) :
    echo l (tuning p a • f) = a • echo l f := by
  simp only [echo, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, map_smul]
  apply Sect.ext; intro _; apply Paths.ext; intro _ _
  simp [listen_tuning]

namespace Cusp

theorem batch (hf : Cusp f) (b : Batch q) : Cusp (b.act f) := by
  rw [Batch.act_eq]; exact Cusp.sum _ fun _ _ => hf.move _

theorem hec (hf : Cusp f) (q : Primes) : Cusp (Hec q f) := hf.batch _

theorem echo_move (hf : Cusp f) (g : GA) : echo l (g • f) = g • echo l f := by
  simp [echo, hf.periods_move, Symb.push_shift]

theorem echo_batch (hf : Cusp f) (b : Batch q) : echo l (b.act f) = b.act (echo l f) := by
  simp only [Batch.act_eq, map_sum, echo_move l hf]

theorem echo_hec (hf : Cusp f) (q : Primes) : echo l (Hec q f) = Hec q (echo l f) :=
  echo_batch l hf _

theorem echo_center (hf : Cusp f) (c : Centered f) : Centered (echo l f) := by
  intro g hg
  rw [← echo_move l hf, c _ hg]

theorem echo_stable (hf : Cusp f) {U} (h : Stable q U f) : Stable q U (echo l f) := by
  intro g hg
  rw [← echo_move l hf, h _ hg]

theorem echo_fixed (hf : Cusp f) {L : Level} (h : Fixed L f) : Fixed L (echo l f) :=
  fun _ => hf.echo_stable l (h _)

theorem echo_new (hf : Cusp f) {n : ℕ} (h : New q n f) : New q n (echo l f) := by
  refine ⟨hf.echo_stable l h.stable, ?_, ?_⟩
  · unfold Lower
    rw [← hf.echo_batch, show (Hecke.lowerBatch q n).act f = 0 from h.left, map_zero]
  · unfold Lower
    rw [← hf.echo_move, ← (hf.move _).echo_batch,
      show (Hecke.lowerBatch q n).act (Wq q n • f) = 0 from h.right, map_zero]

end Cusp

end Music
end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Live -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto
namespace Music

open North

variable (p : Primes) {q : Primes} {f : Music}

def rightEar : Ear p := (exists_ear p 1).choose

theorem rightEar_ne : listen (rightEar p) 1 ≠ 0 := by
  change rightEar p (beam p 1) ≠ 0
  rw [map_one, rightEar, (exists_ear p 1).choose_spec.1]
  exact Divs.coin_one_ne_zero p

def live : Music →+ (QL p →ₗ[ℤ_[p]] Symb (Divs p)) where
  toFun f := {
    toFun a := echo (rightEar p) ((beam p).symm a • f)
    map_add' a b := by rw [map_add, add_smul, map_add]
    map_smul' r a := by
      rw [Algebra.smul_def, map_mul, mul_smul, unbeam_int, echo_tuning]; rfl }
  map_zero' := LinearMap.ext fun a => by simp
  map_add' f g := LinearMap.ext fun a => by simp [smul_add]

theorem live_apply (f : Music) (a : QL p) :
    live p f a = echo (rightEar p) ((beam p).symm a • f) := rfl

namespace Cusp

theorem live_detect (hf : Cusp f) (h : live p f = 0) : f = 0 := by
  apply hf.periods_detect
  apply Sect.ext; intro k; apply Paths.ext; intro x y
  change periods f k x y = 0
  by_contra ne
  apply rightEar_ne p
  have e := congrArg (fun s : Symb (Divs p) => s k x y)
    (LinearMap.congr_fun h (beam p (periods f k x y)⁻¹))
  simpa [live_apply, echo, ne] using e

variable {p}

theorem live_move (hf : Cusp f) (g : GA) (a : QL p) :
    live p (g • f) a = g • live p f a := by
  rw [live_apply, live_apply, ← smul_comm g, (hf.smul _).echo_move]

theorem live_hec (hf : Cusp f) (q : Primes) (a : QL p) :
    live p (Hec q f) a = Hec q (live p f a) := by
  rw [live_apply, live_apply, ← Hec_smul, (hf.smul _).echo_hec]

theorem live_center (hf : Cusp f) (h : Centered f) (a : QL p) : Centered (live p f a) :=
  (hf.smul _).echo_center _ (h.smul _)

theorem live_fixed (hf : Cusp f) {L : Level} (h : Fixed L f) (a : QL p) :
    Fixed L (live p f a) :=
  (hf.smul _).echo_fixed _ (h.smul _)

theorem live_new (hf : Cusp f) {n : ℕ} (h : New q n f) (a : QL p) : New q n (live p f a) :=
  (hf.smul _).echo_new _ (h.smul _)

end Cusp

theorem live_int (n : ℤ) (f : Music) (a : QL p) :
    live p ((n : ℂ) • f) a = n • live p f a := by
  rw [Int.cast_smul_eq_zsmul, map_zsmul, LinearMap.smul_apply]

end Music
end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Rules -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto
namespace Music

open Sys

namespace Lead

variable {A : Atlas} {N : ℕ} [NeZero N] {f : Music} {q : Primes}

private theorem clause [Euler] (hf : Lead A N f) (ne : f ≠ 0) (hA : A.Pervasive) (q : Primes) :
    ∃ p, ∃ V : Gal.GRep p, A.Here q V ∧ Clause V (live p f) q := by
  obtain ⟨p,hq,o,V,irr,e⟩ := hA q
  refine ⟨p,V,e q hq.symm, Euler.clause ?_ q hq.symm⟩
  refine ⟨o, irr, hf.cusp.live_center (Flagged.center hf.level),
    ⟨_, Level.good_gamma0 N, hf.cusp.live_fixed hf.level⟩,
    fun h => ne (hf.cusp.live_detect p h), ?_⟩
  filter_upwards [hf.riff,e.traces] with l t a b
  rw [← hf.cusp.live_hec, t, live_int, a, Int.cast_smul_eq_zsmul]

variable [Euler]

theorem unram (hf : Lead A N f) (ne : f ≠ 0) (hA : A.Pervasive)
    (he : N.factorization q.val = 0) :
    A.good q ∧ Hec q f = (A.trace q : ℂ) • f := by
  obtain ⟨p,V,r,c⟩ := hf.clause ne hA q
  obtain ⟨u,e⟩ := c.good fun b => (new_zero_iff ..).mp (hf.cusp.live_new (hf.fresh he) b)
  have g := r.ur.mpr u
  refine ⟨g, sub_eq_zero.mp (((hf.cusp.hec q).sub (hf.cusp.smul _)).live_detect p ?_)⟩
  rw [map_sub, sub_eq_zero]
  apply LinearMap.ext
  intro b
  rw [hf.cusp.live_hec, e, r.good g, live_int, Int.cast_smul_eq_zsmul]

theorem sign (hf : Lead A N f) (ne : f ≠ 0) (hA : A.Pervasive)
    (he : N.factorization q.val = 1) (s : ℤˣ)
    (hw : Wq q 1 • f = ((-(s : ℤ) : ℤ) : ℂ) • f) :
    ¬ A.good q ∧ A.trace q = s := by
  obtain ⟨p,V,r,c⟩ := hf.clause ne hA q
  obtain ⟨u,e⟩ := c.one (hf.cusp.live_new (hf.fresh he)) s
    (fun b => by rw [← hf.cusp.live_move, hw, live_int])
  have ql : 2 ≤ (q : ℤ) := by exact_mod_cast q.prop.two_le
  have ng : ¬ A.good q := by
    intro g
    have e' : A.trace q = s * (q + (1:ℤ)) := by
      rw [r.good g] at e
      exact_mod_cast e
    have h := A.hasse q
    rw [e', mul_pow, ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one] at h
    nlinarith
  rw [r.mult ng ((r.inv.mp u).resolve_left ng), mul_comm] at e
  have e' : A.trace q * (q + (1:ℤ)) = s * (q + (1:ℤ)) := by exact_mod_cast e
  exact ⟨ng, mul_right_cancel₀ (by omega) e'⟩

theorem mult (hf : Lead A N f) (ne : f ≠ 0) (hA : A.Pervasive)
    (he : N.factorization q.val = 1) :
    ¬ A.good q ∧ A.trace q ≠ 0 ∧ Up q f = (A.trace q : ℂ) • f := by
  rw [(hf.fresh he).up_one]
  by_cases e : Wq q 1 • f = -f
  · obtain ⟨g,t⟩ := hf.sign ne hA he 1 (by simp [e])
    simp [g,t,e]
  by_cases d : Wq q 1 • f = f
  · obtain ⟨g,t⟩ := hf.sign ne hA he (-1) (by simp [d])
    simp [g,t,d]
  obtain ⟨_,t⟩ := ((hf.W he).add hf).sign
    (mt eq_neg_of_add_eq_zero_left e) hA he (-1) (by simp [smul_add, hf.W2, add_comm])
  obtain ⟨_,t'⟩ := ((hf.W he).sub hf).sign
    (sub_ne_zero.mpr d) hA he 1 (by simp [smul_sub, hf.W2]; abel)
  rw [t] at t'
  norm_num at t'

theorem ram (hf : Lead A N f) (ne : f ≠ 0) (hA : A.Pervasive)
    (he : N.factorization q.val ≠ 0) :
    ¬ A.good q ∧ (A.trace q ≠ 0 ↔ N.factorization q.val = 1) ∧
      Up q f = (A.trace q : ℂ) • f := by
  by_cases e : N.factorization q.val = 1
  · simpa [e] using hf.mult ne hA e
  have hn : 2 ≤ N.factorization q.val := by omega
  obtain ⟨p,V,r,c⟩ := hf.clause ne hA q
  have h := c.higher _ hn (hf.cusp.live_new (hf.fresh rfl))
  rw [r.inv, not_or, not_not] at h
  obtain ⟨j, hj⟩ : ∃ j, N.factorization q.val = j + 2 := ⟨_ - 2, (Nat.sub_add_cancel hn).symm⟩
  simp [h.1, h.2, e, (hf.fresh hj).up_succ_succ]

end Lead

end Music
end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Concert -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

class Concert : Prop where
  upgrade {A : Atlas} : A.Pervasive → A.WeakMod → A.Strong

end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Mirror -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto
namespace Music

open OAI.NumberTheory.Transcendence.MixedTate.Modular

variable (N : ℕ) [NeZero N]

def mirror : QG := QG.of 0 (-1) N 0 (by simpa using Nat.pos_of_ne_zero (NeZero.ne N))

theorem mirror_mat : rational (mirror N) = W N := by
  apply Units.ext
  rw [rational_val, val_W (Nat.pos_of_ne_zero (NeZero.ne N))]; rfl

theorem mirror_twice (f : Music) : irat (mirror N) • irat (mirror N) • f = f := by
  have h : mirror N * mirror N = QG.scalar (Units.mk0 (-N : ℚ) (by simp [NeZero.ne N])) := by
    apply QG.ext; apply GL2.ext <;> simp [mirror]
  rw [← mul_smul, ← map_mul, h, scalar]

theorem mirror_eval (f : Music) :
    ((irat (mirror N) • f) 1).val = fricke N (f 1).val := by
  have h : irat (mirror N) • f = irat ((mirror N)⁻¹) • f := by
    rw [map_inv, eq_inv_smul_iff, mirror_twice]
  rw [h]
  change (f (1 * _)).val = _
  rw [one_mul, ← mul_one (irat _), Sect.equiv, Tone.val_inv_smul, mirror_mat]; rfl

theorem unit_N (q : Primes) :
    ∃ u : ℤ_[q]ˣ, (N : ℤ_[q]) = u * q ^ N.factorization q.val := by
  have hv : (N : ℤ_[q]).valuation = N.factorization q.val := by
    rw [← Int.natCast_inj]
    rw [← PadicInt.valuation_coe, PadicInt.coe_natCast, Padic.valuation_natCast,
      Nat.factorization_def _ q.prop]
  rw [← hv]
  exact ⟨_, PadicInt.unitCoeff_spec (by simp [NeZero.ne N])⟩

theorem mirror_local (q : Primes) : ∃ k ∈ Level.gamma0 N q,
    qrat q (mirror N) = Auto.Hecke.w q (N.factorization q.val) * kin q k := by
  obtain ⟨u,h⟩ := unit_N N q
  have v := congrArg (fun z : ℤ_[q] => (z : ℚ_[q])) h
  simp at v
  rw [Level.gamma0_apply]
  refine ⟨GL2.diagA (-u) * GL2.diagD (-1),
    mul_mem (diagA_mem_flag ..) (diagD_mem_flag ..), ?_⟩
  apply GL2.ext <;> simp [mirror]
  rw [v, mul_comm]

theorem Flagged.mirror {N : ℕ} [NeZero N] {f} (h : Flagged N f) :
    Flagged N (irat (mirror N) • f) := by
  intro q
  apply (h q).shift
  obtain ⟨k,hk,e⟩ := mirror_local N q
  intro g hg
  obtain ⟨g',hg',e'⟩ := Auto.Hecke.conjugate_w_exists q _ _ hg
  exact ⟨k⁻¹ * g' * k, mul_mem (mul_mem (inv_mem hk) hg') hk, by
    rw [evG_irat, e, map_mul, map_mul, map_inv]
    rw [← inv_mul_eq_iff_eq_mul.mpr e']; group⟩

end Music
end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Finale -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto
namespace Music

namespace Lead

variable [Sys.Euler] {A : Atlas} {N : ℕ} [NeZero N]
  {f : Music} (hf : Lead A N f) (ne : f ≠ 0) (hA : A.Pervasive)

include hf ne hA

theorem good (q) : A.good q ↔ N.factorization q.val = 0 :=
  ⟨fun g => by_contra fun e => (hf.ram ne hA e).1 g, fun e => (hf.unram ne hA e).1⟩

theorem recur (q : Primes) (n : ℕ) :
    note (q.val*n) f = A.trace q • note n f -
      if q.val ∣ n then A.det q • note (n/q.val) f else 0 := by
  by_cases e : N.factorization q.val = 0
  · obtain ⟨g,h⟩ := hf.unram ne hA e
    rw [eq_sub_iff_add_eq, Atlas.det, ite_eq_left g]
    have h' := congrArg (note n) h
    rw [hf.level.pitch] at h'
    simpa using h'
  · obtain ⟨ng,_,h⟩ := hf.ram ne hA e
    simp [Atlas.det, ng, ← up_note hf.level.sheet, h]

theorem melody (n : ℕ) : note n f = A.coeff n * note 1 f := by
  rcases Nat.eq_zero_or_pos n with h|h
  · rw [h, hf.level.sheet.note_zero_cusp hf.cusp]; simp
  · simpa using A.hear (fun n => note n f) (fun q _ n _ _ => hf.recur ne hA q n) h (rough_all n)

theorem first : note 1 f ≠ 0 := by
  intro h
  apply ne
  exact unique hf.level.sheet Fixed.zero fun n _ => by rw [hf.melody ne hA n, h, mul_zero, map_zero]

private theorem finale (e : irat (mirror N) • f = f ∨ irat (mirror N) • f = -f) :
    A.StrongAt N := by
  have h₁ := hf.first ne hA
  let t := (note 1 f)⁻¹ • f
  have ht : Lead A N t := hf.smul _
  refine ⟨Nat.pos_of_ne_zero (NeZero.ne N), hf.good ne hA, fun q ng =>
    (hf.ram ne hA (mt (hf.good ne hA q).mpr ng)).2.1,
    (t 1).cuspForm ht.level.tone (ht.cusp 1), ?_, ?_⟩
  · rw [← show notes t = fun n => (A.coeff n : ℂ) by
        funext n
        rw [← note_eq, map_smul, hf.melody ne hA n, smul_eq_mul,
          mul_left_comm, inv_mul_cancel₀ h₁, mul_one]]
    exact ht.level.sheet.score
  · rw [Tone.coe_cuspForm, ← mirror_eval]
    unfold t
    rw [smul_comm (irat _)]
    rcases e with e|e
    · left; rw [e]
    · right; rw [e, smul_neg, Sect.neg_apply, map_neg]

theorem strong : A.StrongAt N := by
  by_cases e : irat (mirror N) • f = f
  · exact hf.finale ne hA (.inl e)
  have ht := (hf.move _ hf.level.mirror).sub hf
  exact ht.finale (sub_ne_zero.mpr e) hA (.inr (by rw [smul_sub, mirror_twice, neg_sub]))

end Lead

theorem concert [Sys.Euler] : Concert := by
  constructor
  intro A hA ha
  obtain ⟨N,_,f,hf,ne⟩ := lead ha
  exact ⟨N,hf.strong ne hA⟩

end Music
end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Volume -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

open MeasureTheory UpperHalfPlane ModularGroup Set ENNReal

theorem volume_open : Measure.IsOpenPosMeasure (volume : Measure ℍ) := by
  constructor
  intro s hs hn
  rw [← pos_iff_ne_zero, volume_eq_lintegral, setLIntegral_pos_iff (by fun_prop)]
  have h := (isOpenEmbedding_coe.isOpenMap s hs).measure_pos volume (hn.image _)
  refine h.trans_le (measure_mono ?_)
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨by simp [z.im_pos.ne'], _, hz, rfl⟩

theorem volume_fd : volume fd < ∞ := by
  let R : Set (ℝ × ℝ) := Icc (-(1/2)) (1/2) ×ˢ Ioi (1/2)
  have hp := Complex.volume_preserving_equiv_real_prod.restrict_preimage
    (show MeasurableSet R from measurableSet_Icc.prod measurableSet_Ioi)
  have h1 : IntegrableOn (fun x : ℝ × ℝ => x.2 ^ (-2:ℤ)) R := by
    unfold IntegrableOn R
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    apply Integrable.comp_snd (f := fun y => y ^ (-2:ℤ))
    simp_rw [← Real.rpow_intCast]
    exact integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  have h2 : IntegrableOn (fun z : ℂ => z.im ^ (-2:ℤ))
      (Complex.measurableEquivRealProd ⁻¹' R) :=
    (hp.integrable_comp h1.1).mpr h1
  have h3 : IntegrableOn (fun z : ℂ => z.im ^ (-2:ℤ)) (UpperHalfPlane.coe '' fd) := by
    apply h2.mono_set
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨abs_le.mp hz.2, ?_⟩
    change 1/2 < z.im
    nlinarith [three_le_four_mul_im_sq_of_mem_fd hz, z.im_pos]
  rw [volume_eq_lintegral]
  simpa only [zpow_neg, zpow_ofNat, ← inv_pow, HasFiniteIntegral, enorm_eq_nnnorm, nnnorm_pow,
    nnnorm_inv, one_div] using h3.2

end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Hall -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
namespace Floor
open MeasureTheory Set TopologicalSpace Topology Auto UpperHalfPlane ModularGroup
open scoped ENNReal

scoped instance : Countable QG :=
  Function.Injective.countable (f := fun g i j => (rational g).val i j) fun _ _ h =>
    QG.ext (GL2.toGL.injective (Units.ext h))

theorem secondKA : SecondCountableTopology KA := by
  have (q : Nat.Primes) : SecondCountableTopology (Kq q) := by
    let f : Kq q → Fin 2 → Fin 2 → ℤ_[q] := GL2.mat
    have h : Continuous f := GL2.continuous_mat
    have hi : Function.Injective f := fun _ _ h => GL2.toGL.injective (Units.ext h)
    exact (h.isClosedEmbedding hi).isInducing.secondCountableTopology
  infer_instance

scoped instance : SecondCountableTopology GA := by
  have := secondKA
  let f (g : QG) (k : KA) := irat g * ig k
  have hf (g) : IsOpenEmbedding (f g) :=
    (Homeomorph.mulLeft (irat g)).isOpenEmbedding.comp isOpenEmbedding_ig
  have (g : QG) : SecondCountableTopology (range (f g)) :=
    (hf g).isEmbedding.toHomeomorph.symm.isInducing.secondCountableTopology
  refine secondCountableTopology_of_countable_cover (fun g => (hf g).isOpen_range) ?_
  exact eq_univ_of_forall fun x => mem_iUnion.mpr (factor_irat_ig x)

scoped instance : MeasurableSpace GA := borel GA
scoped instance : BorelSpace GA := ⟨rfl⟩

abbrev X := ℍ × GA
abbrev μ : Measure X := volume.prod MeasureTheory.Measure.haar

scoped instance : SMul QG X := ⟨fun g x => (arch g • x.1, irat g * x.2)⟩

@[simp] theorem fst_smul (g : QG) (x : X) : (g • x).1 = arch g • x.1 := rfl
@[simp] theorem snd_smul (g : QG) (x : X) : (g • x).2 = irat g * x.2 := rfl

scoped instance : MulAction QG X where
  one_smul x := by apply Prod.ext <;> simp
  mul_smul g h x := by apply Prod.ext <;> simp [mul_assoc, mul_smul]

scoped instance : ContinuousConstSMul QG X :=
  ⟨fun g => (continuous_fst.const_smul (arch g)).prodMk
    (continuous_const.mul continuous_snd)⟩

theorem free (x : X) : Function.Injective (fun g : QG => g • x) :=
  fun _ _ h => irat_injective <| mul_right_cancel (congrArg Prod.snd h)

scoped instance : SMulInvariantMeasure QG X μ := by
  have h (g : QG) : MeasurePreserving (g • ·) μ μ :=
    (measurePreserving_smul (arch g) volume).prod
      (measurePreserving_smul (irat g) Measure.haar)
  constructor; intro g s hs
  exact (h g).measure_preimage hs.nullMeasurableSet

scoped instance : μ.IsOpenPosMeasure := by
  have := volume_open
  unfold μ; infer_instance

def box : Set X := fd ×ˢ range ig

theorem measurableBox : MeasurableSet box :=
  isClosed_fd.measurableSet.prod isOpenEmbedding_ig.isOpen_range.measurableSet

theorem finiteBox : μ box < ∞ := by
  rw [μ, box, Measure.prod_prod]
  exact ENNReal.mul_lt_top volume_fd (isCompact_range continuous_ig).measure_lt_top

theorem coverBox (x : X) : ∃ g : QG, g • x ∈ box := by
  obtain ⟨g,k,h⟩ := factor_irat_ig x.2
  obtain ⟨γ,hγ⟩ := exists_smul_mem_fd (g⁻¹ • x).1
  refine ⟨sgQ γ * g⁻¹, ?_⟩
  rw [mul_smul]
  constructor
  · rw [fst_smul, arch_sgQ]; exact hγ
  · refine ⟨sgK γ * k, ?_⟩
    rw [map_mul, snd_smul, snd_smul, irat_sgQ, map_inv, ← h, inv_mul_cancel_left]

private theorem finite_fd (z : ℍ) (hz : z ∈ fd) : Set.Finite {g : SG | g • z ∈ fd} := by
  have aux : ∀ {P : SG → Prop}, (∀ g : SG, g • z ∈ fd → P g) →
      Set.Finite {g | P g} → Set.Finite {g : SG | g • z ∈ fd} :=
    fun {_} h fin => fin.subset h
  refine aux (fun g => cases_of_mem_fd_smul_mem_fd hz) ?_
  simp only [Set.ofPred_or, Set.ofPred_and, Set.ofPred_eq_eq_singleton]
  repeat' first | apply Set.Finite.union | apply Set.Finite.inter_of_left | exact finite_singleton _

theorem finiteReturns {x : X} (hx : x ∈ box) : Set.Finite {g : QG | g • x ∈ box} := by
  refine ((finite_fd x.1 hx.1).image sgQ).subset ?_
  rintro g ⟨h1,h2⟩
  have h := ig.range.mul_mem h2 (ig.range.inv_mem hx.2)
  rw [snd_smul, mul_inv_cancel_right] at h
  obtain ⟨γ,rfl⟩ := (irat_mem_range_ig g).mp h
  rw [fst_smul, arch_sgQ] at h1
  exact ⟨γ,h1,rfl⟩

end Floor
end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Domain -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
namespace Floor
open MeasureTheory Set TopologicalSpace Topology Auto UpperHalfPlane ModularGroup
open scoped ENNReal

open MeasurableSpace

def seed : X → ℝ := embeddingReal _ ∘ mapNatBool X

def tiled : Set X := {x | x ∈ box ∧ ∀ g : QG, g • x ∈ box → seed x ≤ seed (g • x)}

theorem measurableTiled : MeasurableSet tiled := by
  have ms : Measurable seed := (measurable_embeddingReal _).comp (measurable_mapNatBool X)
  have h1 : tiled = box ∩ ⋂ g : QG, ((fun x => g • x) ⁻¹' box)ᶜ ∪ {x | seed x ≤ seed (g • x)} := by
    ext x; simp [tiled, imp_iff_not_or]
  rw [h1]
  refine measurableBox.inter (MeasurableSet.iInter fun g => ?_)
  exact ((measurable_const_smul g) measurableBox).compl.union
    (measurableSet_le ms (ms.comp (measurable_const_smul g)))

theorem inTiled (x : X) : ∃! g : QG, g • x ∈ tiled := by
  have inj : Function.Injective seed :=
    (measurableEmbedding_embeddingReal _).injective.comp (injective_mapNatBool X)
  obtain ⟨g,hg⟩ := coverBox x
  obtain ⟨h,hh,hmin⟩ := Set.exists_min_image _ (fun h : QG => seed (h • g • x))
    (finiteReturns hg) ⟨1, by simpa⟩
  have e (j : QG) (hj : j • x ∈ box) : seed ((h*g) • x) ≤ seed (j • x) := by
    simpa [mul_smul] using hmin (j*g⁻¹) (by simpa [mul_smul])
  rw [mem_ofPred_eq, ← mul_smul] at hh
  refine ⟨h*g, ⟨hh, fun j => by rw [← mul_smul]; exact e _⟩, ?_⟩
  rintro j ⟨hj, hj'⟩
  apply free x; apply inj
  specialize hj' (h*g*j⁻¹)
  rw [mul_smul, inv_smul_smul] at hj'
  exact le_antisymm (hj' hh) (e j hj)

theorem domain : IsFundamentalDomain QG tiled μ :=
  .mk' measurableTiled.nullMeasurableSet inTiled

theorem finiteTiled : μ tiled < ∞ :=
  lt_of_le_of_lt (measure_mono (fun _ h => h.1)) finiteBox

theorem posTiled : μ tiled ≠ 0 := domain.measure_ne_zero (NeZero.ne _)

def shift (k : GA) : X ≃ₜ X := (Homeomorph.refl ℍ).prodCongr (Homeomorph.mulRight k)

theorem shift_smul (k : GA) (g : QG) (x : X) :
    shift k (g • x) = g • shift k x := Prod.ext rfl (mul_assoc ..)

theorem domain_shift (k : GA) : IsFundamentalDomain QG (shift k ⁻¹' tiled) μ := by
  refine .mk' (measurableTiled.preimage (shift k).measurable).nullMeasurableSet fun x => ?_
  simpa only [mem_preimage, shift_smul] using inTiled (shift k x)

theorem preserving (k : GA) : MeasurePreserving (shift k) μ μ := by
  have hm := (shift k).measurable
  have hm' : Measure.map (shift k) μ = Measure.modularCharacterFun k • μ := by
    change Measure.map (Prod.map id (· * k)) (volume.prod Measure.haar) = _
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_id'.mul_const k), Measure.map_id,
      Measure.map_right_mul_eq_modularCharacterFun_smul, Measure.prod_smul_right]
  have hv := (domain_shift k).measure_eq domain
  rw [← Measure.map_apply hm measurableTiled, hm', Measure.smul_apply] at hv
  have one : Measure.modularCharacterFun k = 1 := by
    apply ENNReal.coe_injective
    apply ENNReal.mul_left_inj posTiled finiteTiled.ne |>.mp
    rw [ENNReal.coe_one, one_mul]; exact hv
  rw [one, one_smul] at hm'
  exact ⟨hm,hm'⟩

variable {f : X → ℂ}

theorem integral_shift (hf : ∀ g : QG, ∀ x, f (g • x) = f x) (k : GA) :
    ∫ x in tiled, f (shift k x) ∂μ = ∫ x in tiled, f x ∂μ := by
  have hf' (g : QG) (x) : f (shift k (g • x)) = f (shift k x) := by rw [shift_smul, hf]
  exact (domain.setIntegral_eq (domain_shift k) hf').trans
    ((preserving k).setIntegral_preimage_emb (shift k).toMeasurableEquiv.measurableEmbedding f _)

open Filter
theorem ae_zero (hf : ∀ g : QG, ∀ x, f (g • x) = f x) (hc : Continuous f)
    (ha : f =ᵐ[μ.restrict tiled] 0) : f = 0 := by
  rw [← hc.ae_eq_iff_eq μ continuous_zero, EventuallyEq, ae_iff, domain.measure_eq_tsum]
  rw [EventuallyEq, ae_iff, Measure.restrict_apply' measurableTiled] at ha
  refine ENNReal.tsum_eq_zero.mpr fun g => measure_mono_null ?_ ha
  rintro _ ⟨⟨x,hx,rfl⟩,ht⟩
  exact ⟨by simpa [hf] using hx, ht⟩

end Floor
end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Chord -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open CongruenceSubgroup ModularForm UpperHalfPlane MatrixGroups
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
open Auto

namespace Music
open Floor MeasureTheory Filter
open scoped ComplexConjugate

variable (f t : Music)

def beat (x : X) := petersson 2 (f x.2).val (t x.2).val x.1

theorem beat_smul (g : QG) (x : X) : beat f t (g • x) = beat f t x := by
  simp only [beat, Floor.snd_smul, Floor.fst_smul, Sect.equiv, Tone.smul_def, Tone.val_slash]
  rw [slash_rat, slash_rat 2 (t x.2).val, petersson_slash, sigma_apply (rational_pos _),
    sub_self, zpow_zero, one_mul, ← arch_apply, map_inv, inv_smul_smul]

theorem continuousBeat : Continuous (beat f t) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  apply ContinuousAt.congr
    ((petersson_continuous 2 (f x.2).tuned.holo.continuous
      (t x.2).tuned.holo.continuous).comp continuous_fst).continuousAt
  filter_upwards [(continuous_snd.tendsto x).eventually
    ((f.locally _).and (t.locally _))] with y hy
  simp [beat, hy.1, hy.2]

private theorem bound_pair (a b : Tone) :
    ∃ C : ℝ, a.Cusp → ∀ z, ‖petersson 2 a.val b.val z‖ ≤ C := by
  by_cases hc : a.Cusp
  · obtain ⟨M,hM,ha⟩ := a.level
    obtain ⟨N,hN,hb⟩ := b.level
    obtain ⟨C,hC⟩ := CuspFormClass.petersson_bounded_left 2 Γ(M*N)
      (a.cuspForm (ha.mono (gamma_le (dvd_mul_right ..))) hc)
      (b.form (hb.mono (gamma_le (dvd_mul_left ..))))
    exact ⟨C, fun _ => hC⟩
  · exact ⟨0, fun h => (hc h).elim⟩

theorem boundBeat (hf : Cusp f) : ∃ C, ∀ x ∈ box, ‖beat f t x‖ ≤ C := by
  choose B hB using bound_pair
  have hc : Continuous (fun k => B (f k) (t k)) := by
    refine continuous_iff_continuousAt.mpr fun k => ?_
    change Tendsto _ _ _
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [f.locally k, t.locally k] with y h h'
    rw [h,h']
  obtain ⟨C,hC⟩ := (isCompact_range continuous_ig).exists_bound_of_continuousOn hc.continuousOn
  exact ⟨C, fun x hx => (hB _ _ (hf x.2) x.1).trans <|
    (le_abs_self _).trans (hC x.2 hx.2)⟩

def chord (f t : Music) := ∫ x in tiled, beat f t x ∂μ

theorem adjoint (g : GA) : chord f (g • t) = chord (g⁻¹ • f) t := by
  have h : chord (g • g⁻¹ • f) (g • t) = chord (g⁻¹ • f) t :=
    integral_shift (beat_smul (g⁻¹ • f) t) g
  rwa [smul_inv_smul] at h

theorem conj_chord : conj (chord f t) = chord t f := by
  rw [chord, chord, ← integral_conj]
  exact integral_congr_ae (.of_forall fun _ => (petersson_symm ..).symm)

variable {f}

theorem integrableBeat (hf : Cusp f) : Integrable (beat f t) (μ.restrict tiled) := by
  obtain ⟨C,h⟩ := boundBeat f t hf
  exact IntegrableOn.of_bound finiteTiled (continuousBeat f t).aestronglyMeasurable C <|
    (ae_restrict_mem measurableTiled).mono fun x hx => h x hx.1

def Cusp.chordL (hf : Cusp f) : Music →ₗ[ℂ] ℂ where
  toFun := chord f
  map_add' a b := by
    have : beat f (a+b) = beat f a + beat f b := by
      ext; simp [beat,petersson,mul_add,add_mul]
    rw [chord, this, integral_add' (integrableBeat _ hf) (integrableBeat _ hf)]
    rfl
  map_smul' c a := by
    have : beat f (c • a) = fun x => c * beat f a x := by
      funext x; simp only [beat,petersson,Sect.smul_apply,map_smul,Pi.smul_apply,smul_eq_mul]
      ring
    rw [chord, this, integral_const_mul]
    rfl

theorem Cusp.neglect (hf : Cusp f) (h : chord f f = 0) : f = 0 := by
  have hn (x : X) : (‖beat f f x‖ : ℂ) = beat f f x := by
    unfold beat petersson
    simp [abs_of_pos x.1.im_pos, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq]
  have hz : ∫ x in tiled, ‖beat f f x‖ ∂μ = 0 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    simp_rw [hn, Complex.ofReal_zero]
    exact h
  have ae := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x => norm_nonneg _)
    (integrableBeat f hf).norm).mp hz
  have e := ae_zero (beat_smul f f) (continuousBeat f f)
    (ae.mono fun _ h => norm_eq_zero.mp h)
  refine Sect.ext fun k => Tone.val_inj ?_
  funext z
  simpa [beat, petersson, zpow_ofNat, sq, z.im_pos.ne'] using congrFun e (z,k)

end Music
end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Jordan -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto

namespace Music
open Floor
open scoped ComplexConjugate

variable {f t : Music} {q : Primes}

theorem Cusp.chord_hec (hf : Cusp f) (sf : Sph q f) (st : Sph q t) :
    chord f (Hec q t) = (q.val + 1 : ℂ) * chord f (Wq q 1 • t) := by
  have he (k : Kq q) (y : Music) : hf.chordL (hereK q k • y) = hf.chordL y := by
    change chord f _ = _
    rw [adjoint, ← map_inv, sf _ (by trivial)]
    rfl
  change hf.chordL _ = _ * hf.chordL _
  rw [← st.lower_one_W, Lower_one, map_sum]
  simp_rw [he]; simp

theorem Cusp.adjoint_hec (hf : Cusp f) (ht : Cusp t)
    (sf : Sph q f) (st : Sph q t) (z : Zq q • f = f) :
    chord f (Hec q t) = conj (chord t (Hec q f)) := by
  rw [hf.chord_hec sf st, ht.chord_hec st sf, map_mul, conj_chord, adjoint]
  have h : (Wq q 1)⁻¹ • f = Wq q 1 • f := by
    rw [inv_smul_eq_iff, ← mul_smul, Wq_sq, pow_one, mul_smul, sf _ (by trivial), z]
  rw [h]; simp

theorem jordan {x y : Music} (hx : Cusp x) (hy : Cusp y)
    (sx : Sph q x) (sy : Sph q y) (z : Zq q • y = y)
    {a : ℂ} (tx : Hec q x = a • x + y) (ty : Hec q y = a • y) : y = 0 := by
  by_contra h
  have hn : chord y y ≠ 0 := mt hy.neglect h
  have hpair (t : Music) (ht : Cusp t) (st : Sph q t) :
      hy.chordL (Hec q t) = conj a * hy.chordL t := by
    apply (hy.adjoint_hec ht sy st z).trans
    change conj (ht.chordL _) = _
    rw [ty, map_smul, smul_eq_mul, map_mul, ← show chord t y = ht.chordL y from rfl, conj_chord]
    rfl
  have ha : a = conj a := by
    apply mul_right_cancel₀ hn
    simpa only [ty, map_smul, smul_eq_mul] using! hpair y hy sy
  have herr := hpair x hx sx
  rw [tx, map_add, map_smul, smul_eq_mul, ← ha, add_eq_left] at herr
  exact hn herr

end Music
end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Rinse -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto
namespace Music

def rinse (r : Primes) : Module.End ℂ Music :=
  HecL r ℂ - ((r : ℂ)+1) • LinearMap.id

theorem rinse_apply (r) (f : Music) : rinse r f = Hec r f - ((r : ℂ)+1) • f := rfl

theorem hec_rinse (q r : Primes) (f : Music) :
    Hec q (rinse r f) = rinse r (Hec q f) := by
  rw [rinse_apply, rinse_apply, Hec_sub, Hec_smul, Hec_comm]

theorem z_rinse (q r : Primes) (f : Music) :
    Zq q • rinse r f = rinse r (Zq q • f) := by
  rw [rinse_apply, rinse_apply, smul_sub, smul_comm (Zq q) (_ : ℂ)]
  congr 1
  simp only [Hec_formula, Finset.smul_sum, ← mul_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [Subgroup.mem_center_iff.mp (Zq_mem_center q)]

variable {N : ℕ} {q r : Primes} {f : Music}

theorem Sheet.rinse_sheet (hf : Sheet N f) (hr : ¬ r.val ∣ N) :
    Sheet N (rinse r f) :=
  (hf.hec hr).sub (hf.smul ((r : ℂ)+1))

variable [NeZero N]

theorem Sheet.rinse_first (hf : Sheet N f) (r : Primes) :
    note 1 (rinse r f) = note r.val f - (r.val+1 : ℕ) • note 1 f := by
  rw [rinse_apply, map_sub, map_smul, hec_note hf, ite_eq_right r.prop.not_dvd_one]
  simp

theorem rinse_jordan
    {x y : ℕ → ℂ} {a : ℂ} (hx : Records N x) (hy : Records N y)
    (c : Crisp N q) (hr : ¬ r.val ∣ N) (h : r.val ≡ 1 [MOD N])
    (tx : ∀ n, a * x n + y n = x (q.val*n) +
      if q.val ∣ n then q.val • x (n/q.val) else 0)
    (ty : ∀ n, a * y n = y (q.val*n) + if q.val ∣ n then q.val • y (n/q.val) else 0) :
    y r.val = (r.val+1 : ℕ) • y 1 := by
  obtain ⟨f,hf,rfl⟩ := ofRecords hx
  obtain ⟨g,hg,rfl⟩ := ofRecords hy
  obtain ⟨ex,_⟩ := c.pitch hf ((hf.smul a).add hg) (fun n _ => by
    simpa [note_eq] using tx n)
  obtain ⟨ey,z⟩ := c.pitch hg (hg.smul a) (fun n _ => by
    simpa [note_eq] using ty n)
  have hz : rinse r g = 0 := jordan (x := rinse r f) (a := a) (wash_full hf.full h)
    (wash_full hg.full h) ((hf.rinse_sheet hr).sphere c.away) ((hg.rinse_sheet hr).sphere c.away)
    (by rw [z_rinse,z]) (by rw [hec_rinse,ex,map_add,map_smul]) (by rw [hec_rinse,ey,map_smul])
  exact sub_eq_zero.mp ((hg.rinse_first r).symm.trans (by rw [hz,map_zero]))

end Music
end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Harp -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

open Auto North
open Nat (Primes)

variable {p : Primes}

namespace Ear

def pull (a : QL p) (e : Ear p) : Ear p :=
  e ∘ₗ Algebra.lmul ℤ_[p] (QL p) a

theorem pull_apply (a) (e : Ear p) (b) : pull a e b = e (a*b) := rfl


def LinearTest (l : Ear p →+ ℂ) : Prop :=
  ∀ (a : QL p) e, l (pull a e) = (beam p).symm a * l e

theorem test (e : Ear p) (h : ∀ l, LinearTest l → l e = 0) : e = 0 := by
  let : SMul (QL p) (Ear p) := ⟨pull⟩
  have act (a : QL p) (g : Ear p) (x) : (a • g) x = g (a*x) := rfl
  let : Module (QL p) (Ear p) :=
    { smul := pull
      one_smul := fun _ => LinearMap.ext fun _ => by simp [act]
      mul_smul := fun a b e => LinearMap.ext fun x => by simp [act,mul_assoc,mul_left_comm]
      smul_zero := fun _ => rfl
      smul_add := fun _ _ _ => rfl
/- -/ add_smul := fun a b e => LinearMap.ext fun x => by simp [act,add_mul]
      zero_smul := fun _ => LinearMap.ext fun _ => by simp [act] }
  refine (Module.forall_dual_apply_eq_zero_iff (QL p) e).mp (fun l => ?_)
  apply (beam p).symm.injective
  rw [map_zero]
  refine h ((beam p).symm.toAlgHom.toAddMonoidHom.comp l.toAddMonoidHom) ?_
  intro a g
  change (beam p).symm (l (a • g)) = _
  rw [map_smul, smul_eq_mul, map_mul]
  rfl

end Ear
end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Gliss -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto Cross
open Analytic North

namespace Gliss

variable {p q r : Primes} {t : Primes → ℤ_[p]} {M B N K : ℕ}

abbrev Tide (p : Primes) (t : Primes → ℤ_[p]) := QL p →ₗ[ℤ_[p]] SymH p t
def stays (M : ℕ) (x : Tide p t) : Prop := ∀ a, Fixed (Level.full M) (x a)

variable (P : Page p t M B N)

def b (x : Tide p t) (n : ℕ) : Ear p := P.b n ∘ₗ x

def Stage (p : Primes) (t : Primes → ℤ_[p]) (M B N K : ℕ) : Prop :=
  ∀ (P : Page p t M B N) (x : Tide p t), stays M x →
    ∀ l : Ear p →+ ℂ, Records K (fun n => l (b P x n))

theorem stage [Lantern] (p : Primes) (t : Primes → ℤ_[p]) (M B N)
    (ha : ∀ q : Primes, B < q.val → ¬ q.val ∣ M) (hN : 0 < N) :
    ∃ K, 0 < K ∧ Stage p t M B N K := by
  obtain ⟨K,hK,T⟩ := tiles_modular N hN
  refine ⟨K,hK, ?_⟩
  intro P x hx l
  refine T (fun z => l (P.weight z ∘ₗ x)) ?_ ?_ _ ?_
  · intro z hz
    push Not at hz
    rw [P.vanish z hz, LinearMap.zero_comp, map_zero]
  · intro z w h
    exact congrArg l (LinearMap.ext fun a => P.periodic _ (hx a) h)
  · intro n
    have e : (if 2 ∣ n then b P x (n/2) else 0) =
        ∑ z ∈ tiles n, sign z • (P.weight z ∘ₗ x) := by
      apply LinearMap.ext; intro a
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
      rw [← P.expand _ (fun q hq => (hx a).sph (Level.full_of_not_dvd (ha q hq)))]
      split <;> rfl
    simpa only [apply_ite l,map_zero,map_sum,map_zsmul] using congrArg l e

variable {x y : Tide p t} {a : QL p}

theorem b_pitch (hq : B < q.val) (tx : ∀ i, Hec q (x i) = x (a*i) + y i)
    {l : Ear p →+ ℂ} (hl : Ear.LinearTest l) (n : ℕ) :
    (beam p).symm a * l (b P x n) + l (b P y n) = l (b P x (q.val*n)) +
      if q.val ∣ n then q.val • l (b P x (n/q.val)) else 0 := by
  have e : Ear.pull a (b P x n) + b P y n = b P x (q.val*n) +
      if q.val ∣ n then q.val • b P x (n/q.val) else 0 := by
    apply LinearMap.ext; intro i
    simp only [LinearMap.add_apply, Ear.pull_apply, b, LinearMap.comp_apply, ← map_add, ← tx]
    rw [P.hecke q hq]
    split <;> rfl
  simpa only [map_add,apply_ite l,map_zero,map_nsmul,hl a] using congrArg l e

open Music

theorem washed [NeZero K] (h : Stage p t M B N K)
    (hx : stays M x) (hy : stays M y)
    (hq : B < q.val) (c : Crisp K q)
    (tx : ∀ i, Hec q (x i) = x (a*i) + y i) (ty : ∀ i, Hec q (y i) = y (a*i))
    (hr : B < r.val) (ha : ¬ r.val ∣ K) (hm : r.val ≡ 1 [MOD K]) (i) :
    P.b 1 (Hec r (y i) - (r.val+1 : ℕ) • y i) = 0 := by
  have e : b P y r.val - (r.val+1 : ℕ) • b P y 1 = 0 := by
    refine Ear.test _ fun l hl => ?_
    rw [map_sub, map_nsmul, sub_eq_zero]
    refine rinse_jordan (h P _ hx l) (h P _ hy l) c ha hm (b_pitch P hq tx hl) (fun n => ?_)
    have z : b P 0 n = 0 := LinearMap.comp_zero _
    simpa only [z,map_zero,add_zero] using
      (b_pitch P hq (x := y) (a := a) (y := 0) (by simpa) hl n)
  rw [map_sub, map_nsmul, P.hecke r hr, mul_one, ite_eq_right r.prop.not_dvd_one, add_zero]
  exact LinearMap.congr_fun e i

end Gliss
end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Bud -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

open North UpperHalfPlane CongruenceSubgroup

def heard (p : Nat.Primes) (f : ℍ → ℂ) (n : ℕ) : QL p :=
  beam p ((qExpansion 1 f).coeff n)

def Fresh (p : Nat.Primes) (r : ℕ) (t : Nat.Primes → ℤ_[p])
    (a : ℕ → QL p) : Prop :=
  ‖a 1 - 1‖ ≤ (p : ℝ)⁻¹ ^ r ∧
  ∃ B : ℕ, ∀ q : Nat.Primes, B < q.val → ∀ n : ℕ, 0 < n → Rough B n →
    ‖a (q.val * n) + (if q.val ∣ n then (q : QL p) * a (n/q.val) else 0) - t q • a n‖
      ≤ (p : ℝ)⁻¹ ^ r

def Step (p : Nat.Primes) (N r : ℕ) (t : Nat.Primes → ℤ_[p]) : Prop :=
  ∃ f : ModularForm (Gamma0 N) 2, Fresh p r t (heard p f)

def Bud (p : Nat.Primes) (N : ℕ) (t : Nat.Primes → ℤ_[p]) : Prop :=
  ∀ r : ℕ, ∃ e : ℕ, Step p (N * p.val^e) r t

end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Voice -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto

open North


def Heard (p : Primes) (N r : ℕ) (t : Primes → ℤ_[p]) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → SymH p t)
      (d : ι → SymH p t →ₗ[ℤ_[p]] Divs p),
    (∀ i, Fixed (Level.gamma0 N) (x i)) ∧
    (∑ i, d i (x i)) = Divs.coin p r ∧
    ∀ᶠ q in cofinite, (∑ i, d i (Hec q (x i))) = t q • Divs.coin p r

class Voice : Prop where
  detect {p : Primes} {N r : ℕ} {t : Primes → ℤ_[p]} :
    2 < p.val → Diagnostic p t → N ≠ 0 → Step p N r t → Heard p N r t
  simple {p : Primes} {t : Primes → ℤ_[p]} {L : Level} :
    2 < p.val → Diagnostic p t → L.Good →
    ∀ᶠ q in cofinite, ∀ (a : QL p) (x y : QL p →ₗ[ℤ_[p]] SymH p t),
      (∀ b, Fixed L (x b)) → (∀ b, Fixed L (y b)) →
      (∀ b, Hec q (x b) = x (a*b) + y b) →
      (∀ b, Hec q (y b) = y (a*b)) → y = 0

end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Microphone -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto

private theorem record {ι V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (l : ι → (V →ₗ[ℂ] ℂ)) (sep : ∀ v, (∀ i, l i v = 0) → v = 0) (z : V →ₗ[ℂ] ℂ) :
    ∃ (s : Finset ι) (c : s → ℂ), ∀ v, z v = ∑ i : s, c i * l i v := by
  classical
  obtain ⟨s,h⟩ := finite_tests l sep
  let f := LinearMap.pi (fun i : s => l i)
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.mpr
    fun v hv => h v (fun i hi => congrFun hv ⟨i,hi⟩))
  refine ⟨s, fun i => z (g (Pi.single i 1)), fun v => ?_⟩
  have e : f v = ∑ i : s, l i v • Pi.single i (1:ℂ) := by
    ext; simp [Pi.single_apply, f]
  conv => lhs; rw [← show g (f v) = v from DFunLike.congr_fun hg v, e]
  simp [mul_comm]

namespace Music
open CongruenceSubgroup

open North

theorem microphone {p : Primes} (N : ℕ) [NeZero N] (l : Ear p) :
    ∃ (ι : Type) (_ : Fintype ι) (ls : ι → Ear p)
      (d : ι → Symb (Divs p) →ₗ[ℤ_[p]] Divs p),
    ∀ f : Music, Sheet N f → Cusp f →
      ∑ i, d i (echo (ls i) f) = listen l (note 1 f) := by
  let V := Tone.stage (Gamma1 N) ⊓ Tone.cuspSpace
  have := Tone.finite (Gamma1 N)
  have : FiniteDimensional ℂ V := FiniteDimensional.of_injective _
    (Submodule.inclusion_injective (show V ≤ _ from inf_le_left))
  let test (i : P × P) : V →ₗ[ℂ] ℂ := {
    toFun t := Tone.bars t.val i.1 i.2
    map_add' := by intros; simp
    map_smul' := by intros; simp }
  have sep (t : V) (h : ∀ i, test i t = 0) : t = 0 :=
    Subtype.ext (Tone.Cusp.bars_detect t.2.2 (Paths.ext fun x y => h (x,y)))
  obtain ⟨s,c,h⟩ := record test sep (LinearMap.proj 1 ∘ₗ Tone.notes ∘ₗ V.subtype)
  let ls (i : s) : Ear p := l ∘ₗ LinearMap.mulLeft ℤ_[p] (beam p (c i))
  refine ⟨s,inferInstance,ls, fun i => Symb.value ℤ_[p] 1 i.val.1 i.val.2, fun f hf hc => ?_⟩
  specialize h ⟨f 1,hf.tone,hc 1⟩
  change note 1 f = _ at h
  rw [h,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Symb.value_apply, echo, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
    Symb.push_apply, hc.periods_apply]
  change _ = l (beam p (_ * _))
  rw [map_mul]; rfl

end Music
end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Purify -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto

namespace Purify

variable {p : Primes} (t : Primes → ℤ_[p])
variable {L : Level} {ι : Type} {q : Primes}


def cut (q : Primes) (n : ℕ) (x : (Symb (Divs p))) : (Symb (Divs p)) := x - (deviation p t q ^ n) x

def D (q : Primes) : Module.End ℤ_[p] (Symb (Divs p)) := deviation p t q

theorem Dcomm (q r : Primes) : Commute (D t q) (D t r) := by
  refine LinearMap.ext fun x => ?_
  change D t q (D t r x) = D t r (D t q x)
  simp only [D, deviation_apply, Hec_sub, Hec_smul, smul_sub]
  rw [Hec_comm, smul_comm (t q) (t r)]
  abel

theorem nil_cut (q r : Primes) (x : (Symb (Divs p))) (n : ℕ) (hx : nilAt p t r x) :
    nilAt p t r (cut t q n x) := by
  obtain ⟨m,h⟩ := hx
  refine ⟨m, ?_⟩
  change (D t r ^ m) (x - (D t q ^ n) x) = _
  change (D t r ^ m) x = 0 at h
  rw [map_sub, ← mul_apply_eq_comp, ((Dcomm t r q).pow_pow m n).eq, mul_apply_eq_comp,
    h, map_zero, sub_self]

theorem finite_localize (good : (ι → (Symb (Divs p))) → Prop) (hg : ∃ x, good x)
    (hf : {x | good x}.Finite)
    (hc : ∀ᶠ q in cofinite, ∀ x, good x → ∀ n, 0 < n → good (fun i => cut t q n (x i))) :
    ∃ x, good x ∧ ∀ i, Localized p t (x i) := by
  obtain ⟨x,hx,mx⟩ := hf.exists_maximalFor (fun x => {q | ∀ i, nilAt p t q (x i)}) _ hg
  refine ⟨x,hx, fun i => ?_⟩
  filter_upwards [hc] with q hq
  let seq (n : ℕ) : {x // good x} := ⟨_, hq x hx (n+1) (Nat.succ_pos _)⟩
  have : Finite {x // good x} := hf
  obtain ⟨a,b,hab,e⟩ : ∃ a b, a < b ∧ seq a = seq b := by
    obtain ⟨a,b,h,e⟩ := Finite.exists_ne_map_eq_of_infinite seq
    rcases h.lt_or_gt with h|h
    · exact ⟨_,_,h,e⟩
    · exact ⟨_,_,h,e.symm⟩
  specialize mx (hq x hx (b-a) (Nat.sub_pos_of_lt hab))
    (fun r h j => nil_cut t q r (x j) _ (h j))
  refine mx (a := q) (fun j => ⟨a+1, ?_⟩) i
  have e' : cut t q (a+1) (x j) = cut t q (b+1) (x j) := congrFun (congrArg Subtype.val e) j
  rw [cut, cut, sub_right_inj] at e'
  change (deviation p t q ^ (a+1)) (cut t q (b-a) (x j)) = _
  rw [cut, map_sub, ← mul_apply_eq_comp, ← pow_add, show a+1+(b-a)=b+1 by omega, e', sub_self]


def Small (p : Primes) (L : Level) : Prop :=
  (∀ x : Symb (Divs p), Fixed L x → ∃ n : ℕ, p.val^n • x = 0) ∧
    ∀ n : ℕ, Set.Finite {x : Symb (Divs p) | Fixed L x ∧ p.val^n • x = 0}

theorem localize [Finite ι] (hs : Small p L) (good : (ι → (Symb (Divs p))) → Prop) (hg : ∃ x, good x)
    (hl : ∀ x, good x → ∀ i, Fixed L (x i))
    (hc : ∀ᶠ q in cofinite, ∀ x, good x → ∀ n, 0 < n → good (fun i => cut t q n (x i))) :
    ∃ x, good x ∧ ∀ i, Localized p t (x i) := by
  obtain ⟨x,hx⟩ := hg
  choose m hm using fun i => hs.1 _ (hl _ hx i)
  suffices ∃ x, (good x ∧ ∀ i, p.val ^ m i • x i = 0) ∧ ∀ i, Localized p t (x i) from
    this.imp fun _ h => ⟨h.1.1,h.2⟩
  refine finite_localize t (fun x => good x ∧ _) ⟨x,hx,hm⟩ ?_ ?_
  · exact (Set.Finite.pi (fun i => hs.2 (m i))).subset fun x h i _ => ⟨hl x h.1 i, h.2 i⟩
  · filter_upwards [hc] with q h y hy n hn
    refine ⟨h y hy.1 n hn, fun i => ?_⟩
    dsimp [cut]
    rw [smul_sub, ← map_nsmul, hy.2, map_zero, sub_self]

end Purify
end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Verse -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto
open North

open Music

structure Verse (p : Primes) (N r : ℕ) (t : Primes → ℤ_[p]) where
  l : Ear p
  plays : Music → ℤ_[p] → Prop
  sub {f g a b} : plays f a → plays g b → plays (f-g) (a-b)
  scale {f a} : plays f a → ∀ b, plays (tuning p b • f) (b*a)
  unit : ∃ f, plays f 1
  flag {f a} : plays f a → Flagged N f
  value {f a} : plays f a → listen l (note 1 f) = a • Divs.coin p r
  hecke : ∀ᶠ q in cofinite, ∀ f a, plays f a → plays (Hec q f) (t q * a)

variable {p : Primes} {N r : ℕ} [NeZero N] {t : Primes → ℤ_[p]}

open CongruenceSubgroup in
private theorem raw (h : Step p N r t) :
    ∃ f, Flagged N f ∧ Fresh p r t (fun n => beam p (note n f)) := by
  obtain ⟨g,h⟩ := h
  obtain ⟨x,hx,hi⟩ := Tone.ofForm
    ((OAI.NumberTheory.Transcendence.MixedTate.Modular.gamma_le_gamma1 N).trans (Gamma1_in_Gamma0 N)) g
  obtain ⟨f,hf,rfl⟩ := liftFlag hi
  refine ⟨f,hf,?_⟩
  change Fresh _ _ _ (fun n => beam p ((f 1).notes n))
  simp_rw [Tone.notes_eq hf.sheet.tone, hx]
  exact h

theorem Step.verse (h : Step p N r t) : Nonempty (Verse p N r t) := by
  obtain ⟨f,hf,h1,B,hB⟩ := raw h
  obtain ⟨l,hl,hl0⟩ := exists_ear p r
  have hz := hl0 _ h1
  rw [map_sub, hl, sub_eq_zero] at hz
  change listen l (note 1 f) = _ at hz
  refine ⟨{
    l := l
    plays := fun g a => Flagged N g ∧ ∀ n, 0 < n → Rough B n →
      listen l (note n g) = a • listen l (note n f)
    unit := ⟨f,hf,fun _ _ _ => (one_smul _ _).symm⟩
    flag := fun hg => hg.1
    value := fun hg => by rw [hg.2 _ Nat.one_pos (rough_one _), hz]
    sub := fun hg hg' => ⟨hg.1.sub hg'.1, fun n hn hr => by
      rw [map_sub, map_sub, hg.2 n hn hr, hg'.2 n hn hr, sub_smul]⟩
    scale := fun hg b => ⟨hg.1.smul _, fun n hn hr => by
      rw [map_smul, smul_eq_mul, listen_tuning, hg.2 n hn hr, mul_smul]⟩
    hecke := ?_ }⟩
  have hgt : ∀ᶠ q : Primes in cofinite, B < q.val := by
    exact large_iff.mpr ⟨B, fun _ h => h⟩
  filter_upwards [hgt,large_not_dvd (NeZero.ne N)] with q hq hnq g a hg
  refine ⟨hg.1.hec hnq, fun n hn hr => ?_⟩
  have recf := hl0 _ (hB q hq n hn hr)
  rw [map_sub, map_add, map_smul, sub_eq_zero] at recf
  rw [hg.1.pitch, map_add,
    hg.2 _ (Nat.mul_pos q.2.pos hn) (((rough_prime q).mpr hq).mul hr),
    mul_comm (t q), mul_smul]
  change _ = a • t q • l (beam p (note n f))
  rw [← recf, smul_add]
  congr 1
  split_ifs with hd
  · rw [← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul, map_nsmul,
      hg.2 _ (Nat.div_pos (Nat.le_of_dvd hn hd) q.2.pos) (hr.div hd), smul_comm q.val a]
    rfl
  · simp

end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Playback -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto

namespace Verse
open Music
variable {p : Primes} {N r : ℕ} {t : Primes → ℤ_[p]}
variable (s : Verse p N r t)

theorem cusp [NeZero N] (hd : Diagnostic p t) : ∃ f, s.plays f 1 ∧ Cusp f := by
  obtain ⟨f,hf⟩ := s.unit
  obtain ⟨q,⟨hq,hu⟩,he⟩ := ((hd N (NeZero.ne N)).and_eventually
    s.hecke).exists
  have hm := s.sub (he _ _ hf) (s.scale hf (q.val + 1))
  rw [map_add, map_natCast, map_one, mul_one, mul_one] at hm
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv'.mp hu
  have hn := s.scale hm b
  rw [hb] at hn
  exact ⟨_, hn, (wash_full (s.flag hf).sheet.full hq).smul _⟩

theorem cut : ∀ᶠ q in cofinite, ∀ f, s.plays f 1 → Cusp f → ∀ n : ℕ, 0 < n →
    ∃ g, s.plays g 1 ∧ Cusp g ∧ ∀ l : Ear p, echo l g = Purify.cut t q n (echo l f) := by
  filter_upwards [s.hecke] with q hq f hf hc n hn
  have aux (m : ℕ) : ∃ y a, s.plays y a ∧ (0 < m → a = 0) ∧ Cusp y ∧
      ∀ l : Ear p, echo l y = (deviation p t q ^ m) (echo l f) := by
    induction m with
    | zero => exact ⟨_,_,hf,by simp,hc,by simp⟩
    | succ m ih =>
      obtain ⟨y,a,hy,-,cy,ey⟩ := ih
      refine ⟨_,_,s.sub (hq _ _ hy) (s.scale hy (t q)), fun _ => sub_self _,
        (cy.hec q).sub (cy.smul _), fun l => ?_⟩
      rw [map_sub, cy.echo_hec, echo_tuning, ey, pow_succ', mul_apply_eq_comp, deviation_apply]
  obtain ⟨y,a,hy,h0,cy,ey⟩ := aux n
  have hg := s.sub hf hy
  rw [h0 hn, sub_zero] at hg
  exact ⟨_,hg,hc.sub cy,fun l => by rw [map_sub, ey]; rfl⟩

include s in
theorem played [NeZero N] (hd : Diagnostic p t) (hs : Purify.Small p (Level.gamma0 N)) :
    Heard p N r t := by
  obtain ⟨ι,fin,ls,d,h⟩ := microphone N s.l
  have he (f a) (hf : s.plays f a) (hc : Cusp f) :
      ∑ i, d i (echo (ls i) f) = a • Divs.coin p r :=
    (h _ (s.flag hf).sheet hc).trans (s.value hf)
  let good := fun x => ∃ f, s.plays f 1 ∧ Cusp f ∧ x = fun i => echo (ls i) f
  have hg : ∃ x, good x := by
    obtain ⟨f,hf,hc⟩ := s.cusp hd
    exact ⟨_, f,hf,hc,rfl⟩
  have hl : ∀ x, good x → ∀ i, Fixed (Level.gamma0 N) (x i) := by
    rintro _ ⟨f,hf,hc,rfl⟩ i
    exact hc.echo_fixed _ (s.flag hf)
  have el : ∃ x, good x ∧ ∀ i, Localized p t (x i) := by
    refine Purify.localize t hs _ hg hl ?_
    filter_upwards [s.cut] with q hq
    rintro _ ⟨f,hf,hc,rfl⟩ n hn
    obtain ⟨g,hg,cg,eg⟩ := hq f hf hc n hn
    exact ⟨g,hg,cg,funext fun i => (eg _).symm⟩
  obtain ⟨_,⟨f,hf,hc,rfl⟩,hlocal⟩ := el
  let x (i) : SymH p t :=
    SymH.of _ (hc.echo_center _ (Flagged.center (s.flag hf))) (hlocal i)
  have val (i) : SymH.val (x i) = echo (ls i) f := SymH.val_of ..
  refine ⟨ι,fin,x, fun i => d i ∘ₗ SymH.val, fun i => ?_, ?_, ?_⟩
  · rw [← SymH.fixed_val, val]
    exact hc.echo_fixed _ (s.flag hf)
  · simp only [LinearMap.comp_apply, val, he f 1 hf hc, one_smul]
  · filter_upwards [s.hecke] with q hq
    simp only [LinearMap.comp_apply, SymH.val_Hec, val, ← hc.echo_hec,
      he _ _ (hq _ _ hf) (hc.hec q), mul_one]

end Verse

theorem Step.detect {p : Primes} {N r : ℕ} [NeZero N] {t : Primes → ℤ_[p]}
    (h : Step p N r t) (hd : Diagnostic p t) (hs : Purify.Small p (Level.gamma0 N)) :
    Heard p N r t :=
  h.verse.some.played hd hs

end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

