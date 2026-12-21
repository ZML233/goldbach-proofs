import Conjectures.Bsd.LfunctionRational.Part03
import Conjectures.Bsd.LfunctionRational.Part09
import Conjectures.Bsd.LfunctionRational.Part11
import Conjectures.Bsd.LfunctionRational.Part12
import Conjectures.Bsd.LfunctionRational.Part13
import Conjectures.Bsd.LfunctionRational.Part14
import Conjectures.Bsd.LfunctionRational.Part15
import Conjectures.Bsd.LfunctionRational.Part16
import Conjectures.Bsd.LfunctionRational.Part17
import Conjectures.Bsd.LfunctionRational.Part18
import Conjectures.Bsd.LfunctionRational.Part19
import Conjectures.Bsd.LfunctionRational.Part20
import Conjectures.Bsd.LfunctionRational.Part48
import Conjectures.Bsd.LfunctionRational.Part49
import Conjectures.Bsd.LfunctionRational.Part50
import Conjectures.Bsd.LfunctionRational.Part51
import Conjectures.Bsd.LfunctionRational.Part52
import Conjectures.Bsd.LfunctionRational.Part53
import Conjectures.Bsd.LfunctionRational.Part55
import Conjectures.Bsd.LfunctionRational.Part57
import Conjectures.Bsd.LfunctionRational.Part58
import Conjectures.Bsd.LfunctionRational.Part61
import Conjectures.Bsd.LfunctionRational.Part68
import Conjectures.Bsd.LfunctionRational.Part79
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Topology.Algebra.Module.Basic

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.Sys.Grid -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open Auto Filter
open scoped Topology
open Iw Module


variable (p : Primes) (n : ℕ)

abbrev Checks := Fin 3 → Fin (p.val ^ n)

def check (i : Checks p n) : Kq p := genpow p (fun k => i k)

lemma check_mem (i : Checks p n) : check p n i ∈ pool p 2 :=
  ball_le_pool p 2 (genpow_mem ..)

lemma check_cover (hp : 3 ≤ p.val) (k : Kq p) (hk : k ∈ pool p 2) :
    ∃ i, (check p n i)⁻¹ * k ∈ pool p (n+2) := by
  obtain ⟨a,ha,z,hz,rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hk
  obtain ⟨v,hv,u,hu⟩ := genpow_cover p hp n ha
  refine ⟨fun j => ⟨v j,hv j⟩, ?_⟩
  rw [← mul_assoc]
  apply Subgroup.mul_mem _ _ (center_le_pool _ _ hz)
  apply ((pool p (n+2)).mul_mem_cancel_right
    (center_le_pool _ _ (GL2.scalar_mem_center u))).mp
  exact ball_le_pool _ _ hu

lemma check_unique (hp : 3 ≤ p.val) (i j : Checks p n)
    (h : (check p n i)⁻¹ * check p n j ∈ pool p (n+2)) : i = j := by
  obtain ⟨a,ha,z,hz,e⟩ := Subgroup.mem_sup_of_normal_left.mp h
  obtain ⟨u,rfl⟩ := (GL2.mem_center _).mp hz
  have e' : (check p n i)⁻¹ * check p n j * GL2.scalar u⁻¹ ∈ ball p (n+2) := by
    rwa [← e, map_inv, mul_inv_cancel_right]
  funext k
  exact Fin.ext ((genpow_unique p hp e' k).eq_of_lt_of_lt (i k).isLt (j k).isLt)



variable (Q : Finset Primes)

abbrev Stones := Q → Fin (p.val ^ n)
abbrev Slots := Checks p n × Stones p n Q

def row : List Q := Finset.univ.toList
lemma row_nodup : (row Q).Nodup := Finset.nodup_toList _
lemma row_cover (q : Q) : q ∈ row Q := by simp [row]

variable {p n Q}

def stones (e : Stones p n Q) (l : List Q) : KA :=
  (l.map fun q : Q => KA.single q (diamond q) ^ (e q : ℕ)).prod

lemma stones_out (e : Stones p n Q) (l : List Q) (q : Primes)
    (h : ∀ k ∈ l, q ≠ k.val) :
    stones e l q = 1 := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    change (KA.single _ _ ^ _ * stones e l) q = _
    rw [Pi.mul_apply, Pi.pow_apply, KA.single_ne (h k List.mem_cons_self),
      one_pow, one_mul, ih (fun _ hm => h _ (List.mem_cons_of_mem _ hm))]

lemma stones_in (e : Stones p n Q) (l : List Q) (d : l.Nodup) (q : Q) (h : q ∈ l) :
    stones e l q = diamond q ^ (e q : ℕ) := by
  induction l with
  | nil => cases h
  | cons k l ih =>
    change (KA.single _ _ ^ _ * stones e l) q = _
    rw [Pi.mul_apply, Pi.pow_apply]
    obtain ⟨kn,d⟩ := List.nodup_cons.mp d
    rcases List.mem_cons.mp h with rfl|h
    · rw [KA.single_self, stones_out, mul_one]
      exact fun s hs eq => kn ((Subtype.ext eq : q = s) ▸ hs)
    rw [KA.single_ne, one_pow, one_mul, ih d h]
    exact fun eq => kn ((Subtype.ext eq : q = k) ▸ h)

def grid (e : Slots p n Q) : KA :=
  KA.single p (check p n e.1) * stones e.2 (row Q)

lemma stones_absent (e : Stones p n Q) {q : Primes} (hq : q ∉ Q) :
    stones e (row Q) q = 1 :=
  stones_out _ _ _ (fun k _ eq => hq (eq ▸ k.property))

lemma grid_p (e : Slots p n Q) (np : p ∉ Q) :
    grid e p = check p n e.1 := by
  rw [grid, Pi.mul_apply, KA.single_self, stones_absent _ np, mul_one]

lemma grid_q (e : Slots p n Q) (np : p ∉ Q) {q} (hq : q ∈ Q) :
    grid e q = diamond q ^ (e.2 ⟨q,hq⟩ : ℕ) := by
  have qp : q ≠ p := fun h => np (h ▸ hq)
  rw [grid, Pi.mul_apply, KA.single_ne qp, one_mul]
  exact stones_in _ _ (row_nodup Q) ⟨q,hq⟩ (row_cover _ _)

lemma grid_out (e : Slots p n Q) {q} (qp : q ≠ p) (nq : q ∉ Q) :
    grid e q = 1 := by
  rw [grid, Pi.mul_apply, KA.single_ne qp, stones_absent _ nq, one_mul]

variable (p n Q)


abbrev hiGrid (L : Level) := plug p 2 (rim Q L)


abbrev loGrid (L : Level) := plug p (n+2) (dress Q (p.val ^ n) L)

lemma grid_le (L) : loGrid p n Q L ≤ hiGrid p Q L :=
  (plug_mono _ _ dress_le).trans (plug_anti _ (by omega) _)

variable {p n Q}

lemma grid_mem (np : p ∉ Q) (L) (e : Slots p n Q) :
    grid e ∈ (hiGrid p Q L).ka := by
  rw [Level.mem_ka, hiGrid]
  intro q
  rcases eq_or_ne q p with rfl | qp
  · rw [plug_self, grid_p _ np]
    exact check_mem _ _ _
  rw [plug_ne _ _ qp]
  by_cases hq : q ∈ Q
  · rw [rim_in hq, grid_q _ np hq]
    exact Subgroup.pow_mem _ (diamond_mem _) _
  rw [grid_out _ qp hq]
  exact Subgroup.one_mem _

structure GridOK (p : Primes) (n : ℕ) (Q : Finset Primes) : Prop where
  hp : 3 ≤ p.val
  np : p ∉ Q
  ord (q) : orderOf (gem q) = q.val - 1
  dv (q) : q ∈ Q → p.val ^ n ∣ q.val - 1

namespace GridOK
variable (ok : GridOK p n Q)
include ok

lemma ne {q} (hq : q ∈ Q) : q ≠ p := fun e => ok.np (e ▸ hq)

lemma cover (L) (g : KA) (hg : g ∈ (hiGrid p Q L).ka) :
    ∃ e : Slots p n Q, (grid e)⁻¹ * g ∈ (loGrid p n Q L).ka := by
  rw [Level.mem_ka, hiGrid] at hg
  obtain ⟨i, hi⟩ := check_cover p n ok.hp (g p) (by simpa using hg p)
  have aux (q : Q) : ∃ j : Fin (p.val ^ n),
      (diamond q ^ (j : ℕ))⁻¹ * g q ∈ cut q (p.val ^ n) :=
    (cut_reps _ _ (ok.dv _ q.2) (ok.ord _) _
      (by rw [← rim_in (L := L) q.2, ← plug_ne (L := rim Q L) 2 (ok.ne q.2)]; exact hg _)).exists
  choose j hj using aux
  refine ⟨(i,j), ?_⟩
  rw [Level.mem_ka, loGrid]
  intro q
  rw [Pi.mul_apply, Pi.inv_apply]
  rcases eq_or_ne q p with rfl|qp
  · rw [plug_self, grid_p _ ok.np]
    exact hi
  rw [plug_ne _ _ qp]
  by_cases hq : q ∈ Q
  · rw [dress_in hq, grid_q _ ok.np hq]
    exact hj ⟨q,hq⟩
  rw [dress_out hq, grid_out _ qp hq, inv_one, one_mul]
  simpa [qp,hq] using hg q

lemma unique (L) (e f : Slots p n Q)
    (h : (grid e)⁻¹ * grid f ∈ (loGrid p n Q L).ka) : e = f := by
  rw [Level.mem_ka, loGrid] at h
  simp only [Pi.mul_apply, Pi.inv_apply] at h
  apply Prod.ext
  · exact check_unique p n ok.hp _ _ (by simpa [grid_p _ ok.np] using h p)
  funext q
  rcases q with ⟨q,hq⟩
  have hk := h q
  rw [plug_ne _ _ (ok.ne hq), dress_in hq, grid_q _ ok.np hq, grid_q _ ok.np hq] at hk
  refine (cut_reps _ _ (ok.dv q hq) (ok.ord q) _
    ((flag q 1).pow_mem (diamond_mem q) (f.2 ⟨q,hq⟩ : ℕ))).unique hk ?_
  rw [inv_mul_cancel]
  exact Subgroup.one_mem _
end GridOK
end OAI.NumberTheory.RankCircuits.XL.Sys
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Sys.Reel -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open Auto Filter
open scoped Topology
open Iw Module

variable (p : Primes) (H : Type) [AddCommGroup H]
  [Module ℤ_[p] H] [DistribMulAction GA H] [SMulCommClass GA ℤ_[p] H]
  (Q : Finset Primes)

def roll : GA →* End ℤ_[p] H :=
  DistribMulAction.toModuleEnd ℤ_[p] H

def reel : Kq p →* End ℤ_[p] H := (roll p H).comp (hereK p)

def facet (q : Q) : End ℤ_[p] H := roll p H (jewel q)

abbrev spins := gust (reel p H) (facet p H Q)

variable {H}

lemma roll_smul (g : GA) (x : H) : roll p H g x = g • x := rfl
lemma reel_smul (k : Kq p) (x : H) : reel p H k x = hereK p k • x := rfl
lemma facet_smul (q : Q) (x : H) : facet p H Q q x = jewel q • x := rfl

lemma spins_inl (i : Fin 3) (x : H) :
    spins p H Q (.inl i) x = hereK p (gen p i) • x - x := rfl

lemma spins_inr (q : Q) (x : H) :
    spins p H Q (.inr q) x = jewel q • x - x := rfl

lemma ball_iff (n) (x : H) : FixedBall (reel p H) n x ↔ Stable p (ball p n) x := Iff.rfl

variable {p Q}

lemma reel_spin [AdSmooth H] (ct : ∀ x : H, Centered x)
    (tor : ∀ x : H, ∃ n : ℕ, p.val ^ n • x = 0) :
    Spin (reel p H) where
  torsion := tor
  smooth x := by
    obtain ⟨n,-,hx⟩ := some_ball p x 0
    exact ⟨n,hx⟩
  center u x := (ct x).stable_center p _ (GL2.scalar_mem_center u)

lemma commute_hereK_ne {q r : Primes} (ne : q ≠ r) (g : Kq q) (k : Kq r) :
    Commute (hereK q g) (hereK r k) :=
  commute_hereG_ne ne (kin _ _) (kin _ _)

lemma commute_jewel (q r : Primes) : Commute (jewel q) (jewel r) := by
  rcases eq_or_ne q r with rfl | ne
  · exact Commute.refl _
  exact commute_hereK_ne ne _ _

lemma reel_diamonds (hp : p ∉ Q) : Diamonds (reel p H) (facet p H Q) where
  pair _ _ := (commute_jewel _ _).map (roll p H)
  wheel i _ := (commute_hereK_ne (q := i) (r := p) (fun e => hp (e ▸ i.property)) _ _).map (roll p H)


lemma commute_spins {T : End ℤ_[p] H}
    (h : ∀ q, q = p ∨ q ∈ Q → ∀ k, Commute T (roll p H (hereK q k))) (i) :
    Commute T (spins p H Q i) :=
  commute_gust (W := reel p H) (J := facet p H Q)
    (h p (.inl rfl)) (fun q => h _ (.inr q.2) _) i

lemma cool_relation {q : Primes} (qp : q ≠ p) (nq : q ∉ Q)
    {d : ℕ} {x y : H} (hx : Cool (spins p H Q) d x)
    (R : H → H → Prop) (r : R x y) (rz : ∀ z, R 0 z → z = 0)
    (rp : ∀ {x y}, R x y → R (p.val • x) (p.val • y))
    (rd : ∀ {x y}, R x y → ∀ l ≠ q, ∀ k,
      R (hereK l k • x - x) (hereK l k • y - y)) :
    Cool (spins p H Q) d y := by
  refine hx.transfer R r (rz _) rp ?_
  intro a b v i
  right
  refine ⟨i, ?_⟩
  cases i with
  | inl j => exact rd v p qp.symm _
  | inr l => exact rd v l (fun e => nq (e ▸ l.2)) _

lemma cool_shift {q : Primes} (qp : q ≠ p) (nq : q ∉ Q)
    {d : ℕ} {x : H} (hx : Cool (spins p H Q) d x) (g : Gq q) :
    Cool (spins p H Q) d (hereG q g • x) := by
  rw [← roll_smul p]
  refine hx.map (commute_spins fun l hl k => ?_)
  have ne : q ≠ l := by rintro rfl; exact hl.elim qp nq
  exact (commute_hereG_ne ne g (kin l k)).map (roll p H)

lemma map_reel {Y : Type} [AddCommGroup Y] [Module ℤ_[p] Y]
    [DistribMulAction GA Y] [SMulCommClass GA ℤ_[p] Y]
    (f : H →+ Y) (hf : ∀ (g : GA) x, f (g • x) = g • f x)
    {d : ℕ} {x : H} (hx : Cool (kPieces (reel p H)) d x) :
    Cool (kPieces (reel p Y)) d (f x) := by
  refine hx.transfer (fun x y => f x = y) rfl ?_ ?_ ?_
  · rintro _ rfl; exact map_zero _
  · rintro _ _ rfl; exact map_nsmul ..
  rintro x _ rfl i
  refine .inr ⟨i, ?_⟩
  change f (hereK p _ • x - x) = hereK p _ • f x - f x
  rw [map_sub, hf]

variable (p Q)

lemma roll_stones (n) (s : Stones p n Q) (l) :
    roll p H (ig (stones s l)) = jprod (facet p H Q) l (fun i => s i) := by
  simp [stones, jprod, map_list_prod, facet, jewel, Function.comp_def]

lemma reel_norm (n) (x : H) :
    orderedNorm (reel p H) (facet p H Q) (p.val ^ n) (row Q) x =
      ∑ e : Slots p n Q, ig (grid e) • x := by
  rw [orderedNorm, LinearMap.sum_apply]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [grid, ← roll_smul p, map_mul, ig_single, map_mul, roll_stones]
  rfl

variable {p Q}

lemma GridOK.sail {n} (ok : GridOK p n Q) (ct : ∀ x : H, Centered x)
    (L : Level) (M : Submodule ℤ_[p] H)
    (mh : ∀ x ∈ M, Fixed (blank p (dress Q (p.val ^ n) L)) x)
    (lift : ∀ x ∈ M, Fixed (hiGrid p Q L) x → p.val • x = 0 →
      ∃ v ∈ M, Fixed (loGrid p n Q L) v ∧ p.val ^ (n+1) • v = 0 ∧
        p.val ^ n • (∑ e : Slots p n Q, ig (grid e) • v) = x) :
    Sail (reel p H) (facet p H Q) n M := by
  intro x mx k a j
  have hi : Fixed (hiGrid p Q L) x := by
    refine (fixed_plug (ct _)).mpr ⟨?_,a⟩
    rw [rim, ← dress_blank ok.np]
    exact undress (L := blank p L) ok.ord ok.dv (by rw [dress_blank ok.np]; exact mh x mx)
      (fun q hq => j ⟨q,hq⟩)
  obtain ⟨v, mv, lo, kv, e⟩ := lift x mx hi k
  obtain ⟨lv,bv⟩ := (fixed_plug (ct _)).mp lo
  rw [← dress_blank ok.np] at lv
  refine ⟨v,mv,kv,bv, fun i => ?_, row Q, row_nodup _, row_cover _, by rw [reel_norm, e]⟩
  rw [facet, ← map_pow]
  exact dressed_pow lv i.2 (ok.dv _ i.2)
end OAI.NumberTheory.RankCircuits.XL.Sys
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Sys.Navigate -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology
open Patch

variable {p : Primes} {b : Bay p} {goal N}
variable (H : Type) [AddCommGroup H] [Module ℤ_[p] H]
  [DistribMulAction GA H] [SMulCommClass GA ℤ_[p] H]


abbrev Harbor (L : Level) (U : Finset Primes) :=
  fixedSpace ℤ_[p] H (blank p (rim U L))

variable {H}

omit [DistribMulAction GA H] [SMulCommClass GA ℤ_[p] H] in
lemma visible_mono {tr : GQ → End ℤ_[p] H} {M P : Submodule ℤ_[p] H}
    {a : Anchor p} {W : Packet a}
    (le : M ≤ P) (h : Visible tr M W) : Visible tr P W := by
  intro ε hε
  obtain ⟨s,sub,test⟩ := h ε hε
  exact ⟨s,fun _ m => le (sub _ m),test⟩


structure Sounding (b : Bay p) (tr : GQ → End ℤ_[p] H)
    (heard : Level → b.packets → Prop) : Prop where
  centered (x : H) : Centered x
  spring {S R L} : Shore p S R L →
    Spring b.anchor S R (reel p H) tr (Harbor H L)
  visible {L} : Calm p L → ∀ {W}, heard L W →
    Visible tr (fixedSpace ℤ_[p] H L) W

  spectral {L} : Calm p L → ∀ x : H, Fixed L x →
    ∃ s : Finset b.packets, (∀ W ∈ s, heard L W) ∧ Supported tr s x
  good {L} : Calm p L → ∀ {W}, heard L W → ∀ q ≠ p, L q = ⊤ → W.Ur q
  typhoon {T L f k} {V : b.packets} :
    Typhoon T L f k V → heard L V → ∃ W, heard L W ∧ After T f k W

variable {tr : GQ → End ℤ_[p] H} {heard : Level → b.packets → Prop}

lemma Sounding.extract [AdSmooth H] (s : Sounding b tr heard)
    {L : Level} (sl : Stock L) {Z : b.packets}
    (vis : Visible tr (fixedSpace ℤ_[p] H (blank p L)) Z)
    (f : Script p) (hf : page Z f ≠ 0) :
    ∃ n ≥ 2, ∃ W, heard (plug p n L) W ∧ page W f ≠ 0 := by
  by_contra no
  obtain ⟨t,sub,test⟩ := vis _ (norm_pos_iff.mpr hf)
  apply lt_irrefl _ (test f ?_)
  intro x hx
  obtain ⟨n,hn,fx⟩ := some_plug (show Fixed (blank p L) x from sub x hx) (s.centered x) 2
  obtain ⟨u,here,act⟩ := s.spectral (sl.calm _ hn) x fx
  exact act f (fun W hw => by_contra fun nz => no ⟨n,hn,W,here W hw,nz⟩)

namespace Voyage

variable [Inertia] [AdSmooth H] (v : Voyage b goal N)

lemma embark (s : Sounding b tr heard)
    (vis : Visible tr (Harbor H v.L v.sourceU) v.Z) :
    ∃ W : b.packets, Endpt v.R W v.sourceU ∧
      Visible tr (Harbor H v.L v.sourceU) W ∧ v.Tracks W v.Y := by
  rcases v.zone.prime with hp|hp
  · obtain ⟨f,sel⟩ := v.selector
    have st : Stock (rim v.sourceU v.L) := dress_stock v.stock
    obtain ⟨n,hn,V,hV,nz⟩ := s.extract st vis f ((sel v.Z).mpr (fun _ _ => rfl))
    obtain ⟨k,data,done⟩ := v.three hp hn ((sel V).mp nz)
    obtain ⟨W,hW,new⟩ := s.typhoon data hV
    have vw := s.visible (st.calm p hn) hW
    refine ⟨W, ?_, visible_mono ?_ vw, done W new⟩
    · refine ⟨v.source_end.sub, ?_, fun q hr hu => ?_, ?_⟩
      · simp [v.source_empty hp]
      · apply s.good (st.calm p hn) hW q (v.shore.ne hr)
        rw [plug_ne _ _ (v.shore.ne hr), rim_out hu, v.clear hr]
      · simp [v.source_empty hp]
    · intro x hx
      exact Fixed.mono hx (blank_le_plug _ _ _)
  · exact ⟨v.Z,v.source_end,vis,v.five hp⟩

theorem navigate [Standard] (s : Sounding b tr heard)
    (vis : Visible tr (Harbor H v.L v.sourceU) v.Z) :
    Sun (reel p H) tr (Harbor H v.L v.targetU) v.Y := by
  obtain ⟨W,e,d,t⟩ := v.embark s vis
  exact Standard.lift v.zone (s.spring v.shore) e d v.target_end v.target.solid v.good
    (fun q hs hr qp => t q (v.mem_locked.mpr ⟨hs,hr,qp⟩))


theorem sunshine [Standard] (s : Sounding b tr heard)
    (vis : Visible tr (Harbor H v.L v.sourceU) v.Z) :
    ∃ M : ℕ, M ≠ 0 ∧ ∃ C : ℕ, ∀ m : ℕ, ∃ x : H,
      Fixed (blank p (Level.full M)) x ∧ addOrderOf x = p.val ^ m ∧
      Iw.Cool (Iw.kPieces (reel p H)) (C*m) x ∧ Eigen tr goal.tr x := by
  obtain ⟨C,sun⟩ := v.navigate s vis
  have g : Stock (rim v.targetU v.L) := dress_stock v.stock
  obtain ⟨M,nz,le⟩ := g.good.exists_full
  refine ⟨M,nz,C,fun m => ?_⟩
  obtain ⟨x,hx,e,c,h⟩ := sun m
  refine ⟨x,Fixed.mono hx (blank_mono _ le),e,c,fun t => ?_⟩
  rw [h t, ownTr, v.target.tr, unink_ink]
end Voyage
end OAI.NumberTheory.RankCircuits.XL.Sys
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Sys.Sensor -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Module

open Filter
open scoped Topology

variable {R L M : Type} [CommRing R] [Field L] [Algebra R L]
  [AddCommGroup M] [Module R M] [TopologicalSpace R] [TopologicalSpace L]


structure Sense (S : Submodule R M) : Prop where
  smooth : ∀ x ∈ S, ∀ r : R, ∀ᶠ s in 𝓝 r, s • x = r • x
  fg : Module.Finite R (End R S)

variable [CompactSpace R] [ContinuousSMul R L] [ContinuousAdd L] {S : Submodule R M}

lemma Sense.small (hS : Sense S) (l : End R S →ₗ[R] L) {U : Set L} (hU : U ∈ 𝓝 0) :
    ∃ xs : Finset S, ∀ f : End R S, (∀ v ∈ xs, f v = 0) → l f ∈ U := by
  have := hS.fg
  obtain ⟨n, b, hb⟩ := Module.Finite.exists_fin (R := R) (M := End R S)
  obtain ⟨V, hVU, hV, hV0⟩ := mem_nhds_iff.mp hU
  let w (a : Fin n → R) := ∑ i, a i • b i
  have lc : Continuous (fun a => l (w a)) := by
    simp only [w, map_sum, map_smul]
    fun_prop
  let hit (v : S) := {a | w a v ≠ 0}
  have ho (v : S) : IsOpen (hit v) := by
    refine isOpen_iff_mem_nhds.mpr fun a ha => ?_
    have h : ∀ᶠ d in 𝓝 a, ∀ i, d i • b i v = a i • b i v := by
      refine eventually_all.mpr fun i => ?_
      filter_upwards [((continuous_apply i).tendsto a).eventually (hS.smooth (b i v) (b i v).property (a i))] with _ hr
      exact Subtype.ext hr
    filter_upwards [h] with d hd
    have : w d v = w a v := by simp [w, hd]
    exact show w d v ≠ 0 by rw [this]; exact ha

  have hc : IsCompact {a | l (w a) ∉ V} := (hV.preimage lc).isClosed_compl.isCompact
  have hcover : {a | l (w a) ∉ V} ⊆ ⋃ v : S, hit v := by
    intro a ha
    by_contra! ht
    have : w a = 0 := by
      ext v : 1
      by_contra he
      exact ht (Set.mem_iUnion.mpr ⟨v, he⟩)
    exact ha (by rw [this, map_zero]; exact hV0)
  obtain ⟨xs, hx⟩ := hc.elim_finite_subcover hit ho hcover
  refine ⟨xs, fun f hf => hVU ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a, w a = f :=
    (Submodule.mem_span_range_iff_exists_fun R).mp (hb ▸ Submodule.mem_top)
  by_contra ha
  obtain ⟨v, hv⟩ := Set.mem_iUnion.mp (@hx a ha)
  obtain ⟨hv, hv'⟩ := Set.mem_iUnion.mp hv
  exact hv' (hf v hv)

local instance {R L M : Type} [CommRing R] [Field L] [Algebra R L] [AddCommGroup M] [Module R M] : Module R (Wave R L M) := Wave.deck
local instance {R L M : Type} [CommRing R] [Field L] [Algebra R L] [AddCommGroup M] [Module R M] : IsScalarTower R L (Wave R L M) := Wave.tower
local instance {R L M : Type} [CommRing R] [Field L] [Algebra R L] [AddCommGroup M] [Module R M] : SMulCommClass L R (Wave R L M) := Wave.deck_comm
local instance {R L M : Type} [CommRing R] [Field L] [Algebra R L] [AddCommGroup M] [Module R M] : SMulCommClass R L (Wave R L M) := Wave.deck_comm'


def strokes (x : Wave R L M) (hx : x ∈ Wave.overSub L S) :
    End R S →ₗ[R] Wave R L M where
  toFun f := Wave.send L S.subtype (Wave.act L f (Wave.restr x hx))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [TopologicalSpace R] [TopologicalSpace L] [CompactSpace R] [ContinuousSMul R L]
  [ContinuousAdd L] in
lemma strokes_apply (x : Wave R L M) (hx : x ∈ Wave.overSub L S) (f : End R M)
    (hf : ∀ v ∈ S, f v ∈ S) :
    strokes x hx (f.restrict hf) = Wave.act L f x := rfl

lemma Sense.listen (hS : Sense S) {x : Wave R L M} (hx : x ∈ Wave.overSub L S)
    (l : Wave R L M →ₗ[L] L) {U : Set L} (hU : U ∈ 𝓝 0) :
    ∃ xs : Finset M, (∀ v ∈ xs, v ∈ S) ∧
      ∀ f : End R M, (∀ v ∈ S, f v ∈ S) →
        (∀ v ∈ xs, f v = 0) → l (Wave.act L f x) ∈ U := by
  classical
  obtain ⟨xs, hx'⟩ := hS.small ((l.restrictScalars R).comp (strokes x hx)) hU
  refine ⟨xs.image Subtype.val, ?_, fun f hf h => hx' (f.restrict hf)
    (fun _ hv => Subtype.ext (h _ (Finset.mem_image_of_mem _ hv)))⟩
  intro v hv
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hv
  exact v.property

lemma Sense.listen_eigen (hS : Sense S) {x : Wave R L M}
    (hx : x ∈ Wave.overSub L S) (hne : x ≠ 0)
    {U : Set L} (hU : U ∈ 𝓝 0) :
    ∃ xs : Finset M, (∀ v ∈ xs, v ∈ S) ∧
      ∀ (f : End R M) (a : L), (∀ v ∈ S, f v ∈ S) →
        (∀ v ∈ xs, f v = 0) → Wave.act L f x = a • x → a ∈ U := by
  obtain ⟨l, hl⟩ := Projective.exists_dual_eq_one L hne
  obtain ⟨xs, hxs, hb⟩ := hS.listen hx l hU
  refine ⟨xs, hxs, fun f a hf hz he => ?_⟩
  have := hb f hf hz
  rwa [he, map_smul, hl, smul_eq_mul, mul_one] at this


lemma Sense.closure [T1Space L] (hS : Sense S) {x : Wave R L M}
    (hx : x ∈ Wave.overSub L S) {f : End R M} (hf : ∀ v ∈ S, f v ∈ S)
    {P : Submodule L (Wave R L M)}
    (h : ∀ xs : Finset M, (∀ v ∈ xs, v ∈ S) →
      ∃ g : End R M, (∀ v ∈ S, g v ∈ S) ∧
        (∀ v ∈ xs, g v = f v) ∧ Wave.act L g x ∈ P) :
    Wave.act L f x ∈ P := by
  by_contra hn
  obtain ⟨l, hn, hl⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  obtain ⟨xs, hxs, hb⟩ := hS.listen hx l (compl_singleton_mem_nhds hn.symm)
  obtain ⟨g, hg, hfg, he⟩ := h xs hxs
  apply hb (f - g) (fun _ hv => S.sub_mem (hf _ hv) (hg _ hv))
    (fun _ hv => sub_eq_zero.mpr (hfg _ hv).symm)
  have hm := Submodule.mem_map_of_mem (f := l) he
  rw [hl, Submodule.mem_bot] at hm
  rw [map_sub, LinearMap.sub_apply, map_sub, hm, sub_zero]; rfl

omit [TopologicalSpace L] [CompactSpace R] [ContinuousSMul R L] [ContinuousAdd L] in
lemma Sense.finite_orbit (hS : Sense S) {x : Wave R L M} (hx : x ∈ Wave.overSub L S) :
    ∃ P : Submodule L (Wave R L M), Module.Finite L P ∧ x ∈ P ∧ P ≤ Wave.overSub L S ∧
      ∀ f : End R M, (∀ v ∈ S, f v ∈ S) → ∀ y ∈ P, Wave.act L f y ∈ P := by
  have := hS.fg
  let Q := LinearMap.range (strokes x hx)
  have hQ : Q.FG := Module.Finite.iff_fg.mp inferInstance
  refine ⟨Submodule.span L ↑Q, Module.Finite.iff_fg.mpr hQ.span,
    Submodule.subset_span (show x ∈ Q from ⟨1, rfl⟩), Submodule.span_le.mpr ?_, ?_⟩
  · rintro _ ⟨f, rfl⟩ b
    exact (f _).property
  · intro f hf
    have : Submodule.span L ↑Q ≤ (Submodule.span L ↑Q).comap (Wave.act L f) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨g, rfl⟩
      exact Submodule.subset_span (s := (Q : Set (Wave R L M)))
        ⟨f.restrict hf * g, rfl⟩
    exact fun _ hy => this hy
end OAI.NumberTheory.RankCircuits.XL.Sys
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Sys.Mist -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Module

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

def Mist (f : End R M) (a : R) : Prop :=
  ∀ x, ∃ n : ℕ, ((f - a • 1)^n) x = 0

namespace Mist

variable {f : End R M} {a b : R}

lemma ker (h : Mist f a) (hba : IsUnit (b - a)) {x}
    (hx : f x = b • x) : x = 0 := by
  have e (n : ℕ) : ((f - a • 1)^n) x = (b - a)^n • x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', End.mul_apply, ih, map_smul]
      simp [hx, ← sub_smul, smul_smul, mul_comm]
  obtain ⟨n, hn⟩ := h x
  rw [e] at hn
  exact (hba.pow n).smul_eq_zero.mp hn

lemma injective (h : Mist f a) (hba : IsUnit (b - a)) :
    Function.Injective (f - b • 1 : End R M) :=
  (injective_iff_map_eq_zero _).mpr fun _ hx => h.ker hba (sub_eq_zero.mp hx)

lemma surjective (h : Mist f a) (hba : IsUnit (b - a)) :
    Function.Surjective (f - b • 1 : End R M) := by
  intro x
  let S := LinearMap.range (f - b • 1)
  change x ∈ S
  obtain ⟨n, hn⟩ := h x
  induction n generalizing x with
  | zero =>
    rw [pow_zero, End.one_apply] at hn
    rw [hn]; exact S.zero_mem
  | succ n ih =>
    rw [pow_succ, End.mul_apply] at hn
    have hm := S.sub_mem (ih _ hn) (show (f - b • 1) x ∈ S from ⟨x, rfl⟩)
    have hm' : (b - a) • x ∈ S := by simpa [sub_smul] using hm
    obtain ⟨u, hu⟩ := hba
    rw [← hu] at hm'
    have e := S.smul_mem (u⁻¹ : Rˣ).val hm'
    rwa [← mul_smul, u.inv_mul, one_smul] at e

private lemma powered {u v : End R M} (hc : Commute u v) {x}
    (hx : u x = v x) (n : ℕ) : (u^n) x = (v^n) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', End.mul_apply, ih, ← End.mul_apply, (hc.pow_right n).eq,
      End.mul_apply, hx, ← End.mul_apply, pow_succ]

lemma via (h : ∀ x, ∃ (g : End R M) (c : R), Commute f g ∧ f x = g x ∧ a • x = c • x ∧
    ∃ n : ℕ, ((g - c • 1)^n) x = 0) : Mist f a := by
  intro x
  obtain ⟨g, c, hc, hx, he, n, hn⟩ := h x
  refine ⟨n, (powered ?_ ?_ n).trans hn⟩
  · exact (hc.sub_left ((Commute.one_left _).smul_left _)).sub_right
      ((Commute.one_right _).smul_right _)
  · simp [hx, he]

lemma common (h : Mist f a) (xs : Finset M) :
    ∃ n : ℕ, ∀ x ∈ xs, ((f - a • 1)^n) x = 0 := by
  choose n hn using h
  refine ⟨xs.sup n, fun x hx => ?_⟩
  have le : n x ≤ xs.sup n := Finset.le_sup hx
  rw [← Nat.sub_add_cancel le, pow_add, End.mul_apply, hn, map_zero]

local instance {R L M : Type} [CommRing R] [Field L] [Algebra R L] [AddCommGroup M] [Module R M] : Module R (Wave R L M) := Wave.deck
local instance {R L M : Type} [CommRing R] [Field L] [Algebra R L] [AddCommGroup M] [Module R M] : IsScalarTower R L (Wave R L M) := Wave.tower

lemma near [TopologicalSpace R] [CompactSpace R] {L : Type} [NormedField L] [Algebra R L]
    [ContinuousSMul R L] (h : Mist f a) {S} (hS : Sense S)
    (hf : ∀ v ∈ S, f v ∈ S)
    {x : Wave R L M} (hx : x ∈ Wave.overSub L S) (hne : x ≠ 0)
    {α : L} (he : Wave.act L f x = α • x) :
    ‖α - algebraMap R L a‖ < 1 := by
  let u := f - a • 1
  have hs (n : ℕ) : ∀ v ∈ S, (u^n) v ∈ S := by
    induction n with
    | zero => rw [pow_zero]; exact fun _ hv => hv
    | succ n ih =>
      rw [pow_succ]; exact fun _ hv => ih _ (S.sub_mem (hf _ hv) (S.smul_mem _ hv))
  have hu : Wave.act L u x = (α - algebraMap R L a) • x := by
    rw [sub_smul, algebraMap_smul, ← he]
    rfl
  obtain ⟨xs, -, hb⟩ := hS.listen_eigen hx hne (Metric.ball_mem_nhds _ zero_lt_one)
  obtain ⟨n, hn⟩ := h.common xs
  have hpow (k : ℕ) : Wave.act L (u^k) x = (α - algebraMap R L a)^k • x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', map_mul, End.mul_apply, ih, map_smul, hu,
        smul_smul, pow_succ]
  have := hb _ _ (hs n) hn (hpow n)
  rw [Metric.mem_ball, dist_zero_right, norm_pow] at this
  exact lt_of_not_ge fun h' => this.not_ge (one_le_pow₀ h')

end Mist

open Filter
open scoped Topology


lemma Sense.continuous_eigen [TopologicalSpace R] [CompactSpace R]
    {L : Type} [NormedField L] [Algebra R L] [ContinuousSMul R L]
    {G : Type} [TopologicalSpace G]
    {S : Submodule R M} (hS : Sense S)
    (u : G → End R M) (hs : ∀ g, ∀ v ∈ S, u g v ∈ S)
    (hu : ∀ v g, ∀ᶠ k in 𝓝 g, u k v = u g v)
    {x : Wave R L M} (hx : x ∈ Wave.overSub L S) (hne : x ≠ 0)
    {a : G → L} (he : ∀ g, Wave.act L (u g) x = a g • x) :
    Continuous a := by
  refine continuous_iff_continuousAt.mpr fun g => Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨xs, -, hb⟩ := hS.listen_eigen hx hne (Metric.ball_mem_nhds _ hε)
  have hall : ∀ᶠ k in 𝓝 g, ∀ v ∈ xs, u k v = u g v :=
    (eventually_all_finset xs).mpr fun v _ => hu v g
  filter_upwards [hall] with k hk
  have := hb (u k - u g) (a k - a g)
    (fun _ hv => S.sub_mem (hs _ _ hv) (hs _ _ hv))
    (fun _ hv => sub_eq_zero.mpr (hk _ hv))
    (by rw [map_sub, LinearMap.sub_apply, he, he, sub_smul])
  rwa [Metric.mem_ball, dist_zero_right, ← dist_eq_norm] at this
end OAI.NumberTheory.RankCircuits.XL.Sys
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Sys.Sonar -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology

variable {p : Primes} {L : Level}

lemma Calm.tame (c : Calm p L) : TameLevel p L :=
  ⟨c.good, c.central, c.neat⟩

lemma chi_continuous (p : Primes) : Continuous (chi p) :=
  Units.continuous_val.comp (continuous_cycl p)

namespace Bay
variable (b : Bay p)

section
variable [Width]

lemma floats (x : b.H) : Floats p x := SymH.torsion x

lemma light (S : Submodule ℤ_[p] b.H) (g : L.Good) (h : S ≤ b.pier L) :
    Light p S where
  torsion x := by
    obtain ⟨n,e⟩ := b.floats x
    exact ⟨n,Subtype.ext e⟩
  fin := ((SymH.finite _ _ g 1).preimage Subtype.val_injective.injOn).subset <| by
    intro x hx
    change p.val • x = 0 at hx
    refine ⟨h x.property, ?_⟩
    rw [pow_one]
    exact congrArg Subtype.val hx

lemma smooth (x : b.H) (g : GQ) :
    ∀ᶠ f in 𝓝 g, b.tr f x = b.tr g x := by
  filter_upwards [salt_smooth x g, (continuous_inv.tendsto g).eventually (salt_smooth x g⁻¹),
    ((chi_continuous p).tendsto g).eventually
      ((b.floats (g⁻¹ • x)).smooth (chi p g))] with f h k e
  rw [tr_apply, tr_apply, h, k, e]

variable {b} {S : Submodule ℤ_[p] b.H}

lemma Post.light (h : b.Post S) : Light p S :=
  have ⟨_,g,l⟩ := h.level
  b.light _ g l

lemma Post.sense (h : b.Post S) : Sense S :=
  ⟨fun x _ => (b.floats x).smooth, h.light.hom_finite h.light⟩

end

include b
lemma large : 2 < p.val := b.anchor.three_le

lemma odd : Odd p.val := p.property.odd_of_ne_two b.large.ne'


lemma tr_hec (g : GQ) (q : Primes) (x : b.H) :
    b.tr g (Hec q x) = Hec q (b.tr g x) := map_Hec _ _ (b.tr_ga _) _

lemma tr_conj_smul (f g : GQ) (x : b.H) :
    b.tr (f*g*f⁻¹) (f • x) = f • b.tr g x := by
  have : chi p (f*g*f⁻¹) = chi p g := by
    rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]
  simp only [tr_apply, this, mul_inv_rev, inv_inv, mul_smul, inv_smul_smul, smul_add]
  rw [smul_comm f (chi p g)]

variable [Chebot] [Cofree]

lemma cofree : CofreeLaws p b.seed.trFr :=
  Cofree.laws b.odd b.diagnostic

lemma spills (c : Calm p L) : Spills (b.pier L) :=
  fun _ hx => by simpa only [pow_one] using! b.cofree.divisible c.tame 1 hx

lemma divide {q} (h : q ≠ p) {x : b.H} (hx : Sph q x)
    {n : ℕ} (hn : n ≠ 0) : ∃ y : b.H, Sph q y ∧ n • y = x := by
  obtain ⟨L,c,f⟩ := some_calm p x.centered
  have c' : Calm p (L.set q ⊤) := c.set h isOpen_univ le_top

  obtain ⟨y,fy,e⟩ := (b.spills c').by_nat hn (f.set hx)
  exact ⟨y,Fixed.sph fy (by simp),e⟩

variable [Sea]

lemma es {q} (h : q ≠ p) {x : b.H} (hx : Sph q x) :
    b.tr (Fr q) x = Hec q x := by
  obtain ⟨n,c⟩ := b.ice h
  obtain ⟨y,hy,rfl⟩ := b.divide h hx c.pos.ne'
  rw [map_nsmul, Hec_smul, tr_apply, chi_Fr h, Nat.cast_smul_eq_nsmul]
  have e := c.es y hy
  rw [SymH.centered _ _ (Zq_mem_center q), smul_sub] at e
  exact (sub_eq_zero.mp e).symm

lemma es_conj {q} (h : q ≠ p) (s : GQ) {x : b.H} (hx : Sph q x) :
    b.tr (conjFr q s) x = Hec q x := by
  rw [← smul_inv_smul s x, conjFr, tr_conj_smul, b.es h (hx.smul _), Hec_smul (r := s)]

variable [Width]



lemma replace (g : GQ) (xs : Finset b.H) {P : GQ → Prop} (hP : ∀ᶠ f in 𝓝 g, P f)
    {Q : Primes → Prop} (hQ : ∀ᶠ q in cofinite, Q q) :
    ∃ q s, P (conjFr q s) ∧ Q q ∧
      (∀ x ∈ xs, b.tr g x = Hec q x) ∧
      (∀ x ∈ xs, b.tr g x = b.tr (Fr q) x) := by
  have h : ∀ᶠ f in 𝓝 g, ∀ x ∈ xs, b.tr f x = b.tr g x :=
    (eventually_all_finset _).mpr fun x _ => b.smooth x g
  have k : ∀ᶠ q in cofinite, ∀ x ∈ xs, Sph q x :=
    (eventually_all_finset _).mpr fun x _ => eventually_sph x
  obtain ⟨q,s,⟨hp,e⟩,⟨hq,ne⟩,sph⟩ := choose_conjFr g (hP.and h)
    ((hQ.and (eventually_cofinite_ne p)).and k)
  have he x hx := (e x hx).symm.trans (b.es_conj ne s (sph x hx))
  exact ⟨q,s,hp,hq,he,fun x hx => (he x hx).trans (b.es ne (sph x hx)).symm⟩

lemma replace_hec (g : GQ) (xs : Finset b.H)
    {Q : Primes → Prop} (hQ : ∀ᶠ q in cofinite, Q q) :
    ∃ q, Q q ∧ ∀ x ∈ xs, b.tr g x = Hec q x :=
  have ⟨q,_,_,hq,e,_⟩ := b.replace g xs (eventually_true _) hQ
  ⟨q,hq,e⟩

lemma replace_Fr (g : GQ) (xs : Finset b.H)
    {Q : Primes → Prop} (hQ : ∀ᶠ q in cofinite, Q q) :
    ∃ q, Q q ∧ ∀ x ∈ xs, b.tr g x = b.tr (Fr q) x :=
  have ⟨q,_,_,hq,_,e⟩ := b.replace g xs (eventually_true _) hQ
  ⟨q,hq,e⟩

lemma ringing : Ringing b.current (chi p) := by
  classical
  intro g f
  refine LinearMap.ext fun x => ?_
  obtain ⟨q,-,e⟩ := b.replace_hec g {x, f • x} (eventually_true _)
  change b.tr g (f • x) = f • b.tr g x
  rw [e _ (by simp), e x (by simp), Hec_smul]

lemma replace_seed (g : GQ) (xs : Finset b.H) {X : Type} [AddCommGroup X] [Module ℤ_[p] X]
    {z : X} (hz : Floats p z) {Q : Primes → Prop} (hQ : ∀ᶠ q in cofinite, Q q) :
    ∃ q, Q q ∧ (∀ x ∈ xs, b.tr g x = Hec q x) ∧
      b.seed.tr g • z = b.seed.trFr q • z := by
  obtain ⟨q,s,t,hq,e,-⟩ := b.replace g xs
    ((b.seed.continuous_tr.tendsto g).eventually (hz.smooth _)) hQ
  rw [conjFr, b.seed.tr_conj] at t
  exact ⟨q,hq,e,t.symm⟩

lemma mist (g : GQ) : Mist (b.tr g) (b.seed.tr g) := by
  classical
  apply Mist.via
  intro x
  obtain ⟨q,hq,e,t⟩ := b.replace_seed g {x} (b.floats x) x.localized
  exact ⟨HecL q ℤ_[p], b.seed.trFr q, LinearMap.ext (b.tr_hec g q), e _ (by simp), t, hq⟩

lemma awake : Awake b.current := by
  refine awake_of_commutator conjInf b.anchor.h (w := clang b.anchor) rfl
    (clang_killed _ (chi p)) ?_
  intro x e
  refine (b.mist _).ker (b := 2) (by simpa using b.clang_unit.neg) ?_
  exact e.trans (two_smul ..).symm
end Bay
end OAI.NumberTheory.RankCircuits.XL.Sys
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Sys.Alternating -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology

open Fiber

variable {p q l : Primes}

lemma transfer_det (i) : (Hecke.transfer l i).det = uniformizer l := by
  cases i <;> simp [Hecke.transfer, Hecke.alpha, Hecke.beta]

namespace Bay
variable (b : Bay p)

lemma in_alt (ne : q ≠ l) {x : b.H} (hx : Inert q x) :
    Hec l (Hec l x) - (l.val + 1) • (l.val + 1) • x ∈ Alt q b.H := by
  have cnt (y : b.H) : (l.val+1) • y = ∑ _ : Option (Fin l.val), y := by simp
  rw [Hec_formula, Hec_formula, cnt x, cnt, ← Finset.sum_sub_distrib]
  refine (Alt q b.H).sum_mem fun i _ => ?_
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine (Alt q b.H).sum_mem fun j _ => ?_
  let z := (GL2.scalar (uniformizer l))⁻¹
  have zfix : hereG l z • x = x := by
    rw [map_inv, inv_smul_eq_iff]
    exact (x.centered _ (Zq_mem_center l)).symm
  have d := Alt.diff (g := hereG l (Hecke.transfer l i * Hecke.transfer l j * z))
    (evG_hereG_ne ne _) ?_ hx
  · rwa [map_mul, map_mul, mul_smul, zfix, mul_smul] at d
  intro r
  by_cases h : r = l
  · subst r
    simp [transfer_det, z, sq]
  · simp [h]

variable [Sea] [Chebot] [Width] [Cofree]

lemma unroll (lp : l ≠ p) (a : ℤ_[p]) (ha : IsUnit (b.seed.trFr l - a))
    {x : b.H} (hx : Inert q x) (sx : Sph l x) :
    ∃ y, Inert q y ∧ Sph l y ∧ Hec l y - a • y = x := by
  have u : IsUnit (a - b.seed.tr (Fr l)) := by simpa using! ha.neg
  have m := b.mist (Fr l)
  obtain ⟨y,e⟩ := m.surjective u x
  change b.tr _ y - a • y = x at e
  have sy : Sph l y := by
    intro k _
    apply m.injective u
    change b.tr _ _ - a • hereK l k • y = b.tr _ _ - a • y
    rw [tr_ga, ← smul_comm (hereK l k) a y, ← smul_sub, e, sx.eq]
  refine ⟨y, fun t h => ?_, sy, (b.es lp sy) ▸ e⟩
  apply m.injective u
  change b.tr _ _ - a • loc q t • y = b.tr _ _ - a • y
  have he : b.tr (Fr l) (loc q t • y) = loc q t • b.tr (Fr l) y :=
    b.ringing.move _ _ _
  rw [he, smul_comm a, ← smul_sub, e, hx t h]

lemma alt {x : b.H} (hx : Inert q x) : x ∈ Alt q b.H := by
  obtain ⟨l, ⟨hp,hm⟩, lp, lq, sx⟩ := ((b.skews knows).and_eventually
    ((eventually_cofinite_ne p).and ((eventually_cofinite_ne q).and (eventually_sph x)))).exists
  obtain ⟨_,hy,sy,rfl⟩ := b.unroll lp _ hp hx sx
  obtain ⟨z,hz,-,rfl⟩ := b.unroll lp _ hm hy sy
  rw [neg_smul, sub_neg_eq_add, Hec_add, Hec_smul, smul_add,
    ← sub_sub, add_sub_cancel_right, ← Nat.cast_succ,
    Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  exact b.in_alt lq.symm hz
end Bay
end OAI.NumberTheory.RankCircuits.XL.Sys
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Sys.Spectral -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Module

section Linear

variable {L M : Type} [Field L] [AddCommGroup M] [Module L M]


def Trim (f : End L M) (S : Submodule L M) : Prop :=
  ∀ (a : L) (x y : M), x ∈ S → y ∈ S → f x - a • x = y → f y = a • y → y = 0

private lemma split_single [IsAlgClosed L] {f : End L M} {S P : Submodule L M}
    (ht : Trim f S) [Module.Finite L P] (hPS : P ≤ S) (hf : ∀ x ∈ P, f x ∈ P) :
    P ≤ ⨆ a, P ⊓ f.eigenspace a := by
  let g : End L P := f.restrict hf
  suffices h : (⊤ : Submodule L P) ≤
      Submodule.comap P.subtype (⨆ a, P ⊓ f.eigenspace a) from
    fun x hx => @h ⟨x, hx⟩ Submodule.mem_top
  refine (g.iSup_maxGenEigenspace_eq_top.ge.trans (iSup_le ?_))
  intro a x hx
  obtain ⟨k, hk⟩ := (End.mem_maxGenEigenspace _ _ _).mp hx
  have hl : P ⊓ f.eigenspace a ≤ ⨆ a, P ⊓ f.eigenspace a :=
    le_iSup (fun a => P ⊓ f.eigenspace a) a
  refine hl ⟨x.property, End.mem_eigenspace_iff.mpr ?_⟩

  clear hx
  induction k generalizing x with
  | zero =>
    rw [pow_zero, End.one_apply] at hk
    simp [hk]
  | succ k ih =>
    rw [pow_succ, End.mul_apply] at hk
    exact sub_eq_zero.mp (ht a x _ (hPS x.property) (hPS (((g - a • 1) x).property)) rfl (ih hk))

lemma diagonalize [IsAlgClosed L] {ι : Type*} (D : ι → End L M) {S P C : Submodule L M}
    (ht : ∀ i, Trim (D i) S)
    (hc : ∀ i j, Commute (D i) (D j)) (he : ∀ x ∈ S, (∀ i, ∃ a : L, D i x = a • x) → x ∈ C)
    (hfg : P.FG) (hPS : P ≤ S) (hP : ∀ i, ∀ x ∈ P, D i x ∈ P) :
    P ≤ C := by
  induction P using (measure (fun P : Submodule L M => finrank L P)).wf.induction with
  | h P ih =>
    by_cases hall : ∀ i, ∃ a, P ≤ (D i).eigenspace a
    · intro x hx
      refine he x (hPS hx) fun i => ?_
      obtain ⟨a, ha⟩ := hall i
      exact ⟨a, End.mem_eigenspace_iff.mp (ha hx)⟩
    push Not at hall
    obtain ⟨i, hi⟩ := hall
    have := Module.Finite.of_fg hfg
    refine (split_single (ht i) hPS (hP i)).trans (iSup_le fun a => ?_)
    have hlt : P ⊓ (D i).eigenspace a < P :=
      lt_of_le_not_ge inf_le_left (fun h => hi a (h.trans inf_le_right))
    refine ih _ (Submodule.finrank_lt_finrank_of_lt hlt) (hfg.of_le hlt.le)
      (hlt.le.trans hPS) fun j x hx =>
        ⟨hP j _ hx.1, End.mapsTo_genEigenspace_of_comm (hc i j) a 1 hx.2⟩

end Linear

section Wave

variable {R L M : Type} [CommRing R] [Field L] [Algebra R L]
  [AddCommGroup M] [Module R M] [TopologicalSpace R] [TopologicalSpace L]
  [CompactSpace R] [ContinuousSMul R L] [ContinuousAdd L] [T1Space L] [IsAlgClosed L]
  {S : Submodule R M} {ι : Type*} {D : ι → End R M}


lemma Sense.spectral (hS : Sense S)
    (hc : ∀ i j, Commute (D i) (D j)) (hd : ∀ i, ∀ x ∈ S, D i x ∈ S)
    (A : Set ι) (ht : ∀ i ∈ A, Trim (Wave.act L (D i)) (Wave.overSub L S))
    (ha : ∀ i (xs : Finset M), (∀ v ∈ xs, v ∈ S) →
      ∃ j ∈ A, ∀ v ∈ xs, D j v = D i v)
    (C : Submodule L (Wave R L M))
    (he : ∀ (x : Wave R L M) (a : ι → L), x ∈ Wave.overSub L S → x ≠ 0 →
        (∀ i, Wave.act L (D i) x = a i • x) → x ∈ C) :
    Wave.overSub L S ≤ C := by
  intro x hx
  obtain ⟨P, hfg, hxP, hPS, hP⟩ := hS.finite_orbit hx

  refine diagonalize (C := C) (fun i : A => Wave.act L (D i.1)) (fun i => ht _ i.2)
    (fun i j => (hc i.1 j.1).map _) ?_ (Module.Finite.iff_fg.mp hfg) hPS
    (fun i => hP _ (hd i.1)) hxP
  intro y hy hay
  by_cases hz : y = 0
  · rw [hz]; exact C.zero_mem
  have hall (i) : ∃ a : L, a • y = Wave.act L (D i) y := by
    refine Submodule.mem_span_singleton.mp (hS.closure hy (hd i) fun xs hxs => ?_)
    obtain ⟨j, hj, hji⟩ := ha i xs hxs
    obtain ⟨a, haj⟩ := hay ⟨j, hj⟩
    exact ⟨D j, hd j, hji, Submodule.mem_span_singleton.mpr ⟨a, haj.symm⟩⟩
  choose a ha' using hall
  exact he y a hy hz fun i => (ha' i).symm

end Wave
end OAI.NumberTheory.RankCircuits.XL.Sys
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Sys.Radiance -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology

lemma ink_continuousSMul (p : Primes) : ContinuousSMul ℤ_[p] (QL p) := by
  constructor
  simp only [Algebra.smul_def]
  exact ((ink_continuous p).comp continuous_fst).mul continuous_snd

local instance (p : Primes) : ContinuousSMul ℤ_[p] (QL p) := ink_continuousSMul p

namespace Bay

variable {p : Primes} {b : Bay p} {S : Submodule ℤ_[p] b.H}
variable [Chebot] [Cofree] [Width] [Sea]

lemma Post.portrait (h : b.Post S) {α : GQ → QL p} {x : b.sea}
    (m : x ∈ Wave.overSub (QL p) S) (n : x ≠ 0) (e : ∀ g, b.lap g x = α g • x) :
    ∃ V : b.packets, V.tr = α := by
  have c : Continuous α := h.sense.continuous_eigen b.tr h.closed b.smooth m n e
  have r g : Reduces (α g) (b.anchor.bar.tr g) :=
    (b.reduces_trace g).of_near ((b.mist g).near h.sense (h.closed g) m n (e g))
  refine Mirror.portrait b.anchor (DistribMulAction.toModuleEnd _ _) _ c r (b.glows α)
    (fun f y hy g => ?_) (fun g y hy => (b.lap_apply' _ _).symm.trans (hy g)) ?_
  · have : b.lap g (f • y) = f • b.lap g y :=
      Wave.ext fun _ => b.ringing.move _ _ _
    change b.lap g (f • y) = α g • f • y
    rw [this, hy g, smul_comm f]
  · exact fun z => n (show x ∈ (⊥ : Submodule (QL p) b.sea) from z.le e)

variable [Classic.Voice]

omit [Width] in
lemma Post.trim (h : b.Post S) :
    ∀ᶠ q in cofinite, Trim (b.lap (Fr q)) (Wave.overSub (QL p) S) := by
  obtain ⟨_,g,l⟩ := h.level
  filter_upwards [Classic.Voice.simple b.large b.diagnostic g, g.eventually_top,
    eventually_cofinite_ne p] with q ss top ne
  intro a x y hx hy e d
  refine Wave.out_injective (ss a x.out y.out (fun z => l (hx z)) (fun z => l (hy z))
    (fun z => ?_) (fun z => ?_))
  · rw [Wave.out_apply, ← b.es ne (Fixed.sph (l (hx z)) top)]
    exact DFunLike.congr_fun (sub_eq_iff_eq_add'.mp e) z
  · rw [Wave.out_apply, ← b.es ne (Fixed.sph (l (hy z)) top)]
    exact DFunLike.congr_fun d z

lemma Post.radiance (h : b.Post S) (B : Submodule (QL p) b.sea)
    (hit : ∀ V, ∀ x ∈ Wave.overSub (QL p) S, x ≠ 0 → b.Eigen V x → x ∈ B) :
    Wave.overSub (QL p) S ≤ B := by
  refine h.sense.spectral b.ringing.comm h.closed
    {g | Trim (b.lap g) (Wave.overSub (QL p) S)} (fun _ ht => ht) ?_ B ?_
  · intro g xs _
    obtain ⟨q,t,e⟩ := b.replace_Fr g xs h.trim
    exact ⟨Fr q,t,fun _ hx => (e _ hx).symm⟩
  intro x α hx n e
  obtain ⟨V,rfl⟩ := h.portrait hx n e
  exact hit V x hx n e

theorem flowing (b : Bay p) : Flow b where
  diagnostic := b.diagnostic
  floats := b.floats
  spills := b.spills
  es := b.es
  ringing := b.ringing
  alt := b.alt
  spectral := Post.radiance

end Bay

variable [Chebot] [Cofree] [Width] [Sea]

lemma Plays.song {p : Primes} {V : GRep p} {x} (h : Plays V x) :
    ∃ (b : Bay p) (W : b.packets) (y : b.sea),
      W.Fits V ∧ y ≠ 0 ∧ b.Eigen W y ∧ ∀ z, (y z).val = x z := by
  obtain ⟨b,rfl,f⟩ := Bay.supply V h.odd h.irred
  obtain ⟨W,g⟩ := f.packet b.seed rfl
  have l z : ∃ y : b.H, y.val = x z :=
    (SymH.exists_val _).mpr ⟨h.centered z,h.hecke.mono fun _ k => nilAt.of_eigen (k z)⟩
  choose v e using l
  let y : b.sea := ⟨{
    toFun := v
    map_add' := fun _ _ => SymH.val_injective (by rw [map_add, e, e, e, map_add])
    map_smul' := fun _ _ => SymH.val_injective (by rw [map_smul, e, e, map_smul]; rfl)
  }⟩
  have e : ∀ z, (y z).val = x z := e
  refine ⟨b,W,y,g,fun z => h.nonzero (LinearMap.ext fun u => by rw [← e,z]; simp),?_,e⟩
  intro t
  rw [g.tr, Wave.ink_smul]
  classical
  refine Wave.ext fun z => ?_
  obtain ⟨q,hq,s,d⟩ := b.replace_seed t {y z} (b.floats (y z)) h.hecke
  change b.tr t (y z) = b.seed.tr t • y z
  rw [s _ (by simp), d]
  apply SymH.val_injective
  rw [SymH.val_Hec, map_smul, e, hq z]

theorem water [Classic.Voice] : Current where
  flow := Bay.flowing
  plays := Plays.song
end OAI.NumberTheory.RankCircuits.XL.Sys
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Sys.Words -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Module

variable {G R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

lemma word_move {f : G → End R M} {S : Submodule R M}
    (hf : ∀ g, ∀ x ∈ S, f g x ∈ S) (P : FreeAlgebra R G) :
    ∀ x ∈ S, FreeAlgebra.lift R f P x ∈ S := by
  induction P with
  | grade0 r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact fun _ hx => S.smul_mem _ hx
  | grade1 g => rw [FreeAlgebra.lift_ι_apply]; exact hf _
  | mul a b ha hb =>
    rw [map_mul]
    exact fun _ hx => ha _ (hb _ hx)
  | add a b ha hb =>
    rw [map_add]
    exact fun _ hx => S.add_mem (ha _ hx) (hb _ hx)

local instance {R L M : Type} [CommRing R] [Field L] [Algebra R L] [AddCommGroup M] [Module R M] : Module R (Wave R L M) := Wave.deck
local instance {R L M : Type} [CommRing R] [Field L] [Algebra R L] [AddCommGroup M] [Module R M] : IsScalarTower R L (Wave R L M) := Wave.tower

lemma word_wave {L : Type} [Field L] [Algebra R L] {f : G → End R M}
    {a : G → L} {x : Wave R L M}
    (he : ∀ g, Wave.act L (f g) x = a g • x) (P : FreeAlgebra R G) :
    Wave.act L (FreeAlgebra.lift R f P) x = FreeAlgebra.lift R a P • x := by
  induction P with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, algebraMap_smul,
      Algebra.algebraMap_eq_smul_one]
    rfl
  | grade1 g => rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, he]
  | mul v w hv hw =>
    rw [map_mul, map_mul, End.mul_apply, hw, map_smul, hv,
      smul_smul, mul_comm, map_mul]
  | add v w hv hw =>
    rw [map_add, map_add, LinearMap.add_apply, hv, hw, map_add, add_smul]

lemma Ringing.words [Group G] {U : G →* End R M} {χ : G →* R}
    (h : Ringing U χ) (two : IsUnit (2 : R))
    {D : Type} [AddCommGroup D] [Module R D] (L : End R M →ₗ[R] D) (z : D)
    {t : G → R} (tone : t 1 = 2)
    (tmul : ∀ g k, t g * t k = t (g*k) + χ k * t (g*k⁻¹))
    (ht : ∀ g, L (pulse U χ g) = t g • z) (P : FreeAlgebra R G) :
    L (FreeAlgebra.lift R (pulse U χ) P) = FreeAlgebra.lift R t P • z := by

  let Holds (v : End R M) (b : R) := ∀ g, L (v * pulse U χ g) = (b * t g) • z
  have extend {v b} (hv : Holds v b) :
      Holds (v * FreeAlgebra.lift R (pulse U χ) P) (b * FreeAlgebra.lift R t P) := by
    induction P generalizing v b with
    | grade0 r =>
      intro g
      rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_self_apply,
        Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc, map_smul, hv]
      rw [smul_smul, ← mul_assoc, mul_comm r b]
    | grade1 k =>
      intro g
      rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, mul_assoc,
        h.mul, mul_add, map_add, mul_smul_comm, map_smul, hv, hv]
      rw [smul_smul, mul_left_comm (χ g) b, ← add_smul,
        ← mul_add, ← tmul, mul_assoc]
    | mul P Q hP hQ =>
      rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc]
      exact hQ (hP hv)
    | add P Q hP hQ =>
      intro g
      rw [map_add, mul_add, add_mul, map_add, hP hv, hQ hv]
      rw [map_add, mul_add, add_mul, add_smul]
  have hi : Holds 1 1 := fun g => by rw [one_mul, one_mul, ht]
  have e := extend hi 1
  rw [one_mul, one_mul, tone, pulse_one, mul_add, mul_one, map_add,
    mul_comm, mul_smul] at e
  exact two.smul_left_cancel.mp (by rw [two_smul R]; exact e)
end OAI.NumberTheory.RankCircuits.XL.Sys
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Sys.Roadstead -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology

open Patch Iw
local instance (p : Primes) : ContinuousSMul ℤ_[p] (QL p) := ink_continuousSMul p

namespace Bay

variable {p : Primes} {b : Bay p} {S : Submodule ℤ_[p] b.H}
  {V : b.packets} {L : Level}

lemma Eigen.script {x : b.sea} (e : b.Eigen V x) (f : Script p) :
    Wave.act (QL p) (play b.tr f) x = page V f • x :=
  word_wave (f := b.tr) (a := V.tr) e f

lemma Post.visible [Width] (h : b.Post S) (hx : b.Occurs S V) : Visible b.tr S V := by
  obtain ⟨x,m,n,e⟩ := hx
  intro ε hε
  obtain ⟨s,hs,t⟩ := h.sense.listen_eigen m n (Metric.ball_mem_nhds _ hε)
  refine ⟨s,hs,fun f hf => ?_⟩
  have := t _ _ (word_move h.closed f) hf (e.script f)
  rwa [Metric.mem_ball, dist_zero_right] at this

lemma Post.support [Current] (h : b.Post S) (hs : Spills S) {x} (hx : x ∈ S) :
    ∃ s : Finset b.packets, (∀ V ∈ s, b.Occurs S V) ∧ Supported b.tr s x := by
  classical
  revert x
  apply h.detect hs (fun x => ∃ s, _ ∧ Supported b.tr s x)
  · exact ⟨∅,by simp,fun _ _ => map_zero _⟩
  · rintro x y ⟨s,h₁,hx⟩ ⟨t,h₂,hy⟩
    refine ⟨s ∪ t,fun V hv => (Finset.mem_union.mp hv).elim (h₁ V) (h₂ V),fun f hf => ?_⟩

    rw [map_add, hx f (fun _ hv => hf _ (Finset.mem_union_left _ hv)),
      hy f (fun _ hv => hf _ (Finset.mem_union_right _ hv)), add_zero]
  · intro V y m n e
    refine ⟨{V},?_,fun f hf => ?_⟩
    · simpa using show b.Occurs S V from ⟨y,m,n,e⟩
    · have t := e.script f
      rw [hf V (Finset.mem_singleton_self _), zero_smul] at t
      exact DFunLike.congr_fun t 1

variable (b)

abbrev wheel := reel p b.H
abbrev j (Q) := facet p b.H Q

lemma roll_tr (a : GA) (g : GQ) : Commute (roll p b.H a) (b.tr g) :=
  Commute.symm (LinearMap.ext (b.tr_ga g a))

lemma holds_tr (L : Level) : Holds b.tr (b.pier L) :=
  fun g _ hx => Fixed.map hx _ (b.tr_ga g)

lemma holds_wheel (L : Level) : Holds (⇑b.wheel) (b.pier (blank p L)) :=
  fun _ _ hx => blank_local hx _

lemma spin [Width] : Spin b.wheel :=
  reel_spin SymH.centered b.floats

lemma res_smul {x : b.H} (h : p.val • x = 0) (g : GQ) :
    resTr b.anchor g • x = b.seed.tr g • x := by
  apply smul_of_residue (n := 1) (by simpa)
  rw [residue_eq_iff, pow_one, ← Auto.toZMod_eq_zero]
  simp [resTr, b.bar_trace]

variable [Chebot] [Cofree] [Sea] [Width]

lemma res_fixed {x : b.H} (e : Patch.Eigen b.tr (resTr b.anchor) x)
    (f : GQ) (hf : f ∈ b.anchor.bar.rho.ker) :
    f • x = x := by
  apply b.ringing.fixed b.awake
  intro g
  change b.tr _ _ = b.tr _ _
  rw [e, e, resTr, resTr, Resid.tr, Resid.tr, map_mul,
    show b.anchor.bar.rho f = 1 from hf, one_mul]

lemma base (st : Stock L) :
    Base b.anchor b.wheel b.tr (b.pier (blank p L)) where
  holds_wheel := b.holds_wheel L
  holds_tr := b.holds_tr _
  finite := by
    refine (SymH.finite _ _ (st.plug p 2).good 1).subset ?_
    rintro x ⟨m,k,f⟩
    exact ⟨(fixed_plug x.centered).mpr ⟨m,f⟩, by simpa⟩
  gk := by
    have op : IsOpen (b.anchor.bar.rho.ker : Set GQ) :=
      (isOpen_discrete ({1} : Set _)).preimage b.anchor.bar.continuous
    obtain ⟨B,n,d,l,out⟩ := st.gk_bound p
    obtain ⟨C,hC⟩ := (Sea.buoyant b).bound _ op B n d
    refine ⟨C,fun m s hs => hC m s (fun x hx => ?_)⟩
    obtain ⟨fx,k,e,f⟩ := hs x hx
    refine ⟨k, ((fixed_plug x.centered).mpr ⟨fx,f⟩).mono (l m), b.res_fixed e, ?_⟩

    intro q nq
    have qp : q ≠ p := fun t => nq (t ▸ d)
    have sph : Sph q x := Fixed.sph fx ((blank_ne _ qp).trans (out q nq))
    rw [← b.es qp sph, e]
    exact b.res_smul k _
end Bay
end OAI.NumberTheory.RankCircuits.XL.Sys
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Sys.Auxiliary -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology

lemma gem_order (q : Primes) : orderOf (gem q) = q.val - 1 := by
  rw [← orderOf_injective (Units.coeHom _) Units.val_injective]
  exact (primitive_cycl₁_tau q).eq_orderOf.symm

variable {p : Primes} {Q S : Finset Primes} {n : ℕ}



structure Dry (b : Bay p) (n : ℕ) (Q : Finset Primes) : Prop extends GridOK p n Q where
  harsh (q : Primes) (hq : q ∈ Q) (V : b.packets) : ¬ V.St q

lemma Dry.of_aux {b : Bay p} (hn : 1 ≤ n) (hm : p ∈ S) (aux : b.anchor.Aux S n Q) :
    Dry b n Q where
  hp := b.large
  np := Finset.disjoint_right.mp aux.1 hm
  ord := gem_order
  dv q hq := (Nat.modEq_iff_dvd' q.property.pos).mp (aux.2 q hq).1.symm
  harsh q hq V := by
    rintro ⟨s, -, e⟩
    have m : (q.val : ZMod p) = 1 := by
      have := (aux.2 q hq).1.of_dvd (dvd_pow_self p.val (by omega : n ≠ 0))
      rwa [← ZMod.natCast_eq_natCast_iff, Nat.cast_one] at this
    have r := (V.here q).reduces_tr (frob q)
    have eq := r.unique (e.symm ▸
      ((Reduces.intCast (p := p) (s : ℤ)).mul ((Reduces.natCast q.val).add .one)))
    change b.anchor.bar.trFr q = _ at eq
    apply (aux.2 q hq).2
    rw [eq,m]
    rcases Int.units_eq_one_or s with rfl|rfl <;> simp <;> ring

lemma GridOK.reps (ok : GridOK p n Q) (L : Level) :
    Reps (hiGrid p Q L).ka (loGrid p n Q L).ka (@grid p n Q) :=
  ⟨grid_mem ok.np L, ok.cover L, ok.unique L⟩

lemma grid_normalizes (L : Level) :
    (hiGrid p Q L).Normalizes (loGrid p n Q L) := by
  intro q
  unfold hiGrid loGrid
  by_cases h : q = p
  · subst q
    rw [plug_self, plug_self]
    unfold pool
    exact Subgroup.le_normalizer_of_normal
  rw [plug_ne _ _ h, plug_ne _ _ h]
  by_cases k : q ∈ Q
  · rw [rim_in k, dress_in k, Subgroup.le_normalizer_iff]
    intro g hg s hs
    simpa using cut_conj q _ ((flag q 1).inv_mem hg) hs
  rw [rim_out k, dress_out k]
  exact Subgroup.le_normalizer


lemma Bay.jewel_add [TyphoonLaw] [Current] (b : Bay p)
    {q : Primes} (ne : q ≠ p) {d : ℕ} {x : b.H} (hx : Stable q (cut q d) x) :
    jewel q • x + (jewel q)⁻¹ • x = b.tr (loc q (tau q)) x := by
  obtain ⟨L,c,f⟩ := some_calm p x.centered
  have c' : Calm p (L.set q (cut q d)) := c.set ne (open_cut ..) (center_le_cut ..)
  refine (b.post_pier c'.good).detect (b.flow.spills c')
    (fun x => jewel q • x + (jewel q)⁻¹ • x = b.tr (loc q (tau q)) x)
    (by simp) ?_ ?_ (f.set hx)
  · intro x y e h
    rw [smul_add, smul_add (jewel q)⁻¹, add_add_add_comm, e, h, map_add]
  · intro V y m _ e
    have s := (pier_over.mp m).stable q
    rw [Level.set_self] at s
    have h := e.jewel_add ne (s.mono (ball_le_cut ..)) (s _ (cut_upper ..))
    exact DFunLike.congr_fun (h.trans (e _).symm) 1

lemma Bay.jewel_inert [TyphoonLaw] [Current] (b : Bay p)
    {q : Primes} (ne : q ≠ p) (d : ℕ) :
    ∃ g ∈ inertia q, ∀ x : b.H, Stable q (cut q d) x →
      jewel q • jewel q • x + x = jewel q • b.tr (loc q g) x := by
  refine ⟨tau q,tau_mem q,fun x hx => ?_⟩
  rw [← b.jewel_add ne hx, smul_add, smul_inv_smul]
end OAI.NumberTheory.RankCircuits.XL.Sys
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Sys.Slip -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology
open Patch Iw

def Tidy (p : Primes) (o : Option Primes) (L : Level) : Prop :=
  ∀ q, o = some q → q ≠ p ∧ L q = flag q 1

variable {p q : Primes} {L L' : Level} {o : Option Primes}

lemma tidy_none : Tidy p none L := by intro _; simp

lemma tidy_some (h : q ≠ p) (l : L q = flag q 1) : Tidy p (some q) L := by
  rintro _ ⟨⟩; exact ⟨h,l⟩

lemma Tidy.plug (t : Tidy p o L) (n : ℕ) : Tidy p o (plug p n L) := by
  intro q e
  obtain ⟨h,l⟩ := t q e
  exact ⟨h,(plug_ne _ _ h).trans l⟩

lemma Tidy.dress (t : Tidy p o L) {Q : Finset Primes} (far : ∀ q, o = some q → q ∉ Q) (d) :
    Tidy p o (dress Q d L) := by
  intro q e
  rw [dress_out (far q e)]
  exact t q e

namespace Bay

def slip (b : Bay p) (L : Level) : Option Primes → Submodule ℤ_[p] b.H
  | none => b.pier L
  | some q => b.pier L ⊓ newSpace ℤ_[p] b.H q 1

variable (b : Bay p)

@[simp] lemma slip_none : b.slip L none = b.pier L := rfl

lemma mem_slip {x : b.H} :
    x ∈ b.slip L o ↔ Fixed L x ∧ ∀ q, o = some q → New q 1 x := by
  cases o
  · simp; rfl
  · simp; rfl

lemma slip_over {y : b.sea} (m : y ∈ Wave.overSub (QL p) (b.slip L o)) :
    Fixed L y ∧ ∀ q, o = some q → New q 1 y :=
  ⟨Wave.fixed.mpr (fun z => (b.mem_slip.mp (m z)).1),
    fun q e => Wave.new.mpr (fun z => (b.mem_slip.mp (m z)).2 q e)⟩

lemma slip_le : b.slip L o ≤ b.pier L := fun _ hx => (b.mem_slip.mp hx).1

lemma slip_anti (h : L ≤ L') : b.slip L' o ≤ b.slip L o := fun _ hx =>
  have ⟨f,k⟩ := b.mem_slip.mp hx
  b.mem_slip.mpr ⟨f.mono h,k⟩

lemma slip_tr : Holds b.tr (b.slip L o) := by
  intro g _ hx
  obtain ⟨f,k⟩ := b.mem_slip.mp hx
  exact b.mem_slip.mpr ⟨b.holds_tr L g f,
    fun q e => (k q e).map _ (b.tr_ga g)⟩

lemma slip_here (far : ∀ r, o = some r → r ≠ q) (u : Kq q)
    (st : ∀ x : b.H, Fixed L x → Fixed L (hereK q u • x)) :
    ∀ x ∈ b.slip L o, hereK q u • x ∈ b.slip L o := by
  intro x hx
  obtain ⟨f,k⟩ := b.mem_slip.mp hx
  exact b.mem_slip.mpr ⟨st x f, fun r e => (k r e).shift (evG_hereK_ne (far r e) u)⟩

lemma post_slip (g : L.Good) : b.Post (b.slip L o) :=
  ⟨⟨_,g,b.slip_le⟩,b.slip_tr⟩

variable [Chebot] [Cofree]

lemma spills_slip (c : Calm p L) (t : Tidy p o L) :
    Spills (b.slip L o) := by
  cases o with
  | none => exact b.spills c
  | some q =>
    obtain ⟨ne,l⟩ := t q rfl
    rintro _ ⟨f,k⟩
    obtain ⟨y,fy,ky,e⟩ := b.cofree.divisible_new ne c.tame l 1 f k
    exact ⟨y,⟨fy,ky⟩,by simpa using e⟩

lemma surface (c : Calm p L) (c' : Calm p L') (t : Tidy p o L) (t' : Tidy p o L')
    (l : L' ≤ L) (nr : L.Normalizes L')
    {ι : Type} [Fintype ι] {g : ι → KA} (r : Reps L.ka L'.ka g)
    (n : ℕ) {x} (m : x ∈ b.slip L o) (k : p.val • x = 0) :
    ∃ v ∈ b.slip L' o, p.val ^ (n+1) • v = 0 ∧
      p.val ^ n • (∑ i, ig (g i) • v) = x := by
  obtain ⟨y,my,rfl⟩ := (b.spills_slip c t).by_power n m
  have e : p.val ^ (n+1) • y = 0 := by rw [pow_succ', mul_smul, k]
  cases o with
  | none =>
    obtain ⟨v,mv,kv,z⟩ := b.cofree.trace c.tame c'.tame l nr r _ my e
    exact ⟨v,mv,kv,by rw [z]⟩

  | some q =>
    obtain ⟨ne,f⟩ := t q rfl
    obtain ⟨v,fv,nv,kv,z⟩ := b.cofree.trace_new ne c.tame c'.tame l nr f (t' q rfl).2
      r _ my.1 my.2 e
    exact ⟨v,⟨fv,nv⟩,kv,by rw [z]⟩

lemma sail {n} {Q : Finset Primes} (ok : GridOK p n Q) (st : Stock L)
    (t : Tidy p o L) (far : ∀ q, o = some q → q ∉ Q) :
    Sail b.wheel (b.j Q) n (b.slip (blank p (dress Q (p.val ^ n) L)) o) := by
  have c : Calm p (hiGrid p Q L) := (dress_stock st).calm p le_rfl
  have c' : Calm p (loGrid p n Q L) := (dress_stock st).calm p (by omega)
  refine ok.sail SymH.centered L _ (fun _ m => b.slip_le m) ?_
  intro x m f k
  have m' := b.mem_slip.mpr ⟨f,(b.mem_slip.mp m).2⟩
  obtain ⟨v,mv,kv,z⟩ := b.surface c c' ((t.dress far 1).plug 2)
    ((t.dress far _).plug _) (grid_le _ _ _ _) (grid_normalizes _) (ok.reps L) n m' k
  exact ⟨v,b.slip_anti (blank_le_plug _ _ _) mv,b.slip_le mv, kv,z⟩

lemma support_slip [Current] (st : Stock L) (t : Tidy p o L)
    {x} (hx : x ∈ b.slip (blank p L) o) :
    ∃ s : Finset b.packets,
      (∀ V ∈ s, b.Occurs (b.slip (blank p L) o) V) ∧ Supported b.tr s x := by
  obtain ⟨f,k⟩ := b.mem_slip.mp hx
  obtain ⟨n,hn,m⟩ := some_plug f x.centered 2
  have c := st.calm p hn
  obtain ⟨s,occ,sup⟩ := (b.post_slip c.good).support (b.spills_slip c (t.plug n))
    (b.mem_slip.mpr ⟨m,k⟩)
  exact ⟨s,fun _ hv => (occ _ hv).mono (b.slip_anti (blank_le_plug _ _ _)),sup⟩

end Bay

lemma Dry.vanish [Chebot] [Cofree] [Current] [TyphoonLaw]
    {b : Bay p} {n Q} (d : Dry b n Q) (hq : q ∈ Q)
    {x : b.H} (hx : New q 1 x) : x = 0 := by
  obtain ⟨L,c,f⟩ := some_calm p x.centered
  have ne := d.ne hq
  have c' := c.set ne (isOpen_flag q 1)
    ((center_le_cut q 1).trans (cut_le _ _))
  refine (b.post_slip c'.good).vanish (b.spills_slip c' (tidy_some ne (by simp))) ?_
    ⟨f.set hx.stable, hx⟩
  rintro V ⟨y,m,ny,e⟩
  exact d.harsh q hq V (e.st ne ny ((b.slip_over m).2 q rfl))
end OAI.NumberTheory.RankCircuits.XL.Sys
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Sys.Drop -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology
open Patch Iw

abbrev shoal (q : Primes) (L : Level) := L.set q (flag q 1)

namespace Bay
variable {p : Primes} (b : Bay p) (q : Primes)

def drop : Bool → End ℤ_[p] b.H
  | false => LowerL q 1 ℤ_[p]
  | true => LowerL q 1 ℤ_[p] * roll p b.H (Wq q 1)

lemma drop_false (x) : b.drop q false x = Lower q 1 x := rfl
lemma drop_true (x) : b.drop q true x = Lower q 1 (Wq q 1 • x) := rfl

lemma drop_tr (i) (f : GQ) : Commute (b.drop q i) (b.tr f) := by
  have h : Commute (b.tr f) (LowerL q 1 ℤ_[p]) :=
    LinearMap.ext (map_Lower _ _ _ (b.tr_ga f))
  cases i
  · exact h.symm
  · exact h.symm.mul_left (b.roll_tr _ f)

lemma drop_away (i) {a : GA} (ha : evG q a = 1) (x) :
    b.drop q i (a • x) = a • b.drop q i x := by
  cases i
  · exact Lower_shift q 1 ha _
  · have : Commute (Wq q 1) a :=
      (commute_hereG _ (by rw [ha]; exact Commute.one_left _)).symm
    rw [drop_true, drop_true, ← mul_smul, this.eq, mul_smul, Lower_shift _ _ ha]

variable {q}

lemma drop_wheel (ne : q ≠ p) (i) (u) : Commute (b.drop q i) (b.wheel u) :=
  LinearMap.ext (b.drop_away _ _ (evG_hereK_ne ne u))

lemma drop_sph {x : b.H} (h : Stable q (flag q 1) x) (i) :
    Sph q (b.drop q i x) := by
  cases i
  · exact h.sph_lower_one
  · exact h.W.sph_lower_one

lemma drop_kernel {x : b.H} (h : Stable q (flag q 1) x)
    (ker : ∀ i, b.drop q i x = 0) : New q 1 x :=
  ⟨h,ker false,ker true⟩

lemma drop_runoff (i) : Fiber.Runoff q (b.drop q i) where
  add _ _ := map_add _ _ _
  away e _ := b.drop_away _ _ e _
  sph h := b.drop_sph h.fixed _
  centered _ _ := SymH.centered _

variable {L : Level} {n : ℕ}

lemma shoal_stable {x : b.H} (fx : Fixed (shoal q L) x) :
    Stable q (flag q 1) x := (fixed_set_iff.mp fx).1

lemma drop_fixed {x : b.H} (fx : Fixed (shoal q L) x) (i) :
    Fixed L (b.drop q i x) := by
  intro r
  by_cases h : q = r
  · subst r; exact (b.drop_sph (b.shoal_stable fx) i).stable _
  intro k hk
  rw [← b.drop_away _ _ (evG_hereK_ne h k), (fixed_set_iff.mp fx).2 r (Ne.symm h) k hk]

variable [Chebot] [Cofree] [Current] [TyphoonLaw]

lemma dropping {Q₀ Q : Finset Primes} (d : Dry b n Q₀) (hq : Q ⊆ Q₀) (L : Level) :
    ∃ s : Finset (End ℤ_[p] b.H), s.card ≤ 2 ^ Q.card ∧
      (∀ f ∈ s, (∀ u, Commute f (b.wheel u)) ∧ ∀ g, Commute f (b.tr g)) ∧
      ∀ x : b.H, Fixed (rim Q L) x →
        (∀ f ∈ s, Fixed L (f x)) ∧ ((∀ f ∈ s, f x = 0) → x = 0) := by
  classical
  induction Q using Finset.strongInductionOn with
  | _ Q ih =>
    rcases Q.eq_empty_or_nonempty with rfl|⟨q,h⟩
    · use {1}
      simp [Commute.one_left, rim_empty]
    obtain ⟨s,c,comm,desc⟩ := ih _ (Finset.erase_ssubset h) ((Finset.erase_subset _ _).trans hq)
    have qm := hq h
    let t := (s ×ˢ Finset.univ).image (fun z => z.1 * b.drop q z.2)
    have tm (f) : f ∈ t ↔ ∃ g ∈ s, ∃ i, g * b.drop q i = f := by simp [t]
    refine ⟨t,Finset.card_image_le.trans ?_,?_,?_⟩
    · rw [Finset.card_product, Finset.card_univ, Fintype.card_bool,
        ← Finset.card_erase_add_one h, pow_succ]
      exact Nat.mul_le_mul_right 2 c

    · intro f hf
      obtain ⟨g,hg,i,rfl⟩ := (tm _).mp hf
      exact ⟨fun u => ((comm g hg).1 u).mul_left (b.drop_wheel (d.ne qm) i u),
        fun a => ((comm g hg).2 a).mul_left (b.drop_tr _ _ _)⟩
    · intro x fx
      rw [rim_erase _ h] at fx
      have D i := desc _ (b.drop_fixed fx i)
      constructor
      · intro f hf
        obtain ⟨g,hg,i,rfl⟩ := (tm _).mp hf
        exact (D i).1 g hg
      intro ker
      refine d.vanish qm (b.drop_kernel (b.shoal_stable fx) (fun i => (D i).2 ?_))
      intro g hg
      exact ker _ ((tm _).mpr ⟨g,hg,i,rfl⟩)

lemma control {Q} (d : Dry b n Q) (clear : ∀ q ∈ Q, L q = ⊤) :
    Control b.wheel b.tr (b.j Q) (b.pier L) (b.pier (dress Q (p.val ^ n) L)) where
  sub := fun _ hx => Fixed.mono hx (dress_le.trans (rim_le clear))
  fixed _ hx i := (Fixed.sph hx (clear _ i.2)).eq _
  descend := by
    obtain ⟨s,c,comm,h⟩ := b.dropping d (Q := Q) (fun _ h => h) L
    exact ⟨s,c,comm,fun x hx fix => h x
      (undress d.ord d.dv hx (fun _ hq => fix ⟨_,hq⟩))⟩
  inertia_tr i := by
    obtain ⟨g,hg,e⟩ := b.jewel_inert (d.ne i.2) (p.val^n)
    exact ⟨g,hg,fun x hx => e x (dressed_cut hx i.2)⟩
end Bay
end OAI.NumberTheory.RankCircuits.XL.Sys
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Transport -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber
open Auto North
open Nat (Primes)
open Filter
open scoped Topology



variable {p q : Primes}
variable {M : Type} [AddCommGroup M] [DistribMulAction GA M] [DistribMulAction GQ M]
variable {N : Type} [AddCommGroup N] [DistribMulAction GA N] [DistribMulAction GQ N]
variable {x y : M}

variable {F : Type*} [FunLike F M N] [AddMonoidHomClass F M N]
variable (j : F)
variable (aj : ∀ (g : GA) (x : M), j (g • x) = g • j x)
variable (gj : ∀ (s : GQ) (x : M), j (s • x) = s • j x)


section
include aj gj

lemma Shallow.map (hx : Shallow q x) : Shallow q (j x) :=
  ⟨Alt.map hx.alt j aj gj, hx.fixed.map j aj⟩

variable (q)

lemma map_echoTame (t : Kq q) (r : ℕ) (x : M) :
    j (echoTame q t r x) = echoTame q t r (j x) := by
  simp [echoTame, map_sum, aj, gj]

lemma map_downstream (x : M) :
    j (downstream q x) = downstream q (j x) := by
  simp [downstream, map_echoTame q j aj gj, swell, aj]

end

variable [SMulCommClass GA GQ M]

include aj gj in
private lemma runoff_pull (hj : Function.Injective j) {f : N → N}
    (hf : Runoff q f)
    (stay : ∀ x : M, Shallow q x → f (j x) ∈ Set.range j) :
    ∃ d : M → M, Runoff q d ∧ ∀ x, Shallow q x → j (d x) = f (j x) := by
  classical
  let d x := Function.invFun j (f (j x))
  have e (x : M) (hx : Shallow q x) : j (d x) = f (j x) :=
    Function.invFun_eq (stay x hx)
  have map := fun {x : M} (hx : Shallow q x) => hx.map j aj gj
  refine ⟨d, ⟨?_, ?_, ?_, ?_⟩, e⟩
  · intro x y hx hy
    apply hj
    rw [e _ (hx.add hy), map_add, map_add, e _ hx, e _ hy, hf.add (map hx) (map hy)]
  · intro g x hg hx
    apply hj
    rw [e _ (hx.away hg), aj, aj, e _ hx, hf.away hg (map hx)]
  · intro x hx
    apply (stable_map_iff j aj hj).mp
    rw [e _ hx]
    exact hf.sph (map hx)
  · intro x hx hc
    apply (centered_map_iff j aj hj).mp
    rw [e _ hx]
    exact hf.centered (map hx) (hc.map j aj)

include aj gj in
lemma Case.pull (hj : Function.Injective j)
    (stay : ∀ f : N → N, Runoff q f → ∀ x : M, Shallow q x → f (j x) ∈ Set.range j)
    {b : ℕ} (h : Case q N b) :
    Case q M b where
  pos := h.pos
  unram t ht x hx := by
    apply hj
    simpa only [map_nsmul, map_sub, aj, gj, map_zero] using h.unram t ht _ (hx.map j aj)
  es x hx := by
    apply hj
    simpa only [map_nsmul, map_sub, map_add, map_Hec q j aj, aj, gj, map_zero] using
      h.es _ (hx.map j aj)
  high n hn x hx hnew := by
    apply hj
    rw [map_nsmul, map_zero]
    exact h.high n hn _ (Alt.map hx j aj gj) (hnew.map j aj)
  quadratic x hx hnew := by
    dsimp only
    apply hj
    simpa only [map_nsmul, map_sub, gj, map_Up q j aj, map_zero] using
      h.quadratic _ (Alt.map hx j aj gj) (hnew.map j aj)
  mazur := by
    obtain ⟨f, hf, e⟩ := h.mazur
    obtain ⟨d, hd, hdj⟩ := runoff_pull j aj gj hj hf (stay f hf)
    refine ⟨d, hd, fun x hx hnew hz => ?_⟩
    have z : f (j x) = 0 := by rw [← hdj x ⟨hx,hnew.stable⟩, hz, map_zero]
    apply hj
    simpa only [map_nsmul, map_sub, gj, map_Up q j aj, map_zero] using
      e _ (Alt.map hx j aj gj) (hnew.map j aj) z
  wild t ht x hx := by
    apply hj
    simpa only [spill, map_sub, gj, map_zero] using h.wild t ht _ (hx.map j aj)
  dl := by
    obtain ⟨t, ord, e⟩ := h.dl
    refine ⟨t, ord, fun x hx hz => ?_⟩
    apply hj
    rw [map_nsmul, map_echoTame q j aj gj, map_zero]
    apply e _ (hx.map j aj)
    intro k
    rw [← aj, ← map_downstream q j aj gj, hz, map_zero]
end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Tributary -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber
open Auto North
open Nat (Primes)
open Filter
open scoped Topology



variable {p q : Primes}
variable {M : Type} [AddCommGroup M] [DistribMulAction GA M] [DistribMulAction GQ M]
variable {N : Type} [AddCommGroup N] [DistribMulAction GA N] [DistribMulAction GQ N]
variable {x y : M}


lemma Shallow.hec [SMulCommClass GA GQ M]
    (hx : Shallow q x) {l} (ne : q ≠ l) :
    Shallow q (Hec l x) := by
  rw [Hec_formula]
  exact sum fun _ _ => hx.away (evG_hereG_ne ne _)

lemma Runoff.hec [SMulCommClass GA GQ M] {f : M → M} (h : Runoff q f)
    {l} (ne : q ≠ l) (hx : Shallow q x) :
    f (Hec l x) = Hec l (f x) := by
  rw [Hec_formula, Hec_formula, h.sum (fun _ _ => hx.away (evG_hereG_ne ne _))]
  exact Finset.sum_congr rfl fun _ _ => h.away (evG_hereG_ne ne _) hx

section

open Analytic.Primary

variable [Module ℤ_[p] M] {f : M → M}
variable (tor : ∀ x : M, ∃ k : ℕ, (p.val ^ k : ℕ) • x = 0)
include tor

lemma Shallow.smul (hx : Shallow q x) (a : ℤ_[p]) : Shallow q (a • x) := by
  obtain ⟨k,h⟩ := tor x
  rw [smul_eq_residue a h]
  exact hx.nsmul _

lemma Runoff.smul (h : Runoff q f) (a : ℤ_[p]) (hx : Shallow q x) :
    f (a • x) = a • f x := by
  obtain ⟨k,e⟩ := tor x
  rw [smul_eq_residue a e, h.nsmul _ hx]
  exact (smul_eq_residue a (by rw [← h.nsmul _ hx, e, h.zero])).symm

lemma Runoff.localized [SMulCommClass GA GQ M] [SMulCommClass GA ℤ_[p] M]
    (h : Runoff q f) (hx : Shallow q x)
    {t} (hl : Localized p t x) :
    Localized p t (f x) := by
  filter_upwards [hl, eventually_cofinite_ne q] with l hz ne
  have step (n : ℕ) : Shallow q ((deviation p t l ^ n) x) ∧
      f ((deviation p t l ^ n) x) = (deviation p t l ^ n) (f x) := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      have hy := ih.1.hec ne.symm
      have hz := ih.1.smul tor (t l)
      simp only [pow_succ', mul_apply_eq_comp, deviation_apply]
      refine ⟨hy.sub hz, ?_⟩
      rw [h.sub hy hz, h.hec ne.symm ih.1, h.smul tor _ ih.1, ih.2]
  obtain ⟨n, hn⟩ := hz
  exact ⟨n, by rw [← (step n).2, hn, h.zero]⟩

end

variable {F : Type*} [FunLike F M N] [AddMonoidHomClass F M N]
variable (j : F)
variable (aj : ∀ (g : GA) (x : M), j (g • x) = g • j x)
variable (gj : ∀ (s : GQ) (x : M), j (s • x) = s • j x)


include aj gj in
lemma Case.submodule
    [SMulCommClass GA GQ M] [SMulCommClass GA GQ N]
    [Module ℤ_[p] N] [SMulCommClass GA ℤ_[p] N]
    (tor : ∀ x : N, ∃ k : ℕ, (p.val ^ k : ℕ) • x = 0)
    (hj : Function.Injective j)
    {t} (ran : ∀ y, y ∈ Set.range j ↔ Centered y ∧ Localized p t y)
    {b} (h : Case q N b) :
    Case q M b := by
  refine h.pull j aj gj hj ?_
  intro f hf x hx
  obtain ⟨hc, hl⟩ := (ran (j x)).mp ⟨x, rfl⟩
  have hs := hx.map j aj gj
  exact (ran _).mpr ⟨hf.centered hs hc, hf.localized tor hs hl⟩
end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Sys.Pass -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology
open Patch Iw

open Fiber

namespace Bay

variable {p q : Primes} (b : Bay p) {x : b.H}
  {L : Level} {Q : Finset Primes} {loss : ℕ → ℕ}

lemma bounce (q) (x : b.H) : Wq q 1 • Wq q 1 • x = x := by
  rw [← mul_smul]
  exact x.centered _ (Wq_sq_center _ _)

lemma lifted_new {s : ℤˣ} (hx : Sph q x)
    (h : Hec q x = ((s : ℤ) * ((q.val : ℤ) + 1)) • x) :
    New q 1 ((s : ℤ) • x - Wq q 1 • x) where
  stable := ((hx.stable _).smul _).sub (hx.stable _).W
  left := by
    rw [Lower_sub, Lower_smul, hx.lower_one, hx.lower_one_W, h, mul_smul]
    rw [← Nat.cast_succ, natCast_zsmul, sub_self]
  right := by
    rw [smul_sub, bounce, smul_comm (Wq q 1) (s : ℤ), Lower_sub, Lower_smul,
      hx.lower_one_W, hx.lower_one, h, smul_smul, ← mul_assoc]
    have : (s : ℤ) * (s : ℤ) = 1 := by
      rcases Int.units_eq_one_or s with rfl|rfl <;> simp
    rw [this, one_mul]
    rw [← Nat.cast_succ, natCast_zsmul, sub_self]

lemma order_raise [Ihara] [Chebot] {s : ℤˣ} (hx : Sph q x) {a : ℕ}
    (h : a • ((s : ℤ) • x - Wq q 1 • x) = 0) :
    a • x = 0 := by
  rw [smul_sub, smul_comm a (Wq q 1), sub_eq_add_neg, ← smul_neg] at h

  exact neg_eq_zero.mp (SymH.ihara b.diagnostic q ((hx.smul _).smul _) (hx.smul _).neg h).2

lemma raise [Ihara] [Chebot] [Cofree] [Sea] (hl : ∀ m, m ≤ loss m)
    (qp : q ≠ p) (nq : q ∉ Q) (top : L q = ⊤) :
    Pass b.wheel b.tr (b.j Q) q loss (b.pier L) (b.slip (shoal q L) (some q)) := by
  intro m d v x fx c e nz test
  obtain ⟨s,t⟩ := test.sign
  have hx := Fixed.sph fx top
  have f' := Fixed.set fx (hx.stable (flag q 1))
  refine ⟨_, ⟨(f'.smul _).sub (f'.W (by simp)), b.lifted_new hx ((b.es qp hx).symm.trans t)⟩, ?_, ?_, ?_⟩
  · apply Cool.sub
    · rcases Int.units_eq_one_or s with rfl|rfl
      · simpa using c
      · simpa using c.neg
    · exact cool_shift qp nq c _
  · intro g
    rw [map_sub, map_zsmul, tr_ga, e, smul_sub, smul_comm (v g) (s : ℤ),
      smul_comm (Wq q 1) (v g)]
  · intro h
    apply nz
    rw [← Nat.sub_add_cancel (hl m), pow_add, mul_smul, b.order_raise hx h, smul_zero]

structure Laden (q : Primes) (L : Level) (Q : Finset Primes)
    (d : ℕ) (v : GQ → ℤ_[p]) (x : b.H) : Prop where
  level : Fixed (shoal q L) x
  cool : Cool (spins p b.H Q) d x
  eigen : Patch.Eigen b.tr v x
  hit (i) : i ∈ inertia q → ∀ g, b.tr (loc q i * g) x = b.tr g x

variable [Chebot] [Cofree] [Sea] [Width]

lemma runoff_tr {f : b.H → b.H} (r : Runoff q f) (g)
    (hx : Shallow q x) : f (b.tr g x) = b.tr g (f x) := by
  classical
  obtain ⟨l,ne,e⟩ := b.replace_hec g {x,f x} (eventually_cofinite_ne q)
  rw [e _ (by simp), e _ (by simp), r.hec ne.symm hx]

namespace Laden
variable {b} {d : ℕ} {v : GQ → ℤ_[p]}

lemma shallow (h : b.Laden q L Q d v x) : Shallow q x :=
  ⟨b.alt (fun i hi => b.ringing.fixed b.awake (h.hit i hi)), b.shoal_stable h.level⟩

lemma orbit (h : b.Laden q L Q d v x) (g : GQ) : b.Laden q L Q d v (g • x) := by
  have m k : b.tr k (g • x) = g • b.tr k x := b.ringing.move _ _ _
  refine ⟨h.level.smul g, ?_, fun k => ?_, fun i hi k => ?_⟩
  · change Cool _ _ (b.current g x)
    apply h.cool.map (commute_spins _)
    exact fun _ _ _ => LinearMap.ext (fun _ => smul_comm _ _ _)
  · rw [m,h.eigen,smul_comm]
  · rw [m,h.hit i hi,m]

lemma runoff (qp : q ≠ p) (nq : q ∉ Q)
    (h : b.Laden q L Q d v x) {f : b.H → b.H} (r : Runoff q f) :
    Fixed L (f x) ∧ Cool (spins p b.H Q) d (f x) ∧ Patch.Eigen b.tr v (f x) := by
  have s := h.shallow
  refine ⟨?_,?_,fun g => ?_⟩
  · intro l
    rcases eq_or_ne l q with rfl|ne
    · exact (r.sph s).stable _
    intro k hk
    rw [← r.away (evG_hereK_ne ne.symm _) s, (fixed_set_iff.mp h.level).2 l ne k hk]
  · refine cool_relation qp nq h.cool (fun x y => Shallow q x ∧ f x = y)
      ⟨s,rfl⟩ ?_ ?_ ?_
    · rintro _ ⟨-,rfl⟩; exact r.zero
    · rintro _ _ ⟨t,rfl⟩; exact ⟨t.nsmul _, r.nsmul _ t⟩

    · rintro _ _ ⟨t,rfl⟩ l ne k
      have e := evG_hereK_ne ne.symm k
      exact ⟨(t.away e).sub t, by rw [r.sub (t.away e) t, r.away e t]⟩
  · rw [← b.runoff_tr r _ s, h.eigen]
    exact Runoff.smul b.floats r _ s

end Laden

omit [Chebot] [Cofree] [Sea] [Width] in
lemma stranded {n} (c : Case q b.H n) (s : Shallow q x)
    (ker : ∀ f, Runoff q f → f x = 0) :
    (Fr q)^2 • (n • x) = (q.val ^ 2 : ℤ_[p]) • (n • x) := by
  have new := b.drop_kernel s.fixed (fun i => ker _ (b.drop_runoff i))
  obtain ⟨f,r,k⟩ := c.mazur
  have e := k x s.alt new (ker f r)
  rw [new.up_one, smul_sub, sub_eq_zero] at e
  have m : Fr q • n • x = q.val • -(Wq q 1 • n • x) := by
    rw [smul_comm (Fr q) n, show Fr q = loc q (frob q) from rfl,
      e, smul_comm n q.val, smul_neg n, smul_comm n (Wq q 1)]
  rw [sq, mul_smul, m, smul_comm (Fr q) q.val, smul_neg (Fr q), smul_comm (Fr q) (Wq q 1),
    m, smul_comm (Wq q 1) q.val, smul_neg (Wq q 1), bounce,
    sq, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  simp


lemma obstruction {q : Primes} (qp : q ≠ p) {n : ℕ} (hn : 0 < n) :
    ∃ d : ℕ, ∀ y : b.H,
      (∀ g : GQ, (Fr q)^2 • n • g • y = (q.val^2 : ℤ_[p]) • n • g • y) →
      p.val ^ d • y = 0 := by
  let a := ((q.val^2 : ℤ_[p])^2 - q.val^2) * n
  have h : q.val^2 < (q.val^2)^2 := lt_self_pow₀ (one_lt_pow₀ q.property.one_lt (by decide)) (by decide)
  have ha : a ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h.ne')) (by exact_mod_cast hn.ne')
  refine ⟨a.valuation, fun y e => ?_⟩
  have t : a • y = 0 := by
    have s := b.ringing.scalar b.awake (f := (Fr q)^2) (x := n • y) (a := q.val^2)
      (fun g => by rw [current_apply, current_apply, smul_comm g n, e])
    rw [map_pow, chi_Fr qp] at s
    rw [show a = _ from rfl, mul_smul, Nat.cast_smul_eq_nsmul]
    exact s
  rw [PadicInt.unitCoeff_spec ha, mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at t
  exact (PadicInt.unitCoeff ha).isUnit.smul_eq_zero.mp t

structure Transits (b : Bay p) (q : Primes) (loss : ℕ → ℕ) : Prop where
  raise (L : Level) (Q : Finset Primes) : q ∉ Q → L q = ⊤ →
    Pass b.wheel b.tr (b.j Q) q loss (b.pier L) (b.slip (shoal q L) (some q))
  lower (L : Level) (Q : Finset Primes) : q ∉ Q →
    Pass b.wheel b.tr (b.j Q) q loss (b.pier (shoal q L)) (b.pier L)

lemma transits [Ihara] (qp : q ≠ p) : ∃ loss, Transits b q loss := by
  obtain ⟨n,c⟩ := b.ice qp
  obtain ⟨d,hd⟩ := b.obstruction qp c.pos
  refine ⟨(d+·), fun _ _ nq t => b.raise (fun _ => Nat.le_add_left ..) qp nq t, ?_⟩
  intro L Q nq m k v x fx cool e nz test
  by_contra no
  have h : b.Laden q L Q k v x := ⟨fx,cool,e,test.fixed⟩
  apply nz
  rw [pow_add, mul_smul]
  apply hd
  intro g
  have lg := h.orbit g
  rw [smul_comm g (p.val ^ m)]
  refine b.stranded c (lg.shallow.nsmul _) (fun f r => ?_)
  obtain ⟨l,a,t⟩ := lg.runoff qp nq r
  rw [r.nsmul _ lg.shallow]
  exact not_ne_iff.mp (fun ne => no ⟨_,l,a,t,ne⟩)

lemma passage [Ihara] :
    ∃ loss : Primes → ℕ → ℕ, ∀ q, q ≠ p → Transits b q (loss q) := by
  apply Classical.axiomOfChoice (r := fun q f => q ≠ p → Transits b q f)
  intro q
  by_cases h : q = p
  · exact ⟨id,fun ne => absurd h ne⟩
  obtain ⟨f,u⟩ := b.transits h
  exact ⟨f,fun _ => u⟩
end Bay
end OAI.NumberTheory.RankCircuits.XL.Sys
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Sys.Sounding -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology
open Patch Iw

namespace Bay

variable {p : Primes} [Chebot] [Cofree] [Current] [TyphoonLaw] (b : Bay p)
  {S R Q : Finset Primes} {n : ℕ} {L : Level}

lemma layer (s : Shore p S R L) (dq : Disjoint Q S) (d : Dry b n Q)
    {U} (u : U ⊆ R) {o : Option Primes} (thin : ∀ q, o = some q → q ∈ U) :
    Layer b.anchor S R b.wheel b.tr n (b.j Q) U o
      (b.slip (blank p (dress Q (p.val ^ n) (rim U L))) o) := by
  have t : Tidy p o (rim U L) := fun q e =>
    ⟨s.ne (u (thin q e)),rim_in (thin q e)⟩
  have ne q e := (t q e).1
  have far q e := Finset.disjoint_right.mp dq (s.sub (u (thin q e)))
  have st : Stock (rim U L) := dress_stock s.stock
  refine ⟨?_,b.slip_tr,?_,b.sail d.toGridOK st t far,?_⟩
  · intro g x m
    exact b.slip_here ne g (fun _ fx => blank_local fx _) x m
  · rw [← dress_blank d.np]
    intro i x m
    have n' : ∀ q, o = some q → q ≠ i.val :=
      fun q e h => far q e (h ▸ i.2)
    exact b.slip_here n' _ (fun _ fx => dressed_shift fx i.2) x m
  · intro x m
    obtain ⟨r,h,k⟩ := b.support_slip (dress_stock st) (t.dress far _) m
    refine ⟨r,fun V hv => ?_,k⟩
    obtain ⟨y,my,ny,e⟩ := h V hv
    obtain ⟨f,new⟩ := b.slip_over my

    have ur q hq : V.Ur q :=
      have ⟨qp,top⟩ := s.tame_slots u dq (p.val ^ n) (q := q) hq
      e.ur qp ny (f.sph top)
    exact ⟨fun q hq => ur q (.inl hq), fun q hq hu => ur q (.inr ⟨hq,hu⟩),
      fun q hq => e.st (ne q hq) ny (new q hq)⟩

lemma season (s : Shore p S R L) (dq : Disjoint Q S) (d : Dry b n Q)
    {loss} (pass : ∀ q, q ≠ p → Transits b q (loss q)) :
    Nonempty (Season b.anchor S R b.wheel b.tr (Harbor b.H L) loss n Q) := by
  refine ⟨{
    J := b.j Q
    diamonds := reel_diamonds d.np
    comm_tr := fun _ _ => b.roll_tr _ _
    W := fun U => b.pier (blank p (dress Q (p.val ^ n) (rim U L)))
    T := fun q U => b.slip (blank p (dress Q (p.val ^ n) (rim U L))) (some q)
    main := fun u => b.layer s dq d u (by simp)
    thin := fun u h => b.layer s dq d u (by simpa)
    sub := fun _ _ => b.slip_le
    control := ?_
    raise := ?_
    lower := ?_
  }⟩
  · intro U u
    rw [← dress_blank d.np]
    exact b.control d (s.base_clear u dq)
  · intro U q u hq
    obtain ⟨ne,far,top,e⟩ := s.change u dq (p.val ^ n) hq
    rw [e]
    exact (pass q ne).raise _ Q far top
  · intro U q u hq
    obtain ⟨ne,far,_,e⟩ := s.change u dq (p.val ^ n) hq
    rw [e]
    exact (pass q ne).lower _ Q far

variable [Sea] [Width] [Ihara]

lemma spring (s : Shore p S R L) :
    Spring b.anchor S R b.wheel b.tr (Harbor b.H L) where
  spin := b.spin
  wheel_tr _ _ := b.roll_tr _ _
  pair := b.tr_comm
  base _ := b.base (dress_stock s.stock)
  seasons :=
    have ⟨loss,pass⟩ := b.passage
    ⟨loss,fun _ hn _ aux => b.season s aux.1 (Dry.of_aux hn s.mem aux) pass⟩

theorem sounding : Sounding b b.tr b.Hears where
  centered := SymH.centered
  spring := b.spring
  visible c _ := (b.post_pier c.good).visible
  spectral c _ h := (b.post_pier c.good).support (b.spills c) h
  good _ _ h _ := h.ur
  typhoon := TyphoonLaw.typhoon
end Bay
end OAI.NumberTheory.RankCircuits.XL.Sys
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Sys.Landfall -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology
open Patch Iw

variable {p : Primes}

lemma trace_pair (V : GRep p) (g f : GQ) :
    V.tr g * V.tr f = V.tr (g*f) + chi p f * V.tr (g*f⁻¹) := by
  have e : (V.rho f).adjugate = chi p f • V.rho f⁻¹ := by
    have t := congrArg (· * V.rho f⁻¹) (Matrix.adjugate_mul (V.rho f))
    rw [V.det, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one,
      smul_mul_assoc, one_mul] at t
    exact t
  unfold GRep.tr
  rw [map_mul, map_mul, ← smul_eq_mul (chi p f), ← Matrix.trace_smul,
    ← mul_smul_comm, ← e, Matrix.adjugate_fin_two]
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

namespace Bay
variable (b : Bay p)

abbrev line := FreeAlgebra.lift ℤ_[p] b.seed.tr

lemma page_seed {V : b.packets} (f : V.Fits b.seed) (s : Script p) :
    page V s = ink p (b.line s) := by
  induction s using FreeAlgebra.induction with
  | grade0 => rw [AlgHom.commutes, AlgHom.commutes]; rfl
  | grade1 => rw [page, line, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, f.tr]
  | mul _ _ h k => rw [map_mul, map_mul, map_mul, h, k]
  | add _ _ h k => rw [map_add, map_add, map_add, h, k]

include b
lemma unit_two : IsUnit (2 : ℤ_[p]) := by
  rw [padic_unit_iff, map_ofNat]
  exact two_ne_zero_mod p b.large

lemma play_roll (s : Script p) (g : GA) : Commute (play b.tr s) (roll p b.H g) := by
  induction s using FreeAlgebra.induction with
  | grade0 => rw [AlgHom.commutes]; exact Algebra.commutes _ _
  | grade1 => rw [play, FreeAlgebra.lift_ι_apply]; exact (b.roll_tr _ _).symm
  | mul _ _ h k => rw [map_mul]; exact h.mul_left k
  | add _ _ h k => rw [map_add]; exact h.add_left k

variable [Chebot] [Cofree] [Sea] [Width]

lemma hearing {N r} (h : Classic.Heard p N r b.seed.trFr) :
    ∃ t : Finset b.H, (∀ x ∈ t, Fixed (Level.gamma0 N) x) ∧
      ∀ s : Script p, (∀ x ∈ t, play b.tr s x = 0) →
        ‖b.line s‖ ≤ (p.val : ℝ)⁻¹ ^ r := by
  classical
  obtain ⟨ι, _, x, d, fx, -, e⟩ := h
  let z := Divs.coin p r
  let t : Finset b.H := Finset.univ.image x
  have mem i : x i ∈ t := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  let L : End ℤ_[p] b.H →ₗ[ℤ_[p]] Divs p := ∑ i, (d i).comp (LinearMap.applyₗ (x i))
  have app u : L u = ∑ i, d i (u (x i)) := LinearMap.sum_apply ..

  have ht g : L (b.tr g) = b.seed.tr g • z := by
    obtain ⟨q,test,u,w⟩ := b.replace_seed g t (Divs.torsion p z) e
    rw [app,w]
    exact (Finset.sum_congr rfl (fun i _ => congrArg (d i) (u _ (mem i)))).trans test
  refine ⟨t, ?_, fun s k => ?_⟩
  · intro y hy
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hy
    exact fx i

  have one : b.seed.tr 1 = 2 := by simp [GRep.tr]
  have kill : b.line s • z = 0 := by
    have E : L (play b.tr s) = _ :=
      b.ringing.words b.unit_two L z one (trace_pair _) ht s
    rw [line, ← E, app]
    exact Finset.sum_eq_zero (fun i _ => by rw [k _ (mem i), map_zero])
  have := (Divs.smul_coin_eq_zero _ _ _).mp kill
  rw [← map_zero (residue p r), residue_eq_iff_norm, sub_zero] at this
  simpa using this

end Bay

variable [Chebot] [Cofree] [Sea] [Width]

lemma Voyage.visible [Gal.Inertia] [Classic.Voice]
    {b : Bay p} {goal N} (v : Voyage b goal N) (bud : Classic.Bud p N b.seed.trFr) :
    Visible b.tr (Harbor b.H v.L v.sourceU) v.Z := by
  classical
  intro ε hε
  obtain ⟨r,hr⟩ := exists_pow_lt_of_lt_one hε
    (inv_lt_one_of_one_lt₀ (show (1:ℝ) < p.val by exact_mod_cast p.property.one_lt))
  obtain ⟨e,step⟩ := bud r
  obtain ⟨t,f,test⟩ := b.hearing (Classic.Voice.detect b.large b.diagnostic
    (mul_ne_zero v.launch.level.ne' (pow_ne_zero _ p.property.ne_zero)) step)
  let g := heel v.slots
  refine ⟨t.image (g • ·), ?_, fun s hs => ?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact v.heel_fixed x.centered (f x hx)
  rw [b.page_seed v.source, ink_norm]
  refine (test s (fun x hx => ?_)).trans_lt hr
  have u := DFunLike.congr_fun (b.play_roll s g).eq x
  have kz : g • play b.tr s x = 0 := u.symm.trans (hs _ (Finset.mem_image_of_mem _ hx))
  exact (smul_left_cancel_iff g).mp (kz.trans (smul_zero g).symm)

omit [Chebot] [Cofree] [Sea] [Width] in
lemma Bay.relocate (b : Bay p) (t : Primes → ℤ_[p]) {M d B r : ℕ} (hr : 0 < r)
    {x : b.H} (hx : Fixed (blank p (Level.full M)) x)
    (short : Cool (kPieces b.wheel) d x)
    (order : addOrderOf x = p.val ^ r)
    (e : ∀ q : Primes, B < q.val → Hec q x = t q • x) :
    ∃ y : SymH p t, Classic.Short p M d y ∧ p.val^r • y = 0 ∧ p.val^(r-1) • y ≠ 0 ∧
      ∀ q : Primes, B < q.val → Hec q y = t q • y := by
  have l : Localized p t x.val :=
    large_iff.mpr ⟨B, fun q h => nilAt.of_eigen (by rw [← SymH.val_Hec, e q h, map_smul])⟩
  obtain ⟨y,hy⟩ := (SymH.exists_val _).mpr ⟨x.centered_val,l⟩
  have k (a : ℕ) : a • y = 0 ↔ p.val ^ r ∣ a := by
    rw [← order, addOrderOf_dvd_iff_nsmul_eq_zero]
    rw [← (SymH.val_injective (t := t)).eq_iff, map_nsmul, hy, ← map_nsmul, map_zero,
      ← map_zero (SymH.val (t := b.seed.trFr)), SymH.val_injective.eq_iff]

  have f : Fixed (blank p (Level.full M)) y := by
    rwa [← SymH.fixed_val, hy, SymH.fixed_val]
  refine ⟨y,⟨fixed_blank.mp f,.inr ?_⟩,(k _).mpr dvd_rfl,?_,fun q h => ?_⟩
  · refine short.transfer (fun z w => w.val = z.val) hy ?_ ?_ ?_
    · exact fun e => SymH.val_injective (by rw [e,map_zero,map_zero])
    · intro _ _ e; rw [map_nsmul, map_nsmul, e]
    intro z w e i
    refine .inr ⟨i, ?_⟩
    change (hereK p (gen p i) • w - w).val = (hereK p (gen p i) • z - z).val
    rw [map_sub, map_sub, SymH.val_shift, SymH.val_shift, e]
  · exact mt (k _).mp (Nat.not_dvd_of_pos_of_lt (pow_pos p.property.pos _)
      (pow_lt_pow_right₀ p.property.one_lt (by omega)))
  · apply SymH.val_injective
    rw [SymH.val_Hec, map_smul, hy, ← SymH.val_Hec, e q h, map_smul]

theorem jump [Current] [Classic.Voice] [Gal.Inertia]
    [Ihara] [TyphoonLaw] [Patch.Standard] : Jump where
  signal {p seed goal N} h bud := by
    obtain ⟨b,rfl,⟨v⟩⟩ := h.voyage
    obtain ⟨M,nz,C,w⟩ := v.sunshine b.sounding (v.visible bud)
    obtain ⟨B,out⟩ := large_iff.mp ((eventually_cofinite_ne p).and (large_not_dvd nz))
    let := bell
    refine ⟨Bell.diagnostic goal h.three_le h.adequate.irred, M,B,C,nz,fun r hr => ?_⟩
    obtain ⟨x,f,n,c,e⟩ := w r
    refine b.relocate _ hr f c n (fun q hq => ?_)
    obtain ⟨ne,nd⟩ := out q hq
    exact (b.es ne (f.sph (by rw [blank_ne _ ne, Level.full_of_not_dvd nd]))).symm.trans (e _)
end OAI.NumberTheory.RankCircuits.XL.Sys
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Sys.Vapor -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology
open Analytic

variable {p : Primes}

lemma vapor_torsion (s : Sect (V p)) : ∃ k : ℕ, (p.val ^ k : ℕ) • s = 0 := by
  obtain ⟨N,hN,f⟩ := exists_fixed_full s
  have : NeZero N := ⟨hN⟩
  have vanish (g : GA) : ∀ᶠ k : ℕ in atTop, (p.val ^ k : ℕ) • s g = 0 := by
    obtain ⟨k,h⟩ := V.torsion (s g)
    filter_upwards [eventually_ge_atTop k] with i hi
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [pow_add, mul_comm, mul_smul, h, smul_zero]
  obtain ⟨k,h⟩ := (eventually_all.mpr fun i => vanish (ig (compRep N i))).exists
  refine ⟨k,(cover_comp N).ext (f.smul _) Fixed.zero ?_⟩
  exact h

namespace Bay

variable (b : Bay p)

abbrev vapor : b.H →ₗ[ℤ_[p]] Sect (V p) :=
  SymH.bridge p b.seed.trFr Loop

variable [Chebot] [Germs] [Sparks]

lemma vapor_bridge : SymH.IsBridge p b.seed.trFr Loop b.vapor :=
  Germs.bridge b.diagnostic (Sparks.law p)

lemma vapor_at {x : b.H} {N : ℕ} (hN : 3 ≤ N) (h : Fixed (Level.full N) x) (k : KA) :
    At N (b.vapor x (ig k)) :=
  Sparks.stage hN (b.vapor_bridge.loops x _) (Germs.symbol_par ((x.fixed_val _).mpr h) k)

lemma vapor_eq :
    ∃ s : Seawater p b.seed.trFr,
      letI := s.action
      ∀ (g : GQ) (x : b.H), b.vapor (g • x) = g • b.vapor x := by
  let : DistribMulAction GQ b.H :=
    DistribMulAction.compHom _ (SymH.transport p b.seed.trFr Loop GQ)
  have eq (g : GQ) (x : b.H) : b.vapor (g • x) = g • b.vapor x :=
    SymH.bridge_transport b.vapor_bridge g x
  refine ⟨{
    linear := ⟨fun g _ _ => (SymH.transport p b.seed.trFr Loop GQ g).map_smul ..⟩
    adelic := ⟨fun _ _ _ => SymH.transport_shift ..⟩
    smooth := ?_ },eq⟩
  intro x g
  have lim : Tendsto (g⁻¹ * ·) (𝓝 g) (𝓝 1) := by simpa using (continuous_id.tendsto g).const_mul g⁻¹
  filter_upwards [lim.eventually (sect_smooth (b.vapor x))] with h hh
  exact b.vapor_bridge.injective (by rw [eq, eq, ← inv_smul_eq_iff, ← mul_smul]; exact hh)
end Bay
end OAI.NumberTheory.RankCircuits.XL.Sys
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Sys.Rain -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology
open Analytic


theorem rain [Chebot] [Germs] [Sparks] [GK.Envelope] [Fiber.Spec] : Sea := by
  classical
  constructor
  intro p b
  obtain ⟨s,eq⟩ := b.vapor_eq
  apply salt_buoyant s
  let := s.action
  let := s.adelic
  let : SMulCommClass GA GQ b.H := .symm _ _ _
  have map := b.vapor_bridge
  constructor
  · intro q h
    obtain ⟨n,c⟩ := Fiber.Spec.holds p q h.symm
    exact ⟨n,c.submodule b.vapor map.shift eq vapor_torsion map.injective map.image⟩
  · intro U hU B hB hBp
    obtain ⟨C,bound⟩ := GK.Envelope.bound p U hU B hB 0
    refine ⟨C,?_⟩
    intro m T good
    have hN : 3 ≤ B*p.val^m := by
      have bp := Nat.le_of_dvd (Nat.pos_of_ne_zero hB) hBp
      have odd := b.anchor.three_le
      exact le_trans (by omega : 3 ≤ B) (Nat.le_mul_of_pos_right B (pow_pos p.property.pos _))
    rw [← Finset.card_image_of_injective T map.injective]
    apply bound m b.seed.trFr
    intro _ hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨z,f,g,e⟩ := good x hx
    constructor
    · rw [← map_nsmul, z, map_zero]
    · exact x.centered.map _ map.shift
    · exact f.map _ map.shift
    · intro σ hσ
      rw [← eq, g σ hσ]
    · exact b.vapor_at hN f
    · intro q _ hq
      rw [← map_Hec _ _ map.shift, e q (fun h => hq (dvd_mul_of_dvd_left h _)), map_smul]
end OAI.NumberTheory.RankCircuits.XL.Sys
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Assembly -/
section
section
namespace OAI.NumberTheory.RankCircuits.XL.Assembly


scoped instance : Auto.Germs := Auto.germs
scoped instance : Auto.Ihara := Auto.ihara
scoped instance : Auto.Width := Auto.width
scoped instance : Auto.Cofree := Cross.cofree
scoped instance : Iw.Beam := Iw.beam
scoped instance : Cross.Fan := Cross.fan
scoped instance : Analytic.Lantern := Quasi.lantern
scoped instance : Quasi.Criterion := Quasi.criterion
scoped instance : Classic.Voice := Classic.voice
scoped instance : Classic.Reverie := Classic.reverie


scoped instance : OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Weighted := Quasi.weighted
scoped instance : Analytic.Generic := Analytic.generic
scoped instance : Analytic.FiberAPI := Analytic.fiberAPI
scoped instance : Analytic.Sparks := Analytic.sparks
scoped instance : GK.Envelope := GK.envelope
scoped instance (F : Type*) [Field F] : Silk.MicAPI F := Silk.micAPI F
scoped instance : Fiber.Geometry := Fiber.geometry
scoped instance : Fiber.Spec := Fiber.spec


scoped instance : Seed.Ells := Seed.swoop.1
scoped instance : Seed.Scout := Seed.swoop.2.1
scoped instance : North.Chebot := Seed.swoop.2.2
scoped instance : Sys.Bell := Sys.bell
scoped instance : Gal.AtP := Pit.atP
scoped instance : Gal.Inertia := Gal.Lode.inertia_law
scoped instance : Gal.Twist := Gal.Lode.twist_law


scoped instance : Sys.Sea := Sys.rain
scoped instance : Sys.Current := Sys.water
scoped instance : Sys.TyphoonLaw := DL.typhoonLaw
scoped instance : Sys.Euler := DL.euler
scoped instance : Classic.Concert := Classic.Music.concert
scoped instance : Reef.Geometry := Reef.geometry
scoped instance : Reef.Ledge := Reef.ledge
scoped instance : Reef.Jetty := Reef.jetty


scoped instance : Iw.Gear := Iw.gear
scoped instance [Gal.TW] : Gal.Loom := Gal.loom
scoped instance [Gal.TW] : Patch.Standard := Patch.standard
scoped instance [Gal.TW] : Sys.Jump := Sys.jump

theorem combine [Gal.TW] [EC.Spinnaker] [Seed.Octagon] : Modularity :=
  fun E _ => EC.modular E

end OAI.NumberTheory.RankCircuits.XL.Assembly
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.EC.Ore -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC


structure Gold (K : Type*) [Field K] [CharZero K] where
  turn : K →+* K
  twice (x) : turn (turn x) = x
  descend {x} : turn x = x → ∃ q : ℚ, (q : K) = x
  d : K
  root : d ^ 2 = 5
  flip : turn d = -d

namespace Gold

variable {K : Type*} [Field K] [CharZero K] (G : Gold K)

theorem norm (x : K) : ∃ q : ℚ, (q : K) = x * G.turn x :=
  G.descend (by rw [map_mul,G.twice,mul_comm])

theorem flipRoot {x : K} (h : x ^ 2 = 5) : G.turn x = -x := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans G.root.symm) with rfl|rfl
  · exact G.flip
  · rw [map_neg,G.flip]

include G

theorem nonneg {q : ℚ} {x : K} (h : x ^ 2 = q) : 0 ≤ q := by
  have e : G.turn x ^ 2 = x ^ 2 := by rw [← map_pow,h,map_ratCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with s|s
  · obtain ⟨r,rfl⟩ := G.descend s
    have e : r ^ 2 = q := by
      apply Rat.cast_injective (α := K)
      change (Rat.castHom K) (r ^ 2) = (Rat.castHom K) q
      rw [map_pow]
      exact h
    rw [← e]
    positivity
  obtain ⟨r,t⟩ := G.descend (x := G.d * x) (by rw [map_mul,G.flip,s,neg_mul_neg])
  have : r ^ 2 = 5 * q := by
    apply Rat.cast_injective (α := K)
    change (Rat.castHom K) (r ^ 2) = (Rat.castHom K) (5 * q)
    rw [map_pow,map_mul,map_ofNat]
    change (r : K) ^ 2 = 5 * (q : K)
    rw [t,mul_pow,G.root,h]
  nlinarith

theorem cube {q : ℚ} {x : K} (h : x ^ 3 = q) : ∃ r : ℚ, r ^ 3 = q := by
  obtain ⟨t,e⟩ := G.norm x
  have e' : (t : K) ^ 3 = q * (q : K) := by rw [e,mul_pow, ← map_pow,h,map_ratCast]
  have u : t ^ 3 = q * q := by
    apply Rat.cast_injective (α := K)
    change (Rat.castHom K) (t ^ 3) = (Rat.castHom K) (q * q)
    rw [map_pow,map_mul]
    exact e'
  exact ⟨q/t, by grind⟩

end Gold

variable {K : Type*} [Field K]



structure Gyre (a b : K) where
  s : K
  p : K
  apart : s ^ 2 - 4 * p ≠ 0
  rel : -2 * a * s - 4 * b - 6 * p * s + s ^ 3 = 0
  rel' : a ^ 2 - 2 * a * p - 4 * b * s + 5 * p ^ 2 - p * s ^ 2 = 0

def Rich (a b : ℚ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : CharZero K),
    Nonempty (Gold K) ∧ Nonempty (Gyre (a : K) (b : K))

def Twice (a b x z : K) : Prop :=
  (x ^ 2 - a) ^ 2 - 8 * b * x = 4 * z * (x ^ 3 + a * x + b)

open Reef

theorem twice_of_point {E : WeierstrassCurve K} [E.IsShortNF]
    {P : Pt E} (h : P ≠ 0) (ne : 2 • P ≠ 0) :
    Twice E.a₄ E.a₆ P.x (2 • P).x := by
  rw [two_smul] at *
  obtain ⟨m,c⟩ := Pt.exists_chord h h ne
  have x := c.x_add
  have d := c.tangent_eq
  simp [Pt.dx,Pt.dy] at x d
  rw [x]
  unfold Twice
  focus (rename_i _ri0 _ri1; exact (Classical.byContradiction fun deny ↦ let _d0 := Kron.interpret 5 (Kron.push K P.x (Kron.push K E.a₄ (Kron.push K E.a₆ (Kron.push K m (Kron.push K P.y (Kron.fallback K)))))); have _d1 := _d0.add; have _d2 := Kron.Model.sub _d0; have _d3 := Kron.Model.pow _d0; have _d4 := _d3 P.x (Kron.atom 0); have _d5 := Kron.interpret_atom 5 (Kron.push K P.x (Kron.push K E.a₄ (Kron.push K E.a₆ (Kron.push K m (Kron.push K P.y (Kron.fallback K)))))); have _d6 := _d5 0 (Eq.refl true); have _d7 := _d4 Kron.Bin.one.twice _d6; have _d8 := _d5 1 (Eq.refl true); have _d9 := _d0.mul; have _d10 := _d0.num; have _d11 := _d5 2 (Eq.refl true); have _d12 := _d10 4; have _d13 := _d5 3 (Eq.refl true); have _d14 := _d3 m (Kron.atom 3) Kron.Bin.one.twice _d13; have _d15 := _d1 (P.x ^ OfNat.ofNat 3 + E.a₄ * P.x) (Kron.basic.add (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.basic.mul (Kron.atom 1) (Kron.atom 0))) E.a₆ (Kron.atom 2) (_d1 (P.x ^ OfNat.ofNat 3) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (E.a₄ * P.x) (Kron.basic.mul (Kron.atom 1) (Kron.atom 0)) (_d4 Kron.Bin.one.plus _d6) (_d9 E.a₄ (Kron.atom 1) P.x (Kron.atom 0) _d8 _d6)) _d11; have _d16 := _d5 4 (Eq.refl true); have _d17 := _d10 3; have _d18 := _d10 2; Wind.boom (-OfNat.ofNat 4 * m ^ 2 * (P.y ^ OfNat.ofNat 2 - (P.x ^ OfNat.ofNat 3 + E.a₄ * P.x + E.a₆)) + (E.a₄ + (OfNat.ofNat 3 * P.x ^ 2 + OfNat.ofNat 2 * (P.y * m))) * (m * (OfNat.ofNat 2 * P.y) - (OfNat.ofNat 3 * P.x ^ OfNat.ofNat 2 + E.a₄))) ((P.x ^ OfNat.ofNat 2 - E.a₄) ^ OfNat.ofNat 2 - OfNat.ofNat 8 * E.a₆ * P.x - OfNat.ofNat 4 * (m ^ OfNat.ofNat 2 - P.x - P.x) * (P.x ^ OfNat.ofNat 3 + E.a₄ * P.x + E.a₆)) (Wind.eqSum (-OfNat.ofNat 4 * m ^ 2 * (P.y ^ OfNat.ofNat 2 - (P.x ^ OfNat.ofNat 3 + E.a₄ * P.x + E.a₆))) ((E.a₄ + (OfNat.ofNat 3 * P.x ^ 2 + OfNat.ofNat 2 * (P.y * m))) * (m * (OfNat.ofNat 2 * P.y) - (OfNat.ofNat 3 * P.x ^ OfNat.ofNat 2 + E.a₄))) (Wind.eqScale (-OfNat.ofNat 4 * m ^ 2) (P.y ^ OfNat.ofNat 2 - (P.x ^ OfNat.ofNat 3 + E.a₄ * P.x + E.a₆)) (Wind.eqDifference (P.y ^ OfNat.ofNat 2) (P.x ^ OfNat.ofNat 3 + E.a₄ * P.x + E.a₆) (seqn h))) (Wind.eqScale (E.a₄ + (OfNat.ofNat 3 * P.x ^ 2 + OfNat.ofNat 2 * (P.y * m))) (m * (OfNat.ofNat 2 * P.y) - (OfNat.ofNat 3 * P.x ^ OfNat.ofNat 2 + E.a₄)) (Wind.eqDifference (m * (OfNat.ofNat 2 * P.y)) (OfNat.ofNat 3 * P.x ^ OfNat.ofNat 2 + E.a₄) d))) (Wind.neDifference ((P.x ^ OfNat.ofNat 2 - E.a₄) ^ OfNat.ofNat 2 - OfNat.ofNat 8 * E.a₆ * P.x) (OfNat.ofNat 4 * (m ^ OfNat.ofNat 2 - P.x - P.x) * (P.x ^ OfNat.ofNat 3 + E.a₄ * P.x + E.a₆)) deny) (Kron.Model.finish _d0 ((P.x ^ OfNat.ofNat 2 - E.a₄) ^ OfNat.ofNat 2 - OfNat.ofNat 8 * E.a₆ * P.x - OfNat.ofNat 4 * (m ^ OfNat.ofNat 2 - P.x - P.x) * (P.x ^ OfNat.ofNat 3 + E.a₄ * P.x + E.a₆) + (-OfNat.ofNat 4 * m ^ 2 * (P.y ^ OfNat.ofNat 2 - (P.x ^ OfNat.ofNat 3 + E.a₄ * P.x + E.a₆)) + (E.a₄ + (OfNat.ofNat 3 * P.x ^ 2 + OfNat.ofNat 2 * (P.y * m))) * (m * (OfNat.ofNat 2 * P.y) - (OfNat.ofNat 3 * P.x ^ OfNat.ofNat 2 + E.a₄)))) (Kron.basic.add (Kron.basic.diff (Kron.basic.diff (Kron.basic.pow (Kron.basic.diff (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.atom 1)) Kron.Bin.one.twice) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 8) (Kron.atom 2)) (Kron.atom 0))) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.diff (Kron.basic.diff (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice) (Kron.atom 0)) (Kron.atom 0))) (Kron.basic.add (Kron.basic.add (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.basic.mul (Kron.atom 1) (Kron.atom 0))) (Kron.atom 2)))) (Kron.basic.add (Kron.basic.mul (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 4)) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice)) (Kron.basic.diff (Kron.basic.pow (Kron.atom 4) Kron.Bin.one.twice) (Kron.basic.add (Kron.basic.add (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.basic.mul (Kron.atom 1) (Kron.atom 0))) (Kron.atom 2)))) (Kron.basic.mul (Kron.basic.add (Kron.atom 1) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 3) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.num 2) (Kron.basic.mul (Kron.atom 4) (Kron.atom 3))))) (Kron.basic.diff (Kron.basic.mul (Kron.atom 3) (Kron.basic.mul (Kron.basic.num 2) (Kron.atom 4))) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 3) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) (Kron.atom 1)))))) (OfNat.ofNat 0) (Kron.basic.num 0) (_d1 ((P.x ^ OfNat.ofNat 2 - E.a₄) ^ OfNat.ofNat 2 - OfNat.ofNat 8 * E.a₆ * P.x - OfNat.ofNat 4 * (m ^ OfNat.ofNat 2 - P.x - P.x) * (P.x ^ OfNat.ofNat 3 + E.a₄ * P.x + E.a₆)) (Kron.basic.diff (Kron.basic.diff (Kron.basic.pow (Kron.basic.diff (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.atom 1)) Kron.Bin.one.twice) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 8) (Kron.atom 2)) (Kron.atom 0))) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.diff (Kron.basic.diff (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice) (Kron.atom 0)) (Kron.atom 0))) (Kron.basic.add (Kron.basic.add (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.basic.mul (Kron.atom 1) (Kron.atom 0))) (Kron.atom 2)))) (-OfNat.ofNat 4 * m ^ 2 * (P.y ^ OfNat.ofNat 2 - (P.x ^ OfNat.ofNat 3 + E.a₄ * P.x + E.a₆)) + (E.a₄ + (OfNat.ofNat 3 * P.x ^ 2 + OfNat.ofNat 2 * (P.y * m))) * (m * (OfNat.ofNat 2 * P.y) - (OfNat.ofNat 3 * P.x ^ OfNat.ofNat 2 + E.a₄))) (Kron.basic.add (Kron.basic.mul (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 4)) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice)) (Kron.basic.diff (Kron.basic.pow (Kron.atom 4) Kron.Bin.one.twice) (Kron.basic.add (Kron.basic.add (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.basic.mul (Kron.atom 1) (Kron.atom 0))) (Kron.atom 2)))) (Kron.basic.mul (Kron.basic.add (Kron.atom 1) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 3) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.num 2) (Kron.basic.mul (Kron.atom 4) (Kron.atom 3))))) (Kron.basic.diff (Kron.basic.mul (Kron.atom 3) (Kron.basic.mul (Kron.basic.num 2) (Kron.atom 4))) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 3) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) (Kron.atom 1))))) (_d2 ((P.x ^ OfNat.ofNat 2 - E.a₄) ^ OfNat.ofNat 2 - OfNat.ofNat 8 * E.a₆ * P.x) (Kron.basic.diff (Kron.basic.pow (Kron.basic.diff (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.atom 1)) Kron.Bin.one.twice) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 8) (Kron.atom 2)) (Kron.atom 0))) (OfNat.ofNat 4 * (m ^ OfNat.ofNat 2 - P.x - P.x) * (P.x ^ OfNat.ofNat 3 + E.a₄ * P.x + E.a₆)) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.diff (Kron.basic.diff (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice) (Kron.atom 0)) (Kron.atom 0))) (Kron.basic.add (Kron.basic.add (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.basic.mul (Kron.atom 1) (Kron.atom 0))) (Kron.atom 2))) (_d2 ((P.x ^ OfNat.ofNat 2 - E.a₄) ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.basic.diff (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.atom 1)) Kron.Bin.one.twice) (OfNat.ofNat 8 * E.a₆ * P.x) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 8) (Kron.atom 2)) (Kron.atom 0)) (_d3 (P.x ^ OfNat.ofNat 2 - E.a₄) (Kron.basic.diff (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.atom 1)) Kron.Bin.one.twice (_d2 (P.x ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) E.a₄ (Kron.atom 1) _d7 _d8)) (_d9 (OfNat.ofNat 8 * E.a₆) (Kron.basic.mul (Kron.basic.num 8) (Kron.atom 2)) P.x (Kron.atom 0) (_d9 (OfNat.ofNat 8) (Kron.basic.num 8) E.a₆ (Kron.atom 2) (_d10 8) _d11) _d6)) (_d9 (OfNat.ofNat 4 * (m ^ OfNat.ofNat 2 - P.x - P.x)) (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.diff (Kron.basic.diff (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice) (Kron.atom 0)) (Kron.atom 0))) (P.x ^ OfNat.ofNat 3 + E.a₄ * P.x + E.a₆) (Kron.basic.add (Kron.basic.add (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.basic.mul (Kron.atom 1) (Kron.atom 0))) (Kron.atom 2)) (_d9 (OfNat.ofNat 4) (Kron.basic.num 4) (m ^ OfNat.ofNat 2 - P.x - P.x) (Kron.basic.diff (Kron.basic.diff (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice) (Kron.atom 0)) (Kron.atom 0)) _d12 (_d2 (m ^ OfNat.ofNat 2 - P.x) (Kron.basic.diff (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice) (Kron.atom 0)) P.x (Kron.atom 0) (_d2 (m ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice) P.x (Kron.atom 0) _d14 _d6) _d6)) _d15)) (_d1 (-OfNat.ofNat 4 * m ^ 2 * (P.y ^ OfNat.ofNat 2 - (P.x ^ OfNat.ofNat 3 + E.a₄ * P.x + E.a₆))) (Kron.basic.mul (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 4)) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice)) (Kron.basic.diff (Kron.basic.pow (Kron.atom 4) Kron.Bin.one.twice) (Kron.basic.add (Kron.basic.add (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.basic.mul (Kron.atom 1) (Kron.atom 0))) (Kron.atom 2)))) ((E.a₄ + (OfNat.ofNat 3 * P.x ^ 2 + OfNat.ofNat 2 * (P.y * m))) * (m * (OfNat.ofNat 2 * P.y) - (OfNat.ofNat 3 * P.x ^ OfNat.ofNat 2 + E.a₄))) (Kron.basic.mul (Kron.basic.add (Kron.atom 1) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 3) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.num 2) (Kron.basic.mul (Kron.atom 4) (Kron.atom 3))))) (Kron.basic.diff (Kron.basic.mul (Kron.atom 3) (Kron.basic.mul (Kron.basic.num 2) (Kron.atom 4))) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 3) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) (Kron.atom 1)))) (_d9 (-OfNat.ofNat 4 * m ^ 2) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 4)) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice)) (P.y ^ OfNat.ofNat 2 - (P.x ^ OfNat.ofNat 3 + E.a₄ * P.x + E.a₆)) (Kron.basic.diff (Kron.basic.pow (Kron.atom 4) Kron.Bin.one.twice) (Kron.basic.add (Kron.basic.add (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.basic.mul (Kron.atom 1) (Kron.atom 0))) (Kron.atom 2))) (_d9 (-OfNat.ofNat 4) (Kron.basic.neg (Kron.basic.num 4)) (m ^ 2) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice) (_d0.neg (OfNat.ofNat 4) (Kron.basic.num 4) _d12) _d14) (_d2 (P.y ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 4) Kron.Bin.one.twice) (P.x ^ OfNat.ofNat 3 + E.a₄ * P.x + E.a₆) (Kron.basic.add (Kron.basic.add (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.basic.mul (Kron.atom 1) (Kron.atom 0))) (Kron.atom 2)) (_d3 P.y (Kron.atom 4) Kron.Bin.one.twice _d16) _d15)) (_d9 (E.a₄ + (OfNat.ofNat 3 * P.x ^ 2 + OfNat.ofNat 2 * (P.y * m))) (Kron.basic.add (Kron.atom 1) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 3) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.num 2) (Kron.basic.mul (Kron.atom 4) (Kron.atom 3))))) (m * (OfNat.ofNat 2 * P.y) - (OfNat.ofNat 3 * P.x ^ OfNat.ofNat 2 + E.a₄)) (Kron.basic.diff (Kron.basic.mul (Kron.atom 3) (Kron.basic.mul (Kron.basic.num 2) (Kron.atom 4))) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 3) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) (Kron.atom 1))) (_d1 E.a₄ (Kron.atom 1) (OfNat.ofNat 3 * P.x ^ 2 + OfNat.ofNat 2 * (P.y * m)) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 3) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.num 2) (Kron.basic.mul (Kron.atom 4) (Kron.atom 3)))) _d8 (_d1 (OfNat.ofNat 3 * P.x ^ 2) (Kron.basic.mul (Kron.basic.num 3) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) (OfNat.ofNat 2 * (P.y * m)) (Kron.basic.mul (Kron.basic.num 2) (Kron.basic.mul (Kron.atom 4) (Kron.atom 3))) (_d9 (OfNat.ofNat 3) (Kron.basic.num 3) (P.x ^ 2) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) _d17 _d7) (_d9 (OfNat.ofNat 2) (Kron.basic.num 2) (P.y * m) (Kron.basic.mul (Kron.atom 4) (Kron.atom 3)) _d18 (_d9 P.y (Kron.atom 4) m (Kron.atom 3) _d16 _d13)))) (_d2 (m * (OfNat.ofNat 2 * P.y)) (Kron.basic.mul (Kron.atom 3) (Kron.basic.mul (Kron.basic.num 2) (Kron.atom 4))) (OfNat.ofNat 3 * P.x ^ OfNat.ofNat 2 + E.a₄) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 3) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) (Kron.atom 1)) (_d9 m (Kron.atom 3) (OfNat.ofNat 2 * P.y) (Kron.basic.mul (Kron.basic.num 2) (Kron.atom 4)) _d13 (_d9 (OfNat.ofNat 2) (Kron.basic.num 2) P.y (Kron.atom 4) _d18 _d16)) (_d1 (OfNat.ofNat 3 * P.x ^ OfNat.ofNat 2) (Kron.basic.mul (Kron.basic.num 3) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) E.a₄ (Kron.atom 1) (_d9 (OfNat.ofNat 3) (Kron.basic.num 3) (P.x ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) _d17 _d7) _d8))))) (Kron.Model.zero _d0) (Eq.refl true))))

def whirl {a b x z : K} (ne : x ≠ z) (u : Twice a b x z) (v : Twice a b z x) :
    Gyre a b where
  s := x+z
  p := x*z
  apart := by
    rw [show (x+z)^2-4*(x*z) = (x-z)^2 by ring]
    exact pow_ne_zero _ (sub_ne_zero.mpr ne)
  rel := by
    unfold Twice at u v
    apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination u - v
  rel' := by
    unfold Twice at u v
    apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination x*v - z*u

theorem descendGyre {L : Type*} [Field L] {a b : K} (f : K →+* L)
    (g : Gyre (f a) (f b)) (hs : g.s ∈ Set.range f) (hp : g.p ∈ Set.range f) :
    Nonempty (Gyre a b) := by
  obtain ⟨s,es⟩ := hs
  obtain ⟨p,ep⟩ := hp
  refine ⟨⟨s,p,?_,?_,?_⟩⟩
  · intro h
    apply g.apart
    rw [← es,← ep,← map_pow,← map_ofNat f,← map_mul,← map_sub,h,map_zero]
  · apply f.injective
    simpa [es,ep,map_ofNat] using g.rel
  · apply f.injective
    simpa [es,ep,map_ofNat] using g.rel'
end OAI.NumberTheory.RankCircuits.XL.EC
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.EC.Tide -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

open Reef

variable {K : Type*} [Field K] {E : WeierstrassCurve K} {P : Pt E}

theorem turn_twice (h : 5 • P = 0) : 2 • (2 • P) = -P := by
  rwa [← add_eq_zero_iff_eq_neg,smul_smul,← succ_nsmul]

theorem turn_ne (p : P ≠ 0) (h : 5 • P = 0) : 2 • P ≠ 0 := by
  intro e
  exact p (by simpa [e] using (turn_twice h).symm)

theorem turn_apart (p : P ≠ 0) (h : 5 • P = 0) : P.x ≠ (2 • P).x := by
  have d := turn_twice h
  apply (Pt.x_eq_iff p (turn_ne p h)).not.mpr
  rintro (e|e)
  · apply p; rw [two_smul] at e; exact (add_eq_left).mp e.symm
  · apply turn_ne p h
    rw [← neg_eq_iff_eq_neg] at e
    rw [← e,smul_neg,← e,neg_neg] at d
    rwa [two_smul,add_eq_zero_iff_eq_neg]

theorem reverse_twice [E.IsShortNF] (p : P ≠ 0) (h : 5 • P = 0) :
    Twice E.a₄ E.a₆ (2 • P).x P.x := by
  simpa only [turn_twice h,Pt.x_neg] using twice_of_point (turn_ne p h)
    (by rw [turn_twice h]; exact neg_ne_zero.mpr p)

theorem of_twice [CharZero K] [E.IsShortNF] (p : P ≠ 0)
    {z : K} (u : Twice E.a₄ E.a₆ P.x z) :
    2 • P ≠ 0 ∧ (2 • P).x = z := by
  have h : P.y ≠ 0 := by
    intro e
    have g := Pt.gradient p
    simp [Pt.dx,Pt.dy,e] at g
    unfold Twice at u
    have hsq : (3 * P.x ^ 2 + E.a₄) ^ 2 = 0 := by
      linear_combination u - (8 * P.x + 4 * z) * seqn p + (8 * P.x + 4 * z) * P.y * e
    exact g (mul_self_eq_zero.mp (by rw [← sq]; exact hsq))
  have d : P.dy ≠ 0 := by simp [Pt.dy,h]
  have ne : 2 • P ≠ 0 := by rwa [two_smul,Ne,← Pt.dy_eq_zero_iff p]
  have v := twice_of_point p ne
  refine ⟨ne,?_⟩
  unfold Twice at u v
  rw [← seqn p] at u v
  exact mul_left_cancel₀ (by norm_num : (4 : K) ≠ 0)
    (mul_right_cancel₀ (pow_ne_zero _ h) (v.symm.trans u))

theorem five_of_turn [CharZero K] [E.IsShortNF] (p : P ≠ 0)
    {z : K} (ne : P.x ≠ z) (u : Twice E.a₄ E.a₆ P.x z) (v : Twice E.a₄ E.a₆ z P.x) :
    5 • P = 0 := by
  obtain ⟨q,rfl⟩ := of_twice p u
  obtain ⟨r,x⟩ := of_twice q v
  rcases (Pt.x_eq_iff r p).mp x with e|e
  · exfalso
    apply (Pt.x_eq_iff p q).not.mp ne
    right
    have w := (sub_eq_zero.mpr e)
    rw [← add_eq_zero_iff_eq_neg]
    convert w using 1; abel
  · rwa [← add_eq_zero_iff_eq_neg,smul_smul,← succ_nsmul] at e
end OAI.NumberTheory.RankCircuits.XL.EC
end
end
end

