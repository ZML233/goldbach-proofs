import Conjectures.Bsd.LfunctionRational.Part03
import Conjectures.Bsd.LfunctionRational.Part14
import Conjectures.Bsd.LfunctionRational.Part16
import Conjectures.Bsd.LfunctionRational.Part17
import Conjectures.Bsd.LfunctionRational.Part51
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Prod.Lex

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.Gal.Bead -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

namespace Still.Bead

open Wash

abbrev Index := Bool × Fin 2 × Fin 2

def tone : Tone Index (Option Bool) where
  val _ := 1
  pos _ := by decide
  color
    | (a,_,_), some b => if a = b then 1 else 0
    | (_,i,j), none => (([i,j].count 1 : ℕ) : ℤ)

abbrev Word := Line Index

def tag (x : Option Index) := x.map Prod.fst
def tags (l : Word) := l.map tag

def ends : Option Index → List (Fin 2)
  | none => []
  | some (_,i,j) => [i,j]
def bits (l : Word) := l.flatMap ends

lemma tail_tag (l : Word) (a : Bool) :
    tone.tail l (some a) = (tags l).count (some a) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [Tone.tail_cons, Pi.add_apply, ih, add_comm]
    rcases x with _|⟨b,i,j⟩
    · simp [tags, tag]
    · simp [tags, tag, tone, List.count_cons]

lemma tail_bits (l : Word) : tone.tail l none = (bits l).count 1 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [Tone.tail_cons, Pi.add_apply, ih]
    change _ = ((ends x ++ bits l).count 1 : ℤ)
    rw [List.count_append, Nat.cast_add]
    cases x <;> rfl

lemma mass (l : Word) :
    tone.mass l = (tags l).count (some false) + (tags l).count (some true) +
      6 * (tags l).count none := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [Weight.mass_cons, ih, show tags (x::l) = tag x :: tags l by rfl]
    rcases x with _|⟨_|_,i,j⟩ <;> simp [tone, tag, List.count_cons] <;> omega

lemma length (l : Word) :
    (bits l).length = 2 * ((tags l).count (some false) + (tags l).count (some true)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [show bits (x::l) = ends x ++ bits l by rfl, List.length_append, ih,
        show tags (x::l) = tag x :: tags l by rfl]
    rcases x with _|⟨_|_,i,j⟩ <;> simp [ends, tag] <;> omega

lemma counts {l m : Word} (h : tone.tail l = tone.tail m) (a : Bool) :
    (tags l).count (some a) = (tags m).count (some a) := by
  simpa only [tail_tag, Nat.cast_inj] using congrFun h (some a)

lemma clear : tone.Clear := by
  intro l m hl hm h
  have c (k : Word) (hk : none ∉ k) : (tags k).count none = 0 := by
    apply List.count_eq_zero_of_not_mem
    simp [tags, tag, hk]
  rw [mass, mass, counts h, counts h true, c l hl, c m hm]

lemma tags_perm {l m : Word} (h : tone.tail l = tone.tail m) (hm : tone.mass l = tone.mass m) :
    (tags l).Perm (tags m) := by
  rw [List.perm_iff_count]
  rintro (_|a)
  · rw [mass, mass, counts h, counts h true] at hm
    omega
  · exact counts h a

lemma bits_perm {l m : Word} (h : tone.tail l = tone.tail m) :
    (bits l).Perm (bits m) := by
  have len : (bits l).length = (bits m).length := by rw [length, length, counts h, counts h true]
  have ones : (bits l).count 1 = (bits m).count 1 := by
    simpa only [tail_bits, Nat.cast_inj] using congrFun h none
  have sum (k : List (Fin 2)) : k.length = k.count 0 + k.count 1 := by
    induction k with
    | nil => rfl
    | cons x k ih =>
      rcases (show x = 0 ∨ x = 1 by omega) with rfl|rfl <;>
        simp [ih] <;> omega
  rw [sum, sum, ones] at len
  rw [List.perm_iff_count]
  intro x
  rcases (show x = 0 ∨ x = 1 by omega) with rfl|rfl <;> omega

variable (p : Nat.Primes) {A : Type} [CommRing A] [Algebra ℤ_[p] A]
  (f : Index → A)


structure Moves : Prop where
  turn (a i j) : Dye p tone.toWeight f [some (a,i,j)] [some (a,j,i)]
  swap (a b i j r s) : Dye p tone.toWeight f
    [some (a,i,j), some (b,r,s)] [some (a,r,j), some (b,i,s)]

structure Link (l m : Word) : Prop where
  tags_perm : (tags l).Perm (tags m)
  bits_perm : (bits l).Perm (bits m)
  dye : Dye p tone.toWeight f l m

variable {p f} {l m k : Word}

lemma Link.trans (h : Link p f l m) (g : Link p f m k) : Link p f l k :=
  ⟨h.tags_perm.trans g.tags_perm, h.bits_perm.trans g.bits_perm, h.dye.trans g.dye⟩

lemma Link.perm (h : l.Perm m) : Link p f l m :=
  ⟨h.map _, h.flatMap_right _, .perm h⟩

lemma Link.cons (h : Link p f l m) (x) : Link p f (x::l) (x::m) :=
  ⟨h.tags_perm.cons _, h.bits_perm.append_left _, h.dye.cons _⟩

namespace Moves
variable (h : Moves p f)
include h

lemma tilt (a i j l) : Link p f (some (a,i,j)::l) (some (a,j,i)::l) :=
  ⟨.refl _, List.Perm.swap j i _, (h.turn ..).append_right _⟩

lemma cross (a b i j r s l) : Link p f
    (some (a,i,j) :: some (b,r,s) :: l)
    (some (a,r,j) :: some (b,i,s) :: l) :=
  ⟨.refl _,
   (List.Perm.swap j i _).trans
     (((List.Perm.swap r i _).cons j).trans (List.Perm.swap r j _)),
   (h.swap ..).append_right _⟩

lemma pull {x} (hx : x ∈ bits l) :
    ∃ a j m, Link p f l (some (a,x,j)::m) := by
  obtain ⟨y,hy,hx⟩ := List.mem_flatMap.mp hx
  have perm : Link p f l (y::_) := Link.perm (List.perm_cons_erase hy)
  rcases y with _|⟨a,i,j⟩
  · cases hx
  · simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl
    · exact ⟨_,_,_,perm⟩
    · exact ⟨_,_,_,perm.trans (h.tilt ..)⟩

lemma row (a i j) {x} (hx : x ∈ i :: bits l) :
    ∃ m, Link p f (some (a,i,j)::l) (some (a,x,j)::m) := by
  rcases List.mem_cons.mp hx with rfl|hx
  · exact ⟨_, .perm (.refl _)⟩
  · obtain ⟨b,s,k,g⟩ := h.pull hx
    exact ⟨_, (g.cons _).trans (h.cross ..)⟩

lemma fill (a i j) {x y}
    (hb : (i :: j :: bits l).Perm (x :: y :: bits k)) :
    ∃ m, Link p f (some (a,i,j)::l) (some (a,x,y)::m) := by
  obtain ⟨s,n,g⟩ : ∃ s n, Link p f (some (a,i,j)::l) (some (a,x,s)::n) := by
    by_cases e : x = j
    · subst x; exact ⟨_, _, h.tilt ..⟩
    have hx := hb.mem_iff.mpr (List.mem_cons_self (a := x))
    simp only [List.mem_cons, e, false_or] at hx
    exact ⟨_, h.row a i j (List.mem_cons.mpr hx)⟩
  have hb' : (x :: s :: bits n).Perm (x :: y :: bits k) := g.bits_perm.symm.trans hb
  obtain ⟨m,t⟩ := h.row a s x (hb'.cons_inv.mem_iff.mpr List.mem_cons_self)
  exact ⟨_, ((g.trans (h.tilt ..)).trans t).trans (h.tilt ..)⟩

lemma front (x) (ht : (tags m).Perm (tags (x :: k)))
    (hb : (bits m).Perm (bits (x :: k))) :
    ∃ n, Link p f m (x::n) := by
  obtain ⟨y,hy,e⟩ := List.mem_map.mp (ht.mem_iff.mpr (show tag x ∈ _ from List.mem_cons_self))
  have perm : Link p f m (y::_) := Link.perm (List.perm_cons_erase hy)
  rcases x with _|⟨a,u,v⟩ <;> rcases y with _|⟨b,i,j⟩ <;> cases e
  · exact ⟨_, perm⟩
  · obtain ⟨_,g⟩ := h.fill _ i j (perm.bits_perm.symm.trans hb)
    exact ⟨_,perm.trans g⟩

lemma dye (ht : (tags l).Perm (tags m)) (hb : (bits l).Perm (bits m)) :
    Dye p tone.toWeight f l m := by
  induction m generalizing l with
  | nil =>
    have hl : l = [] := by simpa [tags] using ht.length_eq
    exact hl ▸ Dye.refl _
  | cons x k ih =>
    obtain ⟨n,g⟩ := h.front x ht hb
    have ht' : (tag x :: tags n).Perm (tag x :: tags k) := g.tags_perm.symm.trans ht
    have hb' : (ends x ++ bits n).Perm (ends x ++ bits k) := g.bits_perm.symm.trans hb
    exact g.dye.trans ((ih ht'.cons_inv ((List.perm_append_left_iff _).mp hb')).cons _)

theorem ties : Ties p tone f :=
  fun _ _ hm ht => h.dye (tags_perm ht hm) (bits_perm ht)

end Moves

end Still.Bead

end OAI.NumberTheory.RankCircuits.XL.Gal
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Gal.FlatSign -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North

namespace Still

section

variable {K : Type*} [Field K]

lemma scalar_diag {s q : K} (hs : s^2 = 1) {F : Mat K}
    (ht : F.trace = s*(q+1)) (hd : F.det = q) (hsf : Scalar F) :
    F = s • 1 ∧ q = 1 := by
  obtain ⟨a,rfl⟩ := hsf
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hd
  rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul, Nat.cast_ofNat] at ht
  have e : (a-s)^2 = 0 := by
    linear_combination hd - s*ht - q*hs
  obtain rfl := sub_eq_zero.mp (sq_eq_zero_iff.mp e)
  exact ⟨rfl, hd.symm.trans hs⟩

lemma sign_sq (s : ℤˣ) : (((s : ℤ) : K))^2 = 1 := by
  rcases Int.units_eq_one_or s with rfl|rfl <;> simp

lemma column {s q : K} (hs : s^2 = 1) {F : Mat K}
    (ht : F.trace = s*(q+1)) (hd : F.det = q) :
    (F - (s*q) • 1) * (F - s • 1) = 0 := by
  have e : F * F = F.trace • F - F.det • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring
  rw [mul_sub, sub_mul, e, ht, mul_add, mul_one, add_smul, hd, smul_mul_assoc,
    one_mul, mul_smul_comm, mul_one, smul_sub, smul_smul, ← mul_assoc, ← sq, hs, one_mul]
  abel

lemma column_swap {B X Y : Mat K} (h : B ≠ 0)
    (hx : B*X = 0) (hy : B*Y = 0) (i j r s : Fin 2) :
    X i j * Y r s = X r j * Y i s := by
  by_cases e : i = r
  · rw [e]
  by_contra ne
  apply h
  ext k l
  have get (M : Mat K) (hm : B*M = 0) (j : Fin 2) :
      B k i * M i j + B k r * M r j = 0 := by
    have eq : (B * M) k j = 0 := by rw [hm]; rfl
    rw [Matrix.mul_apply, Fin.sum_univ_two] at eq
    rcases (show (i=0 ∧ r=1) ∨ (i=1 ∧ r=0) by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact eq
    · rwa [add_comm]
  rw [Matrix.zero_apply]
  apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
  rcases (show l=i ∨ l=r by omega) with e'|e' <;> rw [e']
  · linear_combination Y r s * get X hx j - X r j * get Y hy s
  · linear_combination X i j * get Y hy s - Y i s * get X hx j

end

namespace Flat

variable {p q : Nat.Primes} {r : LRes p q}

def raw (s : ℤˣ) (V : Lifting r) : Bool → Mat (QL p)
  | false => V.rho (frob q) - (((s : ℤ) : QL p)) • 1
  | true => V.rho (tau q) - 1

open scoped Matrix

def twist (s : ℤˣ) (V : Lifting r) (a : Bool) : Mat (QL p) :=
  raw s V a * !![0, 1; -1, 0]

def bead (s : ℤˣ) (t : Bead.Index) (V : Lifting r) := twist s V t.1 t.2.1 t.2.2

variable {s : ℤˣ} {V : Lifting r}

lemma twist_zero (i : Fin 2) (a : Bool) :
    twist s V a i 0 = -raw s V a i 1 := by simp [twist, Matrix.mul_apply, Fin.sum_univ_two]

lemma twist_one (i : Fin 2) (a : Bool) :
    twist s V a i 1 = raw s V a i 0 := by simp [twist, Matrix.mul_apply, Fin.sum_univ_two]

lemma frob_det (hne : q ≠ p) (V : Lifting r) :
    (V.rho (frob q)).det = q.val := by
  rw [V.det, locCyc, MonoidHom.comp_apply, cycl_frob hne.symm, map_natCast]

lemma scalar_base (hne : q ≠ p) (hs : Scalar (r.rho (frob q))) (hv : V.StSign s) :
    r.rho (frob q) = (((s : ℤ) : ZMod p)) • 1 ∧ (q.val : ZMod p) = 1 :=
  scalar_diag (sign_sq _)
    ((V.reduces_tr (frob q)).unique (by
      rw [hv.2]
      exact (Reduces.intCast _).mul ((Reduces.natCast _).add .one)))
    ((V.reduction (frob q)).det.unique (by rw [frob_det hne]; exact .natCast _)) hs

lemma small (hur : r.Ur) (he : r.rho (frob q) = (((s : ℤ) : ZMod p)) • 1)
    (t : Bead.Index) : ‖bead s t V‖ < 1 := by
  have h (a : Bool) : MatRed (raw s V a) 0 := by
    cases a with
    | false =>
      have h := (V.reduction (frob q)).sub (MatRed.one.smul (Reduces.intCast (s : ℤ)))
      rw [he, sub_self] at h
      exact h
    | true =>
      have h := (V.reduction (tau q)).sub MatRed.one
      rw [hur _ (tau_mem q), sub_self] at h
      exact h
  obtain ⟨a,i,j⟩ := t
  change ‖twist s V a i j‖ < 1
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · rw [twist_zero, norm_neg]
    exact reduces_zero.mp (h a i _)
  · rw [twist_one]
    exact reduces_zero.mp (h a i _)

lemma trace_raw (hv : V.StSign s) (a : Bool) :
    (raw s V a).trace = if a then 0 else (((s : ℤ) : QL p)) * (q.val - 1) := by
  cases a
  · rw [raw, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
        smul_eq_mul, Nat.cast_ofNat, ← Lifting.tr, hv.2, ite_eq_right (by decide)]
    ring
  · rw [raw, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat,
      ite_eq_left rfl, sub_eq_zero]
    exact congrFun hv.1 ⟨_,tau_mem q⟩

lemma swap (L : LodeLaw r) (hne : q ≠ p) (hv : V.StSign s) (a b i j u v) :
    bead s (a,i,j) V * bead s (b,u,v) V = bead s (a,u,j) V * bead s (b,i,v) V := by
  let B := V.rho (frob q) - ((((s : ℤ) : QL p)) * q.val) • 1
  have ne : B ≠ 0 := by
    intro h
    have e := (scalar_diag (sign_sq _) hv.2 (frob_det hne V) ⟨_, sub_eq_zero.mp h⟩).2
    exact q.2.ne_one (by exact_mod_cast e)
  have kill (a : Bool) : B * twist s V a = 0 := by
    rw [twist, ← mul_assoc]
    suffices B * raw s V a = 0 by rw [this, zero_mul]
    cases a
    · exact column (sign_sq _) hv.2 (frob_det hne V)
    · dsimp only [B,raw]
      rw [sub_mul, L.st_column V hv, smul_mul_assoc, one_mul, sub_self]
  exact column_swap ne (kill a) (kill b) i j u v

variable {ι : Type} {z : ι → Lifting r}
open Wash

lemma trace_deep (hq : (q.val : ZMod p) = 1) (hz : ∀ k, (z k).StSign s) (a) :
    (fun k => (raw s (z k) a).trace) ∈
      Bead.tone.deep p (fun t => bead s t ∘ z) 2 := by
  obtain ⟨m, hm⟩ : (p.val : ℤ) ∣ ((q.val : ℤ) - 1) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by rw [Int.cast_sub, Int.cast_natCast,
      Int.cast_one, hq, sub_self])
  let b : ℤ := if a then 0 else s * m
  have e : (fun k => (raw s (z k) a).trace) = b • (p.val : ι → QL p) := by
    have hm' : (q.val : QL p) - 1 = p.val * (m : QL p) := by exact_mod_cast hm
    funext k
    rw [trace_raw (hz k), hm', Pi.smul_apply, Pi.natCast_apply, zsmul_eq_mul]
    dsimp only [b]
    split
    · rw [Int.cast_zero, zero_mul]
    · rw [Int.cast_mul]; ring
  rw [e]
  exact zsmul_mem (Weight.prime_mem_deep _ _ _ (by decide)) _

lemma ties (L : LodeLaw r) (hne : q ≠ p) (hq : (q.val : ZMod p) = 1)
    (hz : ∀ k, (z k).StSign s) :
    Ties p Bead.tone (fun t => bead s t ∘ z) := by
  apply Bead.Moves.ties
  constructor
  · intro a i j
    have base : Dye p Bead.tone.toWeight (fun t => bead s t ∘ z)
        [some (a,0,1)] [some (a,1,0)] := by
      refine ⟨rfl, 1, ?_⟩
      simp only [stain_cons, stain_nil, drop_some, mul_one, Units.val_one, one_smul]
      have e : bead s (a,0,1) ∘ z - bead s (a,1,0) ∘ z =
          fun k => (raw s (z k) a).trace := by
        funext k
        change twist s (z k) a 0 1 - twist s (z k) a 1 0 = _
        rw [twist_one, twist_zero, sub_neg_eq_add, Matrix.trace_fin_two]
      rw [e]
      exact trace_deep hq hz a
    fin_cases i <;> fin_cases j
    · exact .refl _
    · exact base
    · exact base.symm
    · exact .refl _
  · intro a b i j u v
    refine Dye.of_eq rfl ?_
    simp only [stain_cons, stain_nil, drop_some, mul_one]
    exact funext (fun k => swap L hne (hz k) ..)

lemma raw_iff {R : Subalgebra ℤ_[p] (ι → QL p)} :
    (∀ t, bead s t ∘ z ∈ R) ↔ (∀ a, MatIn R (fun k => raw s (z k) a)) := by
  constructor
  · intro h a i j
    have t (m) : (fun k => twist s (z k) a i m) ∈ R := h (a,i,m)
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · simpa only [twist_one] using t 1
    · have e := t 0
      simp only [twist_zero] at e
      exact neg_mem_iff.mp e
  · rintro h ⟨a,i,j⟩
    change (fun k => twist s (z k) a i j) ∈ R
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · simp only [twist_zero]
      exact R.neg_mem (h a i 1)
    · simp only [twist_one]
      exact h a i 0

lemma generation [Finite ι] (L : LodeLaw r) (hur : r.Ur)
    {R : Subalgebra ℤ_[p] (ι → QL p)} :
    EntriesIn R z ↔ ∀ t, bead s t ∘ z ∈ R := by
  rw [raw_iff]
  have S : MatIn R (fun _ => (((s : ℤ) : QL p)) • 1) := by
    intro i j
    change (fun _ => (_ : QL p) * _) ∈ R
    exact R.mul_mem (intCast_mem _ _) (MatIn.one i j)
  constructor
  · rintro h (_|_) i j
    · exact R.sub_mem (h _ i j) (S i j)
    · exact R.sub_mem (h _ i j) (MatIn.one i j)
  intro h
  apply pool_test
  intro T ht
  have kill (g) (hg : MatIn R (fun k => (z k).rho g)) : T.jet g = 0 :=
    (T.jet_tick g).zero_iff.mpr (fun i j => ht ⟨pool_in z g i j, hg i j⟩)
  refine jet_ext T.isJet r.tangent.zero_mem (tap_wild L hur T) (kill _ ?_) (kill _ ?_)
  · simpa only [raw, sub_add_cancel] using (h true).add MatIn.one
  · simpa only [raw, sub_add_cancel] using (h false).add S

end Flat
open Flat

theorem st_flat {p q : Nat.Primes} {r : LRes p q} (L : LodeLaw r) (hne : q ≠ p)
    (b : Gauge r) (hur : r.Ur) (hs : Scalar (r.rho (frob q))) {s} {V : Lifting r}
    (hv : V.StSign s) :
    Nonempty (Chart b {W | W.StSign s}) := by
  obtain ⟨he,hq⟩ := scalar_base hne hs hv
  refine ⟨{ Index := Bead.Index
            Labels := Option Bool
            finiteIndex := inferInstance
            finiteLabels := inferInstance
            dim := ?_
            tone := Bead.tone
            clear := fun _ => Bead.clear
            coord := fun t => bead s t ∘ b.slice
            small := fun _ => small hur he
            generation := fun {ι} _ {z} _ {R} => generation (s := s) (z := b.slice ∘ z) L hur
            ties := fun {ι} _ {z} hz => ties (s := s) (z := b.slice ∘ z) L hne hq (fun k => (b.slice_stSign ..).mpr (hz k)) }⟩
  rw [ite_eq_right hne, h0_scalar hur hs, Nat.card_eq_fintype_card]
  simp

end Still

end OAI.NumberTheory.RankCircuits.XL.Gal
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Gal.Loom -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North

variable {p q : Nat.Primes} {a : Anchor p} {r : LRes p q}


structure Gauge.Away (b : Gauge r) : Prop where
  
  ur (h : r.Ur) : Nonempty (Chart b {V | V.Ur})
  
  st (h : r.Ur) {s} {V : Lifting r} (hs : V.Solid) (hv : V.StSign s) :
    Nonempty (Chart b {W | W.StSign s})
  
  st_select (h : r.Ur) {s} {V : Lifting r} (hs : V.Solid) (hv : V.StSign s) (hu : ¬ V.Ur) :
    ∃ f, b.Generates f ∧ f V ≠ 0 ∧ ∀ W, f W ≠ 0 → W.StSign s
  
  interface (h : r.Ur) {s} {V : Lifting r} (hs : V.Solid) (hv : V.StSign s) :
    ∃ W : Lifting r, W.Solid ∧ W.StSign s ∧ W.Ur
  
  profile (h : ¬ r.ScalarI) {V : Lifting r} (hv : V.Solid) :
    Nonempty (Chart b {W | W.profile = V.profile})
  profile_select {V : Lifting r} (hv : V.Solid) :
    ∃ f, b.Generates f ∧ ∀ W, f W ≠ 0 ↔ W.profile = V.profile



def Anchor.Power {S : Finset Nat.Primes} (b : (q : S) → Gauge (a.bar.here q.val))
    (Q : Finset Nat.Primes) {e : ℕ} (gs : Fin e → GQ) : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] (z : ι → Packet a), (∀ i, ∀ q ∉ S ∪ Q, (z i).Ur q) →
  ∀ R : Subalgebra ℤ_[p] (ι → QL p),
    (∀ q, EntriesIn R (fun i => (b q).slice ((z i).here q.val))) →
    (∀ j, (fun i => (z i).tr (gs j)) ∈ R) →
    ∀ g, (fun i => (z i).tr g) ∈ R

class Loom : Prop where
  trace_gen {p : Nat.Primes} {a : Anchor p} {ι : Type} [Finite ι] (z : ι → Packet a)
      {R : Subalgebra ℤ_[p] (ι → QL p)}
      (ht : ∀ g, (fun i => (z i).tr g) ∈ R) :
    EntriesIn R (fun i => (z i).toLifting)
  gauges {p q : Nat.Primes} (hp : (p : ℕ) = 3 ∨ (p : ℕ) = 5)
      (r : LRes p q) :
    ∃ b : Gauge r, (q = p → Nonempty (Chart b Set.univ)) ∧ (q ≠ p → b.Away)
  auxiliary {p : Nat.Primes} (hp : (p : ℕ) = 3 ∨ (p : ℕ) = 5)
      (a : Anchor p) (had : a.bar.Adequate)
      (S : Finset Nat.Primes) (hm : p ∈ S) (hur : ∀ q ∉ S, a.bar.Ur q)
      (b : (q : S) → Gauge (a.bar.here q.val)) :
    ∃ e h : ℕ, e + (∑ q : S, (a.bar.here q.val).h0) + 1 = h ∧
      ∀ n : ℕ, 1 ≤ n →
      ∃ Q : Finset Nat.Primes, Q.card = h ∧ a.Aux S n Q ∧
      ∃ gs : Fin e → GQ, Anchor.Power b Q gs

end OAI.NumberTheory.RankCircuits.XL.Gal
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Gal.TW -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North

variable {p : Nat.Primes}


def GRes.Framed (r : GRes p) (S Q : Finset Nat.Primes)
    (c : GQ → sl p) (b : {q // q ∈ S} → sl p) : Prop :=
  r.IsCocycle c ∧
  (∀ q ∉ S ∪ Q, ∀ g ∈ inertia q, c (loc q g) = 0) ∧
  ∀ q : S, ∀ g : GLoc q.val, c (loc q.val g) = r.adj (loc q.val g) (b q) - b q




class TW : Prop where
  primes {p : Nat.Primes} (hp : (p : ℕ) = 3 ∨ (p : ℕ) = 5)
    (a : Anchor p) (had : a.bar.Adequate)
    (S : Finset Nat.Primes) (hm : p ∈ S) (hur : ∀ q ∉ S, a.bar.Ur q) :
    ∃ h : ℕ, ∀ n : ℕ, 1 ≤ n →
    ∃ Q : Finset Nat.Primes, Q.card = h ∧ a.Aux S n Q ∧
      ∀ t : Finset ((GQ → sl p) × (S → sl p)),
        (∀ z ∈ t, a.bar.Framed S Q z.1 z.2) → t.card ≤ (p : ℕ)^(h+2)

end OAI.NumberTheory.RankCircuits.XL.Gal
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Gal.Auxiliary -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North


variable {p : Nat.Primes}



lemma Anchor.swing_injective (a : Anchor p) : Function.Injective a.bar.swing := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have comm (g) : x.val * a.bar.rho g = a.bar.rho g * x.val :=
    sub_eq_zero.mp (congrFun hx g)
  have sig := comm conjInf
  rw [a.sigma] at sig
  have h1 := congrArg (fun m => m 0 1) sig
  have h2 := congrArg (fun m => m 1 0) sig
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h1 h2
  simp at h1 h2
  have hu := congrArg (fun m => m 0 1) (comm a.h)
  have tr := sl_trace x
  rw [Matrix.trace_fin_two] at tr
  have vanish {z : ZMod p} (e : z + z = 0) : z = 0 := by
    rw [← two_mul, mul_eq_zero] at e
    exact e.resolve_left (residue_two a.three_le)
  have e1 := vanish (eq_neg_iff_add_eq_zero.mp h1.symm)
  have e2 := vanish (eq_neg_iff_add_eq_zero.mp h2)
  simp only [Matrix.mul_apply, Fin.sum_univ_two, e1, a.upper, mul_one, zero_mul, mul_zero,
    one_mul, add_zero, zero_add] at hu
  rw [hu] at tr
  have e3 := vanish tr
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact hu.trans e3
  · exact e1
  · exact e2
  · exact e3

namespace Auxiliary

variable {a : Anchor p} {S Q : Finset Nat.Primes}

abbrev Charts (a : Anchor p) (S : Finset Nat.Primes) :=
  (q : S) → Gauge (a.bar.here q.val)

def room (a : Anchor p) (S Q : Finset Nat.Primes) : Set (Packet a) :=
  {V | ∀ q ∉ S ∪ Q, V.Ur q}

def localVals (b : Charts a S) : Set (Packet a → QL p) :=
  {f | ∃ q : S, ∃ g i j, f = fun V => ((b q).slice (V.here q.val)).rho g i j}

def jets (b : Charts a S) (Q : Finset Nat.Primes) :=
  spray (room a S Q) Packet.toLifting (localVals b)

variable {b : Charts a S} {d : GQ → Mat (ZMod p)}

lemma jets_le (b : Charts a S) (Q) : jets b Q ≤ a.bar.tangent :=
  spray_le ..

lemma jets_detect (hd : d ∈ jets b Q) (h : ∀ g, (d g).trace = 0) : d = 0 := by
  obtain ⟨ι, _, z, _, T, _, rfl⟩ := hd
  refine T.jet_zero.mpr (Packet.trace_gen z (fun g => ?_))
  exact ⟨(T.jet_trace g).mem, (T.jet_trace g).eq.trans (h g)⟩

lemma jets_ur (hd : d ∈ jets b Q) {q} (hq : q ∉ S ∪ Q) {g} (hg : g ∈ inertia q) :
    d (loc q g) = 0 := by
  obtain ⟨ι, _, z, hz, T, _, rfl⟩ := hd
  exact (T.jet_tick _).match_d T.mat_one (fun i => hz i q hq g hg)

lemma pool_here {ι : Type} (z : ι → Packet a) (q : Nat.Primes) :
    EntriesIn (pool (Packet.toLifting ∘ z)) (fun i => (z i).here q) :=
  fun g => pool_in _ (loc q g)

lemma jets_local (hd : d ∈ jets b Q) (q : S) :
    ∃ x : sl p, ∀ g, d (loc q.val g) = a.bar.swing x (loc q.val g) := by
  obtain ⟨ι, _, z, _, T, hT, rfl⟩ := hd
  let w i := (z i).here q.val
  let v i := (b q).slice (w i)
  let back i := (b q).back (w i)
  have bb := T.mat_tick (X := back) ((b q).generate (pool_here z q.val)).2
    (fun i => (b q).back_reduction _)
  obtain ⟨x, hx⟩ := a.bar.motion_swing (residue_two a.three_le) (T.md back)
  refine ⟨x, fun g => ?_⟩
  let t := loc q.val g
  have vs : T.MTick (fun i => (v i).rho g) (a.bar.rho t) 0 := by
    have hv := (b q).entries_slice (pool_here z q.val) g
    intro i j
    let f : Packet a → QL p := fun V => ((b q).slice (V.here q.val)).rho g i j
    exact ⟨hv i j, fun k => (v k).reduction g i j, hT f ⟨q,g,i,j,rfl⟩⟩
  have each (i) : (z i).rho t * back i = back i * (v i).rho g := by
    change (w i).rho g * (b q).back (w i) = _ * ((b q).slice (w i)).rho g
    unfold back
    rw [Gauge.slice_rho, ← mul_assoc, ← mul_assoc, Gauge.back_spin, one_mul]
  have e := ((T.jet_tick t).mul bb).match_d (bb.mul vs) each
  rw [mul_one, mul_zero, add_zero] at e
  rw [hx, Resid.motion_apply, eq_sub_iff_add_eq]
  exact e

def augment (t : jets b Q × sl p) : a.bar.tangent :=
  ⟨_, add_mem (jets_le b Q t.1.property) (a.bar.swing_jet t.2)⟩

lemma augment_inj : Function.Injective (augment (b := b) (Q := Q)) := by
  rintro ⟨d,x⟩ ⟨e,y⟩ h
  have he : d.val + a.bar.swing x = e.val + a.bar.swing y := congrArg Subtype.val h
  have hz : d.val - e.val = 0 := by
    apply jets_detect (sub_mem d.property e.property)
    have : d.val - e.val = a.bar.swing (y-x) := by
      rw [map_sub, sub_eq_sub_iff_add_eq_add, he, add_comm]
    rw [this, Resid.swing_def]
    exact a.bar.motion_trace _
  obtain rfl : d = e := Subtype.ext (sub_eq_zero.mp hz)
  exact Prod.ext rfl (a.swing_injective (add_left_cancel he))

def coc (t : jets b Q × sl p) : GQ → sl p := (a.bar.cocMap (augment t)).val

lemma coc_inj : Function.Injective (coc (b := b) (Q := Q)) :=
  fun _ _ he => augment_inj (a.bar.cocMap_injective (Subtype.ext he))

lemma coc_val (t : jets b Q × sl p) (g) :
    (coc t g).val = (t.1.val g + a.bar.swing t.2 g) * a.bar.rho g⁻¹ := rfl

lemma coc_framed (hur : ∀ q ∉ S, a.bar.Ur q) (t : jets b Q × sl p) :
    ∃ m, a.bar.Framed S Q (coc t) m := by
  choose x hx using jets_local t.1.property
  refine ⟨(fun q => -(x q + t.2)), (a.bar.cocMap (augment t)).property, ?_, ?_⟩
  · intro q hq g hg
    apply Subtype.ext
    have h : a.bar.rho (loc q g) = 1 := hur q
      (fun hm => hq (Finset.mem_union_left Q hm)) g hg
    rw [coc_val, jets_ur t.1.property hq hg, Resid.swing_def, Resid.motion_apply, h,
        one_mul, mul_one, sub_self, add_zero, zero_mul]
    rfl
  · intro q g
    rw [map_neg, neg_sub_neg, ← a.bar.swing_coc]
    apply Subtype.ext
    rw [coc_val, Resid.Jet.coc_val, hx, map_add]
    rfl

abbrev Still (a : Anchor p) (S : Finset Nat.Primes) :=
  (q : S) → (a.bar.here q.val).fixSl

def still (a : Anchor p) (S : Finset Nat.Primes) :=
  ∑ q : S, (a.bar.here q.val).h0

set_option maxHeartbeats 1000000 in
lemma extra_size (a : Anchor p) (S) :
    Nat.card (sl p × Still a S) = (p : ℕ) ^ (3 + still a S) := by
  rw [Nat.card_prod, pow_add, Thin.card_module p (sl p), finrank_sl, Nat.card_pi,
      still, ← Finset.prod_pow_eq_pow_sum]
  congr 1
  apply Finset.prod_congr rfl
  intro x _
  simpa only [Resid.h0] using Thin.card_module p (a.bar.here x.val).fixSl

def framedSet (a : Anchor p) (S Q : Finset Nat.Primes) : Set ((GQ → sl p) × ({q // q ∈ S} → sl p)) :=
  {z | a.bar.Framed S Q z.1 z.2}

lemma inject (hur : ∀ q ∉ S, a.bar.Ur q) (b : Charts a S) (Q) :
    ∃ f : jets b Q × (sl p × Still a S) → framedSet a S Q, Function.Injective f := by
  choose m hm using coc_framed (b := b) (Q := Q) hur
  have h (d : jets b Q) (x : sl p) (y : Still a S) :
      a.bar.Framed S Q (coc (d,x)) (fun q => m (d,x) q + (y q).val) := by
    obtain ⟨h₁,h₂,h₃⟩ := hm (d,x)
    refine ⟨h₁,h₂,fun q g => ?_⟩
    have hy : a.bar.adj (loc q.val g) (y q).val = (y q).val := by
      apply Eq.trans _ ((y q).property g)
      apply Subtype.ext
      rw [Resid.adj_val, Resid.adj_val, GRes.here_rho, GRes.here_rho, map_inv (loc _)]
    rw [h₃ q g, map_add, hy, add_sub_add_right_eq_sub]
  refine ⟨fun t => ⟨(coc (t.1,t.2.1), fun q => m (t.1,t.2.1) q + (t.2.2 q).val), h ..⟩, ?_⟩
  rintro ⟨d,x,y⟩ ⟨d',x',y'⟩ e
  have e₁ : (d,x) = (d',x') := coc_inj (congrArg Prod.fst (congrArg Subtype.val e))
  cases e₁
  refine Prod.ext rfl (Prod.ext rfl (funext fun q => Subtype.ext ?_))
  exact add_left_cancel (congrFun (congrArg Prod.snd (congrArg Subtype.val e)) q)

private lemma thin_finset {A : Type} {s : Set A} {n : ℕ}
    (h : ∀ t : Finset A, (t : Set A) ⊆ s → t.card ≤ (p : ℕ)^n) :
    Thin p n s := by
  have fin : s.Finite := by
    by_contra hi
    obtain ⟨t, ht, e⟩ := Set.Infinite.exists_subset_card_eq hi ((p : ℕ)^n + 1)
    have := h t ht
    omega
  refine ⟨fin, ?_⟩
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card s fin]
  exact h _ (by simp)

lemma jets_thin (hur : ∀ q ∉ S, a.bar.Ur q) (b : Charts a S)
    {h : ℕ} (ht : Thin p (h+2) (framedSet a S Q)) :
    still a S + 1 ≤ h ∧ Thin p (h - (still a S + 1)) (jets b Q) := by
  obtain ⟨f, hf⟩ := inject hur b Q
  have hall := ht.inj _ hf
  have he := extra_size a S
  have hlo := hall.inj (fun y => (0,y)) (fun _ _ e => congrArg Prod.snd e)
  have hn : 3 + still a S ≤ h+2 :=
    (Nat.pow_le_pow_iff_right p.2.one_lt).mp (he.ge.trans hlo.2)
  exact ⟨by omega, hall.cancel he.ge (by omega)⟩

lemma power {e : ℕ} (h : Thin p e (jets b Q)) :
    ∃ gs : Fin e → GQ, Anchor.Power b Q gs := by
  let f (g : GQ) : jets b Q →ₗ[ZMod p] ZMod p :=
    { toFun := fun d => (d.val g).trace
      map_add' _ _ := Matrix.trace_add ..
      map_smul' c x := Matrix.trace_smul c (x.val g) }
  obtain ⟨gs,hg⟩ := h.detect f (fun d hd => Subtype.ext (jets_detect d.property hd))
  refine ⟨gs, ?_⟩
  intro ι _ z hz R hv ht
  suffices hm : EntriesIn R (Packet.toLifting ∘ z) from hm.traces
  refine pool_test fun T hk => ?_
  have hm : T.jet ∈ jets b Q := by
    refine ⟨ι, inferInstance, z, hz, T, ?_, rfl⟩
    rintro _ ⟨q,g,i,j,rfl⟩
    have he := (b q).entries_slice (pool_here z q.val) g i j
    exact (hk ⟨he,hv q g i j⟩).2
  exact congrArg Subtype.val (hg ⟨_,hm⟩ fun j =>
    (T.jet_trace (gs j)).zero_d (hk ⟨(T.jet_trace _).mem, ht j⟩))

theorem auxiliary [TW] (hp : (p : ℕ) = 3 ∨ (p : ℕ) = 5)
    (a : Anchor p) (had : a.bar.Adequate)
    (S : Finset Nat.Primes) (hm : p ∈ S) (hur : ∀ q ∉ S, a.bar.Ur q)
    (b : Charts a S) :
    ∃ e h : ℕ, e + (∑ q : S, (a.bar.here q.val).h0) + 1 = h ∧
      ∀ n : ℕ, 1 ≤ n →
      ∃ Q : Finset Nat.Primes, Q.card = h ∧ a.Aux S n Q ∧
      ∃ gs : Fin e → GQ, Anchor.Power b Q gs := by
  obtain ⟨h, he⟩ := TW.primes hp a had S hm hur
  have one (n) (hn : 1 ≤ n) :
      ∃ Q : Finset Nat.Primes, Q.card = h ∧ a.Aux S n Q ∧
        still a S + 1 ≤ h ∧ Thin p (h - (still a S + 1)) (jets b Q) := by
    obtain ⟨Q,hc,hq,hf⟩ := he n hn
    exact ⟨Q,hc,hq,jets_thin hur b (thin_finset (fun t ht => hf t (fun _ hz => ht hz)))⟩
  obtain ⟨_,_,_,hl,_⟩ := one 1 le_rfl
  refine ⟨h - (still a S + 1), h, ?_, fun n hn => ?_⟩
  · rw [add_assoc]; exact Nat.sub_add_cancel hl
  · obtain ⟨Q,hc,hq,_,ht⟩ := one n hn
    exact ⟨Q,hc,hq,power ht⟩

end Auxiliary

end OAI.NumberTheory.RankCircuits.XL.Gal
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Gal.Woven -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North

namespace Still

variable {p q : Nat.Primes} {r : LRes p q}

lemma profile_select (L : LodeLaw r) (b : Gauge r) {V : Lifting r} (hv : V.Solid) :
    ∃ f, b.Generates f ∧ ∀ W, f W ≠ 0 ↔ W.profile = V.profile := by
  obtain ⟨P,hP⟩ := L.selector V hv
  refine ⟨fun W => FreeAlgebra.lift ℤ_[p] W.tr P, ?_, hP⟩
  clear hP
  intro ι _ R z hz
  change (fun i => FreeAlgebra.lift ℤ_[p] (z i).tr P) ∈ R
  induction P using FreeAlgebra.induction with
  | grade0 a => simp only [AlgHom.commutes]; exact sample_ink _ _
  | grade1 g => simp only [FreeAlgebra.lift_ι_apply]; exact b.traces_of_slice hz g
  | mul _ _ h k => simp only [map_mul]; exact R.mul_mem h k
  | add _ _ h k => simp only [map_add]; exact R.add_mem h k

lemma st_select (L : LodeLaw r) (b : Gauge r)
    {s} {V : Lifting r} (hs : V.Solid) (hv : V.StSign s) (hu : ¬ V.Ur) :
    ∃ f, b.Generates f ∧ f V ≠ 0 ∧ ∀ W, f W ≠ 0 → W.StSign s := by
  obtain ⟨g,hg,ng⟩ : ∃ g ∈ inertia q, (b.slice V).rho g ≠ 1 := by
    by_contra! h
    exact hu ((b.slice_ur V).mp h)
  obtain ⟨i,j,e⟩ : ∃ i j, ((b.slice V).rho g - 1) i j ≠ 0 := by
    by_contra! h
    exact ng (sub_eq_zero.mp (Matrix.ext h))
  obtain ⟨f,hf,h⟩ := profile_select L b hs
  refine ⟨fun W => f W * ((b.slice W).rho g - 1) i j *
    (W.tr (frob q) + ((s : ℤ) : QL p) * (q.val+1)), ?_, ?_, ?_⟩
  · intro ι _ R z hz
    exact R.mul_mem (R.mul_mem (hf hz) (R.sub_mem (hz g i j) (MatIn.one i j)))
      (R.add_mem (b.traces_of_slice hz _) (R.mul_mem (intCast_mem _ _)
        (R.add_mem (natCast_mem _ _) R.one_mem)))
  · apply mul_ne_zero (mul_ne_zero ((h V).mpr rfl) e)
    rw [hv.2, ← two_mul]
    exact mul_ne_zero (by norm_num) (mul_ne_zero
      (Int.cast_ne_zero.mpr s.ne_zero)
      (by exact_mod_cast Nat.succ_ne_zero q.val))
  · intro W ne
    rw [mul_ne_zero_iff, mul_ne_zero_iff] at ne
    obtain ⟨⟨nf,ni⟩,nt⟩ := ne
    obtain ⟨t,ht⟩ := L.two_st W (((h W).mp nf).trans hv.1)
      (fun u => ni (by rw [(b.slice_ur W).mpr u g hg, sub_self]; rfl))
    have he : t = s ∨ t = -s := by
      rcases Int.units_eq_one_or t with rfl|rfl <;>
        rcases Int.units_eq_one_or s with rfl|rfl <;> simp
    rcases he with rfl|rfl
    · exact ht
    · exact (nt (by rw [ht.2, Units.val_neg, Int.cast_neg, neg_mul, neg_add_cancel])).elim

theorem away [Inertia] (hp : 3 ≤ (p : ℕ)) (hne : q ≠ p) (r : LRes p q) :
    ∃ b : Gauge r, b.Away := by
  have L := Inertia.laws hp hne r
  obtain ⟨b,hb⟩ := Gauge.exists_sharp r
  refine ⟨b, {
    ur := fun _ => ur_chart hne hb
    st := ?_
    st_select := fun _ => st_select L b
    interface := ?_
    profile := profile_chart hne (residue_two hp) hb
    profile_select := profile_select L b
  }⟩
  · intro hur s V _ hv
    by_cases hs : Scalar (r.rho (frob q))
    · exact st_flat L hne b hur hs hv
    · exact st_regular L hne (residue_two hp) hb hur hs
  · intro hur s V hs hv
    obtain ⟨W,hw,hu,hs⟩ := L.interface V hur hs hv
    exact ⟨W,hw,hs,hu⟩

end Still

theorem loom [TW] [AtP] [Inertia] : Loom where
  trace_gen := Packet.trace_gen
  gauges {p q} hp r := by
    by_cases he : q = p
    · subst q
      obtain ⟨b,hb⟩ := AtP.chart hp r
      exact ⟨b, fun _ => hb, fun h => (h rfl).elim⟩
    · obtain ⟨b,hb⟩ := Still.away (by omega) he r
      exact ⟨b, fun h => (he h).elim, fun _ => hb⟩
  auxiliary := Auxiliary.auxiliary

end OAI.NumberTheory.RankCircuits.XL.Gal
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Iw.Bin -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)

variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
  {ι κ : Type} {D : ι → End ℤ_[p] H} {l l' : List (Option ι)} {f g : End ℤ_[p] H}
  {M N E : Submodule ℤ_[p] H} {x y : H} {m n d : ℕ}

lemma addone_pow (f : End ℤ_[p] H) (n : ℕ) (x : H) :
    ((f + 1) ^ n) x =
      ∑ k ∈ Finset.range (n+1), n.choose k • (f ^ k) x := by
  rw [(Commute.one_right f).add_pow, LinearMap.sum_apply]
  simp only [one_pow, mul_one, End.mul_apply, End.natCast_apply, map_nsmul]

lemma addone_sum (f : End ℤ_[p] H) (n : ℕ) (x : H) :
    ∑ i ∈ Finset.range n, ((f + 1) ^ i) x =
      ∑ k ∈ Finset.range n, n.choose (k+1) • (f ^ k) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, addone_pow]
    rw [Finset.sum_range_succ (fun k => (n+1).choose (k+1) • _) n,
      Finset.sum_range_succ _ n]
    rw [← add_assoc, ← Finset.sum_add_distrib]
    simp only [Nat.choose_self, add_left_inj]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.choose, add_smul, add_comm]

lemma addone_sub (f : End ℤ_[p] H) (n : ℕ) (x : H) :
    ((f + 1) ^ n) x - x =
      ∑ k ∈ Finset.range n, n.choose (k+1) • (f ^ (k+1)) x := by
  rw [addone_pow, Finset.sum_range_succ', Nat.choose_zero_right, one_smul, pow_zero,
    End.one_apply, add_sub_cancel_right]

omit [Module ℤ_[p] H] in

lemma addone_last {n : ℕ} (hn : 0 < n) (t : ℕ → H)
    (z : ∀ k, k+1 < n → n.choose (k+1) • t k = 0) :
    ∑ k ∈ Finset.range n, n.choose (k+1) • t k = t (n-1) := by
  obtain _|n := n
  · contradiction
  · rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun k hk =>
      z k (Nat.add_lt_add_right (Finset.mem_range.mp hk) 1))]
    simp

lemma addone_sum_prime (hx : p.val • x = 0) (f : End ℤ_[p] H) (n : ℕ) :
    ∑ i ∈ Finset.range (p.val ^ n), ((f + 1) ^ i) x = (f ^ (p.val ^ n - 1)) x := by
  rw [addone_sum]
  refine addone_last (pow_pos p.property.pos _) _ ?_
  intro k hk
  obtain ⟨c, hc⟩ := p.property.dvd_choose_pow (by omega) hk.ne
  rw [← map_nsmul, hc, mul_comm, mul_smul, hx, smul_zero, map_zero]

lemma Cool.iterate (hx : Cool D d x) (i) (k : ℕ) : Cool D (d - k) ((D i ^ k) x) := by
  simpa using hx.read (List.replicate k (some i))

lemma bin_vp {k : ℕ} (hk : k < p.val ^ n) :
    p.val ^ (n - k) ∣ (p.val ^ n).choose (k+1) := by
  refine dvd_trans (pow_dvd_pow _ ?_) (Nat.ordProj_dvd _ _)
  have := Nat.factorization_choose_prime_pow_add_factorization p.property
    (show k+1 ≤ p.val ^ n from hk) (by omega)
  have := Nat.factorization_lt p.val (show k + 1 ≠ 0 from Nat.succ_ne_zero k)
  omega

lemma Cool.shift_pow (hx : Cool D d x) (i) (n : ℕ) :
    Cool D (d - (n+1)) (((D i + 1) ^ (p.val ^ n)) x - x) := by
  rw [addone_sub]
  apply Cool.sum
  intro k hk
  obtain ⟨c, hc⟩ := bin_vp (p := p) (Finset.mem_range.mp hk)
  rw [hc, mul_comm, mul_smul]
  exact (((hx.iterate i (k+1)).mulPow _).nsmul c).mono (by omega)


lemma Cool.slight (hx : Cool D n (p.val • x)) (i) :
    ((D i + 1) ^ (p.val ^ n)) x - x = (D i ^ (p.val ^ n)) x := by
  rw [addone_sub]
  have hp := pow_pos p.property.pos n
  have hlast := addone_last hp (fun k => (D i ^ (k+1)) x)
  rw [Nat.sub_add_cancel hp] at hlast
  apply hlast
  intro k hk
  have : p.val ^ ((n - (k+1)) + 1) ∣ (p.val ^ n).choose (k+1) := by
    by_cases h : k < n
    · rw [show (n - (k+1)) + 1 = n - k by omega]
      exact bin_vp (by omega)
    · rw [show n - (k+1) = 0 by omega, zero_add, pow_one]
      exact p.property.dvd_choose_pow (by omega) hk.ne
  obtain ⟨c, hc⟩ := this
  rw [hc, mul_comm, mul_smul, pow_succ, mul_smul, ← map_nsmul _ p.val,
    (hx.iterate i (k+1)).killed, smul_zero]

lemma char_p (hx : p.val • x = 0) (D : ι → End ℤ_[p] H) (n : ℕ) (i) :
    ((D i + 1) ^ (p.val ^ n)) x - x = (D i ^ (p.val ^ n)) x :=
  Cool.slight (by rw [hx]; exact cool_zero _ _) i

end OAI.NumberTheory.RankCircuits.XL.Iw
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Iw.Pale -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)
open Auto

variable {p : Primes}
variable {n m d e : ℕ}

variable {f g : ↥(ball p 2) → ℤ_[p]}

open MvPolynomial

def colors (u : ((ball p 2))) (i : Fin 4) : ℚ_[p] := (entries u.val i : (ℤ_[p]))


def Day (d : ℕ) (f : ((ball p 2)) → (ℤ_[p])) : Prop :=
  ∃ P : MvPolynomial (Fin 4) ℚ_[p], P.totalDegree ≤ d ∧
    ∀ u, eval (colors u) P = (f u : ℚ_[p])

lemma Day.mono (hf : Day d f) (h : d ≤ e) : Day e f :=
  hf.imp fun _ ⟨h₁,h₂⟩ => ⟨h₁.trans h, h₂⟩

lemma day_const (a : (ℤ_[p])) : Day d (fun _ => a) :=
  ⟨C a, by simp, fun _ => eval_C _⟩

lemma Day.add (hf : Day d f) (hg : Day d g) : Day d (fun u => f u + g u) := by
  obtain ⟨P,hp,pf⟩ := hf
  obtain ⟨Q,hq,qg⟩ := hg
  exact ⟨P+Q, (totalDegree_add _ _).trans (max_le hp hq), fun u => by
    rw [map_add, pf, qg, PadicInt.coe_add]⟩

lemma Day.mul (hf : Day d f) (hg : Day e g) : Day (d+e) (fun u => f u * g u) := by
  obtain ⟨P,hp,pf⟩ := hf
  obtain ⟨Q,hq,qg⟩ := hg
  exact ⟨P*Q, (totalDegree_mul _ _).trans (Nat.add_le_add hp hq), fun u => by
    rw [map_mul, pf, qg, PadicInt.coe_mul]⟩

lemma Day.scale (hf : Day d f) (a : (ℤ_[p])) : Day d (fun u => a * f u) :=
  ((day_const (d := 0) a).mul hf).mono (by omega)


def Pale : ℕ → ℕ → (((ball p 2)) → (ℤ_[p])) → Prop
  | 0, _, _ => True
  | m+1, d, f =>
    ∃ a b, Day d a ∧ Pale m (d+3) b ∧ (∀ u, f u = a u + p.val * b u)

lemma pale_coarse : Pale 0 d f := by rw [Pale]; trivial

lemma Pale.mono (hf : Pale m d f) (h : d ≤ e) : Pale m e f := by
  induction m generalizing d e f with
  | zero => exact pale_coarse
  | succ m ih =>
    rw [Pale] at hf ⊢
    obtain ⟨a,b,ha,hb,he⟩ := hf
    exact ⟨a,b,ha.mono h,ih hb (by omega),he⟩

lemma Pale.previous (hf : Pale (m+1) d f) : Pale m d f := by
  induction m generalizing d f with
  | zero => exact pale_coarse
  | succ m ih =>
    rw [Pale] at hf ⊢
    obtain ⟨a,b,ha,hb,he⟩ := hf
    exact ⟨a,b,ha,ih hb,he⟩

lemma Day.pale (hf : Day d f) (m : ℕ) : Pale m d f := by
  induction m generalizing d f with
  | zero => exact pale_coarse
  | succ m ih =>
    rw [Pale]
    exact ⟨f, _, hf, ih (day_const 0), fun _ => by simp⟩

lemma pale_const (a : (ℤ_[p])) : Pale m d (fun _ => a) := (day_const a).pale m

lemma Pale.add (hf : Pale m d f) (hg : Pale m d g) :
    Pale m d (fun u => f u + g u) := by
  induction m generalizing d f g with
  | zero => exact pale_coarse
  | succ m ih =>
    rw [Pale] at hf hg ⊢
    obtain ⟨a,b,ha,hb,he⟩ := hf
    obtain ⟨c,e,hc,he',heq⟩ := hg
    exact ⟨_, _, ha.add hc, ih hb he', fun u => by rw [he,heq]; ring⟩

lemma Pale.mul (hf : Pale m d f) (hg : Pale m e g) :
    Pale m (d+e) (fun u => f u * g u) := by
  induction m generalizing d e f g with
  | zero => exact pale_coarse
  | succ m ih =>
    have hg₀ := hg.previous
    rw [Pale] at hf hg ⊢
    obtain ⟨a,b,ha,hb,he⟩ := hf
    obtain ⟨c,r,hc,hr,heq⟩ := hg
    refine ⟨_, fun u => b u * g u + a u * r u, ha.mul hc,
      ((ih hb hg₀).mono (by omega)).add ((ih (ha.pale m) hr).mono (by omega)), ?_⟩
    intro u; simp only [he, heq]; ring

lemma Pale.scale (hf : Pale m d f) (a : (ℤ_[p])) : Pale m d (fun u => a * f u) :=
  ((pale_const (d := 0) a).mul hf).mono (by omega)

lemma Pale.neg (hf : Pale m d f) : Pale m d (fun u => - f u) := by
  simpa using hf.scale (-1)

lemma Pale.sub (hf : Pale m d f) (hg : Pale m d g) :
    Pale m d (fun u => f u - g u) := by simpa [sub_eq_add_neg] using hf.add hg.neg

lemma Pale.slide (hf : Pale m (d+3) f) : Pale (m+1) d (fun u => p.val * f u) := by
  rw [Pale]
  exact ⟨_, _, day_const 0, hf, fun _ => (zero_add _).symm⟩

lemma pale_tiny (hf : ∀ u, (p.val : (ℤ_[p])) ^ m ∣ f u) : Pale m d f := by
  induction m generalizing d f with
  | zero => exact pale_coarse
  | succ m ih =>
    choose b hb using hf
    rw [Pale]
    refine ⟨_, fun u => (p.val : (ℤ_[p])) ^ m * b u, day_const 0,
      ih (fun _ => dvd_mul_right _ _), ?_⟩
    intro u; rw [hb, pow_succ', zero_add, mul_assoc]

lemma Pale.output (hf : Pale m d f) :
    ∃ g, Day (d + 3*m) g ∧ ∀ u, (p.val : (ℤ_[p]))^m ∣ g u - f u := by
  induction m generalizing d f with
  | zero => exact ⟨_, day_const 0, by simp⟩
  | succ m ih =>
    rw [Pale] at hf
    obtain ⟨a,b,ha,hb,he⟩ := hf
    obtain ⟨g,hg,h⟩ := ih hb
    refine ⟨_, (ha.mono (by omega)).add ((hg.mono (by omega)).scale p.val), ?_⟩
    intro u
    rw [he, add_sub_add_left_eq_sub, ← mul_sub, pow_succ']
    exact mul_dvd_mul_left _ (h u)

end OAI.NumberTheory.RankCircuits.XL.Iw
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Iw.Recover -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)
open Auto

variable {p : Primes}
variable {n m d e : ℕ}

open Color


lemma pale_corr (v : ((ball p 2)) → Fin 4 → (ℤ_[p])) (hv : ∀ i, Pale m 1 (fun u => v u i))
    (i : Fin 4) : Pale m 4 (fun u => corr (ℤ_[p]) (((p.val : (ℤ_[p]))^2)) (v u) i) := by
  have yz := (hv 1).mul (hv 2)
  have c := (((hv 1).sub (hv 2)).mono (show 1 ≤ 2 by decide)).add (yz.scale (((p.val : (ℤ_[p]))^2)))
  have d := ((hv 2).neg.mono (show 1 ≤ 2 by decide)).add (yz.scale (((p.val : (ℤ_[p]))^2)))
  have a := ((hv 2).mono (show 1 ≤ 3 by decide)).add (((hv 0).mul c).scale (((p.val : (ℤ_[p]))^2)))
  have b := (((hv 0).add (hv 2)).mono (show 1 ≤ 3 by decide)).add (((hv 0).mul d).scale (((p.val : (ℤ_[p]))^2)))
  fin_cases i
  · exact (((hv 0).mul c).mono (by decide)).add ((hv 3).mul a)
  · exact (((hv 0).mul d).mono (by decide)).add ((hv 3).mul b)
  · exact (yz.mono (by decide)).add (((hv 3).mul c).mono (by decide))
  · exact (yz.mono (by decide)).add (((hv 3).mul d).mono (by decide))

lemma pale_inverse (hp : 3 ≤ p.val) (v : ((ball p 2)) → Fin 4 → (ℤ_[p]))
    (hv : ∀ i, Pale m 1 (fun u => tint (ℤ_[p]) (((p.val : (ℤ_[p]))^2)) (v u) i)) :
    ∀ i, Pale m 1 (fun u => v u i) := by
  obtain ⟨h, he⟩ := half_exists p hp
  induction m with
  | zero => exact fun _ => pale_coarse
  | succ m ih =>
    have c := pale_corr v (ih fun i => (hv i).previous)
    have l (i) : Pale (m+1) 1 (fun u => lin (ℤ_[p]) (v u) i) := by
      have := (hv i).sub (((c i).scale p.val).slide (d := 1))
      simpa only [tint, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_two, mul_assoc,
  /- -/ add_sub_cancel_right] using this
    have a (i) : Pale (m+1) 1 (fun u => unlin (ℤ_[p]) h (lin (ℤ_[p]) (v u)) i) := by
      have t := ((l 0).sub (l 3)).scale h
      fin_cases i
      · exact (l 1).sub t
      · exact (l 2).add t
      · exact t
      · exact (l 3).add t
    simpa only [unlin_lin (ℤ_[p]) h he] using a

open MvPolynomial

lemma day_scaled (i : Fin 4) (f : ((ball p 2)) → (ℤ_[p]))
    (hf : ∀ u, entries u.val i - entries 1 i = (((p.val : (ℤ_[p]))^2)) * f u) :
    Day 1 f := by
  have qne : (((((p.val : (ℤ_[p]))^2)) : (ℤ_[p])) : ℚ_[p]) ≠ 0 := by simp [p.property.ne_zero]
  refine ⟨C ((((((p.val : (ℤ_[p]))^2)) : (ℤ_[p])) : ℚ_[p])⁻¹) * (X i - C ((entries 1 i : (ℤ_[p])) : ℚ_[p])), ?_, ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_sub _ _).trans (by simp)
  · intro u
    rw [map_mul, map_sub, eval_X, eval_C, eval_C, colors, ← PadicInt.coe_sub, hf,
      PadicInt.coe_mul, inv_mul_cancel_left₀ qne]

lemma pale_coords (hp : 3 ≤ p.val) (v : ((ball p 2)) → Fin 4 → (ℤ_[p]))
    (hv : ∀ u, (prism p (v u))⁻¹ * u.val ∈ ball p (m+2)) :
    ∀ i, Pale m 1 (fun u => v u i) := by
  apply pale_inverse hp
  intro i
  have (u : ((ball p 2))) : _ := (iball_iff_dvd p 2 u.val).mp u.property
  choose c hc using this
  have tin : Pale m 1 (fun u => tint (ℤ_[p]) (((p.val : (ℤ_[p]))^2)) (v u) i - c u i) := by
    apply pale_tiny
    intro u
    rw [← residue_eq_iff]
    have e : entries u.val = entries 1 + (((p.val : (ℤ_[p]))^2)) • c u := by
      funext j
      exact (sub_eq_iff_eq_add.mp (hc u j)).trans (add_comm ..)
    exact congrFun ((prism_iff_ball p m _ e).mp (hv u)) i
  simpa using tin.add ((day_scaled i _ (fun u => hc u i)).pale m)

end OAI.NumberTheory.RankCircuits.XL.Iw
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Iw.TintCoin -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)
open Auto

variable {p : Primes}
variable {n m d e : ℕ}

lemma fact_cost (p : Primes) (n : ℕ) : (n.factorial : ℤ_[p]) ∣ (p.val : ℤ_[p]) ^ n := by
  rw [← Nat.ordProj_mul_ordCompl_eq_self n.factorial p.val, Nat.cast_mul, Nat.cast_pow]
  have u := (padic_isUnit_natCast p _).mpr (Nat.not_dvd_ordCompl p.property (Nat.factorial_ne_zero n))
  have e := pow_dvd_pow (p.val : ℤ_[p])
    (show n.factorial.factorization p.val ≤ n by
      rw [Nat.factorization_def _ p.property]; exact padicValNat_factorial_le _ _)
  exact (mul_dvd_mul e (u.dvd (a := (1 : ℤ_[p])))).trans (by rw [mul_one])

lemma pale_falling (v : ((ball p 2)) → ℕ) (hv : Pale m 1 (fun u => (v u : (ℤ_[p])))) (k : ℕ) :
    Pale m k (fun u => ((v u).descFactorial k : (ℤ_[p]))) := by
  induction k with
  | zero => simpa using (pale_const (m := m) (d := 0) (1 : (ℤ_[p])))
  | succ k ih =>
    convert ((hv.sub (pale_const k)).mul ih).mono (show 1+k ≤ k+1 by omega) using 1
    funext u
    rw [Nat.descFactorial_succ, Nat.cast_mul]
    rcases lt_or_ge (v u) k with h|h
    · rw [Nat.descFactorial_of_lt h, Nat.cast_zero, mul_zero, mul_zero]
    · rw [Nat.cast_sub h]

lemma pale_choose (v : ((ball p 2)) → ℕ) (hv : Pale m 1 (fun u => (v u : (ℤ_[p])))) (k : ℕ) :
    Pale m k (fun u => ((v u).choose k : (ℤ_[p])) * p.val ^ k) := by
  obtain ⟨a,ha⟩ := fact_cost p k
  convert (pale_falling v hv k).scale a using 1
  funext u
  rw [ha, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  ring

variable {f g : ↥(ball p 2) → Divs p}


def TintCoin (m d : ℕ) (f : ((ball p 2)) → Divs p) : Prop :=
  ∃ a, Pale m d a ∧ ∀ u, a u • Divs.coin p d = f u

lemma tint_const (x : Divs p) (hx : p.val ^ d • x = 0) : TintCoin m d (fun _ => x) := by
  obtain ⟨a,rfl⟩ := Divs.exists_coins p d x hx
  exact ⟨_, pale_const a.val, fun _ => rfl⟩

lemma TintCoin.add (hf : TintCoin m d f) (hg : TintCoin m d g) :
    TintCoin m d (fun u => f u + g u) := by
  obtain ⟨a,ha,he⟩ := hf
  obtain ⟨b,hb,he'⟩ := hg
  exact ⟨_, ha.add hb, fun u => by rw [add_smul, he, he']⟩

lemma tint_sum {ι : Type} (s : Finset ι) (f : ι → ((ball p 2)) → Divs p)
    (hf : ∀ i ∈ s, TintCoin m d (f i)) :
    TintCoin m d (fun u => ∑ i ∈ s, f i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact tint_const 0 (smul_zero _)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

lemma TintCoin.choose (hf : TintCoin m d f) (v : ((ball p 2)) → ℕ)
    (hv : Pale m 1 (fun u => (v u : (ℤ_[p])))) (k : ℕ) :
    TintCoin m (d+k) (fun u => (v u).choose k • f u) := by
  obtain ⟨a,ha,he⟩ := hf
  refine ⟨_, ha.mul (pale_choose v hv k), ?_⟩
  intro u
  rw [mul_smul, mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul,
    Nat.cast_smul_eq_nsmul, Divs.coin_add, smul_comm, he]

open MvPolynomial

lemma TintCoin.lift (hf : TintCoin d d f) :
    ∃ P : MvPolynomial (Fin 4) ℚ_[p], P.totalDegree ≤ 4*d ∧
      ∀ u, Divs.reduce p (eval (colors u) P) = f u := by
  obtain ⟨a,ha,he⟩ := hf
  obtain ⟨g,⟨Q,hQ,eq⟩,hg⟩ := ha.output
  refine ⟨Q * C ((p.val : ℚ_[p]) ^ d)⁻¹,
    (totalDegree_mul _ _).trans (by rw [totalDegree_C]; omega), fun u => ?_⟩
  rw [map_mul, eval_C, eq, ← Divs.smul_reduce, ← Divs.coin, ← he,
    Divs.smul_coin_eq, residue_eq_iff]
  exact hg u

end OAI.NumberTheory.RankCircuits.XL.Iw
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Iw.BeamProof -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)
open Auto

variable {p : Primes}
variable {n m d e : ℕ}

variable {H : Type} [AddCommGroup H] [Module ℤ_[p] H] {x : H}
  {W : Kq p →* End ℤ_[p] H}

lemma Cool.ray (hx : Cool (kPieces W) d x) (i) (n : ℕ) :
    W (gen p i ^ n) x = ∑ k ∈ Finset.range d,
      n.choose k • ((kPieces W i) ^ k) x := by
  rw [map_pow, show W (gen p i) = kPieces W i + 1 from (sub_add_cancel ..).symm,
    addone_pow]
  rcases le_total (n+1) d with h|h
  · apply Finset.sum_subset (Finset.range_mono h)
    intro k _ hk
    rw [Finset.mem_range] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega), zero_smul]
  · symm
    apply Finset.sum_subset (Finset.range_mono h)
    intro k _ hk
    rw [Finset.mem_range] at hk
    rw [cool_zero_iff.mp ((hx.iterate i k).mono (by omega)), smul_zero]

def See (W : Kq p →* End (ℤ_[p]) H) (ℓ : H →ₗ[(ℤ_[p])] Divs p) (m : ℕ) (t : ((ball p 2)) → Kq p) : Prop :=
  ∀ ⦃d x⦄, Cool (kPieces W) d x → TintCoin m d (fun u => ℓ (W (t u) x))

lemma see_one (ℓ : H →ₗ[(ℤ_[p])] Divs p) : See W ℓ m (fun _ => 1) := by
  intro d x hx
  exact tint_const _ (by rw [map_one, End.one_apply, ← map_nsmul, hx.killed, map_zero])

lemma See.turn {ℓ : H →ₗ[(ℤ_[p])] Divs p} {t} (h : See W ℓ m t) (i)
    (v : ((ball p 2)) → ℕ) (hv : Pale m 1 (fun u => (v u : (ℤ_[p])))) :
    See W ℓ m (fun u => t u * gen p i ^ v u) := by
  intro d x hx
  simp only [map_mul, End.mul_apply, Cool.ray hx, map_sum, map_nsmul]
  refine tint_sum _ (fun k u =>
    (v u).choose k • ℓ (W (t u) (((kPieces W i) ^ k) x))) ?_
  intro k hk
  simpa only [Nat.sub_add_cancel (Finset.mem_range.mp hk).le] using
    (h (hx.iterate i k)).choose v hv k

lemma see_genpow (ℓ : H →ₗ[(ℤ_[p])] Divs p) (v : ((ball p 2)) → Fin 3 → ℕ)
    (hv : ∀ i, Pale m 1 (fun u => (v u i : (ℤ_[p])))) :
    See W ℓ m (fun u => genpow p (v u)) := by
  simpa only [genpow, one_mul] using
    (((see_one (W := W) ℓ).turn 0 _ (hv 0)).turn 1 _ (hv 1)).turn 2 _ (hv 2)

lemma see_all (hp : 3 ≤ p.val) (hs : ∃ n, FixedBall W n x)
    (hc : ∀ s, W (GL2.scalar s) x = x)
    (hx : Cool (kPieces W) d x) (ℓ : H →ₗ[(ℤ_[p])] Divs p) :
    TintCoin d d (fun u : ((ball p 2)) => ℓ (W u.val x)) := by
  obtain ⟨n, hn⟩ := hs
  choose v _ hv using fun u : ((ball p 2)) => prism_cover p hp (n+d) u.property
  let w (u : ((ball p 2))) (i : Fin 3) := v u i.castSucc
  have wp (i) : Pale d 1 (fun u => (w u i : (ℤ_[p]))) :=
    pale_coords hp _ (fun u => ball_anti p (by omega) (hv u)) i.castSucc
  have e (u : ((ball p 2))) : W u.val x = W (genpow p (w u)) x := by
    rw [(hn.mono (show n ≤ n+d+2 by omega)).eq_of (hv u),
      prism_eq_genpow p _ (w u) (fun i => rfl), map_mul, End.mul_apply, hc]
  simp only [e]
  exact see_genpow ℓ w wp hx

theorem beam : Beam where
  lift hp hs hc hx ℓ := by
    obtain ⟨P,deg,e⟩ := (see_all hp hs hc hx ℓ).lift
    exact ⟨P, deg.trans (by omega), fun u hu => e ⟨u,hu⟩⟩

end OAI.NumberTheory.RankCircuits.XL.Iw
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Iw.Sail -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)
open Auto

variable {p : Primes}
  {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
  {ι κ : Type}

variable (W : Kq p →* End ℤ_[p] H) (J : ι → End ℤ_[p] H)


def jprod (l : List ι) (e : ι → ℕ) : End ℤ_[p] H :=
  (l.map fun i => J i ^ e i).prod

variable [Fintype ι] [DecidableEq ι]


def orderedNorm (k : ℕ) (l : List ι) : End ℤ_[p] H :=
  ∑ e : (Fin 3 → Fin k) × (ι → Fin k),
    W (genpow p (fun i => e.1 i)) * jprod J l (fun i => e.2 i)


def Sail (n : ℕ) (M : Submodule ℤ_[p] H) : Prop :=
  ∀ x ∈ M, p.val • x = 0 → FixedBall W 2 x → (∀ i, J i x = x) →
  ∃ v ∈ M,
    p.val ^ (n+1) • v = 0 ∧
    FixedBall W (n+2) v ∧
    (∀ i, (J i ^ (p.val ^ n)) v = v) ∧
    ∃ l : List ι, l.Nodup ∧ (∀ i, i ∈ l) ∧
      p.val ^ n • orderedNorm W J (p.val ^ n) l v = x

end OAI.NumberTheory.RankCircuits.XL.Iw
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Iw.Roller -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)
open Auto

variable {p : Primes}
  {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
  {ι κ : Type}

variable (W : Kq p →* End ℤ_[p] H) (J : ι → End ℤ_[p] H)



inductive Rolls (D : ι → End ℤ_[p] H) : End ℤ_[p] H → Prop where
  | step (i) : Rolls D (D i)
  | add {f g} : Rolls D f → Rolls D g → Rolls D (f + g)
  | sub {f g} : Rolls D f → Rolls D g → Rolls D (f - g)
  | mul {f g} : Rolls D f → Rolls D g → Rolls D (f * g)


structure Roller (D : ι → End ℤ_[p] H) (E : Submodule ℤ_[p] H) (b : End ℤ_[p] H) (C : ℕ)
    : Prop where
  rolls : Rolls D b
  finite : {x | x ∈ E ∧ b x = 0}.Finite
  slope : ∀ F : Submodule ℤ_[p] H, Holds D F → (∀ x ∈ F, p.val • x = 0 → x ∈ E) →
    ∀ m : ℕ, ∀ x ∈ F, p.val ^ m • x = 0 → b x = 0 → Cool D (C*m) x

variable {W J} {n d : ℕ} {x y : H} {M : Submodule ℤ_[p] H}
  {δ : End ℤ_[p] H}

variable {D : ι → End ℤ_[p] H} {b : End ℤ_[p] H}

namespace Rolls

lemma commutes (r : Rolls D b) (h : ∀ i, Commute δ (D i)) : Commute δ b := by
  induction r with
  | step i => exact h i
  | add _ _ i j => exact i.add_right j
  | sub _ _ i j => exact i.sub_right j
  | mul _ _ i j => exact i.mul_right j

lemma holds (r : Rolls D b) (h : Holds D M) (hx : x ∈ M) : b x ∈ M := by
  induction r generalizing x with
  | step i => exact h i hx
  | add _ _ i j => exact M.add_mem (i hx) (j hx)
  | sub _ _ i j => exact M.sub_mem (i hx) (j hx)
  | mul _ _ i j => exact i (j hx)

lemma down (r : Rolls D b) (hx : Cool D d x) : Cool D (d-1) (b x) := by
  induction r generalizing x with
  | step i => exact hx.down i
  | add _ _ i j => exact (i hx).add (j hx)
  | sub _ _ i j => exact (i hx).sub (j hx)
  | mul _ _ i j => exact i ((j hx).mono (Nat.sub_le ..))

lemma gusts (r : Rolls (kPieces W) b) : Rolls (gust W J) b := by
  induction r with
  | step i => exact Rolls.step (.inl i) (D := gust W J)
  | add _ _ i j => exact i.add j
  | sub _ _ i j => exact i.sub j
  | mul _ _ i j => exact i.mul j

end Rolls

end OAI.NumberTheory.RankCircuits.XL.Iw
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Iw.Gear -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)
open Auto


class Gear : Prop where
  cool : ∀ {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H] {W : Kq p →* End ℤ_[p] H},
    3 ≤ p.val → Spin W → ∀ x : H, ∃ d, Cool (kPieces W) d x

  roll : ∀ {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
    {W : Kq p →* End ℤ_[p] H} {E : Submodule ℤ_[p] H},
    3 ≤ p.val → Spin W → Holds (kPieces W) E → (∀ x ∈ E, p.val • x = 0) →
    (∃ C : ℕ, ∀ (m : ℕ) (t : Finset H),
      (∀ x ∈ t, x ∈ E ∧ FixedBall W (m+2) x) →
      t.card ≤ p.val ^ (C * p.val ^ m * (m+1)^C)) →
    ∃ b C, Roller (kPieces W) E b C

  amplify : ∀ {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
    {W : Kq p →* End ℤ_[p] H} {ι : Type} [Fintype ι] [DecidableEq ι] {J : ι → End ℤ_[p] H}
    {M : Submodule ℤ_[p] H} {n d : ℕ} {δ : End ℤ_[p] H} {x : H},
    3 ≤ p.val → Spin W → Diamonds W J →
    Holds (gust W J) M → Sail W J n M →
    (∀ i, Commute δ (gust W J i)) →
    x ∈ M → Cool (gust W J) d x → δ x ≠ 0 →
    ∀ t : ℕ, d + (Fintype.card ι + 4)*t ≤ n →
    ∃ s : Finset H, p.val ^ (t ^ (Fintype.card ι + 4)) ≤ s.card ∧
      ∀ y ∈ s, ∃ z ∈ M, Cool (gust W J) (d + (Fintype.card ι + 4)*t) z ∧ δ z = y

end OAI.NumberTheory.RankCircuits.XL.Iw
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Iw.Cadence -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)

variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
  {ι κ : Type} {D : ι → End ℤ_[p] H} {l l' : List (Option ι)} {f g : End ℤ_[p] H}
  {M N E : Submodule ℤ_[p] H} {x y : H} {m n d : ℕ}


def Period (D : ι → End ℤ_[p] H) (n : ℕ) (x : H) : Prop :=
  ∀ i, ((D i + 1) ^ (p.val ^ n)) x = x

lemma Period.next (hx : Period D n x) : Period D (n+1) x := by
  intro i
  rw [pow_succ, pow_mul]
  suffices h : ∀ k : ℕ, (((D i + 1) ^ (p.val ^ n)) ^ k) x = x from h p.val
  intro k
  induction k with
  | zero => rw [pow_zero]; rfl
  | succ k ih => rw [pow_succ, End.mul_apply, hx i, ih]

lemma period_iff_kill (hx : p.val • x = 0) :
    Period D n x ↔ ∀ i, (D i ^ (p.val ^ n)) x = 0 := by
  simp_rw [← char_p hx D, sub_eq_zero]
  rfl

lemma Cool.period_of (hx : Cool D d x) (z : p.val • x = 0) (hd : d ≤ p.val ^ n) :
    Period D n x := by
  apply (period_iff_kill z).mpr
  intro i
  exact cool_zero_iff.mp ((hx.iterate i _).mono (by omega))


def vault (D : ι → End ℤ_[p] H) (m n : ℕ) : Submodule ℤ_[p] H where
        carrier := {x | p.val ^ m • x = 0 ∧ Period D n x}
        zero_mem' := ⟨smul_zero _, fun _ => map_zero _⟩
  /- -/ add_mem' hx hy := ⟨by rw [smul_add, hx.1, hy.1, add_zero],
          fun i => by rw [map_add, hx.2 i, hy.2 i]⟩
        smul_mem' _ _ hx := ⟨by rw [smul_comm, hx.1, smul_zero],
          fun i => by rw [map_smul, hx.2 i]⟩

lemma mem_vault : x ∈ vault D m n ↔ p.val ^ m • x = 0 ∧ Period D n x := Iff.rfl

lemma mem_vault_one : x ∈ vault D 1 n ↔ p.val • x = 0 ∧ Period D n x := by
  rw [mem_vault, pow_one]


def Cadence (D : ι → End ℤ_[p] H) : Prop :=
  ∀ ⦃n x⦄, Period D (n+1) x → ∀ i j,
    ((D i + 1) ^ (p.val ^ n)) (D j x) = D j (((D i + 1) ^ (p.val ^ n)) x)

lemma Cadence.holds (c : Cadence D) : Holds D (vault D m n) := by
  intro j x hx
  obtain ⟨z, u⟩ := mem_vault.mp hx
  exact ⟨by rw [← map_nsmul, z, map_zero],
    fun i => by rw [c u.next i j, u i]⟩


lemma nilpotents
    (hm : Holds D M) (ws : List (List (Option ι)))
    (nil : ∀ w ∈ ws, ∃ n : ℕ, ∀ x ∈ M, ((word D w) ^ n) x = 0)
    (cent : ∀ w ∈ ws, ∀ x ∈ M, ∀ i, word D w (D i x) = D i (word D w x))
    (base : ∃ d, ∀ x ∈ M, (∀ w ∈ ws, word D w x = 0) → Cool D d x) :
    ∃ d, ∀ x ∈ M, Cool D d x := by
  induction ws generalizing M with
  | nil =>
    obtain ⟨d, hd⟩ := base
    exact ⟨d, fun x hx => hd x hx (by simp)⟩
  | cons w ws ih =>
    have c := cent w (by simp)
    let K := M ⊓ LinearMap.ker (word D w)
    have hK : Holds D K := by
      rintro i x ⟨hx, hk⟩
      refine ⟨hm i hx, ?_⟩
      change word D w x = 0 at hk
      change word D w (D i x) = 0
      rw [c _ hx i, hk, map_zero]
    obtain ⟨d, hd⟩ := ih hK
      (fun u hu => (nil u (List.mem_cons_of_mem _ hu)).imp fun _ h x hx => h x hx.1)
      (fun u hu x hx => cent u (List.mem_cons_of_mem _ hu) x hx.1)
      (base.imp <| by
        intro _ h x hx hws
        apply h x hx.1
        rw [List.forall_mem_cons]
        exact ⟨hx.2, hws⟩)
    obtain ⟨n, hn⟩ := nil w (by simp)
    refine ⟨d * n, fun x hx => ?_⟩
    have z := hn x hx
    clear hn
    induction n generalizing x with
    | zero =>
      rw [pow_zero, End.one_apply] at z
      rw [z]; exact cool_zero _ _
    | succ n ihn =>
      rw [pow_succ, End.mul_apply] at z
      have hy := ihn (word D w x) (hm.read w hx) z
      rw [Nat.mul_succ, Nat.add_comm, cool_add_iff]
      intro l hl
      apply hd
      refine ⟨hm.read l hx, LinearMap.mem_ker.mpr ?_⟩
      have cc (v) : word D w (word D v x) = word D v (word D w x) := by
        induction v with
        | nil => rfl
        | cons i v iv =>
          rw [word_cons, End.mul_apply, End.mul_apply, ← iv]
          cases i with
          | none => simp [End.natCast_apply]
          | some i => exact c _ (hm.read _ hx) i
      rw [cc, hy l hl]

lemma Cadence.bound_one [Fintype ι] (c : Cadence D) (n : ℕ) :
    ∃ d, ∀ x ∈ vault D 1 n, Cool D d x := by
  induction n with
  | zero =>
    refine ⟨1, fun x hx => ?_⟩
    obtain ⟨z, u⟩ := mem_vault_one.mp hx
    exact cool_one_iff'.mpr ⟨z, by simpa using (period_iff_kill z).mp u⟩
  | succ n ih =>
    let f (i : ι) := List.replicate (p.val ^ n) (some i)
    have fw (i) : word D (f i) = D i ^ (p.val ^ n) := word_replicate D _ (some i)
    refine nilpotents c.holds (Finset.univ.toList.map f) ?_ ?_ ?_
    · intro w hw
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hw
      refine ⟨p.val, fun x hx => ?_⟩
      obtain ⟨z, u⟩ := mem_vault_one.mp hx
      rw [fw, ← pow_mul, ← pow_succ]
      exact (period_iff_kill z).mp u i
    · intro w hw x hx j
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hw
      have zy := (mem_vault_one.mp (c.holds j hx)).1
      obtain ⟨z, u⟩ := mem_vault_one.mp hx
      rw [fw, ← char_p z D, ← char_p zy D, map_sub, c u i j]
    · obtain ⟨d, hd⟩ := ih
      refine ⟨d, fun x hx hw => hd x ?_⟩
      obtain ⟨z, -⟩ := mem_vault_one.mp hx
      refine mem_vault_one.mpr ⟨z, (period_iff_kill z).mpr (fun i => ?_)⟩
      rw [← fw]
      exact hw _ (List.mem_map.mpr ⟨i, by simp, rfl⟩)

lemma Cadence.bound [Fintype ι] (c : Cadence D) (m n : ℕ) :
    ∃ d, ∀ x ∈ vault D m n, Cool D d x := by
  refine nilpotents c.holds [[none]] ?_ ?_ ?_
  · intro w hw
    obtain rfl := List.mem_singleton.mp hw
    refine ⟨m, fun x hx => ?_⟩
    rw [word_cons, word_nil, mul_one, ← word_replicate, word_replicate_none_apply]
    exact hx.1
  · intro w hw x _ i
    obtain rfl := List.mem_singleton.mp hw
    simp [End.natCast_apply]
  · obtain ⟨d, hd⟩ := c.bound_one n
    refine ⟨d, fun x hx hw => hd x (mem_vault_one.mpr ⟨?_, hx.2⟩)⟩
    simpa [End.natCast_apply] using hw [none] (by simp)

end OAI.NumberTheory.RankCircuits.XL.Iw
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Iw.Grade -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)

variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
  {ι κ : Type} {D : ι → End ℤ_[p] H} {l l' : List (Option ι)} {f g : End ℤ_[p] H}
  {M N E : Submodule ℤ_[p] H} {x y : H} {m n d : ℕ}


def Grade (D : ι → End ℤ_[p] H) : Prop :=
  ∀ ⦃d x⦄, Cool D d x → ∀ i j, Cool D (d-3) (D i (D j x) - D j (D i x))

lemma Cool.trans {z : H} (hxy : Cool D d (x-y)) (hyz : Cool D d (y-z)) :
    Cool D d (x-z) := by
  simpa using hxy.add hyz

lemma Grade.swap (gr : Grade D) (hx : Cool D d x) (i j) :
    Cool D (d-3) (letter D i (letter D j x) - letter D j (letter D i x)) := by
  cases i with
  | none => simp [End.natCast_apply]
  | some i =>
    cases j with
    | none => simp [End.natCast_apply]
    | some j => exact gr hx i j

lemma Grade.perm (gr : Grade D) (hx : Cool D d x) (e : l.Perm l') :
    Cool D (d - (l.length+1)) (word D l x - word D l' x) := by
  induction e with
  | nil => rw [sub_self]; exact cool_zero _ _
  | cons i _ ih =>
    rw [List.length_cons, word_cons, word_cons, End.mul_apply, End.mul_apply, ← map_sub]
    exact (ih.hit i).mono (by omega)
  | swap i j l =>
    exact (gr.swap (hx.read l) j i).mono (by simp only [List.length_cons]; omega)
  | trans e1 _ ih₁ ih₂ =>
    refine ih₁.trans ?_
    rwa [e1.length_eq]


def ink (D : ι → End ℤ_[p] H) (a : Multiset (Option ι)) : End ℤ_[p] H :=
  word D a.toList

@[simp] lemma ink_zero (D : ι → End ℤ_[p] H) : ink D 0 = 1 := by simp [ink]

@[simp] lemma ink_singleton (D : ι → End ℤ_[p] H) (i) : ink D {i} = letter D i := by
  simp [ink]

lemma ink_replicate (D : ι → End ℤ_[p] H) (n) (i) :
    ink D (Multiset.replicate n i) = letter D i ^ n := by
  rw [ink, ← word_replicate]
  congr 1
  apply List.perm_replicate.mp
  rw [← Multiset.coe_eq_coe, Multiset.coe_toList, Multiset.coe_replicate]

lemma Cool.tint (hx : Cool D d x) (a) : Cool D (d - a.card) (ink D a x) := by
  simpa [ink] using hx.read a.toList

lemma Cool.blank (hx : Cool D d x) (a) (ha : d ≤ a.card) : ink D a x = 0 :=
  cool_zero_iff.mp ((hx.tint a).mono (by omega))

lemma Holds.tint (h : Holds D M) (hx : x ∈ M) (a) : ink D a x ∈ M := h.read _ hx

lemma commutes_ink (h : ∀ i, Commute f (D i)) (a) (x : H) :
    ink D a (f x) = f (ink D a x) := (commute_word_apply h _ x).symm

namespace Grade

variable (gr : Grade D)

include gr

lemma agree (hx : Cool D d x) (l : List (Option ι)) (a) (e : (l : Multiset (Option ι)) = a)
    (hd : d ≤ a.card + 1) : word D l x = ink D a x := by
  have h := gr.perm hx (l := l) (l' := a.toList)
    (by rw [← Multiset.coe_eq_coe, Multiset.coe_toList, e])
  rw [← Multiset.coe_card, e, Nat.sub_eq_zero_of_le hd, cool_zero_iff, sub_eq_zero] at h
  exact h

lemma dim (hx : Cool D (d+1) x)
    (h : ∀ a : Multiset (Option ι), a.card = d → ink D a x = 0) : Cool D d x := by
  intro l hl
  rw [gr.agree hx l l rfl (by simp [hl])]
  exact h _ hl

lemma match_ink (hx : Cool D (d+1) x) (hy : Cool D (d+1) y)
    (h : ∀ a : Multiset (Option ι), a.card = d → ink D a x = ink D a y) :
    Cool D d (x-y) :=
  gr.dim (hx.sub hy) fun a ha => by rw [map_sub, h a ha, sub_self]

lemma fuse (hx : Cool D d x) (a b : Multiset (Option ι)) (hd : d ≤ a.card + b.card + 1) :
    ink D a (ink D b x) = ink D (a+b) x := by
  have h := gr.agree hx (a.toList ++ b.toList) (a+b)
    (by rw [← Multiset.coe_add, Multiset.coe_toList, Multiset.coe_toList]) (by simpa)
  rw [word_append] at h
  exact h

lemma erases (hx : Cool D d x) {a b : Multiset (Option ι)} (ha : ink D a x = 0) (hle : a ≤ b)
    (hd : d ≤ b.card + 1) : ink D b x = 0 := by
  obtain ⟨c, rfl⟩ := exists_add_of_le hle
  rw [Multiset.card_add] at hd
  rw [add_comm a c, ← gr.fuse hx c a (by omega), ha, map_zero]

lemma peel_p (hx : Cool D d x) (a : Multiset (Option ι)) (hd : d ≤ a.card + 2) :
    ink D (a + {none}) x = ink D a (p.val • x) := by
  rw [← gr.fuse hx a {none} (by simpa [← Nat.add_assoc] using hd),
    ink_singleton, letter_none, End.natCast_apply]

end Grade

lemma Grade.descend (gr : Grade D) (hx : ∃ d, Cool D d x)
    (kill : ∀ a : Multiset (Option ι), n ≤ a.card → Cool D (a.card+1) x → ink D a x = 0) :
    Cool D n x := by
  obtain ⟨d, hd⟩ := hx
  induction d with
  | zero => exact hd.mono (Nat.zero_le _)
  | succ d ih =>
    by_cases h : d+1 ≤ n
    · exact hd.mono h
    apply ih
    exact gr.dim hd fun a ha => kill a (by omega) (by rwa [ha])

end OAI.NumberTheory.RankCircuits.XL.Iw
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Iw.Spark -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)

variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
  {ι κ : Type} {D : ι → End ℤ_[p] H} {l l' : List (Option ι)} {f g : End ℤ_[p] H}
  {M N E : Submodule ℤ_[p] H} {x y : H} {m n d : ℕ}

variable {a b c : Multiset (Option ι)} {z v : H}


lemma palette_finite [Finite ι] (d : ℕ) : {s : Multiset ι | s.card = d}.Finite := by
  classical
  apply Set.finite_coe_iff.mp
  refine Finite.of_injective (β := ι → Fin (d+1)) (fun s i => ⟨s.1.count i, ?_⟩) ?_
  · exact Nat.lt_succ_of_le ((Multiset.count_le_card _ _).trans s.2.le)
  · intro s t e
    exact Subtype.ext (Multiset.ext' (fun i => congrArg Fin.val (congrFun e i)))



structure Spark (D : ι → End ℤ_[p] H) (a : Multiset (Option ι)) (x : H) : Prop where
  cool : Cool D (a.card+1) x
  other : ∀ ⦃b : Multiset (Option ι)⦄, b.card = a.card → b ≠ a → ink D b x = 0

lemma Spark.lower (hx : Spark D (a+b) x) (gr : Grade D) :
    Spark D a (ink D b x) := by
  constructor
  · exact (hx.cool.tint b).mono (by rw [Multiset.card_add]; omega)
  · intro c hc hne
    rw [gr.fuse hx.cool c b (by rw [Multiset.card_add, hc])]
    exact hx.other (by simp [hc]) (by simpa using hne)

lemma Spark.dim_of_same (hx : Spark D a x) (hy : Spark D a y) (gr : Grade D)
    (e : ink D a x = ink D a y) : Cool D a.card (x-y) := by
  apply gr.match_ink hx.cool hy.cool
  intro b hb
  by_cases h : b = a
  · exact h ▸ e
  · rw [hx.other hb h, hy.other hb h]

lemma spark_interp [Finite ι] (f : Multiset (Option ι) → H)
    (hf : ∀ a : Multiset (Option ι), a.card = d → f a ≠ 0 →
      ∃ x ∈ N, Spark D a x ∧ ink D a x = f a) :
    ∃ x ∈ N, Cool D (d+1) x ∧ ∀ a : Multiset (Option ι), a.card = d → ink D a x = f a := by
  classical
  let s := (palette_finite (ι := Option ι) d).toFinset.filter (fun a => f a ≠ 0)
  have hs (a) : a ∈ s ↔ a.card = d ∧ f a ≠ 0 := by simp [s]
  choose! x xN hx ex using show ∀ a ∈ s, ∃ x ∈ N, Spark D a x ∧ ink D a x = f a from
    fun a ha => hf a ((hs a).mp ha).1 ((hs a).mp ha).2
  refine ⟨∑ a ∈ s, x a, N.sum_mem xN, Cool.sum ?_, ?_⟩
  · intro a ha; rw [← ((hs a).mp ha).1]; exact (hx a ha).cool
  · intro a ha
    rw [map_sum]
    have z (b) (hb : b ∈ s) (hne : b ≠ a) : ink D a (x b) = 0 :=
      (hx b hb).other (by rw [ha, ((hs b).mp hb).1]) (Ne.symm hne)
    by_cases hf : f a = 0
    · rw [hf]
      exact Finset.sum_eq_zero fun b hb =>
        z b hb (by rintro rfl; exact ((hs b).mp hb).2 hf)
    · have hm := (hs a).mpr ⟨ha, hf⟩
      rw [Finset.sum_eq_single_of_mem a hm z]
      exact ex a hm


def Fire (D : ι → End ℤ_[p] H) (n : ℕ) (M : Submodule ℤ_[p] H) : Prop :=
  ∀ a : Multiset (Option ι), a.card < n →
    ∀ x ∈ M, Cool D 1 x → ∃ y ∈ M, Spark D a y ∧ ink D a y = x

end OAI.NumberTheory.RankCircuits.XL.Iw
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Iw.Pack -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)

variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
  {ι κ : Type} {D : ι → End ℤ_[p] H} {l l' : List (Option ι)} {f g : End ℤ_[p] H}
  {M N E : Submodule ℤ_[p] H} {x y : H} {m n d : ℕ}

section

variable [Fintype ι]

def pack (f : ι → ℕ) : Multiset ι :=
  ∑ i, Multiset.replicate (f i) i

lemma count_pack [DecidableEq ι] (f : ι → ℕ) (i) : (pack f).count i = f i := by
  let h : Multiset ι →+ ℕ := ⟨⟨Multiset.count i, Multiset.count_zero i⟩, Multiset.count_add i⟩
  change h (pack f) = f i
  rw [pack, map_sum]
  change ∑ j, (Multiset.replicate (f j) j).count i = _
  simp [Multiset.count_replicate]

lemma pack_injective : Function.Injective (pack (ι := ι)) := by
  classical
  intro f g e; funext i; rw [← count_pack f, ← count_pack g, e]

lemma card_pack (f : ι → ℕ) : (pack f).card = ∑ i, f i := by
  classical
  rw [← Multiset.sum_count_eq_card (fun _ _ => Finset.mem_univ _)]
  simp [count_pack]

end

lemma peel_mem {a : Multiset ι} {i} (h : i ∈ a) : ∃ b, a = b + {i} := by
  obtain ⟨b, rfl⟩ := Multiset.exists_cons_of_mem h
  exact ⟨b, by rw [add_comm, Multiset.singleton_add]⟩

lemma p_large (p : Primes) (n : ℕ) : n < p.val ^ n :=
  (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left p.property.two_le _)

end OAI.NumberTheory.RankCircuits.XL.Iw
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Iw.Corner -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)

variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
  {ι κ : Type} {D : ι → End ℤ_[p] H} {l l' : List (Option ι)} {f g : End ℤ_[p] H}
  {M N E : Submodule ℤ_[p] H} {x y : H} {m n d : ℕ}

variable {a b : Multiset (Option ι)}


def dock (D : ι → End ℤ_[p] H) (n : ℕ) (M : Submodule ℤ_[p] H) : Submodule ℤ_[p] H :=
  M ⊓ vault D (n+1) n


def shelf (D : ι → End ℤ_[p] H) (n : ℕ) (M : Submodule ℤ_[p] H) (m : ℕ) : Submodule ℤ_[p] H :=
  (dock D n M).map (((p.val ^ m : ℕ) : End ℤ_[p] H))

lemma mem_shelf : x ∈ shelf D n M m ↔ ∃ v ∈ dock D n M, p.val ^ m • v = x := by
  simp only [shelf, Submodule.mem_map, End.natCast_apply]

lemma shelf_le : shelf D n M m ≤ dock D n M := by
  intro x hx
  obtain ⟨v, hv, rfl⟩ := mem_shelf.mp hx
  exact (dock D n M).nsmul_mem hv _

lemma shelf_anti : Antitone (shelf D n M) := by
  rintro k j h x hx
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨v, hv, rfl⟩ := mem_shelf.mp hx
  exact mem_shelf.mpr ⟨_, (dock D n M).nsmul_mem hv (p.val ^ d), by rw [pow_add, mul_smul]⟩

lemma shelf_lift (hx : x ∈ shelf D n M (m+1)) :
    ∃ y ∈ shelf D n M m, p.val • y = x := by
  obtain ⟨v, hv, rfl⟩ := mem_shelf.mp hx
  exact ⟨_, mem_shelf.mpr ⟨v, hv, rfl⟩, by rw [pow_succ', mul_smul]⟩

lemma shelf_top (hx : x ∈ shelf D n M n) : p.val • x = 0 := by
  obtain ⟨v, hv, rfl⟩ := mem_shelf.mp hx
  rw [← mul_smul, ← pow_succ']
  exact hv.2.1

variable [Fintype ι]

def corner (p : Primes) (ι : Type) [Fintype ι] (n : ℕ) : Multiset (Option ι) :=
  pack (Option.elim · 0 (fun _ => p.val ^ n - 1))

lemma le_corner [DecidableEq ι] :
    a ≤ corner p ι n ↔ none ∉ a ∧ ∀ i, a.count (some i) < p.val ^ n := by
  have hp := pow_pos p.property.pos n
  rw [Multiset.le_iff_count, Option.forall]
  simp only [corner, count_pack, Option.elim_none, Option.elim_some, nonpos_iff_eq_zero,
    Multiset.count_eq_zero]
  exact and_congr_right fun _ => forall_congr' fun _ => by omega

lemma small_corner (ha : none ∉ a) (hd : a.card ≤ n) : a ≤ corner p ι n := by
  classical
  exact le_corner.mpr ⟨ha, fun _ =>
    lt_of_le_of_lt ((Multiset.count_le_card _ _).trans hd) (p_large _ _)⟩


lemma Grade.corner_bound (gr : Grade D) (per : Period D n x) (h : Cool D n (p.val • x))
    (ha : none ∉ a) (hx : Cool D (a.card+1) x) (ne : ink D a x ≠ 0) :
    a ≤ corner p ι n := by
  classical
  refine le_corner.mpr ⟨ha, fun i => ?_⟩
  by_contra! high
  apply ne
  refine gr.erases hx ?_ (Multiset.le_count_iff_replicate_le.mp high) le_rfl
  rw [ink_replicate, letter_some, ← h.slight i, per i, sub_self]

structure Loft (D : ι → End ℤ_[p] H) (n : ℕ) (M : Submodule ℤ_[p] H) : Prop where
  grade : Grade D
  cadence : Cadence D
  holds : Holds D M
  reach : ∀ x ∈ M, Cool D 1 x →
    ∃ y ∈ shelf D n M n, ∃ l : List (Option ι),
      (l : Multiset (Option ι)) = corner p ι n ∧ word D l y = x

namespace Loft

variable (h : Loft D n M)
include h

lemma holds_dock : Holds D (dock D n M) := h.holds.inf h.cadence.holds

lemma holds_shelf : Holds D (shelf D n M m) := by
  intro i x hx
  obtain ⟨v, hv, rfl⟩ := mem_shelf.mp hx
  exact mem_shelf.mpr ⟨_, h.holds_dock i hv, (map_nsmul ..).symm⟩

lemma finite_depth (hx : x ∈ dock D n M) : ∃ d, Cool D d x := by
  obtain ⟨d, hd⟩ := h.cadence.bound (n+1) n
  exact ⟨_, hd x hx.2⟩

lemma top_bound (hx : x ∈ shelf D n M n) (hc : Cool D (a.card+1) x)
    (hne : ink D a x ≠ 0) : a ≤ corner p ι n := by
  have z := shelf_top hx
  refine h.grade.corner_bound (shelf_le hx).2.2 (by rw [z]; exact cool_zero _ _) ?_ hc hne
  intro hm
  obtain ⟨a', rfl⟩ := peel_mem hm
  rw [h.grade.peel_p hc a' (by simp), z, map_zero] at hne
  contradiction

lemma top_spark (hx : x ∈ shelf D n M n) : Spark D (corner p ι n) x := by
  have hc : Cool D ((corner p ι n).card + 1) x := by
    apply h.grade.descend (h.finite_depth (shelf_le hx))
    intro a ha hc
    by_contra ne
    have := Multiset.card_le_card (h.top_bound hx hc ne)
    omega
  refine ⟨hc, ?_⟩
  intro b hb ne
  by_contra nz
  exact ne (Multiset.eq_of_le_of_card_le (h.top_bound hx (by rwa [hb]) nz) hb.ge)

lemma root (ha : a ≤ corner p ι n) (xm : x ∈ M) (hx : Cool D 1 x) :
    ∃ y ∈ shelf D n M n, Spark D a y ∧ ink D a y = x := by
  obtain ⟨y, ym, l, hl, e⟩ := h.reach x xm hx
  have ys := h.top_spark ym
  obtain ⟨b, hb⟩ := exists_add_of_le ha
  rw [hb] at ys hl
  refine ⟨ink D b y, h.holds_shelf.tint ym b, ys.lower h.grade, ?_⟩
  rw [h.grade.fuse ys.cool a b (by simp), ← h.grade.agree ys.cool _ _ hl le_rfl, e]

end Loft

end OAI.NumberTheory.RankCircuits.XL.Iw
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Iw.Ladder -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)

variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
  {ι κ : Type} {D : ι → End ℤ_[p] H} {l l' : List (Option ι)} {f g : End ℤ_[p] H}
  {M N E : Submodule ℤ_[p] H} {x y : H} {m n d : ℕ}

namespace Loft

variable [Fintype ι] {a b : Multiset (Option ι)}

variable (h : Loft D n M)
include h


lemma clear_row (hm : m ≤ n) (xm : x ∈ shelf D n M m) (hp : Cool D n (p.val • x))
    (hx : Cool D (d+1) x) :
    ∃ y ∈ shelf D n M m, p.val • y = p.val • x ∧ Cool D (d+1) y ∧
      ∀ a : Multiset (Option ι), a.card = d → none ∉ a → ink D a y = 0 := by
  classical
  let f (a : Multiset (Option ι)) := if none ∉ a then ink D a x else 0
  have hyp (a : Multiset (Option ι)) (ha : a.card = d) (nz : f a ≠ 0) :
      ∃ z ∈ shelf D n M n, Spark D a z ∧ ink D a z = f a := by
    dsimp only [f] at *
    split
    · rename_i hn
      rw [ite_eq_left hn] at nz
      have lo := h.grade.corner_bound (shelf_le xm).2.2 hp hn (by rwa [ha]) nz
      exact h.root lo (h.holds.tint (shelf_le xm).1 a) ((hx.tint a).mono (by omega))
    · rename_i hn; rw [ite_eq_right hn] at nz; contradiction
  obtain ⟨z, zm, hz, ez⟩ := spark_interp f hyp
  refine ⟨x-z, (shelf D n M m).sub_mem xm (shelf_anti hm zm),
    by rw [smul_sub, shelf_top zm, sub_zero], hx.sub hz, ?_⟩
  intro a ha hn
  rw [map_sub, ez a ha, show f a = _ from ite_eq_left hn, sub_self]

lemma clear_rows (hm : m ≤ n) (xm : x ∈ shelf D n M m) (hd : d ≤ n) (hp : Cool D d (p.val • x)) :
    ∃ y ∈ shelf D n M m, p.val • y = p.val • x ∧ Cool D (d+1) y ∧
      ∀ a : Multiset (Option ι), a.card = d → none ∉ a → ink D a y = 0 := by
  obtain ⟨k, hk⟩ := h.finite_depth (shelf_le xm)
  induction k generalizing x with
  | zero => exact h.clear_row hm xm (hp.mono hd) (hk.mono (Nat.zero_le _))
  | succ k ih =>
    by_cases hkd : k ≤ d
    · exact h.clear_row hm xm (hp.mono hd) (hk.mono (by omega))
    obtain ⟨y, ym, e, hy, vanish⟩ := h.clear_row hm xm (hp.mono hd) hk
    rw [← e]
    apply ih ym (by rwa [e])
    apply h.grade.dim hy
    intro a ha
    by_cases hn : none ∈ a
    · obtain ⟨a', rfl⟩ := peel_mem hn
      rw [Multiset.card_add, Multiset.card_singleton] at ha
      rw [h.grade.peel_p hy a' (by omega), e]
      exact hp.blank a' (by omega)
    · exact vanish a ha hn

lemma climb (xm : x ∈ M) (hx : Cool D 1 x) (ha : a.card ≤ n) :
    ∃ y ∈ shelf D n M (n - a.card), Spark D a y ∧ ink D a y = x := by
  induction a using Multiset.strongInductionOn with
  | _ a ih =>
    by_cases hn : none ∈ a
    · obtain ⟨a', rfl⟩ := peel_mem hn
      rw [Multiset.card_add, Multiset.card_singleton] at ha ⊢
      obtain ⟨z, zm, zs, ze⟩ := ih a'
        (by rw [add_comm, Multiset.singleton_add]; exact Multiset.lt_cons_self ..) (by omega)
      rw [show n - a'.card = n - (a'.card + 1) + 1 by omega] at zm
      obtain ⟨w, wm, rfl⟩ := shelf_lift zm
      obtain ⟨y, ym, e, hy, vanish⟩ := h.clear_rows (by omega) wm ha zs.cool
      refine ⟨y, ym, ⟨by rwa [Multiset.card_add, Multiset.card_singleton], ?_⟩, ?_⟩
      · intro b hb hne
        rw [Multiset.card_add, Multiset.card_singleton] at hb
        by_cases hp : none ∈ b
        · obtain ⟨b', rfl⟩ := peel_mem hp
          rw [Multiset.card_add, Multiset.card_singleton] at hb
          rw [h.grade.peel_p hy b' (by omega), e]
          exact zs.other (by omega) (fun he => hne (congrArg (· + {none}) he))
        · exact vanish b hb hp
      · rw [h.grade.peel_p hy a' le_rfl, e, ze]
    · obtain ⟨y, ym, ys, ye⟩ := h.root (small_corner hn ha) xm hx
      exact ⟨y, shelf_anti (Nat.sub_le _ _) ym, ys, ye⟩

lemma fire : Fire D n M := by
  intro a ha x xm hx
  obtain ⟨y, ym, ys, ye⟩ := h.climb xm hx ha.le
  exact ⟨y, (shelf_le ym).1, ys, ye⟩

end Loft

end OAI.NumberTheory.RankCircuits.XL.Iw
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Iw.Box -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)

variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
  {ι κ : Type} {D : ι → End ℤ_[p] H} {l l' : List (Option ι)} {f g : End ℤ_[p] H}
  {M N E : Submodule ℤ_[p] H} {x y : H} {m n d : ℕ}

section

variable {R : Type} [Semiring R] [Fintype κ]

lemma prod_sum_ofFn (t : Fin n → κ → R) :
    (List.ofFn (fun i => ∑ k, t i k)).prod =
      ∑ a : Fin n → κ, (List.ofFn (fun i => t i (a i))).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => κ)).sum_comp
      (fun a => (List.ofFn (fun i => t i (a i))).prod), Fintype.sum_prod_type]
    simp only [List.ofFn_succ, List.prod_cons, Fin.consEquiv_apply, Fin.cons_zero,
      Fin.cons_succ]
    rw [ih (fun i => t i.succ), Finset.sum_mul]
    simp only [Finset.mul_sum]

lemma prod_sum_ordered [Fintype ι] [DecidableEq ι] (t : ι → κ → R)
    (s : List ι) (hn : s.Nodup) (hs : ∀ i, i ∈ s) :
    (s.map (fun i => ∑ k, t i k)).prod =
      ∑ a : ι → κ, (s.map (fun i => t i (a i))).prod := by
  let e := Equiv.ofBijective s.get
    ⟨fun _ _ h => hn.get_inj_iff.mp h, fun i => List.mem_iff_get.mp (hs i)⟩
  have he (f : ι → R) : s.map f = List.ofFn (fun i => f (e i)) := by
    have : List.ofFn e = s := List.ofFn_get s
    exact (congrArg (List.map f) this.symm).trans (List.map_ofFn ..)
  simp only [he]
  rw [prod_sum_ofFn (fun i => t (e i))]
  symm
  exact (e.symm.arrowCongr (Equiv.refl κ)).sum_comp
    (fun a => (List.ofFn (fun i => t (e i) (a i))).prod)

end


def stretch (s : List ι) (k : ℕ) : List (Option ι) :=
  s.flatMap fun i => List.replicate k (some i)

lemma stretch_count [BEq (Option ι)] [LawfulBEq (Option ι)] (s : List ι) (k) (a) :
    (stretch s k).count a = (s.map some).count a * k := by
  induction s with
  | nil => simp [stretch]
  | cons i s ih =>
    rw [stretch, List.flatMap_cons, ← stretch, List.count_append, ih,
      List.map_cons, List.count_cons, List.count_replicate]
    by_cases h : some i = a
    · subst a; simp [add_mul, add_comm]
    · simp [h]

def wash (D : ι → End ℤ_[p] H) (n : ℕ) (s : List ι) : End ℤ_[p] H :=
  (s.map fun i => ∑ k : Fin (p.val ^ n), (D i + 1) ^ k.val).prod

lemma wash_stretch (hx : p.val • x = 0) (n) (s) :
    wash D n s x = word D (stretch s (p.val ^ n - 1)) x := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    rw [stretch, List.flatMap_cons, ← stretch, word_append, word_replicate, letter_some,
      End.mul_apply, ← ih, wash, List.map_cons, List.prod_cons, ← wash, End.mul_apply,
      LinearMap.sum_apply]
    rw [Fin.sum_univ_eq_sum_range (f := fun k => ((D i + 1) ^ k) (wash D n s x))]
    exact addone_sum_prime (by rw [← map_nsmul, hx, map_zero]) (D i) n

end OAI.NumberTheory.RankCircuits.XL.Iw
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Iw.Turns -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)
open Auto

variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
  {ι κ : Type} {D : ι → End ℤ_[p] H} {l l' : List (Option ι)} {f g : End ℤ_[p] H}
  {M N E : Submodule ℤ_[p] H} {x y : H} {m n d : ℕ}
  {W : Kq p →* End ℤ_[p] H} {J : ι → End ℤ_[p] H}

lemma tangent_mul {u v : Kq p} (hu : u ∈ ball p m) (hv : v ∈ ball p n) (i) :
    (p.val : ℤ_[p]) ^ (m+n) ∣ entries (u*v) i - (entries u i + entries v i - entries 1 i) := by
  rw [pow_add]
  rw [iball_iff_dvd] at hu hv
  have h (i j k l) :=
    dvd_add (mul_dvd_mul (hu i) (hv j)) (mul_dvd_mul (hu k) (hv l))
  fin_cases i
  · convert h 0 0 1 2 using 1; simp [entries]; ring
  · convert h 0 1 1 3 using 1; simp [entries]; ring
  · convert h 2 0 3 2 using 1; simp [entries]; ring
  · convert h 2 1 3 3 using 1; simp [entries]; ring

lemma ball_swap {u v : Kq p} (hu : u ∈ ball p m) (hv : v ∈ ball p n) :
    (v*u)⁻¹ * (u*v) ∈ ball p (m+n) := by
  rw [irel_iff_dvd]
  intro i
  have b := tangent_mul hv hu i
  rw [Nat.add_comm n m, add_comm (entries v i)] at b
  simpa only [sub_sub_sub_cancel_right] using dvd_sub b (tangent_mul hu hv i)

lemma piece_add_one (W : Kq p →* End ℤ_[p] H) (i) :
    kPieces W i + 1 = W (gen p i) := sub_add_cancel ..

lemma Spin.period (s : Spin W) (hp : 3 ≤ p.val) :
    Period (kPieces W) n x ↔ FixedBall W (n+2) x := by
  simp [Period, s.fixed_iff hp, piece_add_one]

lemma Spin.cadence (s : Spin W) (hp : 3 ≤ p.val) : Cadence (kPieces W) := by
  intro n x hx i j
  rw [piece_add_one, ← map_pow]
  simp only [kPieces, LinearMap.sub_apply, End.one_apply, map_sub, sub_left_inj]
  rw [← End.mul_apply, ← End.mul_apply, ← map_mul, ← map_mul]
  exact ((s.period hp).mp hx).eq_of
    (ball_anti p (by omega) (ball_swap (gen_pow_mem p hp n i) (gen_mem p j)))

lemma Spin.cool (s : Spin W) (hp : 3 ≤ p.val) (x : H) : ∃ d, Cool (kPieces W) d x := by
  obtain ⟨m, hm⟩ := s.torsion x
  obtain ⟨n, hn⟩ := s.smooth x
  obtain ⟨d, hd⟩ := (s.cadence hp).bound m n
  exact ⟨d, hd x ⟨hm, (s.period hp).mpr (hn.mono (by omega))⟩⟩

lemma period_gust :
    Period (gust W J) n x ↔
      Period (kPieces W) n x ∧ (∀ i, (J i ^ (p.val ^ n)) x = x) := by
  simp [Period]

lemma Diamonds.central (h : Diamonds W J) (i j) :
    Commute (gust W J (.inr i)) (gust W J j) :=
  (h.commutes i j).sub_left (Commute.one_left _)

lemma commute_value (c : Commute f g) (x : H) : f (g x) = g (f x) := by
  rw [← End.mul_apply, c.eq]
  rfl

lemma Diamonds.split (h : Diamonds W J) (i j) :
    Commute (gust W J i) (gust W J j) ∨ (∃ a b, i = .inl a ∧ j = .inl b) := by
  cases i with
  | inr i => exact .inl (h.central i j)
  | inl i =>
    cases j with
    | inr j => exact .inl (h.central j _).symm
    | inl j => exact .inr ⟨i, j, rfl, rfl⟩

lemma Diamonds.cadence (h : Diamonds W J) (s : Spin W) (hp : 3 ≤ p.val) :
    Cadence (gust W J) := by
  intro n x hx i j
  obtain c | ⟨a, b, rfl, rfl⟩ := h.split i j
  · exact commute_value ((c.add_left (Commute.one_left _)).pow_left _) x
  · exact s.cadence hp (period_gust.mp hx).1 a b

end OAI.NumberTheory.RankCircuits.XL.Iw
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Iw.Tilt -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)
open Auto

variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
  {ι κ : Type} {D : ι → End ℤ_[p] H} {l l' : List (Option ι)} {f g : End ℤ_[p] H}
  {M N E : Submodule ℤ_[p] H} {x y : H} {m n d : ℕ}
  {W : Kq p →* End ℤ_[p] H} {J : ι → End ℤ_[p] H}


def Tilt (D : ι → End ℤ_[p] H) (m : ℕ) (f : End ℤ_[p] H) : Prop :=
  ∀ ⦃d x⦄, Cool D d x → Cool D (d-m) (f x - x)

lemma Tilt.apply (hf : Tilt D m f) (hx : Cool D d x) : Cool D d (f x) := by
  simpa using ((hf hx).mono (Nat.sub_le _ _)).add hx

lemma Tilt.mul (hf : Tilt D m f) (hg : Tilt D m g) : Tilt D m (f * g) :=
  fun _ _ hx => (hf (hg.apply hx)).trans (hg hx)

lemma Tilt.pow (hf : Tilt D m f) (n : ℕ) : Tilt D m (f ^ n) := by
  induction n with
  | zero =>
    intro d x _
    simp [End.one_apply]
  | succ n ih => rw [pow_succ]; exact ih.mul hf

lemma tilt_pow (i) {k : ℕ} (hk : p.val ^ n ∣ k) : Tilt D (n+1) ((D i + 1) ^ k) := by
  obtain ⟨m, rfl⟩ := hk
  rw [pow_mul]
  exact Tilt.pow (fun _ _ hx => hx.shift_pow i n) m

lemma Spin.tilt (s : Spin W) (hp : 3 ≤ p.val) (letters : ∀ i, ∃ j, kPieces W i = D j)
    {u} (hu : u ∈ ball p (n+2)) : Tilt D (n+1) (W u) := by
  intro d x hx
  obtain ⟨v, hv, e⟩ := s.extract hp x hu
  have h (i) : Tilt D (n+1) (W (gen p i ^ v i)) := by
    obtain ⟨j, hj⟩ := letters i
    rw [map_pow, ← piece_add_one, hj]
    exact tilt_pow j (hv i)
  rw [e, genpow, map_mul, map_mul]
  exact ((h 0).mul (h 1)).mul (h 2) hx

lemma Spin.swap (s : Spin W) (hp : 3 ≤ p.val) (letters : ∀ i, ∃ j, kPieces W i = D j)
    (hx : Cool D d x) (i j) :
    Cool D (d-3)
      (kPieces W i (kPieces W j x) - kPieces W j (kPieces W i x)) := by
  have h := (s.tilt hp letters (n := 0) (Subgroup.mul_mem _ (gen_mem p j) (gen_mem p i))).apply
    (s.tilt hp letters (n := 2) (ball_swap (gen_mem p i) (gen_mem p j)) hx)
  rw [map_sub, ← End.mul_apply, ← map_mul, mul_inv_cancel_left, map_mul, map_mul] at h
  convert h using 1
  simp only [kPieces, LinearMap.sub_apply, End.one_apply, map_sub, End.mul_apply]; abel

lemma Spin.grade (s : Spin W) (hp : 3 ≤ p.val) : Grade (kPieces W) :=
  fun _ _ hx i j => s.swap hp (fun k => ⟨k, rfl⟩) hx i j

lemma Diamonds.grade (h : Diamonds W J) (s : Spin W) (hp : 3 ≤ p.val) :
    Grade (gust W J) := by
  intro d x hx i j
  obtain c | ⟨a, b, rfl, rfl⟩ := h.split i j
  · rw [commute_value c x, sub_self]; exact cool_zero _ _
  · exact s.swap hp (fun k => ⟨.inl k, rfl⟩) hx a b

end OAI.NumberTheory.RankCircuits.XL.Iw
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Iw.Breeze -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)
open Auto

variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
  {ι κ : Type} {D : ι → End ℤ_[p] H} {l l' : List (Option ι)} {f g : End ℤ_[p] H}
  {M N E : Submodule ℤ_[p] H} {x y : H} {m n d : ℕ}
  {W : Kq p →* End ℤ_[p] H} {J : ι → End ℤ_[p] H}

variable {u : List ι}

def tack (u : List ι) : List (Fin 3 ⊕ ι) :=
  .inl 0 :: .inl 1 :: .inl 2 :: u.map .inr

lemma tack_nodup (hu : u.Nodup) : (tack u).Nodup := by
  have : (u.map (Sum.inr : ι → Fin 3 ⊕ ι)).Nodup := hu.map (fun _ _ h => Sum.inr.inj h)
  simp [tack, this]

lemma mem_tack (hu : ∀ i, i ∈ u) (i) : i ∈ tack u := by
  cases i with
  | inl i => fin_cases i <;> simp [tack]
  | inr i => simp [tack, hu]

variable [Fintype ι]

lemma stretch_corner (p : Primes) (nd : u.Nodup) (hu : ∀ i, i ∈ u) (n) :
    (stretch u (p.val ^ n - 1) : Multiset (Option ι)) = corner p ι n := by
  classical
  let : BEq (Option ι) := instBEqOfDecidableEq
  apply Multiset.ext'
  intro i
  rw [corner, count_pack, Multiset.coe_count, stretch_count,
    (nd.map (fun _ _ h => Option.some.inj h)).count]
  cases i <;> simp [hu]

variable [DecidableEq ι]

lemma wash_norm (nd : u.Nodup) (hu : ∀ i, i ∈ u) :
    wash (gust W J) n (tack u) = orderedNorm W J (p.val ^ n) u := by
  rw [wash, prod_sum_ordered _ _ (tack_nodup nd) (mem_tack hu), orderedNorm]
  apply Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ _)
  intro a
  simp [tack, genpow, jprod, piece_add_one, Function.comp_def, mul_assoc]

lemma Sail.loft (sa : Sail W J n M) (hp : 3 ≤ p.val) (s : Spin W) (h : Diamonds W J)
    (holds : Holds (gust W J) M) :
    Loft (gust W J) n M where
  grade := h.grade s hp
  cadence := h.cadence s hp
  holds := holds
  reach x xm hx := by
    obtain ⟨xw, xj⟩ := gust_one.mp hx
    obtain ⟨xp, xb⟩ := (s.one hp).mp xw
    obtain ⟨v, vm, vp, vb, vj, u, nd, hu, e⟩ := sa x xm xp xb xj
    have hy : p.val ^ n • v ∈ shelf (gust W J) n M n :=
      mem_shelf.mpr ⟨v, ⟨vm, vp, period_gust.mpr ⟨(s.period hp).mpr vb, vj⟩⟩, rfl⟩
    refine ⟨_, hy, _, stretch_corner p (tack_nodup nd) (mem_tack hu) n, ?_⟩
    rw [← wash_stretch (shelf_top hy), wash_norm nd hu, map_nsmul, e]

end OAI.NumberTheory.RankCircuits.XL.Iw
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Iw.Dice -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)

variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
  {ι κ : Type} {D : ι → End ℤ_[p] H} {l l' : List (Option ι)} {f g : End ℤ_[p] H}
  {M N E : Submodule ℤ_[p] H} {x y : H} {m n d : ℕ}

lemma digit_inj (hx : x ≠ 0) : Function.Injective (fun i : Fin p.val => i.val • x) := by
  have h (i j : Fin p.val) (hlt : i < j) (e : i.val • x = j.val • x) : False := by
    have u := (Auto.padic_isUnit_natCast p (j.val - i.val)).mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    apply hx
    apply u.smul_eq_zero.mp
    rw [Nat.cast_sub hlt.le, sub_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, e,
      sub_self]
  intro i j e
  rcases lt_trichotomy i j with hlt|he|hgt
  · exact (h i j hlt e).elim
  · exact he
  · exact (h j i hgt e.symm).elim

lemma dice [Fintype ι] [LinearOrder κ] (w : ι → κ) (t : ι → End ℤ_[p] H)
    (hyp : ∀ i, ∃ x ∈ M, t i x ≠ 0 ∧ (∀ j, w i ≤ w j → i ≠ j → t j x = 0)) :
    ∃ s : Finset H, s.card = p.val ^ Fintype.card ι ∧ (∀ x ∈ s, x ∈ M) := by
  classical
  choose x xm hx vanish using hyp
  let f (a : ι → Fin p.val) := ∑ i, (a i).val • x i
  have inject : Function.Injective f := by
    intro a b e
    by_contra ne
    obtain ⟨k, hk⟩ := Function.ne_iff.mp ne
    obtain ⟨j, hj, max⟩ := (Finset.univ.filter (fun i => a i ≠ b i)).exists_max_image w
      ⟨k, by simpa using hk⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj max
    have he := congrArg (t j) e
    simp only [f, map_sum, map_nsmul] at he
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem j
      (Finset.mem_univ _), sub_eq_zero] at he
    · exact hj (digit_inj (p := p) (hx j) he)
    · intro i _ hij
      by_cases hi : a i = b i
      · rw [hi, sub_self]
      · rw [vanish i j (max i hi) hij, smul_zero, smul_zero, sub_self]
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ inject, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin]
  · intro y hy
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hy
    exact M.sum_mem fun i _ => M.nsmul_mem (xm i) _

end OAI.NumberTheory.RankCircuits.XL.Iw
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Iw.Flare -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)

variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
  {ι κ : Type} {D : ι → End ℤ_[p] H} {l l' : List (Option ι)} {f g : End ℤ_[p] H}
  {M N E : Submodule ℤ_[p] H} {x y : H} {m n d : ℕ}

variable [Fintype ι] [DecidableEq ι]


def beacon (a : Multiset ι) : Lex (Fin (Fintype.card ι + 1) → ℕ) :=
  toLex (Fin.cons a.card (fun k => a.count ((Fintype.equivFin ι).symm k)))

lemma beacon_add (a b : Multiset ι) : beacon (a+b) = beacon a + beacon b := by
  apply ofLex.injective
  funext i
  change ofLex (beacon _) i = ofLex (beacon a) i + ofLex (beacon b) i
  cases i using Fin.cases <;> simp [beacon]

lemma beacon_inj : Function.Injective (beacon (ι := ι)) := by
  intro a b e
  apply Multiset.ext'
  intro i
  simpa [beacon] using congrFun (congrArg ofLex e) ((Fintype.equivFin ι i).succ)

lemma beacon_lt {a b : Multiset ι} (h : a.card < b.card) : beacon a < beacon b := by
  exact ⟨0, fun i hi => False.elim ((Fin.zero_le i).not_gt hi), by simpa [beacon]⟩

lemma card_beacon {a b : Multiset ι} (h : beacon a ≤ beacon b) : a.card ≤ b.card :=
  le_of_not_gt fun h' => h.not_gt (beacon_lt h')

variable {a b c : Multiset (Option ι)}


lemma crest (gr : Grade D) (xm : x ∈ M) (hx : Cool D d x) (ne : f x ≠ 0) :
    ∃ a : Multiset (Option ι), a.card < d ∧
      (∃ y ∈ M, Cool D (a.card+1) y ∧ f y ≠ 0 ∧
        ∀ b, beacon a < beacon b → ink D b y = 0) ∧
      ∀ z ∈ M, Cool D d z → (∀ b, beacon a ≤ beacon b → ink D b z = 0) → f z = 0 := by
  classical
  let s := (Finset.range d).biUnion fun k => (palette_finite (ι := Option ι) k).toFinset
  have hs (a) : a ∈ s ↔ a.card < d := by simp [s]
  let P (a : Multiset (Option ι)) := ∃ y ∈ M, Cool D d y ∧ f y ≠ 0 ∧
    ∀ b : Multiset (Option ι), beacon a < beacon b → ink D b y = 0
  have peak (y) (ym : y ∈ M) (hy : Cool D d y) (yn : f y ≠ 0) :
      ∃ a ∈ s.filter P, ink D a y ≠ 0 := by
    have nz : ink D 0 y ≠ 0 := by
      rw [ink_zero, End.one_apply]
      exact fun e => yn (by rw [e, map_zero])
    have mem (a) (ha : ink D a y ≠ 0) : a ∈ s.filter (fun b => ink D b y ≠ 0) :=
      Finset.mem_filter.mpr ⟨(hs a).mpr (lt_of_not_ge fun h => ha (hy.blank a h)), ha⟩
    obtain ⟨a, ha, top⟩ := (s.filter (fun b => ink D b y ≠ 0)).exists_max_image beacon
      ⟨0, mem 0 nz⟩
    obtain ⟨ha, nz⟩ := Finset.mem_filter.mp ha
    refine ⟨a, Finset.mem_filter.mpr ⟨ha, y, ym, hy, yn, ?_⟩, nz⟩
    intro b hb
    by_contra bn
    exact hb.not_ge (top b (mem b bn))
  obtain ⟨_, w, -⟩ := peak x xm hx ne
  obtain ⟨a, ha, low⟩ := (s.filter P).exists_min_image beacon ⟨_, w⟩
  obtain ⟨ha, y, ym, hy, yn, ht⟩ := Finset.mem_filter.mp ha
  refine ⟨a, (hs _).mp ha, ⟨y, ym, ?_, yn, ht⟩, ?_⟩
  · exact gr.descend ⟨d, hy⟩ (fun b hb _ => ht b (beacon_lt hb))
  · intro z zm hz vanish
    by_contra zn
    obtain ⟨b, hb, nz⟩ := peak z zm hz zn
    exact nz (vanish b (low b hb))

lemma Spark.high (hx : Spark D a x) (h : beacon a < beacon b) : ink D b x = 0 := by
  rcases (card_beacon h.le).eq_or_lt with e|e
  · exact hx.other e.symm (by rintro rfl; exact lt_irrefl _ h)
  · exact hx.cool.blank b e


lemma Fire.flash (fire : Fire D n M) (gr : Grade D) (holds : Holds D M)
    (cf : ∀ i, Commute f (D i))
    (xm : x ∈ M) (hx : Cool D d x) (ne : f x ≠ 0)
    (b : Multiset (Option ι)) (hb : d + b.card ≤ n) :
    ∃ y ∈ M, Cool D (d+b.card) y ∧ ink D b (f y) ≠ 0 ∧
      ∀ c, beacon b < beacon c → ink D c (f y) = 0 := by
  obtain ⟨a, ad, ⟨z, zm, hz, zn, ztop⟩, low⟩ := crest gr xm hx ne
  obtain ⟨y, ym, hy, e⟩ := fire (a+b) (by rw [Multiset.card_add]; omega)
    (ink D a z) (holds.tint zm a) ((hz.tint a).mono (by omega))
  have yc := hy.cool
  rw [Multiset.card_add] at yc
  refine ⟨y, ym, yc.mono (by omega), ?_, ?_⟩
  · have kill : f (z - ink D b y) = 0 := by
      apply low _ (M.sub_mem zm (holds.tint ym b)) ((hz.mono ad).sub ((yc.tint b).mono (by omega)))
      intro j hj
      rw [map_sub, gr.fuse yc j b (by have := card_beacon hj; omega), sub_eq_zero]
      rcases hj.eq_or_lt with he|hlt
      · rw [← beacon_inj he, e]
      rw [ztop j hlt]
      exact (hy.high (by rw [beacon_add, beacon_add]; exact add_lt_add_of_lt_of_le hlt le_rfl)).symm
    rw [map_sub, sub_eq_zero] at kill
    rwa [commutes_ink cf, ← kill]
  · intro c hc
    rw [commutes_ink cf]
    have bc := card_beacon hc.le
    apply low _ (holds.tint ym c) ((yc.tint c).mono (by omega))
    intro j hj
    rw [gr.fuse yc j c (by have := card_beacon hj; omega)]
    exact hy.high (by rw [beacon_add, beacon_add]; exact add_lt_add_of_le_of_lt hj hc)

lemma Fire.flare (fire : Fire D n M) (gr : Grade D) (holds : Holds D M)
    (cf : ∀ i, Commute f (D i))
    (xm : x ∈ M) (hx : Cool D d x) (ne : f x ≠ 0)
    (t r : ℕ) (hr : Fintype.card (Option ι) = r) (budget : d + r*t ≤ n) :
    ∃ s : Finset H, p.val ^ (t ^ r) ≤ s.card ∧
      ∀ y ∈ s, ∃ z ∈ M, Cool D (d+r*t) z ∧ f z = y := by
  let B := (M ⊓ chill D (d+r*t)).map f
  let j (i : Option ι → Fin t) := pack (fun k => (i k).val)
  obtain ⟨s, hs, mem⟩ := dice (M := B) (fun i => beacon (j i)) (fun i => ink D (j i)) (by
    intro i
    have size : (j i).card ≤ r*t := by
      unfold j
      rw [card_pack]
      calc
        _ ≤ ∑ _k : Option ι, t := Finset.sum_le_sum fun k _ => (i k).isLt.le
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, hr, smul_eq_mul]
    obtain ⟨y, ym, hy, yn, yt⟩ := fire.flash gr holds cf xm hx ne (j i) (by omega)
    refine ⟨f y, ⟨y, ⟨ym, hy.mono (by omega)⟩, rfl⟩, yn, fun k hk hne => yt _ (hk.lt_of_ne ?_)⟩
    intro e
    exact hne (funext fun a => Fin.ext (congrFun (pack_injective (beacon_inj e)) a)))
  rw [Fintype.card_fun, Fintype.card_fin, hr] at hs
  refine ⟨s, hs.ge, fun y hy => ?_⟩
  obtain ⟨z, ⟨zm, hz⟩, rfl⟩ := mem y hy
  exact ⟨z, zm, hz, rfl⟩

end OAI.NumberTheory.RankCircuits.XL.Iw
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Iw.Thin -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)
open Auto

variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
  {ι κ : Type} {D : ι → End ℤ_[p] H} {l l' : List (Option ι)} {f g : End ℤ_[p] H}
  {M N E : Submodule ℤ_[p] H} {x y : H} {m n d : ℕ}
  {W : Kq p →* End ℤ_[p] H} {J : ι → End ℤ_[p] H}


structure Thin (D : ι → End ℤ_[p] H) (E : Submodule ℤ_[p] H) (t : ℕ) : Prop where
  grade : Grade D
  depth : ∀ x, ∃ d, Cool D d x
  holds : Holds D E
  tor : ∀ x ∈ E, p.val • x = 0
  finite : ∀ d, {x | x ∈ E ∧ Cool D d x}.Finite
  small : ∀ s : Finset H, (∀ x ∈ s, x ∈ E ∧ Cool D (2*t) x) → s.card < p.val ^ (t*t)

lemma crosses (p : Primes) (hp : 3 ≤ p.val) (C : ℕ) :
    ∃ m : ℕ, C * p.val * (m+2)^C < p.val ^ m := by
  let j := 2*C + 2
  let k := j + j
  let m := p.val ^ k
  have hm : 0 < m := pow_pos p.property.pos _
  have inc : m + 2 ≤ p.val ^ (k+1) := by
    rw [pow_succ]
    change m + 2 ≤ m * _
    exact le_trans (show m+2 ≤ m*3 by omega) (Nat.mul_le_mul_left _ hp)
  have cost : C+1 + (k+1)*C ≤ m := calc
    _ ≤ j*j := by dsimp [k, j]; nlinarith
    _ ≤ m := by
      rw [show m = p.val ^ j * p.val ^ j from pow_add ..]
      exact Nat.mul_le_mul (p_large _ _).le (p_large _ _).le
  refine ⟨m, ?_⟩
  have cp : C * p.val < p.val ^ (C+1) := by
    rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_right (p_large p _) p.property.pos
  calc
    _ < p.val ^ (C+1) * (m+2)^C := Nat.mul_lt_mul_of_pos_right cp (by positivity)
    _ ≤ p.val ^ (C+1) * (p.val ^ (k+1))^C := by gcongr
    _ ≤ _ := by rw [← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right p.property.pos cost

lemma Spin.thin (s : Spin W) (hp : 3 ≤ p.val) (holds : Holds (kPieces W) E)
    (tor : ∀ x ∈ E, p.val • x = 0) (C : ℕ)
    (bound : ∀ (m : ℕ) (u : Finset H), (∀ x ∈ u, x ∈ E ∧ FixedBall W (m+2) x) →
      u.card ≤ p.val ^ (C * p.val ^ m * (m+1)^C)) :
    ∃ t, Thin (kPieces W) E t := by
  have bd (m d : ℕ) (hd : d ≤ p.val ^ m) (u : Finset H)
      (hu : ∀ x ∈ u, x ∈ E ∧ Cool (kPieces W) d x) :
      u.card ≤ p.val ^ (C * p.val ^ m * (m+1)^C) := by
    apply bound
    intro x hx
    obtain ⟨xe, xc⟩ := hu x hx
    exact ⟨xe, (s.period hp).mp (xc.period_of (tor x xe) hd)⟩
  obtain ⟨m, hm⟩ := crosses p hp C
  refine ⟨p.val ^ m, s.grade hp, s.cool hp, holds, tor, ?_, ?_⟩
  · intro d
    by_contra hi
    obtain ⟨u, sub, card⟩ :=
      Set.Infinite.exists_subset_card_eq hi (p.val ^ (C * p.val ^ d * (d+1)^C) + 1)
    have h := bd d d (p_large _ _).le u (fun _ hx => sub hx)
    rw [card] at h
    exact Nat.not_succ_le_self _ h
  · intro u hu
    have hd : 2*p.val ^ m ≤ p.val ^ (m+1) := by
      rw [pow_succ']; exact Nat.mul_le_mul_right _ p.property.two_le
    refine (bd (m+1) _ hd u hu).trans_lt (Nat.pow_lt_pow_right p.property.one_lt ?_)
    rw [show C * p.val ^ (m+1) * (m+1+1)^C =
        (C * p.val * (m+2)^C) * p.val ^ m by rw [pow_succ]; ring]
    exact Nat.mul_lt_mul_of_pos_right hm (pow_pos p.property.pos _)

end OAI.NumberTheory.RankCircuits.XL.Iw
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Iw.Strings -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)

variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
  {ι κ : Type} {D : ι → End ℤ_[p] H} {l l' : List (Option ι)} {f g : End ℤ_[p] H}
  {M N E : Submodule ℤ_[p] H} {x y : H} {m n d : ℕ}


def stud (i : ι) (k : ℕ) : Multiset (Option ι) := Multiset.replicate k (some i)

def knot (i j : ι) (d k : ℕ) : Multiset (Option ι) := stud i k + stud j (d-k)

@[simp] lemma stud_card (i : ι) (k) : (stud i k).card = k := by simp [stud]

lemma stud_add (i : ι) (k u) : stud i (k+u) = stud i k + stud i u :=
  Multiset.replicate_add ..

lemma knot_card (i j : ι) {k} (hk : k ≤ d) : (knot i j d k).card = d := by
  simp [knot, Nat.add_sub_of_le hk]

namespace Thin

variable {t : ℕ} (h : Thin D E t)

include h


lemma crop (i j : ι) (xe : x ∈ E) (xc : Cool D (d+1) x)
    {r} (fits : n+r ≤ d) :
    ∃ y ∈ E, Cool D (n+1) y ∧
      ∀ k ≤ n, ink D (knot i j n k) y = ink D (knot i j d (k+r)) x := by
  have card := knot_card i j (show r ≤ d-n by omega)
  refine ⟨_, h.holds.tint xe (knot i j (d-n) r),
    (xc.tint _).mono (by rw [card]; omega), ?_⟩
  intro k hk
  have e : knot i j n k + knot i j (d-n) r = knot i j d (k+r) := by
    unfold knot
    rw [show d-(k+r) = (n-k) + (d-n-r) by omega, stud_add, stud_add]
    ac_rfl
  rw [h.grade.fuse xc _ _ (by rw [card, knot_card i j hk]; omega), e]

lemma rule (i j : ι) :
    ∃ n < 2*t, ∃ k ≤ n,
      ∀ x ∈ E, Cool D (n+1) x →
      (∀ r < k, ink D (knot i j n r) x = 0) → ink D (knot i j n k) x = 0 := by
  by_contra! bad
  let w (q : Fin t × Fin t) := toLex (q.1.val, t - q.2.val)
  let u (q : Fin t × Fin t) := ink D (knot i j (t+q.1.val) q.2.val)
  obtain ⟨s, card, mem⟩ := dice (M := E ⊓ chill D (2*t)) w u (by
    rintro ⟨a,b⟩
    obtain ⟨x, xe, xc, vanish, ne⟩ := bad (t+a.val) (by omega) b.val (by omega)
    refine ⟨x, ⟨xe, xc.mono (by omega)⟩, ne, ?_⟩
    rintro ⟨a', b'⟩ hw hne
    have : a.val < a'.val ∨ a.val = a'.val ∧ t - b.val ≤ t - b'.val :=
      Prod.Lex.toLex_le_toLex.mp hw
    change ink D (knot i j (t+a'.val) b'.val) x = 0
    obtain gt | ⟨e, hb⟩ := this
    · apply xc.blank
      rw [knot_card i j (by omega)]
      omega
    · obtain rfl := Fin.ext e
      have : b ≠ b' := by rintro rfl; exact hne rfl
      exact vanish _ (by omega))
  simpa [card] using h.small s mem

lemma determined (i j : ι)
    (xe : x ∈ E) (xc : Cool D (d+1) x) (ye : y ∈ E) (yc : Cool D (m+1) y)
    (start : ∀ q < 2*t, ink D (knot i j d q) x = ink D (knot i j m q) y)
    (r) (hd : r + 2*t ≤ d) (hm : r + 2*t ≤ m) :
    ink D (knot i j d r) x = ink D (knot i j m r) y := by
  obtain ⟨n, hn, k, hk, f⟩ := h.rule i j
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases hr : r < 2*t
    · exact start r hr
    obtain ⟨v, ve, vc, hv⟩ := h.crop i j xe xc (show n+(r-k) ≤ d by omega)
    obtain ⟨w, we, wc, hw⟩ := h.crop i j ye yc (show n+(r-k) ≤ m by omega)
    have z := f (v-w) (E.sub_mem ve we) (vc.sub wc) (by
      intro q hq
      rw [map_sub, hv q (by omega), hw q (by omega), sub_eq_zero]
      exact ih _ (by omega) (by omega) (by omega))
    rwa [map_sub, hv k hk, hw k hk, Nat.add_sub_of_le (show k ≤ r by omega), sub_eq_zero] at z

omit h in
lemma echo [Finite κ] (f : ℕ → κ) (m : ℕ) :
    ∃ r k, r+m < k ∧ f r = f (r+k) := by
  obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber f
  rw [Set.infinite_coe_iff] at hc
  obtain ⟨r, hr⟩ := hc.nonempty
  obtain ⟨s, hs, gt⟩ := hc.exists_gt (r+r+m)
  refine ⟨r, s-r, by omega, ?_⟩
  rw [Nat.add_sub_of_le (show r ≤ s by omega)]
  exact (show f r = c from hr).trans (show f s = c from hs).symm

lemma repeat_at [Finite ι] :
    ∃ r k, r+2*t < k ∧ ∀ i j d, r+k+2*t ≤ d → ∀ x ∈ E, Cool D (d+1) x →
      ink D (knot i j d r) x = ink D (knot i j d (r+k)) x := by
  let A : Set H := {x | x ∈ E ∧ Cool D 1 x}
  have : Finite A := Set.finite_coe_iff.mpr (h.finite 1)
  let hue (r : ℕ) (i j : ι) (a : Fin (2*t) → A) (b : A) :=
    ∃ d, r+2*t ≤ d ∧ ∃ x ∈ E, Cool D (d+1) x ∧
      (∀ q : Fin (2*t), ink D (knot i j d q.val) x = (a q).val) ∧
      ink D (knot i j d r) x = b.val
  obtain ⟨r, k, hk, e⟩ := echo hue (2*t)
  refine ⟨r, k, hk, ?_⟩
  intro i j d hd x xe xc
  let bead (q) (hq : q ≤ d) : A :=
    ⟨ink D (knot i j d q) x, h.holds.tint xe _,
      (xc.tint _).mono (by rw [knot_card i j hq]; omega)⟩
  have test : hue r i j (fun q => bead q.val (by omega)) (bead r (by omega)) :=
    ⟨d, by omega, x, xe, xc, fun _ => rfl, rfl⟩
  rw [e] at test
  obtain ⟨n, hn, y, ye, yc, start, he⟩ := test
  exact he.symm.trans (h.determined i j ye yc xe xc (fun q hq => start ⟨q,hq⟩) _ hn hd)

end Thin


def Locked (D : ι → End ℤ_[p] H) (E : Submodule ℤ_[p] H) (k : ℕ) : Prop :=
  ∀ x ∈ E, Cool D (3*k+1) x → ∀ i j,
    ink D (stud i k + stud i k + stud j k) x =
      ink D (stud i k + stud j k + stud j k) x

lemma Thin.lock [Finite ι] {t : ℕ} (h : Thin D E t) :
    ∃ k, 0 < k ∧ Locked D E k := by
  obtain ⟨r, k, hk, e⟩ := h.repeat_at
  refine ⟨k, by omega, ?_⟩
  intro x xe xc i j
  obtain ⟨y, ye, yc, hy⟩ := h.crop i j xe xc
    (show r+k+2*t + (k-r) ≤ 3*k by omega)
  have eq := e i j _ le_rfl y ye yc
  rw [hy r (by omega), hy (r+k) (by omega), show r+(k-r) = k by omega,
    show r+k+(k-r) = k+k by omega, knot, knot,
    show 3*k-k = k+k by omega, show 3*k-(k+k) = k by omega,
    stud_add, stud_add, ← add_assoc] at eq
  exact eq.symm

end OAI.NumberTheory.RankCircuits.XL.Iw
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Iw.Drum -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)

variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
  {ι κ : Type} {D : ι → End ℤ_[p] H} {l l' : List (Option ι)} {f g : End ℤ_[p] H}
  {M N E : Submodule ℤ_[p] H} {x y : H} {m n d : ℕ}


def drum {R V : Type} [AddCommMonoid R] [AddCommGroup V] (F : R → V) (a b c : R) : V :=
  F (a+a+a) + F (b+b+b) + F (c+c+c) -
  (F (a+a+b) + F (b+b+c) + F (c+c+a)) + F (a+b+c)

lemma drum_cycle {R V : Type} [AddCommMonoid R] [AddCommGroup V] (F : R → V) (a b c : R) :
    drum F a b c = drum F b c a := by
  rw [drum, drum, show a+b+c=b+c+a by ac_rfl]; abel

lemma drum_fourth {R V : Type} [AddCommMonoid R] [AddCommGroup V]
    (F : R → V) (a b c : R)
    (h₁ : F (a+a+b + a) = F (a+b+b + a))
    (h₂ : F (a+a+b + b) = F (a+b+b + b))
    (h₃ : F (a+a+c + c) = F (a+c+c + c))
    (h₄ : F (a+a+b + c) = F (a+b+b + c)) :
    drum (fun u => F (u+a)) a b c = F (a+a+a+a) := by
  rw [drum, h₁,
    show a+b+b+a = a+a+b+b by ac_rfl, h₂,
    show c+c+a+a = a+a+c+c by ac_rfl, h₃,
    show a+b+c+a = a+a+b+c by ac_rfl, h₄]
  rw [show b+b+b+a = a+b+b+b by ac_rfl,
    show c+c+c+a = a+c+c+c by ac_rfl,
    show b+b+c+a = a+b+b+c by ac_rfl]
  abel

lemma Rolls.of_word (D : ι → End ℤ_[p] H) (hl : 0 < l.length) (hn : none ∉ l) :
    Rolls D (word D l) := by
  induction l with
  | nil => simp at hl
  | cons i l ih =>
    cases i with
    | none => simp at hn
    | some i =>
      rw [word_cons, letter_some]
      by_cases h : l = []
      · rw [h, word_nil, mul_one]; exact .step i
      exact (Rolls.step i).mul (ih (List.length_pos_iff.mpr h) (by simpa using hn))

lemma rolls_drum (D : ι → End ℤ_[p] H) {k : ℕ} (hk : 0 < k) (i j l : ι) :
    Rolls D (drum (ink D) (stud i k) (stud j k) (stud l k)) := by
  have h (a b c : ι) : Rolls D (ink D (stud a k + stud b k + stud c k)) := by
    apply Rolls.of_word
    · simp; omega
    · simp [stud, Multiset.mem_replicate]
  exact .add (.sub (.add (.add (h i i i) (h j j j)) (h l l l))
    (.add (.add (h i i j) (h j j l)) (h l l i))) (h i j l)

variable {k : ℕ} {r : Multiset (Option ι)}

lemma drum_vanish (i j l : ι) (gr : Grade D) (lock : Locked D E k)
    (hx : Cool D (4*k+r.card+1) x)
    (tails : ∀ t, ink D (stud t k + r) x ∈ E)
    (z : drum (ink D) (stud i k) (stud j k) (stud l k) x = 0) :
    ink D (stud i (4*k) + r) x = 0 := by
  let s (t : ι) := stud t k
  let F (u) := ink D (u+r) x
  have fuse (a b c t) :
      ink D (s a + s b + s c) (ink D (s t + r) x) =
        F (s a + s b + s c + s t) := by
    rw [gr.fuse hx _ _ (by simp only [s, stud_card, Multiset.card_add]; omega),
      ← add_assoc]
  have rel (b t) : F (s i+s i+s b + s t) = F (s i+s b+s b + s t) := by
    rw [← fuse, ← fuse]
    exact lock _ (tails t)
      ((hx.tint _).mono (by rw [Multiset.card_add, stud_card]; omega)) i b
  rw [show 4*k = k+k+k+k by omega, stud_add, stud_add, stud_add]
  change F (s i + s i + s i + s i) = 0
  rw [← drum_fourth F (s i) (s j) (s l) (rel j i) (rel j j) (rel l l) (rel j l)]
  have fuse' (a b c) :
      ink D (s i + r) (ink D (s a + s b + s c) x) =
        F (s a + s b + s c + s i) := by
    rw [gr.fuse hx _ _ (by simp only [s, stud_card, Multiset.card_add]; omega),
/- -/ add_comm (s i + r), ← add_assoc]
  change drum (ink D) (s i) (s j) (s l) x = 0 at z
  have := congrArg (ink D (s i+r)) z
  simpa only [drum, LinearMap.add_apply, LinearMap.sub_apply, map_zero, map_add,
    map_sub, fuse'] using this

end OAI.NumberTheory.RankCircuits.XL.Iw
end
end
end

