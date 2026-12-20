import Conjectures.Cuts.Refute6af5df85eaa9a265b5dead03.Common
import Conjectures.Cuts.Refute6af5df85eaa9a265b5dead03.Valuation

noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry
namespace Paired

/-! Polynomial charts above a pencil at infinity. -/
namespace Blow

abbrev Exp := Fin 2 →₀ ℕ

def Van (n : ℕ) (p : B C) : Prop := ∀ a ∈ p.support, n ≤ a 0 + a 1

def toC (p : B ℚ) : B C := MvPolynomial.map (algebraMap ℚ C) p

def ev {M : Type} [Field M] [CharZero M] (ι : C →ₐ[ℚ] M)
    (u v : M) (P : B C) : M :=
  MvPolynomial.eval₂ ι.toRingHom ![u,v] P

def axisV : B C →ₐ[C] Polynomial C :=
  MvPolynomial.aeval ![0, Polynomial.X]

def axisU : B C →ₐ[C] Polynomial C :=
  MvPolynomial.aeval ![Polynomial.X, 0]

def direction (e : Option C) (a : Exp) : B C :=
  match e with
  | some c => (MvPolynomial.X 1 + MvPolynomial.C c) ^ a 1
  | none => MvPolynomial.X 1 ^ a 0

def transform (k : ℕ → ℕ) (e : Option C) : B C →ₗ[C] B C :=
  Finsupp.lsum C (fun a : Exp =>
    (LinearMap.ringLmapEquivSelf C C (B C)).symm
      (MvPolynomial.X 0 ^ k (a 0 + a 1) * direction e a))
    ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv C).toLinearMap

def proj (D : ℕ) (e : Option C) : B C →ₗ[C] B C := transform (D - ·) e

def lift (n : ℕ) (e : Option C) : B C →ₗ[C] B C := transform (· - n) e

def order (p : B C) : ℕ :=
  if h : p.support.Nonempty then p.support.inf' h (fun a => a 0 + a 1) else 0

structure Loc where
  P : B C
  Q : B C
  a : ℕ
  b : ℕ

def Loc.base (z : Loc) : Prop :=
  MvPolynomial.constantCoeff z.P = 0 ∧ MvPolynomial.constantCoeff z.Q = 0

def Loc.good (z : Loc) : Prop :=
  (∃ W : B C, z.Q = MvPolynomial.X 0 ^ z.a * MvPolynomial.X 1 ^ z.b * W ∧
    MvPolynomial.constantCoeff W ≠ 0) ∧
  (0 < z.a → axisV z.P ≠ 0) ∧ (0 < z.b → axisU z.P ≠ 0)

def Loc.m (z : Loc) : ℕ := min (order z.P) (z.a + z.b)

def Loc.weight (z : Loc) : ℕ :=
  z.a * (axisV z.P).natTrailingDegree + z.b * (axisU z.P).natTrailingDegree

open scoped Classical in
def step (z : Loc) (e : Option C) : Loc :=
  ⟨lift z.m e z.P, lift z.m e z.Q, z.a + z.b - z.m,
    match e with
    | none => z.a
    | some c => if c = 0 then z.b else 0⟩

inductive Path where
  | root (c : C)
  | push (w : Path) (e : Option C)

def loc (f : B ℚ) (d : ℕ) : Path → Loc
  | .root c => ⟨proj d (some c) (toC f), MvPolynomial.X 0 ^ d, d, 0⟩
  | .push w e => step (loc f d w) e

def valid (f : B ℚ) (d : ℕ) : Path → Prop
  | .root c => (loc f d (.root c)).base
  | .push w e => valid f d w ∧ (loc f d (.push w e)).base

def μ (f : B ℚ) (d : ℕ) (w : Path) : ℕ := (loc f d w).m

def conjugate (σ : C ≃ₐ[ℚ] C) : Path → Path
  | .root c => .root (σ c)
  | .push w e => .push (conjugate σ w) (e.map σ)

def condAt (D : ℕ) (n : Path → ℕ) : Path → B C →ₗ[C] B C
  | .root c => proj D (some c)
  | .push w e => (lift (n w) e).comp (condAt D n w)

def lowJets (f : B ℚ) (d : ℕ) (S : B ℚ) : Prop :=
  S.totalDegree ≤ d + 1 ∧ ∀ w, valid f d w →
    Van (μ f d w) (condAt (d+1) (μ f d) w (toC S))

def highJets (f : B ℚ) (d : ℕ) (G : B ℚ) : Prop :=
  G.totalDegree ≤ d - 3 ∧ ∀ w, valid f d w →
    Van (μ f d w - 1) (condAt (d-3) (fun z => μ f d z - 1) w (toC G))

end Blow

namespace Blow

private theorem transform_mono (k : ℕ → ℕ) (e : Option C) (a : Exp) (x : C) :
    transform k e (MvPolynomial.monomial a x) =
      MvPolynomial.C x * (MvPolynomial.X 0 ^ k (a 0 + a 1) * direction e a) := by
  rw [MvPolynomial.C_mul']
  exact MvPolynomial.sum_monomial_eq (map_zero _)

private theorem exp_sum (a : Exp) :
    a.sum (fun _ i => i) = a 0 + a 1 := by
  rw [Finsupp.sum_fintype _ _ (by simp)]
  exact Fin.sum_univ_two _

private theorem exp_bound {A : Type} [CommSemiring A] {f : B A} {a : Exp} (ha : a ∈ f.support) :
    a 0 + a 1 ≤ f.totalDegree := by
  rw [← exp_sum]
  exact MvPolynomial.le_totalDegree ha

private theorem mono_eq (a : Exp) (x : C) :
    MvPolynomial.monomial a x =
      MvPolynomial.C x * (MvPolynomial.X 0 ^ a 0 * MvPolynomial.X 1 ^ a 1) := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]

theorem proj_x (d : ℕ) (c : C) :
    proj (d+1) (some c) (toC (MvPolynomial.X 0)) = MvPolynomial.X 0 ^ d := by
  rw [toC, MvPolynomial.map_X, proj, MvPolynomial.X, transform_mono]
  simp [direction]
  rfl

private theorem support_map (σ : C ≃ₐ[ℚ] C) (P : B C) :
    (MvPolynomial.map σ.toRingEquiv.toRingHom P).support = P.support :=
  MvPolynomial.support_map_of_injective _ σ.injective

theorem van_conj (σ : C ≃ₐ[ℚ] C) (n : ℕ) (P : B C) :
    Van n (MvPolynomial.map σ.toRingEquiv.toRingHom P) ↔ Van n P := by
  simp only [Van, support_map]

private theorem transform_conj (σ : C ≃ₐ[ℚ] C) (k : ℕ → ℕ) (e : Option C) (P : B C) :
    MvPolynomial.map σ.toRingEquiv.toRingHom (transform k e P) =
      transform k (e.map σ) (MvPolynomial.map σ.toRingEquiv.toRingHom P) := by
  rw [P.as_sum]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [transform_mono, MvPolynomial.map_monomial, transform_mono]
  cases e <;> simp [direction]

theorem proj_conj (σ : C ≃ₐ[ℚ] C) (D : ℕ) (e : Option C) (P : B C) :
    MvPolynomial.map σ.toRingEquiv.toRingHom (proj D e P) =
      proj D (e.map σ) (MvPolynomial.map σ.toRingEquiv.toRingHom P) :=
  transform_conj σ _ e P

theorem lift_conj (σ : C ≃ₐ[ℚ] C) (n : ℕ) (e : Option C) (P : B C) :
    MvPolynomial.map σ.toRingEquiv.toRingHom (lift n e P) =
      lift n (e.map σ) (MvPolynomial.map σ.toRingEquiv.toRingHom P) :=
  transform_conj σ _ e P

theorem conjugate_symm (σ : C ≃ₐ[ℚ] C) (w : Path) :
    conjugate σ (conjugate σ.symm w) = w := by
  induction w with
  | root c => simp [conjugate]
  | push w e ih => cases e <;> simp [conjugate, ih]

private def Loc.mapCoeffs (σ : C ≃ₐ[ℚ] C) (z : Loc) : Loc :=
  ⟨MvPolynomial.map σ.toRingEquiv.toRingHom z.P,
   MvPolynomial.map σ.toRingEquiv.toRingHom z.Q, z.a, z.b⟩

private theorem conj_m (σ : C ≃ₐ[ℚ] C) (z : Loc) :
    (z.mapCoeffs σ).m = z.m := by
  simp only [Loc.m, Loc.mapCoeffs, order, support_map]

private theorem conj_step (σ : C ≃ₐ[ℚ] C) (z : Loc) (e : Option C) :
    step (z.mapCoeffs σ) (e.map σ) = (step z e).mapCoeffs σ := by
  simp only [step, conj_m]
  simp only [Loc.mapCoeffs, lift_conj]
  cases e with
  | none => rfl
  | some c =>
    by_cases hc : c = 0
    · subst c
      simp
    · have hσ : σ c ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hc
      simp only [Option.map_some, ite_eq_right hσ, ite_eq_right hc]

private theorem conj_loc (σ : C ≃ₐ[ℚ] C) (f : B ℚ) (d : ℕ) (w : Path) :
    loc f d (conjugate σ w) = (loc f d w).mapCoeffs σ := by
  induction w with
  | root c =>
    have hmap : MvPolynomial.map σ.toRingEquiv.toRingHom (toC f) = toC f := by
      rw [toC, MvPolynomial.map_map]
      have h : σ.toRingEquiv.toRingHom.comp (algebraMap ℚ C) = algebraMap ℚ C :=
        RingHom.ext fun q => σ.commutes q
      rw [h]
    simp only [conjugate, loc, Loc.mapCoeffs, proj_conj, hmap, Option.map_some, map_pow,
      MvPolynomial.map_X]
  | push w e ih =>
    rw [conjugate, loc, ih, conj_step, loc]

theorem valid_conj (σ : C ≃ₐ[ℚ] C) (f : B ℚ) (d : ℕ) (w : Path) :
    valid f d (conjugate σ w) ↔ valid f d w := by
  have hb (v : Path) : (loc f d (conjugate σ v)).base ↔ (loc f d v).base := by
    rw [conj_loc]
    simp [Loc.base, Loc.mapCoeffs, MvPolynomial.constantCoeff_map]
  induction w with
  | root c => exact hb (.root c)
  | push w e ih =>
    change valid f d (conjugate σ w) ∧ (loc f d (conjugate σ (.push w e))).base ↔ _
    exact and_congr ih (hb (.push w e))

theorem μ_conj (σ : C ≃ₐ[ℚ] C) (f : B ℚ) (d : ℕ) (w : Path) :
    μ f d (conjugate σ w) = μ f d w := by
  rw [μ, conj_loc, conj_m, μ]

section
variable {R : Type} [CommRing R] (ι : C →+* R)

private theorem lift_some (s r : R) (c : C) {n : ℕ} {P : B C} (hp : Van n P) :
    s^n * MvPolynomial.eval₂Hom ι ![s,r] (lift n (some c) P) =
      MvPolynomial.eval₂Hom ι ![s, s * (r + ι c)] P := by
  rw [P.as_sum, map_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ht : s^n * s^(a 0 + a 1 - n) = s ^ a 0 * s ^ a 1 := by
    rw [← pow_add, ← pow_add, Nat.add_sub_of_le (hp _ ha)]
  rw [lift, transform_mono, mono_eq]
  simp [direction, mul_pow]
  linear_combination ι (P.coeff a) * (r + ι c) ^ a 1 * ht

private theorem lift_none (s r : R) {n : ℕ} {P : B C} (hp : Van n P) :
    s^n * MvPolynomial.eval₂Hom ι ![s,r] (lift n none P) =
      MvPolynomial.eval₂Hom ι ![s * r, s] P := by
  rw [P.as_sum, map_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ht : s^n * s^(a 0 + a 1 - n) = s ^ a 0 * s ^ a 1 := by
    rw [← pow_add, ← pow_add, Nat.add_sub_of_le (hp _ ha)]
  rw [lift, transform_mono, mono_eq]
  simp [direction, mul_pow]
  linear_combination ι (P.coeff a) * r ^ a 0 * ht

private theorem transform_shift (s r : R) (k : ℕ → ℕ) (c : C) (P : B C) :
    MvPolynomial.eval₂Hom ι ![s,r] (transform k (some c) P) =
      MvPolynomial.eval₂Hom ι ![s, r + ι c] (transform k (some 0) P) := by
  rw [P.as_sum]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [transform_mono, direction]

end

section
variable {M : Type} [Field M] [CharZero M] (ι : C →ₐ[ℚ] M)

theorem axis_ev (v : M) (P : B C) :
    (axisV P).eval₂ ι.toRingHom v = ev ι 0 v P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [axisV, ev, Polynomial.algebraMap_eq]
  | add p q hp hq => simp [ev] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp [ev] at hp ⊢
    rw [hp]
    fin_cases i <;> simp [axisV]

theorem ev_zero (P : B C) :
    ev ι 0 0 P = ι (MvPolynomial.constantCoeff P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [ev]
  | add p q hp hq => simp [ev] at hp hq ⊢; rw [hp, hq]
  | mul_X p i _ => fin_cases i <;> simp [ev]

theorem ev_proj_shift (s r : M) (D : ℕ) (c : C) (P : B C) :
    ev ι s r (proj D (some c) P) = ev ι s (r + ι c) (proj D (some 0) P) :=
  transform_shift ι.toRingHom s r _ c P

theorem ev_lift_shift (s r : M) (n : ℕ) (c : C) (P : B C) :
    ev ι s r (lift n (some c) P) = ev ι s (r + ι c) (lift n (some 0) P) :=
  transform_shift ι.toRingHom s r _ c P

theorem ev_lift_some (s r : M) (c : C) {n : ℕ} {P : B C} (hp : Van n P) :
    s^n * ev ι s r (lift n (some c) P) = ev ι s (s * (r + ι c)) P :=
  lift_some ι.toRingHom s r c hp

theorem ev_lift_none (s r : M) {n : ℕ} {P : B C} (hp : Van n P) :
    s^n * ev ι s r (lift n none P) = ev ι (s * r) s P :=
  lift_none ι.toRingHom s r hp

private theorem ev_toC (s r : M) (f : B ℚ) :
    MvPolynomial.eval₂Hom ι.toRingHom ![s,r] (toC f) =
      MvPolynomial.aeval ![s,r] f := by
  rw [toC, MvPolynomial.eval₂Hom_map_hom]
  have hc : ι.toRingHom.comp (algebraMap ℚ C) = algebraMap ℚ M :=
    RingHom.ext fun q => ι.commutes q
  rw [hc]
  rfl

omit [CharZero M] in
private theorem pow_bound {s : M} (hs : s ≠ 0) {a b D : ℕ} (h : a+b ≤ D) :
    s^(D - (a+b)) = s^D * ((1/s)^a * (1/s)^b) := by
  rw [← pow_add, one_div, inv_pow, pow_sub₀ _ hs h]

theorem ev_proj_some {s : M} (hs : s ≠ 0) (r : M) (c : C)
    {D : ℕ} {f : B ℚ} (hf : f.totalDegree ≤ D) :
    ev ι s r (proj D (some c) (toC f)) =
      s^D * MvPolynomial.aeval ![1/s,(r + ι c)/s] f := by
  rw [← ev_toC ι]
  change MvPolynomial.eval₂Hom ι.toRingHom ![s,r] (proj D (some c) (toC f)) = _
  rw [(toC f).as_sum, map_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ht : a 0 + a 1 ≤ D := (exp_bound
    (MvPolynomial.support_map_subset (algebraMap ℚ C) f ha)).trans hf
  rw [proj, transform_mono, mono_eq]
  simp [direction, pow_bound hs ht, div_eq_mul_inv, mul_pow]
  ring

theorem ev_proj_none {s : M} (hs : s ≠ 0) (r : M)
    {D : ℕ} {f : B ℚ} (hf : f.totalDegree ≤ D) :
    ev ι s r (proj D none (toC f)) =
      s^D * MvPolynomial.aeval ![r/s,1/s] f := by
  rw [← ev_toC ι]
  change MvPolynomial.eval₂Hom ι.toRingHom ![s,r] (proj D none (toC f)) = _
  rw [(toC f).as_sum, map_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ht : a 0 + a 1 ≤ D := (exp_bound
    (MvPolynomial.support_map_subset (algebraMap ℚ C) f ha)).trans hf
  rw [proj, transform_mono, mono_eq]
  simp [direction, pow_bound hs ht, div_eq_mul_inv, mul_pow]
  ring

end
private theorem van_order (P : B C) : Van (order P) P := by
  intro a ha
  rw [order, dite_eq_left (show P.support.Nonempty from ⟨a,ha⟩)]
  exact Finset.inf'_le _ ha

private theorem order_attained {P : B C} (hp : P ≠ 0) :
    ∃ a ∈ P.support, order P = a 0 + a 1 := by
  have he := MvPolynomial.support_nonempty.mpr hp
  rw [order, dite_eq_left he]
  exact Finset.exists_mem_eq_inf' he _

private theorem exp_ext {a b : Exp} (h : a 0 = b 0) (k : a 1 = b 1) : a = b := by
  ext i
  fin_cases i
  · exact h
  · exact k

private theorem order_pos {P : B C} (hp : P ≠ 0) (hc : MvPolynomial.constantCoeff P = 0) :
    0 < order P := by
  obtain ⟨a,ha,he⟩ := order_attained hp
  by_contra! hz
  have haz : a = 0 := exp_ext (by simp only [Finsupp.zero_apply]; omega)
    (by simp only [Finsupp.zero_apply]; omega)
  subst a
  exact MvPolynomial.mem_support_iff.mp ha hc

private theorem Van.mono {n m : ℕ} {p : B C} (hp : Van n p) (h : m ≤ n) :
    Van m p := fun a ha => h.trans (hp a ha)

private theorem van_factor {W : B C} (a b : ℕ) :
    Van (a+b) (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * W) := by
  intro k hk
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, MvPolynomial.mem_support_iff,
    MvPolynomial.coeff_monomial_mul'] at hk
  split at hk
  next h =>
    have h₀ := h 0
    have h₁ := h 1
    simp at h₀ h₁
    omega
  next => contradiction

private theorem Loc.q_pos {z : Loc} (hg : z.good) (hb : z.base) : 0 < z.a + z.b := by
  obtain ⟨W,hW,hc⟩ := hg.1
  by_contra! hz
  have ha : z.a = 0 := by omega
  have hb' : z.b = 0 := by omega
  apply hc
  simpa [hW, ha, hb'] using hb.2

private theorem Loc.m_pos {z : Loc} (hg : z.good) (hb : z.base) : 0 < z.m := by
  have hq := Loc.q_pos hg hb
  have hp : z.P ≠ 0 := by
    intro he
    by_cases ha : 0 < z.a
    · exact hg.2.1 ha (by rw [he,map_zero])
    · exact hg.2.2 (by omega) (by rw [he,map_zero])
  exact lt_min (order_pos hp hb.1) hq

private theorem Loc.van (z : Loc) (hg : z.good) :
    Van z.m z.P ∧ Van z.m z.Q := by
  obtain ⟨W,hW,-⟩ := hg.1
  refine ⟨(van_order z.P).mono (min_le_left _ _), ?_⟩
  rw [hW]
  exact (van_factor _ _).mono (min_le_right _ _)

end Blow

namespace Blow

private def bTreeParent : Path → Option Path
  | .root _ => none
  | .push w _ => some w

private def bTreeClosed (T : Finset Path) : Prop :=
  ∀ w ∈ T, bTreeParent w ∈ Finset.insertNone T

private lemma bTreeMono {S T : Finset Path} (h : S ⊆ T) :
    Finset.insertNone S ⊆ Finset.insertNone T := by
  intro o ho
  exact Finset.mem_insertNone.mpr fun a ha => h (Finset.mem_insertNone.mp ho a ha)

private lemma bTreeOne {f : B ℚ} {d : ℕ} (w : Path) (hw : valid f d w) :
    ∃ T : Finset Path, w ∈ T ∧ (∀ x ∈ T, valid f d x) ∧ bTreeClosed T := by
  classical
  induction w with
  | root c =>
    refine ⟨{.root c}, Finset.mem_singleton_self _, ?_, ?_⟩
    · intro x hx
      rwa [Finset.mem_singleton.mp hx]
    · intro x hx
      rw [Finset.mem_singleton.mp hx, bTreeParent]
      simp
  | push w e ih =>
    obtain ⟨T,hm,hv,hc⟩ := ih hw.1
    refine ⟨insert (.push w e) T, Finset.mem_insert_self _ _, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hw
      · exact hv x hx
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rw [bTreeParent]
        exact Finset.mem_insertNone.mpr fun a ha => by
          obtain rfl : w = a := by simpa [eq_comm] using ha
          exact Finset.mem_insert_of_mem hm
      · exact bTreeMono (Finset.subset_insert _ T) (hc x hx)

private lemma bTreeExtend {f : B ℚ} {d : ℕ} (S : Finset Path) (hs : ∀ w ∈ S, valid f d w) :
    ∃ T : Finset Path, S ⊆ T ∧ (∀ x ∈ T, valid f d x) ∧ bTreeClosed T := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, Finset.Subset.refl _, by simp, by simp [bTreeClosed]⟩
  | @insert w S _ ih =>
    obtain ⟨T,hst,ht,hct⟩ := ih (fun x hx => hs x (Finset.mem_insert_of_mem hx))
    obtain ⟨R,hwr,hr,hcr⟩ := bTreeOne w (hs w (Finset.mem_insert_self _ _))
    refine ⟨R ∪ T, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_union_left _ hwr
      · exact Finset.mem_union_right _ (hst hx)
    · intro x hx
      exact (Finset.mem_union.mp hx).elim (hr x) (ht x)
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact bTreeMono Finset.subset_union_left (hcr x hx)
      · exact bTreeMono Finset.subset_union_right (hct x hx)

private def bTreeRoot : Path → C
  | .root c => c
  | .push _ _ => 0

private def bTreeDir : Path → Option C
  | .root _ => none
  | .push _ e => e

private lemma bTreeImage {α : Type} [DecidableEq α] (T : Finset Path)
    (v : Path → ℕ) (g : Path → α) (j : α → Path) (h : ∀ w ∈ T, j (g w) = w) :
    ∑ w ∈ T, v w = ∑ e ∈ T.image g, v (j e) := by
  have hi : Set.InjOn g (T : Set Path) := by
    intro w hw z hz he
    exact (h w hw).symm.trans ((congrArg j he).trans (h z hz))
  rw [Finset.sum_image hi]
  exact Finset.sum_congr rfl fun w hw => congrArg v (h w hw).symm

private lemma bTreeFiniteSum {f : B ℚ} {d : ℕ}
    (hroot : ∀ S : Finset C, ∑ c ∈ S, (loc f d (.root c)).weight ≤ d^2)
    (hstep : ∀ w : Path, valid f d w → ∀ E : Finset (Option C),
      (μ f d w)^2 + ∑ e ∈ E, (loc f d (.push w e)).weight ≤ (loc f d w).weight)
    (T : Finset Path) (ht : ∀ w ∈ T, valid f d w) (hc : bTreeClosed T) :
    ∑ w ∈ T, (μ f d w)^2 ≤ d^2 := by
  classical
  let W := fun w => (loc f d w).weight
  let R := fun o : Option Path => T.filter fun w => bTreeParent w = o
  let E := fun o => ∑ w ∈ R o, W w
  have herr : E none ≤ d^2 := by
    have he : ∀ w ∈ R none, Path.root (bTreeRoot w) = w := by
      intro w hw
      have hh := (Finset.mem_filter.mp hw).2
      cases w with
      | root c => rfl
      | push v e => simp [bTreeParent] at hh
    exact (bTreeImage _ W bTreeRoot Path.root he).trans_le (hroot _)
  have hchild (w : Path) (hw : w ∈ T) : (μ f d w)^2 + E (some w) ≤ W w := by
    have he : ∀ v ∈ R (some w), Path.push w (bTreeDir v) = v := by
      intro v hv
      have hh := (Finset.mem_filter.mp hv).2
      cases v with
      | root c => simp [bTreeParent] at hh
      | push v e =>
        change some v = some w at hh
        rw [Option.some.inj hh]
        rfl
    have heq : E (some w) = ∑ e ∈ (R (some w)).image bTreeDir, W (Path.push w e) :=
      bTreeImage _ W bTreeDir (Path.push w) he
    rw [heq]
    exact hstep w (ht w hw) _
  have hgroup : E none + ∑ w ∈ T, E (some w) = ∑ w ∈ T, W w := by
    rw [← Finset.sum_insertNone E T]
    exact Finset.sum_fiberwise_of_maps_to hc W
  have hsum := Finset.sum_le_sum hchild
  rw [Finset.sum_add_distrib, ← hgroup] at hsum
  exact (Nat.le_of_add_le_add_right hsum).trans herr

theorem budget_from_local {f : B ℚ} {d : ℕ}
    (hroot : ∀ S : Finset C, ∑ c ∈ S, (loc f d (.root c)).weight ≤ d^2)
    (hstep : ∀ w : Path, valid f d w → ∀ E : Finset (Option C),
      (μ f d w)^2 + ∑ e ∈ E, (loc f d (.push w e)).weight ≤ (loc f d w).weight)
    (hpos : ∀ w : Path, valid f d w → 0 < μ f d w) :
    ∃ T : Finset Path, (∀ w, w ∈ T ↔ valid f d w) ∧ ∑ w ∈ T, (μ f d w)^2 ≤ d^2 := by
  classical
  have hb (S : Finset Path) (h : ∀ w ∈ S, valid f d w) :
      ∑ w ∈ S, (μ f d w)^2 ≤ d^2 := by
    obtain ⟨T,hs,ht,hc⟩ := bTreeExtend S h
    exact (Finset.sum_le_sum_of_subset hs).trans (bTreeFiniteSum hroot hstep T ht hc)
  have hf : {w | valid f d w}.Finite := by
    by_contra h
    obtain ⟨S,hs,hcard⟩ := Set.Infinite.exists_subset_card_eq h (d^2+1)
    have hle : S.card ≤ d^2 := by
      rw [Finset.card_eq_sum_ones]
      refine (Finset.sum_le_sum ?_).trans (hb S (fun _ hw => hs hw))
      intro w hw
      exact Nat.pow_pos (hpos w (hs hw))
    omega
  exact ⟨hf.toFinset, fun _ => hf.mem_toFinset,
    hb hf.toFinset (fun _ hw => hf.mem_toFinset.mp hw)⟩

end Blow

namespace Blow

private def headDir (i : Fin 2) : Option C := if i = 0 then none else some 0

private theorem head_dir (i : Fin 2) (a : Exp) :
    axisV (direction (headDir i) a) = Polynomial.X ^ a i := by
  fin_cases i <;> simp [axisV, direction, headDir]

/-- The selected homogeneous layer is read from opposite ends in the two charts. -/
private theorem head_sum {P : B C} {m : ℕ} {k : ℕ → ℕ}
    (hk : ∀ a ∈ P.support, k (a 0 + a 1) = 0 ↔ a 0 + a 1 = m)
    (i : Fin 2) (n : ℕ) :
    (axisV (transform k (headDir i) P)).coeff n =
      ∑ a ∈ P.support, if a 0 + a 1 = m ∧ n = a i then P.coeff a else 0 := by
  conv_lhs => rw [P.as_sum, map_sum, map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hX : axisV (MvPolynomial.X 0) = 0 := by simp [axisV]
  have hC (b : C) : axisV (MvPolynomial.C b) = Polynomial.C b := by
    simp [axisV, Polynomial.algebraMap_eq]
  rw [transform_mono, map_mul, hC, map_mul, map_pow, hX, head_dir]
  by_cases hm : a 0 + a 1 = m
  · rw [(hk a ha).mpr hm, pow_zero, one_mul, Polynomial.coeff_C_mul_X_pow]
    simp [hm]
  · have hn : k (a 0 + a 1) ≠ 0 := mt (hk a ha).mp hm
    simp [zero_pow hn, hm]

private theorem head_coeff {P : B C} {m : ℕ} {k : ℕ → ℕ}
    (hk : ∀ a ∈ P.support, k (a 0 + a 1) = 0 ↔ a 0 + a 1 = m)
    (i : Fin 2) {a : Exp} (ha : a ∈ P.support) (hm : a 0 + a 1 = m) :
    (axisV (transform k (headDir i) P)).coeff (a i) = P.coeff a := by
  rw [head_sum hk, Finset.sum_eq_single_of_mem a ha]
  · simp [hm]
  · intro b _ hb
    apply ite_eq_right
    rintro ⟨hbm,hi⟩
    apply hb
    fin_cases i
    · change a 0 = b 0 at hi
      exact exp_ext hi.symm (by omega)
    · change a 1 = b 1 at hi
      exact exp_ext (by omega) hi.symm

private theorem head_max {P : B C} {m : ℕ} {k : ℕ → ℕ}
    (hk : ∀ a ∈ P.support, k (a 0 + a 1) = 0 ↔ a 0 + a 1 = m)
    (i : Fin 2) (hp : axisV (transform k (headDir i) P) ≠ 0) :
    ∃ a ∈ P.support, a 0 + a 1 = m ∧
      (axisV (transform k (headDir i) P)).natDegree = a i := by
  have hn := Polynomial.mem_support_iff.mp (Polynomial.natDegree_mem_support_of_ne_zero hp)
  rw [head_sum hk] at hn
  by_contra h
  exact hn (Finset.sum_eq_zero fun a ha => ite_eq_right fun hm => h ⟨a,ha,hm⟩)

private theorem proj_layer {f : B ℚ} {d : ℕ} (h : Normal f d) :
    ∀ a ∈ (toC f).support, d - (a 0 + a 1) = 0 ↔ a 0 + a 1 = d := by
  intro a ha
  have ht := exp_bound (MvPolynomial.support_map_subset (algebraMap ℚ C) f ha)
  rw [h.2.1] at ht
  omega

private theorem proj_head_coeff {f : B ℚ} {d : ℕ} (h : Normal f d) (i : Fin 2) :
    (axisV (proj d (headDir i) (toC f))).coeff (Finsupp.single 1 d i) = 1 := by
  have hc : (toC f).coeff (Finsupp.single 1 d) = 1 := by
    have h1 : AddMonoidAlgebra.coeff f (Finsupp.single 1 d) = 1 := h.2.2
    exact (MvPolynomial.coeff_map (algebraMap ℚ C) f (Finsupp.single 1 d)).trans
      (by rw [h1, map_one])
  have ha : Finsupp.single 1 d ∈ (toC f).support :=
    MvPolynomial.mem_support_iff.mpr (hc.trans_ne one_ne_zero)
  exact (head_coeff (k := (d - ·)) (proj_layer h) i ha (by simp)).trans hc

theorem axis_root {f : B ℚ} {d : ℕ} (h : Normal f d) :
    axisV (proj d (some 0) (toC f)) ≠ 0 := by
  have he := proj_head_coeff h 1
  intro hz
  rw [show headDir 1 = some 0 from rfl, hz, Polynomial.coeff_zero] at he
  exact zero_ne_one he

theorem proj_none_unit {f : B ℚ} {d : ℕ} (h : Normal f d) :
    MvPolynomial.constantCoeff (proj d none (toC f)) = 1 := by
  have he := proj_head_coeff h 0
  rw [show headDir 0 = none from rfl, Finsupp.single_eq_of_ne (by decide : (0:Fin 2) ≠ 1)] at he
  have h0 := axis_ev (AlgHom.id ℚ C) 0 (proj d none (toC f))
  rw [Polynomial.eval₂_at_zero, ev_zero] at h0
  exact Eq.trans (Eq.symm h0) he

theorem axis_root_deg {f : B ℚ} {d : ℕ} (h : Normal f d) :
    (axisV (proj d (some 0) (toC f))).natDegree ≤ d := by
  obtain ⟨a,_,ha,he⟩ := head_max (k := (d - ·)) (proj_layer h) 1 (axis_root h)
  exact he.le.trans (ha ▸ Nat.le_add_left _ _)

theorem axis_top {P : B C} {m : ℕ} (hm : Van m P)
    (he : ∃ a ∈ P.support, m = a 0 + a 1) :
    axisV (lift m (some 0) P) ≠ 0 ∧ axisV (lift m none P) ≠ 0 ∧
      (axisV (lift m (some 0) P)).natDegree +
        (axisV (lift m none P)).natTrailingDegree ≤ m := by
  have hk : ∀ a ∈ P.support, (a 0 + a 1) - m = 0 ↔ a 0 + a 1 = m := by
    intro a ha
    have ht := hm a ha
    omega
  have hn (i : Fin 2) : axisV (transform (· - m) (headDir i) P) ≠ 0 := by
    obtain ⟨a,ha,he⟩ := he
    have hc := head_coeff (k := (· - m)) hk i ha he.symm
    intro hz
    rw [hz, Polynomial.coeff_zero] at hc
    exact MvPolynomial.mem_support_iff.mp ha hc.symm
  refine ⟨hn 1, hn 0, ?_⟩
  obtain ⟨a,ha,hdeg,hmax⟩ := head_max (k := (· - m)) hk 1 (hn 1)
  have hc := head_coeff (k := (· - m)) hk 0 ha hdeg
  have ht := Polynomial.natTrailingDegree_le_of_ne_zero
    (hc.trans_ne (MvPolynomial.mem_support_iff.mp ha))
  exact (Nat.add_le_add hmax.le ht).trans_eq ((Nat.add_comm _ _).trans hdeg)

end Blow

namespace Blow

private theorem axis_shift (k : ℕ → ℕ) (c : C) (P : B C) :
    axisV (transform k (some c) P) =
      (axisV (transform k (some 0) P)).comp (Polynomial.X + Polynomial.C c) := by
  have sh := transform_shift Polynomial.C 0 Polynomial.X k c P
  refine sh.trans ?_
  generalize transform k (some 0) P = R
  induction R using MvPolynomial.induction_on with
  | C a => simp [axisV, Polynomial.algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, Polynomial.add_comp, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.mul_comp, hp]
    fin_cases i <;> simp [axisV]

private theorem axis_shift_ord (k : ℕ → ℕ) (c : C) (P : B C) :
    (axisV (transform k (some c) P)).natTrailingDegree =
      (axisV (transform k (some 0) P)).rootMultiplicity c := by
  rw [axis_shift, Polynomial.rootMultiplicity_eq_natTrailingDegree]

private theorem old_axis_some {n : ℕ} {P : B C} (hp : Van n P) :
    Polynomial.X ^ n * axisU (lift n (some 0) P) = axisU P := by
  have hs := lift_some Polynomial.C Polynomial.X 0 0 hp
  rw [map_zero, add_zero, mul_zero] at hs
  exact hs

private theorem old_axis_none {n : ℕ} {P : B C} (hp : Van n P) :
    Polynomial.X ^ n * axisU (lift n none P) = axisV P := by
  have hs := lift_none Polynomial.C Polynomial.X 0 hp
  rw [mul_zero] at hs
  exact hs

private theorem strict_order {A B' : Polynomial C} {n : ℕ} (ha : A ≠ 0)
    (he : Polynomial.X ^ n * B' = A) :
    B' ≠ 0 ∧ B'.natTrailingDegree + n = A.natTrailingDegree := by
  have hb : B' ≠ 0 := by
    intro hb
    apply ha
    rw [← he, hb, mul_zero]
  exact ⟨hb, by rw [← he, mul_comm, Polynomial.natTrailingDegree_mul_X_pow hb]⟩

private theorem cc_eval {s r : B C} (hs : MvPolynomial.constantCoeff s = 0)
    (hr : MvPolynomial.constantCoeff r = 0) (W : B C) :
    MvPolynomial.constantCoeff (MvPolynomial.aeval ![s,r] W) =
      MvPolynomial.constantCoeff W := by
  induction W using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i _ => fin_cases i <;> simp [hs,hr]

private theorem subst_zero (P : B C) :
    MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0,MvPolynomial.X 1] P = P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add,hp,hq]
  | mul_X p i hp => rw [map_mul,hp]; fin_cases i <;> simp

private theorem step_factor {z : Loc} (hg : z.good) (e : Option C) :
    ∃ W : B C, (step z e).Q =
      MvPolynomial.X 0 ^ (step z e).a * MvPolynomial.X 1 ^ (step z e).b * W ∧
      MvPolynomial.constantCoeff W ≠ 0 := by
  obtain ⟨W,hW,hc⟩ := hg.1
  have hp := (z.van hg).2
  have hm : z.m ≤ z.a + z.b := min_le_right _ _
  have hx : (MvPolynomial.X 0 : B C) ^ z.m ≠ 0 :=
    pow_ne_zero _ (MvPolynomial.X_ne_zero _)
  have hy : (MvPolynomial.X 0 : B C)^z.m * MvPolynomial.X 0^(z.a+z.b-z.m) =
      MvPolynomial.X 0^z.a * MvPolynomial.X 0^z.b := by
    rw [← pow_add, ← pow_add, Nat.add_sub_of_le hm]
  cases e with
  | none =>
    let Y : B C := MvPolynomial.X 0 * MvPolynomial.X 1
    have hc' := cc_eval (s := Y) (r := MvPolynomial.X 0) (by simp [Y]) (by simp) W
    refine ⟨MvPolynomial.aeval ![Y,MvPolynomial.X 0] W, ?_, hc'.trans_ne hc⟩
    have he := lift_none (MvPolynomial.C : C →+* B C) (MvPolynomial.X 0) (MvPolynomial.X 1) hp
    rw [subst_zero, hW] at he
    apply mul_left_cancel₀ hx
    change _ * lift z.m none z.Q = _ * (_ ^ (z.a+z.b-z.m) * _ ^ z.a * _)
    rw [hW, he, ← mul_assoc, ← mul_assoc, hy]
    simp only [Y, map_mul, map_pow, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_pow]
    ring!
  | some c =>
    let Y : B C := MvPolynomial.X 0 * (MvPolynomial.X 1 + MvPolynomial.C c)
    let U := MvPolynomial.aeval ![MvPolynomial.X 0,Y] W
    have hc' : MvPolynomial.constantCoeff U ≠ 0 :=
      (cc_eval (s := MvPolynomial.X 0) (r := Y) (by simp) (by simp [Y]) W).trans_ne hc
    have he := lift_some (MvPolynomial.C : C →+* B C) (MvPolynomial.X 0) (MvPolynomial.X 1) c hp
    rw [subst_zero, hW] at he
    have hq : lift z.m (some c) z.Q = MvPolynomial.X 0^(z.a+z.b-z.m) *
        (MvPolynomial.X 1 + MvPolynomial.C c)^z.b * U := by
      apply mul_left_cancel₀ hx
      rw [hW, he, ← mul_assoc, ← mul_assoc, hy]
      simp only [U, Y, map_mul, map_pow, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_pow]
      ring!
    by_cases hz : c = 0
    · refine ⟨U, ?_, hc'⟩
      simpa [step, hz] using hq
    · refine ⟨(MvPolynomial.X 1 + MvPolynomial.C c)^z.b * U, ?_, ?_⟩
      · simpa [step, hz, mul_assoc] using hq
      · simp [hz, hc']

private theorem nzero_comp {H : Polynomial C} (h : H ≠ 0) (c : C) :
    H.comp (Polynomial.X + Polynomial.C c) ≠ 0 := by
  intro he
  have := congrArg (fun p : Polynomial C => p.comp (Polynomial.X - Polynomial.C c)) he
  apply h
  simpa [Polynomial.comp_assoc] using this

private theorem axis_top_of_pos {z : Loc} (hg : z.good) (ha : 0 < z.a + z.b - z.m) :
    axisV (lift z.m (some 0) z.P) ≠ 0 ∧ axisV (lift z.m none z.P) ≠ 0 ∧
      (axisV (lift z.m (some 0) z.P)).natDegree +
        (axisV (lift z.m none z.P)).natTrailingDegree ≤ z.m := by
  have hp : z.P ≠ 0 := by
    intro he
    by_cases hz : 0 < z.a
    · exact hg.2.1 hz (by rw [he,map_zero])
    · exact hg.2.2 (by omega) (by rw [he,map_zero])
  apply axis_top (z.van hg).1
  have ho : z.m = order z.P := by unfold Loc.m at *; omega
  rw [ho]
  exact order_attained hp

private theorem step_good {z : Loc} (hg : z.good) (e : Option C) : (step z e).good := by
  refine ⟨step_factor hg e, ?_, ?_⟩
  · intro h
    obtain ⟨hv,hu,-⟩ := axis_top_of_pos hg h
    cases e with
    | none => exact hu
    | some c =>
      change axisV (transform _ (some c) z.P) ≠ 0
      rw [axis_shift]
      exact nzero_comp hv c
  · cases e with
    | none =>
      intro h
      exact (strict_order (hg.2.1 h) (old_axis_none (z.van hg).1)).1
    | some c =>
      by_cases hz : c = 0
      · subst c
        intro h
        exact (strict_order (hg.2.2 (by simpa [step] using h))
          (old_axis_some (z.van hg).1)).1
      · simp [step, hz]

private theorem roots_le (H : Polynomial C) (S : Finset C) :
    ∑ c ∈ S, H.rootMultiplicity c ≤ H.natDegree := by
  classical
  simp only [← Polynomial.count_roots]
  calc
    _ ≤ ∑ c ∈ S ∪ H.roots.toFinset, H.roots.count c :=
      Finset.sum_le_sum_of_subset (Finset.subset_union_left)
    _ = H.roots.card := Multiset.sum_count_eq_card
      (fun a ha => Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ha))
    _ ≤ _ := H.card_roots'

private theorem root_budget {f : B ℚ} {d : ℕ} (h : Normal f d) (S : Finset C) :
    ∑ c ∈ S, (loc f d (.root c)).weight ≤ d^2 := by
  simp only [Loc.weight, loc, zero_mul, add_zero, proj, axis_shift_ord]
  rw [← Finset.mul_sum, sq]
  exact Nat.mul_le_mul_left _ ((roots_le _ _).trans (axis_root_deg h))

private theorem root_good {f : B ℚ} {d : ℕ} (h : Normal f d) (c : C) :
    (loc f d (.root c)).good := by
  refine ⟨⟨1, by simp [loc], by simp⟩, ?_, by simp [loc]⟩
  intro _
  simp only [loc, proj]
  rw [axis_shift]
  exact nzero_comp (axis_root h) c

private theorem valid_good {f : B ℚ} {d : ℕ} (h : Normal f d) {w : Path}
    (hw : valid f d w) : (loc f d w).good := by
  induction w with
  | root c => exact root_good h c
  | push w e ih => exact step_good (ih hw.1) e

private theorem valid_base {f : B ℚ} {d : ℕ} {w : Path}
    (hw : valid f d w) : (loc f d w).base := by
  cases w with
  | root c => exact hw
  | push w e => exact hw.2

theorem μ_pos {f : B ℚ} {d : ℕ} (h : Normal f d) {w : Path} (hw : valid f d w) :
    0 < μ f d w := Loc.m_pos (valid_good h hw) (valid_base hw)

theorem van_valid {f : B ℚ} {d : ℕ} (h : Normal f d) {w : Path} (hw : valid f d w) :
    Van (μ f d w) (loc f d w).P ∧ Van (μ f d w) (loc f d w).Q :=
  Loc.van _ (valid_good h hw)

private theorem good_axis {z : Loc} (hg : z.good) : axisV z.P ≠ 0 ∨ axisV z.Q ≠ 0 := by
  by_cases ha : 0 < z.a
  · exact Or.inl (hg.2.1 ha)
  right
  have ha' : z.a = 0 := by omega
  obtain ⟨W,hW,hc⟩ := hg.1
  have hw : axisV W ≠ 0 := by
    intro he
    apply hc
    have hz := congrArg (Polynomial.eval 0) he
    change (axisV W).eval₂ (RingHom.id C) 0 = _ at hz
    have hx := axis_ev (AlgHom.id ℚ C) 0 W
    rw [ev_zero] at hx
    exact hx.symm.trans (hz.trans (by simp))
  rw [hW, ha', pow_zero, one_mul, map_mul, map_pow]
  exact mul_ne_zero (pow_ne_zero _ (by simp [axisV])) hw

theorem axis_step {f : B ℚ} {d : ℕ} (h : Normal f d) {w : Path} (hw : valid f d w)
    (e : Option C) :
    axisV (loc f d (.push w e)).P ≠ 0 ∨ axisV (loc f d (.push w e)).Q ≠ 0 :=
  good_axis (step_good (valid_good h hw) e)

private theorem old_cost {z : Loc} (hg : z.good) :
    z.a * (axisU (lift z.m none z.P)).natTrailingDegree +
    z.b * (axisU (lift z.m (some 0) z.P)).natTrailingDegree +
    (z.a + z.b) * z.m = z.weight := by
  have ha : z.a * ((axisU (lift z.m none z.P)).natTrailingDegree + z.m) =
      z.a * (axisV z.P).natTrailingDegree := by
    by_cases h : 0 < z.a
    · rw [(strict_order (hg.2.1 h) (old_axis_none (z.van hg).1)).2]
    · simp [show z.a = 0 by omega]
  have hb : z.b * ((axisU (lift z.m (some 0) z.P)).natTrailingDegree + z.m) =
      z.b * (axisU z.P).natTrailingDegree := by
    by_cases h : 0 < z.b
    · rw [(strict_order (hg.2.2 h) (old_axis_some (z.van hg).1)).2]
    · simp [show z.b = 0 by omega]
  rw [Loc.weight, ← ha, ← hb]
  ring

private theorem new_cost {z : Loc} (hg : z.good) (S : Finset C) :
    (z.a+z.b-z.m) * (axisV (lift z.m none z.P)).natTrailingDegree +
    ∑ c ∈ S, (z.a+z.b-z.m) * (axisV (lift z.m (some c) z.P)).natTrailingDegree ≤
      (z.a+z.b-z.m) * z.m := by
  rw [← Finset.mul_sum, ← Nat.mul_add]
  by_cases h : 0 < z.a+z.b-z.m
  · refine Nat.mul_le_mul_left _ ?_
    have ht := (axis_top_of_pos hg h).2.2
    rw [add_comm]
    simp only [lift, axis_shift_ord]
    exact le_trans (Nat.add_le_add_right (roots_le _ _) _) ht
  · simp [show z.a+z.b-z.m = 0 by omega]

private theorem step_cost {z : Loc} (hg : z.good) (E : Finset (Option C)) :
    z.m ^ 2 + ∑ e ∈ E, (step z e).weight ≤ z.weight := by
  classical
  let S := insert 0 E.eraseNone
  have he : E ⊆ S.insertNone := by
    intro e h
    cases e with
    | none => exact Finset.none_mem_insertNone
    | some c =>
      exact Finset.some_mem_insertNone.mpr
        (Finset.mem_insert_of_mem (Finset.mem_eraseNone.mpr h))
  refine le_trans (Nat.add_le_add_left (Finset.sum_le_sum_of_subset he) _) ?_
  rw [Finset.sum_insertNone]
  have hs (c : C) : (step z (some c)).weight =
      (z.a + z.b - z.m) * (axisV (lift z.m (some c) z.P)).natTrailingDegree +
      (if c = 0 then z.b * (axisU (lift z.m (some 0) z.P)).natTrailingDegree else 0) := by
    by_cases hc : c = 0 <;> simp [Loc.weight, step, hc]
  simp only [hs, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left
    (show (0 : C) ∈ S from Finset.mem_insert_self _ _)]
  have hn : (step z none).weight =
      (z.a + z.b - z.m) * (axisV (lift z.m none z.P)).natTrailingDegree +
      z.a * (axisU (lift z.m none z.P)).natTrailingDegree := rfl
  have hq : z.m ^ 2 + (z.a+z.b-z.m) * z.m = (z.a+z.b) * z.m := by
    rw [sq, ← Nat.add_mul, Nat.add_sub_of_le (show z.m ≤ z.a + z.b from min_le_right _ _)]
  rw [hn]
  have ht := new_cost hg S
  have ho := old_cost hg
  omega

theorem weight_lt {f : B ℚ} {d : ℕ} (h : Normal f d) {w : Path}
    (hw : valid f d w) (e : Option C) :
    (loc f d (.push w e)).weight < (loc f d w).weight := by
  have hs := step_cost (valid_good h hw) {e}
  rw [Finset.sum_singleton] at hs
  have hn : 0 < (loc f d w).m^2 := Nat.pow_pos (μ_pos h hw)
  rw [loc]
  omega

theorem budget {f : B ℚ} {d : ℕ} (h : Normal f d) :
    ∃ T : Finset Path, (∀ w, w ∈ T ↔ valid f d w) ∧ ∑ w ∈ T, (μ f d w)^2 ≤ d^2 :=
  budget_from_local (root_budget h) (fun _ hw E => step_cost (valid_good h hw) E)
    (fun _ => μ_pos h)

end Blow

namespace Blow

private abbrev b2Tri (n : ℕ) := Σ i : Fin n, Fin (i.val + 1)

private def b2Exp {n : ℕ} (x : b2Tri n) : Exp :=
  Finsupp.single (0 : Fin 2) x.2.val + Finsupp.single 1 (x.1.val - x.2.val)

private lemma b2Exp_fst {n : ℕ} (x : b2Tri n) : b2Exp x 0 = x.2.val := by
  simp [b2Exp]

private lemma b2Exp_snd {n : ℕ} (x : b2Tri n) :
    b2Exp x 1 = x.1.val - x.2.val := by
  simp [b2Exp]

private lemma b2Exp_sum {n : ℕ} (x : b2Tri n) :
    b2Exp x 0 + b2Exp x 1 = x.1.val := by
  rw [b2Exp_fst, b2Exp_snd, Nat.add_sub_of_le (Nat.le_of_lt_succ x.2.isLt)]

private lemma b2Exp_injective (n : ℕ) : Function.Injective (@b2Exp n) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ e
  have a : i.val = k.val := by
    rw [← b2Exp_sum (n := n) ⟨i,j⟩, ← b2Exp_sum (n := n) ⟨k,l⟩, e]
  have b := Fin.ext a
  subst k
  have d : j.val = l.val := by
    rw [← b2Exp_fst (n := n) ⟨i,j⟩, ← b2Exp_fst (n := n) ⟨i,l⟩, e]
  rw [Fin.ext d]

private lemma b2Exp_ex {n : ℕ} {a : Exp} (h : a 0 + a 1 < n) :
    ∃ x : b2Tri n, b2Exp x = a := by
  let x : b2Tri n := ⟨⟨a 0 + a 1,h⟩, ⟨a 0, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
  refine ⟨x, ?_⟩
  ext i
  fin_cases i
  · exact b2Exp_fst x
  · rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, b2Exp_snd]
    exact Nat.add_sub_cancel_left _ _

private lemma b2Tri_card (n : ℕ) :
    2 * Fintype.card (b2Tri n) = n * (n+1) := by
  unfold b2Tri
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun x => x+1)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma b2Van_iff {n : ℕ} {p : B C} :
    Van n p ↔ ∀ i : b2Tri n, MvPolynomial.coeff (b2Exp i) p = 0 := by
  constructor
  · intro h i
    apply MvPolynomial.notMem_support_iff.mp
    intro hi
    have hh := h _ hi
    rw [b2Exp_sum] at hh
    exact (not_le.mpr i.1.isLt) hh
  · intro h a ha
    by_contra! hn
    obtain ⟨i,rfl⟩ := b2Exp_ex hn
    exact MvPolynomial.mem_support_iff.mp ha (h i)

private abbrev b2Source (D : ℕ) := MvPolynomial.restrictTotalDegree (Fin 2) C D

private lemma b2Source_size (D : ℕ) :
    Fintype.card (b2Tri (D+1)) ≤ Module.finrank C (b2Source D) := by
  let e := MvPolynomial.basisMonomials (Fin 2) C
  have hm (i : b2Tri (D+1)) : e (b2Exp i) ∈ b2Source D := by
    rw [MvPolynomial.mem_restrictTotalDegree]
    change (MvPolynomial.monomial (b2Exp i) (1:C)).totalDegree ≤ D
    rw [MvPolynomial.totalDegree_monomial _ one_ne_zero,
      Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two, b2Exp_sum]
    exact Nat.le_of_lt_succ i.1.isLt
  let v := fun i : b2Tri (D+1) => (⟨e (b2Exp i), hm i⟩ : b2Source D)
  have hv : LinearIndependent C v :=
    LinearIndependent.of_comp (b2Source D).subtype
      (e.linearIndependent.comp b2Exp (b2Exp_injective (D+1)))
  exact hv.fintype_card_le_finrank

private abbrev b2Index (T : Finset Path) (n : Path → ℕ) :=
  Σ w : T, b2Tri (n w.1)

private def b2Read (D : ℕ) (T : Finset Path) (n : Path → ℕ) :
    B C →ₗ[C] (b2Index T n → C) :=
  LinearMap.pi fun i =>
    (MvPolynomial.lcoeff C (b2Exp i.2)).comp (condAt D n i.1.1)

private def b2Space (D : ℕ) (T : Finset Path) (n : Path → ℕ) :
    Submodule C (B C) := b2Source D ⊓ LinearMap.ker (b2Read D T n)

private lemma b2Space_mem {D : ℕ} {T : Finset Path} {n : Path → ℕ} {p : B C} :
    p ∈ b2Space D T n ↔ p.totalDegree ≤ D ∧ ∀ w ∈ T, Van (n w) (condAt D n w p) := by
  rw [b2Space, Submodule.mem_inf, MvPolynomial.mem_restrictTotalDegree, LinearMap.mem_ker]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h w hw
    rw [b2Van_iff]
    intro i
    exact congrFun h (⟨⟨w,hw⟩,i⟩ : b2Index T n)
  · intro h
    funext i
    exact b2Van_iff.mp (h i.1.1 i.1.2) i.2

private lemma b2Space_size (D : ℕ) (T : Finset Path) (n : Path → ℕ) :
    Fintype.card (b2Tri (D+1)) ≤
      Module.finrank C (b2Space D T n) + Fintype.card (b2Index T n) := by
  let U := b2Source D
  let f := (b2Read D T n).domRestrict U
  have hU : b2Space D T n ≤ U := inf_le_left
  have : FiniteDimensional C (b2Space D T n) :=
    FiniteDimensional.of_injective (Submodule.inclusion hU) (Submodule.inclusion_injective hU)
  have hk : f.ker.map U.subtype ≤ b2Space D T n := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x.2, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hx)⟩
  have hker := Submodule.finrank_mono hk
  rw [Submodule.finrank_map_subtype_eq] at hker
  have hr : Module.finrank C f.range ≤ Fintype.card (b2Index T n) := by
    rw [← Module.finrank_pi C]
    exact Submodule.finrank_le _
  exact (b2Source_size D).trans ((f.finrank_range_add_finrank_ker.symm.trans
    (Nat.add_comm _ _)).le.trans (Nat.add_le_add hker hr))


private abbrev b2Aut := C ≃ₐ[ℚ] C

private def b2Map (σ : b2Aut) (p : B C) : B C :=
  MvPolynomial.map σ.toRingEquiv.toRingHom p

private def b2Stable (V : Submodule C (B C)) : Prop :=
  ∀ (σ : b2Aut) (p : B C), p ∈ V → b2Map σ p ∈ V

private lemma b2Map_coeff (σ : b2Aut) (p : B C) (a : Exp) :
    (b2Map σ p).coeff a = σ (p.coeff a) := MvPolynomial.coeff_map _ _ _

private lemma b2Map_support (σ : b2Aut) (p : B C) :
    (b2Map σ p).support = p.support :=
  MvPolynomial.support_map_of_injective p σ.toRingEquiv.injective

private lemma b2Map_fixed {p : B C} (h : ∀ σ : b2Aut, b2Map σ p = p) :
    ∃ q : B ℚ, toC q = p := by
  classical
  change p ∈ Set.range (MvPolynomial.map (algebraMap ℚ C))
  apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
  intro r hr
  obtain ⟨a,_,rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hr
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) _).mpr
  intro σ
  rw [← b2Map_coeff, h]

private lemma b2_fewer {p q : B C} (hs : q.support ⊆ p.support)
    {a : Exp} (ha : a ∈ p.support) (hz : q.coeff a = 0) :
    q.support.card < p.support.card :=
  Finset.card_lt_card ((Finset.ssubset_iff_of_subset hs).mpr
    ⟨a,ha,MvPolynomial.notMem_support_iff.mpr hz⟩)

private lemma b2_coeff_sub (a : Exp) (p q : B C) :
    (p - q).coeff a = p.coeff a - q.coeff a :=
  MvPolynomial.coeff_sub _ _ _ _

private lemma b2_coeff_smul (a : Exp) (c : C) (p : B C) :
    (c • p).coeff a = c * p.coeff a :=
  MvPolynomial.coeff_smul _ _ _

private lemma b2_difference {V : Submodule C (B C)} (hV : b2Stable V)
    {p : B C} (hp : p ∈ V) {a : Exp} (ha : a ∈ p.support)
    (σ : b2Aut) :
    let r := (p.coeff a)⁻¹ • p
    let q := b2Map σ r - r
    q ∈ V ∧ q.support ⊆ p.support ∧ q.support.card < p.support.card := by
  let r := (p.coeff a)⁻¹ • p
  have hR : r ∈ V := V.smul_mem _ hp
  have hs : r.support ⊆ p.support := MvPolynomial.support_smul
  have hq : (b2Map σ r - r).support ⊆ p.support :=
    (MvPolynomial.support_sub _ _ _).trans (Finset.union_subset
      ((b2Map_support σ r).subset.trans hs) hs)
  have hr : r.coeff a = 1 := by
    unfold r
    rw [b2_coeff_smul]
    exact inv_mul_cancel₀ (MvPolynomial.mem_support_iff.mp ha)
  refine ⟨V.sub_mem (hV σ r hR) hR, hq, b2_fewer hq ha ?_⟩
  change (b2Map σ r - r).coeff a = 0
  rw [b2_coeff_sub, b2Map_coeff, hr, map_one, sub_self]

private lemma b2_kill {p q : B C} (hs : q.support ⊆ p.support)
    {i : Exp} (hi : i ∈ q.support) :
    (p - (p.coeff i / q.coeff i) • q).support.card < p.support.card := by
  apply b2_fewer _ (hs hi)
  · rw [b2_coeff_sub, b2_coeff_smul,
      div_mul_cancel₀ _ (MvPolynomial.mem_support_iff.mp hi), sub_self]
  · exact (MvPolynomial.support_sub _ _ _).trans
      (Finset.union_subset (Finset.Subset.refl _) (MvPolynomial.support_smul.trans hs))

private lemma b2_descend {V W : Submodule C (B C)} (hV : b2Stable V)
    (hrat : ∀ p : B ℚ, toC p ∈ V → toC p ∈ W) : V ≤ W := by
  classical
  suffices h : ∀ m : ℕ, ∀ p : B C, p ∈ V → p.support.card < m → p ∈ W from
    fun p hp => h _ p hp (Nat.lt_succ_self _)
  intro m
  induction m with
  | zero =>
      intro p _ hn
      exact (Nat.not_lt_zero _ hn).elim
  | succ m ih =>
      intro p hp hn
      by_cases hz : p = 0
      · rw [hz]
        exact W.zero_mem
      obtain ⟨a,ha⟩ := MvPolynomial.support_nonempty.mpr hz
      let r := (p.coeff a)⁻¹ • p
      by_cases hfixed : ∀ σ : b2Aut, b2Map σ r = r
      · obtain ⟨p', hp'⟩ := b2Map_fixed hfixed
        have hr : r ∈ W := by
          rw [← hp']
          exact hrat p' (hp'.symm ▸ (show r ∈ V from V.smul_mem _ hp))
        have he := W.smul_mem (p.coeff a) hr
        simpa only [r, smul_smul, mul_inv_cancel₀ (MvPolynomial.mem_support_iff.mp ha),
          one_smul] using he
      push Not at hfixed
      obtain ⟨σ,hσ⟩ := hfixed
      let q := b2Map σ r - r
      obtain ⟨hv,hs,hlt⟩ := b2_difference hV hp ha σ
      have hw : q ∈ W := ih q hv (hlt.trans_le (Nat.le_of_lt_succ hn))
      obtain ⟨i,hi⟩ := MvPolynomial.support_nonempty.mpr
        (show q ≠ 0 from sub_ne_zero.mpr hσ)
      let c := p.coeff i / q.coeff i
      have hd : p - c • q ∈ W :=
        ih _ (V.sub_mem hp (V.smul_mem _ hv))
          ((b2_kill hs hi).trans_le (Nat.le_of_lt_succ hn))
      exact (sub_add_cancel p (c • q)) ▸ W.add_mem hd (W.smul_mem c hw)

private def b2Over : B ℚ →ₗ[ℚ] B C :=
  (MvPolynomial.mapAlgHom (Algebra.ofId ℚ C)).toLinearMap

private def b2Rat (V : Submodule C (B C)) : Submodule ℚ (B ℚ) :=
  (V.restrictScalars ℚ).comap b2Over

private lemma b2Rat_mem {V : Submodule C (B C)} {p : B ℚ} :
    p ∈ b2Rat V ↔ toC p ∈ V := Iff.rfl

private lemma b2Rank {V : Submodule C (B C)} (hV : b2Stable V)
    [FiniteDimensional ℚ (b2Rat V)] :
    Module.finrank C V ≤ Module.finrank ℚ (b2Rat V) := by
  classical
  let b := Module.finBasis ℚ (b2Rat V)
  let g := b2Over.comp (b2Rat V).subtype
  let x := fun i => g (b i)
  let W := Submodule.span C (Set.range x)
  have hW : FiniteDimensional C W := FiniteDimensional.span_of_finite C (Set.finite_range x)
  have hVW : V ≤ W := by
    apply b2_descend hV
    intro p hp
    let q : b2Rat V := ⟨p,b2Rat_mem.mpr hp⟩
    change g q ∈ W
    rw [← b.sum_repr q, map_sum]
    refine W.sum_mem ?_
    intro i _
    rw [map_smul]
    exact W.smul_of_tower_mem _ (Submodule.subset_span ⟨i,rfl⟩)
  refine (Submodule.finrank_mono hVW).trans ?_
  have hcard := finrank_range_le_card (R := C) x
  rw [Fintype.card_fin] at hcard
  exact hcard


private lemma b2_toC_degree (p : B ℚ) : (toC p).totalDegree = p.totalDegree := by
  unfold toC MvPolynomial.totalDegree
  rw [MvPolynomial.support_map_of_injective p (algebraMap ℚ C).injective]

private lemma b2_map_degree (σ : b2Aut) (p : B C) :
    (b2Map σ p).totalDegree = p.totalDegree := by
  unfold MvPolynomial.totalDegree
  rw [b2Map_support]

private lemma b2_conf (D : ℕ) {n : Path → ℕ} (σ : b2Aut)
    (hn : ∀ w, n (conjugate σ w) = n w) (w : Path) (p : B C) :
    b2Map σ (condAt D n w p) = condAt D n (conjugate σ w) (b2Map σ p) := by
  induction w with
  | root c => exact proj_conj σ D (some c) p
  | push w e ih =>
    simp only [condAt, conjugate, LinearMap.comp_apply, hn]
    refine (lift_conj σ (n w) e (condAt D n w p)).trans ?_
    exact congrArg (lift (n w) (e.map σ)) ih

private lemma b2_invariant (D : ℕ) {T : Finset Path} {n : Path → ℕ}
    {f : B ℚ} {d : ℕ} (hT : ∀ w, w ∈ T ↔ valid f d w)
    (hn : ∀ (σ : b2Aut) (w : Path), n (conjugate σ w) = n w) :
    b2Stable (b2Space D T n) := by
  intro σ p hp
  obtain ⟨hdeg,hp'⟩ := b2Space_mem.mp hp
  refine b2Space_mem.mpr ⟨(b2_map_degree σ p).trans_le hdeg, ?_⟩
  intro w hw
  have hv := (valid_conj σ.symm f d w).mpr ((hT w).mp hw)
  have hq := hp' _ ((hT _).mpr hv)
  rw [← conjugate_symm σ w, hn, ← b2_conf D σ (hn σ)]
  exact (van_conj σ _ _).mpr hq

private lemma b2_qspec {T : Finset Path} {D : ℕ} {n : Path → ℕ}
    {f : B ℚ} {d : ℕ} (hT : ∀ w, w ∈ T ↔ valid f d w) (p : B ℚ) :
    p ∈ b2Rat (b2Space D T n) ↔ p.totalDegree ≤ D ∧
      ∀ w, valid f d w → Van (n w) (condAt D n w (toC p)) := by
  rw [b2Rat_mem, b2Space_mem, b2_toC_degree]
  simp only [hT]

private lemma b2_finite (D : ℕ) (T : Finset Path) (n : Path → ℕ) :
    FiniteDimensional ℚ (b2Rat (b2Space D T n)) := by
  have h : b2Rat (b2Space D T n) ≤ MvPolynomial.restrictTotalDegree (Fin 2) ℚ D := by
    intro p hp
    have hdeg := (b2Space_mem.mp (b2Rat_mem.mp hp)).1
    rw [b2_toC_degree] at hdeg
    exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hdeg
  exact FiniteDimensional.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

private lemma b2_qdim (D : ℕ) {T : Finset Path} {n : Path → ℕ}
    {f : B ℚ} {d : ℕ} (hT : ∀ w, w ∈ T ↔ valid f d w)
    (hn : ∀ (σ : b2Aut) (w : Path), n (conjugate σ w) = n w) :
    Fintype.card (b2Tri (D+1)) ≤
      Module.finrank ℚ (b2Rat (b2Space D T n)) + Fintype.card (b2Index T n) := by
  have := b2_finite D T n
  exact (b2Space_size D T n).trans
    (Nat.add_le_add_right (b2Rank (b2_invariant D hT hn)) _)

private lemma b2_loss (i : ℕ) :
    Fintype.card (b2Tri i) + Fintype.card (b2Tri (i-1)) = i^2 := by
  cases i with
  | zero => simp [b2Tri]
  | succ i =>
    rw [Nat.succ_sub_one]
    nlinarith only [b2Tri_card i, b2Tri_card (i+1)]

private lemma b2_index_sum (T : Finset Path) (n : Path → ℕ) :
    Fintype.card (b2Index T n) + Fintype.card (b2Index T (fun w => n w - 1)) =
    ∑ w ∈ T, (n w)^2 := by
  unfold b2Index
  rw [Fintype.card_sigma, Fintype.card_sigma, ← Finset.sum_add_distrib]
  exact (Finset.sum_congr rfl fun w _ => b2_loss (n w.val)).trans
    (Finset.sum_attach T (fun w => (n w)^2))

private lemma b2_source_sum {d : ℕ} (hd : 3 ≤ d) :
    Fintype.card (b2Tri (d+1+1)) + Fintype.card (b2Tri (d-3+1)) = d^2+d+4 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [show 3+k-3+1 = k+1 by omega]
  nlinarith only [b2Tri_card (3+k+1+1), b2Tri_card (k+1)]

private lemma b2_Xloc (f : B ℚ) (d : ℕ) (w : Path) :
    condAt (d+1) (μ f d) w (toC (MvPolynomial.X 0)) = (loc f d w).Q := by
  induction w with
  | root c => exact proj_x d c
  | push w e ih =>
    rw [condAt, LinearMap.comp_apply, ih]
    rfl

private lemma b2_lowX {f : B ℚ} {d : ℕ} (h : Normal f d) :
    lowJets f d (MvPolynomial.X 0) := by
  refine ⟨?_, ?_⟩
  · rw [MvPolynomial.totalDegree_X]
    omega
  · intro w hw
    rw [b2_Xloc]
    exact (van_valid h hw).2

private lemma b2_pair (W : Submodule ℚ (B ℚ)) [FiniteDimensional ℚ W]
    (h : 2 ≤ Module.finrank ℚ W) :
    ∃ g h : B ℚ, g ∈ W ∧ h ∈ W ∧ LinearIndependent ℚ ![g,h] := by
  let b := Module.finBasis ℚ W
  let v := fun i : Fin 2 => (b (Fin.castLE h i) : B ℚ)
  have hl : LinearIndependent ℚ v :=
    (b.linearIndependent.comp _ (Fin.castLE_injective h)).map' W.subtype W.ker_subtype
  have he : ![v 0, v 1] = v := by
    funext i
    fin_cases i <;> rfl
  exact ⟨v 0, v 1, (b _).property, (b _).property, he.symm ▸ hl⟩

theorem jet_dimension {f : B ℚ} {d : ℕ} (h : Normal f d) :
    (∃ W : Submodule ℚ (B ℚ), d + 3 ≤ Module.finrank ℚ W ∧ MvPolynomial.X 0 ∈ W ∧
      ∀ S ∈ W, lowJets f d S) ∨
    (∃ g h : B ℚ, highJets f d g ∧ highJets f d h ∧ LinearIndependent ℚ ![g,h]) := by
  classical
  obtain ⟨T,ht,hb⟩ := budget h
  let n := μ f d
  let n' := fun w => n w - 1
  let H := b2Rat (b2Space (d-3) T n')
  let W := b2Rat (b2Space (d+1) T n)
  have hW (p : B ℚ) : p ∈ W ↔ lowJets f d p := b2_qspec ht p
  have hH (p : B ℚ) : p ∈ H ↔ highJets f d p := b2_qspec ht p
  by_cases hi : 2 ≤ Module.finrank ℚ H
  · have : FiniteDimensional ℚ H := b2_finite _ _ _
    obtain ⟨g,g',hg,hg',hli⟩ := b2_pair H hi
    exact Or.inr ⟨g,g',(hH g).mp hg,(hH g').mp hg',hli⟩
  refine Or.inl ⟨W, ?_, (hW _).mpr (b2_lowX h), fun p hp => (hW p).mp hp⟩
  have hn : ∀ (σ : b2Aut) (w : Path), n (conjugate σ w) = n w :=
    fun σ w => μ_conj σ f d w
  have hn' : ∀ (σ : b2Aut) (w : Path), n' (conjugate σ w) = n' w :=
    fun σ w => congrArg (· - 1) (hn σ w)
  have lower : Fintype.card (b2Tri (d+1+1)) ≤
      Module.finrank ℚ W + Fintype.card (b2Index T n) := b2_qdim (d+1) ht hn
  have upper : Fintype.card (b2Tri (d-3+1)) ≤
      Module.finrank ℚ H + Fintype.card (b2Index T n') := b2_qdim (d-3) ht hn'
  have hcost : Fintype.card (b2Index T n) + Fintype.card (b2Index T n') ≤ d^2 :=
    (b2_index_sum T n).trans_le hb
  have hsrc := b2_source_sum h.1
  omega

end Blow

namespace Blow

section
variable {M : Type} [Field M] [CharZero M] (ι : C →ₐ[ℚ] M) (D₀ D₁ : Derivation ℚ M M)

private theorem chart_dconst (D : Derivation ℚ M M) (c : C) : D (ι c) = 0 :=
  OAI.NumberTheory.Transcendence.FieldDerivation.deriv_zero_of_isAlgebraic D
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).algHom ι)

theorem chart_jac_root {x : M} (hx : x ≠ 0) (y : M) (c : C) :
    jac D₀ D₁ x⁻¹ (y / x - ι c) = -(x⁻¹ ^ 3 * jac D₀ D₁ x y) := by
  simp only [jac, map_sub, chart_dconst, Derivation.leibniz_inv, Derivation.leibniz_div, smul_eq_mul]
  field_simp
  ring

theorem chart_jac_other {y : M} (hy : y ≠ 0) (x : M) :
    jac D₀ D₁ y⁻¹ (x / y) = y⁻¹ ^ 3 * jac D₀ D₁ x y := by
  simp only [jac, Derivation.leibniz_inv, Derivation.leibniz_div, smul_eq_mul]
  field_simp
  ring

theorem chart_jac_step {u : M} (hu : u ≠ 0) (v : M) (c : C) :
    jac D₀ D₁ u v = u * jac D₀ D₁ u (v / u - ι c) := by
  simp only [jac, map_sub, chart_dconst, Derivation.leibniz_div, smul_eq_mul]
  field_simp
  ring

theorem chart_jac_flip {v : M} (hv : v ≠ 0) (u : M) :
    jac D₀ D₁ u v = -(v * jac D₀ D₁ v (u / v)) := by
  simp only [jac, Derivation.leibniz_div, smul_eq_mul]
  field_simp
  ring

end

end Blow

namespace Blow

section

variable {M : Type} [Field M] [CharZero M]
variable {V : ValuationSubring M} {ι : C →ₐ[ℚ] M} {u v x y : M}

/- Integral coordinates give integral values. Changing both coordinates by elements of the
maximal ideal preserves each polynomial value modulo that ideal. -/
private theorem chart_bound (h : Triv V) (i : C →ₐ[ℚ] M)
    (hu : V.valuation u ≤ 1) (hv : V.valuation v ≤ 1) (P : B C) :
    V.valuation (ev i u v P) ≤ 1 := by
  unfold ev
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.eval₂_C]
    exact v_const_le h i a
  | add p q hp hq =>
    rw [MvPolynomial.eval₂_add]
    exact V.valuation.map_add_le hp hq
  | mul_X p j hp =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Valuation.map_mul]
    refine (mul_le_of_le_one_right zero_le ?_).trans hp
    fin_cases j
    · exact hu
    · exact hv

private theorem chart_diff (h : Triv V) (i : C →ₐ[ℚ] M)
    (hu : V.valuation u ≤ 1) (hv : V.valuation v ≤ 1)
    (hx : V.valuation x ≤ 1) (hy : V.valuation y ≤ 1)
    (h1 : V.valuation (u - x) < 1) (h2 : V.valuation (v - y) < 1) (P : B C) :
    V.valuation (ev i u v P - ev i x y P) < 1 := by
  unfold ev
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.eval₂_C, MvPolynomial.eval₂_C, sub_self, Valuation.map_zero]
    exact zero_lt_one
  | add p q hp hq =>
    rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, add_sub_add_comm]
    exact V.valuation.map_add_lt hp hq
  | mul_X p j hp =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_X]
    have eq (a b c d : M) : a * b - c * d = (a-c) * b + c * (b-d) := by ring
    rw [eq]
    apply V.valuation.map_add_lt
    · rw [Valuation.map_mul]
      refine lt_of_le_of_lt (mul_le_of_le_one_right zero_le ?_) hp
      fin_cases j
      · exact hu
      · exact hv
    · rw [Valuation.map_mul]
      refine lt_of_le_of_lt (mul_le_of_le_one_left zero_le (chart_bound h i hx hy p)) ?_
      fin_cases j
      · exact h1
      · exact h2

private theorem chart_small (h : Triv V)
    (hu : V.valuation u < 1) (hv : V.valuation v < 1)
    {P : B C} (hp : V.valuation (ev ι u v P) < 1) :
    MvPolynomial.constantCoeff P = 0 := by
  have hh := chart_diff h ι hu.le hv.le (x := 0) (y := 0)
    (by rw [Valuation.map_zero]; exact zero_le)
    (by rw [Valuation.map_zero]; exact zero_le)
    (by rwa [sub_zero]) (by rwa [sub_zero]) P
  have ee := V.valuation.map_sub_lt hp hh
  rw [sub_sub_cancel, ev_zero] at ee
  by_contra hne
  exact (v_const_eq h ι hne).not_lt ee

private theorem chart_root_dist (h : Triv V)
    {P : Polynomial C} (hne : P ≠ 0)
    (hp : V.valuation (P.eval₂ ι.toRingHom v) < 1) :
    ∃ c : C, V.valuation (v - ι c) < 1 := by
  by_contra! hbad
  have hprod (s : Multiset C) :
      1 ≤ V.valuation ((s.map (fun a => Polynomial.X - Polynomial.C a)).prod.eval₂
        ι.toRingHom v) := by
    induction s using Multiset.induction_on with
    | empty =>
      rw [Multiset.map_zero, Multiset.prod_zero, Polynomial.eval₂_one, Valuation.map_one]
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval₂_mul, Polynomial.eval₂_sub,
        Polynomial.eval₂_X, Polynomial.eval₂_C, Valuation.map_mul]
      exact one_le_mul_of_one_le_of_one_le (hbad a) ih
  rw [(IsAlgClosed.splits P).eq_prod_roots, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Valuation.map_mul] at hp
  have hlead : V.valuation (ι.toRingHom P.leadingCoeff) = 1 :=
    v_const_eq h ι (Polynomial.leadingCoeff_ne_zero.mpr hne)
  rw [hlead, one_mul] at hp
  exact (hprod P.roots).not_gt hp

private theorem chart_axis (h : Triv V)
    (hu : V.valuation u < 1) (hv : V.valuation v ≤ 1)
    {P : B C} (hp : V.valuation (ev ι u v P) < 1)
    (hne : axisV P ≠ 0) : ∃ c : C, V.valuation (v - ι c) < 1 := by
  have hh := chart_diff h ι hu.le hv (x := 0) (y := v)
    (by rw [Valuation.map_zero]; exact zero_le) hv
    (by rwa [sub_zero]) (by rw [sub_self, Valuation.map_zero]; exact zero_lt_one) P
  apply chart_root_dist h hne
  rw [axis_ev]
  have ee := V.valuation.map_sub_lt hp hh
  rwa [sub_sub_cancel] at ee

private def chart_unit (V : ValuationSubring M) (i : C →ₐ[ℚ] M) (u v : M) (z : Loc) : Prop :=
  max (V.valuation (ev i u v z.P)) (V.valuation (ev i u v z.Q)) = 1

private theorem chart_miss (h : Triv V) (hu : V.valuation u ≤ 1) (hv : V.valuation v ≤ 1)
    {z : Loc} (hm : ¬chart_unit V ι u v z) :
    V.valuation (ev ι u v z.P) < 1 ∧ V.valuation (ev ι u v z.Q) < 1 :=
  max_lt_iff.mp (lt_of_le_of_ne (max_le (chart_bound h ι hu hv z.P)
    (chart_bound h ι hu hv z.Q)) hm)

/- If the pair still vanishes modulo the maximal ideal, factor a nonzero restriction to
the exceptional line to locate a center over the algebraic constants. -/
private theorem chart_center (h : Triv V)
    (hu : V.valuation u < 1) (hv : V.valuation v ≤ 1) (z : C → Loc)
    (ha : axisV (z 0).P ≠ 0 ∨ axisV (z 0).Q ≠ 0)
    (hs : ∀ c, ev ι u (v - ι c) (z c).P = ev ι u v (z 0).P ∧
      ev ι u (v - ι c) (z c).Q = ev ι u v (z 0).Q) :
    chart_unit V ι u v (z 0) ∨ ∃ c, V.valuation (v - ι c) < 1 ∧ (z c).base := by
  by_cases hm : chart_unit V ι u v (z 0)
  · exact Or.inl hm
  right
  obtain ⟨hp,hq⟩ := chart_miss h hu.le hv hm
  obtain ⟨c,hc⟩ := ha.elim (chart_axis h hu hv hp) (chart_axis h hu hv hq)
  refine ⟨c,hc, chart_small h hu hc (ι := ι) ?_, chart_small h hu hc (ι := ι) ?_⟩
  · rwa [(hs c).1]
  · rwa [(hs c).2]

/- Path coordinates are total functions. The predicate chart_defined records every
nonzero denominator needed to verify the identities at the chosen path. -/
private def chart_next (i : C →ₐ[ℚ] M) (a : M × M) : Option C → M × M
  | some c => (a.1, a.2 / a.1 - i c)
  | none => (a.2, a.1 / a.2)

private def chart_pt (i : C →ₐ[ℚ] M) (x y : M) : Path → M × M
  | .root c => (x⁻¹, y / x - i c)
  | .push w e => chart_next i (chart_pt i x y w) e

private def chart_defined (f : B ℚ) (d : ℕ) (i : C →ₐ[ℚ] M) (x y : M) : Path → Prop
  | .root _ => x ≠ 0
  | .push w e => chart_defined f d i x y w ∧ valid f d w ∧
    (chart_next i (chart_pt i x y w) e).1 ≠ 0

private def chart_eligible (f : B ℚ) (d : ℕ) (w : Path) : Prop :=
  w = .root 0 ∨ ∃ z, valid f d z ∧ (w = .push z (some 0) ∨ w = .push z none)

private theorem chart_lift {e : Option C} {a : M × M}
    (hs : (chart_next ι a e).1 ≠ 0) {n : ℕ} {P : B C} (hp : Van n P) :
    (chart_next ι a e).1 ^ n *
      ev ι (chart_next ι a e).1 (chart_next ι a e).2 (lift n e P) =
    ev ι a.1 a.2 P := by
  cases e with
  | some c =>
    change a.1 ≠ 0 at hs
    simp only [chart_next, ev_lift_some ι _ _ c hp, sub_add_cancel, mul_div_cancel₀ _ hs]
  | none =>
    change a.2 ≠ 0 at hs
    simp only [chart_next, ev_lift_none ι _ _ hp, mul_div_cancel₀ _ hs]

private theorem chart_proj (i : C →ₐ[ℚ] M)
    (hx : x ≠ 0) (y : M) (c : C) {n : ℕ} {P : B ℚ} (hp : P.totalDegree ≤ n) :
    ev i x⁻¹ (y / x - i c) (proj n (some c) (toC P)) =
    x⁻¹ ^ n * MvPolynomial.aeval ![x,y] P := by
  rw [ev_proj_some i (inv_ne_zero hx) _ _ hp, sub_add_cancel, one_div,
    inv_inv, div_inv_eq_mul, div_mul_cancel₀ _ hx]

private theorem chart_xpow (i : C →ₐ[ℚ] M) (u v : M) (d : ℕ) :
    ev i u v (MvPolynomial.X 0 ^ d) = u ^ d := by
  rw [ev, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X]
  rfl

variable {f : B ℚ} {d : ℕ} {w : Path}

private def chart_at (i : C →ₐ[ℚ] M) (x y : M) (w : Path) (P : B C) : M :=
  ev i (chart_pt i x y w).1 (chart_pt i x y w).2 P

private theorem chart_at_step {e : Option C}
    (hw : chart_defined f d ι x y (.push w e)) {n : ℕ} {P : B C} (hp : Van n P) :
    (chart_pt ι x y (.push w e)).1 ^ n *
      chart_at ι x y (.push w e) (lift n e P) = chart_at ι x y w P := by
  rw [chart_defined] at hw
  exact chart_lift hw.2.2 hp

private theorem chart_ratio (h : Normal f d) (hw : chart_defined f d ι x y w) :
    chart_at ι x y w (loc f d w).Q ≠ 0 ∧
    chart_at ι x y w (loc f d w).P =
      MvPolynomial.aeval ![x,y] f * chart_at ι x y w (loc f d w).Q := by
  induction w with
  | root c =>
    rw [chart_defined] at hw
    simp only [chart_at, chart_pt, loc, chart_xpow, chart_proj ι hw y c h.2.1.le]
    exact ⟨pow_ne_zero _ (inv_ne_zero hw), mul_comm _ _⟩
  | push w e ih =>
    have hd := hw
    rw [chart_defined] at hd
    obtain ⟨hq,hp⟩ := ih hd.1
    obtain ⟨hpv,hqv⟩ := van_valid h hd.2.1
    have eqp := chart_at_step hw hpv
    have eqq := chart_at_step hw hqv
    change chart_at ι x y (.push w e) (lift (μ f d w) e (loc f d w).Q) ≠ 0 ∧
      chart_at ι x y (.push w e) (lift (μ f d w) e (loc f d w).P) =
        MvPolynomial.aeval ![x,y] f * chart_at ι x y (.push w e) (lift (μ f d w) e (loc f d w).Q)
    constructor
    · intro hh
      rw [hh, mul_zero] at eqq
      exact hq eqq.symm
    · apply mul_left_cancel₀ (pow_ne_zero (μ f d w) hd.2.2)
      rw [← chart_pt, eqp, mul_left_comm, eqq, hp]

private theorem chart_low_eq (h : Normal f d) {S : B ℚ} (hS : lowJets f d S)
    (hw : chart_defined f d ι x y w) :
    MvPolynomial.aeval ![x,y] S * chart_at ι x y w (loc f d w).Q =
    x * chart_at ι x y w (condAt (d+1) (μ f d) w (toC S)) := by
  induction w with
  | root c =>
    rw [chart_defined] at hw
    simp only [chart_at, chart_pt, loc, condAt, chart_xpow, chart_proj ι hw y c hS.1]
    rw [pow_succ', ← mul_assoc x, ← mul_assoc x, mul_inv_cancel₀ hw, one_mul, mul_comm]
  | push w e ih =>
    have hd := hw
    rw [chart_defined] at hd
    have eqq := chart_at_step hw (van_valid h hd.2.1).2
    have eqs := chart_at_step hw (hS.2 w hd.2.1)
    change MvPolynomial.aeval ![x,y] S *
      chart_at ι x y (.push w e) (lift (μ f d w) e (loc f d w).Q) =
        x * chart_at ι x y (.push w e) (lift (μ f d w) e (condAt (d+1) (μ f d) w (toC S)))
    apply mul_left_cancel₀ (pow_ne_zero (μ f d w) hd.2.2)
    rw [← chart_pt, mul_left_comm, eqq, mul_left_comm _ x, eqs, ih hd.1]

private def chart_goal (f : B ℚ) (d : ℕ) (i : C →ₐ[ℚ] M) (x y : M)
    (V : ValuationSubring M) : Prop :=
  ∃ w, chart_eligible f d w ∧ chart_defined f d i x y w ∧
    V.valuation (chart_pt i x y w).1 ≤ 1 ∧ V.valuation (chart_pt i x y w).2 ≤ 1 ∧
    chart_unit V i (chart_pt i x y w).1 (chart_pt i x y w).2 (loc f d w)

private theorem chart_nonzero (h : Normal f d)
    (hw : chart_defined f d ι x y w) (hv : valid f d w)
    (hu : (chart_pt ι x y w).1 = 0) (ht : (chart_pt ι x y w).2 = 0) : False := by
  have hb : (loc f d w).base := by
    cases w with
    | root c => exact hv
    | push z e => exact hv.2
  apply (chart_ratio h hw).1
  rw [chart_at, hu, ht, ev_zero, hb.2, map_zero]

/- The larger coordinate is a nonzero denominator, since the evaluated Q cannot vanish.
On the second patch the ratio is strictly small, so no translation is needed. -/
private theorem chart_push (h : Normal f d) (hV : Triv V)
    (hw : chart_defined f d ι x y w) (hz : valid f d w)
    (hu : V.valuation (chart_pt ι x y w).1 < 1)
    (hv : V.valuation (chart_pt ι x y w).2 < 1) :
    chart_goal f d ι x y V ∨ ∃ e,
      chart_defined f d ι x y (.push w e) ∧ valid f d (.push w e) ∧
      V.valuation (chart_pt ι x y (.push w e)).1 < 1 ∧
      V.valuation (chart_pt ι x y (.push w e)).2 < 1 := by
  let u := (chart_pt ι x y w).1
  let v := (chart_pt ι x y w).2
  rcases le_or_gt (V.valuation v) (V.valuation u) with hl | hl
  · have hne : u ≠ 0 := by
      intro he
      apply chart_nonzero h hw hz he
      apply V.valuation.zero_iff.mp
      exact le_antisymm (hl.trans (le_of_eq ((V.valuation.zero_iff.mpr he)))) zero_le
    have hr : V.valuation (v / u) ≤ 1 := by
      rw [Valuation.map_div]
      exact (div_le_one₀ (V.valuation.pos_iff.mpr hne)).mpr hl
    have hd (c : C) : chart_defined f d ι x y (.push w (some c)) :=
      ⟨hw, hz, hne⟩
    have hc := chart_center (ι := ι) hV hu hr (fun c => loc f d (.push w (some c)))
      (axis_step h hz (some 0)) (by
        intro c
        simp only [loc, step, ev_lift_shift ι _ _ _ c, sub_add_cancel, and_self])
    rcases hc with he | ⟨c,hc,hbase⟩
    · left
      refine ⟨.push w (some 0), Or.inr ⟨w,hz,Or.inl rfl⟩, hd 0, hu.le, ?_, ?_⟩
      · change V.valuation (v / u - ι 0) ≤ 1
        rwa [map_zero, sub_zero]
      · change chart_unit V ι u (v / u - ι 0) _
        rwa [map_zero, sub_zero]
    · exact Or.inr ⟨some c,hd c,⟨hz,hbase⟩,hu,hc⟩
  · have hpos : 0 < V.valuation v := lt_of_le_of_lt zero_le hl
    have hne : v ≠ 0 := V.valuation.pos_iff.mp hpos
    have hr : V.valuation (u / v) < 1 := by
      rw [Valuation.map_div]
      exact (div_lt_one₀ hpos).mpr hl
    have hd : chart_defined f d ι x y (.push w none) := ⟨hw,hz,hne⟩
    by_cases he : chart_unit V ι v (u / v) (loc f d (.push w none))
    · exact Or.inl ⟨.push w none,Or.inr ⟨w,hz,Or.inr rfl⟩,hd,hv.le,hr.le,he⟩
    obtain ⟨hp,hq⟩ := chart_miss hV hv.le hr.le he
    have hb : (loc f d (.push w none)).base :=
      ⟨chart_small hV hv hr hp, chart_small hV hv hr hq⟩
    exact Or.inr ⟨none,hd,⟨hz,hb⟩,hv,hr⟩

private theorem chart_search (h : Normal f d) (hV : Triv V)
    (hw : chart_defined f d ι x y w) (hz : valid f d w)
    (hu : V.valuation (chart_pt ι x y w).1 < 1)
    (hv : V.valuation (chart_pt ι x y w).2 < 1) :
    chart_goal f d ι x y V := by
  generalize he : (loc f d w).weight = n
  induction n using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    rcases chart_push h hV hw hz hu hv with hg | ⟨e,hw',hz',hu',hv'⟩
    · exact hg
    exact ih _ ((weight_lt h hz e).trans_eq he) hw' hz' hu' hv' rfl

private theorem chart_find (h : Normal f d) (i : C →ₐ[ℚ] M) (hV : Triv V)
    (hx : 1 < V.valuation x) (hy : V.valuation y ≤ V.valuation x) :
    chart_goal f d i x y V := by
  have hpos : 0 < V.valuation x := zero_lt_one.trans hx
  have hne : x ≠ 0 := V.valuation.pos_iff.mp hpos
  have hu : V.valuation x⁻¹ < 1 := by
    rw [Valuation.map_inv]
    exact inv_lt_one_of_one_lt₀ hx
  have hr : V.valuation (y / x) ≤ 1 := by
    rw [Valuation.map_div]
    exact (div_le_one₀ hpos).mpr hy
  have hc := chart_center (ι := i) hV hu hr (fun c => loc f d (.root c))
    (Or.inl (axis_root h)) (by
      intro c
      simp only [loc, ev_proj_shift i _ _ _ c, sub_add_cancel, chart_xpow, and_self])
  rcases hc with he | ⟨c,hc,hbase⟩
  · refine ⟨.root 0, Or.inl rfl, hne, hu.le, ?_, ?_⟩
    · change V.valuation (y / x - i 0) ≤ 1
      rwa [map_zero, sub_zero]
    · change chart_unit V i x⁻¹ (y / x - i 0) _
      rwa [map_zero, sub_zero]
  · exact chart_search (w := .root c) (ι := i) (x := x) (y := y) h hV hne hbase hu hc

theorem low_bound {f : B ℚ} {d : ℕ} (h : Normal f d) {S : B ℚ}
    (hS : lowJets f d S) : LowBound f S := by
  intro M _ _ _ V hV x y hx hy hf
  let i : C →ₐ[ℚ] M := IsAlgClosed.lift
  obtain ⟨w,_,hw,hu,hv,hunit⟩ := chart_find h i hV hx hy
  change max (V.valuation (chart_at i x y w (loc f d w).P))
    (V.valuation (chart_at i x y w (loc f d w).Q)) = 1 at hunit
  rw [(chart_ratio h hw).2, Valuation.map_mul, hf, one_mul, max_self] at hunit
  have ee := congrArg V.valuation (chart_low_eq h hS hw)
  rw [Valuation.map_mul, Valuation.map_mul, hunit, mul_one] at ee
  rw [ee]
  exact mul_le_of_le_one_right zero_le (chart_bound hV i hu hv _)

private theorem chart_j_move (D₀ D₁ : Derivation ℚ M M)
    {a : M × M} {e : Option C} (hs : (chart_next ι a e).1 ≠ 0) :
    jac D₀ D₁ a.1 a.2 = (chart_next ι a e).1 *
      jac D₀ D₁ (chart_next ι a e).1 (chart_next ι a e).2 ∨
    jac D₀ D₁ a.1 a.2 = -((chart_next ι a e).1 *
      jac D₀ D₁ (chart_next ι a e).1 (chart_next ι a e).2) := by
  cases e with
  | some c => exact Or.inl (chart_jac_step ι D₀ D₁ (u := a.1) hs a.2 c)
  | none => exact Or.inr (chart_jac_flip D₀ D₁ (v := a.2) hs a.1)

omit [CharZero M] in
/- The Jacobian contributes the one missing power of the exceptional coordinate.
The change of sign on the second patch leaves the valuation unchanged. -/
private theorem chart_high_val {m : ℕ} (hm : 0 < m)
    {s a b c p q r g : M} (hs : s ≠ 0) (hq : s ^ m * q = p)
    (hg : s ^ (m - 1) * g = r) (hj : a = s * b ∨ a = -(s * b))
    (ha : a ≠ 0) (hi : V.valuation (c * p) = V.valuation (a * r)) :
    b ≠ 0 ∧ V.valuation (c * q) = V.valuation (b * g) := by
  have hv : V.valuation (a * r) = V.valuation (s * b * r) := by
    rcases hj with hp | hp
    · rw [hp]
    · rw [hp, neg_mul, Valuation.map_neg]
  constructor
  · intro hb
    rcases hj with hp | hp
    · exact ha (hp.trans (by rw [hb,mul_zero]))
    · exact ha (hp.trans (by rw [hb,mul_zero,neg_zero]))
  · apply mul_left_cancel₀ (V.valuation.ne_zero_iff.mpr (pow_ne_zero m hs))
    rw [← Valuation.map_mul, ← Valuation.map_mul, mul_left_comm, hq, hi, hv, ← hg]
    have em : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
    have ep : s ^ m = s ^ (m - 1) * s := by rw [← pow_succ, ← em]
    rw [ep]
    congr 1
    ring

private theorem chart_high_eq (h : Normal f d) {g : B ℚ} (hg : highJets f d g)
    (hw : chart_defined f d ι x y w) (V : ValuationSubring M)
    {D₀ D₁ : Derivation ℚ M M} (hj : jac D₀ D₁ x y = 1) :
    jac D₀ D₁ (chart_pt ι x y w).1 (chart_pt ι x y w).2 ≠ 0 ∧
    V.valuation (MvPolynomial.aeval ![x,y] g * chart_at ι x y w (loc f d w).Q) =
    V.valuation (jac D₀ D₁ (chart_pt ι x y w).1 (chart_pt ι x y w).2 *
      chart_at ι x y w (condAt (d-3) (fun z => μ f d z - 1) w (toC g))) := by
  induction w with
  | root c =>
    rw [chart_defined] at hw
    simp only [chart_at, chart_pt, loc, condAt, chart_xpow, chart_proj ι hw y c hg.1,
      chart_jac_root ι D₀ D₁ hw y c, hj, mul_one]
    refine ⟨neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero hw)), ?_⟩
    rw [neg_mul, Valuation.map_neg, ← mul_assoc, ← pow_add, Nat.add_sub_of_le h.1, mul_comm]
  | push w e ih =>
    have hd := hw
    rw [chart_defined] at hd
    obtain ⟨hjne,he⟩ := ih hd.1
    exact chart_high_val (μ_pos h hd.2.1) hd.2.2
      (chart_at_step hw (van_valid h hd.2.1).2)
      (chart_at_step hw (hg.2 w hd.2.1)) (chart_j_move D₀ D₁ hd.2.2) hjne he

private theorem chart_high_bound (h : Normal f d) {g : B ℚ} (hg : highJets f d g)
    (hw : chart_defined f d ι x y w) (hV : Triv V)
    (hu : V.valuation (chart_pt ι x y w).1 ≤ 1)
    (hv : V.valuation (chart_pt ι x y w).2 ≤ 1)
    {D₀ D₁ : Derivation ℚ M M} (hj : jac D₀ D₁ x y = 1) :
    jac D₀ D₁ (chart_pt ι x y w).1 (chart_pt ι x y w).2 ≠ 0 ∧
    V.valuation (MvPolynomial.aeval ![x,y] g * chart_at ι x y w (loc f d w).Q) ≤
    V.valuation (jac D₀ D₁ (chart_pt ι x y w).1 (chart_pt ι x y w).2) := by
  obtain ⟨hne,he⟩ := chart_high_eq h hg hw V hj
  refine ⟨hne, ?_⟩
  rw [he, Valuation.map_mul]
  exact mul_le_of_le_one_right zero_le (chart_bound hV ι hu hv _)

private def chart_pass (f g k : B ℚ) (x y : M) (D₀ D₁ : Derivation ℚ M M)
    (V : ValuationSubring M) (i : C →ₐ[ℚ] M) (u v : M) (P Q : B C) : Prop :=
  V.valuation u ≤ 1 ∧ V.valuation v ≤ 1 ∧
    max (V.valuation (ev i u v P)) (V.valuation (ev i u v Q)) = 1 ∧
    ev i u v Q ≠ 0 ∧ ev i u v P = MvPolynomial.aeval ![x,y] f * ev i u v Q ∧
    jac D₀ D₁ u v ≠ 0 ∧
    V.valuation (MvPolynomial.aeval ![x,y] g * ev i u v Q) ≤ V.valuation (jac D₀ D₁ u v) ∧
    V.valuation (MvPolynomial.aeval ![x,y] k * ev i u v Q) ≤ V.valuation (jac D₀ D₁ u v)

variable {g k : B ℚ} {D₀ D₁ : Derivation ℚ M M}

private theorem chart_pass_main (h : Normal f d) (hg : highJets f d g) (hk : highJets f d k)
    (i : C →ₐ[ℚ] M) (hj : jac D₀ D₁ x y = 1) (hV : Triv V)
    (hx : 1 < V.valuation x) (hy : V.valuation y ≤ V.valuation x) :
    ∃ w, chart_eligible f d w ∧ chart_pass f g k x y D₀ D₁ V i
      (chart_pt i x y w).1 (chart_pt i x y w).2 (loc f d w).P (loc f d w).Q := by
  obtain ⟨w,he,hw,hu,hv,huv⟩ := chart_find h i hV hx hy
  obtain ⟨hq,hp⟩ := chart_ratio h hw
  obtain ⟨hne,hg'⟩ := chart_high_bound h hg hw hV hu hv hj
  exact ⟨w,he,hu,hv,huv,hq,hp,hne,hg',(chart_high_bound h hk hw hV hu hv hj).2⟩

private theorem chart_toC (i : C →ₐ[ℚ] M) (x y : M) (p : B ℚ) :
    ev i x y (toC p) = MvPolynomial.aeval ![x,y] p := by
  have hi : i.toRingHom.comp (algebraMap ℚ C) = algebraMap ℚ M := i.comp_algebraMap
  rw [ev, toC, MvPolynomial.eval₂_map, hi, MvPolynomial.aeval_def]

private theorem chart_pass_affine (f g k : B ℚ) (i : C →ₐ[ℚ] M)
    (hj : jac D₀ D₁ x y = 1) (hV : Triv V)
    (hx : V.valuation x ≤ 1) (hy : V.valuation y ≤ 1) :
    chart_pass f g k x y D₀ D₁ V i x y (toC f) 1 := by
  have hb (p : B ℚ) : V.valuation (MvPolynomial.aeval ![x,y] p) ≤ 1 := by
    rw [← chart_toC i]
    exact chart_bound hV i hx hy _
  have hq : ev i x y 1 = 1 := MvPolynomial.eval₂_one _ _
  unfold chart_pass
  rw [hq, chart_toC, hj, Valuation.map_one, max_eq_right (hb f), mul_one, mul_one, mul_one]
  exact ⟨hx,hy,rfl,one_ne_zero,rfl,one_ne_zero,hb g,hb k⟩

private theorem chart_other_proj (i : C →ₐ[ℚ] M) (hy : y ≠ 0) (x : M)
    {n : ℕ} {p : B ℚ} (hp : p.totalDegree ≤ n) :
    ev i y⁻¹ (x / y) (proj n none (toC p)) =
    y⁻¹ ^ n * MvPolynomial.aeval ![x,y] p := by
  rw [ev_proj_none i (inv_ne_zero hy) _ hp, one_div, inv_inv, div_inv_eq_mul,
    div_mul_cancel₀ _ hy]

private theorem chart_pass_other (h : Normal f d)
    (hg : highJets f d g) (hk : highJets f d k)
    (i : C →ₐ[ℚ] M) (hj : jac D₀ D₁ x y = 1) (hV : Triv V)
    (hy : 1 < V.valuation y) (hx : V.valuation x < V.valuation y) :
    chart_pass f g k x y D₀ D₁ V i y⁻¹ (x / y)
      (proj d none (toC f)) (MvPolynomial.X 0 ^ d) := by
  have hpos : 0 < V.valuation y := zero_lt_one.trans hy
  have hne := V.valuation.pos_iff.mp hpos
  have hu : V.valuation y⁻¹ < 1 := by
    rw [Valuation.map_inv]
    exact inv_lt_one_of_one_lt₀ hy
  have hv : V.valuation (x / y) < 1 := by
    rw [Valuation.map_div]
    exact (div_lt_one₀ hpos).mpr hx
  have hP : V.valuation (ev i y⁻¹ (x / y) (proj d none (toC f))) = 1 := by
    apply le_antisymm (chart_bound hV i hu.le hv.le _)
    by_contra! hn
    exact one_ne_zero ((proj_none_unit h).symm.trans (chart_small hV hu hv hn))
  have hQ := chart_bound hV i hu.le hv.le (MvPolynomial.X 0 ^ d)
  have hb (p : B ℚ) (hp : highJets f d p) :
      V.valuation (MvPolynomial.aeval ![x,y] p * y⁻¹ ^ d) ≤ V.valuation (y⁻¹ ^ 3) := by
    have he : MvPolynomial.aeval ![x,y] p * y⁻¹ ^ d =
        y⁻¹ ^ 3 * ev i y⁻¹ (x / y) (proj (d-3) none (toC p)) := by
      rw [chart_other_proj i hne x hp.1, ← mul_assoc, ← pow_add, Nat.add_sub_of_le h.1,
        mul_comm]
    rw [he, Valuation.map_mul]
    exact mul_le_of_le_one_right zero_le (chart_bound hV i hu.le hv.le _)
  unfold chart_pass
  rw [hP, max_eq_left hQ, chart_xpow, chart_other_proj i hne x h.2.1.le,
    chart_jac_other D₀ D₁ hne x, hj, mul_one]
  exact ⟨hu.le, hv.le, rfl, pow_ne_zero _ (inv_ne_zero hne), mul_comm _ _,
    pow_ne_zero _ (inv_ne_zero hne), hb _ hg, hb _ hk⟩

private theorem chart_emb (p : B ℚ) :
    MvPolynomial.aeval ![liftK XX,liftK YY] p = liftK (emb p) := by
  have h : (MvPolynomial.aeval ![liftK XX,liftK YY] : B ℚ →ₐ[ℚ] L).toRingHom =
      liftK.comp emb := by
    apply MvPolynomial.ringHom_ext
    · intro q
      have e : (algebraMap ℚ L) = (liftK.comp emb).comp MvPolynomial.C :=
        Subsingleton.elim _ _
      change MvPolynomial.aeval ![liftK XX,liftK YY] (MvPolynomial.C q) = _
      rw [MvPolynomial.aeval_C, e]
      rfl
    · intro j
      change MvPolynomial.aeval ![liftK XX,liftK YY] (MvPolynomial.X j : B ℚ) = _
      rw [MvPolynomial.aeval_X]
      fin_cases j <;> rfl
  exact DFunLike.congr_fun h p

private theorem chart_mem (i : C →ₐ[ℚ] L) (w : Path) :
    (chart_pt i (liftK XX) (liftK YY) w).1 ∈ IntermediateField.adjoin K (Set.range i) ∧
    (chart_pt i (liftK XX) (liftK YY) w).2 ∈ IntermediateField.adjoin K (Set.range i) := by
  let E := IntermediateField.adjoin K (Set.range i)
  have hc (c : C) : i c ∈ E := IntermediateField.subset_adjoin K _ ⟨c,rfl⟩
  induction w with
  | root c =>
    exact ⟨E.inv_mem (E.algebraMap_mem XX),
      E.sub_mem (E.div_mem (E.algebraMap_mem YY) (E.algebraMap_mem XX)) (hc c)⟩
  | push w e ih =>
    cases e with
    | none => exact ⟨ih.2, E.div_mem ih.1 ih.2⟩
    | some c => exact ⟨ih.1, E.sub_mem (E.div_mem ih.2 ih.1) (hc c)⟩

private def chart_main (f : B ℚ) (d : ℕ) (i : C →ₐ[ℚ] L) (w : Path) : Chart i :=
  ⟨(chart_pt i (liftK XX) (liftK YY) w).1,
   (chart_pt i (liftK XX) (liftK YY) w).2, (loc f d w).P, (loc f d w).Q,
   (chart_mem i w).1, (chart_mem i w).2⟩

private def chart_affine (f : B ℚ) (i : C →ₐ[ℚ] L) : Chart i :=
  ⟨liftK XX, liftK YY, toC f, 1, IntermediateField.algebraMap_mem _ XX,
    IntermediateField.algebraMap_mem _ YY⟩

private def chart_other (f : B ℚ) (d : ℕ) (i : C →ₐ[ℚ] L) : Chart i :=
  ⟨(liftK YY)⁻¹, liftK XX / liftK YY, proj d none (toC f), MvPolynomial.X 0 ^ d,
    IntermediateField.inv_mem _ (IntermediateField.algebraMap_mem _ YY),
    IntermediateField.div_mem _ (IntermediateField.algebraMap_mem _ XX)
      (IntermediateField.algebraMap_mem _ YY)⟩

/- Only unshifted terminal charts are needed, two for each valid center, in addition to
the three original charts. The resulting menu is independent of the valuation. -/
private theorem chart_list (h : Normal f d) (i : C →ₐ[ℚ] L) :
    ∃ T : Finset (Chart i),
      chart_affine f i ∈ T ∧ chart_other f d i ∈ T ∧
      ∀ w, chart_eligible f d w → chart_main f d i w ∈ T := by
  classical
  obtain ⟨U,hU,_⟩ := budget h
  let A := U.image (fun w => chart_main f d i (.push w (some 0)))
  let B := U.image (fun w => chart_main f d i (.push w none))
  let T := insert (chart_affine f i) (insert (chart_other f d i)
    (insert (chart_main f d i (.root 0)) (A ∪ B)))
  refine ⟨T, Finset.mem_insert_self _ _,
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_⟩
  intro w hw
  apply Finset.mem_insert_of_mem
  apply Finset.mem_insert_of_mem
  rcases hw with rfl | ⟨z,hz,rfl | rfl⟩
  · exact Finset.mem_insert_self _ _
  · apply Finset.mem_insert_of_mem
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ ((hU z).mpr hz))
  · apply Finset.mem_insert_of_mem
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ((hU z).mpr hz))

theorem high_charts {f : B ℚ} {d : ℕ} (h : Normal f d) {g k : B ℚ}
    (hg : highJets f d g) (hk : highJets f d k) : HasCharts f g k := by
  intro i D₀ D₁ hs
  have hj : jac D₀ D₁ (liftK XX) (liftK YY) = 1 := by
    rw [jac, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, one_mul, zero_mul, sub_zero]
  obtain ⟨T,ha,ho,hm⟩ := chart_list h i
  refine ⟨T,?_⟩
  intro V hV
  rw [← chart_emb f, ← chart_emb g, ← chart_emb k]
  change ∃ c ∈ T,
    chart_pass f g k (liftK XX) (liftK YY) D₀ D₁ V i c.u c.v c.P c.Q
  by_cases hx : V.valuation (liftK XX) ≤ 1
  · by_cases hy : V.valuation (liftK YY) ≤ 1
    · exact ⟨_,ha,chart_pass_affine f g k i hj hV hx hy⟩
    · exact ⟨_,ho,chart_pass_other h hg hk i hj hV (lt_of_not_ge hy)
        (lt_of_le_of_lt hx (lt_of_not_ge hy))⟩
  have hx' := lt_of_not_ge hx
  rcases le_or_gt (V.valuation (liftK YY)) (V.valuation (liftK XX)) with hy | hy
  · obtain ⟨w,hw,hpass⟩ := chart_pass_main h hg hk i hj hV hx' hy
    exact ⟨_,hm w hw,hpass⟩
  · exact ⟨_,ho,chart_pass_other h hg hk i hj hV (hx'.trans hy) hy⟩

end

end Blow

theorem resolve_plane (f : B ℚ) (d : ℕ) (h : Normal f d) :
    Nonempty (Low f d) ∨ Nonempty (High f d) := by
  rcases Blow.jet_dimension h with ⟨W, hdim, hx, hw⟩ | ⟨g, k, hg, hk, hli⟩
  · exact Or.inl ⟨⟨W, hdim, hx, fun S hS => (hw S hS).1,
      fun S hS => Blow.low_bound h (hw S hS)⟩⟩
  · exact Or.inr ⟨⟨g, k, hg.1, hk.1, hli, Blow.high_charts h hg hk⟩⟩

end Paired
