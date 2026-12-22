import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A010MarkedArithmetic
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A061Waves
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A062Direct
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A064Transport

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.LocalLift.Orbit
/-! # Polynomial lift problems

We distinguish the group of trajectories from the compact space in
which their values are read. The target is an ambient group of
trajectories. In particular the target of a subgroup child can still
be represented in the same group as its parent.
-/

noncomputable section
noncomputable section
open Finset
namespace ArrayChowla.LocalLift
open scoped BigOperators
open LocalSieve
open Transport (Action)
open Minimax (length Exceptions fraction)

universe u v w w'
variable {G : Type v} {J : Type w} {J' : Type w'} {X Y : Type u}
  [Group G] [Group J] [Group J']

structure Orbit (G J X : Type*) [Group G] [Group J] where
  π : J →* G
  read : J → ℕ → X
  d : X → X → ℝ
  nonneg : ∀ x y, 0 ≤ d x y

namespace Orbit

def problem (D : Orbit G J X) (L : Action G) (g : G) (N Q : ℕ) : Problem where
  X := X
  allowed := Allowed N Q D.d
  globalLifts := {u | ∃ h, D.π h = g ∧ D.read h = u}
  localLifts p b := {u | ∃ h, D.π h = L p b g ∧ D.read h = u}

variable {D : Orbit G J X} {D' : Orbit G J' Y}
  {N Q K p : ℕ} {g : G} {L : Action G} {b : Fin p} {ε δ : ℝ}

/-- The base case needs only injectivity on the original source and one
known lift of `g`. Existence of an inverse homomorphism is unnecessary. -/
theorem terminal {S : Finset ℕ} (h : J) (hh : D.π h = g)
    (inj : Function.Injective D.π) (l : Action J)
    (nat : ∀ (p : S) (b : Fin p.val), D.π (l p b h) = L p b g)
    (res : ∀ (p : S) (b : Fin p.val) (i : ℕ), D.read (l p b h) i = D.read h (b.val+p.val*i))
    (sieve : ∃ E : Exceptions S, fraction S.card E ≤ δ ∧
      ∀ (p : S) b, b ∉ E p → ∀ F, Allowed N Q D.d F →
        (𝔼 i ∈ range (length N b), (F (b.val+p.val*i) (D.read h (b.val+p.val*i))).re)
          ≤ overall N F (D.read h) + ε) :
    (D.problem L g N Q).Holds S N ε δ := by
  obtain ⟨E,hE,he⟩ := sieve
  refine ⟨E,hE,?_⟩
  rintro p b hb F hF - ⟨h',hh',rfl⟩ a ha
  have hq := inj (hh'.trans (nat p b).symm)
  subst h'
  specialize he p b hb F hF
  simp_rw [res p b]
  exact he.trans (add_le_add (ha (D.read h) ⟨h,hh,rfl⟩) le_rfl)

/-- A time-dependent change of variables. It implements a local
equality of values and sends every child trajectory to a global lift.
The changed family gets a period multiplied by `r`. -/
theorem change {M r : ℕ} (F : ℕ → X → ℂ) (hF : Allowed N Q D.d F)
    (φ : ℕ → Y → X) (hr : 0 < r) (hd : Distortion N r M D.d D'.d φ)
    (hsize : Q * r ≤ K) (hLip : Q * (M+1) ≤ K)
    (g' : G) (h : J) (h' : J') (hh' : D'.π h' = L p b g')
    (hl : ∀ i < length N b, φ (b.val+p*i) (D'.read h' i) = D.read h i)
    (hg : ∀ u, D'.π u = g' → ∃ v, D.π v = g ∧ ∀ n < N, φ n (D'.read u n) = D.read v n)
    (hε : 0 ≤ ε) :
    (D.problem L g N Q).Transfer (D'.problem L g' N K) N b F (D.read h) ε := by
  refine ⟨_,pullback hF φ hr D'.nonneg hd hsize hLip,_,⟨h',hh',rfl⟩,?_,?_⟩
  · refine le_add_of_le_of_nonneg (le_of_eq ?_) hε
    exact expect_congr rfl (fun i hi => by rw [← hl i (mem_range.mp hi)])
  · rintro a ha - ⟨u,hu,rfl⟩
    obtain ⟨v,hv,h⟩ := hg u hu
    refine (le_of_eq ?_).trans (ha (D.read v) ⟨v,hv,rfl⟩)
    exact expect_congr rfl (fun n hn => by rw [← h n (mem_range.mp hn)])

end Orbit
end ArrayChowla.LocalLift
end
end

-- Chowla.LocalLift.Affine
/-! # Extending a rational factor without a prime-sized denominator

Only the cosets of the residual kernel trajectory need agree. An affine
map on natural indices with positive or zero integral coefficients is
enough. Its coefficients can even be chosen below the original period.
-/

noncomputable section
noncomputable section

namespace ArrayChowla.LocalLift

theorem affine_inv {p q : ℕ} (hp : Nat.Prime p) (hq : 0 < q)
    (hqp : q < p) (b : ℕ) :
    ∃ a < q, ∃ c < q, ∀ i : ℕ, a*(b+p*i)+c ≡ i [MOD q] := by
  have hc : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr
    (fun h => hqp.not_ge (Nat.le_of_dvd hq h))
  have : NeZero q := ⟨hq.ne'⟩
  let u := (p : ZMod q)⁻¹
  let v := -(u*b)
  refine ⟨u.val,u.val_lt,v.val,v.val_lt,fun i => ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val]
  have hu : u * p = 1 := (mul_comm ..).trans (ZMod.coe_mul_inv_eq_one p hc)
  rw [mul_add,← mul_assoc,hu,one_mul]
  unfold v
  ring

namespace Orbit
open Transport (Action)

variable {G J X : Type*} [Group G] [Group J]

/-- Readout of a polynomial trajectory against a right lattice. We
only need functoriality of integer reindexing, and that equality of
cosets is preserved by left multiplication at the same index. -/
structure Affine (D : Orbit G J X) (L : Action G) where
  reindex : ℕ → ℕ → J →* J
  read : ∀ a c h n, D.read (reindex a c h) n = D.read h (a*n+c)
  kernel : ∀ a c h, D.π h = 1 → D.π (reindex a c h) = 1
  proj : ∀ (p : ℕ) (b : Fin p) h, D.π (reindex p b h) = L p b (D.π h)
  left : ∀ u h k n, D.read h n = D.read k n → D.read (u*h) n = D.read (u*k) n

namespace Affine
variable {D : Orbit G J X} {L : Action G} (s : Affine D L) {p : ℕ} (b : Fin p)

def line : J →* J := s.reindex p b

@[simp] lemma read_line (u : J) (i : ℕ) :
    D.read (s.line b u) i = D.read u (b.val+p*i) := by
  rw [line,s.read,add_comm]

@[simp] lemma proj_line (u : J) : D.π (s.line b u) = L p b (D.π u) := s.proj p b u

/-- The smooth extension is the inverse affine substitution. The
projected identity follows from injectivity of the base restriction. -/
theorem smooth {a : J} {A : G} {bound : J → Prop}
    (ha : D.π a = L p b A) (hinj : Function.Injective (L p b))
    (back : ∃ a', s.line b a' = a ∧ bound a') :
    ∃ a', D.π a' = A ∧ s.line b a' = a ∧ bound a' := by
  obtain ⟨a',ha',hb⟩ := back
  exact ⟨a',hinj (by rw [← s.proj_line,ha',ha]),ha',hb⟩

/-- The right factor is first divided by the restriction of a rational
global lift. The affine inverse is used only on this kernel residual. -/
theorem rational {r : J} {R : G} {bound : J → Prop}
    (hp : Nat.Prime p) (hr : D.π r = L p b R)
    (r₀ : J) (hr₀ : D.π r₀ = R)
    (u : J) (hu : (s.line b r₀)⁻¹ * r = u)
    {q : ℕ} (hq : 0 < q) (hqp : q < p)
    (period : ∀ n m, n ≡ m [MOD q] → D.read u n = D.read u m)
    (hb : ∀ a < q, ∀ c < q, bound (r₀ * s.reindex a c u)) :
    ∃ r', D.π r' = R ∧ (∀ i, D.read (s.line b r') i = D.read r i) ∧ bound r' := by
  obtain ⟨a,ha,c,hc,hac⟩ := affine_inv hp hq hqp b.val
  have hker : D.π u = 1 := by
    rw [← hu,map_mul,map_inv,s.proj_line,hr₀,hr,inv_mul_cancel]
  refine ⟨r₀ * s.reindex a c u,?_,?_,hb a ha c hc⟩
  · rw [map_mul,hr₀,s.kernel _ _ _ hker,mul_one]
  intro i
  rw [map_mul]
  have hu' : s.line b r₀ * u = r := by rw [← hu,mul_inv_cancel_left]
  refine Eq.trans ?_ (congrArg (fun h => D.read h i) hu')
  apply s.left
  rw [s.read_line,s.read]
  exact period _ _ (hac i)

end Affine
end Orbit
end ArrayChowla.LocalLift
end
end

-- Chowla.LocalLift.Adjustment
/-! # Adjusting the projected factors

The middle factor is moved by elements of the subgroup on its two sides.
The lifts of the residual pair do not have to be homomorphic in the pair.
-/

noncomputable section
noncomputable section

namespace ArrayChowla.LocalLift
open Transport (Bound rem)

variable {G J K : Type*} [Group G] [Group J] [Group K]
  {π : J →* G} {ι : K →* J} {loc new : Bound J} {res : Bound G}

/-- Left and right discrepancies have lifts with the requisite bounds
on the corrected outer pair. -/
def Adjusts (π : J →* G) (ι : K →* J) (loc : Bound J) (res : Bound G)
    (new : Bound J) : Prop :=
  ∀ a r, loc a r → ∀ x ∈ (π.comp ι).range, ∀ y ∈ (π.comp ι).range,
    res x y → ∃ u v, π (ι u) = x ∧ π (ι v) = y ∧
      new (a * ι u) ((ι v)⁻¹ * r)

lemma adjusts_of_lift (bound : Bound K)
    (lift : ∀ x ∈ (π.comp ι).range, ∀ y ∈ (π.comp ι).range, res x y →
      ∃ u v, π (ι u) = x ∧ π (ι v) = y ∧ bound u v)
    (combine : ∀ a r, loc a r → ∀ u v, bound u v → new (a * ι u) ((ι v)⁻¹ * r)) :
    Adjusts π ι loc res new := by
  intro a r h x hx y hy hb
  obtain ⟨u,v,hu,hv,hb⟩ := lift x hx y hy hb
  exact ⟨u,v,hu,hv,combine _ _ h _ _ hb⟩

theorem remainder_mem (π : J →* G) (ι : K →* J)
    {a r : J} {k : K} {z : G} (h : π (a * ι k * r) = z) :
    rem z (π a,π r) ∈ (π.comp ι).range := by
  refine ⟨k,?_⟩
  rw [← h]
  simp [rem, mul_assoc]

theorem Adjusts.matching (adj : Adjusts π ι loc res new)
    {a r : J} {k : K} {g : G} {l : G →* G} {z : G × G}
    (h : π (a * ι k * r) = l g) (ha : loc a r)
    (hx : (π a)⁻¹ * l z.1 ∈ (π.comp ι).range)
    (hy : π r * (l z.2)⁻¹ ∈ (π.comp ι).range)
    (hr : res ((π a)⁻¹ * l z.1) (π r * (l z.2)⁻¹)) :
    ∃ (a' : J) (k' : K) (r' : J), new a' r' ∧
      π a' = l z.1 ∧ π (ι k') = l (rem g z) ∧ π r' = l z.2 ∧
      a' * ι k' * r' = a * ι k * r := by
  obtain ⟨u,v,hu,hv,hnew⟩ := adj a r ha _ hx _ hy hr
  refine ⟨a * ι u,u⁻¹ * k * v,(ι v)⁻¹ * r,hnew,?_,?_,?_,?_⟩
  · rw [map_mul,hu]; group
  · simp only [rem,map_mul,map_inv,hu,hv]
    rw [← h,map_mul,map_mul]
    group
  · rw [map_mul,map_inv,hv]; group
  · rw [map_mul,map_mul,map_inv]
    group

end ArrayChowla.LocalLift
end
end

-- Chowla.LocalLift.Central
/-! # Passing through a central quotient

The only averaging property used for the global comparison is that a
single constant translate dominates the averaged test along a fixed
global trajectory. The chosen translate may depend on that trajectory.
-/

noncomputable section
noncomputable section
open Finset
namespace ArrayChowla.LocalLift
open scoped BigOperators
open LocalSieve
open Transport (Action)
open Minimax (length)

universe u
variable {G J J' : Type*} {X Y : Type u}
  [Group G] [Group J] [Group J']
  {N Q K p M : ℕ} {g : G} {L : Action G} {b : Fin p} {ε : ℝ}

namespace Orbit

variable {D : Orbit G J X} {D' : Orbit G J' Y}

structure Central (D : Orbit G J X) (D' : Orbit G J' Y) (M : ℕ) where
  map : J →* J'
  onto : Function.Surjective map
  proj : ∀ h, D'.π (map h) = D.π h
  q : X → Y
  agrees : ∀ h n, D'.read (map h) n = q (D.read h n)
  metric : QuotientMetric M D.d D'.d q

theorem Central.transfer (c : Central D D' M) (hk : Q * (M+1) ≤ K)
    (F A : ℕ → X → ℂ) (hA : Allowed N Q D.d A)
    (invariant : ∀ n < N, ∀ x y, c.q x = c.q y → A n x = A n y)
    (translate : ∀ u, D.π u = g → ∃ v, D.π v = g ∧ overall N A (D.read u) ≤ overall N F (D.read v))
    (h : J) (hh : D.π h = L p b g)
    (hgap : along N b F (D.read h) ≤ along N b A (D.read h) + ε) :
    (D.problem L g N Q).Transfer (D'.problem L g N K) N b F (D.read h) ε := by
  classical
  have hq : Function.Surjective c.q := by
    intro x
    obtain ⟨a,_,ha,_,_⟩ := c.metric x x 1 zero_lt_one
    exact ⟨a,ha⟩
  let G' := fun n y => A n (Function.surjInv hq y)
  have he : ∀ n < N, ∀ x, G' n (c.q x) = A n x :=
    fun n hn x => invariant n hn _ _ (Function.surjInv_eq hq _)
  have hag (n : ℕ) (hn : n < N) (u : J) (i : ℕ) :
      G' n (D'.read (c.map u) i) = A n (D.read u i) := by
    rw [c.agrees]
    exact he n hn _
  refine ⟨G',quotient c.q G' hA he c.metric D'.nonneg hk,
    D'.read (c.map h),⟨c.map h,(c.proj h).trans hh,rfl⟩,?_,?_⟩
  · refine hgap.trans_eq (congrArg (· + ε) ?_)
    exact expect_congr rfl fun i hi =>
      congrArg Complex.re (hag _ (Minimax.lt_length.mp (mem_range.mp hi)) h i).symm
  · rintro a ha - ⟨u',hu',rfl⟩
    obtain ⟨u,rfl⟩ := c.onto u'
    obtain ⟨v,hv,hle⟩ := translate u ((c.proj u).symm.trans hu')
    refine (le_of_eq ?_).trans (hle.trans (ha (D.read v) ⟨v,hv,rfl⟩))
    exact expect_congr rfl fun n hn => congrArg Complex.re (hag n (mem_range.mp hn) u n)

end Orbit
end ArrayChowla.LocalLift
end
end

-- Chowla.LocalLift.Factor
/-! # From finite transport in the base to finite children upstairs

The branch here is associated to one possible subgroup. The control
of its projected factorization builds a fixed list of global pairs.
Each global pair can then use an independent list of lattice children.
-/

noncomputable section
noncomputable section
open Finset
namespace ArrayChowla.LocalLift.Orbit
open Transport (Action Bound Controlled rem)
open Law (primes)

universe u
variable {G J K : Type*} {X Y : Type u}
  [Group G] [Group J] [Group K]
  {N Q P T c m W : ℕ} {g : G} {L : Action G} {ε : ℝ}
  {D : Orbit G J X} {ι : K →* J} {A : Problem.{u} → Prop}
  {loc new : Bound J} {base out res : Bound G}

/-- The subgroup `ι` and the local size bound are specified before
the local test is chosen. Any witness of factorization can be used. -/
def factors (D : Orbit G J X) (L : Action G) (g : G) (N Q : ℕ)
    (ι : K →* J) (loc : Bound J) : (D.problem L g N Q).Case :=
  fun p b _F u => ∃ a k r, loc a r ∧ D.π (a * ι k * r) = L p b g ∧
    D.read (a * ι k * r) = u

/-- Each fixed pair `z` has at most `W` children. The index of the
chosen child can depend on every part of the corrected factorization. -/
def Children (D : Orbit G J X) (L : Action G) (g : G) (N Q P : ℕ)
    (ι : K →* J) (new : Bound J) (ε : ℝ) (W : ℕ) (A : Problem.{u} → Prop)
    (z : G × G) : Prop :=
  ∃ S : Finset Problem.{u}, S.card ≤ W ∧ (∀ D' ∈ S, A D') ∧
    ∀ p ∈ primes P, ∀ (b : Fin p) (a : J) (k : K) (r : J), new a r →
      D.π a = L p b z.1 → D.π (ι k) = L p b (rem g z) → D.π r = L p b z.2 →
      ∀ F, LocalSieve.Allowed N Q D.d F →
        ∃ D' ∈ S, (D.problem L g N Q).Transfer D' N b F (D.read (a * ι k * r)) ε

theorem factor_branch
    (co : Controlled L (D.π.comp ι).range base out res P T c m)
    (proj : ∀ a r, loc a r → base (D.π a) (D.π r))
    (adjust : Adjusts D.π ι loc res new)
    (children : ∀ z : G × G, out z.1 z.2 → rem g z ∈ (D.π.comp ι).range →
      D.Children L g N Q P ι new ε W A z) :
    (D.problem L g N Q).Branch P N ε T c (m * W) A (D.factors L g N Q ι loc) := by
  classical
  obtain ⟨E,hE,he,S,hS,hout,h⟩ := co g
  have hkids (z : S) := children z (hout z z.property).1 (hout z z.property).2
  unfold Children at hkids
  choose R hR hA hkids using hkids
  refine ⟨E,hE,he,univ.biUnion R,?_,?_,?_⟩
  · refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _ : S, W := sum_le_sum fun z _ => hR z
      _ = S.card * W := by simp
      _ ≤ m * W := Nat.mul_le_mul_right _ hS
  · intro D' hD'
    obtain ⟨z,_,hz⟩ := mem_biUnion.mp hD'
    exact hA z _ hz
  · rintro p hp hpe b F hF u hu ⟨a,k,r,har,he,rfl⟩
    obtain ⟨z,hz,hx,hy,hr⟩ := h p hp hpe b _ _ (proj a r har) (remainder_mem D.π ι he)
    obtain ⟨a',k',r',har',ha',hk',hr',he'⟩ := adjust.matching he har hx hy hr
    obtain ⟨D',hD',ht⟩ := hkids ⟨z,hz⟩ p hp b a' k' r' har' ha' hk' hr' F hF
    exact ⟨D',mem_biUnion.mpr ⟨⟨z,hz⟩,mem_univ _,hD'⟩,by rw [← he']; exact ht⟩

end ArrayChowla.LocalLift.Orbit
end
end

-- Chowla.LocalLift.QuotientBranch
/-! # The quotient branch of the local lift induction -/

noncomputable section
noncomputable section
namespace ArrayChowla.LocalLift.Orbit
open OAI.Erdos3.CircleFourier
open Vertical
open Transport (Action)

universe u
variable {G J J' : Type*} {X Y : Type u} [PseudoMetricSpace X]
  [Group G] [Group J] [Group J']
  {N Q K P M T : ℕ} {g : G} {L : Action G} {ε : ℝ}
  {D : Orbit G J X} {D' : Orbit G J' Y}
  {C : Problem.{u} → Prop}

def averaged (D : Orbit G J X) (L : Action G) (g : G) (N Q : ℕ)
    (A : IsometricCircleAction X) (ε : ℝ) : (D.problem L g N Q).Case :=
  fun _p b F h => along N b F h ≤ along N b (family A F) h + ε

/-- A single child, no prime exceptions, and no requirement on the
chosen translate other than constancy along each global trajectory. -/
theorem Central.branch (c : Central D D' M)
    (hmetric : D.d = dist) (A : IsometricCircleAction X)
    (horbit : ∀ x y, c.q x = c.q y → ∃ t : Angle, A.act t x = y)
    (hact : ∀ t : Angle, ∃ z : J, D.π z = 1 ∧
      ∀ u n, D.read (z*u) n = A.act t (D.read u n))
    (hk : Q * (M+1) ≤ K) (hc : C (D'.problem L g N K)) :
    (D.problem L g N Q).Branch P N ε T 0 1 C (D.averaged L g N Q A ε) := by
  refine Problem.Branch.singleton _ hc ?_
  rintro p hp b F hF - ⟨h,hh,rfl⟩ hgap
  have htest : LocalSieve.Allowed (X := X) N Q dist F := by rw [← hmetric]; exact hF
  refine c.transfer hk F (family A F) (by rw [hmetric]; exact allowed A htest)
    ?_ ?_ h hh hgap
  · intro n hn x y hxy
    obtain ⟨t,rfl⟩ := horbit x y hxy
    exact (avg_invariant A (F n) t x).symm
  · intro u hu
    obtain ⟨t,hle⟩ := overall_translate A htest (D.read u)
    obtain ⟨z,hz,ha⟩ := hact t
    refine ⟨z * u,by rw [map_mul,hz,hu,one_mul],?_⟩
    rw [show D.read (z*u) = fun n => A.act t (D.read u n) from funext (ha u)]
    exact hle

end ArrayChowla.LocalLift.Orbit
end
end

-- Chowla.LocalLift.Lattices
/-! # From adjusted factorizations to a finite list of lattice children

A lattice index is the only discrete datum still needed after fixing
the subgroup and global pair. The pullback, the smooth extension and
the cosets of the periodic extension may all vary from row to row.
-/

noncomputable section
noncomputable section
open Finset
namespace ArrayChowla.LocalLift.Orbit

open Transport (Action Bound rem)
open Law (primes)
open Minimax (length)

universe u
variable {G J K : Type*} {X Y : Type u} [Group G] [Group J] [Group K]
  {N Q Q' P W : ℕ} {g : G} {L : Action G} {ε : ℝ}
  {D : Orbit G J X} {ι : K →* J} {C : Problem.{u} → Prop}
  {new : Bound J} {p : ℕ} {b : Fin p} {z : G × G}

namespace Affine

/-- Compatibility of the subgroup's progression substitution. Forming
the row map on its trajectories must be surjective, which is where
the freedom to choose real polynomial coefficients is used. -/
def Row (s : Affine D L) (ι : K →* J) (B : Orbit G K Y) {p : ℕ} (b : Fin p) : Prop :=
  ∀ k : K, ∃ u : K, s.line b (ι u) = ι k ∧ ∀ i, B.read u (b.val+p*i) = B.read k i

/-- The pullback is required only on the global interval. The same
map works for all trajectories of the subgroup. -/
def Pulls (D : Orbit G J X) (ι : K →* J) (B : Orbit G K Y) (N Q Q' : ℕ)
    (a' r' : J) : Prop :=
  ∃ t M : ℕ, 0 < t ∧ Q * t ≤ Q' ∧ Q * (M+1) ≤ Q' ∧
    ∃ φ : ℕ → Y → X, Distortion N t M D.d B.d φ ∧
      ∀ u : K, ∀ n < N, φ n (B.read u n) = D.read (a' * ι u * r') n

theorem transfer {B : Orbit G K Y} {s : Affine D L}
    (proj : ∀ k : K, B.π k = D.π (ι k)) (row : s.Row ι B b)
    (hε : 0 ≤ ε) (a r a' r' : J) (k : K)
    (ha : D.π a' = z.1) (hr : D.π r' = z.2)
    (hk : D.π (ι k) = L p b (rem g z))
    (hl : s.line b a' = a) (hc : ∀ i, D.read (s.line b r') i = D.read r i)
    (pull : Pulls D ι B N Q Q' a' r') (F : ℕ → X → ℂ)
    (hF : LocalSieve.Allowed N Q D.d F) :
    (D.problem L g N Q).Transfer (B.problem L (rem g z) N Q') N b F
      (D.read (a * ι k * r)) ε := by
  obtain ⟨t,M,ht,hqt,hqM,φ,hφ,hg⟩ := pull
  refine change F hF φ ht hφ hqt hqM _ _ k ((proj k).trans hk) ?_ ?_ hε
  · intro i hi
    obtain ⟨u,hu,hu'⟩ := row k
    rw [← hu' i,hg u _ (Minimax.lt_length.mp hi),← s.read_line,map_mul,map_mul,hl,hu]
    exact s.left _ _ _ _ (hc i)
  · intro u hu
    refine ⟨a' * ι u * r',?_,hg u⟩
    rw [map_mul,map_mul,ha,hr,← proj,hu,rem]
    group

/-- A family of lattices of cardinal at most W, specified before
seeing a row. The realization clause only refers to the right-hand
cosets on the row. -/
theorem children {I : Type*} [Fintype I] {Y : I → Type u}
    (s : Affine D L) (hε : 0 ≤ ε) (hW : Fintype.card I ≤ W)
    (B : ∀ i : I, Orbit G K (Y i))
    (proj : ∀ i k, (B i).π k = D.π (ι k))
    (row : ∀ p ∈ primes P, ∀ b : Fin p, ∀ i, s.Row ι (B i) b)
    (ha : ∀ i, C ((B i).problem L (rem g z) N Q'))
    (realize : ∀ p ∈ primes P, ∀ (b : Fin p) (a r : J), new a r →
      D.π a = L p b z.1 → D.π r = L p b z.2 →
      ∃ a' r', D.π a' = z.1 ∧ D.π r' = z.2 ∧ s.line b a' = a ∧
        (∀ j, D.read (s.line b r') j = D.read r j) ∧
        ∃ i, Pulls D ι (B i) N Q Q' a' r') :
    D.Children L g N Q P ι new ε W C z := by
  classical
  let child i := (B i).problem L (rem g z) N Q'
  refine ⟨univ.image child,card_image_le.trans ((card_univ).trans_le hW),?_,?_⟩
  · intro D' hD'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hD'
    exact ha i
  · intro p hp b a k r hn h₁ h₂ h₃ F hF
    obtain ⟨a',r',h₁',h₃',hl,hc,i,hpull⟩ := realize p hp b a r hn h₁ h₃
    exact ⟨child i,mem_image_of_mem child (mem_univ _),
      transfer (proj i) (row p hp b i) hε a r a' r' k h₁' h₃' h₂ hl hc hpull F hF⟩

end Affine
end ArrayChowla.LocalLift.Orbit
end
end

-- Chowla.LocalSieve.Terminal
/-! # The zero-dimensional leaf in the lift induction -/

noncomputable section

noncomputable section
open ArrayChowla.Law ArrayChowla.LocalLift
namespace ArrayChowla.LocalSieve

variable {G J X : Type*} [Group G] [Group J]
  {D : Orbit G J X} {g : G} {A : Transport.Action G}
  {P N Q H H₀ : ℕ} {T C : ℝ}

/-- A preassigned lift of g read on every prime progression is the only
possible local lift when the trajectory projection is injective. -/
theorem Uniform.terminal (h : J) (hh : D.π h = g) (inj : Function.Injective D.π)
    (B : Transport.Action J)
    (nat : ∀ (p : primes P) (b : Fin p.val), D.π (B p b h) = A p b g)
    (res : ∀ (p : primes P) (b : Fin p.val) (i : ℕ),
      D.read (B p b h) i = D.read h (b.val+p.val*i))
    (u : Uniform P N Q T D.d (D.read h)) :
    (D.problem A g N Q).Holds (primes P) N (1/T) (1/T) := by
  rw [one_div]
  exact Orbit.terminal h hh inj B nat res u

theorem terminal_of_code (hP : 200^4 ≤ P) (h₀ : 2 ≤ H₀) (hp : H₀ ≤ P) (hH : H₀ ≤ H)
    (hQ : 1 ≤ Q) (hT : 1 ≤ T) (hs : Room P H₀ Q C T)
    (c : Code D.d C (2*(1/(8*(Q : ℝ)*T))))
    (h : J) (hh : D.π h = g) (inj : Function.Injective D.π) (B : Transport.Action J)
    (nat : ∀ (p : primes P) (b : Fin p.val), D.π (B p b h) = A p b g)
    (res : ∀ (p : primes P) (b : Fin p.val) (i : ℕ),
      D.read (B p b h) i = D.read h (b.val+p.val*i)) :
    (D.problem A g (P*H) Q).Holds (primes P) (P*H) (1/T) (1/T) :=
  (uniform_of_code hP h₀ hp hH hQ hT hs c (D.read h)).terminal h hh inj B nat res

end ArrayChowla.LocalSieve
end
end

-- Chowla.Direct.Projection
/-! # Orbit homomorphism induced by a filtered Lie homomorphism -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct

namespace ArrayChowla.Direct

open Transport (Orbit progression)
open NilpotentLieBCHGroup (realificationMap)

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s t : ℕ} (F : NilpotentLieFiltration L s) (B : NilpotentLieFiltration M t)
  (π : L →ₗ⁅ℚ⁆ M) (hπ : ∀ j, ∀ x ∈ F.layer j, π x ∈ B.layer j)

include hπ in
theorem project_layer (j : ℕ) (x : ℝ ⊗[ℚ] L) (hx : x ∈ F.realification.layer j) :
    realificationLieHom π x ∈ B.realification.layer j := by
  have h : (F.layer j).baseChange ℝ ≤
      ((B.layer j).baseChange ℝ).comap (realificationLieHom π).toLinearMap := by
    rw [Submodule.baseChange_eq_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    exact Submodule.tmul_mem_baseChange_of_mem 1 (hπ j y hy)
  exact h hx

/-- Project every coefficient of the polynomial logarithm. -/
def projectOrbit : Orbit F.realification →* Orbit B.realification where
  toFun g :=
    NilpotentLieFiltration.polynomialOrbitOfLog
      (VectorPolynomial.map ((realificationLieHom π).toLinearMap.restrictScalars ℚ) g.log)
      (F.realification.adapted_map B.realification _
        (project_layer F B π hπ) _ g.adapted)
  map_one' := by
    apply Subtype.ext
    apply NilpotentLieBCHGroup.ext
    exact map_zero (VectorPolynomial.map (σ := Unit)
      ((realificationLieHom π).toLinearMap.restrictScalars ℚ))
  map_mul' g h := by
    apply Subtype.ext
    exact map_mul (NilpotentLieBCHGroup.mapOfSteps
      (hL := VectorPolynomial.lowerCentralSeries_eq_bot F.realification.lowerCentralSeries_eq_bot)
      (hM := VectorPolynomial.lowerCentralSeries_eq_bot B.realification.lowerCentralSeries_eq_bot)
      (VectorPolynomial.mapLie (σ := Unit) (realLieHomToRat (realificationLieHom π)))) g.val h.val

theorem projectOrbit_log (g : Orbit F.realification) :
    (projectOrbit F B π hπ g).log =
      VectorPolynomial.map ((realificationLieHom π).toLinearMap.restrictScalars ℚ) g.log := rfl

theorem projectOrbit_eval (g : Orbit F.realification) (x : Unit → ℤ) :
    B.realification.polynomialOrbitEval (fun _ => 1) x (projectOrbit F B π hπ g) =
      realificationMap (hnil := F.lowerCentralSeries_eq_bot) (hM := B.lowerCentralSeries_eq_bot)
        π (F.realification.polynomialOrbitEval (fun _ => 1) x g) := by
  apply NilpotentLieBCHGroup.ext
  exact VectorPolynomial.eval_map (fun i => (x i : ℚ))
    ((realificationLieHom π).toLinearMap.restrictScalars ℚ) g.log

theorem projectOrbit_progression (p : ℕ) (b : Fin p) (g : Orbit F.realification) :
    projectOrbit F B π hπ (progression F.realification p b g) =
      progression B.realification p b (projectOrbit F B π hπ g) := by
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  change (projectOrbit F B π hπ (progression F.realification p b g)).log =
    (progression B.realification p b (projectOrbit F B π hπ g)).log
  rw [projectOrbit_log,progression,F.realification.polynomialOrbitSubstitute_log,
    progression,B.realification.polynomialOrbitSubstitute_log,projectOrbit_log]
  exact VectorPolynomial.map_substitute _ _ _

end ArrayChowla.Direct
end
end

-- Chowla.LocalLift.Native
/-! # The intrinsic orbit problem and target comparison -/

noncomputable section
noncomputable section

open OAI.Erdos3
open scoped TensorProduct
namespace ArrayChowla.LocalLift

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e k : ℕ} {p : ℝ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M}

namespace Data

def orbit (h : Data D B π k p) :
    Orbit (Transport.Orbit B.filtration.realification)
      (Transport.Orbit D.filtration.realification) D.Space :=
  let := D.metricSpace
  { π := Direct.projectOrbit D.filtration B.filtration π h.layers
    read := fun g n => OrbitNet.point D.filtration.realification D.realLattice g n
    d := dist
    nonneg := fun _ _ => dist_nonneg }

end Data

/-- Bounds are in the intrinsic logarithmic scale. C is independent of
the ambient dimension, the trajectory and the test. -/
def Comparison (s k C : ℕ) : Prop :=
  ∀ {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d e : ℕ} (D : RationalFilteredNilmanifold L s d)
      (B : RationalFilteredNilmanifold M s e) (π : L →ₗ⁅ℚ⁆ M)
      (p : ℝ), 2 ≤ p → ∀ (A : Data D B π k p) (P H₀ H Q : ℕ) (T : ℝ),
    H₀^2 ≤ P → H₀ ≤ H → 1 ≤ Q → 1 ≤ T → (Q:ℝ) ≤ Real.exp p → T ≤ Real.exp p →
      Real.log P ≤ (H₀:ℝ)^(1/5:ℝ) → (H₀:ℝ)^(1/20:ℝ) ≤ Real.log P →
      Real.exp ((p+C)^C) ≤ H₀ →
      ∀ g ∈ A.orbit.π.range,
        (A.orbit.problem (Transport.progression B.filtration.realification) g (P*H) Q).Holds
          (Law.primes P) (P*H) (1/T) (1/T)

namespace Data

theorem progression_read (h : Data D B π k p)
    (q : ℕ) (b : Fin q) (g : Transport.Orbit D.filtration.realification) (n : ℕ) :
    h.orbit.read (Transport.progression D.filtration.realification q b g) n =
      h.orbit.read g (b.val+q*n) := by
  simp only [orbit,OrbitNet.point,Transport.progression_eval,Nat.cast_add,Nat.cast_mul]

def affine (h : Data D B π k p) :
    h.orbit.Affine (Transport.progression B.filtration.realification) where
  reindex a c := D.filtration.realification.polynomialOrbitSubstitute
    (Transport.affineSub a c) (Transport.affine_degree a c)
  read a c g n := by
    simp only [orbit,OrbitNet.point]
    congr 1
    apply D.filtration.realification.polynomialOrbitSubstitute_eval
    intro i
    simp [Transport.affineSub,add_comm]
  kernel a c g hg := by
    let l := B.filtration.realification.polynomialOrbitSubstitute
      (Transport.affineSub a c) (Transport.affine_degree a c)
    refine Eq.trans ?_ ((congrArg l hg).trans (map_one _))
    apply Subtype.ext
    apply NilpotentLieBCHGroup.ext
    exact VectorPolynomial.map_substitute _ _ _
  proj q b g := Direct.projectOrbit_progression _ _ _ h.layers q b g
  left u v w n he := by
    simp only [orbit,OrbitNet.point,map_mul] at he ⊢
    exact congrArg (fun x : D.Space => D.filtration.realification.polynomialOrbitEval
      (fun _ : Unit => 1) (fun _ => n) u • x) he

end Data
end ArrayChowla.LocalLift
end
end

-- Chowla.LocalLift.Target
/-! # The actual projected filtration as a transport target

The range of the projected orbit homomorphism is characterized by
the images of the individual layers. We never replace one of these
images by the intersection with an ambient layer.
-/

noncomputable section
noncomputable section

open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct
namespace ArrayChowla.LocalLift

open Transport (deg)
open Direct (projectOrbit)

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s t : ℕ}
  (F : NilpotentLieFiltration L s) (B : NilpotentLieFiltration M t)
  (π : L →ₗ⁅ℚ⁆ M) (hf : ∀ j, ∀ x ∈ F.layer j, π x ∈ B.layer j)

def target : Transport.Target B where
  space j := (F.layer j).map π.toLinearMap
  le := by
    rintro j _ ⟨x,hx,rfl⟩
    exact hf j x hx
  mono _ _ h := Submodule.map_mono (F.antitone h)
  bracket := by
    rintro i j _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨⁅x,y⁆,F.lie_mem hx hy,π.map_lie ..⟩

/-- Build a polynomial trajectory with a given coefficient at each
index, provided zero is used off the given finite support. -/
theorem build {V : Type*} [LieRing V] [LieAlgebra ℚ V] {f : NilpotentLieFiltration V s}
    (S : Finset (Unit →₀ ℕ)) (v : (Unit →₀ ℕ) → V)
    (h : ∀ a, v a ∈ f.layer (deg a)) (hs : ∀ a, v a ≠ 0 → a ∈ S) :
    ∃ u : Transport.Orbit f, ∀ a, coefficients u.log a = v a := by
  let x : VectorPolynomial Unit ℚ V := coefficients.symm (Finsupp.onFinset S v hs)
  have he : ∀ a, coefficients x a = v a := by
    intro a
    rw [show coefficients x = _ from coefficients.apply_symm_apply _,Finsupp.onFinset_apply]
  have hx : f.Adapted (fun _ : Unit => 1) x :=
    (f.adapted_iff_coefficients _ _).mpr fun a => by rw [he]; exact h a
  exact ⟨NilpotentLieFiltration.polynomialOrbitOfLog x hx,he⟩

theorem lift_coefficients
    (y : Transport.Orbit B.realification)
    (P : (Unit →₀ ℕ) → (ℝ ⊗[ℚ] L) → Prop) (hP : ∀ a, P a 0)
    (h : ∀ a, ∃ v ∈ F.realification.layer (deg a),
      realificationLieHom π v = coefficients y.log a ∧ P a v) :
    ∃ x, projectOrbit F B π hf x = y ∧ ∀ a, P a (coefficients x.log a) := by
  classical
  have hi (a : Unit →₀ ℕ) : ∃ v ∈ F.realification.layer (deg a),
      realificationLieHom π v = coefficients y.log a ∧ P a v ∧
      (v ≠ 0 → a ∈ (coefficients y.log).support) := by
    by_cases ha : coefficients y.log a = 0
    · exact ⟨0,Submodule.zero_mem _,(map_zero _).trans ha.symm,hP a,
        fun hn => (hn rfl).elim⟩
    obtain ⟨v,hv,hv',hh⟩ := h a
    exact ⟨v,hv,hv',hh,fun _ => Finsupp.mem_support_iff.mpr ha⟩
  choose v hv he hp hs using hi
  obtain ⟨x,hx⟩ := build _ v hv hs
  refine ⟨x,?_,fun a => (hx a).symm ▸ hp a⟩
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  change (projectOrbit F B π hf x).log = y.log
  apply coefficients.injective
  ext a
  rw [Direct.projectOrbit_log,coefficients_map,hx]
  exact he a

theorem mem_target (y : Transport.Orbit B.realification) :
    y ∈ (target F B π hf).real.group ↔
      ∀ a, ∃ v ∈ F.realification.layer (deg a),
        realificationLieHom π v = coefficients y.log a := by
  rw [Transport.Target.mem_group]
  apply forall_congr'
  intro a
  change coefficients y.log a ∈ ((F.layer (deg a)).map π.toLinearMap).baseChange ℝ ↔ _
  rw [realification_map]
  rfl

theorem projection_range :
    (projectOrbit F B π hf).range = (target F B π hf).real.group := by
  ext y
  rw [mem_target]
  constructor
  · rintro ⟨x,rfl⟩ a
    refine ⟨coefficients x.log a,
      (F.realification.adapted_iff_coefficients _ _).mp x.adapted a,?_⟩
    rw [Direct.projectOrbit_log,coefficients_map]
    rfl
  · intro h
    obtain ⟨x,hx,_⟩ := lift_coefficients F B π hf y (fun _ _ => True) (fun _ => trivial)
      (fun a => by obtain ⟨u,hu,he⟩ := h a; exact ⟨u,hu,he,trivial⟩)
    exact ⟨x,hx⟩

theorem projection_surjective
    (hs : ∀ j, (F.layer j).map π.toLinearMap = B.layer j) :
    Function.Surjective (projectOrbit F B π hf) := by
  intro y
  change y ∈ (projectOrbit F B π hf).range
  rw [projection_range,Transport.Target.mem_group]
  intro a
  change coefficients y.log a ∈ ((F.layer (deg a)).map π.toLinearMap).baseChange ℝ
  rw [hs]
  exact (B.realification.adapted_iff_coefficients _ _).mp y.adapted a

end ArrayChowla.LocalLift
end
end

-- Chowla.LocalLift.Leaf
/-! # The intrinsic zero-kernel comparison -/

noncomputable section
noncomputable section

open Module OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct
namespace ArrayChowla.LocalLift

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e k : ℕ} {p : ℝ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M}

theorem Data.injective (h : Data D B π k p) (hi : Function.Injective π) :
    Function.Injective h.orbit.π := by
  have hreal : Function.Injective (realificationLieHom π) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := ℝ) π.toLinearMap hi
  intro u v he
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  change u.log = v.log
  apply coefficients.injective
  apply Finsupp.ext
  intro a
  apply hreal
  have hh := congrArg (fun g : Transport.Orbit B.filtration.realification =>
    coefficients g.log a) he
  change coefficients (Direct.projectOrbit D.filtration B.filtration π h.layers u).log a =
    coefficients (Direct.projectOrbit D.filtration B.filtration π h.layers v).log a at hh
  rw [Direct.projectOrbit_log,Direct.projectOrbit_log,coefficients_map,coefficients_map] at hh
  exact hh

omit [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] in
theorem Data.inj_of_zero (h : Data D B π 0 p) : Function.Injective π := by
  have : Module.Finite ℚ L := Module.Finite.of_basis D.basis
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h.kernel))

theorem Comparison.zero (s : ℕ) : ∃ C, 2 ≤ C ∧ Comparison s 0 C := by
  obtain ⟨C,hC,hs⟩ := LocalSieve.bch_uniform_power s
  refine ⟨C,hC,?_⟩
  intro L M _ _ _ _ _ _ _ _ d e D B π p hp A P H₀ H Q T
    hP hH hQ hT hq ht hlog _ hsize g hg
  obtain ⟨u,hu⟩ := hg
  have hp₀ : 0 ≤ p := by linarith
  have hsc (i j k) :
      RationalHeightLE (lieStructureConstants D.basis i j k) ⌊Real.exp p⌋₊ := by
    obtain ⟨ha,hb⟩ := (rationalLogHeight_le_iff ..).mp (A.source.2.2.1 i j k)
    exact ⟨Nat.le_floor ha,Nat.le_floor hb⟩
  let := D.metricSpace
  have uni := hs D.basis D.filtration.lowerCentralSeries_eq_bot D.lattice
    D.grid _ p D.grid_pos D.inner_grid D.outer_grid hsc hp₀
    (by simpa only [Fintype.card_fin] using A.source.1) (Nat.floor_le (Real.exp_pos p).le)
    A.source.2.1 P H₀ H Q T hP hH hQ hT hq ht hlog hsize (A.orbit.read u)
  refine LocalSieve.Uniform.terminal u hu (A.injective A.inj_of_zero)
    (Transport.progression D.filtration.realification) ?_ ?_ uni
  · intro q b
    rw [← hu]
    exact Direct.projectOrbit_progression _ _ _ A.layers _ _ _
  · exact fun q b n => A.progression_read q b u n

end ArrayChowla.LocalLift
end
end

-- Chowla.LocalLift.Changes
/-! # Geometry of the two smaller projections

Both children keep the same ambient target. Their projections need only
preserve the layers. For the quotient we also use surjectivity of the
map from the original source onto the quotient source.
-/

noncomputable section
noncomputable section

open Module OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct
namespace ArrayChowla.LocalLift
open Direct (projectOrbit)

variable {L M V : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [LieRing V] [LieAlgebra ℚ V]
  {s d e n k : ℕ} {p : ℝ}
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M}

theorem intrinsic_t2 (E : RationalFilteredNilmanifold V s n) :
    let := moduleTopology ℝ (ℝ ⊗[ℚ] V)
    T2Space (ℝ ⊗[ℚ] V) := by
  intro _
  let f := (E.basis.baseChange ℝ).equivFun
  exact T2Space.of_injective_continuous f.injective
    (IsModuleTopology.continuous_of_linearMap f.toLinearMap)

theorem projection_comp (F : NilpotentLieFiltration L s)
    (A : NilpotentLieFiltration V s) (G : NilpotentLieFiltration M s)
    (φ : L →ₗ⁅ℚ⁆ V) (ψ : V →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ A.layer j)
    (hψ : ∀ j, ∀ x ∈ A.layer j, ψ x ∈ G.layer j)
    (hπ : ∀ j, ∀ x ∈ F.layer j, π x ∈ G.layer j)
    (he : ∀ x, ψ (φ x) = π x) :
    (projectOrbit A G ψ hψ).comp (projectOrbit F A φ hφ) = projectOrbit F G π hπ := by
  have h : ψ.toLinearMap.comp φ.toLinearMap = π.toLinearMap := LinearMap.ext he
  ext g : 1
  rw [MonoidHom.comp_apply]
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  change (projectOrbit A G ψ hψ (projectOrbit F A φ hφ g)).log = (projectOrbit F G π hπ g).log
  apply coefficients.injective
  ext i
  rw [Direct.projectOrbit_log,Direct.projectOrbit_log,Direct.projectOrbit_log,
    coefficients_map,coefficients_map,coefficients_map]
  change (ψ.toLinearMap.baseChange ℝ).comp (φ.toLinearMap.baseChange ℝ) (coefficients g.log i) =
    π.toLinearMap.baseChange ℝ (coefficients g.log i)
  rw [← LinearMap.baseChange_comp,h]

theorem restrict_layers (K : LieSubalgebra ℚ L) {E : RationalFilteredNilmanifold K s n}
    (hf : E.filtration = D.filtration.restrictLieSubalgebra K) :
    ∀ j, ∀ x ∈ E.filtration.layer j, K.incl x ∈ D.filtration.layer j := by
  rw [hf]
  exact fun _ _ hx => hx

def changeHeight (p : ℝ) : ℝ := ((p+3)^5+2)^4

theorem changeHeight_ge (hp : 0 ≤ p) : p ≤ changeHeight p := by
  have ha := le_power_budget (by positivity : 0 ≤ p+1) (by decide : 1 ≤ 5)
  rw [show p+1+2=p+3 by ring] at ha
  exact ((le_add_of_nonneg_right zero_le_one).trans ha).trans
    (le_power_budget (by positivity) (by decide : 1 ≤ 4))

theorem Data.restrict (h : Data D B π (k+1) p)
    (hp : 0 ≤ p) (K : LieSubalgebra ℚ L) {v : L} (hv : v ∉ K) (hπ : π v = 0)
    (E : RationalFilteredNilmanifold K s n)
    (hf : E.filtration = D.filtration.restrictLieSubalgebra K)
    (hE : E.GeometryComplexityLE p)
    (he : ∀ i j, rationalLogHeight (D.basis.repr (K.incl (E.basis i)) j) ≤ p) :
    Data E B (π.comp K.incl) k ((p+2)^4) := by
  have hp' := le_power_budget hp (by decide : 1 ≤ 4)
  refine ⟨hE.mono _ hp',h.target.mono _ hp',?_,?_,h.restrict_drop K hv hπ⟩
  · intro i j
    exact linearMap_coordinate_logHeight D.basis B.basis π.toLinearMap hp
      (by rw [Fintype.card_fin]; exact h.source.1) (fun l t => h.height t l)
      (K.incl (E.basis j)) (he j) i
  · exact fun j x hx => h.layers j _ (restrict_layers K hf j x hx)

theorem quotient_layers (I : LieIdeal ℚ L) {E : RationalFilteredNilmanifold (L ⧸ I) s n}
    (hf : E.filtration = quotientFiltration D.filtration I) :
    ∀ j, ∀ x ∈ D.filtration.layer j, lieQuotientMap I x ∈ E.filtration.layer j := by
  rw [hf]
  exact fun _ x hx => ⟨x,hx,rfl⟩

theorem quotient_surjective (I : LieIdeal ℚ L) {E : RationalFilteredNilmanifold (L ⧸ I) s n}
    (hf : E.filtration = quotientFiltration D.filtration I) :
    Function.Surjective (projectOrbit D.filtration E.filtration (lieQuotientMap I)
      (quotient_layers I hf)) := by
  apply projection_surjective
  intro j
  rw [hf]
  rfl

theorem Data.quotient (h : Data D B π (k+1) p)
    (hp : 0 ≤ p) (I : LieIdeal ℚ L) (hI : ∀ x ∈ I, π x = 0)
    {v : L} (hv : v ∈ I) (hne : v ≠ 0)
    (E : RationalFilteredNilmanifold (L ⧸ I) s n)
    (hf : E.filtration = quotientFiltration D.filtration I)
    (hE : E.GeometryComplexityLE p)
    (he : ∀ i j, rationalLogHeight (E.basis.repr (lieQuotientMap I (D.basis i)) j) ≤ p) :
    Data E B (lieQuotientDescend I π hI) k (changeHeight p) := by
  have hp' := changeHeight_ge hp
  refine ⟨hE.mono _ hp',h.target.mono _ hp',?_,?_,h.quotient_drop I hI hv hne⟩
  · obtain ⟨σ,hσ,hvals⟩ := exists_bounded_linear_section D.basis E.basis
      (lieQuotientMap I).toLinearMap (lieQuotientMap_surjective I) (one_le_ceil_exp p)
      (fun i j => rationalHeightLE_ceil_exp (he j i))
    have hb : (rationalSolveHeight (Fintype.card (Fin n)) ⌈Real.exp p⌉₊ : ℝ) ≤
        Real.exp ((p+3)^5) := by
      rw [show p+3=p+1+2 by ring]
      exact rationalSolveHeight_le_budget _ _ (by positivity)
        (by rw [Fintype.card_fin]; exact hE.1.trans (by linarith)) (ceil_exp_le_exp_add_one hp)
    have hq : p ≤ (p+3)^5 := by
      rw [show p+3=p+1+2 by ring]
      exact (le_add_of_nonneg_right zero_le_one).trans
        (le_power_budget (by positivity) (by decide : 1 ≤ 5))
    intro i j
    have eq : lieQuotientDescend I π hI (E.basis j) = π (σ (E.basis j)) :=
      congrArg (lieQuotientDescend I π hI) (hσ _).symm
    rw [eq]
    exact linearMap_coordinate_logHeight D.basis B.basis π.toLinearMap (hp.trans hq)
      (by rw [Fintype.card_fin]; exact h.source.1.trans hq)
      (fun l t => (h.height t l).trans hq) (σ (E.basis j))
      (fun l => rationalLogHeight_le_of_height (hvals l j) hb) i
  · intro j x hx
    rw [hf] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact h.layers j y hy

end ArrayChowla.LocalLift
end
end

-- Chowla.LocalLift.Power
/-! # Quantitative closure of the kernel induction

The number of choices and the bound for a child's geometry come from
the current node. The inverse precision of the child is then chosen
uniformly at the common enlarged bound. A finite composition of the
resulting bounds is absorbed in a single exponent depending only on
the initial degree and kernel dimension.
-/

noncomputable section
noncomputable section

open OAI.Erdos3
open scoped TensorProduct
namespace ArrayChowla.LocalLift

/-- Class of the next problems. The source model and its dimension
can change, as can the geometric data on the projected problem. -/
inductive Ranked (s k P H : ℕ) (p : ℝ) : Problem.{0} → Prop where
  | intrinsic {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d e : ℕ} {D : RationalFilteredNilmanifold L s d}
      {B : RationalFilteredNilmanifold M s e} {π : L →ₗ⁅ℚ⁆ M}
      (A : Data D B π k p) {Q : ℕ} (hQ : 1 ≤ Q) (hq : (Q:ℝ) ≤ Real.exp p)
      {g} (hg : g ∈ A.orbit.π.range) :
      Ranked s k P H p (A.orbit.problem (Transport.progression B.filtration.realification)
        g (P*H) Q)

structure Scales (P H₀ H : ℕ) (p : ℝ) : Prop where
  ge : 2 ≤ p
  prime : H₀^2 ≤ P
  length : H₀ ≤ H
  upper : Real.log P ≤ (H₀:ℝ)^(1/5:ℝ)
  lower : (H₀:ℝ)^(1/20:ℝ) ≤ Real.log P

/-- The budget of the current node uses `2*T` and the chosen list
size. No data from deeper levels are required. -/
def Reduces (s k C : ℕ) : Prop :=
  ∀ (P H₀ H : ℕ) (p T : ℝ), Scales P H₀ H p → 1 ≤ T → T ≤ Real.exp p →
    Real.exp ((p+C)^C) ≤ H₀ →
    ∀ D, Ranked s (k+1) P H p D →
      D.Holds (Law.primes P) (P*H) (1/T) (1/T) ∨
      ∃ m : ℕ, 2*T*(m+1) ≤ Real.exp ((p+C)^C) ∧
        D.Step (Law.primes P) (P*H) (1/(2*T)) (1/(2*T)) m (Ranked s k P H ((p+C)^C))

variable {s k C C' P H₀ H : ℕ} {p T : ℝ} {D : Problem.{0}}

lemma Ranked.mono (h : Ranked s k P H p D) {q : ℝ} (hp : p ≤ q) :
    Ranked s k P H q D := by
  cases h with
  | intrinsic a hQ hq hg =>
    exact .intrinsic (a.mono le_rfl hp) hQ (hq.trans (Real.exp_le_exp.mpr hp)) hg

lemma Ranked.holds (h : Ranked s k P H p D) (hc : Comparison s k C)
    (sc : Scales P H₀ H p) (hT : 1 ≤ T) (ht : T ≤ Real.exp p)
    (hroom : Real.exp ((p+C)^C) ≤ H₀) :
    D.Holds (Law.primes P) (P*H) (1/T) (1/T) := by
  cases h with
  | intrinsic a hQ hq hg =>
    exact hc _ _ _ p sc.ge a P H₀ H _ T sc.prime sc.length hQ hT hq ht
      sc.upper sc.lower hroom _ hg

lemma step_account {m : ℕ} {q : ℝ} (ht : 0 < T)
    (hstep : D.Step (Law.primes P) (P*H) (1/(2*T)) (1/(2*T)) m (Ranked s k P H q))
    (hb : 2*T*(m+1) ≤ Real.exp q)
    (ih : ∀ E, Ranked s k P H q E →
      E.Holds (Law.primes P) (P*H) (1/Real.exp q) (1/Real.exp q)) :
    D.Holds (Law.primes P) (P*H) (1/T) (1/T) := by
  have he : (m+1:ℝ) * (1 / Real.exp q) ≤ 1 / (2*T) := by
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (Real.exp_pos _) (by positivity),one_mul,mul_comm]
    exact hb
  have ha : 1/(2*T)+1/(2*T) = 1/T := by field_simp; ring
  refine (hstep.holds ih (by positivity)).mono ?_ ?_
  · rw [← ha]
    refine add_le_add (le_trans ?_ he) le_rfl
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (Nat.cast_nonneg m) : (1:ℝ) ≤ m+1) (by positivity : 0 ≤ 1/Real.exp q)
  · rw [← ha]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (by positivity : 0 ≤ 1 / Real.exp q)).trans he)

theorem Reduces.close (h : Reduces s k C) (hC : 2 ≤ C) (ih : Comparison s k C') :
    ∃ a, 2 ≤ a ∧ Comparison s (k+1) a := by
  let B := (Polynomial.X + Polynomial.C C : Polynomial ℕ)^C
  obtain ⟨a,ha,hbudget⟩ := exists_natPolynomial_eval_budget
    (B + (B + Polynomial.C C')^C')
  refine ⟨a,ha,?_⟩
  intro L M _ _ _ _ _ _ _ _ d e D' B' π p hp A P H₀ H Q T
    hP hH hQ hT hq ht hi lo hroom g hg
  let q := (p+C)^C
  have hp' : 0 ≤ p := by linarith
  have hq₀ : 0 ≤ q := by dsimp [q]; positivity
  have hq₂ : 2 ≤ q :=
    (hp.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))).trans
      (le_self_pow₀ (by linarith : 1 ≤ p+C) (by omega : C ≠ 0))
  have hb : q + (q+C')^C' ≤ (p+a)^a := by
    simpa [B,q,Polynomial.eval₂_pow] using hbudget p (by linarith)
  have hnow : Real.exp q ≤ H₀ :=
    (Real.exp_le_exp.mpr ((le_add_of_nonneg_right (by positivity)).trans hb)).trans hroom
  have hnext : Real.exp ((q+C')^C') ≤ H₀ :=
    (Real.exp_le_exp.mpr ((le_add_of_nonneg_left hq₀).trans hb)).trans hroom
  rcases h P H₀ H p T ⟨hp,hP,hH,hi,lo⟩ hT ht hnow _ (.intrinsic A hQ hq hg) with done|step
  · exact done
  obtain ⟨m,hcount,hstep⟩ := step
  exact step_account (zero_lt_one.trans_le hT) hstep hcount
    (fun _ hE => hE.holds ih ⟨hq₂,hP,hH,hi,lo⟩
      (Real.one_le_exp_iff.mpr hq₀) le_rfl hnext)

theorem kernel_induction (s : ℕ) (step : ∀ k, ∃ C, 2 ≤ C ∧ Reduces s k C) (k : ℕ) :
    ∃ C, 2 ≤ C ∧ Comparison s k C := by
  induction k with
  | zero => exact Comparison.zero s
  | succ k ih =>
    obtain ⟨a,ha,hstep⟩ := step k
    obtain ⟨b,_,hb⟩ := ih
    exact hstep.close ha hb

end ArrayChowla.LocalLift
end
end

-- Chowla.LocalLift.Section
/-! # Lifting through the actual image of each layer

Each coefficient is lifted by a rational linear map chosen for its
own degree. These maps need not agree on intersections. Requiring a
homomorphic section, or surjectivity onto the entire ambient target,
would be unnecessarily strong.
-/

noncomputable section
noncomputable section

open Module OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct

namespace ArrayChowla.LocalLift

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e k : ℕ} {p : ℝ}
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M}

def sectionHeight (p : ℝ) : ℝ := (((p+2)^4+3)^7+2)^4

/-- A section on the image with an extension to all coordinates. -/
theorem layer_section (a : Data D B π k p) (hp : 0 ≤ p) (i : Fin (s+1)) :
    ∃ S : M →ₗ[ℚ] L,
      (∀ y, S y ∈ D.filtration.layer (i.val+1)) ∧
      (∀ x ∈ D.filtration.layer (i.val+1), π (S (π x)) = π x) ∧
      ∀ j l, rationalLogHeight (D.basis.repr (S (B.basis j)) l) ≤ sectionHeight p := by
  let U := (D.filtration.layerIdeal (i.val+1)).toLieSubalgebra
  let f := π.toLinearMap.comp U.incl.toLinearMap
  let b : Basis (Fin (finrank ℚ U)) ℚ U := D.layerBasis i
  have hd : (Fintype.card (Fin d) : ℝ) ≤ p := by simpa using a.source.1
  have hm : (Fintype.card (Fin e) : ℝ) ≤ p := by simpa using a.target.1
  have hn : (Fintype.card (Fin (finrank ℚ U)) : ℝ) ≤ p := by
    rw [Fintype.card_fin]
    exact (Nat.cast_le.mpr (lie_subalgebra_finrank_le D.basis U)).trans hd
  let q := (p+2)^4
  have hq : 0 ≤ q := by unfold q; positivity
  have hpq : p ≤ q := le_power_budget hp (by decide : 1 ≤ 4)
  have hcoord (j l) : rationalLogHeight (B.basis.repr (f (b l)) j) ≤ q :=
    linearMap_coordinate_logHeight D.basis B.basis π.toLinearMap hp hd
      (fun i j => a.height j i) _ (a.source.2.2.2 i l) j
  obtain ⟨σ,hσ,hvals⟩ := exists_bounded_linear_image_section b B.basis f
    (one_le_ceil_exp q) (fun j l => rationalHeightLE_ceil_exp (hcoord j l))
  have hbound : (rationalKernelHeight (Fintype.card (Fin e)) ⌈Real.exp q⌉₊ : ℝ)
      ≤ Real.exp ((q+3)^7) := by
    rw [show q+3 = q+1+2 by ring]
    exact rationalKernelHeight_le_budget _ _ (by positivity)
      ((hm.trans hpq).trans (le_add_of_nonneg_right zero_le_one)) (ceil_exp_le_exp_add_one hq)
  have hr : p ≤ (q+3)^7 := by
    rw [show q+3 = q+1+2 by ring]
    exact (hpq.trans (le_add_of_nonneg_right zero_le_one)).trans
      (le_power_budget (by positivity) (by decide : 1 ≤ 7))
  refine ⟨U.incl.toLinearMap.comp σ,fun y => (σ y).property,?_,?_⟩
  · intro x hx
    exact DFunLike.congr_fun hσ (⟨x,hx⟩ : U)
  · intro j l
    exact linearMap_coordinate_logHeight b D.basis U.incl.toLinearMap (hp.trans hr) (hn.trans hr)
      (fun w z => (a.source.2.2.2 i w z).trans hr) (σ (B.basis j))
      (fun w => rationalLogHeight_le_of_height (hvals w j) hbound) l

def Sections (D : RationalFilteredNilmanifold L s d) (B : RationalFilteredNilmanifold M s e)
    (π : L →ₗ⁅ℚ⁆ M) (S : ℕ → M →ₗ[ℚ] L) (p : ℝ) : Prop :=
  ∀ j,
    (∀ y, S j y ∈ D.filtration.layer j) ∧
    (∀ x ∈ D.filtration.layer j, π (S j (π x)) = π x) ∧
    ∀ i l, rationalLogHeight (D.basis.repr (S j (B.basis i)) l) ≤ p

theorem Data.sections (a : Data D B π k p) (hp : 0 ≤ p) :
    ∃ S : ℕ → M →ₗ[ℚ] L, Sections D B π S (sectionHeight p) := by
  classical
  suffices h : ∀ j, ∃ S : M →ₗ[ℚ] L,
      (∀ y, S y ∈ D.filtration.layer j) ∧
      (∀ x ∈ D.filtration.layer j, π (S (π x)) = π x) ∧
      ∀ i l, rationalLogHeight (D.basis.repr (S (B.basis i)) l) ≤ sectionHeight p by
    choose S hS using h
    exact ⟨S,hS⟩
  intro j
  rcases j with _|j
  · have hzero : D.filtration.layer 0 = D.filtration.layer 1 := by
      have h := D.filtration.antitone (Nat.zero_le 1)
      rw [D.filtration.one_eq_top] at h ⊢
      exact top_unique h
    rw [hzero]
    exact layer_section a hp ⟨0, Nat.succ_pos _⟩
  by_cases hj : j ≤ s
  · exact layer_section a hp ⟨j,Nat.lt_succ_of_le hj⟩
  · refine ⟨0,fun y => Submodule.zero_mem _,?_,?_⟩
    · intro x hx
      have hm := D.filtration.antitone (show s+1 ≤ j+1 by omega) hx
      rw [D.filtration.terminal,Submodule.mem_bot] at hm
      rw [hm]; rfl
    · intro i l
      have hq : 0 ≤ sectionHeight p := by unfold sectionHeight; positivity
      have ht : ((1:ℕ):ℝ) ≤ Real.exp (sectionHeight p) := by
        rw [Nat.cast_one]
        exact Real.one_le_exp_iff.mpr hq
      simpa using rationalLogHeight_le_of_height (rationalHeightLE_zero
        (by decide : 1 ≤ 1)) ht

namespace Sections

open Transport (deg ByDegree Quality mapCap)
variable {S : ℕ → M →ₗ[ℚ] L} {q : ℝ}

theorem real (hs : Sections D B π S q) {j : ℕ}
    {x : ℝ ⊗[ℚ] L} (hx : x ∈ D.filtration.realification.layer j) :
    (S j).baseChange ℝ (realificationLieHom π x) ∈ D.filtration.realification.layer j ∧
      realificationLieHom π ((S j).baseChange ℝ (realificationLieHom π x)) =
        realificationLieHom π x := by
  obtain ⟨hy,hx',_⟩ := hs j
  let U := D.filtration.layer j
  let f := π.toLinearMap
  have hm : (⊤ : Submodule ℚ M) ≤ U.comap (S j) := fun y _ => hy y
  have h₁ := Submodule.baseChange_mono ℝ hm
  rw [Submodule.baseChange_top,realification_comap] at h₁
  refine ⟨h₁ (Submodule.mem_top : realificationLieHom π x ∈ ⊤),?_⟩
  have he : U ≤ LinearMap.ker ((f.comp (S j)).comp f - f) :=
    fun y h => LinearMap.mem_ker.mpr (sub_eq_zero.mpr (hx' y h))
  have he' := Submodule.baseChange_mono ℝ he
  rw [real_baseChange_ker,LinearMap.baseChange_sub,
    LinearMap.baseChange_comp,LinearMap.baseChange_comp] at he'
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (he' hx))

theorem lift (hs : Sections D B π S q) (a : Data D B π k p)
    {y : Transport.Orbit B.filtration.realification}
    (hy : y ∈ (Direct.projectOrbit D.filtration B.filtration π a.layers).range) :
    ∃ x, Direct.projectOrbit D.filtration B.filtration π a.layers x = y ∧ ByDegree S y x := by
  rw [projection_range,mem_target] at hy
  let P := fun α (v : ℝ ⊗[ℚ] L) =>
    v = (S (deg α)).baseChange ℝ (coefficients y.log α)
  have haux (α) : ∃ v ∈ D.filtration.realification.layer (deg α),
      realificationLieHom π v = coefficients y.log α ∧ P α v := by
    obtain ⟨x,hx,hx'⟩ := hy α
    obtain ⟨hm,he⟩ := hs.real hx
    exact ⟨_,hm,he.trans hx',by unfold P; rw [hx']⟩
  obtain ⟨x,hx,hx'⟩ := lift_coefficients _ _ _ a.layers y
    (fun α v => realificationLieHom π v = coefficients y.log α → P α v)
    (fun α h => by unfold P; rw [← h,map_zero,map_zero])
    (fun α => by obtain ⟨v,hv,hv',hP⟩ := haux α; exact ⟨v,hv,hv',fun _ => hP⟩)
  refine ⟨x,hx,fun α => hx' α ?_⟩
  rw [← hx,Direct.projectOrbit_log,coefficients_map]
  rfl

theorem lift_pair (hs : Sections D B π S q) (a : Data D B π k p)
    {N : ℝ} (hN : 0 ≤ N) {A : ℕ}
    {u v : Transport.Orbit B.filtration.realification}
    (hu : u ∈ (Direct.projectOrbit D.filtration B.filtration π a.layers).range)
    (hv : v ∈ (Direct.projectOrbit D.filtration B.filtration π a.layers).range)
    (h : Quality B.filtration B.basis N A u v) :
    ∃ x y, Direct.projectOrbit D.filtration B.filtration π a.layers x = u ∧
      Direct.projectOrbit D.filtration B.filtration π a.layers y = v ∧
      Quality D.filtration D.basis N (mapCap s e d ⌈Real.exp q⌉₊ A) x y := by
  obtain ⟨x,hx,hx'⟩ := hs.lift a hu
  obtain ⟨y,hy,hy'⟩ := hs.lift a hv
  refine ⟨x,y,hx,hy,?_⟩
  simpa only [Fintype.card_fin] using h.by_degree (f := D.basis) hN S
    (fun j _ i l => rationalHeightLE_ceil_exp ((hs j).2.2 i l)) hx' hy'

end Sections

end ArrayChowla.LocalLift
end
end

-- Chowla.LocalLift.Mean
/-! # The central-average child

An invariant observable may be read on the rational quotient. A lift of
a global polynomial into the original manifold is adjusted by one
constant central translation. Thus the global comparison needs no
approximation in this branch.
-/

noncomputable section
noncomputable section

open OAI.Erdos3 OAI.Erdos3.CircleFourier OAI.Erdos3.VectorPolynomial
open OAI.Erdos3.NilpotentLieBCHGroup Finset
open scoped TensorProduct
namespace ArrayChowla.LocalLift
open Direct (projectOrbit)
open Vertical (family quotientExponent quotientExponent_two)
open Vertical.Central (action action_coe direction direction_eq)

variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e n k : ℕ} {p : ℝ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M} {v : L}

theorem Data.constant_translate (a : Data D B π k p) (hz : ∀ w : L, ⁅v,w⁆ = 0)
    (hv : π v = 0) (t : Vertical.Angle) :
    let := D.metricSpace
    ∃ z, a.orbit.π z = 1 ∧ ∀ u i, a.orbit.read (z*u) i =
      (action D v hz).act t (a.orbit.read u i) := by
  let := D.metricSpace
  obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective t
  let x : D.RealGroup := realBCHLine (direction D v) r
  let z := D.filtration.realification.constantPolynomialOrbit (fun _ : Unit => 1) x
  refine ⟨z,?_,?_⟩
  · apply Subtype.ext
    apply NilpotentLieBCHGroup.ext
    change VectorPolynomial.map ((realificationLieHom π).toLinearMap.restrictScalars ℚ)
      (monomial (0 : Unit →₀ ℕ) x.coord) = 0
    have hx : realificationLieHom π x.coord = 0 := by
      change realificationLieHom π (r • direction D v) = 0
      rw [direction_eq,map_smul,map_smul,realificationLieHom_inclusion,hv,map_zero,
        smul_zero,smul_zero]
    rw [map_monomial]
    change monomial (0 : Unit →₀ ℕ) (realificationLieHom π x.coord) = _
    rw [hx,monomial,TensorProduct.tmul_zero]
  · intro u i
    rw [action_coe]
    simp only [orbit,OrbitNet.point,z,map_mul,NilpotentLieFiltration.polynomialOrbitEval_constant]
    rfl

variable {N P Q Q' H T : ℕ} {ε : ℝ}
  {g : Transport.Orbit B.filtration.realification}

theorem Data.mean_transfer (a : Data D B π (k+1) p)
    (hz : ∀ w : L, ⁅v,w⁆ = 0) (hv : π v = 0) (I : LieIdeal ℚ L)
    (hI : I.toSubmodule = Submodule.span ℚ {v}) (hI' : ∀ x ∈ I, π x = 0)
    [TopologicalSpace (ℝ ⊗[ℚ] (L ⧸ I))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ I))]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] (L ⧸ I))] [T2Space (ℝ ⊗[ℚ] (L ⧸ I))]
    (E : RationalFilteredNilmanifold (L ⧸ I) s n)
    (hf : E.filtration = quotientFiltration D.filtration I)
    (hΓ : E.lattice ≤ D.lattice.map (mapOfSteps
      (hL:=D.filtration.lowerCentralSeries_eq_bot) (hM:=E.filtration.lowerCentralSeries_eq_bot)
      (lieQuotientMap I)))
    (he : ∀ i j, rationalLogHeight (E.basis.repr (lieQuotientMap I (D.basis i)) j) ≤ p)
    (hE : E.GeometryComplexityLE p)
    {q : ℝ} (a' : Data E B (lieQuotientDescend I π hI') k q)
    (hp : 0 ≤ p) (hQ : (Q:ℝ) ≤ Real.exp p)
    (hQ' : Real.exp ((p+1+quotientExponent s)^(quotientExponent s)) ≤ Q') (hqq : Q ≤ Q')
    {C : Problem.{0} → Prop}
    (hc : C (a'.orbit.problem (Transport.progression B.filtration.realification) g N Q')) :
    let := D.metricSpace
    let l := Transport.progression B.filtration.realification
    (a.orbit.problem l g N Q).Branch P N ε T 0 1 C
      (a.orbit.averaged l g N Q (action D v hz) ε) := by
  let := D.metricSpace
  let := E.metricSpace
  let l := Transport.progression B.filtration.realification
  let f := projectOrbit D.filtration E.filtration (lieQuotientMap I) (quotient_layers I hf)
  have hproj (u) : a'.orbit.π (f u) = a.orbit.π u :=
    DFunLike.congr_fun (projection_comp D.filtration E.filtration B.filtration
      (lieQuotientMap I) (lieQuotientDescend I π hI') (quotient_layers I hf) a'.layers
      a.layers (fun _ => rfl)) _
  refine Problem.Branch.singleton _ hc ?_
  rintro r _ b F hF - ⟨h,hh,rfl⟩ hgap
  change ℕ → D.Space → ℂ at F
  have htest : LocalSieve.Allowed (X := D.Space) N Q dist F := hF
  obtain ⟨G,hG,hg⟩ := Vertical.descend_allowed D v hz I hI E hp a.source hE hΓ
    (fun i j => he j i) hQ hQ' hqq F htest
  have hag (n : ℕ) (hn : n < N) (u) (i : ℕ) :
      G n (a'.orbit.read (f u) i) = family (action D v hz) F n (a.orbit.read u i) := by
    simp only [orbit,OrbitNet.point,f,Direct.projectOrbit_eval]
    exact hg _ hn _
  refine ⟨G,hG,a'.orbit.read (f h),⟨f h,(hproj h).trans hh,rfl⟩,?_,?_⟩
  · refine hgap.trans_eq (congrArg (· + ε) ?_)
    exact expect_congr rfl fun i hi =>
      congrArg Complex.re (hag _ (Minimax.lt_length.mp (mem_range.mp hi)) h i).symm
  · rintro z ha - ⟨u',hu',rfl⟩
    obtain ⟨u,rfl⟩ := quotient_surjective I hf u'
    have hu := (hproj u).symm.trans hu'
    obtain ⟨t,hle⟩ := Vertical.overall_translate (action D v hz) htest (a.orbit.read u)
    obtain ⟨w,hw,ha'⟩ := a.constant_translate hz hv t
    have hw' := ha (a.orbit.read (w*u))
      ⟨w*u,by rw [map_mul,hw,one_mul]; exact hu,rfl⟩
    rw [show a.orbit.read (w*u) = fun n => (action D v hz).act t (a.orbit.read u n)
        from funext (ha' u)] at hw'
    refine (le_of_eq ?_).trans (hle.trans hw')
    exact expect_congr rfl fun i hi => congrArg Complex.re (hag _ (mem_range.mp hi) u i)

def meanHeight (s : ℕ) (p : ℝ) :=
  changeHeight (quotientHeight p) + ((quotientHeight p + 1 + quotientExponent s)^
    (quotientExponent s) + 1)

set_option maxRecDepth 4096 in
theorem Data.mean_branch (a : Data D B π (k+1) p)
    (hp : 0 ≤ p) (hz : ∀ w : L, ⁅v,w⁆ = 0) (hne : v ≠ 0) (hv : π v = 0)
    (hsize : ∀ i, rationalLogHeight (D.basis.repr v i) ≤ p)
    (hQ : 1 ≤ Q) (hq : (Q:ℝ) ≤ Real.exp p) (hg : g ∈ a.orbit.π.range)
    {q : ℝ} (hfinal : meanHeight s p ≤ q) :
    let := D.metricSpace
    let l := Transport.progression B.filtration.realification
    (a.orbit.problem l g (P*H) Q).Branch P (P*H) ε T 0 1 (Ranked s k P H q)
      (a.orbit.averaged l g (P*H) Q (action D v hz) ε) := by
  let := D.metricSpace
  let l := Transport.progression B.filtration.realification
  let I := centralIdeal v hz
  obtain ⟨n,_,E,hf,hΓ,hE,he⟩ := quotient_model D v I rfl hp a.source hsize
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (L ⧸ I))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ I)) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : ContinuousSMul ℝ (ℝ ⊗[ℚ] (L ⧸ I)) := inferInstance
  let : T2Space (ℝ ⊗[ℚ] (L ⧸ I)) := intrinsic_t2 E
  let := E.metricSpace
  have ha := quotientHeight_ge hp
  let a₀ := a.mono le_rfl ha
  have hI' := central_vanish hz hv
  have hp' := hp.trans ha
  let a' := a₀.quotient hp' I hI' (central_mem v hz) hne E hf hE he
  let r := (quotientHeight p+1+quotientExponent s)^(quotientExponent s)
  let Q' := ⌈Real.exp r⌉₊
  have hr : quotientHeight p ≤ r := by
    have h := quotientExponent_two s
    unfold r
    exact ((le_add_of_nonneg_right zero_le_one).trans (le_add_of_nonneg_right
      (Nat.cast_nonneg _))).trans (le_self_pow₀ (by linarith) (by omega))
  have hqq : Q ≤ Q' := Nat.cast_le (α := ℝ) |>.mp
    (hq.trans ((Real.exp_le_exp.mpr (ha.trans hr)).trans (Nat.le_ceil _)))
  refine a₀.mean_transfer (N := P*H) (P := P) (g := g) (ε := ε) (T := T)
    (C := Ranked s k P H q) (Q := Q) (Q' := Q') hz hv I rfl hI' E hf hΓ.le he hE a' hp'
    (hq.trans (Real.exp_le_exp.mpr ha)) (Nat.le_ceil _) hqq ?_
  have hr' := hp'.trans hr
  have hc := changeHeight_ge hp'
  have hc' : changeHeight (quotientHeight p) ≤ q :=
    (le_add_of_nonneg_right (add_nonneg hr' zero_le_one)).trans hfinal
  have hq' : r+1 ≤ q := (le_add_of_nonneg_left (hp'.trans hc)).trans hfinal
  refine Ranked.intrinsic (a'.mono le_rfl hc') (hQ.trans hqq)
    ((ceil_exp_le_exp_add_one hr').trans (Real.exp_le_exp.mpr hq')) ?_
  obtain ⟨u,hu⟩ := hg
  refine ⟨projectOrbit D.filtration E.filtration (lieQuotientMap I) (quotient_layers I hf) u,?_⟩
  exact (DFunLike.congr_fun (projection_comp D.filtration E.filtration B.filtration
    (lieQuotientMap I) (lieQuotientDescend I π hI') (quotient_layers I hf) a'.layers
    a.layers (fun _ => rfl)) _).trans hu

end ArrayChowla.LocalLift
end
end
