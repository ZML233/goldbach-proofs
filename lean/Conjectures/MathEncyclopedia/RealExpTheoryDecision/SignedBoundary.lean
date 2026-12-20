import Mathlib
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.SignedPair

/- SPDX-License-Identifier: Apache-2.0
Adapted from Evan Sinclair Smith's formalization with OpenAI Codex.
https://github.com/evnsnclr/tarski-exponential/tree/1c54b50c1ae46677805bd24dca0f8018a317d6cc
Changes for v4.36.0 and Goldbach include regrouping modules, imports,
visibility, API updates, and explicit proofs and instances.
See Reduction for attribution and the Apache 2.0 license link.
-/

-- SignedFinite.lean
section
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter MvPolynomial TarskiLift

variable {M K : Type} [Field M] [Field K] {n : ℕ}

theorem map_clean (f : M →+* K) (s : Fin n → Bool) {p : Poly M n} (hp : Clean s p) :
    Clean s (MvPolynomial.map f p) := by
  have h (q : Poly M n) : prune s (MvPolynomial.map f q) = MvPolynomial.map f (prune s q) := by
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp,hq]
    | mul_X p i hp =>
      cases i with
      | inl i => simp [hp]
      | inr i => cases h : s i <;> simp [hp,h]
  rw [Clean,h,show prune s p = p from hp]

theorem ev_map (f : M →+* K) (d : K → K) (p : Poly M n) (x : Fin n → K) :
    ev (RingHom.id K) d (MvPolynomial.map f p) x = ev f d p x := by
  simp [ev]

theorem jac_map (f : M →+* K) (d : K → K) (P : Fin n → Poly M n) (x : Fin n → K) :
    jac (RingHom.id K) d (fun i => MvPolynomial.map f (P i)) x = jac f d P x := by
  ext i j
  simp [jac,grad,pderiv_map,ev_map]

variable [L.Structure K] [LinearOrder K] [IsOrderedRing K]

omit [Field K] [L.Structure K] [LinearOrder K] [IsOrderedRing K] in
theorem rep_iff (x y : ℕ → K) :
    rep x = rep y ↔ ∀ᶠ j in U.toFilter, x j = y j := by
  constructor
  · exact fun e => Quotient.exact e
  · exact fun e => Quotient.sound e

omit [Field K] [LinearOrder K] [IsOrderedRing K] in
theorem rep_fun2 (p : L.Functions 2) (x y : ℕ → K) :
    Structure.funMap (L := L) p ![rep x, rep y] =
    rep (fun i => Structure.funMap (L := L) p ![x i,y i]) := by
  let v : Fin 2 → ℕ → K := ![x,y]
  have hl : (fun i => rep (v i)) = ![rep x, rep y] := by funext j; fin_cases j <;> rfl
  have hr (s : ℕ) : (fun i => v i s) = ![x s,y s] := by funext j; fin_cases j <;> rfl
  have h : Structure.funMap (L := L) p (fun i => rep (v i)) =
      rep (fun j => Structure.funMap (L := L) p (fun i => v i j)) :=
    Ultraproduct.funMap_cast (M := fun _ : ℕ => K) (u := U) p v
  simpa only [hl,hr] using h

section
variable [Field (Up K)] [LinearOrder (Up K)] [IsOrderedRing (Up K)]

omit [IsOrderedRing (Up K)] [IsOrderedRing K] in
theorem rep_add (a : Agrees K) (b : Agrees (Up K)) (x y : ℕ → K) :
    rep x + rep y = rep (fun i => x i + y i) := by
  simp only [← a.add,← b.add,plus,rep_fun2]

omit [IsOrderedRing (Up K)] [IsOrderedRing K] in
theorem rep_mul (a : Agrees K) (b : Agrees (Up K)) (x y : ℕ → K) :
    rep x * rep y = rep (fun i => x i * y i) := by
  simp only [← a.mul,← b.mul,times,rep_fun2]

omit [IsOrderedRing (Up K)] [IsOrderedRing K] in
theorem rep_eval (a : Agrees K) (b : Agrees (Up K)) (x : ℕ → Fin n → K) (p : Poly K n) :
    ev (diagonal a b) E p (fun i => rep (fun j => x j i)) =
      rep (fun j => ev (RingHom.id K) E p (x j)) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [ev,eval₂_C,RingHom.id_apply]; rfl
  | add p q hp hq =>
    unfold ev at *
    simp only [eval₂_add,hp,hq,rep_add a b]
  | mul_X p i hp =>
    unfold ev at *
    simp only [eval₂_mul,eval₂_X,hp]
    cases i <;> simp only [graph,Sum.elim_inl,Sum.elim_inr,id_eq,Function.comp_apply,
      rep_exp,rep_mul a b]

omit [IsOrderedRing (Up K)] [IsOrderedRing K] in
theorem no_fresh (a : Agrees K) (b : Agrees (Up K)) (x : ℕ → Fin n → K)
    (hi : Function.Injective x) : ¬∃ y, diagonal a b ∘ y = (fun i => rep (fun j => x j i)) := by
  rintro ⟨y,h⟩
  have ha : ∀ᶠ j in U.toFilter, ∀ i, y i = x j i :=
    eventually_all.mpr fun i => (rep_iff _ _).mp (congrFun h i)
  obtain ⟨j,hj⟩ := ha.exists
  obtain ⟨k,hk,hgt⟩ := (ha.and ((eventually_gt_atTop j).filter_mono Nat.hyperfilter_le_atTop)).exists
  exact hgt.ne (hi ((funext hj).symm.trans (funext hk)))

def roots (P : Fin n → Poly K n) : Set (Fin n → K) :=
  {x | (∀ i, ev (RingHom.id K) E (P i) x = 0) ∧ (jac (RingHom.id K) E P x).det ≠ 0}

omit [IsOrderedRing (Up K)] [IsOrderedRing K] in
theorem finite_of_diag (a : Agrees K) (b : Agrees (Up K)) {s : Fin n → Bool}
    (hd : Descends (diagonal a b) E s) (P : Fin n → Poly K n) (hP : ∀ i, Clean s (P i)) :
    (roots P).Finite := by
  by_contra hn
  have : Infinite ↥(roots P) := Set.infinite_coe_iff.mpr hn
  let X := Infinite.natEmbedding ↥(roots P)
  let x := fun j => (X j).val
  have hi : Function.Injective x := fun _ _ h => X.injective (Subtype.ext h)
  apply no_fresh a b x hi
  apply hd
  refine ⟨P,hP,?_,?_⟩
  · intro i
    rw [rep_eval,← map_zero (diagonal a b)]
    exact (rep_iff _ _).mpr (Eventually.of_forall fun j => (X j).property.1 i)
  · rw [← ev_detPoly,rep_eval,← map_zero (diagonal a b)]
    intro he
    obtain ⟨j,hj⟩ := ((rep_iff _ _).mp he).exists
    exact (X j).property.2 ((ev_detPoly _ _ _ _).symm.trans hj)

end

variable [L.Structure M] [LinearOrder M] [IsOrderedRing M] {f : M →+* K} {l : ℕ}

theorem finite_roots (h : Pair f) (ih : Below l) {s : Fin n → Bool} (hs : slots s < l)
    (P : Fin n → Poly K n) (hP : ∀ i, Clean s (P i)) :
    (roots P).Finite := by
  obtain ⟨g,p,j,a,_⟩ := field_exists (Theory.model_union_iff.mp h.up).1
  exact finite_of_diag h.b a (ih (h.diag a) s hs) P hP

theorem finite_fiber (h : Pair f) (ih : Below l) {s : Fin n → Bool} (hs : slots s < l)
    {P : Fin n → Poly M n} (hP : ∀ i, Clean s (P i)) {k : Fin n} (hk : P k = X (.inl k))
    (hr : ∀ x ∈ curve f E P k, (jac f E P x).det ≠ 0) (t : K) :
    (fiber (curve f E P k) k t).Finite := by
  let Q := fun i => MvPolynomial.map f (P i)
  have hQ (i) : Clean s (Q i) := map_clean f s (hP i)
  let g : Poly K n := X (.inl k) - C t
  have hg : Clean s g := by simp [Clean,g]
  apply (finite_roots h ih hs _ (clean_update s hQ k hg)).subset
  rintro x ⟨hx,ht⟩
  constructor
  · intro i
    by_cases hi : i = k
    · subst i
      simp [g,ev,graph,ht]
    · rw [Function.update_of_ne hi]
      exact (ev_map f E (P i) x).trans (hx i hi)
  · have heq : jac (RingHom.id K) E (Function.update Q k g) x =
        jac (RingHom.id K) E Q x := by
      ext i j
      by_cases hi : i = k
      · subst i; simp [jac,grad,hk,Q,g]
      · simp [jac,Function.update_of_ne hi]
    rw [heq,jac_map]
    exact hr x hx

end TarskiDC.Reg.Signed
end
end

-- SignedSections.lean
section
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter MvPolynomial TarskiLift

variable {M K : Type} [L.Structure M] [L.Structure K]
    [Field M] [LinearOrder M] [IsOrderedRing M] [Field K] [LinearOrder K] [IsOrderedRing K]
    {f : M →+* K} {n l : ℕ}

def repVec (x : ℕ → Fin n → K) : Fin n → Up K := fun i => rep (fun j => x j i)

theorem finite_of_up (h : Pair f) (ih : Below l) {s : Fin n → Bool} (hs : slots s < l)
    (S : Set (Fin n → K))
    (hr : ∀ [Field (Up K)] [LinearOrder (Up K)] [IsOrderedRing (Up K)]
      (a : Agrees (Up K)) (x : ℕ → Fin n → K), (∀ j, x j ∈ S) →
       RegularOn (diagonal h.b a) E s (repVec x)) :
    S.Finite := by
  by_contra hn
  have : Infinite ↥S := Set.infinite_coe_iff.mpr hn
  let X := Infinite.natEmbedding ↥S
  let x := fun j => (X j).val
  have hi : Function.Injective x := fun _ _ h => X.injective (Subtype.ext h)
  obtain ⟨g,p,j,a,_⟩ := field_exists (Theory.model_union_iff.mp h.up).1
  exact no_fresh h.b a x hi (ih (h.diag a) s hs _ (hr a x (fun j => (X j).property)))

section
variable [Field (Up K)] [LinearOrder (Up K)] [IsOrderedRing (Up K)]
    (h : Pair f) (a : Agrees (Up K))

omit [IsOrderedRing M] [IsOrderedRing (Up K)] [IsOrderedRing K] in
theorem rep_ev_map (x : ℕ → Fin n → K) (p : Poly M n) :
    ev (diagonal h.b a) E (MvPolynomial.map f p) (repVec x) =
      rep (fun j => ev f E p (x j)) := by
  unfold repVec; rw [rep_eval]
  simp_rw [ev_map]

omit [IsOrderedRing M] [IsOrderedRing (Up K)] [IsOrderedRing K] in
theorem rep_ev_iff (x : ℕ → Fin n → K) (p : Poly M n) :
    ev (diagonal h.b a) E (MvPolynomial.map f p) (repVec x) = 0 ↔
      ∀ᶠ j in U.toFilter, ev f E p (x j) = 0 := by
  rw [rep_ev_map h a, ← map_zero (diagonal h.b a)]
  exact rep_iff _ _

omit [IsOrderedRing M] [IsOrderedRing (Up K)] [IsOrderedRing K] in
theorem rep_curve_iff (x : ℕ → Fin n → K) (P : Fin n → Poly M n) (k : Fin n) :
    repVec x ∈ curve (diagonal h.b a) E (fun i => MvPolynomial.map f (P i)) k ↔
      ∀ᶠ j in U.toFilter, x j ∈ curve f E P k := by
  constructor
  · intro hy
    apply eventually_all.mpr
    intro i
    by_cases hi : i = k
    · exact Eventually.of_forall fun _ hn => (hn hi).elim
    exact ((rep_ev_iff h a x (P i)).mp (hy i hi)).mono fun _ he _ => he
  · intro hy i hi
    exact (rep_ev_iff h a x (P i)).mpr (hy.mono fun _ hx => hx i hi)

omit [IsOrderedRing M] [IsOrderedRing (Up K)] [IsOrderedRing K] in
theorem rep_regular {P : Fin n → Poly M n} {k : Fin n}
    (hr : ∀ x ∈ curve f E P k, (jac f E P x).det ≠ 0) :
    ∀ z ∈ curve (diagonal h.b a) E (fun i => MvPolynomial.map f (P i)) k,
      (jac (diagonal h.b a) E (fun i => MvPolynomial.map f (P i)) z).det ≠ 0 := by
  intro z hz hn
  choose y hy using fun i => Quotient.exists_rep (z i)
  let x : ℕ → Fin n → K := fun j i => y i j
  have heq : repVec x = z := funext hy
  rw [← heq] at hz hn
  have hc := (rep_curve_iff h a x P k).mp hz
  unfold repVec at hn; rw [← ev_detPoly,rep_eval,← map_zero (diagonal h.b a)] at hn
  obtain ⟨j,hj,hj'⟩ := (hc.and ((rep_iff _ _).mp hn)).exists
  rw [ev_detPoly,jac_map] at hj'
  exact hr _ hj hj'

end

theorem finite_level (h : Pair f) (ih : Below l) {s : Fin n → Bool} (hs : slots s < l)
    {P : Fin n → Poly M n} (hP : ∀ i, Clean s (P i)) {k : Fin n} (hk : P k = X (.inl k))
    (hr : ∀ x ∈ curve f E P k, (jac f E P x).det ≠ 0) (t : K) :
    {x | x ∈ curve f E P k ∧ size x = t}.Finite := by
  apply finite_of_up h ih hs
  intro g o i a x hx
  let : TopologicalSpace (Up K) := Preorder.topology _
  let : OrderTopology (Up K) := ⟨rfl⟩
  have hp := h.diag a
  have hx' := (rep_curve_iff h a x P k).mpr (Eventually.of_forall fun j => (hx j).1)
  have hlev : size (repVec x) = diagonal h.b a t := by
    unfold repVec; rw [← ev_size (diagonal h.b a) E,rep_eval]
    simp_rw [ev_size]
    exact (rep_iff _ _).mpr (Eventually.of_forall fun j => (hx j).2)
  exact level_regular _ _ _ a hp.dk hp.laws (fun i => map_clean f s (hP i))
    (by simp [hk]) (rep_regular h a hr) hx' hlev

end TarskiDC.Reg.Signed
end
end

-- SignedBoundary.lean
section
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter MvPolynomial TarskiLift

variable {M K : Type} [L.Structure M] [L.Structure K]
    [Field M] [LinearOrder M] [IsOrderedRing M] [Field K] [LinearOrder K] [IsOrderedRing K]
    {f : M →+* K} {n : ℕ} {P : Fin n → Poly M n} {k : Fin n} {x : Fin n → K}

theorem choose_size (h : Pair f) (hb : ∀ i, ∃ b : M, |x i| ≤ f b)
    (hfin : (fiber (curve f E P k) k (x k)).Finite) :
    ∃ c : M, size x < f c ∧ ∀ y ∈ curve f E P k, size y = f c → y k ≠ x k := by
  choose b hb using hb
  have hs : size x ≤ f (size b) := by
    simp only [size,map_sum,map_pow]
    apply Finset.sum_le_sum
    intro i _
    exact sq_le_sq.mpr ((hb i).trans (le_abs_self _))
  have hf : (f ⁻¹' (size '' fiber (curve f E P k) k (x k))).Finite :=
    (hfin.image size).preimage h.mono.injective.injOn
  obtain ⟨b',hb'⟩ := hf.bddAbove
  obtain ⟨c,hc⟩ := exists_gt (max (size b) b')
  refine ⟨c,hs.trans_lt (h.mono (lt_of_le_of_lt (le_max_left _ _) hc)),?_⟩
  intro y hy he hy'
  exact (lt_of_le_of_lt (le_max_right _ _) hc).not_ge
    (hb' (show c ∈ f ⁻¹' (size '' fiber (curve f E P k) k (x k)) from ⟨y,⟨hy,hy'⟩,he⟩))

variable [TopologicalSpace K] [OrderTopology K]

theorem boundary_interval (h : Pair f) {S : Set (Fin n → K)} (hS : CompactData S)
    {q : K} (hw : Wide f q) (hb : ∃ b : M, |q| ≤ f b)
    (hd : ∀ y ∈ S, ∃ z, f ∘ z = y) (hn : ∀ y ∈ S, y k ≠ q) :
    ∃ l r : M, f l < q ∧ q < f r ∧ ∀ y ∈ S, y k ∉ Set.Icc (f l) (f r) := by
  obtain ⟨b,hb⟩ := hb
  obtain ⟨hs,hc,u,v,hbox⟩ := hS
  have hl : ∃ l : M, f l < q ∧ ∀ y ∈ S, y k ≤ q → y k < f l := by
    let A := S ∩ {y | y k ≤ q}
    by_cases hne : A.Nonempty
    · have hA : CompactData A :=
        ⟨hs.inter (Defs.le h.b (Defs.var k) (Defs.const q)),
          hc.inter (isClosed_le (continuous_apply k) continuous_const),u,v,fun y hy => hbox y hy.1⟩
      obtain ⟨y,hy,hm⟩ := max_coord k h.b h.dk hA hne
      have hlt : y k < q := lt_of_le_of_ne hy.2 (hn _ hy.1)
      obtain ⟨z,rfl⟩ := hd _ hy.1
      obtain ⟨l,hzl,hlq⟩ := hw.1 (z k) hlt
      exact ⟨l,hlq,fun y hy hle => (hm y ⟨hy,hle⟩).trans_lt hzl⟩
    · refine ⟨-b-1,?_,fun y hy hle => (hne ⟨y,hy,hle⟩).elim⟩
      rw [map_sub,map_neg,map_one]
      linarith [(abs_le.mp hb).1]
  have hr : ∃ r : M, q < f r ∧ ∀ y ∈ S, q ≤ y k → f r < y k := by
    let A := S ∩ {y | q ≤ y k}
    by_cases hne : A.Nonempty
    · have hA : CompactData A :=
        ⟨hs.inter (Defs.le h.b (Defs.const q) (Defs.var k)),
          hc.inter (isClosed_le continuous_const (continuous_apply k)),u,v,fun y hy => hbox y hy.1⟩
      obtain ⟨y,hy,hm⟩ := min_coord k h.b h.dk hA hne
      have hlt : q < y k := lt_of_le_of_ne hy.2 (hn _ hy.1).symm
      obtain ⟨z,rfl⟩ := hd _ hy.1
      obtain ⟨r,hqr,hrz⟩ := hw.2 (z k) hlt
      exact ⟨r,hqr,fun y hy hle => hrz.trans_le (hm y ⟨hy,hle⟩)⟩
    · refine ⟨b+1,?_,fun y hy hle => (hne ⟨y,hy,hle⟩).elim⟩
      rw [map_add,map_one]
      linarith [(abs_le.mp hb).2]
  obtain ⟨l,hl,hl'⟩ := hl
  obtain ⟨r,hr,hr'⟩ := hr
  refine ⟨l,r,hl,hr,fun y hy hi => ?_⟩
  rcases le_total (y k) q with hle|hle
  · exact (hl' y hy hle).not_ge hi.1
  · exact (hr' y hy hle).not_ge hi.2

theorem truncate (h : Pair f) {l : ℕ} (ih : Below l) {s : Fin n → Bool} (hs : slots s < l)
    (hP : ∀ i, Clean s (P i)) (hk : P k = X (.inl k))
    (hr : ∀ x ∈ curve f E P k, (jac f E P x).det ≠ 0)
    (hw : Wide f (x k)) (hb : ∀ i, ∃ b : M, |x i| ≤ f b) :
    ∃ c u v : M, size x < f c ∧ f u < x k ∧ x k < f v ∧
      ∀ t ∈ Set.Icc (f u) (f v), ∀ y ∈ fiber (trunc f E P k (f c)) k t, size y < f c := by
  obtain ⟨c,hc,hn⟩ := choose_size h hb (finite_fiber h ih hs hP hk hr (x k))
  let S := {y | y ∈ curve f E P k ∧ size y = f c}
  have hS : CompactData S :=
    ⟨(curve_def f P k h.b).inter (defeq_term h.b (size_term h.b) (Defs.const (f c))),
      (curve_closed f E P k (exp_cont h.laws)).inter (isClosed_eq size_cont continuous_const),
      fun _ => -(f c + 1), fun _ => f c + 1, fun y hy => size_box hy.2.le⟩
  have hd : ∀ y ∈ S, ∃ z, f ∘ z = y := fun y hy =>
    ih h s hs y (level_regular f P k h.b h.dk h.laws hP hk hr hy.1 hy.2)
  obtain ⟨u,v,hu,hv,hcut⟩ := boundary_interval h hS hw (hb k) hd (k := k)
    (fun y hy => hn y hy.1 hy.2)
  refine ⟨c,u,v,hc,hu,hv,?_⟩
  rintro t ht y ⟨⟨hy,hle⟩,rfl⟩
  exact lt_of_le_of_ne hle fun he => hcut _ ⟨hy,he⟩ ht

end TarskiDC.Reg.Signed
end
end
