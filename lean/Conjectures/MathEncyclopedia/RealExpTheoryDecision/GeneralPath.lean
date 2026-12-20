import Mathlib
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.Extreme
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.GeneralMask

/- SPDX-License-Identifier: Apache-2.0
Adapted from Evan Sinclair Smith's formalization with OpenAI Codex.
https://github.com/evnsnclr/tarski-exponential/tree/1c54b50c1ae46677805bd24dca0f8018a317d6cc
Changes for v4.36.0 and Goldbach include regrouping modules, imports,
visibility, API updates, and explicit proofs and instances.
See Reduction for attribution and the Apache 2.0 license link.
-/

-- GeneralLinear.lean
section
noncomputable section
namespace TarskiDC.Reg
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter
open scoped Topology
variable {N : Type} [Field N] [LinearOrder N] [IsOrderedRing N]
    [TopologicalSpace N] [OrderTopology N] [L.Structure N]

abbrev Unary (g : N → N) :=
  (Set.univ : Set N).DefinableFun L (fun v : Fin 1 → N => g (v 0))

structure ScalarRules (N : Type) [Field N] [LinearOrder N] [IsOrderedRing N]
    [TopologicalSpace N] [OrderTopology N] [L.Structure N] : Prop where
  cont : ∀ {g : N → N} {x b : N}, Deriv g x b → ContinuousAt g x
  min : ∀ {g : N → N} {x b : N}, Deriv g x b → IsLocalMin g x → b = 0
  mean : ∀ {g dg : N → N} {a c : N}, Unary g → a < c →
    (∀ x ∈ Set.Icc a c, Deriv g x (dg x)) →
      ∃ x ∈ Set.Ioo a c, g c - g a = dg x * (c-a)

omit [L.Structure N] in
theorem symm_interval {p : N → Prop} (h : ∀ᶠ t in 𝓝 (0:N), p t) :
    ∃ r : N, 0 < r ∧ ∀ t ∈ Set.Icc (-r) r, p t := by
  obtain ⟨a, b, ⟨ha, hb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨r, hr, hu⟩ := exists_between (lt_min (neg_pos.mpr ha) hb)
  refine ⟨r, hr, fun t ht => hab ?_⟩
  constructor
  · linarith only [ht.1, (lt_min_iff.mp hu).1]
  · exact ht.2.trans_lt (lt_min_iff.mp hu).2

theorem abs_max (ha : Agrees N) (dc : DC N) {g : N → N} (hg : Unary g) {r : N}
    (hr : 0 < r) (hc : ∀ t ∈ Set.Icc (-r) r, ContinuousAt g t) :
    ∃ t ∈ Set.Icc (-r) r, ∀ y ∈ Set.Icc (-r) r, |g y| ≤ |g t| := by
  let S : Set (Fin 1 → N) := {x | |x 0| ≤ r}
  have hs : (Set.univ : Set N).Definable L S := Defs.absle ha (Defs.var 0) (Defs.const r)
  have hbox : ∀ x ∈ S, ∀ i : Fin 1, -r ≤ x i ∧ x i ≤ r := by
    intro x hx i
    rw [Subsingleton.elim i 0]
    exact abs_le.mp hx
  have hne : S.Nonempty := ⟨0, by simpa [S] using hr.le⟩
  have hcl : IsClosed S := isClosed_le (continuous_apply 0).abs continuous_const
  have hcont : ContinuousOn (fun x : Fin 1 → N => g (x 0)) S :=
    fun x hx => ((hc (x 0) (hbox x hx 0)).comp (f := fun v : Fin 1 → N => v 0) (continuous_apply 0).continuousAt).continuousWithinAt
  obtain ⟨a, ha', hmin⟩ := Extreme.minimum ha dc hbox hne hs hcl hg hcont
  obtain ⟨b, hb', hmax⟩ := Extreme.maximum ha dc hbox hne hs hcl hg hcont
  have bound (y : N) (hy : y ∈ Set.Icc (-r) r) :
      |g y| ≤ max |g (a 0)| |g (b 0)| := by
    have h : (fun _ : Fin 1 => y) ∈ S := abs_le.mpr hy
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans
      ((neg_abs_le _).trans (hmin _ h)), (hmax _ h).trans ((le_abs_self _).trans
        (le_max_right _ _))⟩
  rcases le_total |g (a 0)| |g (b 0)| with he|he
  · exact ⟨b 0, hbox b hb' 0, fun y hy => (bound y hy).trans (max_le he le_rfl)⟩
  · exact ⟨a 0, hbox a ha' 0, fun y hy => (bound y hy).trans (max_le le_rfl he)⟩

theorem mean_zero (R : ScalarRules N) {g dg : N → N} (hg : Unary g) (hg0 : g 0 = 0)
    {r : N} (hr : 0 < r) (hd : ∀ t ∈ Set.Icc (-r) r, Deriv g t (dg t))
    (t : N) (ht : t ∈ Set.Icc (-r) r) :
    ∃ z ∈ Set.Icc (-r) r, g t = dg z * t := by
  have hz : 0 ∈ Set.Icc (-r) r := ⟨neg_nonpos.mpr hr.le, hr.le⟩
  rcases lt_trichotomy t 0 with h|h|h
  · obtain ⟨z, htz, e⟩ := R.mean (dg := dg) hg h (fun x hx => hd x
      ⟨ht.1.trans hx.1, hx.2.trans hz.2⟩)
    refine ⟨z, ⟨ht.1.trans htz.1.le, htz.2.le.trans hz.2⟩, ?_⟩
    rw [hg0, zero_sub, zero_sub, mul_neg] at e
    exact neg_inj.mp e
  · exact ⟨0, hz, by simp [h, hg0]⟩
  · obtain ⟨z, htz, e⟩ := R.mean (dg := dg) hg h (fun x hx => hd x
      ⟨hz.1.trans hx.1, hx.2.trans ht.2⟩)
    exact ⟨z, ⟨hz.1.trans htz.1.le, htz.2.le.trans ht.2⟩, by simpa [hg0] using e⟩

variable {m : ℕ}

theorem linear_zero (ha : Agrees N) (dc : DC N) (R : ScalarRules N)
    (u : Fin m → N → N) (B : Fin m → Fin m → N → N)
    (hud : ∀ i, Unary (u i)) (hu0 : ∀ i, u i 0 = 0)
    (hc : ∀ i j, ContinuousAt (B i j) 0)
    (hd : ∀ᶠ t in 𝓝 (0:N), ∀ i, Deriv (u i) t (∑ j, B i j t * u j t)) :
    ∀ᶠ t in 𝓝 (0:N), ∀ i, u i t = 0 := by
  let C : N := (∑ i, ∑ j, |B i j 0|) + 1
  have hC : 0 < C := by unfold C; positivity
  have hclose : ∀ᶠ t in 𝓝 (0:N), ∀ i j, |B i j t| < C := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have h1 : |B i j 0| ≤ ∑ k, |B i k 0| :=
      Finset.single_le_sum (f := fun k => |B i k 0|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h2 : (∑ k, |B i k 0|) ≤ ∑ l, ∑ k, |B l k 0| :=
      Finset.single_le_sum (f := fun l => ∑ k, |B l k 0|) (fun _ _ => by positivity)
        (Finset.mem_univ i)
    exact (hc i j).abs.eventually (gt_mem_nhds ((h1.trans h2).trans_lt
      (lt_add_of_pos_right _ one_pos)))
  have hs : ∀ᶠ t in 𝓝 (0:N), t * ((m:N) * C) < 1 :=
    (continuousAt_id.mul continuousAt_const).eventually
      (gt_mem_nhds (by simp : (0:N) * ((m:N) * C) < 1))
  obtain ⟨r, hr, tall⟩ := symm_interval (hd.and (hclose.and hs))
  have hsmall := (tall r ⟨(neg_nonpos.mpr hr.le).trans hr.le, le_rfl⟩).2.2
  choose τ hτ hmax using fun i => abs_max ha dc (hud i) hr
    (fun t ht => R.cont ((tall t ht).1 i))
  filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr hr) hr] with t ht
  intro j
  by_contra hj
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun k => |u k (τ k)|)
    ⟨j, Finset.mem_univ j⟩
  let A := |u i (τ i)|
  have hA : 0 < A :=
    (abs_pos.mpr hj).trans_le ((hmax j t ht).trans (hi j (Finset.mem_univ j)))
  obtain ⟨z, hz, he⟩ := mean_zero R (dg := fun s => ∑ k, B i k s * u k s) (hud i) (hu0 i)
    hr (fun s h => (tall s h).1 i) (τ i) (hτ i)
  have he' : A ≤ r * ((m:N)*C) * A := by
    calc
      A = |∑ k, B i k z * u k z| * |τ i| := by unfold A; rw [he, abs_mul]
      _ ≤ (∑ _ : Fin m, C * A) * r := by
        apply mul_le_mul _ (abs_le.mpr (hτ i)) (abs_nonneg _) (by positivity)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
        intro k _
        rw [abs_mul]
        exact mul_le_mul ((tall z hz).2.1 i k).le
          ((hmax k z hz).trans (hi k (Finset.mem_univ k))) (abs_nonneg _) hC.le
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  exact (mul_lt_of_lt_one_left hA hsmall).not_ge he'

end TarskiDC.Reg
end
end

-- GeneralMinimum.lean
section
noncomputable section
namespace TarskiDC.Reg
open TarskiLift MvPolynomial FirstOrder FirstOrder.Language OMA.TarskiH3
variable {M N : Type} [Field M] [Field N] {n : ℕ}
    (f : M →+* N) (d : N → N) (S : Finset (Poly M n)) (P : Fin n → Poly M n)

def good (x : Fin n → N) : Prop :=
  (∀ p ∈ S, ev f d p x = 0) ∧ (jac f d P x).det ≠ 0

def denPoly (P : Fin n → Poly M n) := detPoly P ^ 2

def numPoly (P : Fin n → Poly M n) :=
  1 + (∑ i : Fin n, (X (.inl i) : Poly M n) ^ 2) * denPoly P

def weight (x : Fin n → N) : N := ev f d (numPoly P) x / ev f d (denPoly P) x

theorem ev_den (x : Fin n → N) : ev f d (denPoly P) x = (jac f d P x).det ^ 2 := by
  rw [← ev_detPoly]
  exact eval₂_pow _ _

theorem ev_num (x : Fin n → N) : ev f d (numPoly P) x =
    1 + (∑ i : Fin n, x i ^ 2) * (jac f d P x).det ^ 2 := by
  rw [← ev_den]
  simp [ev, numPoly, graph]

variable [LinearOrder N] [IsOrderedRing N]

def cap (b : N) : Set (Fin n → N) :=
  {x | (∀ p ∈ S, ev f d p x = 0) ∧ ev f d (numPoly P) x ≤ b * ev f d (denPoly P) x}

theorem cap_iff (b : N) (x : Fin n → N) :
    x ∈ cap f d S P b ↔ good f d S P x ∧ weight f d P x ≤ b := by
  by_cases hx : (jac f d P x).det = 0
  · simp [cap, ev_num, ev_den, hx, good, zero_lt_one.not_ge]
  have hp : 0 < ev f d (denPoly P) x := by rw [ev_den]; exact sq_pos_of_ne_zero hx
  simp only [cap, Set.mem_ofPred_eq, good, weight, div_le_iff₀ hp, hx, ne_eq,
    not_false_eq_true, and_true]

theorem cap_box (b : N) (x : Fin n → N) (hx : x ∈ cap f d S P b) (i : Fin n) :
    -(b + 1) ≤ x i ∧ x i ≤ b + 1 := by
  have hp := sq_pos_of_ne_zero ((cap_iff f d S P b x).mp hx).1.2
  have h := hx.2
  rw [ev_num, ev_den] at h
  have hs : ∑ j : Fin n, x j ^ 2 ≤ b := by
    apply le_of_mul_le_mul_right _ hp
    exact (le_add_of_nonneg_left zero_le_one).trans h
  have hi : x i ^ 2 ≤ b :=
    (Finset.single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)).trans hs
  constructor
  · nlinarith only [hi, sq_nonneg (x i + 1), sq_nonneg (x i)]
  · nlinarith only [hi, sq_nonneg (x i - 1), sq_nonneg (x i)]

variable [L.Structure N] {α : Type}

omit [IsOrderedRing N] in
theorem ev_term (ha : Agrees N) (p : Poly M n) (u : Fin n → α) :
    Defs.Td fun v : α → N => ev f E p (v ∘ u) := by
  unfold ev
  induction p using MvPolynomial.induction_on with
  | C r => simp only [eval₂_C]; exact Defs.const _
  | add p q hp hq => simp only [eval₂_add]; exact Defs.add ha hp hq
  | mul_X p i hp =>
    simp only [eval₂_mul, eval₂_X]
    apply Defs.mul ha hp
    cases i with
    | inl i => exact Defs.var (u i)
    | inr i => exact Defs.exp (Defs.var (u i))

omit [IsOrderedRing N] in
theorem cap_def (ha : Agrees N) (u : Fin n → α) {b : (α → N) → N} (hb : Defs.Td b) :
    Defs.D fun v => v ∘ u ∈ cap f E S P (b v) := by
  apply Defs.conj
  · have hq : Defs.D fun v : α → N => ∀ p : ↥S, ev f E p.val (v ∘ u) = 0 := by
      apply Defs.allIdx
      intro p
      simp only [le_antisymm_iff]
      exact Defs.conj (Defs.le ha (ev_term f ha p.val u) (Defs.const 0))
        (Defs.le ha (Defs.const 0) (ev_term f ha p.val u))
    simpa only [Finset.forall_coe] using hq
  · exact Defs.le ha (ev_term f ha (numPoly P) u)
      (Defs.mul ha hb (ev_term f ha (denPoly P) u))

variable [TopologicalSpace N] [OrderTopology N]

omit [L.Structure N] in
theorem ev_cont (hd : Continuous d) (p : Poly M n) : Continuous (ev f d p) := by
  unfold ev
  induction p using MvPolynomial.induction_on with
  | C r => simp only [eval₂_C]; exact continuous_const
  | add p q hp hq => simp only [eval₂_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [eval₂_mul, eval₂_X]
    apply hp.mul
    cases i with
    | inl i => exact continuous_apply i
    | inr i => exact hd.comp (continuous_apply i)

omit [L.Structure N] in
theorem cap_closed (hd : Continuous d) (b : N) : IsClosed (cap f d S P b) := by
  apply IsClosed.inter (s₁ := {x | ∀ p ∈ S, ev f d p x = 0})
    (s₂ := {x | ev f d (numPoly P) x ≤ b * ev f d (denPoly P) x})
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun _ =>
      isClosed_eq (ev_cont f d hd p) continuous_const
  · exact isClosed_le (ev_cont f d hd _) (continuous_const.mul (ev_cont f d hd _))

theorem best (ha : Agrees N) (dc : DC N) (hd : Continuous (E : N → N))
    (k : Fin n) (x : Fin n → N) (hx : good f E S P x) :
    ∃ a, good f E S P a ∧
      (∀ y, good f E S P y → weight f E P a ≤ weight f E P y) ∧
      (∀ y, good f E S P y → weight f E P y = weight f E P a → a k ≤ y k) := by
  let b := weight f E P x
  have hne : (cap f E S P b).Nonempty := ⟨x, (cap_iff ..).mpr ⟨hx, le_rfl⟩⟩
  have aux : Extreme.level (cap f E S P b) (weight f E P) =
      fun c => cap f E S P b ∩ cap f E S P c := by
    ext c y
    simp only [Extreme.level, Set.mem_ofPred_eq, Set.mem_inter_iff, cap_iff]
    tauto
  have hdef : Nested.Family (Extreme.level (cap f E S P b) (weight f E P)) := by
    rw [aux]
    exact Defs.conj (cap_def f S P ha Sum.inr (Defs.const b))
      (cap_def f S P ha Sum.inr (Defs.var (Sum.inl 0)))
  have hcl : ∀ r, IsClosed (Extreme.level (cap f E S P b) (weight f E P) r) := by
    rw [aux]
    exact fun r => (cap_closed f E S P hd b).inter (cap_closed f E S P hd r)
  obtain ⟨z, hz, hmin⟩ := Extreme.minimum_sublevels ha dc (cap_box f E S P b) hne hdef hcl
  obtain ⟨hgz, hzb⟩ := (cap_iff ..).mp hz
  let c := weight f E P z
  have hzmin (y) (hy : good f E S P y) : c ≤ weight f E P y := by
    by_cases h : weight f E P y ≤ b
    · exact hmin y ((cap_iff ..).mpr ⟨hy, h⟩)
    · exact hzb.trans (le_of_not_ge h)
  have hne' : (cap f E S P c).Nonempty := ⟨z, (cap_iff ..).mpr ⟨hgz, le_rfl⟩⟩
  have hd' : (Set.univ : Set N).Definable L (cap f E S P c) :=
    cap_def f S P ha id (Defs.const c)
  obtain ⟨a, ha', ham⟩ := Extreme.minimum (f := fun y => y k) ha dc
    (cap_box f E S P c) hne' hd' (cap_closed f E S P hd c)
    (Set.DefinableFun.proj L) (continuous_apply k).continuousOn
  obtain ⟨hga, hac⟩ := (cap_iff ..).mp ha'
  refine ⟨a, hga, fun y hy => hac.trans (hzmin y hy), fun y hy h => ?_⟩
  exact ham y ((cap_iff ..).mpr ⟨hy, h.trans_le hac⟩)

end TarskiDC.Reg
end
end

-- GeneralPath.lean
section
noncomputable section
namespace TarskiDC.Reg
open FirstOrder FirstOrder.Language OMA.TarskiH3 MvPolynomial Filter
open scoped Topology

variable {M N : Type} [Field M] [Field N] [LinearOrder N] [IsOrderedRing N]
    [TopologicalSpace N] [OrderTopology N] [L.Structure N]
    (f : M →+* N) {n : ℕ}

def ImplicitLaw (d : N → N) : Prop :=
  ∀ (n : ℕ) (P : Fin n → Poly M n) (k : Fin n) (a : Fin n → N),
    P k = X (.inl k) → (jac f d P a).det ≠ 0 →
    ∃ γ : N → Fin n → N, γ 0 = a ∧ ContinuousAt γ 0 ∧
      (∀ i, Unary (fun t => γ t i)) ∧ ∀ᶠ t in 𝓝 (0:N), γ t k = a k + t ∧
        ∀ p, Deriv (fun s => ev f d p (γ s)) t (ev f d (D P k p) (γ t) / (jac f d P (γ t)).det)

omit [TopologicalSpace N] [OrderTopology N] [IsOrderedRing N] in
theorem ev_path_def (ha : Agrees N) (γ : N → Fin n → N)
    (hγ : ∀ i, Unary (fun t => γ t i)) (p : Poly M n) :
    Unary (fun t => ev f E p (γ t)) := by
  have hp : (Set.univ : Set N).DefinableFun L (ev f E p) :=
    Set.TermDefinable.definable_tupleGraph _ _ (ev_term f ha p id)
  exact hp.comp (g := fun v : Fin 1 → N => γ (v 0)) hγ

omit [L.Structure N] in
theorem jac_cont {d : N → N} (hd : Continuous d) (P : Fin n → Poly M n) :
    Continuous fun x => (jac f d P x).det := by
  simp_rw [← ev_detPoly]
  exact ev_cont f d hd _

theorem preserve_path (ha : Agrees N) (dc : DC N) (hd : Continuous (E : N → N))
    (R : ScalarRules N) (s : Fin n → Bool) (P : Fin n → Poly M n) (k : Fin n)
    (a : Fin n → N) (hP : ∀ i, Clean s (P i)) (hreg : (jac f E P a).det ≠ 0)
    (htan : ∀ p, Clean s p → ev f E p a = 0 → ev f E (D P k p) a = 0)
    (γ : N → Fin n → N) (h0 : γ 0 = a) (hc : ContinuousAt γ 0)
    (hg : ∀ i, Unary (fun t => γ t i))
    (hder : ∀ᶠ t in 𝓝 (0:N), ∀ p, Deriv (fun u => ev f E p (γ u)) t
      (ev f E (D P k p) (γ t) / (jac f E P (γ t)).det)) :
    ∀ᶠ t in 𝓝 (0:N), ∀ p, Clean s p → ev f E p a = 0 → ev f E p (γ t) = 0 := by
  obtain ⟨m,q,c,hq,he,hrep⟩ := masked_ideal s f E P k a hP htan
  let u (i : Fin m) (t : N) := ev f E (q i) (γ t)
  let B (i j : Fin m) (t : N) := ev f E (c i j) (γ t) / (jac f E P (γ t)).det
  have hud : ∀ i, Unary (u i) := fun i => ev_path_def f ha γ hg (q i)
  have hu0 (i) : u i 0 = 0 := by rw [show u i 0 = ev f E (q i) (γ 0) from rfl, h0, hq]
  have hB (i j) : ContinuousAt (B i j) 0 :=
    ((ev_cont f E hd (c i j)).continuousAt.comp hc).div
      ((jac_cont f hd P).continuousAt.comp hc) (by simpa [h0] using hreg)
  have hu : ∀ᶠ t in 𝓝 (0:N), ∀ i, Deriv (u i) t (∑ j, B i j t * u j t) := by
    filter_upwards [hder] with t ht
    intro i
    have h := ht (q i)
    rw [he, Finset.sum_div] at h
    have e : (∑ j, B i j t * u j t) =
        ∑ j, (ev f E (c i j) (γ t) * ev f E (q j) (γ t)) / (jac f E P (γ t)).det := by
      apply Finset.sum_congr rfl
      intro j _
      unfold B u
      ring
    rw [e]
    exact h
  exact (linear_zero ha dc R u B hud hu0 hB hu).mono fun t ht => hrep (γ t) ht

end TarskiDC.Reg
end
end
