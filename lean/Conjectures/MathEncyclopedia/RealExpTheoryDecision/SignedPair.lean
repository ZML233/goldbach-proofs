import Mathlib
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.BoxTransfer
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.SignedChange

/- SPDX-License-Identifier: Apache-2.0
Adapted from Evan Sinclair Smith's formalization with OpenAI Codex.
https://github.com/evnsnclr/tarski-exponential/tree/1c54b50c1ae46677805bd24dca0f8018a317d6cc
Changes for v4.36.0 and Goldbach include regrouping modules, imports,
visibility, API updates, and explicit proofs and instances.
See Reduction for attribution and the Apache 2.0 license link.
-/

-- SignedSigns.lean
section
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter
open scoped Topology
variable {K : Type} [Field K] [LinearOrder K] [IsOrderedRing K] {n : ℕ}

def marker (g J : (Fin n → K) → K) : Bool → Set (Fin n → K)
  | false => {x | 0 ≤ g x ∨ 0 < J x}
  | true => {x | g x < 0 ∧ 0 < J x}

omit [IsOrderedRing K] in
theorem marker_def [L.Structure K] (a : Agrees K)
    {g J : (Fin n → K) → K} (hg : Defs.Td g) (hJ : Defs.Td J)
    (b : Bool) : (Set.univ : Set K).Definable L (marker g J b) := by
  have hp : Defs.D fun x => 0 < J x := by
    simpa only [Defs.D, Set.compl_ofPred, not_le] using (Defs.le a hJ (Defs.const 0)).compl
  cases b
  · exact (Defs.le a (Defs.const 0) hg).union hp
  · apply Defs.conj _ hp
    simpa only [Defs.D, Set.compl_ofPred, not_le] using (Defs.le a (Defs.const 0) hg).compl

variable [TopologicalSpace K] [OrderTopology K] {q : K}

theorem cross_pos {g : K → K} {b : K} (h : Deriv g q b) (hp : 0 < b) (hg : g q = 0) :
    ∀ᶠ t in 𝓝 q, (t < q → g t < 0) ∧ (q < t → 0 < g t) := by
  obtain ⟨δ,hδ,hs⟩ := h _ (half_pos hp)
  filter_upwards [eventually_abs_sub_lt q hδ] with t ht
  have he := hs t ht
  rw [hg,sub_zero] at he
  constructor
  · intro hlt
    rw [abs_of_neg (sub_neg.mpr hlt)] at he
    linarith only [(abs_le.mp he).2,mul_neg_of_pos_of_neg hp (sub_neg.mpr hlt)]
  · intro hlt
    rw [abs_of_pos (sub_pos.mpr hlt)] at he
    linarith only [(abs_le.mp he).1,mul_pos hp (sub_pos.mpr hlt)]

theorem cross_neg {g : K → K} {b : K} (h : Deriv g q b) (hp : b < 0) (hg : g q = 0) :
    ∀ᶠ t in 𝓝 q, (t < q → 0 < g t) ∧ (q < t → g t < 0) := by
  obtain ⟨δ,hδ,hs⟩ := h _ (half_pos (neg_pos.mpr hp))
  filter_upwards [eventually_abs_sub_lt q hδ] with t ht
  have he := hs t ht
  rw [hg,sub_zero] at he
  constructor
  · intro hlt
    rw [abs_of_neg (sub_neg.mpr hlt)] at he
    linarith only [(abs_le.mp he).1,mul_pos_of_neg_of_neg hp (sub_neg.mpr hlt)]
  · intro hlt
    rw [abs_of_pos (sub_pos.mpr hlt)] at he
    linarith only [(abs_le.mp he).2,mul_neg_of_neg_of_pos hp (sub_pos.mpr hlt)]

omit [IsOrderedRing K] in
theorem pos_same {g : K → K} (hc : ContinuousAt g q) (h : g q ≠ 0) :
    ∀ᶠ t in 𝓝 q, (0 < g t ↔ 0 < g q) := by
  rcases lt_or_gt_of_ne h with h|h
  · filter_upwards [hc.eventually (gt_mem_nhds h)] with t ht
    exact iff_of_false ht.not_gt h.not_gt
  · filter_upwards [hc.eventually (lt_mem_nhds h)] with t ht
    exact iff_of_true ht h

theorem marker_behavior {g J : (Fin n → K) → K} {x : Fin n → K} {γ : K → Fin n → K}
    (hc : Continuous g) (hj : Continuous J) (hx : J x ≠ 0)
    (hγ : γ q = x) (hcont : ContinuousAt γ q)
    (hd : g x = 0 → ∃ b : K, 0 < b ∧ Deriv (fun t => g (γ t)) q (b / J x)) :
    Stable (marker g J) q x γ ∧ (g x = 0 → Falls (marker g J) q x γ) := by
  have hsgn : ∀ᶠ t in 𝓝 q, 0 < J (γ t) ↔ 0 < J x := by
    simpa only [hγ] using pos_same (hj.continuousAt.comp' hcont) (by simpa [hγ] using hx)
  by_cases hzero : g x = 0
  · obtain ⟨b,hb,hder⟩ := hd hzero
    have h0 : g (γ q) = 0 := by rw [hγ,hzero]
    rcases lt_or_gt_of_ne hx with hneg|hpos
    · have hs := (cross_neg hder (div_neg_of_pos_of_neg hb hneg) h0).and hsgn
      constructor
      · filter_upwards [hs] with t ht
        constructor
        · intro hle i hi
          have hy : 0 ≤ g (γ t) := hle.eq_or_lt.elim (fun eq => eq.symm ▸ h0.ge)
            (fun hl => (ht.1.1 hl).le)
          cases i
          · exact Or.inl hy
          · exact (hneg.not_gt hi.2).elim
        · intro _ i hi
          cases i
          · exact Or.inl hzero.ge
          · exact (hneg.not_gt (ht.2.mp hi.2)).elim
      · intro _
        right
        refine ⟨false,Or.inl hzero.ge,?_⟩
        filter_upwards [hs.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hgt
        exact fun h => h.elim (ht.1.2 hgt).not_ge (fun hz => hneg.not_gt (ht.2.mp hz))
    · have hs := (cross_pos hder (div_pos hb hpos) h0).and hsgn
      constructor
      · filter_upwards [hs] with t ht
        constructor
        · intro _ i hi
          cases i
          · exact Or.inr (ht.2.mpr hpos)
          · exact (hi.1.ne hzero).elim
        · intro hle i hi
          have hy : 0 ≤ g (γ t) := hle.eq_or_lt.elim (fun eq => eq ▸ h0.ge)
            (fun hl => (ht.1.2 hl).le)
          cases i
          · exact Or.inr hpos
          · exact (hi.1.not_ge hy).elim
      · intro _
        left
        refine ⟨true,fun h => h.1.ne hzero,?_⟩
        filter_upwards [hs.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hlt
        exact ⟨ht.1.1 hlt,ht.2.mpr hpos⟩
  · have hgn : ∀ᶠ t in 𝓝 q, g (γ t) < 0 ↔ g x < 0 := by
      simpa only [Pi.neg_apply,hγ,neg_pos] using pos_same (hc.continuousAt.comp' hcont).neg
        (by simpa [hγ] using hzero)
    refine ⟨?_, fun h => (hzero h).elim⟩
    filter_upwards [hsgn,hgn] with t ht hu
    have he (b : Bool) : γ t ∈ marker g J b ↔ x ∈ marker g J b := by
      cases b
      · exact or_congr (by rw [← not_lt,← not_lt,hu]) ht
      · exact and_congr hu ht
    exact ⟨fun _ i => (he i).mpr, fun _ i => (he i).mp⟩

end TarskiDC.Reg.Signed
end
end

-- SignedCurve.lean
section
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter MvPolynomial TarskiLift TarskiContract
open scoped Topology

variable {M K : Type} [Field M] [Field K] {n : ℕ}
variable (f : M →+* K) (d : K → K) (P : Fin n → Poly M n) (k : Fin n)

def curve : Set (Fin n → K) := {x | ∀ i, i ≠ k → ev f d (P i) x = 0}
def size (x : Fin n → K) := ∑ i, x i ^ 2
def sizePoly : Poly M n := ∑ i : Fin n, X (.inl i) ^ 2

theorem ev_size (x : Fin n → K) : ev f d sizePoly x = size x := by
  simp [ev, graph, sizePoly, size]

theorem clean_size (s : Fin n → Bool) : Clean (M := M) s sizePoly := by
  simp [Clean, sizePoly]

theorem projected {x : Fin n → K} (hk : P k = X (.inl k)) (hx : x ∈ curve f d P k) :
    systemAt f d P x = Pi.single k (x k) := by
  funext i
  by_cases h : i = k
  · subst i; simp [systemAt,hk]
  · simp [systemAt,hx _ h,Pi.single_eq_of_ne h]

variable [LinearOrder K] [IsOrderedRing K]

def trunc (b : K) : Set (Fin n → K) := {x | x ∈ curve f d P k ∧ size x ≤ b}

theorem size_box {x : Fin n → K} {b : K} (hb : size x ≤ b) (i : Fin n) :
    -(b + 1) ≤ x i ∧ x i ≤ b + 1 := by
  have hi : x i ^ 2 ≤ b :=
    (Finset.single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)).trans hb
  constructor <;> nlinarith [sq_nonneg (x i - 1),sq_nonneg (x i + 1),sq_nonneg (x i)]

variable [L.Structure K] (a : Agrees K)

omit [IsOrderedRing K] in
theorem curve_def (ha : Agrees K) :
    (Set.univ : Set K).Definable L (curve f E P k) := by
  have h : Defs.D fun v : Fin n → K => ∀ i : {i // i ≠ k}, ev f E (P i.val) v = 0 := by
    apply Defs.allIdx
    intro i
    exact defeq_term ha (ev_term f ha (P i.val) id) (Defs.const 0)
  simpa only [curve,Defs.D, Subtype.forall] using h

omit [IsOrderedRing K] in
theorem size_term (ha : Agrees K) : Defs.Td (size : (Fin n → K) → K) := by
  simpa only [Function.comp_id,ev_size] using ev_term (RingHom.id K) ha sizePoly (id : Fin n → Fin n)

omit [IsOrderedRing K] in
theorem trunc_def (ha : Agrees K) (b : K) :
    (Set.univ : Set K).Definable L (trunc f E P k b) :=
  (curve_def f P k ha).inter (Defs.le ha (size_term ha) (Defs.const b))

variable [TopologicalSpace K] [OrderTopology K]
omit [L.Structure K] in
theorem size_cont : Continuous (size : (Fin n → K) → K) := by
  unfold size
  fun_prop

omit [L.Structure K] in
theorem curve_closed (hd : Continuous d) : IsClosed (curve f d P k) := by
  simp only [curve, Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (ev_cont f d hd _) continuous_const

theorem trunc_data (ha : Agrees K) (he : ExpLaws (E : K → K)) (b : K) :
    CompactData (trunc f E P k b) :=
  ⟨trunc_def f P k ha b, (curve_closed f E P k (exp_cont he)).inter
    (isClosed_le size_cont continuous_const), fun _ => -(b+1), fun _ => b+1,
    fun _ hx => size_box hx.2⟩

omit [IsOrderedRing K] [L.Structure K] [TopologicalSpace K] [OrderTopology K] in
theorem deriv_shift {g : K → K} {β : K} (h : Deriv g 0 β) (q : K) :
    Deriv (fun t => g (t-q)) q β := by
  intro ε hp
  obtain ⟨δ,hd,hs⟩ := h ε hp
  refine ⟨δ,hd,fun t ht => ?_⟩
  simpa only [sub_self,sub_zero] using hs (t-q) (by simpa using ht)

theorem chart_at (ha : Agrees K) (dc : DC K) (he : ExpLaws (E : K → K))
    (hk : P k = X (.inl k)) {b q : K} {x : Fin n → K}
    (hx : x ∈ curve f E P k) (hq : x k = q) (hb : size x < b)
    (hr : (jac f E P x).det ≠ 0) :
    ∃ F : Chart (trunc f E P k b) k q x,
      ∀ p : Poly M n, Deriv (fun t => ev f E p (F.path t)) q
        (ev f E (D P k p) x / (jac f E P x).det) := by
  subst q
  obtain ⟨r,rp,h,_⟩ := inverse_estimate f he P x (Fin.pos k) hr
  obtain ⟨γ,h0,_,hg⟩ := inverse_path f ha dc he P k x hr
  have h0c := hg.self_of_nhds.1
  let η : K → Fin n → K := fun t => γ (t - x k)
  have hη : η (x k) = x := by simp [η,h0]
  have hs : Tendsto (fun t => t-x k) (𝓝 (x k)) (𝓝 (0 : K)) := by
    have ht : ContinuousAt (fun t : K => t - x k) (x k) := by fun_prop
    simpa only [sub_self] using ht.tendsto
  have hc : ContinuousAt η (x k) := by
    unfold ContinuousAt
    rw [hη]
    have ht := h0c.tendsto.comp hs
    rw [h0] at ht
    exact ht
  have hr' : ∀ᶠ t in 𝓝 (x k), η t ∈ cube x r := by
    apply eventually_all.mpr
    intro i
    have hi : Tendsto (fun t => η t i) (𝓝 (x k)) (𝓝 (x i)) := by
      simpa [hη] using ((continuous_apply i).continuousAt.comp' hc).tendsto
    exact (hi.eventually (eventually_abs_sub_lt (x i) rp)).mono fun _ hu => hu.le
  have hb' : ∀ᶠ t in 𝓝 (x k), size (η t) < b :=
    (size_cont.continuousAt.comp' hc).eventually (gt_mem_nhds (by simpa only [hη] using hb))
  refine ⟨⟨η,r,rp,hη,hc,?_⟩,?_⟩
  · filter_upwards [hs.eventually hg,hr', hb'] with t ht hrt hbt
    have heq : systemAt f E P (η t) = Pi.single k t := by
      rw [show systemAt f E P (η t) = _ from ht.2.2, projected f E P k hk hx]
      funext i
      by_cases h : i = k
      · subst i; simp
      · simp [Pi.single_eq_of_ne h]
    refine ⟨⟨⟨?_,hbt.le⟩,?_⟩,?_⟩
    · intro i hi
      simpa only [systemAt,Pi.single_eq_of_ne hi] using congrFun heq i
    · simpa [systemAt,hk] using congrFun heq k
    · intro y hy hy'
      apply h.inj hrt (show y ∈ cube x r from fun i => (hy' i).le)
      rw [heq, projected f E P k hk hy.1.1, hy.2]
  · intro p
    have hder := path_deriv f he P k γ x 0 h0c hg.self_of_nhds.2.1
      (hg.mono fun _ ht => ht.2.2) p
    rw [h0] at hder
    exact deriv_shift hder _

end TarskiDC.Reg.Signed
end
end

-- SignedLevel.lean
section
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter MvPolynomial TarskiLift
open scoped Topology

variable {M K : Type} [Field M] [Field K] {n : ℕ}

def RegularOn (f : M →+* K) (d : K → K) (s : Fin n → Bool) (x : Fin n → K) : Prop :=
  ∃ P : Fin n → Poly M n, (∀ i, Clean s (P i)) ∧ (∀ i, ev f d (P i) x = 0) ∧
    (jac f d P x).det ≠ 0

def Descends (f : M →+* K) (d : K → K) (s : Fin n → Bool) : Prop :=
  ∀ x, RegularOn f d s x → ∃ y, f ∘ y = x

variable (f : M →+* K) (d : K → K) (P : Fin n → Poly M n) (k : Fin n)

theorem replace_regular {s : Fin n → Bool} {x : Fin n → K} {g : Poly M n}
    (hP : ∀ i, Clean s (P i)) (hx : x ∈ curve f d P k)
    (hg : Clean s g) (he : ev f d g x = 0) (hr : ev f d (D P k g) x ≠ 0) :
    RegularOn f d s x := by
  refine ⟨_,clean_update s hP k hg,?_,?_⟩
  · intro i
    by_cases h : i = k
    · subst i; simpa using he
    · rw [Function.update_of_ne h]
      exact hx i h
  · rwa [← ev_detPoly]

theorem slice_regular {s : Fin n → Bool} {x : Fin n → K} {t : M}
    (hP : ∀ i, Clean s (P i)) (hk : P k = X (.inl k))
    (hx : x ∈ curve f d P k) (ht : x k = f t) (hr : (jac f d P x).det ≠ 0) :
    RegularOn f d s x := by
  refine replace_regular f d P k hP hx (g := X (.inl k) - C t) (by simp [Clean]) ?_ ?_
  · simp [ev,graph,ht]
  · have hc : jac f d (Function.update P k (X (.inl k) - C t)) x = jac f d P x := by
      ext i j
      by_cases h : i = k
      · subst i; simp [jac,grad,hk]
      · simp [jac,Function.update_of_ne h]
    rwa [D,ev_detPoly,hc]

variable [L.Structure K] [LinearOrder K] [IsOrderedRing K] [TopologicalSpace K] [OrderTopology K]

theorem max_coord (ha : Agrees K) (dc : DC K) {S : Set (Fin n → K)} (hS : CompactData S)
    (hne : S.Nonempty) : ∃ x ∈ S, ∀ y ∈ S, y k ≤ x k := by
  obtain ⟨hd,hc,l,u,hb⟩ := hS
  exact Extreme.maximum ha dc hb hne hd hc
    (Set.TermDefinable.definable_tupleGraph _ _ (Defs.var k)) (continuous_apply k).continuousOn

theorem min_coord (ha : Agrees K) (dc : DC K) {S : Set (Fin n → K)} (hS : CompactData S)
    (hne : S.Nonempty) : ∃ x ∈ S, ∀ y ∈ S, x k ≤ y k := by
  obtain ⟨hd,hc,l,u,hb⟩ := hS
  exact Extreme.minimum ha dc hb hne hd hc
    (Set.TermDefinable.definable_tupleGraph _ _ (Defs.var k)) (continuous_apply k).continuousOn

theorem system_grows (ha : Agrees K) (dc : DC K) (hE : ExpLaws (E : K → K))
    (hk : P k = X (.inl k)) {m : ℕ} (q : Fin m → Poly M n) (c : Fin m → Fin m → Poly M n)
    (he : ∀ i x, ev f E (D P k (q i)) x = ∑ j, ev f E (c i j) x * ev f E (q j) x)
    (a : Fin n → K) (hq : ∀ i, ev f E (q i) a = 0) (hreg : (jac f E P a).det ≠ 0) :
    ∃ y : Fin n → K, (∀ i, ev f E (q i) y = 0) ∧ a k < y k := by
  have hd := exp_cont hE
  obtain ⟨γ,h0,hc,hg,hpath⟩ := implicit_curve f ha dc hE n P k a hk hreg
  have hder := hpath.mono fun _ h => h.2
  let u (i : Fin m) (t : K) := ev f E (q i) (γ t)
  let B (i j : Fin m) (t : K) := ev f E (c i j) (γ t) / (jac f E P (γ t)).det
  have hud : ∀ i, Unary (u i) := fun i => ev_path_def f ha γ hg (q i)
  have hu0 (i) : u i 0 = 0 := by rw [show u i 0 = ev f E (q i) (γ 0) from rfl, h0, hq]
  have hB (i j) : ContinuousAt (B i j) 0 :=
    ((ev_cont f E hd (c i j)).continuousAt.comp hc).div
      ((jac_cont f hd P).continuousAt.comp hc) (by simpa [h0] using hreg)
  have hu : ∀ᶠ t in 𝓝 (0:K), ∀ i, Deriv (u i) t (∑ j, B i j t * u j t) := by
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
  have hz := linear_zero ha dc (ScalarRules.ofDC ha dc) u B hud hu0 hB hu
  obtain ⟨r,rp,hr⟩ := symm_interval (hz.and hpath)
  have ht := hr r ⟨by linarith,le_rfl⟩
  exact ⟨γ r,ht.1,by rw [ht.2.1]; exact lt_add_of_pos_right _ rp⟩

theorem level_regular (ha : Agrees K) (dc : DC K) (hE : ExpLaws (E : K → K))
    {s : Fin n → Bool} (hP : ∀ i, Clean s (P i)) (hk : P k = X (.inl k))
    (hr : ∀ y ∈ curve f E P k, (jac f E P y).det ≠ 0)
    {x : Fin n → K} (hx : x ∈ curve f E P k) {b : M} (hb : size x = f b) :
    RegularOn f E s x := by
  by_contra hn
  have htan : ∀ p, Clean s p → ev f E p x = 0 → ev f E (D P k p) x = 0 := by
    intro p hp he
    by_contra hc
    exact hn (replace_regular f E P k hP hx hp he hc)
  obtain ⟨m,q,c,hq,he,hrep⟩ := masked_ideal s f E P k x hP htan
  let S : Set (Fin n → K) := {y | ∀ i, ev f E (q i) y = 0}
  have hlevel (y : Fin n → K) (hy : y ∈ S) : size y = f b := by
    have hclean : Clean s (sizePoly - C b) := by
      rw [Clean,map_sub,show prune s sizePoly = sizePoly from clean_size (M:=M) s,prune_C]
    have hz : ∀ z : Fin n → K, ev f E (sizePoly - C b) z = size z - f b := by
      intro z
      rw [← ev_size f E]
      simp [ev]
    exact sub_eq_zero.mp ((hz y).symm.trans (hrep y hy _ hclean (by rw [hz, hb,sub_self])))
  have hd : CompactData S := by
    refine ⟨?_,?_,fun _ => -(f b+1),fun _ => f b+1, fun y hy => size_box (hlevel y hy).le⟩
    · apply Defs.allIdx
      intro i
      exact defeq_term ha (ev_term f ha (q i) id) (Defs.const 0)
    · simp only [S,Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_eq (ev_cont f E (exp_cont hE) _) continuous_const
  obtain ⟨a,ha',hmax⟩ := max_coord k ha dc hd ⟨x,hq⟩
  have hcur : a ∈ curve f E P k := fun i hi => hrep a ha' _ (hP i) (hx i hi)
  obtain ⟨z,hz,hgt⟩ := system_grows f P k ha dc hE hk q c he a ha' (hr a hcur)
  exact hgt.not_ge (hmax z hz)

end TarskiDC.Reg.Signed
end
end

-- SignedPair.lean
section
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter MvPolynomial TarskiLift
open scoped Topology

def slots {n : ℕ} (s : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => s i = true).card

variable {M K : Type} [L.Structure M] [L.Structure K]
    [Field M] [LinearOrder M] [IsOrderedRing M] [Field K] [LinearOrder K] [IsOrderedRing K]

structure Pair (f : M →+* K) : Prop where
  a : Agrees M
  b : Agrees K
  hm : Above dcTheory ℝ M
  hn : K ≅[L] ℝ
  mono : StrictMono f
  exp : ∀ x, f (E x) = E (f x)

def Below (l : ℕ) : Prop :=
  ∀ {M K : Type} [L.Structure M] [L.Structure K]
    [Field M] [LinearOrder M] [IsOrderedRing M] [Field K] [LinearOrder K] [IsOrderedRing K]
    {f : M →+* K}, Pair f → ∀ {n : ℕ} (s : Fin n → Bool), slots s < l → Descends f E s

def BoundedAt (l : ℕ) : Prop :=
  ∀ {M K : Type} [L.Structure M] [L.Structure K]
    [Field M] [LinearOrder M] [IsOrderedRing M] [Field K] [LinearOrder K] [IsOrderedRing K]
    {f : M →+* K}, Pair f → ∀ {n : ℕ} (s : Fin n → Bool) (x : Fin n → K),
      slots s ≤ l → RegularOn f E s x → ∀ i, ∃ b : M, |x i| ≤ f b

variable {f : M →+* K}

omit [IsOrderedRing M] [IsOrderedRing K] in
theorem Pair.model (h : Pair f) : K ⊨ dcTheory :=
  (Theory.model_iff _).mpr fun φ hφ =>
    (h.hn.realize_sentence φ).mpr ((Theory.model_iff _).mp dc_model_real φ hφ)

theorem Pair.above (h : Pair f) : Above dcTheory ℝ K := by
  obtain ⟨e⟩ := h.hm.2
  obtain ⟨g,_,hg,hE⟩ := to_ring real_agrees h.a e
  refine ⟨h.model,full_embedding h.b (f := f ∘ g) ?_⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rintro z _ rfl; simp
  · rintro z _ rfl; simp
  · rintro x _ y _ z _ rfl; simp
  · rintro x _ z _ rfl; simp
  · rintro x _ y _ z _ rfl; simp
  · exact fun _ _ _ _ => (h.mono.comp hg).le_iff_le.symm
  · rintro x _ z _ rfl
    change f (g (E x)) = _
    rw [hE,h.exp]; rfl

omit [IsOrderedRing M] [IsOrderedRing K] in
theorem Pair.dm (h : Pair f) : DC M := ((dc_model_iff M).mp h.hm.1).2

omit [IsOrderedRing M] [IsOrderedRing K] in
theorem Pair.dk (h : Pair f) : DC K := ((dc_model_iff K).mp h.model).2

omit [IsOrderedRing M] [IsOrderedRing K] in
theorem Pair.laws (h : Pair f) : ExpLaws (E : K → K) :=
  exp_laws h.b ((base_iff K).mp (Theory.model_union_iff.mp h.model).1).1

omit [IsOrderedRing M] [IsOrderedRing K] in
theorem Pair.up (h : Pair f) : Up K ⊨ dcTheory :=
  (Theory.model_iff _).mpr fun φ hφ =>
    (up_sent K φ).mpr ((Theory.model_iff _).mp h.model φ hφ)

variable [Field (Up K)] [LinearOrder (Up K)] [IsOrderedRing (Up K)]

omit [Field K] [LinearOrder K] [IsOrderedRing K] [Field (Up K)] [LinearOrder (Up K)] [IsOrderedRing (Up K)] in
theorem rep_exp (u : ℕ → K) : E (rep u) = rep (fun i => E (u i)) := by
  have h := Ultraproduct.funMap_cast (M := fun _ : ℕ => K) (u := U) fExp ![u]
  have hl : (fun j => rep ((![u] : Fin 1 → ℕ → K) j)) = ![rep u] := by
    funext j; fin_cases j; rfl
  have hr (i : ℕ) : (fun j => (![u] : Fin 1 → ℕ → K) j i) = ![u i] := by
    funext j; fin_cases j; rfl
  unfold E
  rw [← hl]
  exact h.trans (congrArg rep (funext fun i => congrArg _ (hr i)))

omit [IsOrderedRing (Up K)] in
theorem Pair.diag (h : Pair f) (a : Agrees (Up K)) : Pair (diagonal h.b a) := by
  refine ⟨h.b,a,h.above,elementarilyEquivalent_iff.mpr
    (fun φ => (up_sent K φ).trans (h.hn.realize_sentence φ)),?_,?_⟩
  · intro x y hxy
    have hle : ∀ x y : K, diagonal h.b a x ≤ diagonal h.b a y ↔ x ≤ y := by
      intro x y
      rw [← a.le,← h.b.le]
      exact (up_le (fun _ => x) (fun _ => y)).trans Filter.eventually_const
    exact lt_of_le_not_ge ((hle _ _).mpr hxy.le) fun hy => hxy.not_ge ((hle _ _).mp hy)
  · intro x
    exact (rep_exp (fun _ => x)).symm

end TarskiDC.Reg.Signed
end
end
