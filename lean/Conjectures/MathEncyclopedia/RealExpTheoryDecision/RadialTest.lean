import Mathlib
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.SignedPair

/- SPDX-License-Identifier: Apache-2.0
Adapted from Evan Sinclair Smith's formalization with OpenAI Codex.
https://github.com/evnsnclr/tarski-exponential/tree/1c54b50c1ae46677805bd24dca0f8018a317d6cc
Changes for v4.36.0 and Goldbach include regrouping modules, imports,
visibility, API updates, and explicit proofs and instances.
See Reduction for attribution and the Apache 2.0 license link.
-/

-- RadialCore.lean
section
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter MvPolynomial
open scoped Topology
variable {M K : Type} [Field M] [Field K] {n : ℕ}
    (f : M →+* K) (P : Fin n → Poly M n) (k : Fin n)

def radial (P : Fin n → Poly M n) (k : Fin n) : Poly M n := D P k sizePoly

variable [L.Structure K] [LinearOrder K] [IsOrderedRing K] [TopologicalSpace K] [OrderTopology K]

def PathIn (S : Set (Fin n → K)) (x : Fin n → K) : Prop :=
  ∃ γ : K → Fin n → K, γ 0 = x ∧ ContinuousAt γ 0 ∧ (∀ i, Unary (fun t => γ t i)) ∧
    ∀ᶠ t in 𝓝 (0 : K), γ t ∈ S ∧ γ t k = x k + t ∧
      Deriv (fun u => size (γ u)) t
        (ev f E (radial P k) (γ t) / (jac f E P (γ t)).det)

theorem system_path (ha : Agrees K) (dc : DC K) (hE : ExpLaws (E : K → K))
    (hk : P k = X (.inl k)) {m : ℕ} (q : Fin m → Poly M n) (c : Fin m → Fin m → Poly M n)
    (he : ∀ i x, ev f E (D P k (q i)) x = ∑ j, ev f E (c i j) x * ev f E (q j) x)
    (a : Fin n → K) (hq : ∀ i, ev f E (q i) a = 0) (hreg : (jac f E P a).det ≠ 0) :
    PathIn f P k {x | ∀ i, ev f E (q i) x = 0} a := by
  obtain ⟨γ,h0,hc,hg,hpath⟩ := implicit_curve f ha dc hE n P k a hk hreg
  let u (i : Fin m) (t : K) := ev f E (q i) (γ t)
  let B (i j : Fin m) (t : K) := ev f E (c i j) (γ t) / (jac f E P (γ t)).det
  have hud : ∀ i, Unary (u i) := fun i => ev_path_def f ha γ hg (q i)
  have hu0 (i) : u i 0 = 0 := by rw [show u i 0 = ev f E (q i) (γ 0) from rfl, h0, hq]
  have hB (i j) : ContinuousAt (B i j) 0 :=
    ((ev_cont f E (exp_cont hE) _).continuousAt.comp hc).div
      ((jac_cont f (exp_cont hE) P).continuousAt.comp hc) (by simpa [h0] using hreg)
  have hu : ∀ᶠ t in 𝓝 (0 : K), ∀ i, Deriv (u i) t (∑ j, B i j t * u j t) := by
    filter_upwards [hpath] with t ht
    intro i
    have h := ht.2 (q i)
    rw [he, Finset.sum_div] at h
    have e : (∑ j, B i j t * u j t) =
        ∑ j, (ev f E (c i j) (γ t) * ev f E (q j) (γ t)) / (jac f E P (γ t)).det := by
      apply Finset.sum_congr rfl
      intro j _
      unfold B u
      ring
    rw [e]
    exact h
  refine ⟨γ,h0,hc,hg,?_⟩
  filter_upwards [linear_zero ha dc (ScalarRules.ofDC ha dc) u B hud hu0 hB hu, hpath] with t ht hp
  refine ⟨ht, hp.1, ?_⟩
  simpa only [ev_size, radial] using hp.2 (sizePoly : Poly M n)

theorem invariant_locus (ha : Agrees K) (dc : DC K) (hE : ExpLaws (E : K → K))
    {s : Fin n → Bool} (hP : ∀ i, Clean s (P i)) (hk : P k = X (.inl k))
    (hr : ∀ y ∈ curve f E P k, (jac f E P y).det ≠ 0)
    {x : Fin n → K} (hx : x ∈ curve f E P k) (hn : ¬ RegularOn f E s x) :
    ∃ S : Set (Fin n → K), x ∈ S ∧ (Set.univ : Set K).Definable L S ∧ IsClosed S ∧
      S ⊆ curve f E P k ∧ (∀ a ∈ S, PathIn f P k S a) ∧
      ∀ a ∈ S, ∀ p, Clean s p → ev f E p x = 0 → ev f E p a = 0 := by
  have htan : ∀ p, Clean s p → ev f E p x = 0 → ev f E (D P k p) x = 0 := by
    intro p hp he
    by_contra hc
    exact hn (replace_regular f E P k hP hx hp he hc)
  obtain ⟨m,q,c,hq,he,hrep⟩ := masked_ideal s f E P k x hP htan
  let S : Set (Fin n → K) := {y | ∀ i, ev f E (q i) y = 0}
  have hs : S ⊆ curve f E P k := fun y hy i hi => hrep y hy _ (hP i) (hx i hi)
  refine ⟨S, hq, ?_, ?_, hs, ?_, hrep⟩
  · apply Defs.allIdx
    intro i
    exact defeq_term ha (ev_term f ha (q i) id) (Defs.const 0)
  · simp only [S, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq (ev_cont f E (exp_cont hE) _) continuous_const
  · intro a h
    exact system_path f P k ha dc hE hk q c he a h (hr a (hs h))

end TarskiDC.Reg.Signed
end
end

-- RadialCritical.lean
section
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter MvPolynomial
open scoped Topology
variable {M K : Type} [Field M] [Field K] {n : ℕ}
    (f : M →+* K) (P : Fin n → Poly M n) (k : Fin n)
    [L.Structure K] [LinearOrder K] [IsOrderedRing K] [TopologicalSpace K] [OrderTopology K]
    (ha : Agrees K) (dc : DC K) (hE : ExpLaws (E : K → K))
    {s : Fin n → Bool} (hP : ∀ i, Clean s (P i)) (hk : P k = X (.inl k))
    (hr : ∀ y ∈ curve f E P k, (jac f E P y).det ≠ 0)

include ha dc hE hP hk hr

theorem radial_regular {x : Fin n → K} (hx : x ∈ curve f E P k)
    (hc : ev f E (radial P k) x = 0) : RegularOn f E s x := by
  by_contra hn
  obtain ⟨S, hxS, hd, hcl, _, hpath, hrel⟩ :=
    invariant_locus f P k ha dc hE hP hk hr hx hn
  have hrad (y) (hy : y ∈ S) : ev f E (radial P k) y = 0 :=
    hrel y hy _ (clean_D s hP k (clean_size s)) hc
  let T : Set (Fin n → K) := {y | y ∈ S ∧ size y = size x}
  have ht : CompactData T := by
    exact ⟨hd.inter (defeq_term ha (size_term ha) (Defs.const (size x))),
      hcl.inter (isClosed_eq size_cont continuous_const), fun _ => -(size x + 1),
      fun _ => size x + 1, fun _ hy => size_box hy.2.le⟩
  obtain ⟨a, haT, hmax⟩ := max_coord k ha dc ht ⟨x, hxS, rfl⟩
  obtain ⟨γ,h0,_,hg,hγ⟩ := hpath a haT.1
  obtain ⟨r,hp,hall⟩ := symm_interval hγ
  have hdef : Unary (fun t => size (γ t)) := by
    simpa only [ev_size] using ev_path_def f ha γ hg (sizePoly : Poly M n)
  have hflat (t) (ht : t ∈ Set.Icc 0 r) : Deriv (fun u => size (γ u)) t 0 := by
    obtain ⟨htS,_,htd⟩ := hall t ⟨(neg_nonpos.mpr hp.le).trans ht.1, ht.2⟩
    rwa [hrad _ htS, zero_div] at htd
  obtain ⟨_,_,he⟩ := mvt (g := fun t => size (γ t)) (dg := fun _ => 0)
    ha dc hdef hp hflat
  rw [zero_mul, sub_eq_zero, h0] at he
  obtain ⟨hrS,hk',_⟩ := hall r ⟨(neg_nonpos.mpr hp.le).trans hp.le, le_rfl⟩
  have hle := hmax (γ r) ⟨hrS, he.trans haT.2⟩
  rw [hk'] at hle
  exact (lt_add_of_pos_right _ hp).not_ge hle

theorem regular_off_critical_values {g : Poly M n} (hg : Clean s g)
    (havoid : ∀ y ∈ curve f E P k, ev f E g y = 0 → ev f E (radial P k) y ≠ 0)
    {x : Fin n → K} (hx : x ∈ curve f E P k) (hz : ev f E g x = 0) :
    RegularOn f E s x := by
  by_contra hn
  obtain ⟨S, hxS, hd, hcl, hsub, hpath, hrel⟩ :=
    invariant_locus f P k ha dc hE hP hk hr hx hn
  let T : Set (Fin n → K) := {y | y ∈ S ∧ size y ≤ size x}
  have ht : CompactData T :=
    ⟨hd.inter (Defs.le ha (size_term ha) (Defs.const (size x))),
      hcl.inter (isClosed_le size_cont continuous_const), fun _ => -(size x + 1),
      fun _ => size x + 1, fun _ hy => size_box hy.2⟩
  obtain ⟨htd, htc, _, _, htbox⟩ := ht
  obtain ⟨a, haT, hmin⟩ := Extreme.minimum ha dc htbox ⟨x,hxS,le_rfl⟩ htd htc
    (Set.TermDefinable.definable_tupleGraph _ _ (size_term ha)) size_cont.continuousOn
  have low (y) (hy : y ∈ S) : size a ≤ size y := by
    rcases le_total (size y) (size x) with h|h
    · exact hmin y ⟨hy,h⟩
    · exact haT.2.trans h
  obtain ⟨γ,h0,_,_,hγ⟩ := hpath a haT.1
  have hm : IsLocalMin (fun t => size (γ t)) 0 := by
    change ∀ᶠ t in 𝓝 (0 : K), size (γ 0) ≤ size (γ t)
    rw [h0]
    exact hγ.mono fun _ h => low _ h.1
  have he := hγ.self_of_nhds.2.2.zero_of_min hm
  rw [h0] at he
  exact havoid _ (hsub haT.1) (hrel a haT.1 g hg hz)
    ((div_eq_zero_iff.mp he).resolve_right (hr _ (hsub haT.1)))

end TarskiDC.Reg.Signed
end
end

-- RadialShell.lean
section
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter MvPolynomial
open scoped Topology

variable {M K : Type} [Field M] [Field K] [L.Structure K]
    [LinearOrder K] [IsOrderedRing K] {n : ℕ}
    (f : M →+* K) (P : Fin n → Poly M n) (k : Fin n)

def shell (g : Poly M n) (a b l r : K) : Set (Fin n → K) :=
  {x | x ∈ curve f E P k ∧ ev f E g x ∈ Set.Icc a b ∧ size x ∈ Set.Icc l r}

variable [TopologicalSpace K] [OrderTopology K]
    (ha : Agrees K) (dc : DC K) (he : ExpLaws (E : K → K))
    (hk : P k = X (.inl k)) (hr : ∀ y ∈ curve f E P k, (jac f E P y).det ≠ 0)

include ha he in
theorem shell_compact (g : Poly M n) (a b l r : K) : CompactData (shell f P k g a b l r) := by
  refine ⟨?_, ?_, fun _ => -(r + 1), fun _ => r + 1, fun _ hy => size_box hy.2.2.2⟩
  · exact Defs.conj (curve_def f P k ha) (Defs.conj
      (Defs.conj (Defs.le ha (Defs.const a) (ev_term f ha g id))
        (Defs.le ha (ev_term f ha g id) (Defs.const b)))
      (Defs.conj (Defs.le ha (Defs.const l) (size_term ha))
        (Defs.le ha (size_term ha) (Defs.const r))))
  · exact (curve_closed f E P k (exp_cont he)).inter
      ((isClosed_Icc.preimage (ev_cont f E (exp_cont he) g)).inter
        (isClosed_Icc.preimage size_cont))

include ha dc he hk hr

theorem radial_extremum {x : Fin n → K} (hx : x ∈ curve f E P k)
    (hm : (∀ᶠ y in 𝓝 x, y ∈ curve f E P k → size x ≤ size y) ∨
      (∀ᶠ y in 𝓝 x, y ∈ curve f E P k → size y ≤ size x)) :
    ev f E (radial P k) x = 0 := by
  obtain ⟨F, hF⟩ := chart_at f P k ha dc he hk hx (q := x k) rfl
    (lt_add_of_pos_right (size x) one_pos) (hr _ hx)
  have hd : Deriv (fun t => size (F.path t)) (x k)
      (ev f E (radial P k) x / (jac f E P x).det) := by
    simpa only [radial, ev_size] using hF (sizePoly : Poly M n)
  have hc : Tendsto F.path (𝓝 (x k)) (𝓝 x) := by
    simpa only [F.through] using F.cont.tendsto
  suffices h : ev f E (radial P k) x / (jac f E P x).det = 0 from
    (div_eq_zero_iff.mp h).resolve_right (hr _ hx)
  rcases hm with h|h
  · apply hd.zero_of_min
    change ∀ᶠ t in 𝓝 (x k), size (F.path (x k)) ≤ size (F.path t)
    rw [F.through]
    filter_upwards [hc.eventually h, F.local_data] with t ht hmem
    exact ht hmem.1.1.1
  · apply hd.zero_of_max
    change ∀ᶠ t in 𝓝 (x k), size (F.path t) ≤ size (F.path (x k))
    rw [F.through]
    filter_upwards [hc.eventually h, F.local_data] with t ht hmem
    exact ht hmem.1.1.1

theorem reach_both (g : Poly M n) (a b l r : K)
    (hint : ∀ x ∈ shell f P k g a b l r,
      ev f E g x ∈ Set.Ioo a b ∧ ev f E (radial P k) x ≠ 0)
    (hne : (shell f P k g a b l r).Nonempty) :
    (∃ x ∈ curve f E P k, ev f E g x ∈ Set.Icc a b ∧ size x = l) ∧
    (∃ x ∈ curve f E P k, ev f E g x ∈ Set.Icc a b ∧ size x = r) := by
  obtain ⟨hd,hc,_,_,hbox⟩ := shell_compact f P k ha he g a b l r
  have hdef : (Set.univ : Set K).DefinableFun L (size : (Fin n → K) → K) :=
    Set.TermDefinable.definable_tupleGraph _ _ (size_term ha)
  have near (x) (hx : x ∈ shell f P k g a b l r) :
      ∀ᶠ y in 𝓝 x, ev f E g y ∈ Set.Icc a b :=
    (ev_cont f E (exp_cont he) g).continuousAt.eventually
      (Icc_mem_nhds (hint _ hx).1.1 (hint _ hx).1.2)
  constructor
  · obtain ⟨x,hx,hmin⟩ := Extreme.minimum ha dc hbox hne hd hc hdef size_cont.continuousOn
    refine ⟨x,hx.1,hx.2.1,le_antisymm ?_ hx.2.2.1⟩
    by_contra! h
    apply (hint x hx).2
    apply radial_extremum f P k ha dc he hk hr hx.1
    left
    have hnear : ∀ᶠ y in 𝓝 x, l < size y := size_cont.continuousAt.eventually (lt_mem_nhds h)
    filter_upwards [near x hx, hnear] with y hy hy'
    intro hcy
    rcases le_total (size y) r with hupper|hupper
    · exact hmin y ⟨hcy, hy, hy'.le, hupper⟩
    · exact hx.2.2.2.trans hupper
  · obtain ⟨x,hx,hmax⟩ := Extreme.maximum ha dc hbox hne hd hc hdef size_cont.continuousOn
    refine ⟨x,hx.1,hx.2.1,le_antisymm hx.2.2.2 ?_⟩
    by_contra! h
    apply (hint x hx).2
    apply radial_extremum f P k ha dc he hk hr hx.1
    right
    have hnear : ∀ᶠ y in 𝓝 x, size y < r := size_cont.continuousAt.eventually (gt_mem_nhds h)
    filter_upwards [near x hx, hnear] with y hy hy'
    intro hcy
    rcases le_total l (size y) with hlower|hlower
    · exact hmax y ⟨hcy, hy, hlower, hy'.le⟩
    · exact hlower.trans hx.2.2.1

end TarskiDC.Reg.Signed
end
end

-- RadialCut.lean
section
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3
variable {M K : Type} [Field M] [LinearOrder M] [IsOrderedRing M]
    [Field K] [LinearOrder K] [IsOrderedRing K] {f : M →+* K} {q : K}

def HasPart (f : M →+* K) (q : K) : Prop :=
  ∃ a : M, ∀ d : M, 0 < d → |q - f a| < f d

theorem wide_of_no_part (hf : StrictMono f) (hn : ¬ HasPart f q) :
    Wide f q ∧ ∀ a, f a ≠ q := by
  have hdiff (a : M) : ∃ d : M, 0 < d ∧ f d ≤ |q - f a| := by
    by_contra! h
    exact hn ⟨a,h⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro a ha
    obtain ⟨d,hd,hh⟩ := hdiff a
    refine ⟨a + d/2, hf (lt_add_of_pos_right _ (half_pos hd)), ?_⟩
    rw [map_add, add_comm, ← lt_sub_iff_add_lt]
    rw [abs_of_pos (sub_pos.mpr ha)] at hh
    exact (hf (half_lt_self hd)).trans_le hh
  · intro a ha
    obtain ⟨d,hd,hh⟩ := hdiff a
    refine ⟨a - d/2, ?_, hf (sub_lt_self _ (half_pos hd))⟩
    rw [map_sub]
    rw [abs_of_neg (sub_neg.mpr ha)] at hh
    linarith only [hh, hf (half_lt_self hd)]
  · intro a ha
    refine hn ⟨a,fun d hd => ?_⟩
    rw [ha, sub_self, abs_zero, ← map_zero f]
    exact hf hd

private theorem avoiding_interval (hf : StrictMono f) (hw : Wide f q)
    (hne : ∀ a, f a ≠ q) (hb : ∃ b, |q| ≤ f b) {A : Set M} {B : Set K}
    (hA : A.Finite) (hB : B.Finite) :
    ∃ l r : M, f l < q ∧ q < f r ∧
      (∀ a ∈ Set.Icc l r, a ∉ A) ∧
      ∀ y ∈ B, y ≤ f r → ∀ a, q < f a → y < f a := by
  obtain ⟨b,hb⟩ := hb
  let G := {a | a ∈ A ∧ f a < q}
  have hG : G.Finite := hA.subset fun _ ha => ha.1
  have low : ∃ l : M, f l < q ∧ ∀ a ∈ G, a < l := by
    by_cases h : G.Nonempty
    · obtain ⟨a,ha,hm⟩ := Set.exists_max_image G id hG h
      obtain ⟨l,hl,hq⟩ := hw.1 a ha.2
      exact ⟨l, hq, fun z hz => lt_of_le_of_lt (hm z hz) (hf.lt_iff_lt.mp hl)⟩
    · refine ⟨-b-1,?_,fun z hz => (h ⟨z,hz⟩).elim⟩
      rw [map_sub, map_neg, map_one]
      linarith only [(abs_le.mp hb).1]
  let D := B ∪ (f '' A)
  let H := {z | z ∈ D ∧ ∃ a : M, q < f a ∧ f a ≤ z}
  have hH : H.Finite := (hB.union (hA.image f)).subset fun _ hz => hz.1
  have high : ∃ r : M, q < f r ∧ ∀ z ∈ H, f r < z := by
    by_cases h : H.Nonempty
    · obtain ⟨y,hy,hm⟩ := Set.exists_min_image H id hH h
      obtain ⟨a,ha,hay⟩ := hy.2
      obtain ⟨r,hq,hr⟩ := hw.2 a ha
      exact ⟨r,hq, fun z hz => lt_of_lt_of_le (hr.trans_le hay) (hm z hz)⟩
    · refine ⟨b+1, ?_, fun z hz => (h ⟨z,hz⟩).elim⟩
      rw [map_add, map_one]
      exact (abs_le.mp hb).2.trans_lt (lt_add_of_pos_right _ one_pos)
  obtain ⟨l,hl,hlo⟩ := low
  obtain ⟨r,hr,hhi⟩ := high
  refine ⟨l,r,hl,hr,?_,?_⟩
  · intro a ha ha'
    rcases lt_or_gt_of_ne (hne a) with h|h
    · exact (hlo a ⟨ha',h⟩).not_ge ha.1
    · have hz : f a ∈ H := ⟨Or.inr ⟨a,ha',rfl⟩, a,h,le_rfl⟩
      exact (hhi _ hz).not_ge (hf.monotone ha.2)
  · intro y hy hyr a ha
    by_contra! h
    exact (hhi y ⟨Or.inl hy, a,ha,h⟩).not_ge hyr

theorem part_of_interval_test [L.Structure M] (a : Agrees M) (dc : DC M)
    (hf : StrictMono f) (hb : ∃ b, |q| ≤ f b)
    {A : Set M} {B : Set K} (hA : A.Finite) (hB : B.Finite)
    (C : M → M → Prop)
    (hd : ∀ y, (Set.univ : Set M).Definable₁ L {x | C x y})
    (hin : ∀ x ∉ A, ∀ y ∉ A, f x < q → q < f y → C x y)
    (hout : ∀ x ∉ A, ∀ y ∉ A, C x y → ∃ z ∈ B, z ∈ Set.Icc (f x) (f y)) :
    HasPart f q := by
  by_contra hn
  obtain ⟨hw, hne⟩ := wide_of_no_part hf hn
  obtain ⟨l,r,hl,hr,hnot,hup⟩ := avoiding_interval hf hw hne hb hA hB
  have hlr := (hf.lt_iff_lt.mp (hl.trans hr)).le
  have hl' := hnot l ⟨le_rfl,hlr⟩
  have hr' := hnot r ⟨hlr,le_rfl⟩
  let S := {x | x ∈ Set.Icc l r ∧ C x r}
  have hS : (Set.univ : Set M).Definable₁ L S :=
    Defs.conj (Defs.conj (Defs.le a (Defs.const l) (Defs.var (0 : Fin 1)))
      (Defs.le a (Defs.var (0 : Fin 1)) (Defs.const r))) (hd r)
  have hleft : l ∈ S := ⟨⟨le_rfl,hlr⟩,hin l hl' r hr' hl hr⟩
  obtain ⟨s,hs⟩ := definable_lub a dc hS ⟨l,hleft⟩ ⟨r,fun _ h => h.1.2⟩
  rcases lt_or_gt_of_ne (hne s) with h|h
  · obtain ⟨m,hm,hq⟩ := hw.1 s h
    have ht : m ∈ Set.Icc l r :=
      ⟨(hs.1 hleft).trans (hf.lt_iff_lt.mp hm).le,(hf.lt_iff_lt.mp (hq.trans hr)).le⟩
    exact (hf.lt_iff_lt.mp hm).not_ge (hs.1 ⟨ht,hin _ (hnot _ ht) r hr' hq hr⟩)
  · obtain ⟨m,hq,hm⟩ := hw.2 s h
    apply (hf.lt_iff_lt.mp hm).not_ge
    apply hs.2
    intro x hx
    obtain ⟨y,hy,hy'⟩ := hout x (hnot x hx.1) r hr' hx.2
    exact (hf.lt_iff_lt.mp (hy'.1.trans_lt (hup y hy hy'.2 m hq))).le

end TarskiDC.Reg.Signed
end
end

-- RadialTest.lean
section
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 MvPolynomial TarskiLift
variable {M K : Type} [L.Structure M] [Field M] [LinearOrder M] [IsOrderedRing M] {n : ℕ}

def passes (P : Fin n → Poly M n) (k : Fin n) (g : Poly M n) (a b : M) : Prop :=
  ∀ u : M, ∃ x : Fin n → M, x ∈ curve (RingHom.id M) E P k ∧
    ev (RingHom.id M) E g x ∈ Set.Icc a b ∧ u ≤ size x

omit [IsOrderedRing M] in
theorem passes_def (ha : Agrees M) (P : Fin n → Poly M n) (k : Fin n)
    (g : Poly M n) (b : M) : (Set.univ : Set M).Definable₁ L {a | passes P k g a b} := by
  let p (v w : Fin 1 → M) := ∃ x : Fin n → M, x ∈ curve (RingHom.id M) E P k ∧
    (v 0 ≤ ev (RingHom.id M) E g x ∧ ev (RingHom.id M) E g x ≤ b) ∧ w 0 ≤ size x
  have hd : Defs.D fun v => ∀ w, p v w := by
    apply Defs.allVec p
    apply Defs.someVec (fun (v : Fin 1 ⊕ Fin 1 → M) (x : Fin n → M) =>
      x ∈ curve (RingHom.id M) E P k ∧
        (v (.inl 0) ≤ ev (RingHom.id M) E g x ∧ ev (RingHom.id M) E g x ≤ b) ∧
          v (.inr 0) ≤ size x)
    let i := (Sum.inr : Fin n → ((Fin 1 ⊕ Fin 1) ⊕ Fin n))
    apply Defs.conj ((curve_def (RingHom.id M) P k ha).preimage_comp i)
    have hg := ev_term (RingHom.id M) ha g i
    have hsize := ev_term (RingHom.id M) ha (sizePoly : Poly M n) i
    simp only [ev_size] at hsize
    exact Defs.conj
      (Defs.conj (Defs.le ha (Defs.var (Sum.inl (.inl 0) : (Fin 1 ⊕ Fin 1) ⊕ Fin n)) hg) (Defs.le ha hg (Defs.const b)))
      (Defs.le ha (Defs.var (Sum.inl (.inr 0) : (Fin 1 ⊕ Fin 1) ⊕ Fin n)) hsize)
  unfold Set.Definable₁
  unfold Defs.D at hd
  convert hd using 1
  ext v
  exact ⟨fun h w => h (w 0), fun h u => h (fun _ => u)⟩

variable [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K] {f : M →+* K}

theorem Pair.eval_vector (h : Pair f) (p : Poly M n) (x : Fin n → M) :
    ev f E p (f ∘ x) = f (ev (RingHom.id M) E p x) := by
  unfold ev
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [eval₂_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [eval₂_mul, eval₂_mul, hp, map_mul]
    cases i <;> simp [graph, h.exp]

theorem Pair.curve_vector (h : Pair f) (P : Fin n → Poly M n) (k : Fin n) (x : Fin n → M) :
    f ∘ x ∈ curve f E P k ↔ x ∈ curve (RingHom.id M) E P k := by
  simp only [curve, Set.mem_ofPred_eq, h.eval_vector, map_eq_zero_iff f h.mono.injective]

end TarskiDC.Reg.Signed
end
end
