import Mathlib
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.GeneralPath

/- SPDX-License-Identifier: Apache-2.0
Adapted from Evan Sinclair Smith's formalization with OpenAI Codex.
https://github.com/evnsnclr/tarski-exponential/tree/1c54b50c1ae46677805bd24dca0f8018a317d6cc
Changes for v4.36.0 and Goldbach include regrouping modules, imports,
visibility, API updates, and explicit proofs and instances.
See Reduction for attribution and the Apache 2.0 license link.
-/

-- GeneralCritical.lean
section
noncomputable section
namespace TarskiDC.Reg
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter
open scoped Topology
variable {N : Type} [Field N] [LinearOrder N] [IsOrderedRing N]
  {g h : N → N} {x a b : N}

theorem Deriv.sub_mul (hg : Deriv g x a) (hh : Deriv h x b) (c : N) :
    Deriv (fun y => g y - c * h y) x (a-c*b) := by
  intro ε hε
  have he : 0 < ε/2 := half_pos hε
  have hp : 0 < |c| + 1 := by positivity
  obtain ⟨δ, hδ, hg⟩ := hg _ he
  obtain ⟨η, hη, hh⟩ := hh _ (div_pos he hp)
  refine ⟨min δ η, lt_min hδ hη, fun y hy => ?_⟩
  have h1 := hg y (lt_min_iff.mp hy).1
  have h2 := hh y (lt_min_iff.mp hy).2
  calc
    _ = |(g y - g x - a * (y - x)) - c * (h y - h x - b * (y - x))| := by congr 1; ring
    _ ≤ |g y - g x - a * (y - x)| + |c * (h y - h x - b * (y - x))| := abs_sub _ _
    _ ≤ ε / 2 * |y - x| + (|c|+1) * (ε / 2 / (|c|+1) * |y-x|) := by
      rw [abs_mul]
      exact add_le_add h1 (mul_le_mul (le_add_of_nonneg_right zero_le_one) h2
        (abs_nonneg _) hp.le)
    _ = ε * |y-x| := by field_simp; ring

variable [TopologicalSpace N] [OrderTopology N] [L.Structure N]

omit [IsOrderedRing N] [TopologicalSpace N] [OrderTopology N] in
theorem unary_sub_mul (ha : Agrees N) (hg : Unary g) (hh : Unary h) (c : N) :
    Unary (fun t => g t - c * h t) := by
  let F (v : Fin 1 → N) : Fin 2 → N := ![g (v 0), h (v 0)]
  have hF : (Set.univ : Set N).DefinableMap L F := by
    intro i
    fin_cases i
    · exact hg
    · exact hh
  have hd : (Set.univ : Set N).DefinableFun L (fun v : Fin 2 → N => v 0 - c * v 1) :=
    Set.TermDefinable.definable_tupleGraph _ _
      (Defs.sub ha (Defs.var 0) (Defs.mul ha (Defs.const c) (Defs.var 1)))
  exact hd.comp hF

theorem ratio_critical (R : ScalarRules N) (hg : Deriv g 0 a) (hh : Deriv h 0 b)
    (hp : 0 < h 0) (hm : ∀ᶠ t in 𝓝 (0:N), g 0 / h 0 ≤ g t / h t) :
    a * h 0 - g 0 * b = 0 := by
  let c := g 0 / h 0
  have hc : c * h 0 = g 0 := div_mul_cancel₀ _ hp.ne'
  have hmin : IsLocalMin (fun t => g t - c * h t) 0 := by
    filter_upwards [hm, (R.cont hh).eventually (lt_mem_nhds hp)] with t ht ht'
    rw [hc, sub_self]
    exact sub_nonneg.mpr ((le_div_iff₀ ht').mp ht)
  have he := R.min (hg.sub_mul hh c) hmin
  rw [sub_eq_zero.mp he, ← hc]
  ring

theorem ratio_flat (ha : Agrees N) (dc : DC N) (R : ScalarRules N)
    (hg : Unary g) (hh : Unary h) (a b : N → N)
    (hp : 0 < h 0) (hb : ContinuousAt b 0)
    (hd : ∀ᶠ t in 𝓝 (0:N), Deriv g t (a t) ∧ Deriv h t (b t))
    (hw : ∀ᶠ t in 𝓝 (0:N), a t * h t - g t * b t = 0) :
    ∀ᶠ t in 𝓝 (0:N), g t / h t = g 0 / h 0 := by
  let c := g 0 / h 0
  have hc : c * h 0 = g 0 := div_mul_cancel₀ _ hp.ne'
  have hk : ContinuousAt h 0 := R.cont hd.self_of_nhds.2
  have hpos : ∀ᶠ t in 𝓝 (0:N), 0 < h t := hk.eventually (lt_mem_nhds hp)
  let u := fun (_ : Fin 1) t => g t - c * h t
  let B := fun (_ _ : Fin 1) t => b t / h t
  have hu : ∀ᶠ t in 𝓝 (0:N), ∀ i, Deriv (u i) t (∑ j, B i j t * u j t) := by
    filter_upwards [hd, hw, hpos] with t ht ht' ht''
    intro i
    have he : (∑ j, B i j t * u j t) = a t - c * b t := by
      simp only [Fin.sum_univ_one, B, u]
      field_simp
      linear_combination -ht'
    rw [he]
    exact ht.1.sub_mul ht.2 c
  have hsol := linear_zero ha dc R u B (fun _ => unary_sub_mul ha hg hh c)
    (fun _ => sub_eq_zero.mpr hc.symm) (fun _ _ => hb.div hk hp.ne') hu
  filter_upwards [hsol, hpos] with t ht ht'
  exact (div_eq_iff ht'.ne').mpr (sub_eq_zero.mp (ht 0))

end TarskiDC.Reg
end
end

-- GeneralRegular.lean
section
noncomputable section
namespace TarskiDC.Reg
open FirstOrder FirstOrder.Language OMA.TarskiH3 MvPolynomial Filter
open scoped Topology
variable {M N : Type} [Field M] [Field N] {n : ℕ}

def critical (P : Fin n → Poly M n) (k : Fin n) :=
  D P k (numPoly P) * denPoly P - numPoly P * D P k (denPoly P)

theorem clean_critical {s : Fin n → Bool} {P : Fin n → Poly M n}
    (hP : ∀ i, Clean s (P i)) (k : Fin n) : Clean s (critical P k) := by
  have hden : Clean s (denPoly P) := by
    unfold Clean denPoly
    rw [map_pow, show prune s (detPoly P) = detPoly P from clean_det s hP]
  have hnum : Clean s (numPoly P) := by
    unfold Clean numPoly
    simp only [map_add, map_one, map_mul, map_sum, map_pow, prune_X,
      show prune s (denPoly P) = denPoly P from hden]
  have hv := clean_D s hP k hden
  have hu := clean_D s hP k hnum
  unfold Clean at hnum hden hv hu ⊢
  rw [critical, map_sub, map_mul, map_mul, hu, hden, hnum, hv]

theorem ev_critical (f : M →+* N) (d : N → N) (P : Fin n → Poly M n)
    (k : Fin n) (x : Fin n → N) :
    ev f d (critical P k) x / (jac f d P x).det =
      ev f d (D P k (numPoly P)) x / (jac f d P x).det * ev f d (denPoly P) x -
      ev f d (numPoly P) x * (ev f d (D P k (denPoly P)) x / (jac f d P x).det) := by
  simp only [critical, ev, eval₂_sub, eval₂_mul]
  ring

variable [LinearOrder N] [IsOrderedRing N] [TopologicalSpace N] [OrderTopology N]
    [L.Structure N] (f : M →+* N) (ha : Agrees N) (dc : DC N)
    (hd : Continuous (E : N → N)) (R : ScalarRules N)

include ha dc hd R in
theorem weight_constant (s : Fin n → Bool) (P : Fin n → Poly M n) (k : Fin n)
    (a : Fin n → N) (hP : ∀ i, Clean s (P i)) (hreg : (jac f E P a).det ≠ 0)
    (γ : N → Fin n → N) (h0 : γ 0 = a) (hc : ContinuousAt γ 0)
    (hg : ∀ i, Unary (fun t => γ t i))
    (hder : ∀ᶠ t in 𝓝 (0:N), ∀ p, Deriv (fun u => ev f E p (γ u)) t
      (ev f E (D P k p) (γ t) / (jac f E P (γ t)).det))
    (hkeep : ∀ᶠ t in 𝓝 (0:N), ∀ p, Clean s p → ev f E p a = 0 → ev f E p (γ t) = 0)
    (hmin : ∀ᶠ t in 𝓝 (0:N), weight f E P a ≤ weight f E P (γ t)) :
    ∀ᶠ t in 𝓝 (0:N), weight f E P (γ t) = weight f E P a := by
  let g := fun t => ev f E (numPoly P) (γ t)
  let h := fun t => ev f E (denPoly P) (γ t)
  let dg := fun t => ev f E (D P k (numPoly P)) (γ t) / (jac f E P (γ t)).det
  let dh := fun t => ev f E (D P k (denPoly P)) (γ t) / (jac f E P (γ t)).det
  have hp : 0 < h 0 := by unfold h; rw [h0, ev_den]; exact sq_pos_of_ne_zero hreg
  have hdv : ∀ᶠ t in 𝓝 (0:N), Deriv g t (dg t) ∧ Deriv h t (dh t) :=
    hder.mono fun _ ht => ⟨ht _, ht _⟩
  have hm : ∀ᶠ t in 𝓝 (0:N), g 0 / h 0 ≤ g t / h t := by
    simpa only [g,h,h0,weight] using hmin
  have hw := ratio_critical R hdv.self_of_nhds.1 hdv.self_of_nhds.2 hp hm
  have he : ev f E (critical P k) a = 0 := by
    have hz : ev f E (critical P k) a / (jac f E P a).det = 0 := by
      rw [ev_critical]
      simpa only [g,h,dg,dh,h0] using hw
    exact (div_eq_zero_iff.mp hz).resolve_right hreg
  have hwe : ∀ᶠ t in 𝓝 (0:N), dg t * h t - g t * dh t = 0 := by
    filter_upwards [hkeep] with t ht
    unfold dg dh g h
    rw [← ev_critical, ht _ (clean_critical hP k) he, zero_div]
  have hdcont : ContinuousAt dh 0 :=
    ((ev_cont f E hd _).continuousAt.comp hc).div
      ((jac_cont f hd P).continuousAt.comp hc) (by simpa [h0] using hreg)
  have hflat := ratio_flat ha dc R (ev_path_def f ha γ hg (numPoly P))
    (ev_path_def f ha γ hg (denPoly P)) dg dh hp hdcont hdv hwe
  simpa only [g,h,h0,weight] using hflat

variable (implG : ImplicitLaw f E)

include ha dc hd R implG in
theorem next_row (s : Fin n → Bool) (S : Finset (Poly M n)) (P : Fin n → Poly M n)
    (k : Fin n) (x : Fin n → N) (hS : ∀ p ∈ S, Clean s p)
    (hP : ∀ i, Clean s (P i)) (hk : P k = X (.inl k)) (hx : good f E S P x) :
    ∃ a, good f E S P a ∧ ∃ p, Clean s p ∧ ev f E p a = 0 ∧
      (jac f E (Function.update P k p) a).det ≠ 0 := by
  obtain ⟨a,hga,hmin,htie⟩ := best f S P ha dc hd k x hx
  refine ⟨a,hga,?_⟩
  by_contra! hn
  have ht : ∀ p, Clean s p → ev f E p a = 0 → ev f E (D P k p) a = 0 := by
    intro p hp he
    rw [D,ev_detPoly]
    exact hn p hp he
  obtain ⟨γ,h0,hc,hg,hder⟩ := implG n P k a hk hga.2
  have hD := hder.mono fun _ ht' => ht'.2
  have hkeep := preserve_path f ha dc hd R s P k a hP hga.2 ht γ h0 hc hg hD
  have hreg : ∀ᶠ t in 𝓝 (0:N), (jac f E P (γ t)).det ≠ 0 :=
    ((jac_cont f hd P).continuousAt.comp hc).eventually
      (eventually_ne_nhds (by simpa [h0] using hga.2))
  have hgood : ∀ᶠ t in 𝓝 (0:N), good f E S P (γ t) := by
    filter_upwards [hkeep,hreg] with t ht' hr
    exact ⟨fun p hp => ht' _ (hS p hp) (hga.1 p hp),hr⟩
  have hconst := weight_constant f ha dc hd R s P k a hP hga.2 γ h0 hc hg hD hkeep
    (hgood.mono fun _ hy => hmin _ hy)
  have hle : ∀ᶠ t in 𝓝 (0:N), 0 ≤ t := by
    filter_upwards [hconst,hgood,hder] with t hw hy hd'
    have h := htie _ hy hw
    rw [hd'.1] at h
    linarith only [h]
  have hle' : ∀ᶠ t in 𝓝[<] (0:N), 0 ≤ t := hle.filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht', hlt⟩ := (hle'.and self_mem_nhdsWithin).exists
  exact (not_lt_of_ge ht') hlt

end TarskiDC.Reg
end
end

-- GeneralWitness.lean
section
noncomputable section
namespace TarskiDC.Reg
open FirstOrder FirstOrder.Language OMA.TarskiH3 MvPolynomial TarskiLift

variable {M N : Type} [Field M] [Field N] {n : ℕ} (f : M →+* N)

theorem finite_relations (d : N → N) (s : Fin n → Bool) (x : Fin n → N) :
    ∃ S : Finset (Poly M n), (∀ p ∈ S, Clean s p) ∧ (∀ p ∈ S, ev f d p x = 0) ∧
      ∀ y, (∀ p ∈ S, ev f d p y = 0) → ∀ p, Clean s p → ev f d p x = 0 → ev f d p y = 0 := by
  classical
  let I : Ideal (Poly M n) := RingHom.ker ((eval₂Hom f (graph d id x)).comp (prune s))
  have hI (p : Poly M n) : p ∈ I ↔ ev f d (prune s p) x = 0 := Iff.rfl
  obtain ⟨m, q, hq⟩ := Submodule.fg_iff_exists_fin_generating_family.mp I.fg_of_isNoetherianRing
  let S := Finset.univ.image fun i => prune s (q i)
  refine ⟨S, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact prune_prune s _
  · intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    rw [← hI, ← hq]
    exact Submodule.subset_span (Set.mem_range_self i)
  · intro y hy p hc hp
    let J : Ideal (Poly M n) := RingHom.ker ((eval₂Hom f (graph d id y)).comp (prune s))
    have hJ (p : Poly M n) : p ∈ J ↔ ev f d (prune s p) y = 0 := Iff.rfl
    have hIJ : I ≤ J := by
      rw [← hq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (hJ _).mpr (hy _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
    unfold Clean at hc
    rw [← hc] at hp ⊢
    exact (hJ p).mp (hIJ ((hI p).mpr hp))

variable [LinearOrder N] [IsOrderedRing N] [TopologicalSpace N] [OrderTopology N]
    [L.Structure N] (ha : Agrees N) (dc : DC N) (hd : Continuous (E : N → N))
    (R : ScalarRules N) (implG : ImplicitLaw f E)
include ha dc hd R implG

theorem masked_witness (s : Fin n → Bool) (x : Fin n → N) :
    ∃ (a : Fin n → N) (P : Fin n → Poly M n),
      (∀ i, Clean s (P i)) ∧ (∀ i, ev f E (P i) a = 0) ∧ (jac f E P a).det ≠ 0 ∧
      ∀ p, Clean s p → ev f E p x = 0 → ev f E p a = 0 := by
  have aux (T : Finset (Fin n)) :
      ∃ (a : Fin n → N) (P : Fin n → Poly M n),
        (∀ i, Clean s (P i)) ∧ (∀ i ∈ T, ev f E (P i) a = 0) ∧
        (∀ i ∉ T, P i = X (.inl i)) ∧ (jac f E P a).det ≠ 0 ∧
        ∀ p, Clean s p → ev f E p x = 0 → ev f E p a = 0 := by
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨x,fun i => X (.inl i),fun i => prune_X s i,by simp,fun _ _ => rfl,?_,
        fun _ _ h => h⟩
      rw [jac_coord, Matrix.det_one]
      exact one_ne_zero
    | @insert k T hk ih =>
      obtain ⟨y,P,hP,hT,hX,hreg,hkeep⟩ := ih
      obtain ⟨S,hS,hy,hrep⟩ := finite_relations f E s y
      obtain ⟨a,hga,p,hcl,hp,hreg'⟩ := next_row f ha dc hd R implG s S P k y hS hP
        (hX k hk) ⟨hy,hreg⟩
      have he := hrep a hga.1
      refine ⟨a,Function.update P k p,clean_update s hP k hcl,?_,?_,hreg',
        fun q hq h => he q hq (hkeep q hq h)⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl|h
        · rw [Function.update_self]
          exact hp
        · rw [Function.update_of_ne (show i ≠ k from fun e => hk (e ▸ h))]
          exact he _ (hP i) (hT i h)
      · intro i hi
        have h := not_or.mp (mt Finset.mem_insert.mpr hi)
        rw [Function.update_of_ne h.1, hX i h.2]
  obtain ⟨a,P,hP,hT,_,hreg,hkeep⟩ := aux Finset.univ
  exact ⟨a,P,hP,fun i => hT i (Finset.mem_univ i),hreg,hkeep⟩

theorem full_witness (x : Fin n → N) :
    ∃ (a : Fin n → N) (P : Fin n → Poly M n),
      (∀ i, ev f E (P i) a = 0) ∧ (jac f E P a).det ≠ 0 ∧
      ∀ p, ev f E p x = 0 → ev f E p a = 0 := by
  obtain ⟨a,P,_,hP,hreg,hkeep⟩ := masked_witness f ha dc hd R implG (fun _ => true) x
  exact ⟨a,P,hP,hreg,fun p => hkeep p (clean_all p)⟩

end TarskiDC.Reg
end
end
