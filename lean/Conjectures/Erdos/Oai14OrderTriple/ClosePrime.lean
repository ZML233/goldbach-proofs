import Conjectures.Erdos.Oai14OrderTriple.Transfer2

/-
SPDX-License-Identifier: Apache-2.0
It suffices to have the balanced estimate to arbitrary precision in one cyclotomic enlargement for each fixed initial degree.
-/
noncomputable section
namespace OrderTriple.Completion
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Filter NumberField Real Spectral Weighted Cyclic.Bridge
open Energy Column Mass
open scoped Classical BigOperators
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {k : Cover} {ε : ℝ}
def Needed (k : Cover) (K : Type) [Field K] [NumberField K] (ε : ℝ) :=
  ∀ (y : Fin 2 → K), y 0 ≠ 0 → (∀ t : ℚ, y 1 ≠ t*y 0) → Quadratic.Ready y →
    ∀ (f : FinPlace K → Flag) (w r : FinPlace K → ℝ) (T : ℝ),
      w.HasFiniteSupport → Total r T → (∀ v, Accept k y v (w v) (r v) (f v)) →
      Balanced k f w → T ≤ R k * (ht .hex y/2) + arch k/2 + ε

def Suffices (k : Cover) :=
  ∀ ε : ℝ, 0 < ε → ∀ d : ℕ, ∃ M : ℕ, M.Prime ∧
    ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] {ζ : K},
      IsPrimitiveRoot ζ M → Module.finrank ℚ K ≤ d*M → Needed k K ε

def MarkBound (k : Cover) (K : Type) [Field K] [NumberField K] (ε : ℝ) :=
  ∀ (y : Fin 2 → K), y 0 ≠ 0 → (∀ t : ℚ, y 1 ≠ t*y 0) → Quadratic.Ready y →
    ∀ (g : FinPlace K → ℝ) (G : ℝ), Total g G →
      (∀ v, Quote k y v (g v)) → G ≤ ht .hex y / 2 + (k.fee+ε)

end OrderTriple.Completion
end

/-
SPDX-License-Identifier: Apache-2.0
Pass from the approximate balanced estimate to the original local offers.
-/
noncomputable section
namespace OrderTriple.Completion
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Filter NumberField Real Spectral Weighted Cyclic.Bridge
open Energy Column Mass
open scoped Classical BigOperators
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {k : Cover} {ε : ℝ}
private lemma quote_read {y : Fin 2 → E} {v : FinPlace E} {g : ℝ} (h : Quote k y v g) :
    ∃ w, Read k y v w (R k*g-contact k v.resPrime/2) := by
  obtain ⟨A,c,d,hc,_,ha,hj,ho⟩ := h
  obtain ⟨w,hw,h⟩ := one_charge (p:=v.resPrime) hj.val.coe hc
    (fun F => deriv_val F hj) ho
  refine ⟨w,A,hw,ha,hj.val.mono hc,fun F => ?_⟩
  rw [sub_add_cancel,show R k*g/lp v = g/lp v * R k by ring]
  exact h F

private lemma free_read (k : Cover) {y : Fin 2 → E} (hy : y 0 ≠ 0) :
    ∀ᶠ v : FinPlace E in cofinite, Read k y v 0 (R k*0-contact k v.resPrime/2) := by
  let A := Shape.bare !![1, 0; 0, 1] (by simp [Matrix.det_fin_two])
  filter_upwards [ae_jet (A.slope y)] with v hv
  refine ⟨A,le_rfl,?_,hv.val,fun F => ?_⟩
  · simpa [A,Shape.bare,Flag.pivot,Flag.β] using hy
  rw [sub_add_cancel,mul_zero,zero_div,mul_zero,add_zero]
  have h := two_seg F hv.val.coe (deriv_val F hv) le_rfl (le_refl 0)
  cases k
  · exact .isoD (h _ _) (one_seg F hv.val.coe _ _ _) (by simp [amount,two,one])
  exact .isoX (h _ _) (by simp [amount,two])


lemma mark_bound (heps : 0 < ε) (h : Needed k K (R k*ε)) : MarkBound k K ε := by
  intro y hy hir hq' g G hg hq
  have he (v : FinPlace K) : ∃ w, Read k y v w (R k*g v-contact k v.resPrime/2) :=
    quote_read (hq v)
  have hh (v : FinPlace K) : ∃ w, Read k y v w (R k*g v-contact k v.resPrime/2) ∧
      (Read k y v 0 (R k*g v-contact k v.resPrime/2) → w = 0) := by
    by_cases h₀ : Read k y v 0 (R k*g v-contact k v.resPrime/2)
    · exact ⟨0,h₀,fun _ => rfl⟩
    exact ⟨_,(he v).choose_spec,fun h' => (h₀ h').elim⟩
  choose w hw hw₀ using hh
  have hf : w.HasFiniteSupport := by
    refine eventually_cofinite.mp ?_
    filter_upwards [hg.eventually,free_read k hy] with v hv hz
    exact hw₀ v (by rwa [hv])
  let r := fun v => R k*g v-contact k v.resPrime/2
  have hr : Total r (R k * G - C k/2) := (hg.mul (R k)).sub ((total_contact K k).div 2)
  have hh' (v) : ∃ a, Accept k y v (w v) (r v) a := hw v
  choose f hf' using hh'
  have hR := mass_pos k
  have hb : R k * G - C k/2 ≤ R k * (ht .hex y/2) + arch k/2 + R k*ε := by
    by_cases ha : Balanced k f w
    · exact h y hy hir hq' f w r _ hf hr hf' ha
    exact (unbalanced hy hir hf hr hf' ha).trans (le_add_of_nonneg_right (by positivity))
  rw [← OrderTriple.fee_eq,← add_assoc,← sub_le_iff_le_add,← sub_le_iff_le_add',
    le_div_iff₀ (by positivity)]
  linarith only [hb]

end OrderTriple.Completion
end

/-
SPDX-License-Identifier: Apache-2.0
Sum the approximate mark inequalities over a finite family in one field.
-/
noncomputable section
namespace OrderTriple.Completion
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Filter NumberField Real Spectral Weighted Cyclic.Bridge
open Energy Column Mass
open scoped Classical BigOperators
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {k : Cover} {ε : ℝ}
variable {ι : Type} [Fintype ι]
lemma MarkBound.sum (h : MarkBound k K ε)
    {y : ι → Fin 2 → K} (hy : ∀ i, y i 0 ≠ 0 ∧ ∀ t : ℚ, y i 1 ≠ t*y i 0)
    (hw : ∀ i, Quadratic.Ready (y i))
    {b : FinPlace K → ℝ} {B : ℝ} (hb : Total b B)
    (hh : ∀ v, ∃ d : ι → ℝ, (∀ i, Quote k (y i) v (d i)) ∧ b v ≤ ∑ i, d i) :
    B ≤ ∑ i, (ht .hex (y i)/2 + (k.fee+ε)) := by
  classical
  have h₁ (v : FinPlace K) : ∃ d : ι → ℝ, (∀ i, Quote k (y i) v (d i)) ∧ b v ≤ ∑ i, d i ∧
      (b v = 0 → (∀ i, Quote k (y i) v 0) → d = 0) := by
    by_cases hv : b v = 0 ∧ ∀ i, Quote k (y i) v 0
    · exact ⟨0,hv.2,by simp [hv.1],by simp⟩
    obtain ⟨d,hd,he⟩ := hh v
    exact ⟨d,hd,he,fun hv₁ hv₂ => (hv ⟨hv₁,hv₂⟩).elim⟩
  choose d hd hsum hout using h₁
  have hzero (i) : ∀ᶠ v in cofinite, d v i = 0 := by
    filter_upwards [hb.eventually,eventually_all.mpr (fun j => ae_free k (hy j).1)] with v hv hu
    rw [hout v hv hu]
    rfl
  have ht' (i) := total_wsum' (hzero i)
  exact (hb.le (Total.sum (fun i _ => ht' i)) hsum).trans
    (Finset.sum_le_sum fun i _ => h _ (hy i).1 (hy i).2 (hw i) _ _ (ht' i) (fun v => hd v i))

end OrderTriple.Completion
end

/-
SPDX-License-Identifier: Apache-2.0
Simultaneous local inequalities in a fixed enlarged field.
-/
noncomputable section
namespace OrderTriple.Completion
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Filter NumberField Real Spectral Weighted Cyclic.Bridge
open Energy Column Mass
open scoped Classical BigOperators
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {k : Cover} {ε : ℝ}
open Shape OrderTriple.Height
variable {ι : Type} [Fintype ι] [Nonempty ι]
private lemma sum_bound {T S C : ι → ℝ} {D L G H : ℝ}
    (he : ∀ i, T i / 2 + C i = S i + D)
    (hb : (Fintype.card ι:ℝ) * G - ∑ i, C i ≤ ∑ i, (T i/2 + L))
    (ha : ∑ i, S i ≤ Fintype.card ι * H) :
    G ≤ H+D+L := by
  have hs := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => he i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs hb
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card ι:ℝ))
  linarith only [hs,hb,ha]

theorem MarkBound.field (h : MarkBound k K ε)
    {w : K} {a b z : ι → K} {H : ℝ} {g : Nat.Primes → ℝ}
    (hw : hex.Root w) (h₂ : ∃ t : K, t^2 = 2)
    (h₃ : ∀ i, ∃ ζ, Quadratic.Guided (Quadratic.slope w (z i)) ζ) (hne : ∀ i, a i ≠ 0 ∧ b i ≠ 0)
    (hz : ∀ i, z i ^ 3 = a i/b i) (hnr : ∀ i, Nonrational w (z i) ∧ Quadratic.Found (Quadratic.slope w (z i)))
    (hg : g.HasFiniteSupport)
    (ha : ∀ σ : K →+* ℂ, ∑ i, termInfinity (σ (a i)) (σ (b i)) ≤ Fintype.card ι * H)
    (hl : ∀ v : FinPlace K, ∃ d : ι → ℝ,
      (∀ i, Local k (v.embedding w) (v.embedding (a i)) (v.embedding (b i)) (d i)) ∧
        Fintype.card ι * g v.resPrime ≤ ∑ i, d i) :
    primeSum g ≤ H + log 3/4 + (k.fee+ε) := by
  have h₀ (i) : z i ≠ 0 := by
    have hzi := div_ne_zero (hne i).1 (hne i).2
    rw [← hz i] at hzi
    exact fun h => hzi (by simp [h])
  choose C hC he using fun i => total_adj hw (hne i).2 (h₀ i) ((eq_div_iff (hne i).2).mp (hz i))
  apply sum_bound he
  · have hp : Total (fun v : FinPlace K => g v.resPrime * lp v) (primeSum g) :=
      total_resPrime K (hg.mul_left (fun p => log p.val))
    refine h.sum (fun i => mark_nr hw (hnr i).1)
      (fun i => Quadratic.ready hw h₂ (hnr i).2 (h₃ i))
      ((hp.mul (Fintype.card ι)).sub (Total.sum fun i _ => hC i)) ?_
    intro v
    obtain ⟨d,hd,hg'⟩ := hl v
    refine ⟨_,fun i => quote_adj v (hz i) (hd i),?_⟩
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,← mul_assoc]
    exact sub_le_sub (mul_le_mul_of_nonneg_right hg' (lp_pos v).le) le_rfl
  · rw [← Finset.expect_sum_comm]
    exact Finset.expect_le Finset.univ_nonempty (fun σ _ => ha σ)

end OrderTriple.Completion
end

/-
SPDX-License-Identifier: Apache-2.0
A Galois realization with degree at most the earlier degree times the auxiliary prime.
-/
noncomputable section
namespace OrderTriple.Completion
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Filter NumberField Real Spectral Weighted Cyclic.Bridge
open Energy Column Mass
open scoped Classical BigOperators
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {k : Cover} {ε : ℝ}
local instance : Algebra.IsAlgebraic ℚ Qbar := Bridge.qbar_alg
local instance : IsAlgClosure ℚ Qbar := Bridge.qbar_algClosure

open Module
lemma realization {S : Set Qbar} (h : S.Finite) (H : Suffices k) (he : 0 < ε) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K) (f : K →+* Qbar),
      S ⊆ Set.range f ∧ (IsTotallyComplex K → MarkBound k K ε) := by
  have := h.to_subtype
  let P := FiniteGaloisIntermediateField.adjoin ℚ S
  let F := P.toIntermediateField
  have hF : IsGalois ℚ F := P.isGalois
  have hD : FiniteDimensional ℚ F := P.finiteDimensional
  obtain ⟨M,hM,hH⟩ := H (R k*ε) (mul_pos (mass_pos k) he) (finrank ℚ F)
  have : NeZero M := ⟨hM.ne_zero⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qbar M
  let L := IntermediateField.adjoin ℚ {ζ}
  have hL : IsCyclotomicExtension {M} ℚ L :=
    hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have hG : IsGalois ℚ L := IsCyclotomicExtension.isGalois {M} ℚ L
  have hd : finrank ℚ L ≤ M := by
    rw [IsCyclotomicExtension.finrank L (Polynomial.cyclotomic.irreducible_rat hM.pos)]
    exact Nat.totient_le _
  let E : IntermediateField ℚ Qbar := F ⊔ L
  have hE : NumberField E := NumberField.of_module_finite ℚ E
  have hf : F ≤ E := le_sup_left
  have hl : L ≤ E := le_sup_right
  have hz : ζ ∈ E := hl (IntermediateField.mem_adjoin_simple_self ℚ _)
  have heζ : IsPrimitiveRoot (⟨ζ,hz⟩ : E) M := hζ.of_map_of_injective E.val.injective
  refine ⟨E,inferInstance,hE,inferInstance,E.val.toRingHom,?_,?_⟩
  · exact fun x hx => ⟨⟨x,hf (FiniteGaloisIntermediateField.subset_adjoin ℚ S hx)⟩,rfl⟩
  intro htot
  exact mark_bound he (hH heζ ((F.finrank_sup_le L).trans (Nat.mul_le_mul_left _ hd)))

end OrderTriple.Completion
end

/-
SPDX-License-Identifier: Apache-2.0
Pass to the comparison by letting the cyclotomic precision tend to zero.
-/
noncomputable section
namespace OrderTriple.Completion
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Filter NumberField Real Spectral Weighted Cyclic.Bridge
open Energy Column Mass
open scoped Classical BigOperators
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {k : Cover} {ε : ℝ}
local instance : Algebra.IsAlgebraic ℚ Qbar := Bridge.qbar_alg
local instance : IsAlgClosure ℚ Qbar := Bridge.qbar_algClosure

open Module
private lemma totally_complex {K : Type} [Field K] {s : Shape} {w : K} (h : s.Root w) :
    IsTotallyComplex K := by
  constructor
  intro v
  refine ⟨v.embedding, fun hv ↦ ?_, v.mk_embedding⟩
  exact (h.map v.embedding).conj_ne (RingHom.congr_fun hv w)

theorem Suffices.comparison {k : Cover} (H₀ : Suffices k) : Comparison k := by
  intro ι _ _ w a b H g hw hn hr hg hcomplex hpadic
  refine le_of_forall_pos_le_add fun ε heps => ?_
  choose z hz using fun i => IsAlgClosed.exists_pow_nat_eq (a i / b i) (show 0<3 by decide)
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (2:Qbar) (show 0<2 by decide)
  choose η hη using fun i => Quadratic.guide (hr i _ (hz i)).2
  obtain ⟨K,_,_,_,f,hf',hK⟩ := realization
    ((((((Set.finite_range a).union (Set.finite_range b)).union (Set.finite_range z)).insert w).insert t).union
      (Set.finite_range η)) H₀ heps
  have hft := Set.Subset.trans Set.subset_union_left hf'
  choose η' hη' using fun i => hf' (show η i ∈ _ from .inr ⟨i,rfl⟩)
  obtain ⟨t',rfl⟩ := hft (Set.mem_insert _ _)
  have hf := Set.Subset.trans (Set.subset_insert _ _) hft
  have ht' : t'^2 = 2 := f.injective (by rw [map_pow,map_ofNat,ht])
  obtain ⟨w',rfl⟩ := hf (Set.mem_insert _ _)
  choose a' ha using fun i => hf (show a i ∈ _ from .inr (.inl (.inl ⟨i, rfl⟩)))
  choose b' hb using fun i => hf (show b i ∈ _ from .inr (.inl (.inr ⟨i, rfl⟩)))
  choose z' he using fun i => hf (show z i ∈ _ from .inr (.inr ⟨i, rfl⟩))
  have hw' : Shape.hex.Root w' := f.injective (by simpa [Shape.Root] using hw)
  have := totally_complex hw'
  have hz' (i) : z' i ^ 3 = a' i / b' i :=
    f.injective (by rw [map_pow,he,hz,map_div₀,ha,hb])
  have hgc (i) : ∃ ζ, Quadratic.Guided (Quadratic.slope w' (z' i)) ζ := by
    refine ⟨η' i,Quadratic.Guided.of_map f ?_⟩
    simpa [Quadratic.slope,he,hη'] using hη i
  rw [add_assoc (H + log 3/4)]
  refine (hK (totally_complex hw')).field hw' ⟨t',ht'⟩ hgc ?_ hz' ?_ hg ?_ ?_
  · intro i
    simpa only [← ha i,← hb i,map_ne_zero] using hn i
  · intro i
    obtain ⟨⟨h₁,h₂⟩,hs⟩ := hr i _ (hz i)
    refine ⟨⟨?_,?_⟩,Quadratic.Found.of_map f (by simpa [Quadratic.slope,he] using hs)⟩
    · intro h₃
      apply h₁
      simpa only [map_sub,map_one,he,map_zero] using congrArg f h₃
    intro t h₃
    apply h₂ t
    simpa only [map_sub,map_mul,map_ratCast,map_pow,map_one,he] using congrArg f h₃
  · intro σ
    obtain ⟨τ,rfl⟩ := Emb.exists_comp_eq f σ
    simpa only [RingHom.comp_apply,ha,hb] using hcomplex τ
  intro v
  obtain ⟨τ,hτ⟩ := Emb.exists_comp_eq f v.embedding
  rw [← hτ]
  simpa only [RingHom.comp_apply,ha,hb] using hpadic v.resPrime τ

theorem solution (h : ∀ k, Suffices k) {a b c : ℕ}
    (hs : PrimitiveSum a b c) (e : a+b=c) (fa : Full 3 a) (fb : Full 3 b) (fc : Full 3 c) :
    c^4362877 < (2^42 : ℕ)^4362877 * (base (a*b*c))^17550000 :=
  of_comparisons (h .D).comparison (h .X).comparison d_local x_local hs e fa fb fc

end OrderTriple.Completion
end

/-
SPDX-License-Identifier: Apache-2.0
The remaining bound is a uniform estimate for the pressure over cyclotomic fields.
-/
noncomputable section
namespace OrderTriple.Completion
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Filter NumberField Real Spectral Weighted Cyclic.Bridge
open Energy Column Mass
open scoped Classical BigOperators
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {k : Cover} {ε : ℝ}
open OrderTriple.Graph OrderTriple.Press

def Goal (k : Cover) (K : Type) [Field K] [NumberField K] (ε : ℝ) :=
  ∀ E : Endowment K, E.cover = k → ∀ r : FinPlace K → ℝ,
    (∀ v, Accept E.cover E.y v (E.w v) (r v) (E.f v)) → r.HasFiniteSupport →
    2 * pressure E r ≤ arch E.cover + ε

lemma needed (h : Goal k K ε) (he : 0 < ε) : Needed k K ε := by
  intro y h₀ hir hq f w r T hw hr hv hb
  let E : Endowment K := ⟨k,y,h₀,hir,hq,f,w,fun v => (hv v).1,hw,hb⟩
  have hh := h E rfl r hv (eventually_cofinite.mp hr.eventually)
  change 2 * (wsum r - R k * (ht .hex y / 2)) ≤ arch k + ε at hh
  linarith only [hr.eq,he,hh]

end OrderTriple.Completion
end
