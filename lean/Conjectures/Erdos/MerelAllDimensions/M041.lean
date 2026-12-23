import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M038

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- New.WittVanishing.JetElimination.Main
section
open MvPolynomial Valuation Real
open scoped NNReal
namespace WittJet
section Descent
variable {p : ℕ} [Fact p.Prime] {ι K : Type} [Field K] {n : ℕ}
  {F Q : JetRing K ι n} {S : Set (WittIndex ι n)} {y : WittIndex ι n}
variable (ι n) in
abbrev firstCoords : Set (WittIndex ι n) := {v | (v.2 : ℕ) = 0}
theorem isLowerSet_firstCoords : IsLowerSet (firstCoords ι n) := by
  rintro _ _ ⟨l, i, j, hij⟩ (hj : (j : ℕ) = 0)
  show (i : ℕ) = 0
  omega
section
variable [CharP K p] {c d : ℝ} (hF : F ∈ (weightValuation p K ι n).ball K c)
  (killed : ∀ I ≠ 0, monomialWeight p I < d → hasseDeriv p K I F = 0) (lt : c < p * d)
include hF killed lt
theorem translate_nsmul_eq_self_of_lt (y : ι → WittVector p K) : translate n (p • y) F = F := by
  let τ : AddChar (ι → WittVector p K) (Module.End K (JetRing K ι n)) :=
    { toFun y := (translate n y).toLinearMap
      map_zero_eq_one' := LinearMap.ext translate_zero
      map_add_eq_mul' _ _ := LinearMap.ext fun _ ↦ (translate_translate ..).symm }
  have commute (I) : Commute (hasseDeriv p K I) (τ y - 1) :=
    .sub_right (LinearMap.ext (by simp [τ, translate_hasseDeriv])) (.one_right _)
  have lowers (k : ℕ) : ((τ y - 1) ^ k) F ∈ (weightValuation p K ι n).ball K (c - k * d) := by
    induction k with
    | zero => simpa using hF
    | succ k ih =>
      rw [pow_succ']
      refine translate_sub_mem y fun I ne ↦ ?_
      obtain low | high := lt_or_ge (monomialWeight p I : ℝ) d
      · rw [← mul_apply_eq_comp, (commute I).pow_right k]
        simp [killed I ne low]
      · exact ball_mono (by push_cast; linarith) (hasseDeriv_mem_ball_weightValuation ih I)
  have zero : ((τ y - 1) ^ p) F = 0 :=
    by_contra fun ne ↦ by linarith [nonneg_of_mem_ball (one_le_weightValuation ne) (lowers p)]
  have := charP_of_injective_algebraMap (algebraMap K (Module.End K (JetRing K ι n))).injective p
  rw [sub_pow_char_of_commute _ (Commute.one_right _), one_pow, ← τ.map_nsmul_eq_pow] at zero
  exact eq_of_sub_eq_zero zero
theorem rename_eq_self_of_lt [PerfectField K] [Infinite K] :
    rename (fun v ↦ ⟨v.1, 0, v.2.pos⟩) F = F := by
  refine eval_injective (p := p) (funext fun x ↦ ?_)
  let x' (l) := WittVector.mk p fun _ ↦ (x l).coeff 0
  have dvd (l) : (p : WittVector p K) ∣ x l - x' l := WittVector.natCast_dvd_sub_iff.2 rfl
  choose y hy using dvd
  calc eval K n x (rename _ F)
    _ = eval K n x' F := by simp [eval, aeval_rename, x', Function.comp_def]
    _ = eval K n x' (translate n (p • y) F) := by rw [translate_nsmul_eq_self_of_lt hF killed lt]
    _ = eval K n x F := by simp [eval_translate_eq_eval_add, Pi.add_def, ← hy]
theorem mem_supported_firstCoords_of_lt [PerfectField K] [Infinite K] :
    F ∈ supported K (firstCoords ι n) := mem_supported.2 fun v hv ↦ by
  rw [← rename_eq_self_of_lt hF killed lt] at hv
  obtain ⟨v, -, rfl⟩ := mem_vars_rename _ _ hv
  rfl
end
theorem hasseDeriv_eq_zero_of_dvd {I} (hI : I ≠ 0) (dvd : F ∣ hasseDeriv p K I F) :
    hasseDeriv p K I F = 0 := by
  obtain ⟨H, eq⟩ := dvd
  by_contra ne
  obtain ⟨hF, hH⟩ := mul_ne_zero_iff.1 (eq.symm.trans_ne ne)
  have lighter := eq ▸ hasseDeriv_mem_ball_weightValuation (mem_ball_log F) I
  have negative : H ∈ (weightValuation p K ι n).ball K (-monomialWeight p I) := by
    simpa using mul_mem_ball_iff.1 lighter (one_pos.trans_le (one_le_weightValuation hF)).ne'
  simpa [(monomialWeight_pos hI).ne'] using nonneg_of_mem_ball (one_le_weightValuation hH) negative
variable {A : Type} [CommRing A] [IsDomain A] [Algebra K A] {x : ι → WittVector p A} {w η : ℝ}
open Classical in
variable (x) in
noncomputable abbrev orderValuation : Valuation (JetRing K ι n) ℝ≥0 := wittDiscNorm 1 x (-1)
theorem mem_ball_orderValuation : F ∈ (orderValuation x).ball K (-η) ↔
    ∀ I, monomialWeight p I < η → eval K n x (hasseDeriv p K I F) = 0 := by
  have unfolded : F ∈ (orderValuation x).ball K (-η) ↔
      ∀ I, eval K n x (hasseDeriv p K I F) ≠ 0 → η ≤ monomialWeight p I := by
    simp [mem_ball_wittDiscNorm, coeff_translate, mem_ball_one]
  simp only [unfolded, ← not_lt, not_imp_not]
variable [CharP K p] [PerfectField K] [Infinite K]
theorem mul_order_le_weight (misses : ∀ G ∈ supported K S, eval K n x G = 0 → G = 0)
    (first : firstCoords ι n ⊆ S) (hy : y ∉ S) (hS : IsLowerSet (insert y S)) (hF : F ≠ 0)
    (hFS : F ∈ supported K (insert y S)) (weight_le : F ∈ (weightValuation p K ι n).ball K w)
    (order_ge : F ∈ (orderValuation x).ball K (-η)) : p * η ≤ w := by
  classical
  by_contra! lt
  have pos : 0 < η := pos_of_mul_pos_right
    ((nonneg_of_mem_ball (one_le_weightValuation hF) weight_le).trans_lt lt) p.cast_nonneg
  have zero : eval K n x F = 0 := by simpa using mem_ball_orderValuation.1 order_ge 0 (by simpa)
  let φ := rename (R := K) (Subtype.val : ↑(insert y S) → _)
  have mem_iff {G} : G ∈ supported K (insert y S) ↔ G ∈ φ.range := by rw [supported_eq_range_rename]
  obtain ⟨F, rfl⟩ : ∃ f, φ f = F := mem_iff.1 hFS
  obtain ⟨f, prime, zero_iff⟩ : ∃ f, Prime f ∧ ∀ g, eval K n x (φ g) = 0 ↔ f ∣ g := by
    have independent := algebraicIndependent_comp_subtype.2 misses
    simp only [φ, eval, aeval_rename] at zero ⊢
    exact independent.exists_prime_forall_aeval_eq_zero_iff_dvd
      (ne_zero_of_map hF <| ·.eq_zero_of_aeval_eq_zero F zero)
      (Set.subtypeInsertEquivOption hy).symm
  obtain ⟨k, g, not_dvd, rfl⟩ := WfDvdMonoid.max_power_factor (ne_zero_of_map hF) prime.irreducible
  have g_ne : eval K n x (φ g) ≠ 0 := mt (zero_iff g).1 not_dvd
  have hk : k ≠ 0 := fun eq ↦ g_ne (by simpa [eq] using zero)
  rw [map_mul, map_pow] at weight_le order_ge
  have f_weight : φ f ∈ (weightValuation p K ι n).ball K (w / k) :=
    mem_ball_div_of_pow_mul_mem hk (one_le_weightValuation (ne_zero_of_map g_ne)) weight_le
  have order_zero : 1 ≤ orderValuation x (φ g) := by
    simpa [coeff_translate, one_apply_def, g_ne] using! le_supTerms 1 _ (translate n x (φ g)) 0
  have f_order : φ f ∈ (orderValuation x).ball K (-(η / k)) :=
    neg_div _ η ▸ mem_ball_div_of_pow_mul_mem hk order_zero order_ge
  have killed (I) (hI : I ≠ 0) (light : monomialWeight p I < η / k) :
      hasseDeriv p K I (φ f) = 0 := by
    obtain ⟨h, eq⟩ : ∃ h, φ h = hasseDeriv p K I (φ f) :=
      mem_iff.1 (hasseDeriv_mem_supported hS (mem_iff.2 ⟨f, rfl⟩) I)
    have h_zero : eval K n x (φ h) = 0 := eq ▸ mem_ball_orderValuation.1 f_order I light
    exact hasseDeriv_eq_zero_of_dvd hI (eq ▸ map_dvd φ ((zero_iff h).1 h_zero))
  have mem : φ f ∈ supported K S := supported_mono first <|
    mem_supported_firstCoords_of_lt f_weight killed (by rw [← mul_div_assoc]; gcongr)
  exact hF (by simp [misses _ mem ((zero_iff f).2 dvd_rfl), hk])
theorem HasEliminant.exists_mem_supported_mem_span_hasseDeriv {γ θ C : ℝ}
    (h : HasEliminant (discsOfType p Q (γ, θ)) (insert y S) C) (lt : C < p)
    (first : firstCoords ι n ⊆ S) (hy : y ∉ S) (hS : IsLowerSet (insert y S)) :
    ∃ G ∈ supported K S, G ≠ 0 ∧
      G ∈ Ideal.span {D | ∃ I, monomialWeight p I < θ ∧ hasseDeriv p K I Q = D} := by
  classical
  by_contra! misses
  obtain ⟨𝔮, prime, le, disjoint⟩ := Ideal.exists_le_prime_disjoint _
    ((supported K S).toSubmonoid ⊓ nonZeroDivisors _)
    (Set.disjoint_left.2 fun G mem hG ↦ misses G hG.1 (nonZeroDivisors.ne_zero hG.2) mem)
  obtain ⟨x, eval_x⟩ := exists_eval_eq (p := p) (Ideal.Quotient.mkₐ K 𝔮)
  have eq_zero_iff (G) : eval K n x G = 0 ↔ G ∈ 𝔮 := by
    rw [eval_x, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  have independent (G) (hG : G ∈ supported K S) (zero : eval K n x G = 0) : G = 0 := by
    simpa [hG] using Set.disjoint_left.1 disjoint ((eq_zero_iff G).1 zero)
  have Q_mem : Q ∈ (orderValuation x).ball K (-θ) := mem_ball_orderValuation.2 fun I light ↦
    (eq_zero_iff _).2 (le (Ideal.subset_span ⟨I, light, rfl⟩))
  let D : Disc p ι K n := { v := 1, x, σ := 0, ρ := 1, size_le _ _ _ := by simp [mem_ball_one] }
  have type_eq (a e) : D.ofType (a, e) = (orderValuation x).ball K (-e) := by simp [D, Disc.ofType]
  obtain ⟨η, pos, R, hRS, hR, small⟩ := h
  have R_mem : R ∈ (orderValuation x).ball K (-η) :=
    (type_eq ..).le (small.2 D ((type_eq ..).ge Q_mem))
  have order_le : p * η ≤ C * η :=
    mul_order_le_weight independent first hy hS hR hRS small.1 R_mem
  exact order_le.not_gt (mul_lt_mul_of_pos_right lt pos)
theorem exists_eliminant_of_isLowerSet [Finite ι] {γ N t : ℕ} (hQ : Q ∈ totalWeightLE p K n γ)
    (hQ₀ : Q ≠ 0) (hN : 0 < N) (hγ : 0 < γ) (hp : (N + 2) ^ (t + 2) < p)
    (first : firstCoords ι n ⊆ S) (hS : IsLowerSet S) (ht : Sᶜ.ncard = t) :
    HasEliminant (discsOfType p Q (γ, (t + 1) * (γ / N))) S ((N + 2) ^ (t + 2)) := by
  have self (θ) : Q ∈ smallOn (discsOfType p Q (γ, θ)) (γ, θ) :=
    ⟨mem_ball_weightValuation_natCast.2 hQ, fun _ ↦ id⟩
  induction t generalizing S with
  | zero =>
    have eq_univ : S = .univ := by simpa using (Set.ncard_eq_zero (Set.toFinite _)).1 ht
    exact exists_eliminant hN hγ hS ht (by simp [eq_univ]) hQ₀
      (Ideal.subset_span (by simpa using self _))
  | succ t ih =>
    obtain ⟨y, lowest⟩ := Sᶜ.toFinite.exists_minimal (Set.nonempty_of_ncard_ne_zero (by omega))
    have compl_eq : (insert y S)ᶜ = Sᶜ \ {y} := by grind
    have lower : IsLowerSet (insert y S) := by
      simpa [← compl_eq] using hS.compl.erase fun _ ↦ lowest.eq_of_le
    have card_eq : (insert y S)ᶜ.ncard = t := by
      rw [compl_eq, Set.ncard_sdiff_singleton_of_mem lowest.prop, ht, t.add_sub_cancel]
    replace hp : (N + 2) ^ (t + 2) < p :=
      (Nat.pow_le_pow_right (N + 1).succ_pos (by omega)).trans_lt hp
    have before :
        HasEliminant (discsOfType p Q (γ, (t + 1) * (γ / N))) (insert y S) ((N + 2) ^ (t + 2)) :=
      ih hp (first.trans (Set.subset_insert ..)) lower card_eq
    obtain ⟨G, hGS, G_ne, mem⟩ :=
      before.exists_mem_supported_mem_span_hasseDeriv (mod_cast hp) first lowest.prop lower
    refine exists_eliminant hN hγ hS ht hGS G_ne (Ideal.span_mono ?_ mem)
    rintro _ ⟨I, light, rfl⟩
    exact hasseDeriv_mem_smallOn (self _) le_rfl (by push_cast; linarith)
end Descent
section Lowering
variable {p : ℕ} [Fact p.Prime] {ι K : Type} [Field K] [CharP K p] [PerfectField K] [Finite ι]
  {n : ℕ} {F : JetRing K ι n}
theorem exists_hasseDeriv_eq_pow (hF : F ≠ 0) (first : F ∈ supported K (firstCoords ι n)) (f : ℕ) :
    ∃ H ≠ 0, ∃ I,
      monomialWeight p I ≤ Nat.card (WittIndex ι n) * p ^ f ∧ hasseDeriv p K I F = H ^ p ^ f := by
  classical
  let rem (b : WittIndex ι n →₀ ℕ) := b.mapRange (· % p ^ f) (by simp)
  let root (b) := monomial (b ⌊/⌋ p ^ f) ((iterateFrobeniusEquiv K p f).symm (F.coeff b))
  have term (b) : monomial (rem b) 1 * root b ^ p ^ f = monomial b (F.coeff b) := by
    have divide : rem b + p ^ f • (b ⌊/⌋ p ^ f) = b := Finsupp.ext fun _ ↦ Nat.mod_add_div ..
    rw [monomial_pow, monomial_mul_monomial, divide, one_mul, ← iterateFrobeniusEquiv_def,
      RingEquiv.apply_symm_apply]
  obtain ⟨a, ha, heaviest⟩ := F.support.exists_max_image (monomialWeight p <| rem ·)
    (support_nonempty.2 hF)
  set I := rem a
  have lt (v) : I v < p ^ f := Nat.mod_lt _ (NeZero.pos _)
  let H := ∑ b ∈ F.support with rem b = I, root b
  refine ⟨H, fun zero ↦ ?ne, I, ?weight, ?deriv⟩
  case deriv =>
    rw [sum_pow_char_pow, Finset.sum_filter, congrArg (hasseDeriv p K I) F.as_sum, map_sum]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [← term, hasseDeriv_mul_pow_char_pow_of_lt lt, hasseDeriv_eq_coeff_taylor,
      coeff_taylor_monomial (heaviest b hb), boole_mul]
  case ne =>
    have terms : monomial I 1 * H ^ p ^ f =
        ∑ b ∈ F.support with rem b = I, monomial b (F.coeff b) := by
      rw [sum_pow_char_pow, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b hb ↦ (Finset.mem_filter.1 hb).2 ▸ term b
    refine mem_support_iff.1 ha ?_
    simpa [zero, NeZero.ne, coeff_sum, coeff_monomial, I] using congr(($terms.symm).coeff a)
  case weight =>
    have first_of_mem (v) (hv : v ∈ I.support) : (v.2 : ℕ) = 0 :=
      mem_supported.1 first ((mem_vars_iff_mem_support v).2 ⟨a, ha, Finsupp.support_mapRange hv⟩)
    calc monomialWeight p I
      _ ≤ I.support.card * p ^ f := Finset.sum_le_card_nsmul _ _ _ fun v hv ↦ by
        simpa [coordWeight, first_of_mem v hv] using (lt v).le
      _ ≤ Nat.card (WittIndex ι n) * p ^ f := by
        grw [← Set.ncard_le_card ↑I.support, Set.ncard_coe_finset]
theorem HasEliminant.exists_mem_smallOn_order_one {𝒟 : Set (Disc p ι K n)} {κ : ℝ}
    (h : HasEliminant 𝒟 (firstCoords ι n) κ) :
    ∃ H ≠ 0, H ∈ smallOn 𝒟 ((Nat.card (WittIndex ι n) + 2) * κ, 1) := by
  obtain ⟨η, hη, F, first, hF, small⟩ := h
  set b := Nat.card (WittIndex ι n)
  obtain ⟨f, large⟩ : ∃ f : ℕ, η < p ^ f :=
    pow_unbounded_of_one_lt _ (mod_cast (Fact.out : p.Prime).one_lt)
  let i := ⌊(b + 2) * p ^ f / η⌋₊
  have upper : i * η ≤ (b + 2) * p ^ f := (le_div_iff₀ hη).1 (Nat.floor_le (by positivity))
  have lower : (b + 2) * p ^ f < (i + 1) * η := (div_lt_iff₀ hη).1 (Nat.lt_floor_add_one _)
  obtain ⟨H, ne, I, hI, deriv_eq⟩ :=
    exists_hasseDeriv_eq_pow (p := p) (pow_ne_zero i hF) (pow_mem first i) f
  have order_le : p ^ f ≤ i * η - monomialWeight p I := by
    rify at hI
    linarith
  have power : F ^ i ∈ smallOn 𝒟 (κ * (i * η), i * η) := by
    simpa [mul_left_comm] using SetLike.pow_mem_graded i small
  have hκ : 0 ≤ κ :=
    nonneg_of_mul_nonneg_left (nonneg_of_mem_ball (one_le_weightValuation hF) small.1) hη
  have deriv_mem : H ^ p ^ f ∈ smallOn 𝒟 (κ * ((b + 2) * p ^ f), p ^ f) :=
    deriv_eq ▸ hasseDeriv_mem_smallOn power (by gcongr) order_le
  exact ⟨H, ne, mem_smallOn_of_pow_mem (NeZero.ne (p ^ f))
    (by simpa [mul_comm, mul_left_comm] using deriv_mem)⟩
end Lowering
variable {p : ℕ} [Fact p.Prime] {ι K : Type} [Field K] {m : ℕ} {Q : JetRing K ι (m + 1)}
  [CharP K p] [PerfectField K] [Infinite K] [Fintype ι] [Nonempty ι] {N θ : ℕ} (hN : 0 < N)
  (hθ : 0 < θ) (hQ : Q ≠ 0) (hp : eliminationDegree (Fintype.card ι * (m + 1)) N < p)
  (degree : Q ∈ totalWeightLE p K _ (N * θ))
include hN hθ hQ hp degree
theorem exists_mem_smallOn_eliminationDegree :
    ∃ H ≠ 0, H ∈ smallOn (discsOfType p Q ((N * θ : ℕ), θ)) ((eliminationDegree (Fintype.card ι * (m + 1)) N), 1) := by
  let b := Nat.card (WittIndex ι (m + 1))
  let t := (firstCoords ι (m + 1))ᶜ.ncard
  let N' := (t + 1) * N
  have t_lt : t < b := Set.ncard_lt_card (by simp [Set.eq_univ_iff_forall])
  have order_eq : (t + 1) * ((N * θ : ℕ) / N' : ℝ) = θ := by
    push_cast [N']
    field
  have le_κ : (b + 2) * (N' + 2) ^ (t + 2) ≤ (eliminationDegree (Fintype.card ι * (m + 1)) N) :=
    calc _ ≤ (b * N + 2) * (b * N + 2) ^ (b + 1) := by
          gcongr (?_ + 2) * (?_ * N + 2) ^ ?_ <;> nlinarith
      _ = (eliminationDegree (Fintype.card ι * (m + 1)) N) := by simp [b, eliminationDegree, pow_succ' _ (_ + 1)]
  have ratio_lt : (N' + 2) ^ (t + 2) < p :=
    ((Nat.le_mul_of_pos_left _ (by omega)).trans le_κ).trans_lt hp
  have eliminant : HasEliminant (discsOfType p Q ((N * θ : ℕ), θ)) (firstCoords ι (m + 1))
      ((N' + 2) ^ (t + 2)) :=
    order_eq ▸ exists_eliminant_of_isLowerSet degree hQ (by positivity) (by positivity) ratio_lt
      le_rfl isLowerSet_firstCoords rfl
  obtain ⟨H, ne, mem⟩ := eliminant.exists_mem_smallOn_order_one
  exact ⟨H, ne, smallOn_mono (mod_cast le_κ) le_rfl mem⟩
theorem jet_elimination :
    ∃ h : MvPolynomial ι K, h ≠ 0 ∧ h.totalDegree ≤ (eliminationDegree (Fintype.card ι * (m + 1)) N) ∧
      ∀ (S : Type) [CommRing S] [Algebra K S] (v : Valuation S ℝ≥0) [v.IsTrivialOn K]
        {x : ι → WittVector p S} {σ ρ : ℝ}, 0 ≤ σ → 0 ≤ ρ → (∀ l, v.WittSizeLE K (m + 1) σ (x l)) →
          v.HasOrderAt x θ (θ * (N * σ - ρ)) Q →
          aeval (fun l ↦ (x l).coeff 0) h ∈ v.ball K ((eliminationDegree (Fintype.card ι * (m + 1)) N) * σ - ρ) := by
  obtain ⟨H, ne, weight_le, small⟩ :=
    exists_mem_smallOn_eliminationDegree hN hθ hQ hp degree
  let h := rename Sigma.fst H
  have eq : rename (⟨·, 0⟩) h = H := (rename_rename ..).trans <| rename_eq_self_of_lt (d := 1)
    weight_le (fun I hI ↦ by simp [(monomialWeight_pos hI).ne']) (by simpa)
  have degree_le : h.totalDegree ≤ (eliminationDegree (Fintype.card ι * (m + 1)) N) := (totalDegree_rename_le ..).trans
    (totalDegree_le_of_mem_totalWeightLE (mem_ball_weightValuation_natCast.1 weight_le))
  refine ⟨h, ne_zero_of_map (eq.trans_ne ne), degree_le, fun S _ _ v _ x σ ρ hσ hρ hx order ↦ ?_⟩
  have value_eq : aeval (fun l ↦ (x l).coeff 0) h = eval K _ x H := by
    rw [← eq]
    simp [eval, aeval_rename, Function.comp_def]
  let D : Disc p ι K (m + 1) := { v, x, σ := .mk σ hσ, ρ := .mk ρ hρ, size_le := hx }
  have on_unit_disc : Q ∈ (v.wittDiscNorm x 0).ball K ((N * θ : ℕ) * σ) :=
    mem_ball_wittDiscNorm_of_mem_totalWeightLE hσ hx hσ degree
  have Q_mem : Q ∈ D.ofType ((N * θ : ℕ), θ) :=
    HasOrderAt.mem_ball (order.mono (le_of_eq (by simp [D]; ring))) hρ on_unit_disc
  have on_disc : H ∈ D.ofType ((eliminationDegree (Fintype.card ι * (m + 1)) N), 1) := small D Q_mem
  simpa [D, value_eq, coeff_translate] using mem_ball_wittDiscNorm.1 on_disc 0
end WittJet
end

-- New.WittVanishing.JetElimination.Line
section
open MvPolynomial WittJet Valuation
namespace WittVanishing
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectField K] [Infinite K]
  {n : ℕ} (hn : 0 < n)
include hn
theorem eq_zero_of_forall_mem_vanishingOrderGE {N δ : ℕ} (hN : 0 < N) (hδ : 0 < δ)
    (hp : eliminationDegree n N < p) {Q : JetRing K Unit n}
    (degree : Q ∈ weightLE K (normalizedWeight p 1) (N * δ : ℕ))
    (order : ∀ a ≤ eliminationDegree n N,
      Q ∈ vanishingOrderGE (fun _ ↦ (a : WittVector p K)) (normalizedWeight p 1) δ) :
    Q = 0 := by
  classical
  by_contra hQ
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  rw [weightLE_normalizedWeight_one, mul_assoc] at degree
  obtain ⟨h, ne_zero, degree_le, small⟩ :=
    jet_elimination hN (by positivity [NeZero.pos p]) hQ (by simpa using hp) degree
  rw [Fintype.card_unit, one_mul] at degree_le
  obtain ⟨a, a_le, ne⟩ := exists_eval_add_natCast_ne_zero ne_zero degree_le
    ((CharP.natCast_injOn_Iio K p).mono (Set.Iic_subset_Iio.2 hp)) 0
  let x (l : Unit) : WittVector p K := a l
  have low_zero (I) (low : WittJet.monomialWeight p I < δ * p ^ m) :
      (translate _ x Q).coeff I = 0 := notMem_support_iff.1 fun mem ↦ low.not_ge <| by
    have le : δ ≤ (WittJet.monomialWeight p I / p ^ m : ℝ) :=
      (mem_weightGE.1 (order (a ()) (a_le ())) I mem).trans_eq (weight_normalizedWeight ..)
    exact mod_cast (le_div_iff₀ (by positivity [NeZero.pos p])).1 le
  let v : Valuation K NNReal := 1
  have value : MvPolynomial.eval (fun l ↦ (a l : K)) h ∈ v.ball K (-1) := by
    simpa [x, ← WittVector.constantCoeff_apply] using
      small K v (x := x) le_rfl zero_le_one (fun _ ↦ .const _) fun I low ↦ by simp [low_zero I low]
  have nonneg : (0 : ℝ) ≤ -1 := mem_ball_one.1 value (by simpa using ne)
  exact nonneg.not_gt neg_one_lt_zero
theorem eval_eq_zero_of_vanishingOrderGE_on_line {ι κ : Type} [DecidableEq ι] {d e δ : ℕ}
    (pos : 0 < d * e) (hδ : 0 < δ) (hp : eliminationDegree n (d * e) < p)
    {Ξ : κ → MvPolynomial ι (WittVector p K)} (degree_le : ∀ c, (Ξ c).totalDegree ≤ d)
    {P : JetRing K κ n} (degree : P ∈ weightLE K (normalizedWeight p 1) (e * δ : ℕ))
    {x : ι → WittVector p K} {l : ι} (order : ∀ a ≤ eliminationDegree n (d * e),
      P ∈ vanishingOrderGE (fun c ↦ (Ξ c).eval (Function.update x l a)) (normalizedWeight p 1) δ) :
    eval K _ (fun c ↦ (Ξ c).eval x) P = 0 := by
  let y := Function.update (C ∘ x) l (X ())
  have y_degree (i) : (y i).totalDegree ≤ 1 := by by_cases i = l <;> simp [y, *]
  have value (a) : (fun i ↦ (y i).eval fun _ ↦ a) = Function.update x l a :=
    funext fun i ↦ by by_cases i = l <;> simp [y, *]
  let Q := pullback n y (pullback n Ξ P)
  have Q_degree : Q ∈ weightLE K (normalizedWeight p 1) (d * e * δ : ℕ) := by
    rw [weightLE_normalizedWeight_one] at degree ⊢
    exact weightLE_mono (le_of_eq (by ring))
      (pullback_mem_totalWeightLE y_degree (pullback_mem_totalWeightLE degree_le degree))
  have zero : Q = 0 := eq_zero_of_forall_mem_vanishingOrderGE hn pos hδ hp Q_degree fun a ha ↦
    pullback_mem_vanishingOrderGE (value a ▸ pullback_mem_vanishingOrderGE (order a ha))
  simpa [Q, value, eval_pullback, valueAt, WittVector.map_id] using
    congr(eval K _ (fun _ ↦ x l) $zero)
end WittVanishing
end

-- New.Vojta.AuxiliaryPolynomial.Poles
section
open MvPolynomial WittVector JetCount Valuation Function
noncomputable section
namespace WittJet
variable {p : ℕ} [Fact p.Prime] {K ι : Type} [Field K] {m r M : ℕ} {a : ℤ}
  {e : ι → ℤ} {n : ι → ℕ} {d : ι →₀ ℕ} {i : ι} {F : JetRing K ι (m + 1)}
variable (p n) in
def scalePullback : JetRing K ι (m + 1) →ₐ[K] JetRing K (Option ι) (m + 1) :=
  pullback (p := p) _ fun l ↦ X none ^ n l * X (some l)
variable (p F e a) in
def IsClearedPullback (R : JetRing K (Option ι) (m + 1)) : Prop :=
  ∀ ⦃S : Type⦄ [CommRing S] [Algebra K S] [CharP S p] (u : (WittVector p S)ˣ)
    (w : ι → WittVector p S),
    ghostComponent m (u ^ a).val * eval K _ (fun l ↦ (u ^ e l).val * w l) F =
      eval K _ (Option.elim · u.val w) R
variable (p F e a) in
def HasPoleOrderLE : Prop := ∃ R, IsClearedPullback p a e F R
section Order
variable [Fintype ι] {D θ : ℕ}
def poleOrder (D θ M : ℕ) (e : ι → ℤ) : ℤ := D - ∑ j, min (θ * e j) (M * e j)
theorem poleOrder_mul_le_add_sum (le : θ ≤ M) {o : ι → ℝ} {y η : ℝ} (nonneg : 0 ≤ y)
    (rest : ∀ j, o j - e j * y ∈ Set.Icc 0 η) :
    poleOrder D θ M e * y ≤ D * y + ∑ j, (M * η - min (θ * o j) (M * o j)) := by
  have rounding (j) {d : ℕ} (hd : d ≤ M) : d * o j ≤ d * e j * y + M * η := by
    linarith [mul_le_mul (Nat.cast_le.2 hd) (rest j).2 (rest j).1 M.cast_nonneg]
  have each (j) : min (θ * o j) (M * o j) ≤ min (θ * e j : ℝ) (M * e j) * y + M * η := by
    grw [rounding j le, rounding j le_rfl, min_add_add_right, min_mul_of_nonneg _ _ nonneg]
  grw [each]
  simp [poleOrder, sub_mul, Finset.sum_mul]
theorem natAbs_poleOrder_le (le : θ ≤ M) (he : ∀ j, (e j).natAbs ≤ r) :
    (poleOrder D θ M e).natAbs ≤ D + r * (Fintype.card ι * M) := by
  have each (j) : (min (θ * e j) (M * e j)).natAbs ≤ M * r := by
    grw [← he j]
    obtain eq | eq := min_choice (θ * e j) (M * e j) <;>
      simp [eq, Int.natAbs_mul, Nat.mul_le_mul_right, le]
  grw [poleOrder, Int.natAbs_sub_le, Int.natAbs_sum_le, each, mul_comm r]
  simp [mul_assoc]
end Order
section Unit
variable {S : Type} [CommRing S] [Algebra K S] [CharP S p]
    {v : Valuation S NNReal} [v.IsTrivialOn K]
  {s : ℝ} {R : JetRing K (Option ι) (m + 1)} (clears : IsClearedPullback p a e F R)
  {z : Option ι → WittVector p S}
include clears
theorem IsClearedPullback.eval_mem_ball_iff {u : (WittVector p S)ˣ} (eq : u = z none) :
    eval K _ z R ∈ v.ball K s ↔ eval K _ (fun l ↦ (u ^ e l).val * z (some l)) F ∈
      v.ball K (s - a * Real.log (v (u.val.coeff 0)) * p ^ m) := by
  rw [← ghostComponent_zpow_mul_mem_ball_iff, clears u, eq]
  congr! with (_ | l)
theorem IsClearedPullback.mem_totalWeightLE [CharP K p] (he : ∀ l, (e l).natAbs ≤ r)
    (hF : F ∈ totalWeightLE p K _ (M * p ^ m)) {b : ℕ} (hb : a.natAbs + (r + 1) * M ≤ b) :
    R ∈ totalWeightLE p K _ (b * p ^ m) := by
  let A := JetRing K (Option ι) (m + 1)
  let V : Valuation A NNReal := weightValuation p K _ _
  let T := FractionRing (A ⧸ V.supp)
  obtain ⟨v, _, _, extends_eq⟩ := V.exists_extends_fractionRing p K
  obtain ⟨Z, eval_eq⟩ := exists_eval_eq (p := p) (IsScalarTower.toAlgHom K A T)
  have weight_eq (f) : v (eval K _ Z f) = V f := eval_eq ▸ extends_eq f
  suffices at_generic : eval K _ Z R ∈ v.ball K (b * p ^ m : ℕ) by
    rwa [← mem_ball_weightValuation_natCast, mem_ball, ← weight_eq]
  have coord_eq (o j) (hj : j < m + 1) : v ((Z o).coeff j) = Real.exp (p ^ j) := by
    rw [← eval_X (K := K) Z ⟨o, j, hj⟩, weight_eq]
    simp [V, A, wittDiscNorm, coordWeight]
  have size (o) : v.WittSizeLE K (m + 1) 1 (Z o) := fun j hj ↦ by simp [mem_ball, coord_eq o j hj]
  have log_eq : Real.log (v ((Z none).coeff 0)) = 1 := by simp [coord_eq]
  obtain ⟨u, u_eq⟩ : IsUnit (Z none) :=
    isUnit_of_coeff_zero_ne_zero _ fun zero ↦ by simp [zero] at log_eq
  rw [← u_eq] at log_eq
  let w (l) := Z (some l)
  have point (l) : v.WittSizeLE K (m + 1) (r + 1) ((u ^ e l).val * w l) := by
    have hu : v.WittSizeLE K (m + 1) 1 u.val := u_eq ▸ size none
    have le : (e l : ℝ) ≤ r := mod_cast Int.le_natAbs.trans (mod_cast he l)
    exact .mono ((hu.zpow (e l)).mul (size _)) (by simpa [log_eq])
  have value : eval K _ (fun l ↦ (u ^ e l).val * w l) F ∈ v.ball K ((r + 1) * M * p ^ m) :=
    ball_mono (le_of_eq (by push_cast [nsmul_eq_mul]; ring))
      (eval_mem_nsmul_of_mem_totalWeightLE ball_mono (by positivity) point hF)
  refine (clears.eval_mem_ball_iff u_eq).2 (ball_mono ?_ value)
  calc ((r + 1) * M * p ^ m : ℝ) ≤ (b - a) * p ^ m := by
        gcongr
        exact mod_cast by lia
    _ = _ := by simp [log_eq, sub_mul]
end Unit
theorem hasPoleOrderLE_zero : HasPoleOrderLE p 0 0 F :=
  ⟨pullback (p := p) _ (X <| some ·) F, fun _ _ _ _ _ _ ↦ by simp [eval_pullback]⟩
theorem HasPoleOrderLE.mono {a' : ℤ} (pole : HasPoleOrderLE p a e F) (le : a ≤ a') :
    HasPoleOrderLE p a' e F := by
  obtain ⟨R, clears⟩ := pole
  obtain ⟨j, rfl⟩ := Int.le.dest le
  refine ⟨X ⟨none, 0⟩ ^ (p ^ m * j) * R, fun S _ _ _ u w ↦ ?_⟩
  simp [← clears u, add_comm a, zpow_add, pow_mul, ← ghostComponent_eq_pow, mul_assoc]
theorem HasPoleOrderLE.sum {Γ : Type*} (s : Finset Γ) (G : Γ → JetRing K ι (m + 1))
    (pole : ∀ d ∈ s, HasPoleOrderLE p a e (G d)) : HasPoleOrderLE p a e (∑ d ∈ s, G d) := by
  choose! R clears using pole
  refine ⟨∑ d ∈ s, R d, fun S _ _ _ u w ↦ ?_⟩
  rw [map_sum, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun d hd ↦ clears d hd u w
variable (n i) in
def sliceExponent (l : ι) : ι →₀ ℕ := .single i (n l) + .erase i (.single l 1)
variable (p n i) in
def slicePullback : JetRing K ι (m + 1) →ₐ[K] JetRing K ι (m + 1) :=
  pullback (p := p) _ fun l ↦ monomial (sliceExponent n i l) 1
section Form
variable (hF : F.IsWeightedHomogeneous (coordWeight p _ (Finsupp.single · 1)) d)
include hF
theorem multidegree_of_mem_support_slicePullback {α} (hα : α ∈ (slicePullback p n i F).support) :
    multidegree p α = d.weight (sliceExponent n i) := by
  have weight_eq (γ) (hγ : γ ∈ F.support) :
      γ.weight (coordWeight p _ (sliceExponent n i)) = d.weight (sliceExponent n i) :=
    isWeightedHomogeneous_coordWeight hF _ (mem_support_iff.1 hγ)
  apply le_antisymm
  · refine pullback_mem_weightLE (fun l ↦ ?_) (mem_weightLE.2 fun γ hγ ↦ (weight_eq γ hγ).le) hα
    simp [weightLE, Finsupp.weight_apply]
  · refine pullback_mem_weightGE (fun l ↦ ?_) (mem_weightGE.2 fun γ hγ ↦ (weight_eq γ hγ).ge) hα
    simp [weightGE, Finsupp.weight_apply]
theorem eval_pow_mul_of_isWeightedHomogeneous {S : Type} [CommRing S] [Algebra K S] [CharP S p]
    (t : WittVector p S)
    (s : ι → ℕ) (z : ι → WittVector p S) : eval K _ (fun l ↦ t ^ (p ^ m * s l) * z l) F =
      ghostComponent m t ^ d.weight s * eval K _ z F := by
  let c := ghostComponent m t
  calc _ = eval K _ (fun l ↦ teichmuller p (c ^ s l) * z l) F := by
        refine (have eqStep1 := eval_eq_of_truncate_eq fun l ↦ ?_; congr(($eqStep1) F))
        simp only [pow_mul, map_mul, map_pow _ _ (s l), truncate_pow_prime_pow_eq_teichmuller]
        rfl
    _ = aeval (fun v ↦ c ^ coordWeight p _ s v * (z v.1).coeff v.2) F := by
        simp [-map_pow, eval, coeff_teichmuller_mul, coordWeight, ← pow_mul, mul_comm (s _)]
    _ = c ^ d.weight s * eval K _ z F :=
        (isWeightedHomogeneous_coordWeight hF s).aeval_weightedSMul ..
theorem hasPoleOrderLE_of_dvd (hn : ∀ l, (n l : ℤ) = p ^ m + e l) {k : ℕ}
    (dvd : X ⟨none, 0⟩ ^ (p ^ m * k) ∣ scalePullback p n F) :
    HasPoleOrderLE p (d.degree - k) e F := by
  obtain ⟨R, hR⟩ := dvd
  refine ⟨R, fun S _ _ _ u w ↦ ((u ^ (k : ℤ)).isUnit.map (ghostComponent m)).mul_left_cancel ?_⟩
  let ū (j : ℤ) := ghostComponent m (u ^ j).val
  let z : Option ι → WittVector p S := (Option.elim · u.val w)
  let y := eval K _ (fun l ↦ (u ^ e l).val * w l) F
  have power_eq (l) : u.val ^ n l = u.val ^ (p ^ m * 1) * (u ^ e l).val := by
    rw [mul_one, ← Units.val_pow_eq_pow_val, ← zpow_natCast, hn, zpow_add]
    norm_cast
  calc ū k * (ū (d.degree - k) * y)
    _ = ū d.degree * y := by
        rw [← mul_assoc, ← map_mul, ← Units.val_mul, ← zpow_add, add_sub_cancel]
    _ = eval K _ (fun l ↦ u.val ^ (p ^ m * 1) * ((u ^ e l).val * w l)) F := by
        rw [eval_pow_mul_of_isWeightedHomogeneous hF]
        simp [ū, y, Finsupp.degree_eq_weight_one]
    _ = eval K _ z (scalePullback p n F) := by
        simp [-mul_one, scalePullback, eval_pullback, z, power_eq, mul_assoc]
    _ = ū k * eval K _ z R := by simp [hR, ū, z, pow_mul, ← ghostComponent_eq_pow]
variable [Fintype ι] [CharP K p] [DecidableEq ι]
theorem exists_eval_slicePullback_eq (not_dvd : ¬ p ∣ n i) :
    ∃ (z : ι → WittVector p _) (g : ℕ), X ⟨none, 0⟩ ∣ (z i).coeff 0 ∧
      eval K _ z (slicePullback p n i F) = X ⟨some i, 0⟩ ^ g * scalePullback p n F := by
  have hp : p.Prime := Fact.out
  obtain ⟨f, t, inverse⟩ : ∃ f t, f * n i = t * p ^ m + 1 := by
    obtain ⟨f, -, hf⟩ := Nat.exists_mul_mod_eq_one_of_coprime
      (hp.coprime_pow_of_not_dvd (m := m + 1) not_dvd) (Nat.one_lt_pow m.succ_ne_zero hp.one_lt)
    exact ⟨f, p * (n i * f / p ^ (m + 1)), by grind [Nat.div_add_mod]⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, p ^ m = q + 1 := Nat.exists_eq_add_one.2 (NeZero.pos _)
  let ξ : Option ι → _ := genericWittPoint p K (m + 1)
  let u := ξ none
  let w := ξ ∘ some
  let z := update (fun l ↦ w l * w i ^ (f * n l * q)) i (u * w i ^ f)
  let s := update (fun l ↦ f * n l) i t
  have point_eq (l) : (sliceExponent n i l).prod (z · ^ ·) =
      w i ^ (p ^ m * s l) * (u ^ n l * w l) := by
    obtain rfl | ne := eq_or_ne l i
    ·
      simp [sliceExponent, z, s, mul_pow, ← pow_mul, inverse]
      ring
    ·
      simp [sliceExponent, Finsupp.prod_add_index', pow_add, z, s, ne, ne.symm, hq]
      ring
  refine ⟨z, p ^ m * d.weight s, by simp [z, mul_coeff_zero, u, ξ, genericWittPoint], ?_⟩
  calc _ = eval K _ (fun l ↦ w i ^ (p ^ m * s l) * (u ^ n l * w l)) F := by
        simp [slicePullback, eval_pullback, ← point_eq]
    _ = ghostComponent m (w i) ^ d.weight s * scalePullback p n F := by
        simp [eval_pow_mul_of_isWeightedHomogeneous hF, u, w, ξ, scalePullback, pullback]
    _ = _ := by simp [w, ξ, ghostComponent_eq_pow, genericWittPoint, pow_mul]
theorem X_pow_dvd_scalePullback (not_dvd : ¬ p ∣ n i) {N : ℕ}
    (high : ∀ α ∈ (slicePullback p n i F).support, N ≤ α ⟨i, 0⟩) :
    X ⟨none, 0⟩ ^ N ∣ scalePullback p n F := by
  have dvd : X ⟨i, 0⟩ ^ N ∣ slicePullback p n i F := by
    rw [(slicePullback p n i F).as_sum]
    exact Finset.dvd_sum fun α hα ↦ by simp [X_pow_eq_monomial, monomial_dvd_monomial, high α hα]
  obtain ⟨z, g, head_dvd, value_eq⟩ := exists_eval_slicePullback_eq hF not_dvd
  have dvd_mul : (z i).coeff 0 ^ N ∣ X ⟨some i, 0⟩ ^ g * scalePullback p n F := by
    simpa [value_eq] using map_dvd (eval K _ z) dvd
  refine prime_X.pow_dvd_of_dvd_mul_left N (fun dvd_pow ↦ ?_)
    ((pow_dvd_pow_of_dvd head_dvd N).trans dvd_mul)
  simpa using prime_X.dvd_of_dvd_pow dvd_pow
theorem hasPoleOrderLE_of_slicePullback (hm : m ≠ 0) (he : ∀ l, (e l).natAbs < p) (ne : e i ≠ 0)
    (hn : ∀ l, (n l : ℤ) = p ^ m + e l)
    (low : ∀ α ∈ (slicePullback p n i F).support,
      multidegree p α i ≤ α ⟨i, 0⟩ + (a * p ^ m + d.weight e)) :
    HasPoleOrderLE p a e F := by
  have high (α) (hα : α ∈ (slicePullback p n i F).support) : p ^ m * (d.degree - a) ≤ α ⟨i, 0⟩ := by
    have weight_eq : multidegree p α i = p ^ m * d.degree + d.weight e := by
      simp [multidegree_of_mem_support_slicePullback hF hα, Finsupp.weight_eq_sum, hn, add_mul,
        Finsupp.degree_eq_sum, sliceExponent, Finset.sum_add_distrib, Finset.mul_sum,
        mul_comm (d _ : ℤ)]
    linarith [low α hα]
  have not_dvd : ¬ p ∣ n i := by
    rw [← Int.natCast_dvd_natCast, hn, dvd_add_right (dvd_pow_self _ hm)]
    exact fun dvd ↦ ne (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd (he i))
  refine (hasPoleOrderLE_of_dvd hF hn (k := (d.degree - a).toNat)
    (X_pow_dvd_scalePullback hF not_dvd fun α hα ↦ ?_)).mono (by omega)
  zify
  simpa [mul_max_of_nonneg] using high α hα
end Form
variable [Fintype ι] [DecidableEq ι]
theorem costLE_higherWeight_le (hm : m ≠ 0) {β : ℝ} (hβ : 0 < β) (c : ℤ) :
    CostLE (levelWeight p _) β (fun F : JetRing K ι (m + 1) ↦
      ∀ α ∈ F.support, multidegree p α = d → multidegree p α i ≤ α ⟨i, 0⟩ + c)
      (tailBound m β c) := by
  let Bad (l : ι) (h total : ℕ) := total = d l ∧ (l = i → h + c < total)
  let forbidden :=
    {α : WittIndex ι (m + 1) →₀ ℕ | ∀ l, Bad l (α ⟨l, 0⟩) (multidegree p α l)}
  have mem_iff (α) : α ∈ forbidden ↔ multidegree p α = d ∧ α ⟨i, 0⟩ + c < multidegree p α i := by
    simp [forbidden, Bad, forall_and, Finsupp.ext_iff]
  refine (costLE_notMem forbidden).mono (by simp [mem_iff]) ?_
  have count (l) (g : ℕ) :
      ({h | Bad l h (h + g)}.encard : ENNReal) ≤ if l = i → c ≤ g then 1 else 0 := by
    split_ifs
    · exact mod_cast Set.encard_le_one_iff.2 (by grind)
    · simp [show ∀ h, ¬ Bad l h (h + g) by grind]
  calc expectedCard (levelWeight p _) β forbidden
    _ ≤ ∏ l, gibbsMean p m β fun g ↦ if l = i → c ≤ g then 1 else 0 := by
        grw [expectedCard_forall Bad]
        exact Finset.prod_le_prod fun l _ ↦ gibbsMean_mono (count l)
    _ = gibbsMean p m β fun g ↦ if c ≤ g then 1 else 0 :=
        (Fintype.prod_eq_single i (by simp +contextual [gibbsMean_const hβ])).trans (by simp)
    _ ≤ _ := gibbsMean_tail_le_tailBound hβ (by omega) c
theorem costLE_hasPoleOrderLE [CharP K p] (hm : m ≠ 0) (he : ∀ l, (e l).natAbs < p) (ne : e ≠ 0)
    {β : ℝ} (hβ : 0 < β) :
    CostLE (levelWeight p _) β (fun F : JetRing K ι (m + 1) ↦
      F.IsWeightedHomogeneous (coordWeight p _ (Finsupp.single · 1)) d → HasPoleOrderLE p a e F)
      (tailBound m β (a * p ^ m + d.weight e : ℤ)) := by
  obtain ⟨i, ne⟩ : ∃ i, e i ≠ 0 := ne_iff.1 ne
  let n (l) := (p ^ m + e l).toNat
  have level (s) {F : JetRing K ι (m + 1)} (hF : F ∈ weightLE K (levelWeight p _) s) :
      slicePullback p n i F ∈ weightLE K (levelWeight p _) s :=
    pullback_mem_weightLE_levelWeight _ hF
  refine ((costLE_higherWeight_le (i := i) (d := d.weight (sliceExponent n i)) hm hβ _).comp
    (Φ := (slicePullback p n i).toLinearMap) level).mono
    (fun F low form ↦ ?_) le_rfl
  exact hasPoleOrderLE_of_slicePullback form hm he ne (n := n) (by grind [Nat.le_self_pow hm p])
    fun α hα ↦ low α hα (multidegree_of_mem_support_slicePullback form hα)
end WittJet
end
end

-- New.Vojta.AuxiliaryPolynomial.Main
section
open MvPolynomial WittJet JetCount Fintype Real
open ENNReal (ofReal)
open scoped ENNReal
noncomputable section
variable {p m l n B i D θ M : ℕ} {K ι σ : Type} [Field K] [Fintype ι]
namespace WittJet
variable [Fact p.Prime]
variable (p M) in
structure IsAuxiliary (a : (ι → ℤ) → ℤ) (F : JetRing K ι (m + 1)) : Prop where
  degree_le : ∀ α ∈ F.support, ∀ j, multidegree p α j ≤ M * p ^ m
  pole : ∀ e, (∀ j, (e j).natAbs < p) → HasPoleOrderLE p (a e) e F
end WittJet
variable (hm : m = 2 ^ l) (hB : 0 < B) (margin : B ≤ 2 * i)
include hB
namespace JetCount
theorem exp_mul_eq (n : ℕ) : exp ((log 2 / B) * (n * B : ℕ)) = 2 ^ n := by
  rw [← exp_log (x := 2 ^ n) (by positivity), log_pow, Nat.cast_mul]
  field_simp
theorem meanDeficit_le_pow_mul [Fact p.Prime] {c t k : ℕ} {ρ : ℝ} (hc : c + 2 * p ^ m ≤ t * B)
    (hk : 0 < k) (hρ : k * 2 ^ t ≤ ρ * m) : (meanDeficit p m (log 2 / B)) c ≤ ofReal (17 / 32 * (ρ ^ k * B)) := by
  have ρ_pos : 0 < ρ := pos_of_mul_pos_left (hρ.trans_lt' (by positivity)) m.cast_nonneg
  have exp_le : exp ((log 2 / B) * (c + 2 * p ^ m)) ≤ 2 ^ t := by grw [← exp_mul_eq hB, ← hc]; norm_cast
  have ratio_le : k / (m + k) * 2 ^ t ≤ ρ := by
    grw [div_mul_eq_mul_div, hρ, div_le_iff₀ (by positivity), ← k.cast_nonneg, add_zero]
  have le_mul : 32 / 17 ≤ exp 1 * k * log 2 := by
    grw [← exp_one_gt_d9, ← log_two_gt_d9, ← Nat.one_le_cast.2 hk]
    norm_num
  grw [meanDeficit_le (by positivity) (Fact.out : p.Prime).two_le hk, exp_le, ratio_le,
    ← mul_div_assoc, ← le_mul]
  exact le_of_eq (congrArg _ (by field))
include hm in
theorem tailBound_le_one_div_two_pow {c : ℕ} (hc : (l + n) * B ≤ c) :
    tailBound m (log 2 / B) c ≤ 1 / 2 ^ n := by
  have real_eq : m * (exp ((log 2 / B) * ((l + n) * B : ℕ)))⁻¹ = 1 / 2 ^ n := by
    rw [exp_mul_eq hB, hm]
    push_cast
    field
  grw [tailBound, neg_mul, exp_neg, ← hc, real_eq]
  simp [ENNReal.ofReal_inv_of_pos]
include hm in
theorem meanDeficit_add_le [Fact p.Prime] {c c' y : ℕ} (hc : (l + n) * B ≤ c)
    (le : c + 2 ^ n * y ≤ c') : (meanDeficit p m (log 2 / B)) c + ((2 ^ n - 1) * y : ℕ) ≤ (meanDeficit p m (log 2 / B)) c' := by
  have hβ : 0 < (log 2 / B) := by positivity
  let large (g : ℕ) : ℝ≥0∞ := if c ≤ g then 1 else 0
  have tail : gibbsMean p m (log 2 / B) large ≤ 1 / 2 ^ n := by
    grw [← tailBound_le_one_div_two_pow hm hB hc]
    simpa using gibbsMean_tail_le_tailBound (p := p) (m := m) hβ (by simp [hm]) c
  set x := (2 ^ n - 1) * y
  have add_eq : x + y = y * 2 ^ n := by grind [Nat.sub_add_cancel n.one_le_two_pow]
  have pointwise (g : ℕ) : (c - g : ℕ) + (x + y) ≤ (c' - g : ℕ) + y * 2 ^ n * large g := by
    unfold large
    exact mod_cast by grind
  refine ENNReal.le_of_add_le_add_right (a := y) (by simp) ?_
  calc (meanDeficit p m (log 2 / B)) c + x + y = gibbsMean p m (log 2 / B) fun g ↦ (c - g : ℕ) + (x + y) := by
        rw [gibbsMean_add, gibbsMean_const hβ, meanDeficit, add_assoc]
    _ ≤ (meanDeficit p m (log 2 / B)) c' + y * 2 ^ n * gibbsMean p m (log 2 / B) large := by
        refine (gibbsMean_mono pointwise).trans_eq ?_
        simp only [gibbsMean_add, gibbsMean_const_mul, meanDeficit]
    _ ≤ (meanDeficit p m (log 2 / B)) c' + y := by grw [tail, mul_assoc, ENNReal.mul_div_le, mul_one]
omit hB in
theorem tsum_exp_neg_mul_le {A : Type} {δ : A → ℤ} (injective : δ.Injective) (lt : ∀ a, i < δ a)
    {t : ℝ} (ht : 0 < t) : ∑' a, ofReal (exp (-t * δ a)) ≤ ofReal (exp (-t * i) / t) := by
  choose s δ_eq using fun a ↦ Int.lt.dest (lt a)
  have s_injective : s.Injective := fun _ _ _ ↦ injective (by grind)
  let z := exp (-t)
  have z_le : z * (t + 1) ≤ 1 := by grw [add_one_le_exp, ← exp_add, neg_add_cancel, exp_zero]
  have z_lt : z < 1 := by simpa [z]
  calc _ ≤ ∑' s : ℕ, ofReal (exp (-t * i) * z * z ^ s) := by
        grw [← tsum_comp_le_tsum_of_injective s_injective]
        simp [z, ← δ_eq, ← exp_nat_mul, ← exp_add, mul_add, mul_comm t, add_assoc, add_comm (-t)]
    _ = ofReal (exp (-t * i) * z * (1 - z)⁻¹) :=
        ((hasSum_geometric_of_lt_one (exp_nonneg _) z_lt).mul_left _).tsum_ofReal_eq
          fun _ ↦ by positivity
    _ ≤ _ := by
        gcongr
        field_simp [sub_pos.2 z_lt]
        linarith
variable (B) in
def poleFactor (a : ℝ≥0∞) (e : ℤ) : ℝ≥0∞ :=
  if e = 0 then a else ofReal ((3 / 4) ^ e.natAbs / e.natAbs / (log 2 / B))
include margin in
theorem tsum_exp_neg_excess_le (c c' : ℕ) (e : ℤ) :
    ∑' d : Set.Ioo (c + i) (c' - i), ofReal (exp (-(log 2 / B) * (d * e - min (c * e) (c' * e) : ℤ))) ≤
      poleFactor B c' e := by
  obtain rfl | ne := eq_or_ne e 0
  ·
    simpa [poleFactor, -ENNReal.natCast_sub] using by omega
  obtain ⟨δ, injective, lt, le_excess⟩ : ∃ δ : Set.Ioo (c + i) (c' - i) → ℤ, δ.Injective ∧
      (∀ d, i < δ d) ∧ ∀ d, |e| * δ d ≤ d * e - min (c * e) (c' * e) := by
    obtain negative | positive := ne.lt_or_gt
    · exact ⟨(c' - ·), fun _ _ ↦ by grind, by grind, fun d ↦ by
        grw [abs_of_neg negative, min_le_right]
        lia⟩
    · exact ⟨(· - c), fun _ _ ↦ by grind, by grind, fun d ↦ by
        grw [abs_of_pos positive, min_le_left]
        lia⟩
  have le_three_quarters : exp (-(log 2 / B) * i) ≤ 3 / 4 := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_
    calc exp (-(log 2 / B) * i) ^ 2 = exp (-((log 2 / B) * (2 * i : ℕ))) := by
          rw [← exp_nat_mul]
          push_cast
          ring_nf
      _ ≤ exp (-((log 2 / B) * B)) := by gcongr
      _ ≤ _ := by norm_num [hB.ne', exp_neg, exp_log]
  let t := (log 2 / B) * e.natAbs
  calc _ ≤ ∑' d, ofReal (exp (-t * δ d)) := by
        simp only [neg_mul]
        grw [← le_excess]
        simp [t, mul_assoc]
    _ ≤ ofReal (exp (-t * i) / t) := tsum_exp_neg_mul_le injective lt (by positivity)
    _ ≤ _ := by
        grw [poleFactor, ite_eq_right ne, ← le_three_quarters]
        simp [t, ← exp_nat_mul, div_div, mul_comm, mul_left_comm]
theorem tsum_poleFactor (a : ℝ≥0∞) : ∑' e, poleFactor B a e = 4 * B + a := by
  let term (k : ℕ) := ofReal ((3 / 4) ^ (k + 1) / (k + 1) / (log 2 / B))
  have half : ∑' k, term k = 2 * B :=
    calc _ = ofReal (-log (1 - 3 / 4) / (log 2 / B)) :=
          ((hasSum_pow_div_log_of_abs_lt_one (by norm_num [abs_lt])).div_const _).tsum_ofReal_eq
            fun _ ↦ by positivity
      _ = ofReal (2 * B) := by
          rw [show (1 - 3 / 4 : ℝ) = (2 ^ 2)⁻¹ by norm_num, log_inv, log_pow]
          exact congrArg _ (by field)
      _ = _ := by simp
  calc _ = ∑' k, term k + a + ∑' k, term k := by
        simp only [term, ← Nat.cast_succ]
        exact tsum_of_add_one_of_neg_add_one CompleteLattice.summable CompleteLattice.summable
    _ = _ := by
        rw [half]
        ring
variable [DecidableEq ι]
omit hB in
theorem prod_ite_eq_mul_pow (j : ι) (a c : ℝ≥0∞) :
    ∏ k, (if k = j then a else c) = a * c ^ ((card ι) - 1) := by
  simp [Finset.prod_ite, Finset.filter_eq', Finset.filter_ne']
theorem tsum_prod_poleFactor_le {S : Set (ι → ℤ)} {j : ι} (ne : ∀ e ∈ S, e j ≠ 0) (a : ℝ≥0∞) :
    ∑' e : S, ∏ k, poleFactor B a (e.1 k) ≤ 4 * B * (4 * B + a) ^ ((card ι) - 1) := by
  let factor (k) := poleFactor B (if k = j then 0 else a)
  calc _ = ∑' e : S, ∏ k, factor k (e.1 k) := by
        congr! 3 with e k
        grind [poleFactor]
    _ ≤ ∑' e : ι → ℤ, ∏ k, factor k (e k) :=
        tsum_comp_le_tsum_of_injective Subtype.val_injective fun e : ι → ℤ ↦ ∏ k, factor k (e k)
    _ = _ := by
        simp [ENNReal.tsum_pi_prod, factor, tsum_poleFactor hB, add_ite, prod_ite_eq_mul_pow]
end JetCount
namespace WittJet
variable [Fact p.Prime] [CharP K p] [DecidableEq ι]
omit [CharP K p] in
theorem costLE_le_multidegree (c c' : ℕ) (j : ι) :
    CostLE (levelWeight p _) (log 2 / B) (fun F : JetRing K ι (m + 1) ↦
      ∀ α ∈ F.support, (∀ k, multidegree p α k < c') → c ≤ multidegree p α j)
      ((meanDeficit p m (log 2 / B)) c * c' ^ ((card ι) - 1)) := by
  refine (costLE_notMem {α | ∀ k, multidegree p α k < if k = j then c else c'}).mono
    (fun F allowed α hα upper ↦ not_lt.1 fun lt ↦ allowed α hα fun k ↦ by grind) ?_
  rw [expectedCard_multidegree_lt, ← prod_ite_eq_mul_pow j]
  gcongr with k
  split_ifs
  exacts [le_rfl, meanDeficit_le_self (by positivity) _]
variable (m_ne : m ≠ 0)
include m_ne
section Centre
include margin
theorem costLE_hasPoleOrderLE_poleOrder {e : ι → ℤ} (he : ∀ k, (e k).natAbs < p) (ne : e ≠ 0) :
    CostLE (levelWeight p _) (log 2 / B) (fun F : JetRing K ι (m + 1) ↦
      (∀ α ∈ F.support, ∀ k, multidegree p α k ∈ Set.Ioo (θ * p ^ m + i) (M * p ^ m - i)) →
        HasPoleOrderLE p (poleOrder D θ M e) e F)
      (tailBound m (log 2 / B) (D * p ^ m : ℕ) * ∏ k, poleFactor B (M * p ^ m : ℕ) (e k)) := by
  set W := Set.Ioo (θ * p ^ m + i) (M * p ^ m - i)
  set τ := tailBound m (log 2 / B) (D * p ^ m : ℕ)
  let degree (d : ι → W) : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm (d ·)
  let excess (k) (d : W) := d * e k - min ((θ * p ^ m : ℕ) * e k) ((M * p ^ m : ℕ) * e k)
  let factor (k) (d : W) := ofReal (exp (-(log 2 / B) * excess k d))
  have weight_eq (d : ι → W) : poleOrder D θ M e * p ^ m + (degree d).weight e =
      (D * p ^ m : ℕ) + ∑ k, excess k (d k) := by
    simp [degree, excess, poleOrder, Finsupp.weight_eq_sum, sub_mul, Finset.sum_mul,
      min_mul_of_nonneg, mul_right_comm]
    ring
  have each (d : ι → W) : CostLE (levelWeight p _) (log 2 / B) (fun F : JetRing K ι (m + 1) ↦
      F.IsWeightedHomogeneous (coordWeight p _ (Finsupp.single · 1)) (degree d) →
        HasPoleOrderLE p (poleOrder D θ M e) e F)
      (τ * ∏ k, factor k (d k)) := by
    refine (costLE_hasPoleOrderLE m_ne he ne (by positivity)).mono (fun _ ↦ id) (le_of_eq ?_)
    calc tailBound m (log 2 / B) (poleOrder D θ M e * p ^ m + (degree d).weight e : ℤ)
      _ = ofReal (m * exp (-(log 2 / B) * (D * p ^ m : ℕ)) * ∏ k, exp (-(log 2 / B) * excess k (d k))) := by
          simp only [tailBound, weight_eq, Int.cast_add, Int.cast_sum, Int.cast_natCast, mul_add,
            Finset.mul_sum, exp_add, exp_sum, mul_assoc]
      _ = τ * ∏ k, factor k (d k) := by
          rw [ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ exp_nonneg _]
          rfl
  have total : ∑' d : ι → W, τ * ∏ k, factor k (d k) ≤
      τ * ∏ k, poleFactor B (M * p ^ m : ℕ) (e k) :=
    calc _ = τ * ∏ k, ∑' d : W, factor k d := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_pi_prod]
      _ ≤ _ := by
          gcongr with k
          exact tsum_exp_neg_excess_le hB margin _ _ (e k)
  refine (CostLE.of_isWeightedHomogeneous degree .sum each).mono
    (fun F pole mem ↦ pole fun α hα ↦ ?_) total
  exact ⟨fun k ↦ ⟨multidegree p α k, mem α hα k⟩, by simp [degree, multidegree]⟩
theorem costLE_isAuxiliary :
    CostLE (levelWeight p _) (log 2 / B) (fun F : JetRing K ι (m + 1) ↦
      (∀ α ∈ F.support, ∀ j, multidegree p α j + i < M * p ^ m) →
        IsAuxiliary p M (poleOrder D θ M) F)
      ((card ι) * (((meanDeficit p m (log 2 / B)) (θ * p ^ m + i + 1) + 4 * B * tailBound m (log 2 / B) (D * p ^ m : ℕ)) *
        (4 * B + M * p ^ m) ^ ((card ι) - 1))) := by
  set τ := tailBound m (log 2 / B) (D * p ^ m : ℕ)
  set low := (meanDeficit p m (log 2 / B)) (θ * p ^ m + i + 1)
  set C : ℝ≥0∞ := (4 * B + M * p ^ m) ^ ((card ι) - 1)
  let S (j) := {e : ι → ℤ | (∀ k, (e k).natAbs < p) ∧ e j ≠ 0}
  let W := Set.Ioo (θ * p ^ m + i) (M * p ^ m - i)
  let High (j) (F : JetRing K ι (m + 1)) := ∀ α ∈ F.support,
    (∀ k, multidegree p α k < 4 * B + M * p ^ m) → θ * p ^ m + i < multidegree p α j
  let Poles (j) (F : JetRing K ι (m + 1)) := ∀ e : S j,
    (∀ α ∈ F.support, ∀ k, multidegree p α k ∈ W) → HasPoleOrderLE p (poleOrder D θ M e.1) e.1 F
  have high_cost (j) : CostLE (levelWeight p _) (log 2 / B) (High j) (low * C) :=
    (costLE_le_multidegree hB _ _ j).mono (fun _ ↦ id) (by simp [low, C])
  have pole_cost (j) : CostLE (levelWeight p _) (log 2 / B) (Poles j) (τ * (4 * B * C)) := by
    refine (CostLE.allIndices fun e : S j ↦ costLE_hasPoleOrderLE_poleOrder hB margin m_ne e.2.1
      (Function.ne_iff.2 ⟨j, e.2.2⟩)).mono (fun _ ↦ id) ?_
    calc ∑' e : S j, τ * ∏ k, poleFactor B (M * p ^ m : ℕ) (e.1 k)
      _ = τ * ∑' e : S j, ∏ k, poleFactor B (M * p ^ m) (e.1 k) := by simp [ENNReal.tsum_mul_left]
      _ ≤ _ := by grw [tsum_prod_poleFactor_le hB (j := j) fun _ ↦ And.right]
  have cost : CostLE (levelWeight p _) (log 2 / B) (fun F ↦ ∀ j, High j F ∧ Poles j F)
      ((card ι) * (low * C + τ * (4 * B * C))) := by
    simpa [mul_add] using CostLE.allIndices fun j ↦ (high_cost j).and (pole_cost j)
  refine cost.mono (fun F conditions upper ↦ ?_) (le_of_eq (by ring))
  obtain ⟨high, poles⟩ := forall_and.1 conditions
  have mem (α) (hα : α ∈ F.support) (k) : multidegree p α k ∈ W :=
    ⟨high k α hα fun l ↦ by grind [upper α hα l], Nat.lt_sub_of_add_lt (upper α hα k)⟩
  refine { degree_le α hα j := (le_self_add.trans_lt (upper α hα j)).le, pole e he := ?_ }
  obtain rfl | ne := eq_or_ne e 0
  · exact hasPoleOrderLE_zero.mono (by simp [poleOrder])
  · obtain ⟨j, ne⟩ : ∃ j, e j ≠ 0 := Function.ne_iff.1 ne
    exact poles j ⟨e, he, ne⟩ mem
end Centre
theorem exists_isAuxiliary (margin : B ≤ 2 * (i * p ^ m))
    {ψ : σ → ι → MvPolynomial ι (WittVector p K)} {D M : σ → ℕ} {c : ℕ}
    (degree_lt : ∀ s j, c * ∑ k, (ψ s k).degreeOf j + i < M s)
    (few : ∑' s, (card ι) * (((meanDeficit p m (log 2 / B)) ((θ + i) * p ^ m + 1) + 4 * B * tailBound m (log 2 / B) (D s * p ^ m : ℕ)) *
      (4 * B + M s * p ^ m) ^ ((card ι) - 1)) < (meanDeficit p m (log 2 / B)) (c * p ^ m) ^ (card ι)) :
    ∃ Q : JetRing K ι (m + 1), Q ≠ 0 ∧
      ∀ s, IsAuxiliary p (M s) (poleOrder (D s) θ (M s)) (pullback (m + 1) (ψ s) Q) := by
  have cost := CostLE.allIndices fun s ↦
    (costLE_isAuxiliary (D := D s) (θ := θ) (M := M s) hB margin m_ne).comp
      (Φ := (pullback _ (ψ s)).toLinearMap) fun _ _ ↦ pullback_mem_weightLE_levelWeight _
  have unknowns : expectedCard (levelWeight p (m + 1)) (log 2 / B)
      {α | ∀ j : ι, multidegree p α j < c * p ^ m} = (meanDeficit p m (log 2 / B)) (c * p ^ m) ^ (card ι) := by
    rw [expectedCard_multidegree_lt, Finset.prod_const, Finset.card_univ]
  obtain ⟨Q, mem, ne_zero, poles⟩ :=
    cost.exists_ne_zero_of_lt_expectedCard (by positivity) (by rwa [unknowns, ← add_mul])
  have low (α) (hα : α ∈ Q.support) (j) : multidegree p α j ≤ c * p ^ m := (mem hα j).le
  refine ⟨Q, ne_zero, fun s ↦ poles s fun α hα j ↦ ?_⟩
  calc multidegree p α j + i * p ^ m
    _ ≤ (c * ∑ k, (ψ s k).degreeOf j + i) * p ^ m := by
        grw [multidegree_pullback_le low hα, add_mul, mul_right_comm]
    _ < _ := Nat.mul_lt_mul_of_pos_right (degree_lt s j) (NeZero.pos _)
end WittJet
end
end

-- New.Vojta.TangentVectors.Jet.Taylor
section
open MvPolynomial WittJet WittVector Matrix Valuation Finset Real
namespace LogTangent
variable {p : ℕ} [Fact p.Prime] {K S ι : Type} [Field K] [Fintype ι] [DecidableEq ι] {m e t : ℕ}
  {c r : ℝ} (hc : 0 ≤ c) {Q : JetRing K ι (m + 1)}
  (hQ : ∀ α ∈ Q.support, ∀ l, multidegree p α l ≤ e)
  [CommRing S] [Algebra K S] {v : Valuation S NNReal} [v.IsTrivialOn K]
  {x : ι → WittVector p S} {G : Matrix ι ι (WittVector p S)} {ρ : ι → ℝ}
variable (v x G ρ) in
abbrev HasSmallLightTerms (e t : ℕ) (r : ℝ) (Q : JetRing K ι (m + 1)) : Prop :=
  v.HasSmallTerms K p (fun a ↦ (1, ρ a)) (.Iio t ×ˢ .Iic (e • ∑ a, ρ a)) r (frameExpansion x G Q)
omit [DecidableEq ι] in
theorem hasSmallLightTerms_iff : HasSmallLightTerms v x G ρ e t r Q ↔
    ∀ I, monomialWeight p I < t → I.weight (coordWeight p _ ρ) ≤ e • ∑ a, ρ a →
      (frameExpansion x G Q).coeff I ∈ v.ball K r := by
  simp [HasSmallTerms, coordWeight_prod, monomialWeight, Pi.one_def]
omit [Fintype ι] in
include hc in
theorem wittSizeLE_one_apply (i j : ι) :
    v.WittSizeLE K (m + 1) c ((1 : Matrix ι ι (WittVector p S)) i j) :=
  iteInduction (fun _ ↦ .mono .one hc) fun _ ↦ .zero
section Field
variable {S : Type} [Field S] [Algebra K S] [CharP S p] {v : Valuation S NNReal} [v.IsTrivialOn K]
  {x : ι → WittVector p S} {G G' : Matrix ι ι (WittVector p S)}
  (hG : ∀ i j, v.WittSizeLE K (m + 1) c (G i j))
  (hG' : ∀ i j, v.WittSizeLE K (m + 1) c (G' i j))
include hG
omit [Fact p.Prime] [Fintype ι] [CharP S p] in
include hG' in
theorem wittSizeLE_updateCol (a b i j : ι) :
    v.WittSizeLE K (m + 1) c (G.updateCol a (G'.col b) i j) :=
  updateCol_apply (M := G) ▸ iteInduction (fun _ ↦ hG' i b) fun _ ↦ hG i j
omit [CharP S p] in
theorem wittSizeLE_det : v.WittSizeLE K (m + 1) ((Fintype.card ι) * c) G.det := by
  simpa using! det_mem_graded_sum_add_sum (isobaricBelow p (m + 1) (v.ball K))
    (r := fun _ ↦ c) (c := 0) (by simpa using! hG)
omit [CharP S p] in
theorem exists_le_det_updateCol (a : ι) :
    ∃ l : ι, v (G.det.coeff 0) ≤ exp c * v ((G.updateCol a (col 1 l)).det.coeff 0) := by
  have laplace : ∑ l, G l a * (G.updateCol a (col 1 l)).det = G.det := by
    simp [G.det_eq_sum_mul_adjugate_col a, ← cramer_apply, cramer_eq_adjugate_mulVec,
      ← col_mul_eq_mulVec_col]
  obtain ⟨l, -, largest⟩ := IsNonarchimedean.finset_image_add_of_nonempty
    (fun l ↦ G l a * (G.updateCol a (col 1 l)).det) (v.comap constantCoeff).map_add ⟨a, mem_univ a⟩
  simp only [laplace, map_mul, Valuation.comap_apply, constantCoeff_apply] at largest
  have entry_le : v ((G l a).coeff 0) ≤ exp c := (hG l a).coeff_zero_mem m.succ_pos
  exact ⟨l, by grw [largest, NNReal.coe_mul, entry_le]⟩
include hc hQ
include hG' in
theorem hasSmallLightTerms_of_exchange
    (large : exp (-(((Fintype.card ι) + 1) * c)) ≤ v (G.det.coeff 0))
    (kept : ∀ a b, ρ a < ρ b → G'.col a = G.col a)
    (small : HasSmallLightTerms v x G ρ e t r Q) :
    HasSmallLightTerms v x G' ρ e t (r + ((Fintype.card ι) * e : ℕ) * ((m + 1) * ((2 * (Fintype.card ι) + 1) * c) : ℝ)) Q := by
  have pos : (0 : ℝ) < v (G.det.coeff 0) := (exp_pos _).trans_le large
  have unit : IsUnit G.det := isUnit_of_coeff_zero_ne_zero _ fun zero ↦ by simp [zero] at pos
  let ξ := G⁻¹ * G'
  have size (a b) : v.WittSizeLE K (m + 1) ((m + 1) * ((2 * (Fintype.card ι) + 1) * c) : ℝ) (ξ a b) := by
    have cramer : G.det ^ 1 * ξ a b = (G.updateCol a (G'.col b)).det := by
      simp [ξ, ← cramer_apply, ← det_smul_inv_mulVec_eq_cramer _ _ unit, ← col_mul_eq_mulVec_col]
    have numerator := wittSizeLE_det (wittSizeLE_updateCol hG hG' a b)
    rw [← cramer] at numerator
    refine ((wittSizeLE_det hG).of_pow_mul le_rfl (mod_cast pos.ne') numerator).mono ?_
    grw [← (le_log_iff_exp_le pos).2 large]
    exact le_of_eq (by push_cast; ring)
  have lighter (b a) (ne : ξ b a ≠ 0) : ρ b ≤ ρ a := by
    by_contra! lt
    have column : ξ.col a = col 1 a := by
      rw [col_mul_eq_mulVec_col, kept a b lt, ← col_mul_eq_mulVec_col, nonsing_inv_mul _ unit]
    exact ne ((congrFun column b).trans (one_apply_ne (ne_of_apply_ne ρ lt.ne')))
  have expand : frameExpansion x G' Q = frameExpansion 0 ξ (frameExpansion x G Q) := by
    simp [ξ, frameExpansion_frameExpansion, WittVector.map_id, unit]
  rw [HasSmallLightTerms, expand]
  exact hasSmallTerms_frameExpansion small (.prod (.Iio _) (.Iic _))
    (frameExpansion_mem_totalWeightLE (mem_totalWeightLE_of_multidegree_le hQ)) (by positivity)
    (fun _ ↦ .zero) size (by simp) (by simpa)
omit [CharP S p] hG hc in
theorem HasSmallLightTerms.of_add_single {a l : ι} {w : ℝ} (hw : 0 ≤ w)
    (small : HasSmallLightTerms v x (G.updateCol a (col 1 l)) (ρ + Pi.single a w) e t r Q) :
    HasSmallLightTerms v x (G.updateCol a (col 1 l)) ρ e t r Q := by
  let ω (i : ι) : ι → ℕ × ℝ := Pi.single i (0, w)
  have nonneg : 0 ≤ ω l := Pi.single_nonneg.2 ⟨le_rfl, hw⟩
  have weight_le : Q ∈ weightLE K (coordWeight p _ (ω l)) (e • (0, w)) := by
    simpa [ω] using mem_weightLE_smul_sum_of_multidegree_le hQ nonneg
  have enters (i j) (ne : G.updateCol a (col 1 l) i j ≠ 0) : ω a j ≤ ω l i := by
    obtain rfl | ne' := eq_or_ne j a
    ·
      obtain rfl : i = l := by simpa [Matrix.one_apply] using ne
      simp [ω]
    · simpa [ω, ne'] using nonneg i
  have weight_eq (i) : (1, (ρ + Pi.single a w : ι → ℝ) i) = (1, ρ i) + ω a i := by
    obtain rfl | ne := eq_or_ne i a <;> simp [ω, *]
  refine small.of_mem_weightLE (.prod (.Iio _) (.Iic _)) weight_eq
    (frameExpansion_mem_weightLE (fun i _ ↦ nonneg i) enters weight_le) ?_
  simp +contextual [sum_add_distrib]
theorem hasOrderAt_of_light_of_field (nonneg : ∀ a, 0 ≤ ρ a) (s : Finset ι)
    (large : exp (-(((Fintype.card ι) + 1 - #s) * c)) ≤ v (G.det.coeff 0))
    (small : HasSmallLightTerms v x G (s.piecewise ρ 0) e t r Q) :
    v.HasOrderAt x t (r + (#s + 1) * (((Fintype.card ι) * e : ℕ) * ((m + 1) * ((2 * (Fintype.card ι) + 1) * c) : ℝ))) Q := by
  induction s using Finset.induction_on_max_value ρ generalizing G r with
  | empty =>
    have exchanged := hasSmallLightTerms_of_exchange hc hQ hG (wittSizeLE_one_apply hc)
      (by simpa using large) (by simp) small
    intro I low
    simpa [frameExpansion_one] using
      hasSmallLightTerms_iff.1 exchanged I low (by simp [weight_eq_sum_multidegree_smul])
  | insert a s notMem longest ih =>
    rw [card_insert_of_notMem notMem] at large ⊢
    obtain ⟨l, pivot⟩ := exists_le_det_updateCol hG a
    let G' := G.updateCol a (col 1 l)
    have hG' := wittSizeLE_updateCol hG (wittSizeLE_one_apply hc) a l
    have large' : exp (-(((Fintype.card ι) + 1 - #s) * c)) ≤ v (G'.det.coeff 0) := by
      refine le_of_mul_le_mul_left (.trans (le_of_eq ?_) (large.trans pivot)) (exp_pos c)
      rw [← exp_add]
      push_cast
      ring_nf
    set ρ' := (insert a s).piecewise ρ 0
    have kept (j i) (lt : ρ' j < ρ' i) : G'.col j = G.col j := by
      have ne : j ≠ a := by
        simp only [ρ', piecewise, Pi.zero_apply] at lt
        grind
      exact funext fun i ↦ by simp [G', ne]
    have exchanged : HasSmallLightTerms v x G' ρ' e t (r + ((Fintype.card ι) * e : ℕ) * ((m + 1) * ((2 * (Fintype.card ι) + 1) * c) : ℝ)) Q :=
      hasSmallLightTerms_of_exchange hc hQ hG hG' (large.trans' (by gcongr; bound)) kept small
    have weight_eq : ρ' = s.piecewise ρ 0 + Pi.single a (ρ a) := funext fun i ↦ by
      obtain rfl | ne := eq_or_ne i a <;> simp [ρ', piecewise, *]
    have dropped : HasSmallLightTerms v x G' (s.piecewise ρ 0) e t (r + ((Fintype.card ι) * e : ℕ) * ((m + 1) * ((2 * (Fintype.card ι) + 1) * c) : ℝ)) Q :=
      .of_add_single hQ (nonneg a) (by rwa [← weight_eq])
    exact (ih hG' large' dropped).mono (le_of_eq (by push_cast; ring))
end Field
include hc hQ in
theorem hasOrderAt_of_light [CharP S p] (hG : ∀ i j, v.WittSizeLE K (m + 1) c (G i j))
    (nonneg : ∀ a, 0 ≤ ρ a) (small : HasSmallLightTerms v x G ρ e t r Q)
    (large : exp (-c) ≤ v (G.det.coeff 0)) :
    v.HasOrderAt x t (r + ((Fintype.card ι) + 1) * (((Fintype.card ι) * e : ℕ) * ((m + 1) * ((2 * (Fintype.card ι) + 1) * c) : ℝ))) Q := by
  let T := FractionRing (S ⧸ v.supp)
  obtain ⟨v', _, _, extends_eq : ∀ a, v' (algebraMap S T a) = v a⟩ :=
    v.exists_extends_fractionRing p K
  let φ := WittVector.map (p := p) (algebraMap S T)
  have mem_iff (G : Matrix ι ι _) (J s) :
      (frameExpansion (φ ∘ x) (G.map φ) Q).coeff J ∈ v'.ball K s ↔
        (frameExpansion x G Q).coeff J ∈ v.ball K s := by
    simp [φ, ← map_frameExpansion, coeff_map, mem_ball, extends_eq]
  have size' (i j) : v'.WittSizeLE K (m + 1) c (G.map φ i j) := (hG i j).map extends_eq
  have large' : exp (-c) ≤ v' ((G.map φ).det.coeff 0) := by
    simpa [← RingHom.mapMatrix_apply, ← RingHom.map_det, φ, extends_eq] using large
  have small' : HasSmallLightTerms v' (φ ∘ x) (G.map φ) ρ e t r Q :=
    fun J light ↦ (mem_iff G J r).2 (small J light)
  intro I low
  rw [← frameExpansion_one, ← mem_iff]
  simpa [frameExpansion_one] using
    hasOrderAt_of_light_of_field hc hQ size' nonneg univ (by simpa) (by simpa) I low
end LogTangent
end

-- New.Vojta.TangentVectors.Jet.Elimination
section
open MvPolynomial WittJet Fintype WittVector Matrix Valuation
namespace LogTangent
variable {p : ℕ} [Fact p.Prime] {K S ι σ : Type} [Field K] [CharP K p] [IsAlgClosed K] [CommRing S]
  [Algebra K S] [Fintype ι] [Fintype σ] [Nonempty σ] {m d κ : ℕ}
  {Q : JetRing K ι (m + 1)}
theorem exists_aeval_mem_ball_of_eval_ne_zero {y : ι → WittVector p K}
    (ne_zero : WittJet.eval K _ y Q ≠ 0) (i : σ ↪ ι)
    (hQ : ∀ α ∈ Q.support, ∀ l, multidegree p α l ≤ d * p ^ m)
    (hκ : κ = eliminationDegree (card σ * (m + 1)) (card ι * d + 1)) (hp : κ < p) :
    ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.totalDegree ≤ κ ∧
      ∀ (v : Valuation S NNReal) [v.IsTrivialOn K] {c : ℝ} {x} (T : Finset ι), 0 ≤ c →
        (∀ l, v.WittSizeLE K (m + 1) c (x l)) → (∀ l ∉ T, l ∉ Set.range i → x l = (WittVector.map (algebraMap K S)) (y l)) →
        v.HasOrderAt x ((T.card * d + 1) * p ^ m) (-((κ + 1) * c) * p ^ m) Q →
        aeval (fun s ↦ (x (i s)).coeff 0) h ∈ v.ball K (-c) := by
  classical
  let A := (1 : Matrix ι ι (WittVector p K)).submatrix id i
  let s := y ∘ i
  let f := frameExpansion (y - A *ᵥ s) A Q
  have value : WittJet.eval K _ s f = WittJet.eval K _ y Q := by
    simp [f, eval_frameExpansion, WittVector.map_id]
  have f_ne : f ≠ 0 := ne_zero_of_map (value.trans_ne ne_zero)
  set D := card ι * d + 1
  have Q_mem : Q ∈ totalWeightLE p K _ (D * p ^ m) :=
    weightLE_mono (by simp [D, add_mul, mul_assoc]) (mem_totalWeightLE_of_multidegree_le hQ)
  obtain ⟨h, h_ne, h_degree, h_mem⟩ :=
    jet_elimination (Nat.succ_pos _) (NeZero.pos _) f_ne (hκ ▸ hp)
      (frameExpansion_mem_totalWeightLE Q_mem)
  rw [← hκ] at h_degree h_mem
  refine ⟨h, h_ne, h_degree, fun v _ c x T hc hx agree order ↦ ?_⟩
  let t := x ∘ i
  let ρ := (κ + 1) * c
  suffices small : v.HasOrderAt t (p ^ m) ((p ^ m : ℕ) * (D * c - ρ)) f from
    ball_mono (le_of_eq (by ring)) (h_mem S v hc (by positivity) (fun a ↦ hx (i a)) small)
  let F := translate _ x Q
  let ξ (l) := if l ∈ Set.range i then 0 else (WittVector.map (algebraMap K S)) (y l) - x l
  have centre : x + ξ = (WittVector.map (algebraMap K S)) ∘ (y - A *ᵥ s) + A.map (WittVector.map (algebraMap K S)) *ᵥ t := by
    ext1 l
    obtain ⟨a, rfl⟩ | notMem := em (l ∈ Set.range i)
    · simp [ξ, A, s, t, mulVec, dotProduct, Matrix.one_apply, apply_ite (WittVector.map (algebraMap K S))]
    · have row_eq (a) : A l a = 0 := Matrix.one_apply_ne' (notMem ⟨a, ·⟩)
      simp [ξ, mulVec, dotProduct, row_eq, notMem, -Set.mem_range]
  have expand : translate _ t f = frameExpansion ξ (A.map (WittVector.map (algebraMap K S))) F := by
    simp [f, F, ← frameExpansion_one, frameExpansion_frameExpansion, WittVector.map_id, centre]
  let ω (l) : ℕ := if l ∈ T then 1 else 0
  let ω' (l) : ℕ := if l ∈ T then 0 else 1
  have split (l) : 1 = ω' l + ω l := by grind
  have moves (l) (ne : ξ l ≠ 0) : ω' l ≤ 0 := by grind
  have F_mem : F ∈ weightLE S (coordWeight p _ ω) (T.card * d * p ^ m) := by
    simpa [ω, mul_rotate T.card] using
      translate_mem_weightLE bot_le x (mem_weightLE_smul_sum_of_multidegree_le hQ (ω := ω) bot_le)
  have outside : v.HasSmallTerms K p ω' (.Iio (p ^ m)) (-ρ * p ^ m) F :=
    order.of_mem_weightLE (.Iio _) split F_mem (by simp [add_mul, add_comm])
  have const (a : WittVector p K) : v.WittSizeLE K (m + 1) c ((WittVector.map (algebraMap K S)) a) := .mono (.const a) hc
  have ξ_le (l) : v.WittSizeLE K (m + 1) c (ξ l) :=
    iteInduction (fun _ ↦ .zero) fun _ ↦ (const _).sub (hx l)
  have moved : v.HasSmallTerms K p (1 : σ → ℕ) (.Iio (p ^ m)) (-ρ * p ^ m + (D * p ^ m : ℕ) * c)
      (frameExpansion ξ (A.map (WittVector.map (algebraMap K S))) F) :=
    hasSmallTerms_frameExpansion outside (.Iio _) (translate_mem_weightLE bot_le x Q_mem) hc ξ_le
      (fun _ _ ↦ const _) moves fun l _ _ ↦ le_self_add.trans (split l).ge
  rw [HasOrderAt, expand]
  exact moved.mono (le_of_eq (by push_cast; ring))
end LogTangent
end

-- New.Vojta.TangentVectors.Jet.Schwarz
section
open MvPolynomial WittJet WittVector SetLike Valuation
noncomputable section
namespace LogTangent
def graphShear {ι ν R : Type} [CommRing R] (c : ν ⊕ ι → MvPolynomial ι R) (l : ν ⊕ ι) :
    MvPolynomial (ν ⊕ ι) R := X l + rename .inr (c l)
variable {ι ν κ : Type} {g μ : ℝ} {k r : ℕ} {e : ν ⊕ ι → ℤ}
theorem totalDegree_graphShear_le {R : Type} [CommRing R] {c : ν ⊕ ι → MvPolynomial ι R}
    (hk : 0 < k) (hc : ∀ l, (c l).totalDegree ≤ k) (l) : (graphShear c l).totalDegree ≤ k := by
  grw [graphShear, totalDegree_add, (isHomogeneous_X ..).totalDegree_le, totalDegree_rename_le, hc,
    max_eq_right hk]
variable {p : ℕ} [Fact p.Prime] {K S : Type} [Field K] [CommRing S] [Algebra K S]
  {c : ν ⊕ ι → MvPolynomial ι (WittVector p K)} {U : (WittVector p S)ˣ}
  {x : ν ⊕ ι → WittVector p S} (base : ∀ i, c (.inr i) = 0)
variable (c e U x) in
def chartCoord (o : Option (ν ⊕ ι)) : WittVector p S :=
  o.elim U fun l ↦ (U ^ (-e l)).val * (x l - valueAt (x ∘ .inr) (c l))
include base in
theorem valueAt_graphShear (l) :
    valueAt (fun l ↦ (U ^ e l).val * chartCoord e c U x (some l)) (graphShear c l) = x l := by
  simp [chartCoord, graphShear, eval₂_rename, base, Function.comp_def]
variable [Fintype ι]
variable (c e U x) in
def coordDeriv (δ : ν ⊕ ι → WittVector p S) (α : WittVector p S) : Option (ν ⊕ ι) → WittVector p S
  | none => U * α
  | some l => (U ^ (-e l)).val * (δ l - ∑ i, valueAt (x ∘ .inr) (pderiv i (c l)) * δ (.inr i)) -
      chartCoord e c U x (some l) * e l • α
variable (hk : 0 < k) (hc : ∀ l, (c l).totalDegree ≤ k) (he : ∀ l, (e l).natAbs ≤ r) (hg : 0 ≤ g)
include base hc he hg in
theorem exists_wittSizeLE_chartCoord_sub {T : Type} [Field T] [Algebra K T] [CharP T p]
    {v : Valuation T NNReal} [v.IsTrivialOn K] {U : (WittVector p T)ˣ} {x δ α} {m : ℕ} {s : ℝ}
    (hs : (2 * k + 3) * g + s < 0)
    (hU : ∀ j : ℤ, j.natAbs ≤ r + 1 → v.WittSizeLE K (m + 1) g (U ^ j).val)
    (hw : ∀ o, v.WittSizeLE K (m + 1) g (chartCoord e c U x o))
    (hd : ∀ o, v.WittSizeLE K (m + 1) s (coordDeriv e c U x δ α o)) :
    ∃ U' : (WittVector p T)ˣ, v (U'.val.coeff 0) = v (U.val.coeff 0) ∧
      ∀ o, v.WittSizeLE K (m + 1) s (chartCoord e c U' (x + δ) o - chartCoord e c U x o) := by
  let τ := g + s
  have hτ : τ < 0 := by linarith [mul_nonneg k.cast_nonneg hg]
  have hα : v.WittSizeLE K (m + 1) τ α := by
    simpa [coordDeriv] using (hU (-1) (by simp)).mul (hd none)
  obtain ⟨θ, θ_eq, norm, power⟩ := exists_isLinearApprox_zpow hα hτ
  refine ⟨U * θ, by simp [mul_coeff_zero, norm], ?_⟩
  rintro (_ | l)
  · simpa [chartCoord, coordDeriv, θ_eq, mul_add] using hd none
  let w (x l) := chartCoord e c U x (some l)
  let dw (l) := coordDeriv e c U x δ α (some l)
  let b (l) := dw l + w x l * e l • α
  have b_le (l) : v.WittSizeLE K (m + 1) (g + τ) (b l) :=
    (power (e l) (.linear (hw _) ((hd _).mono (by linarith)))).deriv
  have base_le (i) :
      v.IsLinearApprox K (m + 1) τ (g + g) (x (.inr i)) (δ (.inr i)) ((x + δ) (.inr i)) := by
    simpa [b, w, dw, coordDeriv, chartCoord, base, mul_add] using
      (IsLinearApprox.const (hU (e (.inr i)) (by grind))).mul hτ.le
        (.linear (hw (some (.inr i))) (b_le (.inr i)))
  let centre (x : ν ⊕ ι → WittVector p T) := valueAt (x ∘ .inr) (c l)
  let dc := ∑ i, valueAt (x ∘ .inr) (pderiv i (c l)) * δ (.inr i)
  have taylor : v.IsLinearApprox K (m + 1) τ (k * (g + g)) (centre x) dc (centre (x + δ)) :=
    .taylor hτ.le (by positivity) base_le (hc l)
  have error_eq :
      w (x + δ) l - w x l - b l = 0 - (U ^ (-e l)).val * (centre (x + δ) - centre x - dc) := by
    simp only [b, w, dw, centre, dc, coordDeriv, chartCoord, Option.elim, Pi.add_apply]
    ring
  let G := g + k * (g + g)
  have le : g ≤ G := le_add_of_nonneg_right (by positivity)
  have fixed : v.IsLinearApprox K (m + 1) τ G (w x l) (b l) (w (x + δ) l) :=
    { size := (hw _).mono le
      deriv := (b_le l).mono (by linarith)
      error := by
        simpa only [error_eq, G, add_assoc] using
          IsIsobaricBelow.zero.sub ((hU (-e l) (by grind)).mul taylor.error) }
  have chain : v.IsLinearApprox K (m + 1) τ G (w x l) (dw l) (w (x + δ) l * (θ ^ (-e l)).val) := by
    simpa [b] using power (-e l) fixed
  simpa [w, dw, chartCoord, mul_zpow, mul_right_comm, -zpow_neg] using
    (hd (some l)).add (chain.error.mono (by linarith))
variable {m M : ℕ} {Q : JetRing K (ν ⊕ ι) (m + 1)} {R : JetRing K (Option (ν ⊕ ι)) (m + 1)}
  {a : ℤ}
variable {v : Valuation S NNReal} [v.IsTrivialOn K]
  (clears : IsClearedPullback p a e (pullback _ (graphShear c) Q) R)
  (hU : ∀ j : ℤ, j.natAbs ≤ r + 1 → v.WittSizeLE K (m + 1) g (U ^ j).val)
omit [Fintype ι] in
theorem map_chartCoord {T : Type} [CommRing T] [Algebra K T] [Algebra S T] [IsScalarTower K S T]
    (o) : chartCoord (S := T) e c (Units.map (RingHom.toMonoidHom (WittVector.map (algebraMap S _))) U) ((WittVector.map (algebraMap S _)) ∘ x) o = (WittVector.map (algebraMap S _)) (chartCoord e c U x o) := by
  cases o <;> simp [chartCoord, map_valueAt, ← map_zpow, Function.comp_def]
variable [Fintype ν] [Fintype κ] [CharP S p]
  {Y : Matrix (ν ⊕ ι) κ (WittVector p S)} {α : κ → WittVector p S} {ℓ : κ → ℝ} {ρ σ : ℝ}
  (hY : ∀ o j, v.WittSizeLE K (m + 1) (ℓ j) (coordDeriv e c U x (Y · j) (α j) o))
include base hk hc he
section Transfer
variable (hσ : (2 * k + 3) * g < σ)
  (hw : ∀ o, v.WittSizeLE K (m + 1) g (chartCoord e c U x o))
include hU clears hg hσ hw
theorem mem_ball_wittDiscNorm_chart (hρ : 0 ≤ ρ)
    (hQ : Q ∈ (v.wittDiscNorm x (-ρ)).ball K (μ - (a * Real.log (v (WittVector.coeff (Units.val U) 0)) * p ^ m : ℝ))) :
    R ∈ (v.wittDiscNorm (chartCoord e c U x) (-(σ + ρ))).ball K μ := by
  obtain ⟨T, _, _, _, _, _, v', _, Z, extends_eq, hZ, generic⟩ :=
    exists_eval_eq_polydiscNorm p K (m + 1) v fun _ : Option (ν ⊕ ι) ↦ -(σ + ρ)
  let τ := g + -(σ + ρ)
  have hτ : τ < 0 := by linarith [mul_nonneg k.cast_nonneg hg]
  have hu (j : ℤ) (hj : j.natAbs ≤ r + 1) : v'.WittSizeLE K (m + 1) g ((Units.map (RingHom.toMonoidHom (WittVector.map (algebraMap S _))) U) ^ j).val := by
    simpa [← map_zpow] using (hU j hj).map extends_eq
  obtain ⟨θ, θ_eq, norm, power⟩ :=
    exists_isLinearApprox_zpow ((hu (-1) (by simp)).mul (hZ none)) hτ
  let z (o) : WittVector p T := (WittVector.map (algebraMap S _)) (chartCoord e c U x o)
  have scale_eq : ((Units.map (RingHom.toMonoidHom (WittVector.map (algebraMap S _))) U) * θ).val = (z + Z) none := by
    simp [z, chartCoord, θ_eq, mul_add, ← mul_assoc, ← map_mul]
  let y' (l) := ((Units.map (RingHom.toMonoidHom (WittVector.map (algebraMap S _))) U) ^ e l).val * (z + Z) (some l) * (θ ^ e l).val
  have monomial (l) :
      v'.IsLinearApprox K (m + 1) τ (g + g) (((Units.map (RingHom.toMonoidHom (WittVector.map (algebraMap S _))) U) ^ e l).val * z (some l)) _ (y' l) :=
    power _ <| (IsLinearApprox.const (hu _ (by grind))).mul hτ.le
      (.linear ((hw _).map extends_eq) ((hZ _).mono (by linarith)))
  let x' (l) := valueAt y' (graphShear c l)
  have move_le (l) : v'.WittSizeLE K (m + 1) (k * (g + g) + τ) (x' l - (WittVector.map (algebraMap S _)) (x l)) := by
    have shear :=
      IsLinearApprox.taylor hτ.le (by positivity) monomial (totalDegree_graphShear_le hk hc l)
    simpa only [z, ← map_chartCoord, valueAt_graphShear base] using! shear.wittSizeLE_sub hτ.le
  have Q_le : eval K _ x' Q ∈ v'.ball K (μ - (a * Real.log (v (WittVector.coeff (Units.val U) 0)) * p ^ m : ℝ)) :=
    eval_mem_ball_of_mem_ball_wittDiscNorm extends_eq hQ fun l ↦ (move_le l).mono (by linarith)
  have same : v' (((Units.map (RingHom.toMonoidHom (WittVector.map (algebraMap S _))) U) * θ).val.coeff 0) = v (U.val.coeff 0) := by
    simp [mul_coeff_zero, norm, extends_eq]
  have R_le : eval K _ (z + Z) R ∈ v'.ball K μ := by
    rw [clears.eval_mem_ball_iff scale_eq, eval_pullback, same]
    simpa only [x', y', mul_zpow, Units.val_mul, mul_right_comm] using Q_le
  rwa [mem_ball_wittDiscNorm_iff_translate, mem_ball, ← generic, eval_translate]
omit [Fintype ν] hk in
include hY in
theorem frameExpansion_mem_ball_chart
    (hR : R ∈ (v.wittDiscNorm (chartCoord e c U x) (-σ)).ball K μ) :
    frameExpansion x Y Q ∈ (v.polydiscNorm p _ fun j ↦ -(σ + ℓ j)).ball K (μ - (a * Real.log (v (WittVector.coeff (Units.val U) 0)) * p ^ m : ℝ)) := by
  obtain ⟨T, _, _, _, _, _, v', _, Z, extends_eq, hZ, generic⟩ :=
    exists_eval_eq_polydiscNorm p K (m + 1) v fun j ↦ -(σ + ℓ j)
  let δ (l) := (WittVector.map (algebraMap S _)) ∘ Y l ⬝ᵥ Z
  let D := coordDeriv e c (Units.map (RingHom.toMonoidHom (WittVector.map (algebraMap S _))) U) ((WittVector.map (algebraMap S _)) ∘ x) δ ((WittVector.map (algebraMap S _)) ∘ α ⬝ᵥ Z)
  have D_eq : ∀ o, D o = (WittVector.map (algebraMap S _)) ∘ (fun j ↦ coordDeriv e c U x (Y · j) (α j) o) ⬝ᵥ Z
    | none => by simp [D, coordDeriv, dotProduct, Finset.mul_sum, mul_assoc]
    | some l => by
      simp only [D, coordDeriv, δ, dotProduct, map_chartCoord, Finset.mul_sum, Finset.smul_sum,
        Finset.sum_comm (γ := ι), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [map_valueAt, ← map_zpow, ← mul_assoc, ← Finset.sum_mul, Function.comp_assoc]
      ring
  have D_le (o) : v'.WittSizeLE K (m + 1) (-σ) (D o) :=
    D_eq o ▸ wittSizeLE_dotProduct extends_eq hZ fun j ↦ (hY o j).mono (by linarith)
  obtain ⟨U', same, close⟩ := exists_wittSizeLE_chartCoord_sub base hc he hg (by linarith)
    (fun j hj ↦ by simpa [← map_zpow] using (hU j hj).map extends_eq)
    (fun o ↦ by simpa only [map_chartCoord] using (hw o).map extends_eq) D_le
  let z' := chartCoord e c U' ((WittVector.map (algebraMap S _)) ∘ x + δ)
  have R_le : eval K _ z' R ∈ v'.ball K μ := eval_mem_ball_of_mem_ball_wittDiscNorm extends_eq hR
    fun o ↦ by simpa only [map_chartCoord] using close o
  have Q_le : eval K _ ((WittVector.map (algebraMap S _)) ∘ x + δ) Q ∈ v'.ball K (μ - (a * Real.log (v (WittVector.coeff (Units.val U) 0)) * p ^ m : ℝ)) := by
    simpa [z', same, extends_eq, eval_pullback, valueAt_graphShear base] using!
      (clears.eval_mem_ball_iff rfl).1 R_le
  rwa [mem_ball, ← generic, eval_frameExpansion]
end Transfer
include hY in
theorem schwarz_lemma_chart [CharP K p] {s t : ℝ} (hs : 0 ≤ s)
    (coord : ∀ o, v.WittSizeLE K (m + 1) s (chartCoord e c U x o))
    (hσ : (2 * k + 3) * ((r + 1 + m) * (2 * s - Real.log (v (U.val.coeff 0)))) < σ)
    (pole : HasPoleOrderLE p a e (pullback (m + 1) (graphShear c) Q))
    (degree : pullback (m + 1) (graphShear c) Q ∈ totalWeightLE p K _ (M * p ^ m))
    (hρ : 0 ≤ ρ) {b : ℕ} (hb : a.natAbs + (r + 1) * M ≤ b) (hμ : μ = b * s * p ^ m)
    (hQ : Q ∈ (v.wittDiscNorm x (-ρ)).ball K (μ - t * (σ + ρ) - (a * Real.log (v (WittVector.coeff (Units.val U) 0)) * p ^ m : ℝ))) :
    frameExpansion x Y Q ∈ (v.polydiscNorm p _ fun j ↦ -(σ + ℓ j)).ball K (μ - t * σ - (a * Real.log (v (WittVector.coeff (Units.val U) 0)) * p ^ m : ℝ)) := by
  obtain ⟨R, clears⟩ := pole
  have on_unit_disc : R ∈ (v.wittDiscNorm (chartCoord e c U x) 0).ball K μ := by
    simpa [hμ, mul_right_comm] using mem_ball_wittDiscNorm_of_mem_totalWeightLE hs coord hs
      (clears.mem_totalWeightLE he degree hb)
  set g := (r + 1 + m) * (2 * s - Real.log (v (U.val.coeff 0)))
  have log_le : Real.log (v (U.val.coeff 0)) ≤ s := (coord none).log_le hs
  have le_g : s ≤ g := by nlinarith [show (0 : ℝ) ≤ r + m by positivity]
  have hg := hs.trans le_g
  have hw (o) := (coord o).mono le_g
  have hU (j : ℤ) (hj : j.natAbs ≤ r + 1) : v.WittSizeLE K (m + 1) g (U ^ j).val := by
    have ⟨lower, upper⟩ : (0 : ℝ) ≤ r + 1 + j ∧ (0 : ℝ) ≤ r + 1 - j := mod_cast by omega
    refine (WittSizeLE.zpow (coord none) j).mono ?_
    linear_combination (r + 1 + j) * log_le + (r + 1 - j + m) * hs
  have tiny : R ∈ (v.wittDiscNorm (chartCoord e c U x) (-(σ + ρ))).ball K (μ - t * (σ + ρ)) :=
    mem_ball_wittDiscNorm_chart base hk hc he hg clears hU hσ hw hρ hQ
  exact frameExpansion_mem_ball_chart base hc he hg clears hU hY hσ hw
    (three_circles on_unit_disc tiny (hσ.le.trans' (by positivity)) (by linarith))
end LogTangent
end
end
