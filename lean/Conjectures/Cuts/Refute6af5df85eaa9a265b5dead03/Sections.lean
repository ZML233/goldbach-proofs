import Conjectures.Cuts.Refute6af5df85eaa9a265b5dead03.Common
import Conjectures.Cuts.Refute6af5df85eaa9a265b5dead03.Normalize
import Conjectures.Cuts.Refute6af5df85eaa9a265b5dead03.Basis

noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry
namespace Paired

open scoped Classical
open OAI.NumberTheory.Transcendence.FieldDerivation

private lemma sec_deriv {f : B ℚ} {d : ℕ} (hf : Normal f d) (hc : RelClosed (emb f)) :
    ∃ D : Derivation ℚ K K, D XX = 1 ∧ D (emb f) = 0 ∧
      ∀ z : K, D z = 0 → z ∈ IntermediateField.adjoin ℚ {emb f} := by
  have h := xf_ind hf
  obtain ⟨D, hD⟩ := derivation_of_independent h ![1, 0]
  have hx : D XX = 1 := hD 0
  have hy : D (emb f) = 0 := hD 1
  refine ⟨D,hx,hy,fun z hz => hc z ?_⟩
  apply isAlgebraic_iff_deriv_zero.mpr
  intro E
  have he : E (emb f) = 0 := E.map_algebraMap
    (⟨emb f, IntermediateField.subset_adjoin ℚ {emb f} (Set.mem_singleton _)⟩ :
      IntermediateField.adjoin ℚ {emb f})
  have hcmp : (E.restrictScalars ℚ) z = (E XX • D) z := by
    apply deriv_eq_of_isAlgebraic_adjoin (alg_two h z)
    rintro w (rfl | hw)
    · simp [Derivation.restrictScalars_apply,hx]
    · rw [Set.mem_singleton_iff] at hw
      rw [hw, Derivation.restrictScalars_apply, smul_apply, hy, smul_zero, he]
  rw [Derivation.restrictScalars_apply, smul_apply, hz, smul_zero] at hcmp
  exact hcmp

private lemma sec_extend (D : Derivation ℚ K K) (M : Type) [Field M] [Algebra K M] [CharZero M] :
    ∃ E : Derivation ℚ M M, ∀ z, E (algebraMap K M z) = algebraMap K M (D z) := by
  have hi : AlgebraicIndependent K (fun _ : Empty => (0:M)) :=
    algebraicIndependent_empty_type
  obtain ⟨E,hE,_⟩ := extend_derivation hi D (fun _ => 0)
  exact ⟨E,hE⟩

private def secIndependent {d : ℕ} (D : Derivation ℚ K K) (s : Fin d → K) : Prop :=
  ∀ v : Fin d → K, (∀ i, D (v i) = 0) → (∑ i, v i * s i) = 0 → ∀ i, v i = 0

private def secDrop {d : ℕ} (D : Derivation ℚ K K) (v : Fin d → K)
    (p : Fin d) (i : Fin d) := v p * D (v i) - v i * D (v p)

private lemma sec_drop_sum {d : ℕ} (D : Derivation ℚ K K) (s v : Fin d → K)
    {j : ℕ} (h : (∑ i, v i * (D^[j]) (s i)) = 0)
    (h' : (∑ i, v i * (D^[j+1]) (s i)) = 0) (p : Fin d) :
    (∑ i, secDrop D v p i * (D^[j]) (s i)) = 0 := by
  have hD := congrArg D h
  simp only [map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, map_zero] at hD
  simp only [Function.iterate_succ_apply'] at h'
  rw [h',zero_add] at hD
  calc
    _ = v p * (∑ i, (D^[j]) (s i) * D (v i)) -
        D (v p) * (∑ i, v i * (D^[j]) (s i)) := by
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      unfold secDrop
      ring
    _ = 0 := by rw [hD,h,mul_zero,mul_zero,sub_zero]

private lemma sec_drop_card {d : ℕ} (D : Derivation ℚ K K) (v : Fin d → K)
    {p : Fin d} (hp : v p ≠ 0) :
    (Finset.univ.filter (fun i => secDrop D v p i ≠ 0)).card <
      (Finset.univ.filter (fun i => v i ≠ 0)).card := by
  apply Finset.card_lt_card
  constructor
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    intro hz
    exact hi (by simp [secDrop,hz])
  · intro h
    have hx := h (show p ∈ Finset.univ.filter (fun i => v i ≠ 0) by simp [hp])
    exact (Finset.mem_filter.mp hx).2 (by simp [secDrop])

private lemma sec_wr_zero {d : ℕ} (D : Derivation ℚ K K) {s : Fin d → K}
    (hli : secIndependent D s) (n : ℕ) :
    ∀ v : Fin d → K, (Finset.univ.filter (fun i => v i ≠ 0)).card ≤ n →
      (∀ j : ℕ, j < n → (∑ i, v i * (D^[j]) (s i)) = 0) → ∀ i, v i = 0 := by
  induction n with
  | zero =>
    intro v h _ p
    by_contra hp
    have hpos := Finset.card_pos.mpr
      (show (Finset.univ.filter (fun i => v i ≠ 0)).Nonempty from ⟨p,by simp [hp]⟩)
    exact hpos.not_ge h
  | succ n ih =>
    intro v hsize h p
    by_contra hp
    have he : ∀ i, secDrop D v p i = 0 :=
      ih (secDrop D v p) (Nat.le_of_lt_succ ((sec_drop_card D v hp).trans_le hsize))
        (fun j hj => sec_drop_sum D s v (h j (by omega)) (h (j+1) (by omega)) p)
    have hh : ∀ i, D (v i / v p) = 0 := by
      intro i
      simp only [Derivation.leibniz_div, smul_eq_mul]
      change (v p)⁻¹ ^ 2 * secDrop D v p i = 0
      rw [he i,mul_zero]
    have h₀ : (∑ i, v i * s i) = 0 := by simpa using h 0 (by omega)
    have hs : (∑ i, v i / v p * s i) = 0 := by
      simp_rw [div_mul_eq_mul_div]
      rw [← Finset.sum_div,h₀,zero_div]
    have hpp := hli (fun i => v i / v p) hh hs p
    exact one_ne_zero ((div_self hp).symm.trans hpp)

private def secW {d : ℕ} (D : Derivation ℚ K K) (s : Fin d → K) :
    Matrix (Fin d) (Fin d) K := Matrix.of fun i j => (D^[i.val]) (s j)

private lemma sec_wr_unit {d : ℕ} (D : Derivation ℚ K K) {s : Fin d → K}
    (hli : secIndependent D s) : IsUnit (secW D s) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro a b h
  have hz : (secW D s).mulVec (a-b) = 0 := by rw [Matrix.mulVec_sub,h,sub_self]
  apply sub_eq_zero.mp
  apply funext
  apply sec_wr_zero D hli d (a-b)
  · exact (Finset.card_filter_le _ _).trans_eq (Finset.card_univ.trans (Fintype.card_fin d))
  · intro j hj
    have he := congrFun hz ⟨j,hj⟩
    change (∑ i, (D^[j]) (s i) * (a-b) i) = 0 at he
    simpa only [mul_comm] using he

-- Derivatives of a constant combination are projected onto successive inverse columns.
private lemma sec_project {M : Type} [Field M] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) M) (b z : Fin d → M) :
    (∑ j, (∑ i, b i * A i j) * z j) = ∑ i, b i * A.mulVec z i := by
  simp only [Matrix.mulVec,dotProduct,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

private lemma sec_diff_project {M : Type} [Field M] [CharZero M] {d : ℕ}
    (E : Derivation ℚ M M) (A : Matrix (Fin d) (Fin d) M) (b z : Fin d → M) :
    (∑ j, E (∑ i, b i * A i j) * z j) =
      (∑ i, E (b i) * A.mulVec z i) + ∑ i, b i * (A.map E).mulVec z i := by
  rw [← sec_project A (fun i => E (b i)) z, ← sec_project (A.map E) b z,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← add_mul,map_sum,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  change _ = _ + b i * E (A i j)
  ring

private lemma sec_dual_zero {M : Type} [Field M] [CharZero M] {d : ℕ}
    (E : Derivation ℚ M M) (A : Matrix (Fin d) (Fin d) M)
    (hu : IsUnit A) (b : Fin d → M)
    (hn : ∀ i : Fin d, i.val+1 = d → b i = 0)
    (hd : ∀ i : Fin d, ∀ h : i.val+1 < d, ∀ j, E (A i j) = A ⟨i.val+1,h⟩ j)
    (hz : ∀ j, E (∑ i, b i * A i j) = 0) : ∀ i, b i = 0 := by
  intro p
  by_contra hp
  let s := Finset.univ.filter (fun i => b i ≠ 0)
  have hsp : s.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩⟩
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image s Fin.val hsp
  have hbk : b k ≠ 0 := (Finset.mem_filter.mp hk).2
  have hkd : k.val+1 < d := by
    have hneq : k.val+1 ≠ d := fun h => hbk (hn k h)
    omega
  let u : Fin d := ⟨k.val+1,hkd⟩
  have huv : u.val = k.val+1 := rfl
  have hbu : b u = 0 := by
    by_contra hne
    have hu' := hmax u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne⟩)
    omega
  obtain ⟨z,hzv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu (fun i => if i = u then 1 else 0)
  have e1 : (∑ i, E (b i) * A.mulVec z i) = 0 := by
    rw [hzv]
    simp [hbu]
  have heval (i : Fin d) (h : i.val+1 < d) :
      (A.map E).mulVec z i = if (⟨i.val+1,h⟩ : Fin d) = u then 1 else 0 := by
    rw [← show A.mulVec z ⟨i.val+1,h⟩ = if (⟨i.val+1,h⟩ : Fin d) = u then 1 else 0 from
      congrFun hzv _]
    change (∑ j, E (A i j) * z j) = ∑ j, A ⟨i.val+1,h⟩ j * z j
    exact Finset.sum_congr rfl fun j _ => by rw [hd i h j]
  have e2 : (∑ i, b i * (A.map E).mulVec z i) = b k := by
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
    · rw [heval k hkd, ite_eq_left (show (⟨k.val+1,hkd⟩ : Fin d) = u from rfl),mul_one]
    · intro i _ hi
      by_cases h : i.val + 1 < d
      · rw [heval i h, ite_eq_right, mul_zero]
        intro he
        exact hi (Fin.ext (Nat.add_right_cancel (congrArg Fin.val he)))
      · rw [hn i (by omega),zero_mul]
  have eq := sec_diff_project E A b z
  rw [e1,e2,zero_add] at eq
  exact hbk (eq.symm.trans (Finset.sum_eq_zero fun j _ => by rw [hz j,zero_mul]))

private lemma sec_jet_constant {M : Type} [Field M] [CharZero M] {d : ℕ}
    (E : Derivation ℚ M M) (A : Matrix (Fin d) (Fin d) M)
    (hu : IsUnit A)
    (hd : ∀ i : Fin d, ∀ h : i.val+1 < d, ∀ j, E (A i j) = A ⟨i.val+1,h⟩ j)
    {a c : Fin d → M} (ha : ∀ i, E (a i) = 0)
    (hc : ∀ i, A.mulVec c i = if i.val + 1 = d then 1 else 0)
    (hzero : (∑ i, c i * a i) = 0) : ∀ i, a i = 0 := by
  obtain ⟨b,hb⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr hu a
  have he (j : Fin d) : (∑ i, b i * A i j) = a j := congrFun hb j
  have hz (j : Fin d) : E (∑ i, b i * A i j) = 0 := by rw [he j,ha j]
  have hl (i : Fin d) (hi : i.val+1 = d) : b i = 0 := by
    have hm := sec_project A b c
    simp_rw [he] at hm
    rw [Finset.sum_eq_single_of_mem (f := fun j => b j * A.mulVec c j) i (Finset.mem_univ _)] at hm
    · rw [hc,ite_eq_left hi,mul_one] at hm
      exact hm.symm.trans (by simpa only [mul_comm] using hzero)
    · intro j _ hj
      rw [hc,ite_eq_right, mul_zero]
      intro e
      exact hj (Fin.ext (Nat.add_right_cancel (e.trans hi.symm)))
  have h := sec_dual_zero E A hu b hl hd hz
  intro i
  rw [← he, Finset.sum_eq_zero]
  exact fun j _ => by rw [h j, zero_mul]

private lemma sec_jet_alg {d : ℕ} {s c : Fin d → K} (D : Derivation ℚ K K)
    (u : K) (hu : D u = 0) (hw : IsUnit (secW D s))
    (hc : ∀ i, (secW D s).mulVec c i = if i.val + 1 = d then 1 else 0)
    (M : Type) [Field M] [Algebra K M] [CharZero M] (a : Fin d → M)
    (ha : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ {algebraMap K M u}) (a i))
    (hz : (∑ i, algebraMap K M (c i) * a i) = 0) : ∀ i, a i = 0 := by
  let φ := algebraMap K M
  let A := φ.mapMatrix (secW D s)
  obtain ⟨E,hE⟩ := sec_extend D M
  have hd (i : Fin d) (h : i.val+1 < d) (j : Fin d) :
      E (A i j) = A ⟨i.val+1,h⟩ j := by
    change E (algebraMap K M ((D^[i.val]) (s j))) = algebraMap K M ((D^[i.val+1]) (s j))
    rw [hE,Function.iterate_succ_apply']
  have hconstant (i : Fin d) : E (a i) = 0 := by
    apply deriv_zero_of_isAlgebraic_adjoin (ha i)
    intro x hx
    rw [Set.mem_singleton_iff.mp hx,hE,hu,map_zero]
  refine sec_jet_constant E A (hw.map φ.mapMatrix) hd hconstant ?_ hz
  intro i
  change (∑ j, φ (secW D s i j) * φ (c j)) = _
  have hh := congrArg φ (hc i)
  rw [show (secW D s).mulVec c i = ∑ j, secW D s i j * c j from rfl, map_sum] at hh
  simp only [map_mul,apply_ite φ,map_one,map_zero] at hh
  exact hh

private lemma sec_linear_coeff {d : ℕ} {s : Fin d → K}
    (D : Derivation ℚ K K) (u : K) (hu : D u = 0) (hl : secIndependent D s) :
    ∃ c : Fin d → K,
      (∀ j : ℕ, j < d → (∑ i, c i * (D^[j]) (s i)) = if j+1 = d then 1 else 0) ∧
      ∀ (M : Type) [Field M] [Algebra K M] [CharZero M] (a : Fin d → M),
        (∀ i, IsAlgebraic (IntermediateField.adjoin ℚ {algebraMap K M u}) (a i)) →
        (∑ i, algebraMap K M (c i) * a i) = 0 → ∀ i, a i = 0 := by
  have hw := sec_wr_unit D hl
  obtain ⟨c,hc⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hw
    (fun i => if i.val+1 = d then 1 else 0)
  refine ⟨c,?_,sec_jet_alg D u hu hw (fun i => congrFun hc i)⟩
  intro j hj
  have he := congrFun hc ⟨j,hj⟩
  change (∑ i, (D^[j]) (s i) * c i) = if j+1 = d then 1 else 0 at he
  simpa only [mul_comm] using he

private lemma sec_family {U V : Type} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup V] [Module ℚ V] (Q : U →ₗ[ℚ] V) (x : U) (hx : Q x ≠ 0)
    (d : ℕ) (hd : d ≤ Module.finrank ℚ Q.range) :
    ∃ S : Fin d → U, (∀ i : Fin d, i.val = 0 → S i = x) ∧ LinearIndependent ℚ (Q ∘ S) := by
  induction d with
  | zero =>
    refine ⟨fun _ => x, fun _ _ => rfl, ?_⟩
    exact Fintype.linearIndependent_iff.mpr (fun _ _ i => Fin.elim0 i)
  | succ d ih =>
    by_cases hz : d = 0
    · subst d
      refine ⟨fun _ => x, fun _ _ => rfl, Fintype.linearIndependent_iff.mpr ?_⟩
      intro v hv i
      rw [Fin.sum_univ_one] at hv
      rw [show i = 0 from Fin.ext (by simp)]
      exact (smul_eq_zero.mp hv).resolve_right hx
    obtain ⟨S,hS,hli⟩ := ih (by omega)
    have hex : ∃ y : U, Q y ∉ Submodule.span ℚ (Set.range (Q ∘ S)) := by
      by_contra! hn
      have hl : Q.range ≤ Submodule.span ℚ (Set.range (Q ∘ S)) := by
        rintro _ ⟨y,rfl⟩
        exact hn y
      have := Module.Finite.span_of_finite ℚ (Set.finite_range (Q ∘ S))
      have hm := Submodule.finrank_mono hl
      rw [finrank_span_eq_card hli, Fintype.card_fin] at hm
      omega
    obtain ⟨y,hy⟩ := hex
    refine ⟨Fin.snoc S y, ?_, ?_⟩
    · intro i hi
      have he : (⟨0,by omega⟩ : Fin d).castSucc = i := Fin.ext hi.symm
      rw [← he, Fin.snoc_castSucc]
      exact hS _ rfl
    · rw [Fin.comp_snoc]
      exact hli.finSnoc hy

private abbrev secResidue (f : B ℚ) := Ideal.Quotient.mkₐ ℚ (Ideal.span ({f} : Set (B ℚ)))

private lemma sec_res_zero (f p : B ℚ) : secResidue f p = 0 ↔ f ∣ p := by
  change Ideal.Quotient.mk (Ideal.span ({f} : Set (B ℚ))) p = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

private lemma sec_nonzero {f : B ℚ} {d : ℕ} (hf : Normal f d) : f ≠ 0 := by
  intro he
  have hd := hf.2.1
  rw [he,MvPolynomial.totalDegree_zero] at hd
  have := hf.1
  omega

private def secTriple (f : B ℚ) : Fin 3 → B ℚ :=
  ![f,f * MvPolynomial.X 0, f * MvPolynomial.X 1]

private lemma sec_linear_multiple (f g : B ℚ) (hg : g.totalDegree ≤ 1) :
    f * g ∈ Submodule.span ℚ (Set.range (secTriple f)) := by
  let U := Submodule.span ℚ (Set.range (secTriple f))
  have hU (i : Fin 3) : secTriple f i ∈ U := Submodule.subset_span ⟨i,rfl⟩
  rw [g.as_sum, Finset.mul_sum]
  apply Submodule.sum_mem
  intro t ht
  have h := (MvPolynomial.le_totalDegree ht).trans hg
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
  have hh : (t 0 = 0 ∧ t 1 = 0) ∨ (t 0 = 1 ∧ t 1 = 0) ∨ (t 0 = 0 ∧ t 1 = 1) := by omega
  rcases hh with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
  · have ht0 : t = 0 := by ext i; fin_cases i <;> simp [h₀,h₁]
    rw [ht0, ← MvPolynomial.C_apply, mul_comm, ← MvPolynomial.smul_eq_C_mul]
    exact U.smul_mem _ (hU 0)
  · have ht0 : t = Finsupp.single (0 : Fin 2) 1 := by
      ext i; fin_cases i <;> simp [h₀,h₁]
    rw [ht0, ← MvPolynomial.C_mul_X_eq_monomial, mul_left_comm, ← MvPolynomial.smul_eq_C_mul]
    exact U.smul_mem _ (hU 1)
  · have ht0 : t = Finsupp.single (1 : Fin 2) 1 := by
      ext i; fin_cases i <;> simp [h₀,h₁]
    rw [ht0, ← MvPolynomial.C_mul_X_eq_monomial, mul_left_comm, ← MvPolynomial.smul_eq_C_mul]
    exact U.smul_mem _ (hU 2)

private lemma sec_pick {f : B ℚ} {d : ℕ} (hf : Normal f d) (W : Low f d) :
    ∃ S : Fin d → B ℚ, (∀ i : Fin d, i.val = 0 → S i = MvPolynomial.X 0) ∧
      (∀ i, S i ∈ W.W) ∧ LinearIndependent ℚ (fun i => secResidue f (S i)) := by
  let Q := (secResidue f).toLinearMap.comp W.W.subtype
  let x : W.W := ⟨MvPolynomial.X 0,W.sx⟩
  have hx : Q x ≠ 0 := by
    intro he
    obtain ⟨g,hg⟩ := (sec_res_zero f (MvPolynomial.X 0)).mp he
    have hg' : g ≠ 0 := by
      rintro rfl
      exact MvPolynomial.X_ne_zero _ (hg.trans (mul_zero f))
    have heq := congrArg MvPolynomial.totalDegree hg
    rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_mul_of_isDomain
      (sec_nonzero hf) hg', hf.2.1] at heq
    have := hf.1
    omega
  let U := Submodule.span ℚ (Set.range (secTriple f))
  have hker (p : Q.ker) : p.val.val ∈ U := by
    have he : secResidue f p.val.val = 0 := p.property
    obtain ⟨g,hg⟩ := (sec_res_zero f _).mp he
    have hdeg := W.deg p.val.val p.val.property
    rw [hg] at hdeg ⊢
    by_cases hg' : g = 0
    · rw [hg',mul_zero]
      exact U.zero_mem
    rw [MvPolynomial.totalDegree_mul_of_isDomain (sec_nonzero hf) hg',hf.2.1] at hdeg
    exact sec_linear_multiple _ _ (by omega)
  let I := (W.W.subtype.comp Q.ker.subtype).codRestrict U hker
  have hinj : Function.Injective I := by
    intro p p' he
    have h := congrArg (fun q : U => q.val) he
    exact Subtype.ext (Subtype.ext h)
  have hd := W.dim
  have : FiniteDimensional ℚ W.W := FiniteDimensional.of_finrank_pos (by omega)
  have : Module.Finite ℚ U := Module.Finite.span_of_finite ℚ (Set.finite_range _)
  have hk : Module.finrank ℚ Q.ker ≤ 3 := by
    apply (LinearMap.finrank_le_finrank_of_injective hinj).trans
    exact (finrank_range_le_card (R := ℚ) (secTriple f)).trans_eq (Fintype.card_fin _)
  have hr := Q.finrank_range_add_finrank_ker
  obtain ⟨S,hs,hli⟩ := sec_family Q x hx d (by omega)
  exact ⟨fun i => (S i).val,fun i hi => congrArg Subtype.val (hs i hi),
    fun i => (S i).property,hli⟩

private lemma sec_reduction (f : B ℚ) (P : Polynomial ℚ) :
    secResidue f (Polynomial.aeval f P) = algebraMap ℚ _ (P.coeff 0) := by
  obtain ⟨q,hq⟩ := Polynomial.X_dvd_sub_C (p := P)
  have he := congrArg (Polynomial.aeval f) hq
  rw [map_sub,map_mul,Polynomial.aeval_X,Polynomial.aeval_C] at he
  have hz := congrArg (secResidue f) he
  rw [map_sub,map_mul,(sec_res_zero f f).mpr dvd_rfl,zero_mul,AlgHom.commutes] at hz
  exact sub_eq_zero.mp hz

private lemma sec_div_relation {f : B ℚ} {d : ℕ} (hf : Normal f d) {S : Fin d → B ℚ}
    (hli : LinearIndependent ℚ (fun i => secResidue f (S i))) (P : Fin d → Polynomial ℚ)
    (h : (∑ i, Polynomial.aeval f (P i) * S i) = 0) :
    ∃ R : Fin d → Polynomial ℚ, (∀ i, P i = Polynomial.X * R i) ∧
      (∑ i, Polynomial.aeval f (R i) * S i) = 0 := by
  have hs := congrArg (secResidue f) h
  simp only [map_sum,map_mul,sec_reduction,map_zero] at hs
  have hc : ∀ i, (P i).coeff 0 = 0 := by
    apply Fintype.linearIndependent_iff.mp hli (fun i => (P i).coeff 0)
    rw [← hs]
    apply Finset.sum_congr rfl
    intro i _
    exact Algebra.smul_def ((P i).coeff 0) (secResidue f (S i))
  choose R hR using fun i => Polynomial.X_dvd_iff.mpr (hc i)
  refine ⟨R,hR,?_⟩
  apply (mul_eq_zero.mp (show f * (∑ i, Polynomial.aeval f (R i) * S i) = 0 from ?_)).resolve_left
    (sec_nonzero hf)
  simpa only [hR,map_mul,Polynomial.aeval_X,mul_assoc,Finset.mul_sum] using h

private lemma sec_poly_no {f : B ℚ} {d : ℕ} (hf : Normal f d) {S : Fin d → B ℚ}
    (hli : LinearIndependent ℚ (fun i => secResidue f (S i))) (P : Fin d → Polynomial ℚ)
    (h : (∑ i, Polynomial.aeval f (P i) * S i) = 0) (i : Fin d) : P i = 0 := by
  suffices ∀ n : ℕ, ∀ R : Fin d → Polynomial ℚ, (R i).natDegree = n →
      (∑ j, Polynomial.aeval f (R j) * S j) = 0 → R i = 0 by
    exact this _ P rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro R hr he
    obtain ⟨T,ht,ht'⟩ := sec_div_relation hf hli R he
    rw [ht i]
    by_cases hz : T i = 0
    · rw [hz,mul_zero]
    rw [ht i,Polynomial.natDegree_X_mul hz] at hr
    exact (hz (ih _ (show (T i).natDegree < n by omega) T rfl ht')).elim

private lemma sec_representation {f : B ℚ} {v : K}
    (h : v ∈ IntermediateField.adjoin ℚ {emb f}) :
    ∃ p q : Polynomial ℚ, Polynomial.aeval (emb f) q ≠ 0 ∧
      v * Polynomial.aeval (emb f) q = Polynomial.aeval (emb f) p := by
  by_cases hz : v = 0
  · exact ⟨0,1,by simp,by simp [hz]⟩
  obtain ⟨p,q,hpq⟩ := (IntermediateField.mem_adjoin_simple_iff ℚ v).mp h
  have hq : Polynomial.aeval (emb f) q ≠ 0 := by
    intro hq
    exact hz (hpq.trans (by rw [hq,div_zero]))
  exact ⟨p,q,hq,(eq_div_iff hq).mp hpq⟩

private lemma sec_clear {f : B ℚ} {d : ℕ} (v : Fin d → K)
    (hv : ∀ i, v i ∈ IntermediateField.adjoin ℚ {emb f}) :
    ∃ (P : Fin d → Polynomial ℚ) (Δ : K), Δ ≠ 0 ∧
      ∀ i, emb (Polynomial.aeval f (P i)) = v i * Δ := by
  choose p q hq hp using fun i => sec_representation (hv i)
  let P := fun i => p i * ∏ j ∈ Finset.univ.erase i, q j
  let Q := fun j => Polynomial.aeval (emb f) (q j)
  refine ⟨P,∏ j, Q j,Finset.prod_ne_zero_iff.mpr (fun j _ => hq j),?_⟩
  intro i
  have he : emb (Polynomial.aeval f (P i)) = Polynomial.aeval (emb f) (P i) :=
    (Polynomial.aeval_algHom_apply emb.toRatAlgHom f (P i)).symm
  rw [he, ← Finset.mul_prod_erase Finset.univ Q (Finset.mem_univ i), ← mul_assoc]
  unfold P Q
  rw [map_mul,map_prod,hp i]

private lemma sec_independent {f : B ℚ} {d : ℕ} (hf : Normal f d) {S : Fin d → B ℚ}
    (hli : LinearIndependent ℚ (fun i => secResidue f (S i))) (D : Derivation ℚ K K)
    (hD : ∀ z : K, D z = 0 → z ∈ IntermediateField.adjoin ℚ {emb f}) :
    secIndependent D (fun i => emb (S i)) := by
  intro v hv he i
  obtain ⟨P,Δ,hΔ,hP⟩ := sec_clear v (fun j => hD _ (hv j))
  have hz : (∑ j, Polynomial.aeval f (P j) * S j) = 0 := by
    apply IsFractionRing.injective (B ℚ) K
    change emb _ = emb _
    simp only [map_sum,map_mul,hP,map_zero]
    calc
      _ = (∑ j, v j * emb (S j)) * Δ := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = 0 := by rw [he,zero_mul]
  have hp := sec_poly_no hf hli P hz i
  have hi := (hP i).symm
  rw [hp,map_zero,map_zero] at hi
  exact (mul_eq_zero.mp hi).resolve_right hΔ

theorem sections {f : B ℚ} {d : ℕ} (hf : Normal f d) (hc : RelClosed (emb f))
    (W : Low f d) : Nonempty (SectionData f d W.W) := by
  obtain ⟨S,hS,hmem,hli⟩ := sec_pick hf W
  obtain ⟨D,hx,hu,hD⟩ := sec_deriv hf hc
  obtain ⟨c,hjet,hind⟩ := sec_linear_coeff D (emb f) hu (sec_independent hf hli D hD)
  exact ⟨⟨S,hS,hmem,D,hx,hu,c,hjet,hind⟩⟩

end Paired
