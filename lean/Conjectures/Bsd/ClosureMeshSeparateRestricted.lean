import Mathlib

namespace ClosureMeshSeparateRestrictedProof

private def intSubmodule {I : Type*} (V : Submodule ℂ (I → ℂ)) : Submodule ℤ (I → ℤ) :=
  { carrier := { z : I → ℤ | (fun i => (z i : ℂ)) ∈ V }
    zero_mem' := by
      change (fun _ : I => ((0 : ℤ) : ℂ)) ∈ V
      have h0 : (fun _ : I => ((0 : ℤ) : ℂ)) = 0 := by
        funext _
        simp
      rw [h0]
      exact V.zero_mem, add_mem' := fun {a b} ha hb => by
      change (fun i : I => ((a i + b i : ℤ) : ℂ)) ∈ V
      have hEq : (fun i : I => ((a i + b i : ℤ) : ℂ)) =
          (fun i : I => (a i : ℂ)) + (fun i : I => (b i : ℂ)) := by
        funext i
        push_cast
        rfl
      rw [hEq]
      exact V.add_mem ha hb
    smul_mem' := fun c {a} ha => by
      change (fun i : I => ((c * a i : ℤ) : ℂ)) ∈ V
      have hEq : (fun i : I => ((c * a i : ℤ) : ℂ)) =
          (c : ℂ) • (fun i : I => (a i : ℂ)) := by
        funext i
        simp
      rw [hEq]
      exact V.smul_mem (c : ℂ) ha }

private lemma exists_intSubmodule_retraction {I : Type*} [Fintype I]
    (V : Submodule ℂ (I → ℂ)) :
    ∃ π : (I → ℤ) →ₗ[ℤ] intSubmodule V,
      ∀ m : intSubmodule V, π (m : I → ℤ) = m := by
  let M : Submodule ℤ (I → ℤ) := intSubmodule V
  let Q := (I → ℤ) ⧸ M
  have : Module.Finite ℤ Q := Module.Finite.of_surjective M.mkQ M.mkQ_surjective
  have : Module.IsTorsionFree ℤ Q := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun r q hrq => ?_
    by_cases hr : r = 0
    · exact Or.inl hr
    · right
      obtain ⟨z, rfl⟩ := M.mkQ_surjective q
      rw [← LinearMap.map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hrq
      have hV : (r : ℂ) • (fun i : I => (z i : ℂ)) ∈ V := by
        have hEq : (r : ℂ) • (fun i : I => (z i : ℂ)) =
            (fun i : I => (((r • z) i : ℤ) : ℂ)) := by
          funext i
          simp
        rw [hEq]
        exact hrq
      have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr
      have hzV : (fun i : I => (z i : ℂ)) ∈ V := by
        have hinv := V.smul_mem (r : ℂ)⁻¹ hV
        rwa [inv_smul_smul₀ hrC] at hinv
      exact (Submodule.Quotient.mk_eq_zero M).mpr hzV
  obtain ⟨n, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := Q)
  choose e he using fun j : Fin n => M.mkQ_surjective (b j)
  let s : Q →ₗ[ℤ] (I → ℤ) := b.constr ℤ e
  have hs : M.mkQ.comp s = LinearMap.id := by
    refine b.ext fun j => ?_
    simp [s, he j]
  let p : (I → ℤ) →ₗ[ℤ] (I → ℤ) := LinearMap.id - s.comp M.mkQ
  have hp_mem : ∀ z : I → ℤ, p z ∈ M := by
    intro z
    rw [← Submodule.ker_mkQ M, LinearMap.mem_ker]
    have hcomp : M.mkQ (s (M.mkQ z)) = M.mkQ z := by
      have h1 := LinearMap.congr_fun hs (M.mkQ z)
      simpa only [LinearMap.comp_apply, LinearMap.id_apply] using h1
    dsimp only [p]
    rw [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub, hcomp, sub_self]
  let π : (I → ℤ) →ₗ[ℤ] M := p.codRestrict M hp_mem
  refine ⟨π, fun m => ?_⟩
  apply Subtype.ext
  have hm0 : M.mkQ (m : I → ℤ) = 0 := (Submodule.Quotient.mk_eq_zero M).mpr m.2
  change p (m : I → ℤ) = (m : I → ℤ)
  dsimp only [p]
  rw [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, hm0, map_zero, sub_zero]

private lemma extend_algHom_to_complex
    (K : IntermediateField ℚ (algebraicClosure ℚ ℂ)) (τ : K →ₐ[ℚ] ℂ) :
    ∃ σ : algebraicClosure ℚ ℂ →+* ℂ, ∀ y : K, σ (y : algebraicClosure ℚ ℂ) = τ y := by
  obtain ⟨φ, hφ⟩ :=
    IsAlgClosed.surjective_domRestrict_of_isAlgebraic
      (K := ℚ) (L := K) (M := ℂ) (E := algebraicClosure ℚ ℂ) τ
  refine ⟨φ.toRingHom, fun y => ?_⟩
  have hy := AlgHom.congr_fun hφ y
  rw [← hy]
  rfl

private lemma exists_nonzero_int_vec_of_galois_mem {I : Type*} [Fintype I] [DecidableEq I]
    (V : Submodule ℂ (I → ℂ)) (u : I → algebraicClosure ℚ ℂ)
    (hu : ∀ σ : algebraicClosure ℚ ℂ →+* ℂ, σ ∘ u ∈ V)
    {i₀ : I} (hi₀ : u i₀ ≠ 0) :
    ∃ z : I → ℤ, z ≠ 0 ∧ (fun i => (z i : ℂ)) ∈ V := by
  let A := algebraicClosure ℚ ℂ
  let v : I → A := fun i => u i * (u i₀)⁻¹
  have hv0 : v i₀ = 1 := mul_inv_cancel₀ hi₀
  have hv_mem : ∀ σ : A →+* ℂ, σ ∘ v ∈ V := by
    intro σ
    have hEq : σ ∘ v = (σ (u i₀))⁻¹ • (σ ∘ u) := by
      funext i
      simp [v, mul_comm]
    rw [hEq]
    exact V.smul_mem _ (hu σ)
  let K : IntermediateField ℚ A := IntermediateField.adjoin ℚ (Set.range v)
  have : Finite (Set.range v) := Set.finite_range v
  have : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_adjoin (fun _ _ => Algebra.IsIntegral.isIntegral _)
  let vK : I → K := fun i => ⟨v i, IntermediateField.subset_adjoin ℚ (Set.range v) ⟨i, rfl⟩⟩
  have hvK0 : vK i₀ = 1 := Subtype.ext hv0
  let r : I → ℚ := fun i => Algebra.trace ℚ K (vK i)
  have hr_trace : ∀ i : I, (r i : ℂ) = ∑ τ : (K →ₐ[ℚ] ℂ), τ (vK i) := by
    intro i
    exact trace_eq_sum_embeddings (K := ℚ) (L := K) (E := ℂ) (x := vK i)
  have hne_emb : Nonempty (K →ₐ[ℚ] ℂ) := ⟨IsAlgClosed.lift (R := ℚ) (S := K) (M := ℂ)⟩
  have hr0_ne : r i₀ ≠ 0 := by
    intro h0
    have hsum := hr_trace i₀
    rw [h0, Rat.cast_zero, hvK0] at hsum
    simp only [map_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum
    have hpos : 0 < Fintype.card (K →ₐ[ℚ] ℂ) := Fintype.card_pos
    have hne : ((Fintype.card (K →ₐ[ℚ] ℂ) : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    exact hne hsum.symm
  choose σ_ext hσ_ext using fun τ : (K →ₐ[ℚ] ℂ) => extend_algHom_to_complex K τ
  have hrV : (fun i : I => (r i : ℂ)) ∈ V := by
    have hEq : (fun i : I => (r i : ℂ)) = ∑ τ : (K →ₐ[ℚ] ℂ), (σ_ext τ ∘ v) := by
      funext i
      rw [hr_trace i, Finset.sum_apply]
      refine Finset.sum_congr rfl fun τ _ => ?_
      exact (hσ_ext τ (vK i)).symm
    rw [hEq]
    exact V.sum_mem fun τ _ => hv_mem (σ_ext τ)
  let N : ℕ := ∏ j : I, (r j).den
  have hN_pos : 0 < N := Finset.prod_pos fun j _ => (r j).pos
  let z : I → ℤ := fun i => (r i).num * ((∏ j ∈ Finset.univ.erase i, (r j).den : ℕ) : ℤ)
  have hz_eq : ∀ i : I, (z i : ℚ) = (N : ℚ) * r i := by
    intro i
    have hN_split : N = (r i).den * ∏ j ∈ Finset.univ.erase i, (r j).den :=
      (Finset.mul_prod_erase Finset.univ (fun j => (r j).den) (Finset.mem_univ i)).symm
    dsimp only [z]
    push_cast
    rw [hN_split]
    push_cast
    have hden : r i * ((r i).den : ℚ) = ((r i).num : ℚ) := Rat.mul_den_eq_num (r i)
    linear_combination (∏ x ∈ Finset.univ.erase i, ((r x).den : ℚ)) * hden.symm
  have hz_ne : z ≠ 0 := by
    intro hz0
    have hzi0 : z i₀ = 0 := congr_fun hz0 i₀
    have hq0 : (z i₀ : ℚ) = 0 := by exact_mod_cast hzi0
    rw [hz_eq i₀] at hq0
    have hN_ne : (N : ℚ) ≠ 0 := by exact_mod_cast hN_pos.ne'
    exact hr0_ne ((mul_eq_zero.mp hq0).resolve_left hN_ne)
  have hzV : (fun i : I => (z i : ℂ)) ∈ V := by
    have hEq : (fun i : I => (z i : ℂ)) = (N : ℂ) • (fun i : I => (r i : ℂ)) := by
      funext i
      have h1 : ((z i : ℚ) : ℂ) = (((N : ℚ) * r i : ℚ) : ℂ) := by rw [hz_eq i]
      push_cast at h1
      simpa only [Pi.smul_apply, smul_eq_mul] using h1
    rw [hEq]
    exact V.smul_mem (N : ℂ) hrV
  exact ⟨z, hz_ne, hzV⟩

private lemma prod_lt_one_of_nonempty {α : Type*} [DecidableEq α] {s : Finset α}
    (hs : s.Nonempty) {f : α → ℝ} (h0 : ∀ a ∈ s, 0 ≤ f a) (h1 : ∀ a ∈ s, f a < 1) :
    ∏ a ∈ s, f a < 1 := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa only [Finset.prod_singleton] using h1 a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
    rw [Finset.prod_cons]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_cons_self a t)
    have ha1 : f a < 1 := h1 a (Finset.mem_cons_self a t)
    have ht1 : ∏ x ∈ t, f x < 1 :=
      ih (fun x hx => h0 x (Finset.mem_cons_of_mem hx))
         (fun x hx => h1 x (Finset.mem_cons_of_mem hx))
    have ht0 : 0 ≤ ∏ x ∈ t, f x :=
      Finset.prod_nonneg fun x hx => h0 x (Finset.mem_cons_of_mem hx)
    nlinarith

private lemma eq_zero_of_isIntegral_of_norm_lt_one (β : algebraicClosure ℚ ℂ)
    (hβ : IsIntegral ℤ β)
    (hbound : ∀ σ : algebraicClosure ℚ ℂ →+* ℂ, ‖σ β‖ < 1) :
    β = 0 := by
  let A := algebraicClosure ℚ ℂ
  let K : IntermediateField ℚ A := IntermediateField.adjoin ℚ ({β} : Set A)
  have : Finite ({β} : Set A) := Set.finite_singleton β
  have : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_adjoin (fun _ _ => Algebra.IsIntegral.isIntegral _)
  let βK : K := ⟨β, IntermediateField.subset_adjoin ℚ ({β} : Set A) (Set.mem_singleton β)⟩
  have hβK : IsIntegral ℤ βK := by
    rcases hβ with ⟨P, hPmonic, hPeval⟩
    refine ⟨P, hPmonic, ?_⟩
    apply FaithfulSMul.algebraMap_injective K A
    rw [map_zero, Polynomial.hom_eval₂]
    have hcomp : (algebraMap K A).comp (algebraMap ℤ K) = algebraMap ℤ A := by
      ext n
      simp
    rw [hcomp]
    exact hPeval
  have hnorm_int : IsIntegral ℤ (Algebra.norm ℚ βK) := Algebra.isIntegral_norm ℚ hβK
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (m : ℚ) = Algebra.norm ℚ βK := by
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hnorm_int
    exact ⟨m, by simpa using hm⟩
  have hprod : (m : ℂ) = ∏ τ : (K →ₐ[ℚ] ℂ), τ βK := by
    have h1 := Algebra.norm_eq_prod_embeddings ℚ ℂ βK
    rw [← hm] at h1
    simpa using h1
  have hne_emb : Nonempty (K →ₐ[ℚ] ℂ) := ⟨IsAlgClosed.lift (R := ℚ) (S := K) (M := ℂ)⟩
  choose σ_ext hσ_ext using fun τ : (K →ₐ[ℚ] ℂ) => extend_algHom_to_complex K τ
  have hnorm_lt : ‖(m : ℂ)‖ < 1 := by
    classical
    rw [hprod, norm_prod]
    refine prod_lt_one_of_nonempty Finset.univ_nonempty
      (fun _ _ => norm_nonneg _) (fun τ _ => ?_)
    have hEq : τ βK = σ_ext τ β := (hσ_ext τ βK).symm
    rw [hEq]
    exact hbound (σ_ext τ)
  have habs_lt : |(m : ℝ)| < 1 := by
    have hnorm_eq : ‖(m : ℂ)‖ = |(m : ℝ)| := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hm_abs : |m| < 1 := by exact_mod_cast habs_lt
  have hm0 : m = 0 := by
    rcases abs_cases m with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  have hnorm0 : Algebra.norm ℚ βK = 0 := by
    rw [← hm, hm0, Int.cast_zero]
  have hβK0 : βK = 0 := Algebra.norm_eq_zero_iff.mp hnorm0
  exact congr_arg Subtype.val hβK0

private lemma fixed_by_int_projection {I : Type*} [Fintype I] [DecidableEq I]
    (S : Submodule ℂ (I → ℂ))
    (P : I → I → ℤ)
    (hP_col : ∀ j : I, (fun i : I => (P i j : ℂ)) ∈ S)
    (hP_on_S : ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ S → ∀ i : I, ∑ j : I, P i j * z j = z i)
    (x : I → algebraicClosure ℚ ℂ)
    (hx_S : ∀ σ : algebraicClosure ℚ ℂ →+* ℂ, σ ∘ x ∈ S) :
    ∀ i : I, x i = ∑ j : I, (P i j : algebraicClosure ℚ ℂ) * x j := by
  let A := algebraicClosure ℚ ℂ
  have hP_idem : ∀ i k : I, ∑ j : I, P i j * P j k = P i k :=
    fun i k => hP_on_S (fun r => P r k) (hP_col k) i
  let u : I → A := fun i => x i - ∑ j : I, (P i j : A) * x j
  have hu_zero : ∀ i : I, u i = 0 := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨i₀, hi₀⟩
    let V : Submodule ℂ (I → ℂ) :=
      { carrier := { w : I → ℂ | w ∈ S ∧ ∀ i : I, ∑ j : I, (P i j : ℂ) * w j = 0 }
        zero_mem' := ⟨S.zero_mem, fun _ => by simp⟩, add_mem' := fun {a b} ha hb => ⟨S.add_mem ha.1 hb.1, fun i => by
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha.2 i, hb.2 i, add_zero]⟩
        smul_mem' := fun c {a} ha => ⟨S.smul_mem c ha.1, fun i => by
          have hEq : (∑ j : I, (P i j : ℂ) * (c * a j)) =
              c * (∑ j : I, (P i j : ℂ) * a j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
          simp only [Pi.smul_apply, smul_eq_mul, hEq, ha.2 i, mul_zero]⟩ }
    have hu_V : ∀ σ : A →+* ℂ, σ ∘ u ∈ V := by
      intro σ
      refine ⟨?_, ?_⟩
      · have hEq : σ ∘ u = (σ ∘ x) - ∑ j : I, σ (x j) • (fun i : I => (P i j : ℂ)) := by
          funext i
          simp [u, mul_comm]
        rw [hEq]
        exact S.sub_mem (hx_S σ) (S.sum_mem fun j _ => S.smul_mem (σ (x j)) (hP_col j))
      · intro i
        dsimp only [Function.comp_apply]
        have hstep : ∑ k : I, (P i k : ℂ) * σ (u k) =
            (∑ k : I, (P i k : ℂ) * σ (x k)) -
              ∑ j : I, (∑ k : I, (P i k : ℂ) * (P k j : ℂ)) * σ (x j) := by
          simp only [u, map_sub, map_sum, map_mul, map_intCast, mul_sub, Finset.sum_sub_distrib]
          congr 1
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          ring
        rw [hstep]
        have hidemC : ∀ j : I, ∑ k : I, (P i k : ℂ) * (P k j : ℂ) = (P i j : ℂ) := by
          intro j
          have h1 := congr_arg (Int.cast : ℤ → ℂ) (hP_idem i j)
          push_cast at h1
          exact h1
        simp_rw [hidemC, sub_self]
    obtain ⟨z, hz_ne, hzV⟩ := exists_nonzero_int_vec_of_galois_mem V u hu_V hi₀
    apply hz_ne
    funext i
    have h1 : (∑ j : I, P i j * z j : ℤ) = z i := hP_on_S z hzV.1 i
    have h2C : ∑ j : I, (P i j : ℂ) * (z j : ℂ) = 0 := hzV.2 i
    have h2 : (∑ j : I, P i j * z j : ℤ) = 0 := by
      apply Int.cast_injective (α := ℂ)
      push_cast
      exact h2C
    rw [← h1, h2, Pi.zero_apply]
  exact fun i => sub_eq_zero.mp (hu_zero i)

private lemma dot_P_eq {I : Type*} [Fintype I] {R : Type*} [CommRing R]
    (f : I → ℤ) (P : I → I → ℤ) (w : I → R)
    (hw : ∀ i : I, w i = ∑ j : I, (P i j : R) * w j) :
    ∑ i : I, (f i : R) * w i = ∑ j : I, ((dotProduct f (fun i => P i j) : ℤ) : R) * w j := by
  have h1 : (∑ i : I, (f i : R) * w i) =
      ∑ i : I, ∑ j : I, (f i : R) * ((P i j : R) * w j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hw i, Finset.mul_sum]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [dotProduct, Int.cast_sum, Int.cast_mul, Finset.sum_mul, mul_assoc]

private lemma vanish_algebraic_core {I : Type*} [Fintype I]
    {A : Type*} [CommRing A]
    (f : I → ℤ) (g : I → ℝ) (P : I → I → ℤ)
    (D Q : ℤ) (hD : 0 < D) (hQ : 0 < Q)
    (H B : ℝ) (hH : 0 < H)
    (hgap : (Fintype.card I : ℝ) * H * B < D)
    (hg_bound : ∀ i : I, |g i| ≤ (Q : ℝ) * H)
    (hf_col : ∀ j : I, ((dotProduct f (fun i => P i j) : ℤ) : ℝ) =
      dotProduct g (fun i => (P i j : ℝ)))
    (hdiv_col : ∀ j : I, ∃ n : ℤ, dotProduct f (fun i => P i j) = Q * D * n)
    (x : I → A)
    (hx_eq : ∀ i : I, x i = ∑ j : I, (P i j : A) * x j)
    (hx_int : ∀ i : I, IsIntegral ℤ (x i))
    (hx_bound : ∀ (σ : A →+* ℂ) (i : I), ‖σ (x i)‖ ≤ B) :
    ∃ β : A, dotProduct (fun i : I => (f i : A)) x = ((Q * D : ℤ) : A) * β ∧
      IsIntegral ℤ β ∧ ∀ σ : A →+* ℂ, ‖σ β‖ < 1 := by
  choose n_col hn_col using hdiv_col
  let β : A := ∑ j : I, (n_col j : A) * x j
  have hdot_eq : dotProduct (fun i : I => (f i : A)) x = ((Q * D : ℤ) : A) * β := by
    change (∑ i : I, (f i : A) * x i) = ((Q * D : ℤ) : A) * β
    rw [dot_P_eq f P x hx_eq]
    simp_rw [hn_col]
    dsimp only [β]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Int.cast_mul, mul_assoc]
  have hβ_int : IsIntegral ℤ β := by
    change β ∈ integralClosure ℤ A
    exact (integralClosure ℤ A).sum_mem fun j _ =>
      (integralClosure ℤ A).mul_mem (isIntegral_intCast (n_col j)) (hx_int j)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  refine ⟨β, hdot_eq, hβ_int, fun σ => ?_⟩
  have hσx : ∀ i : I, σ (x i) = ∑ j : I, (P i j : ℂ) * σ (x j) := by
    intro i
    have hi := congr_arg σ (hx_eq i)
    simpa only [map_sum, map_mul, map_intCast] using hi
  have hσ_alpha : ((Q * D : ℤ) : ℂ) * σ β = ∑ i : I, (g i : ℂ) * σ (x i) := by
    have h1 := congr_arg σ hdot_eq
    simp only [dotProduct, map_sum, map_mul, map_intCast] at h1
    rw [← h1, dot_P_eq f P (fun i => σ (x i)) hσx]
    have hrhs : (∑ i : I, (g i : ℂ) * σ (x i)) =
        ∑ j : I, (∑ i : I, (g i : ℂ) * (P i j : ℂ)) * σ (x j) := by
      have hstep : (∑ i : I, (g i : ℂ) * σ (x i)) =
          ∑ i : I, ∑ j : I, (g i : ℂ) * ((P i j : ℂ) * σ (x j)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hσx i, Finset.mul_sum]
      rw [hstep, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Finset.sum_mul, mul_assoc]
    rw [hrhs]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hfg_j := congr_arg (Complex.ofReal : ℝ → ℂ) (hf_col j)
    simp only [dotProduct, Complex.ofReal_intCast, Complex.ofReal_sum,
      Complex.ofReal_mul] at hfg_j
    dsimp only [dotProduct]
    rw [hfg_j]
  have hQD_pos : (0 : ℝ) < (Q : ℝ) * (D : ℝ) := mul_pos hQ_pos hD_pos
  have hnorm_QD : ((Q : ℝ) * (D : ℝ)) * ‖σ β‖ = ‖∑ i : I, (g i : ℂ) * σ (x i)‖ := by
    have h1 := congr_arg (‖·‖) hσ_alpha
    rw [norm_mul, Int.cast_mul, norm_mul, ← Complex.ofReal_intCast Q,
      ← Complex.ofReal_intCast D, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hQ_pos.le, Real.norm_of_nonneg hD_pos.le] at h1
    exact h1
  have hsum_bound : ‖∑ i : I, (g i : ℂ) * σ (x i)‖ < (Q : ℝ) * (D : ℝ) := by
    calc
      ‖∑ i : I, (g i : ℂ) * σ (x i)‖
        ≤ ∑ i : I, ‖(g i : ℂ) * σ (x i)‖ := norm_sum_le _ _
      _ = ∑ i : I, |g i| * ‖σ (x i)‖ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ _i : I, ((Q : ℝ) * H) * B := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul (hg_bound i) (hx_bound σ i) (norm_nonneg _)
            (mul_nonneg hQ_pos.le hH.le)
      _ = (Q : ℝ) * ((Fintype.card I : ℝ) * H * B) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ < (Q : ℝ) * (D : ℝ) := mul_lt_mul_of_pos_left hgap hQ_pos
  have hlt : ((Q : ℝ) * (D : ℝ)) * ‖σ β‖ < ((Q : ℝ) * (D : ℝ)) * 1 := by
    rw [mul_one, hnorm_QD]
    exact hsum_bound
  exact lt_of_mul_lt_mul_left hlt hQD_pos.le

private lemma vanish_on_bounded_integral {I : Type*} [Fintype I] [DecidableEq I]
    (S : Submodule ℂ (I → ℂ))
    (f : I → ℤ) (g : I → ℝ)
    (D Q : ℤ) (hD : 0 < D) (hQ : 0 < Q)
    (H B : ℝ) (hH : 0 < H)
    (hgap : (Fintype.card I : ℝ) * H * B < D)
    (hg_bound : ∀ i : I, |g i| ≤ (Q : ℝ) * H)
    (hf_on_S : ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ S →
      ((dotProduct f z : ℤ) : ℝ) = dotProduct g (fun i => (z i : ℝ)))
    (hS_div : ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ S → ∃ n : ℤ, dotProduct f z = Q * D * n)
    (x : I → algebraicClosure ℚ ℂ)
    (hx_int : ∀ i : I, IsIntegral ℤ (x i))
    (hx_bound : ∀ (σ : algebraicClosure ℚ ℂ →+* ℂ) (i : I), ‖σ (x i)‖ ≤ B)
    (hx_S : ∀ σ : algebraicClosure ℚ ℂ →+* ℂ, σ ∘ x ∈ S) :
    dotProduct (fun i : I => (f i : algebraicClosure ℚ ℂ)) x = 0 := by
  obtain ⟨π_S, hπ_S⟩ := exists_intSubmodule_retraction S
  let col : I → intSubmodule S := fun j => π_S (Pi.single j 1)
  let P : I → I → ℤ := fun i j => (col j).1 i
  have hP_col : ∀ j : I, (fun i : I => (P i j : ℂ)) ∈ S := fun j => (col j).2
  have hP_on_S : ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ S →
      ∀ i : I, ∑ j : I, P i j * z j = z i := by
    intro z hzS i
    let π_i : (I → ℤ) →ₗ[ℤ] ℤ :=
      (LinearMap.proj i).comp ((intSubmodule S).subtype.comp π_S)
    have hz_sum : z = ∑ j : I, z j • Pi.single j (1 : ℤ) := by
      funext k
      simp [Pi.single_apply]
    have h2 : (π_S z).1 i = ∑ j : I, P i j * z j := by
      change π_i z = ∑ j : I, P i j * z j
      conv_lhs => rw [hz_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [LinearMap.map_smul, smul_eq_mul, mul_comm]
      rfl
    rw [← h2, hπ_S ⟨z, hzS⟩]
  have hx_eq : ∀ i : I, x i = ∑ j : I, (P i j : algebraicClosure ℚ ℂ) * x j :=
    fixed_by_int_projection S P hP_col hP_on_S x hx_S
  obtain ⟨β, hdot_eq, hβ_int, hβ_norm⟩ :=
    vanish_algebraic_core f g P D Q hD hQ H B hH hgap hg_bound
      (fun j => hf_on_S (col j).1 (col j).2)
      (fun j => hS_div (col j).1 (col j).2)
      x hx_eq hx_int hx_bound
  have hβ0 : β = 0 := eq_zero_of_isIntegral_of_norm_lt_one β hβ_int hβ_norm
  rw [hdot_eq, hβ0, mul_zero]

private lemma main_thm {I : Type} [Fintype I] [DecidableEq I]
    (hyp2 : ∀ {ι : Type} [Fintype ι] (Γ : Submodule ℤ (ι → ℝ)) (x : ι → ℝ) (H : ℝ),
      0 < H →
      (∀ y : ι → ℝ, (∀ i, |y i| ≤ H) → (∀ z ∈ Γ, ∃ n : ℤ, dotProduct y z = n) →
        ∃ n : ℤ, |dotProduct y x - n| ≤ 1 / 8) →
      ∃ z ∈ Γ, ‖z - x‖ ≤ (Fintype.card ι : ℝ) ^ 2 / H)
    (S T : Submodule ℂ (I → ℂ)) (sub : S ≤ T) (Y : I → ℝ)
    (D Q : ℤ) (hD : 0 < D) (hQ : 0 < Q) (H B : ℝ) (hH : 0 < H)
    (hgap : (Fintype.card I : ℝ) * H * B < D)
    (hfar : ¬ ∃ z d : I → ℤ, (fun i => (z i : ℂ)) ∈ S ∧ (fun i => (d i : ℂ)) ∈ T ∧
      ∀ i, |Y i - z i / D - Q * d i| ≤ (Fintype.card I : ℝ) ^ 2 / H) :
    ∃ (f : I → ℤ) (g : I → ℝ),
      (∀ i, |g i| ≤ Q * H) ∧
      dotProduct g Y ≠ 0 ∧
      (∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ T →
        ((dotProduct f z : ℤ) : ℝ) = dotProduct g (fun i => (z i : ℝ))) ∧
      ∀ x : I → algebraicClosure ℚ ℂ,
        (∀ i, IsIntegral ℤ (x i)) →
        (∀ (σ : algebraicClosure ℚ ℂ →+* ℂ) i, ‖σ (x i)‖ ≤ B) →
        (∀ σ : algebraicClosure ℚ ℂ →+* ℂ, σ ∘ x ∈ S) →
        dotProduct (fun i => (f i : algebraicClosure ℚ ℂ)) x = 0 := by
  let MS := intSubmodule S
  let MT := intSubmodule T
  let Φ : (MS × MT) →ₗ[ℤ] (I → ℝ) :=
    { toFun := fun p i => (p.1.1 i : ℝ) / (D : ℝ) + (Q : ℝ) * (p.2.1 i : ℝ)
      map_add' := fun p₁ p₂ => by
        funext i
        change (((p₁.1.1 i + p₂.1.1 i : ℤ) : ℝ) / (D : ℝ) +
          (Q : ℝ) * ((p₁.2.1 i + p₂.2.1 i : ℤ) : ℝ)) =
          ((p₁.1.1 i : ℝ) / (D : ℝ) + (Q : ℝ) * (p₁.2.1 i : ℝ)) +
            ((p₂.1.1 i : ℝ) / (D : ℝ) + (Q : ℝ) * (p₂.2.1 i : ℝ))
        push_cast
        ring
      map_smul' := fun c p => by
        funext i
        have h1 : (c • p).1.1 i = c * p.1.1 i := rfl
        have h2 : (c • p).2.1 i = c * p.2.1 i := rfl
        simp only [RingHom.id_apply, Pi.smul_apply, zsmul_eq_mul, h1, h2, Int.cast_mul]
        ring }
  let Γ : Submodule ℤ (I → ℝ) := LinearMap.range Φ
  have hnot_close : ¬ ∃ w ∈ Γ, ‖w - Y‖ ≤ (Fintype.card I : ℝ) ^ 2 / H := by
    rintro ⟨w, ⟨⟨z, d⟩, rfl⟩, hnorm⟩
    apply hfar
    refine ⟨z.1, d.1, z.2, d.2, fun i => ?_⟩
    have hi : ‖(Φ (z, d) - Y) i‖ ≤ ‖Φ (z, d) - Y‖ := norm_le_pi_norm (Φ (z, d) - Y) i
    have hi' : |Y i - (z.1 i : ℝ) / (D : ℝ) - (Q : ℝ) * (d.1 i : ℝ)| = ‖(Φ (z, d) - Y) i‖ := by
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Real.norm_eq_abs]
      rw [← abs_neg]
      congr 1
      ring
    rw [hi']
    exact hi.trans hnorm
  have hnot_dual : ¬ (∀ y : I → ℝ, (∀ i, |y i| ≤ H) →
      (∀ w ∈ Γ, ∃ n : ℤ, dotProduct y w = n) →
      ∃ n : ℤ, |dotProduct y Y - n| ≤ 1 / 8) :=
    fun hall => hnot_close (hyp2 Γ Y H hH hall)
  push Not at hnot_dual
  rcases hnot_dual with ⟨y, hy_bound, hy_int, hy_far⟩
  let g : I → ℝ := fun i => (Q : ℝ) * y i
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hg_bound : ∀ i : I, |g i| ≤ (Q : ℝ) * H := by
    intro i
    dsimp only [g]
    rw [abs_mul, abs_of_pos hQ_pos]
    exact mul_le_mul_of_nonneg_left (hy_bound i) hQ_pos.le
  have hg_Y : dotProduct g Y ≠ 0 := by
    have hEq : dotProduct g Y = (Q : ℝ) * dotProduct y Y := by
      simp only [dotProduct, g, mul_assoc, ← Finset.mul_sum]
    rw [hEq]
    refine mul_ne_zero hQ_pos.ne' ?_
    intro hyY0
    have h0 := hy_far 0
    rw [hyY0, Int.cast_zero, sub_zero, abs_zero] at h0
    norm_num at h0
  have hT_int : ∀ m : MT, ∃ n : ℤ, dotProduct g (fun i => (m.1 i : ℝ)) = (n : ℝ) := by
    intro m
    have hw_mem : Φ (0, m) ∈ Γ := ⟨(0, m), rfl⟩
    obtain ⟨n, hn⟩ := hy_int (Φ (0, m)) hw_mem
    refine ⟨n, ?_⟩
    have hEq : dotProduct g (fun i => (m.1 i : ℝ)) = dotProduct y (Φ (0, m)) := by
      simp only [dotProduct, g, Φ, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_zero,
        Pi.zero_apply, Int.cast_zero, zero_div, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hEq, hn]
  choose φ_fun hφ_fun using hT_int
  let φ_T : MT →ₗ[ℤ] ℤ :=
    { toFun := φ_fun
      map_add' := fun m₁ m₂ => by
        apply Int.cast_injective (α := ℝ)
        rw [Int.cast_add, ← hφ_fun, ← hφ_fun, ← hφ_fun]
        simp only [dotProduct, Submodule.coe_add, Pi.add_apply, Int.cast_add, mul_add,
          Finset.sum_add_distrib]
      map_smul' := fun c m => by
        apply Int.cast_injective (α := ℝ)
        simp only [RingHom.id_apply, smul_eq_mul, Int.cast_mul, ← hφ_fun]
        simp only [dotProduct, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, Int.cast_mul]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring }
  obtain ⟨π_T, hπ_T⟩ := exists_intSubmodule_retraction T
  let ψ : (I → ℤ) →ₗ[ℤ] ℤ := φ_T.comp π_T
  let f : I → ℤ := fun i => ψ (Pi.single i 1)
  have hψ_dot : ∀ z : I → ℤ, ψ z = dotProduct f z := by
    intro z
    have hz_sum : z = ∑ i : I, z i • Pi.single i (1 : ℤ) := by
      funext i
      simp [Pi.single_apply]
    conv_lhs => rw [hz_sum]
    rw [map_sum]
    simp only [dotProduct, f, map_smul, smul_eq_mul, mul_comm]
  have hf_on_T : ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ T →
      ((dotProduct f z : ℤ) : ℝ) = dotProduct g (fun i => (z i : ℝ)) := by
    intro z hzT
    rw [← hψ_dot z]
    let m : MT := ⟨z, hzT⟩
    have hπ : π_T z = m := hπ_T m
    change ((φ_fun (π_T z) : ℤ) : ℝ) = dotProduct g (fun i => (z i : ℝ))
    rw [hπ, ← hφ_fun m]
  have hf_on_S : ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ S →
      ((dotProduct f z : ℤ) : ℝ) = dotProduct g (fun i => (z i : ℝ)) :=
    fun z hzS => hf_on_T z (sub hzS)
  have hS_div : ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ S →
      ∃ n : ℤ, dotProduct f z = Q * D * n := by
    intro z hzS
    let mS : MS := ⟨z, hzS⟩
    have hw_mem : Φ (mS, 0) ∈ Γ := ⟨(mS, 0), rfl⟩
    obtain ⟨n, hn⟩ := hy_int (Φ (mS, 0)) hw_mem
    refine ⟨n, ?_⟩
    apply Int.cast_injective (α := ℝ)
    rw [hf_on_S z hzS]
    have hEq : dotProduct g (fun i => (z i : ℝ)) =
        ((Q : ℝ) * (D : ℝ)) * dotProduct y (Φ (mS, 0)) := by
      simp only [dotProduct, g, Φ, mS, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_zero,
        Pi.zero_apply, Int.cast_zero, mul_zero, add_zero]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hd : (D : ℝ) * ((z i : ℝ) / (D : ℝ)) = (z i : ℝ) := mul_div_cancel₀ _ hD_pos.ne'
      linear_combination -(Q : ℝ) * y i * hd
    rw [hEq, hn]
    push_cast
    ring
  refine ⟨f, g, hg_bound, hg_Y, hf_on_T, fun x hx_int hx_bound hx_S => ?_⟩
  exact vanish_on_bounded_integral
    S f g D Q hD hQ H B hH hgap hg_bound hf_on_S hS_div x hx_int hx_bound hx_S

end ClosureMeshSeparateRestrictedProof

theorem Conjectures.Bsd.ClosureMeshSeparateRestricted : (by classical exact ∀ {I : Type} [Fintype I], (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Γ : Submodule ℤ E) (x : E) (H : ℝ), 0 < H → (∀ y : E, ‖y‖ ≤ H → (∀ z ∈ Γ, ∃ n : ℤ, inner ℝ y z = n) → ∃ n : ℤ, |inner ℝ y x - n| ≤ 1/8) → ∃ z ∈ Γ, ‖z - x‖ ≤ (Module.finrank ℝ E : ℝ)^2 / H) → (∀ {ι : Type} [Fintype ι] (Γ : Submodule ℤ (ι → ℝ)) (x : ι → ℝ) (H : ℝ), 0 < H → (∀ y : ι → ℝ, (∀ i, |y i| ≤ H) → (∀ z ∈ Γ, ∃ n : ℤ, dotProduct y z = n) → ∃ n : ℤ, |dotProduct y x - n| ≤ 1/8) → ∃ z ∈ Γ, ‖z - x‖ ≤ (Fintype.card ι : ℝ)^2 / H) → (∀ {ι κ : Type} [Fintype ι] [Fintype κ] (X : Matrix ι κ ℂ) (y : ι → ℂ) (B ε : ℝ), 0 < B → 0 < ε → (∀ p : ι → ℂ, (∀ i, ∃ a b : ℤ, p i = (a : ℂ) + (b : ℂ) * Complex.I) → (∀ i, ε * ‖p i‖ ≤ 100 * ((Fintype.card ι : ℝ)+1)^3) → (∀ j, B * ‖(Matrix.vecMul p X) j‖ ≤ 100 * ((Fintype.card ι : ℝ)+1)^3) → dotProduct p y = 0) → ∃ z : κ → ℂ, (∀ j, ‖z j‖ ≤ B) ∧ ∀ i, ∃ g : ℂ, (∃ a b : ℤ, g = (a : ℂ) + (b : ℂ) * Complex.I) ∧ ‖y i - (Matrix.mulVec X z) i - g‖ ≤ ε) → ∀ (S T : Submodule ℂ (I → ℂ)) (sub : S ≤ T) (Y : I → ℝ) (D Q : ℤ) (hD : 0 < D) (hQ : 0 < Q) (H B : ℝ) (hH : 0 < H) (hgap : (Fintype.card I : ℝ) * H * B < D) (hfar : ¬ ∃ z d : I → ℤ, (fun i => (z i : ℂ)) ∈ S ∧ (fun i => (d i : ℂ)) ∈ T ∧ ∀ i, |Y i - z i / D - Q * d i| ≤ (Fintype.card I : ℝ)^2/H), ∃ (f : I → ℤ) (g : I → ℝ), (∀ i, |g i| ≤ Q * H) ∧ dotProduct g Y ≠ 0 ∧ (∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ T → ((dotProduct f z : ℤ) : ℝ) = dotProduct g (fun i => (z i : ℝ))) ∧ ∀ x : I → algebraicClosure ℚ ℂ, (∀ i, IsIntegral ℤ (x i)) → (∀ (σ : algebraicClosure ℚ ℂ →+* ℂ) i, ‖σ (x i)‖ ≤ B) → (∀ σ : algebraicClosure ℚ ℂ →+* ℂ, σ ∘ x ∈ S) → dotProduct (fun i => (f i : algebraicClosure ℚ ℂ)) x = 0) := by
  classical
  intro I _ _ hyp2 _ S T sub Y D Q hD hQ H B hH hgap hfar
  exact ClosureMeshSeparateRestrictedProof.main_thm
    hyp2 S T sub Y D Q hD hQ H B hH hgap hfar
