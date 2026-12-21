import Mathlib

open Polynomial

namespace QDT2

variable {F : Type} [Field F]

lemma sm_poly (N : F[X]) (k : ℕ)
    (h : (algebraMap F[X] (RatFunc F) N) * ((algebraMap F[X] (RatFunc F) X)⁻¹)^k = 0 ∨
         RatFunc.intDegree ((algebraMap F[X] (RatFunc F) N) * ((algebraMap F[X] (RatFunc F) X)⁻¹)^k) < 0) :
    N ∈ degreeLT F k := by
  rw [mem_degreeLT]
  by_cases hN : N = 0
  · simp [hN]
  have hinj := IsFractionRing.injective F[X] (RatFunc F)
  have hu : (algebraMap F[X] (RatFunc F) X) ≠ 0 := by
    intro h0; apply X_ne_zero (R := F); apply hinj; simpa using h0
  have hNr : algebraMap F[X] (RatFunc F) N ≠ 0 := by
    intro h0; apply hN; apply hinj; simpa using h0
  rcases h with h | h
  · exfalso; exact mul_ne_zero hNr (pow_ne_zero _ (inv_ne_zero hu)) h
  · rw [RatFunc.intDegree_mul hNr (pow_ne_zero _ (inv_ne_zero hu)), inv_pow, RatFunc.intDegree_inv,
      ← map_pow, RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial, natDegree_X_pow] at h
    rw [degree_eq_natDegree hN]
    exact_mod_cast (by omega : N.natDegree < k)

lemma lead_kill (k : ℕ) (E W : F[X]) (hE : E ∈ degreeLT F k)
    (h : (X^k + E) * W ∈ degreeLT F k) : W = 0 := by
  by_contra hW
  rw [mem_degreeLT] at hE h
  have hd : (X^k + E : F[X]).degree = k := by
    rw [degree_add_eq_left_of_degree_lt] <;> simp [hE]
  have hne : (X^k + E : F[X]) ≠ 0 := by
    intro h0; rw [h0] at hd; simp at hd
  have hn : (X^k + E : F[X]).natDegree = k := natDegree_eq_of_degree_eq_some hd
  have hprod : (X^k + E) * W ≠ 0 := mul_ne_zero hne hW
  rw [degree_eq_natDegree hprod, natDegree_mul hne hW, hn] at h
  have : k + W.natDegree < k := by exact_mod_cast h
  omega

lemma xk_kill (k : ℕ) (W : F[X]) (h : X^k * W ∈ degreeLT F k) : W = 0 :=
  lead_kill k 0 W (Submodule.zero_mem _) (by simpa using h)

noncomputable def PP (k : ℕ) (s : F) (v : Fin k → F) : F[X] := ∑ i : Fin k, C (s * v i) * X^(k - 1 - (i:ℕ))

lemma PP_mem (k : ℕ) (s : F) (v : Fin k → F) : PP k s v ∈ degreeLT F k := by
  unfold PP
  refine Submodule.sum_mem _ (fun i _ => ?_)
  rw [mem_degreeLT]
  refine lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) ?_
  have := i.2
  exact_mod_cast (by omega : k - 1 - (i:ℕ) < k)

lemma PP_coeff (k : ℕ) (s : F) (v : Fin k → F) (i : Fin k) :
    (PP k s v).coeff (k - 1 - (i:ℕ)) = s * v i := by
  unfold PP
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
  · simp only [coeff_C_mul_X_pow, ite_true]
  · intro j _ hj
    rw [coeff_C_mul, coeff_X_pow]
    have : k - 1 - (i:ℕ) ≠ k - 1 - (j:ℕ) := by
      have := i.2; have := j.2
      intro h; apply hj; ext; omega
    simp [this]
  · simp

lemma PP_inj (k : ℕ) (s : F) (hs : s ≠ 0) (v w : Fin k → F) (h : PP k s v = PP k s w) : v = w := by
  funext i
  have := PP_coeff k s v i
  rw [h, PP_coeff] at this
  exact (mul_left_cancel₀ hs this).symm

lemma row_inj (k : ℕ) (Pa Pb Pb' α β γ δ α' β' δ' : F[X])
    (hPb : Pb ∈ degreeLT F k) (hPb' : Pb' ∈ degreeLT F k)
    (hdet : α * δ - β * γ = 1) (hdet' : α' * δ' - β' * γ = 1)
    (h1 : (α - 1) * X^k - Pa * γ ∈ degreeLT F k) (h1' : (α' - 1) * X^k - Pa * γ ∈ degreeLT F k)
    (h2 : α * X^k * Pb + β * (X^k * X^k) - Pa * γ * Pb - Pa * δ * X^k ∈ degreeLT F k)
    (h2' : α' * X^k * Pb' + β' * (X^k * X^k) - Pa * γ * Pb' - Pa * δ' * X^k ∈ degreeLT F k) :
    Pb = Pb' ∧ α = α' ∧ β = β' ∧ δ = δ' := by
  have ha : α' - α = 0 := xk_kill k _ (by
    have := Submodule.sub_mem _ h1' h1
    convert this using 1; ring)
  have ha' : α' = α := by linear_combination ha
  subst ha'
  set η := δ * β' - β * δ' with hη
  have hδ : δ' = δ + γ * η := by rw [hη]; linear_combination (-δ') * hdet + δ * hdet'
  have hβ : β' = β + α' * η := by rw [hη]; linear_combination (-β') * hdet + β * hdet'
  have hW : Pb' - Pb + η * X^k = 0 := by
    apply lead_kill k ((α' - 1) * X^k - Pa * γ) _ h1
    have := Submodule.sub_mem _ h2' h2
    convert this using 1
    rw [hδ, hβ]; ring
  have hη0 : η = 0 := xk_kill k _ (by
    have := Submodule.sub_mem _ hPb hPb'
    convert this using 1; linear_combination hW)
  refine ⟨?_, rfl, ?_, ?_⟩
  · rw [hη0] at hW; linear_combination -hW
  · rw [hβ, hη0]; ring
  · rw [hδ, hη0]; ring

lemma col_inj (k : ℕ) (Pa Pa' Pb α β γ δ α' β' δ' : F[X])
    (hPa : Pa ∈ degreeLT F k) (hPa' : Pa' ∈ degreeLT F k)
    (hdet : α * δ - β * γ = 1) (hdet' : α' * δ' - β' * γ = 1)
    (h4 : γ * Pb + (δ - 1) * X^k ∈ degreeLT F k) (h4' : γ * Pb + (δ' - 1) * X^k ∈ degreeLT F k)
    (h2 : α * X^k * Pb + β * (X^k * X^k) - Pa * γ * Pb - Pa * δ * X^k ∈ degreeLT F k)
    (h2' : α' * X^k * Pb + β' * (X^k * X^k) - Pa' * γ * Pb - Pa' * δ' * X^k ∈ degreeLT F k) :
    Pa = Pa' ∧ α = α' ∧ β = β' ∧ δ = δ' := by
  have hd : δ' - δ = 0 := xk_kill k _ (by
    have := Submodule.sub_mem _ h4' h4
    convert this using 1; ring)
  have hd' : δ' = δ := by linear_combination hd
  subst hd'
  set η := α * β' - α' * β with hη
  have hα : α' = α + η * γ := by rw [hη]; linear_combination (-α') * hdet + α * hdet'
  have hβ : β' = β + η * δ' := by rw [hη]; linear_combination (-β') * hdet + β * hdet'
  have hW : η * X^k - (Pa' - Pa) = 0 := by
    have h0 := lead_kill k (γ * Pb + (δ' - 1) * X^k) (η * X^k - (Pa' - Pa)) h4
    apply h0
    have := Submodule.sub_mem _ h2' h2
    convert this using 1
    rw [hα, hβ]; ring
  have hη0 : η = 0 := xk_kill k _ (by
    have := Submodule.sub_mem _ hPa' hPa
    convert this using 1; linear_combination hW)
  refine ⟨?_, ?_, ?_, rfl⟩
  · rw [hη0] at hW; linear_combination hW
  · rw [hα, hη0]; ring
  · rw [hβ, hη0]; ring


noncomputable def tt : RatFunc F := (algebraMap (Polynomial F) (RatFunc F) Polynomial.X)⁻¹

noncomputable def xx (k : ℕ) (v : Fin k → F) : RatFunc F :=
  ∑ i : Fin k, algebraMap (Polynomial F) (RatFunc F) (Polynomial.C (v i)) * tt^((i:ℕ)+1)

noncomputable def test (k : ℕ) (s : F) (v : Fin k → F) : Matrix (Fin 2) (Fin 2) (RatFunc F) :=
  !![tt^k, algebraMap (Polynomial F) (RatFunc F) (Polynomial.C s) * xx k v; 0, 1]

abbrev Sg (Q : F[X]) (A B : Matrix (Fin 2) (Fin 2) (RatFunc F)) : Type :=
  {g : Matrix (Fin 2) (Fin 2) (Polynomial F) //
          g.det = 1 ∧ Q ∣ g 1 0 ∧
          ∀ i j : Fin 2, let x := (A⁻¹ * (g.map (algebraMap (Polynomial F) (RatFunc F))) * B - 1) i j
                         x = 0 ∨ RatFunc.intDegree x < 0}

lemma u_ne : (algebraMap F[X] (RatFunc F) X) ≠ 0 := by
  intro h0; apply X_ne_zero (R := F); apply IsFractionRing.injective F[X] (RatFunc F); simpa using h0

lemma ut (k : ℕ) : (algebraMap F[X] (RatFunc F) X)^k * (tt (F := F))^k = 1 := by
  unfold tt; rw [← mul_pow, mul_inv_cancel₀ u_ne, one_pow]

lemma ut' (k : ℕ) : (RatFunc.X : RatFunc F)^k * (tt (F := F))^k = 1 := by
  have := ut (F := F) k; simpa using this

lemma y_eq (k : ℕ) (s : F) (v : Fin k → F) :
    algebraMap F[X] (RatFunc F) (C s) * xx k v = algebraMap F[X] (RatFunc F) (PP k s v) * tt^k := by
  unfold xx PP
  rw [Finset.mul_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hi := i.2
  have hsplit : (tt (F := F))^k = tt^(k-1-(i:ℕ)) * tt^((i:ℕ)+1) := by
    rw [← pow_add]; congr 1; omega
  have h1 := ut (F := F) (k-1-(i:ℕ))
  rw [hsplit]
  simp only [map_mul, map_pow]
  linear_combination (-(algebraMap F[X] (RatFunc F) (C s) * algebraMap F[X] (RatFunc F) (C (v i)) * tt^((i:ℕ)+1))) * h1

lemma test_inv (k : ℕ) (y : RatFunc F) :
    (!![tt^k, y; 0, 1] : Matrix (Fin 2) (Fin 2) (RatFunc F))⁻¹ =
      !![(algebraMap F[X] (RatFunc F) X)^k, -(y * (algebraMap F[X] (RatFunc F) X)^k); 0, 1] := by
  apply Matrix.inv_eq_left_inv
  have h := ut' (F := F) k
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | linear_combination h | ring

lemma extract (k : ℕ) (s : F) (a b : Fin k → F) (g : Matrix (Fin 2) (Fin 2) F[X])
    (h : ∀ i j : Fin 2, let x := ((test k s a)⁻¹ * (g.map (algebraMap (Polynomial F) (RatFunc F))) * test k s b - 1) i j
                   x = 0 ∨ RatFunc.intDegree x < 0) :
    (g 0 0 - 1) * X^k - PP k s a * g 1 0 ∈ degreeLT F k ∧
    g 0 0 * X^k * PP k s b + g 0 1 * (X^k * X^k) - PP k s a * g 1 0 * PP k s b - PP k s a * g 1 1 * X^k ∈ degreeLT F k ∧
    g 1 0 ∈ degreeLT F k ∧
    g 1 0 * PP k s b + (g 1 1 - 1) * X^k ∈ degreeLT F k := by
  have hu := ut (F := F) k
  have hA : test k s a = !![tt^k, algebraMap F[X] (RatFunc F) (PP k s a) * tt^k; 0, 1] := by
    unfold test; rw [y_eq]
  have hB : test k s b = !![tt^k, algebraMap F[X] (RatFunc F) (PP k s b) * tt^k; 0, 1] := by
    unfold test; rw [y_eq]
  have hu' := ut' (F := F) k
  have hAi : (test k s a)⁻¹ = !![(algebraMap F[X] (RatFunc F) X)^k, -(algebraMap F[X] (RatFunc F) (PP k s a)); 0, 1] := by
    rw [hA, test_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp
    linear_combination (algebraMap F[X] (RatFunc F) (PP k s a)) * hu'
  rw [hAi, hB] at h
  have e00 : ((!![(algebraMap F[X] (RatFunc F)) X ^ k, -(algebraMap F[X] (RatFunc F)) (PP k s a); 0, 1] * g.map (algebraMap F[X] (RatFunc F)) * !![tt^k, (algebraMap F[X] (RatFunc F)) (PP k s b) * tt^k; 0, 1] : Matrix (Fin 2) (Fin 2) (RatFunc F)) - 1) 0 0
      = (algebraMap F[X] (RatFunc F)) ((g 0 0 - 1) * X^k - PP k s a * g 1 0) * tt^k := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
    linear_combination hu'
  have e01 : ((!![(algebraMap F[X] (RatFunc F)) X ^ k, -(algebraMap F[X] (RatFunc F)) (PP k s a); 0, 1] * g.map (algebraMap F[X] (RatFunc F)) * !![tt^k, (algebraMap F[X] (RatFunc F)) (PP k s b) * tt^k; 0, 1] : Matrix (Fin 2) (Fin 2) (RatFunc F)) - 1) 0 1
      = (algebraMap F[X] (RatFunc F)) (g 0 0 * X^k * PP k s b + g 0 1 * (X^k * X^k) - PP k s a * g 1 0 * PP k s b - PP k s a * g 1 1 * X^k) * tt^k := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
    linear_combination ((algebraMap F[X] (RatFunc F)) (PP k s a) * (algebraMap F[X] (RatFunc F)) (g 1 1) - RatFunc.X ^ k * (algebraMap F[X] (RatFunc F)) (g 0 1)) * hu'
  have e10 : ((!![(algebraMap F[X] (RatFunc F)) X ^ k, -(algebraMap F[X] (RatFunc F)) (PP k s a); 0, 1] * g.map (algebraMap F[X] (RatFunc F)) * !![tt^k, (algebraMap F[X] (RatFunc F)) (PP k s b) * tt^k; 0, 1] : Matrix (Fin 2) (Fin 2) (RatFunc F)) - 1) 1 0
      = (algebraMap F[X] (RatFunc F)) (g 1 0) * tt^k := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  have e11 : ((!![(algebraMap F[X] (RatFunc F)) X ^ k, -(algebraMap F[X] (RatFunc F)) (PP k s a); 0, 1] * g.map (algebraMap F[X] (RatFunc F)) * !![tt^k, (algebraMap F[X] (RatFunc F)) (PP k s b) * tt^k; 0, 1] : Matrix (Fin 2) (Fin 2) (RatFunc F)) - 1) 1 1
      = (algebraMap F[X] (RatFunc F)) (g 1 0 * PP k s b + (g 1 1 - 1) * X^k) * tt^k := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
    linear_combination (1 - (algebraMap F[X] (RatFunc F)) (g 1 1)) * hu'
  have h00 := h 0 0
  have h01 := h 0 1
  have h10 := h 1 0
  have h11 := h 1 1
  dsimp only at h00 h01 h10 h11
  rw [e00] at h00
  rw [e01] at h01
  rw [e10] at h10
  rw [e11] at h11
  exact ⟨sm_poly _ _ h00, sm_poly _ _ h01, sm_poly _ _ h10, sm_poly _ _ h11⟩


lemma divQ_eq (Q : F[X]) (hQ : Q.Monic) (γ : F[X]) (hd : Q ∣ γ) : Q * (γ /ₘ Q) = γ := by
  have := modByMonic_add_div γ Q
  rw [(modByMonic_eq_zero_iff_dvd hQ).mpr hd, zero_add] at this
  exact this

lemma divQ_mem (Q : F[X]) (hQ : Q.Monic) (k : ℕ) (γ : F[X]) (hd : Q ∣ γ) (hγ : γ ∈ degreeLT F k) :
    γ /ₘ Q ∈ degreeLT F (k - Q.natDegree) := by
  have he := divQ_eq Q hQ γ hd
  rw [mem_degreeLT] at hγ ⊢
  by_cases hm : γ /ₘ Q = 0
  · rw [hm]; simp
  have hγ0 : γ ≠ 0 := by rw [← he]; exact mul_ne_zero hQ.ne_zero hm
  rw [degree_eq_natDegree hγ0] at hγ
  rw [degree_eq_natDegree hm]
  have h1 := natDegree_mul hQ.ne_zero hm
  rw [he] at h1
  have : γ.natDegree < k := by exact_mod_cast hγ
  exact_mod_cast (by omega : (γ /ₘ Q).natDegree < k - Q.natDegree)

lemma card_LT (n : ℕ) [Fintype F] : Nat.card (degreeLT F n) = Fintype.card F ^ n := by
  rw [Nat.card_congr (degreeLTEquiv F n).toEquiv, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_fin]

lemma row_bound [Fintype F] (Q : F[X]) (hQ : Q.Monic) (k : ℕ) (s : F) (hs : s ≠ 0) (a : Fin k → F) :
    ∑ b : Fin k → F, Nat.card (Sg Q (test k s a) (test k s b)) ≤ Fintype.card F ^ (k - Q.natDegree) := by
  let T := Σ b : Fin k → F, Sg Q (test k s a) (test k s b)
  let φ : T → degreeLT F (k - Q.natDegree) := fun p =>
    ⟨p.2.1 1 0 /ₘ Q, divQ_mem Q hQ k _ p.2.2.2.1 (extract k s a p.1 p.2.1 p.2.2.2.2).2.2.1⟩
  have hφ : Function.Injective φ := by
    rintro ⟨b, g, hg⟩ ⟨b', g', hg'⟩ hEq
    simp only [φ, Subtype.mk.injEq] at hEq
    have hγ : g 1 0 = g' 1 0 := by
      rw [← divQ_eq Q hQ _ hg.2.1, ← divQ_eq Q hQ _ hg'.2.1, hEq]
    obtain ⟨e1, e2, -, -⟩ := extract k s a b g hg.2.2
    obtain ⟨e1', e2', -, -⟩ := extract k s a b' g' hg'.2.2
    have hdet := hg.1
    rw [Matrix.det_fin_two] at hdet
    have hdet' := hg'.1
    rw [Matrix.det_fin_two] at hdet'
    rw [← hγ] at e1' e2' hdet'
    obtain ⟨hP, h00, h01, h11⟩ := row_inj k (PP k s a) (PP k s b) (PP k s b') (g 0 0) (g 0 1) (g 1 0)
      (g 1 1) (g' 0 0) (g' 0 1) (g' 1 1) (PP_mem k s b) (PP_mem k s b') (by linear_combination hdet)
      (by linear_combination hdet') e1 e1' e2 e2'
    have hb : b = b' := PP_inj k s hs b b' hP
    subst hb
    have hgg : g = g' := by
      refine Matrix.ext (fun i j => ?_); fin_cases i <;> fin_cases j
      · exact h00
      · exact h01
      · exact hγ
      · exact h11
    subst hgg
    rfl
  have : Finite (degreeLT F (k - Q.natDegree)) := Finite.of_equiv _ (degreeLTEquiv F _).toEquiv.symm
  have : Finite T := Finite.of_injective φ hφ
  have : ∀ b, Finite (Sg Q (test k s a) (test k s b)) := fun b =>
    Finite.of_injective (fun g => (⟨b, g⟩ : T)) (fun x y h => by simpa using h)
  have h1 : Nat.card T = ∑ b, Nat.card (Sg Q (test k s a) (test k s b)) := Nat.card_sigma
  have h2 : Nat.card T ≤ Nat.card (degreeLT F (k - Q.natDegree)) := Nat.card_le_card_of_injective φ hφ
  rw [card_LT] at h2
  omega

lemma col_bound [Fintype F] (Q : F[X]) (hQ : Q.Monic) (k : ℕ) (s : F) (hs : s ≠ 0) (b : Fin k → F) :
    ∑ a : Fin k → F, Nat.card (Sg Q (test k s a) (test k s b)) ≤ Fintype.card F ^ (k - Q.natDegree) := by
  let T := Σ a : Fin k → F, Sg Q (test k s a) (test k s b)
  let φ : T → degreeLT F (k - Q.natDegree) := fun p =>
    ⟨p.2.1 1 0 /ₘ Q, divQ_mem Q hQ k _ p.2.2.2.1 (extract k s p.1 b p.2.1 p.2.2.2.2).2.2.1⟩
  have hφ : Function.Injective φ := by
    rintro ⟨a, g, hg⟩ ⟨a', g', hg'⟩ hEq
    simp only [φ, Subtype.mk.injEq] at hEq
    have hγ : g 1 0 = g' 1 0 := by
      rw [← divQ_eq Q hQ _ hg.2.1, ← divQ_eq Q hQ _ hg'.2.1, hEq]
    obtain ⟨-, e2, -, e4⟩ := extract k s a b g hg.2.2
    obtain ⟨-, e2', -, e4'⟩ := extract k s a' b g' hg'.2.2
    have hdet := hg.1
    rw [Matrix.det_fin_two] at hdet
    have hdet' := hg'.1
    rw [Matrix.det_fin_two] at hdet'
    rw [← hγ] at e4' e2' hdet'
    obtain ⟨hP, h00, h01, h11⟩ := col_inj k (PP k s a) (PP k s a') (PP k s b) (g 0 0) (g 0 1) (g 1 0)
      (g 1 1) (g' 0 0) (g' 0 1) (g' 1 1) (PP_mem k s a) (PP_mem k s a') (by linear_combination hdet)
      (by linear_combination hdet') e4 e4' e2 e2'
    have ha : a = a' := PP_inj k s hs a a' hP
    subst ha
    have hgg : g = g' := by
      refine Matrix.ext (fun i j => ?_); fin_cases i <;> fin_cases j
      · exact h00
      · exact h01
      · exact hγ
      · exact h11
    subst hgg
    rfl
  have : Finite (degreeLT F (k - Q.natDegree)) := Finite.of_equiv _ (degreeLTEquiv F _).toEquiv.symm
  have : Finite T := Finite.of_injective φ hφ
  have : ∀ a, Finite (Sg Q (test k s a) (test k s b)) := fun a =>
    Finite.of_injective (fun g => (⟨a, g⟩ : T)) (fun x y h => by simpa using h)
  have h1 : Nat.card T = ∑ a, Nat.card (Sg Q (test k s a) (test k s b)) := Nat.card_sigma
  have h2 : Nat.card T ≤ Nat.card (degreeLT F (k - Q.natDegree)) := Nat.card_le_card_of_injective φ hφ
  rw [card_LT] at h2
  omega

lemma quad_bound {I : Type} [Fintype I] (n : I → I → ℕ) (C : ℝ) (z : I → ℂ)
    (hrow : ∀ a, (∑ b, (n a b : ℝ)) ≤ C) (hcol : ∀ b, (∑ a, (n a b : ℝ)) ≤ C) :
    |(∑ a, ∑ b, (n a b : ℂ) * starRingEnd ℂ (z a) * z b).re| ≤ C * ∑ v, ‖z v‖^2 := by
  have A1 : ∑ a, ∑ b, (n a b : ℝ) * ‖z a‖^2 ≤ C * ∑ v, ‖z v‖^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun a _ => ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow a) (sq_nonneg _)
  have A2 : ∑ a, ∑ b, (n a b : ℝ) * ‖z b‖^2 ≤ C * ∑ v, ‖z v‖^2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum (fun b _ => ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hcol b) (sq_nonneg _)
  calc |(∑ a, ∑ b, (n a b : ℂ) * starRingEnd ℂ (z a) * z b).re|
      ≤ ‖∑ a, ∑ b, (n a b : ℂ) * starRingEnd ℂ (z a) * z b‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ a, ∑ b, ‖(n a b : ℂ) * starRingEnd ℂ (z a) * z b‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => norm_sum_le _ _)
    _ = ∑ a, ∑ b, (n a b : ℝ) * (‖z a‖ * ‖z b‖) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_conj]; ring
    _ ≤ ∑ a, ∑ b, ((n a b : ℝ) * ‖z a‖^2 + (n a b : ℝ) * ‖z b‖^2) / 2 := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        have hn : (0:ℝ) ≤ n a b := Nat.cast_nonneg _
        nlinarith [mul_nonneg hn (sq_nonneg (‖z a‖ - ‖z b‖))]
    _ = ((∑ a, ∑ b, (n a b : ℝ) * ‖z a‖^2) + ∑ a, ∑ b, (n a b : ℝ) * ‖z b‖^2) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_add_distrib, Finset.sum_div]
    _ ≤ C * ∑ v, ‖z v‖^2 := by linarith

lemma main_bound [Fintype F] (Q : F[X]) (hQ : Q.Monic) (k : ℕ) (s : F) (hs : s ≠ 0)
    (z : (Fin k → F) → ℂ) :
    |(∑ a : Fin k → F, ∑ b : Fin k → F,
        (Nat.card (Sg Q (test k s a) (test k s b)) : ℂ) * starRingEnd ℂ (z a) * z b).re|
      ≤ (Fintype.card F : ℝ) ^ (((k - Q.natDegree : ℕ) : ℝ)) * ∑ v, ‖z v‖^2 := by
  rw [Real.rpow_natCast]
  apply quad_bound (fun a b => Nat.card (Sg Q (test k s a) (test k s b)))
  · intro a
    have := row_bound Q hQ k s hs a
    exact_mod_cast this
  · intro b
    have := col_bound Q hQ k s hs b
    exact_mod_cast this

end QDT2

theorem Conjectures.TwinPrimes.OddtwinCuspTesterPeriodization : (
by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F],
      Odd (Fintype.card F) →
      let q : ℝ := (Fintype.card F : ℝ)
      let rat := algebraMap (Polynomial F) (RatFunc F)
      let t := (rat Polynomial.X)⁻¹
      let Mat := Matrix (Fin 2) (Fin 2) (RatFunc F)
      let N := fun (Q : Polynomial F) (A B : Mat) =>
        Nat.card {g : Matrix (Fin 2) (Fin 2) (Polynomial F) //
          g.det = 1 ∧ Q ∣ g 1 0 ∧
          ∀ i j : Fin 2, let x := (A⁻¹ * (g.map rat) * B - 1) i j
                         x = 0 ∨ RatFunc.intDegree x < 0}
      let G := fun (I : Type) [Fintype I] (Q : Polynomial F) (A : I → Mat) (z : I → ℂ) =>
        |(∑ a : I, ∑ b : I, (N Q (A a) (A b) : ℂ) * starRingEnd ℂ (z a) * z b).re|
      let x := fun (k : ℕ) (v : Fin k → F) => ∑ i : Fin k, rat (Polynomial.C (v i)) * t^((i:ℕ)+1)
      let test := fun (k : ℕ) (s : F) (v : Fin k → F) =>
        !![t^k, rat (Polynomial.C s) * x k v; 0, 1]
      ∀ (Q : Polynomial F), Q.Monic → ∀ (i : ℕ) (s : F), s ≠ 0 →
        ∀ z : (Fin i → F) → ℂ,
        G _ Q (test i s) z ≤ q ^ (((i-Q.natDegree : ℕ) : ℝ)) * ∑ v, ‖z v‖^2
) := by
  intro F _ _ _ q rat t Mat N G x test Q hQ i s hs z
  exact QDT2.main_bound Q hQ i s hs z
