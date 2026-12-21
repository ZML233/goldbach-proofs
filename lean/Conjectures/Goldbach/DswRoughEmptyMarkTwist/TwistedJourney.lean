import Mathlib
import Conjectures.Goldbach.DswRoughEmptyMarkTwist.TwistedOrbit

section

open OddCarrier Polynomial Finset Filter
open scoped Classical

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

namespace DswRoughEmpty

noncomputable section

open OddGoldbach OddGoldbach.Critical OddGoldbach.Pattern.Unmarked

theorem prune_general {D C V W : Poly} {m a r U k : ℕ}
    (hd_irr : Irreducible D) (hv : V ≠ 0) (hV : V.natDegree < U) (hw : W ≠ 0)
    (hm : 3 * a ≤ m)
    (hd : ∀ x ∈ vectors m, (linearCrit D C V x).natDegree ≤ r * a)
    (he : 2 * k * (a + 1 + W.natDegree) ≤ 𝓺 ^ (U / 3))
    (hl : 𝓺 ^ m ≤ k * ((vectors m).filter fun x => regularSample D a (linearCrit D C V x) ∧
       ∃ P ∈ factors (linearCrit D C V x), U ≤ P.natDegree).card) :
    𝓺 ^ m ≤ 2 * k * ((vectors m).filter fun x => Clear D (linearCrit D C V x) W a r U).card := by
  let bad := repeated D C V m a U ∪ shared D C V W m a U
  let good := (vectors m).filter fun x => Clear D (linearCrit D C V x) W a r U
  have hb : 2 * k * bad.card ≤ 𝓺 ^ m := by
    apply (mul_le_mul_iff_right₀ (show (0 : ℕ) < 𝓺 ^ (U / 3) by have := order_pos; positivity)).mp
    rw [mul_left_comm]
    calc
      _ ≤ 2 * k * (𝓺 ^ m * (a + 1 + W.natDegree)) := by
        apply Nat.mul_le_mul_left
        rw [mul_add]
        refine (Nat.mul_le_mul_left _ (card_union_le _ _)).trans ?_
        rw [mul_add]
        exact Nat.add_le_add (repeated_count D C V U hm) (shared_count D C V U hw hm)
      _ ≤ _ := by rw [mul_left_comm, mul_comm (𝓺 ^ (U / 3))]; exact Nat.mul_le_mul_left _ he
  have hh := hl.trans (Nat.mul_le_mul_left _ ((card_le_card (t := good ∪ bad) (by
    intro x hx
    obtain ⟨hx, hr, hs⟩ := mem_filter.mp hx
    have hne : linearCrit D C V x ≠ 0 := by
      intro hz
      rw [hz] at hr
      exact hd_irr.not_isUnit (isCoprime_zero_right.mp hr.1)
    refine mem_union.mpr (or_iff_not_imp_right.mpr fun h => ?_)
    exact mem_filter.mpr ⟨hx, clear_of_outside hv hV hw hx hne (hd x hx) hr hs h⟩
    )).trans (card_union_le _ _)))
  change 𝓺 ^ m ≤ 2 * k * good.card
  nlinarith only [hh, hb]

theorem fixed_crit_general {F D : Poly} {N s : ℕ}
    (hF_deg : F.natDegree ≤ N) (hd : D ∈ primes s) (hnd : ¬ D ∣ F) :
    OddGoldbach.wronskian D F ≠ 0 ∧
      (OddGoldbach.wronskian D F).natDegree ≤ N + s := by
  obtain ⟨_, hi, hdeg⟩ := mem_primes.mp hd
  refine ⟨?_, wronskian_natDegree_le hdeg.le hF_deg⟩
  intro hz
  have hcop : IsCoprime D (derivative D) :=
    PerfectField.separable_iff_squarefree.mpr hi.squarefree
  have hdvd : D ∣ derivative D * F := by
    refine ⟨derivative F, ?_⟩
    unfold OddGoldbach.wronskian Polynomial.wronskian at hz
    linear_combination -hz
  exact hnd (hcop.dvd_of_dvd_mul_left hdvd)

structure TwistedSample (N s c T a r U H₀ k : ℕ) : Prop where
  degree : s + 𝓹 * c = N
  positive : 0 < r
  marks : Cost.Large r H₀ U
  total : N + s + 𝓹 * T ≤ H₀ * U
  aspect : N + s + 𝓹 * T ≤ r * (𝓹 * c - 𝓹)
  smooth : N + s + 𝓹 * T ≤ r * a
  room : Cost.baseLength r * U + 𝓹 ≤ 𝓹 * c
  cutoff : 5000 * U < s
  price : 𝓺 ^ 𝓹 * (Cost.marginalPrice r * H₀) ≤ k
  discard : 2 * k * (a + 1 + (N + s)) ≤ 𝓺 ^ (U / 3)
  margin : 𝓹 ≤ 𝓹 * c

namespace TwistedSample

variable {N s c T a r U H₀ k m h_K : ℕ} {F R I M B D A : Poly}
variable (q₀ : TwistedSample N s c T a r U H₀ k)

include q₀ in
theorem marked_from_monic_wronskian (hd : D ∈ primes s) (hi : M.Monic) (hI : I = M ^ 𝓹)
    (hr : 1 + 𝓹 + 𝓹 * T + I.natDegree ≤ U)
    (he : 1 + 𝓹 + I.natDegree ≤ 𝓹 * c) (hm : m + I.natDegree = N)
    (hK_lo : s + N - 𝓹 ≤ h_K) (hK_hi : h_K ≤ N + s + 𝓹 * T)
    (hA : monicAt h_K (OddGoldbach.wronskian D A)) :
    𝓺 ^ (m - 𝓹) ≤ Cost.marginalPrice r * H₀ *
      ((vectors (m - 𝓹)).filter fun g => regularMarked D a U (affineCritical D M A g)).card := by
  have hI' : I.natDegree = 𝓹 * M.natDegree := by rw [hI, natDegree_pow]
  have hs := q₀.degree
  have hcut := q₀.cutoff
  have htot := q₀.total
  have hasp := q₀.aspect
  have hsm := q₀.smooth
  have hrm := q₀.room
  have hmar := q₀.margin
  obtain ⟨hd₀, hd₁, hd₂⟩ := mem_primes.mp hd
  let d' := 𝓹 * c - I.natDegree - 𝓹 - 1
  let d_c := h_K - 2 * s
  let j_c := h_K - (s + N - 𝓹 - 1)
  have hd_eq : 2 * D.natDegree + d_c = h_K := by omega
  have hd_lo : 𝓹 * c - 𝓹 ≤ d_c := by omega
  have hj_le : j_c + 𝓹 * M.natDegree ≤ U := by omega
  have hscope : Cost.Scope r H₀ h_K d_c j_c M.natDegree (s - 1) a U := by
    refine ⟨hK_hi.trans htot, hK_hi.trans (hasp.trans (Nat.mul_le_mul_left r hd_lo)),
      hK_hi.trans hsm, hj_le, by omega, by omega⟩
  have hK_cart := cartier_wronskian D A
  have hMarg := Cost.marginal_marked q₀.positive q₀.marks hscope hd_eq hd₀ hd₁.squarefree hi
    (Pick.prime_rough hd (by omega)) hA hK_cart
  have hj_dc : j_c + 𝓹 * M.natDegree ≤ d_c := by omega
  have hd'_eq : d_c - j_c - 𝓹 * M.natDegree = d' := by omega
  have hmid : h_K - j_c - 𝓹 * M.natDegree = 2 * D.natDegree + d' := by omega
  have hsub_le : (M ^ 𝓹).natDegree + (2 * D.natDegree + d') ≤ h_K := by
    rw [natDegree_pow]; omega
  have hunif := affine_uniform hd₀ hd₁.squarefree hi.ne_zero hA hsub_le (regularMarked D a U)
  have hfilt : ((criticalClass D (M ^ 𝓹) (OddGoldbach.wronskian D A) h_K
      (2 * D.natDegree + d')).filter (regularMarked D a U)) =
      (smoothClass D M (OddGoldbach.wronskian D A) h_K j_c a).filter (Cost.largeFactor U) := by
    rw [← hmid]
    ext Y
    simp only [smoothClass, regularMarked, regularSample, mem_filter, and_assoc]
  rw [hfilt] at hunif
  have hcard_vec : (vectors (D.natDegree + d' + 1)).card =
      (criticalClass D (M ^ 𝓹) (OddGoldbach.wronskian D A) h_K
        (h_K - j_c - 𝓹 * M.natDegree)).card * 𝓺 ^ (d' / 𝓹 + 1) := by
    rw [card_vectors, Cost.full_class_count hd₀ hd₁.squarefree hi hd_eq hj_dc hA hK_cart, ← pow_add]
    exact congrArg (fun e : ℕ => 𝓺 ^ e) (by
      have := Nat.div_le_self d' 𝓹
      rw [hd'_eq]
      omega)
  have h1 : U * (vectors (D.natDegree + d' + 1)).card ≤
      Cost.marginalPrice r * h_K *
        ((vectors (D.natDegree + d' + 1)).filter fun g =>
          regularMarked D a U (affineCritical D M A g)).card := by
    rw [hunif, hcard_vec, ← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul_right _ hMarg
  have hlen_m : D.natDegree + d' + 1 = m - 𝓹 := by omega
  rw [hlen_m, card_vectors] at h1
  have h2 : Cost.marginalPrice r * h_K ≤ U * (Cost.marginalPrice r * H₀) := by
    calc
      Cost.marginalPrice r * h_K ≤ Cost.marginalPrice r * (H₀ * U) :=
        Nat.mul_le_mul_left _ hscope.total
      _ = U * (Cost.marginalPrice r * H₀) := by ring
  have hU_pos : 0 < U := by omega
  apply Nat.le_of_mul_le_mul_left _ hU_pos
  rw [← mul_assoc U]
  exact h1.trans (Nat.mul_le_mul_right _ h2)

include q₀ in
theorem marks_lower_general (hF_deg : F.natDegree ≤ N) (hd : D ∈ primes s)
    (hi : M.Monic) (hI : I = M ^ 𝓹)
    (_hb : B.Monic) (hB : B.natDegree ≤ T)
    (hr : 1 + 𝓹 + 𝓹 * T + I.natDegree ≤ U)
    (he : 1 + 𝓹 + I.natDegree ≤ 𝓹 * c) (hm : m + I.natDegree = N)
    (hR : R ∈ vectors I.natDegree) :
    𝓺 ^ m ≤ k * ((vectors m).filter fun x =>
      regularSample D a (linearCrit D (R + B ^ 𝓹 * F) (-I) x) ∧
      ∃ P ∈ factors (linearCrit D (R + B ^ 𝓹 * F) (-I) x), U ≤ P.natDegree).card := by
  have hI' : I.natDegree = 𝓹 * M.natDegree := by rw [hI, natDegree_pow]
  have hs := q₀.degree
  have hcut := q₀.cutoff
  have hmar := q₀.margin
  have hp_pos := char_pos
  have hp_ge := char_ge
  obtain ⟨hd₀, hd₁, hd₂⟩ := mem_primes.mp hd
  let A_raw := R + B ^ 𝓹 * F
  let K_raw := OddGoldbach.wronskian D A_raw
  have hA_deg : A_raw.natDegree ≤ N + 𝓹 * T := by
    have hR_deg : R.natDegree ≤ N := by
      by_cases hR0 : R = 0
      · rw [hR0, natDegree_zero]; exact Nat.zero_le _
      · have := short_degree hR hR0; omega
    have hBF_deg : (B ^ 𝓹 * F).natDegree ≤ N + 𝓹 * T := by
      refine natDegree_mul_le.trans ?_
      rw [natDegree_pow]
      have := Nat.mul_le_mul_left 𝓹 hB
      omega
    exact (natDegree_add_le R (B ^ 𝓹 * F)).trans (max_le (by omega) hBF_deg)
  have hK_deg : K_raw.natDegree ≤ N + s + 𝓹 * T := by
    dsimp only [K_raw]
    have h1 := wronskian_natDegree_le hd₂.le hA_deg
    omega
  have hm_ge : 𝓹 ≤ m := by omega
  have htarget_eq :
      ((vectors m).filter fun x =>
        regularSample D a (linearCrit D A_raw (-I) x) ∧
        ∃ P ∈ factors (linearCrit D A_raw (-I) x), U ≤ P.natDegree).card =
      ((vectors m).filter fun x => regularMarked D a U (linearCrit D A_raw (-I) x)).card := by
    congr 1
    ext x
    rw [mem_filter, mem_filter]
    rfl
  rw [htarget_eq]
  suffices hsub : 𝓺 ^ (m - 𝓹) ≤ Cost.marginalPrice r * H₀ *
      ((vectors m).filter fun x => regularMarked D a U (linearCrit D A_raw (-I) x)).card by
    calc
      𝓺 ^ m = 𝓺 ^ 𝓹 * 𝓺 ^ (m - 𝓹) := by rw [← pow_add, Nat.add_sub_of_le hm_ge]
      _ ≤ 𝓺 ^ 𝓹 * (Cost.marginalPrice r * H₀ *
          ((vectors m).filter fun x => regularMarked D a U (linearCrit D A_raw (-I) x)).card) :=
        Nat.mul_le_mul_left _ hsub
      _ = (𝓺 ^ 𝓹 * (Cost.marginalPrice r * H₀)) *
          ((vectors m).filter fun x => regularMarked D a U (linearCrit D A_raw (-I) x)).card := by
        ring
      _ ≤ _ := Nat.mul_le_mul_right _ q₀.price
  by_cases hcase : K_raw ≠ 0 ∧ s + N - 𝓹 ≤ K_raw.natDegree
  · -- Case I: K_raw already has large degree
    obtain ⟨hK_ne, hK_lo⟩ := hcase
    let u := K_raw.leadingCoeff
    have hu : u ≠ 0 := leadingCoeff_ne_zero.mpr hK_ne
    let A₁ := C u⁻¹ * A_raw
    have hK1_eq : OddGoldbach.wronskian D A₁ = C u⁻¹ * K_raw := wronskian_C_mul D A_raw u⁻¹
    have hK1_monic : monicAt K_raw.natDegree (OddGoldbach.wronskian D A₁) := by
      rw [hK1_eq]
      refine ⟨?_, natDegree_C_mul (inv_ne_zero hu)⟩
      rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hu]
    have hbase := q₀.marked_from_monic_wronskian hd hi hI hr he hm hK_lo hK_deg hK1_monic
    refine hbase.trans (Nat.mul_le_mul_left _ ?_)
    refine card_le_card_of_injOn (fun g => -(C u * g)) ?_ ?_
    · intro g hg
      obtain ⟨hg_vec, hg_mark⟩ := mem_filter.mp hg
      have hx_vec : -(C u * g) ∈ vectors m :=
        vectors_neg (scale_mem_vectors u (vector_raise hg_vec (Nat.sub_le m 𝓹)))
      refine mem_filter.mpr ⟨hx_vec, ?_⟩
      have hcrit : linearCrit D A_raw (-I) (-(C u * g)) = C u * affineCritical D M A₁ g := by
        rw [linearCrit, affineCritical, ← wronskian_C_mul, hI]
        congr 1
        dsimp only [A₁]
        have huu : C u * C u⁻¹ = (1 : Poly) := by rw [← C_mul, mul_inv_cancel₀ hu, C_1]
        linear_combination -A_raw * huu
      rw [hcrit]
      exact (regularMarked_C_mul hu).mpr hg_mark
    · intro g₁ _ g₂ _ heq
      have hneg := neg_injective heq
      exact mul_left_cancel₀ (C_ne_zero.mpr hu) hneg
  · -- Case II: K_raw has degree < s + N - p, add I * X ^ (s + p * c' + 1)
    have hK_lt : K_raw.degree < ((s + N - 𝓹 : ℕ) : WithBot ℕ) := by
      by_cases hK0 : K_raw = 0
      · rw [hK0, degree_zero]; exact WithBot.bot_lt_coe _
      · push Not at hcase
        rw [degree_eq_natDegree hK0]
        exact_mod_cast hcase hK0
    have hMc : M.natDegree + 1 ≤ c := by
      have h1 : 𝓹 * (M.natDegree + 1) ≤ 𝓹 * c := by rw [mul_add, mul_one]; omega
      exact Nat.le_of_mul_le_mul_left h1 hp_pos
    let c' := c - M.natDegree - 1
    let deg_shift := s + 𝓹 * c' + 1
    have hdeg_shift_lt : deg_shift < m := by
      have h1 : 𝓹 * (M.natDegree + c' + 1) = 𝓹 * c := by
        congr 1; unfold c'; omega
      rw [mul_add, mul_add, mul_one] at h1
      unfold deg_shift
      omega
    let A₂ := A_raw + I * (X : Poly) ^ deg_shift
    have hmon_shift : monicAt (s + N - 𝓹)
        (OddGoldbach.wronskian D (I * (X : Poly) ^ deg_shift)) := by
      rw [hI, extract]
      have hd_mon := diff_monic hd₀ (d := 𝓹 * c')
        (A := (X : Poly) ^ deg_shift)
        (by rw [hd₂]; exact monicAt_x deg_shift)
        (dvd_mul_right 𝓹 c')
      have hM_mon : monicAt (𝓹 * M.natDegree) (M ^ 𝓹) := ⟨hi.pow 𝓹, natDegree_pow M 𝓹⟩
      have hprod := monicAt_mul hM_mon hd_mon
      have hdeg_eq : 𝓹 * M.natDegree + (2 * D.natDegree + 𝓹 * c') = s + N - 𝓹 := by
        have h1 : 𝓹 * (M.natDegree + c' + 1) = 𝓹 * c := by
          congr 1; unfold c'; omega
        rw [mul_add, mul_add, mul_one] at h1
        omega
      rwa [hdeg_eq] at hprod
    have hK2_monic : monicAt (s + N - 𝓹) (OddGoldbach.wronskian D A₂) := by
      dsimp only [A₂]
      rw [wronskian_add, add_comm (OddGoldbach.wronskian D A_raw)]
      exact monicAt_add hmon_shift hK_lt
    have hbase := q₀.marked_from_monic_wronskian hd hi hI hr he hm
      le_rfl (by omega) hK2_monic
    refine hbase.trans (Nat.mul_le_mul_left _ ?_)
    refine card_le_card_of_injOn (fun g => -((X : Poly) ^ deg_shift) - g) ?_ ?_
    · intro g hg
      obtain ⟨hg_vec, hg_mark⟩ := mem_filter.mp hg
      have hX_mem : (X : Poly) ^ deg_shift ∈ vectors m := by
        rw [mem_vectors, degree_X_pow]
        exact_mod_cast hdeg_shift_lt
      have hx_vec : -((X : Poly) ^ deg_shift) - g ∈ vectors m := by
        rw [sub_eq_add_neg]
        exact vectors_add (vectors_neg hX_mem)
          (vectors_neg (vector_raise hg_vec (Nat.sub_le m 𝓹)))
      refine mem_filter.mpr ⟨hx_vec, ?_⟩
      have hcrit : linearCrit D A_raw (-I) (-((X : Poly) ^ deg_shift) - g) =
          affineCritical D M A₂ g := by
        rw [linearCrit, affineCritical, hI]
        congr 1
        dsimp only [A₂]
        rw [hI]
        ring
      rw [hcrit]
      exact hg_mark
    · intro g₁ _ g₂ _ heq
      have h1 : -g₁ = -g₂ := by
        have := congrArg (fun p => p + (X : Poly) ^ deg_shift) heq
        simpa [sub_eq_add_neg, add_assoc] using this
      exact neg_injective h1

include q₀ in
theorem marginal (hF_deg : F.natDegree ≤ N) (hd : D ∈ primes s) (hnd : ¬ D ∣ F)
    (hi : M.Monic) (hI : I = M ^ 𝓹)
    (_hb : B.Monic) (hB : B.natDegree ≤ T)
    (hr : 1 + 𝓹 + 𝓹 * T + I.natDegree ≤ U)
    (he : 1 + 𝓹 + I.natDegree ≤ 𝓹 * c) (hm : m + I.natDegree = N)
    (hR : R ∈ vectors I.natDegree) (ha : 3 * a ≤ m) :
    𝓺 ^ m ≤ 2 * k * ((vectors m).filter (event F R I B D a r U)).card := by
  have hs := q₀.degree
  have hI₀ : I ≠ 0 := by rw [hI]; exact (hi.pow 𝓹).ne_zero
  obtain ⟨_, hDirr, hd_deg⟩ := mem_primes.mp hd
  obtain ⟨hW_ne, hW_deg⟩ := fixed_crit_general hF_deg hd hnd
  have hcrit_deg : ∀ x ∈ vectors m, (linearCrit D (R + B ^ 𝓹 * F) (-I) x).natDegree ≤ r * a := by
    intro x hx
    have hR_deg : R.natDegree ≤ N := by
      by_cases hR0 : R = 0
      · rw [hR0, natDegree_zero]; exact Nat.zero_le _
      · have := short_degree hR hR0; omega
    have hBF_deg : (B ^ 𝓹 * F).natDegree ≤ N + 𝓹 * T := by
      refine natDegree_mul_le.trans ?_
      rw [natDegree_pow]
      have := Nat.mul_le_mul_left 𝓹 hB
      omega
    have hIx_deg : (-I * x).natDegree ≤ N := by
      by_cases hx0 : x = 0
      · rw [hx0, mul_zero, natDegree_zero]; exact Nat.zero_le _
      · have h1 := short_degree hx hx0
        refine natDegree_mul_le.trans ?_
        rw [natDegree_neg]
        omega
    have hsum_deg : (R + B ^ 𝓹 * F + -I * x).natDegree ≤ N + 𝓹 * T :=
      (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
        (max_le (by omega) hBF_deg)) (by omega))
    dsimp only [linearCrit]
    have h1 := wronskian_natDegree_le hd_deg.le hsum_deg
    have hsm := q₀.smooth
    omega
  exact prune_general hDirr (neg_ne_zero.mpr hI₀) (by rw [natDegree_neg]; omega) hW_ne ha
    hcrit_deg
    ((Nat.mul_le_mul_left (2 * k) (by omega : a + 1 + (OddGoldbach.wronskian D F).natDegree ≤
      a + 1 + (N + s))).trans q₀.discard)
    (q₀.marks_lower_general hF_deg hd hi hI _hb hB hr he hm hR)

end TwistedSample

theorem shift_low_general {I B F R C d : Poly} {N h : ℕ}
    (hF_deg : F.natDegree ≤ N) (hb : B.Monic) (hd : d.Monic)
    (hg : h + 3 + B.natDegree ≤ d.natDegree) (hi : I.natDegree ≤ N)
    (hr : R ∈ vectors I.natDegree) (he : R + B ^ 𝓹 * F = -(d ^ 𝓹 * C)) :
    C ∈ vectors (N - h) := by
  have hg' := Nat.mul_le_mul_left 𝓹 hg
  rw [mul_add, mul_add] at hg'
  have := Cost.scaled h
  have := Cost.scaled 3
  rw [← vector_mul (hd.pow 𝓹).ne_zero, mem_vectors, ← degree_neg (d ^ 𝓹 * C), ← he, natDegree_pow]
  apply (degree_add_le _ _).trans_lt
  apply max_lt
  · apply (mem_vectors.mp hr).trans_le
    exact_mod_cast (show I.natDegree ≤ 𝓹 * d.natDegree + (N - h) by omega)
  · by_cases hF0 : F = 0
    · rw [hF0, mul_zero, degree_zero]
      exact WithBot.bot_lt_coe _
    · rw [degree_eq_natDegree (mul_ne_zero (hb.pow _).ne_zero hF0),
        natDegree_mul (hb.pow _).ne_zero hF0, natDegree_pow]
      exact_mod_cast (show 𝓹 * B.natDegree + F.natDegree < 𝓹 * d.natDegree + (N - h) by omega)

theorem shift_pair_general {M L B E W F R : Poly} {N h : ℕ}
    (hm : M.Monic) (hF_deg : F.natDegree ≤ N) (hb : B.Monic)
    (hl : L.Monic) (hd : (E - B).Monic)
    (hg : h + 3 + B.natDegree ≤ (E - B).natDegree)
    (hp : (E - B) ^ 2 ∣ L) (hw : M * (E - B) ∣ W - E)
    (hi : (M * L ^ 𝓹).natDegree ≤ N)
    (hr : R ∈ vectors (M * L ^ 𝓹).natDegree) (hu : M * L ^ 𝓹 ∣ R + W ^ 𝓹 * F) :
    Nonempty (PairData M (M * L ^ 𝓹) F R B E h N) := by
  let d := E - B
  obtain ⟨V, hv⟩ := hp
  obtain ⟨t, ht⟩ := hw
  obtain ⟨y, hy⟩ := hu
  have hV : V.Monic := (hd.pow 2).of_mul_monic_left (by rw [← hv]; exact hl)
  let J := M * (d * V) ^ 𝓹
  have hJ : J.Monic := hm.mul ((hd.mul hV).pow 𝓹)
  have hdec : M * L ^ 𝓹 = J * d ^ 𝓹 := by
    rw [hv]; unfold J d
    rw [mul_pow (_ ^ 2) V, ← pow_mul, mul_comm 2 𝓹, pow_mul]
    simp only [mul_pow]; ring
  have hrad : M * L ^ 𝓹 ∣ J ^ 2 := by
    refine ⟨M * V ^ 𝓹, ?_⟩
    rw [hv]; unfold J d
    rw [mul_pow (_ ^ 2) V, ← pow_mul, mul_comm 2 𝓹, pow_mul]
    simp only [mul_pow]; ring
  have hw' : W - B = d * (1 + M * t) := by unfold d; linear_combination ht
  let C := (1 + M * t) ^ 𝓹 * F - J * y
  have hoff : R + B ^ 𝓹 * F = -(d ^ 𝓹 * C) := by
    have he := congrArg (fun x : Poly => x ^ 𝓹) hw'
    rw [sub_pow_char, mul_pow d] at he
    rw [hdec] at hy
    unfold C
    linear_combination hy - F * he
  have hres : M ∣ C - F := by
    refine ⟨M ^ (𝓹 - 1) * t ^ 𝓹 * F - (d * V) ^ 𝓹 * y, ?_⟩
    unfold C J
    rw [add_pow_char, one_pow, mul_pow M t, ← pow_pred M]
    ring
  exact ⟨⟨d, J, C, rfl, hd, (Nat.le_add_right _ _).trans hg, hJ, hdec, dvd_mul_right _ _, hrad,
    hoff, hres, shift_low_general hF_deg hb hd hg hi hr hoff⟩⟩

theorem family_exists_general (k : ℕ) (hk : 2 ≤ k) :
    ∃ a : ℕ, 1 ≤ a ∧ ∀ {M F : Poly} {h N T : ℕ}, M.Monic → F.natDegree ≤ N →
    a * (M.natDegree + h + 1) ≤ T → 10 * (𝓹 * T) + 10 ≤ N → Nonempty (Family M F h k N T) := by
  obtain ⟨a, ha, he⟩ := shift_prefix_exists (k - 1)
  refine ⟨a, ha, ?_⟩
  intro M F h N T hm hF_deg ht hn
  obtain ⟨b, L, p, hL⟩ := he (h := h) hm
  have hb := hL.trans ht
  have hM : M.natDegree + h + 1 ≤ T := (Nat.le_mul_of_pos_left _ ha).trans ht
  let I := M * L ^ 𝓹
  have hi : I.Monic := hm.mul (p.fixed.pow 𝓹)
  have hs : I.natDegree ≤ N := by
    rw [show I = M * L ^ 𝓹 from rfl, natDegree_mul hm.ne_zero (p.fixed.pow _).ne_zero, natDegree_pow]
    have := Cost.scaled T
    have := Nat.mul_le_mul_left 𝓹 hb
    omega
  let W := b (k - 1)
  let R := Polynomial.modByMonic (-(W ^ 𝓹 * F)) I
  have hr : R ∈ vectors I.natDegree :=
    mem_vectors.mpr ((Polynomial.degree_modByMonic_lt _ hi).trans_le
      (degree_eq_natDegree hi.ne_zero).le)
  have hu : I ∣ R + W ^ 𝓹 * F := by
    refine ⟨-(Polynomial.divByMonic (-(W ^ 𝓹 * F)) I), ?_⟩
    unfold R
    linear_combination Polynomial.modByMonic_add_div (-(W ^ 𝓹 * F)) I
  refine ⟨⟨b, L, R, fun i h => p.monic i (by omega), p.fixed,
    fun i h => (p.small i (by omega)).trans hb, hb, hr, ?_⟩⟩
  intro i l hil hl
  obtain ⟨hd, hg, hp, hw⟩ := p.diff i l hil (by omega)
  exact Classical.choice (shift_pair_general hm hF_deg (p.monic i (by omega)) p.fixed
    hd hg hp hw hs hr hu)

theorem unitMass_le_one (I : Poly) : unitMass I ≤ 1 := by
  unfold unitMass
  induction (OddGoldbach.factors I) using Finset.induction_on with
  | empty => simp
  | insert P s hP ih =>
    rw [prod_insert hP]
    have h0 : 0 ≤ 1 - normRecip P := by
      unfold normRecip
      have h1 : (1 : ℝ) ≤ (𝓺 : ℝ) ^ P.natDegree := one_le_pow₀ order_gt_one_real.le
      have h2 : 1 / (𝓺 : ℝ) ^ P.natDegree ≤ 1 := (div_le_one (by positivity)).mpr h1
      linarith
    have h1 : 1 - normRecip P ≤ 1 := by
      unfold normRecip
      have hpos : (0 : ℝ) ≤ 1 / (𝓺 : ℝ) ^ P.natDegree := by positivity
      linarith
    exact (mul_le_mul_of_nonneg_left ih h0).trans (by linarith)

theorem card_primeDirections_ge_four {I B : Poly} {l : ℕ}
    (hd : OriginDensity I B l) (hl : 64 * (l : ℝ) ≤ (𝓺 : ℝ) ^ l) (hl_pos : 0 < l) :
    4 ≤ (primeDirections I B l).card := by
  have hu : unitMass I ≤ 1 := unitMass_le_one I
  have h1 : (𝓺 : ℝ) ^ l ≤ 16 * (l : ℝ) * (primeDirections I B l).card := by
    have hnonneg : 0 ≤ 16 * (l : ℝ) * (primeDirections I B l).card := by positivity
    exact hd.trans (mul_le_of_le_one_right hnonneg hu)
  have h2 : (4 : ℝ) * (16 * (l : ℝ)) ≤ ((primeDirections I B l).card : ℝ) * (16 * (l : ℝ)) := by
    linarith
  have h3 : (4 : ℝ) ≤ (primeDirections I B l).card :=
    le_of_mul_le_mul_right h2 (by positivity : (0 : ℝ) < 16 * (l : ℝ))
  exact_mod_cast h3

theorem simultaneous_general {M F I Z D : Poly} {h q N T s c a r U H₀ k m : ℕ}
    (f₀ : Family M F h q N T) (p₀ : TwistedSample N s c T a r U H₀ k)
    (hk : 0 < k) (hq : 4 * k ≤ q) (hF_deg : F.natDegree ≤ N) (hnd : ¬ D ∣ F)
    (hi : I.Monic) (hI : f₀.modAll = I ^ 𝓹)
    (hr : 1 + 𝓹 + 𝓹 * T + f₀.modAll.natDegree ≤ U)
    (he : 1 + 𝓹 + f₀.modAll.natDegree ≤ 𝓹 * c) (hm : m + f₀.modAll.natDegree = N)
    (ha : 3 * a ≤ m) (hz : monicAt c Z) (hd : D ∈ primes s) :
    (𝓺 : ℝ) ^ m ≤ ∑ u : Pairs q, ∑ P ∈ cell (f₀.duo u) Z D, flag F D P a r U := by
  let p (i : Fin q) := event F f₀.R f₀.modAll (f₀.b i) D a r U
  have hh (i : Fin q) : (vectors m).card ≤ 2 * k * ((vectors m).filter (p i)).card := by
    rw [card_vectors]
    exact p₀.marginal hF_deg hd hnd hi hI (f₀.monic _ i.isLt) (f₀.bound _ i.isLt)
      hr he hm f₀.short ha
  have hv := pigeon (vectors m) p hk hq hh
  rw [card_vectors, Nat.cast_pow] at hv
  obtain ⟨hd_m, _, hs_d⟩ := mem_primes.mp hd
  exact hv.trans (sum_le_sum fun u _ => f₀.contributes u hz p₀.degree ⟨hd_m, hs_d⟩ (by omega) hm a r)

theorem all_hits_general {M F I Z B : Poly} {h q N T s c a r U H₀ k m l : ℕ}
    (f₀ : Family M F h q N T) (p₀ : TwistedSample N s c T a r U H₀ k)
    (hk : 0 < k) (hq : 4 * k ≤ q) (hF_ne : F ≠ 0) (hF_deg : F.natDegree ≤ N)
    (hs_half : N ≤ 2 * s) (hs_pos : 0 < s)
    (hi : I.Monic) (hI : f₀.modAll = I ^ 𝓹)
    (hr : 1 + 𝓹 + 𝓹 * T + f₀.modAll.natDegree ≤ U)
    (he : 1 + 𝓹 + f₀.modAll.natDegree ≤ 𝓹 * c) (hm : m + f₀.modAll.natDegree = N)
    (ha : 3 * a ≤ m) (hz : monicAt c Z)
    (hb : monicAt s B) (hl : l + f₀.modAll.natDegree + 3 * f₀.modAll.natDegree = s)
    (hcard4 : 4 ≤ (primeDirections f₀.modAll B l).card) :
    ((primeDirections f₀.modAll B l).card : ℝ) / 2 * (𝓺 : ℝ) ^ m ≤
      ∑ u : Pairs q, ∑ P ∈ cell (f₀.duo u) Z B, hits F f₀.modAll B P l a r U := by
  have hfix : f₀.modAll.Monic := hI.symm ▸ hi.pow _
  let dirs := primeDirections f₀.modAll B l
  let goodDirs := dirs.filter (fun d => ¬ (B + f₀.modAll * d ∣ F))
  let badDirs := dirs.filter (fun d => B + f₀.modAll * d ∣ F)
  have hbad_le : badDirs.card ≤ 2 := by
    let img := badDirs.image (fun d => B + f₀.modAll * d)
    have hinj : Set.InjOn (fun d => B + f₀.modAll * d) ↑badDirs := by
      intro d₁ _ d₂ _ heq
      exact mul_left_cancel₀ hfix.ne_zero (add_left_cancel heq)
    have hcard_eq : img.card = badDirs.card := card_image_of_injOn hinj
    have hsub : img ⊆ factors F := by
      intro P hP
      obtain ⟨d, hd, rfl⟩ := mem_image.mp hP
      obtain ⟨hd_dir, hd_dvd⟩ := mem_filter.mp hd
      have hdeg := primeDirections_degree hfix.ne_zero hb (by omega) hd_dir
      exact (mem_factors hF_ne).mpr ⟨hdeg.1, (mem_filter.mp hd_dir).2, hd_dvd⟩
    have hsum_deg : badDirs.card * s ≤ N := by
      calc
        badDirs.card * s = img.card * s := by rw [hcard_eq]
        _ = ∑ P ∈ img, P.natDegree := by
          rw [← smul_eq_mul, ← sum_const]
          refine sum_congr rfl fun P hP => ?_
          obtain ⟨d, hd, rfl⟩ := mem_image.mp hP
          exact (primeDirections_degree hfix.ne_zero hb (by omega) (mem_filter.mp hd).1).2.symm
        _ ≤ ∑ P ∈ factors F, P.natDegree :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
        _ ≤ F.natDegree := support_budget hF_ne
        _ ≤ N := hF_deg
    have hmul : badDirs.card * s ≤ 2 * s := hsum_deg.trans hs_half
    exact Nat.le_of_mul_le_mul_right hmul hs_pos
  have hpart : badDirs.card + goodDirs.card = dirs.card := by
    dsimp only [badDirs, goodDirs]
    exact card_filter_add_card_filter_not (s := dirs) (p := fun d => B + f₀.modAll * d ∣ F)
  have hcard4' : 4 ≤ dirs.card := hcard4
  have hgood_half : (dirs.card : ℝ) / 2 ≤ (goodDirs.card : ℝ) := by
    have hnat : dirs.card ≤ 2 * goodDirs.card := by omega
    have hreal : (dirs.card : ℝ) ≤ 2 * (goodDirs.card : ℝ) := by exact_mod_cast hnat
    linarith
  have hsum_good (d : Poly) (hd : d ∈ goodDirs) :
      (𝓺 : ℝ) ^ m ≤ ∑ u : Pairs q, ∑ P ∈ cell (f₀.duo u) Z B,
        flag F (B + f₀.modAll * d) P a r U := by
    obtain ⟨hd_dir, hnd⟩ := mem_filter.mp hd
    have hdeg := primeDirections_degree hfix.ne_zero hb (by omega) hd_dir
    have hv := mem_primes.mpr ⟨hdeg.1, (mem_filter.mp hd_dir).2, hdeg.2⟩
    refine (simultaneous_general f₀ p₀ hk hq hF_deg hnd hi hI hr he hm ha hz hv).trans_eq ?_
    exact sum_congr rfl fun u _ => by rw [f₀.subclass u hfix hz p₀.degree hb hl hd_dir]
  have hh := sum_le_sum hsum_good
  rw [sum_const, nsmul_eq_mul] at hh
  have hmono : (∑ d ∈ goodDirs, ∑ u : Pairs q, ∑ P ∈ cell (f₀.duo u) Z B,
        flag F (B + f₀.modAll * d) P a r U) ≤
      ∑ d ∈ dirs, ∑ u : Pairs q, ∑ P ∈ cell (f₀.duo u) Z B,
        flag F (B + f₀.modAll * d) P a r U :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ =>
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => (flag_range _ _ _ _ _ _).1)
  have hcomm : (∑ d ∈ dirs, ∑ u : Pairs q, ∑ P ∈ cell (f₀.duo u) Z B,
        flag F (B + f₀.modAll * d) P a r U) =
      ∑ u : Pairs q, ∑ P ∈ cell (f₀.duo u) Z B, hits F f₀.modAll B P l a r U := by
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    unfold hits
    rw [sum_comm]
  calc
    (dirs.card : ℝ) / 2 * (𝓺 : ℝ) ^ m ≤ (goodDirs.card : ℝ) * (𝓺 : ℝ) ^ m :=
      mul_le_mul_of_nonneg_right hgood_half (by positivity)
    _ ≤ _ := hh.trans (hmono.trans_eq hcomm)

structure TwistedTune (N t T v : ℕ) (δ : ℝ) where
  s : ℕ
  c : ℕ
  a : ℕ
  r : ℕ
  U : ℕ
  H₀ : ℕ
  k : ℕ
  b : ℕ
  sample : TwistedSample N s c T a r U H₀ v
  control : SiftControl t k b δ
  half : N ≤ 2 * s
  bound : 10 * (𝓹 * T) + 𝓹 + 10 ≤ N
  rough : T ≤ t
  short : 8 * t + 10 * (𝓹 * T) + 𝓹 + 10 ≤ s
  orbit : t + 6 * T + 10 ≤ c
  head : 1 + 𝓹 + 𝓹 * T + T + OddGoldbach.budget t k ≤ U
  smooth : 0 < a
  line : 3 * a + OddGoldbach.budget t k + 4 * T ≤ c
  decay : b * 2 ^ (r + r + 2) ≤ U
  supply : ∀ {I B : Poly}, I.Monic → monicAt s B → IsCoprime I B →
    I.natDegree ≤ T → OriginDensity I B (s - 4 * I.natDegree)
  many : ∀ {I : Poly}, I.natDegree ≤ T →
    64 * ((s - 4 * I.natDegree : ℕ) : ℝ) ≤ (𝓺 : ℝ) ^ (s - 4 * I.natDegree)

namespace TwistedTune

variable {N t T v j h : ℕ} {δ β : ℝ} {a_k : 𝓚} {h_poly M I R A E Z B : Poly}
variable (p : TwistedTune N t T v δ)

def length (I : Poly) : ℕ := p.s - 4 * I.natDegree

def reward (F I B : Poly) (β : ℝ) : Poly → ℝ :=
  credit F I B (p.length I) p.a p.r p.U t β

include p in
theorem stage (ha0 : a_k ≠ 0) (hh_top : h_poly - C (1 - a_k) * (X : Poly) ^ N ∈ vectors N)
    (hi : I.Monic) (hi' : Includes I 1)
    (ht : I.natDegree ≤ T) (hj : j ≤ T) (hJ : ((fixedMod j) ^ 𝓹).natDegree ≤ T)
    (hδ : OriginTail δ j) (hb : monicAt p.s B) (hs : IsCoprime I B) :
    TwistedStage a_k h_poly I B N t p.s (N - 4 * I.natDegree) (p.c - 4 * I.natDegree) (p.length I)
      p.a p.r p.U p.k p.b j (N - I.natDegree - newTop I j) δ := by
  have h₁ := p.sample.degree
  have h₂ := p.head
  have h₃ := p.short
  have h₄ := p.orbit
  have h₅ := p.line
  have hpu := Nat.mul_le_mul_left 𝓹 ht
  have hpj := Nat.mul_le_mul_left 𝓹 hj
  have hpt := Cost.scaled T
  have hpi := Cost.scaled I.natDegree
  have hhj : 𝓹 * (j + 1) = 𝓹 * j + 𝓹 := by rw [mul_add, mul_one]
  have hpc : 4 * (𝓹 * I.natDegree) ≤ 𝓹 * p.c := by
    rw [mul_left_comm 4]
    exact Nat.mul_le_mul_left _ (by omega)
  have hp' := congrArg (· * I.natDegree) char_pred
  rw [add_mul, one_mul] at hp'
  have hp'' : 𝓹 * (p.c - 4 * I.natDegree) = 𝓹 * p.c - 4 * (𝓹 * I.natDegree) := by
    rw [Nat.mul_sub, mul_left_comm 𝓹 4]
  refine ⟨p.control, ha0, hh_top, hb, hi, hi', p.supply hi hb hs ht, ?_, ?_, ?_, ?_, p.smooth,
    ?_, p.decay, hδ, ?_, ?_, ?_, ?_, ?_⟩ <;> (try simp only [newTop, length]) <;> omega

include p in
theorem benefit {χ : Poly → ℂ} (hχ : AddCharOn N χ)
    (ha0 : a_k ≠ 0) (hh_top : h_poly - C (1 - a_k) * (X : Poly) ^ N ∈ vectors N)
    (w : PairData M I (-(C a_k⁻¹ * h_poly)) R A E h N)
    (hi : I.Monic) (hi' : Includes I 1)
    (ht : I.natDegree ≤ T) (hj : j ≤ T) (hJ : ((fixedMod j) ^ 𝓹).natDegree ≤ T)
    (hδ : OriginTail δ j) (hb : monicAt p.s B) (hs : IsCoprime I B)
    (h0 : Safe (-(C a_k⁻¹ * h_poly)) I (center w.C Z B)) (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (hc : TwistedBoxBound (-(C a_k⁻¹ * h_poly)) χ N t (newMod I j) (newTop I j) β) :
    TwistedGain N (-(C a_k⁻¹ * h_poly)) χ t (cell w Z B) (β + 16 * δ)
      (p.reward (-(C a_k⁻¹ * h_poly)) I B β) := by
  have h₁ := p.sample.degree
  have h₂ := p.short
  have h₃ := p.orbit
  have h₄ := w.length
  have hpu := Nat.mul_le_mul_left 𝓹 ht
  have hpj := Nat.mul_le_mul_left 𝓹 hj
  have hpt := Cost.scaled T
  have hpi := Cost.scaled I.natDegree
  have hhj : 𝓹 * (j + 1) = 𝓹 * j + 𝓹 := by rw [mul_add, mul_one]
  have hstage := p.stage ha0 hh_top hi hi' ht hj hJ hδ hb hs
  apply merge_complex w.divides (show 𝓹 * w.d.natDegree ≤ 3 * I.natDegree by omega) (by omega)
  intro P hp
  refine hstage.gain hχ (mem_box.mp hp).1 (w.safe_cell h0 hp) hβ hβ'
    (by omega) ?_ ?_ hc <;> unfold newTop <;> omega

include p in
theorem fallback {χ : Poly → ℂ} {F : Poly}
    (w : PairData M I F R A E h N)
    (ht : I.natDegree ≤ T) (hj : j ≤ T) (hz : monicAt p.c Z) (hb : monicAt p.s B)
    (hc : TwistedBoxBound F χ N t (newMod I j) (newTop I j) β) :
    TwistedGain N F χ t (cell w Z B) (β + 16 * δ) (fun _ => 0) := by
  have hs := p.sample.degree
  have h₁ := p.short
  have h₂ := p.orbit
  have h₃ := w.length
  have hpu := Nat.mul_le_mul_left 𝓹 ht
  have hpj := Nat.mul_le_mul_left 𝓹 hj
  have hpt := Cost.scaled T
  have hpi := Cost.scaled I.natDegree
  have hhj : 𝓹 * (j + 1) = 𝓹 * j + 𝓹 := by rw [mul_add, mul_one]
  have hh := hc.coarsen (w.divides.trans (dvd_mul_right I (advance I j)))
    (show 𝓹 * w.d.natDegree ≤ newTop I j by unfold newTop; omega)
    (by unfold newTop; omega)
  rw [TwistedGain, sum_const_zero, add_zero]
  exact (hh _ (w.center_monic hz hs hb)).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by
      have := p.control.positive; positivity)) (Nat.cast_nonneg _))

end TwistedTune

theorem cover_complex {M I A B E F R Z : Poly} {N h c s : ℕ}
    (p : PairData M I F R B E h N)
    (_hm : M.Monic) (_hi : I.Monic) (ha : monicAt N A) (hz : monicAt c Z)
    (hs : s + 𝓹 * c = N) (hu : I ∣ Z - 1) (hl : I.natDegree ≤ s) (w : Poly → ℂ) :
    (∑ D ∈ pool s M h F A Z, ∑ P ∈ cell p Z D, w P) =
      (𝓺 : ℂ) ^ (s - I.natDegree) * ∑ P ∈ rect N M h A, w P := by
  calc
    _ = ∑ D ∈ pool s M h F A Z, ∑ P ∈ rect N M h A, if P ∈ cell p Z D then w P else 0 := by
      refine sum_congr rfl fun D hD => ?_
      rw [← sum_filter]
      have hh : (rect N M h A).filter (fun P => P ∈ cell p Z D) = cell p Z D := by
        ext P
        rw [mem_filter]
        exact and_iff_right_of_imp (fun hp => (p.cell_parent ha hz hs hu hl
          (mem_box.mp hD).1 hp).mp hD)
      rw [hh]
    _ = _ := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun P hp => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, p.cell_fiber ha hz hs hu hl hp,
        Nat.cast_pow]

theorem cover_twisted {M I A B E F R Z : Poly} {N h c s t : ℕ} {χ : Poly → ℂ}
    (p : PairData M I F R B E h N)
    (hm : M.Monic) (hi : I.Monic) (ha : monicAt N A) (hz : monicAt c Z)
    (hs : s + 𝓹 * c = N) (hu : I ∣ Z - 1) (hl : I.natDegree ≤ s) :
    (∑ D ∈ pool s M h F A Z, totalTwisted N F χ t (cell p Z D)) =
      (𝓺 : ℂ) ^ (s - I.natDegree) * totalTwisted N F χ t (rect N M h A) := by
  simp only [totalTwisted, kept, sum_filter]
  exact cover_complex p hm hi ha hz hs hu hl _

structure TwistedRound {N t T v h q : ℕ} {δ : ℝ} {M : Poly}
    (a_k : 𝓚) (h_poly : Poly)
    (p : TwistedTune N t T v δ)
    (f₀ : Family M (-(C a_k⁻¹ * h_poly)) h q N T)
    (Z : Poly) (j d : ℕ) : Prop where
  unit_a : a_k ≠ 0
  nonzero_h : h_poly ≠ 0
  top_h : h_poly - C (1 - a_k) * (X : Poly) ^ N ∈ vectors N
  fixed : M.Monic
  small : Includes M d
  positive : 1 ≤ d
  size : 4 * (1 + 2 * q ^ 2) * f₀.modAll.natDegree ≤ d * 𝓺 ^ d
  bound : f₀.modAll.natDegree + h ≤ T
  cube : ∃ I : Poly, I.Monic ∧ f₀.modAll = I ^ 𝓹
  root : monicAt p.c Z
  unit : f₀.modAll ∣ Z - 1
  price : 0 < v
  times : 4 * v ≤ q
  rank : j ≤ T
  cutoff : ((fixedMod j) ^ 𝓹).natDegree ≤ T
  tail : OriginTail δ j

def twistedCreditAt {N t T v h q : ℕ} {δ : ℝ} {M F : Poly}
    (p : TwistedTune N t T v δ) (f₀ : Family M F h q N T) (Z B : Poly) (β : ℝ) :
    Poly → ℝ :=
  if SafePool f₀ Z B then p.reward F f₀.modAll B β else fun _ => 0

def twistedProfit {N t T v h q : ℕ} {δ : ℝ} {M F : Poly}
    (p : TwistedTune N t T v δ) (f₀ : Family M F h q N T) (Z B : Poly) (β : ℝ) : ℝ :=
  ∑ u : Pairs q, ∑ P ∈ cell (f₀.duo u) Z B, twistedCreditAt p f₀ Z B β P

def ratio16 (q : ℕ) : ℝ := 1 - 1 / (16 * (q : ℝ) ^ 2)

theorem ratio16_range {q : ℕ} (hq : 1 ≤ q) : 0 ≤ ratio16 q ∧ ratio16 q < 1 := by
  have h : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hh : (1 : ℝ) ≤ 16 * (q : ℝ) ^ 2 := by nlinarith
  exact ⟨sub_nonneg.mpr (div_le_self (by norm_num) hh), sub_lt_self _ (by positivity)⟩

theorem contract16 {q : ℕ} {β δ L P R W H : ℝ} (hq : 1 ≤ q) (hl : 0 < L) (hp : 0 < P)
    (hP : P ≤ (q : ℝ) ^ 2) (hr : 0 ≤ R) (hb : 0 ≤ β)
    (hu : P * (L * W) + H ≤ P * ((β + 16 * δ) * (L * R))) (hd : β * L * R / 16 ≤ H) :
    W ≤ (β * ratio16 q + 16 * δ) * R := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have ht : P * ((β * L * R) / (16 * (q : ℝ) ^ 2)) ≤ H := by
    refine (mul_le_mul_of_nonneg_right hP (by positivity)).trans ?_
    exact le_trans (le_of_eq (by field_simp)) hd
  apply le_of_mul_le_mul_left _ hl
  apply le_of_mul_le_mul_left _ hp
  rw [show L * ((β * ratio16 q + 16 * δ) * R) =
    (β + 16 * δ) * (L * R) - β * L * R / (16 * (q : ℝ) ^ 2) by unfold ratio16; ring]
  rw [mul_sub]
  exact le_sub_iff_add_le.mpr ((add_le_add le_rfl ht).trans hu)

namespace TwistedRound

variable {N t T v h q j d : ℕ} {δ β : ℝ} {a_k : 𝓚} {h_poly M Z B A : Poly}
variable {p : TwistedTune N t T v δ}
variable {f₀ : Family M (-(C a_k⁻¹ * h_poly)) h q N T}
variable (w : TwistedRound a_k h_poly p f₀ Z j d)

abbrev targetF (_w : TwistedRound a_k h_poly p f₀ Z j d) : Poly := -(C a_k⁻¹ * h_poly)

include w in
theorem targetF_ne : w.targetF ≠ 0 := by
  dsimp only [targetF]
  exact neg_ne_zero.mpr (mul_ne_zero (C_ne_zero.mpr (inv_ne_zero w.unit_a)) w.nonzero_h)

include w in
theorem targetF_deg : w.targetF.natDegree ≤ N := by
  dsimp only [targetF]
  rw [natDegree_neg, natDegree_C_mul (inv_ne_zero w.unit_a)]
  exact h_natDegree_le w.top_h

include w in
theorem included : Includes f₀.modAll 1 := fun P hp =>
  (w.small P (primeSet_mono w.positive hp)).trans (dvd_mul_right _ _)

include w in
theorem small_old : M.natDegree + h ≤ T := by
  have he := natDegree_le_of_dvd (dvd_mul_right M (f₀.L ^ 𝓹)) (f₀.monic_mod w.fixed).ne_zero
  exact (Nat.add_le_add_right he h).trans w.bound

include w in
theorem one {χ : Poly → ℂ} (hχ : AddCharOn N χ)
    (u : Pairs q) (hb : monicAt p.s B) (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (hc : TwistedBoxBound w.targetF χ N t (newMod f₀.modAll j) (newTop f₀.modAll j) β) :
    TwistedGain N w.targetF χ t (cell (f₀.duo u) Z B) (β + 16 * δ)
      (twistedCreditAt p f₀ Z B β) := by
  have ht := w.bound
  rw [twistedCreditAt]
  split
  next hs =>
    exact p.benefit hχ w.unit_a w.top_h _ (f₀.monic_mod w.fixed) w.included (by omega)
      w.rank w.cutoff w.tail hb hs.1 (hs.2 _ _ u.2 u.1.2.isLt) hβ hβ' hc
  exact p.fallback _ (by omega) w.rank w.root hb hc

include w in
theorem marked (hb : monicAt p.s B) (hs_cop : IsCoprime f₀.modAll B) :
    ((primeDirections f₀.modAll B (p.length f₀.modAll)).card : ℝ) / 2 *
        (𝓺 : ℝ) ^ (N - f₀.modAll.natDegree) ≤
      ∑ u : Pairs q, ∑ P ∈ cell (f₀.duo u) Z B,
        hits w.targetF f₀.modAll B P (p.length f₀.modAll) p.a p.r p.U := by
  have h₁ := w.bound
  have h₂ := p.head
  have h₃ := p.orbit
  have h₄ := p.short
  have h₅ := p.line
  have h₆ := p.sample.degree
  have := Cost.scaled T
  have := Cost.scaled p.c
  have hpc_ge : 𝓹 * (6 * T + 10) ≤ 𝓹 * p.c := Nat.mul_le_mul_left 𝓹 (by omega)
  rw [mul_add, ← mul_assoc] at hpc_ge
  have hdeg_le : f₀.modAll.natDegree ≤ T := by omega
  have hdens := p.supply (f₀.monic_mod w.fixed) hb hs_cop hdeg_le
  have hmany := p.many hdeg_le
  have hl_pos : 0 < p.length f₀.modAll := by unfold TwistedTune.length; omega
  have hcard4 : 4 ≤ (primeDirections f₀.modAll B (p.length f₀.modAll)).card :=
    card_primeDirections_ge_four hdens hmany hl_pos
  obtain ⟨I, hi, hI⟩ := w.cube
  exact all_hits_general f₀ p.sample w.price w.times w.targetF_ne w.targetF_deg
    p.half (by omega) hi hI (by omega) (by omega) (by omega) (by omega)
    w.root hb (by unfold TwistedTune.length; omega) hcard4

include w in
theorem safe_gain (hb : monicAt p.s B) (hs : SafePool f₀ Z B) (hβ : 0 ≤ β) :
    (β * offMass t w.targetF M / 4) * (𝓺 : ℝ) ^ (N - f₀.modAll.natDegree) ≤
      twistedProfit p f₀ Z B β := by
  have h₁ := w.bound
  have hd := p.supply (f₀.monic_mod w.fixed) hb hs.1 (by omega)
  let L : ℝ := (primeDirections f₀.modAll B (p.length f₀.modAll)).card
  have hl : 0 < L := Nat.cast_pos.mpr (card_pos.mpr hd.nonempty)
  have hu : 0 ≤ β * offMass t w.targetF f₀.modAll / 2 := by
    have := off_pos t w.targetF f₀.modAll; positivity
  have hv := off_mono t w.targetF (show M ∣ f₀.modAll from dvd_mul_right _ _)
  have hw : β * offMass t w.targetF M / 4 ≤ (β * offMass t w.targetF f₀.modAll / 2) / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hv hβ
    linarith
  refine (mul_le_mul_of_nonneg_right hw (by positivity)).trans ?_
  simp only [twistedProfit, twistedCreditAt, ite_eq_left hs, TwistedTune.reward, credit,
    ← mul_sum, ← sum_div]
  rw [show (β * offMass t w.targetF f₀.modAll / 2) / 2 * (𝓺 : ℝ) ^ (N - f₀.modAll.natDegree) =
    (β * offMass t w.targetF f₀.modAll / 2) * ((𝓺 : ℝ) ^ (N - f₀.modAll.natDegree) / 2) by ring]
  apply mul_le_mul_of_nonneg_left _ hu
  rw [le_div_iff₀ hl]
  have hmk := w.marked hb hs.1
  linarith

include w in
theorem lower (hb : monicAt p.s B) (hβ : 0 ≤ β) :
    (if SafePool f₀ Z B then (β * offMass t w.targetF M / 4) * (𝓺 : ℝ) ^ (N - f₀.modAll.natDegree)
      else 0) ≤ twistedProfit p f₀ Z B β := by
  split
  next hs => exact w.safe_gain hb hs hβ
  next hs => simp [twistedProfit, twistedCreditAt, hs]

include w in
theorem one_pair {χ : Poly → ℂ} (hχ : AddCharOn N χ)
    (u : Pairs q) (ha : monicAt N A) (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (hc : TwistedBoxBound w.targetF χ N t (newMod f₀.modAll j) (newTop f₀.modAll j) β) :
    (𝓺 : ℝ) ^ (p.s - f₀.modAll.natDegree) * ‖totalTwisted N w.targetF χ t (rect N M h A)‖ +
      (∑ B ∈ pool p.s M h w.targetF A Z,
        ∑ P ∈ cell (f₀.duo u) Z B, twistedCreditAt p f₀ Z B β P) ≤
      (β + 16 * δ) * ((𝓺 : ℝ) ^ (p.s - f₀.modAll.natDegree) *
        (kept w.targetF t (rect N M h A)).card) := by
  have h₁ := p.short
  have h₂ := w.bound
  have := Cost.scaled T
  have := Cost.scaled p.c
  have ht : f₀.modAll.natDegree ≤ p.s := by omega
  have hs := cover_twisted (f₀.duo u) (χ := χ) (t := t) w.fixed (f₀.monic_mod w.fixed)
    ha w.root p.sample.degree w.unit ht
  have hk := (f₀.duo u).cover_kept w.fixed (f₀.monic_mod w.fixed) ha w.root p.sample.degree
    w.unit ht t
  have hh : (𝓺 : ℝ) ^ (p.s - f₀.modAll.natDegree) *
      ‖totalTwisted N w.targetF χ t (rect N M h A)‖ =
      ‖∑ D ∈ pool p.s M h w.targetF A Z, totalTwisted N w.targetF χ t (cell (f₀.duo u) Z D)‖ := by
    rw [hs, norm_mul, norm_pow, Complex.norm_natCast]
  rw [hh, ← hk]
  refine (add_le_add (norm_sum_le _ _) le_rfl).trans ?_
  rw [← sum_add_distrib, mul_sum]
  exact sum_le_sum fun B hB => w.one hχ u (mem_box.mp hB).1 hβ hβ' hc

include w in
theorem aggregate {χ : Poly → ℂ} (hχ : AddCharOn N χ)
    (ha : monicAt N A) (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (hc : TwistedBoxBound w.targetF χ N t (newMod f₀.modAll j) (newTop f₀.modAll j) β) :
    Fintype.card (Pairs q) *
        ((𝓺 : ℝ) ^ (p.s - f₀.modAll.natDegree) * ‖totalTwisted N w.targetF χ t (rect N M h A)‖) +
      (∑ B ∈ pool p.s M h w.targetF A Z, twistedProfit p f₀ Z B β) ≤
      Fintype.card (Pairs q) *
      ((β + 16 * δ) * ((𝓺 : ℝ) ^ (p.s - f₀.modAll.natDegree) *
        (kept w.targetF t (rect N M h A)).card)) := by
  have hh := sum_le_sum (s := univ) (fun u _ => w.one_pair hχ u ha hβ hβ' hc)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, sum_const, nsmul_eq_mul, card_univ] at hh
  unfold twistedProfit
  rwa [sum_comm]

include w in
theorem volume (A : Poly) :
    ((pool p.s M h w.targetF A Z).card : ℝ) * (𝓺 : ℝ) ^ (N - f₀.modAll.natDegree) =
      (𝓺 : ℝ) ^ (p.s - f₀.modAll.natDegree) * (𝓺 : ℝ) ^ (N - h - M.natDegree) := by
  have h₁ := p.short
  have h₂ := w.bound
  have := Cost.scaled T
  have := Cost.scaled p.c
  have h₃ := w.small_old
  have h₄ := p.sample.degree
  rw [pool, box_card w.fixed (by omega), Nat.cast_pow, ← pow_add, ← pow_add]
  congr 1
  omega

include w in
theorem count (ha : monicAt N A) (hs : Safe w.targetF M A) :
    ((kept w.targetF t (rect N M h A)).card : ℝ) ≤
      2 * ((𝓺 : ℝ) ^ (N - h - M.natDegree) * offMass t w.targetF M) := by
  have h₁ := p.line
  have h₂ := p.sample.degree
  have h₃ := w.small_old
  have := Cost.scaled T
  have := Cost.scaled p.c
  have h₄ := p.bound
  rw [kept_card ha w.fixed (show N - h - M.natDegree + M.natDegree + h = N by omega)]
  exact p.control.upper (fun P hp => w.small P (primeSet_mono w.positive hp))
    (local_affine hs fun _ _ => Iff.rfl) (by omega)

include w in
theorem predicted (ha : monicAt N A) (hs : Safe w.targetF M A) (hβ : 0 ≤ β) :
    (β * offMass t w.targetF M / 8) *
        ((𝓺 : ℝ) ^ (p.s - f₀.modAll.natDegree) * (𝓺 : ℝ) ^ (N - h - M.natDegree)) ≤
      ∑ B ∈ pool p.s M h w.targetF A Z, twistedProfit p f₀ Z B β := by
  have h₁ := p.short
  have h₂ := w.bound
  have := Cost.scaled T
  have := Cost.scaled p.c
  have hh := f₀.safe_pool w.fixed w.small w.positive w.size
    (show 2 * f₀.modAll.natDegree + h ≤ p.s by omega) hs ha w.unit
  have hcard : ((pool p.s M h w.targetF A Z).card : ℝ) ≤
      2 * ((pool p.s M h w.targetF A Z).filter (SafePool f₀ Z)).card := by exact_mod_cast hh
  have hx := sum_le_sum (s := pool p.s M h w.targetF A Z) (fun B hb => w.lower (mem_box.mp hb).1 hβ)
  rw [← sum_filter, sum_const, nsmul_eq_mul] at hx
  rw [← w.volume A]
  refine le_trans ?_ hx
  have hpos := off_pos t w.targetF M
  have hh' := mul_le_mul_of_nonneg_right hcard
    (show 0 ≤ (β * offMass t w.targetF M / 8) * (𝓺 : ℝ) ^ (N - f₀.modAll.natDegree) by positivity)
  linarith only [hh']

include w in
theorem earned (ha : monicAt N A) (hs : Safe w.targetF M A) (hβ : 0 ≤ β) :
    β * (𝓺 : ℝ) ^ (p.s - f₀.modAll.natDegree) * (kept w.targetF t (rect N M h A)).card / 16 ≤
      ∑ B ∈ pool p.s M h w.targetF A Z, twistedProfit p f₀ Z B β := by
  refine le_trans ?_ (w.predicted ha hs hβ)
  have he := mul_le_mul_of_nonneg_left (w.count ha hs)
    (show (0 : ℝ) ≤ β * (𝓺 : ℝ) ^ (p.s - f₀.modAll.natDegree) by positivity)
  linarith only [he]

include w in
theorem step {χ : Poly → ℂ} (hχ : AddCharOn N χ) (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (hc : TwistedBoxBound w.targetF χ N t (newMod f₀.modAll j) (newTop f₀.modAll j) β) :
    TwistedBoxBound w.targetF χ N t M h (β * ratio16 q + 16 * δ) := by
  intro A ha
  by_cases hne : (kept w.targetF t (rect N M h A)).Nonempty
  · have hs := safe_of_kept w.fixed
      ((Nat.le_add_right M.natDegree _).trans (w.small_old.trans p.rough)) hne
    have := order_pos_real
    have hq : 2 ≤ q := by have := w.price; have := w.times; omega
    exact contract16 (by omega) (by positivity)
      (Nat.cast_pos.mpr (pairs_pos hq)) (by exact_mod_cast pairs_le q) (by positivity) hβ
      (w.aggregate hχ ha hβ hβ' hc) (w.earned ha hs hβ)
  simp only [totalTwisted, not_nonempty_iff_eq_empty.mp hne, sum_empty, card_empty, Nat.cast_zero,
    norm_zero, mul_zero, le_refl]

end TwistedRound

def TwistedJourney {N t T v : ℕ} {δ : ℝ} (p : TwistedTune N t T v δ)
    (a_k : 𝓚) (h_poly : Poly) (q j d : ℕ) : ℕ → Poly → ℕ → Prop
  | 0, _, _ => True
  | i + 1, M, h => ∃ (f₀ : Family M (-(C a_k⁻¹ * h_poly)) h q N T) (Z : Poly),
      TwistedRound a_k h_poly p f₀ Z j d ∧
      TwistedJourney p a_k h_poly q j d i (newMod f₀.modAll j) (newTop f₀.modAll j)

theorem reserve_step16 {q : ℕ} (hq : 1 ≤ q) (δ : ℝ) (i : ℕ) :
    (ratio16 q ^ i + 256 * (q : ℝ) ^ 2 * δ) * ratio16 q + 16 * δ =
      ratio16 q ^ (i + 1) + 256 * (q : ℝ) ^ 2 * δ := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [pow_succ (ratio16 q) i, add_mul]
  have hh : 256 * (q : ℝ) ^ 2 * δ * ratio16 q + 16 * δ = 256 * (q : ℝ) ^ 2 * δ := by
    unfold ratio16
    field_simp
    ring
  rw [add_assoc, hh]

theorem TwistedJourney.bound {N t T v q j d i h : ℕ} {δ : ℝ} {a_k : 𝓚} {h_poly M : Poly}
    {p : TwistedTune N t T v δ} {χ : Poly → ℂ} (hχ : AddCharOn N χ)
    (u : TwistedJourney p a_k h_poly q j d i M h) (hq : 1 ≤ q) :
    TwistedBoxBound (-(C a_k⁻¹ * h_poly)) χ N t M h (ratio16 q ^ i + 256 * (q : ℝ) ^ 2 * δ) := by
  have hδ := p.control.positive
  have hr := (ratio16_range hq).1
  induction i generalizing M h with
  | zero =>
    rw [pow_zero]
    exact (trivial_twisted_box hχ _ _ _).enlarge (le_add_of_nonneg_right (by positivity))
  | succ i ih =>
    rw [TwistedJourney] at u
    obtain ⟨f₀, Z, w, u⟩ := u
    have hh := ih u
    rw [← reserve_step16 hq]
    by_cases he : ratio16 q ^ i + 256 * (q : ℝ) ^ 2 * δ ≤ 1
    · exact w.step hχ (by positivity) he hh
    exact (w.step hχ zero_le_one le_rfl (trivial_twisted_box hχ _ _ _)).enlarge
      (add_le_add (mul_le_mul_of_nonneg_right (le_of_not_ge he) hr) le_rfl)

theorem depth_exists16 {q : ℕ} {δ : ℝ} (hq : 1 ≤ q) (hd : 0 < δ) : ∃ i : ℕ, ratio16 q ^ i ≤ δ := by
  have hh := tendsto_pow_atTop_nhds_zero_of_lt_one (ratio16_range hq).1 (ratio16_range hq).2
  exact (hh.eventually (ge_mem_nhds hd)).exists

theorem TwistedJourney.finish {N t T v q j d i : ℕ} {δ : ℝ} {a_k : 𝓚} {h_poly M : Poly}
    {p : TwistedTune N t T v δ} {χ : Poly → ℂ} (hχ : AddCharOn N χ)
    (u : TwistedJourney p a_k h_poly q j d i M 0) (hq : 1 ≤ q) (hi : ratio16 q ^ i ≤ δ) :
    ‖totalTwisted N (-(C a_k⁻¹ * h_poly)) χ t (monics N)‖ ≤
      (1 + 256 * (q : ℝ) ^ 2) * δ * (kept (-(C a_k⁻¹ * h_poly)) t (monics N)).card := by
  refine ((u.bound hχ hq).enlarge ?_).all
  linarith

set_option maxHeartbeats 650000 in
theorem twisted_journey_plan (j i q v B : ℕ) (hv : 1 ≤ v) (hq : 4 * v ≤ q) :
    ∃ C_val : ℕ, 1 ≤ C_val ∧ ∀ {d T : ℕ}, C_val ≤ d → C_val * 𝓺 ^ d ≤ T →
      ((fixedMod j) ^ 𝓹).natDegree + 𝓹 * (j + 1) ≤ 𝓺 ^ d →
      ∀ {N t : ℕ} {δ : ℝ} (p : TwistedTune N t T v δ)
      (a_k : 𝓚), a_k ≠ 0 → ∀ (h_poly : Poly), h_poly ≠ 0 →
      h_poly - C (1 - a_k) * (X : Poly) ^ N ∈ vectors N →
      OriginTail δ j → ∀ {M : Poly} {h : ℕ},
      M.Monic → Includes M d → (∃ I : Poly, I.Monic ∧ M = I ^ 𝓹) →
      M.natDegree + h + 1 ≤ B * 𝓺 ^ d → TwistedJourney p a_k h_poly q j d i M h := by
  induction i generalizing B with
  | zero =>
    refine ⟨1, le_rfl, ?_⟩
    intro d T hd ht hj N t δ p a_k ha0 h_poly hh0 hh_top he M h hm hs hc hb
    rw [TwistedJourney]
    trivial
  | succ i ih =>
    obtain ⟨a, ha, ex⟩ := family_exists_general q (by omega)
    let R := B + 𝓹 * (a * B)
    obtain ⟨C_val, hC, next₀⟩ := ih ((1 + 5 * 𝓹) * R + 2)
    let W := C_val + R + 4 * (1 + 2 * q ^ 2) * R
    have hw : C_val ≤ W := by unfold W; omega
    refine ⟨W, hC.trans hw, ?_⟩
    intro d T hd ht hj N t δ p a_k ha0 h_poly hh0 hh_top he M h hm hs hc hb
    have hR : R * 𝓺 ^ d ≤ T :=
      (Nat.mul_le_mul_right _ (show R ≤ W by unfold W; omega)).trans ht
    have hT : 𝓺 ^ d ≤ T := (Nat.le_mul_of_pos_left _ (hC.trans hw)).trans ht
    have hh : 0 < d := hC.trans (hw.trans hd)
    let U := a * (M.natDegree + h + 1)
    have hu : U ≤ a * B * 𝓺 ^ d := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ hb
    have ht' : U ≤ T := hu.trans ((Nat.mul_le_mul_right _ (show a * B ≤ R by
      unfold R; have := Cost.scaled (a * B); omega)).trans hR)
    have hp := p.bound
    have hF_deg : (-(C a_k⁻¹ * h_poly)).natDegree ≤ N := by
      rw [natDegree_neg, natDegree_C_mul (inv_ne_zero ha0)]
      exact h_natDegree_le hh_top
    obtain ⟨f⟩ := ex (h := h) hm hF_deg (show a * (M.natDegree + h + 1) ≤ U from le_rfl)
      (by have := Nat.mul_le_mul_left 𝓹 ht'; omega)
    let g := f.enlarge ht'
    have hg := g.monic_mod hm
    have hL : g.L.natDegree ≤ U := f.limit
    have hg' : g.modAll.natDegree + h ≤ R * 𝓺 ^ d := by
      rw [Family.modAll, natDegree_mul hm.ne_zero (g.fixed.pow _).ne_zero, natDegree_pow]
      unfold R
      rw [add_mul, mul_assoc 𝓹 (a * B)]
      have := Nat.mul_le_mul_left 𝓹 (hL.trans hu)
      omega
    have hg₀ : g.modAll.natDegree ≤ R * 𝓺 ^ d := by omega
    have hg₁ := hg'.trans hR
    have sz : 4 * (1 + 2 * q ^ 2) * g.modAll.natDegree ≤ d * 𝓺 ^ d := by
      apply (Nat.mul_le_mul_left _ hg₀).trans
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ ((show 4 * (1 + 2 * q ^ 2) * R ≤ W by unfold W; omega).trans hd)
    obtain ⟨Z, hz, hz'⟩ := journey_root hg (show g.modAll.natDegree ≤ p.c by
      have := p.orbit; omega)
    have hc' := g.mod_cube hc
    rw [TwistedJourney]
    have := Cost.scaled (j + 1)
    refine ⟨g, Z, ⟨ha0, hh0, hh_top, hm, hs, hh, sz, hg₁, hc', hz, hz', hv, hq,
      by omega, by omega, he⟩, ?_⟩
    obtain ⟨J, hJ, hnew⟩ := journey_cube j hc'
    have hn : (newMod g.modAll j).Monic := hnew.symm ▸ hJ.pow 𝓹
    have hs' : Includes (newMod g.modAll j) d := fun P hP =>
      ((hs P hP).trans (dvd_mul_right M (g.L ^ 𝓹))).trans (dvd_mul_right _ _)
    exact next₀ (hw.trans hd) ((Nat.mul_le_mul_right _ hw).trans ht) hj p a_k ha0 h_poly hh0 hh_top he
      hn hs' ⟨J, hJ, hnew⟩ (journey_growth hg hg₀ hj)

theorem twisted_journey (j i q v : ℕ) (hv : 1 ≤ v) (hq : 4 * v ≤ q) :
    ∃ (T d : ℕ) (M : Poly), M.Monic ∧ ∀ {N t : ℕ} {δ : ℝ}
    (p : TwistedTune N t T v δ) (a_k : 𝓚), a_k ≠ 0 → ∀ (h_poly : Poly), h_poly ≠ 0 →
    h_poly - C (1 - a_k) * (X : Poly) ^ N ∈ vectors N → OriginTail δ j →
      TwistedJourney p a_k h_poly q j d i M 0 := by
  obtain ⟨C_val, hC, he⟩ := twisted_journey_plan j i q v (2 * 𝓹 + 1) hv hq
  let d := C_val + (((fixedMod j) ^ 𝓹).natDegree + 𝓹 * (j + 1))
  have hd : C_val ≤ d := Nat.le_add_right _ _
  have hj : ((fixedMod j) ^ 𝓹).natDegree + 𝓹 * (j + 1) ≤ 𝓺 ^ d := by
    exact (Nat.le_add_left _ C_val).trans ((show d < 2 ^ d from Nat.lt_two_pow_self).le.trans
      (Nat.pow_le_pow_left order_gt_one _))
  obtain ⟨M, hm, hs, hc, hb⟩ := journey_start d
  refine ⟨C_val * 𝓺 ^ d, d, M, hm, ?_⟩
  intro N t δ p a_k ha0 h_poly hh0 hh_top htail
  exact he hd le_rfl hj p a_k ha0 h_poly hh0 hh_top htail hm hs hc hb

end
end DswRoughEmpty

end
