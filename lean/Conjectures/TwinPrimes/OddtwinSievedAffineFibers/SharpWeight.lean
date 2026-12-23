import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Collapse
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.CuspBase
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.RatioBlocks

section
open scoped Classical Polynomial
open Polynomial Finset OddTwin FruitG1Affine.Dispersion FruitG1Affine.Collapse

noncomputable section
namespace FruitG1Affine.SharpWeight

variable {F : Type} [Field F] [Fintype F]

abbrev Point (F : Type) [Field F] (z s r : ℕ) :=
  (V F (2*z+s) × V F (2*z+s)) × (V F r × V F r)

def Hit (π D S N a a' b₁ b₂ E A t t' : F[X]) (l : ℕ) : Prop :=
  ∃ U V' : V F (l+1),
    π * D * S ∣ b₁ - a * E + t * N - U.val ∧
    π * D * S ∣ a' * A - b₂ + t' * N - V'.val

def points (z d r s : ℕ) (P R D S a a' b₁ b₂ : F[X]) :
    Finset (Point F z s r) :=
  univ.filter fun x =>
    let N := P * R * S
    N ∣ x.1.1.val * x.1.2.val - 1 ∧
    Hit P D S N a a' b₁ b₂ x.1.1.val x.1.2.val x.2.1.val x.2.2.val (d+r+s) ∧
    Hit R D S N a a' b₁ b₂ x.1.1.val x.1.2.val x.2.1.val x.2.2.val (d+r+s)

def CountBound (F : Type) [Field F] [Fintype F] : Prop :=
  ∀ {n z d r s m B : ℕ} {e : ℝ},
    Budget F n e B → z ≤ n → d ≤ z → r < z → s < z → m ≤ z →
    ∀ (h : F[X]) {D S : F[X]}, D.Monic → D.natDegree = r → S ≠ 0 → S.natDegree = s →
    ∀ (b₁ b₂ : F[X] → F[X]),
    (∀ a ∈ frequencies F m, (b₁ a.val).natDegree ≤ n) →
    (∀ a ∈ frequencies F m, (b₂ a.val).natDegree ≤ n) →
    (∑ p ∈ modPairs z h, ∑ a ∈ frequencies F m, ∑ a' ∈ frequencies F m,
      ((points z d r s p.1.val p.2.val D S a.val a'.val (b₁ a.val) (b₂ a'.val)).card : ℝ)) ≤
    (Fintype.card F : ℝ)^(((2*m + max (s+4*(d+r)) (z+max z (2*(d+r))) : ℕ) : ℝ) + 12*e + 8)

open FruitG1Affine.Cusp

def weightPlus (ψ : AddChar F ℂ) (P R D : F[X]) (H b f : ℕ) (y : Fin f → F) : ℂ :=
  ∑ a ∈ frequencies F (b-D.natDegree),
    ∑ t : V F H, ∑ t' : V F H,
      if D ∣ delta P R t.val t'.val then
        signs ψ t t' * evalHead ψ (a.val * (delta P R t.val t'.val / D)) y
      else 0

def ParsevalBound (F : Type) [Field F] [Fintype F] : Prop :=
  ∀ {n z H b f r B : ℕ} {e : ℝ},
    Budget F n e B → z ≤ n → 0 < H → H < z → b < z → r < b →
    f + 2*r + 1 = z + H + b → 2*b ≤ z+H →
    ∀ {ψ : AddChar F ℂ}, ψ ≠ 1 → ∀ {h : F[X]} {p : M F z × M F z}, p ∈ modPairs z h →
    (∑ D : M F r, ∑ y, ‖weight ψ p.1.val p.2.val D.val H b f y‖ ^ 2) ≤
      (Fintype.card F : ℝ)^(((f+2*H+b-r : ℕ) : ℝ) + 12*e + 8) ∧
    (2*z < f →
      (∑ D : M F r, (Fintype.card F : ℝ)^(f-2*z) *
        ∑ y, ‖weight ψ p.1.val p.2.val D.val H b f y -
             weightPlus ψ p.1.val p.2.val D.val H b f y‖ ^ 2) ≤
        (Fintype.card F : ℝ)^(((f+2*H+b-r : ℕ) : ℝ) + 12*e + 8))

end FruitG1Affine.SharpWeight
end
end

section
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open FruitG1Affine.Dispersion FruitG1Affine.Collapse FruitG1Affine.Cusp

noncomputable section
namespace FruitG1Affine.SharpWeight

variable {F : Type} [Field F] [Fintype F] {z H b f r n m B : ℕ}
variable {P R : M F z} {D : M F r} {ψ : AddChar F ℂ}

lemma sum_head (hψ : ψ ≠ 1) {A : F[X]} (ha : A ∈ V F f) :
    ∑ y : Fin f → F, evalHead ψ A y =
      if A = 0 then (Fintype.card F : ℂ)^f else 0 := by
  by_cases h : A = 0
  · simp [h,evalHead,AddChar.map_zero_eq_one]
  rw [ite_eq_right h]
  have hh := mem_degreeLT.mp ha
  rw [← natDegree_lt_iff_degree_lt h] at hh
  let i : Fin f := ⟨A.natDegree,hh⟩
  have hu : A.coeff i.val ≠ 0 := leadingCoeff_ne_zero.mpr h
  obtain ⟨c,hc⟩ := AddChar.ne_one_iff.mp hψ
  let t := fun j : Fin f => if i = j then c / A.coeff i.val else 0
  have ht : evalHead ψ A t ≠ 1 := by
    have he : ∑ j : Fin f, A.coeff j.val * t j = c := by
      rw [sum_eq_single i]
      · simp [t, mul_div_cancel₀ _ hu]
      · intro j _ hj
        simp [t,Ne.symm hj]
      · exact fun hi => (hi (mem_univ _)).elim
    rwa [evalHead,he]
  have hsum : (∑ y : Fin f → F, evalHead ψ A y) =
      evalHead ψ A t * ∑ y : Fin f → F, evalHead ψ A y := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.addLeft t) (evalHead ψ A)]
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    change evalHead ψ A (t+y) = _
    simp only [evalHead,Pi.add_apply,mul_add,sum_add_distrib,AddChar.map_add_eq_mul]
  exact (mul_eq_zero.mp (show (evalHead ψ A t-1) *
      (∑ y : Fin f → F, evalHead ψ A y) = 0 by linear_combination -hsum)).resolve_left
    (sub_ne_zero.mpr ht)

lemma head_mul (ψ : AddChar F ℂ) (A B : F[X]) (y : Fin f → F) :
    evalHead ψ A y * conj (evalHead ψ B y) = evalHead ψ (A-B) y := by
  unfold evalHead
  rw [conj_addChar_eq_neg,← AddChar.map_add_eq_mul,← sub_eq_add_neg]
  simp only [coeff_sub,sub_mul,sum_sub_distrib]

theorem packet_energy {ι : Type} (hψ : ψ ≠ 1) (I : Finset ι) (g : ι → F[X])
    (c : ι → ℂ) (hg : ∀ i ∈ I, g i ∈ V F f) (hc : ∀ i ∈ I, ‖c i‖ = 1)
    (hb : ∀ i ∈ I, (I.filter fun j => g j = g i).card ≤ B) :
    (∑ y : Fin f → F, ‖∑ i ∈ I, c i * evalHead ψ (g i) y‖^2) ≤
      I.card * (B * (Fintype.card F : ℝ)^f) := by
  have he (y : Fin f → F) :
      ((‖∑ i ∈ I, c i * evalHead ψ (g i) y‖^2 : ℝ) : ℂ) =
        ∑ i ∈ I, ∑ j ∈ I, c i * conj (c j) * evalHead ψ (g i-g j) y := by
    rw [Complex.ofReal_pow,← Complex.mul_conj',map_sum,sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [map_mul,mul_mul_mul_comm,head_mul]
  let T := ∑ y : Fin f → F, ‖∑ i ∈ I, c i * evalHead ψ (g i) y‖^2
  have hp : 0 ≤ T := sum_nonneg fun _ _ => sq_nonneg _
  have hs : (T:ℂ) = ∑ i ∈ I, ∑ j ∈ I.filter (fun j => g j = g i),
      c i * conj (c j) * (Fintype.card F : ℂ)^f := by
    unfold T
    rw [Complex.ofReal_sum]
    simp_rw [he]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_comm,sum_filter]
    refine sum_congr rfl fun j hj => ?_
    rw [← mul_sum,sum_head hψ ((V F f).sub_mem (hg i hi) (hg j hj))]
    by_cases h : g i = g j
    · rw [ite_eq_left (sub_eq_zero.mpr h),ite_eq_left h.symm]
    · rw [ite_eq_right (sub_ne_zero.mpr h),ite_eq_right (Ne.symm h),mul_zero]
  calc
    T = ‖(T:ℂ)‖ := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
    _ ≤ ∑ _i ∈ I, (B * (Fintype.card F : ℝ)^f) := by
      rw [hs]
      apply (norm_sum_le _ _).trans
      refine sum_le_sum fun i hi => ?_
      apply (norm_sum_le _ _).trans
      calc
        _ = ∑ _j ∈ I.filter (fun j => g j = g i), (Fintype.card F:ℝ)^f := by
          refine sum_congr rfl fun j hj => ?_
          rw [norm_mul,norm_mul,Complex.norm_conj,hc i hi,hc j (mem_filter.mp hj).1,
            one_mul,one_mul,norm_pow,Complex.norm_natCast]
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hb i hi)) (by positivity)
    _ = _ := by rw [sum_const,nsmul_eq_mul]

abbrev Marks (F : Type) [Field F] (H : ℕ) := V F H × V F H

def packet (P R D : F[X]) (m : ℕ) (T : Finset (Marks F H)) :
    Finset (V F m × Marks F H) :=
  frequencies F m ×ˢ T.filter fun x => D ∣ det P R x

def signal (P R D : F[X]) (x : V F m × Marks F H) : F[X] :=
  x.1.val * (det P R x.2 / D)

def band (ψ : AddChar F ℂ) (P R D : F[X]) (m : ℕ) (T : Finset (Marks F H))
    (y : Fin f → F) : ℂ :=
  ∑ x ∈ packet P R D m T, signs ψ x.2.1 x.2.2 * evalHead ψ (signal P R D x) y

omit [Fintype F] in
lemma mark_ne (hc : IsCoprime P.val R.val) (hz : H ≤ z)
    {x : Marks F H} (hx : x ≠ 0) : det P.val R.val x ≠ 0 := by
  intro h
  apply hx
  apply det_injective hc hz
  simpa [det,delta] using h

lemma signal_mem (hc : IsCoprime P.val R.val) (hz : H ≤ z)
    (hf : f+r+1 = z+H+m) {T : Finset (Marks F H)} (ht : ∀ t ∈ T, t ≠ 0)
    {x : V F m × Marks F H} (hx : x ∈ packet P.val R.val D.val m T) :
    signal P.val R.val D.val x ≠ 0 ∧ signal P.val R.val D.val x ∈ V F f := by
  obtain ⟨ha,htx⟩ := mem_product.mp hx
  obtain ⟨hm,hd⟩ := mem_filter.mp htx
  have hd₀ := mark_ne hc hz (ht _ hm)
  have hb := (mem_filter.mp ha).2
  have hn := div_ne hd₀ hd D.property.1
  have hn' := mul_ne_zero hb hn
  refine ⟨hn',?_⟩
  have hl := div_lt hd₀ hd D.property.1 (det_degree x.2 hd₀)
  have ha' := mem_degreeLT.mp x.1.property
  rw [← natDegree_lt_iff_degree_lt hb] at ha'
  rw [D.property.2] at hl
  rw [signal,mem_degreeLT,← natDegree_lt_iff_degree_lt hn',natDegree_mul hb hn]
  omega

lemma collisions (budget : lossAt F (20*n) B)
    (hc : IsCoprime P.val R.val) (hz : H ≤ z) (hf : f+r+1 = z+H+m) (hfn : f ≤ 20*n)
    {T : Finset (Marks F H)} (ht : ∀ t ∈ T, t ≠ 0)
    {x : V F m × Marks F H} (hx : x ∈ packet P.val R.val D.val m T) :
    ((packet P.val R.val D.val m T).filter
      (fun y => signal P.val R.val D.val y = signal P.val R.val D.val x)).card ≤
        B * Fintype.card F := by
  let g := signal P.val R.val D.val x
  obtain ⟨hgn,hgm⟩ := signal_mem hc hz hf ht hx
  have hdeg : g.natDegree ≤ 20*n :=
    ((natDegree_lt_iff_degree_lt hgn).mpr (mem_degreeLT.mp hgm)).le.trans hfn
  have hdiv := budget g hgn hdeg
  let code := fun y : V F m × Marks F H => (normalize y.1.val,y.1.val.leadingCoeff)
  calc
    _ ≤ (monicDivisors g ×ˢ (univ : Finset F)).card := by
      refine card_le_card_of_injOn code ?_ ?_
      · intro y hy
        obtain ⟨hy,he⟩ := mem_filter.mp hy
        have ha := (mem_filter.mp (mem_product.mp hy).1).2
        exact mem_product.mpr ⟨(mem_monicDivisors_iff hgn).mpr
          ⟨monic_normalize ha,(normalize_associated _).dvd.trans ⟨_,he.symm⟩⟩,mem_univ _⟩
      · intro y hy w hw he
        obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
        have ha : y.1.val = w.1.val := by
          calc
            _ = C y.1.val.leadingCoeff * normalize y.1.val := (leadingCoeff_mul_normalize _).symm
            _ = _ := by rw [h₁,h₂,leadingCoeff_mul_normalize]
        obtain ⟨hy,hy'⟩ := mem_filter.mp hy
        obtain ⟨hw,hw'⟩ := mem_filter.mp hw
        have hn := (mem_filter.mp (mem_product.mp hy).1).2
        have hdy := (mem_filter.mp (mem_product.mp hy).2).2
        have hdw := (mem_filter.mp (mem_product.mp hw).2).2
        have hsig := hy'.trans hw'.symm
        unfold signal at hsig
        rw [← ha] at hsig
        have hd := congrArg (D.val * ·) (mul_left_cancel₀ hn hsig)
        rw [EuclideanDomain.mul_div_cancel' D.property.1.ne_zero hdy,
          EuclideanDomain.mul_div_cancel' D.property.1.ne_zero hdw] at hd
        exact Prod.ext (Subtype.ext ha) (det_injective hc hz hd)
    _ ≤ _ := by rw [card_product,card_univ]; exact Nat.mul_le_mul_right _ hdiv

lemma packet_mass (budget : lossAt F (20*n) B)
    (hc : IsCoprime P.val R.val) (hz : H ≤ z) (hn : z ≤ n)
    {T : Finset (Marks F H)} (ht : ∀ t ∈ T, t ≠ 0) (m r : ℕ) :
    (∑ D : M F r, (packet P.val R.val D.val m T).card) ≤
      Fintype.card F ^ m * (T.card * B) := by
  have hf (x : Marks F H) (hx : x ∈ T) :
      ((univ : Finset (M F r)).filter fun D => D.val ∣ det P.val R.val x).card ≤ B := by
    have hx₀ := mark_ne hc hz (ht _ hx)
    apply le_trans _ (budget _ hx₀ ((det_degree x hx₀).le.trans (by omega)))
    refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro D hD
    exact (mem_monicDivisors_iff hx₀).mpr ⟨D.property.1,(mem_filter.mp hD).2⟩
  simp only [packet,card_product,← mul_sum]
  refine Nat.mul_le_mul ((card_le_univ _).trans_eq (card_V F _)) ?_
  calc
    _ = ∑ x ∈ T, ((univ : Finset (M F r)).filter fun D => D.val ∣ det P.val R.val x).card := by
      simp only [Finset.card_filter]
      rw [sum_comm]
    _ ≤ ∑ _x ∈ T, B := sum_le_sum hf
    _ = _ := by rw [sum_const,smul_eq_mul]

theorem band_mass (budget : lossAt F (20*n) B) (hψ : ψ ≠ 1)
    (hc : IsCoprime P.val R.val) (hz : H ≤ z) (hn : z ≤ n)
    (hf : f+r+1 = z+H+m) (hfn : f ≤ 20*n)
    {T : Finset (Marks F H)} (ht : ∀ t ∈ T, t ≠ 0) :
    (∑ D : M F r, ∑ y : Fin f → F, ‖band ψ P.val R.val D.val m T y‖^2) ≤
      (T.card:ℝ) * (B:ℝ)^2 * (Fintype.card F:ℝ)^(f+m+1) := by
  have hk : (∑ D : M F r, ((packet P.val R.val D.val m T).card:ℝ)) ≤
      (Fintype.card F:ℝ)^m * (T.card * (B:ℝ)) := by
    exact_mod_cast packet_mass budget hc hz hn ht m r
  calc
    _ ≤ ∑ D : M F r, ((packet P.val R.val D.val m T).card:ℝ) *
        (((B * Fintype.card F : ℕ):ℝ) * (Fintype.card F:ℝ)^f) := by
      refine sum_le_sum fun D _ => packet_energy hψ _ (signal P.val R.val D.val)
        (fun x => signs ψ x.2.1 x.2.2) (fun _ hx => (signal_mem hc hz hf ht hx).2)
        (fun x _ => norm_signs ψ _ _) (fun _ hx => collisions budget hc hz hf hfn ht hx)
    _ ≤ _ := by
      rw [← sum_mul]
      apply (mul_le_mul_of_nonneg_right hk (by positivity)).trans_eq
      rw [pow_succ _ (f+m),pow_add _ f,Nat.cast_mul]
      ring

def core (F : Type) [Field F] [Fintype F] (H : ℕ) : Finset (Marks F H) :=
  frequencies F H ×ˢ frequencies F H

def border (F : Type) [Field F] [Fintype F] (H : ℕ) : Finset (Marks F H) :=
  (univ \ core F H).erase 0

lemma core_ne {x : Marks F H} (hx : x ∈ core F H) : x ≠ 0 := by
  intro he
  exact (mem_filter.mp (mem_product.mp hx).1).2 (by subst x; rfl)

lemma core_card (F : Type) [Field F] [Fintype F] (H : ℕ) :
    (core F H).card ≤ Fintype.card F^(2*H) := by
  apply (card_le_univ _).trans
  change Fintype.card (V F H × V F H) ≤ _
  rw [Fintype.card_prod,card_V,two_mul,pow_add]

lemma border_card (F : Type) [Field F] [Fintype F] (H : ℕ) :
    (border F H).card ≤ 2 * Fintype.card F ^ H := by
  let V₀ := (univ : Finset (V F H))
  have hs : border F H ⊆ (V₀ ×ˢ {0}) ∪ ({0} ×ˢ V₀) := by
    rintro ⟨x,y⟩ hxy
    have hn := (mem_sdiff.mp (mem_erase.mp hxy).2).2
    by_cases hx : x.val = 0
    · have he : x = 0 := Subtype.ext hx
      exact mem_union_right _ (mem_product.mpr ⟨mem_singleton.mpr he,mem_univ _⟩)
    by_cases hy : y.val = 0
    · have he : y = 0 := Subtype.ext hy
      exact mem_union_left _ (mem_product.mpr ⟨mem_univ _,mem_singleton.mpr he⟩)
    exact (hn (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hx⟩,
      mem_filter.mpr ⟨mem_univ _,hy⟩⟩)).elim
  exact ((card_le_card hs).trans (card_union_le _ _)).trans
    (by simp [V₀,card_V,two_mul])

lemma band_expand (ψ : AddChar F ℂ) (P R D : F[X]) (m : ℕ) (T : Finset (Marks F H))
    (y : Fin f → F) :
    band ψ P R D m T y =
      ∑ a ∈ frequencies F m, ∑ x ∈ T,
        if D ∣ det P R x then signs ψ x.1 x.2 * evalHead ψ (a.val*(det P R x/D)) y else 0 := by
  simp only [band,packet,sum_product,sum_filter,signal]

lemma weight_eq (ψ : AddChar F ℂ) (P R D : F[X]) (H b : ℕ) (y : Fin f → F) :
    weight ψ P R D H b f y = band ψ P R D (b-D.natDegree) (core F H) y := by
  simp only [band_expand,weight,core,sum_product,det]
  refine sum_congr rfl fun a _ => sum_congr rfl fun t _ => sum_congr rfl fun t' _ => ?_
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

lemma diff_eq (ψ : AddChar F ℂ) (P R D : F[X]) (H b : ℕ) (y : Fin f → F) :
    weightPlus ψ P R D H b f y - weight ψ P R D H b f y =
      band ψ P R D (b-D.natDegree) (border F H) y +
        ((frequencies F (b-D.natDegree)).card : ℂ) := by
  let W := fun (a : V F (b-D.natDegree)) (x : Marks F H) =>
    if D ∣ det P R x then signs ψ x.1 x.2 * evalHead ψ (a.val*(det P R x/D)) y else 0
  have hz : (0 : Marks F H) ∈ univ \ core F H :=
    mem_sdiff.mpr ⟨mem_univ _,fun h => core_ne h rfl⟩
  have hs (a : V F (b-D.natDegree)) :
      (∑ x, W a x) - (∑ x ∈ core F H, W a x) = (∑ x ∈ border F H, W a x) + 1 := by
    have hw : W a 0 = 1 := by
      simp [W,det,delta,signs,evalHead,AddChar.map_zero_eq_one]
    have hb : (∑ x ∈ border F H, W a x) + W a 0 = ∑ x ∈ univ \ core F H, W a x :=
      sum_erase_add _ _ hz
    rw [hw] at hb
    rw [hb,sub_eq_iff_eq_add]
    exact (sum_sdiff (subset_univ (core F H))).symm
  have hp : weightPlus ψ P R D H b f y = ∑ a ∈ frequencies F (b-D.natDegree), ∑ x, W a x := by
    simp only [weightPlus,W,Fintype.sum_prod_type,det]
    refine sum_congr rfl fun a _ => sum_congr rfl fun t _ => sum_congr rfl fun t' _ => ?_
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  rw [hp,weight_eq,band_expand,band_expand,← sum_sub_distrib]
  change (∑ a ∈ frequencies F (b-D.natDegree), ((∑ x, W a x) - ∑ x ∈ core F H, W a x)) =
    (∑ a ∈ frequencies F (b-D.natDegree), ∑ x ∈ border F H, W a x) + _
  simp_rw [hs]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]

lemma one_weight (budget : lossAt F (20*n) B) (hψ : ψ ≠ 1)
    (hc : IsCoprime P.val R.val) (hz : H ≤ z) (hn : z ≤ n) (hb : b ≤ z)
    (hr : r ≤ b) (hf : f+2*r+1 = z+H+b) :
    (∑ D : M F r, ∑ y, ‖weight ψ P.val R.val D.val H b f y‖ ^ 2) ≤
      (B:ℝ)^2 * (Fintype.card F:ℝ)^(f+2*H+b-r+1) := by
  have h := band_mass (r := r) (m := b-r) (f := f) budget hψ hc hz hn
    (by omega) (by omega) (T := core F H) (fun _ hx => core_ne hx)
  have ht : ((core F H).card:ℝ) ≤ (Fintype.card F:ℝ)^(2*H) := by
    exact_mod_cast core_card F H
  calc
    _ = ∑ D : M F r, ∑ y : Fin f → F, ‖band ψ P.val R.val D.val (b-r) (core F H) y‖^2 := by
      refine sum_congr rfl fun D _ => sum_congr rfl fun y _ => ?_
      rw [weight_eq,D.property.2]
    _ ≤ _ := by
      apply h.trans
      apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (by positivity))
        (by positivity)).trans_eq
      rw [show f+2*H+b-r+1 = 2*H+(f+(b-r)+1) by omega,pow_add _ (2*H)]
      ring

lemma zero_pair (F : Type) [Field F] [Fintype F] (r f m : ℕ) :
    (∑ _D : M F r, ∑ _y : Fin f → F, ‖((frequencies F m).card : ℂ)‖^2) ≤
      (Fintype.card F : ℝ)^(r+f+2*m) := by
  have h : ((frequencies F m).card : ℝ) ≤ (Fintype.card F : ℝ)^m := by
    exact_mod_cast ((card_le_univ (frequencies F m)).trans_eq (card_V F _))
  simp only [sum_const,card_univ,card_M,Fintype.card_fun,Fintype.card_fin,
    nsmul_eq_mul,Complex.norm_natCast,Nat.cast_pow]
  rw [pow_add,pow_add,mul_comm 2 m,pow_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) h 2) (by positivity)) (by positivity)

lemma diff_mass (budget : lossAt F (20*n) B) (hψ : ψ ≠ 1)
    (hc : IsCoprime P.val R.val) (hz : H ≤ z) (hn : z ≤ n) (hb : b ≤ z)
    (hr : r ≤ b) (hf : f+2*r+1 = z+H+b) (hbh : 2*b ≤ z+H) (hbig : 2*z < f) :
    (∑ D : M F r, (Fintype.card F : ℝ)^(f-2*z) *
      ∑ y, ‖weight ψ P.val R.val D.val H b f y -
             weightPlus ψ P.val R.val D.val H b f y‖ ^ 2) ≤
      (4*(B:ℝ)^2+2) * (Fintype.card F:ℝ)^(f+2*H+b-r+1) := by
  let q := (Fintype.card F : ℝ)
  have hq : 1 ≤ q := Nat.one_le_cast.mpr Fintype.card_pos
  have hq₀ : 0 ≤ q := zero_le_one.trans hq
  let J := f+2*H+b-r+1
  let w := fun (D : M F r) (y : Fin f → F) =>
    band ψ P.val R.val D.val (b-r) (border F H) y
  let c : ℂ := (frequencies F (b-r)).card
  have hpart (D : M F r) (y : Fin f → F) :
      ‖weight ψ P.val R.val D.val H b f y - weightPlus ψ P.val R.val D.val H b f y‖^2 ≤
        2*(‖w D y‖^2 + ‖c‖^2) := by
    rw [norm_sub_rev,diff_eq,D.property.2]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans add_sq_le
  have hborder : ((border F H).card:ℝ) ≤ 2*q^H := by
    unfold q
    exact_mod_cast border_card F H
  have hm : q^(f-2*z)*(∑ D, ∑ y, ‖w D y‖^2) ≤ 2*(B:ℝ)^2*q^J := by
    have h := band_mass (r := r) (m := b-r) (f := f) budget hψ hc hz hn
      (by omega) (by omega) (T := border F H) (fun _ hx => (mem_erase.mp hx).1)
    apply (mul_le_mul_of_nonneg_left h (pow_nonneg hq₀ _)).trans
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hborder (by positivity)) (by positivity))
      (pow_nonneg hq₀ _)).trans
    calc
      _ = 2*(B:ℝ)^2*q^((f-2*z)+H+(f+(b-r)+1)) := by
        change q^(f-2*z)*(2*q^H*(B:ℝ)^2*q^(f+(b-r)+1)) = _
        rw [pow_add q (f-2*z+H),pow_add q (f-2*z)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq
        (by unfold J; omega)) (by positivity)
  have hz₀ : q^(f-2*z)*(∑ _D : M F r, ∑ _y : Fin f → F, ‖c‖^2) ≤ q^J := by
    apply (mul_le_mul_of_nonneg_left (zero_pair F r f (b-r)) (pow_nonneg hq₀ _)).trans
    change q^(f-2*z)*q^(r+f+2*(b-r)) ≤ q^J
    rw [← pow_add]
    exact pow_le_pow_right₀ hq (by unfold J; omega)
  calc
    _ ≤ ∑ D : M F r, q^(f-2*z) * ∑ y : Fin f → F, 2*(‖w D y‖^2 + ‖c‖^2) :=
      sum_le_sum fun D _ => mul_le_mul_of_nonneg_left (sum_le_sum fun y _ =>
        hpart D y) (pow_nonneg hq₀ _)
    _ = 2*(q^(f-2*z)*(∑ D, ∑ y, ‖w D y‖^2) +
        q^(f-2*z)*(∑ _D : M F r, ∑ _y : Fin f → F, ‖c‖^2)) := by
      simp only [← mul_sum,sum_add_distrib]
      ring
    _ ≤ 2*(2*(B:ℝ)^2*q^J + q^J) := mul_le_mul_of_nonneg_left (add_le_add hm hz₀) (by norm_num)
    _ = _ := by change _ = (4*(B:ℝ)^2+2)*q^J; ring

lemma absorb {e : ℝ} (bud : Budget F n e B) (J : ℕ) :
    (4*(B:ℝ)^2+2) * (Fintype.card F:ℝ)^(J+1) ≤
      (Fintype.card F:ℝ)^((J:ℝ)+12*e+8) := by
  let q := (Fintype.card F:ℝ)
  have hq : 1 < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hp := zero_lt_one.trans hq
  have hq₁ : 2 ≤ q := by
    have hh : 2 ≤ Fintype.card F := Fintype.one_lt_card
    unfold q
    exact_mod_cast hh
  have hh : 4*(B:ℝ)^2+2 ≤ q^(3:ℕ)*(q^e)^2 := by
    have ht : (B:ℝ)^2 ≤ (q^e)^2 := pow_le_pow_left₀ (by positivity) bud.bound 2
    have hk : 1 ≤ (q^e)^2 := one_le_pow₀ (le_trans (by norm_num : (1:ℝ) ≤ 3) bud.constant)
    have hl : 8 ≤ q^(3:ℕ) := (by norm_num : (8:ℝ) ≤ 2^3).trans
      (pow_le_pow_left₀ (by positivity) hq₁ 3)
    nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg (q^e))]
  apply (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ q^(J+1))).trans
  change q^(3:ℕ)*(q^e)^2*q^(J+1) ≤ q^((J:ℝ)+12*e+8)
  rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_natCast q (J+1),
    ← Real.rpow_natCast q 3,← Real.rpow_add hp,← Real.rpow_add hp]
  apply Real.rpow_le_rpow_of_exponent_le hq.le
  push_cast
  linarith [bud.unit]

theorem parseval (F : Type) [Field F] [Fintype F] : ParsevalBound F := by
  intro n z H b f r B e bud hz _hH hHz hb hr hf hbh ψ hψ h p hp
  have hc := coprime_modPairs hp
  constructor
  · apply (one_weight bud.loss hψ hc hHz.le hz hb.le hr.le hf).trans
    apply le_trans _ (absorb bud (f+2*H+b-r))
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (B:ℝ)]) (by positivity)
  · intro hbig
    exact (diff_mass bud.loss hψ hc hHz.le hz hb.le hr.le hf hbh hbig).trans
      (absorb bud (f+2*H+b-r))

end FruitG1Affine.SharpWeight
end
end

section
open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open FruitG1Affine.Dispersion FruitG1Affine.Collapse FruitG1Affine.Selberg FruitG1Affine.RatioBlocks

noncomputable section
namespace FruitG1Affine.SharpWeight

variable {F : Type} [Field F] [Fintype F] {z l n B m s r d : ℕ}
variable {T a a' b₁ b₂ : F[X]}

abbrev Pair (F : Type) [Field F] (l : ℕ) := V F (l+1) × V F (l+1)

def obstruction (a a' b₁ b₂ : F[X]) (x : Pair F l) : F[X] :=
  (b₁-x.1.val)*(b₂+x.2.val)-a*a'

def rows (z l : ℕ) (T a a' b₁ b₂ E : F[X]) : Finset (M F z × Pair F l) :=
  univ.filter fun x =>
    T ∣ E*a-(b₁-x.2.1.val) ∧
    T ∣ x.2.2.val-(a'*polyModInv T E-b₂) ∧
    x.1.val ∣ obstruction a a' b₁ b₂ x.2

def vanishing (l : ℕ) (a a' b₁ b₂ : F[X]) : Finset (Pair F l) :=
  univ.filter fun x => obstruction a a' b₁ b₂ x = 0

def special (z l : ℕ) (T a a' b₁ b₂ E : F[X]) : Finset (M F z × Pair F l) :=
  (univ ×ˢ vanishing l a a' b₁ b₂).filter fun x => T ∣ E*a-(b₁-x.2.1.val)

omit [Fintype F] in
lemma degree_box (x : V F (l+1)) : x.val.natDegree ≤ l := by
  by_cases hx : x.val = 0
  · simp [hx]
  have ht := mem_degreeLT.mp x.property
  rw [← natDegree_lt_iff_degree_lt hx] at ht
  exact Nat.le_of_lt_succ ht

omit [Fintype F] in
lemma obstruction_degree (hl : l ≤ 3*n) (ha : a.natDegree ≤ n) (ha' : a'.natDegree ≤ n)
    (h₁ : b₁.natDegree ≤ n) (h₂ : b₂.natDegree ≤ n) (x : Pair F l) :
    (obstruction a a' b₁ b₂ x).natDegree ≤ 20*n := by
  have hu := (natDegree_sub_le b₁ x.1.val).trans
    (max_le_max h₁ (degree_box x.1))
  have hv := (natDegree_add_le b₂ x.2.val).trans
    (max_le_max h₂ (degree_box x.2))
  exact (natDegree_sub_le _ _).trans (max_le
    (natDegree_mul_le.trans ((Nat.add_le_add hu hv).trans (by omega)))
    (natDegree_mul_le.trans (by omega)))

theorem vanishing_bound (budget : lossAt F (20*n) B)
    (ha : a ≠ 0) (ha' : a' ≠ 0) (hdeg : (a*a').natDegree ≤ 20*n)
    (l : ℕ) (b₁ b₂ : F[X]) :
    (vanishing l a a' b₁ b₂).card ≤ B * Fintype.card F := by
  have hn := mul_ne_zero ha ha'
  let S := vanishing l a a' b₁ b₂
  have he (x : Pair F l) (hx : x ∈ S) :
      (b₁-x.1.val)*(b₂+x.2.val) = a*a' :=
    sub_eq_zero.mp (mem_filter.mp hx).2
  have hne (x : Pair F l) (hx : x ∈ S) : b₁-x.1.val ≠ 0 := by
    intro h
    exact hn (by rw [← he x hx,h,zero_mul])
  let code := fun x : Pair F l => (normalize (b₁-x.1.val), (b₁-x.1.val).leadingCoeff)
  calc
    _ ≤ ((monicDivisors (a*a')) ×ˢ (univ : Finset F)).card := by
      refine card_le_card_of_injOn code ?_ ?_
      · intro x hx
        exact mem_product.mpr ⟨(mem_monicDivisors_iff hn).mpr
          ⟨monic_normalize (hne x hx), (normalize_associated _).dvd.trans
            ⟨_,(he x hx).symm⟩⟩,mem_univ _⟩
      · intro x hx y hy hxy
        obtain ⟨h₁,h₂⟩ := Prod.mk.inj hxy
        have hu : b₁-x.1.val = b₁-y.1.val := by
          calc
            _ = C (b₁-x.1.val).leadingCoeff * normalize (b₁-x.1.val) :=
              (leadingCoeff_mul_normalize _).symm
            _ = _ := by rw [h₁,h₂,leadingCoeff_mul_normalize]
        have hv := he y hy
        rw [← hu,← he x hx] at hv
        exact Prod.ext (Subtype.ext (sub_right_inj.mp hu))
          (Subtype.ext (add_left_cancel (mul_left_cancel₀ (hne x hx) hv.symm)))
    _ ≤ _ := by
      rw [card_product,card_univ]
      exact Nat.mul_le_mul_right _ (budget _ hn hdeg)

theorem special_bound (hc : (vanishing l a a' b₁ b₂).card ≤ B * Fintype.card F)
    (z : ℕ) (T E : F[X]) :
    (special z l T a a' b₁ b₂ E).card ≤
      Fintype.card F ^ z * (B * Fintype.card F) := by
  apply (card_filter_le _ _).trans
  rw [card_product,card_univ,card_M]
  exact Nat.mul_le_mul_left _ hc

theorem special_sum (ht : T.Monic)
    (hc : (vanishing l a a' b₁ b₂).card ≤ B * Fintype.card F) (z : ℕ) :
    (∑ e ∈ units T, (special z l T a a' b₁ b₂ e.val).card) ≤
      Fintype.card F ^ z * (B * Fintype.card F) *
        Fintype.card F ^ (content T a).natDegree := by
  let S := (univ : Finset (M F z)) ×ˢ vanishing l a a' b₁ b₂
  calc
    _ = ∑ x ∈ S, ((units T).filter fun e => T ∣ e.val*a-(b₁-x.2.1.val)).card := by
      simp only [special,S,Finset.card_filter]
      rw [sum_comm]
    _ ≤ ∑ _x ∈ S, Fintype.card F ^ (content T a).natDegree :=
      sum_le_sum fun x _ => card_linear_le ht a _
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      refine Nat.mul_le_mul_right _ ?_
      unfold S
      rw [card_product,card_univ,card_M]
      exact Nat.mul_le_mul_left _ hc

def ordinary (z l : ℕ) (T a a' b₁ b₂ E : F[X]) : Finset (M F z × Pair F l) :=
  (rows z l T a a' b₁ b₂ E).filter fun x => obstruction a a' b₁ b₂ x.2 ≠ 0

theorem ordinary_bound (ht : T.Monic) (budget : lossAt F (20*n) B)
    (hl : l ≤ 3*n) (ha : a.natDegree ≤ n) (ha' : a'.natDegree ≤ n)
    (h₁ : b₁.natDegree ≤ n) (h₂ : b₂.natDegree ≤ n) (z : ℕ) (E : F[X]) :
    (ordinary z l T a a' b₁ b₂ E).card ≤
      Fintype.card F ^ (2*(l+1-T.natDegree)) * B := by
  let P := ((univ : Finset (V F (l+1))).filter fun x => T ∣ x.val-(b₁-E*a)) ×ˢ
    ((univ : Finset (V F (l+1))).filter fun y => T ∣ y.val-(a'*polyModInv T E-b₂))
  let W := ordinary z l T a a' b₁ b₂ E
  have hm : ∀ x ∈ W, x.2 ∈ P := by
    intro x hx
    obtain ⟨hU,hV,_⟩ := (mem_filter.mp (mem_filter.mp hx).1).2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, by
      rwa [show x.2.1.val-(b₁-E*a) = E*a-(b₁-x.2.1.val) by ring]⟩,
      mem_filter.mpr ⟨mem_univ _,hV⟩⟩
  have hf (t : Pair F l) : (W.filter fun x => x.2 = t).card ≤ B := by
    by_cases h : obstruction a a' b₁ b₂ t = 0
    · have hem : (W.filter fun x => x.2 = t) = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
        obtain ⟨hx,hx'⟩ := mem_filter.mp hx
        exact (mem_filter.mp hx).2 (hx'.symm ▸ h)
      rw [hem,card_empty]
      exact Nat.zero_le _
    refine le_trans ?_ (budget _ h (obstruction_degree hl ha ha' h₁ h₂ t))
    refine card_le_card_of_injOn (fun x => x.1.val) ?_ ?_
    · intro x hx
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      have hd := (mem_filter.mp (mem_filter.mp hx).1).2.2.2
      exact (mem_monicDivisors_iff h).mpr ⟨x.1.property.1,hx' ▸ hd⟩
    · intro x hx y hy he
      exact Prod.ext (Subtype.ext he) ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have hw := sum_fiberwise_of_maps_to hm (fun _ => (1 : ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at hw
  change W.card ≤ _
  rw [← hw]
  refine (sum_le_sum fun t _ => hf t).trans ?_
  rw [sum_const,smul_eq_mul]
  refine Nat.mul_le_mul_right _ ?_
  unfold P
  rw [card_product,two_mul,pow_add]
  exact Nat.mul_le_mul (card_V_dvd_sub_le ht.ne_zero _ _) (card_V_dvd_sub_le ht.ne_zero _ _)

theorem rows_le (z l : ℕ) (T a a' b₁ b₂ E : F[X]) :
    (rows z l T a a' b₁ b₂ E).card ≤
      (ordinary z l T a a' b₁ b₂ E).card + (special z l T a a' b₁ b₂ E).card := by
  apply le_trans _ (card_union_le _ _)
  refine card_le_card fun x hx => ?_
  by_cases he : obstruction a a' b₁ b₂ x.2 = 0
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,he⟩⟩,(mem_filter.mp hx).2.1⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨hx,he⟩)

variable {π D S N : F[X]}

def Link (π D S N a a' b₁ b₂ : F[X]) (x : Point F z s r) (u : Pair F l) : Prop :=
  π*D*S ∣ b₁-a*x.1.1.val+x.2.1.val*N-u.1.val ∧
  π*D*S ∣ a'*x.1.2.val-b₂+x.2.2.val*N-u.2.val

omit [Fintype F] in
lemma inverse_unit {E A : F[X]} (h : T ∣ E*A-1) : IsCoprime E T := by
  obtain ⟨u,hu⟩ := h
  exact ⟨A,-u,by linear_combination hu⟩

omit [Fintype F] in
lemma Link.reduce {x : Point F z s r} {u : Pair F l}
    (hx : Link π D S N a a' b₁ b₂ x u) {M : F[X]} (hm : M ∣ π*D*S) (hc : M ∣ N) :
    M ∣ b₁-u.1.val-a*x.1.1.val ∧ M ∣ b₂+u.2.val-a'*x.1.2.val := by
  constructor
  · have hh := dvd_sub (hm.trans hx.1) (dvd_mul_of_dvd_right hc x.2.1.val)
    convert hh using 1
    ring
  · have hh := dvd_sub (dvd_mul_of_dvd_right hc x.2.2.val) (hm.trans hx.2)
    convert hh using 1
    ring

omit [Fintype F] in
lemma Link.factor {x : Point F z s r} {u : Pair F l}
    (hx : Link π D S N a a' b₁ b₂ x u)
    (hp : π ∣ N) (hd : N ∣ x.1.1.val*x.1.2.val-1) :
    π ∣ obstruction a a' b₁ b₂ u := by
  obtain ⟨⟨c,hc⟩,⟨t,ht⟩⟩ := hx.reduce
    ((dvd_mul_right π D).trans (dvd_mul_right _ S)) hp
  obtain ⟨v,hv⟩ := hp.trans hd
  refine ⟨c*(b₂+u.2.val)+a*x.1.1.val*t+a*a'*v,?_⟩
  unfold obstruction
  linear_combination (b₂+u.2.val)*hc + a*x.1.1.val*ht + a*a'*hv

lemma Link.row {x : Point F z s r} {u : Pair F l} {P : M F z}
    (hx : Link P.val D S N a a' b₁ b₂ x u)
    (hp : P.val ∣ N) (hs : S ∣ N) (ht : T ∣ S)
    (hd : N ∣ x.1.1.val*x.1.2.val-1)
    {E : F[X]} (he : T ∣ E-x.1.1.val) :
    (P,u) ∈ rows z l T a a' b₁ b₂ E := by
  obtain ⟨hu,hv⟩ := hx.reduce (ht.trans (dvd_mul_left S _)) (ht.trans hs)
  have hi : T ∣ E*x.1.2.val-1 := by
    have hh := dvd_add (dvd_mul_of_dvd_left he x.1.2.val) ((ht.trans hs).trans hd)
    convert hh using 1
    ring
  have hinv := dvd_sub_polyModInv_of_mul_sub_one (inverse_unit hi) hi
  refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, hx.factor hp hd⟩
  · have hh := dvd_sub (dvd_mul_of_dvd_right he a) hu
    convert hh using 1
    ring
  · have hh := dvd_add hv (dvd_mul_of_dvd_right hinv a')
    convert hh using 1
    ring

omit [Fintype F] in
lemma low_eq {u v : V F l} (h : T ∣ u.val-v.val) (ht : T.natDegree = l) : u = v := by
  apply Subtype.ext
  apply sub_eq_zero.mp
  by_contra hn
  have hh := mem_degreeLT.mp ((V F l).sub_mem u.property v.property)
  rw [← natDegree_lt_iff_degree_lt hn] at hh
  exact hh.not_ge (ht.ge.trans (natDegree_le_of_dvd h hn))

omit [Fintype F] in
lemma Link.recover {x y : Point F z s r} {u : Pair F l}
    (hx : Link π D S N a a' b₁ b₂ x u) (hy : Link π D S N a a' b₁ b₂ y u)
    (hp : π ∣ N) (hc : IsCoprime π a) : π ∣ x.1.1.val-y.1.1.val := by
  have hm : π ∣ π*D*S := (dvd_mul_right π D).trans (dvd_mul_right _ S)
  apply hc.dvd_of_dvd_mul_left
  have hh := dvd_sub (hy.reduce hm hp).1 (hx.reduce hm hp).1
  convert hh using 1
  ring

omit [Fintype F] in
lemma recover_shift {P R U : F[X]} {t t' : V F r}
    (hc : IsCoprime D R) (hd : D.natDegree = r) (hp : P ≠ 0) (hs : S ≠ 0)
    (h₁ : P*D*S ∣ U + t.val*(P*R*S)) (h₂ : P*D*S ∣ U + t'.val*(P*R*S)) : t = t' := by
  have hv := dvd_sub h₁ h₂
  rw [add_sub_add_left_eq_sub,← sub_mul] at hv
  apply low_eq (T := D) _ hd
  apply hc.dvd_of_dvd_mul_right
  apply (mul_dvd_mul_iff_left (mul_ne_zero hp hs)).mp
  convert hv using 1 <;> ring

omit [Fintype F] in
lemma short_prime (P : M F z) (hp : Irreducible P.val) {x : F[X]}
    (hx : x ≠ 0) (hd : x.natDegree < z) : IsCoprime P.val x := by
  refine hp.coprime_iff_not_dvd.mpr fun h => ?_
  exact hd.not_ge (P.property.2.ge.trans (natDegree_le_of_dvd h hx))

omit [Fintype F] in
lemma pair_recover {P R : M F z} (hp : Irreducible P.val) (hq : Irreducible R.val)
    (hc : IsCoprime P.val R.val)
    (hs : S ≠ 0) (hss : S.natDegree = s) (hsz : s < z)
    (hd : D ≠ 0) (hdr : D.natDegree = r) (hrz : r < z)
    (ha : a ≠ 0) (haz : a.natDegree < z)
    {x y : Point F z s r} {u v : Pair F l}
    (hx : P.val*R.val*S ∣ x.1.1.val*x.1.2.val-1)
    (hy : P.val*R.val*S ∣ y.1.1.val*y.1.2.val-1)
    (he : S ∣ x.1.1.val-y.1.1.val)
    (hx₁ : Link P.val D S (P.val*R.val*S) a a' b₁ b₂ x u)
    (hy₁ : Link P.val D S (P.val*R.val*S) a a' b₁ b₂ y u)
    (hx₂ : Link R.val D S (P.val*R.val*S) a a' b₁ b₂ x v)
    (hy₂ : Link R.val D S (P.val*R.val*S) a a' b₁ b₂ y v) :
    x = y := by
  have hp₁ := P.property.1.ne_zero
  have hq₁ := R.property.1.ne_zero
  have hn : (P.val*R.val*S).natDegree = 2*z+s := by
    rw [natDegree_mul (mul_ne_zero hp₁ hq₁) hs,natDegree_mul hp₁ hq₁,
      P.property.2,R.property.2,hss,two_mul]
  have hep := hx₁.recover hy₁ ((dvd_mul_right _ R.val).trans (dvd_mul_right _ S))
    (short_prime P hp ha haz)
  have heq := hx₂.recover hy₂ ((dvd_mul_left _ P.val).trans (dvd_mul_right _ S))
    (short_prime R hq ha haz)
  have hps := short_prime P hp hs (hss.trans_lt hsz)
  have hqs := short_prime R hq hs (hss.trans_lt hsz)
  have he₁ : x.1.1 = y.1.1 :=
    low_eq ((hps.mul_left hqs).mul_dvd (hc.mul_dvd hep heq) he) hn
  have he₂ : x.1.2 = y.1.2 := by
    rw [← he₁] at hy
    apply low_eq _ hn
    apply (inverse_unit hx).symm.dvd_of_dvd_mul_left
    simpa only [sub_sub_sub_cancel_right, mul_sub] using dvd_sub hx hy
  have hu := hy₁.1
  have hv := hy₁.2
  rw [← he₁] at hu
  rw [← he₂] at hv
  have hrd := (short_prime R hq hd (hdr.trans_lt hrz)).symm
  refine Prod.ext (Prod.ext he₁ he₂) (Prod.ext ?_ ?_)
  · apply recover_shift (U := b₁-a*x.1.1.val-u.1.val) hrd hdr hp₁ hs
    · convert hx₁.1 using 1
      ring
    · convert hu using 1
      ring
  · apply recover_shift (U := a'*x.1.2.val-b₂-u.2.val) hrd hdr hp₁ hs
    · convert hx₁.2 using 1
      ring
    · convert hv using 1
      ring

def admissible (z l : ℕ) (T a a' b₁ b₂ : F[X]) :=
  (units T).sigma fun e =>
    rows z l T a a' b₁ b₂ e.val ×ˢ rows z l T a a' b₁ b₂ e.val

lemma admissible_card (z l : ℕ) (T a a' b₁ b₂ : F[X]) :
    (admissible z l T a a' b₁ b₂).card =
      ∑ e ∈ units T, (rows z l T a a' b₁ b₂ e.val).card ^ 2 := by
  simp only [admissible,card_sigma,card_product,sq]

set_option maxHeartbeats 900000 in
theorem reduce_points (h : F[X]) (d : ℕ) (hs : S ≠ 0) (hss : S.natDegree = s) (hsz : s < z)
    (hd : D ≠ 0) (hdr : D.natDegree = r) (hrz : r < z)
    (ha : a ≠ 0) (haz : a.natDegree < z) (a' b₁ b₂ : F[X]) :
    (∑ p ∈ modPairs z h, (points z d r s p.1.val p.2.val D S a a' b₁ b₂).card) ≤
    (admissible z (d+r+s) (normalize S) a a' b₁ b₂).card := by
  let W := (modPairs z h).sigma fun p => points z d r s p.1.val p.2.val D S a a' b₁ b₂
  let T := normalize S
  have ht : T.Monic := monic_normalize hs
  have hm : T ∣ S := (normalize_associated S).dvd
  let C₀ := fun x : ↥W => x.val.1.1.val*x.val.1.2.val*S
  let E := fun x : ↥W => rep ht x.val.2.1.1.val
  have hl (x : ↥W) :
      C₀ x ∣ x.val.2.1.1.val*x.val.2.1.2.val-1 ∧
      (∃ u : Pair F (d+r+s),
        Link x.val.1.1.val D S (C₀ x) a a' b₁ b₂ x.val.2 u) ∧
      (∃ v : Pair F (d+r+s),
        Link x.val.1.2.val D S (C₀ x) a a' b₁ b₂ x.val.2 v) := by
    obtain ⟨hc,⟨u,v,hu⟩,⟨u',v',hv⟩⟩ := (mem_filter.mp (mem_sigma.mp x.property).2).2
    exact ⟨hc,⟨(u,v),hu⟩,⟨(u',v'),hv⟩⟩
  choose u hu using fun x => (hl x).2.1
  choose v hv using fun x => (hl x).2.2
  let code := fun x : ↥W =>
    (⟨E x,((x.val.1.1,u x),(x.val.1.2,v x))⟩ :
        Σ _ : V F T.natDegree, (M F z × Pair F (d+r+s)) × (M F z × Pair F (d+r+s)))
  have he (x : ↥W) : T ∣ (E x).val-x.val.2.1.1.val := rep_mod ht _
  have hmap (x : ↥W) : code x ∈ admissible z (d+r+s) T a a' b₁ b₂ := by
    have hsx : S ∣ C₀ x := dvd_mul_left _ _
    have hxc := (hl x).1
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_product.mpr ⟨?_,?_⟩⟩
    · apply inverse_unit (A := x.val.2.1.2.val)
      have hh := dvd_add (dvd_mul_of_dvd_left (he x) x.val.2.1.2.val)
        ((hm.trans hsx).trans hxc)
      change T ∣ (E x).val*x.val.2.1.2.val-1
      convert hh using 1
      ring
    · exact (hu x).row ((dvd_mul_right _ _).trans (dvd_mul_right _ S)) hsx hm hxc (he x)
    · exact (hv x).row ((dvd_mul_left _ _).trans (dvd_mul_right _ S)) hsx hm hxc (he x)
  have hi : Function.Injective code := by
    intro x y hxy
    have hre : E x = E y := congrArg Sigma.fst hxy
    have hrow : ((x.val.1.1,u x),(x.val.1.2,v x)) =
        ((y.val.1.1,u y),(y.val.1.2,v y)) := congrArg (fun t => t.2) hxy
    obtain ⟨hL,hR⟩ := Prod.mk.inj hrow
    obtain ⟨hp,huv⟩ := Prod.mk.inj hL
    obtain ⟨hq,hvv⟩ := Prod.mk.inj hR
    have hmem := (mem_sigma.mp x.property).1
    obtain ⟨hp₀,hq₀⟩ := mem_product.mp (mem_filter.mp hmem).1
    have hyp := (hl y).1
    have hy₁ := hu y
    have hy₂ := hv y
    unfold C₀ at hyp hy₁ hy₂
    rw [← hp,← hq] at hyp
    rw [← hp,← hq,← huv] at hy₁
    rw [← hp,← hq,← hvv] at hy₂
    have he' := he y
    rw [← hre] at he'
    have heq : S ∣ x.val.2.1.1.val-y.val.2.1.1.val := by
      apply (normalize_associated S).symm.dvd.trans
      simpa only [sub_sub_sub_cancel_left] using dvd_sub he' (he x)
    have hx := pair_recover (mem_filter.mp hp₀).2.1 (mem_filter.mp hq₀).2.1
      (coprime_modPairs hmem) hs hss hsz hd hdr hrz ha haz (hl x).1 hyp heq
      (hu x) hy₁ (hv x) hy₂
    exact Subtype.ext (Sigma.ext (Prod.ext hp hq) (heq_of_eq hx))
  have hw : W.card =
      ∑ p ∈ modPairs z h, (points z d r s p.1.val p.2.val D S a a' b₁ b₂).card :=
    by unfold W; rw [card_sigma]
  rw [← hw,← Fintype.card_coe]
  rw [← card_univ]
  exact card_le_card_of_injOn code (fun x _ => hmap x) hi.injOn

private lemma squares {ι : Type} (I : Finset ι) (c k : ι → ℕ) {U V W G : ℕ}
    (hu : I.card ≤ U) (hc : ∀ i ∈ I, c i ≤ V+k i)
    (hk : ∀ i ∈ I, k i ≤ W) (hm : ∑ i ∈ I, k i ≤ W*G) :
    ∑ i ∈ I, c i ^ 2 ≤ 2 * (U*V^2 + W^2*G) := by
  calc
    _ ≤ ∑ i ∈ I, 2 * (V^2 + W*k i) := by
      refine sum_le_sum fun i hi => ?_
      apply (Nat.pow_le_pow_left (hc i hi) 2).trans
      have hsq : (V+k i)^2 ≤ 2*(V^2+k i*k i) := by
        rw [← sq (k i)]
        exact_mod_cast (add_sq_le (a := (V:ℤ)) (b := (k i:ℤ)))
      exact hsq.trans (Nat.mul_le_mul_left _ (Nat.add_le_add le_rfl
        (Nat.mul_le_mul_right _ (hk i hi))))
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,sq W,mul_assoc W]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right _ hu)
        (Nat.mul_le_mul_left _ hm))

private lemma two_scales {q E : ℕ} (hq : 1 ≤ q)
    (h₁ : s+4*(d+r) ≤ E) (h₂ : 2*z ≤ E) (B t : ℕ) :
    2 * (q^s*(q^(2*(d+r+1))*B)^2+(q^z*(B*q))^2*q^t) ≤
      4*B^2*q^(E+4)*q^t := by
  have p₁ : q^(s+2*(2*(d+r+1))) ≤ q^(E+4) := Nat.pow_le_pow_right hq (by omega)
  have p₂ : q^(2*(z+1)) ≤ q^(E+4) := Nat.pow_le_pow_right hq (by omega)
  have hq' : 1 ≤ q^t := one_le_pow₀ hq
  calc
    _ = 2 * (B^2*q^(s+2*(2*(d+r+1))) + B^2*q^(2*(z+1))*q^t) := by
      rw [pow_add _ s,mul_comm 2 (2*(d+r+1)),pow_mul q _ 2,
        mul_comm 2 (z+1),pow_mul q (z+1),pow_succ q z]
      ring
    _ ≤ 2 * (B^2*q^(E+4)*q^t + B^2*q^(E+4)*q^t) := by
      apply Nat.mul_le_mul_left
      apply Nat.add_le_add
      · exact (Nat.mul_le_mul_left _ p₁).trans (Nat.le_mul_of_pos_right _ hq')
      · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ p₂)
    _ = _ := by ring

lemma admissible_bound (budget : lossAt F (20*n) B) (ht : T.Monic)
    (hz : z ≤ n) (hd : d ≤ z) (hr : r < z) (hs : s < z) (hts : T.natDegree = s)
    (ha : a ≠ 0) (ha' : a' ≠ 0) (hza : a.natDegree ≤ n) (hza' : a'.natDegree ≤ n)
    (h₁ : b₁.natDegree ≤ n) (h₂ : b₂.natDegree ≤ n) :
    (admissible z (d+r+s) T a a' b₁ b₂).card ≤
    4*B^2*Fintype.card F^(max (s+4*(d+r)) (z+max z (2*(d+r)))+4) *
      Fintype.card F^(content T a).natDegree := by
  have hv := vanishing_bound budget ha ha'
    (natDegree_mul_le.trans (by omega)) (d+r+s) b₁ b₂
  have ho (e : F[X]) := ordinary_bound ht budget (l := d+r+s)
    (by omega) hza hza' h₁ h₂ z e
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  rw [admissible_card]
  apply le_trans _ (two_scales (E := max (s+4*(d+r)) (z+max z (2*(d+r))))
    (s := s) (d := d) (r := r) (z := z) hq
    (le_max_left _ _) (by omega) B (content T a).natDegree)
  refine squares (units T) _ (fun e => (special z (d+r+s) T a a' b₁ b₂ e.val).card)
    ((units_card T).trans_eq (by rw [hts])) ?_
    (fun e _ => special_bound hv z T e.val) (special_sum ht hv z)
  intro e _
  apply (rows_le _ _ _ _ _ _ _ _).trans
  have hh := ho e.val
  rw [show d+r+s+1-T.natDegree = d+r+1 by omega] at hh
  exact Nat.add_le_add hh le_rfl

lemma frequency_card (F : Type) [Field F] [Fintype F] (m : ℕ) :
    (frequencies F m).card ≤ Fintype.card F ^ m :=
  (card_le_univ _).trans_eq (card_V F _)

lemma frequency_mass (ht : T.Monic) (m : ℕ) :
    (∑ a ∈ frequencies F m, Fintype.card F ^ (content T a.val).natDegree) ≤
      (monicDivisors T).card * Fintype.card F ^ m := by
  have hsub : (frequencies F m).image Subtype.val ⊆ (low F m).erase 0 := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact mem_erase.mpr ⟨(mem_filter.mp ha).2,mem_low.mpr a.property⟩
  apply le_trans _ (content_mass ht m)
  refine le_trans ?_ (sum_le_sum_of_subset hsub)
  rw [sum_image Subtype.val_injective.injOn]

omit [Fintype F] in
lemma degree_nonzero {x : V F m} (hx : x.val ≠ 0) : x.val.natDegree < m := by
  rw [natDegree_lt_iff_degree_lt hx]
  exact mem_degreeLT.mp x.property

lemma count_nat {D S : F[X]} (budget : lossAt F (20*n) B) (hz : z ≤ n) (hd : d ≤ z)
    (hr : r < z) (hs : s < z) (hm : m ≤ z)
    (h : F[X]) (hD : D.Monic) (hDr : D.natDegree = r)
    (hS : S ≠ 0) (hSs : S.natDegree = s) (b₁ b₂ : F[X] → F[X])
    (h₁ : ∀ a ∈ frequencies F m, (b₁ a.val).natDegree ≤ n)
    (h₂ : ∀ a ∈ frequencies F m, (b₂ a.val).natDegree ≤ n) :
    (∑ p ∈ modPairs z h, ∑ a ∈ frequencies F m, ∑ a' ∈ frequencies F m,
      (points z d r s p.1.val p.2.val D S a.val a'.val (b₁ a.val) (b₂ a'.val)).card) ≤
    4*B^3*Fintype.card F^(2*m + max (s+4*(d+r)) (z+max z (2*(d+r))) + 4) := by
  let U := 4*B^2*Fintype.card F^(max (s+4*(d+r)) (z+max z (2*(d+r))) + 4)
  let G := fun a : V F m => Fintype.card F ^ (content (normalize S) a.val).natDegree
  have ht := monic_normalize hS
  have hts : (normalize S).natDegree = s := by rw [natDegree_normalize,hSs]
  have hmass : ∑ a ∈ frequencies F m, G a ≤ B*Fintype.card F^m :=
    (frequency_mass ht m).trans (Nat.mul_le_mul_right _ (budget _ ht.ne_zero (by omega)))
  rw [sum_comm]
  calc
    _ ≤ ∑ a ∈ frequencies F m, ∑ _a' ∈ frequencies F m, U * G a := by
      refine sum_le_sum fun a ha => ?_
      rw [sum_comm]
      refine sum_le_sum fun a' ha' => ?_
      have hn := (mem_filter.mp ha).2
      have hn' := (mem_filter.mp ha').2
      have hz₁ := (degree_nonzero hn).trans_le hm
      have hz₂ := (degree_nonzero hn').trans_le hm
      exact (reduce_points h d hS hSs hs hD.ne_zero hDr hr hn hz₁ a'.val
        (b₁ a.val) (b₂ a'.val)).trans
        (admissible_bound budget ht hz hd hr hs hts hn hn' (by omega) (by omega)
          (h₁ a ha) (h₂ a' ha'))
    _ ≤ Fintype.card F^m * (U * (B*Fintype.card F^m)) := by
      simp only [sum_const,smul_eq_mul,← mul_sum]
      exact Nat.mul_le_mul (frequency_card _ _) (Nat.mul_le_mul_left _ hmass)
    _ = _ := by
      unfold U
      rw [Nat.add_assoc (2*m),pow_add _ (2*m),two_mul m,pow_add _ m]
      ring

theorem count_bound {n z d r s m B : ℕ} {e : ℝ}
    (bud : Budget F n e B) (hz : z ≤ n) (hd : d ≤ z)
    (hr : r < z) (hs : s < z) (hm : m ≤ z)
    (h : F[X]) {D S : F[X]} (hD : D.Monic) (hDr : D.natDegree = r)
    (hS : S ≠ 0) (hSs : S.natDegree = s)
    (b₁ b₂ : F[X] → F[X])
    (h₁ : ∀ a ∈ frequencies F m, (b₁ a.val).natDegree ≤ n)
    (h₂ : ∀ a ∈ frequencies F m, (b₂ a.val).natDegree ≤ n) :
    (∑ p ∈ modPairs z h, ∑ a ∈ frequencies F m, ∑ a' ∈ frequencies F m,
      ((points z d r s p.1.val p.2.val D S a.val a'.val (b₁ a.val) (b₂ a'.val)).card : ℝ)) ≤
    (Fintype.card F : ℝ)^(((2*m + max (s+4*(d+r)) (z+max z (2*(d+r))) : ℕ) : ℝ) + 12*e + 8) := by
  let q := (Fintype.card F : ℝ)
  have hq : 1 < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hq₀ : 0 < q := zero_lt_one.trans hq
  let j := 2*m + max (s+4*(d+r)) (z+max z (2*(d+r)))
  have hh : (∑ p ∈ modPairs z h, ∑ a ∈ frequencies F m, ∑ a' ∈ frequencies F m,
      ((points z d r s p.1.val p.2.val D S a.val a'.val (b₁ a.val) (b₂ a'.val)).card : ℝ)) ≤
      4*(B:ℝ)^3*q^(j+4) := by
    unfold q j
    exact_mod_cast count_nat bud.loss hz hd hr hs hm h hD hDr hS hSs b₁ b₂ h₁ h₂
  apply hh.trans
  have hfour : (4:ℝ) ≤ q^(2:ℕ) := by
    have htwo : 2 ≤ q := by
      have h : 2 ≤ Fintype.card F := Fintype.one_lt_card
      unfold q
      exact_mod_cast h
    nlinarith
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul hfour (pow_le_pow_left₀ (Nat.cast_nonneg B) bud.bound 3)
      (by positivity) (by positivity)) (by positivity : 0 ≤ q^(j+4))).trans
  change q^(2:ℕ)*(q^e)^3*q^(j+4) ≤ q^((j:ℝ)+12*e+8)
  rw [← Real.rpow_mul_natCast hq₀.le,← Real.rpow_natCast q (j+4),
    ← Real.rpow_natCast q 2,← Real.rpow_add hq₀,← Real.rpow_add hq₀]
  apply Real.rpow_le_rpow_of_exponent_le hq.le
  push_cast
  linarith [bud.unit]

theorem bound (F : Type) [Field F] [Fintype F] : CountBound F := by
  intro n z d r s m B e bud hz hd hr hs hm h D S hD hDr hS hSs b₁ b₂ h₁ h₂
  exact count_bound bud hz hd hr hs hm h hD hDr hS hSs b₁ b₂ h₁ h₂

end FruitG1Affine.SharpWeight
end
end
