import Conjectures.Cuts.Refute7e056058e0767656293a7779.P002

/-! Sign coefficients and moment bounds for stars of triples. The signs use
one slot in each of h rows rather than all subsets. The argument follows
the triangle comparison in Hexagon 2612.02598v2, section 2.3. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Count
variable {X V J : Type} [Fintype X] [Fintype V] [Fintype J] [DecidableEq J]
  {S A B C : Finset J} {h m : ℕ}

private def lane (S : Finset J) (f : V → ℝ) (z : J → V) :=
  ∏ i ∈ S, f (z i)

private def marked (S A : Finset J) (f : V → ℝ) (z : J → V) :=
  (∏ i ∈ S, (f (z i)-1)/2) * ∏ i ∈ A, (f (z i)+1)/2

private lemma center_perm (π : Prob V) (μ : Prob X) (σ : Equiv.Perm J)
    (f : (J → V) × X → ℝ) :
    (centerLaw J π μ).avg (fun z => f (z.1 ∘ σ,z.2)) = (centerLaw J π μ).avg f := by
  rw [centerLaw,Prob.avg_prod,Prob.avg_prod]
  exact Prob.avg_pi_perm π (fun y => μ.avg fun x => f (y,x)) σ

omit [DecidableEq J] [Fintype V] in
private lemma lane_perm (u : V → ℝ) (z : J → V) (σ : Equiv.Perm J) :
    lane univ u (z ∘ σ) = lane univ u z :=
  Equiv.prod_comp σ (fun i => u (z i))

private lemma coefficient (hm : 1 ≤ m) (hs : S.card = h) (ha : A.card = h*(m-1))
    (hd : Disjoint S A) :
    ∃ χ : (Fin h → Fin m) → (J → Bool) → ℝ,
      (∀ l l', (signs J).avg (fun o => χ l o * χ l' o) = if l=l' then 1 else 0) ∧
      ∀ l, ∃ σ : Equiv.Perm J, ∀ (k : ℝ) (f : J → ℝ),
        (signs J).avg (fun o => χ l o * (k * ∏ i ∈ S ∪ A, if o i then f i else 1)) =
          k * marked S A id (f ∘ σ) := by
  have hc : (S ∪ A).card = h*m := by
    rw [card_union_of_disjoint hd, hs,ha,Nat.mul_sub,Nat.mul_one]
    have hv := Nat.mul_le_mul_left h hm
    omega
  obtain ⟨e,he⟩ := sign_base (S ∪ A) hc
  refine ⟨signFn e,sign_orth e,?_⟩
  intro l
  obtain ⟨σ,_,_,hσ⟩ := sign_coeff_perm e l _ S he subset_union_left hs
  have hd' : (S ∪ A) \ S = A := by
    rw [Finset.union_sdiff_left,Finset.sdiff_eq_self_of_disjoint hd.symm]
  refine ⟨σ,fun k f => ?_⟩
  rw [hσ, hd',mul_assoc]
  rfl

private lemma empirical_card (h m : ℕ) :
    (Fintype.card (Fin h → Fin m) : ℝ) = (m:ℝ)^h := by
  simp

private lemma outer_gain (π : Prob V) (μ : Prob X) (a b : X → ℝ) (k : X → X → ℝ)
    (u v : X → V → ℝ) (g : X → X → V → ℝ) {K : ℝ}
    (hm : 1 ≤ m) (hs : S.card = h) (ha : A.card = h*(m-1)) (hd : Disjoint S A)
    (hK : ∀ D : Finset J, outSize π μ a b k u v g D ≤ K) :
    (m:ℝ)^h * size3 (centerLaw J π μ).w
      (fun z x => a x * lane univ (u x) z.1)
      (fun z y => b y * lane univ (v y) z.1)
      (fun z x y => k x y * marked S A (g x y) z.1) ≤ K := by
  obtain ⟨χ,hχ,he⟩ := coefficient hm hs ha hd
  let T (o : J → Bool) (z : (J → V) × X) (x y : X) :=
    k x y * ∏ i ∈ S ∪ A, if o i then g x y (z.1 i) else 1
  rw [← empirical_card]
  refine sign_gain _ _ _ (centerLaw J π μ).nn (signs J) χ hχ T _ ?_ ?_
  · intro l
    obtain ⟨σ,hσ⟩ := he l
    let L (z : (J → V) × X) := Sch
      (fun x => a x * lane univ (u x) z.1) (fun y => b y * lane univ (v y) z.1)
      (fun x y => k x y * marked S A (g x y) z.1)
    refine Eq.trans ?_ (center_perm π μ σ L)
    apply sum_congr rfl
    intro z _
    have ht : coef3 (signs J) χ T l z =
        (fun x y => k x y * marked S A (g x y) (z.1 ∘ σ)) := by
      funext x y
      exact hσ (k x y) (fun i => g x y (z.1 i))
    simp only [L,lane_perm,ht]
  · intro o
    have ht := hK ((S ∪ A).filter fun i => o i)
    simpa only [outSize,prod_filter,T,lane] using ht

private lemma inner_gain (π : Prob V) (μ : Prob X) (a b : X → ℝ) (k : X → X → ℝ)
    (u : X → V → ℝ) (g : X → X → V → ℝ) {K : ℝ}
    (ha₀ : ∀ x, 0 ≤ a x) (hu : ∀ x r, 0 ≤ u x r)
    (hm : 1 ≤ m) (hs : S.card = h) (ha : A.card = h*(m-1)) (hd : Disjoint S A)
    (hK : ∀ D : Finset J, rowSize π μ a b k u g D ≤ K) :
    (m:ℝ)^h * Real.sqrt ((m:ℝ)^h) * size3 a
      (fun x z => (centerLaw J π μ).w z * lane univ (u x) z.1)
      (fun x y => b y * k x y) (fun x z y => marked S A (g x y) z.1) ≤ K := by
  obtain ⟨χ,hχ,he⟩ := coefficient hm hs ha hd
  let T (o : J → Bool) (x : X) (z : (J → V) × X) (y : X) :=
    ∏ i ∈ S ∪ A, if o i then g x y (z.1 i) else 1
  rw [← empirical_card]
  refine sign_gain_same _ _ _ ha₀
    (fun x z => mul_nonneg ((centerLaw J π μ).nn z) (prod_nonneg fun _ _ => hu x _))
    (signs J) χ hχ T _ ?_ ?_
  · intro l x y y'
    obtain ⟨σ,hσ⟩ := he l
    let L (z : (J → V) × X) := lane univ (u x) z.1 * marked S A (g x y) z.1 *
      marked S A (g x y') z.1
    have ht (z : (J → V) × X) (p : X) :
        coef3 (signs J) χ T l x z p = marked S A (g x p) (z.1 ∘ σ) := by
      simpa only [one_mul,coef3,T,marked,Function.comp_def,id_eq] using hσ 1 (fun i => g x p (z.1 i))
    have hw := center_perm π μ σ L
    simp only [Prob.avg,L,lane_perm] at hw
    simp only [mul_assoc] at hw
    simp only [ht,mul_assoc]
    exact hw
  · intro o
    have ht := hK ((S ∪ A).filter fun i => o i)
    simpa only [rowSize,prod_filter,T,lane] using ht

private lemma peel_lane (π : Prob V) (D : Finset J) (f : V → ℝ) (g : (J → V) → ℝ)
    (hg : ∀ z w, g (splice D z w) = g w) :
    (Prob.pi (fun _ : J => π)).avg (fun z => lane D f z * g z) =
      (π.avg f)^D.card * (Prob.pi (fun _ : J => π)).avg g := by
  have hl (z w : J → V) : lane D f (splice D z w) = lane D f z :=
    prod_congr rfl fun i hi => by simp [splice,hi]
  have hh := Prob.avg_pi_splice (fun _ : J => π) D (fun z => lane D f z * g z)
  rw [← hh]
  simp only [hl,hg,Prob.avg_const_mul,Prob.avg_mul]
  unfold lane
  rw [Prob.avg_pi_prod _ _ (fun _ => f),prod_const]

omit [Fintype J] [Fintype V] in
private lemma lane_off (hd : Disjoint A B) (f : V → ℝ) (z w : J → V) :
    lane B f (splice A z w) = lane B f w :=
  prod_congr rfl fun i hi => by simp [splice,disjoint_left.mp hd.symm hi]

private lemma lane_mean (π : Prob V) (S : Finset J) (f : V → ℝ) :
    (Prob.pi (fun _ : J => π)).avg (lane S f) = (π.avg f)^S.card := by
  unfold lane
  rw [Prob.avg_pi_prod _ _ (fun _ => f),prod_const]

private lemma three_lanes (π : Prob V) (u v w : V → ℝ)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C) :
    (Prob.pi (fun _ : J => π)).avg (fun z => lane A u z * (lane B v z * lane C w z)) =
      (π.avg u)^A.card * ((π.avg v)^B.card * (π.avg w)^C.card) := by
  rw [peel_lane π A u (fun z => lane B v z * lane C w z)
      (fun z t => congrArg₂ (· * ·) (lane_off hab v z t) (lane_off hac w z t)),
      peel_lane π B v (lane C w) (lane_off hbc w),lane_mean]

private lemma four_lanes (π : Prob V) (f u v w : V → ℝ)
    (hs : Disjoint S (A ∪ B ∪ C))
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C) :
    (Prob.pi (fun _ : J => π)).avg
      (fun z => lane S f z * (lane A u z * (lane B v z * lane C w z))) =
      (π.avg f)^S.card * ((π.avg u)^A.card * ((π.avg v)^B.card * (π.avg w)^C.card)) := by
  rw [peel_lane π S f (fun z => lane A u z * (lane B v z * lane C w z)) ?_,
    three_lanes π u v w hab hac hbc]
  intro z t
  have hu : Disjoint S A := hs.mono_right (subset_union_left.trans subset_union_left)
  have hv : Disjoint S B := hs.mono_right (subset_union_right.trans subset_union_left)
  have hw : Disjoint S C := hs.mono_right subset_union_right
  rw [lane_off hu, lane_off hv, lane_off hw]

private lemma center_dummy (π : Prob V) (μ : Prob X) (H : (J → V) → ℝ) :
    (centerLaw J π μ).avg (fun z => H z.1) = (Prob.pi (fun _ : J => π)).avg H := by
  simp only [centerLaw,Prob.avg_prod,Prob.avg_const]

private lemma weight_lift (π : Prob V) (f : V → ℝ) (q : ℕ) :
    π.avg (fun x => f x / 2^q) = π.avg f / 2^q := by
  rw [Prob.avg,Prob.avg,sum_div]
  exact sum_congr rfl fun _ _ => by rw [mul_div_assoc]

private lemma expand_two (π : Prob V) (μ : Prob X) (u g t : V → ℝ) (m : ℕ)
    (hs : S.card = h) (ha : A.card = h*(m-1)) (hb : B.card = h*(m-1))
    (hu : S ∪ (A ∪ B) = univ) (hd : Disjoint S (A ∪ B)) (hab : Disjoint A B) :
    (centerLaw J π μ).avg (fun z =>
      lane univ u z.1 * (marked S A g z.1 * marked S B t z.1)) = pulse2 π u g t h m := by
  let f := fun w => u w * (((g w-1)/2) * ((t w-1)/2))
  let f₁ := fun w => u w * ((g w+1)/2)
  let f₂ := fun w => u w * ((t w+1)/2)
  have he : π.avg f = π.avg (fun w => u w * ((g w-1)*(t w-1))) / 2^2 := by
    rw [← weight_lift]
    exact congrArg π.avg (funext fun w => by dsimp [f]; ring)
  rw [center_dummy π μ (fun z => lane univ u z * (marked S A g z * marked S B t z))]
  have hh : Disjoint S A := hd.mono_right subset_union_left
  have hh' : Disjoint S B := hd.mono_right subset_union_right
  refine Eq.trans ?_ ((three_lanes π f f₁ f₂ hh hh' hab).trans ?_)
  · exact congrArg (Prob.pi (fun _ : J => π)).avg (funext fun z => by
      simp only [lane,marked,f,f₁,f₂,← hu,prod_union hd,prod_union hab,prod_mul_distrib]
      ac_rfl)
  · rw [he,hs,ha,hb]
    rfl

private lemma expand_three (π : Prob V) (μ : Prob X) (u v w g l t : V → ℝ) (m : ℕ)
    (hs : S.card = h) (ha : A.card = h*(m-1)) (hb : B.card = h*(m-1)) (hc : C.card = h*(m-1))
    (hu : S ∪ (A ∪ B ∪ C) = univ) (hd : Disjoint S (A ∪ B ∪ C))
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C) :
    (centerLaw J π μ).avg (fun z =>
      (lane univ u z.1 * lane univ v z.1 * lane univ w z.1) *
        (marked S A g z.1 * marked S B l z.1 * marked S C t z.1)) =
      pulse3 π u v w g l t h m := by
  let U := fun r => u r * v r * w r
  let f := fun r => U r * ((g r-1)/2) * ((l r-1)/2) * ((t r-1)/2)
  let f₁ := fun r => U r * ((g r+1)/2)
  let f₂ := fun r => U r * ((l r+1)/2)
  let f₃ := fun r => U r * ((t r+1)/2)
  have he : π.avg f = π.avg (fun r => U r * ((g r-1)*((l r-1)*(t r-1)))) / 2^3 := by
    rw [← weight_lift]
    exact congrArg π.avg (funext fun r => by dsimp [f]; ring)
  have hU (z : J → V) :
      lane univ u z * lane univ v z * lane univ w z = lane univ U z := by
    simp only [lane,U,prod_mul_distrib]
  simp_rw [hU]
  rw [center_dummy π μ (fun z => lane univ U z *
    (marked S A g z * marked S B l z * marked S C t z))]
  have hd' : Disjoint (A ∪ B) C := disjoint_union_left.mpr ⟨hac,hbc⟩
  refine Eq.trans ?_ ((four_lanes π f f₁ f₂ f₃ hd hab hac hbc).trans ?_)
  · exact congrArg (Prob.pi (fun _ : J => π)).avg (funext fun z => by
      simp only [lane,marked,f,f₁,f₂,f₃,← hu,prod_union hd,prod_union hd',prod_union hab,
        prod_mul_distrib]
      ac_rfl)
  · rw [he,hs,ha,hb,hc]
    rfl

omit [Fintype J] in
private lemma cut_first (D : Finset J) {a b : ℕ} (h : D.card = a+b) :
    ∃ U W : Finset J, U.card = a ∧ W.card = b ∧ U ∪ W = D ∧ Disjoint U W := by
  obtain ⟨U,hu,hc⟩ := exists_subset_card_eq (show a ≤ D.card by omega)
  exact ⟨U,D \ U,hc,by rw [card_sdiff_of_subset hu];omega,
    union_sdiff_of_subset hu,disjoint_sdiff⟩

omit [Fintype J] in
private lemma cut_three (D : Finset J) {a r : ℕ} (h : D.card = a + 2*r) :
    ∃ S A B : Finset J, S.card = a ∧ A.card = r ∧ B.card = r ∧
      S ∪ (A ∪ B) = D ∧ Disjoint S (A ∪ B) ∧ Disjoint A B := by
  obtain ⟨S,T,hs,ht,he,hd⟩ := cut_first D h
  rw [two_mul] at ht
  obtain ⟨A,B,ha,hb,hu,hab⟩ := cut_first T ht
  exact ⟨S,A,B,hs,ha,hb,by rwa [hu],by rwa [hu],hab⟩

omit [Fintype J] in
private lemma cut_four (D : Finset J) {a r : ℕ} (h : D.card = a + 3*r) :
    ∃ S A B C : Finset J, S.card = a ∧ A.card = r ∧ B.card = r ∧ C.card = r ∧
      S ∪ (A ∪ B ∪ C) = D ∧ Disjoint S (A ∪ B ∪ C) ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C := by
  obtain ⟨S,T,hs,ht,he,hd⟩ := cut_first D h
  obtain ⟨A,B,C,ha,hb,hc,hu,habc,hbc⟩ :=
    cut_three T (show T.card = r + 2*r by omega)
  rw [← union_assoc] at hu
  exact ⟨S,A,B,C,hs,ha,hb,hc,by rwa [hu],by rwa [hu],
    habc.mono_right subset_union_left, habc.mono_right subset_union_right,hbc⟩

omit [DecidableEq J] in
private lemma push_two (f : J → X → X → ℝ) :
    ∑ j, ∑ x, ∑ y, f j x y = ∑ x, ∑ y, ∑ j, f j x y := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

omit [DecidableEq J] in
private lemma push_three (f : J → X → X → X → ℝ) :
    ∑ j, ∑ x, ∑ y, ∑ z, f j x y z = ∑ x, ∑ y, ∑ z, ∑ j, f j x y z := by
  rw [sum_comm]
  exact sum_congr rfl fun x _ => push_two (fun j => f j x)

private lemma scale_gain {m h : ℕ} (hm : 1 ≤ m) {B K : ℝ}
    (hb : (m:ℝ)^h * |B| ≤ K) : B ≤ K * (1/(m:ℝ))^h := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [div_pow,one_pow, ← div_eq_mul_one_div]
  exact (le_abs_self _).trans ((le_div_iff₀ (pow_pos hm' h)).mpr (by rwa [mul_comm]))

private lemma two_eq (π : Prob V) (μ : Prob X) (a b c : X → ℝ)
    (k l n : X → X → ℝ) (u : X → V → ℝ) (g t : X → X → V → ℝ)
    (h m : ℕ) (hs : S.card = h) (ha : A.card = h*(m-1)) (hb : B.card = h*(m-1))
    (he : S ∪ (A ∪ B) = univ) (hd : Disjoint S (A ∪ B)) (hab : Disjoint A B) :
    tri3 a (fun x z => (centerLaw J π μ).w z * lane univ (u x) z.1)
      (fun x y => b y * k x y) (fun x w => c w * n x w)
      (fun x z y => marked S A (g x y) z.1)
      (fun _ => l) (fun x z w => marked S B (t x w) z.1) =
    ∑ x, ∑ y, ∑ z, a x*b y*c z*k x y*l y z*n x z *
      pulse2 π (u x) (g x y) (t x z) h m := by
  simp only [tri3,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [push_two]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro z _
  rw [← expand_two π μ (u x) (g x y) (t x z) m hs ha hb he hd hab, Prob.avg, mul_sum]
  apply sum_congr rfl
  intro p _
  ac_rfl

private lemma three_eq (π : Prob V) (μ : Prob X) (a b c : X → ℝ)
    (k l n : X → X → ℝ) (u v w : X → V → ℝ) (g h' t : X → X → V → ℝ)
    (h m : ℕ) (hs : S.card = h) (ha : A.card = h*(m-1)) (hb : B.card = h*(m-1))
    (hc : C.card = h*(m-1)) (he : S ∪ (A ∪ B ∪ C) = univ) (hd : Disjoint S (A ∪ B ∪ C))
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C) :
    tri3 (centerLaw J π μ).w
      (fun z x => a x * lane univ (u x) z.1)
      (fun z y => b y * lane univ (v y) z.1)
      (fun z s => c s * lane univ (w s) z.1)
      (fun z x y => k x y * marked S A (g x y) z.1)
      (fun z y s => l y s * marked S B (h' y s) z.1)
      (fun z x s => n x s * marked S C (t x s) z.1) =
    ∑ x, ∑ y, ∑ z, a x*b y*c z*k x y*l y z*n x z *
      pulse3 π (u x) (v y) (w z) (g x y) (h' y z) (t x z) h m := by
  simp only [tri3,mul_sum]
  rw [push_three]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro z _
  rw [← expand_three π μ (u x) (v y) (w z) (g x y) (h' y z) (t x z)
    m hs ha hb hc he hd hab hac hbc, Prob.avg,mul_sum]
  apply sum_congr rfl
  intro p _
  ac_rfl

theorem tri2 (π : Prob V) (μ : Prob X) (a b c : X → ℝ)
    (k l n : X → X → ℝ) (u : X → V → ℝ) (g t : X → X → V → ℝ)
    (h m : ℕ) (hm : 1 ≤ m) (K : ℝ) (hK : 0 ≤ K)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (hc : ∀ x, 0 ≤ c x)
    (hk : ∀ x y, 0 ≤ k x y) (hn : ∀ x z, 0 ≤ n x z) (hu : ∀ x r, 0 ≤ u x r)
    (hg : ∀ D : Finset (index 2 h m), rowSize π μ a b k u g D ≤ K)
    (ht : ∀ D : Finset (index 2 h m), rowSize π μ a c n u t D ≤ K)
    (hl : plainSize a b c k l n ≤ K) :
    (∑ x, ∑ y, ∑ z, a x*b y*c z*k x y*l y z*n x z *
      pulse2 π (u x) (g x y) (t x z) h m) ≤ K * (1/(m:ℝ))^h := by
  obtain ⟨S,A,B,hs,hA,hB,he,hd,hAB⟩ := cut_three (univ : Finset (index 2 h m))
    (show (univ : Finset (index 2 h m)).card = h+2*(h*(m-1)) by simp [index])
  have h₁ := inner_gain π μ a b k u g ha hu hm hs hA (hd.mono_right subset_union_left) hg
  have h₂ := inner_gain π μ a c n u t ha hu hm hs hB (hd.mono_right subset_union_right) ht
  rw [← two_eq π μ a b c k l n u g t h m hs hA hB he hd hAB]
  apply scale_gain hm
  exact triangle_gain _ _ _ _ ha
    (fun x z => mul_nonneg ((centerLaw _ π μ).nn z) (prod_nonneg fun _ _ => hu x _))
    (fun x y => mul_nonneg (hb y) (hk x y))
    (fun x z => mul_nonneg (hc z) (hn x z)) _ _ _ hK
    (pow_nonneg (Nat.cast_nonneg m) h) (Or.inr ⟨h₁,hl,h₂⟩)

theorem tri3_bound (π : Prob V) (μ : Prob X) (a b c : X → ℝ)
    (k l n : X → X → ℝ) (u v w : X → V → ℝ) (g h' t : X → X → V → ℝ)
    (h m : ℕ) (hm : 1 ≤ m) (K : ℝ) (hK : 0 ≤ K)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (hc : ∀ x, 0 ≤ c x)
    (hu : ∀ x r, 0 ≤ u x r) (hv : ∀ x r, 0 ≤ v x r) (hw : ∀ x r, 0 ≤ w x r)
    (hg : ∀ D : Finset (index 3 h m), outSize π μ a b k u v g D ≤ K)
    (hl : ∀ D : Finset (index 3 h m), outSize π μ b c l v w h' D ≤ K)
    (ht : ∀ D : Finset (index 3 h m), outSize π μ a c n u w t D ≤ K) :
    (∑ x, ∑ y, ∑ z, a x*b y*c z*k x y*l y z*n x z *
      pulse3 π (u x) (v y) (w z) (g x y) (h' y z) (t x z) h m) ≤ K * (1/(m:ℝ))^h := by
  obtain ⟨S,A,B,C,hs,hA,hB,hC,he,hd,hAB,hAC,hBC⟩ := cut_four (univ : Finset (index 3 h m))
    (show (univ : Finset (index 3 h m)).card = h+3*(h*(m-1)) by simp [index])
  have h₁ := outer_gain π μ a b k u v g hm hs hA
    (hd.mono_right (subset_union_left.trans subset_union_left)) hg
  have h₂ := outer_gain π μ b c l v w h' hm hs hB
    (hd.mono_right (subset_union_right.trans subset_union_left)) hl
  have h₃ := outer_gain π μ a c n u w t hm hs hC (hd.mono_right subset_union_right) ht
  rw [← three_eq π μ a b c k l n u v w g h' t h m hs hA hB hC he hd hAB hAC hBC]
  apply scale_gain hm
  exact triangle_gain _ _ _ _ (centerLaw _ π μ).nn
    (fun _ x => mul_nonneg (ha x) (prod_nonneg fun _ _ => hu x _))
    (fun _ y => mul_nonneg (hb y) (prod_nonneg fun _ _ => hv y _))
    (fun _ z => mul_nonneg (hc z) (prod_nonneg fun _ _ => hw z _))
    _ _ _ hK (pow_nonneg (Nat.cast_nonneg m) h) (Or.inl ⟨h₁,h₂,h₃⟩)

end R3.Count

end

noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Count.Diagram
variable {Z X Y V I : Type} [Fintype Z] [Fintype X] [Fintype Y]
    [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
    {P : Budget} {b : BoxLaw Z X Y}

section Indices
omit [Fintype I]

private lemma doubled_eq (C S : Finset I) :
    doubled C S = S.image left ∪ (S ∩ C).image (fun i => (i,true)) := by
  ext p
  constructor
  · intro h
    rcases mem_union.mp h with h|h
    · exact mem_union_left _ h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      by_cases hc : i ∈ C
      · exact mem_union_right _ (mem_image.mpr ⟨i,mem_inter.mpr ⟨hi,hc⟩,by simp [right,hc]⟩)
      · exact mem_union_left _ (mem_image.mpr ⟨i,hi,by simp [left,right,hc]⟩)
  · intro h
    rcases mem_union.mp h with h|h
    · exact mem_union_left _ h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      have hf := mem_inter.mp hi
      exact mem_union_right _ (mem_image.mpr ⟨i,hf.1,by simp [right,hf.2]⟩)

private lemma doubled_iff (C S : Finset I) (p : I × Bool) :
    p ∈ doubled C S ↔ p.1 ∈ S ∧ (p.2 = false ∨ p.1 ∈ C) := by
  rw [doubled_eq]
  obtain ⟨i,b⟩ := p
  cases b <;> simp [left]

private lemma prod_doubled (C S : Finset I) (f : I × Bool → ℝ) :
    (∏ j ∈ doubled C S, f j) =
      (∏ i ∈ S, f (i,false)) * ∏ i ∈ S ∩ C, f (i,true) := by
  have hd : Disjoint (S.image left) ((S ∩ C).image fun i => (i,true)) := by
    rw [disjoint_left]
    intro p hp hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    obtain ⟨j,_,h⟩ := mem_image.mp hq
    simp [left] at h
  rw [doubled_eq,prod_union hd,prod_image,prod_image]
  · rfl
  · exact (show Function.LeftInverse Prod.fst (fun i : I => (i,true)) from fun _ => rfl).injective.injOn
  · exact (show Function.LeftInverse Prod.fst (@left I) from fun _ => rfl).injective.injOn

end Indices

private def drawTwin (d : Diagram P b I V) (z : Z) (x : X) (y : Y × Y) (p : I × Bool) : V :=
  if p.2 then (if p.1 ∈ d.C then d.draw z x y.2 p.1 else Classical.arbitrary V) else d.draw z x y.1 p.1

private theorem draw_right (d : Diagram P b I V) (z : Z) (x : X) (y : Y × Y) :
    drawTwin d z x y ∘ right d.C = d.draw z x y.2 := by
  funext i
  by_cases hc : i ∈ d.C
  · simp [drawTwin,right,hc]
  · simp only [Function.comp_apply,drawTwin,right,decide_eq_false hc,Bool.false_eq_true,
      ite_false]
    by_cases hr : i ∈ d.R
    · exact d.rows _ hr _ _ _ _ _
    · exact d.rest i hr hc _ _ _ _ _

private theorem weights_dup (d : Diagram P b I V) (z : Z) (x : X) (y : Y × Y)
    (i j : Bool) :
    piece (relabelFac Prod.fst d.K) (relabelFac Prod.fst d.F) (twin d.C d.E) (twin d.C d.T)
      (doubled d.C d.R) (doubled d.C d.C) i j (drawTwin d z x y) = b.dup.cost z x y i j := by
  have he : select d.R d.C i j d.E ⊆ d.E := filter_subset _ _
  have ht : select d.R d.C i j d.T ⊆ d.T := filter_subset _ _
  have hl : drawTwin d z x y ∘ left = d.draw z x y.1 := rfl
  rw [piece,select_twin,select_twin,vw_twin d.adm he ht,part_incident,part_incident,hl,
    draw_right]
  have h₁ := d.wt z x y.1 i j
  have h₂ := d.wt z x y.2 i j
  unfold piece at h₁ h₂
  rw [h₁]
  cases j
  · cases i <;> simp [vw,mulF,BoxLaw.cost,BoxLaw.dup]
  · simp only [ite_true, h₂]
    cases i <;> rfl

private theorem cols_avg (d : Diagram P b I V) (z : Z) (x : X) (u : I → V → ℝ) :
    b.oy.avg (fun y => ∏ i ∈ d.S ∩ d.C, u i (d.draw z x y i)) =
      ∏ i ∈ d.S ∩ d.C, (d.ν i).avg (u i) := by
  let H (t : I → V) := ∏ i ∈ d.S ∩ d.C, u i (t i)
  have hh : Depends d.S H := by
    intro t t' h
    exact prod_congr rfl fun i hi => congrArg (u i) (h i (mem_inter.mp hi).1)
  have he (z' : Z) (x' : X) (y : Y) : H (d.draw z' x' y) = H (d.draw z x y) :=
    prod_congr rfl fun i hi => congrArg (u i) (d.cols _ (mem_inter.mp hi).2 _ _ _ _ _)
  have ha' : b.law.avg (fun w => H (d.draw w.1 w.2.1 w.2.2)) =
      b.oy.avg (fun y => H (d.draw z x y)) := by
    simp only [BoxLaw.law,Prob.avg_prod]
    rw [show (fun z' => b.ox.avg (fun x' => b.oy.avg (fun y => H (d.draw z' x' y)))) =
      (fun _ => b.oy.avg (fun y => H (d.draw z x y))) from by
      funext z'
      simp_rw [he z',Prob.avg_const]]
    rw [Prob.avg_const]
  exact ha'.symm.trans ((d.independent.avg hh).trans (Prob.avg_pi_prod d.ν _ u))

private theorem probe_dup (d : Diagram P b I V) :
    Probe b.dup.law (fun w => drawTwin d w.1 w.2.1 w.2.2) (d.ν ∘ Prod.fst)
      (doubled d.C d.S) := by
  intro u
  let g := fun z x y => ∏ i ∈ d.S, u (i,false) (d.draw z x y i)
  let k := fun z x y => ∏ i ∈ d.S ∩ d.C, u (i,true) (d.draw z x y i)
  let R := ∏ i ∈ d.S ∩ d.C, (d.ν i).avg (u (i,true))
  have he (z : Z) (x : X) : b.oy.avg (k z x) = R := cols_avg d z x (fun i => u (i,true))
  have hf (z : Z) (x : X) (y : Y × Y) :
      (∏ j ∈ doubled d.C d.S, u j (drawTwin d z x y j)) = g z x y.1 * k z x y.2 := by
    rw [prod_doubled]
    refine congrArg₂ (· * ·) rfl ?_
    unfold k
    apply prod_congr rfl
    intro i hi
    simp [drawTwin,(mem_inter.mp hi).2]
  simp only [BoxLaw.dup,BoxLaw.law,Prob.avg_prod,hf]
  rw [prod_doubled]
  have hg := d.independent (fun i => u (i,false))
  simp only [BoxLaw.law,Prob.avg_prod] at hg
  change b.oz.avg (fun z => b.ox.avg (fun x => b.oy.avg (fun y => b.oy.avg
    (fun w => g z x y * k z x w)))) = (∏ i ∈ d.S, (d.ν i).avg (u (i,false))) * R
  simp only [Prob.avg_const_mul,he,Prob.avg_mul]
  exact congrArg (· * R) hg

def dup (d : Diagram P b I V) : Diagram P b.dup (I × Bool) V where
  ν := d.ν ∘ Prod.fst
  K := relabelFac Prod.fst d.K
  F := relabelFac Prod.fst d.F
  S := doubled d.C d.S
  E := twin d.C d.E
  T := twin d.C d.T
  R := doubled d.C d.R
  C := doubled d.C d.C
  disj := by
    rw [disjoint_left]
    intro p hp hq
    exact disjoint_left.mp d.disj (doubled_iff _ _ _ |>.mp hp).1 (doubled_iff _ _ _ |>.mp hq).1
  adm := d.adm.twin d.C
  draw := drawTwin d
  independent := probe_dup d
  rows := by
    intro i hi z z' x y y'
    obtain ⟨hR,hc⟩ := (doubled_iff _ _ _).mp hi
    have h := hc.resolve_right (disjoint_left.mp d.disj hR)
    simpa [drawTwin,h] using d.rows _ hR z z' x y.1 y'.1
  cols := by
    intro i hi z z' x x' y
    have hC := ((doubled_iff _ _ _).mp hi).1
    unfold drawTwin
    rw [ite_eq_left hC,ite_eq_left hC]
    split <;> exact d.cols _ hC _ _ _ _ _
  rest := by
    intro i hi hj z x x' y y'
    have hc : i.1 ∉ d.C := fun h => hj ((doubled_iff _ _ _).mpr ⟨h,Or.inr h⟩)
    unfold drawTwin
    split
    · simp
    · rename_i h
      exact d.rest i.1 (fun hR => hi ((doubled_iff _ _ _).mpr ⟨hR,by simp [h]⟩)) hc _ _ _ _ _
  wt := weights_dup d

def flip (d : Diagram P b I V) : Diagram P b.flip I V where
  ν := d.ν
  K := d.K
  F := d.F
  S := d.S
  E := d.E
  T := d.T
  R := d.C
  C := d.R
  disj := d.disj.symm
  adm := d.adm
  draw := fun z y x => d.draw z x y
  independent := by
    intro u
    have hd := d.independent u
    simp only [BoxLaw.law,Prob.avg_prod] at hd
    simp only [BoxLaw.law,BoxLaw.flip,Prob.avg_prod]
    refine Eq.trans ?_ hd
    congr 1
    funext z
    exact b.oy.avg_comm b.ox _
  rows := fun i hi z z' y x x' => d.cols i hi z z' x x' y
  cols := fun i hi z z' y y' x => d.rows i hi z z' x y y'
  rest := fun i hi hj z y y' x x' => d.rest i hj hi z x x' y y'
  wt := by
    intro z y x a c
    rw [piece_flip,d.wt]
    cases a <;> cases c <;> rfl

theorem dup_count (d : Diagram P b I V) :
    d.dup.E.card + d.dup.T.card ≤ 2*(d.E.card + d.T.card) := by
  rw [Nat.mul_add]
  exact Nat.add_le_add (card_twin d.C d.E) (card_twin d.C d.T)

theorem flip_count (d : Diagram P b I V) :
    d.flip.E.card + d.flip.T.card = d.E.card + d.T.card := rfl

end R3.Count.Diagram

end

/- Local incidence identities for the two types of star in Section 2.3. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Count

variable {I V : Type} [DecidableEq I] {i : I} {A B C S e : Finset I} {E T : Finset (Finset I)}

omit [DecidableEq I] in
theorem mem_inside : e ∈ inside E S ↔ e ∈ E ∧ e ⊆ S := mem_filter
theorem mem_touching : e ∈ touching i E A ↔ e ∈ E ∧ i ∈ e ∧ e ⊆ insert i A := mem_filter
theorem mem_across : e ∈ across E A B ↔
    e ∈ E ∧ e ⊆ A ∪ B ∧ ¬ Disjoint e A ∧ ¬ Disjoint e B := mem_filter
theorem mem_crossing : e ∈ crossing i T A B ↔
    e ∈ T ∧ i ∈ e ∧ e ⊆ insert i (A ∪ B) ∧ ¬ Disjoint e A ∧ ¬ Disjoint e B := mem_filter

omit [DecidableEq I] in
theorem hits_of_in {A e : Finset I} (he : 1 ≤ e.card) (hs : e ⊆ A) :
    ¬ Disjoint e A := by
  obtain ⟨x,hx⟩ := card_pos.mp he
  exact not_disjoint_iff.mpr ⟨x,hx,hs hx⟩

theorem meets_of_touch (he : 2 ≤ e.card) (hs : e ⊆ insert i A) :
    ¬ Disjoint e A := by
  intro hd
  have ha : e ⊆ {i} := by
    intro x hx
    exact mem_singleton.mpr ((mem_insert.mp (hs hx)).resolve_right
      (fun h => disjoint_left.mp hd hx h))
  have hh := card_le_card ha
  rw [card_singleton] at hh
  omega

theorem no_three (he : e.card ≤ 2) (hab : Disjoint A B) (hac : Disjoint A C)
    (hbc : Disjoint B C) (ha : ¬ Disjoint e A) (hb : ¬ Disjoint e B)
    (hc : ¬ Disjoint e C) : False := by
  obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp ha
  obtain ⟨y,hy,hy'⟩ := not_disjoint_iff.mp hb
  obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp hc
  have hxy : x ≠ y := by rintro rfl; exact disjoint_left.mp hab hx' hy'
  have hxz : x ≠ z := by rintro rfl; exact disjoint_left.mp hac hx' hz'
  have hyz : y ≠ z := by rintro rfl; exact disjoint_left.mp hbc hy' hz'
  have h : ({x,y,z} : Finset I) ⊆ e := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> assumption
  have h' := card_le_card h
  have hc : ({x,y,z} : Finset I).card=3 := by
    rw [card_insert_of_notMem (by simp [hxy,hxz]),card_insert_of_notMem (by simp [hyz]),card_singleton]
  omega

theorem no_pair_cross (hc : ∀ e ∈ E, e.card = 2) (hi : i ∉ A ∪ B)
    (hd : Disjoint A B) : crossing i E A B = ∅ := by
  ext e
  simp only [notMem_empty,iff_false,mem_crossing]
  rintro ⟨he,hie,_,ha,hb⟩
  rw [mem_union,not_or] at hi
  exact no_three (hc e he).le hd
    (show Disjoint A {i} by simpa using hi.1)
    (show Disjoint B {i} by simpa using hi.2) ha hb
    (by simpa using hie)

theorem touching_split (i : I) (E : Finset (Finset I)) (A B : Finset I) :
    touching i E (A ∪ B) =
    touching i E A ∪ touching i E B ∪ crossing i E A B := by
  ext e
  simp only [mem_touching,mem_union,mem_crossing]
  constructor
  · rintro ⟨he,hie,hs⟩
    by_cases ha : Disjoint e A
    · left; right; refine ⟨he,hie,?_⟩
      intro x hx
      rcases mem_insert.mp (hs hx) with h|h
      · exact mem_insert.mpr (.inl h)
      · exact mem_insert.mpr (.inr ((mem_union.mp h).resolve_left
          (fun h => disjoint_left.mp ha hx h)))
    by_cases hb : Disjoint e B
    · left; left; refine ⟨he,hie,?_⟩
      intro x hx
      rcases mem_insert.mp (hs hx) with h|h
      · exact mem_insert.mpr (.inl h)
      · exact mem_insert.mpr (.inr ((mem_union.mp h).resolve_right
          (fun h => disjoint_left.mp hb hx h)))
    exact .inr ⟨he,hie,hs,ha,hb⟩
  · rintro ((⟨he,ht,hs⟩|⟨he,ht,hs⟩)|⟨he,ht,hs,_⟩)
    · exact ⟨he,ht,hs.trans (insert_subset_insert i subset_union_left)⟩
    · exact ⟨he,ht,hs.trans (insert_subset_insert i subset_union_right)⟩
    · exact ⟨he,ht,hs⟩

theorem touching_disj (hc : ∀ e ∈ E, 2 ≤ e.card) (hi : i ∉ A ∪ B) (hd : Disjoint A B) :
    Disjoint (touching i E A) (touching i E B) := by
  rw [mem_union,not_or] at hi
  apply disjoint_left.mpr
  intro e he he'
  obtain ⟨h,_,hs⟩ := mem_touching.mp he
  apply meets_of_touch (hc _ h) hs
  exact disjoint_left.mpr fun _ hx hy =>
    disjoint_left.mp (disjoint_insert_left.mpr ⟨hi.1,hd.symm⟩)
      ((mem_touching.mp he').2.2 hx) hy

theorem touching_cross_disj (hi : i ∉ A ∪ B) (hd : Disjoint A B) :
    Disjoint (touching i T A ∪ touching i T B) (crossing i T A B) := by
  rw [mem_union,not_or] at hi
  apply disjoint_left.mpr
  intro e he he'
  obtain ⟨_,_,_,ha,hb⟩ := mem_crossing.mp he'
  rcases mem_union.mp he with h|h
  · exact hb (Disjoint.mono_left (mem_touching.mp h).2.2
      (disjoint_insert_left.mpr ⟨hi.2,hd⟩))
  · exact ha (Disjoint.mono_left (mem_touching.mp h).2.2
      (disjoint_insert_left.mpr ⟨hi.1,hd.symm⟩))

theorem cross_flip (i : I) (T : Finset (Finset I)) (A B : Finset I) :
    crossing i T B A = crossing i T A B := by
  ext
  simp only [mem_crossing,union_comm B A,and_comm]

theorem cross_union (hc : ∀ e ∈ T, e.card = 3) (hi : i ∉ A ∪ B ∪ C)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C) :
    crossing i T (A ∪ B) C = crossing i T A C ∪ crossing i T B C ∧
    Disjoint (crossing i T A C) (crossing i T B C) := by
  have elim : ∀ e ∈ T, i ∈ e → ¬ Disjoint e A → ¬ Disjoint e B → ¬ Disjoint e C → False := by
    intro e he hie ha hb hc'
    have hh : (e.erase i).card ≤ 2 := by simp [card_erase_of_mem hie,hc e he]
    have keep (S : Finset I) (hs : i ∉ S) (hn : ¬Disjoint e S) : ¬Disjoint (e.erase i) S := by
      obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp hn
      exact not_disjoint_iff.mpr ⟨x,mem_erase.mpr ⟨by rintro rfl; contradiction,hx⟩,hy⟩
    simp only [mem_union,not_or] at hi
    exact no_three hh hab hac hbc (keep A hi.1.1 ha) (keep B hi.1.2 hb) (keep C hi.2 hc')
  constructor
  · ext e
    simp only [mem_crossing,mem_union]
    constructor
    · rintro ⟨he,hie,hsub,h,hc'⟩
      rcases not_disjoint_iff.mp h with ⟨z,hz,hz'⟩
      rcases mem_union.mp hz' with hz'|hz'
      · have ha := not_disjoint_iff.mpr ⟨z,hz,hz'⟩
        have hb : Disjoint e B := not_not.mp fun h => elim _ he hie ha h hc'
        left; refine ⟨he,hie,?_,ha,hc'⟩
        intro x hx
        have hn := disjoint_left.mp hb hx
        have hh := hsub hx
        simp only [mem_insert,mem_union] at hh ⊢
        tauto
      · have hb := not_disjoint_iff.mpr ⟨z,hz,hz'⟩
        have ha : Disjoint e A := not_not.mp fun h => elim _ he hie h hb hc'
        right; refine ⟨he,hie,?_,hb,hc'⟩
        intro x hx
        have hn := disjoint_left.mp ha hx
        have hh := hsub hx
        simp only [mem_insert,mem_union] at hh ⊢
        tauto
    · rintro (⟨he,hie,hs,ha,hc'⟩|⟨he,hie,hs,hb,hc'⟩)
      · exact ⟨he,hie,hs.trans (insert_subset_insert i (union_subset_union
            subset_union_left (Subset.refl _))),fun h => ha (Disjoint.mono_right subset_union_left h),hc'⟩
      · exact ⟨he,hie,hs.trans (insert_subset_insert i (union_subset_union
            subset_union_right (Subset.refl _))),fun h => hb (Disjoint.mono_right subset_union_right h),hc'⟩
  · refine disjoint_left.mpr ?_
    intro e ha hb
    obtain ⟨he,hie,_,ha,hc'⟩ := mem_crossing.mp ha
    exact elim e he hie ha (mem_crossing.mp hb).2.2.2.1 hc'

end R3.Count

end

/-! Replication of one position across any finite collection of stars,
as in the finite product estimates of Hexagon 2612.02598v2, section 2.3. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Count
variable {I J V : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Fintype V] [Nonempty V] {P : Budget} {ν : I → Prob V}
    {K F : Fac I V} {S : Finset I} {E T E₀ T₀ : Finset (Finset I)}
    {E₁ T₁ : J → Finset (Finset I)} {i : I}

def liftIdx (i : I) : I ⊕ J → I := Sum.elim id (fun _ => i)
def putIdx (i : I) (j : J) (k : I) : I ⊕ J := if k = i then Sum.inr j else Sum.inl k
def liftPart (i : I) (R : Finset I) : Finset (I ⊕ J) :=
  univ.filter (fun a => liftIdx i a ∈ R)
def liftFam (i : I) (A : Finset (Finset I)) (D : J → Finset (Finset I)) :
    Finset (Finset (I ⊕ J)) :=
  A.image (Finset.image Sum.inl) ∪ univ.biUnion (fun j => (D j).image (Finset.image (putIdx i j)))

structure CopyData (i : I) (E T E₀ T₀ : Finset (Finset I))
    (E₁ T₁ : J → Finset (Finset I)) : Prop where
  e₀ : E₀ ⊆ E
  t₀ : T₀ ⊆ T
  e₁ : ∀ j, E₁ j ⊆ E
  t₁ : ∀ j, T₁ j ⊆ T
  eFree : ∀ e ∈ E₀, i ∉ e
  tFree : ∀ f ∈ T₀, i ∉ f
  eHas : ∀ j, ∀ e ∈ E₁ j, i ∈ e
  tHas : ∀ j, ∀ f ∈ T₁ j, i ∈ f
  base : SimpleScopes E₀ T₀
  joint : ∀ j, SimpleScopes (E₀ ∪ E₁ j) (T₀ ∪ T₁ j)

section Scopes
omit [Fintype I]

omit [Fintype J] [DecidableEq J] in
private lemma idx_put (i : I) (j : J) :
    Function.LeftInverse (liftIdx i) (putIdx i j) := by
  intro k
  by_cases h : k = i <;> simp [liftIdx,putIdx,h]

omit [Fintype J] [DecidableEq J] [DecidableEq I] in
private lemma idx_left (i : I) :
    Function.LeftInverse (liftIdx i) (Sum.inl : I → I ⊕ J) := fun _ => rfl

omit [Fintype J] in
private lemma family_origin {l : I → I ⊕ J} (hl : Function.LeftInverse (liftIdx i) l)
    (e : Finset I) : (e.image l).image (liftIdx i) = e ∧ Set.InjOn (liftIdx i : I ⊕ J → I) (e.image l) := by
  constructor
  · rw [image_image,show liftIdx i ∘ l = id from funext hl,image_id]
  · rintro p hp q hq he
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    obtain ⟨y,_,rfl⟩ := mem_image.mp hq
    exact congrArg l ((hl x).symm.trans (he.trans (hl y)))

private lemma lifted_from (h₀ : E₀ ⊆ E) (h₁ : ∀ j, E₁ j ⊆ E)
    {e : Finset (I ⊕ J)} (he : e ∈ liftFam i E₀ E₁) :
    e.image (liftIdx i) ∈ E ∧ Set.InjOn (liftIdx i : I ⊕ J → I) e := by
  rcases mem_union.mp he with h|h
  · obtain ⟨f,hf,rfl⟩ := mem_image.mp h
    have ⟨hg,hu⟩ := family_origin (J:=J) (idx_left i) f
    exact ⟨by rw [hg]; exact h₀ hf,hu⟩
  · obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hj
    have ⟨hg,hu⟩ := family_origin (idx_put i j) f
    exact ⟨by rw [hg]; exact h₁ j hf,hu⟩

private lemma lift_simple (h : SimpleScopes E T)
    (g : CopyData i E T E₀ T₀ E₁ T₁) :
    SimpleScopes (liftFam i E₀ E₁) (liftFam i T₀ T₁) := by
  constructor
  · intro e he
    have ⟨he',hi⟩ := lifted_from g.e₀ g.e₁ he
    exact (card_image_of_injOn hi).symm.trans (h.1 _ he')
  · intro f hf
    have ⟨hf',hi⟩ := lifted_from g.t₀ g.t₁ hf
    refine ⟨(card_image_of_injOn hi).symm.trans (h.2 _ hf').1,?_⟩
    rcases mem_union.mp hf with h₀|h₁
    · obtain ⟨e,he,rfl⟩ := mem_image.mp h₀
      rw [copy_pairs (idx_left (J:=J) i).injective.injOn]
      exact (image_mono _ (g.base.2 _ he).2).trans subset_union_left
    · obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp h₁
      obtain ⟨e,he,rfl⟩ := mem_image.mp hj'
      rw [copy_pairs (idx_put i j).injective.injOn]
      intro t ht
      obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
      rcases mem_union.mp (((g.joint j).2 e (mem_union_right _ he)).2 hw) with h|h
      · refine mem_union_left _ (mem_image.mpr ⟨w,h,image_congr ?_⟩)
        intro x hx
        have hne : x ≠ i := fun hxi => g.eFree _ h (hxi ▸ hx)
        simp [putIdx,hne]
      · exact mem_union_right _ (mem_biUnion.mpr ⟨j,hj,mem_image_of_mem _ h⟩)

private lemma family_size (h₀ : E₀ ⊆ E) (h₁ : ∀ j, E₁ j ⊆ E) (i : I) :
    (liftFam i E₀ E₁).card ≤ (1+Fintype.card J)*E.card := by
  rw [liftFam,add_mul,one_mul]
  refine (card_union_le _ _).trans (Nat.add_le_add
    (card_image_le.trans (card_le_card h₀)) (card_biUnion_le.trans ?_))
  simpa using sum_le_card_nsmul (univ : Finset J)
    (fun j => ((E₁ j).image (Finset.image (putIdx i j))).card) E.card
      (fun j _ => card_image_le.trans (card_le_card (h₁ j)))

theorem copy_count (g : CopyData i E T E₀ T₀ E₁ T₁) :
    (liftFam i E₀ E₁).card + (liftFam i T₀ T₁).card ≤
      (1+Fintype.card J)*(E.card+T.card) := by
  rw [mul_add]
  exact Nat.add_le_add (family_size g.e₀ g.e₁ i) (family_size g.t₀ g.t₁ i)

end Scopes

theorem copy_scope (h : Legal P ν K F S E T) (g : CopyData i E T E₀ T₀ E₁ T₁) :
    Legal P (ν ∘ (liftIdx i : I ⊕ J → I)) (relabelFac (liftIdx i) K)
      (relabelFac (liftIdx i) F) univ (liftFam i E₀ E₁) (liftFam i T₀ T₁) := by
  have hs := lift_simple h.scope g
  refine ⟨hs, ?_, ?_, h.capK.relabel _ _ (fun _ he => (lifted_from g.e₀ g.e₁ he).1),
    h.capF.relabel _ _ (fun _ hf => (lifted_from g.t₀ g.t₁ hf).1), ?_, ?_⟩
  · exact fun _ he => mem_powersetCard.mpr ⟨subset_univ _,hs.1 _ he⟩
  · exact fun _ hf => mem_powersetCard.mpr ⟨subset_univ _,(hs.2 _ hf).1⟩
  · intro e he
    have ⟨hm,hi⟩ := lifted_from g.e₀ g.e₁ he
    exact (h.ku _ hm).relabel hi (h.capK _ hm).1
  · intro f hf
    have ⟨hm,hi⟩ := lifted_from g.t₀ g.t₁ hf
    exact (h.fu _ hm).relabel hi
      (fun _ he => (h.capK _ ((h.scope.2 _ hm).2 he)).1) (h.capF _ hm).1

section Product

omit [Fintype I] [Fintype J] [Fintype V] [Nonempty V] in
private theorem only_right {e : Finset I} (he : i ∈ e) (j k : J) :
    Sum.inr k ∈ e.image (putIdx i j) ↔ k = j := by
  constructor
  · intro h
    obtain ⟨l,_,hl⟩ := mem_image.mp h
    by_cases hh : l = i <;> simp [putIdx,hh] at hl
    exact hl.symm
  · rintro rfl
    exact mem_image.mpr ⟨i,he,by simp [putIdx]⟩

omit [Fintype I] [Fintype V] [Nonempty V] in
private lemma indexed_product {D : J → Finset (Finset I)}
    (hd : ∀ j, ∀ e ∈ D j, i ∈ e) (f : Finset (I ⊕ J) → ℝ) :
    (∏ e ∈ liftFam i E₀ D, f e) =
      (∏ e ∈ E₀, f (e.image Sum.inl)) * ∏ j, ∏ e ∈ D j, f (e.image (putIdx i j)) := by
  let B := fun j => (D j).image (Finset.image (putIdx i j))
  have u (j : J) (e) (he : e ∈ B j) (k : J) : Sum.inr k ∈ e ↔ k = j := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp he
    exact only_right (hd j t ht) j k
  have hd₁ : Disjoint (E₀.image (Finset.image Sum.inl)) (univ.biUnion B) := by
    rw [Finset.disjoint_left]
    intro e he hu
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hu
    have hs := (u j e hj j).mpr rfl
    obtain ⟨w,_,rfl⟩ := mem_image.mp he
    simp at hs
  have hd₂ : Set.PairwiseDisjoint (univ : Finset J) B := by
    intro j _ k _ hjk
    rw [Function.onFun,Finset.disjoint_left]
    intro e he he'
    exact hjk ((u k e he' j).mp ((u j e he j).mpr rfl))
  have inj (l : I → I ⊕ J) (hl : Function.LeftInverse (liftIdx i) l) :
      Function.Injective (Finset.image l) :=
    (show Function.LeftInverse (Finset.image (liftIdx i : I ⊕ J → I)) (Finset.image l)
      from fun s => (family_origin hl s).1).injective
  rw [liftFam,prod_union hd₁,prod_biUnion hd₂,prod_image (inj _ (idx_left i)).injOn]
  congr 1
  exact prod_congr rfl fun j _ => prod_image (inj _ (idx_put i j)).injOn

omit [Fintype V] [Nonempty V] in
private lemma hits_liftIdx (R : Finset I) (l : I → I ⊕ J)
    (hl : Function.LeftInverse (liftIdx i) l) (e : Finset I) :
    hits (liftPart i R) (e.image l) = hits R e := by
  have he : Disjoint (e.image l) (liftPart i R) ↔ Disjoint e R := by
    rw [Finset.disjoint_left, Finset.disjoint_left]
    have hh (x : I) : l x ∈ liftPart i R ↔ x ∈ R := by simp [liftPart,hl x]
    constructor
    · intro h x hx hy
      exact h (mem_image_of_mem l hx) ((hh x).mpr hy)
    · intro h j hj hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
      exact h hx ((hh x).mp hy)
  simp [hits,he]

omit [Fintype V] [Nonempty V] in
private lemma select_lift (R C : Finset I) (a b : Bool) :
    select (liftPart i R) (liftPart i C) a b (liftFam i E₀ E₁) =
      liftFam i (select R C a b E₀) (fun j => select R C a b (E₁ j)) := by
  unfold select liftFam
  simp only [filter_union,filter_biUnion,filter_image,hits_liftIdx _ _ (idx_left (J:=J) i),
    hits_liftIdx _ _ (idx_put i _)]

omit [Fintype I] [Fintype J] [Fintype V] in
private lemma eval_lift (l : I → I ⊕ J) (hl : Function.LeftInverse (liftIdx i) l)
    {e : Finset I} (hk : Depends e (K e)) (x : I → V) (y : J → V) :
    relabelFac (liftIdx i) K (e.image l) (Sum.elim x y) = K e (Sum.elim x y ∘ l) := by
  obtain ⟨he,hi⟩ := family_origin hl e
  have hm : Depends ((e.image l).image (liftIdx i)) (K ((e.image l).image (liftIdx i))) :=
    by rw [he]; exact hk
  have hp : ∀ j ∈ e.image l, (Sum.elim x y ∘ l) (liftIdx i j) = Sum.elim x y j := by
    intro j hj
    obtain ⟨k,_,rfl⟩ := mem_image.mp hj
    rw [Function.comp_apply,hl k]
  rw [relabel_eq hm hi _ _ hp,he]

omit [Fintype V] in
private lemma factor_lift (hK : ∀ e ∈ E, Depends e (K e))
    (h₀ : E₀ ⊆ E) (h₁ : ∀ j, E₁ j ⊆ E) (hm : ∀ j, ∀ e ∈ E₁ j, i ∈ e)
    (R C : Finset I) (a b : Bool) (x : I → V) (y : J → V) :
    mulF (relabelFac (liftIdx i) K)
      (select (liftPart i R) (liftPart i C) a b (liftFam i E₀ E₁)) (Sum.elim x y) =
      mulF K (select R C a b E₀) x *
        ∏ j, mulF K (select R C a b (E₁ j)) (Function.update x i (y j)) := by
  have hu (j : J) (e : Finset I) (he : e ∈ select R C a b (E₁ j)) : i ∈ e :=
    hm j e (mem_select.mp he).1
  have hup (j : J) : Sum.elim x y ∘ putIdx i j = Function.update x i (y j) := by
    funext k
    by_cases h : k = i <;> simp [putIdx,h]
  rw [select_lift,mulF,indexed_product hu (fun e => relabelFac (liftIdx i) K e (Sum.elim x y))]
  refine congrArg₂ (· * ·) (prod_congr rfl ?_) (prod_congr rfl ?_)
  · intro e he
    exact eval_lift _ (idx_left i) (hK _ (h₀ (mem_select.mp he).1)) x y
  · intro j _
    apply prod_congr rfl
    intro e he
    rw [eval_lift _ (idx_put i j) (hK _ (h₁ j (mem_select.mp he).1)), hup]

end Product

theorem copy_factors (h : Legal P ν K F S E T) (g : CopyData i E T E₀ T₀ E₁ T₁)
    (R C : Finset I) (a b : Bool) (x : I → V) (y : J → V) :
    piece (relabelFac (liftIdx i) K) (relabelFac (liftIdx i) F)
      (liftFam i E₀ E₁) (liftFam i T₀ T₁) (liftPart i R) (liftPart i C) a b (Sum.elim x y) =
      piece K F E₀ T₀ R C a b x *
        ∏ j, piece K F (E₁ j) (T₁ j) R C a b (Function.update x i (y j)) := by
  unfold piece vw
  rw [factor_lift (fun e he => (h.capK e he).1) g.e₀ g.e₁ g.eHas,
      factor_lift (fun f hf => (h.capF f hf).1) g.t₀ g.t₁ g.tHas, prod_mul_distrib]
  ring

end R3.Count

end

noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Count

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]

section
variable {Z X Y : Type} [Fintype Z] [Fintype X] [Fintype Y]

private theorem witness {A : Type} [Fintype A] (P : Prob A) : Nonempty A := by
  by_contra! h
  have := P.total
  simp at this

structure BoxLaw.Bounded (b : BoxLaw Z X Y) (H : ℝ) : Prop where
  out : ∀ z, 0 ≤ b.u z ∧ b.u z ≤ H
  row : ∀ z x, 0 ≤ b.a z x ∧ b.a z x ≤ H
  col : ∀ z y, 0 ≤ b.b z y ∧ b.b z y ≤ H
  edge : ∀ z x y, 0 ≤ b.W z x y ∧ b.W z x y ≤ H

namespace BoxLaw
variable {b : BoxLaw Z X Y} {H : ℝ}

theorem Bounded.mu_nn (h : b.Bounded H) (z : Z) : 0 ≤ b.mu z :=
  mul_nonneg (b.oz.nn _) (h.out z).1

theorem Bounded.r_nn (h : b.Bounded H) (z : Z) (x : X) : 0 ≤ b.r z x :=
  mul_nonneg (b.ox.nn _) (h.row z x).1

theorem Bounded.c_nn (h : b.Bounded H) (z : Z) (y : Y) : 0 ≤ b.c z y :=
  mul_nonneg (b.oy.nn _) (h.col z y).1

theorem Bounded.mass_nn (h : b.Bounded H) : 0 ≤ b.mass :=
  sum_nonneg fun z _ => mul_nonneg (h.mu_nn z) (sum_nonneg fun x _ =>
    mul_nonneg (h.r_nn z x) (sum_nonneg fun y _ =>
      mul_nonneg (h.c_nn z y) (h.edge z x y).1))

theorem Bounded.size_nn (h : b.Bounded H) : 0 ≤ b.size :=
  sum_nonneg fun z _ => mul_nonneg (h.mu_nn z) (sch_nn _ _ _)

theorem Bounded.size_le (h : b.Bounded H) (hh : 0 ≤ H) : b.size ≤ H^7 := by
  have hs (z : Z) : Sch (b.r z) (b.c z) (b.W z) ≤ H^6 := by
    have hx : (∑ x, b.r z x * ∑ y, b.c z y * (b.W z x y)^2) ≤ H^4 := by
      calc
        _ ≤ ∑ x, b.r z x * H^3 := by
          apply sum_le_sum
          intro x _
          apply mul_le_mul_of_nonneg_left _ (h.r_nn z x)
          calc
            _ ≤ ∑ y, b.oy.w y * H^3 := by
              apply sum_le_sum
              intro y _
              rw [c,mul_assoc]
              apply mul_le_mul_of_nonneg_left _ (b.oy.nn _)
              rw [show H^3=H*H^2 by ring]
              exact mul_le_mul (h.col z y).2
                (pow_le_pow_left₀ (h.edge z x y).1 (h.edge z x y).2 _)
                (sq_nonneg _) hh
            _ = H^3 := b.oy.avg_const _
        _ ≤ ∑ x, b.ox.w x * H^4 := by
          apply sum_le_sum
          intro x _
          rw [r,mul_assoc,show H^4=H*H^3 by ring]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (h.row z x).2 (by positivity)) (b.ox.nn _)
        _ = _ := b.ox.avg_const _
    have hs' := sch_hs _ _ (h.r_nn z) (h.c_nn z) (b.W z)
    have hz : 0 ≤ ∑ x, b.r z x * ∑ y, b.c z y * (b.W z x y)^2 :=
      sum_nonneg fun x _ => mul_nonneg (h.r_nn z x)
        (sum_nonneg fun y _ => mul_nonneg (h.c_nn z y) (sq_nonneg _))
    have ht : (Sch (b.r z) (b.c z) (b.W z))^2 ≤ (H^6)^2 :=
      (hs'.trans (pow_le_pow_left₀ hz hx _)).trans_eq (by ring)
    exact le_of_sq_le_sq ht (by positivity)
  calc
    _ ≤ ∑ z, b.oz.w z * H^7 := by
      apply sum_le_sum
      intro z _
      rw [mu,mul_assoc,show H^7=H*H^6 by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (h.out z).2 (hs z) (sch_nn _ _ _) hh)
        (b.oz.nn _)
    _ = _ := b.oz.avg_const _

theorem c_dup (b : BoxLaw Z X Y) (z : Z) :
    b.dup.c z = fun y => b.c z y.1 * b.c z y.2 := by
  funext y
  change b.oy.w y.1 * b.oy.w y.2 * (b.b z y.1 * b.b z y.2) = _
  unfold c
  ring

theorem Bounded.size_step (h : b.Bounded H) :
    b.size^5 ≤ b.mass^3 * b.dup.size * b.flip.dup.size := by
  let m := fun z => ∑ x, b.r z x * ∑ y, b.c z y * b.W z x y
  have hm (z) : 0 ≤ m z := sum_nonneg fun x _ => mul_nonneg (h.r_nn z x)
    (sum_nonneg fun y _ => mul_nonneg (h.c_nn z y) (h.edge z x y).1)
  refine sch_outer_five
    (fun z => b.mu z * Sch (b.r z) (b.c z) (b.W z)) (fun z => b.mu z * m z)
    (fun z => b.mu z * Sch (b.dup.r z) (b.dup.c z) (b.dup.W z))
    (fun z => b.mu z * Sch (b.flip.dup.r z) (b.flip.dup.c z) (b.flip.dup.W z))
    (fun z => mul_nonneg (h.mu_nn z) (sch_nn _ _ _))
    (fun z => mul_nonneg (h.mu_nn z) (hm z))
    (fun z => mul_nonneg (h.mu_nn z) (sch_nn _ _ _))
    (fun z => mul_nonneg (h.mu_nn z) (sch_nn _ _ _)) ?_
  intro z
  rw [mul_pow]
  have hc := sch_double _ _ (h.r_nn z) (h.c_nn z) (b.W z) (fun x y => (h.edge z x y).1)
  refine (mul_le_mul_of_nonneg_left hc (pow_nonneg (h.mu_nn z) 5)).trans_eq ?_
  rw [c_dup b z,c_dup b.flip z]
  change _ = (b.mu z * (∑ x, b.r z x * ∑ y, b.c z y * b.W z x y))^3 *
    (b.mu z * Sch (b.r z) (fun y : Y × Y => b.c z y.1 * b.c z y.2)
      (fun x y => b.W z x y.1 * b.W z x y.2)) *
    (b.mu z * Sch (b.c z) (fun x : X × X => b.r z x.1 * b.r z x.2)
      (fun y x => b.W z x.1 y * b.W z x.2 y))
  ring
end BoxLaw

namespace Diagram

variable {b : BoxLaw Z X Y} {P : Budget} (d : Diagram P b I V)

theorem mass_eq :
    b.mass = (Prob.pi d.ν).avg (vw d.K d.F d.E d.T) := by
  rw [← d.independent.avg (dep_vw d.adm.edges d.adm.faces d.adm.capK d.adm.capF)]
  rw [BoxLaw.mass_eq]
  congr 1
  funext z
  rw [pieces _ _ _ _ d.R d.C]
  simp only [d.wt,BoxLaw.cost]

theorem bounded {j : ℕ} (hL : 0 ≤ P.L) (hD : 0 ≤ P.D)
    (hj : d.E.card+d.T.card ≤ j) :
    b.Bounded (Real.exp (j*(P.D+P.L))) := by
  have cap {S T : Finset (Finset I)} {K : Fac I V} {A : ℝ}
      (h : BoundedFac K S A) (hA : 0 ≤ A) (hs : T ⊆ S) (hc : S.card ≤ j) (x : I → V) :
      0 ≤ mulF K T x ∧ mulF K T x ≤ Real.exp (j*A) := by
    refine ⟨prod_nonneg fun i hi => (h i (hs hi)).2 x |>.1,?_⟩
    calc
      _ ≤ ∏ _i ∈ T, Real.exp A := prod_le_prod₀
        (fun i hi => ((h i (hs hi)).2 x).1) (fun i hi => ((h i (hs hi)).2 x).2)
      _ = Real.exp (T.card*A) := by rw [prod_const,Real.exp_nat_mul]
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (card_le_card hs).trans hc) hA)
  have hall (z : Z) (x : X) (y : Y) (a t : Bool) :
      0 ≤ b.cost z x y a t ∧ b.cost z x y a t ≤ Real.exp (j*(P.D+P.L)) := by
    rw [← d.wt]
    have h := cap d.adm.capK hL (filter_subset (fun e =>
      hits d.R e=a ∧ hits d.C e=t) d.E) (by omega) (d.draw z x y)
    have h' := cap d.adm.capF hD (filter_subset (fun e =>
      hits d.R e=a ∧ hits d.C e=t) d.T) (by omega) (d.draw z x y)
    exact ⟨mul_nonneg h.1 h'.1,(mul_le_mul h.2 h'.2 h'.1 (Real.exp_pos _).le).trans_eq <|
      by rw [← Real.exp_add]; congr 1; ring⟩
  obtain ⟨x⟩ := witness b.ox
  obtain ⟨y⟩ := witness b.oy
  exact ⟨fun z => hall z x y false false,fun z t => hall z t y true false,
    fun z t => hall z x t false true,fun z t u => hall z t u true true⟩

end Diagram
end

end R3.Count

end

noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Count
variable {I V : Type} [DecidableEq I]

def subFaces (i : I) (T : Finset (Finset I)) (A B C : Finset I)
    (a b c : Bool) : Finset (Finset I) :=
  T.filter (fun e => (e ∈ crossing i T A B → a = true) ∧
    (e ∈ crossing i T B C → b = true) ∧ (e ∈ crossing i T A C → c = true))

variable [Fintype I] [Fintype V]
  {ν : I → Prob V} {K F : Fac I V} {E T : Finset (Finset I)}
  {i : I} {A B C S : Finset I} {P : Budget}

omit [Fintype I] [Fintype V] in
private theorem product_touch (K : Fac I V) (hc : ∀ e ∈ E, 2 ≤ e.card)
    (hi : i ∉ A ∪ B) (hab : Disjoint A B) (x : I → V) :
    mulF K (touching i E (A ∪ B)) x =
      mulF K (touching i E A) x * mulF K (touching i E B) x *
      mulF K (crossing i E A B) x := by
  unfold mulF
  rw [touching_split, prod_union (touching_cross_disj hi hab),
    prod_union (touching_disj hc hi hab)]

omit [Fintype I] [Fintype V] in
theorem arms_split (K F : Fac I V) (h : SimpleScopes E T)
    (hi : i ∉ A ∪ B) (hab : Disjoint A B) (x : I → V) (w : V) :
    arms K F E T i (A ∪ B) x w = arms K F E T i A x w * arms K F E T i B x w *
      bridge F T i A B x w := by
  have hE : ∀ e ∈ E, 2 ≤ e.card := fun e he => (h.1 e he).ge
  have hT : ∀ f ∈ T, 2 ≤ f.card := fun f hf => by rw [(h.2 f hf).1];decide
  unfold arms vw bridge
  rw [product_touch K hE hi hab,product_touch F hT hi hab,no_pair_cross h.1 hi hab]
  simp only [mulF,prod_empty]
  ring

omit [Fintype I] [Fintype V] in
theorem arms_three (K F : Fac I V) (h : SimpleScopes E T)
    (hi : i ∉ S) (he : A ∪ B ∪ C = S)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C) (x : I → V) (w : V) :
    arms K F E T i S x w = core K F E T i A B C x w * bridge F T i A B x w *
      bridge F T i B C x w * bridge F T i A C x w := by
  have hT : ∀ f ∈ T, f.card = 3 := fun f hf => (h.2 f hf).1
  subst S
  have hi' : i ∉ A ∪ B := fun hh => hi (mem_union_left _ hh)
  have h' : Disjoint (A∪B) C := disjoint_union_left.mpr ⟨hac,hbc⟩
  have hd := cross_union hT hi hab hac hbc
  rw [arms_split K F h hi h',arms_split K F h hi' hab]
  unfold core bridge mulF
  rw [hd.1,prod_union hd.2]
  ring

omit [Fintype I] [Fintype V] in
theorem arms_omit (K F : Fac I V) (h : SimpleScopes E T)
    (hi : i ∉ S) (he : A ∪ B ∪ C = S)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (a b c : Bool) (x : I → V) (w : V) :
    arms K F E (subFaces i T A B C a b c) i S x w =
      core K F E T i A B C x w * (if a then bridge F T i A B x w else 1) *
        (if b then bridge F T i B C x w else 1) * (if c then bridge F T i A C x w else 1) := by
  subst S
  have hh : SimpleScopes E (subFaces i T A B C a b c) :=
    ⟨h.1,fun f hf => h.2 f (mem_filter.mp hf).1⟩
  rw [arms_three K F hh hi rfl hab hac hbc]
  have ht : ∀ f ∈ T, f.card = 3 := fun f hf => (h.2 f hf).1
  have hi' : i ∉ A ∧ i ∉ B ∧ i ∉ C := by simpa [not_or,and_assoc] using hi
  have dis₃ := (cross_union ht hi hab hac hbc).2
  have dis₂ := (cross_union (T:=T) (A:=B) (B:=C) (C:=A) (i:=i) ht
    (by simp [hi'.1,hi'.2.1,hi'.2.2]) hbc hab.symm hac.symm).2
  rw [cross_flip i T A B,cross_flip i T A C] at dis₂
  have dis₁ := (cross_union (T:=T) (A:=A) (B:=C) (C:=B) (i:=i) ht
    (by simp [hi'.1,hi'.2.1,hi'.2.2]) hac hab hbc.symm).2
  rw [cross_flip i T B C] at dis₁
  let keep := fun e => (e ∈ crossing i T A B → a = true) ∧
    (e ∈ crossing i T B C → b = true) ∧ (e ∈ crossing i T A C → c = true)
  have fix (D : Finset I) (hkeep : ∀ e ∈ touching i T D, keep e) :
      arms K F E (subFaces i T A B C a b c) i D x w = arms K F E T i D x w := by
    have he : touching i (subFaces i T A B C a b c) D = touching i T D := by
      ext e
      simp only [mem_touching,subFaces,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hkeep e (mem_touching.mpr h)⟩,h.2⟩⟩
    unfold arms
    rw [he]
  have stop {U V e : Finset I} (hu : i ∉ V) (hd : Disjoint U V)
      (he : e ∈ touching i T U) : Disjoint e V :=
    Disjoint.mono_left (mem_touching.mp he).2.2 (disjoint_insert_left.mpr ⟨hu,hd⟩)
  have fa := fix A fun e he => by
    have nb := stop hi'.2.1 hab he
    have nc := stop hi'.2.2 hac he
    exact ⟨fun h => ((mem_crossing.mp h).2.2.2.2 nb).elim,
      fun h => ((mem_crossing.mp h).2.2.2.2 nc).elim,
      fun h => ((mem_crossing.mp h).2.2.2.2 nc).elim⟩
  have fb := fix B fun e he => by
    have na := stop hi'.1 hab.symm he
    have nc := stop hi'.2.2 hbc he
    exact ⟨fun h => ((mem_crossing.mp h).2.2.2.1 na).elim,
      fun h => ((mem_crossing.mp h).2.2.2.2 nc).elim,
      fun h => ((mem_crossing.mp h).2.2.2.1 na).elim⟩
  have fc := fix C fun e he => by
    have na := stop hi'.1 hac.symm he
    have nb := stop hi'.2.1 hbc.symm he
    exact ⟨fun h => ((mem_crossing.mp h).2.2.2.2 nb).elim,
      fun h => ((mem_crossing.mp h).2.2.2.1 nb).elim,
      fun h => ((mem_crossing.mp h).2.2.2.1 na).elim⟩
  have gate (U V : Finset I) (d : Bool)
      (hkeep : ∀ e ∈ crossing i T U V, keep e ↔ d = true) :
      bridge F (subFaces i T A B C a b c) i U V x w =
      if d then bridge F T i U V x w else 1 := by
    have he : crossing i (subFaces i T A B C a b c) U V =
        if d then crossing i T U V else ∅ := by
      ext e
      have hiff : e ∈ crossing i (subFaces i T A B C a b c) U V ↔
          e ∈ crossing i T U V ∧ keep e := by
        rw [mem_crossing,mem_crossing,subFaces,mem_filter]
        unfold keep
        tauto
      rw [hiff]
      by_cases hem : e ∈ crossing i T U V
      · rw [hkeep e hem]; cases d <;> simp [hem]
      · cases d <;> simp [hem]
    unfold bridge
    rw [he]
    cases d <;> simp [mulF]
  have ga := gate A B a fun e he => by
    have hb' := disjoint_left.mp dis₁ he
    have hc' := disjoint_left.mp dis₂ he
    simp [keep,he,hb',hc']
  have gb := gate B C b fun e he => by
    have ha' := disjoint_left.mp dis₁.symm he
    have hc' := disjoint_left.mp dis₃.symm he
    simp [keep,he,ha',hc']
  have gc := gate A C c fun e he => by
    have ha' := disjoint_left.mp dis₂.symm he
    have hb' := disjoint_left.mp dis₃ he
    simp [keep,he,ha',hb']
  unfold core
  rw [fa,fb,fc,ga,gb,gc]

omit [Fintype I] [Fintype V] in
theorem omit_view (K F : Fac I V) (E T : Finset (Finset I)) (hi : i ∉ S)
    (A B C : Finset I) (a b c : Bool) :
    view K F E (subFaces i T A B C a b c) S = view K F E T S := by
  have h : inside (subFaces i T A B C a b c) S = inside T S := by
    ext e
    rw [mem_inside,mem_inside,subFaces,mem_filter]
    constructor
    · exact fun ⟨he,hs⟩ => ⟨he.1,hs⟩
    · rintro ⟨ht,hs⟩
      have hn (P Q : Finset I) : e ∉ crossing i T P Q :=
        fun hh => hi (hs (mem_crossing.mp hh).2.1)
      exact ⟨⟨ht,fun h => (hn _ _ h).elim,fun h => (hn _ _ h).elim,fun h => (hn _ _ h).elim⟩,hs⟩
  unfold view
  rw [h]

omit [Fintype I] [Fintype V] in
theorem omit_pair (i : I) (T : Finset (Finset I)) (A B C : Finset I) (a b c : Bool) :
    (a = false → crossing i (subFaces i T A B C a b c) A B = ∅) ∧
    (b = false → crossing i (subFaces i T A B C a b c) B C = ∅) ∧
    (c = false → crossing i (subFaces i T A B C a b c) A C = ∅) := by
  constructor
  · intro ha
    ext e
    simp only [notMem_empty,iff_false]
    intro h
    obtain ⟨h₀,hh⟩ := mem_crossing.mp h
    obtain ⟨h₀,h₁,_⟩ := mem_filter.mp h₀
    exact Bool.false_ne_true (ha.symm.trans (h₁ (mem_crossing.mpr ⟨h₀,hh⟩)))
  constructor
  · intro hb
    ext e
    simp only [notMem_empty,iff_false]
    intro h
    obtain ⟨h₀,hh⟩ := mem_crossing.mp h
    obtain ⟨h₀,_,h₁,_⟩ := mem_filter.mp h₀
    exact Bool.false_ne_true (hb.symm.trans (h₁ (mem_crossing.mpr ⟨h₀,hh⟩)))
  · intro hc
    ext e
    simp only [notMem_empty,iff_false]
    intro h
    obtain ⟨h₀,hh⟩ := mem_crossing.mp h
    obtain ⟨h₀,_,_,h₁⟩ := mem_filter.mp h₀
    exact Bool.false_ne_true (hc.symm.trans (h₁ (mem_crossing.mpr ⟨h₀,hh⟩)))

theorem Valid.omit (h : Valid P ν K F S E T)
    (i : I) (A B C : Finset I) (a b c : Bool) :
    Valid P ν K F S E (subFaces i T A B C a b c) := by
  have sub : subFaces i T A B C a b c ⊆ T := filter_subset _ _
  exact ⟨⟨⟨h.scope.1,fun f hf => h.scope.2 _ (sub hf)⟩,h.edges,sub.trans h.faces,h.capK,
    fun f hf => h.capF _ (sub hf),h.ku,fun f hf => h.fu _ (sub hf)⟩,h.pair,
    fun f hf => h.face _ (sub hf)⟩

theorem Valid.restrict (h : Valid P ν K F S E T) (_ha : A ⊆ S) :
    Valid P ν K F A (inside E A) (inside T A) := by
  have es : inside E A ⊆ E := fun _ he => (mem_inside.mp he).1
  have ts : inside T A ⊆ T := fun _ ht => (mem_inside.mp ht).1
  refine ⟨⟨⟨fun _ he => h.scope.1 _ (es he),?_⟩,?_,?_,
    fun _ he => h.capK _ (es he),fun _ ht => h.capF _ (ts ht),
    fun _ he => h.ku _ (es he),fun _ ht => h.fu _ (ts ht)⟩,
    fun _ he => h.pair _ (es he),fun _ ht => h.face _ (ts ht)⟩
  · intro f hf
    refine ⟨(h.scope.2 f (ts hf)).1,?_⟩
    intro e he
    exact mem_inside.mpr ⟨(h.scope.2 f (ts hf)).2 he,
      (mem_powersetCard.mp he).1.trans (mem_inside.mp hf).2⟩
  · intro e he
    exact mem_powersetCard.mpr ⟨(mem_inside.mp he).2,h.scope.1 _ (es he)⟩
  · intro f hf
    exact mem_powersetCard.mpr ⟨(mem_inside.mp hf).2,(h.scope.2 _ (ts hf)).1⟩

theorem inside_err (ν : I → Prob V) (K F : Fac I V) (E T : Finset (Finset I))
    (i : I) (A : Finset I) :
    err ν K F (inside E (insert i A)) (inside T (insert i A)) i A = err ν K F E T i A := by
  have h (E : Finset (Finset I)) :
      inside (inside E (insert i A)) A = inside E A := by
    ext e
    simp only [mem_inside]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans (subset_insert _ _)⟩,h.2⟩⟩
  have h' (E : Finset (Finset I)) :
      touching i (inside E (insert i A)) A = touching i E A := by
    ext e
    simp only [mem_touching,mem_inside]
    tauto
  unfold err view star arms
  rw [h,h,h',h']
end R3.Count

end

noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Count

variable {I J V : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Fintype V]

def merge (R C : Finset I) (z x y : I → V) : I → V := splice R x (splice C y z)

section
omit [Fintype I] [Fintype V]

theorem merge_row {R C : Finset I} {z x y : I → V} {i : I} (hi : i ∈ R) :
    merge R C z x y i = x i := by simp [merge,splice,hi]

theorem merge_col {R C : Finset I} {z x y : I → V} {i : I} (hr : i ∉ R) (hc : i ∈ C) :
    merge R C z x y i = y i := by simp [merge,splice,hr,hc]

theorem merge_rest {R C : Finset I} {z x y : I → V} {i : I} (hr : i ∉ R) (hc : i ∉ C) :
    merge R C z x y i = z i := by simp [merge,splice,hr,hc]

end

theorem avg_merge (ν : I → Prob V) (R C : Finset I) (h : (I → V) → ℝ) :
    (Prob.pi ν).avg (fun z => (Prob.pi ν).avg fun x =>
      (Prob.pi ν).avg fun y => h (merge R C z x y)) = (Prob.pi ν).avg h := by
  let M := Prob.pi ν
  rw [Prob.avg_comm M M (fun z x => M.avg fun y => h (merge R C z x y))]
  refine Eq.trans ?_ (Prob.avg_pi_splice ν R h)
  congr 1
  funext x
  rw [Prob.avg_comm M M (fun z y => h (merge R C z x y))]
  exact Prob.avg_pi_splice ν C (fun w => h (splice R x w))

theorem probe_merge (ν : I → Prob V) (R C : Finset I) :
    Probe ((Prob.pi ν).prod ((Prob.pi ν).prod (Prob.pi ν)))
      (fun t => merge R C t.1 t.2.1 t.2.2) ν univ := by
  intro u
  simp only [Prob.avg_prod]
  exact (avg_merge ν R C (fun w => ∏ j, u j (w j))).trans (Prob.avg_pi_prod ν univ u)

private lemma probe_center (ν : I → Prob V) (i : I) (R C : Finset I)
    (u : I ⊕ J → V → ℝ) :
    (Prob.pi fun _ : J => ν i).avg (fun w =>
      (Prob.pi ν).avg (fun z => (Prob.pi ν).avg fun x =>
        (Prob.pi ν).avg fun y => ∏ j, u j (Sum.elim (merge R C z x y) w j))) =
      ∏ j : I ⊕ J, (ν (liftIdx i j)).avg (u j) := by
  have ht (w : J → V) := avg_merge ν R C
    (fun t => ∏ j, u j (Sum.elim t w j))
  simp_rw [ht]
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
    Prob.avg_mul, Prob.avg_const_mul]
  rw [Prob.avg_pi_prod ν univ (fun j => u (Sum.inl j)),
    Prob.avg_pi_prod (fun _ : J => ν i) univ (fun j => u (Sum.inr j))]
  rfl

theorem probe_out (ν : I → Prob V) (i : I) (R C : Finset I) :
    Probe (((Prob.pi fun _ : J => ν i).prod (Prob.pi ν)).prod ((Prob.pi ν).prod (Prob.pi ν)))
      (fun t => Sum.elim (merge R C t.1.2 t.2.1 t.2.2) t.1.1) (ν ∘ liftIdx i) univ := by
  intro u
  simp only [Prob.avg_prod]
  exact probe_center ν i R C u

theorem probe_row (ν : I → Prob V) (i : I) (R C : Finset I) :
    Probe ((Prob.pi ν).prod (((Prob.pi fun _ : J => ν i).prod (Prob.pi ν)).prod (Prob.pi ν)))
      (fun t => Sum.elim (merge R C t.1 t.2.1.2 t.2.2) t.2.1.1) (ν ∘ liftIdx i) univ := by
  intro u
  simp only [Prob.avg_prod]
  refine Eq.trans ?_ (probe_center ν i R C u)
  exact Prob.avg_comm _ _ _

end R3.Count

end

noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Count

structure Strong (P : Budget) (M : ℕ) (θ : ℝ) : Prop where
  one : 1 ≤ M
  d0 : 0 ≤ P.δ
  d1 : P.δ ≤ 1
  hd : 1 ≤ P.D
  hl : 1 ≤ P.L
  tp : 0 < θ
  ts : θ ≤ 1
  mid : let n := (160 * M * P.D / θ)^7
        200/θ + n * P.D + 100*(n+1) ≤ P.B
  sharp : let n := (160 * M * (P.D+P.L) / θ)^7
          200/θ + n * (P.D+P.L) + 100*(n+1) ≤ P.H

variable {P : Budget} {M : ℕ} {θ : ℝ}

namespace Strong
variable (hs : Strong P M θ)
include hs

theorem dnn : 0 ≤ P.D := zero_le_one.trans hs.hd
theorem lnn : 0 ≤ P.L := zero_le_one.trans hs.hl
theorem lam1 : 1 ≤ 1+P.δ := by linarith only [hs.d0]
theorem lam10 : 1+P.δ ≤ 10 := by linarith only [hs.d1]

theorem cost : Real.exp (-(200/θ)) ≤ θ/200 := by
  rw [Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
  have h := Real.add_one_le_exp (200/θ)
  have ht := hs.tp
  have h' := mul_le_mul_of_nonneg_left h ht.le
  rw [mul_add,mul_div_cancel₀ _ ht.ne'] at h'
  linarith

theorem loss {j : ℕ} : (1+P.δ)^j ≤ Real.exp (P.δ*j) := by
  rw [mul_comm,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (zero_le_one.trans hs.lam1)
    ((add_comm _ _).trans_le (Real.add_one_le_exp _)) _

theorem err_add (x : ℝ) (hx : 0 ≤ x) :
    Real.exp x + θ/40 ≤ Real.exp (x+θ/40) := by
  rw [Real.exp_add]
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (θ/40)) (Real.exp_pos x).le
  have h₁ := mul_le_mul_of_nonneg_right (Real.one_le_exp hx)
    (show 0 ≤ θ/40 by have := hs.tp; positivity)
  linarith

theorem span_le :
    (160 * M * P.D / θ)^7 ≤ (160 * M * (P.D+P.L) / θ)^7 := by
  have := hs.tp
  have := hs.dnn
  apply pow_le_pow_left₀ (by positivity)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hs.lnn) (by positivity)) hs.tp.le

end Strong

section
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
  {ν : I → Prob V} {K F : Fac I V} {E T : Finset (Finset I)} {S : Finset I}

theorem Legal.first (h : Legal P ν K F S E T) (hs : Strong P M θ)
    {j : ℕ} (hj : E.card+T.card ≤ j) (hj' : (j:ℝ) ≤ (160*M*P.D/θ)^7) :
    (Prob.pi ν).avg (vw K F E T) ≤ Real.exp (P.δ*j + θ/40) := by
  have he : (E.card:ℝ) ≤ j := by exact_mod_cast (show E.card ≤ j by omega)
  have ht : (T.card:ℝ) ≤ j := by exact_mod_cast (show T.card ≤ j by omega)
  have hc : (E.card:ℝ) + T.card ≤ j := by exact_mod_cast hj
  have hm : 200/θ + (T.card:ℝ)*P.D+100*((E.card:ℝ)+T.card+1) ≤ P.B := by
    have hr := mul_le_mul_of_nonneg_right (ht.trans hj') hs.dnn
    linarith only [hs.mid,hr,hc,hj']
  have hh : 200/θ + (T.card:ℝ)*P.D+E.card*P.L+100*((E.card:ℝ)+T.card+1) ≤ P.H := by
    have h₁ := mul_le_mul_of_nonneg_right ht hs.dnn
    have h₂ := mul_le_mul_of_nonneg_right he hs.lnn
    have hu := hj'.trans hs.span_le
    have h₃ := mul_le_mul_of_nonneg_right hu (add_nonneg hs.dnn hs.lnn)
    linarith only [hs.sharp,h₁,h₂,h₃,hc,hu]
  have nE : ∀ e ∈ E, ¬e ⊆ ∅ := by
    intro e h' hz
    have := h.scope.1 e h'
    rw [subset_empty.mp hz,card_empty] at this
    contradiction
  have nT : ∀ f ∈ T, ¬f ⊆ ∅ := by
    intro f h' hz
    have := (h.scope.2 f h').1
    rw [subset_empty.mp hz,card_empty] at this
    contradiction
  have h0 : SimpleScopes (∅ : Finset (Finset I)) ∅ := by simp [SimpleScopes]
  have hm1 : Mask (fun _ : I → V => (1:ℝ)) := by simp [Mask]
  have hd : Depends (∅ : Finset I) (fun _ : I → V => (1:ℝ)) := fun _ _ _ => rfl
  have hs' := product_delete_exp ν K F E T ∅ ∅ (1+P.δ) P.L P.D P.B P.H (200/θ) (200/θ)
    ∅ ∅ _ _ (empty_subset _) (empty_subset _) h.scope h0 h.capK h.capF
    hs.lam1 hs.lam10 hs.lnn hs.dnn h.ku (by simpa using h.fu) hd hm1 hd hm1 nE
    (by simpa using nE) (by simpa using nT) (by have := hs.tp; positivity) hm hh
  simp only [sdiff_empty,mul_one,mulF,prod_empty,Prob.avg_one] at hs'
  refine hs'.trans (le_trans ?_ (hs.err_add _ (mul_nonneg hs.d0 (Nat.cast_nonneg j))))
  have hh' := (hs.loss (j:=E.card+T.card)).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) hs.d0))
  linarith only [hh',hs.cost,hs.tp]

theorem Legal.second (h : Legal P ν K F S E T) (hs : Strong P M θ)
    {j : ℕ} (hj : E.card+T.card ≤ j) (hj' : (j:ℝ) ≤ (160*M*(P.D+P.L)/θ)^7) :
    (Prob.pi ν).avg (vw K F E T) ≤ Real.exp (P.δ*j + j*P.D + θ/40) := by
  have he : (E.card:ℝ) ≤ j := by exact_mod_cast (show E.card ≤ j by omega)
  have ht : (T.card:ℝ) ≤ j := by exact_mod_cast (show T.card ≤ j by omega)
  have h1 := graph_delete ν K E ∅ (1+P.δ) P.L P.H (fun _ : Empty => ∅)
    (fun _ : Empty => fun _ => 1) (empty_subset _) h.scope.1 h.capK hs.lam1 hs.lnn
    (by simpa using h.ku) (by simp) (by simp)
  simp only [sdiff_empty,prod_of_isEmpty,mul_one,mulF,prod_empty,Prob.avg_one] at h1
  have hcost : (E.card:ℝ) * Real.exp ((E.card:ℝ)*P.L-P.H) ≤ θ/40 := by
    have h₂ := mul_le_mul_of_nonneg_right he hs.lnn
    have h₃ := mul_le_mul_of_nonneg_right hj' (add_nonneg hs.dnn hs.lnn)
    have h₄ : (E.card:ℝ) ≤ Real.exp E.card := by linarith [Real.add_one_le_exp E.card]
    apply (mul_le_mul_of_nonneg_right h₄ (Real.exp_pos _).le).trans
    rw [← Real.exp_add]
    have h₅ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) hs.dnn
    have h₆ : (E.card:ℝ) + (E.card*P.L-P.H) ≤ -(200/θ) := by
      linarith only [hs.sharp,h₂,h₃,h₅,hj',he,Nat.cast_nonneg (α:=ℝ) j]
    exact (Real.exp_le_exp.mpr h₆).trans (by linarith only [hs.cost,hs.tp])
  have hp : (1+P.δ)^E.card ≤ Real.exp (P.δ*j) :=
    (hs.loss (j:=E.card)).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left he hs.d0))
  calc
    _ ≤ (Prob.pi ν).avg (fun x => mulF K E x * Real.exp (j*P.D)) := by
      apply Prob.avg_mono
      intro x
      apply mul_le_mul_of_nonneg_left
      · calc
          _ ≤ ∏ _i ∈ T, Real.exp P.D := prod_le_prod₀
            (fun i hi => ((h.capF i hi).2 x).1) (fun i hi => ((h.capF i hi).2 x).2)
          _ ≤ _ := by
            rw [prod_const, ← Real.exp_nat_mul]
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht hs.dnn)
      · exact prod_nonneg fun i hi => ((h.capK i hi).2 x).1
    _ = _ := (Prob.pi ν).avg_mul _ _
    _ ≤ Real.exp (P.δ*j) * Real.exp (θ/40) * Real.exp (j*P.D) := by
      refine mul_le_mul_of_nonneg_right (h1.trans ?_) (Real.exp_pos _).le
      apply mul_le_mul hp _ (by positivity) (Real.exp_pos _).le
      linarith only [hcost,Real.add_one_le_exp (θ/40)]
    _ = _ := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
end

inductive Eligible (P : Budget) : ℕ → ℝ → ℝ → Prop
  | from_box {I V Z X Y : Type} [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
      [Fintype Z] [Fintype X] [Fintype Y]
      {b : BoxLaw Z X Y} (d : Diagram P b I V) (j : ℕ) (hj : d.E.card+d.T.card ≤ j) :
      Eligible P j b.mass b.size

theorem tav {I V Z X Y : Type} [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
    [Fintype Z] [Fintype X] [Fintype Y] {b : BoxLaw Z X Y}
    (d : Diagram P b I V) (hp : Strong P M θ) (hc : d.E.card+d.T.card ≤ M) :
    b.size ≤ Real.exp (3*P.δ*M+θ) := by
  refine sch_tav (Eligible P) M hp.one P.δ P.D P.L θ hp.d0 hp.hd hp.hl hp.tp hp.ts
    ?_ ?_ ?_ ?_ (Eligible.from_box d M hc)
  · rintro j _ _ ⟨d,j,hj⟩
    have hh := d.bounded hp.lnn hp.dnn hj
    refine ⟨hh.mass_nn,hh.size_nn,(hh.size_le (Real.exp_pos _).le).trans_eq ?_⟩
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  · rintro j _ _ ⟨d,j,hj⟩ h
    rw [d.mass_eq]
    exact d.adm.first hp hj h
  · rintro j _ _ ⟨d,j,hj⟩ h
    rw [d.mass_eq]
    exact d.adm.second hp hj h
  · rintro j _ _ ⟨d,j,hj⟩
    exact ⟨_,_,_,_, Eligible.from_box d.dup _ (d.dup_count.trans (Nat.mul_le_mul_left 2 hj)),
      Eligible.from_box d.flip.dup _ (d.flip.dup_count.trans (Nat.mul_le_mul_left 2
        (d.flip_count.trans_le hj))), (d.bounded hp.lnn hp.dnn hj).size_step⟩

end R3.Count

end

noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Count

variable {I V : Type} [DecidableEq I] {i : I} {A B C S e : Finset I} {E T : Finset (Finset I)}

def graph (K : Fac I V) (E : Finset (Finset I)) (A : Finset I) :=
  mulF K (inside E A)

def cord (K : Fac I V) (E : Finset (Finset I)) (A B : Finset I) (x y : I → V) :=
  mulF K (across E A B) (splice A x y)

def mix (F : Fac I V) (T : Finset (Finset I)) (i : I) (A B : Finset I) (x y : I → V) :=
  bridge F T i A B (splice A x y)

def batch (i : I) (E : Finset (Finset I)) (A B : Finset I) (row act : Bool) :=
  touching i E A ∪ (if row && !act then ∅ else touching i E B) ∪
    (if act then crossing i E A B else ∅)

def role (i : I) (A : Finset I) (row : Bool) := if row then {i} else A

theorem batch_sub (i : I) (E : Finset (Finset I)) (A B : Finset I) (r t : Bool) :
    batch i E A B r t ⊆ E := by
  unfold batch
  intro e he
  rcases mem_union.mp he with h|h
  · rcases mem_union.mp h with hh|hh
    · exact (mem_touching.mp hh).1
    · split at hh
      · exact (notMem_empty _ hh).elim
      · exact (mem_touching.mp hh).1
  · split at h
    · exact (mem_crossing.mp h).1
    · exact (notMem_empty _ h).elim

theorem batch_has (i : I) (E : Finset (Finset I)) (A B : Finset I) (r t : Bool) :
    ∀ e ∈ batch i E A B r t, i ∈ e := by
  unfold batch
  intro e he
  rcases mem_union.mp he with h|h
  · rcases mem_union.mp h with hh|hh
    · exact (mem_touching.mp hh).2.1
    · split at hh
      · exact (notMem_empty _ hh).elim
      · exact (mem_touching.mp hh).2.1
  · split at h
    · exact (mem_crossing.mp h).2.1
    · exact (notMem_empty _ h).elim

theorem batch_inside (i : I) (E : Finset (Finset I)) (A B : Finset I) (r t : Bool) :
    batch i E A B r t ⊆ touching i E (A∪B) := by
  rw [touching_split]
  unfold batch
  refine union_subset_union (union_subset_union (Subset.refl _) ?_) ?_
  · split
    · exact empty_subset _
    · exact Subset.refl _
  · split
    · exact Subset.refl _
    · exact empty_subset _

private lemma sub_touch (i : I) (E : Finset (Finset I)) (A B : Finset I) (r t : Bool) :
    touching i E A ⊆ batch i E A B r t :=
  subset_union_left.trans subset_union_left

theorem simple_batch (h : SimpleScopes E T) (hi : i ∉ A∪B) (hd : Disjoint A B)
    (r t : Bool) :
    SimpleScopes (inside E (A∪B) ∪ batch i E A B r t) (batch i T A B r t) := by
  constructor
  · intro e he
    exact h.1 e ((mem_union.mp he).elim (fun h => (mem_inside.mp h).1)
      (fun h => batch_sub _ _ _ _ _ _ h))
  intro f hf
  obtain ⟨hf',_,hsub⟩ := mem_touching.mp (batch_inside _ _ _ _ r t hf)
  refine ⟨(h.2 _ hf').1,?_⟩
  intro e he
  have he' := (h.2 _ hf').2 he
  have hfe := (mem_powersetCard.mp he).1
  have hse := hfe.trans hsub
  by_cases hn : i ∈ e
  · apply mem_union_right
    by_cases hm : (r && !t) = true
    · cases t
      · have hg : f ∈ touching i T A := by
          have hrt : r = true := by simpa using hm
          simpa [batch,hrt] using hf
        exact sub_touch _ _ _ _ _ _ (mem_touching.mpr ⟨he',hn,hfe.trans (mem_touching.mp hg).2.2⟩)
      · simp at hm
    · have hg : e ∈ touching i E (A∪B) := mem_touching.mpr ⟨he',hn,hse⟩
      rw [touching_split,no_pair_cross h.1 hi hd,union_empty] at hg
      unfold batch
      rw [ite_eq_right hm]
      exact mem_union_left _ hg
  · refine mem_union_left _ (mem_inside.mpr ⟨he',?_⟩)
    intro a ha
    exact (mem_insert.mp (hse ha)).resolve_left (by rintro rfl;contradiction)

theorem batch_data {J : Type} (h : SimpleScopes E T) (hi : i ∉ A∪B) (hd : Disjoint A B)
    (r : Bool) (t : J → Bool) :
    CopyData i E T (inside E (A∪B)) ∅
      (fun j => batch i E A B r (t j)) (fun j => batch i T A B r (t j)) := by
  refine ⟨(fun _ h => (mem_inside.mp h).1),empty_subset _,
    (fun _ => batch_sub ..),(fun _ => batch_sub ..),?_,by simp,
    (fun j => batch_has _ _ _ _ r (t j)),(fun j => batch_has _ _ _ _ r (t j)),?_,?_⟩
  · exact fun _ h' hi' => hi ((mem_inside.mp h').2 hi')
  · exact ⟨fun e h' => h.1 _ (mem_inside.mp h').1, by simp⟩
  · intro j
    simpa only [empty_union] using simple_batch h hi hd r (t j)

omit [DecidableEq I] in
theorem dep_product {W : Fac I V} {H : Finset (Finset I)} {R : Finset I}
    (hd : ∀ e ∈ H, Depends e (W e)) (hs : ∀ e ∈ H, e ⊆ R) :
    Depends R (mulF W H) := by
  intro x y hxy
  exact prod_congr rfl fun e he => hd e he x y fun i hi => hxy i (hs e he hi)

omit [DecidableEq I] in
theorem dep_graph {K : Fac I V} {L : ℝ} (hk : BoundedFac K E L) (A : Finset I) :
    Depends A (graph K E A) :=
  dep_product (fun e h => (hk e (mem_inside.mp h).1).1) (fun _ h => (mem_inside.mp h).2)

theorem dep_cord {K : Fac I V} {L : ℝ} (hk : BoundedFac K E L)
    {t x y : I → V} (hx : ∀ j ∈ A, t j = x j) (hy : ∀ j ∈ B, t j = y j) :
    mulF K (across E A B) t = cord K E A B x y := by
  refine dep_product (R:=A∪B) (W:=K) (H:=across E A B)
    (fun e h => (hk e (mem_across.mp h).1).1) (fun _ h => (mem_across.mp h).2.1) t _ ?_
  intro j hj
  by_cases h : j ∈ A
  · simp [splice,h,hx j h]
  · simp [splice,h,hy j ((mem_union.mp hj).resolve_left h)]

theorem dep_arm {K F : Fac I V} {L D : ℝ} (hk : BoundedFac K E L) (hf : BoundedFac F T D)
    {x y : I → V} (hx : ∀ j ∈ A, x j = y j) (w : V) :
    arms K F E T i A x w = arms K F E T i A y w := by
  have hxy : ∀ j ∈ insert i A, Function.update x i w j = Function.update y i w j := by
    intro j hj
    by_cases h : j=i
    · simp [h]
    · simp only [Function.update_of_ne h,hx j ((mem_insert.mp hj).resolve_left h)]
  unfold arms vw
  exact congrArg₂ (· * ·) (dep_product (R:=insert i A) (W:=K) (H:=touching i E A)
    (fun e h => (hk e (mem_touching.mp h).1).1) (fun _ h => (mem_touching.mp h).2.2) _ _ hxy)
    (dep_product (R:=insert i A) (W:=F) (H:=touching i T A)
    (fun f h => (hf f (mem_touching.mp h).1).1) (fun _ h => (mem_touching.mp h).2.2) _ _ hxy)

theorem dep_mix {F : Fac I V} {D : ℝ} (hf : BoundedFac F T D)
    {t x y : I → V} (hx : ∀ j ∈ A, t j = x j) (hy : ∀ j ∈ B, t j = y j) (w : V) :
    bridge F T i A B t w = mix F T i A B x y w := by
  refine dep_product (R:=insert i (A∪B)) (W:=F) (H:=crossing i T A B)
    (fun f h => (hf f (mem_crossing.mp h).1).1) (fun _ h => (mem_crossing.mp h).2.2.1)
    (Function.update t i w) (Function.update (splice A x y) i w) ?_
  intro j hj
  by_cases h : j=i
  · simp [h]
  simp only [Function.update_of_ne h]
  have hh := (mem_insert.mp hj).resolve_left h
  by_cases ha : j ∈ A
  · simp [splice,ha,hx j ha]
  · simp [splice,ha,hy j ((mem_union.mp hh).resolve_left ha)]

theorem inside_union (hc : ∀ e ∈ E, 1 ≤ e.card) (hd : Disjoint A B) :
    inside E (A∪B) = inside E A ∪ inside E B ∪ across E A B ∧
    Disjoint (inside E A) (inside E B) ∧
    Disjoint (inside E A ∪ inside E B) (across E A B) := by
  constructor
  · ext e
    simp only [mem_inside,mem_union,mem_across]
    constructor
    · rintro ⟨he,h⟩
      by_cases ha : Disjoint e A
      · exact .inl (.inr ⟨he,fun _ h' => (mem_union.mp (h h')).resolve_left
          (fun hh => disjoint_left.mp ha h' hh)⟩)
      by_cases hb : Disjoint e B
      · exact .inl (.inl ⟨he,fun _ h' => (mem_union.mp (h h')).resolve_right
          (fun hh => disjoint_left.mp hb h' hh)⟩)
      exact .inr ⟨he,h,ha,hb⟩
    · rintro ((⟨h,g⟩|⟨h,g⟩)|⟨h,g,_⟩)
      · exact ⟨h,g.trans subset_union_left⟩
      · exact ⟨h,g.trans subset_union_right⟩
      · exact ⟨h,g⟩
  constructor
  · exact disjoint_left.mpr fun _ h h' => hits_of_in (hc _ (mem_inside.mp h).1)
      (mem_inside.mp h).2 (hd.symm.mono_left (mem_inside.mp h').2)
  · apply disjoint_left.mpr
    intro e he he'
    obtain ⟨_,_,ha,hb⟩ := mem_across.mp he'
    rcases mem_union.mp he with h|h
    · exact hb (hd.mono_left (mem_inside.mp h).2)
    · exact ha (hd.symm.mono_left (mem_inside.mp h).2)

end R3.Count

end

/-! Scale bounds for the finite counting argument. -/
noncomputable section
open scoped Classical
open Finset Filter Real
namespace R3.Count

def budget (p : ℕ) : Budget :=
  ⟨(sc p 40)⁻¹, sc p 400, sc p 9, sc p 60, sc p 500⟩

def tiny (p : ℕ) : ℝ := (sc p 22)⁻¹
def level (p : ℕ) : ℕ := 2 * scN p 14
def limit (p : ℕ) : ℕ := scN p 26

structure Ready (p : ℕ) : Prop where
  strong : Strong (budget p) (limit p) (tiny p)
  pos : 0 < tiny p
  small : tiny p ≤ 1/10^6
  large : 100 ≤ level p
  even : Even (level p)
  tail : exp (-(level p:ℝ)/100) ≤ tiny p
  size : ∀ m : ℕ, 1 ≤ m → m ≤ ⌈1/tiny p⌉₊ → ∀ s : ℕ, s ≤ scN p 4 →
    (1+3*level p*m)*(s^2+s^3) ≤ limit p
  triple : ∀ s : ℕ, s ≤ scN p 4 → (s:ℝ)^3 * (budget p).D ≤ level p
  growth : 3 * (budget p).δ * limit p + tiny p ≤ level p
  multiplier : ∀ s : ℕ, s ≤ scN p 4 →
    (1+(budget p).δ)^(s^2+s^3) ≤ 1 + tiny p/20
  delta : (budget p).δ ≤ tiny p/20
  total : ∀ s : ℕ, s ≤ scN p 4 → 2*(s:ℝ)*(10*s)^300*tiny p ≤ (sc p 20)⁻¹
  middle : ∀ s : ℕ, s ≤ scN p 4 →
    200/tiny p + (s:ℝ)^3*(budget p).D + 100*((s:ℝ)^2+s^3+1) ≤ (budget p).B
  sharp : ∀ s : ℕ, s ≤ scN p 4 →
    200/tiny p + (s:ℝ)^3*(budget p).D + (s:ℝ)^2*(budget p).L +
      100*((s:ℝ)^2+s^3+1) ≤ (budget p).H
  error : 2*exp (-(200/tiny p)) ≤ tiny p/20

open Params

private lemma heavy_budget {Y M D Z : ℝ} (hY : 400 ≤ Y) (hm : 0 ≤ M) (hd : 0 ≤ D)
    (hz : 0 ≤ Z) (hm' : M ≤ Y) (hd' : D ≤ Y) (hz' : Z ≤ Y) :
    let n := (160*M*D/Z⁻¹)^7
    200/Z⁻¹ + n*D + 100*(n+1) ≤ Y^31 := by
  have h1 : 1 ≤ Y := by linarith
  have h0 : 0 ≤ Y := by linarith
  have hx : 160*M*D*Z ≤ Y^4 := by
    calc
      _ ≤ Y*Y*Y*Y := by gcongr; linarith
      _ = _ := by ring
  have hn := pow_le_pow_left₀ (by positivity) hx 7
  rw [← pow_mul] at hn
  simp only [div_inv_eq_mul]
  let X := (160*M*D*Z)^7
  have hu : X ≤ Y^28 := hn
  have hx0 : 0 ≤ X := by unfold X; positivity
  have hv : Y^28 ≤ Y^30 := pow_le_pow_right₀ h1 (by decide)
  have a : 200 * Z ≤ Y^30 := by
    apply le_trans _ (pow_le_pow_right₀ h1 (show 2 ≤ 30 by decide))
    rw [sq]
    gcongr; linarith
  have b : X*D ≤ Y^30 := by
    apply le_trans _ (pow_le_pow_right₀ h1 (show 29 ≤ 30 by decide))
    rw [show Y^29 = Y^28 * Y by ring]
    exact mul_le_mul hu hd' hd (by positivity)
  have c : 100*(X+1) ≤ Y^30 := by
    have h : 1 ≤ Y^28 := one_le_pow₀ h1
    have h' := mul_le_mul_of_nonneg_right (show 200 ≤ Y^2 by nlinarith)
      (show 0 ≤ Y^28 by positivity)
    rw [show Y^30 = Y^2*Y^28 by ring]
    linarith only [h,h',hu]
  have d := mul_le_mul_of_nonneg_right (show 3 ≤ Y by linarith) (show 0 ≤ Y^30 by positivity)
  change 200*Z + X*D + 100*(X+1) ≤ _
  rw [show Y^31 = Y*Y^30 by ring]
  linarith only [a,b,c,d]

private lemma light_budget {Y x D L Z : ℝ} (hY : 400 ≤ Y) (hx : 0 ≤ x)
    (hx' : x ≤ Y) (hd : D ≤ Y) (hl : L ≤ Y) (hz : Z ≤ Y) :
    200/Z⁻¹ + x^3*D + x^2*L + 100*(x^2+x^3+1) ≤ Y^5 := by
  have h1 : 1 ≤ Y := by linarith
  have h0 : 0 ≤ Y := by linarith
  have h2 := pow_le_pow_left₀ hx hx' 2
  have h3 := pow_le_pow_left₀ hx hx' 3
  have hh := pow_le_pow_right₀ h1 (show 2 ≤ 3 by decide)
  have hh' := pow_le_pow_right₀ h1 (show 3 ≤ 4 by decide)
  have a : 200*Z ≤ Y^4 := by
    refine le_trans ?_ (hh.trans hh')
    rw [sq]
    exact (mul_le_mul_of_nonneg_left hz (by norm_num : (0:ℝ) ≤ 200)).trans
      (mul_le_mul_of_nonneg_right (by linarith) h0)
  have b : x^3 * D ≤ Y^4 := by
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ x^3)).trans
      (mul_le_mul_of_nonneg_right h3 h0)
  have c : x^2 * L ≤ Y^3 := by
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ x^2)).trans
      (mul_le_mul_of_nonneg_right h2 h0)
  have d := mul_le_mul_of_nonneg_right (show 300 ≤ Y by linarith) (show 0 ≤ Y^3 by positivity)
  have e := mul_le_mul_of_nonneg_right (show 4 ≤ Y by linarith) (show 0 ≤ Y^4 by positivity)
  have h' : 100*(x^2+x^3+1) ≤ Y^4 := by
    rw [pow_succ']
    linarith only [d,h2,h3,hh,one_le_pow₀ (n := 3) h1]
  rw [div_inv_eq_mul,pow_succ' Y 4]
  linarith only [a,b,c,hh',h',e]

private lemma size_estimate {Y x m h : ℝ} (h1 : 1 ≤ Y)
    (hx : 0 ≤ x) (hm : 0 ≤ m) (_hh : 0 ≤ h) (hx' : x ≤ Y) (hm' : m ≤ Y) (hh' : h ≤ 2*Y) :
    (1+3*h*m)*(x^2+x^3) ≤ 14*Y^5 := by
  have h0 := zero_le_one.trans h1
  have ha : 1+3*h*m ≤ 7*Y^2 := by
    have hp : h*m ≤ (2*Y)*Y := mul_le_mul hh' hm' hm (by positivity)
    nlinarith [one_le_pow₀ (n := 2) h1]
  have hb : x^2+x^3 ≤ 2*Y^3 := by
    linarith [pow_le_pow_left₀ hx hx' 2,pow_le_pow_left₀ hx hx' 3,
      pow_le_pow_right₀ h1 (show 2 ≤ 3 by decide)]
  exact (mul_le_mul ha hb (by positivity) (by positivity)).trans_eq (by ring)

private lemma delta_bound {Y Z : ℝ} (hY : 1 ≤ Y) (hZ : 80*Y^4 ≤ Z) :
    Z⁻¹ ≤ Y⁻¹/20 ∧ ∀ k : ℕ, (k:ℝ) ≤ 2*Y^3 → (1+Z⁻¹)^k ≤ 1+Y⁻¹/20 := by
  have hy := zero_lt_one.trans_le hY
  have hz := (by positivity : (0:ℝ) < 80*Y^4).trans_le hZ
  constructor
  · field_simp
    linarith [le_self_pow₀ hY (show 4 ≠ 0 by decide)]
  intro k hk
  have hu : (k:ℝ)*Z⁻¹ ≤ Y⁻¹/40 := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hk hy.le]
  have hi := inv_anti₀ zero_lt_one hY
  rw [inv_one] at hi
  have hv : 0 ≤ (k:ℝ)*Z⁻¹ := by positivity
  calc
    _ ≤ (exp Z⁻¹)^k := pow_le_pow_left₀ (by positivity)
      (by linarith [Real.add_one_le_exp Z⁻¹]) _
    _ = exp ((k:ℝ)*Z⁻¹) := (Real.exp_nat_mul ..).symm
    _ ≤ 1 + Y⁻¹/20 := by
      have hx : |(k:ℝ)*Z⁻¹| ≤ 1 := by rw [abs_of_nonneg hv]; linarith
      have he := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx)).2
      nlinarith [mul_nonneg hv (sub_nonneg.mpr (show (k:ℝ)*Z⁻¹ ≤ 1 by linarith))]

private lemma total_bound {Y Z x : ℝ} (hy : 10 ≤ Y) (hz : Y^603 ≤ Z)
    (hx : 0 ≤ x) (hx' : x ≤ Y) : 2*x*(10*x)^300*Z⁻¹ ≤ Y⁻¹ := by
  have hp : 0 < Y := by linarith
  have hz' := (by positivity : 0 < Y^603).trans_le hz
  have h2 : 2*x ≤ Y^2 := by rw [sq]; gcongr; linarith
  have h10 : 10*x ≤ Y^2 := by rw [sq]; gcongr
  have h : 2*x*(10*x)^300 * Y ≤ Z := by
    refine le_trans ?_ hz
    calc
      _ ≤ Y^2 * (Y^2)^300 * Y := by gcongr
      _ = _ := by rw [← pow_mul, ← pow_add, ← pow_succ]
  rwa [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hz' hp,one_mul]

private lemma eventual_strong : ∀ᶠ p : ℕ in atTop, Strong (budget p) (limit p) (tiny p) := by
  filter_upwards [eventually_ge_atTop 1, sc_large (show 1 ≤ 26 by decide) 400,
    sc_absorb (show 26 < 60 by decide) 1 31,
    sc_absorb_one (show 400 < 401 by decide) 2,
    sc_absorb (show 401 < 500 by decide) 1 31] with p hp h26 hmid hsum hsharp
  rw [one_mul] at hmid hsharp
  have hsmall (j : ℕ) : (sc p j)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (sc_one p j)
  have h401 := h26.trans (sc_mono hp (show 26 ≤ 401 by decide))
  have hM : (limit p : ℝ) = sc p 26 := rfl
  have hD := sc_mono hp (show 9 ≤ 400 by decide)
  have hDL : sc p 9 + sc p 400 ≤ sc p 401 := by linarith only [hsum,hD]
  refine ⟨scN_pos _ _, inv_nonneg.mpr (sc_pos _ _).le, hsmall _, sc_one _ _, sc_one _ _,
    inv_pos.mpr (sc_pos _ _), hsmall _,?_,?_⟩
  · exact (heavy_budget h26 (sc_pos p 26).le (sc_pos p 9).le (sc_pos p 22).le
      le_rfl (sc_mono hp (by decide)) (sc_mono hp (by decide))).trans hmid
  · exact (heavy_budget h401 (sc_pos p 26).le (add_nonneg (sc_pos p 9).le (sc_pos p 400).le)
      (sc_pos p 22).le (sc_mono hp (by decide)) hDL (sc_mono hp (by decide))).trans hsharp

private lemma eventual_delete :
    ∀ᶠ p : ℕ in atTop, ∀ s : ℕ, s ≤ scN p 4 →
    200/tiny p + (s:ℝ)^3*(budget p).D + 100*((s:ℝ)^2+s^3+1) ≤ (budget p).B ∧
    200/tiny p + (s:ℝ)^3*(budget p).D + (s:ℝ)^2*(budget p).L +
      100*((s:ℝ)^2+s^3+1) ≤ (budget p).H := by
  filter_upwards [eventually_ge_atTop 1, sc_large (show 1 ≤ 22 by decide) 400,
    sc_absorb (show 22 < 60 by decide) 1 5, sc_absorb (show 400 < 500 by decide) 1 5]
      with p hp h22 h60 h500 s hs
  rw [one_mul] at h60 h500
  have hx : (s:ℝ) ≤ sc p 22 :=
    (show (s:ℝ) ≤ (scN p 4:ℝ) by exact_mod_cast hs).trans (sc_mono hp (by decide))
  have hl := sc_mono hp (show 22 ≤ 400 by decide)
  have h1 := (light_budget h22 (Nat.cast_nonneg s) hx
    (sc_mono hp (show 9 ≤ 22 by decide)) (show 0 ≤ sc p 22 from (sc_pos _ _).le) le_rfl).trans h60
  rw [mul_zero,add_zero] at h1
  exact ⟨h1,(light_budget (h22.trans hl) (Nat.cast_nonneg s) (hx.trans hl)
    (sc_mono hp (show 9 ≤ 400 by decide)) le_rfl hl).trans h500⟩

private lemma eventual_level :
    ∀ᶠ p : ℕ in atTop, 100 ≤ level p ∧ exp (-(level p:ℝ)/100) ≤ tiny p ∧
    ∀ s : ℕ, s ≤ scN p 4 → (s:ℝ)^3 * (budget p).D ≤ level p := by
  filter_upwards [eventually_ge_atTop 1, sc_large (show 1 ≤ 14 by decide) 100,
    sc_absorb (show 1 < 14 by decide) 50 22, sc_absorb (show 9 < 14 by decide) 1 4]
      with p hp h14 hx hu
  have hl : (level p:ℝ) = 2*sc p 14 := by unfold level; push_cast; rfl
  have hlarge : (100:ℝ) ≤ level p := by rw [hl]; linarith only [h14]
  refine ⟨by exact_mod_cast hlarge,?_,?_⟩
  · have hlog := (sc_log_le p 22).trans (pow_le_pow_left₀ (Nat.cast_nonneg p)
      (le_sc hp (show 1 ≤ 1 by decide)) 22)
    rw [tiny,hl,neg_div,exp_neg]
    apply inv_anti₀ (sc_pos _ _)
    exact (Real.log_le_iff_le_exp (sc_pos p 22)).mp (by linarith only [hx,hlog])
  · intro s hs
    have hs' : (s:ℝ) ≤ sc p 9 :=
      (show (s:ℝ) ≤ (scN p 4:ℝ) by exact_mod_cast hs).trans (sc_mono hp (by decide))
    rw [hl]
    change (s:ℝ)^3 * sc p 9 ≤ _
    refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg s) hs' 3)
      (sc_pos p 9).le) ?_
    rw [← pow_succ, show (3:ℕ)+1=4 from rfl]
    linarith only [hu,h14]

private lemma eventual_sizes :
    ∀ᶠ p : ℕ in atTop, ∀ m : ℕ, 1 ≤ m → m ≤ ⌈1/tiny p⌉₊ → ∀ s : ℕ, s ≤ scN p 4 →
    (1+3*level p*m)*(s^2+s^3) ≤ limit p := by
  filter_upwards [eventually_ge_atTop 1, sc_absorb (show 22 < 26 by decide) 14 5]
    with p hp h26 m _ hm s hs
  have hl : (level p:ℝ) = 2*sc p 14 := by unfold level; push_cast; rfl
  have hm' : (m:ℝ) ≤ sc p 22 := by
    simp only [tiny,one_div,inv_inv,sc,Nat.ceil_natCast] at hm
    unfold sc
    exact_mod_cast hm
  have hs' : (s:ℝ) ≤ sc p 22 :=
    (show (s:ℝ) ≤ (scN p 4:ℝ) by exact_mod_cast hs).trans (sc_mono hp (by decide))
  have hu := (size_estimate (sc_one p 22) (Nat.cast_nonneg s) (Nat.cast_nonneg m)
    (Nat.cast_nonneg (level p)) hs' hm' (hl.le.trans (mul_le_mul_of_nonneg_left
      (sc_mono hp (by decide)) (by norm_num)))).trans h26
  change _ ≤ scN p 26
  unfold sc at hu
  exact_mod_cast hu

theorem ready : ∀ᶠ p : ℕ in atTop, Ready p := by
  filter_upwards [eventually_ge_atTop 1, eventual_strong, eventual_delete, eventual_level,
    eventual_sizes, sc_large (show 1 ≤ 22 by decide) (10^6),
    sc_absorb (show 22 < 40 by decide) 80 4,
    sc_large (show 1 ≤ 20 by decide) 10,
    sc_absorb (show 20 < 22 by decide) 1 603] with
    p hp hstrong hdel hlevel hsize h22 h40 h20 htot
  have hb : tiny p ≤ 1/10^6 := by
    rw [tiny,one_div]
    exact inv_anti₀ (by positivity) h22
  obtain ⟨hδ,hpow⟩ := delta_bound (sc_one p 22) h40
  refine ⟨hstrong,hstrong.tp,hb,hlevel.1,⟨scN p 14,by rw [level,two_mul]⟩,
    hlevel.2.1,hsize,hlevel.2.2,?_,?_,hδ,?_,fun s hs => (hdel s hs).1,
    fun s hs => (hdel s hs).2,?_⟩
  · have hx : (sc p 40)⁻¹ * sc p 26 ≤ 1 := by
      rw [inv_mul_le_iff₀ (sc_pos p 40),mul_one]
      exact sc_mono hp (by decide)
    have hl : (100:ℝ) ≤ level p := by exact_mod_cast hlevel.1
    change 3 * (sc p 40)⁻¹ * sc p 26 + tiny p ≤ _
    linarith only [hx,hl,hb]
  · intro s hs
    apply hpow
    have h1 : (s:ℝ) ≤ sc p 22 :=
      (show (s:ℝ) ≤ (scN p 4:ℝ) by exact_mod_cast hs).trans (sc_mono hp (by decide))
    push_cast
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2,
      pow_le_pow_left₀ (Nat.cast_nonneg _) h1 3,
      pow_le_pow_right₀ (sc_one p 22) (show 2 ≤ 3 by decide)]
  · intro s hs
    rw [one_mul] at htot
    exact total_bound h20 htot (Nat.cast_nonneg _)
      ((show (s:ℝ) ≤ (scN p 4:ℝ) by exact_mod_cast hs).trans (sc_mono hp (by decide)))
  · linarith only [hstrong.cost,hstrong.tp]

end R3.Count

end

noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Count

variable {I V : Type} [DecidableEq I] {i : I} {A B C R e : Finset I} {E T : Finset (Finset I)}

def tag (a b c d : Bool) (x : ℝ) := if a=c ∧ b=d then x else 1

def part (K : Fac I V) (E : Finset (Finset I)) (R C : Finset I)
    (a b : Bool) (x : I → V) := mulF K (select R C a b E) x

theorem part_pair (K F : Fac I V) (E T : Finset (Finset I))
    (R C : Finset I) (a b : Bool) (x : I → V) :
    piece K F E T R C a b x = part K E R C a b x * part F T R C a b x := rfl

theorem tag_prod (a b c d : Bool) (x y : ℝ) :
    tag a b c d x * tag a b c d y = tag a b c d (x*y) := by
  unfold tag
  split <;> simp

theorem part_nil (K : Fac I V) (R C : Finset I) (a b : Bool) (x : I → V) :
    part K ∅ R C a b x = 1 := by simp [part,select,mulF]

theorem part_unit (K : Fac I V) (E : Finset (Finset I)) (R C : Finset I)
    (a b c d : Bool) (x : I → V)
    (h : ∀ e ∈ E, hits R e = c ∧ hits C e = d) :
    part K E R C a b x = tag a b c d (mulF K E x) := by
  unfold part tag
  split
  · rename_i hh
    have he : select R C a b E = E := filter_true_of_mem fun e he => by
      exact ⟨(h e he).1.trans hh.1.symm,(h e he).2.trans hh.2.symm⟩
    rw [he]
  · rename_i hh
    have he : select R C a b E = ∅ := by
      ext e
      rw [mem_select]
      simp only [notMem_empty,iff_false]
      rintro ⟨he,h₁,h₂⟩
      exact hh ⟨h₁.symm.trans (h _ he).1,h₂.symm.trans (h _ he).2⟩
    rw [he]
    exact prod_empty

theorem part_union (K : Fac I V) (R C : Finset I)
    (a b : Bool) (x : I → V) (hd : Disjoint E T) :
    part K (E∪T) R C a b x = part K E R C a b x * part K T R C a b x := by
  unfold part select mulF
  rw [filter_union]
  exact prod_union (Disjoint.mono (filter_subset _ _) (filter_subset _ _) hd)

theorem part_batch (K : Fac I V) (h : ∀ e ∈ E, 2 ≤ e.card)
    (hi : i ∉ A∪B) (hd : Disjoint A B) (r t a b : Bool) (x : I → V) :
    part K (batch i E A B r t) (role i A r) B a b x =
      tag a b true false (mulF K (touching i E A) x) *
      (if r && !t then 1 else tag a b r true (mulF K (touching i E B) x)) *
      (if t then tag a b true true (mulF K (crossing i E A B) x) else 1) := by
  have hi' := not_or.mp (show ¬(i ∈ A ∨ i ∈ B) by simpa using hi)
  have h₁ : Disjoint (touching i E A) (if r && !t then ∅ else touching i E B) := by
    split
    · simp
    · exact touching_disj h hi hd
  have h₂ : Disjoint (touching i E A ∪ (if r && !t then ∅ else touching i E B))
      (if t then crossing i E A B else ∅) := by
    refine Disjoint.mono ?_ ?_ (touching_cross_disj (T:=E) hi hd)
    · apply union_subset_union (Subset.refl _)
      split
      · exact empty_subset _
      · exact Subset.refl _
    · split
      · exact Subset.refl _
      · exact empty_subset _
  have hA : ∀ e ∈ touching i E A, hits (role i A r) e = true ∧ hits B e = false := by
    intro e he
    obtain ⟨he,hh,hs⟩ := mem_touching.mp he
    refine ⟨hits_pos.mpr ?_,hits_neg.mpr ?_⟩
    · cases r
      · exact meets_of_touch (h _ he) hs
      · simpa [role] using hh
    · exact Disjoint.mono_left hs (disjoint_insert_left.mpr ⟨hi'.2,hd⟩)
  have hB : ∀ e ∈ touching i E B, hits (role i A r) e = r ∧ hits B e = true := by
    intro e he
    obtain ⟨he,hh,hs⟩ := mem_touching.mp he
    refine ⟨?_,hits_pos.mpr (meets_of_touch (h _ he) hs)⟩
    cases r
    · exact hits_neg.mpr (Disjoint.mono_left hs (disjoint_insert_left.mpr ⟨hi'.1,hd.symm⟩))
    · exact hits_pos.mpr (by simpa [role] using hh)
  have hC : ∀ e ∈ crossing i E A B, hits (role i A r) e = true ∧ hits B e = true := by
    intro e he
    obtain ⟨_,hh,_,ha,hb⟩ := mem_crossing.mp he
    refine ⟨hits_pos.mpr ?_,hits_pos.mpr hb⟩
    cases r
    · exact ha
    · simpa [role] using hh
  unfold batch
  rw [part_union _ _ _ _ _ _ h₂, part_union _ _ _ _ _ _ h₁,part_unit _ _ _ _ _ _ _ _ _ hA]
  congr 1
  · congr 1
    split
    · exact part_nil ..
    · exact part_unit _ _ _ _ _ _ _ _ _ hB
  · split
    · exact part_unit _ _ _ _ _ _ _ _ _ hC
    · exact part_nil ..

theorem piece_batch (K F : Fac I V) (h : SimpleScopes E T)
    (hi : i ∉ A∪B) (hd : Disjoint A B) (r t a b : Bool) (x : I → V) (w : V) :
    piece K F (batch i E A B r t) (batch i T A B r t) (role i A r) B a b (Function.update x i w) =
      tag a b true false (arms K F E T i A x w) *
      (if r && !t then 1 else tag a b r true (arms K F E T i B x w)) *
      (if t then tag a b true true (bridge F T i A B x w) else 1) := by
  have hE : ∀ e ∈ E, 2 ≤ e.card := fun e he => (h.1 e he).ge
  have hT : ∀ f ∈ T, 2 ≤ f.card := fun f hf => by rw [(h.2 f hf).1];decide
  rw [part_pair,part_batch _ hE hi hd,part_batch _ hT hi hd,no_pair_cross h.1 hi hd]
  have hm (K : Fac I V) (x : I → V) : mulF K ∅ x = 1 := prod_empty
  have htag : tag a b true true 1 = 1 := by simp [tag]
  rw [hm,htag]
  simp only [ite_self,mul_one]
  unfold arms vw bridge
  rw [← tag_prod]
  split
  · ring
  · rw [← tag_prod];ring

theorem part_base (K : Fac I V) (h : ∀ e ∈ E, 1 ≤ e.card)
    (hi : i ∉ A∪B) (hd : Disjoint A B) (r a b : Bool) (x : I → V) :
    part K (inside E (A∪B)) (role i A r) B a b x =
      tag a b (!r) false (graph K E A x) *
      tag a b false true (graph K E B x) *
      tag a b (!r) true (mulF K (across E A B) x) := by
  have hi' := not_or.mp (show ¬(i ∈ A ∨ i ∈ B) by simpa using hi)
  have hA : ∀ e ∈ inside E A, hits (role i A r) e = (!r) ∧ hits B e = false := by
    intro e he
    obtain ⟨he,hs⟩ := mem_inside.mp he
    refine ⟨?_,hits_neg.mpr (hd.mono_left hs)⟩
    cases r
    · exact hits_pos.mpr (hits_of_in (h _ he) hs)
    · exact hits_neg.mpr (Disjoint.mono_left hs (show Disjoint A {i} by simpa using hi'.1))
  have hB : ∀ e ∈ inside E B, hits (role i A r) e = false ∧ hits B e = true := by
    intro e he
    obtain ⟨he,hs⟩ := mem_inside.mp he
    refine ⟨hits_neg.mpr ?_,hits_pos.mpr (hits_of_in (h _ he) hs)⟩
    cases r
    · exact hd.symm.mono_left hs
    · exact Disjoint.mono_left hs (show Disjoint B {i} by simpa using hi'.2)
  have hC : ∀ e ∈ across E A B, hits (role i A r) e = (!r) ∧ hits B e = true := by
    intro e he
    obtain ⟨_,hs,ha,hb⟩ := mem_across.mp he
    refine ⟨?_,hits_pos.mpr hb⟩
    cases r
    · exact hits_pos.mpr ha
    · exact hits_neg.mpr (Disjoint.mono_left hs (show Disjoint (A∪B) {i} by simpa using hi))
  obtain ⟨he,h₁,h₂⟩ := inside_union h hd
  rw [he,part_union _ _ _ _ _ _ h₂,part_union _ _ _ _ _ _ h₁,
    part_unit _ _ _ _ _ _ _ _ _ hA,part_unit _ _ _ _ _ _ _ _ _ hB,part_unit _ _ _ _ _ _ _ _ _ hC]
  rfl

end R3.Count

end

/-! From the even moment to a bound in terms of proper subcollections of
the marked factors, as in Hexagon 2612.02598v2, section 2.3. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Count

variable {I V : Type} [Fintype V] {q p : ℕ}

def fragment (π : Prob V) (u : (I → V) → V → ℝ) (v : Fin q → (I → V) → V → ℝ)
    (A : Finset (Fin q)) (x : I → V) :=
  π.avg (fun w => u x w * ∏ j ∈ A, v j x w)

private def omitSets (q : ℕ) : Finset (Finset (Fin q)) := univ.erase ∅

private lemma omitCount (hq : q = 2 ∨ q = 3) : Fintype.card ↥(omitSets q) ≤ 7 := by
  rw [Fintype.card_coe,omitSets,card_erase_of_mem (mem_univ _),card_univ,
    Fintype.card_finset,Fintype.card_fin]
  rcases hq with rfl|rfl <;> decide

variable (π : Prob V) (u : (I → V) → V → ℝ) (v : Fin q → (I → V) → V → ℝ)

private lemma centered_sum (hq : q = 2 ∨ q = 3) (x : I → V) :
    centered π u v x = ∑ J : Finset (Fin q),
      (-1:ℝ)^J.card * (fragment π u v (univ \ J) x - 1) := by
  have hc : ∑ J : Finset (Fin q), (-1:ℝ)^J.card = 0 := by
    have hzero := Finset.prod_sub (fun _ : Fin q => (1:ℝ)) (fun _ => 1) univ
    have hq' : q ≠ 0 := by omega
    simpa [hq'] using hzero.symm
  have he (w : V) :
      (∏ j, (v j x w - 1)) =
        ∑ J : Finset (Fin q), (-1:ℝ)^J.card * ∏ j ∈ univ \ J, v j x w := by
    simpa using Finset.prod_sub (fun j => v j x w) (fun _ => (1:ℝ)) univ
  simp only [mul_sub, mul_one, sum_sub_distrib, hc, sub_zero]
  unfold centered
  simp only [he,mul_sum]
  rw [Prob.avg_sum π univ (fun J w => u x w *
    ((-1:ℝ)^J.card * ∏ j ∈ univ \ J, v j x w))]
  refine sum_congr rfl fun J _ => ?_
  rw [fragment,← Prob.avg_const_mul]
  exact congrArg π.avg (funext fun w => mul_left_comm _ _ _)

private lemma centered_abs (hq : q = 2 ∨ q = 3) (x : I → V) :
    |fragment π u v univ x - 1| ≤ |centered π u v x| +
      ∑ J : omitSets q, |fragment π u v (univ \ J.val) x - 1| := by
  have he := centered_sum π u v hq x
  let f := fun J : Finset (Fin q) => (-1:ℝ)^J.card * (fragment π u v (univ \ J) x - 1)
  rw [← sum_erase_add _ f (mem_univ ∅)] at he
  have hs : f ∅ = fragment π u v univ x - 1 := by simp [f]
  rw [hs] at he
  have hz : fragment π u v univ x - 1 = centered π u v x - ∑ J ∈ omitSets q, f J := by
    unfold omitSets
    linarith
  conv_lhs => rw [hz]
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  rw [Finset.sum_coe_sort (omitSets q) (fun J => |fragment π u v (univ \ J) x - 1|)]
  simpa [f,abs_mul] using Finset.abs_sum_le_sum_abs f (omitSets q)

private lemma smoothed_lower (hq : q = 2 ∨ q = 3) (l : Fin q) (x : I → V) :
    1 - (∑ J : omitSets q, |fragment π u v (univ \ J.val) x - 1|) ≤ smoothed π u v l x := by
  let H := fun J : omitSets q => |fragment π u v (univ \ J.val) x - 1|
  have lower (J : Finset (Fin q)) (hJ : J ≠ ∅) :
      1 - (∑ j, H j) ≤ fragment π u v (univ \ J) x := by
    let j : omitSets q := ⟨J,mem_erase.mpr ⟨hJ,mem_univ J⟩⟩
    have hs : H j ≤ ∑ k, H k := single_le_sum (f:=H) (fun _ _ => abs_nonneg _) (mem_univ j)
    change |fragment π u v (univ \ J) x - 1| ≤ _ at hs
    linarith [(abs_le.mp hs).1]
  have h₀ := lower univ (by
    intro he
    have hm := mem_univ l
    rw [he] at hm
    exact notMem_empty _ hm)
  have h₁ := lower (univ.erase l) (by
    intro he
    have ht : (univ.erase l).card = 0 := by rw [he,card_empty]
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at ht
    omega)
  have her : univ \ (univ.erase l) = ({l} : Finset (Fin q)) := by ext i; simp
  rw [her] at h₁
  rw [Finset.sdiff_self] at h₀
  have hm : smoothed π u v l x = (fragment π u v {l} x + fragment π u v ∅ x)/2 := by
    simp only [smoothed,fragment,Prob.avg,prod_singleton,prod_empty,← sum_add_distrib,sum_div]
    exact sum_congr rfl fun _ _ => by ring
  rw [hm]
  change 1 - (∑ j, H j) ≤ _
  linarith

theorem moment_step [Fintype I] [DecidableEq I]
    {π : Prob V} {u : (I → V) → V → ℝ} {v : Fin q → (I → V) → V → ℝ}
    {μ : (I → V) → ℝ} {η : ℝ} (hr : Ready p) (hq : q = 2 ∨ q = 3)
    (hn : ∀ x, 0 ≤ μ x) (ht : ∑ x, μ x ≤ 2) (he : tiny p ≤ η)
    (hm : Moment π μ u v (level p) (tiny p))
    (hsub : ∀ J, J ≠ univ → (∑ x, μ x * clipped (fragment π u v J x)) ≤ η) :
    (∑ x, μ x * clipped (fragment π u v univ x)) ≤ 10^9 * η := by
  refine R3.scalar_tail μ q (level p) (tiny p) η (fragment π u v univ) (centered π u v)
    (fun J : omitSets q => fragment π u v (univ \ J.val)) (smoothed π u v)
    hn ht hq (omitCount hq) hr.pos hr.small he hr.large hr.even hr.tail
    (centered_abs π u v hq) (smoothed_lower π u v hq) ?_ hm
  intro J
  apply hsub
  intro h
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr (mem_erase.mp J.property).1
  exact (mem_sdiff.mp (show i ∈ univ \ J.val by rw [h];exact mem_univ i)).2 hi

end R3.Count

end

noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Count
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
  {ν : I → Prob V} {K F : Fac I V} {E T : Finset (Finset I)} {i : I} {A S : Finset I} {p : ℕ}

/-! Leaf projections in the finite star argument of Hexagon 2612.02598v2,
§2.3. Missing edges are allowed, and only the active triples are tested. -/

section
omit [Nonempty V]

omit [Fintype I] [DecidableEq I] in
private theorem all_inside {E : Finset (Finset I)} {A : Finset I}
    (h : ∀ a ∈ E, a ⊆ A) : inside E A = E := by
  ext e
  rw [mem_inside]
  exact ⟨And.left,fun he => ⟨he,h _ he⟩⟩

theorem Valid.view_self {P : Budget} (h : Valid P ν K F S E T) :
    view K F E T S = vw K F E T := by
  rw [view,all_inside (A:=S) (E:=E) (fun _ he => (mem_powersetCard.mp (h.edges he)).1),
    all_inside (A:=S) (E:=T) (fun _ ht => (mem_powersetCard.mp (h.faces ht)).1)]

theorem Valid.view_nn {P : Budget} (h : Valid P ν K F S E T) (A : Finset I) (x : I → V) :
    0 ≤ view K F E T A x :=
  mul_nonneg (prod_nonneg fun _ he => ((h.capK _ (mem_inside.mp he).1).2 x).1)
    (prod_nonneg fun _ he => ((h.capF _ (mem_inside.mp he).1).2 x).1)

theorem Valid.view_dep {P : Budget} (h : Valid P ν K F S E T) (A : Finset I) :
    Depends A (view K F E T A) := by
  intro x y hxy
  exact congrArg₂ (·*·)
    (prod_congr rfl fun e he => (h.capK e (mem_inside.mp he).1).1 _ _
      fun j hj => hxy j ((mem_inside.mp he).2 hj))
    (prod_congr rfl fun e he => (h.capF e (mem_inside.mp he).1).1 _ _
      fun j hj => hxy j ((mem_inside.mp he).2 hj))

theorem Valid.star_dep {P : Budget} (h : Valid P ν K F S E T) (i : I) (A : Finset I) :
    Depends A (star ν K F E T i A) := by
  intro x y hxy
  have hu (v : V) : ∀ j ∈ insert i A, Function.update x i v j = Function.update y i v j := by
    intro j hj
    by_cases he : j = i
    · subst j
      simp
    rw [Function.update_of_ne he, Function.update_of_ne he]
    exact hxy j ((mem_insert.mp hj).resolve_left he)
  apply congrArg (ν i).avg
  funext v
  unfold arms vw mulF
  exact congrArg₂ (·*·)
    (prod_congr rfl fun e he => (h.capK e (mem_touching.mp he).1).1 _ _
      fun j hj => hu v j ((mem_touching.mp he).2.2 hj))
    (prod_congr rfl fun e he => (h.capF e (mem_touching.mp he).1).1 _ _
      fun j hj => hu v j ((mem_touching.mp he).2.2 hj))

private theorem view_empty {P : Budget} (h : Valid P ν K F S E T) (x : I → V) :
    view K F E T ∅ x = 1 := by
  have h1 : inside E ∅ = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e he
    have he' := h.scope.1 _ (mem_inside.mp he).1
    rw [subset_empty.mp (mem_inside.mp he).2,card_empty] at he'
    contradiction
  have h2 : inside T ∅ = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e he
    have he' := (h.scope.2 _ (mem_inside.mp he).1).1
    rw [subset_empty.mp (mem_inside.mp he).2,card_empty] at he'
    contradiction
  simp [view,vw,mulF,h1,h2]

omit [Fintype I] [Fintype V] [DecidableEq I] in
private theorem nested_inside (ha : A ⊆ S) (E : Finset (Finset I)) :
    inside (inside E S) A = inside E A := by
  ext e
  simp only [mem_inside]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans ha⟩,h.2⟩⟩

end

theorem project_le (hr : Ready p) (hS : S.card ≤ scN p 4)
    (h : Valid (budget p) ν K F S E T) (ha : A ⊆ S)
    {N : (I → V) → ℝ} (hd : Depends A N) (hm : Mask N) :
    (Prob.pi ν).avg (fun x => vw K F E T x * N x) ≤
      (1+tiny p/20) * (Prob.pi ν).avg (fun x => view K F E T A x * N x) + tiny p/20 := by
  have h2 : E.card ≤ S.card^2 :=
    (card_le_card h.edges).trans (by rw [pairs,card_powersetCard]; exact Nat.choose_le_pow _ _)
  have h3 : T.card ≤ S.card^3 :=
    (card_le_card h.faces).trans (by rw [triples,card_powersetCard]; exact Nat.choose_le_pow _ _)
  have h2' : (E.card:ℝ) ≤ (S.card:ℝ)^2 := by exact_mod_cast h2
  have h3' : (T.card:ℝ) ≤ (S.card:ℝ)^3 := by exact_mod_cast h3
  have hx := mul_le_mul_of_nonneg_right h3' hr.strong.dnn
  have hy := mul_le_mul_of_nonneg_right h2' hr.strong.lnn
  have hp := hr.pos
  have hU (C : Finset (Finset I)) (e : Finset I) (he : e ∈ C \ inside C A) :
      ¬e ⊆ A := fun hs => (mem_sdiff.mp he).2 (mem_inside.mpr ⟨(mem_sdiff.mp he).1,hs⟩)
  have hR (e : Finset I) (he : e ∈ E) : ¬e ⊆ ∅ := by
    intro h0
    have h1 := h.scope.1 _ he
    rw [subset_empty.mp h0,card_empty] at h1
    contradiction
  have hz := product_delete_exp ν K F E T (inside E A) (inside T A)
    (1+(budget p).δ) (budget p).L (budget p).D (budget p).B (budget p).H (200/tiny p)
    (200/tiny p) ∅ A (fun _ => 1) N (fun _ he => (mem_inside.mp he).1) (fun _ he => (mem_inside.mp he).1)
    h.scope (h.restrict ha).scope h.capK h.capF hr.strong.lam1 hr.strong.lam10
    hr.strong.lnn hr.strong.dnn h.ku (fun f hf => h.fu f (mem_sdiff.mp hf).1)
    (fun _ _ _ => rfl) (fun _ => ⟨zero_le_one,le_rfl⟩) hd hm hR (hU _) (hU _)
    (by positivity)
    (by linarith only [hx,h2',h3',hr.middle _ hS])
    (by linarith only [hx,hy,h2',h3',hr.sharp _ hS])
  simp only [mul_one,Prob.avg_one] at hz
  have hmult := (pow_le_pow_right₀ hr.strong.lam1
    (Nat.add_le_add ((card_le_card (sdiff_subset (s := E) (t := inside E A))).trans h2)
      ((card_le_card (sdiff_subset (s := T) (t := inside T A))).trans h3))).trans
    (hr.multiplier _ hS)
  have hmass : 0 ≤ (Prob.pi ν).avg (fun x => view K F E T A x * N x) :=
    (Prob.pi ν).avg_nonneg fun x => mul_nonneg (h.view_nn _ _) (hm x).1
  apply hz.trans
  rw [add_assoc,← two_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hmult hmass) hr.error

theorem vw_bound (hr : Ready p) (hS : S.card ≤ scN p 4)
    (h : Valid (budget p) ν K F S E T) :
    (Prob.pi ν).avg (vw K F E T) ≤ 1 + tiny p/10 := by
  have h0 := project_le hr hS h (empty_subset S) (N:=fun _ => 1)
    (fun _ _ _ => rfl) (fun _ => ⟨zero_le_one,le_rfl⟩)
  simp only [mul_one,view_empty h,Prob.avg_one] at h0
  linarith only [h0]

theorem mass_two (hr : Ready p) (hS : S.card ≤ scN p 4)
    (h : Valid (budget p) ν K F S E T) :
    (Prob.pi ν).avg (view K F E T S) ≤ 2 := by
  rw [h.view_self]
  linarith only [vw_bound hr hS h,hr.small]

theorem mass_two_full (hr : Ready p) (hi : i ∉ S) (hS : (insert i S).card ≤ scN p 4)
    (h : Valid (budget p) ν K F (insert i S) E T) :
    (Prob.pi ν).avg (view K F E T S) ≤ 2 := by
  rw [card_insert_of_notMem hi] at hS
  have h0 : S.card ≤ scN p 4 := by omega
  have hh : (Prob.pi ν).avg (view K F E T S) ≤ 1+tiny p/10 :=
    vw_bound hr h0 (h.restrict (subset_insert _ _))
  linarith only [hh,hr.small]

theorem err_project (hr : Ready p) (hi : i ∉ S) (hS : (insert i S).card ≤ scN p 4)
    (h : Valid (budget p) ν K F (insert i S) E T) (ha : A ⊆ S) :
    (Prob.pi ν).avg (fun x => view K F E T S x * clipped (star ν K F E T i A x)) ≤
      2 * err ν K F E T i A + tiny p := by
  rw [card_insert_of_notMem hi] at hS
  have h0 : S.card ≤ scN p 4 := by omega
  let N := fun x => clipped (star ν K F E T i A x)
  have hN : Mask N := fun _ => ⟨le_min zero_le_one (abs_nonneg _),min_le_left ..⟩
  have hd : Depends A N := fun _ _ hh => congrArg clipped (h.star_dep i A _ _ hh)
  have ht := project_le hr h0 (h.restrict (subset_insert _ _)) ha hd hN
  have hnest : view K F (inside E S) (inside T S) A = view K F E T A := by
    rw [view, nested_inside ha, nested_inside ha, view]
  rw [hnest] at ht
  have hmass : 0 ≤ err ν K F E T i A :=
    (Prob.pi ν).avg_nonneg fun x => mul_nonneg (h.view_nn _ _) (hN x).1
  exact ht.trans (add_le_add
    (mul_le_mul_of_nonneg_right (by linarith only [hr.small]) hmass)
    (by linarith only [hr.pos]))

section
omit [Nonempty V]

private theorem leaf_update (π : I → Prob V) (i : I) (f : (I → V) → ℝ) :
    (Prob.pi π).avg f = (Prob.pi π).avg
      (fun x => (π i).avg (fun v => f (Function.update x i v))) := by
  rw [← Prob.avg_pi_splice π {i} f,Prob.avg_comm]
  apply congrArg (Prob.pi π).avg
  funext x
  rw [← Prob.avg_pi_apply π i]
  apply congrArg (Prob.pi π).avg
  funext y
  apply congrArg f
  funext j
  by_cases hj : j = i
  · subst j
    simp [splice]
  simp [splice,hj]

omit [Fintype I] [Fintype V] in
private theorem split_mulF (K : Fac I V) (x : I → V) (hi : i ∉ S)
    (h : ∀ e ∈ E, e ⊆ insert i S) :
    mulF K E x = mulF K (inside E S) x * mulF K (touching i E S) x := by
  have hu : inside E S ∪ touching i E S = E := by
    ext e
    rw [mem_union,mem_inside,mem_touching]
    refine ⟨fun ho => ho.elim And.left And.left,fun he => ?_⟩
    by_cases hr : i ∈ e
    · exact Or.inr ⟨he,hr,h _ he⟩
    exact Or.inl ⟨he,fun j hj => (mem_insert.mp (h _ he hj)).resolve_left
      (fun hji => hr (hji ▸ hj))⟩
  have hd : Disjoint (inside E S) (touching i E S) :=
    disjoint_left.mpr fun _ he ht => hi ((mem_inside.mp he).2 (mem_touching.mp ht).2.1)
  unfold mulF
  rw [← prod_union hd,hu]

theorem avg_star_mask {P : Budget} (hi : i ∉ S)
    (h : Valid P ν K F (insert i S) E T) {N : (I → V) → ℝ} (hd : Depends S N) :
    (Prob.pi ν).avg (fun x => vw K F E T x * N x) =
    (Prob.pi ν).avg (fun x => view K F E T S x * star ν K F E T i S x * N x) := by
  have hv (x : I → V) :
      vw K F E T x = view K F E T S x * vw K F (touching i E S) (touching i T S) x := by
    unfold view vw
    rw [split_mulF (E:=E) K x hi (fun _ he => (mem_powersetCard.mp (h.edges he)).1),
      split_mulF (E:=T) F x hi (fun _ he => (mem_powersetCard.mp (h.faces he)).1)]
    ring
  rw [leaf_update ν i]
  apply congrArg (Prob.pi ν).avg
  funext x
  rw [star,← Prob.avg_const_mul,← Prob.avg_mul]
  apply congrArg (ν i).avg
  funext v
  have hu : ∀ j ∈ S, Function.update x i v j = x j :=
    fun j hj => Function.update_of_ne (fun he : j = i => hi (he ▸ hj)) _ _
  rw [hv,h.view_dep S _ _ hu,hd _ _ hu]
  rfl

theorem avg_star {P : Budget} (hi : i ∉ S)
    (h : Valid P ν K F (insert i S) E T) :
    (Prob.pi ν).avg (vw K F E T) =
    (Prob.pi ν).avg (fun x => view K F E T S x * star ν K F E T i S x) := by
  simpa only [mul_one] using avg_star_mask hi h (N:=fun _ => 1) (fun _ _ _ => rfl)
end

omit [Nonempty V] in
private theorem lower_small (hr : Ready p)
    (h : Valid (budget p) ν K F S E T)
    (hs : S.card ≤ 2 ∨ S ∈ T) :
    1 - (budget p).δ ≤ (Prob.pi ν).avg (vw K F E T) := by
  rcases hs with h₂ | hf
  · have ht : T = ∅ := by
      apply eq_empty_of_forall_notMem
      intro f hf
      have h₁ := (mem_powersetCard.mp (h.faces hf)).2
      have h₃ := card_le_card (mem_powersetCard.mp (h.faces hf)).1
      omega
    by_cases he : S ∈ E
    · have he' : E = {S} := by
        ext e
        rw [mem_singleton]
        refine ⟨fun hx => ?_,by rintro rfl; exact he⟩
        obtain ⟨he₁,he₂⟩ := mem_powersetCard.mp (h.edges hx)
        exact eq_of_subset_of_card_le he₁ (by omega)
      rw [he',ht]
      unfold vw
      simpa only [mulF,prod_empty,prod_singleton,mul_one] using h.pair S he
    have he' : E = ∅ := by
      apply eq_empty_of_forall_notMem
      intro e hx
      obtain ⟨he₁,he₂⟩ := mem_powersetCard.mp (h.edges hx)
      have : e = S := eq_of_subset_of_card_le he₁ (by omega)
      exact he (this ▸ hx)
    rw [he',ht]
    unfold vw
    simp only [mulF,prod_empty,mul_one,Prob.avg_one]
    linarith only [hr.strong.d0]
  have ht : T = {S} := by
    ext f
    rw [mem_singleton]
    refine ⟨fun hx => ?_,by rintro rfl; exact hf⟩
    obtain ⟨hf₁,hf₂⟩ := mem_powersetCard.mp (h.faces hx)
    exact eq_of_subset_of_card_le hf₁ (by rw [hf₂,(h.scope.2 S hf).1])
  have he : E = pairs S := Subset.antisymm h.edges (h.scope.2 S hf).2
  rw [he,ht]
  unfold vw
  simpa only [kg,mulF,prod_singleton] using h.face S hf

theorem err_small (hr : Ready p) (hi : i ∉ S) (hS : (insert i S).card ≤ scN p 4)
    (h : Valid (budget p) ν K F (insert i S) E T)
    (hs : S.card ≤ 1 ∨ (S.card = 2 ∧ insert i S ∈ T)) :
    err ν K F E T i S ≤ 2 * tiny p := by
  let M := Prob.pi ν
  let Z := star ν K F E T i S
  let G := view K F E T S
  let N := fun x => if 1 ≤ Z x then (1:ℝ) else 0
  have hd : Depends S N := by
    intro x y hxy
    have : Z x = Z y := h.star_dep i S x y hxy
    simp only [N,this]
  have hm : Mask N := by
    intro x
    unfold N
    split <;> simp
  have hproj := project_le hr hS h (subset_insert _ _) hd hm
  rw [avg_star_mask hi h hd] at hproj
  have hsmall := lower_small hr h (hs.imp (fun h₁ => by rw [card_insert_of_notMem hi]; omega)
    And.right)
  rw [avg_star hi h] at hsmall
  have h0 : S.card ≤ scN p 4 := (card_le_card (subset_insert i S)).trans hS
  have h2 : M.avg G ≤ 1+tiny p/10 := vw_bound hr h0 (h.restrict (subset_insert _ _))
  have h3 : M.avg (fun x => G x * N x) ≤ 2 := by
    apply le_trans _ (mass_two_full hr hi hS h)
    exact M.avg_mono fun x => mul_le_of_le_one_right (h.view_nn S x) (hm x).2
  have h4 : err ν K F E T i S ≤ M.avg (fun x =>
      2*(G x * Z x * N x - G x * N x) + (G x - G x * Z x)) := by
    apply M.avg_mono
    intro x
    change G x * min 1 |Z x - 1| ≤ _
    apply le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (h.view_nn _ _))
    by_cases hx : 1 ≤ Z x
    · rw [abs_of_nonneg (sub_nonneg.mpr hx)]
      simp [N,hx]
      exact le_of_eq (by ring)
    rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hx))]
    simp [N,hx]
    exact le_of_eq (by ring)
  rw [Prob.avg_add,Prob.avg_const_mul,Prob.avg_sub,Prob.avg_sub] at h4
  have h5 := mul_le_mul_of_nonneg_left h3 hr.pos.le
  change M.avg (fun x => G x * Z x * N x) ≤
    (1+tiny p/20) * M.avg (fun x => G x * N x) + tiny p/20 at hproj
  change 1 - (budget p).δ ≤ M.avg (fun x => G x * Z x) at hsmall
  linarith only [hproj,hsmall,h2,h4,h5,hr.delta,hr.pos]

end R3.Count

end
