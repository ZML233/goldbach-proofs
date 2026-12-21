import Conjectures.Oeis.Sun24ExceptionalSet11Part16.ConeBase

/-!
# Completion, triangular congruence counts and dilation

Complete at squarefree moduli by the Chinese remainder theorem. Count
exceptional coordinates in order. The short box estimate follows by
dilating nonzero solutions and charging repeated images to divisors.

Proof by allezgavin with Codex (GPT-6.2-Sol).
-/

section BXCRTPart

-- CRT decomposition of the cone Fourier sum, using Mathlib's standard additive character.
noncomputable section
open Finset
open scoped Classical Real
namespace S24Cone

def bxRed {m n : ℕ} (hm : m ∣ n) (x : Vec (ZMod n)) : Vec (ZMod m) :=
  fun i => ZMod.castHom hm (ZMod m) (x i)

lemma bxRed_cast {m n : ℕ} (hm : m ∣ n) (x : Vec ℤ) :
    bxRed hm (fun i => (x i : ZMod n)) = fun i => (x i : ZMod m) := by
  funext i
  simp [bxRed]

lemma bxRed_trans {l m n : ℕ} [NeZero n] (hl : l ∣ m) (hm : m ∣ n) (x : Vec (ZMod n)) :
    bxRed hl (bxRed hm x) = bxRed (hl.trans hm) x := by
  funext i
  change ZMod.castHom hl _ (ZMod.castHom hm _ (x i)) = ZMod.castHom (hl.trans hm) _ (x i)
  rw [← ZMod.natCast_zmod_val (x i)]
  simp only [map_natCast]

private def bxJoin (m n : ℕ) (a : ZMod m) (b : ZMod n) : ZMod (m*n) :=
  (n:ZMod (m*n))*a.val + (m:ZMod (m*n))*b.val

private lemma bxJoin_left {m n : ℕ} [NeZero m] (a : ZMod m) (b : ZMod n) :
    ZMod.castHom (dvd_mul_right m n) (ZMod m) (bxJoin m n a b) = (n:ZMod m)*a := by
  simp only [bxJoin, map_add, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]

private lemma bxJoin_right {m n : ℕ} [NeZero n] (a : ZMod m) (b : ZMod n) :
    ZMod.castHom (dvd_mul_left n m) (ZMod n) (bxJoin m n a b) = (m:ZMod n)*b := by
  simp only [bxJoin, map_add, map_mul, map_natCast, ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val]

private def bxJoinEquiv (m n : ℕ) [NeZero m] [NeZero n] [NeZero (m*n)] (hc : m.Coprime n) :
    (ZMod m × ZMod n) ≃ ZMod (m*n) :=
  Equiv.ofBijective (fun ab => bxJoin m n ab.1 ab.2) (by
    apply (Fintype.bijective_iff_injective_and_card _).2
    refine ⟨?_, by simp⟩
    intro a b hab
    apply Prod.ext
    · have h := congrArg (ZMod.castHom (dvd_mul_right m n) (ZMod m)) hab
      rw [bxJoin_left, bxJoin_left] at h
      exact (ZMod.unitOfCoprime n hc.symm).isUnit.mul_right_injective h
    · have h := congrArg (ZMod.castHom (dvd_mul_left n m) (ZMod n)) hab
      rw [bxJoin_right, bxJoin_right] at h
      exact (ZMod.unitOfCoprime m hc).isUnit.mul_right_injective h)

private def bxJoinVec {m n : ℕ} (a : Vec (ZMod m)) (b : Vec (ZMod n)) : Vec (ZMod (m*n)) :=
  fun i => bxJoin m n (a i) (b i)

private def bxJoinVecEquiv (m n : ℕ) [NeZero m] [NeZero n] [NeZero (m*n)] (hc : m.Coprime n) :
    Vec (ZMod m) × Vec (ZMod n) ≃ Vec (ZMod (m*n)) :=
  { toFun := fun ab => bxJoinVec ab.1 ab.2
    invFun := fun x => (fun i => ((bxJoinEquiv m n hc).symm (x i)).1,
      fun i => ((bxJoinEquiv m n hc).symm (x i)).2)
    left_inv := by
      intro ab
      apply Prod.ext <;> funext i
      · exact congrArg Prod.fst ((bxJoinEquiv m n hc).symm_apply_apply (ab.1 i, ab.2 i))
      · exact congrArg Prod.snd ((bxJoinEquiv m n hc).symm_apply_apply (ab.1 i, ab.2 i))
    right_inv := by
      intro x
      funext i
      exact (bxJoinEquiv m n hc).apply_symm_apply (x i) }

lemma bxHit_scale {R : Type 0} [CommRing R] (u : R) (hu : IsUnit u) (x : Vec R) :
    hit (fun i => u*x i) ↔ hit x := by
  have hform (a b : R) : form (u*a) (u*b) = u^4*form a b := by unfold form; ring
  unfold hit
  simp only [hform]
  constructor
  · intro h
    exact (hu.pow 4).mul_right_injective h
  · intro he; rw [he]

lemma bxHit_map {R S : Type 0} [CommRing R] [CommRing S] (f : R →+* S) (x : Vec R) :
    hit (fun i => f (x i)) ↔ f (form (x 0) (x 1)) = f (form (x 2) (x 3)) := by
  simp [hit, form, map_ofNat]

private lemma bxJoin_hit {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m*n)] (hc : m.Coprime n)
    (a : Vec (ZMod m)) (b : Vec (ZMod n)) :
    hit (bxJoinVec a b) ↔ hit a ∧ hit b := by
  let f := ZMod.chineseRemainder hc
  have hf (z : ZMod (m*n)) : f z =
      (ZMod.castHom (dvd_mul_right m n) (ZMod m) z, ZMod.castHom (dvd_mul_left n m) (ZMod n) z) := by
    change ZMod.castHom (show m.lcm n ∣ m*n by simp [Nat.lcm_dvd_iff]) (ZMod m × ZMod n) z = _
    simp only [ZMod.castHom_apply]
    exact Prod.ext (Prod.fst_zmod_cast z) (Prod.snd_zmod_cast z)
  have hf1 (z : ZMod (m*n)) : (f z).1 = ZMod.castHom (dvd_mul_right m n) (ZMod m) z := congrArg Prod.fst (hf z)
  have hf2 (z : ZMod (m*n)) : (f z).2 = ZMod.castHom (dvd_mul_left n m) (ZMod n) z := congrArg Prod.snd (hf z)
  have h1 : (fun i => ZMod.castHom (dvd_mul_right m n) (ZMod m) (bxJoinVec a b i)) = fun i => (n:ZMod m)*a i := by
    funext i; exact bxJoin_left (a i) (b i)
  have h2 : (fun i => ZMod.castHom (dvd_mul_left n m) (ZMod n) (bxJoinVec a b i)) = fun i => (m:ZMod n)*b i := by
    funext i; exact bxJoin_right (a i) (b i)
  calc
    hit (bxJoinVec a b) ↔ f (form (bxJoinVec a b 0) (bxJoinVec a b 1)) =
        f (form (bxJoinVec a b 2) (bxJoinVec a b 3)) := f.injective.eq_iff.symm
    _ ↔ hit (fun i => ZMod.castHom (dvd_mul_right m n) (ZMod m) (bxJoinVec a b i)) ∧
        hit (fun i => ZMod.castHom (dvd_mul_left n m) (ZMod n) (bxJoinVec a b i)) := by
      rw [Prod.ext_iff, hf1, hf1, hf2, hf2, bxHit_map, bxHit_map]
    _ ↔ _ := by
      rw [h1,h2, bxHit_scale (n:ZMod m) ((ZMod.isUnit_iff_coprime n m).2 hc.symm),
        bxHit_scale (m:ZMod n) ((ZMod.isUnit_iff_coprime m n).2 hc)]

private lemma bxCharNat (n k : ℕ) [NeZero n] :
    ZMod.stdAddChar (k : ZMod n) = Complex.exp (2*(π:ℂ)*Complex.I*k/n) := by
  rw [← Int.cast_natCast, ZMod.stdAddChar_coe]
  push_cast
  rfl

private lemma bxJoin_char {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m*n)]
    (h : Vec (ZMod (m*n))) (a : Vec (ZMod m)) (b : Vec (ZMod n)) :
    ZMod.stdAddChar (∑ i, h i * bxJoinVec a b i) =
      ZMod.stdAddChar (∑ i, bxRed (dvd_mul_right m n) h i * a i) *
      ZMod.stdAddChar (∑ i, bxRed (dvd_mul_left n m) h i * b i) := by
  let A : ℕ := ∑ i, (h i).val*(a i).val
  let B : ℕ := ∑ i, (h i).val*(b i).val
  have hmain : (∑ i, h i * bxJoinVec a b i) = (n*A+m*B : ℕ) := by
    unfold A B
    push_cast
    simp only [bxJoinVec, bxJoin, mul_add, sum_add_distrib, mul_sum]
    congr 1 <;> apply sum_congr rfl <;> intro i hi <;> rw [ZMod.natCast_zmod_val] <;> ring
  have ha : (∑ i, bxRed (dvd_mul_right m n) h i * a i) = (A : ZMod m) := by
    unfold A
    push_cast
    apply sum_congr rfl
    intro i hi
    rw [ZMod.natCast_zmod_val]
    congr 1
    rw [← ZMod.natCast_zmod_val (h i)]
    simp [bxRed]
  have hb : (∑ i, bxRed (dvd_mul_left n m) h i * b i) = (B : ZMod n) := by
    unfold B
    push_cast
    apply sum_congr rfl
    intro i hi
    rw [ZMod.natCast_zmod_val]
    congr 1
    rw [← ZMod.natCast_zmod_val (h i)]
    simp [bxRed]
  rw [hmain, ha, hb, bxCharNat, bxCharNat, bxCharNat, ← Complex.exp_add]
  push_cast
  congr 1
  have hm : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hn : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp

theorem bxKernel_mul {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m*n)] (hc : m.Coprime n)
    (h : Vec (ZMod (m*n))) :
    kernel (m*n) h = kernel m (bxRed (dvd_mul_right m n) h) * kernel n (bxRed (dvd_mul_left n m) h) := by
  unfold kernel
  rw [← (bxJoinVecEquiv m n hc).sum_comp, Fintype.sum_prod_type, sum_mul]
  apply sum_congr rfl
  intro a ha
  rw [mul_sum]
  apply sum_congr rfl
  intro b hb
  change (if hit (bxJoinVec a b) then ZMod.stdAddChar (∑ i, h i * bxJoinVec a b i) else 0) = _
  rw [bxJoin_hit hc, bxJoin_char]
  by_cases hA : hit a <;> by_cases hB : hit b <;> simp [hA,hB]

end S24Cone
end

end BXCRTPart

section BXProductPart

noncomputable section
open Finset
open scoped Classical Real
namespace S24Cone

def bxPrimeKernel (r : ℕ) (h : Vec (ZMod r)) (p : ℕ) : ℂ :=
  if hp : p.Prime ∧ p ∣ r then
    letI : NeZero p := ⟨hp.1.ne_zero⟩
    kernel p (bxRed hp.2 h)
  else 1

lemma bxPrimeKernel_eq {r p : ℕ} (h : Vec (ZMod r)) (hp : p.Prime) (hd : p ∣ r) :
    bxPrimeKernel r h p = @kernel p ⟨hp.ne_zero⟩ (bxRed hd h) := by
  simp only [bxPrimeKernel, dite_eq_left (show p.Prime ∧ p ∣ r from ⟨hp,hd⟩)]

lemma bxRed_self (p : ℕ) [NeZero p] (h : Vec (ZMod p)) : bxRed (dvd_refl p) h = h := by
  funext i
  change ZMod.castHom (dvd_refl p) (ZMod p) (h i) = _
  rw [← ZMod.natCast_zmod_val (h i)]
  simp only [map_natCast]

lemma bxPrimeKernel_reduce {m n p : ℕ} [NeZero n] (hd : m ∣ n) (hp : p.Prime) (hpM : p ∣ m)
    (h : Vec (ZMod n)) : bxPrimeKernel m (bxRed hd h) p = bxPrimeKernel n h p := by
  rw [bxPrimeKernel_eq _ hp hpM, bxPrimeKernel_eq _ hp (hpM.trans hd), bxRed_trans]

private lemma bxKernel_prime (p : ℕ) (hp : p.Prime) : ∀ (hr : Squarefree p) (h : Vec (ZMod p)),
    @kernel p ⟨hr.ne_zero⟩ h = ∏ q ∈ p.primeFactors, bxPrimeKernel p h q := by
  intro hr h
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [hp.primeFactors, prod_singleton, bxPrimeKernel_eq h hp (dvd_refl p), bxRed_self]

theorem bxKernel_product (r : ℕ) (hr : Squarefree r) (h : Vec (ZMod r)) :
    @kernel r ⟨hr.ne_zero⟩ h = ∏ p ∈ r.primeFactors, bxPrimeKernel r h p := by
  revert hr h
  induction r using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro hr
    have hk1 := ((Nat.squarefree_pow_iff hp.ne_one hk.ne').mp hr).2
    subst k
    revert hr
    rw [pow_one]
    exact bxKernel_prime p hp
  | zero => intro hr; exact False.elim (hr.ne_zero rfl)
  | one =>
    intro hr h
    have he : ∀ x : Vec (ZMod 1), x = 0 := fun x => Subsingleton.elim _ _
    simp [kernel, he,hit,form, Nat.primeFactors_one]
  | coprime m n hm hn hc ihm ihn =>
    intro hr h
    have : NeZero m := ⟨by omega⟩
    have : NeZero n := ⟨by omega⟩
    have : NeZero (m*n) := ⟨hr.ne_zero⟩
    have hmS : Squarefree m := hr.of_mul_left
    have hnS : Squarefree n := hr.of_mul_right
    rw [bxKernel_mul hc, ihm hmS, ihn hnS, hc.primeFactors_mul, prod_union hc.disjoint_primeFactors]
    congr 1
    · apply prod_congr rfl
      intro p hp
      exact bxPrimeKernel_reduce (dvd_mul_right m n) (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp) h
    · apply prod_congr rfl
      intro p hp
      exact bxPrimeKernel_reduce (dvd_mul_left n m) (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp) h

end S24Cone
end

end BXProductPart

section BXCountPart

-- Finite interval and coordinate counting for successive sparse residue constraints.
noncomputable section
open Finset
open scoped Classical Real
namespace S24Cone

def bxBox (Q : ℕ) : Finset (Vec ℤ) := Fintype.piFinset (fun _ => Icc (-(Q:ℤ)) (Q:ℤ))

lemma bxBox_mem {Q : ℕ} {x : Vec ℤ} : x ∈ bxBox Q ↔ ∀ i, -(Q:ℤ) ≤ x i ∧ x i ≤ Q := by
  simp [bxBox, Fintype.mem_piFinset]

lemma bxResidueCount (s : Finset ℤ) (Q m : ℕ) (_hm : 0 < m)
    (hbox : ∀ z ∈ s, -(Q:ℤ) ≤ z ∧ z ≤ Q)
    (hres : ∀ a ∈ s, ∀ b ∈ s, (a : ZMod m) = (b : ZMod m)) :
    (s.card:ℝ) ≤ 1 + 2*(Q:ℝ)/m := by
  let f (z : ℤ) : ℕ := (z+Q).toNat
  have hf (z : ℤ) (hz : z ∈ s) : (f z : ℤ) = z+Q := Int.toNat_of_nonneg (by linarith [(hbox z hz).1])
  have hf2 (z : ℤ) (hz : z ∈ s) : f z ≤ 2*Q := by
    exact_mod_cast (show (f z:ℤ) ≤ (2*Q:ℕ) by rw [hf z hz]; push_cast; linarith [(hbox z hz).2])
  have hc : s.card ≤ (range (2*Q/m+1)).card := by
    apply card_le_card_of_injOn (fun z => f z / m)
    · intro z hz
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hf2 z hz)))
    · intro a ha b hb hab
      have hr : ((f a:ℕ):ZMod m) = ((f b:ℕ):ZMod m) := by
        have h1 := congrArg (fun z : ℤ => (z : ZMod m)) (hf a ha)
        have h2 := congrArg (fun z : ℤ => (z : ZMod m)) (hf b hb)
        push_cast at h1 h2
        rw [h1,h2,hres a ha b hb]
      have hmod : f a % m = f b % m := (ZMod.natCast_eq_natCast_iff _ _ _).mp hr
      have hfa : f a = f b := by
        linarith only [Nat.mod_add_div (f a) m, Nat.mod_add_div (f b) m, hmod, congrArg (fun k : ℕ => m*k) hab]
      have hfi := congrArg (fun k : ℕ => (k:ℤ)) hfa
      rw [hf a ha, hf b hb] at hfi
      exact add_right_cancel hfi
  rw [card_range] at hc
  calc
    _ ≤ ((2*Q/m+1:ℕ):ℝ) := Nat.cast_le.mpr hc
    _ ≤ _ := by
      rw [Nat.cast_add, Nat.cast_one]
      have hh : ((2*Q/m:ℕ):ℝ) ≤ ((2*Q:ℕ):ℝ)/(m:ℝ) := Nat.cast_div_le
      push_cast at hh
      linarith only [hh]

lemma bxPrimeResidueCount (s : Finset ℤ) (Q : ℕ) (J : Finset ℕ) (c : ℕ → ℕ)
    (hprime : ∀ p ∈ J, Nat.Prime p) (hbox : ∀ z ∈ s, -(Q:ℤ) ≤ z ∧ z ≤ Q)
    (hcard : ∀ p ∈ J, (s.image (fun z : ℤ => (z:ZMod p))).card ≤ c p) :
    (s.card:ℝ) ≤ (∏ p ∈ J, (c p:ℝ)) * (1 + 2*(Q:ℝ)/(∏ p ∈ J, (p:ℝ))) := by
  let f (z : ℤ) : ∀ p : J, ZMod p.1 := fun p => z
  let T : Finset (∀ p : J, ZMod p.1) := Fintype.piFinset fun p => s.image (fun z : ℤ => (z:ZMod p.1))
  let m := ∏ p ∈ J, p
  have hm : 0 < m := prod_pos fun p hp => (hprime p hp).pos
  have hmap : ∀ z ∈ s, f z ∈ T := by
    intro z hz
    exact Fintype.mem_piFinset.mpr fun p => mem_image_of_mem _ hz
  have hT : (T.card:ℝ) ≤ ∏ p ∈ J, (c p:ℝ) := by
    unfold T
    rw [Fintype.card_piFinset, Nat.cast_prod, ← Finset.prod_coe_sort J (f := fun p => (c p:ℝ))]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun p _ => Nat.cast_le.mpr (hcard p p.2))
  have hbound (w : ∀ p : J, ZMod p.1) : ((s.filter (fun z => f z = w)).card:ℝ) ≤ 1 + 2*(Q:ℝ)/m := by
    apply bxResidueCount _ Q m hm (fun z hz => hbox z (mem_filter.mp hz).1)
    intro a ha b hb
    have he : f a = f b := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
    have hd : (∏ p ∈ J, (p:ℤ)) ∣ b-a := by
      apply Finset.prod_dvd_of_coprime
      · intro p hp q hq hn
        exact ((Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr hn).isCoprime
      · intro p hp
        exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp (congrFun he ⟨p,hp⟩)
    simpa [m] using hd
  have hM : (m:ℝ) = ∏ p ∈ J, (p:ℝ) := by unfold m; push_cast; rfl
  calc
    _ = ∑ w ∈ T, ((s.filter (fun z => f z = w)).card:ℝ) := by
      rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise hmap]
    _ ≤ ∑ _w ∈ T, (1+2*(Q:ℝ)/m) := sum_le_sum fun w _ => hbound w
    _ = (T.card:ℝ)*(1+2*(Q:ℝ)/m) := by simp; ring
    _ ≤ _ := by rw [← hM]; exact mul_le_mul_of_nonneg_right hT (by positivity)

def bxOptions {n : ℕ} (s : Finset (Fin n → ℤ)) (i : Fin n) (w : Fin n → ℤ) : Finset ℤ :=
  (s.filter (fun x => ∀ j, j < i → x j = w j)).image (fun x => x i)

lemma bxTreeCard {n : ℕ} (s : Finset (Fin n → ℤ)) (c : Fin n → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hcap : ∀ i w, ((bxOptions s i w).card:ℝ) ≤ c i) :
    (s.card:ℝ) ≤ ∏ i, c i := by
  induction n with
  | zero =>
    simp only [Fin.prod_univ_zero]
    exact_mod_cast (Finset.card_le_one.mpr (fun a _ b _ => Subsingleton.elim a b))
  | succ n ih =>
    let H := s.image (fun x => x 0)
    have hH : (H.card:ℝ) ≤ c 0 := by
      simpa [H,bxOptions] using hcap 0 (fun _ => 0)
    have hf (a : ℤ) : ((s.filter (fun x => x 0 = a)).card:ℝ) ≤ ∏ i : Fin n, c i.succ := by
      let U := s.filter (fun x => x 0 = a)
      let t := U.image Fin.tail
      have hcard : U.card = t.card := by
        symm
        apply card_image_of_injOn
        intro x hx y hy he
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
        · exact congrFun he j
      change (U.card:ℝ) ≤ _
      rw [hcard]
      apply ih t (fun i => c i.succ) (fun i => hc i.succ)
      intro i w
      have hsub : bxOptions t i w ⊆ bxOptions s i.succ (Fin.cons a w) := by
        intro z hz
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
        obtain ⟨hxT,hprefix⟩ := mem_filter.mp hx
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hxT
        have hyS := (mem_filter.mp hy).1
        have hy0 := (mem_filter.mp hy).2
        apply mem_image.mpr
        refine ⟨y,mem_filter.mpr ⟨hyS,?_⟩,rfl⟩
        intro j
        refine Fin.cases ?_ (fun k => ?_) j
        · intro _; simpa using hy0
        · intro hj; exact hprefix k (Fin.succ_lt_succ_iff.mp hj)
      exact (Nat.cast_le.mpr (card_le_card hsub)).trans (hcap i.succ (Fin.cons a w))
    rw [Fin.prod_univ_succ]
    calc
      _ = ∑ a ∈ H, ((s.filter (fun x => x 0 = a)).card:ℝ) := by
        rw [← Nat.cast_sum, card_eq_sum_card_image (fun x : Fin (n+1) → ℤ => x 0) s]
      _ ≤ ∑ _a ∈ H, ∏ i : Fin n, c i.succ := sum_le_sum fun a _ => hf a
      _ = (H.card:ℝ)*(∏ i : Fin n, c i.succ) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hH (prod_nonneg fun i _ => hc i.succ)

end S24Cone
end

end BXCountPart

section BXSparsePart

-- The two ordered pivots of each exceptional type enter the coordinate count independently.
noncomputable section
open Finset
open scoped Classical Real
namespace S24Cone

def bxCast (p : ℕ) (x : Vec ℤ) : Vec (ZMod p) := fun i => x i

def bxPivotPrimes (E : Finset ℕ) (pivot : ℕ → Fin 4 × Fin 4) (i : Fin 4) : Finset ℕ :=
  E.filter fun p => (pivot p).1 = i ∨ (pivot p).2 = i

lemma bxPrimeProduct_dvd {Z : Finset ℕ} (hZ : ∀ p ∈ Z, Nat.Prime p) {x : ℤ}
    (hz : ∀ p ∈ Z, (x : ZMod p) = 0) : ((∏ p ∈ Z, p : ℕ):ℤ) ∣ x := by
  push_cast
  apply Finset.prod_dvd_of_coprime
  · intro a ha b hb hne
    exact ((Nat.coprime_primes (hZ a ha) (hZ b hb)).mpr hne).isCoprime
  · intro p hp
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp (hz p hp)

lemma bx_d_le_Q {s : Finset (Vec ℤ)} {Q : ℕ} (hs : s.Nonempty) (hbox : s ⊆ bxBox Q)
    (hnz : ∀ x ∈ s, x ≠ 0) {Z : Finset ℕ} (hZ : ∀ p ∈ Z, Nat.Prime p)
    (hz : ∀ x ∈ s, ∀ p ∈ Z, bxCast p x = 0) : (∏ p ∈ Z, p) ≤ Q := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hnz x hx (funext h)
  have hd := bxPrimeProduct_dvd hZ (fun p hp => congrFun (hz x hx p hp) i)
  have hnat : (∏ p ∈ Z, p) ∣ (x i).natAbs := by exact_mod_cast Int.natAbs_dvd_natAbs.mpr hd
  have hb := (bxBox_mem.mp (hbox hx)) i
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hi) hnat).trans (by omega)

lemma bxSparse_count (P Z E : Finset ℕ) (D Q : ℕ) (pivot : ℕ → Fin 4 × Fin 4)
    (B : ∀ p : ℕ, Fin 4 → Fin 4 → Vec (ZMod p) → Prop)
    (hprime : ∀ p ∈ P, Nat.Prime p) (hD : 1 ≤ D)
    (hZ : Z ⊆ P) (hE : E ⊆ P) (hdis : Disjoint Z E)
    (hsparse : ∀ p (hp : Nat.Prime p), p ∈ E → ∀ i,
      ((pivot p).1 = i ∨ (pivot p).2 = i) → @Sparse p D ⟨hp.ne_zero⟩ (B p (pivot p).1 (pivot p).2) i)
    (s : Finset (Vec ℤ)) (hbox : s ⊆ bxBox Q)
    (hz : ∀ x ∈ s, ∀ p ∈ Z, bxCast p x = 0)
    (he : ∀ x ∈ s, ∀ p ∈ E, B p (pivot p).1 (pivot p).2 (bxCast p x)) :
    (s.card:ℝ) ≤ (D:ℝ)^(4*P.card) * ∏ i : Fin 4,
      (1+2*(Q:ℝ)/((∏ p ∈ Z, (p:ℝ))*(∏ p ∈ bxPivotPrimes E pivot i, (p:ℝ)))) := by
  let d := ∏ p ∈ Z, (p:ℝ)
  let e (i : Fin 4) := ∏ p ∈ bxPivotPrimes E pivot i, (p:ℝ)
  let c (i : Fin 4) := (D:ℝ)^P.card * (1+2*(Q:ℝ)/(d*e i))
  have hc (i : Fin 4) : 0 ≤ c i := by dsimp [c]; positivity
  have hDR : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hcap (i : Fin 4) (w : Vec ℤ) : ((bxOptions s i w).card:ℝ) ≤ c i := by
    let J := Z ∪ bxPivotPrimes E pivot i
    let U := bxOptions s i w
    let H (p : ℕ) := if p ∈ Z then 1 else D
    have hJ : J ⊆ P := union_subset hZ ((filter_subset _ _).trans hE)
    have hpp (p : ℕ) (hp : p ∈ J) : Nat.Prime p := hprime p (hJ hp)
    have hU (z : ℤ) (hzU : z ∈ U) : -(Q:ℤ) ≤ z ∧ z ≤ Q := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hzU
      exact (bxBox_mem.mp (hbox (mem_filter.mp hx).1)) i
    have hres (p : ℕ) (hp : p ∈ J) : (U.image (fun z : ℤ => (z:ZMod p))).card ≤ H p := by
      by_cases hpZ : p ∈ Z
      · rw [show H p = 1 by simp [H,hpZ]]
        have hsub : U.image (fun z : ℤ => (z:ZMod p)) ⊆ {0} := by
          intro v hv
          obtain ⟨z,hzU,rfl⟩ := mem_image.mp hv
          obtain ⟨x,hx,rfl⟩ := mem_image.mp hzU
          exact mem_singleton.mpr (congrFun (hz x (mem_filter.mp hx).1 p hpZ) i)
        simpa using card_le_card hsub
      · have hpi := mem_filter.mp ((mem_union.mp hp).resolve_left hpZ)
        have hpp' := hpp p hp
        let : NeZero p := ⟨hpp'.ne_zero⟩
        have hsp := hsparse p hpp' hpi.1 i hpi.2 (bxCast p w)
        rw [show H p = D by simp [H,hpZ]]
        apply le_trans _ hsp
        apply card_le_card
        intro v hv
        obtain ⟨z,hzU,rfl⟩ := mem_image.mp hv
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hzU
        obtain ⟨hxS,hpre⟩ := mem_filter.mp hx
        apply mem_image.mpr
        refine ⟨bxCast p x, mem_filter.mpr ⟨mem_univ _, he x hxS p hpi.1, ?_⟩, rfl⟩
        intro j hj
        exact congrArg (fun a : ℤ => (a:ZMod p)) (hpre j hj)
    have hprod : (∏ p ∈ J, (H p:ℝ)) ≤ (D:ℝ)^P.card := by
      calc
        _ ≤ ∏ _p ∈ J, (D:ℝ) := by
          apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
          intro p hp
          by_cases hpZ : p ∈ Z <;> simp [H,hpZ,hDR]
        _ = (D:ℝ)^J.card := by simp
        _ ≤ _ := pow_le_pow_right₀ hDR (card_le_card hJ)
    have hJeq : (∏ p ∈ J, (p:ℝ)) = d*e i := by
      unfold J d e
      have hsub : bxPivotPrimes E pivot i ⊆ E := filter_subset _ _
      exact prod_union (Disjoint.mono_right hsub hdis)
    have hh := bxPrimeResidueCount U Q J H hpp hU hres
    rw [hJeq] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hprod (by positivity))
  calc
    _ ≤ ∏ i, c i := bxTreeCard s c hc hcap
    _ = _ := by
      unfold c
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← pow_mul, mul_comm P.card 4]

lemma bxPivotProduct (E : Finset ℕ) (pivot : ℕ → Fin 4 × Fin 4)
    (hn : ∀ p ∈ E, (pivot p).1 ≠ (pivot p).2) :
    (∏ i : Fin 4, ∏ p ∈ bxPivotPrimes E pivot i, (p:ℝ)) = (∏ p ∈ E, (p:ℝ))^2 := by
  unfold bxPivotPrimes
  simp_rw [prod_filter]
  rw [prod_comm, ← prod_pow]
  apply prod_congr rfl
  intro p hp
  have hfilter : (univ : Finset (Fin 4)).filter (fun i => (pivot p).1 = i ∨ (pivot p).2 = i) =
      {(pivot p).1,(pivot p).2} := by ext i; simp [eq_comm]
  rw [← prod_filter, hfilter, prod_insert (by simp [hn p hp]), prod_singleton, sq]

end S24Cone
end

end BXSparsePart

section BXClassPart

noncomputable section
open Finset Real
open scoped Classical
namespace S24Cone

abbrev BXBad := ∀ p : ℕ, Fin 4 → Fin 4 → Vec (ZMod p) → Prop
abbrev BXMode := Option (Option (Fin 4 × Fin 4))

def bxLocalData (D : ℕ) (B : BXBad) : Prop :=
  ∀ (p : ℕ) (hp : p.Prime),
    letI : NeZero p := ⟨hp.ne_zero⟩
    (∀ h : Vec (ZMod p), ‖kernel p h‖ ≤ (D:ℝ)*p^3) ∧
    (∀ h : Vec (ZMod p), h ≠ 0 → ‖kernel p h‖ ≤ (D:ℝ)*p^2) ∧
    (∀ i j, i < j → Sparse p D (B p i j) i ∧ Sparse p D (B p i j) j) ∧
    (∀ h : Vec (ZMod p), h ≠ 0 → (∀ i j, i < j → ¬ B p i j h) → ‖kernel p h‖ ≤ (D:ℝ)*p*√p)

lemma bxLocal_choose (hl : Local) : ∃ D B, 1 ≤ D ∧ bxLocalData D B := by
  obtain ⟨D,hD,hh⟩ := hl
  have hB (p : ℕ) : ∃ B : Fin 4 → Fin 4 → Vec (ZMod p) → Prop, ∀ hp : p.Prime,
      letI : NeZero p := ⟨hp.ne_zero⟩
      (∀ h : Vec (ZMod p), ‖kernel p h‖ ≤ (D:ℝ)*p^3) ∧
      (∀ h : Vec (ZMod p), h ≠ 0 → ‖kernel p h‖ ≤ (D:ℝ)*p^2) ∧
      (∀ i j, i < j → Sparse p D (B i j) i ∧ Sparse p D (B i j) j) ∧
      (∀ h : Vec (ZMod p), h ≠ 0 → (∀ i j, i < j → ¬ B i j h) → ‖kernel p h‖ ≤ (D:ℝ)*p*√p) := by
    by_cases hp : p.Prime
    · let : Fact p.Prime := ⟨hp⟩
      obtain ⟨h1,h2,B,h3,h4⟩ := hh p
      exact ⟨B,fun _ => ⟨h1,h2,h3,h4⟩⟩
    · exact ⟨fun _ _ _ => False, fun hp' => (hp hp').elim⟩
  choose B hB using hB
  exact ⟨D,B,hD,hB⟩

def bxClass (B : BXBad) (p : ℕ) (x : Vec ℤ) : BXMode :=
  if bxCast p x = 0 then some none else
    if h : ∃ ij : Fin 4 × Fin 4, ij.1 < ij.2 ∧ B p ij.1 ij.2 (bxCast p x) then
      some (some (Classical.choose h)) else none

def bxModeWeight (p : ℕ) : BXMode → ℝ
  | none => 1
  | some none => (p:ℝ)*√p
  | some (some _) => √p

lemma bxModeWeight_nonneg (p : ℕ) (m : BXMode) : 0 ≤ bxModeWeight p m := by
  rcases m with _ | (_ | _) <;> simp [bxModeWeight]; positivity

lemma bxClass_zero (B : BXBad) (p : ℕ) (x : Vec ℤ) (h : bxClass B p x = some none) :
    bxCast p x = 0 := by
  unfold bxClass at h
  by_contra hn
  simp only [ite_eq_right hn] at h
  split at h <;> simp_all

lemma bxClass_bad (B : BXBad) (p : ℕ) (x : Vec ℤ) (ij : Fin 4 × Fin 4)
    (h : bxClass B p x = some (some ij)) : ij.1 < ij.2 ∧ B p ij.1 ij.2 (bxCast p x) := by
  unfold bxClass at h
  split at h
  · simp at h
  · split at h
    next he =>
      have hh : Classical.choose he = ij := by simpa using h
      rw [← hh]
      exact Classical.choose_spec he
    · simp at h

lemma bxClass_kernel_bound {D : ℕ} {B : BXBad} (hl : bxLocalData D B)
    {r p : ℕ} (hp : p.Prime) (hd : p ∣ r) (x : Vec ℤ) :
    ‖bxPrimeKernel r (bxCast r x) p‖ ≤ ((D:ℝ)*((p:ℝ)*√p)) * bxModeWeight p (bxClass B p x) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨h1,h2,_,h3⟩ := hl p hp
  rw [bxPrimeKernel_eq _ hp hd, show bxRed hd (bxCast r x) = bxCast p x from bxRed_cast hd x]
  have hnp : 0 ≤ (p:ℝ) := by positivity
  have hs := sq_sqrt hnp
  unfold bxClass
  split_ifs with hz hb
  · simp only [bxModeWeight]
    exact (h1 _).trans_eq (by ring_nf; rw [hs]; ring)
  · simp only [bxModeWeight]
    exact (h2 _ hz).trans_eq (by ring_nf; rw [hs]; ring)
  · simp only [bxModeWeight, mul_one]
    exact (h3 _ hz (fun i j hij hB => hb ⟨(i,j),hij,hB⟩)).trans_eq (by ring)

lemma bxKernel_pointwise {D : ℕ} {B : BXBad} (hl : bxLocalData D B)
    {r : ℕ} (hr : Squarefree r) (x : Vec ℤ) :
    ‖@kernel r ⟨hr.ne_zero⟩ (bxCast r x)‖ ≤
      ((D:ℝ)^r.primeFactors.card*((r:ℝ)*√r)) * (∏ p ∈ r.primeFactors, bxModeWeight p (bxClass B p x)) := by
  have hprod : (∏ p ∈ r.primeFactors, (p:ℝ)) = r := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hr]
  rw [bxKernel_product r hr, norm_prod]
  calc
    _ ≤ ∏ p ∈ r.primeFactors, ((D:ℝ)*((p:ℝ)*√p)) * bxModeWeight p (bxClass B p x) := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro p hp
      exact bxClass_kernel_bound hl (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp) x
    _ = _ := by
      rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, prod_const, ← sqrt_prod _ (fun p _ => Nat.cast_nonneg p),hprod]

lemma bxKernel_crude {D : ℕ} {B : BXBad} (hl : bxLocalData D B) {r : ℕ}
    (hr : Squarefree r) (h : Vec (ZMod r)) : ‖@kernel r ⟨hr.ne_zero⟩ h‖ ≤ (D:ℝ)^r.primeFactors.card*(r:ℝ)^3 := by
  rw [bxKernel_product r hr, norm_prod]
  calc
    _ ≤ ∏ p ∈ r.primeFactors, (D:ℝ)*(p:ℝ)^3 := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hd := Nat.dvd_of_mem_primeFactors hp
      rw [bxPrimeKernel_eq h hpr hd]
      exact (hl p hpr).1 _
    _ = _ := by rw [prod_mul_distrib, prod_const, prod_pow, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hr]

end S24Cone
end

end BXClassPart

section BXAlgebraPart

-- Four-coordinate estimate, using expansion into the sixteen subsets of Fin 4.
noncomputable section
open Finset Real
open scoped Classical
namespace S24Cone

lemma bxFourProduct (B e : ℝ) (a : Fin 4 → ℝ) (hB : 1 ≤ B) (he : 1 ≤ e)
    (ha : ∀ i, 1 ≤ a i ∧ a i ≤ e) (hprod : (∏ i, a i) = e^2) :
    (∏ i, (1+2*B/a i)) ≤ 256*(B^2+B^4/e^2) := by
  have hB0 : 0 ≤ B := by linarith
  have he0 : 0 < e := by linarith
  have hterm (s : Finset (Fin 4)) : (∏ i ∈ s, 2*B/a i) ≤ 16*(B^2+B^4/e^2) := by
    rw [prod_div_distrib, prod_const]
    have hs : s.card ≤ 4 := by simpa using card_le_univ s
    have hd : 1 ≤ ∏ i ∈ s, a i := one_le_prod₀ fun i _ => (ha i).1
    have hd0 : 0 < ∏ i ∈ s, a i := by linarith
    by_cases h2 : s.card ≤ 2
    · calc
        _ ≤ (2*B)^s.card := div_le_self (by positivity) hd
        _ ≤ (2*B)^2 := pow_le_pow_right₀ (by linarith) h2
        _ ≤ _ := by nlinarith [sq_nonneg B, show 0 ≤ B^4/e^2 by positivity]
    · by_cases h3 : s.card = 3
      · have hcomp : ((univ : Finset (Fin 4)) \ s).card = 1 := by
          rw [card_sdiff_of_subset (subset_univ s), card_univ, Fintype.card_fin, h3]
        have hcomp' : (∏ i ∈ (univ : Finset (Fin 4)) \ s, a i) ≤ e := by
          calc
            _ ≤ ∏ _i ∈ (univ : Finset (Fin 4)) \ s, e :=
              Finset.prod_le_prod₀ (fun i _ => by linarith [(ha i).1]) (fun i _ => (ha i).2)
            _ = _ := by rw [prod_const,hcomp,pow_one]
        have hde : e ≤ ∏ i ∈ s, a i := by
          have hprod' : (∏ i ∈ s, a i) * (∏ i ∈ (univ : Finset (Fin 4)) \ s, a i) = e^2 := by
            rw [mul_comm, prod_sdiff (subset_univ s),hprod]
          have hh := mul_le_mul_of_nonneg_left hcomp' hd0.le
          rw [hprod'] at hh
          exact (mul_le_mul_iff_of_pos_right he0).mp (by simpa [sq] using hh)
        rw [h3]
        calc
          _ ≤ (2*B)^3/e := div_le_div_of_nonneg_left (by positivity) he0 hde
          _ = 8 * B * (B^2/e) := by ring
          _ ≤ 16*(B^2+B^4/e^2) := by
            have hsq : (B^2/e)^2 = B^4/e^2 := by ring
            nlinarith only [sq_nonneg (B-B^2/e), sq_nonneg B, sq_nonneg (B^2/e), hsq]
      · have h4 : s.card = 4 := by omega
        have hsu : s = univ := eq_univ_of_card s (by simpa using h4)
        rw [h4, hsu, hprod]
        have hsq : 0 ≤ B^2 := sq_nonneg _
        have he2 : 0 < e^2 := by positivity
        apply (div_le_iff₀ he2).mpr
        field_simp
        nlinarith [mul_nonneg hsq (sq_nonneg e)]
  rw [prod_one_add]
  calc
    _ ≤ ∑ _s ∈ (univ : Finset (Fin 4)).powerset, 16*(B^2+B^4/e^2) := sum_le_sum fun s _ => hterm s
    _ = _ := by simp; ring

lemma bx_sqrt_le_self {x : ℝ} (hx : 1 ≤ x) : √x ≤ x := by
  have hx0 : 0 ≤ x := by linarith
  apply (Real.sqrt_le_iff).mpr
  exact ⟨hx0, by nlinarith⟩

lemma bxWeightAbsorb (r Q d e : ℝ) (hr : 1 ≤ r) (hd : 1 ≤ d) (he : 1 ≤ e)
    (hQ : 0 ≤ Q) (hQr : Q ≤ r^(3/8:ℝ)) (her : e ≤ r) :
    (d*√d*√e)*((Q/d)^2+(Q/d)^4/e^2) ≤ 2*r^(3/2:ℝ) := by
  have hr0 : 0 < r := by linarith
  have hd0 : 0 < d := by linarith
  have he0 : 0 < e := by linarith
  have hds : √d ≤ d := bx_sqrt_le_self hd
  have hes : √e ≤ e^2 := (bx_sqrt_le_self he).trans (by nlinarith)
  have hfirst : (d*√d*√e)*(Q/d)^2 ≤ Q^2*√r := by
    calc
      _ ≤ (d*d*√r)*(Q/d)^2 := by gcongr
      _ = _ := by field_simp
  have hsecond : (d*√d*√e)*((Q/d)^4/e^2) ≤ Q^4 := by
    calc
      _ ≤ (d*d*e^2)*((Q/d)^4/e^2) := by gcongr
      _ = Q^4/d^2 := by field_simp
      _ ≤ _ := div_le_self (by positivity) (by nlinarith)
  have hQr2 : Q^2 ≤ r^(3/4:ℝ) := by
    have h := pow_le_pow_left₀ hQ hQr 2
    rw [← rpow_two (r^(3/8:ℝ)), ← rpow_mul hr0.le] at h
    norm_num at h
    exact h
  have hQr4 : Q^4 ≤ r^(3/2:ℝ) := by
    have h := pow_le_pow_left₀ hQ hQr 4
    rw [← rpow_natCast (r^(3/8:ℝ)) 4, ← rpow_mul hr0.le] at h
    norm_num at h
    exact h
  have hQr3 : Q^2*√r ≤ r^(3/2:ℝ) := by
    calc
      _ ≤ r^(3/4:ℝ)*√r := mul_le_mul_of_nonneg_right hQr2 (sqrt_nonneg _)
      _ = r^(5/4:ℝ) := by rw [sqrt_eq_rpow, ← rpow_add hr0]; norm_num
      _ ≤ _ := rpow_le_rpow_of_exponent_le hr (by norm_num)
  calc
    _ = (d*√d*√e)*(Q/d)^2 + (d*√d*√e)*((Q/d)^4/e^2) := by ring
    _ ≤ _ := by linarith only [hfirst,hsecond,hQr3,hQr4]

end S24Cone
end

end BXAlgebraPart

section BXSumPart

-- Each possible local type is counted by its ordered sparse pivots.
noncomputable section
open Finset Real
open scoped Classical
namespace S24Cone

def bxModePair : BXMode → Fin 4 × Fin 4
  | some (some ij) => ij
  | _ => (0,0)

def bxModeExc (m : BXMode) : Prop := ∃ ij : Fin 4 × Fin 4, m = some (some ij)

private lemma bxTypeWeight (P : Finset ℕ) (mode : ℕ → BXMode) :
    (∏ p ∈ P, bxModeWeight p (mode p)) =
      let d := ∏ p ∈ P.filter (fun p => mode p = some none), (p:ℝ)
      let e := ∏ p ∈ P.filter (fun p => bxModeExc (mode p)), (p:ℝ)
      d*√d*√e := by
  dsimp only
  rw [sqrt_prod _ (fun p _ => Nat.cast_nonneg p), sqrt_prod _ (fun p _ => Nat.cast_nonneg p),
    ← prod_mul_distrib, prod_filter, prod_filter, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  rcases he : mode p with _ | (_ | ij) <;> simp [bxModeWeight, bxModeExc]

lemma bxTypeSum {D : ℕ} {B : BXBad} (hD : 1 ≤ D) (hl : bxLocalData D B)
    {r Q : ℕ} (hr : Squarefree r) (hQ : (Q:ℝ) ≤ (r:ℝ)^(3/8:ℝ))
    (mode : ℕ → BXMode) (s : Finset (Vec ℤ)) (hbox : s ⊆ bxBox Q)
    (hnz : ∀ x ∈ s, x ≠ 0)
    (hclass : ∀ x ∈ s, ∀ p ∈ r.primeFactors, bxClass B p x = mode p) :
    (∑ x ∈ s, ‖@kernel r ⟨hr.ne_zero⟩ (bxCast r x)‖) ≤ 512 * (D:ℝ)^(5*r.primeFactors.card)*(r:ℝ)^3 := by
  by_cases hs : s.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty] at hs
    rw [hs, sum_empty]
    positivity
  obtain ⟨x0,hx0⟩ := hs
  let P := r.primeFactors
  let Z := P.filter fun p => mode p = some none
  let E := P.filter fun p => bxModeExc (mode p)
  let pivot (p : ℕ) := bxModePair (mode p)
  let d := ∏ p ∈ Z, (p:ℝ)
  let e := ∏ p ∈ E, (p:ℝ)
  let a (i : Fin 4) := ∏ p ∈ bxPivotPrimes E pivot i, (p:ℝ)
  have hprime (p : ℕ) (hp : p ∈ P) : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hZ : Z ⊆ P := filter_subset _ _
  have hE : E ⊆ P := filter_subset _ _
  have hdis : Disjoint Z E := by
    rw [disjoint_left]
    intro p hpz hpe
    have h1 := (mem_filter.mp hpz).2
    obtain ⟨ij,hij⟩ := (mem_filter.mp hpe).2
    simp [h1] at hij
  have hz (x : Vec ℤ) (hx : x ∈ s) (p : ℕ) (hp : p ∈ Z) : bxCast p x = 0 :=
    bxClass_zero B p x ((hclass x hx p (hZ hp)).trans (mem_filter.mp hp).2)
  have hpair (p : ℕ) (hp : p ∈ E) : mode p = some (some (pivot p)) := by
    obtain ⟨ij,hij⟩ := (mem_filter.mp hp).2
    simp [pivot,bxModePair,hij]
  have hbad (x : Vec ℤ) (hx : x ∈ s) (p : ℕ) (hp : p ∈ E) :
      (pivot p).1 < (pivot p).2 ∧ B p (pivot p).1 (pivot p).2 (bxCast p x) :=
    bxClass_bad B p x (pivot p) ((hclass x hx p (hE hp)).trans (hpair p hp))
  have hsp (p : ℕ) (hp : Nat.Prime p) (hpE : p ∈ E) (i : Fin 4)
      (hi : (pivot p).1 = i ∨ (pivot p).2 = i) :
      @Sparse p D ⟨hp.ne_zero⟩ (B p (pivot p).1 (pivot p).2) i := by
    have h := (hl p hp).2.2.1 (pivot p).1 (pivot p).2 (hbad x0 hx0 p hpE).1
    rcases hi with hi | hi
    · rw [← hi]; exact h.1
    · rw [← hi]; exact h.2
  have hcnt := bxSparse_count P Z E D Q pivot B hprime hD hZ hE hdis hsp s hbox hz
    (fun x hx p hp => (hbad x hx p hp).2)
  change (s.card:ℝ) ≤ (D:ℝ)^(4*P.card) * ∏ i : Fin 4, (1+2*(Q:ℝ)/(d*a i)) at hcnt
  have hd : 1 ≤ d := one_le_prod₀ fun p hp => by exact_mod_cast (hprime p (hZ hp)).one_lt.le
  have he : 1 ≤ e := one_le_prod₀ fun p hp => by exact_mod_cast (hprime p (hE hp)).one_lt.le
  have hdQ : d ≤ Q := by
    unfold d
    rw [← Nat.cast_prod]
    exact_mod_cast bx_d_le_Q ⟨x0,hx0⟩ hbox hnz (fun p hp => hprime p (hZ hp)) hz
  have hE_r : e ≤ (r:ℝ) := by
    unfold e
    rw [← Nat.cast_prod]
    have h := (prod_dvd_prod_of_subset _ _ id hE).trans (Nat.prod_primeFactors_dvd r)
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hr.ne_zero) h
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast Nat.pos_of_ne_zero hr.ne_zero
  have ha (i : Fin 4) : 1 ≤ a i ∧ a i ≤ e := by
    have hsub : bxPivotPrimes E pivot i ⊆ E := filter_subset _ _
    constructor
    · exact one_le_prod₀ (fun p hp => by exact_mod_cast (hprime p (hE (hsub hp))).one_lt.le)
    · exact prod_le_prod_of_subset_of_one_le₀ hsub (fun _ _ => by positivity)
        (fun p hp _ => by exact_mod_cast (hprime p (hE hp)).one_lt.le)
  have haprod : (∏ i, a i) = e^2 := bxPivotProduct E pivot fun p hp => (hbad x0 hx0 p hp).1.ne
  have hB1 : 1 ≤ (Q:ℝ)/d := (le_div_iff₀ (by linarith : 0 < d)).mpr (by simpa using hdQ)
  have hprod := bxFourProduct ((Q:ℝ)/d) e a hB1 he ha haprod
  have hcnt' : (s.card:ℝ) ≤ (D:ℝ)^(4*P.card) * (256*((Q/d)^2+(Q/d)^4/e^2)) := by
    apply hcnt.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    convert hprod using 2 with i
    ring
  have hwgt : (∏ p ∈ P, bxModeWeight p (mode p)) = d*√d*√e := bxTypeWeight P mode
  have hcountweight : (s.card:ℝ) * (d*√d*√e) ≤ (D:ℝ)^(4*P.card) * (512*(r:ℝ)^(3/2:ℝ)) := by
    have h := bxWeightAbsorb r Q d e hr1 hd he (by positivity) hQ hE_r
    calc
      _ ≤ ((D:ℝ)^(4*P.card) * (256*((Q/d)^2+(Q/d)^4/e^2))) * (d*√d*√e) :=
        mul_le_mul_of_nonneg_right hcnt' (by positivity)
      _ = ((D:ℝ)^(4*P.card)*256) * ((d*√d*√e)*((Q/d)^2+(Q/d)^4/e^2)) := by ring
      _ ≤ ((D:ℝ)^(4*P.card)*256) * (2*(r:ℝ)^(3/2:ℝ)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  have hcommon : 0 ≤ (D:ℝ)^P.card*((r:ℝ)*√r) := by positivity
  have hrad : (r:ℝ)*√r*(r:ℝ)^(3/2:ℝ) = (r:ℝ)^3 := by
    have hr0 : 0 < (r:ℝ) := by linarith
    calc
      _ = (r:ℝ)^(1:ℝ)*(r:ℝ)^(1/2:ℝ)*(r:ℝ)^(3/2:ℝ) := by rw [rpow_one,sqrt_eq_rpow]
      _ = (r:ℝ)^(3:ℝ) := by rw [← rpow_add hr0, ← rpow_add hr0]; norm_num
      _ = _ := by norm_num [rpow_natCast]
  calc
    _ ≤ ∑ _x ∈ s, (((D:ℝ)^P.card*((r:ℝ)*√r)) * (d*√d*√e)) := by
      apply sum_le_sum
      intro x hx
      have hh := bxKernel_pointwise hl hr x
      change _ ≤ (D:ℝ)^P.card*((r:ℝ)*√r)*(∏ p ∈ P, bxModeWeight p (bxClass B p x)) at hh
      rw [show (∏ p ∈ P, bxModeWeight p (bxClass B p x)) = ∏ p ∈ P, bxModeWeight p (mode p) from
        prod_congr rfl (fun p hp => by rw [hclass x hx p hp]), hwgt] at hh
      exact hh
    _ = ((D:ℝ)^P.card*((r:ℝ)*√r)) * ((s.card:ℝ)*(d*√d*√e)) := by simp; ring
    _ ≤ ((D:ℝ)^P.card*((r:ℝ)*√r)) * ((D:ℝ)^(4*P.card) * (512*(r:ℝ)^(3/2:ℝ))) :=
      mul_le_mul_of_nonneg_left hcountweight hcommon
    _ = _ := by
      rw [show 5*r.primeFactors.card = P.card+4*P.card by dsimp [P]; omega, pow_add, ← hrad]
      ring

/-- Uniform completed frequency cube estimate. -/
theorem bxKernel_sum {D : ℕ} {B : BXBad} (hD : 1 ≤ D) (hl : bxLocalData D B)
    {r Q : ℕ} (hr : Squarefree r) (hQ : (Q:ℝ) ≤ (r:ℝ)^(3/8:ℝ)) :
    (∑ x ∈ bxBox Q, ‖@kernel r ⟨hr.ne_zero⟩ (bxCast r x)‖) ≤
      513 * (18*(D:ℝ)^5)^r.primeFactors.card * (r:ℝ)^3 := by
  let P := r.primeFactors
  let S := (bxBox Q).filter (fun x => x ≠ 0)
  let lbl (x : Vec ℤ) : P → BXMode := fun p => bxClass B p x
  let extend (l : P → BXMode) (p : ℕ) := if hp : p ∈ P then l ⟨p,hp⟩ else none
  let f (x : Vec ℤ) := ‖@kernel r ⟨hr.ne_zero⟩ (bxCast r x)‖
  have hgrp (l : P → BXMode) : (∑ x ∈ S.filter (fun x => lbl x = l), f x) ≤ 512*(D:ℝ)^(5*P.card)*(r:ℝ)^3 := by
    apply bxTypeSum hD hl hr hQ (extend l)
    · exact (filter_subset _ _).trans (filter_subset _ _)
    · exact fun x hx => (mem_filter.mp (mem_filter.mp hx).1).2
    · intro x hx p hp
      have he := congrFun (mem_filter.mp hx).2 ⟨p,hp⟩
      have hext : extend l p = l ⟨p,hp⟩ := by unfold extend; rw [dite_eq_left hp]
      rw [hext]
      exact he
  have hnonzero : (∑ x ∈ S, f x) ≤ 512*(18*(D:ℝ)^5)^P.card*(r:ℝ)^3 := by
    calc
      _ = ∑ l : P → BXMode, ∑ x ∈ S.filter (fun x => lbl x = l), f x :=
        (sum_fiberwise_of_maps_to (t := univ) (fun x _ => mem_univ (lbl x)) f).symm
      _ ≤ ∑ _l : P → BXMode, 512*(D:ℝ)^(5*P.card)*(r:ℝ)^3 := sum_le_sum fun l _ => hgrp l
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun]
        simp [BXMode, Fintype.card_coe, Nat.cast_pow, pow_mul, mul_pow]; ring
  have hzero : (0 : Vec ℤ) ∈ bxBox Q := bxBox_mem.mpr fun i => by simp
  have hzero' : f 0 ≤ (D:ℝ)^P.card*(r:ℝ)^3 := bxKernel_crude hl hr _
  have hD1 : 1 ≤ (D:ℝ) := by exact_mod_cast hD
  have hDle : (D:ℝ) ≤ 18*(D:ℝ)^5 := by
    have hh := pow_le_pow_right₀ hD1 (by decide : 1 ≤ 5)
    simp only [pow_one] at hh
    nlinarith [show 0 ≤ (D:ℝ)^5 by positivity]
  have hzero'' : f 0 ≤ (18*(D:ℝ)^5)^P.card*(r:ℝ)^3 :=
    hzero'.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hDle _) (by positivity))
  have heq : bxBox Q = insert 0 S := by
    ext x
    by_cases hx : x = 0 <;> simp [S,hx,hzero]
  change (∑ x ∈ bxBox Q, f x) ≤ _
  rw [heq,sum_insert (by simp [S])]
  linarith only [hzero'',hnonzero]

end S24Cone
end

end BXSumPart

section BXFiberPart

noncomputable section
open Finset Real
open scoped Classical
namespace S24Cone

def bxEnergy (r P : ℕ) : ℕ := ((bxBox P).filter fun x => hit (bxCast r x)).card

lemma bxFiber_bound {r P : ℕ} (hr : 0 < r) (s : Finset (Vec ℤ)) (hbox : s ⊆ bxBox P)
    (z : Vec (ZMod r)) (hres : ∀ x ∈ s, bxCast r x = z) :
    (s.card:ℝ) ≤ (1+2*(P:ℝ)/r)^4 := by
  let c : Fin 4 → ℝ := fun _ => 1+2*(P:ℝ)/r
  have hc (i : Fin 4) : 0 ≤ c i := by dsimp [c]; positivity
  have hcap (i : Fin 4) (w : Vec ℤ) : ((bxOptions s i w).card:ℝ) ≤ c i := by
    apply bxResidueCount _ P r hr
    · intro t ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      exact (bxBox_mem.mp (hbox (mem_filter.mp hx).1)) i
    · intro a ha b hb
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
      exact congrFun ((hres x (mem_filter.mp hx).1).trans (hres y (mem_filter.mp hy).1).symm) i
  exact (bxTreeCard s c hc hcap).trans_eq (by simp [c,prod_const])

lemma bxEnergy_weight {r P : ℕ} [NeZero r] (hr : 0 < r) (A : ℝ) (hA : 0 ≤ A)
    (w : Vec (ZMod r) → ℝ) (hw : ∀ z, 0 ≤ w z)
    (hlow : ∀ x ∈ bxBox P, A ≤ w (bxCast r x)) :
    (bxEnergy r P:ℝ)*A ≤ (1+2*(P:ℝ)/r)^4 * ∑ z : Vec (ZMod r), if hit z then w z else 0 := by
  let s := (bxBox P).filter fun x => hit (bxCast r x)
  let f (z : Vec (ZMod r)) := s.filter (fun x => bxCast r x = z)
  have hcard (z : Vec (ZMod r)) : ((f z).card:ℝ) ≤ (1+2*(P:ℝ)/r)^4 :=
    bxFiber_bound hr _ ((filter_subset _ _).trans (filter_subset _ _)) z (fun x hx => (mem_filter.mp hx).2)
  have hpoint (z : Vec (ZMod r)) : ((f z).card:ℝ)*A ≤
      (1+2*(P:ℝ)/r)^4*(if hit z then w z else 0) := by
    by_cases hz : (f z).Nonempty
    · obtain ⟨x,hx⟩ := hz
      have hx' := mem_filter.mp hx
      have hxS := mem_filter.mp hx'.1
      have hhit : hit z := hx'.2 ▸ hxS.2
      have hlow' : A ≤ w z := hx'.2 ▸ hlow x hxS.1
      rw [ite_eq_left hhit]
      exact mul_le_mul (hcard z) hlow' hA (by positivity)
    · rw [not_nonempty_iff_eq_empty] at hz
      rw [hz, card_empty, Nat.cast_zero, zero_mul]
      split_ifs <;> positivity [hw z]
  change (s.card:ℝ)*A ≤ _
  rw [card_eq_sum_card_fiberwise (t := (univ : Finset (Vec (ZMod r)))) (fun x hx => mem_univ (bxCast r x)),
    Nat.cast_sum, sum_mul, mul_sum]
  exact sum_le_sum fun z _ => hpoint z

lemma bxEnergy_crude {D : ℕ} {B : BXBad} (hl : bxLocalData D B) {r P : ℕ}
    (hr : Squarefree r) : (bxEnergy r P:ℝ) ≤ (1+2*(P:ℝ)/r)^4 * ((D:ℝ)^r.primeFactors.card*(r:ℝ)^3) := by
  let : NeZero r := ⟨hr.ne_zero⟩
  have h := bxEnergy_weight (r := r) (P := P) (Nat.pos_of_ne_zero hr.ne_zero) 1 zero_le_one (fun _ => 1)
    (fun _ => zero_le_one) (fun _ _ => le_rfl)
  rw [mul_one] at h
  have hsum : (∑ z : Vec (ZMod r), if hit z then (1:ℝ) else 0) = (kernel r 0).re := by
    unfold kernel
    rw [Complex.re_sum]
    apply sum_congr rfl
    intro z hz
    by_cases hh : hit z <;> simp [hh]
  rw [hsum] at h
  exact h.trans (mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans (bxKernel_crude hl hr 0)) (by positivity))

end S24Cone
end

end BXFiberPart

section BXFejerPart

-- Positive four-dimensional Fourier completion by the square of a short character sum.
noncomputable section
open Finset Real
open scoped Classical
namespace S24Cone

abbrev BXShort (L : ℕ) := Fin 4 → Fin L

def bxAmp (r L : ℕ) [NeZero r] (z : Vec (ZMod r)) : ℂ :=
  ∑ u : BXShort L, ZMod.stdAddChar (∑ i : Fin 4, ((u i).val : ZMod r)*z i)

def bxWeight (r L : ℕ) [NeZero r] (z : Vec (ZMod r)) : ℝ := ‖bxAmp r L z‖^2

def bxDiff {L : ℕ} (u v : BXShort L) : Vec ℤ := fun i => ((u i).val:ℤ)-(v i).val

private lemma bxTerm_re {r L P : ℕ} [NeZero r] (hL : 0 < L) (hwide : 32*((L-1:ℕ):ℝ)*P ≤ r)
    (x : Vec ℤ) (hx : x ∈ bxBox P) (u : BXShort L) :
    (1:ℝ)/2 ≤ (ZMod.stdAddChar (∑ i : Fin 4, ((u i).val : ZMod r)*bxCast r x i)).re := by
  let t : ℤ := ∑ i : Fin 4, ((u i).val:ℤ)*x i
  have ht : |(t:ℝ)| ≤ 4*((L-1:ℕ):ℝ)*P := by
    unfold t
    push_cast
    calc
      _ ≤ ∑ i : Fin 4, |((u i).val:ℝ)*(x i:ℝ)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 4, ((L-1:ℕ):ℝ)*P := by
        apply sum_le_sum
        intro i hi
        have hxu := (bxBox_mem.mp hx) i
        have hxa : |(x i:ℝ)| ≤ P := abs_le.mpr ⟨by exact_mod_cast hxu.1, by exact_mod_cast hxu.2⟩
        have hu : ((u i).val:ℝ) ≤ ((L-1:ℕ):ℝ) := by exact_mod_cast (by have := (u i).isLt; omega : (u i).val ≤ L-1)
        rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul hu hxa (abs_nonneg _) (by positivity)
      _ = _ := by simp; ring
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  have hphase : |2*π*(t:ℝ)/r| ≤ π/3 := by
    rw [abs_div,abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)),abs_of_pos pi_pos,abs_of_pos hr0]
    apply (div_le_iff₀ hr0).mpr
    have h1 : |(t:ℝ)| ≤ (r:ℝ)/8 := by linarith only [ht,hwide]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2*π)
    nlinarith only [h2, mul_nonneg pi_pos.le hr0.le]
  have heq : (∑ i : Fin 4, ((u i).val : ZMod r)*bxCast r x i) = (t:ZMod r) := by
    unfold t
    push_cast
    rfl
  rw [heq, ZMod.stdAddChar_coe]
  have hexp : 2*(π:ℂ)*Complex.I*t/r = ((2*π*(t:ℝ)/r:ℝ):ℂ)*Complex.I := by push_cast; ring
  rw [hexp,Complex.exp_ofReal_mul_I_re, ← Real.cos_abs (2*π*(t:ℝ)/r), ← cos_pi_div_three]
  exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) hphase

lemma bxWeight_low {r L P : ℕ} [NeZero r] (hL : 0 < L) (hwide : 32*((L-1:ℕ):ℝ)*P ≤ r)
    (x : Vec ℤ) (hx : x ∈ bxBox P) : (L:ℝ)^8/4 ≤ bxWeight r L (bxCast r x) := by
  have h : (L:ℝ)^4/2 ≤ (bxAmp r L (bxCast r x)).re := by
    unfold bxAmp
    rw [Complex.re_sum]
    calc
      _ = ∑ _u : BXShort L, (1:ℝ)/2 := by simp [BXShort]; ring
      _ ≤ _ := sum_le_sum fun u _ => bxTerm_re hL hwide x hx u
  unfold bxWeight
  calc
    _ = ((L:ℝ)^4/2)^2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (h.trans (Complex.re_le_norm _)) 2

private lemma bxWeight_expansion (r L : ℕ) [NeZero r] (z : Vec (ZMod r)) :
    (bxWeight r L z : ℂ) = ∑ u : BXShort L, ∑ v : BXShort L,
      ZMod.stdAddChar (∑ i : Fin 4, bxCast r (bxDiff u v) i * z i) := by
  unfold bxWeight
  rw [Complex.ofReal_pow, ← Complex.mul_conj', bxAmp, map_sum, sum_mul]
  apply sum_congr rfl
  intro u hu
  rw [mul_sum]
  apply sum_congr rfl
  intro v hv
  rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
  congr 1
  simp only [bxCast,bxDiff]
  push_cast
  simp_rw [sub_mul, sum_sub_distrib, sub_eq_add_neg]

lemma bxWeight_total (r L : ℕ) [NeZero r] :
    (∑ z : Vec (ZMod r), if hit z then bxWeight r L z else 0) ≤
      ∑ u : BXShort L, ∑ v : BXShort L, ‖kernel r (bxCast r (bxDiff u v))‖ := by
  have he : ((∑ z : Vec (ZMod r), if hit z then bxWeight r L z else 0 : ℝ):ℂ) =
      ∑ u : BXShort L, ∑ v : BXShort L, kernel r (bxCast r (bxDiff u v)) := by
    push_cast
    simp_rw [apply_ite (fun a : ℝ => (a:ℂ)),Complex.ofReal_zero,bxWeight_expansion]
    calc
      _ = ∑ z : Vec (ZMod r), ∑ u : BXShort L, ∑ v : BXShort L,
          if hit z then ZMod.stdAddChar (∑ i : Fin 4, bxCast r (bxDiff u v) i*z i) else 0 := by
        apply sum_congr rfl
        intro z hz
        by_cases hh : hit z <;> simp [hh]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro u hu
        rw [sum_comm]
        rfl
  have hnon : 0 ≤ ∑ z : Vec (ZMod r), if hit z then bxWeight r L z else 0 :=
    sum_nonneg fun z _ => by
      split_ifs
      · exact sq_nonneg _
      · exact le_rfl
  calc
    _ = ‖((∑ z : Vec (ZMod r), if hit z then bxWeight r L z else 0 : ℝ):ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnon]
    _ = _ := congrArg norm he
    _ ≤ ∑ u : BXShort L, ‖∑ v : BXShort L, kernel r (bxCast r (bxDiff u v))‖ := norm_sum_le _ _
    _ ≤ _ := sum_le_sum fun u _ => norm_sum_le _ _

lemma bxWeight_complete (r L : ℕ) [NeZero r] (hL : 0 < L) :
    (∑ z : Vec (ZMod r), if hit z then bxWeight r L z else 0) ≤
      (L:ℝ)^4 * ∑ h ∈ bxBox (L-1), ‖kernel r (bxCast r h)‖ := by
  have huv (u : BXShort L) : (∑ v : BXShort L, ‖kernel r (bxCast r (bxDiff u v))‖) ≤
      ∑ h ∈ bxBox (L-1), ‖kernel r (bxCast r h)‖ := by
    apply sum_le_sum_of_injOn (bxDiff u)
    · intro v hv a ha he
      funext i
      apply Fin.ext
      have hh := congrFun he i
      change ((u i).val:ℤ)-(v i).val = ((u i).val:ℤ)-(a i).val at hh
      omega
    · intro x hx
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
      apply bxBox_mem.mpr
      intro i
      have hu := (u i).isLt
      have hv := (v i).isLt
      dsimp [bxDiff]
      omega
    · intro v hv; rfl
    · intro x hx hx'; exact norm_nonneg _
  calc
    _ ≤ ∑ u : BXShort L, ∑ v : BXShort L, ‖kernel r (bxCast r (bxDiff u v))‖ := bxWeight_total r L
    _ ≤ ∑ _u : BXShort L, ∑ h ∈ bxBox (L-1), ‖kernel r (bxCast r h)‖ := sum_le_sum fun u _ => huv u
    _ = _ := by simp [BXShort]

end S24Cone
end

end BXFejerPart

section BXMediumPart

noncomputable section
open Finset Real
open scoped Classical
namespace S24Cone

def bxConstant : ℝ := 324*513*32^4

def bxGrowth (D : ℕ) : ℝ := 18*(D:ℝ)^5

lemma bxGrowth_ge (D : ℕ) (hD : 1 ≤ D) : (D:ℝ) ≤ bxGrowth D := by
  have hD' : (1:ℝ) ≤ D := by exact_mod_cast hD
  have h := pow_le_pow_right₀ hD' (by decide : 1 ≤ 5)
  simp only [pow_one] at h
  unfold bxGrowth
  nlinarith [show 0 ≤ (D:ℝ)^5 by positivity]

lemma bxGrowth_pos (D : ℕ) (hD : 1 ≤ D) : 0 < bxGrowth D := by
  have hD' : (0:ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  unfold bxGrowth; positivity

lemma bxMedium {D : ℕ} {B : BXBad} (hD : 1 ≤ D) (hl : bxLocalData D B) {r P : ℕ}
    (hr : Squarefree r) (hP : 1 ≤ P) (hmed : (r:ℝ)^(5/8:ℝ) ≤ P) :
    (bxEnergy r P:ℝ) ≤ bxConstant * bxGrowth D ^ r.primeFactors.card * (P:ℝ)^4/r := by
  have : NeZero r := ⟨hr.ne_zero⟩
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr.ne_zero
  have hp0 : 0 < (P:ℝ) := by exact_mod_cast hP
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast Nat.pos_of_ne_zero hr.ne_zero
  have hK : 0 < bxGrowth D := bxGrowth_pos D hD
  by_cases hsmall : P ≤ r
  · let Q := ⌊(r:ℝ)/(32*P)⌋₊
    let L := Q+1
    have hL : 0 < L := by simp [L]
    have hL0 : 0 < (L:ℝ) := by exact_mod_cast hL
    have hQlo : (Q:ℝ) ≤ (r:ℝ)/(32*P) := Nat.floor_le (by positivity)
    have hLhi : (r:ℝ)/(32*P) ≤ L := by
      have h := Nat.lt_floor_add_one ((r:ℝ)/(32*P))
      dsimp [L,Q]
      push_cast
      linarith
    have hQeq : L-1 = Q := by simp [L]
    have hwide : 32*((L-1:ℕ):ℝ)*P ≤ r := by
      rw [hQeq]
      have hh := (le_div_iff₀ (show 0 < (32:ℝ)*P by positivity)).mp hQlo
      nlinarith only [hh]
    have hQr : (Q:ℝ) ≤ (r:ℝ)^(3/8:ℝ) := by
      apply hQlo.trans
      apply (div_le_iff₀ (show 0 < (32:ℝ)*P by positivity)).mpr
      have hh : (r:ℝ) = (r:ℝ)^(3/8:ℝ)*(r:ℝ)^(5/8:ℝ) := by rw [← rpow_add hr0]; norm_num
      calc
        _ = (r:ℝ)^(3/8:ℝ)*(r:ℝ)^(5/8:ℝ) := hh
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hmed, show 0 ≤ (P:ℝ) by positivity]) (by positivity)
    have hM : (1+2*(P:ℝ)/r)^4 ≤ 81 := by
      have h1 : (P:ℝ)/r ≤ 1 := (div_le_one hr0).mpr (by exact_mod_cast hsmall)
      calc
        _ ≤ (3:ℝ)^4 := pow_le_pow_left₀ (by positivity) (by rw [mul_div_assoc]; linarith only [h1]) _
        _ = _ := by norm_num
    have hE := bxEnergy_weight (r := r) (P := P) (Nat.pos_of_ne_zero hr.ne_zero) ((L:ℝ)^8/4) (by positivity)
      (bxWeight r L) (fun _ => sq_nonneg _) (bxWeight_low hL hwide)
    have hF := bxWeight_complete r L hL
    have hC := bxKernel_sum hD hl hr hQr
    rw [hQeq] at hF
    have hS0 : 0 ≤ ∑ z : Vec (ZMod r), if hit z then bxWeight r L z else 0 :=
      sum_nonneg fun z _ => by split_ifs; exact sq_nonneg _; exact le_rfl
    have hE' : (bxEnergy r P:ℝ)*((L:ℝ)^8/4) ≤ 81*((L:ℝ)^4*(513*bxGrowth D^r.primeFactors.card*(r:ℝ)^3)) :=
      hE.trans ((mul_le_mul_of_nonneg_right hM hS0).trans
        (mul_le_mul_of_nonneg_left (hF.trans (mul_le_mul_of_nonneg_left hC (by positivity))) (by norm_num)))
    have hE'' : (bxEnergy r P:ℝ) ≤ 324*513*bxGrowth D^r.primeFactors.card*(r:ℝ)^3/(L:ℝ)^4 := by
      apply (le_div_iff₀ (show 0 < (L:ℝ)^4 by positivity)).mpr
      apply (mul_le_mul_iff_of_pos_right (show 0 < (L:ℝ)^4 by positivity)).mp
      nlinarith only [hE']
    have hratio : 1/(L:ℝ) ≤ 32*(P:ℝ)/r := by
      apply (div_le_div_iff₀ hL0 hr0).mpr
      have hh := (div_le_iff₀ (show 0 < (32:ℝ)*P by positivity)).mp hLhi
      simpa [mul_comm,mul_left_comm,mul_assoc] using hh
    calc
      _ ≤ _ := hE''
      _ = (324*513*bxGrowth D^r.primeFactors.card*(r:ℝ)^3)*(1/(L:ℝ))^4 := by ring
      _ ≤ (324*513*bxGrowth D^r.primeFactors.card*(r:ℝ)^3)*(32*(P:ℝ)/r)^4 := by
        gcongr
      _ = _ := by unfold bxConstant; field_simp
  · have hpr : 1 ≤ (P:ℝ)/r := (le_div_iff₀ hr0).mpr (by rw [one_mul]; exact_mod_cast (le_of_not_ge hsmall : r ≤ P))
    have hM : (1+2*(P:ℝ)/r)^4 ≤ (3*(P:ℝ)/r)^4 := by
      apply pow_le_pow_left₀ (by positivity)
      rw [mul_div_assoc, mul_div_assoc]
      linarith only [hpr]
    have hDle := pow_le_pow_left₀ (show 0 ≤ (D:ℝ) by positivity) (bxGrowth_ge D hD) r.primeFactors.card
    calc
      _ ≤ (1+2*(P:ℝ)/r)^4*((D:ℝ)^r.primeFactors.card*(r:ℝ)^3) := bxEnergy_crude hl hr
      _ ≤ (3*(P:ℝ)/r)^4*(bxGrowth D^r.primeFactors.card*(r:ℝ)^3) := by gcongr
      _ = 81 * (bxGrowth D^r.primeFactors.card*(P:ℝ)^4/r) := by field_simp; ring
      _ ≤ _ := by
        rw [show bxConstant*bxGrowth D^r.primeFactors.card*(P:ℝ)^4/r = bxConstant*(bxGrowth D^r.primeFactors.card*(P:ℝ)^4/r) by ring]
        exact mul_le_mul_of_nonneg_right (by norm_num [bxConstant]) (by positivity)

end S24Cone
end

end BXMediumPart

section BXDivisorPart

-- Divisor bound adapted from the verified QuarticEqualGapDivisors namespace in
-- Conjectures.Cuts.Taskaff37cc2582121318628cf4b (community proof by p60src, commit 1dd3020490371cf78a8c53dbd2588c7a6f093b2d).
noncomputable section
open Finset Real
open scoped Classical
namespace S24Cone

private lemma bxDivisorFactorLe {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hK : (2 : ℝ) ^ (1 / ε) ≤ K)
    {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (a : ℝ) + 1 ≤
      (if p < K then max 1 (1 / ((2 : ℝ) ^ ε - 1)) else 1) * ((p : ℝ) ^ ε) ^ a := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  split_ifs with hpK
  · set b : ℝ := (2 : ℝ) ^ ε with hb
    have hb1 : 1 < b := Real.one_lt_rpow (by norm_num) hε
    have hbp : b ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by norm_num) hp2 hε.le
    set M := max 1 (1 / (b - 1)) with hM
    have hM1 : 1 ≤ M := le_max_left _ _
    have hb' : 0 < b - 1 := by linarith
    have hMb : 1 ≤ M * (b - 1) := by
      have h1 : 1 / (b - 1) ≤ M := le_max_right _ _
      calc (1 : ℝ) = 1 / (b - 1) * (b - 1) := by field_simp
        _ ≤ M * (b - 1) := by gcongr
    have hbern : 1 + (a : ℝ) * (b - 1) ≤ b ^ a := by
      have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ b - 1 by linarith) a
      simpa using h
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    calc (a : ℝ) + 1 ≤ M * (1 + a * (b - 1)) := by
          nlinarith [mul_nonneg ha (sub_nonneg.mpr hMb)]
      _ ≤ M * b ^ a := by gcongr
      _ ≤ M * ((p : ℝ) ^ ε) ^ a := by gcongr
  · have hpK' : K ≤ p := not_lt.mp hpK
    have h2 : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
        _ ≤ (p : ℝ) ^ ε := by
            apply Real.rpow_le_rpow (by positivity) _ hε.le
            exact hK.trans (by exact_mod_cast hpK')
    calc (a : ℝ) + 1 ≤ 2 ^ a := by
          have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 by norm_num) a
          norm_num at h
          linarith
      _ ≤ ((p : ℝ) ^ ε) ^ a := by gcongr
      _ = 1 * ((p : ℝ) ^ ε) ^ a := (one_mul _).symm

/-- The divisor bound `τ(n) ≪_ε n^ε`. -/
theorem bxDivisorBound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  set K : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊
  have hK : (2 : ℝ) ^ (1 / ε) ≤ K := Nat.le_ceil _
  set M : ℝ := max 1 (1 / ((2 : ℝ) ^ ε - 1)) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  refine ⟨M ^ K, by positivity, fun n hn => ?_⟩
  set g : ℕ → ℝ := fun p => if p < K then M else 1 with hg
  have hτ : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    rw [Nat.card_divisors hn]
    push_cast
    rfl
  have hn' : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ (n.factorization p) := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
    push_cast
    rw [← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Real.rpow_pow_comm (by positivity)]
  have hgK : ∏ p ∈ n.primeFactors, g p ≤ M ^ K := by
    have h1 : ∏ p ∈ n.primeFactors, g p = M ^ (n.primeFactors.filter (· < K)).card := by
      simp only [hg]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rw [h1]
    apply pow_le_pow_right₀ hM1
    calc (n.primeFactors.filter (· < K)).card ≤ (Finset.range K).card := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_filter] at hp
          simpa using hp.2
      _ = K := Finset.card_range K
  calc (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := hτ
    _ ≤ ∏ p ∈ n.primeFactors, (g p * ((p : ℝ) ^ ε) ^ (n.factorization p)) := by
        apply Finset.prod_le_prod₀ (fun p _ => by positivity)
        intro p hp
        exact bxDivisorFactorLe hε hK (Nat.prime_of_mem_primeFactors hp) _
    _ = (∏ p ∈ n.primeFactors, g p) * (n : ℝ) ^ ε := by rw [Finset.prod_mul_distrib, hn']
    _ ≤ M ^ K * (n : ℝ) ^ ε := by gcongr


lemma bxOmegaBound (K δ : ℝ) (hK : 1 ≤ K) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, Squarefree r → K^r.primeFactors.card ≤ C*(r:ℝ)^δ := by
  let M : ℕ := ⌈K^(1/δ:ℝ)⌉₊
  have hM : K^(1/δ:ℝ) ≤ M := Nat.le_ceil _
  have hK0 : 0 < K := by linarith
  refine ⟨K^M, by positivity, ?_⟩
  intro r hr
  let g (p : ℕ) := if p < M then K else 1
  have hg (p : ℕ) : 1 ≤ g p := by unfold g; split_ifs <;> linarith
  have hpbound (p : ℕ) (hp : p ∈ r.primeFactors) : K ≤ g p*(p:ℝ)^δ := by
    have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
    by_cases h : p < M
    · simp [g,h]
      exact le_mul_of_one_le_right hK0.le (one_le_rpow hp1 hδ.le)
    · simp [g,h]
      calc
        _ = (K^(1/δ:ℝ))^δ := by rw [← rpow_mul hK0.le, one_div_mul_cancel hδ.ne', rpow_one]
        _ ≤ _ := rpow_le_rpow (by positivity) (hM.trans (by exact_mod_cast le_of_not_gt h)) hδ.le
  have hG : ∏ p ∈ r.primeFactors, g p ≤ K^M := by
    have hEq : (∏ p ∈ r.primeFactors, g p) = K^(r.primeFactors.filter (· < M)).card := by
      unfold g
      rw [prod_ite,prod_const_one,mul_one,prod_const]
    rw [hEq]
    apply pow_le_pow_right₀ hK
    have hsub : r.primeFactors.filter (· < M) ⊆ range M := fun p hp => mem_range.mpr (mem_filter.mp hp).2
    exact (card_le_card hsub).trans_eq (card_range M)
  calc
    _ = ∏ _p ∈ r.primeFactors, K := (prod_const _).symm
    _ ≤ ∏ p ∈ r.primeFactors, g p*(p:ℝ)^δ := Finset.prod_le_prod₀ (fun _ _ => hK0.le) hpbound
    _ = (∏ p ∈ r.primeFactors, g p)*(r:ℝ)^δ := by
      rw [prod_mul_distrib,Real.finsetProd_rpow _ _ (fun p _ => by positivity),← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hr]
    _ ≤ _ := mul_le_mul_of_nonneg_right hG (by positivity)

end S24Cone
end

end BXDivisorPart

section BXAmplifyPart

-- Homogeneity of the congruence and a divisor bound for the dilation fibers.
noncomputable section
open Finset Real
open scoped Classical
namespace S24Cone

def bxDilate (k : ℕ) (x : Vec ℤ) : Vec ℤ := fun i => (k:ℤ)*x i

def bxSolutions (r P : ℕ) : Finset (Vec ℤ) := (bxBox P).filter fun x => hit (bxCast r x)

lemma bxEnergy_eq (r P : ℕ) : bxEnergy r P = (bxSolutions r P).card := rfl

lemma bxSolutions_zero (r P : ℕ) : (0 : Vec ℤ) ∈ bxSolutions r P := by
  apply mem_filter.mpr
  refine ⟨bxBox_mem.mpr (fun i => by simp),?_⟩
  simp [hit,form,bxCast]

lemma bxDilate_hit (r k : ℕ) (x : Vec ℤ) (hx : hit (bxCast r x)) :
    hit (bxCast r (bxDilate k x)) := by
  have hform (a b : ZMod r) : form ((k:ZMod r)*a) ((k:ZMod r)*b) = (k:ZMod r)^4*form a b := by
    unfold form; ring
  unfold hit at hx ⊢
  change form ((bxCast r (bxDilate k x)) 0) ((bxCast r (bxDilate k x)) 1) = _
  simp only [bxCast, bxDilate, Int.cast_mul, Int.cast_natCast,hform]
  exact congrArg (fun t : ZMod r => (k:ZMod r)^4*t) hx

lemma bxDilate_mem {r P J k : ℕ} (hk : k ≤ J) (x : Vec ℤ) (hx : x ∈ bxSolutions r P) :
    bxDilate k x ∈ bxSolutions r (J*P) := by
  obtain ⟨hbox,hmod⟩ := mem_filter.mp hx
  apply mem_filter.mpr
  refine ⟨bxBox_mem.mpr ?_, bxDilate_hit r k x hmod⟩
  intro i
  obtain ⟨hl,hu⟩ := bxBox_mem.mp hbox i
  have hk' : (k:ℤ) ≤ J := by exact_mod_cast hk
  have hk0 : 0 ≤ (k:ℤ) := by positivity
  have hp0 : 0 ≤ (P:ℤ) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hl hk0
  have h2 := mul_le_mul_of_nonneg_left hu hk0
  have h3 := mul_le_mul_of_nonneg_right hk' hp0
  unfold bxDilate
  push_cast
  constructor <;> linarith only [h1,h2,h3]

lemma bxDilate_ne_zero {k : ℕ} (hk : 0 < k) {x : Vec ℤ} (hx : x ≠ 0) : bxDilate k x ≠ 0 := by
  intro h
  apply hx
  funext i
  have hi := congrFun h i
  change (k:ℤ)*x i = 0 at hi
  exact (mul_eq_zero.mp hi).resolve_left (by exact_mod_cast hk.ne')

lemma bxDilate_fiber {r P J : ℕ} (δ C : ℝ) (hδ : 0 < δ) (hC : 0 < C)
    (hdiv : ∀ n : ℕ, n ≠ 0 → (n.divisors.card:ℝ) ≤ C*(n:ℝ)^δ)
    (y : Vec ℤ) (hy : y ∈ bxSolutions r (J*P)) :
    let U := (Icc 1 J : Finset ℕ) ×ˢ (bxSolutions r P).erase 0
    (((U.filter (fun kx => bxDilate kx.1 kx.2 = y)).card):ℝ) ≤ C*((J*P:ℕ):ℝ)^δ := by
  intro U
  let V := U.filter (fun kx => bxDilate kx.1 kx.2 = y)
  change (V.card:ℝ) ≤ _
  by_cases hV : V.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty] at hV
    rw [hV,card_empty,Nat.cast_zero]
    positivity
  obtain ⟨kx,hkx⟩ := hV
  have hkxU := (mem_filter.mp hkx).1
  have hk := (mem_Icc.mp (mem_product.mp hkxU).1).1
  have hx := (mem_erase.mp (mem_product.mp hkxU).2).1
  have hne : y ≠ 0 := (mem_filter.mp hkx).2 ▸ bxDilate_ne_zero (by omega) hx
  obtain ⟨i,hi⟩ : ∃ i, y i ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  let m := (y i).natAbs
  have hm : m ≠ 0 := (Int.natAbs_pos.mpr hi).ne'
  have hmle : m ≤ J*P := by
    obtain ⟨hl,hu⟩ := bxBox_mem.mp (mem_filter.mp hy).1 i
    dsimp [m]
    omega
  have hcard : V.card ≤ m.divisors.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro kx hkx
      have he := congrFun (mem_filter.mp hkx).2 i
      change (kx.1:ℤ)*kx.2 i = y i at he
      have hd : kx.1 ∣ m := by
        unfold m
        rw [← he, Int.natAbs_mul, Int.natAbs_natCast]
        exact dvd_mul_right _ _
      exact Nat.mem_divisors.mpr ⟨hd,hm⟩
    · intro a ha b hb hab
      have hk1 := (mem_Icc.mp (mem_product.mp (mem_filter.mp ha).1).1).1
      have hh := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
      apply Prod.ext hab
      funext j
      have hj := congrFun hh j
      change (a.1:ℤ)*a.2 j = (b.1:ℤ)*b.2 j at hj
      rw [← hab] at hj
      exact mul_left_cancel₀ (by exact_mod_cast (by omega : a.1 ≠ 0)) hj
  calc
    _ ≤ (m.divisors.card:ℝ) := Nat.cast_le.mpr hcard
    _ ≤ C*(m:ℝ)^δ := hdiv m hm
    _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) (by exact_mod_cast hmle) hδ.le) hC.le

lemma bxAmplify {r P J : ℕ} (_hJ : 1 ≤ J) (δ C : ℝ) (hδ : 0 < δ) (hC : 0 < C)
    (hdiv : ∀ n : ℕ, n ≠ 0 → (n.divisors.card:ℝ) ≤ C*(n:ℝ)^δ) :
    ((bxEnergy r P:ℝ)-1)*(J:ℝ) ≤ C*((J*P:ℕ):ℝ)^δ*(bxEnergy r (J*P):ℝ) := by
  let U := (Icc 1 J : Finset ℕ) ×ˢ (bxSolutions r P).erase 0
  let T := bxSolutions r (J*P)
  let f (kx : ℕ × Vec ℤ) := bxDilate kx.1 kx.2
  have hmap (kx : ℕ × Vec ℤ) (hkx : kx ∈ U) : f kx ∈ T := by
    obtain ⟨hk,hx⟩ := mem_product.mp hkx
    exact bxDilate_mem (mem_Icc.mp hk).2 kx.2 (mem_erase.mp hx).2
  have hcard : (U.card:ℝ) = ((bxEnergy r P:ℝ)-1)*(J:ℝ) := by
    unfold U
    rw [card_product, Nat.card_Icc, Nat.add_sub_cancel, card_erase_of_mem (bxSolutions_zero r P), ← bxEnergy_eq]
    push_cast [Nat.cast_sub (show 1 ≤ bxEnergy r P from Finset.card_pos.mpr ⟨0,bxSolutions_zero r P⟩)]
    ring
  calc
    _ = (U.card:ℝ) := hcard.symm
    _ = ∑ y ∈ T, ((U.filter (fun kx => f kx = y)).card:ℝ) := by rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise hmap]
    _ ≤ ∑ _y ∈ T, C*((J*P:ℕ):ℝ)^δ := sum_le_sum fun y hy => bxDilate_fiber δ C hδ hC hdiv y hy
    _ = _ := by simp [T, bxEnergy_eq]; ring

end S24Cone
end

end BXAmplifyPart

section BXFinishPart

noncomputable section
open Finset Real
open scoped Classical
namespace S24Cone

lemma bxGrowth_one_le {D : ℕ} (hD : 1 ≤ D) : 1 ≤ bxGrowth D :=
  (show (1:ℝ) ≤ D by exact_mod_cast hD).trans (bxGrowth_ge D hD)

lemma bxSmall_box {D : ℕ} {B : BXBad} (hD : 1 ≤ D) (hl : bxLocalData D B)
    (δ Cτ Cω : ℝ) (hδ : 0 < δ) (hτ : 0 < Cτ) (hω : 0 < Cω)
    (htau : ∀ n : ℕ, n ≠ 0 → (n.divisors.card:ℝ) ≤ Cτ*(n:ℝ)^δ)
    {r P : ℕ} (hr : Squarefree r) (hP : 1 ≤ P) (hsmall : (P:ℝ) < (r:ℝ)^(5/8:ℝ))
    (homega : bxGrowth D^r.primeFactors.card ≤ Cω*(r:ℝ)^δ) :
    (bxEnergy r P:ℝ)-1 ≤ (8*2^δ*bxConstant*Cτ*Cω) * (r:ℝ)^(2*δ) * ((P:ℝ)*(r:ℝ)^(7/8:ℝ)) := by
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr.ne_zero
  have hp0 : 0 < (P:ℝ) := by exact_mod_cast hP
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast Nat.pos_of_ne_zero hr.ne_zero
  have hconst : 0 < bxConstant := by norm_num [bxConstant]
  have hK : 0 < bxGrowth D := bxGrowth_pos D hD
  let a := (r:ℝ)^(5/8:ℝ)
  let J := ⌈a/(P:ℝ)⌉₊
  let R := J*P
  have hJlo : a/(P:ℝ) ≤ J := Nat.le_ceil _
  have hJhi : (J:ℝ) < a/(P:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
  have hJ0 : 0 < (J:ℝ) := (by positivity : 0 < a/(P:ℝ)).trans_le hJlo
  have hJ : 1 ≤ J := by exact_mod_cast hJ0
  have hR : 1 ≤ R := Nat.mul_pos hJ hP
  have hRcast : (R:ℝ) = (J:ℝ)*P := by unfold R; push_cast; rfl
  have hRlow : a ≤ (R:ℝ) := by rw [hRcast]; exact (div_le_iff₀ hp0).mp hJlo
  have hRhi : (R:ℝ) ≤ 2*a := by
    rw [hRcast]
    have hh := (lt_div_iff₀ hp0).mp (show (J:ℝ)-1 < a/(P:ℝ) by linarith only [hJhi])
    change (P:ℝ) < a at hsmall
    nlinarith only [hh,hsmall]
  have har : a ≤ (r:ℝ) := by
    unfold a
    calc
      _ ≤ (r:ℝ)^(1:ℝ) := rpow_le_rpow_of_exponent_le hr1 (by norm_num)
      _ = _ := rpow_one _
  have hRδ : (R:ℝ)^δ ≤ 2^δ*(r:ℝ)^δ := by
    calc
      _ ≤ (2*(r:ℝ))^δ := rpow_le_rpow (by positivity) (by linarith only [hRhi,har]) hδ.le
      _ = _ := mul_rpow (by norm_num) hr0.le
  have hR3 : (R:ℝ)^3 ≤ 8*(r:ℝ)^(15/8:ℝ) := by
    calc
      _ ≤ (2*a)^3 := pow_le_pow_left₀ (by positivity) hRhi 3
      _ = _ := by
        unfold a
        rw [mul_pow, ← rpow_natCast ((r:ℝ)^(5/8:ℝ)) 3, ← rpow_mul hr0.le]
        norm_num
  have hmedium := bxMedium hD hl hr hR hRlow
  have hamplify := bxAmplify (r := r) (P := P) hJ δ Cτ hδ hτ htau
  change ((bxEnergy r P:ℝ)-1)*(J:ℝ) ≤ Cτ*(R:ℝ)^δ*(bxEnergy r R:ℝ) at hamplify
  have h1 := hamplify.trans (mul_le_mul_of_nonneg_left hmedium (by positivity : 0 ≤ Cτ*(R:ℝ)^δ))
  have h2 : (bxEnergy r P:ℝ)-1 ≤ Cτ*(R:ℝ)^δ*bxConstant*bxGrowth D^r.primeFactors.card*(P:ℝ)*(R:ℝ)^3/r := by
    apply (mul_le_mul_iff_of_pos_right hJ0).mp
    convert h1 using 1
    rw [hRcast]
    ring
  have hrpow : (r:ℝ)^(15/8:ℝ)/r = (r:ℝ)^(7/8:ℝ) := by
    calc
      _ = (r:ℝ)^(15/8:ℝ)/(r:ℝ)^(1:ℝ) := by rw [rpow_one]
      _ = _ := by rw [← rpow_sub hr0]; norm_num
  calc
    _ ≤ _ := h2
    _ ≤ Cτ*(2^δ*(r:ℝ)^δ)*bxConstant*(Cω*(r:ℝ)^δ)*(P:ℝ)*(8*(r:ℝ)^(15/8:ℝ))/r := by gcongr
    _ = (8*2^δ*bxConstant*Cτ*Cω)*((r:ℝ)^δ*(r:ℝ)^δ)*((P:ℝ)*((r:ℝ)^(15/8:ℝ)/r)) := by ring
    _ = _ := by rw [hrpow, ← rpow_add hr0, show δ+δ=2*δ by ring]

lemma bxEnergy_bound (hl : Local) : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ r P : ℕ, Squarefree r → 1 ≤ P →
      (bxEnergy r P:ℝ) ≤ C*(r:ℝ)^ε*((P:ℝ)^4/r+(P:ℝ)*(r:ℝ)^(7/8:ℝ)+(P:ℝ)^2) := by
  obtain ⟨D,B,hD,hB⟩ := bxLocal_choose hl
  intro ε hε
  let δ := ε/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨Cτ,hτ,htau⟩ := bxDivisorBound hδ
  obtain ⟨Cω,hω,homega⟩ := bxOmegaBound (bxGrowth D) δ (bxGrowth_one_le hD) hδ
  let C1 := bxConstant*Cω
  let C2 := 8*2^δ*bxConstant*Cτ*Cω
  have hconst : 0 < bxConstant := by norm_num [bxConstant]
  have hC1 : 0 < C1 := by dsimp [C1]; positivity
  have hC2 : 0 < C2 := by dsimp [C2]; positivity
  refine ⟨C1+C2+1, by positivity, ?_⟩
  intro r P hr hP
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr.ne_zero
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast Nat.pos_of_ne_zero hr.ne_zero
  have hP1 : (1:ℝ) ≤ P := by exact_mod_cast hP
  have hrε : 1 ≤ (r:ℝ)^ε := one_le_rpow hr1 hε.le
  have hPr : 1 ≤ (r:ℝ)^ε*(P:ℝ)^2 := one_le_mul_of_one_le_of_one_le hrε (by nlinarith)
  have hnon1 : 0 ≤ (r:ℝ)^ε*((P:ℝ)^4/r) := by positivity
  have hnon2 : 0 ≤ (r:ℝ)^ε*((P:ℝ)*(r:ℝ)^(7/8:ℝ)) := by positivity
  by_cases h : (r:ℝ)^(5/8:ℝ) ≤ P
  · have hm := bxMedium hD hB hr hP h
    have ho := homega r hr
    have hmain : (bxEnergy r P:ℝ) ≤ C1*(r:ℝ)^ε*((P:ℝ)^4/r) := by
      calc
        _ ≤ bxConstant*bxGrowth D^r.primeFactors.card*(P:ℝ)^4/r := hm
        _ ≤ bxConstant*(Cω*(r:ℝ)^δ)*(P:ℝ)^4/r := by gcongr
        _ = C1*(r:ℝ)^δ*((P:ℝ)^4/r) := by unfold C1; ring
        _ ≤ _ := by gcongr; dsimp [δ]; linarith
    calc
      _ ≤ C1*((r:ℝ)^ε*((P:ℝ)^4/r)) := by linarith only [hmain]
      _ ≤ (C1+C2+1)*((r:ℝ)^ε*((P:ℝ)^4/r)) := by gcongr; linarith
      _ = (C1+C2+1)*(r:ℝ)^ε*((P:ℝ)^4/r) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [show 0 ≤ (P:ℝ)*(r:ℝ)^(7/8:ℝ) by positivity, sq_nonneg (P:ℝ)]
  · have hs := bxSmall_box hD hB δ Cτ Cω hδ hτ hω htau hr hP (lt_of_not_ge h) (homega r hr)
    change (bxEnergy r P:ℝ)-1 ≤ C2*(r:ℝ)^(2*δ)*((P:ℝ)*(r:ℝ)^(7/8:ℝ)) at hs
    rw [show 2*δ=ε by dsimp [δ]; ring] at hs
    have hsum : (bxEnergy r P:ℝ) ≤ C2*((r:ℝ)^ε*((P:ℝ)*(r:ℝ)^(7/8:ℝ))) + (r:ℝ)^ε*(P:ℝ)^2 := by
      linarith only [hs,hPr]
    calc
      _ ≤ _ := hsum
      _ ≤ (C1+C2+1)*((r:ℝ)^ε*((P:ℝ)*(r:ℝ)^(7/8:ℝ))) +
          (C1+C2+1)*((r:ℝ)^ε*(P:ℝ)^2) := by
            apply add_le_add
            · gcongr; linarith
            · exact le_mul_of_one_le_left (by positivity) (by linarith)
      _ ≤ _ := by
        have hh : 0 ≤ (C1+C2+1)*((r:ℝ)^ε*((P:ℝ)^4/r)) := by positivity
        nlinarith only [hh]

private def bxTupleEquiv : Vec ℤ ≃ (ℤ × ℤ) × (ℤ × ℤ) :=
  { toFun := fun x => ((x 0,x 1),(x 2,x 3))
    invFun := fun q => ![q.1.1,q.1.2,q.2.1,q.2.2]
    left_inv := by intro x; funext i; fin_cases i <;> rfl
    right_inv := by rintro ⟨⟨a,b⟩,⟨c,d⟩⟩; rfl }

private def bxFrozenSet (r P : ℕ) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  let box := Icc (-(P:ℤ)) (P:ℤ)
  (((box ×ˢ box) ×ˢ (box ×ˢ box)).filter
    (fun q => (r:ℤ) ∣ (form q.1.1 q.1.2-form q.2.1 q.2.2)))

private lemma bxHit_int (r : ℕ) (x : Vec ℤ) :
    hit (bxCast r x) ↔ (r:ℤ) ∣ (form (x 0) (x 1) - form (x 2) (x 3)) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast [form]
  rw [sub_eq_zero]
  rfl

private lemma bxTuple_mem (r P : ℕ) (x : Vec ℤ) :
    bxTupleEquiv x ∈ bxFrozenSet r P ↔ x ∈ bxSolutions r P := by
  unfold bxFrozenSet bxSolutions
  rw [mem_filter,mem_filter,bxHit_int]
  simp only [bxTupleEquiv, Equiv.coe_fn_mk, mem_product, mem_Icc, bxBox_mem]
  constructor
  · rintro ⟨⟨⟨h0,h1⟩,⟨h2,h3⟩⟩,hmod⟩
    exact ⟨fun i => by fin_cases i <;> assumption,hmod⟩
  · rintro ⟨h,hmod⟩
    exact ⟨⟨⟨h 0,h 1⟩,⟨h 2,h 3⟩⟩,hmod⟩

private lemma bxEnergy_tuple (r P : ℕ) : bxEnergy r P = (bxFrozenSet r P).card := by
  rw [bxEnergy_eq]
  apply Finset.card_bij (fun x _ => bxTupleEquiv x)
  · intro x hx; exact (bxTuple_mem r P x).mpr hx
  · intro x hx y hy he; exact bxTupleEquiv.injective he
  · intro y hy
    refine ⟨bxTupleEquiv.symm y, ?_, bxTupleEquiv.apply_symm_apply y⟩
    apply (bxTuple_mem r P _).mp
    rwa [Equiv.apply_symm_apply]

theorem finish (hl : Local) : (by
  classical
  exact
    let F : ℤ → ℤ → ℤ := fun a b => 577 * a ^ 4 - 2 * a ^ 2 * b ^ 2 + b ^ 4
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (r P : ℕ), 1 ≤ r → 1 ≤ P → Squarefree r → Nat.Coprime r (6 * 577) →
        let box := Finset.Icc (-(P : ℤ)) (P : ℤ)
        let E := (((box ×ˢ box) ×ˢ (box ×ˢ box)).filter
          (fun q => (r : ℤ) ∣ (F q.1.1 q.1.2 - F q.2.1 q.2.2))).card
        (E : ℝ) ≤ C * (r : ℝ) ^ ε *
          ((P : ℝ) ^ 4 / (r : ℝ) + (P : ℝ) * (r : ℝ) ^ ((7 : ℝ) / 8) + (P : ℝ) ^ 2)) := by
  intro F ε hε
  obtain ⟨C,hC,h⟩ := bxEnergy_bound hl ε hε
  refine ⟨C,hC,?_⟩
  intro r P _ hP hr _
  have hh := h r P hr hP
  rw [bxEnergy_tuple] at hh
  exact hh

end S24Cone
end

end BXFinishPart
