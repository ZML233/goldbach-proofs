import Conjectures.Oeis.Sun24ExceptionalSet11Part16.Setup
import Conjectures.Oeis.Sun24ExceptionalSet11Part16.Cone

/-!
# The completed cone at prime powers

At a primitive additive frequency the singular slice vanishes by
translation. Scaling leaves only a plane of possible first digits.
At the other frequencies we count singular slices by dilation.

Proof by allezgavin with Codex (GPT-6.2-Sol).
-/

section XVPowerLiftPart

-- Prime-power cone lifts. Reuses the checked S24Cone cone definitions and homogeneous CRT reductions.
noncomputable section
open Finset
open scoped Classical Real
namespace S24
open S24Cone

def xvG {R : Type 0} [CommRing R] (x : Vec R) : R := form (x 0) (x 1) - form (x 2) (x 3)

def xvGrad {R : Type 0} [CommRing R] (x : Vec R) : Vec R :=
  ![4*x 0*(577*x 0^2-x 1^2), 4*x 1*(x 1^2-x 0^2),
    -(4*x 2*(577*x 2^2-x 3^2)), -(4*x 3*(x 3^2-x 2^2))]

lemma xvHit_iff {R : Type 0} [CommRing R] (x : Vec R) : hit x ↔ xvG x = 0 := sub_eq_zero.symm

lemma xvG_map {R S : Type 0} [CommRing R] [CommRing S] (f : R →+* S) (x : Vec R) :
    f (xvG x) = xvG (fun i => f (x i)) := by simp [xvG,form,map_ofNat]

lemma xvGrad_map {R S : Type 0} [CommRing R] [CommRing S] (f : R →+* S) (x : Vec R) (i : Fin 4) :
    f (xvGrad x i) = xvGrad (fun j => f (x j)) i := by
  fin_cases i <;> simp [xvGrad,map_ofNat]

private lemma xvForm_taylor {R : Type 0} [CommRing R] (a b u v t : R) (ht : t^2=0) :
    form (a+t*u) (b+t*v) = form a b + t*(4*a*(577*a^2-b^2)*u+4*b*(b^2-a^2)*v) := by
  have h3 : t^3=0 := by rw [pow_succ,ht,zero_mul]
  have h4 : t^4=0 := by rw [pow_succ,h3,zero_mul]
  unfold form
  ring_nf
  simp [ht,h3,h4]

lemma xvG_taylor {R : Type 0} [CommRing R] (a b : Vec R) (t : R) (ht : t^2=0) :
    xvG (fun i => a i+t*b i) = xvG a + t*∑ i, xvGrad a i * b i := by
  unfold xvG
  rw [xvForm_taylor _ _ _ _ _ ht,xvForm_taylor _ _ _ _ _ ht,Fin.sum_univ_four]
  simp [xvGrad]
  ring

lemma xvG_scale {R : Type 0} [CommRing R] (a : Vec R) (t : R) :
    xvG (fun i => t*a i) = t^4*xvG a := by unfold xvG form; ring

private lemma xv_grad_pair {K : Type 0} [Field K] (h4 : (4:K) ≠ 0) (h576 : (576:K) ≠ 0)
    (h577 : (577:K) ≠ 0) (a b : K) (h1 : 4*a*(577*a^2-b^2)=0)
    (h2 : 4*b*(b^2-a^2)=0) : a=0 ∧ b=0 := by
  by_cases ha : a=0
  · subst a
    have hb : b=0 := by
      simpa [h4] using h2
    exact ⟨rfl,hb⟩
  · have h1' : 577*a^2-b^2=0 := (mul_eq_zero.mp h1).resolve_left (mul_ne_zero h4 ha)
    by_cases hb : b=0
    · subst b; simp [h577, ha] at h1'
    · have h2' : b^2-a^2=0 := (mul_eq_zero.mp h2).resolve_left (mul_ne_zero h4 hb)
      have hh : (576:K)*a^2=0 := by linear_combination h1'+h2'
      exact (ha (by simpa [h576] using hh)).elim

lemma xvGrad_nonsingular {p : ℕ} [Fact p.Prime] (h4 : (4:ZMod p) ≠ 0)
    (h576 : (576:ZMod p) ≠ 0) (h577 : (577:ZMod p) ≠ 0) (x : Vec (ZMod p)) (hx : x ≠ 0) :
    ∃ i, xvGrad x i ≠ 0 := by
  by_contra! h
  have h0 : 4*x 0*(577*x 0^2-x 1^2)=0 := h 0
  have h1 : 4*x 1*(x 1^2-x 0^2)=0 := h 1
  have h2 : 4*x 2*(577*x 2^2-x 3^2)=0 := neg_eq_zero.mp (h 2)
  have h3 : 4*x 3*(x 3^2-x 2^2)=0 := neg_eq_zero.mp (h 3)
  obtain ⟨ha,hb⟩ := xv_grad_pair h4 h576 h577 _ _ h0 h1
  obtain ⟨hc,hd⟩ := xv_grad_pair h4 h576 h577 _ _ h2 h3
  apply hx
  funext i
  fin_cases i <;> assumption

def xvDigit {m p : ℕ} (a : ZMod m) (b : ZMod p) : ZMod (m*p) := ((a.val + m*b.val : ℕ) : ZMod (m*p))

lemma xvDigit_val {m p : ℕ} [NeZero m] [NeZero p] (a : ZMod m) (b : ZMod p) :
    (xvDigit a b).val = a.val+m*b.val := by
  apply ZMod.val_natCast_of_lt
  calc
    _ < m + m*b.val := Nat.add_lt_add_right a.val_lt _
    _ = m*(b.val+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ b.val_lt

def xvDigitEquiv (m p : ℕ) [NeZero m] [NeZero p] [NeZero (m*p)] :
    ZMod m × ZMod p ≃ ZMod (m*p) :=
  Equiv.ofBijective (fun ab => xvDigit ab.1 ab.2) (by
    apply (Fintype.bijective_iff_injective_and_card _).2
    refine ⟨?_,by simp⟩
    intro a b h
    have hval := congrArg ZMod.val h
    rw [xvDigit_val,xvDigit_val] at hval
    apply Prod.ext
    · apply ZMod.val_injective m
      have hh := congrArg (fun x : ℕ => x % m) hval
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.1.val_lt, Nat.mod_eq_of_lt b.1.val_lt] using hh
    · apply ZMod.val_injective p
      have hh := congrArg (fun x : ℕ => x / m) hval
      have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
      simpa [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt a.1.val_lt, Nat.div_eq_of_lt b.1.val_lt] using hh)

def xvDigitVec {m p : ℕ} (a : Vec (ZMod m)) (b : Vec (ZMod p)) : Vec (ZMod (m*p)) :=
  fun i => xvDigit (a i) (b i)

def xvDigitVecEquiv (m p : ℕ) [NeZero m] [NeZero p] [NeZero (m*p)] :
    Vec (ZMod m) × Vec (ZMod p) ≃ Vec (ZMod (m*p)) :=
  { toFun := fun ab => xvDigitVec ab.1 ab.2
    invFun := fun x => (fun i => ((xvDigitEquiv m p).symm (x i)).1,
      fun i => ((xvDigitEquiv m p).symm (x i)).2)
    left_inv := by
      intro ab; apply Prod.ext <;> funext i
      · exact congrArg Prod.fst ((xvDigitEquiv m p).symm_apply_apply (ab.1 i,ab.2 i))
      · exact congrArg Prod.snd ((xvDigitEquiv m p).symm_apply_apply (ab.1 i,ab.2 i))
    right_inv := by intro x; funext i; exact (xvDigitEquiv m p).apply_symm_apply (x i) }

lemma xvDigit_red {m p : ℕ} [NeZero m] (a : Vec (ZMod m)) (b : Vec (ZMod p)) :
    bxRed (dvd_mul_right m p) (xvDigitVec a b) = a := by
  funext i
  change ZMod.castHom (dvd_mul_right m p) (ZMod m) (((a i).val+m*(b i).val:ℕ):ZMod (m*p)) = _
  rw [map_natCast,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero,ZMod.natCast_zmod_val]

lemma xvDigit_red_prime {m p : ℕ} [NeZero m] (hp : p ∣ m) (a : Vec (ZMod m)) (b : Vec (ZMod p)) :
    bxRed (dvd_mul_left p m) (xvDigitVec a b) = bxRed hp a := by
  funext i
  change ZMod.castHom (dvd_mul_left p m) (ZMod p) (((a i).val+m*(b i).val:ℕ):ZMod (m*p)) = ZMod.castHom hp (ZMod p) (a i)
  rw [map_natCast,Nat.cast_add,Nat.cast_mul,(ZMod.natCast_eq_zero_iff _ _).mpr hp,zero_mul,add_zero]
  conv_rhs => rw [← ZMod.natCast_zmod_val (a i),map_natCast]

lemma xvDigit_taylor {m p : ℕ} (hp : p ∣ m) (a : Vec (ZMod m)) (b : Vec (ZMod p)) :
    xvG (xvDigitVec a b) = xvG (fun i => ((a i).val:ZMod (m*p))) +
      (m:ZMod (m*p))*∑ i, xvGrad (fun i => ((a i).val:ZMod (m*p))) i * ((b i).val:ZMod (m*p)) := by
  have hz : (m:ZMod (m*p))^2=0 := by
    rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff,pow_two]
    exact Nat.mul_dvd_mul_left _ hp
  change xvG (fun i => (((a i).val+m*(b i).val:ℕ):ZMod (m*p))) = _
  push_cast
  exact xvG_taylor _ _ _ hz

-- Multiplication by m embeds the additive residue group modulo p into the product modulus.
lemma xvCancel_m {m p : ℕ} [NeZero m] [NeZero (m*p)] (z : ZMod (m*p))
    (h : (m:ZMod (m*p))*z = 0) : ZMod.castHom (dvd_mul_left p m) (ZMod p) z = 0 := by
  rw [← ZMod.natCast_zmod_val z, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h
  rw [← ZMod.natCast_zmod_val z,map_natCast,ZMod.natCast_eq_zero_iff]
  exact (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero (NeZero.ne m))).mp h

end S24
end

end XVPowerLiftPart

section XVPowerCountPart

noncomputable section
open Finset
open scoped Classical Real
namespace S24
open S24Cone

lemma xvHit_red {m n : ℕ} (hd : m ∣ n) {x : Vec (ZMod n)} (hx : hit x) : hit (bxRed hd x) := by
  rw [xvHit_iff] at hx ⊢
  change xvG (fun i => ZMod.castHom hd (ZMod m) (x i)) = 0
  rw [← xvG_map,hx,map_zero]

def xvDigitHits {m : ℕ} (p : ℕ) [NeZero p] (a : Vec (ZMod m)) : Finset (Vec (ZMod p)) :=
  univ.filter fun b => hit (xvDigitVec a b)

lemma xvDigit_count {m p : ℕ} [NeZero m] [Fact p.Prime] [NeZero (m*p)]
    (hpm : p ∣ m) (h4 : (4:ZMod p) ≠ 0) (h576 : (576:ZMod p) ≠ 0) (h577 : (577:ZMod p) ≠ 0)
    (a : Vec (ZMod m)) (ha : bxRed hpm a ≠ 0) : (xvDigitHits p a).card ≤ p^3 := by
  obtain ⟨i,hi⟩ := xvGrad_nonsingular h4 h576 h577 (bxRed hpm a) ha
  let f (b : Vec (ZMod p)) : Fin 3 → ZMod p := fun j => b (i.succAbove j)
  have hcard : (xvDigitHits p a).card ≤ (univ : Finset (Fin 3 → ZMod p)).card := by
    apply card_le_card_of_injOn f
    · intro _ _; exact mem_univ _
    · intro b hb c hc he
      have hb' : xvG (xvDigitVec a b)=0 :=  (xvHit_iff _).mp ((mem_filter.mp hb).2)

      -- The two digit sums have equal reductions because their product with m is zero.
      have hc' : xvG (xvDigitVec a c)=0 := (xvHit_iff _).mp (mem_filter.mp hc).2
      rw [xvDigit_taylor hpm] at hb' hc'
      let A : Vec (ZMod (m*p)) := fun j => (a j).val
      let U (b : Vec (ZMod p)) : ZMod (m*p) := ∑ j, xvGrad A j * ((b j).val:ZMod (m*p))
      have hzero : (m:ZMod (m*p))*(U b-U c)=0 := by
        change xvG A + (m:ZMod (m*p))*U b = 0 at hb'
        change xvG A + (m:ZMod (m*p))*U c = 0 at hc'
        linear_combination hb' - hc'
      let red := ZMod.castHom (dvd_mul_left p m) (ZMod p)
      have hA : (fun j => red (A j)) = bxRed hpm a := by
        funext j
        change ZMod.castHom (dvd_mul_left p m) (ZMod p) ((a j).val:ZMod (m*p)) = ZMod.castHom hpm (ZMod p) (a j)
        rw [map_natCast]
        conv_rhs => rw [← ZMod.natCast_zmod_val (a j),map_natCast]
      have hU (b : Vec (ZMod p)) : red (U b) = ∑ j, xvGrad (bxRed hpm a) j*b j := by
        unfold U
        simp only [map_sum,map_mul,xvGrad_map,hA,red,map_natCast,ZMod.natCast_zmod_val]
      have hred : red (U b-U c)=0 := xvCancel_m _ hzero
      rw [map_sub,hU,hU,sub_eq_zero] at hred
      have hother : ∀ j : Fin 4, j ≠ i → b j = c j := by
        intro j hj
        obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
        exact congrFun he k
      have hs : (∑ j ∈ (univ : Finset (Fin 4)).erase i, xvGrad (bxRed hpm a) j*b j) =
          ∑ j ∈ (univ : Finset (Fin 4)).erase i, xvGrad (bxRed hpm a) j*c j := by
        exact sum_congr rfl fun j hj => by rw [hother j (mem_erase.mp hj).1]
      rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i), hs] at hred
      have hei : b i = c i := mul_left_cancel₀ hi (add_right_cancel hred)
      funext j
      by_cases hj : j = i
      · simpa [hj] using hei
      · exact hother j hj
  simpa [Fintype.card_fun,ZMod.card] using hcard

def xvSlice (p m : ℕ) [NeZero m] (a : Vec (ZMod p)) : Finset (Vec (ZMod m)) :=
  univ.filter fun x => hit x ∧ (fun i => (ZMod.cast (x i) : ZMod p)) = a

lemma xvSlice_mem {p m : ℕ} [NeZero m] (hd : p ∣ m) (a : Vec (ZMod p)) (x : Vec (ZMod m)) :
    x ∈ xvSlice p m a ↔ hit x ∧ bxRed hd x = a := by
  simp only [xvSlice,mem_filter,mem_univ,true_and]
  rfl

lemma xvSlice_step {p m : ℕ} [NeZero m] [Fact p.Prime] [NeZero (m*p)]
    (hd : p ∣ m) (h4 : (4:ZMod p) ≠ 0) (h576 : (576:ZMod p) ≠ 0) (h577 : (577:ZMod p) ≠ 0)
    (a : Vec (ZMod p)) (ha : a ≠ 0) :
    (xvSlice p (m*p) a).card ≤ (xvSlice p m a).card * p^3 := by
  let f := bxRed (dvd_mul_right m p)
  let X := xvSlice p (m*p) a
  let Y := xvSlice p m a
  have hmap (x : Vec (ZMod (m*p))) (hx : x ∈ X) : f x ∈ Y := by
    obtain ⟨hh,he⟩ := (xvSlice_mem (dvd_mul_left p m) a x).mp hx
    apply (xvSlice_mem hd a (f x)).mpr
    refine ⟨xvHit_red _ hh,?_⟩
    dsimp [f]
    rw [bxRed_trans hd (dvd_mul_right m p)]
    exact he
  let e := xvDigitVecEquiv m p
  have hx (x : Vec (ZMod (m*p))) : xvDigitVec (e.symm x).1 (e.symm x).2 = x := e.apply_symm_apply x
  have hlow (x : Vec (ZMod (m*p))) : f x = (e.symm x).1 := by
    conv_lhs => rw [← hx x]
    exact xvDigit_red _ _
  have hfiber (y : Vec (ZMod m)) (hy : y ∈ Y) : (X.filter (fun x => f x = y)).card ≤ p^3 := by
    have hyred := (xvSlice_mem hd a y).mp hy
    have hc : (X.filter (fun x => f x = y)).card ≤ (xvDigitHits p y).card := by
      apply card_le_card_of_injOn (fun x => (e.symm x).2)
      · intro x hx'
        obtain ⟨hxX,hxy⟩ := mem_filter.mp hx'
        have hxy' : (e.symm x).1 = y := (hlow x).symm.trans hxy
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        rw [← hxy',hx]
        exact ((xvSlice_mem (dvd_mul_left p m) a x).mp hxX).1
      · intro x hx' z hz' he
        have h1 := ((hlow x).symm.trans (mem_filter.mp hx').2).trans
          (((hlow z).symm.trans (mem_filter.mp hz').2).symm)
        exact e.symm.injective (Prod.ext h1 he)
    exact hc.trans (xvDigit_count hd h4 h576 h577 y (by rwa [hyred.2]))
  change X.card ≤ Y.card*p^3
  rw [card_eq_sum_card_fiberwise hmap]
  exact (sum_le_sum hfiber).trans_eq (by simp)

lemma xvSlice_card_congr {p m n : ℕ} [NeZero m] [NeZero n] (h : m=n) (a : Vec (ZMod p)) :
    (xvSlice p m a).card = (xvSlice p n a).card := by subst n; rfl

lemma xvSlice_bound {p : ℕ} [Fact p.Prime] (h4 : (4:ZMod p) ≠ 0)
    (h576 : (576:ZMod p) ≠ 0) (h577 : (577:ZMod p) ≠ 0) (a : Vec (ZMod p)) (ha : a ≠ 0) (k : ℕ) :
    (xvSlice p (p^(k+1)) a).card ≤ p^(3*k) := by
  induction k with
  | zero =>
    rw [xvSlice_card_congr (by simp : p^(0+1) = p) a]
    simp only [mul_zero,pow_zero]
    have hsub : xvSlice p p a ⊆ {a} := by
      intro x hx
      exact mem_singleton.mpr (by simpa [bxRed_self] using ((xvSlice_mem (dvd_refl p) a x).mp hx).2)
    simpa using card_le_card hsub
  | succ k ih =>
    rw [xvSlice_card_congr (pow_succ p (k+1)) a]
    exact (xvSlice_step (dvd_pow_self p (by omega : k+1 ≠ 0)) h4 h576 h577 a ha).trans
      (by
        calc
          _ ≤ p^(3*k)*p^3 := Nat.mul_le_mul_right _ ih
          _ = _ := by rw [← pow_add]; congr 1)

end S24
end

end XVPowerCountPart

section XVPowerCancelPart

-- Character cancellation on a residue slice by translations at the top p-adic digit.
noncomputable section
open Finset
open scoped Classical Real
namespace S24
open S24Cone

def xvDot {R : Type 0} [CommRing R] (a b : Vec R) : R := ∑ i, a i*b i

lemma xvEuler {R : Type 0} [CommRing R] (x : Vec R) : xvDot (xvGrad x) x = 4*xvG x := by
  unfold xvDot xvG form
  rw [Fin.sum_univ_four]
  simp [xvGrad]
  ring

lemma xvDot_map {R S : Type 0} [CommRing R] [CommRing S] (f : R →+* S) (x y : Vec R) :
    f (xvDot x y) = xvDot (fun i => f (x i)) (fun i => f (y i)) := by simp [xvDot]

lemma xvCancel_m_iff {m p : ℕ} [NeZero m] [NeZero (m*p)] (z : ZMod (m*p)) :
    (m:ZMod (m*p))*z = 0 ↔ ZMod.castHom (dvd_mul_left p m) (ZMod p) z = 0 := by
  constructor
  · exact xvCancel_m z
  · intro h
    rw [← ZMod.natCast_zmod_val z,map_natCast,ZMod.natCast_eq_zero_iff] at h
    rw [← ZMod.natCast_zmod_val z,← Nat.cast_mul,ZMod.natCast_eq_zero_iff]
    exact Nat.mul_dvd_mul_left _ h

private lemma xvCharNat (q k : ℕ) [NeZero q] :
    ZMod.stdAddChar (k:ZMod q) = Complex.exp (2*(π:ℂ)*Complex.I*k/q) := by
  rw [← Int.cast_natCast,ZMod.stdAddChar_coe]
  push_cast; rfl

lemma xvChar_m {m p : ℕ} [NeZero m] [NeZero p] [NeZero (m*p)] (z : ZMod (m*p)) :
    ZMod.stdAddChar ((m:ZMod (m*p))*z) = ZMod.stdAddChar (ZMod.castHom (dvd_mul_left p m) (ZMod p) z) := by
  rw [← ZMod.natCast_zmod_val z, ← Nat.cast_mul]
  rw [map_natCast (ZMod.castHom (dvd_mul_left p m) (ZMod p)),xvCharNat,xvCharNat]
  push_cast
  congr 1
  have hm : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hp : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  field_simp

def xvSliceSum (p q : ℕ) [NeZero q] (h : Vec (ZMod q)) (a : Vec (ZMod p)) : ℂ :=
  ∑ x ∈ xvSlice p q a, ZMod.stdAddChar (xvDot h x)

lemma xvKernel_slices {p q : ℕ} [NeZero p] [NeZero q] (hd : p ∣ q) (h : Vec (ZMod q)) :
    kernel q h = ∑ a : Vec (ZMod p), xvSliceSum p q h a := by
  unfold kernel xvSliceSum
  rw [← sum_filter]
  have he := sum_fiberwise_of_maps_to (s := (univ : Finset (Vec (ZMod q))).filter hit)
    (t := (univ : Finset (Vec (ZMod p)))) (g := bxRed hd) (fun x hx => mem_univ (bxRed hd x))
    (fun x => ZMod.stdAddChar (xvDot h x))
  change (∑ x ∈ (univ : Finset (Vec (ZMod q))).filter hit, ZMod.stdAddChar (xvDot h x)) = _
  rw [← he]
  apply sum_congr rfl
  intro a ha
  congr 1
  ext x
  simp only [mem_filter,mem_univ,true_and,xvSlice_mem hd]

lemma xvSliceSum_not_hit {p q : ℕ} [NeZero q] (hd : p ∣ q) (h : Vec (ZMod q))
    (a : Vec (ZMod p)) (ha : ¬hit a) : xvSliceSum p q h a = 0 := by
  have hempty : xvSlice p q a = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨h1,h2⟩ := (xvSlice_mem hd a x).mp hx
    exact ha (h2 ▸ xvHit_red hd h1)
  rw [xvSliceSum,hempty,sum_empty]

lemma xvSliceSum_cancel {m p : ℕ} [NeZero m] [NeZero p] [NeZero (m*p)] (hd : p ∣ m)
    (h : Vec (ZMod (m*p))) (a v : Vec (ZMod p))
    (hg : xvDot (xvGrad a) v = 0) (hh : xvDot (bxRed (dvd_mul_left p m) h) v ≠ 0) :
    xvSliceSum p (m*p) h a = 0 := by
  let red := ZMod.castHom (dvd_mul_left p m) (ZMod p)
  let V : Vec (ZMod (m*p)) := fun i => (v i).val
  let w : Vec (ZMod (m*p)) := fun i => (m:ZMod (m*p))*V i
  have hV : (fun i => red (V i)) = v := by funext i; change red ((v i).val:ZMod (m*p)) = _; rw [map_natCast,ZMod.natCast_zmod_val]
  have hm0 : red (m:ZMod (m*p)) = 0 := by rw [map_natCast]; exact (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hred (x : Vec (ZMod (m*p))) : bxRed (dvd_mul_left p m) (x+w) = bxRed (dvd_mul_left p m) x := by
    funext i
    change red (x i+(m:ZMod (m*p))*V i) = red (x i)
    rw [map_add,map_mul,hm0,zero_mul,add_zero]
  have hmsq : (m:ZMod (m*p))^2=0 := by
    rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff,pow_two]
    exact Nat.mul_dvd_mul_left _ hd
  have hhit (x : Vec (ZMod (m*p))) (hx : bxRed (dvd_mul_left p m) x = a) : hit (x+w) ↔ hit x := by
    have hgrad : red (xvDot (xvGrad x) V) = 0 := by
      rw [xvDot_map]
      have he : (fun i => red (xvGrad x i)) = xvGrad a := by
        funext i
        rw [xvGrad_map,show (fun j => red (x j)) = a from hx]
      rw [he,hV,hg]
    have hz := (xvCancel_m_iff _).mpr hgrad
    rw [xvHit_iff,xvHit_iff]
    change xvG (fun i => x i+(m:ZMod (m*p))*V i) = 0 ↔ _
    rw [xvG_taylor _ _ _ hmsq]
    change xvG x +(m:ZMod (m*p))*xvDot (xvGrad x) V=0 ↔ _
    rw [hz,add_zero]
  have hmem (x : Vec (ZMod (m*p))) : x+w ∈ xvSlice p (m*p) a ↔ x ∈ xvSlice p (m*p) a := by
    rw [xvSlice_mem (dvd_mul_left p m),xvSlice_mem (dvd_mul_left p m),hred]
    by_cases hx : bxRed (dvd_mul_left p m) x = a
    · simpa only [hx,and_true] using hhit x hx
    · simp [hx]
  have hdoth : red (xvDot h V) = xvDot (bxRed (dvd_mul_left p m) h) v := by
    rw [xvDot_map,hV]; rfl
  let c := ZMod.stdAddChar (xvDot (bxRed (dvd_mul_left p m) h) v)
  have hc : c ≠ 1 := by
    intro hc'
    apply hh
    exact ZMod.injective_stdAddChar (hc'.trans (AddChar.map_zero_eq_one _).symm)
  have hphase (x : Vec (ZMod (m*p))) : ZMod.stdAddChar (xvDot h (x+w)) = ZMod.stdAddChar (xvDot h x)*c := by
    have he : xvDot h (x+w) = xvDot h x + (m:ZMod (m*p))*xvDot h V := by
      unfold xvDot
      simp only [Pi.add_apply,w,mul_add,sum_add_distrib,mul_sum]
      congr 1
      apply sum_congr rfl
      intro i hi; ring
    rw [he,AddChar.map_add_eq_mul,xvChar_m,hdoth]
  let e : Vec (ZMod (m*p)) ≃ Vec (ZMod (m*p)) := Equiv.addRight w
  have hsum : xvSliceSum p (m*p) h a = xvSliceSum p (m*p) h a*c := by
    unfold xvSliceSum
    have heq : (∑ x ∈ xvSlice p (m*p) a, ZMod.stdAddChar (xvDot h x)) =
        ∑ x : Vec (ZMod (m*p)), if x ∈ xvSlice p (m*p) a then ZMod.stdAddChar (xvDot h x) else 0 := by
      rw [← sum_filter, filter_mem_eq_inter,univ_inter]
    rw [heq, sum_mul]
    calc
      _ = ∑ x : Vec (ZMod (m*p)), if x+w ∈ xvSlice p (m*p) a then ZMod.stdAddChar (xvDot h (x+w)) else 0 :=
        (e.sum_comp _).symm
      _ = _ := by
        apply sum_congr rfl
        intro x hx
        by_cases hh : x ∈ xvSlice p (m*p) a
        · simp [(hmem x).mpr hh,hh,hphase]
        · simp [mt (hmem x).mp hh,hh]
  have hh' : xvSliceSum p (m*p) h a * (1-c)=0 := by linear_combination hsum
  exact (mul_eq_zero.mp hh').resolve_right (sub_ne_zero.mpr hc.symm)

lemma xvSliceSum_zero_singular {m p : ℕ} [NeZero m] [Fact p.Prime] [NeZero (m*p)] (hd : p ∣ m)
    (h : Vec (ZMod (m*p))) (hh : bxRed (dvd_mul_left p m) h ≠ 0) :
    xvSliceSum p (m*p) h 0 = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, bxRed (dvd_mul_left p m) h i ≠ 0 := by
    by_contra! he
    exact hh (funext he)
  let v : Vec (ZMod p) := fun j => if j=i then 1 else 0
  apply xvSliceSum_cancel hd h 0 v
  · unfold xvDot; apply sum_eq_zero; intro j hj; fin_cases j <;> simp [xvGrad]
  · have he : xvDot (bxRed (dvd_mul_left p m) h) v = bxRed (dvd_mul_left p m) h i := by
      unfold xvDot v
      rw [sum_eq_single i]
      · simp
      · intro j hj hji; simp [hji]
      · simp
    rwa [he]

lemma xvSliceSum_zero_offplane {m p : ℕ} [NeZero m] [NeZero p] [NeZero (m*p)] (hd : p ∣ m)
    (h : Vec (ZMod (m*p))) (a : Vec (ZMod p)) (ha : xvDot (bxRed (dvd_mul_left p m) h) a ≠ 0) :
    xvSliceSum p (m*p) h a = 0 := by
  by_cases hh : hit a
  · apply xvSliceSum_cancel hd h a a _ ha
    rw [xvEuler,(xvHit_iff _).mp hh,mul_zero]
  · exact xvSliceSum_not_hit (dvd_mul_left p m) h a hh

end S24
end

end XVPowerCancelPart

section XVPrimitivePart

noncomputable section
open Finset Real
open scoped Classical
namespace S24
open S24Cone

lemma xvGoodConsts {p : ℕ} [Fact p.Prime] (hc : p.Coprime (6*577)) :
    (2:ZMod p) ≠ 0 ∧ (4:ZMod p) ≠ 0 ∧ (576:ZMod p) ≠ 0 ∧ (577:ZMod p) ≠ 0 := by
  have hpr : p.Prime := Fact.out
  have hnd := (hpr.coprime_iff_not_dvd).mp hc
  have h2 : (2:ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact hnd (hd.trans (by decide : 2 ∣ 6*577))
  have h3 : (3:ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 3 p).mp h
    exact hnd (hd.trans (by decide : 3 ∣ 6*577))
  have h577 : (577:ZMod p) ≠ 0 := by
    intro h
    exact hnd (dvd_mul_of_dvd_right ((ZMod.natCast_eq_zero_iff 577 p).mp h) 6)
  have h4 : (4:ZMod p) ≠ 0 := by
    rw [show (4:ZMod p)=2^2 by norm_num]
    exact pow_ne_zero _ h2
  have h576 : (576:ZMod p) ≠ 0 := by
    rw [show (576:ZMod p)=2^6*3^2 by norm_num]
    exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)
  exact ⟨h2,h4,h576,h577⟩

lemma xvPlane_count {p : ℕ} [Fact p.Prime] (hc : p.Coprime (6*577))
    (h : Vec (ZMod p)) (hh : h ≠ 0) :
    (((univ : Finset (Vec (ZMod p))).filter fun a => hit a ∧ xvDot h a = 0).card:ℝ) ≤ 5*(p:ℝ)^2 := by
  obtain ⟨h2,_,_,h577⟩ := xvGoodConsts hc
  have hfb : front h ≠ 0 ∨ back h ≠ 0 := by
    by_contra! hn
    apply hh
    funext i
    fin_cases i
    · exact congrArg Prod.fst hn.1
    · exact congrArg Prod.snd hn.1
    · exact congrArg Prod.fst hn.2
    · exact congrArg Prod.snd hn.2
  have he : ((univ : Finset (Vec (ZMod p))).filter fun a => hit a ∧ xvDot h a = 0).card = plane (front h) (back h) := by
    unfold plane tally
    congr 1
    ext a
    simp only [mem_filter,mem_univ,true_and,xvDot,dot_lin]
  rw [he]
  exact plane_coarse h2 h577 hfb

lemma xvKernel_primitive_step {p : ℕ} [Fact p.Prime] (hc : p.Coprime (6*577))
    (k : ℕ) (hk : 0 < k) (h : Vec (ZMod (p^k*p)))
    (hh : bxRed (dvd_mul_left p (p^k)) h ≠ 0) :
    ‖kernel (p^k*p) h‖ ≤ 5*(p:ℝ)^(3*(k+1)-1) := by
  obtain ⟨_,h4,h576,h577⟩ := xvGoodConsts hc
  let a := bxRed (dvd_mul_left p (p^k)) h
  let H := (univ : Finset (Vec (ZMod p))).filter fun x => hit x ∧ xvDot a x = 0
  have hdiv : p ∣ p^k := dvd_pow_self p hk.ne'
  have hslice (x : Vec (ZMod p)) (hx : x ≠ 0) : (xvSlice p (p^k*p) x).card ≤ p^(3*k) := by
    rw [xvSlice_card_congr (pow_succ p k).symm x]
    exact xvSlice_bound h4 h576 h577 x hx k
  have hpoint (x : Vec (ZMod p)) : ‖xvSliceSum p (p^k*p) h x‖ ≤
      if x ∈ H then (p:ℝ)^(3*k) else 0 := by
    by_cases hx : x ∈ H
    · rw [ite_eq_left hx]
      by_cases hx0 : x = 0
      · subst x; rw [xvSliceSum_zero_singular hdiv h hh, norm_zero]; positivity
      · unfold xvSliceSum
        calc
          _ ≤ ∑ y ∈ xvSlice p (p^k*p) x, ‖ZMod.stdAddChar (xvDot h y)‖ := norm_sum_le _ _
          _ = ((xvSlice p (p^k*p) x).card:ℝ) := by simp [ZMod.stdAddChar_apply]
          _ ≤ _ := by exact_mod_cast hslice x hx0
    · rw [ite_eq_right hx]
      by_cases hhit : hit x
      · have hoff : xvDot a x ≠ 0 := fun he => hx (mem_filter.mpr ⟨mem_univ _,hhit,he⟩)
        rw [xvSliceSum_zero_offplane hdiv h x hoff,norm_zero]
      · rw [xvSliceSum_not_hit (dvd_mul_left p (p^k)) h x hhit,norm_zero]
  rw [xvKernel_slices (dvd_mul_left p (p^k)) h]
  calc
    _ ≤ ∑ x : Vec (ZMod p), ‖xvSliceSum p (p^k*p) h x‖ := norm_sum_le _ _
    _ ≤ ∑ x : Vec (ZMod p), if x ∈ H then (p:ℝ)^(3*k) else 0 := sum_le_sum fun x _ => hpoint x
    _ = (H.card:ℝ)*(p:ℝ)^(3*k) := by rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    _ ≤ (5*(p:ℝ)^2)*(p:ℝ)^(3*k) := mul_le_mul_of_nonneg_right (xvPlane_count hc a hh) (by positivity)
    _ = _ := by rw [mul_assoc,← pow_add]; congr 2; omega

end S24
end

end XVPrimitivePart

section XVFullCountPart

-- Counting the singular residue class uses homogeneity of degree four.
noncomputable section
open Finset
open scoped Classical Real
namespace S24
open S24Cone

def xvCount (q : ℕ) [NeZero q] : ℕ := tally (α := Vec (ZMod q)) hit

lemma xvCount_congr {a b : ℕ} [NeZero a] [NeZero b] (h : a=b) : xvCount a = xvCount b := by subst b; rfl

lemma xvCount_prime (p : ℕ) [Fact p.Prime] : xvCount p ≤ 4*p^3 := by
  have h := total_bound (K := ZMod p)
  rw [ZMod.card] at h
  change xvCount p ≤ _ at h
  simpa [pow_succ,mul_assoc,mul_comm,mul_left_comm] using h

lemma xvCount_one : xvCount 1 = 1 := by
  have h : ∀ x : Vec (ZMod 1), x = 0 := fun x => Subsingleton.elim _ _
  have hz : hit (0 : Vec (ZMod 1)) := by simp [hit,form]
  simp [xvCount,tally,h,hz]

lemma xvCount_slices {p q : ℕ} [NeZero p] [NeZero q] (hd : p ∣ q) :
    xvCount q = ∑ a : Vec (ZMod p), (xvSlice p q a).card := by
  unfold xvCount tally
  rw [card_eq_sum_card_fiberwise (t := (univ : Finset (Vec (ZMod p)))) (f := bxRed hd) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro a ha
  congr 1
  ext x
  simp only [mem_filter,mem_univ,true_and,xvSlice_mem hd]

lemma xvCount_split {p : ℕ} [Fact p.Prime] (hc : p.Coprime (6*577)) (k : ℕ) :
    xvCount (p^(k+1)) ≤ 4*p^(3*(k+1)) + (xvSlice p (p^(k+1)) 0).card := by
  obtain ⟨_,h4,h576,h577⟩ := xvGoodConsts hc
  let T := (univ : Finset (Vec (ZMod p))).erase 0
  have hpdiv : p ∣ p^(k+1) := dvd_pow_self _ (by omega)
  have hpoint (a : Vec (ZMod p)) (ha : a ∈ T) : (xvSlice p (p^(k+1)) a).card ≤ if hit a then p^(3*k) else 0 := by
    by_cases hh : hit a
    · rw [ite_eq_left hh]
      exact xvSlice_bound h4 h576 h577 a (mem_erase.mp ha).1 k
    · rw [ite_eq_right hh]
      have hempty : xvSlice p (p^(k+1)) a = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨h1,h2⟩ := (xvSlice_mem hpdiv a x).mp hx
        exact hh (h2 ▸ xvHit_red hpdiv h1)
      simp [hempty]
  have hsum : (∑ a ∈ T, (xvSlice p (p^(k+1)) a).card) ≤ 4*p^(3*(k+1)) := by
    calc
      _ ≤ ∑ a ∈ T, if hit a then p^(3*k) else 0 := sum_le_sum hpoint
      _ ≤ ∑ a : Vec (ZMod p), if hit a then p^(3*k) else 0 := sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => Nat.zero_le _)
      _ = xvCount p * p^(3*k) := by rw [← sum_filter,sum_const,nsmul_eq_mul]; rfl
      _ ≤ (4*p^3)*p^(3*k) := Nat.mul_le_mul_right _ (xvCount_prime p)
      _ = _ := by rw [mul_assoc,← pow_add]; congr 2; omega
  rw [xvCount_slices hpdiv,← add_sum_erase _ _ (mem_univ (0 : Vec (ZMod p)))]
  change (xvSlice p (p^(k+1)) 0).card + ∑ x ∈ T, (xvSlice p (p^(k+1)) x).card ≤ _
  omega

lemma xvSingular_bij {p m : ℕ} [NeZero p] [NeZero m] [NeZero (p*m)] :
    (xvSlice p (p*m) 0).card = tally (fun b : Vec (ZMod m) => hit (xvDigitVec (0 : Vec (ZMod p)) b)) := by
  let e := xvDigitVecEquiv p m
  have he (x : Vec (ZMod (p*m))) : xvDigitVec (e.symm x).1 (e.symm x).2 = x := e.apply_symm_apply x
  have hred (x : Vec (ZMod (p*m))) : bxRed (dvd_mul_right p m) x = (e.symm x).1 := by
    conv_lhs => rw [← he x]
    exact xvDigit_red _ _
  have hs : (xvSlice p (p*m) 0).card = tally (fun x : Vec (ZMod (p*m)) => hit x ∧ bxRed (dvd_mul_right p m) x = 0) := by
    unfold tally
    congr 1
    ext x
    simp only [mem_filter,mem_univ,true_and,xvSlice_mem (dvd_mul_right p m)]
  rw [hs]
  apply tally_bij (fun x => (e.symm x).2) (fun b => xvDigitVec (0 : Vec (ZMod p)) b)
  · intro x hx
    have hx' : (e.symm x).1 = 0 := (hred x).symm.trans hx.2
    rw [← hx',he]; exact hx.1
  · intro b hb
    exact ⟨hb,xvDigit_red _ _⟩
  · intro x hx
    have hx' : (e.symm x).1 = 0 := (hred x).symm.trans hx.2
    rw [← hx',he]
  · intro b hb
    exact congrArg Prod.snd (e.symm_apply_apply (0,b))

lemma xvSingular_small {p : ℕ} [Fact p.Prime] (k : ℕ) (hk : k ≤ 3) :
    (xvSlice p (p^(k+1)) 0).card ≤ p^(3*(k+1)) := by
  rw [xvSlice_card_congr (pow_succ' p k) 0,xvSingular_bij]
  have h := tally_le (fun b : Vec (ZMod (p^k)) => hit (xvDigitVec (0 : Vec (ZMod p)) b))
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card,← pow_mul] at h
  exact h.trans (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega))

lemma xvCancelFactor {q a b : ℕ} [NeZero q] (hq : q=a*b) (ha : 0 < a) (z : ZMod q) :
    (a:ZMod q)*z=0 ↔ ZMod.castHom (show b∣q by rw [hq]; exact dvd_mul_left b a) (ZMod b) z=0 := by
  rw [← ZMod.natCast_zmod_val z,← Nat.cast_mul,ZMod.natCast_eq_zero_iff,
    map_natCast (ZMod.castHom (show b∣q by rw [hq]; exact dvd_mul_left b a) (ZMod b)),ZMod.natCast_eq_zero_iff]
  have he := congrArg (fun n : ℕ => n ∣ a*z.val) hq
  rw [he]
  exact Nat.mul_dvd_mul_iff_left ha

lemma xvSingular_hit {p m t : ℕ} [NeZero p] [NeZero m] [NeZero (p*m)]
    (hm : p*m=p^4*t) (ht : t ∣ m) (b : Vec (ZMod m)) :
    hit (xvDigitVec (0 : Vec (ZMod p)) b) ↔ hit (bxRed ht b) := by
  rw [xvHit_iff,xvHit_iff]
  have he : xvDigitVec (0 : Vec (ZMod p)) b = fun i => (p:ZMod (p*m)) * (b i).val := by
    funext i
    change (((0:ZMod p).val+p*(b i).val:ℕ):ZMod (p*m)) = _
    simp
  rw [he,xvG_scale,← Nat.cast_pow,xvCancelFactor hm (pow_pos (Nat.pos_of_ne_zero (NeZero.ne p)) _),xvG_map]
  have hred : (fun i => ZMod.castHom (show t∣p*m by rw [hm]; exact dvd_mul_left _ _) (ZMod t) ((b i).val:ZMod (p*m))) = bxRed ht b := by
    funext i
    change ZMod.castHom _ (ZMod t) ((b i).val:ZMod (p*m)) = ZMod.castHom ht (ZMod t) (b i)
    rw [map_natCast]
    conv_rhs => rw [← ZMod.natCast_zmod_val (b i),map_natCast]
  rw [hred]

lemma xvRedCount {t s : ℕ} [NeZero t] [NeZero s] [NeZero (t*s)] :
    tally (fun b : Vec (ZMod (t*s)) => hit (bxRed (dvd_mul_right t s) b)) = xvCount t * s^4 := by
  let e := xvDigitVecEquiv t s
  have he (x : Vec (ZMod (t*s))) : xvDigitVec (e.symm x).1 (e.symm x).2 = x := e.apply_symm_apply x
  have hred (x : Vec (ZMod (t*s))) : bxRed (dvd_mul_right t s) x = (e.symm x).1 := by
    conv_lhs => rw [← he x]
    exact xvDigit_red _ _
  have h := tally_bij (P := fun x : Vec (ZMod (t*s)) => hit (bxRed (dvd_mul_right t s) x))
    (Q := fun ab : Vec (ZMod t) × Vec (ZMod s) => hit ab.1) e.symm e
    (fun x hx => hred x ▸ hx) (fun ab hab => by change hit (bxRed (dvd_mul_right t s) (xvDigitVec ab.1 ab.2)); rwa [xvDigit_red])
    (fun x _ => e.apply_symm_apply x) (fun ab _ => e.symm_apply_apply ab)
  rw [h]
  unfold tally xvCount
  have hh : (univ : Finset (Vec (ZMod t) × Vec (ZMod s))).filter (fun ab => hit ab.1) =
      ((univ : Finset (Vec (ZMod t))).filter hit) ×ˢ (univ : Finset (Vec (ZMod s))) := by
    ext ab; simp
  rw [hh,card_product,card_univ,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  rfl

lemma xvRedCount_congr {t s m : ℕ} [NeZero t] [NeZero s] [NeZero m] (hm : m=t*s) (ht : t ∣ m) :
    tally (fun b : Vec (ZMod m) => hit (bxRed ht b)) = xvCount t*s^4 := by subst m; exact xvRedCount

lemma xvSingular_large {p : ℕ} [Fact p.Prime] (k : ℕ) :
    (xvSlice p (p^(k+4)) 0).card = xvCount (p^k)*p^12 := by
  have hq : p^(k+4)=p*p^(k+3) := by rw [← pow_succ']
  rw [xvSlice_card_congr hq 0,xvSingular_bij]
  have hm : p*p^(k+3)=p^4*p^k := by rw [← pow_succ',← pow_add]; congr 1; omega
  have ht : p^k ∣ p^(k+3) := by rw [pow_add]; exact dvd_mul_right _ _
  have he : tally (fun b : Vec (ZMod (p^(k+3))) => hit (xvDigitVec (0 : Vec (ZMod p)) b)) =
      tally (fun b : Vec (ZMod (p^(k+3))) => hit (bxRed ht b)) := tally_ext (xvSingular_hit hm ht)
  rw [he,xvRedCount_congr (s := p^3) (pow_add p k 3) ht,← pow_mul]

lemma xvCount_pow {p : ℕ} [Fact p.Prime] (hc : p.Coprime (6*577)) (k : ℕ) :
    xvCount (p^k) ≤ (4*k+1)*p^(3*k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k=0
    · subst k
      rw [xvCount_congr (pow_zero p),xvCount_one]
      norm_num
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      have hh := xvCount_split hc j
      by_cases hj : j ≤ 3
      · have hs := xvSingular_small (p := p) j hj
        calc
          _ ≤ 4*p^(3*(j+1)) + (xvSlice p (p^(j+1)) 0).card := hh
          _ ≤ 5*p^(3*(j+1)) := by omega
          _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
      · let t := j-3
        have ht : t+4=j+1 := by dsimp [t]; omega
        have htlt : t < j+1 := by dsimp [t]; omega
        have ht' := ih t htlt
        have hrec : (xvSlice p (p^(j+1)) 0).card = xvCount (p^t)*p^12 := by
          rw [xvSlice_card_congr (by rw [ht] : p^(j+1)=p^(t+4)) 0,xvSingular_large]
        rw [hrec] at hh
        calc
          _ ≤ 4*p^(3*(j+1)) + xvCount (p^t)*p^12 := hh
          _ ≤ 4*p^(3*(j+1)) + ((4*t+1)*p^(3*t))*p^12 := Nat.add_le_add_left (Nat.mul_le_mul_right _ ht') _
          _ = (4*t+5)*p^(3*(j+1)) := by
            have he : p^(3*t)*p^12=p^(3*(j+1)) := by rw [← pow_add]; congr 1; omega
            rw [mul_assoc,he]
            ring
          _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

end S24
end

end XVFullCountPart

section XVKernelBoundPart

-- Uses the homogeneous CRT decomposition of S24Cone in BXCRT.
noncomputable section
open Finset
open scoped Classical Real
namespace S24
open S24Cone

def xvFrequencyFactor (p : ℕ) (h : Vec ℤ) : ℝ :=
  if ∀ i, (h i : ZMod p) = 0 then 1 else (p:ℝ)⁻¹

def xvPenalty (q : ℕ) (h : Vec ℤ) : ℝ :=
  ∏ p ∈ q.primeFactors, xvFrequencyFactor p h

lemma xvPenalty_nonneg (q : ℕ) (h : Vec ℤ) : 0 ≤ xvPenalty q h := by
  apply prod_nonneg
  intro p hp
  unfold xvFrequencyFactor
  split <;> positivity

lemma xvNorm_count (q : ℕ) [NeZero q] (h : Vec (ZMod q)) : ‖kernel q h‖ ≤ (xvCount q:ℝ) := by
  unfold kernel xvCount tally
  calc
    _ ≤ ∑ x : Vec (ZMod q), ‖if hit x then ZMod.stdAddChar (∑ i, h i*x i) else 0‖ := norm_sum_le _ _
    _ = _ := by
      rw [card_filter, Nat.cast_sum]
      apply sum_congr rfl
      intro x hx
      by_cases hh : hit x <;> simp [hh,ZMod.stdAddChar_apply]

lemma xvPrimePower_zero {p : ℕ} [Fact p.Prime] (hc : p.Coprime (6*577)) (k : ℕ)
    (h : Vec ℤ) : ‖kernel (p^k) (fun i => (h i : ZMod (p^k)))‖ ≤ (4*(k:ℝ)+1)*(p:ℝ)^(3*k) := by
  exact (xvNorm_count _ _).trans (by exact_mod_cast xvCount_pow hc k)

lemma xvKernel_congr {a b : ℕ} [NeZero a] [NeZero b] (he : a=b) (h : Vec ℤ) :
    kernel a (fun i => (h i : ZMod a)) = kernel b (fun i => (h i : ZMod b)) := by subst b; rfl

lemma xvPrimePower_nonzero {p : ℕ} [Fact p.Prime] (hc : p.Coprime (6*577)) (k : ℕ)
    (h : Vec ℤ) (hh : ¬ ∀ i, (h i : ZMod p)=0) :
    ‖kernel (p^(k+1)) (fun i => (h i : ZMod (p^(k+1))))‖ ≤ 18*(p:ℝ)^(3*(k+1)-1) := by
  by_cases hk : k=0
  · subst k
    have hne : (fun i => (h i : ZMod p)) ≠ 0 := by
      intro he
      exact hh (fun i => congrFun he i)
    have hg := xvGoodConsts hc
    rw [xvKernel_congr (pow_one p) h]
    simpa using kernel_coarse hg.1 hg.2.2.2 _ hne
  · rw [xvKernel_congr (pow_succ p k) h]
    have hne : bxRed (dvd_mul_left p (p^k)) (fun i => (h i : ZMod (p^k*p))) ≠ 0 := by
      rw [bxRed_cast]
      intro he
      exact hh (fun i => congrFun he i)
    exact (xvKernel_primitive_step hc k (by omega : 0<k) _ hne).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

lemma xvDivisors_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : (p^k).divisors.card = k+1 := by
  rw [Nat.divisors_prime_pow hp,card_map,card_range]

lemma xvKernel_power {p : ℕ} (hp : p.Prime) (hc : p.Coprime (6*577)) (k : ℕ) (h : Vec ℤ) :
    ‖@kernel (p^(k+1)) ⟨pow_ne_zero _ hp.ne_zero⟩ (fun i => (h i : ZMod (p^(k+1))))‖ ≤
      ((p^(k+1)).divisors.card:ℝ)^6 * ((p^(k+1):ℕ):ℝ)^3 * xvPenalty (p^(k+1)) h := by
  let : Fact p.Prime := ⟨hp⟩
  rw [xvDivisors_pow hp, xvPenalty, Nat.primeFactors_pow_succ, hp.primeFactors, prod_singleton]
  push_cast
  rw [← pow_mul]
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hk0 : 0 ≤ (k:ℝ) := by positivity
  have hk2 : (2:ℝ) ≤ (k:ℝ)+1+1 := by linarith
  have hsq : ((k:ℝ)+1+1)^3 ≤ ((k:ℝ)+1+1)^6 := pow_le_pow_right₀ (by linarith) (by omega)
  have hlin : 4*((k:ℝ)+1)+1 ≤ ((k:ℝ)+1+1)^6 := (by nlinarith [sq_nonneg (k:ℝ), pow_nonneg hk0 3] : 4*((k:ℝ)+1)+1 ≤ ((k:ℝ)+1+1)^3).trans hsq
  unfold xvFrequencyFactor
  split_ifs with hh
  · rw [mul_one, mul_comm  (k+1) 3]
    refine (xvPrimePower_zero hc (k+1) h).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    push_cast
    exact hlin
  · have h18 : (18:ℝ) ≤ ((k:ℝ)+1+1)^6 := by
      have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (2:ℝ)) hk2 6
      norm_num at h
      linarith
    have he : (p:ℝ)^(3*(k+1)-1) = (p:ℝ)^((k+1)*3) * (p:ℝ)⁻¹ := by
      rw [show (k+1)*3=(3*(k+1)-1)+1 by omega,pow_succ]
      field_simp
    rw [mul_assoc, ← he]
    exact (xvPrimePower_nonzero hc k h hh).trans (mul_le_mul_of_nonneg_right h18 (by positivity))

lemma xvPenalty_mul {m n : ℕ} (hc : m.Coprime n) (h : Vec ℤ) :
    xvPenalty (m*n) h = xvPenalty m h * xvPenalty n h := by
  simp [xvPenalty, hc.primeFactors_mul, prod_union hc.disjoint_primeFactors]

lemma xvKernel_all (q : ℕ) (hq : q ≠ 0) (hc : q.Coprime (6*577)) (h : Vec ℤ) :
    ‖@kernel q ⟨hq⟩ (fun i => (h i : ZMod q))‖ ≤
      (q.divisors.card:ℝ)^6 * (q:ℝ)^3 * xvPenalty q h := by
  revert hq hc h
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => intro hn; exact False.elim (hn rfl)
  | one =>
    intro _ _ h
    have he : ∀ x : Vec (ZMod 1), x = 0 := fun x => Subsingleton.elim _ _
    simp [kernel,he,hit,form,xvPenalty]
  | prime_pow p k hp hk =>
    intro hn hc h
    have hpc := (Nat.coprime_pow_left_iff hk p (6*577)).mp hc
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact xvKernel_power hp hpc j h
  | coprime m n hm hn hc ihm ihn =>
    intro hnz hg h
    have : NeZero m := ⟨by omega⟩
    have : NeZero n := ⟨by omega⟩
    have : NeZero (m*n) := ⟨hnz⟩
    have hmg := hg.of_dvd_left (dvd_mul_right m n)
    have hng := hg.of_dvd_left (dvd_mul_left n m)
    rw [bxKernel_mul hc, bxRed_cast,bxRed_cast,norm_mul,xvPenalty_mul hc,hc.card_divisors_mul]
    push_cast
    calc
      _ ≤ ((m.divisors.card:ℝ)^6*(m:ℝ)^3*xvPenalty m h) *
          ((n.divisors.card:ℝ)^6*(n:ℝ)^3*xvPenalty n h) :=
        mul_le_mul (ihm (NeZero.ne m) hmg h) (ihn (NeZero.ne n) hng h) (norm_nonneg _) (by
          exact mul_nonneg (by positivity) (xvPenalty_nonneg _ _))
      _ = _ := by ring

end S24
end

end XVKernelBoundPart

section XVPenaltyPart

noncomputable section
open Finset
open scoped Classical Real
namespace S24
open S24Cone

def xvRad (q : ℕ) : ℕ := ∏ p ∈ q.primeFactors, p

lemma xvRad_pos (q : ℕ) : 0 < xvRad q := (Nat.squarefree_prod_primeFactors q).ne_zero.bot_lt

lemma xvRad_dvd (q : ℕ) : xvRad q ∣ q := Nat.prod_primeFactors_dvd q

lemma xvRad_squarefree (q : ℕ) : Squarefree (xvRad q) := Nat.squarefree_prod_primeFactors q

lemma xvPenalty_dom (q : ℕ) (h : Vec ℤ) :
    xvPenalty q h ≤ (xvRad q:ℝ)⁻¹ *
      ∑ d ∈ (xvRad q).divisors, if ∀ i, (d:ℤ) ∣ h i then (d:ℝ) else 0 := by
  let S := q.primeFactors.filter (fun p => ∀ i, (h i : ZMod p)=0)
  let d := ∏ p ∈ S, p
  have hds : d ∣ xvRad q := prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)
  have hd : d ∈ (xvRad q).divisors := Nat.mem_divisors.mpr ⟨hds,(xvRad_pos q).ne'⟩
  have hp (p : ℕ) (hp : p ∈ S) : p.Prime := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  have hz (i : Fin 4) : (d:ℤ) ∣ h i := by
    have hs : ∀ p ∈ S, (p:ℤ) ∣ h i := by
      intro p hp
      exact (CharP.intCast_eq_zero_iff (ZMod p) p (h i)).mp ((mem_filter.mp hp).2 i)
    have hpair : ∀ p ∈ S, ∀ t ∈ S, p ≠ t → IsCoprime (p:ℤ) t := by
      intro p hpm t htm hne
      exact ((Nat.coprime_primes (hp p hpm) (hp t htm)).mpr hne).isCoprime
    dsimp [d]
    rw [Nat.cast_prod]
    exact Finset.prod_dvd_of_coprime hpair hs
  have hprod : xvPenalty q h = (xvRad q:ℝ)⁻¹ * (d:ℝ) := by
    unfold xvPenalty xvFrequencyFactor xvRad
    rw [prod_ite,prod_const_one,one_mul,prod_inv_distrib]
    let R := q.primeFactors.filter (fun p => ¬∀ i, (h i : ZMod p)=0)
    change (∏ p ∈ R, (p:ℝ))⁻¹ = _
    have he : d * ∏ p ∈ R, p = ∏ p ∈ q.primeFactors,p := prod_filter_mul_prod_filter_not _ _ _
    rw [← he,Nat.cast_mul,Nat.cast_prod (s:=R)]
    have hd0 : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_zero_of_dvd_ne_zero (xvRad_pos q).ne' hds)
    field_simp
  rw [hprod]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    (d:ℝ) = (if ∀ i, (d:ℤ) ∣ h i then (d:ℝ) else 0) := by simp [hz]
    _ ≤ _ := single_le_sum (f := fun a : ℕ => if ∀ i, (a:ℤ) ∣ h i then (a:ℝ) else 0) (fun a _ => by split <;> positivity) hd

lemma xvKernel_eps {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], q.Coprime (6*577) → ∀ h : Vec ℤ,
      ‖kernel q (fun i => (h i : ZMod q))‖ ≤ C * (q:ℝ)^(3+ε) * (xvRad q:ℝ)⁻¹ *
        ∑ d ∈ (xvRad q).divisors, if ∀ i, (d:ℤ) ∣ h i then (d:ℝ) else 0 := by
  obtain ⟨C,hC,hbound⟩ := bxDivisorBound (show 0 < ε/6 by positivity)
  refine ⟨C^6,by positivity,fun q _ hc h => ?_⟩
  have hq := NeZero.ne q
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hq
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ (q.divisors.card:ℝ)) (hbound q hq) 6
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity)] at hh
  norm_num at hh
  calc
    _ ≤ (q.divisors.card:ℝ)^6*(q:ℝ)^3*xvPenalty q h := xvKernel_all q hq hc h
    _ ≤ (C^6*(q:ℝ)^ε)*(q:ℝ)^3*xvPenalty q h := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by positivity)) (xvPenalty_nonneg _ _)
    _ ≤ (C^6*(q:ℝ)^ε)*(q:ℝ)^3*((xvRad q:ℝ)⁻¹*∑ d ∈ (xvRad q).divisors, if ∀ i, (d:ℤ) ∣ h i then (d:ℝ) else 0) :=
      mul_le_mul_of_nonneg_left (xvPenalty_dom q h) (by positivity)
    _ = _ := by rw [Real.rpow_add hq0]; norm_num; ring

end S24
end

end XVPenaltyPart
