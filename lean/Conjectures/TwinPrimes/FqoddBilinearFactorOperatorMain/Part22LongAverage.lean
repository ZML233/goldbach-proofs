import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part21Stage
import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part16Uniform
-- SPDX-License-Identifier: Apache-2.0

-- LongAverage
namespace ShiftFactor.Batch
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n L : ℕ} (b : Batch r c n)
  {A P F : K[X]}

def long (P F : K[X]) : ℂ := if P ∣ F then b.β F else 0
def short (P F : K[X]) : ℂ := if P ∣ F then b.α F else 0

lemma long_small (P F : K[X]) : ‖b.long P F‖ ≤ 1 := by
  unfold long
  split <;> simp [b.profile.long_le]

lemma short_small (P F : K[X]) : ‖b.short P F‖ ≤ 1 := by
  unfold short
  split <;> simp [b.profile.short_le]

lemma long_free (h : b.long P F ≠ 0) : IsCoprime F (normalize b.H) := by
  have hn : b.β F ≠ 0 := fun he => h (by simp [long,he])
  exact ((b.profile.support _ hn).shift_unit b.shift_ne).of_isCoprime_of_dvd_right
    (normalize_dvd_iff.mpr (dvd_refl _))

def apSize := (Fintype.card K:ℝ)^b.j / (Fintype.card K:ℝ)^Regime.apLoss (r.order n)

lemma long_bound (ha : A ≠ 0) (hp : P ≠ 0) (hd : A.natDegree+L+P.natDegree ≤ n-r.order n^3)
    (x : Space A L) :
    ‖∑ F ∈ monics K b.j with tag A L F=x, b.long P F‖ ≤ b.apSize := by
  by_cases he : ∃ G ∈ monics K b.j, tag A L G=x
  · obtain ⟨G,hg,rfl⟩ := he
    obtain ⟨hm,hj⟩ := mem_monics.mp hg
    have ht : (monics K b.j).filter (fun F => tag A L F=tag A L G) = classSet A G b.j L := by
      exact filter_congr fun F hf => tag_iff A L (mem_monics.mp hf).1 hm (mem_monics.mp hf).2 hj
    unfold long
    rw [ht,←sum_filter,←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs]
    exact b.profile.uniform.restrict (by positivity) ha hp hd G
  have hh : (monics K b.j).filter (fun F => tag A L F=x) = ∅ := by
    ext i
    exact iff_of_false (fun hx => he ⟨i,mem_filter.mp hx⟩) (notMem_empty _)
  rw [hh,sum_empty,norm_zero]
  unfold apSize;positivity

lemma long_average (ha : A.Monic) (hp : P ≠ 0)
    (hd : A.natDegree+L+P.natDegree ≤ n-r.order n^3) :
    ∃ w, Imitates (monics K b.j) (tag A L) (b.long P) w ∧
       ∑ F ∈ monics K b.j, ‖w F‖ ≤ (Fintype.card K:ℝ)^(A.natDegree+L+1)*b.apSize := by
  let _ := adjoinFinite ha
  obtain ⟨w,hw,hc⟩ := imitate (fun F _ => b.long_small P F) (b.long_bound ha.ne_zero hp hd)
  exact ⟨w,hw,hc.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast space_size ha L)
    (by unfold apSize; positivity))⟩

end
end ShiftFactor.Batch

-- PileMass
namespace ShiftFactor
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

variable {I E J : Type} [Fintype E] [DecidableEq E] {S : Finset I} {d : I → E} {w : I → ℂ}

lemma pile_dot (hw : ∀ i ∈ S, ‖w i‖ ≤ 1) {f : I → ℝ}
    (hf : ∀ i ∈ S, ((S.filter fun j => d j = d i).card:ℝ) ≤ f i) :
    Motion.sqMass (pile S d w) ≤ ∑ i ∈ S, ‖w i‖*f i := by
  calc
    _ ≤ ∑ x, ∑ i ∈ S with d i=x, ‖w i‖*‖pile S d w x‖ := by
      refine sum_le_sum fun x _ => ?_
      rw [sq,←sum_mul]
      exact mul_le_mul_of_nonneg_right
        ((congrArg norm (pile_eq S d w x)).le.trans (norm_sum_le _ _)) (norm_nonneg _)
    _ = ∑ i ∈ S, ‖w i‖*‖pile S d w (d i)‖ := by
      rw [←sum_fiberwise S d]
      refine sum_congr rfl fun x _ => ?_
      exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    _ ≤ _ := by
      refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [pile_eq]
      refine (norm_sum_le _ _).trans (le_trans ?_ (hf i hi))
      simpa using sum_le_sum (s:=S.filter fun j => d j = d i) (fun j hj => hw j (mem_filter.mp hj).1)

lemma pile_sq (hw : ∀ i ∈ S, ‖w i‖ ≤ 1) {f : I → ℝ}
    (hf : ∀ i ∈ S, ((S.filter fun j => d j = d i).card:ℝ) ≤ f i) :
    Motion.sqMass (pile S d w)^2 ≤ (∑ i ∈ S, ‖w i‖)*∑ i ∈ S, f i^2 := by
  have hn : 0 ≤ Motion.sqMass (pile S d w) := sum_nonneg fun _ _ => sq_nonneg _
  refine (pow_le_pow_left₀ hn (pile_dot hw hf) 2).trans ((sum_mul_sq_le_sq_mul_sq ..).trans ?_)
  exact mul_le_mul_of_nonneg_right (sum_le_sum fun i hi =>
    by rw [sq];exact mul_le_of_le_one_right (norm_nonneg _) (hw i hi)) (sum_nonneg fun _ _ => sq_nonneg _)

variable [DecidableEq J] {t : I → J} {T : Finset J} {a : J → ℝ}

lemma push_moment (hm : ∀ i ∈ S, t i ∈ T)
    (hf : ∀ j ∈ T, ((S.filter fun i => t i=j).card:ℝ) ≤ a j) (k : ℕ) :
    ∑ i ∈ S, (a (t i))^k ≤ ∑ j ∈ T, (a j)^(k+1) := by
  rw [←sum_fiberwise_of_maps_to hm]
  refine sum_le_sum fun j hj => ?_
  have he (i) (hi : i ∈ S.filter fun i => t i=j) : a (t i)^k=a j^k := by rw [(mem_filter.mp hi).2]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,pow_succ']
  exact mul_le_mul_of_nonneg_right (hf j hj) (pow_nonneg ((Nat.cast_nonneg _).trans (hf j hj)) _)

end
end ShiftFactor

-- InputMass
namespace ShiftFactor
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] {M F G : K[X]} {n l : ℕ}

lemma tag_inj (hl : n ≤ M.natDegree + l)
    (hf : F.Monic) (hg : G.Monic) (hf' : F.natDegree=n) (hg' : G.natDegree=n)
    (he : tag M l F = tag M l G) : F=G := by
  have hh := (tag_iff M l hf hg hf' hg').mp he
  by_contra h
  have hd := natDegree_le_of_dvd hh.1 (sub_ne_zero.mpr h)
  have ht := hh.2
  rw [degree_eq_natDegree (sub_ne_zero.mpr h)] at ht
  norm_cast at ht
  omega

namespace Batch
variable [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} (b : Batch r c n)

def entries (M : K[X]) (l : ℕ) (w : Point K → ℂ) :=
  pile b.X (fun x => tag M l (input b.D x)) w

def reps (F : K[X]) := b.X.filter fun x => input b.D x=F

lemma reps_le (F : K[X]) (hf : F ∈ monics K n) : ((b.reps F).card:ℝ) ≤ tau F := by
  unfold tau
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn Prod.fst
  · intro x hx
    obtain ⟨hx,h⟩ := mem_filter.mp hx
    refine (mem_divs (mem_monics.mp hf).1.ne_zero).mpr ⟨b.left_monic hx,?_⟩
    rw [←h,input]
    exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  intro x hx z hz he
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  have ht := hx'.trans (mem_filter.mp hz).2.symm
  unfold input at ht
  rw [←he] at ht
  exact Prod.ext he (mul_left_cancel₀ (mul_ne_zero b.profile.factor.ne_zero
    (b.left_monic hx).ne_zero) ht)

lemma reps_moment (k : ℕ) : ∑ x ∈ b.X, tau (input b.D x)^k ≤
    (Fintype.card K:ℝ)^n*divCost (k+1) n :=
  (push_moment b.input_mem b.reps_le k).trans (moments K _ (monics_law K n _))

lemma entries_mass [Fintype (Space M l)] (hl : n ≤ M.natDegree+l)
    {w : Point K → ℂ} (hw : ∀ x ∈ b.X, ‖w x‖ ≤ 1) :
    Motion.sqMass (b.entries M l w)^2 ≤
      (∑ x ∈ b.X, ‖w x‖) * ((Fintype.card K:ℝ)^n * divCost 3 n) := by
  refine le_trans (pile_sq (d:=fun x => tag M l (input b.D x)) hw
    (f:=fun x => tau (input b.D x)) ?_)
    (mul_le_mul_of_nonneg_left (b.reps_moment 2) (by positivity))
  intro x hx
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (b.reps_le _ (b.input_mem _ hx))
  intro z hz
  obtain ⟨hz,he⟩ := mem_filter.mp hz
  obtain ⟨hf,hf'⟩ := mem_monics.mp (b.input_mem _ hx)
  obtain ⟨hg,hg'⟩ := mem_monics.mp (b.input_mem _ hz)
  exact mem_filter.mpr ⟨hz,tag_inj hl hg hf hg' hf' he⟩

end Batch

end
end ShiftFactor

-- Exceptional
namespace ShiftFactor.Batch
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n L : ℕ} (b : Batch r c n)
  {A P : K[X]} {w : K[X] → ℂ}

abbrev modulus (A : K[X]) := normalize b.H*A
def digits (L : ℕ) := n-b.H.natDegree+L

lemma mod_monic (ha : A.Monic) : (b.modulus A).Monic := (monic_normalize b.shift_ne).mul ha
lemma mod_degree (ha : A.Monic) : (b.modulus A).natDegree = b.H.natDegree+A.natDegree := by
  rw [modulus,natDegree_mul (monic_normalize b.shift_ne).ne_zero ha.ne_zero,natDegree_normalize]

lemma digit_room (ha : A.Monic) (L : ℕ) :
    (b.modulus A).natDegree+b.digits L=n+A.natDegree+L := by
  rw [b.mod_degree ha,digits]
  have := b.shift_le
  omega

def down (A : K[X]) (L : ℕ) : Class (b.modulus A) (b.digits L) →* LowGroup A L :=
  shrink (dvd_mul_left A (normalize b.H)) (Nat.le_add_left _ _)

def rowProduct (Q : K[X]) (w : K[X] → ℂ) (x : Point K) := b.short Q x.1 * w x.2

def vector (A : K[X]) (L : ℕ) (Q : K[X]) (w : K[X] → ℂ) :=
  b.entries (b.modulus A) (b.digits L) (b.rowProduct Q w)

lemma exceptional (ha : A.Monic) (hw : Imitates (monics K b.j) (tag A L) (b.long P) w)
    [Fintype (Class (b.modulus A) (b.digits L))]
    (χ : Char (b.modulus A) (b.digits L)) (hχ : ∀ u, b.down A L u = 1 → χ u = 1)
    (Q : K[X]) (x : Space (b.modulus A) (b.digits L)) :
    (spin _ _).hat (b.vector A L Q (b.long P)) χ x =
      (spin _ _).hat (b.vector A L Q w) χ x := by
  let _ := adjoinFinite ha
  simp only [vector,entries,Motion.hat_pile,X,sources,sum_product,rowProduct,input,mul_assoc]
  refine sum_congr rfl fun M hm => ?_
  rw [←mul_sum,←mul_sum]
  congr 1
  refine hw.test _ ?_
  intro F hf hfn G hg hgn he
  obtain ⟨hf,hf'⟩ := mem_monics.mp hf
  obtain ⟨hg,hg'⟩ := mem_monics.mp hg
  have h := (tag_iff A L hf hg hf' hg').mp he
  obtain ⟨u,hu,hv⟩ := link (l:=b.digits L) (Nat.le_add_left _ _) hg hf hg' hf' h
    (b.long_free hgn) (b.long_free hfn)
  have ht := hv (b.D*M) (b.profile.factor.mul (mem_monics.mp hm).1)
  rw [mul_assoc,mul_assoc] at ht
  rw [←ht,Motion.hat_atom,hχ u hu,Units.val_one,one_mul]

end
end ShiftFactor.Batch

-- PrimeGain
namespace ShiftFactor.Batch
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n d : ℕ} (b : Batch r c n)
  {A : K[X]}

lemma prime_gain_cost {X H R T U Z : ℝ} (h0 : 0 ≤ X) (hh : H ≤ Z)
    (hd : 1 ≤ T) (ht : T ≤ Z) (hu : U ≤ 3*Z) (hz : 2 ≤ Z)
    (hr : 1 ≤ R) (hx : T*X ≤ H+(U+T^2)*R) : X ≤ Z^5*R := by
  have h1 : H ≤ Z*R := hh.trans (le_mul_of_one_le_right (by linarith) hr)
  have h2 : Z+(U+T^2) ≤ Z^5 := by
    have h3 : T^2 ≤ Z^2 := pow_le_pow_left₀ (by linarith) ht _
    have h4 : Z^2*8 ≤ Z^5 := by
      rw [show (5:ℕ)=2+3 from rfl,pow_add]
      exact mul_le_mul_of_nonneg_left (by nlinarith [pow_le_pow_left₀ (by norm_num) hz 3])
        (sq_nonneg _)
    exact le_trans (by nlinarith : Z+(U+T^2) ≤ Z^2*8) h4
  exact (le_mul_of_one_le_left h0 hd).trans
    (hx.trans ((add_le_add_left h1 _).trans (by rw [←add_mul];gcongr)))

lemma prime_gain (hs : Stage r n) (ha : A.Monic) (hl : A.natDegree ≤ r.span n)
    (hw : p.width (p.level n) ≤ d) (hd : d ≤ n)
    {χ : Char (b.modulus A) (b.digits (r.span n))} (hχ : χ ≠ 1) :
    ‖∑ P ∈ freeLayer b.H d, ray χ P‖ ≤ (Fintype.card K:ℝ)^d / r.factor n^20100 := by
  have hq := r.rq1
  have hZ := hs.factor_pos
  have h1 := (p.width_pos _).trans hw
  have h2 : (n:ℝ) ≤ r.factor n := (le_add_of_nonneg_right zero_le_one).trans hs.n_size
  have h3 : ((b.modulus A).natDegree:ℝ) + b.digits (r.span n) ≤ 3*r.factor n := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ)≤3))
    have ht := hs.room.trans (Regime.width_le p hs.pos)
    exact_mod_cast (show (b.modulus A).natDegree+b.digits (r.span n) ≤ 3*n by
      rw [b.digit_room ha];unfold Regime.span at *;omega)
  have hR := prime_gain_cost (norm_nonneg _) ((Nat.cast_le.mpr b.shift_le).trans h2)
    (by exact_mod_cast h1 : (1:ℝ) ≤ d) ((Nat.cast_le.mpr hd).trans h2) h3 hs.factor_big
    (one_le_pow₀ (Real.one_le_sqrt.mpr hq)) (ray_on_primes hχ (b.mod_monic ha) b.shift_ne h1)
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right hR (by positivity)).trans ?_
  rw [mul_right_comm,←pow_add,←r.factor_pow,←sqrt_npow (by positivity)]
  refine (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (by positivity))
  exact (pow_le_pow_right₀ hq (by have := hs.room;omega : (5+20100)*r.quad n ≤ d/2)).trans
    ((sqrt_floor K d).trans_eq (sqrt_npow (by positivity) d).symm)

end
end ShiftFactor.Batch

-- Peel
namespace ShiftFactor
open Polynomial Finset ExtractAux
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {m y w W c : ℕ}
  {H A P Q D E : K[X]} {B : Fin m → Finset (K[X])} {I : Finset (Fin m)} {i : Fin m}

lemma assemble (hi : i ∈ I) (hp : P ∈ B i) (hd : D ∈ products B (I.erase i)) :
    P*D ∈ products B I := by
  obtain ⟨d,hd',rfl⟩ := mem_image.mp hd
  let g := fun j => if j=i then P else d j
  refine mem_image.mpr ⟨g,mem_choices.mpr ⟨?_,?_⟩,?_⟩
  · intro j hj
    by_cases h : j=i
    · subst j;simpa [g]
    simpa [g,h] using (mem_choices.mp hd').1 j (mem_erase.mpr ⟨h,hj⟩)
  · intro j hj
    have h : j ≠ i := fun he => hj (he.symm ▸ hi)
    simpa [g,h] using (mem_choices.mp hd').2 j (fun ht => hj (mem_erase.mp ht).2)
  rw [←mul_prod_erase I g hi]
  congr 1
  · simp [g]
  exact prod_congr rfl fun j hj => ite_eq_right (mem_erase.mp hj).1

lemma peel (hi : i ∈ I) (ha : A ∈ products B I) :
    ∃ P ∈ B i, ∃ D ∈ products B (I.erase i), P*D=A := by
  obtain ⟨d,hd,rfl⟩ := mem_image.mp ha
  have h1 := (mem_choices.mp hd).1
  refine ⟨d i,h1 i hi,∏ j ∈ I.erase i, d j,?_,mul_prod_erase I d hi⟩
  refine mem_image.mpr ⟨fun j => if j ∈ I.erase i then d j else 1,mem_choices.mpr ⟨?_,?_⟩,?_⟩
  · exact fun j hj => by rw [ite_eq_left hj];exact h1 j (mem_erase.mp hj).2
  · exact fun _ hj => ite_eq_right hj
  exact prod_congr rfl fun _ hj => ite_eq_left hj

variable [Fintype K] (hs : Segments H B w W c)
include hs

lemma peel_unique (hp : P ∈ B i) (hq : Q ∈ B i) (he : E ∈ products B (I.erase i))
    (ht : P*D=Q*E) : P=Q ∧ D=E := by
  have hd : P ∣ Q*E := ⟨D,ht.symm⟩
  have hu : ¬P ∣ E := by
    obtain ⟨d,h,rfl⟩ := mem_image.mp he
    exact fun he => notMem_erase _ _
      (((band_dvd_product B hs.primes hs.separated _ d (mem_choices.mp h).1 hp).mp he).1)
  have hh := hs.primes i _ hp
  have hv := hs.primes i _ hq
  have h := eq_of_prime_dvd hh.1 hv.1 hv.2 hh.2.not_isUnit
    ((hh.2.prime.dvd_or_dvd hd).resolve_right hu)
  rw [←h] at ht
  exact ⟨h,mul_left_cancel₀ hh.2.ne_zero ht⟩

lemma peel_sum (hi : i ∈ I) (y : ℕ) (f : K[X] → ℂ) :
    ∑ d ∈ range (y+1), ∑ z ∈ ((B i).filter (fun P => P.natDegree=d)) ×ˢ
      (picked B (I.erase i) (y-d)), f (z.1*z.2) = ∑ A ∈ picked B I y, f A := by
  rw [sum_sigma' (σ:=fun _ : ℕ => K[X] × K[X])]
  refine sum_bij (fun z _ => z.2.1*z.2.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨d,P,D⟩ hz
    obtain ⟨hd,h⟩ := mem_sigma.mp hz
    obtain ⟨hp,hD⟩ := mem_product.mp h
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    obtain ⟨hD,hD'⟩ := mem_filter.mp hD
    exact mem_filter.mpr ⟨assemble hi hp hD,by
      rw [natDegree_mul (hs.primes _ _ hp).2.ne_zero (hs.monic hD).1.ne_zero,hp',hD']
      exact Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hd))⟩
  · rintro ⟨d,P,D⟩ hz ⟨e,Q,E⟩ ht he
    obtain ⟨hp,_⟩ := mem_product.mp (mem_sigma.mp hz).2
    obtain ⟨hq,hE⟩ := mem_product.mp (mem_sigma.mp ht).2
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    obtain ⟨hq,hq'⟩ := mem_filter.mp hq
    obtain ⟨h1,h2⟩ := peel_unique hs hp hq (mem_filter.mp hE).1 he
    change P=Q at h1
    change D=E at h2
    change P.natDegree=d at hp'
    change Q.natDegree=e at hq'
    subst Q E d e
    rfl
  intro A ha
  obtain ⟨ha,hd⟩ := mem_filter.mp ha
  obtain ⟨P,hp,D,hD,rfl⟩ := peel hi ha
  rw [natDegree_mul (hs.primes _ _ hp).2.ne_zero (hs.monic hD).1.ne_zero] at hd
  refine ⟨⟨P.natDegree,P,D⟩,mem_sigma.mpr ⟨mem_range.mpr (by dsimp;omega),
    mem_product.mpr ⟨mem_filter.mpr ⟨hp,rfl⟩,mem_filter.mpr ⟨hD,?_⟩⟩⟩,rfl⟩
  dsimp;omega

end
end ShiftFactor
