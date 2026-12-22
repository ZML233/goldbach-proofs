import Conjectures.TwinPrimes.FqoddShiftedPrimeAndT45Main.Part06PacketSlice
-- SPDX-License-Identifier: Apache-2.0

-- PacketPeak
-- LongAverage
namespace ShiftFactor.Packet
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n L : ℕ} (b : Packet false r c n)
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
    exact (b.flat rfl).restrict (by positivity) ha hp hd G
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
end ShiftFactor.Packet

-- InputMass
namespace ShiftFactor
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] {M F G : K[X]} {n l : ℕ}
namespace Packet
variable [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} (b : Packet false r c n)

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

end Packet
end
end ShiftFactor

-- Exceptional
namespace ShiftFactor.Packet
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n L : ℕ} (b : Packet false r c n)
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
end ShiftFactor.Packet

-- PrimeGain
namespace ShiftFactor.Packet
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n d : ℕ} (b : Packet false r c n)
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
end ShiftFactor.Packet

-- PrimeSlice
namespace ShiftFactor.Packet
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n d : ℕ} (b : Packet false r c n)
  {A M : K[X]} {l : ℕ}

lemma within_band (i : Fin (p.count (p.level n))) (d : ℕ)
    (h : ((b.B i).filter (fun P => P.natDegree=d)).Nonempty) :
    (b.B i).filter (fun P => P.natDegree=d) = freeLayer b.H d ∧
      p.width (p.level n) ≤ d := by
  obtain ⟨P,hP⟩ := h
  obtain ⟨hp,rfl⟩ := mem_filter.mp hP
  have he (G : K[X]) : G ∈ b.B i ↔
      primeP G ∧ p.base^i.val*p.width (p.level n) ≤ G.natDegree ∧
      G.natDegree < p.C*(p.base^i.val*p.width (p.level n)) ∧ ¬G ∣ b.H := mem_band
  refine ⟨?_,(b.bands.prime_data i _ hp).2.1⟩
  obtain ⟨_,h1,h2,_⟩ := (he P).mp hp
  ext G
  rw [mem_filter,he,mem_freeLayer]
  constructor
  · rintro ⟨⟨hg,_,_,hc⟩,hd⟩;exact ⟨hg,hd,hc⟩
  rintro ⟨hg,hd,hc⟩;exact ⟨⟨hg,hd.symm ▸ h1,hd.symm ▸ h2,hc⟩,hd⟩

lemma tail_bound (hm : M.Monic) (χ : Char M l) (I : Finset (Fin (p.count (p.level n)))) (j : ℕ) :
    ‖∑ D ∈ picked b.B I j, ray χ D‖ ≤ (Fintype.card K:ℝ)^j := by
  refine (norm_sum_le _ _).trans ?_
  have hh : picked b.B I j ⊆ monics K j := fun D hd =>
    mem_monics.mpr ⟨(b.bands.pick hd).1,(b.bands.pick hd).2.1⟩
  refine (sum_le_sum (fun D _ => ray_bdd hm χ D)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_one,←Nat.cast_pow,←monics_card]
  exact Nat.cast_le.mpr (card_le_card hh)

lemma slice_gain (hs : Stage r n) (ha : A.Monic) (hl : A.natDegree ≤ r.span n)
    {χ : Char (b.modulus A) (b.digits (r.span n))} (hχ : χ ≠ 1)
    (i : Fin (p.count (p.level n))) (hd : d ≤ b.y) :
    ‖∑ z ∈ ((b.B i).filter (fun P => P.natDegree=d)) ×ˢ
      (picked b.B (b.I.erase i) (b.y-d)), ray χ (z.1*z.2)‖ ≤ b.Y/r.factor n^20100 := by
  rcases eq_empty_or_nonempty ((b.B i).filter (fun P => P.natDegree=d)) with he|he
  · rw [he,empty_product,sum_empty,norm_zero]
    have := b.Y_pos; have := hs.factor_pos
    positivity
  obtain ⟨he,hw⟩ := b.within_band i _ he
  rw [he,sum_product]
  have hf (P) (hp : P ∈ freeLayer b.H d) :
      (∑ D ∈ picked b.B (b.I.erase i) (b.y-d), ray χ (P*D)) =
        ray χ P * ∑ D ∈ picked b.B (b.I.erase i) (b.y-d), ray χ D := by
    rw [mul_sum]
    exact sum_congr rfl fun D hD => FqMonicThree.TrueL.rayWeight_mul K _ _ χ
      (mem_freeLayer.mp hp).1.1 (b.bands.pick hD).1
  rw [sum_congr rfl hf,←sum_mul,norm_mul]
  have := hs.factor_pos
  refine (mul_le_mul (b.prime_gain hs ha hl hw (hd.trans b.limit) hχ)
    (b.tail_bound (b.mod_monic ha) χ _ _) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [div_mul_eq_mul_div,←pow_add,Nat.add_sub_of_le hd,Y]

end
end ShiftFactor.Packet

-- Symbol
namespace ShiftFactor
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section


namespace Packet
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Packet false r c n)
  {A B : K[X]}

def stamps (A : K[X]) := ticket (b.modulus A) (b.digits (r.span n))

lemma stamp_unit (hs : Stage r n) (ha : A.Monic) (hl : A.natDegree ≤ r.span n)
    (hb : B ∈ b.S) : IsCoprime B (b.modulus A) := by
  refine IsCoprime.mul_right (((b.mem_pick hb).2).of_isCoprime_of_dvd_right
    (normalize_dvd_iff.mpr (dvd_refl _))) ?_
  by_contra h
  obtain ⟨P,hp,hd,he⟩ := prime_obstruction (b.pick_ne hb) h
  have := (b.pick_large hb hp hd).trans ((natDegree_le_of_dvd he ha.ne_zero).trans hl)
  have := hs.room
  have := hs.quad_one
  unfold Regime.span at *
  omega

lemma stamp_gain (hs : Stage r n) (ha : A.Monic) (hl : A.natDegree ≤ r.span n)
    {χ : Char (b.modulus A) (b.digits (r.span n))} (hχ : χ ≠ 1) :
    ‖∑ B ∈ b.S, (χ (b.stamps A B):ℂ)‖ ≤ b.Y/r.factor n^20099 := by
  have he (B) (hb : B ∈ b.S) : (χ (b.stamps A B):ℂ) = ray χ B := by
    have h1 := (mem_monics.mp (b.mem_pick hb).1).1
    have h2 := b.stamp_unit hs ha hl hb
    rw [stamps,ticket_val h1 h2,ray,FqMonicThree.TrueL.rayWeight,dite_eq_left ⟨h1,h2⟩]
    rfl
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < b.I.card by rw [b.number];exact hs.one)
  rw [sum_congr rfl he]
  unfold S B H
  rw [←peel_sum b.bands hi b.y (ray χ)]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (fun d hd => b.slice_gain hs ha hl hχ i
      (Nat.le_of_lt_succ (mem_range.mp hd)))).trans ?_
  rw [sum_const,nsmul_eq_mul,card_range]
  refine trade hs.factor_one b.Y_pos.le (i:=1) ?_ le_rfl
  rw [pow_one]
  exact (by exact_mod_cast Nat.succ_le_succ b.limit :
    (↑(b.y+1:ℕ):ℝ) ≤ (n:ℝ)+1).trans hs.n_size

lemma stamp_low (hs : Stage r n) (ha : A.Monic) (hl : A.natDegree ≤ r.span n)
    {D : K[X]} (hb : B ∈ b.S) (hd : D ∈ b.S)
    (he : b.down A (r.span n) (b.stamps A B) = b.down A (r.span n) (b.stamps A D)) :
    Agree A b.y (r.span n) B D :=
  shrink_low (dvd_mul_left _ _) (Nat.le_add_left _ _)
    (mem_monics.mp (b.mem_pick hb).1).1 (mem_monics.mp (b.mem_pick hd).1).1
    (b.stamp_unit hs ha hl hb) (b.stamp_unit hs ha hl hd)
    (b.pick_degree hb) (b.pick_degree hd) he

end Packet
end
end ShiftFactor

-- Dichotomy
namespace ShiftFactor.Packet
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Packet false r c n)
  {A P : K[X]} {w z : K[X] → ℂ}

def LocalWeight (A : K[X]) (z : K[X] → ℂ) :=
  (∀ B ∈ b.S, ‖z B‖ ≤ 1) ∧
  ∀ B ∈ b.S, ∀ D ∈ b.S, Agree A b.y (r.span n) B D → z B=z D

lemma nontrivial (hs : Stage r n) (ha : A.Monic) (hl : A.natDegree ≤ r.span n)
    (hz : b.LocalWeight A z) {χ : Char (b.modulus A) (b.digits (r.span n))}
    (hχ : ¬∀ u, b.down A (r.span n) u = 1 → χ u=1) :
    ‖Motion.symbol b.S (b.stamps A) z χ‖ ≤ b.Y/r.factor n^20000 := by
  let _ := adjoinFinite ha
  let _ := Fintype.ofFinite (TruncAt K (r.span n))
  have := hs.factor_pos
  have := b.Y_pos
  have he (ψ : GroupDual (LowGroup A (r.span n))) :
      χ*(ψ.comp (b.down A (r.span n))) ≠ 1 := by
    intro h
    apply hχ
    intro u hu
    have he := DFunLike.congr_fun h u
    rwa [MonoidHom.mul_apply,MonoidHom.comp_apply,hu,map_one,mul_one,MonoidHom.one_apply] at he
  refine (Motion.low_weight (b.down A (r.span n)) χ (A:=b.Y/r.factor n^20099)
    (by positivity) hz.1 (fun B hb D hd h => hz.2 B hb D hd (b.stamp_low hs ha hl hb hd h))
    (fun ψ => b.stamp_gain hs ha hl (he ψ))).trans ?_
  refine trade hs.factor_one b.Y_pos.le (i:=41) ?_ (by decide)
  exact (by exact_mod_cast low_size ha (r.span n) :
    (Fintype.card (LowGroup A (r.span n)):ℝ) ≤ (Fintype.card K:ℝ)^(A.natDegree+r.span n+1)).trans
    (hs.low_count hl)

def mixture (A Q P : K[X]) (z : K[X] → ℂ) :=
  (spin _ _).blend b.S (b.stamps A) z (b.vector A (r.span n) Q (b.long P))

lemma dichotomy (hs : Stage r n) (ha : A.Monic) (hl : A.natDegree ≤ r.span n)
    (hz : b.LocalWeight A z)
    (hw : Imitates (monics K b.j) (tag A (r.span n)) (b.long P) w)
    [Fintype (Space (b.modulus A) (b.digits (r.span n)))] (Q : K[X]) :
    Motion.sqMass (b.mixture A Q P z) ≤
      (b.Y/r.factor n^20000)^2 * Motion.sqMass (b.vector A (r.span n) Q (b.long P))
      + b.Y^2 * Motion.sqMass (b.vector A (r.span n) Q w) := by
  let _ := adjoinFinite (b.mod_monic ha)
  apply Motion.multiplier
  · intro χ
    by_cases h : ∀ u, b.down A (r.span n) u = 1 → χ u=1
    · exact Or.inr (b.exceptional ha hw χ h Q)
    exact Or.inl (b.nontrivial hs ha hl hz h)
  intro χ
  exact (Motion.symbol_le hz.1 _ χ).trans (by unfold Y;exact_mod_cast b.set_small)

end
end ShiftFactor.Packet

-- VectorMass
namespace ShiftFactor.Packet
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n k : ℕ} (b : Packet false r c n)
  {A P : K[X]} {w z : K[X] → ℂ}

lemma row_bound (Q : K[X]) {T : ℝ} (hw : ∑ F ∈ monics K b.j, ‖w F‖ ≤ (Fintype.card K:ℝ)^b.j / T)
    (ht : 0 < T) :
    ∑ x ∈ b.X, ‖b.rowProduct Q w x‖ ≤ (Fintype.card K:ℝ)^n/T := by
  rw [X,sources,sum_product]
  have hu (M : K[X]) : ∑ F ∈ monics K b.j, ‖b.rowProduct Q w (M,F)‖ ≤
      (Fintype.card K:ℝ)^b.j / T := by
    refine (sum_le_sum fun F _ => ?_).trans hw
    rw [rowProduct,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (b.short_small _ _)
  refine (sum_le_sum (fun M _ => hu M)).trans ?_
  rw [sum_const,nsmul_eq_mul,monics_card,Nat.cast_pow,←mul_div_assoc,←pow_add,b.size_power]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) (norm_ge _)) ht.le

lemma vector_mass [Fintype (Space (b.modulus A) (b.digits (r.span n)))]
    (hs : Stage r n) (ha : A.Monic) (Q : K[X])
    (hw : ∀ F ∈ monics K b.j, ‖w F‖ ≤ 1)
    (hc : ∑ F ∈ monics K b.j, ‖w F‖ ≤ (Fintype.card K:ℝ)^b.j / r.factor n^(2*k)) :
    Motion.sqMass (b.vector A (r.span n) Q w) ≤
      (Fintype.card K:ℝ)^n * r.factor n/r.factor n^k := by
  have := hs.factor_pos
  have ht : ∀ x ∈ b.X, ‖b.rowProduct Q w x‖ ≤ 1 := by
    intro x hx
    rw [rowProduct,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (b.short_small _ _)).trans
      (hw _ (mem_product.mp hx).2)
  apply le_of_sq_le_sq _ (by positivity)
  refine (b.entries_mass (M:=b.modulus A) (l:=b.digits (r.span n))
    (by rw [b.digit_room ha];omega) ht).trans ?_
  refine (mul_le_mul (b.row_bound Q hc (by positivity))
    (mul_le_mul_of_nonneg_left (hs.cost (k:=3) (by decide)) (by positivity))
    (mul_nonneg (by positivity) (divCost_pos _ _)) (by positivity)).trans ?_
  rw [mul_comm 2 k,pow_mul,div_pow,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (by rw [sq];gcongr;exact le_mul_of_one_le_right (by positivity) hs.factor_one) (by positivity)

lemma small_vector [Fintype (Space (b.modulus A) (b.digits (r.span n)))]
    (hs : Stage r n) (ha : A.Monic) (Q P : K[X]) :
    Motion.sqMass (b.vector A (r.span n) Q (b.long P)) ≤
      (Fintype.card K:ℝ)^n * r.factor n := by
  have hc : ∑ F ∈ monics K b.j, ‖b.long P F‖ ≤ (Fintype.card K:ℝ)^b.j / r.factor n^(2*0) := by
    simpa [monics_card] using sum_le_sum (s:=monics K b.j) fun F _ => b.long_small P F
  simpa using b.vector_mass (k:=0) hs ha Q (fun F _ => b.long_small P F) hc

end
end ShiftFactor.Packet

-- Mixture
namespace ShiftFactor
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section


namespace Packet
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Packet false r c n)
  {A P : K[X]} {z : K[X] → ℂ}

theorem mixture_mass [Fintype (Space (b.modulus A) (b.digits (r.span n)))]
    (hs : Stage r n) (ha : A.Monic) (hl : A.natDegree ≤ r.span n) (hz : b.LocalWeight A z)
    (hp : P ≠ 0) (hd : P.natDegree ≤ r.cut n) (Q : K[X]) :
    Motion.sqMass (b.mixture A Q P z) ≤ (Fintype.card K:ℝ)^n*b.Y^2/r.factor n^30000 := by
  obtain ⟨w,hw,hc⟩ := b.long_average ha hp (L:=r.span n)
    ((Nat.add_le_add (Nat.add_le_add_right hl _) hd).trans hs.ap_room)
  have hh : ∑ F ∈ monics K b.j, ‖w F‖ ≤ (Fintype.card K:ℝ)^b.j / r.factor n^(2*40000) := by
    unfold apSize Regime.apLoss at hc
    rw [show (r.order n)^2 = r.quad n from rfl,r.factor_pow] at hc
    exact hc.trans (trade hs.factor_one (by positivity) (hs.low_count hl) (by decide))
  have ht := b.vector_mass (k:=40000) hs ha Q hw.small hh
  refine (b.dichotomy hs ha hl hz hw Q).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left (b.small_vector hs ha Q P) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left ht (sq_nonneg _))).trans (mass_combine hs.factor_big (by positivity))

end Packet
end
end ShiftFactor
