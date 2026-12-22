import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part22LongAverage
-- SPDX-License-Identifier: Apache-2.0

-- PrimeSlice
namespace ShiftFactor.Batch
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n d : ℕ} (b : Batch r c n)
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
end ShiftFactor.Batch

-- Symbol
namespace ShiftFactor
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

lemma trade {Z X C : ℝ} {i j k : ℕ} (hz : 1 ≤ Z) (hx : 0 ≤ X)
    (hc : C ≤ Z^i) (he : i+j ≤ k) : C * (X/Z^k) ≤ X/Z^j := by
  have hp : 0 < Z := by linarith
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),mul_comm C,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hc (by positivity)).trans
      ((pow_add Z _ _).symm.le.trans (pow_le_pow_right₀ hz he))) hx

namespace Batch
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Batch r c n)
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

end Batch

end
end ShiftFactor

-- Dichotomy
namespace ShiftFactor.Batch
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Batch r c n)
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
end ShiftFactor.Batch

-- VectorMass
namespace ShiftFactor.Batch
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n k : ℕ} (b : Batch r c n)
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
end ShiftFactor.Batch

-- Mixture
namespace ShiftFactor
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

lemma mass_combine {Z N Y : ℝ} (hz : 2 ≤ Z) (hn : 0 ≤ N) :
    (Y/Z^20000)^2*(N*Z) + Y^2*(N*Z/Z^40000) ≤ N*Y^2/Z^30000 := by
  have hp : 0 < Z := by linarith
  rw [div_pow,←pow_mul,show 20000*2=40000 from rfl,div_mul_eq_mul_div,←mul_div_assoc,
    ←add_div,show Y^2*(N*Z)+Y^2*(N*Z)=2*Z*(N*Y^2) by ring,mul_div_assoc]
  refine trade (by linarith : 1 ≤ Z) (by positivity) (i:=2) ?_ (by decide)
  rw [sq];gcongr

namespace Batch
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Batch r c n)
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

end Batch

end
end ShiftFactor

-- Translation
namespace ShiftFactor.Batch
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n L : ℕ} (b : Batch r c n)
  {A U V t s : K[X]}

lemma translate_monic (hv : V ∈ monics K (n+b.y)) (ht : t ∈ ball K b.y) :
    V+b.H*t ∈ monics K (n+b.y) := by
  refine monic_perturb hv ((length_mul b.shift_ne).mpr ?_)
  exact (mem_ball.mp ht).trans_le (by exact_mod_cast
    (show b.y ≤ n+b.y-b.H.natDegree by have := b.shift_le;omega))

def code (A : K[X]) (L : ℕ) (t : K[X]) := tag A L (Polynomial.X^b.y+t)

lemma code_iff (A : K[X]) (L : ℕ) (hs : s ∈ ball K b.y) (ht : t ∈ ball K b.y) :
    b.code A L s = b.code A L t ↔ Agree A b.y L s t := by
  have hm {a : K[X]} (h : a ∈ ball K b.y) :
      (Polynomial.X^b.y+a).Monic ∧ (Polynomial.X^b.y+a).natDegree=b.y :=
    mem_monics.mp (mem_form.mpr ⟨a,mem_degreeLT.mpr (mem_ball.mp h),rfl⟩)
  rw [code,code,tag_iff A L (hm hs).1 (hm ht).1 (hm hs).2 (hm ht).2]
  simp only [Agree,add_sub_add_left_eq_sub]

def index (A : K[X]) (L : ℕ) := tag (b.modulus A) (b.digits L)

lemma index_eq (A : K[X]) (L : ℕ) (hu : U ∈ monics K (n+b.y)) (hv : V ∈ monics K (n+b.y)) :
    b.index A L U = b.index A L V ↔
      b.H*A ∣ U-V ∧ (U-V).degree < ↑(n+b.y-b.digits L) := by
  rw [index,tag_iff _ _ (mem_monics.mp hu).1 (mem_monics.mp hv).1
    (mem_monics.mp hu).2 (mem_monics.mp hv).2,Agree,modulus]
  exact and_congr ((normalize_associated b.H).mul_right A).dvd_iff_dvd_left Iff.rfl

lemma translate_eq (A : K[X]) (L : ℕ) (hu : U ∈ monics K (n+b.y)) (hv : V ∈ monics K (n+b.y))
    (ht : t ∈ ball K b.y) :
    b.index A L (U+b.H*t) = b.index A L (V+b.H*t) ↔ b.index A L U = b.index A L V := by
  rw [b.index_eq _ _ (b.translate_monic hu ht) (b.translate_monic hv ht),b.index_eq _ _ hu hv, add_sub_add_right_eq_sub]

lemma translate_iff (A : K[X]) (L : ℕ) (hu : U ∈ monics K (n+b.y)) (hv : V ∈ monics K (n+b.y))
    (ht : t ∈ ball K b.y) :
    b.index A L U = b.index A L (V+b.H*t) ↔
      ∃ s ∈ ball K b.y, b.code A L s=b.code A L t ∧ U-V=b.H*s := by
  rw [b.index_eq A L hu (b.translate_monic hv ht),←sub_sub]
  have hd : n+b.y-b.digits L-b.H.natDegree=b.y-L := by
    unfold digits;have := b.shift_le;omega
  have he (s) (hs : s ∈ ball K b.y) (hh : U-V=b.H*s) :
      (b.H*A ∣ U-V-b.H*t ∧ (U-V-b.H*t).degree < ↑(n+b.y-b.digits L)) ↔
      b.code A L s=b.code A L t := by
    rw [hh,←mul_sub,mul_dvd_mul_iff_left b.shift_ne,length_mul b.shift_ne,hd,b.code_iff A L hs ht]
    rfl
  constructor
  · intro h
    obtain ⟨z,hz⟩ := h.1
    have hh : U-V=b.H*(A*z+t) := by rw [mul_add,←mul_assoc,←hz,sub_add_cancel]
    have hs : A*z ∈ ball K b.y := by
      have hh' := h.2
      rw [hz,mul_assoc,length_mul b.shift_ne,hd] at hh'
      exact ball_mono (mem_ball.mpr hh') (Nat.sub_le _ _)
    exact ⟨_,ball_add hs ht,(he _ (ball_add hs ht) hh).mp h,hh⟩
  rintro ⟨s,hs,hc,hh⟩
  exact (he _ hs hh).mpr hc

end
end ShiftFactor.Batch
