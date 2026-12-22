import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part16Uniform
-- SPDX-License-Identifier: Apache-2.0

-- Extract
namespace ShiftFactor
open Polynomial Finset ExtractAux
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {D M P F h : K[X]} {s : K} {lam : Bool} {x : ℝ}
  {a j m n u w W c : ℕ} {B : Fin m → Finset (K[X])}

def shifted (s : K) (h D M F : K[X]) := Polynomial.C s*(D*M*F)+h

lemma shifted_mon {δ : ℝ} (h0 : shape δ n a s h) (hd : D.Monic) (hn : a+D.natDegree+j=n)
    (hm : M ∈ monics K a) (hf : F ∈ monics K j) :
    shifted s h D M F ∈ monics K n := by
  exact h0.monic (mon_product (mon_product (mem_monics.mpr ⟨hd,rfl⟩) hm rfl) hf (by omega))

lemma Plan.entry_trunc (p : Plan) (lam : Bool) (u : ℕ) (hs : s ≠ 0)
    (hf : Polynomial.C s*(M*F)+h ∈ monics K n) :
    p.entry lam n u s h M F = truncated (p.inventory (shift s h) n) u lam (Polynomial.C s*(M*F)+h) := by
  unfold entry hit mask Sparse few kernel truncated
  rw [signs_eq lam (mem_monics.mp hf).1]
  have ht : hits (p.inventory (shift s h) n) (Polynomial.C s*(M*F)+h) =
      hits (p.inventory (shift s h) n) (M*F-shift s h) := by
    rw [←affine hs,hits_scaled hs]
  simp only [ht,not_lt]

def squareError (m u n : ℕ) : ℝ := 1+2^m*(n:ℝ)^u

lemma Segments.error_single (hs : Segments (shift s h) B w W c)
    (hf : F ∈ monics K n) (lam : Bool) (u : ℕ) :
    |truncated B u lam F - rebuilt B u lam F| ≤ squareError m u n := by
  obtain ⟨hm,hn⟩ := mem_monics.mp hf
  rw [←hn,squareError]
  refine (abs_sub _ _).trans (add_le_add ?_ (hs.rebuild_bound hm.ne_zero u lam))
  unfold truncated
  rw [value_eq]
  split_ifs <;> norm_num

lemma Segments.error_row (hs : Segments (shift s h) B w W c)
    (hs' : s ≠ 0) (hj : 2*W ≤ j)
    (H : ∀ F ∈ monics K j, Polynomial.C s*(M*F)+h ∈ monics K n)
    {b : K[X] → ℝ} (hb : ∀ F, |b F| ≤ 1) (u : ℕ) (lam : Bool) :
    |∑ F ∈ monics K j, b F*(truncated B u lam (Polynomial.C s*(M*F)+h) - rebuilt B u lam (Polynomial.C s*(M*F)+h))| ≤
      ((Fintype.card K:ℝ)^j/(Fintype.card K:ℝ)^w)*((m:ℝ)*c)*squareError m u n := by
  let f (F : K[X]) := b F*(truncated B u lam (Polynomial.C s*(M*F)+h) - rebuilt B u lam (Polynomial.C s*(M*F)+h))
  have he : ∑ F ∈ sqBad B s h M j, f F = ∑ F ∈ monics K j, f F := by
    refine sum_subset (filter_subset _ _) fun F hf hn => ?_
    have hc : cleanAt B (Polynomial.C s*(M*F)+h) := by_contra fun hh => hn (mem_filter.mpr ⟨hf,hh⟩)
    unfold f
    rw [hs.rebuild (mem_monics.mp (H F hf)).1.ne_zero hc,sub_self,mul_zero]
  change |∑ F ∈ monics K j, f F| ≤ _
  rw [←he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _F ∈ sqBad B s h M j, squareError m u n := by
      refine sum_le_sum fun F hF => ?_
      unfold f
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hb _)).trans
        (hs.error_single (H F (mem_filter.mp hF).1) lam u)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hs.square_sum hs' hj M) (by unfold squareError;positivity)

end
end ShiftFactor

-- Slices
namespace ShiftFactor
open Finset Polynomial ExtractAux
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {m u n : ℕ} {B : Fin m → Finset (K[X])}
  {I : Finset (Fin m)} {F : K[X]}

def divisibleSum (S : Finset (K[X])) (γ : K[X] → ℝ) (F : K[X]) :=
  ∑ A ∈ S.filter (· ∣ F), γ (F/A)

lemma slice_weight (B : Fin m → Finset (K[X])) (u : ℕ) (lam : Bool) (I : Finset (Fin m))
    (hf : F ≠ 0) (hn : F.natDegree = n) :
    selectedWeight B u lam I F = ∑ y ∈ range (n+1),
      divisibleSum (picked B I y) (weight B u lam I) F := by
  have hm : ∀ A ∈ (products B I).filter (· ∣ F), A.natDegree ∈ range (n+1) := by
    exact fun _ ha => mem_range.mpr (Nat.lt_succ_of_le
      ((natDegree_le_of_dvd (mem_filter.mp ha).2 hf).trans_eq hn))
  unfold selectedWeight
  rw [←sum_fiberwise_of_maps_to hm]
  exact sum_congr rfl fun _ _ => by rw [divisibleSum,picked,filter_comm]

variable [Fintype K]

def bilinear (a j : ℕ) (s : K) (h D : K[X]) (α β : K[X] → ℝ) (f : K[X] → ℝ) :=
  ∑ M ∈ monics K a, ∑ F ∈ monics K j, α M * β F * f (shifted s h D M F)

def extracted (a j : ℕ) (s : K) (h D : K[X]) (α β : K[X] → ℝ) (S : Finset (K[X])) (γ : K[X] → ℝ) :=
  bilinear a j s h D α β (divisibleSum S γ)

lemma sum_slices {s : K} {h D : K[X]} {a j : ℕ} (B : Fin m → Finset (K[X]))
    (u : ℕ) (lam : Bool) (α β : K[X] → ℝ)
    (he : ∀ M ∈ monics K a, ∀ F ∈ monics K j, shifted s h D M F ∈ monics K n) :
    bilinear a j s h D α β (rebuilt B u lam) =
      (-1:ℝ)^u * ∑ I ∈ (univ : Finset (Fin m)).powersetCard u, ∑ y ∈ range (n+1),
        extracted a j s h D α β (picked B I y) (weight B u lam I) := by
  unfold extracted bilinear
  simp only [mul_sum]
  conv => rhs; arg 2; ext; rw [sum_comm]
  conv => rhs; rw [sum_comm]
  refine sum_congr rfl fun M hM => ?_
  conv => rhs; arg 2; ext; rw [sum_comm]
  conv => rhs; rw [sum_comm]
  refine sum_congr rfl fun F hF => ?_
  obtain ⟨hm,hd⟩ := mem_monics.mp (he M hM F hF)
  unfold rebuilt
  simp only [fun I => slice_weight B u lam I hm.ne_zero hd,mul_sum]
  exact sum_congr rfl fun I _ => sum_congr rfl fun y _ => by ring

theorem extracted_sum_bound {s : K} {h D : K[X]} {a j : ℕ} {α β : K[X] → ℝ}
    {R : ℝ} (hR : 0 ≤ R) {lam : Bool}
    (he : ∀ M ∈ monics K a, ∀ F ∈ monics K j, shifted s h D M F ∈ monics K n)
    (hw : ∀ I : Finset (Fin m), I.card = u → ∀ y ≤ n, ∀ γ : K[X] → ℝ, (∀ F, |γ F| ≤ 1) →
      |extracted a j s h D α β (picked B I y) γ| ≤ R) :
    |bilinear a j s h D α β (rebuilt B u lam)| ≤ (2:ℝ)^m*((n:ℝ)+1)*R := by
  rw [sum_slices B u lam α β he,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  have hi : (univ : Finset (Fin m)).powersetCard u ⊆ univ.powerset :=
    fun I hi => mem_powerset.mpr (mem_powersetCard.mp hi).1
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _I ∈ (univ : Finset (Fin m)).powersetCard u, ∑ _y ∈ range (n+1), R := by
      exact sum_le_sum fun I hI => (abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun y hy => hw I (mem_powersetCard.mp hI).2 y
          (Nat.le_of_lt_succ (mem_range.mp hy)) _ (weight_bound B u lam I))
    _ ≤ _ := by
      refine (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => sum_nonneg fun _ _ => hR)).trans_eq ?_
      simp [mul_assoc]

end
end ShiftFactor

-- Break
namespace ShiftFactor
open Polynomial Finset ExtractAux
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {a j n u w W : ℕ} {s : K} {h D : K[X]}
  {α β : K[X] → ℝ}

lemma Profile.shift_mem (hp : Profile r c n a j s h D α β) :
    ∀ M ∈ monics K a, ∀ F ∈ monics K j, shifted s h D M F ∈ monics K n :=
  fun _ hm _ hf => shifted_mon hp.admissible hp.factor hp.sizes hm hf

lemma Profile.error (hp : Profile r c n a j s h D α β)
    (hs : Segments (shift s h) (p.inventory (shift s h) n) w W p.C) (hj : 2*W ≤ j)
    (lam : Bool) (u : ℕ) :
    |p.piece lam n a j u s h D α β -
      bilinear a j s h D α β (rebuilt (p.inventory (shift s h) n) u lam)| ≤
      (Fintype.card K:ℝ)^(a+j)/(Fintype.card K:ℝ)^w *
        ((p.count (p.level n):ℝ)*p.C)*squareError (p.count (p.level n)) u n := by
  let t := p.count (p.level n)
  let q := (Fintype.card K:ℝ)
  let R := q^j/q^w*((t:ℝ)*p.C)*squareError t u n
  rw [Plan.piece,bilinear,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _M ∈ monics K a, R := by
      refine sum_le_sum fun M hM => ?_
      rw [←sum_sub_distrib]
      have hb (F) : |α M*β F| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hp.long_le F)).trans (hp.short_le M)
      have hv := hs.error_row hp.admissible.2.2.1 hj (M:=D*M) (hp.shift_mem M hM)
        (b:=fun F => α M*β F) hb u lam
      refine le_trans (le_of_eq (congrArg abs (sum_congr rfl ?_))) hv
      intro F hF
      rw [p.entry_trunc lam u hp.admissible.2.2.1 (hp.shift_mem M hM F hF),
        mul_sub,shifted]
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,monics_card,Nat.cast_pow,pow_add]
      unfold R q t
      ring

def ExtractBound (r : Regime p (Fintype.card K)) (c : ℝ) (n : ℕ) :=
  ∀ (a j : ℕ) (s : K) (h D : K[X]) (α β : K[X] → ℝ), Profile r c n a j s h D α β →
    ∀ I : Finset (Fin (p.count (p.level n))), I.card = r.order n → ∀ y ≤ n,
    ∀ γ : K[X] → ℝ, (∀ F, |γ F| ≤ 1) →
      |extracted a j s h D α β (picked (p.inventory (shift s h) n) I y) γ| ≤
        (Fintype.card K:ℝ)^(a+j)/(Fintype.card K:ℝ)^(2*r.loss (r.order n))

lemma Profile.break_bound (hp : Profile r c n a j s h D α β)
    (hs : Segments (shift s h) (p.inventory (shift s h) n) w W p.C) (hj : 2*W ≤ j)
    (hb : ExtractBound r c n) (lam : Bool) :
    |p.piece lam n a j (r.order n) s h D α β| ≤
      (Fintype.card K:ℝ)^(a+j)/(Fintype.card K:ℝ)^w *
        ((p.count (p.level n):ℝ)*p.C)*squareError (p.count (p.level n)) (r.order n) n +
      (2:ℝ)^p.count (p.level n)*((n:ℝ)+1)*
        ((Fintype.card K:ℝ)^(a+j)/(Fintype.card K:ℝ)^(2*r.loss (r.order n))) := by
  have h1 := hp.error hs hj lam (r.order n)
  have h2 := extracted_sum_bound (lam:=lam) (R:=(Fintype.card K:ℝ)^(a+j)/(Fintype.card K:ℝ)^(2*r.loss (r.order n))) (by positivity) hp.shift_mem (hb a j s h D α β hp)
  exact (abs_add_le _ _).trans (add_le_add h1 h2) |> le_trans (le_of_eq (by rw [sub_add_cancel]))

end
end ShiftFactor

-- Fund
namespace ShiftFactor
open Filter
noncomputable section

variable {m u n : ℕ} {N Q A c : ℝ}

lemma error_price (h : 2 ≤ N) (hn : (n:ℝ)+1 ≤ N) (hm : (2:ℝ)^m ≤ N) (u : ℕ) :
    squareError m u n ≤ N^(u+2) := by
  have hl : 1 ≤ N := by linarith
  have h1 : 1 ≤ N^(u+1) := one_le_pow₀ hl
  have h2 : (2:ℝ)^m*(n:ℝ)^u ≤ N^(u+1) := by
    rw [pow_succ']
    exact mul_le_mul hm (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by positivity)
  unfold squareError
  rw [show u+2=u+1+1 by omega,pow_succ]
  nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ N^(u+1) by positivity)]

lemma fund (h : 2 ≤ N) (hn : (n:ℝ)+1 ≤ N) (hm : (2:ℝ)^m ≤ N)
    (hc : 0 ≤ c) (hc' : c ≤ N) (ha : 0 ≤ A) (hq : N^(u+10) ≤ Q) :
    A/Q*((m:ℝ)*c)*squareError m u n + (2:ℝ)^m*(n+1:ℝ)*(A/N^8) ≤ A/N^4 := by
  have h₁ : 0 < N := by linarith
  have ht : (m:ℝ) ≤ N := le_trans (by exact_mod_cast (Nat.lt_two_pow_self.le : m ≤ 2^m)) hm
  calc
    _ ≤ A/N^(u+10)*(N*N)*N^(u+2) + N*N*(A/N^8) := by
      have := error_price h hn hm u
      unfold squareError at *
      gcongr
    _ = 2*A/N^6 := by rw [pow_add N u 10,pow_add N u 2];field_simp;ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : 2 ≤ N^2 := by nlinarith
      calc
        _ ≤ N^2*A*N^4 := by gcongr
        _ = _ := by ring

namespace Regime
variable {p : Plan} {q : ℕ} (r : Regime p q)

lemma square_room :
    ∀ᶠ n : ℕ in atTop, (r.B*r.order n)*(r.order n+10) ≤ p.width (p.level n) := by
  filter_upwards [r.grows.eventually (eventually_ge_atTop 1),
    r.outgrows_nat (11*r.B) 2] with n hu hh
  refine le_trans ?_ hh
  calc
    _ ≤ r.B*r.order n*(11*r.order n) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

lemma budget :
    ∀ᶠ n : ℕ in atTop, ∀ A : ℝ, 0 ≤ A →
      A/(q:ℝ)^p.width (p.level n) * ((p.count (p.level n):ℝ)*p.C)*
        squareError (p.count (p.level n)) (r.order n) n +
      (2:ℝ)^p.count (p.level n)*((n:ℝ)+1)*(A/(q:ℝ)^(2*r.loss (r.order n))) ≤
        A/(q:ℝ)^r.loss (r.order n) := by
  filter_upwards [r.grows.eventually (eventually_ge_atTop 1),eventually_ge_atTop p.C,
    r.square_room] with n hu hn hw A ha
  have hn' : 1 ≤ n := p.cpos.trans hn
  have hn1 : (n:ℝ)+1 ≤ (q:ℝ)^(r.B*r.order n) := by exact_mod_cast r.small_n hu
  have hv : 2 ≤ (n:ℝ)+1 := by exact_mod_cast (show 2 ≤ n+1 by omega)
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast ((by decide : 1 ≤ 2).trans r.qlarge)
  rw [loss,show 2*(4*r.B*r.order n)=r.B*r.order n*8 by ring,
    show 4*r.B*r.order n=r.B*r.order n*4 by ring,pow_mul _ _ 8,pow_mul _ _ 4]
  refine fund (hv.trans hn1) hn1 (le_trans ?_ hn1) (by positivity) (le_trans ?_ hn1) ha ?_
  · exact_mod_cast (powerset_le p hn').trans (Nat.le_succ _)
  · exact_mod_cast hn.trans (Nat.le_succ _)
  rw [←pow_mul]
  exact pow_le_pow_right₀ hq hw

end Regime
end
end ShiftFactor

-- ExtractGoal
namespace ShiftFactor
open Filter Finset Polynomial
open scoped Classical
noncomputable section

def ExtractGoal :=
  ∀ (p : Plan) (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (r : Regime p (Fintype.card K)) (c : ℝ),
    3 ≤ ringChar K → 0 < c → c < (1:ℝ)/4 → ∀ᶠ n : ℕ in atTop, ExtractBound r c n

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {a j n : ℕ} {s : K} {h D : K[X]}
  {α β : K[X] → ℝ}

lemma Plan.small_degree (p : Plan) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, 2*(p.degree (p.level n):ℝ) ≤ c*n := by
  filter_upwards [p.eventual_fits (half_pos hc)] with n h
  have hl : (1:ℝ) ≤ 2*(16*(p.count (p.level n):ℝ)*p.C)+1 := by
    exact le_add_of_nonneg_left (by positivity)
  have he := (le_mul_of_one_le_left (Nat.cast_nonneg (p.degree (p.level n))) hl).trans h
  linarith

lemma Profile.segments (hp : Profile r c n a j s h D α β)
    (hc : 0 < c) (hs : ∀ H : K[X], H ≠ 0 → H.natDegree ≤ n →
    ∀ a b : ℕ, a+b=n → c*n ≤ a → c*n ≤ b →
      Coverage H (p.inventory H n) a b p.η p.gain) :
    Segments (shift s h) (p.inventory (shift s h) n) (p.width (p.level n))
      (p.degree (p.level n)) p.C := by
  have h0 := hp.admissible
  exact p.has_segments (hs _ h0.shift_degree.1 h0.shift_degree.2 a (n-a)
    (Nat.add_sub_of_le (h0.le hc)) h0.1 (h0.second hc))

lemma Profile.scale (hp : Profile r c n a j s h D α β) (d : ℕ) :
    (Fintype.card K:ℝ)^(a+j)/(Fintype.card K:ℝ)^d =
      (Fintype.card K:ℝ)^n/(Fintype.card K:ℝ)^d/normP D := by
  rw [normP,eq_div_iff (by positivity),div_mul_eq_mul_div,←pow_add,
    show a+j+D.natDegree=n by rw [add_right_comm];exact hp.sizes]

theorem pieces_of_extract (h : ExtractGoal) : Pieces := by
  intro p K _ _ _ r c lam hk hc hc'
  filter_upwards [h p K r c hk hc hc',r.budget,p.supplies K hc,p.small_degree hc] with
    n hn hb hs hd a j s b D α β hp
  have hj : 2*p.degree (p.level n) ≤ j := by
    have hv := hd.trans (show c*n ≤ (j:ℝ) from
      (mul_le_mul_of_nonneg_right (by linarith : c ≤ 1/2+c/2) (Nat.cast_nonneg _)).trans hp.longer)
    exact_mod_cast hv
  exact (hp.break_bound (hp.segments hc hs) hj hn lam).trans
    ((hb _ (by positivity)).trans_eq (hp.scale _))

theorem pair_of_extract (h : ExtractGoal) : MainGoal ∧ SplitGoal :=
  pair_of_pieces (pieces_of_extract h)

end
end ShiftFactor

-- Cofactor
namespace ShiftFactor
open Polynomial
open Finset hiding normalize_gcd
open scoped Classical
noncomputable section

variable {K : Type} [Field K] {D H G g A L h F : K[X]} {s : K}

structure Common (D H g : K[X]) : Prop where
  monic : g.Monic
  left : g ∣ D
  right : g ∣ H
  all : ∀ P, P ∣ D → P ∣ H → P ∣ g

lemma exists_common (hd : D.Monic) (H : K[X]) : ∃ g, Common D H g := by
  classical
  refine ⟨GCDMonoid.gcd D H,?_,gcd_dvd_left _ _,gcd_dvd_right _ _,fun _ => dvd_gcd⟩
  simpa only [normalize_gcd] using monic_normalize
    (gcd_ne_zero_of_left (b:=H) hd.ne_zero)

lemma Common.divide (hc : Common D (shift s h) g) (hs : s ≠ 0)
    (M F : K[X]) : g ∣ shifted s h D M F := by
  unfold shifted
  rw [affine_dvd hs]
  exact dvd_sub ((hc.left.trans (dvd_mul_right ..)).trans (dvd_mul_right ..)) hc.right

lemma quotient_monic (hg : G.Monic) (ha : A.Monic) (hd : A ∣ G) :
    (G/A).Monic ∧ A.natDegree+(G/A).natDegree=G.natDegree ∧ A*(G/A)=G := by
  have he := EuclideanDomain.mul_div_cancel' ha.ne_zero hd
  have hm := ha.of_mul_monic_left (he.symm ▸ hg)
  exact ⟨hm,(natDegree_mul ha.ne_zero hm.ne_zero).symm.trans (congrArg natDegree he),he⟩

variable [Fintype K] [DecidableEq K] {n y : ℕ} {S : Finset (K[X])}

def cofactors (g : K[X]) (n y : ℕ) := (monics K (n-y)).filter (g ∣ ·)

lemma mem_cofactors (hG : G ∈ monics K n) (ha : A ∈ monics K y)
    (hg : g ∣ G) (hga : IsCoprime g A) (hd : A ∣ G) :
    G/A ∈ cofactors g n y := by
  obtain ⟨hm,hn⟩ := mem_monics.mp hG
  obtain ⟨hma,hy⟩ := mem_monics.mp ha
  obtain ⟨h1,h2,h3⟩ := quotient_monic hm hma hd
  exact mem_filter.mpr ⟨mem_monics.mpr ⟨h1,by omega⟩,
    hga.dvd_of_dvd_mul_left (by rwa [h3])⟩

lemma cofactor_card (hg : g.Monic) {n y : ℕ} (hy : y ≤ n) :
    ((cofactors g n y).card:ℝ) ≤
      (Fintype.card K:ℝ)^n / ((Fintype.card K:ℝ)^y * normP g) := by
  unfold cofactors normP
  by_cases he : n-y < g.natDegree
  · rw [empty_multiples K he,card_empty,Nat.cast_zero];positivity
  have hd := le_of_not_gt he
  rw [count_multiple hg hd,Nat.cast_pow]
  rw [le_div_iff₀ (by positivity),←pow_add,←pow_add,show n-y-g.natDegree+(y+g.natDegree)=n by omega]

def fiberWeight (S : Finset (K[X])) (G L : K[X]) : ℝ :=
  ∑ A ∈ S, if A*L=G then (1:ℝ) else 0

lemma cofactor_sum (hG : G ∈ monics K n) (hg : g ∣ G)
    (hs : ∀ A ∈ S, A ∈ monics K y ∧ IsCoprime g A) (γ : K[X] → ℝ) :
    divisibleSum S γ G = ∑ L ∈ cofactors g n y, γ L * fiberWeight S G L := by
  unfold divisibleSum fiberWeight
  simp only [sum_filter,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun A hA => ?_
  obtain ⟨ha,hc⟩ := hs A hA
  have hm := (mem_monics.mp ha).1
  by_cases hd : A ∣ G
  · rw [ite_eq_left hd,sum_eq_single_of_mem _ (mem_cofactors hG ha hg hc hd)]
    · rw [ite_eq_left (EuclideanDomain.mul_div_cancel' hm.ne_zero hd),mul_one]
    intro L _ hL
    have hn : A*L ≠ G := fun he => hL (mul_left_cancel₀ hm.ne_zero
      (he.trans (EuclideanDomain.mul_div_cancel' hm.ne_zero hd).symm))
    rw [ite_eq_right hn,mul_zero]
  rw [ite_eq_right hd,sum_eq_zero]
  intro L _
  rw [ite_eq_right (fun h => hd ⟨L,h.symm⟩),mul_zero]

end
end ShiftFactor

-- Collision
namespace ShiftFactor
open Polynomial Finset
open scoped Classical
noncomputable section

abbrev Point (K : Type) [Field K] := K[X] × K[X]

variable {K : Type} [Field K] {s : K} {D h g : K[X]} {S : Finset (K[X])}

def input (D : K[X]) (x : Point K) := D*x.1*x.2
def output (s : K) (h D : K[X]) (x : Point K) := shifted s h D x.1 x.2
def fee (α β : K[X] → ℝ) (x : Point K) := α x.1 * β x.2

variable [DecidableEq K]

def collision (X : Finset (Point K)) (s : K) (h D A B L : K[X]) (α β : K[X] → ℝ) :=
  (∑ x ∈ X, if A*L=output s h D x then fee α β x else 0)*
  (∑ z ∈ X, if B*L=output s h D z then fee α β z else 0)

def energy (X : Finset (Point K)) (s : K) (h D : K[X]) (α β : K[X] → ℝ)
    (S T : Finset (K[X])) :=
  ∑ A ∈ S, ∑ B ∈ S, ∑ L ∈ T, collision X s h D A B L α β

lemma energy_eq (X : Finset (Point K)) (s : K) (h D : K[X]) (α β : K[X] → ℝ)
    (S T : Finset (K[X])) :
    energy X s h D α β S T =
      ∑ L ∈ T, (∑ x ∈ X, fee α β x * fiberWeight S (output s h D x) L)^2 := by
  unfold energy collision fiberWeight
  conv => lhs; arg 2; ext; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun L _ => ?_
  have he : (∑ x ∈ X, fee α β x * ∑ A ∈ S, if A*L=output s h D x then (1:ℝ) else 0) =
      ∑ A ∈ S, ∑ x ∈ X, if A*L=output s h D x then fee α β x else 0 := by
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split <;> simp
  rw [he,sq,sum_mul_sum]

variable [Fintype K]
  {a j n y : ℕ} {α β γ : K[X] → ℝ}

def sources (K : Type) [Field K] [Fintype K] [DecidableEq K] (a j : ℕ) :=
  monics K a ×ˢ monics K j

lemma extracted_eq (hs : s ≠ 0) (hc : Common D (shift s h) g)
    (hS : ∀ A ∈ S, A ∈ monics K y ∧ IsCoprime A (shift s h))
    (he : ∀ M ∈ monics K a, ∀ F ∈ monics K j, shifted s h D M F ∈ monics K n)
    (α β γ : K[X] → ℝ) :
    extracted a j s h D α β S γ =
      ∑ L ∈ cofactors g n y, γ L * ∑ x ∈ sources K a j, fee α β x * fiberWeight S (output s h D x) L := by
  unfold extracted bilinear sources
  simp_rw [sum_product,mul_sum]
  conv => rhs;rw [sum_comm]
  refine sum_congr rfl fun M hM => ?_
  rw [sum_comm]
  refine sum_congr rfl fun F hF => ?_
  have ht (A) (hA : A ∈ S) := And.intro (hS A hA).1
    ((hS A hA).2.symm.of_isCoprime_of_dvd_left hc.right)
  rw [cofactor_sum (he M hM F hF) (hc.divide hs M F) ht,mul_sum]
  exact sum_congr rfl fun _ _ => by unfold fee output;dsimp;ring

lemma weighted_sq {X : Type*} (S : Finset X) (w f : X → ℝ) {B : ℝ}
    (hb : (S.card:ℝ) ≤ B) (hw : ∀ x, |w x| ≤ 1) :
    (∑ x ∈ S, w x*f x)^2 ≤ B * ∑ x ∈ S, (f x)^2 := by
  refine (sum_mul_sq_le_sq_mul_sq S w f).trans (mul_le_mul_of_nonneg_right ?_
    (sum_nonneg fun _ _ => sq_nonneg _))
  refine le_trans ?_ hb
  have ht := sum_le_sum (s:=S) (f:=fun x => w x ^2) (g:=fun _ => (1:ℝ))
    (fun F _ => by rw [←sq_abs];exact pow_le_one₀ (abs_nonneg _) (hw F))
  simpa using ht

theorem extracted_cs (hs : s ≠ 0) (hc : Common D (shift s h) g)
    (hS : ∀ A ∈ S, A ∈ monics K y ∧ IsCoprime A (shift s h))
    (he : ∀ M ∈ monics K a, ∀ F ∈ monics K j, shifted s h D M F ∈ monics K n)
    (hy : y ≤ n) (hγ : ∀ F, |γ F| ≤ 1) :
    extracted a j s h D α β S γ ^ 2 ≤
      ((Fintype.card K:ℝ)^n / ((Fintype.card K:ℝ)^y*normP g)) *
      energy (sources K a j) s h D α β S (cofactors g n y) := by
  rw [extracted_eq hs hc hS he,energy_eq]
  have ht := weighted_sq (cofactors g n y) γ (fun L =>
    ∑ x ∈ sources K a j, fee α β x * fiberWeight S (output s h D x) L) (cofactor_card hc.monic hy) hγ
  exact ht

end
end ShiftFactor

-- Batch
namespace ShiftFactor
open Polynomial Finset
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}

structure Batch (r : Regime p (Fintype.card K)) (c : ℝ) (n : ℕ) where
  a : ℕ
  j : ℕ
  s : K
  h : K[X]
  D : K[X]
  α : K[X] → ℝ
  β : K[X] → ℝ
  profile : Profile r c n a j s h D α β
  g : K[X]
  common : Common D (shift s h) g
  I : Finset (Fin (p.count (p.level n)))
  y : ℕ
  number : I.card = r.order n
  limit : y ≤ n
  bands : Segments (shift s h) (p.inventory (shift s h) n) (p.width (p.level n))
    (p.degree (p.level n)) p.C
  occupied : (picked (p.inventory (shift s h) n) I y).Nonempty

namespace Batch
variable {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Batch r c n)

def H := shift b.s b.h
def X := sources K b.a b.j
def B := p.inventory b.H n
def S := picked b.B b.I b.y
def T := cofactors b.g n b.y
def Q := energy b.X b.s b.h b.D b.α b.β b.S b.T
def target :=
  (Fintype.card K:ℝ)^n*(Fintype.card K:ℝ)^b.y*normP b.g /
    (normP b.D^2*(Fintype.card K:ℝ)^(4*r.loss (r.order n)))

lemma sign_ne : b.s ≠ 0 := b.profile.admissible.2.2.1
lemma shift_ne : b.H ≠ 0 := b.profile.admissible.shift_degree.1
lemma shift_le : b.H.natDegree ≤ n := b.profile.admissible.shift_degree.2

lemma mem_pick {A : K[X]} (ha : A ∈ b.S) : A ∈ monics K b.y ∧ IsCoprime A b.H :=
  let h := b.bands.pick ha
  ⟨mem_monics.mpr ⟨h.1,h.2.1⟩,h.2.2⟩

lemma degrees : r.order n*p.width (p.level n) ≤ b.y ∧
    b.y ≤ r.order n*p.degree (p.level n) := by
  obtain ⟨A,hA⟩ := b.occupied
  obtain ⟨ha,hy⟩ := mem_filter.mp hA
  have hd := b.bands.degree ha
  rwa [b.number,hy] at hd

lemma output_mem (x : Point K) (hx : x ∈ b.X) : output b.s b.h b.D x ∈ monics K n :=
  b.profile.shift_mem _ (mem_product.mp hx).1 _ (mem_product.mp hx).2

lemma input_mem (x : Point K) (hx : x ∈ b.X) : input b.D x ∈ monics K n := by
  obtain ⟨hm,hf⟩ := mem_product.mp hx
  exact mon_product (mon_product (mem_monics.mpr ⟨b.profile.factor,rfl⟩) hm rfl)
    hf (by rw [add_comm b.D.natDegree]; exact b.profile.sizes)

lemma fee_le (x : Point K) : |fee b.α b.β x| ≤ 1 := by
  rw [fee,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (b.profile.short_le _)).trans (b.profile.long_le _)

end Batch
end
end ShiftFactor

-- FromEnergy
namespace ShiftFactor
open Polynomial Finset Filter
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ}

lemma sq_factors {x y z w t : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hw : 0 < w) (ht : 0 < t) :
    (x / (y*z)) * (x*y*z/(w^2*t^4)) = (x/w/t^2)^2 := by field_simp

lemma Batch.extracted_le (b : Batch r c n) (hq : b.Q ≤ b.target)
    (γ : K[X] → ℝ) (hγ : ∀ F, |γ F| ≤ 1) :
    |extracted b.a b.j b.s b.h b.D b.α b.β b.S γ| ≤
      (Fintype.card K:ℝ)^(b.a+b.j)/(Fintype.card K:ℝ)^(2*r.loss (r.order n)) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  have hc := extracted_cs (α:=b.α) (β:=b.β) b.sign_ne b.common (fun _ h => b.mem_pick h)
    b.profile.shift_mem b.limit hγ
  refine hc.trans ((mul_le_mul_of_nonneg_left hq (by unfold normP;positivity)).trans_eq ?_)
  rw [target,mul_comm 4, pow_mul _ _ 4,mul_comm 2,pow_mul _ _ 2]
  rw [sq_factors (by positivity) (by positivity) (by unfold normP;positivity)
    (by unfold normP;positivity) (by positivity)]
  have hx : (Fintype.card K:ℝ)^n/normP b.D = (Fintype.card K:ℝ)^(b.a+b.j) := by
    rw [normP,div_eq_iff (by positivity),←pow_add]
    exact congrArg ((Fintype.card K:ℝ)^·) (by rw [add_right_comm];exact b.profile.sizes.symm)
  rw [hx]

def EnergyGoal :=
  ∀ (p : Plan) (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (r : Regime p (Fintype.card K)) (c : ℝ),
    3 ≤ ringChar K → 0 < c → c < (1:ℝ)/4 →
    ∀ᶠ n : ℕ in atTop, ∀ b : Batch r c n, b.Q ≤ b.target

theorem extract_of_energy (h : EnergyGoal) : ExtractGoal := by
  intro p K _ _ _ r c hk hc hc'
  filter_upwards [h p K r c hk hc hc',p.supplies K hc]
    with n hn hs a j s g D α β hp I hI y hy γ hγ
  obtain ⟨G,hG⟩ := exists_common hp.factor (shift s g)
  rcases eq_empty_or_nonempty (picked (p.inventory (shift s g) n) I y) with he|he
  · rw [he]
    simp only [extracted,bilinear,divisibleSum,filter_empty,sum_empty,mul_zero,sum_const_zero,abs_zero]
    positivity
  let b : Batch r c n := ⟨a,j,s,g,D,α,β,hp,G,hG,I,y,hI,hy,hp.segments hc hs,he⟩
  exact b.extracted_le (hn b) γ hγ

theorem pair_of_energy (h : EnergyGoal) : MainGoal ∧ SplitGoal :=
  pair_of_extract (extract_of_energy h)

end
end ShiftFactor

-- Divisor
namespace ShiftFactor
open Polynomial Finset
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {F A B : K[X]} {n : ℕ}

def divs (F : K[X]) := (upto K F.natDegree).filter (· ∣ F)
def tau (F : K[X]) := ((divs F).card:ℝ)

lemma tau_pos (F : K[X]) : 0 ≤ tau F := Nat.cast_nonneg _

lemma mem_divs (hf : F ≠ 0) : A ∈ divs F ↔ A.Monic ∧ A ∣ F := by
  rw [divs,mem_filter,mem_upto]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,natDegree_le_of_dvd h.2 hf⟩,h.2⟩⟩

lemma tau_mul (ha : A ≠ 0) (hb : B ≠ 0) : tau (A*B) ≤ tau A*tau B := by
  have hs : (divs (A*B)).card ≤ (divs A ×ˢ divs B).card := by
    refine card_le_card_of_surjOn (fun x => x.1*x.2) ?_
    intro F hf
    obtain ⟨hm,hd⟩ := (mem_divs (mul_ne_zero ha hb)).mp hf
    obtain ⟨a,b,h1,h2,h3⟩ := dvd_mul.mp hd
    have hu : normalize a * normalize b = F := by
      rw [←normalize_mul,←h3,hm.normalize_eq_self]
    exact ⟨(normalize a,normalize b),mem_product.mpr
      ⟨(mem_divs ha).mpr ⟨monic_normalize (ne_zero_of_dvd_ne_zero ha h1),normalize_dvd_iff.mpr h1⟩,
       (mem_divs hb).mpr ⟨monic_normalize (ne_zero_of_dvd_ne_zero hb h2),normalize_dvd_iff.mpr h2⟩⟩,hu⟩
  rw [card_product] at hs
  unfold tau
  exact_mod_cast hs

def smallDivs (F : K[X]) (n : ℕ) := (upto K (n/2)).filter (· ∣ F)

lemma tau_hyperbola (hf : F ∈ monics K n) :
    tau F ≤ 2*((smallDivs F n).card:ℝ) := by
  obtain ⟨hm,hn⟩ := mem_monics.mp hf
  let S := smallDivs F n
  have hs : divs F ⊆ S ∪ S.image (F / ·) := by
    intro A ha
    obtain ⟨hmA,hdA⟩ := (mem_divs hm.ne_zero).mp ha
    rw [mem_union]
    by_cases hh : A.natDegree ≤ n/2
    · exact Or.inl (mem_filter.mpr ⟨mem_upto.mpr ⟨hmA,hh⟩,hdA⟩)
    obtain ⟨hb,hd,he⟩ := quotient_monic hm hmA hdA
    have hu : F/A ∣ F := ⟨A,he.symm.trans (mul_comm ..)⟩
    refine Or.inr (mem_image.mpr ⟨F/A,mem_filter.mpr ⟨mem_upto.mpr ⟨hb,by omega⟩,hu⟩,?_⟩)
    apply mul_left_cancel₀ hb.ne_zero
    rw [EuclideanDomain.mul_div_cancel' hb.ne_zero hu,mul_comm,he]
  have hle := (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  unfold tau
  rw [two_mul]
  exact_mod_cast hle

lemma divisor_step (hf : F ∈ monics K n) (k : ℕ) :
    tau F^(k+1) ≤ 2*∑ A ∈ smallDivs F n, tau A^k * tau (F/A)^k := by
  rw [pow_succ']
  refine (mul_le_mul_of_nonneg_right (tau_hyperbola hf) (pow_nonneg (tau_pos _) k)).trans ?_
  rw [mul_assoc,←nsmul_eq_mul,←sum_const]
  refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by norm_num)
  intro A ha
  obtain ⟨hu,hd⟩ := mem_filter.mp ha
  have hm := (mem_upto.mp hu).1
  obtain ⟨hg,_,he⟩ := quotient_monic (mem_monics.mp hf).1 hm hd
  rw [←mul_pow]
  apply pow_le_pow_left₀ (tau_pos _)
  exact (congrArg tau he.symm).le.trans (tau_mul hm.ne_zero hg.ne_zero)

end
end ShiftFactor
