import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part15Intersect
import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part04Plan
import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part03Count
import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part14Affine
-- SPDX-License-Identifier: Apache-2.0

-- Uniform
namespace ShiftFactor
open Polynomial Finset Filter
open scoped Classical
noncomputable section

theorem sifted_row (K : Type) [Field K] [Fintype K] [DecidableEq K] {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ (a j u D v : ℕ) (s : K) (h A : K[X]) (U : Finset (K[X])) (lam : Bool),
      shape c n a s h → A.Monic → A.natDegree+j=n → PrimeSet U → Sifted U u D →
      u^3 ≤ n → v+1+u ≤ D*u^2 → (v:ℝ)+1+(u:ℝ)^3+(1/2+c/4)*n ≤ j →
      Uniform (sift U (kernel lam s h A)) j (n-u^3)
        ((Fintype.card K:ℝ)^j / (Fintype.card K:ℝ)^v) := by
  let q := (Fintype.card K:ℝ)
  have hq : 1 < q := by unfold q;exact_mod_cast Fintype.one_lt_card (α:=K)
  let T := q^(c/16)
  have ht : 1 < T := Real.one_lt_rpow hq (by positivity)
  filter_upwards [pay_budget K hc,row_progression (c:=c) K ht] with
    n hn hU a j u D v s h A U lam h0 ha hj hu hs he hv hr
  have h : Uniform (kernel lam s h A) j n (charBudget K n T) :=
    fun M G l => hU a j s h A M G l lam h0 ha hj
  have hu' := h.sifted hu (fun F _ => kernel_small _ _ _ _ F)
    (by unfold charBudget; positivity) _ he
  have h1 := hn (v+1) (u^3) j he (by push_cast; exact hr)
  have h2 := hs (v+1) (u^2) (u^3) j hv (by rw [←pow_succ'])
  exact fun M G l hd hg hl => (hu' M G l hd hg hl).trans (add_savings
    (by exact_mod_cast Fintype.one_lt_card (α:=K)) h1 h2)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {U : Finset (K[X])} {n d : ℕ}

lemma tail_sum {f : K[X] → ℝ} {B : ℝ} (hb : 0 ≤ B) (hf : ∀ F ∈ monics K n, |f F| ≤ B) :
    |∑ A ∈ (soft U n).filter (fun A => d < A.natDegree),
      ∑ F ∈ hard U (n-A.natDegree), f (A*F)| ≤
    (Fintype.card K:ℝ)^n*B*tailMass U n d := by
  rw [tailMass,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum fun A ha => ?_
  obtain ⟨hm,hd,_⟩ := mem_soft.mp (mem_filter.mp ha).1
  have hh (F) (hF : F ∈ hard U (n-A.natDegree)) : |f (A*F)| ≤ B :=
    hf _ (mon_product (mem_monics.mpr ⟨hm,rfl⟩) (mem_filter.mp hF).1 (Nat.add_sub_of_le hd))
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hh).trans ?_)
  unfold hard
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => hb)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,monics_card,Nat.cast_pow,normP,←mul_div_assoc,mul_one,
    eq_div_iff (by positivity),mul_right_comm,←pow_add,Nat.sub_add_cancel hd]

end
end ShiftFactor

-- Collect
namespace ShiftFactor
open Polynomial Finset
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {a b d : ℕ} {U : Finset (K[X])} {B : ℝ} {f : K[X] → ℝ}

lemma reciprocal_upto (K : Type) [Field K] [Fintype K] [DecidableEq K] (d : ℕ) :
    ∑ A ∈ upto K d, 1 / normP A = (d:ℝ)+1 := by
  rw [upto,sum_biUnion]
  · have hs : ∀ i, ∑ A ∈ monics K i, 1/normP A = 1 := by
      intro i
      rw [sum_congr rfl (g:=fun _ => 1/(Fintype.card K:ℝ)^i) (fun A hA => by
        rw [normP,(mem_monics.mp hA).2]),sum_const,nsmul_eq_mul,monics_card,Nat.cast_pow]
      field_simp
    simp_rw [hs];simp
  exact fun i _ j _ hn => disjoint_left.mpr fun A hi hj =>
    hn ((mem_monics.mp hi).2.symm.trans (mem_monics.mp hj).2)

lemma collect_short (K : Type) [Field K] [Fintype K] [DecidableEq K]
    {f : K[X] → ℝ} {U : Finset (K[X])} (hb : 0 ≤ B)
    (hf : ∀ A ∈ soft U b, A.natDegree ≤ d →
      |∑ F ∈ hard U (b-A.natDegree), f (A*F)| ≤ B/normP A) :
    |∑ A ∈ (soft U b).filter (fun A => ¬ d < A.natDegree),
      ∑ F ∈ hard U (b-A.natDegree), f (A*F)| ≤ B*((d:ℝ)+1) := by
  rw [←reciprocal_upto K d,mul_sum]
  have hs : (soft U b).filter (fun A => ¬d < A.natDegree) ⊆ upto K d :=
    fun A hA => mem_upto.mpr ⟨(mem_soft.mp (mem_filter.mp hA).1).1,
      le_of_not_gt (mem_filter.mp hA).2⟩
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by unfold normP;positivity)))
  exact fun _ hA => (hf _ (mem_filter.mp hA).1 (le_of_not_gt (mem_filter.mp hA).2)).trans_eq
    (by rw [←mul_div_assoc,mul_one])

theorem collect_parts (hu : PrimeSet U) (h : ∀ F ∈ monics K b, |f F| ≤ (Fintype.card K:ℝ)^a)
    (hb : 0 ≤ B) (hf : ∀ A ∈ soft U b, A.natDegree ≤ d →
      |∑ F ∈ hard U (b-A.natDegree), f (A*F)| ≤ B/normP A) :
    |∑ F ∈ monics K b, f F| ≤ (Fintype.card K:ℝ)^(a+b) * tailMass U b d + B*((d:ℝ)+1) := by
  rw [sum_parts hu,←sum_filter_add_sum_filter_not _ (fun A => d < A.natDegree), add_comm a b,pow_add]
  exact (abs_add_le ..).trans (add_le_add (tail_sum (by positivity) h) (collect_short K hb hf))

lemma collect_scale {q n v : ℕ} {R T : ℝ} (hq : 1 ≤ q) (hn : 0 < n) (ht : (q:ℝ)^v*T ≤ 1)
    (hr : R ≤ (q:ℝ)^n/(q:ℝ)^v) (hg : (n:ℝ)^2*((d:ℝ)+2) ≤ (q:ℝ)^v) :
    (q:ℝ)^n * T + R*((d:ℝ)+1) ≤ (q:ℝ)^n/(n:ℝ)^2 := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hle : T ≤ 1/(q:ℝ)^v := by rw [le_div_iff₀ (by positivity),mul_comm];exact ht
  calc
    _ ≤ (q:ℝ)^n*(1/(q:ℝ)^v)+(q:ℝ)^n/(q:ℝ)^v*((d:ℝ)+1) := by gcongr
    _ = (q:ℝ)^n*((d:ℝ)+2)/(q:ℝ)^v := by ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,mul_comm ((d:ℝ)+2)]
      exact mul_le_mul_of_nonneg_left hg (by positivity)

end
end ShiftFactor

-- Regroup
namespace ShiftFactor
open Polynomial Finset
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {n a b u : ℕ}
  {A B D : K[X]} {p : Plan} {s : K} {h : K[X]} {lam : Bool}

def Plan.entry (p : Plan) (lam : Bool) (n u : ℕ) (s : K) (h A B : K[X]) :=
  p.hit (shift s h) n u (kernel lam s h) A B

lemma Plan.entry_le (p : Plan) (lam : Bool) (n u : ℕ) (s : K) (h A B : K[X]) :
    |p.entry lam n u s h A B| ≤ 1 := by
  unfold entry hit mask
  split
  · exact kernel_small ..
  norm_num

lemma Plan.entry_move (p : Plan) (lam : Bool) (n u : ℕ) (s : K) (h A D F : K[X]) :
    p.entry lam n u s h A (D*F) = p.entry lam n u s h (D*A) F := by
  simp only [entry,hit,mask,kernel,Sparse,few,mul_left_comm A D F,mul_assoc D A F]

def Plan.oneColumn (p : Plan) (lam : Bool) (n a u : ℕ) (s : K) (h A B F : K[X]) :=
  ∑ M ∈ monics K a, kernel lam s h M B * kernel lam s h A F * p.entry lam n u s h M F

lemma Plan.column_bound (p : Plan) (lam : Bool) (n a u : ℕ) (s : K) (h A B F : K[X]) :
    |p.oneColumn lam n a u s h A B F| ≤ (Fintype.card K:ℝ)^a := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _M ∈ monics K a, (1:ℝ) := by
      refine sum_le_sum fun M _ => ?_
      rw [abs_mul,abs_mul]
      exact (mul_le_of_le_one_right (by positivity) (p.entry_le ..)).trans
        ((mul_le_of_le_one_right (abs_nonneg _) (kernel_small ..)).trans (kernel_small ..))
    _ = _ := by simp [monics_card]

def Plan.piece (p : Plan) (lam : Bool) (n a j u : ℕ) (s : K) (h D : K[X])
    (α β : K[X] → ℝ) :=
  ∑ M ∈ monics K a, ∑ F ∈ monics K j, α M * β F * p.entry lam n u s h (D*M) F

lemma Plan.column_group (p : Plan) (lam : Bool) (n a j u : ℕ) (s : K) (h A B D : K[X])
    (U : Finset (K[X])) :
    (∑ F ∈ hard U j, p.oneColumn lam n a u s h A B (D*F)) =
      p.piece lam n a j u s h D (fun M => kernel lam s h M B)
        (sift U (kernel lam s h (A*D))) := by
  unfold oneColumn piece
  rw [sum_comm]
  refine sum_congr rfl fun M _ => ?_
  rw [hard,sum_filter]
  refine sum_congr rfl fun F _ => ?_
  rw [entry_move,sift]
  split
  · simp only [kernel,mul_assoc A D F]
  simp

lemma Plan.collect_test (p : Plan) (lam : Bool) (n a u d v : ℕ) (s : K) (h A B : K[X])
    {U : Finset (K[X])} (hu : PrimeSet U) (hn : 0 < n) (ha : a ≤ n)
    (ht : (Fintype.card K:ℝ)^v * tailMass U (n-a) d ≤ 1)
    (hg : (n:ℝ)^2*((d:ℝ)+2) ≤ (Fintype.card K:ℝ)^v)
    (hw : ∀ D ∈ soft U (n-a), D.natDegree ≤ d →
      |p.piece lam n a (n-a-D.natDegree) u s h D (fun M => kernel lam s h M B)
        (sift U (kernel lam s h (A*D)))| ≤
        (Fintype.card K:ℝ)^n / (Fintype.card K:ℝ)^v / normP D) :
    |p.tested lam n a u s h A B| ≤ (Fintype.card K:ℝ)^n/(n:ℝ)^2 := by
  unfold tested cross
  rw [sum_comm]
  refine le_trans (collect_parts (d:=d) (f:=p.oneColumn lam n a u s h A B)
    (B:=(Fintype.card K:ℝ)^n/(Fintype.card K:ℝ)^v) hu
    (fun F _ => p.column_bound lam n a u s h A B F) (by positivity) ?_) ?_
  · intro D hd hl
    rw [column_group]
    exact hw D hd hl
  rw [Nat.add_sub_of_le ha]
  exact collect_scale Fintype.card_pos hn ht le_rfl hg

end
end ShiftFactor

-- Profile
namespace ShiftFactor
open Polynomial Finset Filter Regime
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {p : Plan} (r : Regime p (Fintype.card K)) {c : ℝ}
  {a n j : ℕ} {s : K} {h D : K[X]} {α β : K[X] → ℝ}

def avoided (n : ℕ) (s : K) (h : K[X]) :=
  obstacle (shift s h) (r.barrier (r.order n))

structure Profile (c : ℝ) (n a j : ℕ) (s : K) (h D : K[X]) (α β : K[X] → ℝ) : Prop where
  admissible : shape c n a s h
  factor : D.Monic
  small : D.natDegree ≤ r.order n^2
  soft : Smooth (avoided r n s h) D
  sizes : a+D.natDegree+j=n
  longer : (1/2+c/2)*n ≤ (j:ℝ)
  short_le : ∀ M, |α M| ≤ 1
  long_le : ∀ F, |β F| ≤ 1
  support : ∀ F, β F ≠ 0 → Rough (avoided r n s h) F
  uniform : Uniform β j (n-r.order n^3) ((Fintype.card K:ℝ)^j / (Fintype.card K:ℝ)^apLoss (r.order n))

def PieceBound (c : ℝ) (n : ℕ) (lam : Bool) :=
  ∀ (a j : ℕ) (s : K) (h D : K[X]) (α β : K[X] → ℝ), Profile r c n a j s h D α β →
    |p.piece lam n a j (r.order n) s h D α β| ≤
      (Fintype.card K:ℝ)^n / (Fintype.card K:ℝ)^r.loss (r.order n) / normP D

def Pieces :=
  ∀ (p : Plan) (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (r : Regime p (Fintype.card K)) (c : ℝ) (lam : Bool),
    3 ≤ ringChar K → 0 < c → c < (1:ℝ)/4 → ∀ᶠ n : ℕ in atTop, PieceBound r c n lam

omit [Fintype K] [DecidableEq K] in
lemma space_row (hc : 0 < c) {u : ℕ} (ha : shape c n a s h)
    (hb : D.natDegree ≤ u^2) (hd : D.natDegree ≤ n-a)
    (hw : (apLoss u:ℝ)+1+(u:ℝ)^3+(u:ℝ)^2 ≤ c*n/2) :
    (1/2+c/2)*n ≤ ((n-a-D.natDegree:ℕ):ℝ) ∧
    (apLoss u:ℝ)+1+(u:ℝ)^3+(1/2+c/4)*n ≤ ((n-a-D.natDegree:ℕ):ℝ) := by
  rw [Nat.cast_sub hd,Nat.cast_sub (ha.le hc)]
  have he : (D.natDegree:ℝ) ≤ (u:ℝ)^2 := by exact_mod_cast hb
  constructor
  · have hu : 0 ≤ (apLoss u:ℝ)+1+(u:ℝ)^3 := by positivity
    linarith [ha.2.1]
  linarith [ha.2.1,mul_nonneg hc.le (Nat.cast_nonneg (α:=ℝ) n)]

lemma sift_budget (B u : ℕ) (hu : 1 ≤ u) :
    4*B*u+u ≤ (100002+4*B)*u ∧ apLoss u+1+u ≤ (100002+4*B)*u^2 := by
  have ht : u ≤ u^2 := Nat.le_self_pow (by decide) _
  have hh : 100002*u^2 ≤ (100002+4*B)*u^2 := Nat.mul_le_mul_right _ (by omega)
  unfold apLoss
  rw [add_mul]
  constructor <;> omega

lemma sift_plan :
    ∀ᶠ n : ℕ in atTop, ∀ (s : K) (h : K[X]), shift s h ≠ 0 → (shift s h).natDegree ≤ n →
      Sifted (avoided r n s h) (r.order n) (100002+4*r.B) := by
  filter_upwards [r.grows.eventually (sifted_eventually K r.zpos (100002+4*r.B)),
    r.grows.eventually (eventually_ge_atTop 1)] with n hn hu s h hs hd
  exact hn n _ hs hd (r.tilt_small hu)

end
end ShiftFactor

-- Pieces
namespace ShiftFactor
open Polynomial Finset Filter Regime
open scoped Classical
noncomputable section

theorem probe_of_pieces (hw : Pieces) : Probe := by
  intro p K _ _ _ c lam hk hc hc'
  obtain ⟨r⟩ := exists_regime p (q:=Fintype.card K) Fintype.one_lt_card
  filter_upwards [hw p K r c lam hk hc hc',sift_plan r,r.enough_room hc,
    r.grows.eventually (eventually_ge_atTop 1),eventually_ge_atTop 1,sifted_row K hc]
    with n hp hs ht hu hn he a s h h0
  obtain ⟨hh,hh3,hh2⟩ := ht
  have ha := h0.le hc
  have hS := hs s h h0.shift_degree.1 h0.shift_degree.2
  have hb := sift_budget r.B (r.order n) hu
  have hpay := hS (r.loss (r.order n)) (r.order n) ((r.order n)^2) (n-a)
    hb.1 (by rw [sq])
  refine ⟨r.order n,r.enough n,?_⟩
  intro A hA B _
  refine p.collect_test lam n a (r.order n) (r.order n^2) (r.loss (r.order n)) s h A B
    (U:=avoided r n s h) (obstacle_set _ _) hn ha hpay (r.order_cost hu hh2) ?_
  intro D hd hD
  obtain ⟨hm,hl,hsoft⟩ := mem_soft.mp hd
  have hlen := space_row hc h0 hD hl hh
  have hq : a+D.natDegree+(n-a-D.natDegree)=n := by omega
  obtain ⟨hmon,hdeg⟩ := mem_monics.mp hA
  refine hp a _ s h D _ _ ⟨h0,hm,hD,hsoft,hq,hlen.1,fun M => kernel_small ..,?_,?_,?_⟩
  · intro F
    unfold sift
    split
    · exact kernel_small ..
    norm_num
  · intro F hF
    exact of_not_not fun hh' => hF (ite_eq_right hh')
  exact he a _ (r.order n) (100002+4*r.B) (apLoss (r.order n)) s h (A*D) _
    lam h0 (hmon.mul hm) (by rw [natDegree_mul hmon.ne_zero hm.ne_zero,hdeg];exact hq)
    (obstacle_set _ _) hS hh3 hb.2 hlen.2

theorem pair_of_pieces (hw : Pieces) : MainGoal ∧ SplitGoal :=
  pair_of_probe (probe_of_pieces hw)

end
end ShiftFactor

-- Segments
namespace ShiftFactor
open Polynomial Finset ExtractAux
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {H P A : K[X]} {m n w W C₀ a b u y : ℕ} {B : Fin m → Finset (K[X])}
  {I : Finset (Fin m)} {p : Plan}

structure Segments (H : K[X]) (B : Fin m → Finset (K[X])) (w W C₀ : ℕ) : Prop where
  primes : ∀ i, PrimeSet (B i)
  separated : ∀ i j, i ≠ j → Disjoint (B i) (B j)
  prime_data : ∀ i, ∀ P ∈ B i, ¬ P ∣ H ∧ w ≤ P.natDegree ∧ P.natDegree ≤ W
  mass_bounds : ∀ i, 1 ≤ primeMass (B i) ∧ primeMass (B i) ≤ C₀

lemma Plan.gain_lower (p : Plan) : 1 ≤ p.gain := by
  have he : p.ε ≤ 1 := p.esmall
  have hl : 100 ≤ Real.log p.C := p.loglarge.trans
    (mul_le_of_le_one_left (Real.log_nonneg (by exact_mod_cast p.cpos)) he)
  have hb : 1/2 ≤ 1-p.η := by linarith [p.hsmall]
  unfold gain
  nlinarith

lemma Plan.has_segments (p : Plan)
    (h : Coverage H (p.inventory H n) a b p.η p.gain) :
    Segments H (p.inventory H n) (p.width (p.level n)) (p.degree (p.level n)) p.C := by
  let w := p.width (p.level n)
  have hw := p.width_pos (p.level n)
  have hp (i : Fin (p.count (p.level n))) (P : K[X]) (hi : P ∈ p.inventory H n i) :=
    mem_band.mp (show P ∈ band H (p.base^i.val*w) p.C from hi)
  have hl (i : ℕ) : w ≤ p.base^i*w := Nat.le_mul_of_pos_left _ (pow_pos p.base_pos _)
  refine ⟨fun i P hi => (hp i P hi).1,fun i j hij => h.separated hij,?_,?_⟩
  · intro i P hi
    obtain ⟨_,hd,he,hn⟩ := hp i P hi
    exact ⟨hn,(hl _).trans hd,he.le.trans (by
      unfold degree
      rw [←mul_assoc]
      exact Nat.mul_le_mul_right w
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right p.base_pos i.isLt.le)))⟩
  exact fun i => ⟨p.gain_lower.trans (h.supply i),primeMass_upper H (hw.trans (hl i.val)) p.C⟩

lemma Segments.monic (h : Segments H B w W C₀) (ha : A ∈ products B I) :
    A.Monic ∧ IsCoprime A H := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
  have hv := (mem_choices.mp hp).1
  exact ⟨monic_prod_of_monic _ _ fun i hi => (h.primes i _ (hv i hi)).1,
    IsCoprime.prod_left fun i hi => (h.primes i _ (hv i hi)).2.coprime_iff_not_dvd.mpr
      (h.prime_data i _ (hv i hi)).1⟩

lemma Segments.degree (h : Segments H B w W C₀) (ha : A ∈ products B I) :
    I.card*w ≤ A.natDegree ∧ A.natDegree ≤ I.card*W := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
  have hv := (mem_choices.mp hp).1
  rw [natDegree_prod _ p (fun i hi => (h.primes i _ (hv i hi)).2.ne_zero)]
  constructor
  · simpa using (sum_le_sum fun i hi => (h.prime_data i _ (hv i hi)).2.1)
  simpa using (sum_le_sum fun i hi => (h.prime_data i _ (hv i hi)).2.2)

def picked (B : Fin m → Finset (K[X])) (I : Finset (Fin m)) (y : ℕ) :=
  (products B I).filter (fun A => A.natDegree = y)

lemma Segments.pick (h : Segments H B w W C₀) (ha : A ∈ picked B I y) :
    A.Monic ∧ A.natDegree = y ∧ IsCoprime A H := by
  obtain ⟨ha,hd⟩ := mem_filter.mp ha
  exact ⟨(h.monic ha).1,hd,(h.monic ha).2⟩

end
end ShiftFactor

-- Selection
namespace ShiftFactor.Palette
open Polynomial Finset ExtractAux
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] {T : Palette K}
  {A B D E G : Finset T.P} {L M : Finset T.Color} {p q : T.P} {i j : T.Color} {k l : ℕ}

variable [DecidableEq K]

def collectValues (T : Palette K) (A : Finset T.P) (i : T.Color) :=
  ∏ p ∈ T.part A i, T.val p

omit [DecidableEq K] in
lemma collect_eq (T : Palette K) (A : Finset T.P) :
    ∏ i ∈ T.I, T.collectValues A i=T.value A :=
  prod_fiberwise_of_maps_to (s:=A) (g:=T.color) (fun p _ => T.eligible p) T.val

lemma single_product (h : T.single A) : T.value A ∈ products T.B T.I := by
  refine mem_image.mpr ⟨T.collectValues A,ExtractAux.mem_choices.mpr ⟨?_,?_⟩,T.collect_eq A⟩
  · intro i hi
    obtain ⟨p,hp⟩ := card_eq_one.mp (h.count i hi)
    have he := (mem_part.mp (show p ∈ T.part A i by rw [hp];simp)).2
    rw [collectValues,hp,prod_singleton,←he]
    exact T.contains p
  intro i hi
  rw [collectValues,h.empty_part hi,prod_empty]

lemma product_single {F : K[X]} (h : F ∈ products T.B T.I) :
    ∃ A, T.single A ∧ T.value A=F := by
  obtain ⟨f,hf,rfl⟩ := mem_image.mp h
  have hc := (ExtractAux.mem_choices.mp hf).1
  let A := univ.filter (fun p : T.P => T.val p=f (T.color p))
  let z (i) (hi : i ∈ T.I) : T.P := ⟨⟨i,f i⟩,mem_sigma.mpr ⟨hi,hc i hi⟩⟩
  have he (i) (hi : i ∈ T.I) : T.part A i={z i hi} := by
    ext p
    rw [mem_part,mem_singleton]
    constructor
    · rintro ⟨h1,h2⟩
      refine T.val_inj ?_
      exact (mem_filter.mp h1).2.trans (congrArg f h2)
    rintro rfl
    exact ⟨mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
  refine ⟨A,⟨fun p _ => T.eligible p,fun i hi => by rw [he i hi,card_singleton]⟩,?_⟩
  rw [←T.collect_eq A]
  exact prod_congr rfl fun i hi => by rw [collectValues,he i hi,prod_singleton];rfl

def collections (T : Palette K) (y : ℕ) := (T.options T.I).filter (fun A => T.deg A=y)

omit [DecidableEq K] in
@[simp] lemma mem_collections : A ∈ T.collections k ↔ T.single A ∧ T.deg A=k := by
  simp only [collections,mem_filter,mem_options,single]

lemma picked_eq (T : Palette K) (y : ℕ) :
    picked T.B T.I y=(T.collections y).image T.value := by
  ext F
  rw [picked,mem_filter,mem_image]
  constructor
  · rintro ⟨hp,hd⟩
    obtain ⟨A,hA,rfl⟩ := product_single (T:=T) hp
    exact ⟨A,mem_collections.mpr ⟨hA,hd⟩,rfl⟩
  rintro ⟨A,hA,rfl⟩
  exact ⟨single_product (mem_collections.mp hA).1,(mem_collections.mp hA).2⟩

end
end ShiftFactor.Palette

-- Picks
namespace ShiftFactor
open Polynomial Finset ExtractAux
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {H F P : K[X]} {m n w W c u : ℕ} {B : Fin m → Finset (K[X])} {I : Finset (Fin m)}

lemma weight_bound (B : Fin m → Finset (K[X])) (u : ℕ) (lam : Bool) (I : Finset (Fin m)) (F : K[X]) :
    |weight B u lam I F| ≤ 1 := by
  have hf : |value lam F| ≤ 1 := by rw [value_eq];split_ifs <;> norm_num
  have h1 (s : ℕ) : (1:ℝ) ≤ (Nat.choose (u+s) u : ℝ) :=
    by exact_mod_cast Nat.choose_pos (Nat.le_add_right u s)
  have h2 : ∀ i, (1:ℝ) ≤ ((1+(divisors B F i).card : ℕ):ℝ) := fun i => by simp
  unfold weight
  rw [abs_div,Nat.cast_prod]
  refine div_le_of_le_mul₀ (by positivity) (by norm_num)
    (hf.trans (by rw [one_mul];apply le_trans _ (le_abs_self _);exact
      one_le_mul_of_one_le_of_one_le (h1 _) (one_le_prod₀ (fun i _ => h2 i))))

def selectedWeight (B : Fin m → Finset (K[X])) (u : ℕ) (lam : Bool) (I : Finset (Fin m))
    (F : K[X]) :=
  ∑ A ∈ (products B I).filter (· ∣ F), weight B u lam I (F/A)

def rebuilt (B : Fin m → Finset (K[X])) (u : ℕ) (lam : Bool) (F : K[X]) :=
  (-1:ℝ)^u * ∑ I ∈ (univ : Finset (Fin m)).powersetCard u, selectedWeight B u lam I F

def cleanAt (B : Fin m → Finset (K[X])) (F : K[X]) := ∀ i, ∀ P ∈ B i, ¬P^2 ∣ F

def truncated (B : Fin m → Finset (K[X])) (u : ℕ) (lam : Bool) (F : K[X]) :=
  if u ≤ (hits B F).card then value lam F else 0

lemma not_hit_empty (hh : (hits B F).card < I.card) :
    ((products B I).filter (· ∣ F)) = ∅ := by
  refine eq_empty_of_forall_notMem fun A ha => ?_
  obtain ⟨hp,hd⟩ := mem_filter.mp ha
  obtain ⟨p,hm,rfl⟩ := mem_image.mp hp
  exact hh.not_ge (card_le_card fun i hi => hit_of_prime
    ((mem_choices.mp hm).1 _ hi) ((dvd_prod_of_mem p hi).trans hd))

variable [Fintype K]

lemma Segments.rebuild (hs : Segments H B w W c) (hf : F ≠ 0) (hc : cleanAt B F)
    (u : ℕ) (lam : Bool) : truncated B u lam F = rebuilt B u lam F := by
  unfold truncated
  split
  · exact extraction B hs.primes hs.separated _ _ _ hf hc (by assumption)
  rename_i hh
  unfold rebuilt selectedWeight
  rw [sum_eq_zero,mul_zero]
  intro I hi
  rw [not_hit_empty ((lt_of_not_ge hh).trans_eq (mem_powersetCard.mp hi).2.symm),sum_empty]

lemma Segments.selection_count (hs : Segments H B w W c) (hf : F ≠ 0) (I : Finset (Fin m)) :
    ((products B I).filter (· ∣ F)).card ≤ F.natDegree^I.card := by
  rw [products,filter_image]
  refine card_image_le.trans ?_
  rw [filtered_choices B hs.primes hs.separated,card_choices,←prod_const]
  exact prod_le_prod fun i _ => ((hs.primes i).sub (filter_subset _ _)).card_le hf
    (fun P hP => (mem_filter.mp hP).2)

lemma Segments.rebuild_bound (hs : Segments H B w W c) (hf : F ≠ 0) (u : ℕ) (lam : Bool) :
    |rebuilt B u lam F| ≤ (2:ℝ)^m * (F.natDegree:ℝ)^u := by
  rw [rebuilt,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _I ∈ (univ : Finset (Fin m)).powersetCard u, (F.natDegree:ℝ)^u := by
      refine sum_le_sum fun I hi => (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_sum fun A _ => weight_bound B u lam I (F/A)).trans ?_
      rw [sum_const,nsmul_eq_mul,mul_one,←(mem_powersetCard.mp hi).2]
      exact_mod_cast hs.selection_count hf I
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have h := card_le_card (show (univ : Finset (Fin m)).powersetCard u ⊆ univ.powerset from
        fun I hi => mem_powerset.mpr (mem_powersetCard.mp hi).1)
      rw [card_powerset,card_univ,Fintype.card_fin] at h
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)

end
end ShiftFactor

-- CountClass
namespace ShiftFactor
open Polynomial Finset
open scoped Classical
noncomputable section

variable {K : Type} [Field K] {M F G D H P h : K[X]} {s : K} {j l : ℕ}

lemma coprime_of_shift (hd : IsCoprime D H) (hx : D ∣ M*F-H) : IsCoprime D M := by
  obtain ⟨a,b,hb⟩ := hd
  obtain ⟨t,ht⟩ := hx
  refine ⟨a-b*t,b*F,?_⟩
  linear_combination b*ht+hb

lemma affine_dvd (hs : s ≠ 0) :
    D ∣ C s*F+h ↔ D ∣ F-shift s h := by
  rw [←affine hs]
  refine ⟨fun he => ?_,(dvd_mul_of_dvd_right · _)⟩
  have hh := dvd_mul_of_dvd_right he (C s⁻¹)
  rwa [←mul_assoc,←map_mul,inv_mul_cancel₀ hs,map_one,one_mul] at hh

variable [Fintype K] [DecidableEq K]

lemma degree_between (hf : F ∈ monics K j) (hg : G ∈ monics K j) :
    (F-G).degree < ↑j := by
  obtain ⟨A,ha,rfl⟩ := mem_form.mp hf
  obtain ⟨B,hb,rfl⟩ := mem_form.mp hg
  rw [add_sub_add_left_eq_sub]
  exact mem_degreeLT.mp ((degreeLT K j).sub_mem ha hb)

lemma class_bound_count {S : Finset (K[X])} (hd : D ≠ 0) (hs : S ⊆ monics K j)
    (he : ∀ F ∈ S, ∀ G ∈ S, D ∣ F-G) :
    S.card ≤ Fintype.card K^(j-D.natDegree) := by
  rcases eq_empty_or_nonempty S with h|⟨G,hg⟩
  · simp [h]
  have hc := class_card (l:=0) hd (hs hg)
  rw [Nat.sub_zero] at hc
  rw [←hc]
  exact card_le_card fun F hf => mem_filter.mpr ⟨hs hf,he F hf G hg,degree_between (hs hf) (hs hg)⟩

lemma linear_count (M H : K[X]) (hc : IsCoprime D H) (hd : D ≠ 0) (hj : D.natDegree ≤ j) :
    (((monics K j).filter (fun F => D ∣ M*F-H)).card:ℝ) ≤ (Fintype.card K:ℝ)^j/normP D := by
  have he : ((monics K j).filter (fun F => D ∣ M*F-H)).card ≤ Fintype.card K^(j-D.natDegree) := by
    refine class_bound_count hd (filter_subset _ _) fun F hf G hg => ?_
    have hF := (mem_filter.mp hf).2
    apply (coprime_of_shift hc hF).dvd_of_dvd_mul_left
    rw [mul_sub,←sub_sub_sub_cancel_right (M*F) (M*G) H]
    exact dvd_sub hF (mem_filter.mp hg).2
  refine le_trans (by exact_mod_cast he : _ ≤ (Fintype.card K:ℝ)^(j-D.natDegree)) ?_
  rw [normP,le_div_iff₀ (by positivity),←pow_add,Nat.sub_add_cancel hj]

lemma affine_count (M : K[X]) (hs : s ≠ 0) (hc : IsCoprime D (shift s h))
    (hd : D ≠ 0) (hj : D.natDegree ≤ j) :
    (((monics K j).filter (fun F => D ∣ C s*(M*F)+h)).card:ℝ) ≤ (Fintype.card K:ℝ)^j/normP D := by
  have ht : (monics K j).filter (fun F => D ∣ C s*(M*F)+h) =
      (monics K j).filter (fun F => D ∣ M*F-shift s h) :=
    filter_congr fun _ _ => affine_dvd hs
  rw [ht]
  exact linear_count M _ hc hd hj

end
end ShiftFactor

-- Squared
namespace ShiftFactor
open Finset Polynomial ExtractAux
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {H M P F h : K[X]} {s : K}
  {a j m n u w W c : ℕ} {B : Fin m → Finset (K[X])}

lemma Segments.total (hs : Segments H B w W c) :
    primeMass (univ.biUnion B) ≤ (m:ℝ)*c := by
  rw [primeMass_union (fun i j hij => hs.separated i j hij)]
  exact (sum_le_sum fun i _ => (hs.mass_bounds i).2).trans_eq (by simp)

lemma square_count (M : K[X]) (hs : s ≠ 0) (hp : primeP P) (ht : ¬P ∣ shift s h)
    (hl : w ≤ P.natDegree) (hj : 2*P.natDegree ≤ j) :
    (((monics K j).filter (fun F => P^2 ∣ C s*(M*F)+h)).card:ℝ) ≤
      ((Fintype.card K:ℝ)^j/(Fintype.card K:ℝ)^w)*(1/normP P) := by
  refine (affine_count M hs ((hp.2.coprime_iff_not_dvd.mpr ht).pow_left)
    (pow_ne_zero 2 hp.2.ne_zero) (by rw [natDegree_pow];exact hj)).trans ?_
  unfold normP
  rw [natDegree_pow,div_mul_div_comm,mul_one,←pow_add]
  have hq : 1 ≤ (Fintype.card K:ℝ) := by exact_mod_cast Fintype.card_pos (α:=K)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ hq (by omega))

def sqBad (B : Fin m → Finset (K[X])) (s : K) (h M : K[X]) (j : ℕ) :=
  (monics K j).filter fun F => ¬cleanAt B (C s*(M*F)+h)

lemma Segments.square_sum (hs : Segments (shift s h) B w W c) (hs' : s ≠ 0)
    (hj : 2*W ≤ j) (M : K[X]) :
    ((sqBad B s h M j).card:ℝ) ≤
      ((Fintype.card K:ℝ)^j/(Fintype.card K:ℝ)^w)*((m:ℝ)*c) := by
  let S := univ.biUnion B
  let bad (P : K[X]) := (monics K j).filter fun F => P^2 ∣ C s*(M*F)+h
  have hsub : sqBad B s h M j ⊆ S.biUnion bad := by
    intro F hF
    obtain ⟨hf,hh⟩ := mem_filter.mp hF
    unfold cleanAt at hh
    push Not at hh
    obtain ⟨i,P,hP,hd⟩ := hh
    exact mem_biUnion.mpr ⟨P,mem_biUnion.mpr ⟨i,mem_univ _,hP⟩,mem_filter.mpr ⟨hf,hd⟩⟩
  have hc : ((sqBad B s h M j).card:ℝ) ≤ ∑ P ∈ S, ((bad P).card:ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  refine hc.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hs.total (by positivity)))
  rw [primeMass,mul_sum]
  refine sum_le_sum fun P hp => ?_
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
  obtain ⟨ht,hl,hw⟩ := hs.prime_data i P hi
  exact square_count M hs' (hs.primes i P hi) ht hl (by omega)

omit [Fintype K] [DecidableEq K] in
lemma sign_scale (hs : s ≠ 0) (F P : K[X]) : P ∣ C s * F ↔ P ∣ F := by
  refine ⟨fun he => ?_,(dvd_mul_of_dvd_right · _)⟩
  have hh := dvd_mul_of_dvd_right he (C s⁻¹)
  rwa [←mul_assoc,←map_mul,inv_mul_cancel₀ hs,map_one,one_mul] at hh

omit [Fintype K] [DecidableEq K] in
lemma hits_scaled (hs : s ≠ 0) (B : Fin m → Finset (K[X])) (F : K[X]) :
    hits B (C s*F) = hits B F := by
  have he : divisors B (C s*F) = divisors B F :=
    funext fun _ => filter_congr fun _ _ => sign_scale hs _ _
  rw [hits,hits,he]

end
end ShiftFactor
