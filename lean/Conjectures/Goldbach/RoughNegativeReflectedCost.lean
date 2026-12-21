import Mathlib

namespace ReflectCost
noncomputable section
open Filter Finset Real MeasureTheory
open scoped Classical Topology


def Cfac (p : ℕ) : ℝ := if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
def c := ∏' p, Cfac p
def S := fun N : ℕ => 2*c*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))
def Y := fun N : ℕ => S N*N/(Real.log (N:ℝ))^2
def A := fun (η : ℝ) (N : ℕ) => (Finset.Ico (2:ℕ) N).filter (fun n : ℕ =>
      Squarefree n ∧ n.Coprime N ∧ (N:ℝ) ≤ (n:ℝ)*(Real.log (N:ℝ))^3 ∧
      (N:ℝ) ≤ ((N-n:ℕ):ℝ)*(Real.log (N:ℝ))^3 ∧ (N:ℝ)^η ≤ (n.minFac:ℝ))
def D := fun N T : ℕ => (Finset.Icc 1 T).filter (fun d => Squarefree d ∧ d.Coprime N)
def ψ := fun d : ℕ => ∏ p ∈ d.primeFactors, ((p:ℝ)-2)
def Z := fun N T : ℕ => ∑ k ∈ D N T, (ψ k)⁻¹
def H := fun (g : ℝ) (N m : ℕ) =>
      let R := ⌊(N:ℝ)^g⌋₊
      let c := fun d : ℕ => (ArithmeticFunction.moebius d:ℝ)*(d.totient:ℝ)/Z N R *
        ∑ k ∈ (D N R).filter (fun k => d ∣ k), (ψ k)⁻¹
      (∑ d ∈ (D N R).filter (fun d => d ∣ m), c d)^2
def rank := fun n : ℕ => n.primeFactorsList.length
def up := fun (k : ℕ) (u : ℝ) (y : Fin k → ℝ) (i : Fin (k+1)) =>
      if h : i.val < k then y ⟨i.val,h⟩ else u - ∑ j, y j
def mass := fun (k : ℕ) (u : ℝ) (f : (Fin (k+1) → ℝ) → ℝ) (y : Fin k → ℝ) =>
      let x := up k u y
      if ∀ i, 0 < x i then f x / (((k+1).factorial:ℝ) * ∏ i, x i) else 0
def Upper : Prop :=
      ∀ k : ℕ, 1 ≤ k → ∀ η : ℝ, 0 < η → η ≤ 0.01 →
      ∀ f : (Fin (k+1) → ℝ) → ℝ,
        let U := {x : Fin (k+1) → ℝ | (∀ i, 0 < x i) ∧ (∑ i, x i) = 1}
        ContinuousOn f U → (∀ x ∈ U, 0 ≤ f x) →
        (∀ x ∈ U, ∀ σ : Equiv.Perm (Fin (k+1)), f (x ∘ σ) = f x) →
        let B := fun N => (A η N).filter (fun n => n.primeFactorsList.length = k+1)
        let X := fun (n : ℕ) (i : Fin (k+1)) => Real.log (n.primeFactorsList[i.val]?.getD 1) / Real.log n
        let I := mass k 1 (fun x => if ∀ i, η ≤ x i then f x else 0)
        MeasureTheory.Integrable I ∧
        ∀ g : ℝ, 0 < g → g < 1/4 →
      ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
         (∑ n ∈ B N, f (X n) * H g N (N-n)) ≤ ((∫ y, I y)/g+ε)*Y N


def v (p : ℕ) : ℝ := 1 / ((p : ℝ) - 1)^2

lemma v_nonneg (p : ℕ) : 0 ≤ v p := by unfold v; positivity

lemma v_sum : Summable v := by
  rw [← summable_nat_add_iff 1]
  simp [v]

lemma Cfac_pos (p : ℕ) : 0 < Cfac p := by
  unfold Cfac
  split
  · rename_i h
    have hp : 2 < (p:ℝ) := by exact_mod_cast h.2
    exact sub_pos.mpr ((div_lt_one (pow_pos (by linarith : 0 < (p:ℝ)-1) _)).mpr
      (by nlinarith))
  · norm_num

lemma Cfac_prod : HasProd Cfac c ∧ 0 < c := by
  let f := fun p => Cfac p - 1
  have hs : Summable (fun p => ‖f p‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ v_sum
    intro p
    change ‖(if p.Prime ∧ 2 < p then 1-v p else 1) - 1‖ ≤ v p
    split <;> simp [abs_of_nonneg (v_nonneg p),v_nonneg p]
  have he : Cfac = fun p => 1 + f p := by ext p; simp [f]
  have hm : Multipliable Cfac := he.symm ▸ multipliable_one_add_of_summable hs
  refine ⟨hm.hasProd,lt_of_le_of_ne (tprod_nonneg (fun p => (Cfac_pos p).le)) ?_⟩
  symm
  rw [c,he]
  exact tprod_one_add_ne_zero_of_summable (fun p => by simpa [f] using (Cfac_pos p).ne') hs



lemma Spos (N : ℕ) : 0 < S N := by
  unfold S
  refine mul_pos (mul_pos (by norm_num) Cfac_prod.2) (prod_pos fun p hp => ?_)
  have he : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
  exact div_pos (by linarith) (by linarith)

lemma Ynn (N : ℕ) : 0 ≤ Y N := div_nonneg
  (mul_nonneg (Spos N).le (Nat.cast_nonneg _)) (sq_nonneg _)

variable {N d k R m : ℕ}

lemma large (he : Even N) (hc : d.Coprime N) {p : ℕ} (hp : p ∈ d.primeFactors) :
    2 < p := by
  obtain ⟨h,hp',-⟩ := Nat.mem_primeFactors.mp hp
  exact lt_of_le_of_ne h.two_le fun e => by
    subst p
    have := Nat.eq_one_of_dvd_coprimes hc hp' (even_iff_two_dvd.mp he)
    omega

lemma psi_pos (he : Even N) (hc : d.Coprime N) : 0 < ψ d := by
  refine prod_pos fun p hp => sub_pos.mpr ?_
  exact_mod_cast large he hc hp

lemma Zpos (he : Even N) (hr : 1 ≤ R) : 0 < Z N R := by
  refine sum_pos (fun k hk => inv_pos.mpr (psi_pos he (mem_filter.mp hk).2.2)) ?_
  exact ⟨1, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hr⟩,squarefree_one,Nat.coprime_one_left _⟩⟩

variable {η g : ℝ}
lemma cutoff (hn : 0 < N) (hg : 0 < g) : 1 ≤ ⌊(N:ℝ)^g⌋₊ := by
  exact Nat.floor_pos.mpr (Real.one_le_rpow (by exact_mod_cast hn) hg.le)

set_option maxHeartbeats 1250000 in
lemma rank_bound (hη : 0 < η) (hm : m ∈ A η N) : rank m ≤ ⌈1/η⌉₊ := by
  obtain ⟨hmn,hs,_,_,_,hf⟩ := mem_filter.mp hm
  obtain ⟨hmp,hmn⟩ := mem_Ico.mp hmn
  have hn : (1:ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have e : (N:ℝ)^(η * rank m) ≤ (m:ℝ) := by
    have h : m.primeFactors.card = rank m := by
      rw [← Nat.toFinset_factors, List.toFinset_card_of_nodup
        ((Nat.squarefree_iff_nodup_primeFactorsList hs.ne_zero).mp hs)]
      rfl
    rw [rpow_mul_natCast (by positivity), ← h, ← prod_const]
    calc
      _ ≤ ∏ p ∈ m.primeFactors, (p:ℝ) := by
        refine prod_le_prod₀ (fun _ _ => by positivity) (fun p hp => hf.trans ?_)
        obtain ⟨h,hp',-⟩ := Nat.mem_primeFactors.mp hp
        exact_mod_cast Nat.minFac_le_of_dvd h.two_le hp'
      _ = _ := by rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hs]
  have lt : η * rank m < 1 :=
    (rpow_lt_rpow_left_iff hn).mp (by rw [rpow_one]; exact e.trans_lt (by exact_mod_cast hmn))
  have b := (lt_div_iff₀ hη).mpr (by rwa [mul_comm] : (rank m:ℝ) * η < 1)
  exact_mod_cast b.le.trans (Nat.le_ceil _)


def P (η : ℝ) (N k : ℕ) := (A η N).filter (fun m => rank m = k+1)

lemma divisor_size (hs : Squarefree m) : m.divisors.card = 2^(rank m) := by
  have h : m.primeFactors.card = rank m := by
    rw [← Nat.toFinset_factors, List.toFinset_card_of_nodup
      ((Nat.squarefree_iff_nodup_primeFactorsList hs.ne_zero).mp hs)]
    rfl
  rw [Nat.card_divisors hs.ne_zero, ← h, ← prod_const]
  refine prod_congr rfl fun p hp => ?_
  obtain ⟨hp,hp',-⟩ := Nat.mem_primeFactors.mp hp
  rw [Nat.factorization_eq_one_of_squarefree hs hp hp']

def ker := fun (k : ℕ) (x : Fin (k+1) → ℝ) =>
      ∑ J ∈ (Finset.univ : Finset (Fin (k+1))).powerset,
        (-1:ℝ)^J.card * (max (1-2*(∑ i ∈ J, x i)) 0)^2

def cost (k : ℕ) (x : Fin (k+1) → ℝ) := max (-(ker k x)) 0
def neg (k : ℕ) := mass k 1 (cost k)
def cutoffCost (k : ℕ) (η : ℝ) :=
  mass k 1 (fun x => if ∀ i, η ≤ x i then cost k x else 0)
def loss (n : ℕ) := max (-(∑ d ∈ n.divisors, (ArithmeticFunction.moebius d:ℝ) *
          (max (1-2*Real.log (d:ℝ)/Real.log (n:ℝ)) 0)^2)) 0
def X (k n : ℕ) (i : Fin (k+1)) := Real.log (n.primeFactorsList[i.val]?.getD 1) / Real.log n

lemma cf (hs : Squarefree m) : ArithmeticFunction.cardFactors m = m.primeFactors.card := by
  rw [← Nat.toFinset_factors, List.toFinset_card_of_nodup
      ((Nat.squarefree_iff_nodup_primeFactorsList hs.ne_zero).mp hs)]
  rfl

set_option maxHeartbeats 1250000 in
lemma match_cost (hs : Squarefree m) (hr : rank m = k+1) : loss m = cost k (X k m) := by
  unfold rank at hr
  let p : Fin (k+1) ↪ ℕ := ⟨fun i => m.primeFactorsList.get (Fin.cast hr.symm i),
    ((List.nodup_iff_injective_get.mp
      ((Nat.squarefree_iff_nodup_primeFactorsList hs.ne_zero).mp hs)).comp
      (finCongr hr.symm).injective)⟩
  have hp (i) : (p i).Prime := ((Nat.mem_primeFactorsList hs.ne_zero).mp
    (List.get_mem _ (Fin.cast hr.symm i))).1
  have he (i) : X k m i = log (p i) / log m := by
    have hi : i.val < m.primeFactorsList.length := by rw [hr]; exact i.isLt
    rw [X,List.getElem?_eq_getElem hi]
    rfl
  have hall : ∏ i, p i = m := by
    change (∏ i, m.primeFactorsList.get (finCongr hr.symm i)) = _
    rw [Equiv.prod_comp, ← List.prod_ofFn, List.ofFn_get,Nat.prod_primeFactorsList hs.ne_zero]
  let f (s : Finset (Fin (k+1))) := ∏ i ∈ s, p i
  have hfd (s) : f s ∣ m := by
    exact hall ▸ prod_dvd_prod_of_subset s univ p (subset_univ _)
  have hfp (s) : (f s).primeFactors = s.map p := by
    have eq : f s = ∏ j ∈ s.map p, j := (prod_map s p id).symm
    rw [eq,Nat.primeFactors_prod]
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_map.mp hj
    exact hp i
  have inj : Function.Injective f := fun i j h => map_injective p
    ((hfp i).symm.trans ((congrArg Nat.primeFactors h).trans (hfp j)))
  have eq : univ.powerset.image f = m.divisors := by
    apply eq_of_subset_of_card_le
    · intro d hd
      obtain ⟨s,_,rfl⟩ := mem_image.mp hd
      exact Nat.mem_divisors.mpr ⟨hfd s,hs.ne_zero⟩
    · rw [card_image_of_injective _ inj,card_powerset,card_univ,Fintype.card_fin,divisor_size hs,rank,hr]
  unfold loss cost ker
  rw [← eq, sum_image inj.injOn]
  congr 2
  apply sum_congr rfl
  intro s _
  have hs' := hs.squarefree_of_dvd (hfd s)
  have lg : log (f s) = ∑ i ∈ s, log (p i) := by
    rw [show f s = ∏ i ∈ s, p i from rfl,Nat.cast_prod,Real.log_prod]
    exact fun i _ => by exact_mod_cast (hp i).ne_zero
  rw [ArithmeticFunction.moebius_apply_of_squarefree hs',cf hs',hfp,card_map,lg]
  simp_rw [he]
  rw [← Finset.sum_div, ← mul_div_assoc]
  push_cast
  rfl


lemma prime_zero (hp : m.Prime) : loss m = 0 := by
  have h : 0 < log m := log_pos (by exact_mod_cast hp.one_lt)
  rw [loss,hp.divisors,sum_pair hp.ne_one.symm,ArithmeticFunction.moebius_apply_one,
    ArithmeticFunction.moebius_apply_prime]
  push_cast
  rw [log_one,mul_zero,zero_div,mul_div_cancel_right₀ _ h.ne']
  all_goals first | exact hp | norm_num

lemma continuous_cost (k : ℕ) : Continuous (cost k) := by
  unfold cost ker
  fun_prop

lemma invariant (x : Fin (k+1) → ℝ) (σ : Equiv.Perm (Fin (k+1))) :
    cost k (x ∘ σ) = cost k x := by
  unfold cost ker
  congr 2
  refine sum_bij (fun s _ => s.map σ.toEmbedding) (fun s _ => mem_powerset.mpr (subset_univ _))
    (fun _ _ _ _ h => map_injective _ h) ?_ ?_
  · intro s _
    refine ⟨s.map σ.symm.toEmbedding,mem_powerset.mpr (subset_univ _),?_⟩
    ext i
    simp
  · intro s _
    rw [card_map,sum_map]
    rfl

set_option maxHeartbeats 1250000 in
lemma weight (he : Even N) (hn : 0 < N) (hg : 0 < g) (hp : m.Prime)
    (hl : (N:ℝ)^g < m) : H g N m = 1 := by
  have hr := cutoff hn hg
  have hZ := Zpos he hr
  unfold H
  dsimp only
  rw [sum_eq_single 1]
  · simp [D] at hZ ⊢
    field_simp
    left
    simp [Z,D,one_div]
  · intro d hd hd1
    obtain ⟨hd,h⟩ := mem_filter.mp hd
    have eq := (hp.dvd_iff_eq hd1).mp h
    have := (mem_Icc.mp (mem_filter.mp hd).1).2
    have lt := (Nat.floor_lt (by positivity)).mpr hl
    omega
  · simp [D,hr,squarefree_one]

lemma endpoint {g : ℝ} (hg : g < 1/4) :
    ∀ᶠ N : ℕ in atTop, ∀ n ∈ A η N, (N:ℝ)^g < ((N-n:ℕ):ℝ) := by
  have h := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/6 by norm_num)).bound (show (0:ℝ) < 1 by norm_num)
  filter_upwards [eventually_gt_atTop 1, tendsto_natCast_atTop_atTop.eventually h] with N hn hb
  have hn' : (1:ℝ) < N := by exact_mod_cast hn
  have hp := Real.log_pos hn'
  rw [Real.norm_of_nonneg hp.le, Real.norm_of_nonneg (by positivity),one_mul] at hb
  intro n h
  have u := (mem_filter.mp h).2.2.2.2.1
  by_contra! h'
  have e : (N:ℝ) ≤ (N:ℝ)^g * ((N:ℝ)^((1:ℝ)/6))^3 :=
    u.trans (mul_le_mul h' (pow_le_pow_left₀ hp.le hb _) (by positivity) (by positivity))
  rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_add (by positivity)] at e
  exact (not_le.mpr ((Real.rpow_lt_rpow_of_exponent_lt hn' (show g+1/6*(↑(3:ℕ)) < 1 by push_cast; linarith)).trans_eq (Real.rpow_one _))) e


def B0 := (2+4*Real.log 2-Real.pi^2/6)-3+0.0673
def Mass : Prop := (∀ k, Integrable (neg k)) ∧ Summable (fun k => ∫ y, neg k y) ∧
      (∑' k, ∫ y, neg k y) ≤ B0

lemma neg_nn (k) (y : Fin k → ℝ) : 0 ≤ neg k y := by
  unfold neg mass
  dsimp only
  split
  · rename_i h
    exact div_nonneg (le_max_right _ _) (mul_nonneg (by positivity) (prod_nonneg fun i _ => (h i).le))
  · exact le_rfl

lemma cutoff_le (k) (η : ℝ) (y : Fin k → ℝ) : cutoffCost k η y ≤ neg k y := by
  by_cases h : ∀ i, η ≤ up k 1 y i
  · simp [cutoffCost,mass,h,neg]
  · simpa [cutoffCost,mass,h] using (neg_nn k y)

def paid (η : ℝ) (N k : ℕ) :=
  ∑ n ∈ (P η N k).filter (fun n => (N-n).Prime), loss n

set_option maxHeartbeats 1250000 in
lemma boundOne (hu : Upper) (hm : Mass) {η g δ : ℝ} (hη : 0 < η) (hη' : η ≤ 0.01)
    (hg : 0 < g) (hg' : g < 1/4) (hδ : 0 < δ) (k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ N : ℕ in atTop, Even N → paid η N k ≤ ((∫ y, neg k y)/g + δ)*Y N := by
  obtain ⟨hi,hup⟩ := hu k hk η hη hη' (cost k) (continuous_cost k).continuousOn
    (fun _ _ => le_max_right _ _) (fun x _ σ => invariant x σ)
  have hh : (∫ y, cutoffCost k η y) ≤ ∫ y, neg k y :=
    integral_mono hi (hm.1 k) (cutoff_le k η)
  obtain ⟨M,hM⟩ := hup g hg hg' δ hδ
  filter_upwards [eventually_ge_atTop M,eventually_gt_atTop 1,endpoint (η := η) hg'] with N hn hN he
  intro ev
  calc
    _ = ∑ n ∈ (P η N k).filter (fun n => (N-n).Prime), cost k (X k n) * H g N (N-n) := by
      apply sum_congr rfl
      intro n h
      obtain ⟨h,p⟩ := mem_filter.mp h
      obtain ⟨h,r⟩ := mem_filter.mp h
      rw [weight ev (by omega) hg p (he n h),mul_one]
      exact match_cost (mem_filter.mp h).2.1 r
    _ ≤ ∑ n ∈ P η N k, cost k (X k n) * H g N (N-n) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => mul_nonneg
        (le_max_right _ _) (sq_nonneg _)
    _ ≤ ((∫ y, cutoffCost k η y)/g + δ)*Y N := hM N hn ev
    _ ≤ _ := mul_le_mul_of_nonneg_right (by gcongr) (Ynn N)


def idx (η : ℝ) := Icc 1 ⌈1/η⌉₊

set_option maxHeartbeats 1250000 in
lemma split_paid (N : ℕ) {η : ℝ} (hη : 0 < η) :
    (∑ n ∈ (A η N).filter (fun n => (N-n).Prime), loss n) =
    ∑ k ∈ idx η, paid η N k := by
  let T := (A η N).filter (fun n => (N-n).Prime)
  let U := T.filter (fun n => 2 ≤ rank n)
  have h : ∀ n ∈ U, rank n - 1 ∈ idx η := by
    intro n hn
    obtain ⟨h,h'⟩ := mem_filter.mp hn
    have := rank_bound hη (mem_filter.mp h).1
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have he : ∑ n ∈ U, loss n = ∑ n ∈ T, loss n := by
    apply sum_subset (filter_subset _ _)
    intro n hn h'
    have lo := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hn).1).1).1
    have hi : ¬ 2 ≤ rank n := fun z => h' (mem_filter.mpr ⟨hn,z⟩)
    have h0 : rank n ≠ 0 := by
      intro hh
      have := (Nat.primeFactorsList_eq_nil n).mp (List.length_eq_zero_iff.mp hh)
      omega
    exact prime_zero (ArithmeticFunction.cardFactors_eq_one_iff_prime.mp
      (show rank n = 1 by omega))
  rw [← show ∑ n ∈ U, loss n = _ from he, ← sum_fiberwise_of_maps_to (g := fun n => rank n-1) h]
  refine sum_congr rfl fun k hk => ?_
  have h1 := (mem_Icc.mp hk).1
  unfold paid
  apply sum_congr _ (fun _ _ => rfl)
  ext n
  simp only [U,T,P,mem_filter]
  exact ⟨fun ⟨⟨⟨a,b⟩,c⟩,d⟩ => ⟨⟨a,by omega⟩,b⟩,
    fun ⟨⟨a,c⟩,b⟩ => ⟨⟨⟨a,b⟩,by omega⟩,by omega⟩⟩

set_option maxHeartbeats 1250000 in
lemma complete (hu : Upper) (hm : Mass) (η : ℝ) (hη : 0 < η) (hη' : η ≤ 0.01)
    (ε : ℝ) (he : 0 < ε) : ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
    (∑ n ∈ (A η N).filter (fun n => (N-n).Prime), loss n) ≤ (4*B0+ε)*Y N := by
  have nn (k) : 0 ≤ ∫ y, neg k y := integral_nonneg (neg_nn k)
  have hb : 0 ≤ B0 := (tsum_nonneg nn).trans hm.2.2
  let g := 1/(4+ε/2/(B0+1))
  have hg : 0 < g := by unfold g; positivity
  have hg' : g < 1/4 := one_div_lt_one_div_of_lt (by norm_num) (lt_add_of_pos_right _ (by positivity))
  let J := idx η
  let δ := ε/2/((J.card:ℝ)+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have ev : ∀ᶠ N : ℕ in atTop, ∀ k ∈ J, Even N →
      paid η N k ≤ ((∫ y, neg k y)/g + δ)*Y N :=
    (eventually_all_finset J).mpr fun k hk =>
      boundOne hu hm hη hη' hg hg' hδ k (mem_Icc.mp hk).1
  apply eventually_atTop.1
  filter_upwards [ev] with N hn
  intro e
  rw [split_paid N hη]
  have htot : (∑ k ∈ J, ∫ y, neg k y) ≤ B0 :=
    (hm.2.1.sum_le_tsum J (fun k _ => nn k)).trans hm.2.2
  have ha : B0/g ≤ 4*B0+ε/2 := by
    rw [show g = 1/(4+ε/2/(B0+1)) from rfl, one_div, div_inv_eq_mul,mul_add,mul_comm B0 4]
    gcongr
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith
  have hd : (J.card:ℝ) * δ ≤ ε/2 := by
    unfold δ
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith
  refine (sum_le_sum (s := J) (fun k hk => hn k hk e)).trans ?_
  rw [← sum_mul, sum_add_distrib, ← Finset.sum_div,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (by linarith [div_le_div_of_nonneg_right htot hg.le]) (Ynn N)


end
end ReflectCost

theorem Conjectures.Goldbach.RoughNegativeReflectedCost : (by
  classical
  exact
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let S := fun N : ℕ => 2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))
    let Y := fun N : ℕ => S N*N/(Real.log (N:ℝ))^2
    let A := fun (η : ℝ) (N : ℕ) => (Finset.Ico (2:ℕ) N).filter (fun n : ℕ =>
      Squarefree n ∧ n.Coprime N ∧ (N:ℝ) ≤ (n:ℝ)*(Real.log (N:ℝ))^3 ∧
      (N:ℝ) ≤ ((N-n:ℕ):ℝ)*(Real.log (N:ℝ))^3 ∧ (N:ℝ)^η ≤ (n.minFac:ℝ))
    let D := fun N T : ℕ => (Finset.Icc 1 T).filter (fun d => Squarefree d ∧ d.Coprime N)
    let ψ := fun d : ℕ => ∏ p ∈ d.primeFactors, ((p:ℝ)-2)
    let Z := fun N T : ℕ => ∑ k ∈ D N T, (ψ k)⁻¹
    let H := fun (g : ℝ) (N m : ℕ) =>
      let R := ⌊(N:ℝ)^g⌋₊
      let c := fun d : ℕ => (ArithmeticFunction.moebius d:ℝ)*(d.totient:ℝ)/Z N R *
        ∑ k ∈ (D N R).filter (fun k => d ∣ k), (ψ k)⁻¹
      (∑ d ∈ (D N R).filter (fun d => d ∣ m), c d)^2
    let lift := fun (k : ℕ) (u : ℝ) (y : Fin k → ℝ) (i : Fin (k+1)) =>
      if h : i.val < k then y ⟨i.val,h⟩ else u - ∑ j, y j
    let mass := fun (k : ℕ) (u : ℝ) (f : (Fin (k+1) → ℝ) → ℝ) (y : Fin k → ℝ) =>
      let x := lift k u y
      if ∀ i, 0 < x i then f x / (((k+1).factorial:ℝ) * ∏ i, x i) else 0
    let v := fun (k : ℕ) (x : Fin (k+1) → ℝ) =>
      ∑ J ∈ (Finset.univ : Finset (Fin (k+1))).powerset,
        (-1:ℝ)^J.card * (max (1-2*(∑ i ∈ J, x i)) 0)^2
    let pos := fun k => mass k 1 (fun x => max (v k x) 0)
    let neg := fun k => mass k 1 (fun x => max (-(v k x)) 0)
    let V : ℝ := 2+4*Real.log 2-Real.pi^2/6
    let Upper : Prop :=
      ∀ k : ℕ, 1 ≤ k → ∀ η : ℝ, 0 < η → η ≤ 0.01 →
      ∀ f : (Fin (k+1) → ℝ) → ℝ,
        let U := {x : Fin (k+1) → ℝ | (∀ i, 0 < x i) ∧ (∑ i, x i) = 1}
        ContinuousOn f U → (∀ x ∈ U, 0 ≤ f x) →
        (∀ x ∈ U, ∀ σ : Equiv.Perm (Fin (k+1)), f (x ∘ σ) = f x) →
        let B := fun N => (A η N).filter (fun n => n.primeFactorsList.length = k+1)
        let X := fun (n : ℕ) (i : Fin (k+1)) => Real.log (n.primeFactorsList[i.val]?.getD 1) / Real.log n
        let I := mass k 1 (fun x => if ∀ i, η ≤ x i then f x else 0)
        MeasureTheory.Integrable I ∧
        ∀ g : ℝ, 0 < g → g < 1/4 →
      ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
         (∑ n ∈ B N, f (X n) * H g N (N-n)) ≤ ((∫ y, I y)/g+ε)*Y N
    let Mass : Prop :=
      (∀ k, MeasureTheory.Integrable (neg k)) ∧
      Summable (fun k => ∫ y, neg k y) ∧
      (∑' k, ∫ y, neg k y) ≤ V-3+0.0673
    Upper → Mass →
    ∀ η : ℝ, 0 < η → η ≤ 0.01 →
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
      (∑ n ∈ (A η N).filter (fun n => (N-n).Prime),
        max (-(∑ d ∈ n.divisors, (ArithmeticFunction.moebius d:ℝ) *
          (max (1-2*Real.log (d:ℝ)/Real.log (n:ℝ)) 0)^2)) 0)
        ≤ (4*(V-3+0.0673)+ε)*Y N) := by
  intro C S Y A D ψ Z H lift mass v pos neg V Upper Mass
  exact ReflectCost.complete
