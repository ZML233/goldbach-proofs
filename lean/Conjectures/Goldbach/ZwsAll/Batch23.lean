import Conjectures.Goldbach.ZwsAll.Batch08
import Conjectures.Goldbach.ZwsAll.Batch12
import Conjectures.Goldbach.ZwsAll.Batch19
import Conjectures.Goldbach.ZwsAll.Batch13
import Conjectures.Goldbach.ZwsAll.Batch17
import Conjectures.Goldbach.ZwsAll.Batch20

/- Adapted and regrouped from Zhe Wei, Higgsinos/goldbach, c8c2428650c432de7b09617d66e92834a3c541fa,
spectral-chen-grh. Apache-2.0. Sources and additional credits in ZwsAll.lean. -/

/- SpectralChen.Transfer.GlobalResolventLowerInput -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Lower
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell (prod)
open Real Finset

variable {c : Cell} {N : ℕ} {I J : List ℕ}
theorem reflection_mixed {M : ℝ} (hN : 0 < N) (hz : 2 ≤ c.z) (ha : c.Z ≤ c.Y-c.h)
    (hb : 0.140625 ≤ M) (hd : J.Nodup)
    (hp : ∀ p ∈ J, Nat.Prime p) (hact : ∀ p ∈ J, ¬p ∣ N) (ho : ∀ p ∈ J, 3 ≤ p)
    (I : List ℕ) :
    0 ≤ reflection c N (joint N I J) ∧
    reflection c N (joint N I J) ≤ 16*c.b * M * (J.map g).prod := by
  rw [reflection_eq]
  constructor
  · exact div_nonneg (sum_nonneg (fun a _ => mul_nonneg (c.density_nonneg N a)
      (residue_nonnegative N (prod a) I J))) (by positivity)
  let F := fun u => joint N I J (residue N u)
  have hk := c.lattice_bound hN hz ha (c.fiber_six N) (F:=F)
    (fun u => residue_nonnegative N u I J)
  have hj := list_primes_pos hp
  have hw : Cell.latticeSum N c.z F ≤ (N:ℝ)/J.prod * (1/4) := by
    unfold Cell.latticeSum
    calc
      _ ≤ ∑ u ∈ Cell.lattice N c.z, if J.prod ∣ N-u then (1:ℝ)/4 else 0 := by
        apply sum_le_sum
        intro u hu
        have hn := mem_range.mp (mem_filter.mp hu).1
        have hb' : Cell.w ((u:ℝ)/N) ≤ 1/4 := by
          unfold Cell.w
          split <;> nlinarith [sq_nonneg ((u:ℝ)/N-1/2)]
        dsimp only [F,joint,bits]
        rw [hit_prod hn hd hp hact,mask_value _ hn]
        split_ifs <;> norm_num; exact hb'
      _ ≤ ∑ u ∈ range N, if J.prod ∣ N-u then (1:ℝ)/4 else 0 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by split <;> norm_num
      _ ≤ _ := by
        rw [← sum_filter,sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (lattice_count hj N) (by norm_num)
  have hd' := hk.trans (mul_le_mul_of_nonneg_left hw
    (by have := c.bpos; positivity))
  refine (div_le_div_of_nonneg_right hd' (by positivity : (0:ℝ) ≤ (N:ℝ)/6)).trans ?_
  have hG := prod_nat_g ho
  have hℓ := c.bpos
  norm_num only [Nat.cast_ofNat]
  field_simp
  linarith only [mul_le_mul hb hG (by norm_num) (by linarith)]

structure Input (c : Cell) (N : ℕ) (P : List ℕ) (C M : ℝ) : Prop where
  positive : 0 < N
  large : 1 ≤ log N
  height : c.b ≤ 1.05 * log N
  lower : 0.140625 ≤ M
  cutoff : 2 ≤ c.z
  support : c.Z ≤ c.Y - c.h
  nodup : (P ++ seven).Nodup
  primes : ∀ p ∈ P ++ seven, Nat.Prime p ∧ 3 ≤ p
  min : 3.6 ≤ log N * v (P ++ seven)
  scale : 1 ≤ C
  mass : c.L N (fun _ => 1) ≤ M * ((N:ℝ)/6)
  survival : ∀ a ∈ c.sample N, prod a < N →
    prob (N * prod a) (P ++ seven) ≤ C * v (P ++ seven)

namespace Input
variable {c : Cell} {N : ℕ} {P I J A : List ℕ} {C M key : ℝ}
    (h : Input c N P C M)
include h

theorem reference_bound {B : ℝ} (hB : 0 ≤ B)
    (he : P ++ seven = J ++ I) (ha : A.Sublist J)
    (hu : ∀ a ∈ c.sample N, prod a < N → prob (N * prod a) I ≤ B) :
    0 ≤ reflectedRef c N P (joint N I A) ∧
    reflectedRef c N P (joint N I A) ≤ B * M * (A.map g).prod := by
  have hf := he
  have hd := h.nodup
  have hp := h.primes
  rw [hf] at hd hp
  have hg := g_product_pos (A:=A) fun p hm => (hp p (by simp [ha.subset hm])).2
  have hn := h.positive
  have hw (a : Cell.Triple) := div_nonneg (c.density_nonneg N a)
    (by positivity : (0:ℝ) ≤ (N:ℝ)/6)
  have hsum : ∑ a ∈ c.sample N, c.density N a / ((N:ℝ)/6) ≤ M := by
    rw [←sum_div,div_le_iff₀ (by positivity)]
    simpa [Cell.L] using h.mass
  simp only [reflectedRef,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,hf]
  constructor
  · apply sum_nonneg
    intro a _
    exact mul_nonneg (hw a) (conditional_bound hd hp ha).1
  calc
    _ ≤ ∑ a ∈ c.sample N, c.density N a / ((N:ℝ)/6) * (B*(A.map g).prod) := by
      apply sum_le_sum
      intro a hm
      by_cases hl : prod a < N
      · apply mul_le_mul_of_nonneg_left _ (hw a)
        exact (conditional_bound hd hp ha).2.trans (mul_le_mul_of_nonneg_right
          (hu a hm hl) hg.le)
      · rw [c.density_zero hn (not_lt.mp hl),zero_div,zero_mul,zero_mul]
    _ ≤ _ := by
      rw [←sum_mul]
      linarith only [mul_le_mul_of_nonneg_right hsum (mul_nonneg hB hg.le)]

theorem reference_main (he : P ++ seven = J ++ I) (ha : A.Sublist J) :
    reflectedRef c N P (joint N I A) ≤ C * v I * M * (A.map g).prod := by
  have hf := he
  have hd := h.nodup
  have hp := h.primes
  have hv : 0 < v (P ++ seven) := (prob_range (N:=N) hd (fun p hm => (hp p hm).2)).2.2
  rw [hf] at hd hp
  have ht : 0 < v I := (prob_range (N:=N) (hd.sublist (List.sublist_append_right _ _)) (fun p hm => (hp p (by simp [hm])).2)).2.2
  have hc := h.scale
  apply (h.reference_bound (B:=C * v I) (by
    exact mul_nonneg (zero_le_one.trans hc) ht.le) he ha ?_).2
  intro a hm hl
  have hu := prob_prefix (N:=N * prod a) hd (fun p h => (hp p h).2)
  rw [←hf] at hu
  apply le_of_mul_le_mul_right _ hv
  exact hu.trans ((mul_le_mul_of_nonneg_right (h.survival a hm hl) ht.le).trans_eq (by ring))

theorem finite_product_cap :
    Lattice (reflectedSample c N P key C) (M/0.2814) 1.01 (16*c.b) (P++seven) := by
  have hm := h.lower
  have hs : 0 < M / 0.2814 := div_pos (by linarith only [hm]) (by norm_num)
  have hu : unitPrice (reflectedSample c N P key C) (M/0.2814) = M := by
    simp [unitPrice,reflectedSample,Sample.M]
    <;> ring
  have hp := h.primes
  refine ⟨h.large,h.scale,hs,Nat.one_pos,fun p hm => (hp p hm).2,
    by linarith only [c.bmin],?_,?_,?_⟩
  · have hl := h.large
    have hl' : 0 < log N := by linarith
    simp only [Sample.lam,Sample.L,reflectedSample]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right h.min hl'.le,h.height,hl']
  · intro J I A he ha hact
    rw [hu]
    have hs' := ha.trans (show J.Sublist (P ++ seven) by rw [he]; exact List.sublist_append_left _ _)
    exact reflection_mixed h.positive h.cutoff h.support h.lower (h.nodup.sublist hs')
      (fun p hm => (hp p (hs'.subset hm)).1) hact (fun p hm => (hp p (hs'.subset hm)).2) I
  · intro J I A he ha _
    rw [hu]
    have hi : I.Sublist (P ++ seven) := by rw [he]; exact List.sublist_append_right _ _
    have hr := h.reference_bound zero_le_one he ha
      (fun _ _ _ => (prob_range (h.nodup.sublist hi)
        (fun p hm => (hp p (hi.subset hm)).2)).2.1)
    rw [one_mul] at hr
    exact ⟨hr.1,hr.2,h.reference_main he ha⟩

theorem product_seed {r t h' : ℝ} (hr : c.b ≤ r) :
    Covers (reflectedSample c N P key C) (M/0.2814) t h' (P++seven) []
      (fun _ => (17*r,1.01)) := by
  have hc := h.finite_product_cap (key:=key)
  apply hc.seed
  have hu := (lam_small hc.large 1).2.1
  linarith only [hr,c.bpos,mul_le_mul_of_nonneg_right hu c.bpos.le]

end Input
end SpectralChen.Resolvent.Finite.Lower

end
end

/- SpectralChen.Transfer.GlobalResolventLowerRows -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Lower
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals SmoothingLimit
open Middle (three_trace other other_coprime rest mask_split)
open Real Finset SignedStep

structure PriceInput (c : Cell) (N : ℕ) (P : List ℕ) (ξ t H S G m M : ℝ) : Prop where
  length : 42 ≤ log N
  height : c.b ≤ H
  within : log N ≤ c.b
  time : t ≤ log N / 2
  upper : 2 ≤ exp ξ
  width : ξ ≤ c.Y-c.h
  range : ∀ p ∈ P ++ seven, (p:ℝ) ≤ exp ξ
  short : Fourier.mass (c.short N) ≤ S
  long : ∃ J : ℝ, 0 ≤ J ∧ J ≤ 0.492 ∧ ∀ d : ℕ, c.T5 d J 0.961
  gap : G ≤ t-c.b+2*c.Y
  positive : 0 < m
  lower : m ≤ M

  z3 : 3 ≤ c.z
  spacing : Fourier.spacing (c.short N) c.Q ≤ 0.22 * exp (c.b-2*c.Y)

namespace Input
variable {c : Cell} {N : ℕ} {P I J A K : List ℕ} {ξ t H S G m M w C key u : ℝ}
variable (h : Input c N P C M) (r : PriceInput c N P ξ t H S G m M)
include h r

theorem cost (he : P ++ seven = J ++ I) (ha : A.Sublist J)
    (ht : log A.prod + log I.prod ≤ u/2)
    {L : List ℕ} (hl : L.Nodup) (hL : L ⊆ A ++ I)
    {R : ℕ} (hc : R.Coprime L.prod) :
    |c.L N (Cell.residue R L.prod) - c.L N (Cell.reference L.prod)| / ((N:ℝ)/6) ≤
      kernel c N H S u L.prod := by
  have hs : (A ++ I).Sublist (P ++ seven) := by rw [he]; exact ha.append (List.Sublist.refl I)
  have hp : ∀ p ∈ A ++ I, Nat.Prime p := fun p hm => (h.primes p (hs.subset hm)).1

  have hsub := List.Subset.trans hL hs.subset
  have hpr := fun p hm => hp p (hL hm)
  have hprod : L.prod ∣ (A ++ I).prod := by
    obtain ⟨K,hk,hj⟩ := List.subperm_iff.mp (List.subperm_of_subset hl hL)
    rw [← hk.prod_eq]
    exact hj.prod_dvd_prod
  have hb : log L.prod ≤ u/2 := by
    have hle := Nat.le_of_dvd (list_primes_pos hp) hprod
    have hlp := list_primes_pos hpr
    have h₁ := list_primes_pos (J:=A) fun p hm => hp p (by simp [hm])
    have h₂ := list_primes_pos (J:=I) fun p hm => hp p (by simp [hm])
    have hl' := log_le_log (Nat.cast_pos.mpr hlp) (Nat.cast_le.mpr hle)
    rw [List.prod_append,Nat.cast_mul,log_mul (by positivity) (by positivity)] at hl'
    linarith only [hl',ht]
  have hdiv : L.prod ∣ Cell.P (exp ξ) := by
    have e : L.prod = ∏ p ∈ L.toFinset, p := by
      clear * - hl
      induction L with
      | nil => simp
      | cons p L ih =>
        obtain ⟨h,hn⟩ := List.nodup_cons.mp hl
        rw [List.prod_cons,List.toFinset_cons,prod_insert (by simpa using h),ih hn]
    rw [e]
    apply prod_dvd_prod_of_subset _ _ (fun t : ℕ => t)
    intro p hp'
    have hm := hsub (List.mem_toFinset.mp hp')
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor (r.range p hm))),
      h.primes p hm⟩
  obtain ⟨α,hα,hα',hlong⟩ := r.long
  exact kernel_T9 h.positive h.cutoff r.upper (exp_le_exp.mpr r.width)
    hdiv hc hα hα' (hlong _) r.short r.height hb r.spacing

theorem product_cost (he : P ++ seven = J ++ (I ++ K)) (ha : A.Sublist J)
    (ht : log A.prod + log (I ++ K).prod ≤ u/2) (hK : K = [] ∨ K = [3]) :
    ProductBound N (restrictBy (reflection c N - reflectedRef c N P) (prefixMask N K))
      (A ++ I) (kernel c N H S u) := by
  have hs : (A ++ I ++ K).Sublist (P ++ seven) := by
    rw [he,List.append_assoc]
    exact ha.append (List.Sublist.refl _)
  have hp := fun p hm => (h.primes p (hs.subset hm)).1
  intro L hd hl ha'
  have hc : N.Coprime L.prod := list_coprime fun p hm =>
    ((hp p (List.mem_append_left _ (hl hm))).coprime_iff_not_dvd.mpr (ha' p hm)).symm
  have hsub : L ⊆ A ++ (I ++ K) := by
    rw [← List.append_assoc]
    exact fun _ hm => List.mem_append_left _ (hl hm)
  have h₀ : |(reflection c N - reflectedRef c N P) (bits N L)| ≤ kernel c N H S u L.prod := by
    have hs' : L ⊆ A ++ I ++ K := fun _ hm => List.mem_append_left _ (hl hm)
    rw [reflected_trace h.nodup hd (List.Subset.trans hs' hs.subset)
      (fun p hm => hp p (hs' hm)) ha',abs_div,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)/6)]
    exact h.cost r he ha ht hd hsub hc
  rcases hK with rfl|rfl
  · simpa only [restrictBy_apply,prefixMask,one_mul] using h₀
  by_cases h3 : 3 ∣ N
  · simpa only [restrictBy_apply,prefixMask,extend,hit,ite_eq_left h3,sub_zero,one_mul]
      using h₀
  have h3' : 3 ∉ A ++ I := by
    have hnd := h.nodup.sublist hs
    exact fun hm => (List.nodup_append.mp hnd).2.2 3 hm 3 (by simp) rfl
  have hc3 := head_coprime Nat.prime_three (fun hL => h3' (hl hL))
    (fun p hm => hp p (List.mem_append_left _ (hl hm)))
  have hs' : 3::L ⊆ A ++ I ++ [3] := by
    intro p hm
    rcases List.mem_cons.mp hm with rfl|hL
    · simp
    exact List.mem_append_left _ (hl hL)
  have hd' := List.nodup_cons.mpr ⟨show 3 ∉ L from fun hm => h3' (hl hm),hd⟩
  have hot : ∀ p ∈ 3::L, ¬p ∣ N := by
    intro p hm
    rcases List.mem_cons.mp hm with rfl|hm
    · exact h3
    exact ha' p hm
  rw [three_trace r.z3 h.support h.nodup hd' (List.Subset.trans hs' hs.subset)
    (fun p hm => hp p (hs' hm)) hot,abs_div,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)/6)]
  have hk := h.cost r he ha ht hd' (by rw [← List.append_assoc]; exact hs')
    (R:=other N L.prod) (by rw [List.prod_cons]; exact other_coprime h3 hc3 hc)
  rw [List.prod_cons] at hk
  exact hk.trans ((kernel_cost c N S (c.bpos.le.trans r.height)
    (show 0 ≤ u by linarith only [ht,log_natCast_nonneg A.prod,
      log_natCast_nonneg (I ++ [3]).prod])).down 3 _ le_rfl)

end Input
namespace Input
variable {c : Cell} {N : ℕ} {P I J A : List ℕ} {C M key t w : ℝ}
    {F : ℕ → ℝ} (h : Input c N P C M)
include h

theorem amplitude {K : List ℕ} (hL : 42 ≤ log N)
    (hb : ProductBound N (restrictBy (reflection c N - reflectedRef c N P) (prefixMask N K)) (A ++ I) F)
    (hf : ModulusCost F) (he : P ++ seven = J ++ (I ++ K)) (ha : A.Sublist J) :
    |value (reflectedSample c N P key C) (M / 0.2814) (I ++ K) A| ≤
      1.00001 * 2 ^ I.length / v (I ++ K) * (A.prod * F A.prod / M) := by
  let D := reflectedSample c N P key C
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one h.scale
  have hM : 0 < M := by linarith only [h.lower]
  have ht : (A ++ I ++ K).Sublist (P ++ seven) := by rw [he,List.append_assoc]; exact ha.append (List.Sublist.refl _)
  have hs := (List.sublist_append_left (A++I) K).trans ht
  have hi : (I ++ K).Sublist (P ++ seven) := by rw [he]; exact List.sublist_append_right _ _
  have hA : A.Sublist (P ++ seven) := (List.sublist_append_left _ _).trans hs
  have hp := fun p hm => h.primes p (hA.subset hm)
  have ho := fun p hm => (h.primes p (hi.subset hm)).2
  have hv : 0 < v (I ++ K) := (prob_range (N:=N) (h.nodup.sublist hi) ho).2.2
  have hu := hb.packet_bound (A:=A) (I:=I) (J:=[]) hf D h.large (fun p hm => ho p (List.mem_append_left _ hm))
    (fun p hm => (hp p hm).2) (by simpa using h.nodup.sublist hs) (by simp) 1
  rw [restrictBy_apply] at hu
  simp only [bits,List.map_nil,List.prod_nil,mul_one] at hu
  have hx : D.lam 1 ≤ 0.0000025 := by
    have hL' : 42 ≤ D.L := hL
    have hh : 0 < D.L := by linarith
    unfold Sample.lam
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hL']
  have hF := hf.pos A.prod
  have hz := factor_le D (show 0 < C*0.2814 by positivity) (fun p hm => (hp p hm).1)
  have hfac : D.factor A ≤ (A.prod:ℝ) / 0.2814 := by
    have hle : D.factor A ≤ ((1*A.prod:ℕ):ℝ)/(C*0.2814) := hz.2
    rw [one_mul] at hle
    exact hle.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (by linarith only [h.scale]))
  change |value D _ _ _| ≤ _
  rw [value,E,SignedStep.measure,abs_div,abs_mul,abs_of_pos (show 0 < v (I ++ K) * (M/0.2814)
    by positivity),abs_of_nonneg hz.1]
  simp_rw [mask_split I K]
  have hu' : |(reflection c N - reflectedRef c N P) (fun ω => (prefixMask N I ω * prefixMask N K ω) * packet (hit N) g D.lam 1 A ω)| ≤ (1 + 4 * D.lam 1) * (2^I.length * F A.prod) := by
    refine le_trans (le_of_eq ?_) hu
    congr 2
    funext ω
    ring
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul hfac hu' (abs_nonneg _) (by positivity))
    (by positivity))
  have hh := mul_le_mul_of_nonneg_right (show 1+4*D.lam 1 ≤ 1.00001 by linarith only [hx])
    (show 0 ≤ 2 ^ I.length * F A.prod by positivity)
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity))
    (by positivity))
  exact le_of_eq (by ring)

theorem bound {ξ H S G m u : ℝ} (r : PriceInput c N P ξ t H S G m M)
    (he : P ++ seven = J ++ I) (ha : A.Sublist J) {k : ℕ}
    (hk : Fits (reflectedSample c N P key C) t w A k)
    (hl : log I.prod + (H-u)/2 ≤ k*w) :
    |value (reflectedSample c N P key C) (M / 0.2814) I A| ≤
      2^(rest I).length / v I * debit H S G m u (k*w) := by
  have hA : A.Sublist (P ++ seven) := by rw [he]; exact ha.trans (List.sublist_append_left _ _)
  have hprime := fun p hm => (h.primes p (hA.subset hm)).1
  have hpos := list_primes_pos hprime
  rw [Fits,logProduct_eq _ Nat.one_pos hprime] at hk
  change k*w ≤ t - log ((1*A.prod:ℕ):ℝ) at hk
  rw [one_mul] at hk
  have ht : log A.prod + log I.prod ≤ u/2 := by
    linarith only [hl,hk,r.time,r.within,r.height]
  have hH := c.bpos.le.trans r.height
  have hu : 0 ≤ u := by linarith only [ht, log_natCast_nonneg A.prod,log_natCast_nonneg I.prod]
  have hi : I.Sublist (P ++ seven) := by rw [he]; exact List.sublist_append_right _ _
  have hv := (prob_range (N:=N) (h.nodup.sublist hi)
    (fun p hm => (h.primes p (hi.subset hm)).2)).2.2
  have hs : ∃ K, (K = [] ∨ K = [3]) ∧ I = rest I ++ K := by
    unfold rest
    split
    · exact ⟨[3],Or.inr rfl,by assumption⟩
    · exact ⟨[],Or.inl rfl,by simp⟩
  obtain ⟨K,hK,he'⟩ := hs
  have hb := h.amplitude (key:=key) r.length (h.product_cost r (he.trans (congrArg (J ++ ·) he'))
    ha (u:=u) (by rw [← he']; exact ht) hK) (kernel_cost c N S hH hu)
    (he.trans (congrArg (J ++ ·) he')) ha
  rw [← he'] at hb
  apply hb.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (kernel_payment (S:=S) h.positive hpos hH hu r.time r.positive r.lower r.gap hk)
    (by positivity : 0 ≤ 2^(rest I).length / v I))
  exact le_of_eq (by ring)

end Input
end SpectralChen.Resolvent.Finite.Lower

end
end

/- SpectralChen.Transfer.GlobalResolventLowerOpening -/
section
namespace SpectralChen.Resolvent.Finite.Lower
open Lanes
open OpeningGroup (rate)

def groups : ℕ → OpeningGroup
  | 0 => ⟨5411,43,32,689,646396346478271,4811320773640100,2352,256,4654918092010373,21366374620842⟩
  | 1 => ⟨5440,43,32,689,682114754389361,4995166693957771,2288,256,4743019171536390,24211274349254⟩
  | 2 => ⟨5504,44,32,705,733168294638035,5084349800175126,2288,256,4785172501121560,24211274349254⟩
  | 3 => ⟨5632,45,32,721,748822259220866,5171801086755788,2352,256,4826149753908151,21366374620842⟩
  | 4 => ⟨5760,47,32,753,764649645902756,5299874168567118,2416,256,4885541047895249,18855759422356⟩
  | 5 => ⟨5920,48,32,769,709790226588301,5081901876923859,2496,256,4784020422118590,16128185714745⟩
  | 6 => ⟨6144,50,32,801,733597514169034,5242761858794917,2608,256,4859146051896470,12959361294447⟩
  | 7 => ⟨6400,53,32,849,642789775185768,4980742462124204,2784,256,4736166160139548,9189563214333⟩
  | _ => ⟨6784,56,32,897,691554359521320,5238161448418286,2960,256,4857013686124747,6516376089183⟩

def count (i : ℕ) := if i < 5 then 15 else if i < 7 then 20 else 29
def segment (r : ℕ) := opening.drop (29-r)
def floor8 (I : List ℕ) := [0,8,21,37,56,76,99,123][I.length]?.getD 0
def reduction (u : ℕ) (I : List ℕ) := 25000*(8*u)-(25000*floor8 I+8*193*61)
def poly (u : ℕ) := 259*(961+246*u)^2 + 1296*(961+246*u)*492 + 1884*492^2

def saves : List ℕ := List.range 31
variable (z : OpeningGroup) (ref mark : Bool) (x y : ℕ)

def capInt := if ref then ceilQuot (101*S) 100 else ceilQuot (10005*S) 10000
def seed := (if ref then 17 else 2)*z.H*S
def next (p : ℕ) (X : Pair) := move z.n (capInt ref) (OpeningGroup.rate p) (z.shift p) X

def coeff (s : ℕ) (I : List ℕ) : ℕ × ℕ :=
  let u := z.H-s
  if ref then
    let i := if I = I.dropLast ++ [3] then I.dropLast.length else I.length
    let f := 2^i * vDen I * 100001 * 3 * z.H * S * poly u
    let d := vNum I * 100000 * 2 * z.m * 1000000000
    (ceilQuot (f*z.a) d,ceilQuot (f*z.b) d)
  else if mark then (ceilQuot (S*6*100001*2^I.length*reduction u I) (100000*8*193000),0)
  else (ceilQuot (S*6*100001*2^I.length*(25000*u+601*193)) (100000*193000),0)

def readjust (I : List ℕ) (X : Pair) : List ℕ → Pair
  | [] => X
  | s::l =>
    let P := coeff z ref mark s I
    refresh z.n (z.gate I + ceilQuot (s*z.K) 2) P.1 P.2 x y (readjust I X l)

def replay : List ℕ → Pair
  | [] => readjust z ref mark x y [] (Lanes.start z.n (capInt ref) (seed z ref)) saves
  | p::I =>
    let Y := next z ref p (replay I)
    if p ≤ 19 then readjust z ref mark x y (p::I) Y saves else Y

def first (r : ℕ) := replay z ref mark x y (segment r)
def initial (r : ℕ) := first z ref mark (fast z.K z.n) (slow z.K z.n) r

end SpectralChen.Resolvent.Finite.Lower
end

/- SpectralChen.Transfer.GlobalResolventLowerRates -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Lower
open Real Lanes
open Middle (rest)
open SpectralChen.Intervals.Rows.Quadratic (eta)
open SpectralChen.Intervals.Rows.Quadratic (eta)

def RefPay (H u m a b : ℕ) (I : List ℕ) (A B : ℕ) : Prop :=
  let f := 2^(rest I).length * vDen I * 100001 * 3 * H * S * poly u
  let d := vNum I * 100000 * 2 * m * 1000000000
  f*a ≤ A*d ∧ f*b ≤ B*d

variable {n K k x y r t H u A B m a b j : ℕ} {I : List ℕ} {G σ μ : ℝ}

theorem moment_poly (u : ℕ) : moment u = (poly u:ℝ)/1000000000 := by
  unfold moment poly SpectralChen.Intervals.Rows.Ordered.Moment.price
  push_cast
  ring

def prefactor (H u μ : ℝ) (I : List ℕ) :=
  2^(rest I).length / v I * (1.00001 * (1.5 * H / μ * moment u))

theorem product_factor (ho : ∀ p ∈ I, 3 ≤ p) (hm : 0 < m)
    (hμ : m/(S:ℝ) ≤ μ)
    (h : 2^(rest I).length * vDen I * 100001 * 3 * H * S * poly u * a ≤
      A * (vNum I * 100000 * 2 * m * 1000000000)) :
    prefactor H u μ I * (a/(S:ℝ)) ≤ A/(S:ℝ) := by
  have h' : (2:ℝ)^(rest I).length * vDen I * 100001 * 3 * H * S * poly u * a ≤
      (A:ℝ) * (vNum I * 100000 * 2 * m * 1000000000) := by exact_mod_cast h
  obtain ⟨hn,hd,hv⟩ := ratio ho
  have hs := scale_pos
  have hμ' : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  unfold prefactor
  rw [moment_poly,hv]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hμ)
      (by positivity)) (by positivity)) (by positivity)) (by positivity))
  field_simp
  linarith only [h']

theorem gap_factor {d : ℕ} (hd : 0 < d) (hg : j/(d:ℝ) ≤ G)
    (h : 22*(S*prec)^2 ≤ 100*(b*lower j (2*d))^2) :
    √0.22 * exp (-G/2) ≤ b/(S:ℝ) := by
  have h' : 22*((S:ℝ)*prec)^2 ≤ 100*((b:ℝ)*lower j (2*d))^2 := by exact_mod_cast h
  have he : √0.22 * ((S:ℝ)*prec) ≤ (b:ℝ) * lower j (2*d) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 0.22)]
    linarith only [h']
  have hb : (b:ℝ)*lower j (2*d) ≤ (b:ℝ)*(prec*exp (G/2)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (lower_le j (by positivity : 0 < 2*d)).trans
    apply mul_le_mul_of_nonneg_left _ prec_pos.le
    rw [exp_le_exp,Nat.cast_mul,Nat.cast_ofNat,show (j:ℝ)/(2*d) = (j/(d:ℝ))/2 by ring]
    exact div_le_div_of_nonneg_right hg (by norm_num)
  rw [show -G/2 = -(G/2) by ring,exp_neg,←div_eq_mul_inv,div_le_div_iff₀
    (exp_pos _) scale_pos]
  apply le_of_mul_le_mul_right _ prec_pos
  linarith only [he,hb]

def productPrice (w H u σ G μ : ℝ) : Price := fun I k =>
  2^(rest I).length / v I * debit H σ G μ u (k*w)

theorem major_product {g₀ d : ℕ} (K H u : ℕ) (hm : 0 < m)
    (hμ : m/(S:ℝ) ≤ μ) (hσ : σ * (S:ℝ)^2 ≤ (a:ℝ)^2)
    (hd : 0 < d) (hg : g₀/(d:ℝ) ≤ G)
    (hb : 22*(S*prec)^2 ≤ 100*(b*lower g₀ (2*d))^2) :
    Major K (productPrice (1/K) H u σ G μ) (RefPay H u m a b) := by
  intro I A B ho hp k
  have hs := scale_pos
  have hμ' : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  obtain ⟨hn,hd',hv⟩ := ratio ho
  have hnn : 0 ≤ prefactor H u μ I := by
    have hM := moment_nonneg (show 0 ≤ (u:ℝ) by positivity)
    unfold prefactor
    rw [hv]
    positivity
  have hx : √σ ≤ a/(S:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    rw [div_pow]
    exact ⟨by positivity,(le_div_iff₀ (by positivity)).mpr hσ⟩
  have hA := (mul_le_mul_of_nonneg_left hx hnn).trans (product_factor ho hm hμ hp.1)
  have hB := (mul_le_mul_of_nonneg_left (gap_factor hd hg hb) hnn).trans
    (product_factor ho hm hμ hp.2)
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_right hA (exp_pos _).le)
    (mul_le_mul_of_nonneg_right hB (exp_pos _).le))
  unfold productPrice debit prefactor
  rw [show -(G+ k*(1/(K:ℝ)))/2 = -G/2 + -(k*(1/(K:ℝ)))/2 by ring,exp_add]
  exact le_of_eq (by ring)

def MarkPay (u : ℕ) (I : List ℕ) (A B : ℕ) : Prop :=
  2719^(floor8 I) ≤ 1000^(floor8 I) * I.prod^8 ∧
    S*6*100001*2^I.length*reduction u I ≤ A*(100000*8*193000)

def markPrice (w H : ℝ) : Price := fun I k =>
  6*1.00001*2^I.length * (eta*((H-log I.prod)/2)-0.061) * exp (-(k*w))

theorem floor8_le (hp : 0 < I.prod)
    (he : 2719^(floor8 I) ≤ 1000^(floor8 I) * I.prod^8) :
    floor8 I / (8:ℝ) ≤ log I.prod := by
  have hx : (2719:ℝ)^(floor8 I) ≤ 1000^(floor8 I) * I.prod^8 := by exact_mod_cast he
  have h : exp (floor8 I) ≤ (I.prod:ℝ)^8 := by
    rw [← mul_one ((floor8 I:ℕ):ℝ),exp_nat_mul]
    apply (pow_le_pow_left₀ (exp_pos _).le
      (show exp 1 ≤ 2719 / 1000 by linarith only [Real.exp_one_lt_d9.le]) (floor8 I)).trans
    rw [div_pow,div_le_iff₀ (by positivity),mul_comm]
    exact hx
  rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp,log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h]

theorem marked_factor (hp : 0 < I.prod) (h : MarkPay u I A B) :
    6*1.00001*2^I.length * (eta*(((u:ℝ)-log I.prod)/2)-0.061) ≤ A/(S:ℝ) := by
  have hr : (S:ℝ)*6*100001*2^I.length*reduction u I ≤ (A:ℝ)*(100000*8*193000) :=
    by exact_mod_cast h.2
  have hl := floor8_le hp h.1
  have he : (25000:ℝ)*(8*u) ≤ reduction u I + (25000*floor8 I + 8*193*61) := by
    exact_mod_cast (show 25000*(8*u) ≤ reduction u I + (25000*floor8 I + 8*193*61) by
      unfold reduction; omega)
  have hw : 0 ≤ (S:ℝ)*2^I.length := by positivity
  have hu : 25000*(8*(u:ℝ)) - (25000*8*log I.prod+8*193*61) ≤ reduction u I := by
    linarith only [hl,he]
  rw [le_div_iff₀ scale_pos]
  unfold eta
  linarith only [hr,mul_le_mul_of_nonneg_left hu hw]

theorem major_mark (K u : ℕ) :
    Major K (markPrice (1/K) u) (MarkPay u) := by
  intro I A B ho h k
  have hp : 0 < I.prod := by
    clear * - ho
    induction I with
    | nil => simp
    | cons p I ih =>
      have := ho p List.mem_cons_self
      rw [List.prod_cons]
      exact Nat.mul_pos (by omega) (ih fun p hm => ho p (List.mem_cons_of_mem _ hm))
  exact (mul_le_mul_of_nonneg_right (marked_factor hp h) (exp_pos _).le).trans
    (le_add_of_nonneg_right (by positivity))

end SpectralChen.Resolvent.Finite.Lower

end
end

/- SpectralChen.Transfer.GlobalResolventLowerCheck -/
section
namespace SpectralChen.Resolvent.Finite.Lower
open Real Lanes
variable (z : OpeningGroup) {fast slow : ℕ}

def valid := decide (0 < z.m ∧ 0 < z.d ∧ z.W*S ≤ z.a^2 ∧
    22*(S*prec)^2 ≤ 100*(z.b*lower z.G (2*z.d))^2 ∧
    z.H*z.K < 2*z.n ∧ seed z true < lim ∧ seed z false < lim)

theorem valid_spec (h : valid z = true) :
    0 < z.m ∧ 0 < z.d ∧ z.W*S ≤ z.a^2 ∧
    22*(S*prec)^2 ≤ 100*(z.b*lower z.G (2*z.d))^2 ∧
    z.H*z.K < 2*z.n ∧ seed z true < lim ∧ seed z false < lim :=
  of_decide_eq_true h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem all_valid (i : ℕ) (hi : i < 9) : valid (groups i) = true := by
  interval_cases i <;> decide +kernel

theorem covers_range (h : valid z = true) (ht : Tables z.K z.n fast slow)
    (k : ℕ) (hk : k*(1/(z.K:ℝ)) ≤ z.H/2) : k < z.n := by
  have hm : (z.H:ℝ)*z.K < 2*z.n := by exact_mod_cast (valid_spec z h).2.2.2.2.1
  have hp := ht.pos
  rw [←div_eq_mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)] at hk
  exact_mod_cast (show (k:ℝ) < z.n by linarith)

variable (ref mark : Bool) (x y : ℕ)
def pay (s : ℕ) : Rule :=
  if ref then RefPay z.H (z.H-s) z.m z.a z.b else if mark then MarkPay (z.H-s) else PrimePay (z.H-s)

def checkPay (s : ℕ) (I : List ℕ) (A B : ℕ) : Bool :=
  let u := z.H-s
  if ref then
    let i := if I = I.dropLast ++ [3] then I.dropLast.length else I.length
    let f := 2^i * vDen I * 100001 * 3 * z.H * S * poly u
    let d := vNum I * 100000 * 2 * z.m * 1000000000
    decide (f*z.a ≤ A*d ∧ f*z.b ≤ B*d)
  else if mark then decide (2719^(floor8 I) ≤ 1000^(floor8 I) * I.prod^8 ∧
    S*6*100001*2^I.length*reduction u I ≤ A*(100000*8*193000))
  else decide (S*6*100001*2^I.length*(25000*u+601*193) ≤ A*(100000*193000))

def checkPrice (I : List ℕ) (s : ℕ) :=
  let P := coeff z ref mark s I
  decide (P.1 < 2^98 ∧ P.2 < 2^98 ∧ I.prod*prec ≤ lower (z.gate I) z.K) &&
    checkPay z ref mark s I P.1 P.2

def check : List ℕ → Bool
  | [] => saves.all (checkPrice z ref mark [])
  | p::I =>
    check I && (replay z ref mark x y I).check z.n && z.checkRate p &&
      (if p ≤ 19 then saves.all (checkPrice z ref mark (p::I)) else true)

def verified (r : ℕ) :=
  check z ref mark (Lanes.fast z.K z.n) (Lanes.slow z.K z.n) (segment r) &&
    (initial z ref mark r).check z.n && antiCheck z.n (initial z ref mark r)

def certificate (r : ℕ) :=
  checkTables z.K z.n && verified z true false 29 &&
    verified z false true r && verified z false false r

theorem pay_ok {I : List ℕ} {A B s : ℕ} (h : checkPay z ref mark s I A B = true) :
    pay z ref mark s I A B := by
  cases ref <;> cases mark <;> simpa [checkPay,pay,MarkPay,PrimePay,RefPay,Middle.rest,apply_ite List.length] using h

theorem price_ok {I : List ℕ} {s : ℕ} (h : checkPrice z ref mark I s = true) :
    QuoteOk z.K (pay z ref mark s) I (z.gate I) (coeff z ref mark s I).1 (coeff z ref mark s I).2 := by
  simp only [checkPrice,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2.1,pay_ok z ref mark h.2,h.1.2.2⟩

variable {z} {r : ℕ} {cap : ℝ}

theorem tables (h : certificate z r = true) :
    Tables z.K z.n (Lanes.fast z.K z.n) (Lanes.slow z.K z.n) := by
  simp only [certificate,Bool.and_eq_true] at h
  exact tables_spec h.1.1.1

theorem prime_ok (h : certificate z r = true) (mark : Bool) :
    verified z false mark r = true := by
  simp only [certificate,Bool.and_eq_true] at h
  cases mark
  · exact h.2
  · exact h.1.2

theorem ref_ok (h : certificate z r = true) : verified z true false 29 = true := by
  simp only [certificate,Bool.and_eq_true] at h
  exact h.1.1.2

variable {ref mark}
theorem head_ok (h : verified z ref mark r = true) :
    check z ref mark (Lanes.fast z.K z.n) (Lanes.slow z.K z.n) (segment r) = true ∧
    (initial z ref mark r).check z.n = true ∧ antiCheck z.n (initial z ref mark r) = true := by
  simp only [verified,Bool.and_eq_true] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem bounded (h : verified z ref mark r = true) :
    (initial z ref mark r).bounded z.n :=
  Pair.check_spec (head_ok h).2.1

theorem antitone (h : verified z ref mark r = true) (hc : 0 ≤ cap) :
    Antitone (view z.n cap (initial z ref mark r)) :=
  anti_spec hc (head_ok h).2.2

theorem seed_val (z : OpeningGroup) (ref : Bool) :
    val (seed z ref) = (if ref then 17 else 2) * (z.H:ℝ) := by
  have hs := positive
  cases ref <;> simp [seed,val,hs.ne',mul_div_cancel_right₀]

theorem cap_le (ref : Bool) :
    (if ref then (1.01:ℝ) else 1.0005) ≤ val (capInt ref) := by
  cases ref <;> norm_num [val,capInt,ceilQuot,S]

end SpectralChen.Resolvent.Finite.Lower
end

/- SpectralChen.Transfer.GlobalResolventMicroTable -/
section
namespace SpectralChen.Resolvent.Finite.Micro
open Lanes

structure Table where
  H : ℕ
  r : ℕ
  ref : Bool
  mark : Bool
  fee : List Fee
  deriving Inhabited

def count (iz : ℕ) :=
  if iz < 40 then 0 else
  [4,4,5,5,5,5,6,6,7,7,7,8,8,8,9,10,10,10,11,11,12,13,14,14,15,15,17,17,18,20][iz-40]?.getD 0

def ordinary (hi iz : ℕ) (mark : Bool) : Table := ⟨hi*2/25,count iz,false,mark,[]⟩

def gate (I : List ℕ) :=
  ceilQuot (64* (if I.length = 8 then 19896383944 else proposedPrefix I.length)) (2^30)

def primeFee (mark : Bool) (I : List ℕ) : Fee :=
  let f := S*6*100001*2^I.length
  let t := 50000*gate I + if mark then (50000-207*193)*128 else 542*193*128
  ⟨ceilQuot (f*t) (100000*193000*128),0,ceilQuot (f*50000*32) (100000*193000),0,0,0⟩

namespace Table
variable (T : Table)

def n := T.H+1
def m := if T.mark then T.H-64 else T.H
def capInt := if T.ref then ceilQuot (1015*S) 1000 else ceilQuot (1001*S) 1000
def seed := (if T.ref then 20 else 2)*T.H*(S/32)
def shape : OpeningGroup := ⟨0,T.H,64,T.n,0,0,0,0,0,0⟩
def primes := Lower.segment T.r
def entry (I : List ℕ) := if T.ref then T.fee[I.length]?.getD default else primeFee T.mark I
def next (p : ℕ) (X : Pair) :=
  Lanes.step T.n T.capInt (OpeningGroup.rate p) (T.shape.shift p) X X
def offer (I : List ℕ) := (T.entry I).listing T.n T.m (fast 64 T.n) (slow 64 T.n)
def adjust (I : List ℕ) (X : Pair) :=
  if I.length ≤ 8 then Lanes.head T.n (gate I) (T.offer I) X else X
def replay : List ℕ → Pair
  | [] => T.adjust [] (Lanes.start T.n T.capInt T.seed)
  | p::I => T.adjust (p::I) (T.next p (replay I))
def initial := T.replay T.primes
def checkOffer (I : List ℕ) : Bool :=
  if I.length ≤ 8 then (T.entry I).ok && decide (I.prod*prec ≤ lower (gate I) 64) else true
def valid : List ℕ → Bool
  | [] => T.checkOffer []
  | p::I => valid I && (T.replay I).check T.n && T.shape.checkRate p && T.checkOffer (p::I)
def check := decide (T.H ≤ 2048 ∧ T.seed < lim) &&
  checkTables 64 T.n && T.valid T.primes && T.initial.check T.n && antiCheck T.n T.initial

theorem checked {T : Table} (h : T.check = true) :
    (T.H ≤ 2048 ∧ T.seed < lim) ∧ Tables 64 T.n (fast 64 T.n) (slow 64 T.n) ∧
    T.valid T.primes = true ∧ T.initial.bounded T.n ∧ antiCheck T.n T.initial = true := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1,tables_spec h.1.1.1.2,h.1.1.2,Pair.check_spec h.1.2,h.2⟩

theorem bounded {T : Table} (h : T.check = true) : T.initial.bounded T.n := (checked h).2.2.2.1

theorem antitone {T : Table} (h : T.check = true) {c : ℝ} (hc : 0 ≤ c) :
    Antitone (view T.n c T.initial) := anti_spec hc (checked h).2.2.2.2

end Table
end SpectralChen.Resolvent.Finite.Micro
end

/- SpectralChen.Transfer.GlobalResolventLowerReplay -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Lower
open Real Lanes

variable {z : OpeningGroup} {ref mark : Bool} {x y : ℕ}
    {D : Sample} {a t cap seed : ℝ} {L J I : List ℕ} {X : Pair} {prices : ℕ → Price}

structure Ready (z : OpeningGroup) (ref mark : Bool) (x y : ℕ) (D : Sample)
    (a t cap seed : ℝ) (L : List ℕ) (prices : ℕ → Price) : Prop where
  valid : Lower.valid z = true
  tables : Tables z.K z.n x y
  coeff : 0 < a
  time : t ≤ z.H/2
  odd : ∀ p ∈ L, 3 ≤ p
  bound : Cap D a cap L
  pos : 0 ≤ cap
  top : cap ≤ val (capInt ref)
  seed_le : seed ≤ val (Lower.seed z ref)
  start : Covers D a t (1/z.K) L [] (fun _ => (seed,cap))
  major : ∀ u, Major z.K (prices u) (pay z ref mark u)
  charge : ∀ {J I A k}, L = J ++ I → A.Sublist J → Finite.Fits D t (1/z.K) A k →
    ∀ u : ℕ, log I.prod + u/2 ≤ k*(1/(z.K:ℝ)) → |value D a I A| ≤ prices u I k

namespace Ready
variable (h : Ready z ref mark x y D a t cap seed L prices)
include h

theorem update (he : L = J ++ I) (hx : X.wide z.n)
    (hc : Covers D a t (1/z.K) J I (view z.n cap X))
    (l : List ℕ) (hp : l.all (checkPrice z ref mark I) = true) :
    (readjust z ref mark x y I X l).wide z.n ∧
    Covers D a t (1/z.K) J I (view z.n cap (readjust z ref mark x y I X l)) := by
  induction l with
  | nil => exact ⟨hx,hc⟩
  | cons u l ih =>
    rw [List.all_cons,Bool.and_eq_true] at hp
    obtain ⟨hw,hs⟩ := ih hp.2
    let X' := readjust z ref mark x y I X l
    let A := (Lower.coeff z ref mark u I).1
    let B := (Lower.coeff z ref mark u I).2
    let j := z.gate I + ceilQuot (u*z.K) 2
    have hu := price_ok z ref mark hp.1
    have hh {k : ℕ} (hk : k < z.n) :=
      lane_head hk hw (quote_small z.n A B x y) j
    rw [readjust]
    change (refresh z.n j A B x y X').wide z.n ∧
      Covers D a t (1/z.K) J I (view z.n cap (refresh z.n j A B x y X'))
    constructor
    · constructor
      · intro k hk
        rw [refresh,(hh hk).1]
        split
        · exact lt_of_le_of_lt (min_le_left _ _) (hw.1 k hk)
        · exact hw.1 k hk
      · intro k hk
        rw [refresh,(hh hk).2]
        split
        · exact lt_of_le_of_lt (min_le_left _ _) (hw.2 k hk)
        · exact hw.2 k hk
    intro T ha hact k hk
    have ho : ∀ p ∈ I, 3 ≤ p := fun p hm => h.odd p (by rw [he]; exact List.mem_append_right _ hm)
    have hp' : 0 < I.prod := by
      clear * - ho
      induction I with
      | nil => simp
      | cons p I ih =>
        have := ho p List.mem_cons_self
        rw [List.prod_cons]
        exact Nat.mul_pos (by omega) (ih fun p hm => ho p (List.mem_cons_of_mem _ hm))
    have hn : 0 ≤ D.logProduct T := by
      unfold Sample.logProduct
      apply add_nonneg (log_natCast_nonneg _)
      clear * - T
      induction T with
      | nil => simp
      | cons p T ih => simpa using add_nonneg (log_natCast_nonneg p) ih
    have hi := covers_range z h.valid h.tables k
      (hk.trans ((sub_le_self _ hn).trans h.time))
    have hv := hs T ha hact k hk
    rw [view_at _ _ hi] at hv
    rw [refresh,view_at _ _ hi,(hh hi).1,(hh hi).2]
    by_cases hj : j ≤ k
    · have hk' : log I.prod + u/2 ≤ k*(1/(z.K:ℝ)) := by
        have hpos := h.tables.pos
        apply le_trans (add_le_add_left (log_bound hp' hpos hu.shift) _)
        rw [← div_eq_mul_one_div]
        have hj' : 2*(z.gate I:ℝ) + u*z.K ≤ 2*k := by
          exact_mod_cast (show 2*z.gate I+u*z.K ≤ 2*k by
            unfold j ceilQuot at hj
            omega)
        field_simp
        linarith only [hj']
      have hb := (h.charge he ha hk u hk').trans
        ((h.major u).quote_bound h.tables ho hu.charge hu.sizeA hu.sizeB hi)
      rw [ite_eq_left hj,ite_eq_left hj,val_min,val_min]
      exact ⟨le_min hv.1 ((le_abs_self _).trans hb),le_min (hv.2.trans (min_le_left _ _))
        (le_min (hv.2.trans (min_le_right _ _)) ((neg_le_abs _).trans hb))⟩
    · rw [ite_eq_right hj,ite_eq_right hj]
      exact hv

theorem replay_ok (he : L = J ++ I) (hc : check z ref mark x y I = true) :
    Covers D a t (1/z.K) J I (view z.n cap (replay z ref mark x y I)) := by
  have hc' : capInt ref < lim := by cases ref <;> decide
  induction I generalizing J with
  | nil =>
    have hb : Lower.seed z ref < lim := by
      obtain ⟨_,_,_,_,_,h₁,h₂⟩ := valid_spec z h.valid
      cases ref
      · exact h₂
      · exact h₁
    have hx : (Lanes.start z.n (capInt ref) (Lower.seed z ref)).bounded z.n :=
      ⟨fits_fill _ hb,fits_fill _ hc'⟩
    rw [List.append_nil] at he
    subst J
    exact (h.update (by simp) hx.wide
      (h.start.guards h.time (guards_start hc' hb h.top h.seed_le
        (covers_range z h.valid h.tables))) saves hc).2
  | cons p I ih =>
    simp only [check,Bool.and_eq_true] at hc
    have hprev := ih (J:=J++[p]) (by simp [he]) hc.1.1.1
    have hr := z.rate_ok hc.1.2
    have hx := Pair.check_spec hc.1.1.2
    have hv := view_valid z.n h.pos (replay z ref mark x y I)
    obtain ⟨ha,hj⟩ := hr.bounds h.tables.pos
    have h₁ := hprev.advance h.coeff he h.odd h.bound hv hj
    have h₂ := (h₁.mono (SignedStep.mass_mono hv ha)).guards h.time
      (view_step hx hc' hr.upper h.top (covers_range z h.valid h.tables) (z.shift p))
    rw [replay]
    split
    · rename_i hp
      rw [ite_eq_left hp] at hc
      exact (h.update he (step_wide hx hx.wide hc' hr.upper _) h₂ saves hc.2).2
    · exact h₂

end Ready
end SpectralChen.Resolvent.Finite.Lower

end
end

/- SpectralChen.Transfer.GlobalResolventLowerCert -/
section
namespace SpectralChen.Resolvent.Finite.Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 9000000 in
theorem cert0 : certificate (groups 0) (count 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 9000000 in
theorem cert1 : certificate (groups 1) (count 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 9000000 in
theorem cert2 : certificate (groups 2) (count 2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 9000000 in
theorem cert3 : certificate (groups 3) (count 3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 9000000 in
theorem cert4 : certificate (groups 4) (count 4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 9000000 in
theorem cert5 : certificate (groups 5) (count 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 9000000 in
theorem cert6 : certificate (groups 6) (count 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 9000000 in
theorem cert7 : certificate (groups 7) (count 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 9000000 in
theorem cert8 : certificate (groups 8) (count 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 9000000 in
theorem all_checked (i : ℕ) (hi : i < 9) : certificate (groups i) (count i) = true := by
  interval_cases i
  · exact cert0
  · exact cert1
  · exact cert2
  · exact cert3
  · exact cert4
  · exact cert5
  · exact cert6
  · exact cert7
  · exact cert8

end SpectralChen.Resolvent.Finite.Lower
end

/- SpectralChen.Transfer.GlobalResolventMicroReplay -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Micro
open Lanes Real
variable {T : Table} {D : Sample} {s cap t : ℝ} {I J A : List ℕ} {X : Pair}

structure Ready (T : Table) (D : Sample) (s cap t : ℝ) : Prop where
  good : T.check = true
  coeff : 0 < s
  time : t ≤ ((T.H:ℝ)/32)/2
  odd : ∀ p ∈ T.primes, 3 ≤ p
  bound : Cap D s cap T.primes
  pos : 0 ≤ cap
  top : cap ≤ val T.capInt
  start : Covers D s t (1/64) T.primes [] (fun _ => (val T.seed,cap))
  charge : ∀ {J I A k}, T.primes = J ++ I → A.Sublist J → Finite.Fits D t (1/64) A k →
    I.length ≤ 8 → gate I ≤ k → |value D s I A| ≤ (T.entry I).amount T.m k

namespace Ready
variable (h : Ready T D s cap t)
include h

theorem depth (k : ℕ) (hk : k*(1/(64:ℝ)) ≤ ((T.H:ℝ)/32)/2) : k < T.n := by
  exact Nat.lt_succ_of_le (by exact_mod_cast (show (k:ℝ) ≤ T.H by linarith))

theorem update (he : T.primes = J ++ I) (hx : X.wide T.n)
    (hc : Covers D s t (1/64) J I (view T.n cap X))
    (hp : T.checkOffer I = true) :
    Covers D s t (1/64) J I (view T.n cap (T.adjust I X)) := by
  rw [Table.adjust]
  split
  · rename_i hlen
    rw [Table.checkOffer,ite_eq_left hlen,Bool.and_eq_true] at hp
    have hh := Table.checked h.good
    have hm : T.m ≤ 2048 := by unfold Table.m; split <;> exact le_trans (by simp) hh.1.1
    have hg (k : ℕ) (hk : k < T.n) := listing hp.1 hh.2.1 hm hk
    have hs : Small T.n (T.offer I) := fun k hk => (hg k hk).2
    intro A ha hact k hk
    have hn : 0 ≤ D.logProduct A := by
      unfold Sample.logProduct
      apply add_nonneg (log_natCast_nonneg _)
      clear * - A
      induction A with
      | nil => simp
      | cons p A ih => simpa using add_nonneg (log_natCast_nonneg p) ih
    have hi := h.depth k (hk.trans ((sub_le_self _ hn).trans h.time))
    have hv := hc A ha hact k hk
    rw [view_at _ _ hi] at hv
    obtain ⟨hu,hd⟩ := lane_head hi hx hs (gate I)
    rw [view_at _ _ hi,hu,hd]
    by_cases hj : gate I ≤ k
    · have hb := (h.charge he ha hk hlen hj).trans (hg k hi).1
      rw [ite_eq_left hj,ite_eq_left hj,val_min,val_min]
      exact ⟨le_min hv.1 ((le_abs_self _).trans hb),le_min (hv.2.trans (min_le_left _ _))
        (le_min (hv.2.trans (min_le_right _ _)) ((neg_le_abs _).trans hb))⟩
    · rw [ite_eq_right hj,ite_eq_right hj]
      exact hv
  · exact hc

theorem replay (he : T.primes = J ++ I) (hc : T.valid I = true) :
    Covers D s t (1/64) J I (view T.n cap (T.replay I)) := by
  have hh : T.capInt < lim := by unfold Table.capInt; split <;> decide
  induction I generalizing J with
  | nil =>
    have hb := (Table.checked h.good).1.2
    have hx : (Lanes.start T.n T.capInt T.seed).bounded T.n :=
      ⟨fits_fill _ hb,fits_fill _ hh⟩
    rw [List.append_nil] at he
    subst J
    exact h.update (by simp) hx.wide (h.start.guards h.time
      (guards_start hh hb h.top le_rfl h.depth)) hc
  | cons p I ih =>
    simp only [Table.valid,Bool.and_eq_true] at hc
    have hprev := ih (J:=J++[p]) (by simp [he]) hc.1.1.1
    have hr := T.shape.rate_ok hc.1.2
    have hx := Pair.check_spec hc.1.1.2
    have hv := view_valid T.n h.pos (T.replay I)
    obtain ⟨ha,hj⟩ := hr.bounds (by change 0 < 64; decide)
    have hj' : log p ≤ T.shape.shift p*(1/(64:ℝ)) := by simpa [Table.shape] using hj
    have h₁ := hprev.advance h.coeff he h.odd h.bound hv hj'
    have h₂ := (h₁.mono (SignedStep.mass_mono hv ha)).guards h.time
      (view_step hx hh hr.upper h.top h.depth (T.shape.shift p))
    exact h.update he (step_wide hx hx.wide hh hr.upper _) h₂ hc.2

theorem covers : Covers D s t (1/64) [] T.primes (view T.n cap T.initial) :=
  h.replay (by simp) (Table.checked h.good).2.2.1

end Ready
end SpectralChen.Resolvent.Finite.Micro

end
end

/- SpectralChen.Transfer.GlobalResolventMicroSegment -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Micro
open Real
open Lower (segment)
def cutoff (a : ℕ) := [12,12,13,14,15,16,17,18,20,21,22,24,25,27,29,31,33,35,37,39,42,45,48,51,54,58,61,65,70,74][a-40]?.getD 0
def small (a : ℕ) :=
  let x := cutoff a
  let P := segment (count a)
  12 ≤ x ∧ x ≤ 239 ∧ x*prec ≤ lower a 16 ∧ 2719^a < 1000^a*(x+1)^16 ∧
    P.Nodup ∧ (∀ p ∈ P, Nat.Prime p ∧ 3 ≤ p ∧ p ≤ x) ∧
    (∀ p : Fin (x+1), Nat.Prime p.val → 3 ≤ p.val → p.val ∈ P) ∧
    3*vDen P ≤ 21*vNum P

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem all_small {a : ℕ} (ha : 40 ≤ a) (hb : a ≤ 69) : small a := by
  interval_cases a <;> unfold small <;> decide +kernel

theorem segment_ok {a : ℕ} (ha : 40 ≤ a) (hb : a ≤ 69) :
    let P := segment (count a)
    12 ≤ exp (a/16) ∧ exp (a/16) ≤ 240 ∧ P.Nodup ∧
    (∀ p, p ∈ P ↔ Nat.Prime p ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp (a/16)) ∧
    3 ≤ 21*v P := by
  let x := cutoff a
  obtain ⟨hx₁,hx₂,hl,hu,hd,hp,hq,hv⟩ := all_small ha hb
  have hx : 0 < x := lt_of_lt_of_le (by decide : 0 < 12) hx₁
  have h₁ : (x:ℝ) ≤ exp (a/16) := by
    have he := log_bound hx (by decide : 0 < 16) hl
    exact (log_le_iff_le_exp (by positivity : 0 < (x:ℝ))).mp (by simpa only [Nat.cast_ofNat] using he)
  have h₂ : exp (a/16) < (x:ℝ)+1 := by
    by_contra! h
    have hp' := pow_le_pow_left₀ (by positivity) h 16
    rw [← exp_nat_mul,show (↑(16:ℕ):ℝ)*(a/16) = a by push_cast; ring,
      ← mul_one (a:ℝ),exp_nat_mul] at hp'
    have he := hp'.trans (pow_le_pow_left₀ (exp_pos _).le
      (show exp 1 ≤ 2719/1000 by linarith only [Real.exp_one_lt_d9.le]) a)
    rw [div_pow,le_div_iff₀ (by positivity),mul_comm] at he
    exact hu.not_ge (by exact_mod_cast he)

  refine ⟨le_trans (by exact_mod_cast hx₁) h₁,le_trans h₂.le ?_,hd,?_,?_⟩
  · have h : (x:ℝ) ≤ 239 := by exact_mod_cast hx₂
    linarith
  · intro p
    constructor
    · intro h
      have ht := hp p h
      exact ⟨ht.1,ht.2.1,(Nat.cast_le.mpr ht.2.2).trans h₁⟩
    · intro h
      exact hq ⟨p,by exact_mod_cast h.2.2.trans_lt h₂⟩ h.1 h.2.1
  · obtain ⟨_,hh,he⟩ := ratio (I:=segment (count a)) fun p h => (hp p h).2.1
    rw [he,← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact_mod_cast hv

end SpectralChen.Resolvent.Finite.Micro

end
end

/- SpectralChen.Transfer.GlobalResolventLowerInitial -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Lower
open Lanes
open SpectralChen.Intervals.Rows.Quadratic (eta)
variable {z : OpeningGroup} {r : ℕ}

private theorem credit (H u : ℕ) : (H:ℝ) - u ≤ ↑(H-u:ℕ) := by
  have hp : (H:ℝ) ≤ ↑(H-u:ℕ) + u := by exact_mod_cast (show H ≤ H-u + u by omega)
  linarith

open Real SignedReflection.Packets.FinitePrime SignedReflection.Targets
open SpectralChen.Intervals.Rows.Ordered
variable {P J : List ℕ} {N q b : ℕ} {t key ξ C M cutoff : ℝ} {c : Cell}

theorem prime_initial (hv : valid z = true) (h : certificate z r = true)
    (B : Base N q b cutoff P) (G : GRH)
    (htime : t ≤ log N / 2) (hr : log N ≤ z.H) (he : P ++ seven = J ++ segment r)
    (hmin : 6 ≤ log N * v (P ++ seven)) :
    Covers (data N q cutoff key P) 1 t (1/z.K) J (segment r)
      (view z.n 1.0005 (initial z false false r)) :=
by
  have hc := finite_prime_cap (key:=key) B.hn B.positive (by linarith only [B.low])
    B.nodup B.cover B.clear hmin
  let ps := fun u : ℕ => primePrice (1/z.K) ↑(z.H-u:ℕ)
  have hp : Ready z false false (fast z.K z.n) (slow z.K z.n) (data N q cutoff key P)
      1 t 1.0005 (2*z.H) (P ++ seven) ps := by
    refine ⟨hv,tables h,hc.coeff,by linarith only [hr,htime],hc.odd,hc.cap_bound,
      by norm_num,cap_le false,(seed_val z false).symm.le,
      prime_seed hc hr,fun _ => major_prime _ _,?_⟩
    intro K I A k he' ha hk u hu
    have hm := B.price G he' ha htime hr le_rfl
      (show log I.prod ≤ k*(1/(z.K:ℝ)) by linarith only [hu,Nat.cast_nonneg (α:=ℝ) u]) hk
    apply hm.trans
    unfold raw ps primePrice
    have hη : 0 ≤ eta := by unfold eta; norm_num
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (by linarith only [hu,credit z.H u]) hη) le_rfl) (by positivity))
      (exp_pos _).le
  exact hp.replay_ok he (head_ok (prime_ok h false)).1

theorem marked_initial (hv : valid z = true) (h : certificate z r = true)
    (B : Base N q b cutoff P) (G : GRH) (hq : 3 ≤ log q)
    (htime : t ≤ log N / 2) (hr : log N ≤ z.H) (he : P ++ seven = J ++ segment r)
    (hmin : 6 ≤ log N * v (P ++ seven)) :
    Covers (data N q cutoff key P) 1 t (1/z.K) J (segment r)
      (view z.n 1.0005 (initial z false true r)) :=
by
  have hc := finite_prime_cap (key:=key) B.hn B.positive (by linarith only [B.low])
    B.nodup B.cover B.clear hmin
  let ps := fun u : ℕ => markPrice (1/z.K) ↑(z.H-u:ℕ)
  have hp : Ready z false true (fast z.K z.n) (slow z.K z.n) (data N q cutoff key P)
      1 t 1.0005 (2*z.H) (P ++ seven) ps := by
    refine ⟨hv,tables h,hc.coeff,by linarith only [hr,htime],hc.odd,hc.cap_bound,
      by norm_num,cap_le false,(seed_val z false).symm.le,
      prime_seed hc hr,fun _ => major_mark _ _,?_⟩
    intro K I A k he' ha hk u hu
    have hm := B.marked_price G hq he' ha htime hr le_rfl
      (show log I.prod ≤ k*(1/(z.K:ℝ)) by linarith only [hu,Nat.cast_nonneg (α:=ℝ) u]) hk
    apply hm.trans
    unfold marked_raw ps markPrice
    have hη : 0 ≤ eta := by unfold eta; norm_num
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub
      (mul_le_mul_of_nonneg_left (by linarith only [hu,credit z.H u]) hη) le_rfl) (by positivity))
      (exp_pos _).le
  exact hp.replay_ok he (head_ok (prime_ok h true)).1

theorem reflected_initial (hv : valid z = true) (h : certificate z r = true)
    (hs : Input c N P C M)
    (pr : PriceInput c N P ξ t z.H (val z.W) (z.G/z.d) (val z.m) M)
    (he : P ++ seven = J ++ opening) :
    Covers (reflectedSample c N P key C) (M/0.2814) t (1/z.K) J opening
      (view z.n 1.01 (initial z true false 29)) :=
by
  have hc := hs.finite_product_cap (key:=key)
  let ps := fun u : ℕ => productPrice (1/z.K) z.H ↑(z.H-u:ℕ)
    (val z.W) (z.G/z.d) (val z.m)
  have hp : Ready z true false (fast z.K z.n) (slow z.K z.n) (reflectedSample c N P key C)
      (M/0.2814) t 1.01 (17*z.H) (P ++ seven) ps := by
    refine ⟨hv,tables h,hc.coeff,by linarith only [pr.time,pr.within,pr.height],hc.odd,
      hc.cap_bound,by norm_num,cap_le true,(seed_val z true).symm.le,
      hs.product_seed pr.height,?_,?_⟩
    · intro u
      obtain ⟨hm,hd,hW,hb,_⟩ := valid_spec z hv
      have hW' : val z.W * (S:ℝ)^2 ≤ (z.a:ℝ)^2 := by
        have hw : (z.W:ℝ)*S ≤ (z.a:ℝ)^2 := by exact_mod_cast hW
        have := positive
        unfold val
        field_simp
        exact hw
      exact major_product _ _ _ hm le_rfl hW' hd le_rfl hb
    · intro K I A k he' ha hk u hu
      exact hs.bound pr he' ha hk (u:=↑(z.H-u:ℕ)) (by linarith only [hu,credit z.H u])
  exact hp.replay_ok he (head_ok (ref_ok h)).1

theorem small_initial (hv : valid z = true) (h : certificate z r = true)
    (B : Base N q b cutoff P) (G : GRH)
    (htime : t ≤ log N / 2) (hr : log N ≤ z.H) (he : P ++ seven = segment r)
    (hmin : 6 ≤ log N * v (P ++ seven)) (mark : Bool) (hm : mark = true → 3 ≤ log q) :
    Covers (data N q cutoff key P) 1 t (1/z.K) [] (P ++ seven)
      (view z.n 1.0005 (initial z false mark r)) := by
  rw [he]
  cases mark
  · exact prime_initial hv h B G htime hr (by simpa using he) hmin
  · exact marked_initial hv h B G (hm rfl) htime hr (by simpa using he) hmin

end SpectralChen.Resolvent.Finite.Lower

end
end

/- SpectralChen.Transfer.GlobalResolventLowerSegment -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Lower
open SignedReflection.Reciprocal.Clock
open Real

theorem mem_P_low {Z : ℝ} (hz : 4 ≤ Z) {p : ℕ} :
    p ∈ P Z ++ seven ↔ Nat.Prime p ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp Z := by
  rw [List.mem_append,mem_P,mem_seven]
  have h : (20:ℝ) ≤ exp Z := by
    have he := log_bound (a:=4) (b:=1) (x:=20) (by decide) (by decide) (by decide +kernel)
    norm_num only [Nat.cast_ofNat,Nat.cast_one,div_one] at he
    exact (log_le_iff_le_exp (by norm_num : (0:ℝ) < 20)).mp (he.trans hz)
  constructor
  · rintro (⟨hp,h₁,h₂⟩|⟨hp,h₁,h₂⟩)
    · exact ⟨hp,by omega,h₂⟩
    · exact ⟨hp,h₁,(show (p:ℝ) ≤ 20 by exact_mod_cast h₂).trans h⟩
  · intro hs
    rcases le_or_gt p 20 with h₁ | h₁
    · exact Or.inr ⟨hs.1,hs.2.1,h₁⟩
    · exact Or.inl ⟨hs.1,h₁,hs.2.2⟩

private theorem exact_segment {r a x : ℕ} (ha : 64 ≤ a) (hx : 0 < x)
    (hl : x*prec ≤ lower a 16) (hu : 2719^a < 1000^a * (x+1)^16)
    (hs : (segment r).Pairwise (· > ·))
    (hp : ∀ p ∈ segment r, Nat.Prime p ∧ 3 ≤ p ∧ p ≤ x)
    (hq : ∀ p : Fin (x+1), Nat.Prime p.val → 3 ≤ p.val → p.val ∈ segment r) :
    P ((a:ℝ)/16) ++ seven = segment r := by
  have h₁ : (x:ℝ) ≤ exp (a/16) := by
    have he := log_bound hx (by decide : 0 < 16) hl
    exact (log_le_iff_le_exp (by positivity : 0 < (x:ℝ))).mp (by simpa only [Nat.cast_ofNat] using he)
  have h₂ : exp (a/16) < (x:ℝ)+1 := by
    by_contra! h
    have hp' := pow_le_pow_left₀ (by positivity) h 16
    rw [← exp_nat_mul,show (↑(16:ℕ):ℝ)*(a/16) = a by push_cast; ring,
      ← mul_one (a:ℝ),exp_nat_mul] at hp'
    have he := hp'.trans (pow_le_pow_left₀ (exp_pos _).le
      (show exp 1 ≤ 2719/1000 by linarith only [Real.exp_one_lt_d9.le]) a)
    rw [div_pow,le_div_iff₀ (by positivity),mul_comm] at he
    exact hu.not_ge (by exact_mod_cast he)
  apply List.Perm.eq_of_pairwise' (P_seven_sorted _) hs
  apply (List.perm_ext_iff_of_nodup (P_seven_nodup _) (hs.imp fun h => ne_of_gt h)).mpr
  intro p
  have h₃ : 4 ≤ (a:ℝ)/16 := by
    have : (64:ℝ) ≤ a := by exact_mod_cast ha
    linarith
  rw [mem_P_low h₃]
  constructor
  · intro h
    exact hq ⟨p,by exact_mod_cast h.2.2.trans_lt h₂⟩ h.1 h.2.1
  · intro h
    have ht := hp p h
    exact ⟨ht.1,ht.2.1,(Nat.cast_le.mpr ht.2.2).trans h₁⟩

set_option maxRecDepth 32768 in
theorem segment15 : P (65/16) ++ seven = segment 15 := by
  exact exact_segment (r:=15) (a:=65) (x:=58) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
theorem segment20 : P (69/16) ++ seven = segment 20 := by
  exact exact_segment (r:=20) (a:=69) (x:=74) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
theorem segment29 : segment 29 = opening := rfl
end SpectralChen.Resolvent.Finite.Lower

end
end

/- SpectralChen.Prime.GlobalLowerTransfer -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Lower
open SpectralChen.Lanes
open SpectralChen.Intervals.Rows.Ordered.Grid (extra)
open SignedReflection.Reciprocal.Clock (P)
open SignedReflection.Targets
open Real

def accept (z : OpeningGroup) (ref mark : Bool) (k m r : ℕ) :=
  validStream z.n (Lower.capInt ref) m z.K (initial z ref mark k) (lengthTo z.K r)

def terminal (z : OpeningGroup) (ref mark : Bool) (k m r : ℕ) :=
  finish z.n (Lower.capInt ref) m z.K (initial z ref mark k) r

def ceiling (ref : Bool) : ℝ := if ref then 1.01 else 1.0005

def result (z : OpeningGroup) (ref mark : Bool) (k m r : ℕ) :=
  view z.n (ceiling ref) (terminal z ref mark k m r)

variable {z : OpeningGroup} {ref mark : Bool} {r R m k q : ℕ} {Z t s : ℝ} {D : Sample}

theorem initial_bound (hi : certificate z q = true) (hZ : 4.875 ≤ Z)
    (he : Z = (r:ℝ)/z.K) : firstBin z.K ≤ r := by
  have h := (Lower.tables hi).pos
  have hk : (0:ℝ) < z.K := by positivity
  have hz : (153:ℝ)/32 ≤ (r:ℝ)/z.K := by linarith
  rw [div_le_div_iff₀ (by norm_num) hk] at hz
  have hh : z.K*153 ≤ r*32 := by rw [Nat.mul_comm z.K]; exact_mod_cast hz
  unfold firstBin
  exact (Nat.div_le_div_right (c:=32) hh).trans (by rw [Nat.mul_div_cancel _ (by decide : 0<32)])

theorem transfer (G : GRH) (hvalid : valid z = true) (hi : certificate z q = true)
    (hh₀ : verified z ref mark k = true) (hh : z.K ∣ 32) (hZ : 4.875 ≤ Z) (he : Z = (r:ℝ)/z.K)
    (ht : t ≤ z.H/2) (hv : accept z ref mark k m R = true) (hle : r ≤ R)
    (hp : pays (extra z.K r) = true) (hs : 0 < s)
    (h0 : Covers D s t (1/z.K) (outerList Z) opening (view z.n (ceiling ref) (initial z ref mark k)))
    (hc : Cap D s (ceiling ref) (P Z ++ seven)) :
    Covers D s t (1/z.K) [] (P Z ++ seven) (result z ref mark k m r) := by
  have hT := Lower.tables hi
  have hK := hT.pos
  have hR := initial_bound hi hZ he
  have hmax := Lower.covers_range z hvalid hT
  have hce : Lower.capInt ref < lim := by cases ref <;> decide
  have hL : 0 ≤ ceiling ref := by cases ref <;> norm_num [ceiling]
  have hl : lengthTo z.K r ≤ lengthTo z.K R := by unfold lengthTo; omega
  have hguard := finish_guard hce hL (Lower.cap_le ref) hmax hR hv hl hp
  have hodd : ∀ p ∈ P Z ++ seven, 3 ≤ p := fun _ h =>
    ((Intervals.Rows.Ordered.Grid.mem_P_base hZ).mp h).2.1
  have h' := Covers.guarded (J:=[]) (B:=outerList Z) h0 hs (Lanes.split_base hZ)
    hodd hc (view_valid _ hL _) (Lower.antitone hh₀ hL)
    (fun p _ => shift_time hK p) (shift_sorted_base hZ _) hguard
    (transport_mass_base G hh hK hZ he hR) (by positivity) ht
  rw [← Lanes.split_base hZ] at h'
  exact h'

end SpectralChen.Resolvent.Finite.Lower
end
end
