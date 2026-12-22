import Conjectures.Goldbach.ZwsAllSpectral.Reflect09

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Finset Real ChenLoghat SignedReflection.Reciprocal.Micro
open scoped Classical
variable (c : Cell) {N t : ℕ} {F : ℕ → ℝ}
def hTripleWeight (N : ℕ) (z y : ℝ) :=
  ∑ t ∈ rows .first N z, ChenLoghat.weight N t * triples y (N-t) / 2
def hDensity (N : ℕ) (i : Triple) : ℝ := c.b / 4 * Joint.kernel ((prod i:ℝ)/N)
def hL (N : ℕ) (F : ℕ → ℝ) : ℝ := ∑ i ∈ c.sample N, c.hDensity N i * F (prod i)
theorem hL_eq (N : ℕ) (F : ℕ → ℝ) :
    c.hL N F = c.b / 4 * ∑ q ∈ c.short N, ∑ r ∈ c.long, ∑ s ∈ c.long,
      Joint.kernel (arg N q r s) * F (q*r*s) := by
  simp only [hL,sample,sum_product,hDensity,prod,arg,mul_sum,mul_assoc]
theorem hDensity_nonneg (N : ℕ) (i : Triple) : 0 ≤ c.hDensity N i :=
  mul_nonneg (by have := c.bpos; positivity) (Joint.kernel_nn _)
def hMass (N u : ℕ) := ∑ i ∈ c.fiber N u, c.hDensity N i
theorem hMass_nonneg (N u : ℕ) : 0 ≤ c.hMass N u :=
  sum_nonneg fun i _ => c.hDensity_nonneg N i
theorem hCovered_mass (hn : 0 < N) (hu : c.b ≤ 22) (hl : log N ≤ c.b) (ht : t ∈ rows .first N c.z)
    {I : Finset Triple} (hi : ∀ i ∈ I, c.Covers N t i) :
    I.card * (ChenLoghat.weight N t / 4) ≤ c.hMass N (N-t) := by
  obtain ⟨ht',hp,_⟩ := mem_rows.mp ht
  have hs : I ⊆ c.fiber N (N-t) := fun i h =>
    mem_filter.mpr ⟨(hi i h).1,(hi i h).2.1⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
    (f := c.hDensity N) (fun i _ _ => c.hDensity_nonneg _ _))
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i h => ?_
  have he := (hi i h).2.1
  rw [hDensity,he,Joint.kernel]
  have hn' : 0 < (N:ℝ) := by positivity
  have ht'₁ : 0 < (t:ℝ) := by exact_mod_cast hp.pos
  have hw : 1 - (↑(N-t:ℕ):ℝ)/N = t/(N:ℝ) := by
    rw [Nat.cast_sub ht'.le,sub_div,div_self hn'.ne']
    ring
  rw [hw,ChenLoghat.weight]
  have ht₁ := log_le_sub_one_of_pos (show 0 < t/(N:ℝ) by positivity)
  rw [log_div ht'₁.ne' hn'.ne'] at ht₁
  have ht₂ : log t ≤ c.b * (1-((↑(N-t:ℕ):ℝ)/N)/22) := by
    nlinarith only [hl,hw,ht₁,mul_nonneg (sub_nonneg.mpr hu)
      (show 0 ≤ (↑(N-t:ℕ):ℝ)/N by positivity)]
  linarith only [mul_le_mul_of_nonneg_right ht₂ (shape_nonneg ((t:ℝ)/N))]
def hCharge (N t : ℕ) : ℝ := ChenLoghat.weight N t * triples c.y (N-t) / 2
theorem hCharge_le (hn : 0 < N) (hu : c.b ≤ 22) (hl : log N ≤ c.b) (ht : t ∈ rows .first N c.z) :
    c.hCharge N t ≤ c.hMass N (N-t) := by
  unfold hCharge
  rw [triples_eq]
  by_cases h : NoMedium (N-t) c.y
  · obtain ⟨I,he,hi⟩ := c.six_orders hl ht h
    have hm := c.hCovered_mass hn hu hl ht hi
    rw [he] at hm
    simp only [ite_eq_left h,ite_eq_right (c.exclusive h),add_zero]
    norm_num at hm ⊢
    linarith [ChenLoghat.weight_nonneg N t]
  rw [ite_eq_right h,zero_add]
  by_cases h1 : OneMedium (N-t) c.y
  · obtain ⟨I,he,hi⟩ := c.two_orders hl ht h1
    have hm := c.hCovered_mass hn hu hl ht hi
    rw [he] at hm
    rw [ite_eq_left h1]
    norm_num at hm ⊢
    linarith
  simpa [h1] using c.hMass_nonneg N (N-t)
theorem hSum_mass (hF : ∀ u, 0 ≤ F u) (N : ℕ) :
    (∑ t ∈ rows .first N c.z, c.hMass N (N-t) * F (N-t)) ≤ c.hL N F := by
  let R := rows .first N c.z
  let U := R.image (fun t => N-t)
  have he : (∑ u ∈ U, c.hMass N u * F u) =
      ∑ t ∈ R, c.hMass N (N-t) * F (N-t) := by
    refine sum_image ?_
    intro a ha b hb he
    have ha' := (mem_rows.mp ha).1
    have hb' := (mem_rows.mp hb).1
    dsimp at he
    omega
  rw [← he]
  let A := (c.sample N).filter fun i => prod i ∈ U
  have ha : ∀ i ∈ A, prod i ∈ U := fun _ hi => (mem_filter.mp hi).2
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show A ⊆ c.sample N from filter_subset _ _)
    (f := fun i => c.hDensity N i * F (prod i))
    (fun i _ _ => mul_nonneg (c.hDensity_nonneg N i) (hF _)))
  rw [← sum_fiberwise_of_maps_to ha]
  refine sum_le_sum fun u hu => ?_
  have hf : A.filter (fun i => prod i = u) = c.fiber N u := by
    ext i
    simp only [A,fiber,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ hu⟩,h.2⟩⟩
  rw [hf,hMass,sum_mul]
  exact le_of_eq (sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2])
theorem hTest (hn : 28 ≤ N) (hu : c.b ≤ 22) (hl : log N ≤ c.b) :
    hTripleWeight N c.z c.y ≤ c.hL N (test N) := by
  have hF : ∀ u, 0 ≤ test N u := fun u => by unfold test; split <;> norm_num
  refine le_trans ?_ (c.hSum_mass hF N)
  apply sum_le_sum
  intro t h
  by_cases hs : ChenLoghat.weight N t = 0
  · rw [hs,zero_mul,zero_div]
    exact mul_nonneg (c.hMass_nonneg _ _) (hF _)
  rcases Nat.eq_zero_or_pos (triples c.y (N-t)) with he|hp
  · rw [he,Nat.cast_zero,mul_zero,zero_div]
    exact mul_nonneg (c.hMass_nonneg _ _) (hF _)
  have ht : (7:ℝ) < t := by
    exact_mod_cast (show 7 < t by have := (ChenLoghat.weight_support hs).1; omega)
  rw [target c N t h ht hp,mul_one]
  exact c.hCharge_le (by omega) hu hl h
end SpectralChen.Intervals.Rows.Ordered.Cell
end
end
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Finset Real ChenLoghat SignedReflection.Reciprocal.Micro
open scoped Classical
variable (c : Cell) {N t : ℕ} {F : ℕ → ℝ}
variable {C : ℕ}
def qDensity (C : ℕ) (N : ℕ) (i : Triple) : ℝ := c.b / 4 * Joint.Sharp.kernel C ((prod i:ℝ)/N)
def qL (C : ℕ) (N : ℕ) (F : ℕ → ℝ) : ℝ := ∑ i ∈ c.sample N, c.qDensity C N i * F (prod i)
theorem qL_eq (N : ℕ) (F : ℕ → ℝ) :
    c.qL C N F = c.b / 4 * ∑ q ∈ c.short N, ∑ r ∈ c.long, ∑ s ∈ c.long,
      Joint.Sharp.kernel C (arg N q r s) * F (q*r*s) := by
  simp only [qL,sample,sum_product,qDensity,prod,arg,mul_sum,mul_assoc]
theorem qDensity_nonneg (hC : 22 ≤ C) (N : ℕ) (i : Triple) : 0 ≤ c.qDensity C N i :=
  mul_nonneg (by have := c.bpos; positivity) (Joint.Sharp.kernel_nn hC _)
def qMass (C : ℕ) (N u : ℕ) := ∑ i ∈ c.fiber N u, c.qDensity C N i
theorem qMass_nonneg (hC : 22 ≤ C) (N u : ℕ) : 0 ≤ c.qMass C N u :=
  sum_nonneg fun i _ => c.qDensity_nonneg hC N i
theorem qCovered_mass (hC : 22 ≤ C) (hn : 0 < N) (hu : c.b ≤ C) (hl : log N ≤ c.b) (ht : t ∈ rows .first N c.z)
    {I : Finset Triple} (hi : ∀ i ∈ I, c.Covers N t i) :
    I.card * (ChenLoghat.weight N t / 4) ≤ c.qMass C N (N-t) := by
  obtain ⟨ht',hp,_⟩ := mem_rows.mp ht
  have hs : I ⊆ c.fiber N (N-t) := fun i h =>
    mem_filter.mpr ⟨(hi i h).1,(hi i h).2.1⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
    (f := c.qDensity C N) (fun i _ _ => c.qDensity_nonneg hC _ _))
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i h => ?_
  have he := (hi i h).2.1
  rw [qDensity,he,Joint.Sharp.kernel]
  have hn' : 0 < (N:ℝ) := by positivity
  have ht'₁ : 0 < (t:ℝ) := by exact_mod_cast hp.pos
  have hw : 1 - (↑(N-t:ℕ):ℝ)/N = t/(N:ℝ) := by
    rw [Nat.cast_sub ht'.le,sub_div,div_self hn'.ne']
    ring
  rw [hw,ChenLoghat.weight]
  have ht₁ := log_four (show (0:ℝ) ≤ (↑(N-t:ℕ):ℝ)/N by positivity)
    (show (↑(N-t:ℕ):ℝ)/N < 1 by
      have : 0 < t/(N:ℝ) := by positivity
      linarith)
  rw [hw,log_div ht'₁.ne' hn'.ne'] at ht₁
  have hcorr : 0 ≤ correction ((↑(N-t:ℕ):ℝ)/N) := by unfold correction; positivity
  have hCp : 0 < C := by omega
  have ht₂ : log t ≤ c.b * (1-correction ((↑(N-t:ℕ):ℝ)/N)/C) := by
    rw [mul_sub,mul_one,←mul_div_assoc]
    have hb : c.b * correction ((↑(N-t:ℕ):ℝ)/N)/C ≤ correction ((↑(N-t:ℕ):ℝ)/N) :=
      (div_le_iff₀ (by positivity : (0:ℝ)<C)).mpr ((mul_le_mul_of_nonneg_right hu hcorr).trans_eq (mul_comm _ _))
    linarith only [hl,ht₁,hb]
  linarith only [mul_le_mul_of_nonneg_right ht₂ (shape_nonneg ((t:ℝ)/N))]
theorem qCharge_le (hC : 22 ≤ C) (hn : 0 < N) (hu : c.b ≤ C) (hl : log N ≤ c.b) (ht : t ∈ rows .first N c.z) :
    c.hCharge N t ≤ c.qMass C N (N-t) := by
  unfold hCharge
  rw [triples_eq]
  by_cases h : NoMedium (N-t) c.y
  · obtain ⟨I,he,hi⟩ := c.six_orders hl ht h
    have hm := c.qCovered_mass hC hn hu hl ht hi
    rw [he] at hm
    simp only [ite_eq_left h,ite_eq_right (c.exclusive h),add_zero]
    norm_num at hm ⊢
    linarith [ChenLoghat.weight_nonneg N t]
  rw [ite_eq_right h,zero_add]
  by_cases h1 : OneMedium (N-t) c.y
  · obtain ⟨I,he,hi⟩ := c.two_orders hl ht h1
    have hm := c.qCovered_mass hC hn hu hl ht hi
    rw [he] at hm
    rw [ite_eq_left h1]
    norm_num at hm ⊢
    linarith
  simpa [h1] using c.qMass_nonneg hC N (N-t)
theorem qSum_mass (hC : 22 ≤ C) (hF : ∀ u, 0 ≤ F u) (N : ℕ) :
    (∑ t ∈ rows .first N c.z, c.qMass C N (N-t) * F (N-t)) ≤ c.qL C N F := by
  let R := rows .first N c.z
  let U := R.image (fun t => N-t)
  have he : (∑ u ∈ U, c.qMass C N u * F u) =
      ∑ t ∈ R, c.qMass C N (N-t) * F (N-t) := by
    refine sum_image ?_
    intro a ha b hb he
    have ha' := (mem_rows.mp ha).1
    have hb' := (mem_rows.mp hb).1
    dsimp at he
    omega
  rw [← he]
  let A := (c.sample N).filter fun i => prod i ∈ U
  have ha : ∀ i ∈ A, prod i ∈ U := fun _ hi => (mem_filter.mp hi).2
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show A ⊆ c.sample N from filter_subset _ _)
    (f := fun i => c.qDensity C N i * F (prod i))
    (fun i _ _ => mul_nonneg (c.qDensity_nonneg hC N i) (hF _)))
  rw [← sum_fiberwise_of_maps_to ha]
  refine sum_le_sum fun u hu => ?_
  have hf : A.filter (fun i => prod i = u) = c.fiber N u := by
    ext i
    simp only [A,fiber,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ hu⟩,h.2⟩⟩
  rw [hf,qMass,sum_mul]
  exact le_of_eq (sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2])
theorem qTest (hC : 22 ≤ C) (hn : 28 ≤ N) (hu : c.b ≤ C) (hl : log N ≤ c.b) :
    hTripleWeight N c.z c.y ≤ c.qL C N (test N) := by
  have hF : ∀ u, 0 ≤ test N u := fun u => by unfold test; split <;> norm_num
  refine le_trans ?_ (c.qSum_mass hC hF N)
  apply sum_le_sum
  intro t h
  by_cases hs : ChenLoghat.weight N t = 0
  · rw [hs,zero_mul,zero_div]
    exact mul_nonneg (c.qMass_nonneg hC _ _) (hF _)
  rcases Nat.eq_zero_or_pos (triples c.y (N-t)) with he|hp
  · rw [he,Nat.cast_zero,mul_zero,zero_div]
    exact mul_nonneg (c.qMass_nonneg hC _ _) (hF _)
  have ht : (7:ℝ) < t := by
    exact_mod_cast (show 7 < t by have := (ChenLoghat.weight_support hs).1; omega)
  rw [target c N t h ht hp,mul_one]
  exact c.qCharge_le hC (by omega) hu hl h
end SpectralChen.Intervals.Rows.Ordered.Cell
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Eleven
open Finset Real SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
variable {N a q r p : ℕ}
def loss (N : ℕ) : ℝ := if 11 ∣ N then 9/10 else 1
theorem loss_pos (N : ℕ) : 0 < loss N := by unfold loss; split <;> norm_num
def pass11 (N a : ℕ) := pass N a && decide (N % 11 ≠ a % 11)
def test11 (N a : ℕ) : ℝ := if pass11 N a then 1 else 0
lemma prime11 (hp : p.Prime) (hb : 160 ≤ bin p) : 11 < p := by
  by_contra! hn
  have hh := (bin_log hp).1
  have h₁ := log_le_log (by exact_mod_cast hp.pos : 0 < (p:ℝ))
    (by exact_mod_cast hn : (p:ℝ) ≤ 11)
  have h₂ : log 11 ≤ 2.5 := by
    apply (log_le_iff_le_exp (by norm_num)).mpr
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 2.5) 7)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  linarith [show (160:ℝ) ≤ bin p by exact_mod_cast hb]
lemma one_missing : ∀ v a : Fin 11, v.val ≠ 0 → a.val ≠ 0 →
    ∃ u : Fin 10, v.val = (a.val * (u.val+1))  %  11 := by decide +kernel
lemma nine_present : ∀ a : Fin 11, 9 ≤ vec 1
    (fun u => if a.val ≠ u+1 then 1 else 0) 10 := by decide +kernel
set_option maxHeartbeats 1800000 in
lemma loss_bound (ha : ¬11 ∣ a)
    (s : Finset ℕ) (hs : ∀ p ∈ s, N % 11 ≠ (a*p) % 11)
    (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) {U : ℝ}
    (hu : ∀ u < 10, ∑ p ∈ s.filter (fun p => p % 11 ≠ u+1), f p ≤ U) :
    loss N * (∑ p ∈ s, f p) ≤ U := by
  by_cases h : 11 ∣ N
  · have hh := sum_le_sum (s:=range 10) (fun u hu' => hu u (mem_range.mp hu'))
    simp only [sum_filter,sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat] at hh
    rw [sum_comm] at hh
    have he : 9 * (∑ p ∈ s, f p) ≤ 10*U := by
      refine le_trans ?_ hh
      rw [mul_sum]
      refine sum_le_sum fun p _ => ?_
      have ht := nine_present ⟨p % 11,Nat.mod_lt _ (by decide)⟩
      rw [vec_one] at ht
      have hh' := (Nat.cast_le (α:=ℝ)).mpr ht
      simp only [Nat.cast_ofNat,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] at hh'
      have hh'' := mul_le_mul_of_nonneg_right hh' (hf p)
      simpa only [sum_mul,ite_mul,one_mul,zero_mul] using hh''
    rw [loss,ite_eq_left h]
    linarith only [he]
  obtain ⟨u,he⟩ := one_missing ⟨N % 11,Nat.mod_lt _ (by decide)⟩
    ⟨a % 11,Nat.mod_lt _ (by decide)⟩ (fun h' => h (Nat.dvd_of_mod_eq_zero h'))
    (fun h' => ha (Nat.dvd_of_mod_eq_zero h'))
  have ht : s.filter (fun p => p % 11 ≠ u.val+1) = s := by
    refine filter_true_of_mem fun p hp he' => hs p hp ?_
    rw [Nat.mul_mod a p,he']
    exact he
  rw [loss,ite_eq_right h,one_mul,←ht]
  exact hu _ u.isLt
theorem target11 (c : Cell) (N : ℕ) : c.Target N 11 (test11 N) := by
  intro p hp h hpos
  have hn := (mem_rows.mp hp).1
  have h₁ : 11 < p := by exact_mod_cast h
  have ht : pass N (N-p) = true := by
    have he := target c N p hp (by linarith : (7:ℝ) < p) hpos
    by_contra hf
    simp [test,hf] at he
  have hv : N % 11 ≠ (N-p) % 11 := by
    intro he
    have hd := (Nat.modEq_iff_dvd' (Nat.sub_le N p)).mp (show N-p ≡ N [MOD 11] from he.symm)
    rw [Nat.sub_sub_self hn.le] at hd
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) (mem_rows.mp hp).2.1).mp hd
    omega
  simp [test11,pass11,ht,hv]
theorem elevenTest (c : Cell) {C : ℕ} (hC : 22 ≤ C) (hn : 44 ≤ N) (hu : c.b ≤ C) (hl : log N ≤ c.b) :
    Cell.hTripleWeight N c.z c.y ≤ c.qL C N (test11 N) := by
  have hF : ∀ u, 0 ≤ test11 N u := fun u => by unfold test11; split <;> norm_num
  refine le_trans ?_ (c.qSum_mass hC hF N)
  apply sum_le_sum
  intro t h
  by_cases hs : ChenLoghat.weight N t = 0
  · rw [hs,zero_mul,zero_div]
    exact mul_nonneg (c.qMass_nonneg hC _ _) (hF _)
  rcases Nat.eq_zero_or_pos (triples c.y (N-t)) with he|hp
  · rw [he,Nat.cast_zero,mul_zero,zero_div]
    exact mul_nonneg (c.qMass_nonneg hC _ _) (hF _)
  have ht : (11:ℝ) < t := by
    exact_mod_cast (show 11 < t by have := (ChenLoghat.weight_support hs).1; omega)
  rw [target11 c N t h ht hp,mul_one]
  exact c.qCharge_le hC (by omega) hu hl h
end SignedReflection.Reciprocal.Micro.Joint.Eleven
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Eleven
open Real Finset SpectralChen.Intervals.Rows.Ordered
variable {z d j w v n H N q r s C : ℕ} {c : Cell}
structure Frame (c : Cell) (z d C n w v H : ℕ) : Prop where
  zlow : 160 ≤ z
  short_spec : ∀ {N q : ℕ}, q ∈ c.short N → q.Prime ∧ z ≤ bin q ∧ bin q < d-2*460
  long_spec : ∀ {r : ℕ}, r ∈ c.long → r.Prime ∧ 460 ≤ bin r ∧ bin r < 834
  qhi : d ≤ 2*460+834
  sieve : Sieve w n H
  lim : d-z-2*460+1 ≤ n
  checked : Sharp.Verified C w v
variable (h : Frame c z d C n w v H)
include h
set_option maxHeartbeats 1800000 in
theorem Frame.pair (hh : Within N d) (hq : q ∈ c.short N) (hr : r ∈ c.long) :
    loss N * (∑ s ∈ c.long, Sharp.kernel C (arg N q r s) * test11 N (q*r*s)) ≤
      (N:ℝ)/q*((Cmp.unit:ℝ)/E^2) *
        (1/(r:ℝ) * Cmp.lane (curve w (turn (turn N q) (cls r)))
          (d-bin q-2*460-(bin r-460))) := by
  obtain ⟨hq,hz,-⟩ := h.short_spec hq
  obtain ⟨hr,hy,-⟩ := h.long_spec hr
  have ht := (turn_spec N q r hq (prime_seven hq (by have := h.zlow; omega))
    hr (prime_seven hr (by omega))).2
  obtain ⟨e,he,he'⟩ := shift hh hq hr
  let k := d-bin q-2*460-(bin r-460)
  let t := turn N (q*r)
  let A := c.long.filter (fun s => pass11 N (q*r*s))
  have ha (s : ℕ) (hs : s ∈ A) : s.Prime ∧ 460 ≤ bin s ∧ bin s < 834 ∧ pass t (cls s) := by
    obtain ⟨hs,hs'⟩ := mem_filter.mp hs
    obtain ⟨hp,hb,hb'⟩ := h.long_spec hs
    simp only [pass11,Bool.and_eq_true] at hs'
    exact ⟨hp,hb,hb',ht s hs'.1⟩
  have hk : k < 512 := by have := h.sieve.len; have := h.lim; unfold k; omega
  have hmod : ¬11 ∣ q*r := by
    rw [(by decide : Nat.Prime 11).dvd_mul,not_or]
    refine ⟨fun hq' => ?_,fun hr' => ?_⟩
    · have hle := prime11 hq (h.zlow.trans hz)
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) hq).mp hq'
      omega
    have hle := prime11 hr (by omega)
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) hr).mp hr'
    omega
  have hm : loss N * (∑ s ∈ A, 1/(s:ℝ) * (W w (k-e-(bin s-460)):ℝ)) ≤
      (Cmp.unit:ℝ) / E * Cmp.lane (curve w t) k := by
    refine loss_bound hmod A (fun _ hs => ?_) _ (by intro; positivity) ?_
    · have he' := (mem_filter.mp hs).2
      simp only [pass11,Bool.and_eq_true,decide_eq_true_eq] at he'
      exact he'.2
    intro u hu
    refine h.sieve.inner hu (turn_lt N (q*r)) hk he _ ?_
    intro s hs
    obtain ⟨hs,hv⟩ := mem_filter.mp hs
    obtain ⟨hp,hb,hb',hm⟩ := ha s hs
    exact ⟨hp,hb,hb',hm,hv⟩
  rw [← turn_mul]
  have hp : ∀ s, Sharp.kernel C (arg N q r s) * test11 N (q*r*s) =
      if pass11 N (q*r*s) then Sharp.kernel C (arg N q r s) else 0 := by
    intro s
    simp only [test11,mul_ite,mul_one,mul_zero]
  simp_rw [hp]
  rw [← sum_filter]
  have hn := hh.pos
  have hq' := hq.pos
  have hr' := hr.pos
  have hE := E_pos
  have hm' := mul_le_mul_of_nonneg_left hm
    (show (0:ℝ) ≤ (N:ℝ)/q/r/E by positivity)
  refine le_trans ?_ (hm'.trans_eq (by unfold k; ring))
  rw [mul_left_comm _ (loss N)]
  apply mul_le_mul_of_nonneg_left _ (loss_pos _).le
  rw [mul_sum]
  refine sum_le_sum fun s hs => ?_
  obtain ⟨hs,hb,-⟩ := ha s hs
  have hh := h.checked.win (by unfold arg; have := hs.pos; positivity)
    (he' s hs).1 (he' s hs).2
  rw [show d-(bin q+bin r+bin s+e) = k-e-(bin s-460) by unfold k; omega] at hh
  have hs' := hs.pos
  rw [arg,Nat.cast_mul,Nat.cast_mul] at hh
  field_simp at hh ⊢
  rw [arg,Nat.cast_mul,Nat.cast_mul]
  linarith only [hh]
set_option maxHeartbeats 1800000 in
theorem Frame.short (hh : Within N d) (hq : q ∈ c.short N) :
    loss N * (∑ r ∈ c.long, ∑ s ∈ c.long, Sharp.kernel C (arg N q r s) * test11 N (q*r*s)) ≤
      ((N:ℝ) * ((Cmp.unit:ℝ)/E^4) * ((score N:ℝ)/15)) *
        ((E:ℝ)/q * atN R H (d-z-2*460-(bin q-z))) := by
  obtain ⟨hp,hz,-⟩ := h.short_spec hq
  have he : d-z-2*460-(bin q-z) = d-bin q-2*460 := by omega
  have hk : d-bin q-2*460 < n := by have := h.lim; omega
  have hm := h.sieve.outer (turn_lt N q) hk c.long (fun _ hr => h.long_spec hr)
  rw [turn_score N hp (prime_seven hp (by have := h.zlow; omega))] at hm
  rw [mul_sum]
  refine le_trans (sum_le_sum fun _ hr => h.pair hh hq hr) ?_
  rw [←mul_sum,he]
  have hE := E_pos
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq ?_
  have := hp.pos
  field_simp
set_option maxHeartbeats 1800000 in
theorem Frame.net (hh : Within N d) :
    loss N * (∑ q ∈ c.short N, ∑ r ∈ c.long, ∑ s ∈ c.long, Sharp.kernel C (arg N q r s) * test11 N (q*r*s)) ≤
      ((N:ℝ) * ((Cmp.unit:ℝ)/E^4) * ((score N:ℝ)/15)) * Sharp.total z (d-z-2*460+1) H := by
  have hz := h.zlow
  have hhi := h.qhi
  have hs : Above (c.short N) z := fun q hq => ⟨(h.short_spec hq).1,(h.short_spec hq).2.1⟩
  have ht : ∀ q ∈ c.short N, bin q-z < d-z-2*460+1-1 := by
    intro q hq
    obtain ⟨_,hp,hu⟩ := h.short_spec hq
    omega
  have ham := mass_fiber hs ht 1 (fun i => (atN R H (d-z-2*460-i):ℝ))
  simp only [feeAt,ite_self,Nat.cast_one,mul_one,one_mul] at ham
  rw [mul_sum]
  refine le_trans (sum_le_sum fun _ hq => h.short hh hq) ?_
  rw [←mul_sum,ham,Sharp.total,vec_one,Nat.cast_sum]
  have he := E_pos
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (by positivity)
  rw [Nat.cast_mul,Nat.add_sub_cancel]
  exact mul_le_mul_of_nonneg_right
    (mass_bound (by omega) (by have := mem_range.mp hi; omega) hs) (by positivity)
end SignedReflection.Reciprocal.Micro.Joint.Eleven
end
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Eleven
def fee : ℕ := 0x8b82fe01562818022c8115030f259603feb57204fbd925060742650721acb2084bddee0986a71c0ad2e5070c3181000da371c80f29bc7210c575421277c0d71441d53b1624fb1d18228f321a3c038f1c72e13a1ec8c9fb213f79fe23d8ca152696b1a5297b49422c88cd362fc1a04f33284f1e36bf93663a8a57d53e8bbc4442c71a3347400a264bfa68f850fa5e54564463a55bdd4b9461ca4b0b681102a26eb7895275c478f57d3efb86852edace8d9c91be9691602ca0176129aa39a50cb5044e3bc084b344ccc9855ed9e2fd1ae399edd5e36b6cb6e21d4a93dee7da88db1dd751d6af3193d189d25dcb994957c4c66abfbcf6da08b40c7b7aa9e4c7e79e57f8fa913804ea824f5b18715f4e5b5e1e15d648343ef62f39634312afddec00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def coeff : ℕ := 0x39e1a2008b69d800dead8a0133b8a4018a978301e356f6023e0445029aad3702f96015035a2bb903bd1f8e04224b960489c07904f38f8c055fcad305ce8514063fd1dc06b3c58c072a756707a3f79a0820634b089fd0af0922590d09a816de0a3125d10abda2ea0b4dac940be162b40c78e6c90d145c050db3e7680e57afe50effde7d0fac9e73105e1d6811148b9111d01bea1291046213577e281423c5e314f61bfb15cec4f416ae09bd1794381c1881a31c1976a3881a7398751b78e7e71c86ff751d9e551a1ebf68101feac1cd20c8558020c85580205b420b1f1994f91dcbc27a1c710c041b08a16b19919ead180b09551673cd7714caba11130e7ce2113d9d580f5676930d5730330b3db57e0907aac306b26008043ac09c019d3e6d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def J460 : ℕ := 0x95c13ec832adede000000095840fe68b7fe5a0000000954641173cad91c000000095081be4799eb2a000000094cb1961c25e0060000000948dc8127c77da4000000094501dccb463046000000094124d45c2c0b47000000093d43b6d6a09dab00000009395ca8bf43c15d00000009356ca32fe3eef30000000931817006c0ef43000000092da32156fcc0a50000000929c14e6869ea2a0000000925da5d0d86509f0000000921ebdf165fe809000000091def689144c2bf0000000919ee57bb7c1bc60000000915eaddb2d884d10000000911e1890f8a9987000000090dd5eddbd6a7ff0000000909bfb6747740bd0000000905a07ee8b5ae0900000009017e1c4ecf79b800000008fd5a01ceb01bcc00000008f9343c9ec77bc100000008f50c5b0e4a81ed00000008f0d8522fdd95df00000008ec9f506fc41fcc00000008e861fd955c5dd700000008e41c54fde7d3e200000008dfdbffac1bd1f400000008db9465468bb62400000008d7430c9b3a829f00000008d2ea524880ad7300000008ce9b29b63cba1700000008ca4b8cf4315c1800000008c5fa46fa07b68600000008c1a83e903c596c00000008bd49cd53fd611800000008b8e94a4e88526100000008b48c95b9207ff300000008b030466ffc85b000000008abcf80c3f27c0100000008a767c3cfabf06b00000008a300b9fa2bb10f000000089e9c69a53ec7a1000000089a32edf2f0a4800000000895bd0f2354207d00000008913ea7b5607706000000088cc2875f7117a300000008884278842d7c1d0000000883bd1c7d5f0b5b000000087f32d4971c4524000000087aa95f14cce05a000000087626472a1e80fe00000008719169b291d97c000000086ceb0f0a44bd1500000008683b965d3b8f3100000008638e8931ad2abe000000085eeeb8194f8827000000085a47e86722f3c30000000855a20a487293e60000000850eee1b7892cba000000084c33cbf6e4caf800000008476ec2c44a97030000000842a55df75bd2c8000000083dd3e38482b0600000000838fed38a08fdff00000008342d6822d2c782000000082f55ec58762f0e000000082a81ed72b0b7de0000000825a7b5521ee1990000000820c912862e3977000000081be5d3f2033ac80000000816fedfa3bd472c00000008121a8de928c753000000080d3741aafe14a9000000080855826d0388c700000008036cce7863826000000007fe85a11d795d0c00000007f99528621125ae00000007f49df5c09beb7700000007efa0fe379b890900000007eaa2280092d25600000007e59c96f8493a9100000007e092095898d27400000007db7cf75b0f9b4900000007d661be42a091d900000007d13214f59bbeb500000007cc1aaf7ae142c700000007c71341c8dc363d00000007c2095c48d39db000000007bcf5b823cc27fa00000007b7e1a69b0e226900000007b2c0f58c20b2b100000007ada3384111071700000007a882bb5e53364c00000007a35fe15618a76f000000079e3a542eb0810600000007991578c10b924b0000000793ef68a159f5fe000000078ed8fe45d683060000000789b634a1fab50b00000007849671e78a69c1000000077f7f19df2e3e1e000000077a610ceab8ee5d0000000775372b7cc5bad400000007701446f5d2cccc000000076afbc8641c30b50000000765e9ceb7096e450000000760e257d40f8604000000075bd211f894af230000000756c23850cdb7fd0000000751b67b85ad8541000000074ca15a3424815f0000000747a0202160354d0000000742a64893162c70000000073dba09e039d96d0000000738d8b2b84d93d50000000733e95916dedd21000000072ef4a6e168a4840000000729fef3761f270c0000000725014fbbb26df4000000071ff60d7a53f065000000071adfca794d20200000000715bd26d8aed17a00000007109964f258de3b000000070b7274ef30c434000000070664830836b1ce00000007015e43885aef9100000006fc57343fdfd8ec00000006f74435e14ea91400000006f225013bd556fc00000006ecf873d78abef300000006e7bcae829d7bef00000006e27f66b5995e2c00000006dd37d53c98df0000000006d7e8e9c2e6a01c00000006d289cc253e58db00000006cd1b9ff1cded0d00000006c7aa64fe9e62a700000006c24af1a28ef05800000006bce3ff4aba70ae00000006b77374682f8bb900000006b1f9e58090fdaa00000006ac77a641aa7f3900000006a6fb01c93125de00000006a1802058c14550000000069bfed01797c960000000069674ae01bf098c0000000690ddfa39d6da3d000000068b54a6b82c9db70000000685d3f5a91261d600000006804c76b6d279f0000000067abd0d5bf7adda00000006750e51aab319f9000000066f67aa2ded7e8f0000000669ad77910f585f0000000663e6e077635412000000065e1f8fbcd6c7a8000000065850c497ab79bb000000065274d0496514d8000000064c97e633a492600000000646e3746afa7a760000000641216ae349ff58000000063b6558abbf21650000000635ac0f3aa6e490000000062ff14c728b3675000000062a1d457e3bc2fc0000000624317f969b5369000000061e409d256741f7000000061841758b40ae1200000006123f19a9ad5f3a000000060c2bba4b065ca200000006060722273c91d600000005ffec18c757eca400000005f9b9071fd8ec5f00000005f375aaa4ad1f4800000005ed22d839203b3e00000005e6d09dc79464fa00000005e0892dae70946700000005da3c5f5974080d00000005d3f1248a52e74000000005cd966705d3f30000000005c73e624ae7cbd800000005c0deca54acc2bd00000005bab10950e1f16000000005b47639d5bca6d100000005ae1fad39191d6b00000005a7bda164f6aa1700000005a14f3847f61c77000000059adacb87e2878e00000005945b5b6137174f000000058dcbc696159bad00000005873f4cbc694a230000000580b1a4f38c4d1e0000000579fe96a69c8ac500000005733edbead2b48c000000056c8cabfbf38d4c0000000565f1e155a63467000000055f5100758d27a70000000558a098e473ca450000000551d353837738ed000000054b241c29f9677700000005446d31b6c7113d000000053dab764d922e570000000536de7b858bbe17000000052ffc2271fac98e00000005291eefa180765a00000005223663bcb7cbb9000000051b2a3c84ffe70d00000005141ddc3d0e5a1d000000050d21b85f9622fa000000050619059cc9155800000004ff0a6bb9d1575000000004f7f781398a7db700000004f0d9a8a529f46700000004e99357399bb0f500000004e243dadb4ae92100000004daf5413640fc5200000004d3b4dd6f40cf3b00000004cc8bd0d8acebf600000004c5486f6e5715dc00000004bdf6bb24e3416200000004b688fadf737f4b00000004af0b8444de907e00000004a78e01d27d45bc00000004a028f92a62a1590000000498ac0ddd74654100000004912a14789de85d0000000489a6451d7bb51e00000004821665b1b2668c000000047a7adbc78610f80000000472d3eb56722879000000046b295d174ca417000000046378d0e42d9b2e000000045bc23ba1ef02f90000000453f94819aaaf50000000044c1a3a68d032300000000444398f6f3bba7c000000043c684f3d61871c0000000434a1577d917aa8000000042cad88d58d7fd00000000424b1cc43184ef3000000041cc0d4eb182692000000041502054ad9b7f0000000040d2ff59c40e87e0000000405379bb9460ff900000003fd29b307182c7400000003f525c99b3de45f00000003ed1d3e227f36fa00000003e504bfc8e83a2300000003dcda81038f57ed00000003d497109a3f717600000003cc303e2c02c6a300000003c3f044ac0b1eb000000003bb76bdb00e466800000003b30bf04d5661a900000003aa6a45b33caa4d00000003a1e000b4e8882100000003994046c2307c1100000003908470286faefc0000000387aa0dfd996c09000000037eeb7aae91920300000003764b9bcde4f213000000036d9d97c14d8d520000000364dc5e09029992000000035c03dc5454256d000000035332a54f69b37c000000034a6e3e19a18bee0000000341a2fe272f90050000000338c1d95df9a2d1000000032fdd887db7ed160000000326ef36bb12fa6f000000031df106e41082f50000000314f5cbe7cd881f000000030c091d72eb853d00000003032569b6be200b00000002fa2078f246d6b200000002f1208199947f2300000002e80ab7fa4fa30a00000002decf78f8687e8e00000002d566319bf6374700000002cbce740196130300000002c28bc85e13f28d00000002b935a1e00f94d900000002afcade2db8f11700000002a6541b44ea8c5a000000029cba7048b23173000000029303a5d2c86e0c00000002892b63437b13b1000000027f45b47a5447c1000000027565d898adcd42000000026ba90a6ea46f59000000026200d1b6d4888000000002583ef502b9ddc6000000024e4285645334dd00000002440a8fd812da450000000239fc98c47925ef000000022fe97e403dd6060000000225b6043e2e64ff000000021b7b485bfe64370000000211280b2d0f51580000000206da027b10d94200000001fceaba43e2b9f800000001f2bd03430b275c00000001e8518f2d460d3200000001ddf18be994faf400000001d37fc87fcfe75b00000001c8eea73a44ca6900000001bea68fc809e4af00000001b47dc91d11029300000001aa5424c1a481b400000001a0003eebff212b00000001957b73cf8e1492000000018ad174e5897cfc00000001806a20a7a030d20000000176026566c20f79000000016bce6fdfa2aef00000000161852e882aa8360000000156fa687fd0d4a7000000014c79ea97ed028e0000000142262030c2ebff0000000137d995619de423000000012d5b0c0a913b9a0000000122dcabcb72917c000000011887d904653ac9000000010e442f9343c7d90000000104147b3a9ede0900000000fa07aff3ad2c8c00000000eff008ebe7bae300000000e5d2a405b5007400000000dbcede36f19a6b00000000d1cbf2ae4f01ac00000000c7d7feabb622fa00000000be101d99cfce3f00000000b470bc629faf3500000000aabfad0c82e32800000000a13f8fb7b510460000000097f10f6ad61bbb000000008ecf5516220d6e0000000085be3bb615a2be000000007c97d624697df60000000073979cd8c3a8dd000000006aeaaadaa1d38d0000000062784f2e3f6d9f000000005a434fa6447738000000005262f326b50d8a000000004ac0b424fcf7180000000043372b0c310535000000003c04899d1aac6c00000000354b5a7dc7d4ad000000002eeb55f9514d030000000028df33051add3300000000233a30265b34ed000000001e0ca8cf6ea28f000000001961a6ada47ffc00000000151d4f0e48c78600000000113de24b7540d5000000000dd5afd83910dc000000000af6799436174700000000087ebc39f7edbf0000000006707b0a7a58300000000004b1cb7b7b17380000000003472a0e06ffca00000000023244188c72080000000001685fc436fc350000000000e23472ea8d50000000000084572416ce7a00000000004862b9b312a40000000000212fbb8a3d74000000000009870fd566f0000000000003c5285fc9d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 65536 in
theorem verified23 : Sharp.Verified 23 fee coeff := by
  exact ⟨by decide, by decide +kernel⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 65536 in
def lookup (f : ℕ → ℕ) (n : ℕ) := ((List.range 105).map f)[n]?.getD 0
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 65536 in
lemma lookup_eq (f : ℕ → ℕ) (n : ℕ) (hn : n < 105) : lookup f n = f n := by
  rw [lookup,List.getElem?_map,List.getElem?_eq_getElem (by simpa)]
  simp
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 65536 in
def cached (t : ℕ) :=
  vec 1 (fun j => stripAt 460 j * Cmp.clip 512 (lookup (curve fee) (turn t j))) 105
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 65536 in
lemma cached_eq (t : ℕ) : cached t = joint fee t := by
  unfold cached joint jointAtom
  simp only [lookup_eq _ _ (turn_lt _ _)]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 65536 in
def covers (t : ℕ) := Cmp.below 393 (cached t * 15) (J460 * score t)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 65536 in
theorem auditA : ∀ t : Fin 35, covers t.val = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 65536 in
theorem auditB : ∀ t : Fin 35, covers (t.val+35) = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 65536 in
theorem auditC : ∀ t : Fin 35, covers (t.val+70) = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 65536 in
theorem sieve460 : Sieve fee 393 J460 := by
  refine ⟨by decide,by decide +kernel,by decide +kernel,?_⟩
  intro t
  rw [←cached_eq]
  by_cases h : t.val < 35
  · exact auditA ⟨t.val,h⟩
  by_cases h' : t.val < 70
  · have he := auditB ⟨t.val-35,by omega⟩
    dsimp only at he
    rw [Nat.sub_add_cancel (by omega : 35 ≤ t.val)] at he
    exact he
  have he := auditC ⟨t.val-70,by omega⟩
  dsimp only at he
  rw [Nat.sub_add_cancel (by omega : 70 ≤ t.val)] at he
  exact he
end SignedReflection.Reciprocal.Micro.Joint.Eleven
namespace ChenLoghat
def bounds23 (i : ℕ) : ℕ := [190170, 194430, 198721, 203039, 207394, 211776, 216188, 220626, 225097, 229593, 234115, 238663, 243236, 247838, 252464, 257114][i]?.getD 0
end ChenLoghat
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Eleven
open Real Finset SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
variable {i N q r s : ℕ}
def cell23 (i : ℕ) : Cell :=
  ⟨40/16,115/16,22+((i:ℝ)+1)/16,1/100000,by norm_num,
    by linarith [Nat.cast_nonneg (α:=ℝ) i],by norm_num⟩
def trim23 (i : ℕ) : Cell :=
  ⟨40/16,115/16,(cell23 i).b-0.283,1/100000,by norm_num,
    by dsimp [cell23]; linarith [Nat.cast_nonneg (α:=ℝ) i],by norm_num⟩
theorem trim_long (h : r ∈ (cell23 i).long)
    (he : log r < (trim23 i).U) : r ∈ (trim23 i).long := by
  obtain ⟨_,hp,hl,_⟩ := mem_filter.mp h
  have hh := he.trans (lt_add_of_pos_right _ (trim23 i).hpos)
  have hv := (log_lt_iff_lt_exp (by exact_mod_cast hp.pos : 0 < (r:ℝ))).mp hh
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hv.le)),hp,hl,hh⟩
set_option maxHeartbeats 1800000 in
theorem clip_product (hn : 0 < N) (hl : log N ≤ (cell23 i).b)
    (hq : q ∈ (cell23 i).short N) (hr : r ∈ (cell23 i).long) (hs : s ∈ (cell23 i).long)
    (hk : Sharp.kernel 23 (arg N q r s) ≠ 0) :
    q ∈ (trim23 i).short N ∧ r ∈ (trim23 i).long ∧ s ∈ (trim23 i).long := by
  obtain ⟨_,hp,hz,hq'⟩ := mem_filter.mp hq
  obtain ⟨_,hp₁,ha,_⟩ := mem_filter.mp hr
  obtain ⟨_,hp₂,hb,_⟩ := mem_filter.mp hs
  have h₀ := hp.pos
  have h₁ := hp₁.pos
  have h₂ := hp₂.pos
  have hqz := (lt_log_iff_exp_lt (by positivity : 0<(q:ℝ))).mpr hz
  have hx : 0 < arg N q r s := by unfold arg; positivity
  have hlog : log (arg N q r s) = log q + log r + log s - log N := by
    unfold arg
    rw [Nat.cast_mul,Nat.cast_mul,log_div (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
  have hy := ChenLoghat.shape_support (show ChenLoghat.shape (1-arg N q r s) ≠ 0 from
    fun h => hk (by simp [Sharp.kernel,h]))
  have h₃ := log_le_log hx (show arg N q r s ≤ 1-1/4 by linarith)
  have h₄ := Cell.log_four (show (0:ℝ)≤1/4 by norm_num) (by norm_num)
  unfold Cell.correction at h₄
  have hd : log q + log r + log s < (cell23 i).b-0.284 := by
    linarith only [h₄,h₃,hlog,hl]
  dsimp [cell23] at ha hb hqz
  have hq₁ : log q ≤ (trim23 i).b-2*(trim23 i).Y := by
    dsimp [trim23]
    linarith
  have hq₂ := (log_le_iff_le_exp (by positivity : 0 < (q:ℝ))).mp hq₁
  refine ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hq₂)),hp,hz,hq'⟩,
    trim_long hr ?_,trim_long hs ?_⟩ <;> dsimp [trim23,Cell.U] <;> linarith
set_option maxHeartbeats 1800000 in
theorem clip_charge (hn : 0 < N) (hl : log N ≤ (cell23 i).b) :
    (cell23 i).qL 23 N (test11 N) ≤ (cell23 i).b / 4 *
      ∑ q ∈ (trim23 i).short N, ∑ r ∈ (trim23 i).long, ∑ s ∈ (trim23 i).long,
        Sharp.kernel 23 (arg N q r s) * test11 N (q*r*s) := by
  classical
  let K (a : Cell.Triple) := Sharp.kernel 23 ((Cell.prod a:ℝ)/N)
  let F (a : Cell.Triple) := K a * test11 N (Cell.prod a)
  let A := ((cell23 i).sample N).filter fun a => K a ≠ 0
  have hA : A ⊆ (trim23 i).sample N := by
    intro a ha
    obtain ⟨q,r,s⟩ := a
    simp only [A,Cell.sample,mem_filter,mem_product] at ha
    exact mem_product.mpr ⟨(clip_product hn hl ha.1.1 ha.1.2.1 ha.1.2.2 ha.2).1,
      mem_product.mpr (clip_product hn hl ha.1.1 ha.1.2.1 ha.1.2.2 ha.2).2⟩
  have he : ∑ a ∈ (cell23 i).sample N, F a ≤ ∑ a ∈ (trim23 i).sample N, F a := by
    rw [←sum_subset (show A ⊆ (cell23 i).sample N from filter_subset _ _)
      (show ∀ a ∈ (cell23 i).sample N, a ∉ A → F a = 0 by
        intro a ha h
        have hz : K a = 0 := by by_contra hf; exact h (mem_filter.mpr ⟨ha,hf⟩)
        exact show K a * _ = _ by rw [hz,zero_mul])]
    exact sum_le_sum_of_subset_of_nonneg hA (fun _ _ _ =>
      mul_nonneg (Sharp.kernel_nn (by decide) _) (by unfold test11;split <;> norm_num))
  have hp := (cell23 i).bpos
  simpa only [Cell.qL,Cell.qDensity,Cell.sample,sum_product,Cell.prod,K,F,arg,mul_sum,mul_assoc]
    using (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ (cell23 i).b/4))
end SignedReflection.Reciprocal.Micro.Joint.Eleven
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Eleven
open Real Finset SpectralChen.Intervals.Rows.Ordered
variable {i N r q : ℕ}
def d23 (i : ℕ) := 1412+4*i
theorem d23_eq (i : ℕ) : 64*(cell23 i).b = (d23 i:ℝ) := by
  unfold d23 cell23
  push_cast
  ring
set_option maxHeartbeats 2000000 in
lemma strict_low (hp : r.Prime) (hr : (trim23 i).Y-(trim23 i).h < log r) : 460 ≤ bin r := by
  have ht : flo 460 = 755976 := by decide +kernel
  have hd := flo_le (by decide : 460 < 1024)
  rw [ht] at hd
  norm_num [S] at hd
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hp.pos
  have h₁ : exp (-(1/100000)) < (r:ℝ)*exp (-(115/16)) := by
    have hs := mul_lt_mul_of_pos_right ((lt_log_iff_exp_lt hr').mp hr) (exp_pos (-(115/16)))
    rw [←exp_add] at hs
    convert hs using 2
    norm_num [trim23]
  have h₂ : 1322 < r := by
    by_contra! hf
    have he : (r:ℝ) ≤ 1322 := by exact_mod_cast hf
    have h₃ := mul_le_mul_of_nonneg_right he (exp_pos (-(115/16))).le
    norm_num at h₁ h₃
    have h₄ := Real.add_one_le_exp (-(1/100000))
    norm_num at h₄
    linarith only [h₁,h₃,h₄,hd.2]
  have h₅ : (1323:ℝ) ≤ r := by exact_mod_cast (by omega : 1323 ≤ r)
  have h₆ : 1 < (r:ℝ) * exp (-(115/16)) := by
    have h₇ := mul_le_mul_of_nonneg_right h₅ (exp_pos (-(115/16))).le
    norm_num at h₇ ⊢
    linarith only [h₇,hd.1]
  rw [exp_neg,←div_eq_mul_inv,one_lt_div (exp_pos _)] at h₆
  have h₈ := (lt_log_iff_exp_lt hr').mpr h₆
  have h₉ : 460 < bin r+1 := by
    exact_mod_cast (show (460:ℝ) < bin r+1 by linarith [bin_log hp])
  omega
lemma short23 (hq : q ∈ (trim23 i).short N) :
    q.Prime ∧ 160 ≤ bin q ∧ bin q < d23 i - 2*460 := by
  obtain ⟨hb,hp,hz,-⟩ := mem_filter.mp hq
  have hu := Nat.floor_le (exp_pos ((trim23 i).b-2*(trim23 i).Y)).le
  have hx := (log_le_iff_le_exp (show (0:ℝ) < q by exact_mod_cast hp.pos)).mpr
    ((show (q:ℝ) ≤ (trim23 i).Q by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hb)).trans hu)
  have hw := (lt_log_iff_exp_lt (show (0:ℝ) < q by exact_mod_cast hp.pos)).mpr hz
  obtain ⟨ha,hb'⟩ := bin_log hp
  have he := d23_eq i
  dsimp [trim23,cell23] at hw hx he
  have hs : 160 < bin q+1 := by exact_mod_cast (show (160:ℝ) < bin q+1 by linarith)
  have ht : bin q+2*460 < d23 i := by
    exact_mod_cast (show (bin q:ℝ)+2*460 < d23 i by linarith)
  exact ⟨hp,by omega,by omega⟩
lemma long23 (hi : i < 16) (hr : r ∈ (trim23 i).long) :
    r.Prime ∧ 460 ≤ bin r ∧ bin r < 834 := by
  obtain ⟨_,hp,ha,hb⟩ := mem_filter.mp hr
  have hh : (i:ℝ) ≤ 15 := by exact_mod_cast (by omega : i ≤ 15)
  dsimp [Cell.U,trim23,cell23] at hb
  exact ⟨hp,strict_low hp ha,by exact_mod_cast
    (show (bin r:ℝ) < 834 by linarith [bin_log hp])⟩
theorem frame23 (hi : i < 16) :
    Frame (trim23 i) 160 (d23 i) 23 393 fee coeff J460 := by
  refine ⟨by decide,fun h => short23 h,fun h => long23 hi h,?_,sieve460,?_,verified23⟩
  all_goals unfold d23; omega
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 32768 in
theorem paid23 : ∀ i : Fin 16,
    6*d23 i.val*32*Cmp.unit*Sharp.total 160 (d23 i.val-160-2*460+1) J460*1000000 ≤
      64*4*9*E^4*ChenLoghat.bounds23 i.val := by decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Eleven
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Eleven
open Real Finset SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Quadratic.Mark (log_lower)
variable {N i : ℕ}
set_option maxHeartbeats 2500000 in
lemma v_subset11 {x : ℝ} {m : ℕ} (hx : exp x < m)
    (s : Finset ℕ) (hs : ∀ p ∈ s, 3 ≤ p)
    (hc : ∀ p : Fin m, p.val.Prime → 3 ≤ p.val → p.val ∈ s) :
    ∏ p ∈ s, (if ¬p ∣ N then (1 - 1 / ((p : ℝ) - 1)) else 1) ≤ V N (exp x) := by
  rw [← prod_filter,V]
  refine prod_le_prod_of_subset_of_le_one₀ ?_ ?_ ?_
  · intro p h
    obtain ⟨ha,hp,hb,hc'⟩ := mem_filter.mp h
    have hy : (p:ℝ) ≤ exp x :=
      (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (mem_range.mp ha))).trans (Nat.floor_le (exp_pos _).le)
    exact mem_filter.mpr ⟨hc ⟨p,Nat.cast_lt.mp (hy.trans_lt hx)⟩ hp hb,hc'⟩
  · intro p h
    have : (3:ℝ) ≤ p := by exact_mod_cast hs p (mem_filter.mp h).1
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
  intro p h _
  have : (3:ℝ) ≤ p := by exact_mod_cast hs p (mem_filter.mp h).1
  exact sub_le_self _ (div_nonneg zero_le_one (by linarith))
set_option maxHeartbeats 2500000 in
theorem v23 (N : ℕ) :
    0.28125 * ((score N:ℝ)/15) ≤ loss N * V N (exp (40/16)) := by
  have hh : exp (40 / (16:ℝ)) < (13:ℕ) := by
    rw [← lt_log_iff_exp_lt (by positivity)]
    have h := log_lower (by norm_num : (0:ℝ)<13) 118
    norm_num at h ⊢
    linarith only [h]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (v_subset11 (N:=N) hh {3,5,7,11}
    (by simp) (by decide)) (loss_pos N).le)
  norm_num [prod_insert,score,loss,Nat.dvd_iff_mod_eq_zero]
  split_ifs <;> norm_num
lemma size44 (hn : 4 ≤ N) (ha : 22 ≤ log N) : 44 ≤ N := by
  by_contra! h
  have h₁ := log_le_log (by positivity : (0:ℝ) < N)
    (show (N:ℝ) ≤ 2^6 by exact_mod_cast (by omega : N ≤ 2^6))
  rw [log_pow] at h₁
  push_cast at h₁
  linarith only [h₁,ha,Real.log_two_lt_d9]
theorem price23 (hi : i < 16) :
    (cell23 i).b/4*((Cmp.unit:ℝ)/E^4)*Sharp.total 160 (d23 i-160-2*460+1) J460 ≤
      ((ChenLoghat.bounds23 i:ℝ)/1000000) * 0.28125 / 6 := by
  have hp := (Nat.cast_le (α:=ℝ)).mpr (paid23 ⟨i,hi⟩)
  dsimp only at hp
  push_cast at hp
  have he := E_pos
  rw [←d23_eq i] at hp
  field_simp
  linarith only [hp]
end SignedReflection.Reciprocal.Micro.Joint.Eleven
namespace ChenLoghat
open Real SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SignedReflection.Reciprocal.Micro SignedReflection.Reciprocal.Micro.Joint
open SignedReflection.Reciprocal.Micro.Joint.Eleven
set_option maxHeartbeats 2200000 in
theorem reflected23 {N i : ℕ} (hn : 4 ≤ N) (hi : i < 16)
    (hl : 22+(i:ℝ)/16 ≤ log N) (hu : log N ≤ 22+((i:ℝ)+1)/16) :
    (∑ p ∈ rows .first N (exp (40/16)), ChenLoghat.weight N p * triples (exp (115/16)) (N-p) / 2) ≤
      ((bounds23 i:ℝ)/1000000) * B .first N (exp (40/16)) := by
  have hh : Within N (d23 i) := by
    constructor
    · rw [←d23_eq]
      dsimp [cell23]
      linarith
    · rw [←d23_eq]
      dsimp [cell23]
      linarith
    · omega
  have hc : (cell23 i).b ≤ (↑(23:ℕ):ℝ) := by
    dsimp [cell23]
    linarith [show (i:ℝ) ≤ 15 by exact_mod_cast (by omega : i ≤ 15)]
  have hn' := size44 hn (by linarith [Nat.cast_nonneg (α:=ℝ) i])
  have hf := (elevenTest (cell23 i) (by decide : 22 ≤ 23) hn' hc hu).trans
    (clip_charge (i:=i) hh.pos hu)
  refine le_of_mul_le_mul_left ?_ (loss_pos N)
  refine le_trans (mul_le_mul_of_nonneg_left hf (loss_pos N).le) ?_
  rw [mul_left_comm (loss N) ((cell23 i).b/4)]
  have hhp := (cell23 i).bpos
  refine (mul_le_mul_of_nonneg_left ((frame23 hi).net hh) (by positivity)).trans ?_
  have h₁ := mul_le_mul_of_nonneg_left (price23 hi)
    (by positivity : (0:ℝ) ≤ (N:ℝ) * ((score N:ℝ)/15))
  have h₂ := mul_le_mul_of_nonneg_left (v23 N)
    (by positivity : (0:ℝ) ≤ ((bounds23 i:ℝ)/1000000)*(N:ℝ)/6)
  change _ ≤ loss N * (((bounds23 i:ℝ)/1000000)*((N:ℝ)*V N (exp (40/16))/6))
  linarith only [h₁,h₂]
end ChenLoghat
end
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Ext
def d24 : Data := ⟨484,874,512,boxes,Fold.old 484 776 11⟩
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 65536 in
theorem ok24 : Sound d24 := by
  refine ⟨by decide,by decide,by decide,?_,?_,?_⟩
  · intro i hi
    change i < 874-484 at hi
    change Band (484+i) (boxes (484+i))
    exact boxes_band (by omega) (by omega)
  · decide +kernel
  · unfold Checked
    decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Ext
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Ext
def fee : ℕ := 0x8b95650156560c022ccd34030f92b203ff469204fc9190060825a20722be8e084d2281098822d10ad49ca00c33799e0da5b0f20f2c481e10c853de127af95114456f0d1628fe581827048a1a40f4681c7857b81eced11121461d7f23e016c9269eb55c298412eb2c926cf82fcc27a63333d0f836cc24413a980de63e9aafa142d764fa4751c8b04c0dba10510f636e565b41245bf6290d61e5539c682e65456ed7794675e72e277d64b3148557d78c8dc91cd496c1c9c6a04c0137aa72dc24b5428691c0c861c8cd132afbda332827e3ef9ea9e3c30d96e276790adf41dc06db786f8ed70a18fcd1e4b440cbf3c1b5c52003c6bd4f090cb4629d5daa381ccc9ea79f209182f26a82945658719ce4cc5e529092485d94a12f55266812bb26b500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def coeff : ℕ := 0x39e1a2008b69d800dead8a0133b8a4018a978301e356f6023e0445029aad3702f96015035a2bb903bd1f8e04224b960489c07904f38f8c055fcad305ce8514063fd1dc06b3c58c072a756707a3f79a0820634b089fd0af0922590d09a816de0a3125d10abda2ea0b4dac940be162b40c78e6c90d145c050db3e7680e57afe50effde7d0fac9e73105e1d6811148b9111d01bea1291046213577e281423c5e314f61bfb15cec4f416ae09bd1794381c1881a31c1976a3881a7398751b78e7e71c86ff751d9e551a1ebf68101feac1cd20c8558020c85580205b420b1f1994f91dcbc27a1c710c041b08a16b19919ead180b09551673cd7714caba11130e7ce2113d9d580f5676930d5730330b3db57e0907aac306b26008043ac09c019d3e6d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def J484 : ℕ := 0x8d6a446497286ef00000008d323bd11709b8b00000008cf9f558bddb73800000008cc191716a6a77600000008c88ea79ce1e88200000008c4fc94ecda277000000008c1640745cbc2ea00000008bdcfd28936b3df00000008ba3b810935406f00000008b6a1fbc4d96f9b00000008b305a9f4ed796100000008af6908a25726eb00000008abcbdb2b3cc50f00000008a827540e5af3d500000008a47fc08513676f00000008a0d4dbe2f499b3000000089d2b5e9fedd4fb00000008997dc43059653f0000000895ca8199fac501000000089212ab2362f047000000088e58336a010439000000088a9a7bc41c09cc0000000886d915d9b7481600000008831b0c56d47943000000087f5ae5b45bf214000000087b98e771ba84300000000877d5b2b0090cb100000008740e3e052e60a40000000870449db5033e20000000086c784ab80b3f300000000868a5784d1700b30000000864ca7a0938939e0000000860eca2cf4a22e7000000085d0e245f6eb92e00000008592d98d8e78d6900000008554910920bb16b000000085165518b9e627a000000084d81c9a76ee7ad000000084997b0aabef61a0000000845aa002af484210000000841ba83a40d6723000000083dc7e06ea709970000000839cf76a21fffbd0000000835d158a37ac6490000000831c9bae75c1d83000000082dba6e3c3191980000000829abbb574d75d700000008259d81e58d65c700000008218e4c9f2484da000000081d80adadaf57a7000000081977ff6837690f00000008156c0ea7cae56300000008115bad76a26d01000000080d497cdf7232d9000000080933abe504232d00000008051d4ab4911d430000000801046c1449ccf000000007fce5cb65889f4f00000007f8c63d7136795e00000007f4a54d2d0cd32a00000007f0834105184b7000000007ec60b460cca7f700000007e83903b791432600000007e4104dce2bc68900000007dfeb108d935f1b00000007dbc3c7650840b700000007d798ec482d0e7b00000007d36a0ce8a8198700000007cf36b091b0703300000007cb02fff63112d700000007c6d6bc73048b6200000007c2acba9ace418900000007be8b4e3d83879000000007ba6b89f469210300000007b64b5f671a3bd000000007b229c3031ed0d300000007ae0b862f9b5da800000007a9fd65ebd30cb000000007a5f05ef92acde400000007a1e897af964036000000079ddadcaca52f1b0000000799cd7877cbcc480000000795c5a1a6a44eba0000000791bdf125fe9ccb000000078db434f7f2ea720000000789a6af5b64c336000000078597501294e01700000007818e8576379506000000077d8c977c6277a60000000779912c83227db9000000077593bcfaa3353600000007718c0fd9c38d1e000000076d82e52beb1be700000007697881233c5c9b00000007656c75ecdcc76500000007616465628931c0000000075d56b44a4830a000000007593e161194a1b00000000755257ab157f6c90000000751104a33c216e7000000074cf621552826500000000748d80862c5db670000000744bcd67a3c971200000007409a581b5c0a0c000000073c749b672aa0dd00000007384b7fe27b89a1000000073420747b135d89000000072ff31a52c9356d000000072bc2ee1437017500000007278fb13eda6d4500000007235ca040e4d750000000071f26f51c3f9561000000071ae768a89ea19f00000007169c0a0ea417b200000007125cf2ae50b4c2000000070e169d1a00f9670000000709c7dce0371e48000000070575b16bc18b4d000000070119f800b1122200000006fcba543e812c4500000006f854f96c80f05800000006f3eeb56e5e7f5800000006ef875fee8a32d900000006eb20b1160cfa6400000006e6b31a4029404100000006e241a0292eb7b400000006ddcc434e7ad41f00000006d954c9779d389400000006d4d20b5e1186e700000006d0441509e764ea00000006cbb1a80b0737bc00000006c7194d727892b900000006c27ab3f28877c700000006bde426c4d4850900000006b9465afb27b62e00000006b4a67325b32e3400000006b00ea1323532f100000006ab6f73cfdf25f800000006a6ca74d598d83c00000006a2242a9f9c3f64000000069d7d0641af8ef40000000698d022349c7117000000069420ca778b7d06000000068f6cc9e4cd564c000000068aafc2e2298e310000000685efd8a3d9a08900000006812ad8c00997dd000000067c5d20bb7177d600000006778716b2c812750000000672a9444850a01f000000066dc65acb34eba70000000668e6093d6234cb0000000663fbb2d92fab98000000065f06ab450ca092000000065a0d90cf08a5c500000006551acebc60e62200000006502f9f785cd47c000000064b33451eeee247000000064629e656d1f0f500000006411aa512330b6e000000063bfbab2c601f210000000636e63555dcd3490000000631cc6e5a90fe2a000000062ca8e478c4ac2a00000006277bdcffa32d2c0000000622521f92a6e87c000000061d2656ba5090dc0000000618004c25e401590000000612d3dab8b38b56000000060d9e221f2e2f3100000006085e65f5080fc900000006031f67ccaa2a7c00000005fddf4fa35cc55100000005f89339a17a805e00000005f341642b6a063500000005ee0289d30d779700000005e8c3ac6f4e3dbd00000005e375db922a108600000005de1979b09c812300000005d8a8cc2305c43700000005d3301fdc618de500000005cdbd4a99ffbbab00000005c8434a94331a5900000005c2d352eccb91e800000005bd51e8d907a86f00000005b7c4316124f17300000005b2275907368e0a00000005ac908df957c23d00000005a70435e5e2bd0600000005a16be2471f68a1000000059bc9a111c71fbf000000059620de646b4bc700000005907e4f6d61b82e000000058ae618d900a4d600000005853e26f3cf3bf1000000057f8c078c28e7f80000000579d0e2e2b16b56000000057415b82dd70ca0000000056e59738ef45b3900000005688cb5fc1bc0f30000000562bf7e3e64be21000000055ceae470e0e49d00000005571945d6f4950500000005513b2d67d9b6eb000000054b4d3353327fdf000000054551d33232f62f000000053f51f21995d2b200000005394ad44c9e1f5b0000000533315fb7822e6d000000052d1b98f5c3a6be0000000526f854cd400e450000000520d3d0e55cf354000000051aa928b552bd3200000005148dd5a0f6b1c2000000050e6d6be0dedcb100000005083d18ff1d3a3f00000005020d2e07d5a57b00000004fbe16f8cfd16aa00000004f5ac54baaa132500000004ef61eec6b1391600000004e90f82d4849d7700000004e2c0fd332d443400000004dc5f3a10d19f4000000004d5f5020061037000000004cf8fab1488ff0d00000004c921e0fa37086500000004c2a9abf94e757500000004bc2587817a52a800000004b5a2041e14b8b000000004af1d124fa6440e00000004a89eb65d1d179a00000004a21cdce94425ab000000049b96adffbfbf2b00000004950ab6df648f48000000048e6f71054bc5770000000487d3dee8149826000000048124a9e596b548000000047a7d6d9f79581e0000000473cab0e30fee00000000046d0998057bc902000000046658518465fd65000000045f9be2ed30eb600000000458d34c267e9ef10000000451f4802f63fcd1000000044b09f9c04ade7700000004441c11c6c8ee42000000043d3706a8c4367400000004364e3b3f80e506000000042f54d2a30525b600000004285de11f36599700000004214afe7395a54b000000041a28021ea0e553000000041301aa90d7ab94000000040bdc0bb4a07b530000000404b36c3b5b96f300000003fd8b36f43a688000000003f667ed8fa33d4000000003ef43dd45a6bc3300000003e803d222ec708a00000003e0caf883b4ee2800000003d99a1acff96c6100000003d268cbb1f5d98100000003cb1b0edaa2d61800000003c3c16602a9968100000003bc56f6389ccd8900000003b4e7baf9bb7a6f00000003ad79fb2bcaa13500000003a5faa35a9bbb24000000039e83108a4ff6d4000000039709c5e263e7b7000000038f98b401aa6c3200000003881ba65877aa7d00000003808ab2861158d10000000378f588b52305cb000000037144d65a594bc3000000036994bac6c2a27b0000000361dd818ccf0b85000000035a125e76031a34000000035229e5678b3a32000000034a277b5503dff000000003421548358bb682000000033a0377a2b3a26c0000000331e6378f63d02f0000000329c8abf78b66f80000000321b002fc252e7a0000000319a0b8094d68cf000000031172a55078a477000000030933e9e21b242a0000000301229812b95abb00000002f9202a171c54a500000002f12a918108a7f600000002e9138796841f9900000002e0e9e42935644600000002d8a832b7244dcc00000002d068e7d23a973700000002c82c3a3df3cd0100000002bfef85e3657e2400000002b79782cd83a32200000002af2d473174849e00000002a6b067b23382b8000000029e1a2e62a024c800000002957e68366bc90a000000028cc58acea9f10100000002841218d214421b000000027b5200dcfbcdbe0000000272804f1f3819850000000269ac8b9ea5e1c60000000260dfe1e079358d0000000257f57e74b1be51000000024eee2a66594cd20000000245f7d023ef3c0a000000023d32b4640654d40000000234637290b85f88000000022b8d0a82a48bd600000002229e32dddc731300000002199a65ad35a1ce000000021087460b5b294d000000020766a8e9823f4900000001fe3e24f1fedf1200000001f50bc605e2785500000001ebdc1d324a2b1700000001e2a95e1e303e6d00000001d97268ce1d0b0600000001d0222a6f57675a00000001c6d318f1d5da9200000001bd7b69ca7c224e00000001b4180327bfaa8d00000001aa83fa6b56073c00000001a11a9c177e79a70000000197b237d4f09331000000018e3da951bda1350000000184cb0c47be5b1a000000017b63a6a12770460000000171d7993a846202000000016827eec9d60656000000015e8ac80942763b0000000154fbe9bed8fad1000000014b7fb2799b52b70000000141fcc65a6485aa00000001387861046b97ad000000012efaa68f1ec99c0000000125868750c207d5000000011c11bc4f5e184900000001129e97be6d033e000000010920f6bb15ad0700000000ffa729af81407000000000f6516e862f779800000000ed07910fae54cd00000000e3b7bfcdf5a5d000000000da702b34acd90800000000d142b5ce55409600000000c814797d8f2e5e00000000bef94e94cff0dc00000000b5e06a1b3e141100000000ace5aa818bc8b900000000a4189b15135218000000009b510dc5a054e10000000092ad6bbe25835c000000008a1ec156ddf15f0000000081b0393298758800000000794f6ae679516a000000007120e105104eaf00000000690e6225fd83a7000000006118a5296b03fd00000000595accd8369fb60000000051d2fa7a68e899000000004aad160cc884d70000000043c64f91e4f168000000003d42d726fce2da000000003724a8c4ad092b0000000031552e012b1d80000000002bc4f58a8855ee00000000267761076649ef0000000021718c0e7d3ba8000000001cc64bb154f6a5000000001873c6e354988c000000001487ecd094128900000000110bef173d8464000000000df177516b97af000000000b37d980f8c0270000000008dea566d8f3170000000006d07a2759d941000000000502d8ec46ba2100000000037bafd71f9b8f000000000254850ef5ff79000000000172c9b438a1db0000000000d5e25ba94a7900000000006fcdf4aed87400000000002e22c5a08be300000000000e2199e864e50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 65536 in
theorem verified24 : Sharp.Verified 24 fee coeff := by
  exact ⟨by decide, by decide +kernel⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 65536 in
def lookup (f : ℕ → ℕ) (n : ℕ) := ((List.range 105).map f)[n]?.getD 0
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 65536 in
lemma lookup_eq (f : ℕ → ℕ) (n : ℕ) (hn : n < 105) : lookup f n = f n := by
  rw [lookup,List.getElem?_map,List.getElem?_eq_getElem (by simpa)]
  simp
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 65536 in
def cached (t : ℕ) :=
  vec 1 (fun j => stripAt d24 j * Cmp.clip d24.width (lookup (curve d24 fee) (turn t j))) 105
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 65536 in
lemma cached_eq (t : ℕ) : cached t = joint d24 fee t := by
  unfold cached joint jointAtom
  simp only [lookup_eq _ _ (turn_lt _ _)]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 65536 in
def covers (t : ℕ) := Cmp.below 409 (cached t * 15) (J484 * score t)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 65536 in
theorem auditA : ∀ t : Fin 35, covers t.val = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 65536 in
theorem auditB : ∀ t : Fin 35, covers (t.val+35) = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 65536 in
theorem auditC : ∀ t : Fin 35, covers (t.val+70) = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 65536 in
theorem sieve484 : Sieve d24 fee 409 J484 := by
  refine ⟨ok24,by decide,by decide +kernel,by decide +kernel,?_⟩
  intro t
  rw [←cached_eq]
  by_cases h : t.val < 35
  · exact auditA ⟨t.val,h⟩
  by_cases h' : t.val < 70
  · have he := auditB ⟨t.val-35,by omega⟩
    dsimp only at he
    rw [Nat.sub_add_cancel (by omega : 35 ≤ t.val)] at he
    exact he
  have he := auditC ⟨t.val-70,by omega⟩
  dsimp only at he
  rw [Nat.sub_add_cancel (by omega : 70 ≤ t.val)] at he
  exact he
end SignedReflection.Reciprocal.Micro.Joint.Ext
namespace ChenLoghat
def bounds24 (i : ℕ) : ℕ := [198584, 202708, 206861, 211044, 215257, 219497, 223762, 228052, 232370, 236714, 241080, 245473, 249889, 254329, 258792, 263278][i]?.getD 0
end ChenLoghat
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Ext
open Eleven (loss loss_bound loss_pos test11 pass11 prime11)
open Real Finset SpectralChen.Intervals.Rows.Ordered
variable {a : Data} {z d j w v n H N q r s C : ℕ} {c : Cell}
structure Frame (a : Data) (c : Cell) (z d C n w v H : ℕ) : Prop where
  zlow : 160 ≤ z
  short_spec : ∀ {N q : ℕ}, q ∈ c.short N → q.Prime ∧ z ≤ bin q ∧ bin q < d-2*a.y
  long_spec : ∀ {r : ℕ}, r ∈ c.long → r.Prime ∧ a.y ≤ bin r ∧ bin r < a.top
  qhi : d ≤ 2*a.y+834
  sieve : Sieve a w n H
  lim : d-z-2*a.y+1 ≤ n
  checked : Sharp.Verified C w v
variable (h : Frame a c z d C n w v H)
include h
set_option maxHeartbeats 1800000 in
theorem Frame.pair (hh : Within N d) (hq : q ∈ c.short N) (hr : r ∈ c.long) :
    loss N * (∑ s ∈ c.long, Sharp.kernel C (arg N q r s) * test11 N (q*r*s)) ≤
      (N:ℝ)/q*((Cmp.unit:ℝ)/E^2) *
        (1/(r:ℝ) * Cmp.lane (curve a w (turn (turn N q) (cls r)))
          (d-bin q-2*a.y-(bin r-a.y))) := by
  obtain ⟨hq,hz,-⟩ := h.short_spec hq
  obtain ⟨hr,hy,-⟩ := h.long_spec hr
  have hlo := h.sieve.sound.lo
  have ht := (turn_spec N q r hq (prime_seven hq (by have := h.zlow; omega))
    hr (prime_seven hr (by omega))).2
  obtain ⟨e,he,he'⟩ := shift hh hq hr
  let k := d-bin q-2*a.y-(bin r-a.y)
  let t := turn N (q*r)
  let A := c.long.filter (fun s => pass11 N (q*r*s))
  have ha (s : ℕ) (hs : s ∈ A) : s.Prime ∧ a.y ≤ bin s ∧ bin s < a.top ∧ pass t (cls s) := by
    obtain ⟨hs,hs'⟩ := mem_filter.mp hs
    obtain ⟨hp,hb,hb'⟩ := h.long_spec hs
    simp only [pass11,Bool.and_eq_true] at hs'
    exact ⟨hp,hb,hb',ht s hs'.1⟩
  have hk : k < a.width := by have := h.sieve.len; have := h.lim; unfold k; omega
  have hmod : ¬11 ∣ q*r := by
    rw [(by decide : Nat.Prime 11).dvd_mul,not_or]
    refine ⟨fun hq' => ?_,fun hr' => ?_⟩
    · have hle := prime11 hq (h.zlow.trans hz)
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) hq).mp hq'
      omega
    have hle := prime11 hr (by omega)
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) hr).mp hr'
    omega
  have hm : loss N * (∑ s ∈ A, 1/(s:ℝ) * (W w (k-e-(bin s-a.y)):ℝ)) ≤
      (Cmp.unit:ℝ) / E * Cmp.lane (curve a w t) k := by
    refine loss_bound hmod A (fun _ hs => ?_) _ (by intro; positivity) ?_
    · have he' := (mem_filter.mp hs).2
      simp only [pass11,Bool.and_eq_true,decide_eq_true_eq] at he'
      exact he'.2
    intro u hu
    refine h.sieve.inner hu hk he _ ?_
    intro s hs
    obtain ⟨hs,hv⟩ := mem_filter.mp hs
    obtain ⟨hp,hb,hb',hm⟩ := ha s hs
    exact ⟨hp,hb,hb',hm,hv⟩
  rw [← turn_mul]
  have hp : ∀ s, Sharp.kernel C (arg N q r s) * test11 N (q*r*s) =
      if pass11 N (q*r*s) then Sharp.kernel C (arg N q r s) else 0 := by
    intro s
    simp only [test11,mul_ite,mul_one,mul_zero]
  simp_rw [hp]
  rw [← sum_filter]
  have hn := hh.pos
  have hq' := hq.pos
  have hr' := hr.pos
  have hE := E_pos
  have hm' := mul_le_mul_of_nonneg_left hm
    (show (0:ℝ) ≤ (N:ℝ)/q/r/E by positivity)
  refine le_trans ?_ (hm'.trans_eq (by unfold k; ring))
  rw [mul_left_comm _ (loss N)]
  apply mul_le_mul_of_nonneg_left _ (loss_pos _).le
  rw [mul_sum]
  refine sum_le_sum fun s hs => ?_
  obtain ⟨hs,hb,-⟩ := ha s hs
  have hh := h.checked.win (by unfold arg; have := hs.pos; positivity)
    (he' s hs).1 (he' s hs).2
  rw [show d-(bin q+bin r+bin s+e) = k-e-(bin s-a.y) by unfold k; omega] at hh
  have hs' := hs.pos
  rw [arg,Nat.cast_mul,Nat.cast_mul] at hh
  field_simp at hh ⊢
  rw [arg,Nat.cast_mul,Nat.cast_mul]
  linarith only [hh]
set_option maxHeartbeats 1800000 in
theorem Frame.short (hh : Within N d) (hq : q ∈ c.short N) :
    loss N * (∑ r ∈ c.long, ∑ s ∈ c.long, Sharp.kernel C (arg N q r s) * test11 N (q*r*s)) ≤
      ((N:ℝ) * ((Cmp.unit:ℝ)/E^4) * ((score N:ℝ)/15)) *
        ((E:ℝ)/q * atN R H (d-z-2*a.y-(bin q-z))) := by
  obtain ⟨hp,hz,-⟩ := h.short_spec hq
  have he : d-z-2*a.y-(bin q-z) = d-bin q-2*a.y := by omega
  have hk : d-bin q-2*a.y < n := by have := h.lim; omega
  have hm := h.sieve.outer (turn_lt N q) hk c.long (fun _ hr => h.long_spec hr)
  rw [turn_score N hp (prime_seven hp (by have := h.zlow; omega))] at hm
  rw [mul_sum]
  refine le_trans (sum_le_sum fun _ hr => h.pair hh hq hr) ?_
  rw [←mul_sum,he]
  have hE := E_pos
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq ?_
  have := hp.pos
  field_simp
set_option maxHeartbeats 1800000 in
theorem Frame.net (hh : Within N d) :
    loss N * (∑ q ∈ c.short N, ∑ r ∈ c.long, ∑ s ∈ c.long, Sharp.kernel C (arg N q r s) * test11 N (q*r*s)) ≤
      ((N:ℝ) * ((Cmp.unit:ℝ)/E^4) * ((score N:ℝ)/15)) * Sharp.total z (d-z-2*a.y+1) H := by
  have hz := h.zlow
  have hhi := h.qhi
  have hs : Above (c.short N) z := fun q hq => ⟨(h.short_spec hq).1,(h.short_spec hq).2.1⟩
  have ht : ∀ q ∈ c.short N, bin q-z < d-z-2*a.y+1-1 := by
    intro q hq
    obtain ⟨_,hp,hu⟩ := h.short_spec hq
    omega
  have ham := mass_fiber hs ht 1 (fun i => (atN R H (d-z-2*a.y-i):ℝ))
  simp only [feeAt,ite_self,Nat.cast_one,mul_one,one_mul] at ham
  rw [mul_sum]
  refine le_trans (sum_le_sum fun _ hq => h.short hh hq) ?_
  rw [←mul_sum,ham,Sharp.total,vec_one,Nat.cast_sum]
  have he := E_pos
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (by positivity)
  rw [Nat.cast_mul,Nat.add_sub_cancel]
  exact mul_le_mul_of_nonneg_right
    (mass_bound (by omega) (by have := mem_range.mp hi; omega) hs) (by positivity)
end SignedReflection.Reciprocal.Micro.Joint.Ext
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Ext
open Real Finset SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open Eleven (test11)
variable {i N q r s : ℕ}
structure Slice where
  base : ℕ
  z : ℕ
  y : ℕ
  lo : 22 ≤ base
  zy : z ≤ y
namespace Slice
def clock (b : Slice) (i : ℕ) := 64*b.base+4*(i+1)
def cell (b : Slice) (i : ℕ) : Cell :=
  ⟨b.z/16,b.y/16,b.base+((i:ℝ)+1)/16,1/100000,by norm_num,
    by linarith [show (22:ℝ) ≤ b.base by exact_mod_cast b.lo,Nat.cast_nonneg (α:=ℝ) i],
    by gcongr; exact b.zy⟩
def trim (b : Slice) (i : ℕ) : Cell :=
  ⟨b.z/16,b.y/16,(cell b i).b-0.283,1/100000,by norm_num,
    by dsimp [cell]; linarith [show (22:ℝ) ≤ b.base by exact_mod_cast b.lo,Nat.cast_nonneg (α:=ℝ) i],
    by gcongr; exact b.zy⟩
lemma clock_eq (b : Slice) (i : ℕ) : 64*(b.cell i).b = b.clock i := by
  unfold clock cell
  push_cast
  ring
variable {b : Slice}
theorem trim_long (h : r ∈ (b.cell i).long)
    (he : log r < (b.trim i).U) : r ∈ (b.trim i).long := by
  obtain ⟨_,hp,hl,_⟩ := mem_filter.mp h
  have hh := he.trans (lt_add_of_pos_right _ (b.trim i).hpos)
  have hv := (log_lt_iff_lt_exp (by exact_mod_cast hp.pos : 0 < (r:ℝ))).mp hh
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hv.le)),hp,hl,hh⟩
set_option maxHeartbeats 1800000 in
theorem clip_product (hn : 0 < N) (hl : log N ≤ (b.cell i).b)
    (hq : q ∈ (b.cell i).short N) (hr : r ∈ (b.cell i).long) (hs : s ∈ (b.cell i).long)
    (hk : Sharp.kernel (b.base+1) (arg N q r s) ≠ 0) :
    q ∈ (b.trim i).short N ∧ r ∈ (b.trim i).long ∧ s ∈ (b.trim i).long := by
  obtain ⟨_,hp,hz,hq'⟩ := mem_filter.mp hq
  obtain ⟨_,hp₁,ha,_⟩ := mem_filter.mp hr
  obtain ⟨_,hp₂,hb,_⟩ := mem_filter.mp hs
  have h₀ := hp.pos
  have h₁ := hp₁.pos
  have h₂ := hp₂.pos
  have hqz := (lt_log_iff_exp_lt (by positivity : 0<(q:ℝ))).mpr hz
  have hx : 0 < arg N q r s := by unfold arg; positivity
  have hlog : log (arg N q r s) = log q + log r + log s - log N := by
    unfold arg
    rw [Nat.cast_mul,Nat.cast_mul,log_div (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
  have hy := ChenLoghat.shape_support (show ChenLoghat.shape (1-arg N q r s) ≠ 0 from
    fun h => hk (by simp [Sharp.kernel,h]))
  have h₃ := log_le_log hx (show arg N q r s ≤ 1-1/4 by linarith)
  have h₄ := Cell.log_four (show (0:ℝ)≤1/4 by norm_num) (by norm_num)
  unfold Cell.correction at h₄
  have hd : log q + log r + log s < (b.cell i).b-0.284 := by
    linarith only [h₄,h₃,hlog,hl]
  dsimp [cell] at ha hb hqz
  have hq₁ : log q ≤ (b.trim i).b-2*(b.trim i).Y := by
    dsimp [trim]
    linarith
  have hq₂ := (log_le_iff_le_exp (by positivity : 0 < (q:ℝ))).mp hq₁
  refine ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hq₂)),hp,hz,hq'⟩,
    trim_long hr ?_,trim_long hs ?_⟩ <;> dsimp [trim,Cell.U] <;> linarith
set_option maxHeartbeats 1800000 in
theorem clip_charge (hn : 0 < N) (hl : log N ≤ (b.cell i).b) :
    (b.cell i).qL (b.base+1) N (test11 N) ≤ (b.cell i).b / 4 *
      ∑ q ∈ (b.trim i).short N, ∑ r ∈ (b.trim i).long, ∑ s ∈ (b.trim i).long,
        Sharp.kernel (b.base+1) (arg N q r s) * test11 N (q*r*s) := by
  classical
  let K (a : Cell.Triple) := Sharp.kernel (b.base+1) ((Cell.prod a:ℝ)/N)
  let F (a : Cell.Triple) := K a * test11 N (Cell.prod a)
  let A := ((b.cell i).sample N).filter fun a => K a ≠ 0
  have hA : A ⊆ (b.trim i).sample N := by
    intro a ha
    obtain ⟨q,r,s⟩ := a
    simp only [A,Cell.sample,mem_filter,mem_product] at ha
    exact mem_product.mpr ⟨(clip_product hn hl ha.1.1 ha.1.2.1 ha.1.2.2 ha.2).1,
      mem_product.mpr (clip_product hn hl ha.1.1 ha.1.2.1 ha.1.2.2 ha.2).2⟩
  have he : ∑ a ∈ (b.cell i).sample N, F a ≤ ∑ a ∈ (b.trim i).sample N, F a := by
    rw [←sum_subset (show A ⊆ (b.cell i).sample N from filter_subset _ _)
      (show ∀ a ∈ (b.cell i).sample N, a ∉ A → F a = 0 by
        intro a ha h
        have hz : K a = 0 := by by_contra hf; exact h (mem_filter.mpr ⟨ha,hf⟩)
        exact show K a * _ = _ by rw [hz,zero_mul])]
    exact sum_le_sum_of_subset_of_nonneg hA (fun _ _ _ =>
      mul_nonneg (Sharp.kernel_nn (by have := b.lo; omega) _) (by unfold test11;split <;> norm_num))
  have hp := (b.cell i).bpos
  simpa only [Cell.qL,Cell.qDensity,Cell.sample,sum_product,Cell.prod,K,F,arg,mul_sum,mul_assoc]
    using (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ (b.cell i).b/4))
end Slice
end SignedReflection.Reciprocal.Micro.Joint.Ext
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Ext
open Real Finset SpectralChen.Intervals.Rows.Ordered
variable {a : Data} {b : Slice} {i N r q y j n w v H : ℕ}
def Rounding (y j : ℕ) :=
  decide (y < 1024 ∧ 100000*j*(flo y+1) < 99999*S ∧ S < (j+1)*flo y)
set_option maxHeartbeats 2200000 in
theorem bin_start (h : Rounding y j = true) (hp : r.Prime)
    (hr : (y:ℝ)/64-1/100000 < log r) : y ≤ bin r := by
  simp only [Rounding,decide_eq_true_eq] at h
  have hs := S_pos
  have hd := flo_le h.1
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hp.pos
  have h₁ : exp (-(1/100000)) < (r:ℝ)*exp (-(y/64)) := by
    have hh := mul_lt_mul_of_pos_right ((lt_log_iff_exp_lt hr').mp hr) (exp_pos (-(y/64)))
    rw [←exp_add] at hh
    convert hh using 2
    ring
  have h₂ : j < r := by
    by_contra! hf
    have he : (r:ℝ) ≤ j := by exact_mod_cast hf
    have hh := (Real.add_one_le_exp (-(1/100000))).trans_lt
      (h₁.trans_le (mul_le_mul he hd.2 (exp_pos _).le (by positivity)))
    rw [←mul_div_assoc,lt_div_iff₀ hs] at hh
    have h₃ := (Nat.cast_lt (α:=ℝ)).mpr h.2.1
    push_cast at h₃ hh
    linarith only [h₃,hh]
  have h₃ := (Nat.cast_lt (α:=ℝ)).mpr h.2.2
  have h₄ : 1 < (r:ℝ)*exp (-(y/64)) := by
    refine lt_of_lt_of_le ?_ (mul_le_mul (Nat.cast_le.mpr (Nat.succ_le_of_lt h₂)) hd.1
      (by positivity) (by positivity))
    rw [←mul_div_assoc,lt_div_iff₀ hs,one_mul,←Nat.cast_mul]
    exact h₃
  rw [exp_neg,←div_eq_mul_inv,one_lt_div (exp_pos _)] at h₄
  have h₅ := (lt_log_iff_exp_lt hr').mpr h₄
  have h₆ : y < bin r+1 := by
    exact_mod_cast (show (y:ℝ) < bin r+1 by linarith [bin_log hp])
  omega
structure Packet (a : Data) (b : Slice) (j n w v H : ℕ) : Prop where
  zlow : 160 ≤ 4*b.z
  start : Rounding (4*b.y) j = true
  align : a.y = 4*b.y
  lim : b.clock 15 - 4*b.z - 2*a.y + 1 ≤ n
  high : b.clock 15 ≤ a.top+4*b.z+a.y+18
  qhi : b.clock 15 ≤ 2*a.y+834
  sieve : Sieve a w n H
  checked : Sharp.Verified (b.base+1) w v
variable (h : Packet a b j n w v H)
include h
lemma Packet.short (hq : q ∈ (b.trim i).short N) :
    q.Prime ∧ 4*b.z ≤ bin q ∧ bin q < b.clock i - 2*a.y := by
  obtain ⟨hb,hp,hz,-⟩ := mem_filter.mp hq
  have hu := Nat.floor_le (exp_pos ((b.trim i).b-2*(b.trim i).Y)).le
  have hx := (log_le_iff_le_exp (show (0:ℝ) < q by exact_mod_cast hp.pos)).mpr
    ((show (q:ℝ) ≤ (b.trim i).Q by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hb)).trans hu)
  have hw := (lt_log_iff_exp_lt (show (0:ℝ) < q by exact_mod_cast hp.pos)).mpr hz
  obtain ⟨ha,hb'⟩ := bin_log hp
  have he := b.clock_eq i
  dsimp [Slice.trim] at hw hx
  have hs : 4*b.z < bin q+1 := by exact_mod_cast (show 4*(b.z:ℝ) < bin q+1 by linarith)
  have ht : bin q+2*a.y < b.clock i := by
    rw [h.align]
    exact_mod_cast (show (bin q:ℝ)+2*(4*(b.y:ℝ)) < b.clock i by linarith)
  exact ⟨hp,by omega,by omega⟩
lemma Packet.long (hi : i < 16) (hr : r ∈ (b.trim i).long) :
    r.Prime ∧ a.y ≤ bin r ∧ bin r < a.top := by
  obtain ⟨_,hp,ha,hb⟩ := mem_filter.mp hr
  have hh : b.clock i ≤ a.top+4*b.z+a.y+18 :=
    le_trans (by unfold Slice.clock; omega) h.high
  rw [h.align] at hh
  have he := (Nat.cast_le (α:=ℝ)).mpr hh
  rw [←b.clock_eq] at he
  push_cast at he
  dsimp [Cell.U,Slice.trim] at ha hb
  refine ⟨hp,?_,?_⟩
  · rw [h.align]
    apply bin_start h.start hp
    push_cast
    linarith
  · exact_mod_cast (show (bin r:ℝ) < a.top by linarith [bin_log hp])
theorem Packet.frame (hi : i < 16) :
    Frame a (b.trim i) (4*b.z) (b.clock i) (b.base+1) n w v H := by
  have hm : b.clock i ≤ b.clock 15 := by unfold Slice.clock;omega
  refine ⟨h.zlow,fun hq => h.short hq,fun hr => h.long hi hr,hm.trans h.qhi,h.sieve,?_,h.checked⟩
  have := h.lim
  omega
end SignedReflection.Reciprocal.Micro.Joint.Ext
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Ext
open Real SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open Eleven (size44 elevenTest loss loss_pos)
variable {a : Data} {b : Slice} {N i j n w v H m A D : ℕ}
def bill (b : Slice) (i H m A D : ℕ) :=
  6*b.clock i*D*Cmp.unit*Sharp.total (4*b.z) (b.clock i-4*b.z-2*(4*b.y)+1) H*1000000 ≤
    64*4*A*E^4*m
set_option maxHeartbeats 2800000 in
lemma price (hd : 0 < D) (hb : bill b i H m A D) :
    (b.cell i).b/4*((Cmp.unit:ℝ)/E^4)*Sharp.total (4*b.z) (b.clock i-4*b.z-2*(4*b.y)+1) H ≤
      ((m:ℝ)/1000000) * ((A:ℝ)/D) / 6 := by
  have hp := (Nat.cast_le (α:=ℝ)).mpr hb
  push_cast at hp
  have he := E_pos
  rw [←b.clock_eq] at hp
  field_simp
  linarith only [hp]
set_option maxHeartbeats 2600000 in
theorem Packet.reflection (h : Packet a b j n w v H)
    (hn : 4 ≤ N) (hi : i < 16) (hd : 0 < D) (hb : bill b i H m A D)
    (hv : ((A:ℝ)/D) * ((score N:ℝ)/15) ≤ loss N * V N (exp (b.z/16)))
    (hl : (b.base:ℝ)+(i:ℝ)/16 ≤ log N)
    (hu : log N ≤ (b.base:ℝ)+((i:ℝ)+1)/16) :
    (∑ p ∈ SpectralChen.Intervals.Rows.rows .first N (exp (b.z/16)), ChenLoghat.weight N p * triples (exp (b.y/16)) (N-p) / 2) ≤
      ((m:ℝ)/1000000) * B .first N (exp (b.z/16)) := by
  have hh : Within N (b.clock i) := by
    constructor
    · rw [←b.clock_eq]
      dsimp [Slice.cell]
      linarith
    · rw [←b.clock_eq]
      dsimp [Slice.cell]
      linarith
    · omega
  have hc : (b.cell i).b ≤ (↑(b.base+1:ℕ):ℝ) := by
    dsimp [Slice.cell]
    push_cast
    linarith [show (i:ℝ) ≤ 15 by exact_mod_cast (by omega : i ≤ 15)]
  have hbase : (22:ℝ) ≤ b.base := by exact_mod_cast b.lo
  have hn' := size44 hn (by linarith [Nat.cast_nonneg (α:=ℝ) i])
  have hf := (elevenTest (b.cell i) (by have := b.lo; omega : 22 ≤ b.base+1) hn' hc hu).trans
    (Slice.clip_charge (b:=b) (i:=i) hh.pos hu)
  refine le_of_mul_le_mul_left ?_ (loss_pos N)
  refine le_trans (mul_le_mul_of_nonneg_left hf (loss_pos N).le) ?_
  rw [mul_left_comm (loss N) ((b.cell i).b/4)]
  have hhp := (b.cell i).bpos
  refine (mul_le_mul_of_nonneg_left ((h.frame hi).net hh) (by positivity)).trans ?_
  have h₁ := mul_le_mul_of_nonneg_left (price hd hb)
    (by positivity : (0:ℝ) ≤ (N:ℝ) * ((score N:ℝ)/15))
  have h₂ := mul_le_mul_of_nonneg_left hv
    (by positivity : (0:ℝ) ≤ ((m:ℝ)/1000000)*(N:ℝ)/6)
  change _ ≤ loss N * (((m:ℝ)/1000000)*((N:ℝ)*V N (exp (b.z/16))/6))
  rw [h.align]
  linarith only [h₁,h₂]
end SignedReflection.Reciprocal.Micro.Joint.Ext
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Ext
def b24 : Slice := ⟨23,40,121,by decide,by decide⟩
theorem packet24 : Packet d24 b24 1924 409 fee coeff J484 := by
  exact ⟨by decide,by decide +kernel,by decide,by decide,by decide,by decide,sieve484,verified24⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 32768 in
theorem paid24 : ∀ i : Fin 16, bill b24 i.val J484 (ChenLoghat.bounds24 i.val) 9 32 := by
  unfold bill
  decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Ext
namespace ChenLoghat
open Real SpectralChen.Intervals.Rows SignedReflection.Reciprocal.Micro
open SignedReflection.Reciprocal.Micro.Joint SignedReflection.Reciprocal.Micro.Joint.Ext
theorem reflected24 {N i : ℕ} (hn : 4 ≤ N) (hi : i < 16)
    (hl : 23+(i:ℝ)/16 ≤ log N) (hu : log N ≤ 23+((i:ℝ)+1)/16) :
    (∑ p ∈ SpectralChen.Intervals.Rows.rows .first N (exp (40/16)), ChenLoghat.weight N p * triples (exp (121/16)) (N-p) / 2) ≤
      ((bounds24 i:ℝ)/1000000) * B .first N (exp (40/16)) := by
  have hv : ((↑(9:ℕ):ℝ)/(↑(32:ℕ):ℝ))*((score N:ℝ)/15) ≤
      Eleven.loss N * V N (exp ((b24.z:ℝ)/16)) := by
    have hx := Eleven.v23 N
    norm_num [b24] at hx ⊢
    exact hx
  have hh := packet24.reflection hn hi (by decide) (paid24 ⟨i,hi⟩) hv
  dsimp [b24] at hh
  exact hh hl hu
end ChenLoghat
end
end
