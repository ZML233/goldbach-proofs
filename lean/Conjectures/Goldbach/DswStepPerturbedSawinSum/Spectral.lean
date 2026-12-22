import Conjectures.Goldbach.TgfqtShort.SymmetricPowers
import Mathlib
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Traces

/- Nuclear -/
section
open Finset Filter Dwork TgfqtShortProof
open scoped Classical Topology
noncomputable section
namespace Fruit.Nuclear

variable {p d : ℕ} [Fact p.Prime]
variable {I : Type} [Fintype I] [DecidableEq I]

/- c = 1 uses base p.  c = 2 uses base sqrt p and measures half steps. -/
def mass (c L : ℕ) (B : ℕ → ℕ) : ℕ :=
  ∑ a ∈ range L, B a * (L - c * a)

def Counts (c L : ℕ) (B : ℕ → ℕ) (h : I → ℕ) : Prop :=
  ∀ a, c * a < L → (univ.filter fun i => h i = a).card ≤ B a

omit [DecidableEq I] in
lemma mass_le {c L : ℕ} {B : ℕ → ℕ} {h : I → ℕ}
    (hc : 1 ≤ c) (hb : Counts c L B h) :
    ∑ i, (L - c * h i) ≤ mass c L B := by
  have expand (i : I) : L - c * h i =
      ∑ a ∈ range L, if h i = a then L - c * a else 0 := by
    by_cases hi : h i < L
    · rw [sum_eq_single_of_mem (h i) (mem_range.mpr hi)]
      · simp
      · exact fun a _ ha => ite_eq_right (Ne.symm ha)
    have hi' := Nat.le_mul_of_pos_left (h i) hc
    rw [Nat.sub_eq_zero_of_le (by omega)]
    symm
    exact sum_eq_zero fun a ha => ite_eq_right (by have := mem_range.mp ha; omega)
  unfold mass
  conv_lhs => arg 2; ext i; rw [expand i]
  rw [sum_comm]
  apply sum_le_sum
  intro a _
  rw [← sum_filter, sum_const, smul_eq_mul]
  by_cases ha : c * a < L
  · exact Nat.mul_le_mul_right _ (hb a ha)
  · simp [Nat.sub_eq_zero_of_le (le_of_not_gt ha)]

lemma series_bound {S R : ℝ} (hs : 1 ≤ S) (hr : 0 < R)
    (M : Matrix I I ℂ_[p]) (e : I → ℕ)
    (he : ∀ i j, ‖M i j‖ * R ≤ S ^ e i) :
    capSeries (finiteZeta M) R (S ^ ∑ i, e i) := by
  have hs' := zero_lt_one.trans_le hs
  intro k
  dsimp only
  rw [finiteZeta_coeff]
  refine norm_sum_mul_le (by positivity) (by positivity) fun T _ => ?_
  split
  · rename_i ht
    subst k
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hd := weighted_det (I := T) (w := fun _ => 1)
      (b := fun i => S ^ e i.val)
      (M := M.submatrix (Subtype.val : T → I) Subtype.val)
      (fun _ => zero_lt_one) (fun _ => by positivity) hr
      (fun i j => by simpa only [Matrix.submatrix_apply, mul_one] using he i.val j.val)
    rw [Fintype.card_coe, ← Finset.prod_subtype T (fun i => Iff.rfl)
      (fun i => S ^ e i), Finset.prod_pow_eq_pow_sum] at hd
    exact hd.trans (pow_le_pow_right₀ hs (sum_le_sum_of_subset (subset_univ T)))
  · rw [norm_zero, zero_mul]
    positivity

omit [Fact p.Prime] in
lemma row_cost {S x : ℝ} {c L a : ℕ} (hs : 1 ≤ S) (hc : S ^ c = (p : ℝ))
    (hx : x * (p : ℝ)^a ≤ 1) (hx' : 0 ≤ x) :
    x * S^L ≤ S^(L - c*a) := by
  have hp := zero_lt_one.trans_le hs
  calc
    x * S^L ≤ x * S^(c*a + (L - c*a)) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by omega)) hx'
    _ ≤ S^(L - c*a) := by
      rw [pow_add, pow_mul, hc, ← mul_assoc]
      exact mul_le_of_le_one_left (by positivity) hx

variable [NeZero d]

def Normalized (h : ZMod d → I → ℕ) (F : ZMod d → Matrix I I ℂ_[p]) : Prop :=
  ∀ t i j, ‖F t i j‖ * (p : ℝ)^(h (t+1) i) ≤ 1

def orbitTrace (F : ZMod d → Matrix I I ℂ_[p]) (n : ℕ) : ℂ_[p] :=
  (forward (fun t => F t) (d*n)).trace

theorem period_series {S : ℝ} {c L : ℕ} {B : ℕ → ℕ}
    (hs : 1 ≤ S) (hc : 1 ≤ c) (hp : S ^ c = (p : ℝ))
    {h : ZMod d → I → ℕ} {F : ZMod d → Matrix I I ℂ_[p]}
    (hf : Normalized h F) (hb : ∀ t, Counts c L B (h t)) :
    ∃ G : PS ℂ_[p], IsZeta (fun n => -orbitTrace F n) G ∧
      capSeries G ((S^d)^L) ((S^d)^mass c L B) := by
  have hs' := zero_lt_one.trans_le hs
  refine ⟨sampleZeta (finiteZeta (cycleMatrix F)) d,
    signed_trace_zeta (T := orbitTrace F) _ (NeZero.pos d) ?_ ?_, ?_⟩
  · intro k hk
    rw [cycle_trace, ite_eq_right hk]
  · intro k _
    rw [cycle_trace, ite_eq_left (dvd_mul_right _ _)]
    rfl
  let e (i : ZMod d × I) := L - c * h i.1 i.2
  have hsum : ∑ i, e i ≤ d * mass c L B := by
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ _t : ZMod d, mass c L B := sum_le_sum fun t _ => mass_le hc (hb t)
      _ = _ := by rw [sum_const, card_univ, ZMod.card, smul_eq_mul]
  have hrow (i j : ZMod d × I) : ‖cycleMatrix F i j‖ * S^L ≤ S^e i := by
    obtain ⟨a,i⟩ := i
    obtain ⟨b,j⟩ := j
    simp only [cycleMatrix, Matrix.of_apply, e]
    split
    · subst a
      exact row_cost hs hp (hf b i j) (norm_nonneg _)
    · rw [norm_zero, zero_mul]
      positivity
  have hcap := series_bound hs (by positivity : 0 < S^L) (cycleMatrix F) e hrow
  intro k
  simp only [sampleZeta, PowerSeries.coeff_mk]
  rw [← pow_mul S d L, Nat.mul_comm d L, pow_mul S L d, ← pow_mul, ← pow_mul S d]
  exact (hcap (d*k)).trans (pow_le_pow_right₀ hs hsum)

/- A finite model is allowed to change its dimension with the cutoff. -/
def Period (p d : ℕ) [Fact p.Prime] [NeZero d] (c L : ℕ) (B : ℕ → ℕ)
    (T : ℕ → ℂ_[p]) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J)
    (h : ZMod d → J → ℕ) (F : ZMod d → Matrix J J ℂ_[p]),
    Normalized h F ∧ (∀ t, Counts c L B (h t)) ∧ ∀ n, 1 ≤ n → T n = orbitTrace F n

lemma Period.series {S : ℝ} {c L : ℕ} {B : ℕ → ℕ} {T : ℕ → ℂ_[p]}
    (hm : Period p d c L B T) (hs : 1 ≤ S) (hc : 1 ≤ c) (hp : S ^ c = (p : ℝ)) :
    ∃ G : PS ℂ_[p], IsZeta (fun n => -T n) G ∧
      capSeries G ((S^d)^L) ((S^d)^mass c L B) := by
  obtain ⟨J,_,_,h,F,hf,hb,he⟩ := hm
  obtain ⟨G,hG,hcap⟩ := period_series hs hc hp hf hb
  have hl : logs (fun n => -T n) = logs (fun n => -orbitTrace F n) := by
    ext n
    rw [logs_coeff, logs_coeff]
    split
    · rfl
    · rw [he n (by omega)]
  exact ⟨G,⟨hG.1,by rw [hl,hG.2]⟩,hcap⟩

theorem capped_of_periods {S : ℝ} {c L : ℕ} {B : ℕ → ℕ} {T : ℕ → ℂ_[p]}
    (hs : 1 ≤ S) (hc : 1 ≤ c) (hp : S ^ c = (p : ℝ))
    (E O : ℕ → ℕ → ℂ_[p])
    (he : ∀ N, Period p d c L B (E N)) (ho : ∀ N, Period p d c L B (O N))
    (ht : ∀ n, 1 ≤ n → Tendsto (fun N => E N n - O N n) atTop (𝓝 (T n))) :
    capped T ((S^d)^L) ((S^d)^mass c L B) := by
  refine ⟨fun N n => -O N n, fun N n => -E N n, ?_, ?_⟩
  · intro n hn
    simp only [neg_sub_neg]
    exact ht n hn
  · intro N
    obtain ⟨G,hG,hg⟩ := (ho N).series hs hc hp
    obtain ⟨H,hH,hh⟩ := (he N).series hs hc hp
    exact ⟨G,H,hG,hH,hg,hh⟩

lemma relax {T : ℕ → ℂ_[p]} {R A R' A' : ℝ}
    (ht : capped T R A) (hr : 0 ≤ R') (hr' : R' ≤ R) (ha : A ≤ A') :
    capped T R' A' := by
  have lower {G : PS ℂ_[p]} (h : capSeries G R A) : capSeries G R' A' := by
    intro n
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hr' n)
      (norm_nonneg _)).trans ((h n).trans ha)
  obtain ⟨U,V,hl,h⟩ := ht
  refine ⟨U,V,hl,fun N => ?_⟩
  obtain ⟨G,H,hG,hH,hg,hh⟩ := h N
  exact ⟨G,H,hG,hH,lower hg,lower hh⟩

lemma prime_base (p : ℕ) [Fact p.Prime] : 1 < (p : ℝ) := by
  exact_mod_cast (Fact.out : p.Prime).one_lt

lemma sqrt_base (p : ℕ) [Fact p.Prime] : 1 ≤ Real.sqrt p :=
  Real.one_le_sqrt.mpr (prime_base p).le

theorem descent_radius {T : ℕ → ℂ_[p]} {s K : ℕ} {B : ℕ → ℕ}
    (ht : capped T ((Real.sqrt p ^ d)^(s+3))
      ((Real.sqrt p ^ d)^mass 2 (s+3) B))
    (hb : mass 2 (s+3) B ≤ (s+3)*K) :
    capped T ((Real.sqrt p ^ d)^(s+3)) (((Real.sqrt p ^ d)^(s+3))^K) := by
  have hs := sqrt_base p
  apply relax ht (by positivity) le_rfl
  rw [← pow_mul (Real.sqrt p ^ d) (s+3) K]
  exact pow_le_pow_right₀ (one_le_pow₀ hs) hb

theorem integer_radius {T : ℕ → ℂ_[p]} {s K L : ℕ} {B : ℕ → ℕ}
    (ht : capped T (((p : ℝ) ^ d)^L) (((p : ℝ) ^ d)^mass 1 L B))
    (hl : s+3 ≤ 2*L) (hb : 2 * mass 1 L B ≤ (s+3)*K) :
    capped T ((Real.sqrt p ^ d)^(s+3)) (((Real.sqrt p ^ d)^(s+3))^K) := by
  have hs := one_le_pow₀ (n := d) (sqrt_base p)
  have hq : (p : ℝ)^d = (Real.sqrt p ^ d)^2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt (by positivity)]
  rw [hq, ← pow_mul _ 2 L, ← pow_mul _ 2 (mass 1 L B)] at ht
  apply relax ht (by positivity) (pow_le_pow_right₀ hs hl)
  rw [← pow_mul (Real.sqrt p ^ d) (s+3) K]
  exact pow_le_pow_right₀ hs hb

theorem sqrt_periods {s K : ℕ} {B : ℕ → ℕ} {T : ℕ → ℂ_[p]}
    (E O : ℕ → ℕ → ℂ_[p])
    (he : ∀ N, Period p d 2 (s+3) B (E N))
    (ho : ∀ N, Period p d 2 (s+3) B (O N))
    (ht : ∀ n, 1 ≤ n → Tendsto (fun N => E N n - O N n) atTop (𝓝 (T n)))
    (hb : mass 2 (s+3) B ≤ (s+3)*K) :
    capped T ((Real.sqrt p ^ d)^(s+3)) (((Real.sqrt p ^ d)^(s+3))^K) :=
  descent_radius (capped_of_periods (sqrt_base p) (by decide : 1 ≤ 2)
    (Real.sq_sqrt (by positivity)) E O he ho ht) hb

end Fruit.Nuclear
end
end

/- NuclearQuotient -/
section
open Finset Module Dwork TgfqtShortProof
open scoped Classical
noncomputable section
namespace Fruit.Nuclear

section Columns

variable {K X Y : Type} [NontriviallyNormedField K]
variable [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
variable {I : Type} [Fintype I] [DecidableEq I]

/- Open balls, their images under quotient maps and their preimages
   under coordinate embeddings all satisfy these three rules. -/
structure Disk (K : Type) [NontriviallyNormedField K] (X : Type)
    [AddCommGroup X] [Module K X] where
  mem : X → Prop
  zero : mem 0
  add : ∀ {x y}, mem x → mem y → mem (x+y)
  scale : ∀ {c : K} {x}, ‖c‖ ≤ 1 → mem x → mem (c • x)

def Disk.image (D : Disk K X) (f : X →ₗ[K] Y) : Disk K Y where
  mem y := ∃ x, D.mem x ∧ f x = y
  zero := ⟨0,D.zero,map_zero f⟩
  add := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y,D.add hx hy,map_add f x y⟩
  scale := by
    rintro c _ hc ⟨x,hx,rfl⟩
    exact ⟨c • x,D.scale hc hx,map_smul f c x⟩

def Disk.preimage (D : Disk K Y) (f : X →ₗ[K] Y) : Disk K X where
  mem x := D.mem (f x)
  zero := by rw [map_zero]; exact D.zero
  add := by
    intro x y hx hy
    rw [map_add]
    exact D.add hx hy
  scale := by
    intro c x hc hx
    rw [map_smul]
    exact D.scale hc hx

omit [Fintype I] [DecidableEq I] in
lemma Disk.sum (D : Disk K X) (s : Finset I) (u : I → X)
    (hu : ∀ i ∈ s, D.mem (u i)) : D.mem (∑ i ∈ s, u i) := by
  induction s using Finset.induction_on with
  | empty => simpa using D.zero
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact D.add (hu i (mem_insert_self _ _))
      (ih fun j hj => hu j (mem_insert_of_mem hj))

omit [Fintype I] [DecidableEq I] in
lemma unit_relation (s : Finset I) (a : I → X) [FiniteDimensional K X]
    (h : finrank K X < s.card) :
    ∃ k ∈ s, ∃ c : I → K, c k = 1 ∧ (∀ i ∈ s, ‖c i‖ ≤ 1) ∧ ∑ i ∈ s, c i • a i = 0 := by
  have hl : ¬LinearIndepOn K a s := by
    intro hi
    have hc : Fintype.card s ≤ finrank K X :=
      (show LinearIndependent K (fun i : s => a i.val) from hi).fintype_card_le_finrank
    rw [Fintype.card_coe] at hc
    exact h.not_ge hc
  obtain ⟨u,hu,i,hi,hne⟩ := not_linearIndepOn_finset_iff.mp hl
  obtain ⟨k,hk,hm⟩ := s.exists_max_image (fun j => ‖u j‖) ⟨i,hi⟩
  have hpos := (norm_pos_iff.mpr hne).trans_le (hm i hi)
  refine ⟨k,hk,fun j => u j / u k,div_self (norm_pos_iff.mp hpos),?_,?_⟩
  · intro j hj
    rw [norm_div]
    exact (div_le_one hpos).mpr (hm j hj)
  · simp_rw [div_eq_mul_inv,mul_comm _ (u k)⁻¹,mul_smul]
    rw [← Finset.smul_sum,hu,smul_zero]

def column (M : Matrix I I K) (j : I) : I → K := fun i => M i j

lemma replace_column (s : Finset I) (M : Matrix I I K) (c : I → K)
    (k : I) (hk : k ∈ s) (hc : c k = 1) (r : K) :
    (M.updateCol k (r • ∑ j ∈ s, c j • column M j)).det = r * M.det := by
  let d := fun i => if i ∈ s then c i else 0
  have he : (∑ j ∈ s, c j • column M j) = fun i => ∑ j, d j • M i j := by
    funext i
    simp [d,Finset.sum_apply,column]
  rw [Matrix.det_updateCol_smul,he,Matrix.det_updateCol_sum]
  simp [d,hk,hc]

/- A relation among the active low parts produces a new column already
   in the next disk after multiplication by r.  Retire this column. -/
set_option maxHeartbeats 1000000 in
theorem reduce_columns (D : Disk K Y) (L : Submodule K Y) [FiniteDimensional K L]
    (g : (I → K) →ₗ[K] Y) (a : I → L) {b : ℕ} (hb : finrank K L ≤ b)
    {r : K} (hr : 1 ≤ ‖r‖) (s : Finset I) (M : Matrix I I K)
    (hm : ∀ i, D.mem (g (column M i)))
    (he : ∀ i ∈ s, D.mem (r • (g (column M i) - (a i : Y)))) :
    ∃ N : Matrix I I K, (∀ i, D.mem (g (column N i))) ∧
      ‖M.det‖ * ‖r‖^s.card ≤ ‖N.det‖ * ‖r‖^b := by
  induction s using Finset.strongInductionOn generalizing M
  rename_i s ih
  by_cases hs : s.card ≤ b
  · exact ⟨M,hm,mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hs) (norm_nonneg _)⟩
  obtain ⟨k,hk,c,hc,hu,hz⟩ := unit_relation s a (lt_of_le_of_lt hb (not_le.mp hs))
  let v := r • ∑ j ∈ s, c j • column M j
  let M' := M.updateCol k v
  have hdet : M'.det = r * M.det := replace_column s M c k hk hc r
  have hcol (i) (hi : i ≠ k) : column M' i = column M i := by
    funext j
    exact Matrix.updateCol_ne hi
  have hv : D.mem (g v) := by
    have hzero : ∑ j ∈ s, c j • (a j : Y) = 0 := by
      simpa only [map_sum,map_smul,map_zero,Submodule.subtype_apply] using
        congrArg L.subtype hz
    have hv' : g v = ∑ j ∈ s, c j • (r • (g (column M j) - (a j : Y))) := by
      unfold v
      rw [map_smul,map_sum]
      have hswap (j) (y : Y) : c j • r • y = r • c j • y := smul_comm _ _ _
      simp_rw [map_smul,hswap,smul_sub]
      rw [sum_sub_distrib,← Finset.smul_sum,← Finset.smul_sum,hzero,smul_zero,sub_zero]
    rw [hv']
    exact D.sum _ _ fun i hi => D.scale (hu i hi) (he i hi)
  have hM' (i) : D.mem (g (column M' i)) := by
    by_cases hi : i = k
    · subst i
      have hh : column M' k = v := by funext j; exact Matrix.updateCol_self
      rw [hh]
      exact hv
    rw [hcol i hi]
    exact hm i
  obtain ⟨N,hN,hle⟩ := ih (s.erase k) (erase_ssubset hk) M' hM' (by
    intro i hi
    rw [hcol i (mem_erase.mp hi).1]
    exact he _ (mem_erase.mp hi).2)
  refine ⟨N,hN,?_⟩
  rw [hdet,norm_mul] at hle
  calc
    _ = ‖r‖ * ‖M.det‖ * ‖r‖^(s.erase k).card := by
      rw [show s.card = (s.erase k).card + 1 from (card_erase_add_one hk).symm,pow_succ]
      ring
    _ ≤ _ := hle

def Disk.step (D E : Disk K (I → K)) (r : K) (b : ℕ) : Prop :=
  ∀ M : Matrix I I K, (∀ i, D.mem (column M i)) →
    ∃ N : Matrix I I K, (∀ i, E.mem (column N i)) ∧
      ‖M.det‖ * ‖r‖^(Fintype.card I) ≤ ‖N.det‖ * ‖r‖^b

theorem step_of_low (D : Disk K (I → K)) (E : Disk K Y)
    (g : (I → K) →ₗ[K] Y) (L : Submodule K Y) [FiniteDimensional K L]
    {b : ℕ} (hb : finrank K L ≤ b) {r : K} (hr : 1 ≤ ‖r‖)
    (h : ∀ x, D.mem x → E.mem (g x) ∧ ∃ a : L, E.mem (r • (g x - (a : Y)))) :
    D.step (E.preimage g) r b := by
  intro M hm
  choose a ha using fun i => (h _ (hm i)).2
  simpa only [Finset.card_univ,Disk.preimage] using reduce_columns E L g a hb hr univ M
    (fun i => (h _ (hm i)).1) (fun i _ => ha i)

end Columns

section Volume

variable {K : Type} [NontriviallyNormedField K]
variable {I : Type} [Fintype I] [DecidableEq I]
variable {r : K} {b d : ℕ} {D E F : Disk K (I → K)}

/- Keep all phases in the initial coordinates.  Only the initial
   disk needs boundedness and a nonsingular frame. -/
def Disk.travel (D E : Disk K (I → K)) (r : K) (b d : ℕ) : Prop :=
  ∀ M : Matrix I I K, (∀ i, D.mem (column M i)) →
    ∃ N : Matrix I I K, (∀ i, E.mem (column N i)) ∧
      ‖M.det‖ * (‖r‖^d)^(Fintype.card I) ≤ ‖N.det‖ * (‖r‖^d)^b

theorem Disk.stationary (D : Disk K (I → K)) (r : K) (b : ℕ) :
    D.travel D r b 0 := by
  intro M hM
  exact ⟨M,hM,by simp⟩

theorem Disk.travel.next (h : D.travel E r b d) (hs : E.step F r b) :
    D.travel F r b (d+1) := by
  intro M hm
  obtain ⟨N,hn,hMN⟩ := h M hm
  obtain ⟨P,hp,hNP⟩ := hs N hn
  refine ⟨P,hp,?_⟩
  rw [pow_succ,mul_pow,mul_pow]
  calc
    _ = ‖M.det‖ * (‖r‖^d)^(Fintype.card I) * ‖r‖^(Fintype.card I) := by ring
    _ ≤ ‖N.det‖ * (‖r‖^d)^b * ‖r‖^(Fintype.card I) :=
      mul_le_mul_of_nonneg_right hMN (by positivity)
    _ = ‖N.det‖ * ‖r‖^(Fintype.card I) * (‖r‖^d)^b := by ring
    _ ≤ ‖P.det‖ * ‖r‖^b * (‖r‖^d)^b := mul_le_mul_of_nonneg_right hNP (by positivity)
    _ = _ := by ring

theorem Disk.travel_of_steps (A : ℕ → Disk K (I → K))
    (h : ∀ t < d, (A t).step (A (t+1)) r b) : (A 0).travel (A d) r b d := by
  induction d with
  | zero => exact Disk.stationary _ _ _
  | succ d ih =>
    exact (ih fun i hi => h i (Nat.lt_succ_of_lt hi)).next (h d (Nat.lt_succ_self _))

def Disk.volumes (D : Disk K (I → K)) : Set ℝ :=
  {x | ∃ M : Matrix I I K, (∀ i, D.mem (column M i)) ∧ x = ‖M.det‖}

def Disk.regular (D : Disk K (I → K)) : Prop :=
  BddAbove D.volumes ∧ ∃ v ∈ D.volumes, 0 < v

lemma volume_le {s : Set ℝ} (hb : BddAbove s) (hp : ∃ v ∈ s, 0 < v)
    {a b : ℝ} (hb' : 0 ≤ b) (h : ∀ x ∈ s, ∃ y ∈ s, x*a ≤ y*b) : a ≤ b := by
  obtain ⟨v,hv,hv'⟩ := hp
  have hc : 0 < sSup s := hv'.trans_le (le_csSup hb hv)
  by_contra! hba
  have ha := hb'.trans_lt hba
  have hbound : sSup s ≤ sSup s * b / a := by
    refine csSup_le ⟨v,hv⟩ fun x hx => (le_div_iff₀ ha).mpr ?_
    obtain ⟨y,hy,hle⟩ := h x hx
    exact hle.trans (mul_le_mul_of_nonneg_right (le_csSup hb hy) hb')
  exact (mul_lt_mul_of_pos_left hba hc).not_ge ((le_div_iff₀ ha).mp hbound)

theorem Disk.travel.det (h : D.travel E r b d) (hd : D.regular)
    (U : Matrix I I K) (hu : ∀ x, E.mem x → D.mem (U.mulVec x)) :
    ‖U.det‖ * (‖r‖^d)^(Fintype.card I) ≤ (‖r‖^d)^b := by
  refine volume_le hd.1 hd.2 (by positivity) ?_
  rintro _ ⟨M,hm,rfl⟩
  obtain ⟨N,hn,hle⟩ := h M hm
  refine ⟨_,⟨U*N,fun i => hu (column N i) (hn i),rfl⟩,?_⟩
  rw [Matrix.det_mul,norm_mul]
  calc
    _ = ‖U.det‖ * (‖M.det‖ * (‖r‖^d)^(Fintype.card I)) := by ring
    _ ≤ ‖U.det‖ * (‖N.det‖ * (‖r‖^d)^b) :=
      mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    _ = _ := by ring

end Volume

section Quotient

variable {p : ℕ} [Fact p.Prime]
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ_[p] X]
variable [NormedAddCommGroup Y] [NormedSpace ℂ_[p] Y]
variable [NormedAddCommGroup Z] [NormedSpace ℂ_[p] Z]
variable {I : Type} [Fintype I] [DecidableEq I]
variable {r : ℂ_[p]} {b d : ℕ}

/- Control volume only on a finite dimensional subspace of a separated
   quotient.  No choice of an orthogonal basis is involved. -/
set_option maxHeartbeats 900000 in
theorem regular_of_norm (D : Disk ℂ_[p] (I → ℂ_[p]))
    (e : (I → ℂ_[p]) →ₗ[ℂ_[p]] Y) (hi : Function.Injective e)
    (he : ∀ x, D.mem x ↔ ‖e x‖ < 1) : D.regular := by
  constructor
  · obtain ⟨C,_,hc⟩ := e.injective_iff_antilipschitz.mp hi
    refine ⟨(C : ℝ)^(Fintype.card I),?_⟩
    rintro _ ⟨M,hm,rfl⟩
    have hentry (i j) : ‖M i j‖ ≤ (C : ℝ) := by
      have h := ZeroHomClass.bound_of_antilipschitz e hc (column M j)
      exact (norm_le_pi_norm (column M j) i).trans
        (h.trans (mul_le_of_le_one_right (by positivity) ((he _).mp (hm j)).le))
    have hd := weighted_det (M := M) (w := fun _ => 1) (b := fun _ => (C : ℝ))
      (fun _ => zero_lt_one) (fun _ => by positivity) zero_lt_one
      (fun i j => by simpa only [mul_one] using hentry i j)
    simpa using hd
  · let A : Matrix I I ℂ_[p] := 1
    let S := ∑ i, ‖e (column A i)‖
    have hS : 0 ≤ S := sum_nonneg fun _ _ => norm_nonneg _
    obtain ⟨c,hc,hl⟩ := NormedField.exists_norm_lt ℂ_[p]
      (show (0:ℝ) < 1 / (S+1) by positivity)
    refine ⟨_,⟨c • A,?_,rfl⟩,?_⟩
    · intro i
      rw [he]
      change ‖e (c • column A i)‖ < 1
      rw [map_smul,norm_smul]
      have hi' : ‖e (column A i)‖ ≤ S :=
        single_le_sum (f := fun j => ‖e (column A j)‖)
          (fun j _ => norm_nonneg _) (mem_univ i)
      exact (mul_le_mul_of_nonneg_left (hi'.trans (by linarith : S ≤ S+1)) hc.le).trans_lt
        ((lt_div_iff₀ (by positivity : 0 < S+1)).mp hl)
    · rw [Matrix.det_smul,norm_mul,norm_pow]
      simp only [A,Matrix.det_one,norm_one,mul_one]
      positivity

def openDisk (p : ℕ) [Fact p.Prime] (Y : Type) [NormedAddCommGroup Y]
    [NormedSpace ℂ_[p] Y] [IsUltrametricDist Y] : Disk ℂ_[p] Y where
  mem y := ‖y‖ < 1
  zero := by simp
  add := fun hx hy => (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
  scale := by
    intro c x hc hx
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans_lt hx

variable [IsUltrametricDist Y] [IsUltrametricDist Z]

def quotientDisk (W : Submodule ℂ_[p] Y) : Disk ℂ_[p] (Y ⧸ W) :=
  (openDisk p Y).image W.mkQ

theorem quotientDisk_mem (W : Submodule ℂ_[p] Y) (x : Y ⧸ W) :
    (quotientDisk W).mem x ↔ ‖x‖ < 1 := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (Submodule.Quotient.norm_mk_le W y).trans_lt hy
  · intro hx
    obtain ⟨y,hy,hle⟩ := Submodule.Quotient.norm_mk_lt x (sub_pos.mpr hx)
    exact ⟨y,show ‖y‖ < 1 by linarith,hy⟩

def Passage (D E : Disk ℂ_[p] X) (r : ℂ_[p]) (b : ℕ) : Prop :=
  ∀ (n : ℕ) (e : (Fin n → ℂ_[p]) →ₗ[ℂ_[p]] X), (D.preimage e).step (E.preimage e) r b

/- The maps j and k encode the products from phase zero.
   The low truncation may depend on the chosen lift. -/
theorem quotient_passage {W : Submodule ℂ_[p] Y} {V : Submodule ℂ_[p] Z}
    (j : X →ₗ[ℂ_[p]] (Y ⧸ W)) (k : X →ₗ[ℂ_[p]] (Z ⧸ V))
    (L : Submodule ℂ_[p] (Z ⧸ V)) [FiniteDimensional ℂ_[p] L]
    (hb : finrank ℂ_[p] L ≤ b) (hr : 1 ≤ ‖r‖)
    (F : Y →ₗ[ℂ_[p]] Z) (hf : ∀ y, ‖F y‖ ≤ ‖y‖)
    (hk : ∀ x y, W.mkQ y = j x → V.mkQ (F y) = k x)
    (hl : ∀ y, ∃ w, V.mkQ w ∈ L ∧ ‖r‖ * ‖F y - w‖ ≤ ‖y‖) :
    Passage ((quotientDisk W).preimage j) ((quotientDisk V).preimage k) r b := by
  intro n e
  apply step_of_low (((quotientDisk W).preimage j).preimage e)
    (quotientDisk V) (k.comp e) L hb hr
  rintro x ⟨y,hy,hx⟩
  have hy' : ‖y‖ < 1 := hy
  have hxy : V.mkQ (F y) = (k.comp e) x := hk (e x) y hx
  obtain ⟨w,hw,hsmall⟩ := hl y
  refine ⟨⟨F y,(hf y).trans_lt hy',hxy⟩,⟨V.mkQ w,hw⟩,r • (F y - w),?_,?_⟩
  · change ‖r • (F y - w)‖ < 1
    rw [norm_smul]
    exact hsmall.trans_lt hy'
  · rw [map_smul,map_sub,hxy]

def HasBudget (T : X →ₗ[ℂ_[p]] X) (R : ℝ) (b : ℕ) : Prop :=
  ∀ (n : ℕ) (e : (Fin n → ℂ_[p]) →ₗ[ℂ_[p]] X), Function.Injective e →
    ∀ U : Matrix (Fin n) (Fin n) ℂ_[p], (∀ x, T (e x) = e (U.mulVec x)) →
      ‖U.det‖ * R^n ≤ R^b

theorem quotient_budget {W : Submodule ℂ_[p] Y} [IsClosed (W : Set Y)]
    (T : (Y ⧸ W) →ₗ[ℂ_[p]] (Y ⧸ W)) (A : ℕ → Disk ℂ_[p] (Y ⧸ W))
    (h0 : A 0 = quotientDisk W)
    (hs : ∀ t < d, Passage (A t) (A (t+1)) r b)
    (hend : ∀ x, (A d).mem x → (quotientDisk W).mem (T x)) :
    HasBudget T (‖r‖^d) b := by
  intro n e hi U hu
  have ht := Disk.travel_of_steps (fun i => (A i).preimage e)
    (d := d) (r := r) (b := b) (fun t h => hs t h n e)
  rw [h0] at ht
  have hd : ((quotientDisk W).preimage e).regular :=
    regular_of_norm _ e hi (fun x => quotientDisk_mem W (e x))
  have hn := ht.det hd U (fun x hx => by
    change (quotientDisk W).mem (e (U.mulVec x))
    rw [← hu]
    exact hend _ hx)
  simpa only [Fintype.card_fin] using hn

section Weighted

variable {J L : Type} {w : J → PosReal} {v : L → PosReal}
variable {F : WeightedC0 p J w →L[ℂ_[p]] WeightedC0 p L v}

theorem weighted_tail (s : Finset L) {R : ℝ} (hr : 0 < R)
    (ht : ∀ i ∉ s, rowSup F i * R ≤ 1) (x : WeightedC0 p J w) :
    ‖F x - truncProj s (F x)‖ ≤ (1/R) * ‖x‖ := by
  have hh := norm_sub_truncProj_comp_le s F (show 0 ≤ 1/R by positivity)
    (fun i hi => (le_div_iff₀ hr).mpr (ht i hi))
  exact ((F - (truncProj s).comp F).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right hh (norm_nonneg _))

theorem weighted_passage {W : Submodule ℂ_[p] (WeightedC0 p J w)}
    {V : Submodule ℂ_[p] (WeightedC0 p L v)}
    (j : X →ₗ[ℂ_[p]] (WeightedC0 p J w ⧸ W))
    (k : X →ₗ[ℂ_[p]] (WeightedC0 p L v ⧸ V))
    (s : Finset L) (hr : 1 ≤ ‖r‖)
    (hc : ∀ i, rowSup F i ≤ 1) (ht : ∀ i ∉ s, rowSup F i * ‖r‖ ≤ 1)
    (hk : ∀ x y, W.mkQ y = j x → V.mkQ (F y) = k x)
    (B : Submodule ℂ_[p] (WeightedC0 p L v ⧸ V)) [FiniteDimensional ℂ_[p] B]
    (hb : finrank ℂ_[p] B ≤ b) (hB : ∀ y, V.mkQ (truncProj s y) ∈ B) :
    Passage ((quotientDisk W).preimage j) ((quotientDisk V).preimage k) r b := by
  refine quotient_passage j k B hb hr F.toLinearMap ?_ hk ?_
  · intro y
    exact (F.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg _)
      (norm_le_of_forall_rowSup_le zero_le_one hc))
  · intro y
    refine ⟨truncProj s (F y),hB _,?_⟩
    have hp := zero_lt_one.trans_le hr
    have h := mul_le_mul_of_nonneg_left (weighted_tail s hp ht y) hp.le
    rwa [← mul_assoc,mul_one_div,div_self hp.ne',one_mul] at h

end Weighted

end Quotient

end Fruit.Nuclear
end
end

/- NuclearExact -/
section
open Module
open scoped Classical
noncomputable section
namespace Fruit.Nuclear

variable {K X Y : Type} [NontriviallyNormedField K]
variable [NormedAddCommGroup X] [NormedSpace K X]
variable [NormedAddCommGroup Y] [NormedSpace K Y]
variable {T : X →L[K] X} {V : Y →L[K] Y} {f : X →ₗ[K] Y} {z : K}

lemma intertwine_power (hf : ∀ x, f (T x) = V (f x)) (z : K) (n : ℕ) (x : X) :
    f (((1-z • T)^n) x) = ((1-z • V)^n) (f x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp]
    simp only [sub_apply,smul_apply,one_apply_eq_self,map_sub,map_smul,hf,ih]

lemma Root.map {x : X} (hx : Root T z x) (hf : ∀ v, f (T v) = V (f v)) :
    Root V z (f x) := by
  obtain ⟨n,hn⟩ := hx
  exact ⟨n,by rw [← intertwine_power hf,hn,map_zero]⟩

lemma root_of_injective {x : X} (hi : Function.Injective f)
    (hf : ∀ v, f (T v) = V (f v)) (hx : Root V z (f x)) : Root T z x := by
  obtain ⟨n,hn⟩ := hx
  refine ⟨n,hi ?_⟩
  rw [intertwine_power hf,hn,map_zero]

lemma FixedKernel.unique {n : ℕ} (hn : FixedKernel (1-z • T) n)
    {x y w : X} (hx : Root T z x) (hy : Root T z y)
    (he : x - y = ((1-z • T)^n) w) : x = y := by
  have h : x-y ∈ roots T z := (roots T z).sub_mem hx hy
  rw [hn.roots_eq,he] at h
  change ((1-z • T)^n) (((1-z • T)^n) w) = 0 at h
  rw [← mul_apply_eq_comp,← pow_add] at h
  exact sub_eq_zero.mp (he.trans (hn.lower h))

/- This works for the image of any intertwiner, even with nonclosed range. -/
theorem root_lift (ht : Resolved T z) (hv : Resolved V z)
    (hf : ∀ x, f (T x) = V (f x)) {y : Y} (hs : ∃ x, f x = y) (hy : Root V z y) :
    ∃ x, Root T z x ∧ f x = y := by
  obtain ⟨_,_,_,hp⟩ := ht
  obtain ⟨_,n,hn,_⟩ := hv
  obtain ⟨P,hP⟩ := hp n
  obtain ⟨x,rfl⟩ := hs
  obtain ⟨hr,w,hw⟩ := hP x
  refine ⟨P x,hr,(hn.unique hy (hr.map hf) (w := f w) ?_).symm⟩
  rw [← map_sub,hw,intertwine_power hf]

/- One continuous projection commutes with every endomorphism of the
   original operator and preserves every resolved incoming image. -/
theorem Resolved.projection (ht : Resolved T z) :
    ∃ P : X →L[K] X, (∀ x, Root T z (P x)) ∧ (∀ x, Root T z x → P x = x) ∧
      (∀ F : X →ₗ[K] X, (∀ x, F (T x) = T (F x)) → ∀ x, P (F x) = F (P x)) ∧
      (∀ (U : Y →L[K] Y) (D : Y →ₗ[K] X), Resolved U z →
        (∀ y, D (U y) = T (D y)) → ∀ y, ∃ v, Root U z v ∧ P (D y) = D v) := by
  obtain ⟨_,n,hn,hp⟩ := ht
  obtain ⟨P,hP⟩ := hp n
  refine ⟨P,fun x => (hP x).1,?_,?_,?_⟩
  · intro x hx
    obtain ⟨hr,w,hw⟩ := hP x
    exact (hn.unique hx hr hw).symm
  · intro F hf x
    obtain ⟨hr,w,hw⟩ := hP x
    obtain ⟨hr',v,hv⟩ := hP (F x)
    refine hn.unique hr' (hr.map hf) (w := F w-v) ?_
    rw [map_sub,← intertwine_power hf,← hw,map_sub,← hv]
    abel
  · intro U D hu hd y
    obtain ⟨_,_,_,hq⟩ := hu
    obtain ⟨Q,hQ⟩ := hq n
    obtain ⟨hr,w,hw⟩ := hQ y
    obtain ⟨hr',v,hv⟩ := hP (D y)
    refine ⟨Q y,hr,hn.unique hr' (hr.map hd) (w := D w-v) ?_⟩
    rw [map_sub,← intertwine_power hd,← hw,map_sub,← hv]
    abel

theorem root_closure [CompleteSpace K] (ht : Resolved T z)
    (W : Submodule K X) (P : X →L[K] X) (hr : ∀ x, Root T z (P x))
    (hi : ∀ x, Root T z x → P x = x) (hw : ∀ x ∈ W, P x ∈ W)
    {x : X} (hx : Root T z x) (hc : x ∈ closure (W : Set X)) : x ∈ W := by
  let hf := ht.1
  let B := W ⊓ roots T z
  have : FiniteDimensional K B :=
    FiniteDimensional.of_injective (Submodule.inclusion (show B ≤ roots T z from inf_le_right))
      (Submodule.inclusion_injective _)
  have hcl : IsClosed (P ⁻¹' (B : Set X)) := B.isClosed_of_finiteDimensional.preimage P.continuous
  have hsub : (W : Set X) ⊆ P ⁻¹' (B : Set X) := fun y hy => ⟨hw y hy,hr y⟩
  have hp : P x ∈ B := closure_minimal hsub hcl hc
  rw [hi x hx] at hp
  exact hp.1

theorem boundary_closed_at_root [CompleteSpace K] (ht : Resolved T z) (hv : Resolved V z)
    (hf : ∀ x, f (T x) = V (f x)) {y : Y} (hy : Root V z y)
    (hs : y ∈ closure (f.range : Set Y)) :
    ∃ x, Root T z x ∧ f x = y := by
  obtain ⟨P,hr,hi,_,hp⟩ := hv.projection (Y := X)
  refine root_lift ht hv hf (root_closure hv f.range P hr hi ?_ hy hs) hy
  rintro _ ⟨x,rfl⟩
  obtain ⟨w,_,hw⟩ := hp T f ht hf x
  exact ⟨w,hw.symm⟩

/- Apply the character idempotent only after passing to the algebraic
   root space.  Its operator norm does not occur in the estimates. -/
theorem character_boundary [CompleteSpace K] (ht : Resolved T z) (hv : Resolved V z)
    (D : Y →ₗ[K] X) (hd : ∀ x, D (V x) = T (D x))
    (e : X →L[K] X) (a : Y →ₗ[K] Y) (he : ∀ y, e (D y) = D (a y))
    (W : Submodule K X) (hw : ∀ x ∈ W, e x = 0)
    {x : X} (hx : Root T z x) (hi : e x = x)
    (hc : x ∈ closure ((D.range ⊔ W : Submodule K X) : Set X)) :
    ∃ y, Root V z y ∧ D y = x := by
  refine boundary_closed_at_root hv ht hd hx ?_
  rw [← hi]
  have hsub : ((D.range ⊔ W : Submodule K X) : Set X) ⊆
      e ⁻¹' closure (D.range : Set X) := by
    intro u hu
    obtain ⟨v,⟨y,rfl⟩,w,hw',rfl⟩ := Submodule.mem_sup.mp hu
    change e (D y + w) ∈ closure (D.range : Set X)
    rw [map_add,he,hw w hw',add_zero]
    exact subset_closure ⟨a y,rfl⟩
  exact closure_minimal hsub (isClosed_closure.preimage e.continuous) hc

variable [CompleteSpace X] [CompleteSpace Y]

/- Positive degree is exact by solving two strict contractions.
   Neither a closed range nor an equivariant homotopy is required. -/
set_option maxHeartbeats 800000 in
theorem positive_exact (ht : Resolved T z) (hv : Resolved V z)
    (Z : Submodule K X) (D : Y →ₗ[K] X)
    (A : X →L[K] X) (B : Y →L[K] Y) (ha : ‖z • A‖ < 1) (hb : ‖z • B‖ < 1)
    (hZ : ∀ x ∈ Z, T x ∈ Z) (hd : ∀ y, D (V y) = T (D y))
    (hd' : ∀ y, D (B y) = A (D y))
    (he : ∀ x ∈ Z, ∃ y, T x = A x + D y)
    {x : X} (hx : x ∈ Z) (hr : Root T z x) :
    ∃ y, Root V z y ∧ D y = x := by
  refine root_lift hv ht hd ?_ hr
  obtain ⟨n,hn⟩ := hr
  induction n generalizing x with
  | zero =>
    rw [pow_zero,one_apply_eq_self] at hn
    exact ⟨0,by rw [map_zero,hn]⟩
  | succ n ih =>
    rw [pow_succ,mul_apply_eq_comp] at hn
    have hc : (1-z • T) x ∈ Z := Z.sub_mem hx (Z.smul_mem z (hZ x hx))
    obtain ⟨w,hw⟩ := ih hc hn
    obtain ⟨v,hv'⟩ := he x hx
    obtain ⟨y,hy⟩ := (small_sub hb).2 (w+z • v)
    refine ⟨y,(small_sub ha).1 ?_⟩
    have hh := congrArg D hy
    change D (y - z • B y) = D (w+z • v) at hh
    rw [map_sub,map_add,map_smul,map_smul,hd',hw] at hh
    change D y - z • A (D y) = x - z • A x
    change D y - z • A (D y) = x - z • T x + z • D v at hh
    rw [hh,hv',smul_add]
    abel

end Fruit.Nuclear
end
end

/- NuclearSpectrum -/
section
open Finset Module Dwork
open scoped Classical
noncomputable section
namespace Fruit.Nuclear

variable {p : ℕ} [Fact p.Prime]
variable {X : Type} [AddCommGroup X] [Module ℂ_[p] X]
variable {T : Module.End ℂ_[p] X} {b : ℕ} {R : ℝ}

section Finite
variable {Y : Type} [AddCommGroup Y] [Module ℂ_[p] Y]

theorem HasBudget.apply (h : HasBudget T R b) [FiniteDimensional ℂ_[p] Y]
    (e : Y →ₗ[ℂ_[p]] X) (hi : Function.Injective e) (A : Module.End ℂ_[p] Y)
    (he : ∀ x, T (e x) = e (A x)) :
    ‖A.det‖ * R^(finrank ℂ_[p] Y) ≤ R^b := by
  let B := finBasis ℂ_[p] Y
  let U := LinearMap.toMatrix B B A
  have hu (x : Y) : U.mulVec (B.equivFun x) = B.equivFun (A x) :=
    LinearMap.toMatrix_mulVec_repr B B A x
  have hm := h _ (e.comp B.equivFun.symm.toLinearMap)
    (hi.comp B.equivFun.symm.injective) U (by
      intro v
      obtain ⟨x,rfl⟩ := B.equivFun.surjective v
      simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,hu,
        LinearEquiv.symm_apply_apply,he])
  rwa [show U.det = A.det from LinearMap.det_toMatrix B A] at hm

theorem det_of_single_root [FiniteDimensional ℂ_[p] Y]
    (A : Module.End ℂ_[p] Y) (t : ℂ_[p]) (h : ∀ x, x ∈ A.maxGenEigenspace t) :
    A.det = t ^ finrank ℂ_[p] Y := by
  let N := t • (1 : Module.End ℂ_[p] Y) - A
  have hn : IsNilpotent N := by
    have h' : IsNilpotent (A - t • 1) := by
      refine ⟨finrank ℂ_[p] Y,?_⟩
      ext x
      have hx := h x
      rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank,
        Module.End.mem_genEigenspace_nat,LinearMap.mem_ker] at hx
      exact hx
    simpa only [N,neg_sub] using h'.neg
  let B := finBasis ℂ_[p] Y
  have hu : IsNilpotent (LinearMap.toMatrix B B N) :=
    hn.map (LinearMap.toMatrixAlgEquiv B)
  have hc := sub_eq_zero.mp
    (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hu).eq_zero
  rw [LinearMap.charpoly_toMatrix,Fintype.card_fin] at hc
  have he : algebraMap ℂ_[p] (Module.End ℂ_[p] Y) t - N = A := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact sub_sub_cancel _ _
  calc
    _ = N.charpoly.eval t := by rw [LinearMap.eval_charpoly,he]
    _ = _ := by rw [hc,Polynomial.eval_pow,Polynomial.eval_X]

/- A finite invariant space in the quotient at a single reciprocal root.
   Only a lower bound on its dimension is needed. -/
def Witness (T : Module.End ℂ_[p] X) (z : ℂ_[p]) (m : ℕ) : Prop :=
  ∃ (W : Submodule ℂ_[p] X) (_ : FiniteDimensional ℂ_[p] W),
    (∀ x ∈ W, T x ∈ W) ∧ W ≤ T.maxGenEigenspace z⁻¹ ∧ m ≤ finrank ℂ_[p] W

lemma Witness.mono {z : ℂ_[p]} {n m : ℕ} (h : Witness T z m) (h' : n ≤ m) :
    Witness T z n := by
  obtain ⟨W,hf,hT,hW,hm⟩ := h
  exact ⟨W,hf,hT,hW,h'.trans hm⟩

def pieces (T : Module.End ℂ_[p] X) (s : Finset ℂ_[p]) : Submodule ℂ_[p] X :=
  s.sup (fun z => T.maxGenEigenspace z⁻¹)

lemma separate_pieces {z : ℂ_[p]} {s : Finset ℂ_[p]} (hz : z ∉ s) :
    Disjoint (T.maxGenEigenspace z⁻¹) (pieces T s) := by
  apply (T.independent_maxGenEigenspace z⁻¹).mono_right
  refine Finset.sup_le fun w hw => ?_
  have hne : w⁻¹ ≠ z⁻¹ := inv_injective.ne (ne_of_mem_of_not_mem hw hz)
  exact le_iSup_of_le w⁻¹ (le_iSup_of_le hne le_rfl)

def Realized (T : Module.End ℂ_[p] X) (s : Finset ℂ_[p]) (R C : ℝ) : Prop :=
  ∃ (A : Type) (_ : AddCommGroup A) (_ : Module ℂ_[p] A) (_ : FiniteDimensional ℂ_[p] A)
    (j : A →ₗ[ℂ_[p]] X) (U : Module.End ℂ_[p] A),
    Function.Injective j ∧ (∀ x, T (j x) = j (U x)) ∧ (∀ x, j x ∈ pieces T s) ∧
    C ≤ ‖U.det‖ * R^(finrank ℂ_[p] A)

set_option maxHeartbeats 1300000 in
theorem Realized.insert {z : ℂ_[p]} {s : Finset ℂ_[p]} {m : ℕ} {C : ℝ}
    (h : Realized T s R C) (hz : z ∉ s) (hw : Witness T z m)
    (hR : 0 ≤ R) (hg : 1 < ‖z⁻¹‖ * R) :
    Realized T (insert z s) R ((‖z⁻¹‖ * R)^m * C) := by
  obtain ⟨A,hA,hK,hf,j,U,hj,he,hsub,hC⟩ := h
  obtain ⟨W,hW,hT,hgen,hm⟩ := hw
  let V := T.restrict hT
  have hd : V.det = (z⁻¹)^finrank ℂ_[p] W := by
    apply det_of_single_root
    intro x
    obtain ⟨n,hn⟩ := (Module.End.mem_maxGenEigenspace T z⁻¹ x.val).mp (hgen x.property)
    have hpow (k : ℕ) : (((V-z⁻¹ • 1)^k) x : W).val = ((T-z⁻¹ • 1)^k) x.val := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp]
        change T (((V-z⁻¹ • 1)^k) x).val - z⁻¹ • (((V-z⁻¹ • 1)^k) x).val =
          T (((T-z⁻¹ • 1)^k) x.val) - z⁻¹ • (((T-z⁻¹ • 1)^k) x.val)
        rw [ih]
    exact (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨n,Subtype.ext ((hpow n).trans hn)⟩
  let J := W.subtype.coprod j
  refine ⟨W × A,inferInstance,inferInstance,inferInstance,J,V.prodMap U,?_,?_,?_,?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x,y⟩ hxy
    change x.val + j y = 0 at hxy
    have hxy' : x.val = -j y := eq_neg_of_add_eq_zero_left hxy
    have hx : x.val = 0 := by
      have hx' : x.val ∈ pieces T s := hxy'.symm ▸ (pieces T s).neg_mem (hsub y)
      exact (Submodule.disjoint_def.mp (separate_pieces hz)) _ (hgen x.property) hx'
    have hy : y = 0 := hj (by rw [map_zero]; simpa only [hx,zero_add] using hxy)
    exact Prod.ext (Subtype.ext hx) hy
  · rintro ⟨x,y⟩
    change T (x.val + j y) = T x.val + j (U y)
    rw [map_add,he]
  · rintro ⟨x,y⟩
    unfold pieces
    rw [Finset.sup_insert]
    exact Submodule.mem_sup.mpr ⟨_,hgen x.property,_,hsub y,rfl⟩
  · rw [LinearMap.det_prodMap,hd,norm_mul,norm_pow,Module.finrank_prod,pow_add]
    calc
      _ ≤ (‖z⁻¹‖*R)^finrank ℂ_[p] W * (‖U.det‖ * R^finrank ℂ_[p] A) :=
        (mul_le_mul_of_nonneg_left hC (show 0 ≤ (‖z⁻¹‖ * R)^m by positivity)).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hg.le hm) (by positivity))
      _ = _ := by rw [mul_pow]; ring

theorem HasBudget.product (h : HasBudget T R b) (hR : 0 ≤ R)
    (s : Finset ℂ_[p]) (m : ℂ_[p] → ℕ)
    (hg : ∀ z ∈ s, 1 < ‖z⁻¹‖ * R) (hw : ∀ z ∈ s, Witness T z (m z)) :
    (∏ z ∈ s, (‖z⁻¹‖ * R)^(m z)) ≤ R^b := by
  have hc : Realized T s R (∏ z ∈ s, (‖z⁻¹‖ * R)^(m z)) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨Fin 0 → ℂ_[p],inferInstance,inferInstance,inferInstance,0,1,
        fun _ _ _ => Subsingleton.elim _ _,?_,?_,?_⟩ <;> simp
    | @insert z s hz ih =>
      rw [prod_insert hz]
      exact (ih (fun t ht => hg t (mem_insert_of_mem ht))
        (fun t ht => hw t (mem_insert_of_mem ht))).insert hz
          (hw z (mem_insert_self _ _)) hR (hg z (mem_insert_self _ _))
  obtain ⟨A,hA,hK,hf,j,U,hj,he,_,hle⟩ := hc
  exact hle.trans (h.apply j hj U he)

end Finite

section Homology

variable {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℂ_[p] Y]
variable [NormedAddCommGroup Z] [NormedSpace ℂ_[p] Z]
variable {A : Y →L[ℂ_[p]] Y} {V : Z →L[ℂ_[p]] Z} {z : ℂ_[p]}

theorem Root.image (hz : z ≠ 0) (Q : Y →ₗ[ℂ_[p]] X)
    (hq : ∀ x, Q (A x) = T (Q x)) {y : Y} (hy : Root A z y) :
    Q y ∈ T.maxGenEigenspace z⁻¹ := by
  have he (n : ℕ) : ((T-z⁻¹ • 1)^n) (Q y) = (-z⁻¹)^n • Q (((1-z • A)^n) y) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' (T-z⁻¹ • 1),mul_apply_eq_comp,ih,map_smul,
        pow_succ (-z⁻¹),mul_smul,pow_succ' (1-z • A),mul_apply_eq_comp]
      congr 1
      let v := ((1-z • A)^n) y
      change T (Q v) - z⁻¹ • Q v = -z⁻¹ • Q (v - z • A v)
      rw [map_sub,map_smul,hq,neg_smul,smul_sub,inv_smul_smul₀ hz]
      abel
  obtain ⟨n,hn⟩ := hy
  exact (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨n,by rw [he,hn,map_zero,smul_zero]⟩

/- Any boundary space containing the kernel on selected cycles suffices.
   Rank is charged on the image in the separated quotient. -/
theorem witness_of_cycles (hz : z ≠ 0) (Q : Y →ₗ[ℂ_[p]] X)
    (hq : ∀ x, Q (A x) = T (Q x))
    (C B : Submodule ℂ_[p] Y) [FiniteDimensional ℂ_[p] C] [FiniteDimensional ℂ_[p] B]
    (hC : C ≤ roots A z) (hc : ∀ x ∈ C, A x ∈ C)
    (hk : ∀ x ∈ C, Q x = 0 → x ∈ B) :
    Witness T z (finrank ℂ_[p] C - finrank ℂ_[p] B) := by
  let j := Q.comp C.subtype
  refine ⟨j.range,inferInstance,?_,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨⟨A x.val,hc _ x.property⟩,hq _⟩
  · rintro _ ⟨x,rfl⟩
    exact Root.image hz Q hq (hC x.property)
  · have hle : j.ker.map C.subtype ≤ B := by
      rintro _ ⟨x,hx,rfl⟩
      exact hk x x.property hx
    have hdim := Submodule.finrank_mono hle
    rw [Submodule.finrank_map_subtype_eq] at hdim
    have he := j.finrank_range_add_finrank_ker
    omega

theorem witness_character (hz : z ≠ 0) (ha : Resolved A z) (hv : Resolved V z)
    (D : Z →ₗ[ℂ_[p]] Y) (hd : ∀ x, D (V x) = A (D x))
    (e : Y →L[ℂ_[p]] Y) (a : Z →ₗ[ℂ_[p]] Z) (he : ∀ x, e (D x) = D (a x))
    (W : Submodule ℂ_[p] Y) (hw : ∀ x ∈ W, e x = 0)
    (Q : Y →ₗ[ℂ_[p]] X) (hq : ∀ x, Q (A x) = T (Q x))
    (hk : ∀ x, Q x = 0 → x ∈ closure ((D.range ⊔ W : Submodule ℂ_[p] Y) : Set Y))
    (C : Submodule ℂ_[p] Y) [FiniteDimensional ℂ_[p] C]
    (hC : C ≤ roots A z) (hc : ∀ x ∈ C, A x ∈ C) (hi : ∀ x ∈ C, e x = x) :
    Witness T z (finrank ℂ_[p] C - finrank ℂ_[p] (C ⊓ (roots V z).map D : Submodule ℂ_[p] Y)) := by
  let B := C ⊓ (roots V z).map D
  have : FiniteDimensional ℂ_[p] B :=
    FiniteDimensional.of_injective (Submodule.inclusion (show B ≤ C from inf_le_left))
      (Submodule.inclusion_injective _)
  refine witness_of_cycles hz Q hq C B hC hc fun x hx hzero => ⟨hx,?_⟩
  exact character_boundary ha hv D hd e a he W hw (hC hx) (hi x hx) (hk x hzero)

end Homology

section Endpoint

variable {I J : Type} {w : I → PosReal} {v : J → PosReal}
variable {U : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w}
variable {V : WeightedC0 p J v →L[ℂ_[p]] WeightedC0 p J v}

/- This is the one-sided numerical input for cancellation of common
   factors.  Exchange the two operators for the other sign. -/
def RootBound (U : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w)
    (V : WeightedC0 p J v →L[ℂ_[p]] WeightedC0 p J v) (R B : ℝ) : Prop :=
  ∀ s : Finset ℂ_[p], (∀ z ∈ s, z ≠ 0 ∧ 1 < ‖z⁻¹‖*R) →
    (∏ z ∈ s, (‖z⁻¹‖*R)^(finrank ℂ_[p] (roots U z) - finrank ℂ_[p] (roots V z))) ≤ B

theorem root_bound (h : HasBudget T R b) (hR : 0 ≤ R)
    (hw : ∀ z : ℂ_[p], z ≠ 0 → 1 < ‖z⁻¹‖*R →
      Witness T z (finrank ℂ_[p] (roots U z) - finrank ℂ_[p] (roots V z))) :
    RootBound U V R (R^b) :=
  fun s hs => h.product hR s (fun z => finrank ℂ_[p] (roots U z) -
    finrank ℂ_[p] (roots V z)) (fun z hz => (hs z hz).2)
      (fun z hz => hw z (hs z hz).1 (hs z hz).2)

theorem RootBound.mono {B C : ℝ} (h : RootBound U V R B) (hb : B ≤ C) :
    RootBound U V R C := fun s hs => (h s hs).trans hb

theorem RootBound.ordered {m s c : ℕ} (h : RootBound U V R (R^(m*(s+2)*c)))
    (hr : 1 ≤ R) : RootBound U V R (R^(2*m*(s+2)*c)) := by
  apply h.mono
  apply pow_le_pow_right₀ hr
  rw [mul_assoc 2 m,mul_assoc 2]
  omega

end Endpoint

end Fruit.Nuclear
end
end

/- NuclearSum -/
section
open Dwork Finset Module
open scoped Classical
noncomputable section
namespace Fruit.Nuclear

variable {p : ℕ} [Fact p.Prime]

/- Blocks can have different index types and weights. -/
structure Block (p : ℕ) [Fact p.Prime] where
  index : Type
  weight : index → PosReal
  op : WeightedC0 p index weight →L[ℂ_[p]] WeightedC0 p index weight
  nuc : IsNuclear op

abbrev Block.space (F : Block p) := WeightedC0 p F.index F.weight

def Block.dim (F : Block p) (z : ℂ_[p]) : ℕ := finrank ℂ_[p] (roots F.op z)

def Block.trace (F : Block p) (n : ℕ) : ℂ_[p] := nuclearTrace (F.op^n)

lemma ext_single {I J : Type} {w : I → PosReal} {v : J → PosReal}
    {f g : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J v}
    (h : ∀ i, f (WeightedC0.single i 1) = g (WeightedC0.single i 1)) : f = g := by
  apply ContinuousLinearMap.ext
  intro x
  apply WeightedC0.ext
  intro i
  rw [apply_eq_tsum_matrixEntry f,apply_eq_tsum_matrixEntry g]
  simp only [matrixEntry,h]

lemma sum_nuclear {I J A : Type} {w : I → PosReal} {v : J → PosReal}
    (s : Finset A) (f : A → WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J v)
    (h : ∀ i, IsNuclear (f i)) : IsNuclear (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact IsNuclear.zero
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i).add ih

lemma trace_sum {I A : Type} {w : I → PosReal}
    (s : Finset A) (f : A → WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w)
    (h : ∀ i, IsNuclear (f i)) :
    nuclearTrace (∑ i ∈ s, f i) = ∑ i ∈ s, nuclearTrace (f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty,nuclearTrace_zero]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,nuclearTrace_add (h i) (sum_nuclear s f h),ih]

namespace Block
variable {A : Type} (F : A → Block p)

abbrev tags := Σ i, (F i).index

def weights (a : tags F) := (F a.1).weight a.2

abbrev total := WeightedC0 p (tags F) (weights F)

def push (i : A) : (F i).space →L[ℂ_[p]] total F :=
  WeightedC0.mkCLM (fun j => WeightedC0.single ⟨i,j⟩ 1) 1 zero_le_one
    (fun j => by simp [WeightedC0.norm_single,weights])

def pick (i : A) (a : tags F) : (F i).space :=
  if h : a.1 = i then WeightedC0.single (h ▸ a.2) 1 else 0

lemma pick_bound (i : A) (a : tags F) : ‖pick F i a‖ ≤ 1 * (weights F a).1 := by
  obtain ⟨j,k⟩ := a
  by_cases h : j = i
  · subst j
    simp [pick,WeightedC0.norm_single,weights]
  · simp only [pick,dite_eq_right h,norm_zero,one_mul]
    exact (weights F ⟨j,k⟩).2.le

def pull (i : A) : total F →L[ℂ_[p]] (F i).space :=
  WeightedC0.mkCLM (pick F i) 1 zero_le_one (pick_bound F i)

lemma push_single (i : A) (j : (F i).index) :
    push F i (WeightedC0.single j 1) = WeightedC0.single ⟨i,j⟩ 1 := by
  simp [push]

lemma pull_single (i : A) (j : (F i).index) :
    pull F i (WeightedC0.single ⟨i,j⟩ 1) = WeightedC0.single j 1 := by
  simp [pull,pick]

lemma pull_single_other {i k : A} (hne : k ≠ i) (j : (F k).index) :
    pull F i (WeightedC0.single ⟨k,j⟩ 1) = 0 := by
  simp [pull,pick,hne]

lemma pull_push (i : A) (x : (F i).space) : pull F i (push F i x) = x := by
  have h : (pull F i).comp (push F i) = 1 := by
    apply ext_single
    intro j
    rw [ContinuousLinearMap.comp_apply,push_single,pull_single,one_apply_eq_self]
  exact DFunLike.congr_fun h x

lemma pull_push_other {i k : A} (hne : k ≠ i) (x : (F k).space) :
    pull F i (push F k x) = 0 := by
  have h : (pull F i).comp (push F k) = 0 := by
    apply ext_single
    intro j
    rw [ContinuousLinearMap.comp_apply,push_single,pull_single_other F hne]
    rfl
  exact DFunLike.congr_fun h x

variable [Fintype A]

theorem expand (x : total F) : ∑ i, push F i (pull F i x) = x := by
  have h : ∑ i, (push F i).comp (pull F i) = 1 := by
    apply ext_single
    rintro ⟨i,j⟩
    rw [sum_apply,sum_eq_single i]
    · rw [ContinuousLinearMap.comp_apply,pull_single,push_single,one_apply_eq_self]
    · intro k _ hk
      rw [ContinuousLinearMap.comp_apply,pull_single_other F hk.symm,map_zero]
    · exact fun hi => (hi (mem_univ _)).elim
  simpa only [sum_apply,ContinuousLinearMap.comp_apply,one_apply_eq_self] using
    DFunLike.congr_fun h x

def diagonal (n : ℕ) (i : A) : total F →L[ℂ_[p]] total F :=
  ((push F i).comp ((F i).op^n)).comp (pull F i)

omit [Fintype A] in
lemma diagonal_nuclear (i : A) {n : ℕ} (hn : 1 ≤ n) :
    IsNuclear (diagonal F n i) :=
  (((F i).nuc.pow hn).comp_left _).comp_right _

abbrev pack : Block p where
  index := tags F
  weight := weights F
  op := ∑ i, diagonal F 1 i
  nuc := sum_nuclear _ _ (fun i => diagonal_nuclear F i le_rfl)

theorem op_push (i : A) (x : (F i).space) :
    (pack F).op (push F i x) = push F i ((F i).op x) := by
  change (∑ k, diagonal F 1 k) (push F i x) = _
  rw [sum_apply,sum_eq_single i]
  · simp only [diagonal,ContinuousLinearMap.comp_apply,pull_push,pow_one]
  · intro k _ hk
    simp only [diagonal,ContinuousLinearMap.comp_apply,pull_push_other F hk.symm,map_zero]
  · exact fun hi => (hi (mem_univ _)).elim

theorem pull_op (i : A) (x : total F) :
    pull F i ((pack F).op x) = (F i).op (pull F i x) := by
  change pull F i ((∑ k, diagonal F 1 k) x) = _
  rw [sum_apply,map_sum,sum_eq_single i]
  · simp only [diagonal,ContinuousLinearMap.comp_apply,pull_push,pow_one]
  · intro k _ hk
    exact pull_push_other F hk _
  · exact fun hi => (hi (mem_univ _)).elim

lemma pack_pow (n : ℕ) : (pack F).op^n = ∑ i, diagonal F n i := by
  induction n with
  | zero =>
    apply ContinuousLinearMap.ext
    intro x
    rw [pow_zero,one_apply_eq_self,sum_apply]
    simp only [diagonal,ContinuousLinearMap.comp_apply,pow_zero,one_apply_eq_self]
    exact (expand F x).symm
  | succ n ih =>
    rw [pow_succ',ih,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    apply ContinuousLinearMap.ext
    intro x
    change (pack F).op (push F i (((F i).op^n) (pull F i x))) =
      push F i (((F i).op^(n+1)) (pull F i x))
    rw [op_push,pow_succ',mul_apply_eq_comp]

theorem trace_pack {n : ℕ} (hn : 1 ≤ n) :
    (pack F).trace n = ∑ i, (F i).trace n := by
  unfold trace
  rw [pack_pow,trace_sum _ _ (fun i => diagonal_nuclear F i hn)]
  refine sum_congr rfl fun i _ => ?_
  unfold diagonal
  rw [nuclearTrace_comp_comm (((F i).nuc.pow hn).comp_left (push F i))]
  congr 1
  apply ContinuousLinearMap.ext
  intro x
  simp only [ContinuousLinearMap.comp_apply,pull_push]

def rootCoordinates (z : ℂ_[p]) :
    roots (pack F).op z →ₗ[ℂ_[p]] (∀ i, roots (F i).op z) :=
  LinearMap.pi fun i =>
    ((pull F i).toLinearMap.comp (roots (pack F).op z).subtype).codRestrict
      (roots (F i).op z)
      (fun x => Root.map (T := (pack F).op) (V := (F i).op) (f := (pull F i).toLinearMap)
        (show Root (pack F).op z x.val from x.property) (pull_op F i))

theorem rootCoordinates_bijective (z : ℂ_[p]) :
    Function.Bijective (rootCoordinates F z) := by
  constructor
  · intro x y he
    apply Subtype.ext
    calc
      x.val = ∑ i, push F i (pull F i x.val) := (expand F _).symm
      _ = ∑ i, push F i (pull F i y.val) :=
        sum_congr rfl fun i _ => congrArg (push F i)
          (congrArg Subtype.val (congrFun he i))
      _ = y.val := expand F _
  · intro x
    let v := ∑ i, push F i (x i).val
    have hv : v ∈ roots (pack F).op z := by
      refine Submodule.sum_mem _ fun i _ => ?_
      exact Root.map (T := (F i).op) (V := (pack F).op) (f := (push F i).toLinearMap)
        (show Root (F i).op z (x i).val from (x i).property) (fun y => (op_push F i y).symm)
    refine ⟨⟨v,hv⟩,?_⟩
    funext i
    apply Subtype.ext
    change pull F i (∑ j, push F j (x j).val) = (x i).val
    rw [map_sum,sum_eq_single i]
    · exact pull_push F i _
    · exact fun j _ hj => pull_push_other F hj _
    · exact fun hi => (hi (mem_univ _)).elim

theorem dim_pack {z : ℂ_[p]} (hz : z ≠ 0) : (pack F).dim z = ∑ i, (F i).dim z := by
  have hf (i : A) : FiniteDimensional ℂ_[p] (roots (F i).op z) :=
    (resolved_nuclear (F i).nuc hz).1
  unfold dim
  rw [(LinearEquiv.ofBijective (rootCoordinates F z) (rootCoordinates_bijective F z)).finrank_eq,
    Module.finrank_pi_fintype]

end Block

namespace Block

variable {A B : Type} [Fintype A] [Fintype B]
variable {R C : ℝ} {a b : ℕ} {T : ℕ → ℤ}

def familyCharge (R C : ℝ) (F : A → Block p) (G : B → Block p) : Prop :=
  ∀ s : Finset ℂ_[p], (∀ z ∈ s, z ≠ 0 ∧ 1 < ‖z⁻¹‖*R) →
    (∏ z ∈ s, (‖z⁻¹‖*R)^((∑ i, (F i).dim z) - ∑ j, (G j).dim z)) ≤ C

theorem charge_pack {F : A → Block p} {G : B → Block p} :
    RootBound (pack F).op (pack G).op R C ↔ familyCharge R C F G := by
  have he (s : Finset ℂ_[p]) (hs : ∀ z ∈ s, z ≠ 0 ∧ 1 < ‖z⁻¹‖*R) :
      (∏ z ∈ s, (‖z⁻¹‖*R)^((pack F).dim z - (pack G).dim z)) =
      ∏ z ∈ s, (‖z⁻¹‖*R)^((∑ i, (F i).dim z) - ∑ j, (G j).dim z) :=
    prod_congr rfl fun z hz => by rw [dim_pack F (hs z hz).1,dim_pack G (hs z hz).1]
  exact ⟨fun h s hs => (he s hs).symm.trans_le (h s hs),
    fun h s hs => (he s hs).trans_le (h s hs)⟩

theorem model (U V : Block p)
    (ht : ∀ n, 1 ≤ n → (T n : ℂ_[p]) = U.trace n - V.trace n)
    (hu : RootBound U.op V.op R C) (hv : RootBound V.op U.op R C) :
    Spectrum.Model p R C T :=
  ⟨U.index,V.index,U.weight,V.weight,U.op,V.op,U.nuc,V.nuc,ht,hu,hv⟩

theorem family_model (F : A → Block p) (G : B → Block p)
    (ht : ∀ n, 1 ≤ n → (T n : ℂ_[p]) = (∑ i, (F i).trace n) - ∑ j, (G j).trace n)
    (hf : familyCharge R C F G) (hg : familyCharge R C G F) :
    Spectrum.Model p R C T :=
  model (pack F) (pack G) (fun n hn => by rw [trace_pack F hn,trace_pack G hn,ht n hn])
    (charge_pack.mpr hf) (charge_pack.mpr hg)

theorem packed_model (F : A → Block p) (G : B → Block p)
    (ht : ∀ n, 1 ≤ n → (T n : ℂ_[p]) = (∑ i, (F i).trace n) - ∑ j, (G j).trace n)
    (h : RootBound (pack F).op (pack G).op R C ∧
      RootBound (pack G).op (pack F).op R C) : Spectrum.Model p R C T :=
  family_model F G ht (charge_pack.mp h.1) (charge_pack.mp h.2)

theorem witness_self (U : Block p) {z : ℂ_[p]} (hz : z ≠ 0) :
    Witness U.op.toLinearMap z (U.dim z) := by
  refine ⟨roots U.op z,(resolved_nuclear U.nuc hz).1,?_,?_,le_rfl⟩
  · intro x hx
    exact Root.map (T := U.op) (V := U.op) (z := z) (f := U.op.toLinearMap)
      hx (fun _ => rfl)
  · intro x hx
    exact Root.image (T := U.op.toLinearMap) (A := U.op) (y := x)
      hz LinearMap.id (fun _ => rfl) hx

theorem charge_of_budget (U V : Block p) (hr : 0 ≤ R)
    (h : HasBudget U.op.toLinearMap R a) :
    RootBound U.op V.op R (R^a) :=
  root_bound h hr fun _ hz _ => (witness_self U hz).mono (Nat.sub_le _ _)

/- For already compressed operators no complex or matching of roots
   is necessary.  Each sign has its own determinant bound. -/
theorem compressed_model (U V : Block p) (hr : 0 ≤ R)
    (ht : ∀ n, 1 ≤ n → (T n : ℂ_[p]) = U.trace n - V.trace n)
    (hu : HasBudget U.op.toLinearMap R a) (hv : HasBudget V.op.toLinearMap R b)
    (ha : R^a ≤ C) (hb : R^b ≤ C) : Spectrum.Model p R C T :=
  model U V ht ((charge_of_budget U V hr hu).mono ha)
    ((charge_of_budget V U hr hv).mono hb)

lemma sum_sub_le (u v : A → ℕ) :
    (∑ i, u i) - (∑ i, v i) ≤ ∑ i, (u i - v i) := by
  apply Nat.sub_le_iff_le_add.mpr
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => by omega

theorem charge_additive (F G : A → Block p) (c : A → ℝ)
    (h : ∀ i, RootBound (F i).op (G i).op R (c i)) :
    familyCharge R (∏ i, c i) F G := by
  intro s hs
  let t := fun z : ℂ_[p] => ‖z⁻¹‖ * R
  let cost := fun i z => (t z)^((F i).dim z - (G i).dim z)
  have hp (z) (hz : z ∈ s) : 1 ≤ t z := (hs z hz).2.le
  have hc (i) (z) (hz : z ∈ s) : 0 ≤ cost i z := pow_nonneg (zero_le_one.trans (hp z hz)) _
  calc
    _ ≤ ∏ z ∈ s, ∏ i, cost i z := by
      refine Finset.prod_le_prod₀ (fun z hz => pow_nonneg (zero_le_one.trans (hp z hz)) _) ?_
      intro z hz
      unfold cost
      rw [prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ (hp z hz) (sum_sub_le (fun i => (F i).dim z) (fun i => (G i).dim z))
    _ = ∏ i, ∏ z ∈ s, cost i z := prod_comm
    _ ≤ _ := Finset.prod_le_prod₀ (fun i _ => prod_nonneg (hc i)) fun i _ => h i s hs

theorem model_sum {c : A → ℝ} {t : A → ℕ → ℤ}
    (h : ∀ i, Spectrum.Model p R (c i) (t i)) :
    Spectrum.Model p R (∏ i, c i) (fun n => ∑ i, t i n) := by
  have hh (i : A) :
      ∃ U V : Block p, (∀ n, 1 ≤ n → (t i n : ℂ_[p]) = U.trace n - V.trace n) ∧
        RootBound U.op V.op R (c i) ∧ RootBound V.op U.op R (c i) := by
    obtain ⟨I,J,w,v,u,a,hu,ha,ht,h₁,h₂⟩ := h i
    exact ⟨⟨I,w,u,hu⟩,⟨J,v,a,ha⟩,ht,h₁,h₂⟩
  choose F G ht hf hg using hh
  refine family_model F G ?_ (charge_additive F G c hf) (charge_additive G F c hg)
  intro n hn
  rw [Int.cast_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => ht i n hn

end Block

end Fruit.Nuclear
end
end

/- NuclearResolution -/
section
open Dwork Module TgfqtShortProof Finset
open scoped Classical
noncomputable section
namespace Fruit.Nuclear

variable {p : ℕ} [Fact p.Prime] {R B : ℝ}

namespace Block

variable {U V A C : Block p}

lemma local_order (U : Block p) {z : ℂ_[p]} (hz : z ≠ 0) :
    Spectrum.AtOrder (fredholmDet U.op) z (U.dim z) := by
  obtain ⟨m,h,hh,_,he,hd⟩ := exists_vanishingOrder U.nuc.isPadicEntire_fredholmCoeff
    (fredholmCoeff_zero U.op) hz
  change fredholmDet U.op = oneSubInvX z ^ m * PowerSeries.mk h at hd
  have hm : U.dim z = m := roots_multiplicity U.nuc hz hh he hd
  rw [hm]
  exact ⟨h,hh,he,hd⟩

/- Agreement of alternating power traces transfers all local orders.
   The two pairs may be carried by unrelated Banach spaces. -/
def SameTrace (U V A C : Block p) : Prop :=
  ∀ n, 1 ≤ n → U.trace n - V.trace n = A.trace n - C.trace n

theorem SameTrace.cross (h : SameTrace U V A C) :
    fredholmDet U.op * fredholmDet C.op = fredholmDet A.op * fredholmDet V.op := by
  apply Spectrum.zeta_eq ((Spectrum.fredholm_log U.nuc).mul (Spectrum.fredholm_log C.nuc))
    ((Spectrum.fredholm_log A.nuc).mul (Spectrum.fredholm_log V.nuc))
  intro n hn
  change -U.trace n + -C.trace n = -A.trace n + -V.trace n
  linear_combination -(h n hn)

theorem SameTrace.dimension (h : SameTrace U V A C) {z : ℂ_[p]} (hz : z ≠ 0) :
    U.dim z + C.dim z = A.dim z + V.dim z := by
  have hu := (U.local_order hz).mul (C.local_order hz)
  rw [h.cross] at hu
  exact hu.unique hz ((A.local_order hz).mul (V.local_order hz))

theorem SameTrace.flip (h : SameTrace U V A C) : SameTrace V U C A :=
  fun n hn => by rw [← neg_sub, h n hn,neg_sub]

theorem SameTrace.trans {J K : Block p} (h : SameTrace U V A C)
    (g : SameTrace A C J K) : SameTrace U V J K :=
  fun n hn => (h n hn).trans (g n hn)

theorem SameTrace.bound (h : SameTrace U V A C) (ha : RootBound A.op C.op R B) :
    RootBound U.op V.op R B := by
  intro s hs
  refine le_trans (le_of_eq ?_) (ha s hs)
  refine prod_congr rfl fun z hz => ?_
  change (‖z⁻¹‖ * R) ^ (U.dim z - V.dim z) = (‖z⁻¹‖ * R) ^ (A.dim z - C.dim z)
  have hd := h.dimension (hs z hz).1
  rw [show U.dim z - V.dim z = A.dim z - C.dim z by omega]

theorem SameTrace.both (h : SameTrace U V A C)
    (ha : RootBound A.op C.op R B ∧ RootBound C.op A.op R B) :
    RootBound U.op V.op R B ∧ RootBound V.op U.op R B :=
  ⟨h.bound ha.1,h.flip.bound ha.2⟩

theorem SameTrace.model {T : ℕ → ℤ} (h : SameTrace U V A C)
    (ht : ∀ n, 1 ≤ n → (T n : ℂ_[p]) = U.trace n - V.trace n)
    (ha : RootBound A.op C.op R B ∧ RootBound C.op A.op R B) :
    Spectrum.Model p R B T :=
  Block.model U V ht (h.bound ha.1) (h.flip.bound ha.2)

theorem SameTrace.compressed {a c : ℕ} (h : SameTrace U V A C)
    (hr : 0 ≤ R) (ha : HasBudget A.op.toLinearMap R a)
    (hc : HasBudget C.op.toLinearMap R c) (ha' : R^a ≤ B) (hc' : R^c ≤ B) :
    RootBound U.op V.op R B ∧ RootBound V.op U.op R B :=
  h.both ⟨(charge_of_budget A C hr ha).mono ha',(charge_of_budget C A hr hc).mono hc'⟩

theorem same_family {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    (F : I → Block p) (G : J → Block p) (P : K → Block p) (Q : L → Block p)
    (h : ∀ n, 1 ≤ n →
      (∑ i, (F i).trace n) - (∑ j, (G j).trace n) =
      (∑ k, (P k).trace n) - ∑ l, (Q l).trace n) :
    SameTrace (pack F) (pack G) (pack P) (pack Q) := by
  intro n hn
  rw [trace_pack F hn,trace_pack G hn,trace_pack P hn,trace_pack Q hn]
  exact h n hn

end Block

/- A presentation by a split injection, followed by an augmentation.
   The augmentation can have proper closed image in a larger c₀. -/
structure Resolution (L M N : Block p) where
  inc : L.space →L[ℂ_[p]] M.space
  ret : M.space →L[ℂ_[p]] L.space
  aug : M.space →L[ℂ_[p]] N.space
  back : N.space →L[ℂ_[p]] M.space
  split : ∀ x, inc (ret x) + back (aug x) = x
  left : ∀ x, ret (inc x) = x
  zero : ∀ x, aug (inc x) = 0
  lower : ∀ x, M.op (inc x) = inc (L.op x)
  upper : ∀ x, aug (M.op x) = N.op (aug x)
  supported : ∀ x, aug (back (N.op x)) = N.op x

namespace Resolution
variable {L M N : Block p} (S : Resolution L M N)

lemma pow_inc (k : ℕ) (x : L.space) : (M.op^k) (S.inc x) = S.inc ((L.op^k) x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih,S.lower]

lemma pow_aug (k : ℕ) (x : M.space) : S.aug ((M.op^k) x) = (N.op^k) (S.aug x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,S.upper,ih]

include S in
theorem trace {n : ℕ} (hn : 1 ≤ n) : M.trace n = L.trace n + N.trace n := by
  let A := S.ret.comp (M.op^n)
  let B := S.back.comp (N.op^n)
  have ha : IsNuclear A := (M.nuc.pow hn).comp_left _
  have hb : IsNuclear B := (N.nuc.pow hn).comp_left _
  have hM : M.op^n = S.inc.comp A + B.comp S.aug := by
    apply ContinuousLinearMap.ext
    intro x
    change (M.op^n) x = S.inc (S.ret ((M.op^n) x)) + S.back ((N.op^n) (S.aug x))
    rw [← S.pow_aug,S.split]
  have hL : A.comp S.inc = L.op^n := by
    apply ContinuousLinearMap.ext
    intro x
    change S.ret ((M.op^n) (S.inc x)) = _
    rw [S.pow_inc,S.left]
  have hN : S.aug.comp B = N.op^n := by
    apply ContinuousLinearMap.ext
    intro x
    change S.aug (S.back ((N.op^n) x)) = _
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [pow_succ',mul_apply_eq_comp,S.supported]
  unfold Block.trace
  rw [hM,nuclearTrace_add (ha.comp_left _) (hb.comp_right _),
    ← nuclearTrace_comp_comm ha S.inc,nuclearTrace_comp_comm hb S.aug,hL,hN]

include S in
theorem alternating {n : ℕ} (hn : 1 ≤ n) : M.trace n - L.trace n = N.trace n := by
  rw [S.trace hn]
  abel

include S in
theorem dimension {z : ℂ_[p]} (hz : z ≠ 0) : M.dim z = L.dim z + N.dim z := by
  have h : fredholmDet M.op = fredholmDet L.op * fredholmDet N.op := by
    apply Spectrum.zeta_eq (Spectrum.fredholm_log M.nuc)
      ((Spectrum.fredholm_log L.nuc).mul (Spectrum.fredholm_log N.nuc))
    intro n hn
    change -M.trace n = -L.trace n + -N.trace n
    rw [S.trace hn,neg_add]
  have hm := M.local_order hz
  rw [h] at hm
  exact hm.unique hz ((L.local_order hz).mul (N.local_order hz))

include S in
theorem reduce_charge {U V : Block p} (h : ∀ n, 1 ≤ n →
    U.trace n - V.trace n = M.trace n - L.trace n)
    {K : Block p} (hk : ∀ n, 1 ≤ n → K.trace n = 0)
    (hb : RootBound N.op K.op R B) : RootBound U.op V.op R B := by
  have he : Block.SameTrace U V N K := by
    intro n hn
    rw [h n hn,S.alternating hn,hk n hn,sub_zero]
  exact he.bound hb

end Resolution

namespace Block

abbrev corner (M : Block p) {I : Type} {w : I → PosReal}
    (s : WeightedC0 p I w →L[ℂ_[p]] M.space)
    (q : M.space →L[ℂ_[p]] WeightedC0 p I w) : Block p where
  index := I
  weight := w
  op := q.comp (M.op.comp s)
  nuc := (M.nuc.comp_right s).comp_left q

end Block

/- The period need only preserve the relation space.  Both induced
   operators are obtained by multiplying by the supplied splitting maps. -/
def resolutionOfMaps (M : Block p) {I J : Type} {v : I → PosReal} {w : J → PosReal}
    (i : WeightedC0 p I v →L[ℂ_[p]] M.space)
    (r : M.space →L[ℂ_[p]] WeightedC0 p I v)
    (q : M.space →L[ℂ_[p]] WeightedC0 p J w)
    (s : WeightedC0 p J w →L[ℂ_[p]] M.space)
    (hs : ∀ x, i (r x) + s (q x) = x) (hr : ∀ x, r (i x) = x)
    (hz : ∀ x, q (i x) = 0) (hf : ∀ x, q (M.op (i x)) = 0) :
    Resolution (M.corner i r) M (M.corner s q) where
  inc := i
  ret := r
  aug := q
  back := s
  split := hs
  left := hr
  zero := hz
  lower x := by
    have h := hs (M.op (i x))
    rw [hf,map_zero,add_zero] at h
    exact h.symm
  upper x := by
    have h := congrArg q (congrArg M.op (hs x))
    rw [map_add,map_add,hf,zero_add] at h
    exact h.symm
  supported x := by
    have h := congrArg q (hs (M.op (s x)))
    rw [map_add,hz,zero_add] at h
    exact h

/- Insert a splitting between two successive phases. -/
lemma compressed_comp {E F H K : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ_[p] E]
    [NormedAddCommGroup F] [NormedSpace ℂ_[p] F]
    [NormedAddCommGroup H] [NormedSpace ℂ_[p] H]
    [NormedAddCommGroup K] [NormedSpace ℂ_[p] K]
    (i : H →L[ℂ_[p]] E) (r : E →L[ℂ_[p]] H)
    (q : E →L[ℂ_[p]] F) (s : F →L[ℂ_[p]] E) (G : E →L[ℂ_[p]] K)
    (hs : ∀ x, i (r x) + s (q x) = x) (hg : ∀ x, G (i x) = 0) (x : E) :
    G (s (q x)) = G x := by
  have h := congrArg G (hs x)
  rw [map_add,hg,zero_add] at h
  exact h

end Fruit.Nuclear
end
end
