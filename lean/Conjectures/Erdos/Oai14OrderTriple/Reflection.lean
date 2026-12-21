import Conjectures.Erdos.Oai14OrderTriple.Edges
import Conjectures.Erdos.Oai14OrderTriple.Torus

/-
SPDX-License-Identifier: Apache-2.0
Separating the two cutoffs in the carry contribution.
-/
noncomputable section
namespace OrderTriple.Torus
open Real Finset Filter MeasureTheory Kummer Carry
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {M N n : ℕ} [Fact M.Prime] {a b c d t x y u v : ℝ}
    {z z' : ZMod M} {h : UnitsM M} {g g' : ℝ → UnitsM M → ℝ}
lemma clip_eq (u v b : ℝ) (z : ZMod M) :
    clip u v z b = clippedFloor (u+v) z b - clippedFloor u z b - clippedFloor v 0 b := by
  ext t h
  by_cases ht : t < b <;> simp [clip,pattern,clippedFloor,floorSignal,digit,stair,ht,phase_zero]

lemma triple_read (hu : 0 < u) (hv : 0 < v) (ht : 0 < t) (htb : t < b) (hN : b ≤ N*t)
    (hM : M*((u+v)*b) ≤ (N:ℝ)) (hne : ∀ n : ℕ, (n:ℝ)*t ≠ b)
    (z : ZMod M) (h : UnitsM M) :
    readAll N (clip u v z b) t h =
      -Carry.price u v (z*h.val) t - Carry.upper u v (z*h.val) b t := by
  have hb := ht.trans htb
  have hc {c : ℝ} (h : c ≤ u+v) : M*(c*b) ≤ (N:ℝ) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hb.le) (Nat.cast_nonneg M)).trans hM
  rw [clip_eq,read_sub,read_sub,single_read (add_pos hu hv) ht htb hN hM hne,
    single_read hu ht htb hN (hc (le_add_of_nonneg_right hv.le)) hne,
    single_read hv ht htb hN (hc (le_add_of_nonneg_left hu.le)) hne,zero_mul]
  simp only [Carry.price,Carry.upper,raised,liftSum,moving,mul_sub,sum_sub_distrib]
  ring

lemma avoid_mult (hb : 0 < b) : ∀ᵐ t : ℝ, ∀ n : ℕ, (n:ℝ)*t ≠ b := by
  refine ae_all_iff.mpr fun n => ?_
  by_cases hn : n = 0
  · simp [hn,hb.ne]
  have h : ∀ᵐ t : ℝ, t ≠ b / n := by simp [ae_iff]
  exact h.mono fun t ht he => ht ((eq_div_iff (by exact_mod_cast hn : (n:ℝ) ≠ 0)).mpr
    ((mul_comm t _).trans he))

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
The finite places in the weak cancellation formula for carries.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas 
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
open Carry Kummer MeasureTheory
variable {a : Profile K α} {w : ℝ → Gal(K/ℚ) → ℝ}
open Relief
open scoped ArithmeticFunction.vonMangoldt
variable (V : ∀ v : FinPlace K, Mosaic v.resPrime f) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    {Q : Finset Nat.Primes}
variable {u s : ℝ} {z : ZMod M}
include hf hn in
lemma finite_clip (hw : Records f a w) (hQ : ∀ p : Nat.Primes, p.val ≤ N → p ∈ Q)
    (hm : (⟨M,Fact.out⟩:Nat.Primes) ∈ Q) (hu : 0 < u) (hs : 0 < s)
    (hM : M*((u+s)*d) ≤ (N:ℝ)) (hb : Encoded f hζ b (clip u s z d)) :
    Scored c d (fun t => ∑ σ, w t σ * (-Carry.price u s (z*(shade hζ σ).val) t -
      Carry.upper u s (z*(shade hζ σ).val) d t)) (finite V L hζ Q a b) := by
  apply (global_score hf hn hb V L hw hQ hm).ae
  rw [Set.uIoc_of_le hf.edge.le]
  filter_upwards [Ico_ae_eq_Ioc (a:=c) (b:=d) (μ:=volume),
    avoid_mult (hf.start.trans hf.edge)] with t te hn' hte
  have ht := te.mpr hte
  exact sum_congr rfl fun σ _ => by
    rw [triple_read hu hs (hf.start.trans_le ht.1) ht.2
      (hn.trans (mul_le_mul_of_nonneg_left ht.1 (Nat.cast_nonneg N))) hM hn']

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
A finite signed endpoint sum is determined by its values on initial intervals.
-/
noncomputable section
namespace OrderTriple.Torus
open Real Finset Filter MeasureTheory Kummer Carry
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {a b c d t x y u v : ℝ}
abbrev Book := (ℝ → ℝ) →ₗ[ℝ] ℝ

def point (x : ℝ) : Book := LinearMap.proj x

def interval (x y : ℝ) := point x - point y

lemma interval_eval (x y : ℝ) (F : ℝ → ℝ) : interval x y F = F x - F y := rfl

def initial (t x : ℝ) := Carry.ray x t

lemma on_initial (x y t : ℝ) (h : x ≤ y) :
    interval x y (initial t) = if t ∈ Set.Ico x y then 1 else 0 := by
  rw [interval_eval]
  by_cases h₁ : x ≤ t
  · by_cases h₂ : y ≤ t
    · simp [initial,ray,h₁,h₂,not_lt.mpr h₂]
    simp [initial,ray,h₁,h₂,lt_of_not_ge h₂]
  simp [initial,ray,h₁,show ¬ y ≤ t from fun hh => h₁ (h.trans hh)]

def Tiny (L : Book) := ∃ s : Finset ℝ, ∀ F : ℝ → ℝ, (∀ x ∈ s, F x = 0) → L F = 0

variable {L H : Book}

lemma Tiny.ext (hL : Tiny L) (h : ∀ t, L (initial t) = 0) : L = 0 := by
  obtain ⟨s,hs⟩ := hL
  induction s using Finset.induction_on_min with
  | empty => ext F; exact hs F (by simp)
  | insert x s hx ih =>
    apply ih
    intro F hF
    have h' := hs (F - F x • initial x) (by
      intro y hy
      rcases mem_insert.mp hy with rfl|hy
      · simp [initial,ray]
      simp [hF y hy,initial,ray,not_le.mpr (hx y hy)])
    simpa only [map_sub,map_smul,h,smul_zero,sub_zero] using h'

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Finitely supported signed ledgers.
-/
noncomputable section
namespace OrderTriple.Torus
open Real Finset Filter MeasureTheory Kummer Carry
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {a b c d t x y u v : ℝ}
variable {L H : Book} {ι : Type}

lemma Tiny.sub (hL : Tiny L) (hH : Tiny H) : Tiny (L-H) := by
  obtain ⟨s,hs⟩ := hL
  obtain ⟨r,hr⟩ := hH
  refine ⟨s ∪ r,fun F hF => ?_⟩
  rw [LinearMap.sub_apply,hs F (fun x hx => hF x (mem_union_left _ hx)),
    hr F (fun x hx => hF x (mem_union_right _ hx)),sub_zero]

lemma Tiny.scale (hL : Tiny L) (k : ℝ) : Tiny (k • L) := by
  obtain ⟨s,hs⟩ := hL
  exact ⟨s, fun F hF => by rw [LinearMap.smul_apply,hs F hF,smul_zero]⟩

lemma tiny_point (x : ℝ) : Tiny (point x) :=
  ⟨{x}, fun _ hF => hF x (mem_singleton_self _)⟩

lemma tiny_interval (x y : ℝ) : Tiny (interval x y) := (tiny_point _).sub (tiny_point _)

lemma tiny_sum (s : Finset ι) (L : ι → Book) (h : ∀ i, Tiny (L i)) : Tiny (∑ i ∈ s, L i) := by
  choose r hr using h
  refine ⟨s.biUnion r,fun F hF => ?_⟩
  rw [LinearMap.sum_apply]
  exact sum_eq_zero fun i hi => hr i F fun x hx => hF _ (mem_biUnion.mpr ⟨i,hi,hx⟩)

lemma Tiny.unique (hL : Tiny L) (hH : Tiny H) (h : ∀ t, L (initial t) = H (initial t)) :
    L = H :=
  sub_eq_zero.mp ((hL.sub hH).ext fun t => sub_eq_zero.mpr (h t))

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
The endpoint test for a shifted floor and its two logarithmic slopes.
-/
noncomputable section
namespace OrderTriple.Torus
open Real Finset Filter MeasureTheory Kummer Carry
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {a b c d t x y u v : ℝ}
def floorBook (c x d : ℝ) :=
  ∑ n ∈ Ioc 0 ⌊c*d+x⌋₊, interval (jump c x n) d

lemma floor_tiny (c x d : ℝ) : Tiny (floorBook c x d) :=
  tiny_sum _ _ fun _ => tiny_interval _ _

lemma floor_initial (hc : 0 < c) (hx : x ∈ Set.Ico (0:ℝ) 1) (hd : 0 < d) (t : ℝ) :
    floorBook c x d (initial t) = if 0 < t ∧ t < d then stair c x t else 0 := by
  rw [floorBook,LinearMap.sum_apply]
  have he (n : ℕ) (hn : n ∈ Ioc 0 ⌊c*d+x⌋₊) :=
    on_initial (jump c x n) d t ((jump_le hc hx.1 hd.le).mpr (mem_Ioc.mp hn).2)
  by_cases h : 0 < t ∧ t < d
  · rw [ite_eq_left h,stair_eq hc hx.1 h.1.le h.2.le]
    exact sum_congr rfl fun n hn => by simp [he n hn,h.2,ray]
  rw [ite_eq_right h]
  refine sum_eq_zero fun n hn => ?_
  rw [he n hn,ite_eq_right]
  exact fun ht => h ⟨(jump_pos hc hx.2 (mem_Ioc.mp hn).1).trans_le ht.1,ht.2⟩

lemma floor_eval (c x d : ℝ) (F : ℝ → ℝ) :
    floorBook c x d F = (∑ n ∈ Ioc 0 ⌊c*d+x⌋₊, F (jump c x n)) - stair c x d * F d := by
  simp only [floorBook,LinearMap.sum_apply,interval_eval,sum_sub_distrib,sum_const,
    Nat.card_Ioc,tsub_zero,nsmul_eq_mul,stair]

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
The mesh ledger and its initial intervals.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas 
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
open Carry Kummer MeasureTheory
variable {a : Profile K α} {w : ℝ → Gal(K/ℚ) → ℝ}
open Relief
open scoped ArithmeticFunction.vonMangoldt
variable (V : ∀ v : FinPlace K, Mosaic v.resPrime f) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    {Q : Finset Nat.Primes}
variable {u s : ℝ} {z : ZMod M}
def Apart (f : α → Band) := ∀ i j t, t ∈ f i → t ∈ f j → i = j

def table (f : α → Band) (a : Profile K α) (σ : Gal(K/ℚ)) :=
  ∑ i, a i σ • interval (f i).lo (f i).hi

omit [IsGalois ℚ K] in
lemma table_tiny (f : α → Band) (a : Profile K α) (σ : Gal(K/ℚ)) :
    Tiny (table f a σ) := tiny_sum _ _ fun i => (tiny_interval _ _).scale (a i σ)

omit [IsGalois ℚ K] in
lemma table_eval (f : α → Band) (a : Profile K α) (σ : Gal(K/ℚ)) (F : ℝ → ℝ) :
    table f a σ F = ∑ i, a i σ * (F (f i).lo - F (f i).hi) := by
  simp only [table,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,interval_eval]

omit [IsGalois ℚ K] in
lemma table_initial (hs : Apart f) (hw : Records f a w) (σ : Gal(K/ℚ)) (t : ℝ) :
    table f a σ (initial t) = if 0 < t then w t σ else 0 := by
  rw [table,LinearMap.sum_apply]
  have h (i : α) (hn : t ∉ f i) : (a i σ • interval (f i).lo (f i).hi) (initial t) = 0 := by
    rw [LinearMap.smul_apply,on_initial _ _ _ (f i).lt.le,ite_eq_right (show t ∉ Set.Ico (f i).lo (f i).hi from hn),smul_zero]
  by_cases ht : ∃ i, t ∈ f i
  · obtain ⟨i,hi⟩ := ht
    rw [sum_eq_single i,LinearMap.smul_apply,on_initial _ _ _ (f i).lt.le,ite_eq_left (show t ∈ Set.Ico (f i).lo (f i).hi from hi),
      smul_eq_mul,mul_one,ite_eq_left ((f i).pos.trans_le hi.1),hw.agree i t hi]
    · exact fun j _ hji => h _ fun hj => hji (hs j i t hj hi)
    simp
  push Not at ht
  rw [sum_eq_zero fun i _ => h i (ht i)]
  split
  · next hp => simp [hw.off t hp ht]
  rfl

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Two evaluations of the unshifted ledger.
-/
noncomputable section
namespace OrderTriple.Torus
open Real Finset Filter MeasureTheory Kummer Carry
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {a b c d t x y u v : ℝ}
lemma floor_mass (c d : ℝ) :
    floorBook c 0 d (fun x => x⁻¹) = lengthMoment c d := by
  simp only [floor_eval,jump,stair,sub_zero,add_zero,inv_div]
  simp only [div_eq_mul_inv,← mul_sum,harmonic_sum,lengthMoment]

lemma floor_len (hc : 0 < c) (hd : 0 < d) :
    floorBook c 0 d (fun x => -log x) = logMoment c d := by
  simp only [floor_eval,jump,stair,sub_zero,add_zero]
  have he : ∑ i ∈ Ioc 0 ⌊c*d⌋₊, -log ((i:ℝ)/c) =
      ∑ i ∈ Ioc 0 ⌊c*d⌋₊, (log c - log i) := by
    exact sum_congr rfl fun i hi => by
      have h := (mem_Ioc.mp hi).1
      rw [log_div (by positivity) hc.ne',neg_sub]
  rw [he,sum_sub_distrib,factorial_sum,sum_const,Nat.card_Ioc,tsub_zero,nsmul_eq_mul,
    logMoment,Mertens.cost,log_mul hc.ne' hd.ne']
  ring

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Exact ledger of a recorded carry.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas 
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
open Carry Kummer MeasureTheory
variable {a : Profile K α} {w : ℝ → Gal(K/ℚ) → ℝ}
open Relief
open scoped ArithmeticFunction.vonMangoldt
variable (V : ∀ v : FinPlace K, Mosaic v.resPrime f) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    {Q : Finset Nat.Primes}
variable {u s : ℝ} {z : ZMod M}
def carryBook (u s x d : ℝ) := floorBook (u+s) x d - floorBook u x d - floorBook s 0 d

lemma carry_tiny (u s x d : ℝ) : Tiny (carryBook u s x d) :=
  ((floor_tiny _ _ _).sub (floor_tiny _ _ _)).sub (floor_tiny _ _ _)

omit [IsGalois ℚ K] in
lemma table_clip (hs : Apart f) (hu : 0 < u) (hv : 0 < s) (hd : 0 < d)
    (hb : Encoded f hζ b (clip u s z d)) (σ : Gal(K/ℚ)) :
    table f b σ = carryBook u s (phase (z*(shade hζ σ).val)) d := by
  apply (table_tiny _ _ _).unique (carry_tiny _ _ _ _)
  intro t
  rw [table_initial hs hb.records,carryBook,LinearMap.sub_apply,LinearMap.sub_apply,
    floor_initial (add_pos hu hv) (phase_mem _) hd,
    floor_initial hu (phase_mem _) hd,floor_initial hv (by exact ⟨le_rfl,zero_lt_one⟩) hd]
  by_cases ht : 0 < t <;> by_cases h : t < d <;> simp [ht,h,clip,pattern,digit]

omit [IsGalois ℚ K] in
lemma table_mass (f : α → Band) (a : Profile K α) :
    mass f a = ∑ σ, table f a σ (fun x => x⁻¹) := by
  simp only [mass,table_eval,Band.width,one_div,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun _ _ => mul_comm _ _

omit [IsGalois ℚ K] in
lemma table_len (f : α → Band) (a : Profile K α) :
    length f a = ∑ σ, table f a σ (fun x => -log x) := by
  simp only [length,table_eval,Band.len_eq,neg_sub_neg,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun _ _ => mul_comm _ _

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Averaging a ray ledger over nonzero residue classes.
-/
noncomputable section
namespace OrderTriple.Torus
open Real Finset Filter MeasureTheory Kummer Carry
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {M N n : ℕ} [Fact M.Prime] {a b c d t x y u v : ℝ}
    {z z' : ZMod M} {h : (ZMod M)ˣ} {g g' : ℝ → (ZMod M)ˣ → ℝ}
def totalFloor (z : ZMod M) (c d : ℝ) : Book :=
  if z = 0 then ((M:ℝ)-1) • floorBook c 0 d else floorBook (M*c) 0 d - floorBook c 0 d

lemma total_tiny (z : ZMod M) (c d : ℝ) : Tiny (totalFloor z c d) := by
  unfold totalFloor
  split
  · exact (floor_tiny _ _ _).scale _
  exact (floor_tiny _ _ _).sub (floor_tiny _ _ _)

lemma total_ledger (z : ZMod M) (hc : 0 < c) (hd : 0 < d) :
    ∑ j : (ZMod M)ˣ, floorBook c (phase (z*j.val)) d = totalFloor z c d := by
  have hM := aux_one M
  have hc' : 0 < M*c := mul_pos (zero_lt_one.trans hM) hc
  apply (tiny_sum _ _ fun _ => floor_tiny _ _ _).unique (total_tiny _ _ _)
  intro t
  have hz : (0:ℝ) ∈ Set.Ico (0:ℝ) 1 := ⟨le_rfl,zero_lt_one⟩
  rw [LinearMap.sum_apply]
  simp only [floor_initial hc (phase_mem _) hd]
  unfold totalFloor
  by_cases ht : 0 < t ∧ t < d
  · simp only [ht,and_self,ite_true,stair]
    rw [averaged_eq (mul_pos hc ht.1).le,averaged]
    split <;> simp only [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,floor_initial hc hz hd,
      floor_initial hc' hz hd,ht,and_self,ite_true,stair,add_zero,mul_assoc]
    rw [mul_div_cancel₀ _ (sub_pos.mpr hM).ne']
  simp only [ite_eq_right ht,sum_const_zero]
  split <;> simp [LinearMap.smul_apply,floor_initial hc hz hd,floor_initial hc' hz hd,ht]

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
The label of the conjugate place gives the opposite character.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas 
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
open Carry Kummer MeasureTheory
variable {a : Profile K α} {w : ℝ → Gal(K/ℚ) → ℝ}
open Relief
open scoped ArithmeticFunction.vonMangoldt
variable (V : ∀ v : FinPlace K, Mosaic v.resPrime f) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    {Q : Finset Nat.Primes}
variable {u s : ℝ} {z : ZMod M}
open Edges Edges.Patch NumberField.ComplexEmbedding OAI.NumberTheory.Beal.Cone
open scoped ComplexConjugate
variable (τ : K →+* ℂ) (σ ρ : Gal(K/ℚ))
def marked : Gal(K/ℚ) ≃ (K →+* ℂ) :=
  Equiv.ofBijective (mark τ) (by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨mark_inj τ,?_⟩
    rw [NumberField.Embeddings.card,← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank])

def twin := (marked τ).symm (conjugate (mark τ σ))

lemma mark_twin : mark τ (twin τ σ) = conjugate (mark τ σ) :=
  (marked τ).apply_symm_apply _

lemma twin_ne [IsTotallyComplex K] : twin τ σ ≠ σ := by
  intro h
  have he := mark_twin τ σ
  rw [h] at he
  exact IsTotallyComplex.complexEmbedding_not_isReal _ (isReal_iff.mpr he.symm)

omit [IsGalois ℚ K] in
lemma at_mark (hζ : IsPrimitiveRoot ζ M) :
    mark τ σ ζ = τ ζ ^ (shade hζ σ).val.val := by
  have he : shade hζ σ = hζ.autToPow ℚ σ⁻¹ := by rw [shade,project,map_inv]
  change τ (σ⁻¹ ζ) = _
  rw [he,← hζ.autToPow_spec ℚ σ⁻¹,map_pow]

lemma twin_shade (hζ : IsPrimitiveRoot ζ M) :
    (shade hζ (twin τ σ)).val = -(shade hζ σ).val := by
  have he : mark τ (twin τ σ) ζ * mark τ σ ζ = 1 := by
    rw [mark_twin,mul_comm]
    change mark τ σ ζ * conj (mark τ σ ζ) = 1
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,
      (hζ.map_of_injective (mark τ σ).injective).norm'_eq_one (NeZero.ne M)]
    simp
  rw [at_mark _ _ hζ,at_mark _ _ hζ,← pow_add,
    (hζ.map_of_injective τ.injective).pow_eq_one_iff_dvd,← ZMod.natCast_eq_zero_iff,
    Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at he
  exact eq_neg_of_add_eq_zero_left he

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
From sums of floor ledgers to the two archimedean moments.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas 
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
open Carry Kummer MeasureTheory
variable {a : Profile K α} {w : ℝ → Gal(K/ℚ) → ℝ}
open Relief
open scoped ArithmeticFunction.vonMangoldt
variable (V : ∀ v : FinPlace K, Mosaic v.resPrime f) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    {Q : Finset Nat.Primes}
variable {u s : ℝ} {z : ZMod M}
variable (F₀ : ℝ → ℝ) (H : ℝ → ℝ → ℝ)
  (hF : ∀ x, 0 < x → floorBook x 0 d F₀ = H x d)
include hF in
lemma mean_book (hζ : IsPrimitiveRoot ζ M) (z : ZMod M) (hu : 0 < u) (hd : 0 < d) :
    ∑ σ, floorBook u (phase (z*(shade hζ σ).val)) d F₀ =
      Module.finrank ℚ K * bar z H u d := by
  rw [sum_classes hζ (fun j => floorBook u (phase (z*j.val)) d F₀),
    ← LinearMap.sum_apply,total_ledger z hu hd,degree_eq hζ,totalFloor,bar]
  have hm := aux_one M
  split
  · rw [LinearMap.smul_apply,smul_eq_mul,hF _ hu,mul_assoc]
  rw [LinearMap.sub_apply,hF _ hu,hF _ (mul_pos (zero_lt_one.trans hm) hu),mul_assoc,
    mul_div_cancel₀ _ (sub_pos.mpr hm).ne']

include hF in
lemma carry_mean (hs : Apart f) (hu : 0 < u) (hv : 0 < s) (hd : 0 < d)
    (hb : Encoded f hζ b (clip u s z d)) :
    ∑ σ, table f b σ F₀ = Module.finrank ℚ K * moment u s z H d := by
  have he (σ : Gal(K/ℚ)) :
      floorBook s 0 d F₀ = floorBook s (phase ((0:ZMod M)*(shade hζ σ).val)) d F₀ := by
    rw [zero_mul,phase_zero]
  simp only [table_clip hs hu hv hd hb,carryBook,LinearMap.sub_apply,sum_sub_distrib]
  rw [← show (∑ σ, floorBook s (phase ((0:ZMod M)*(shade hζ σ).val)) d F₀) =
    ∑ _ : Gal(K/ℚ), floorBook s 0 d F₀ from sum_congr rfl fun σ _ => (he σ).symm,
    mean_book F₀ H hF hζ z (add_pos hu hv) hd,mean_book F₀ H hF hζ z hu hd,
    mean_book F₀ H hF hζ 0 hv hd,moment,mul_sub,mul_sub]

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
The two conjugate slope primitives and the diagonal term.
-/
noncomputable section
namespace OrderTriple.Torus
open Real Finset Filter MeasureTheory Kummer Carry
open scoped Classical Topology BigOperators ArithmeticFunction.vonMangoldt Interval
variable {a b c d t x y u v : ℝ}
open intervalIntegral
lemma inv_score {f : ℝ → ℝ} (ha : 0 < a) (hb : a ≤ b)
    (hi : IntervalIntegrable f volume b⁻¹ a⁻¹) :
    Scored a b (fun t => f t⁻¹) (∫ t in b⁻¹..a⁻¹, f t) := by
  constructor
  · simp only [← one_div] at hi ⊢
    exact (reciprocal_int ha hb zero_lt_one hi).mul_continuousOn (rho_smooth ha hb).continuousOn
  simpa only [one_div,div_one] using reciprocal ha hb zero_lt_one f

lemma minus_score (ha : 0 < a) (hb : a ≤ b) (x : ℝ) :
    Scored a b (fun t => slopeLog (x-t⁻¹)) (hinge (x-b⁻¹) - hinge (x-a⁻¹)) := by
  apply (inv_score ha hb (slope_minus x _ _)).val
  rw [integral_comp_sub_left,(slope_piece _ _).eq]

lemma plus_score (ha : 0 < a) (hb : a ≤ b) (x : ℝ) :
    Scored a b (fun t => slopeLog (x+t⁻¹)) (hinge (x+a⁻¹) - hinge (x+b⁻¹)) := by
  apply (inv_score ha hb (slope_plus x _ _)).val
  rw [integral_comp_add_left,(slope_piece _ _).eq]

def axis (t : ℝ) := log t⁻¹ + 1 - Kummer.offset

def start (x : ℝ) := x * log x - Kummer.offset*x

lemma axis_score (ha : 0 < a) (hb : a ≤ b) :
    Scored a b axis (start a⁻¹ - start b⁻¹) := by
  have h := ((inv_score ha hb (slope_piece _ _).ii).sub ((Scored.whole ha hb).scale Kummer.offset))
  refine (h.val ?_).congr hb ?_
  · rw [(slope_piece _ _).eq,hinge,hinge,abs_of_pos (inv_pos.mpr ha),
      abs_of_pos (inv_pos.mpr (ha.trans_le hb)),start,start]
    ring
  intro t ht
  rw [axis,slope_pos (inv_pos.mpr (ha.trans_le ht.1)),add_comm,mul_one]

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Separation of the two places over a complex archimedean place.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas 
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
open Carry Kummer MeasureTheory
variable {a : Profile K α} {w : ℝ → Gal(K/ℚ) → ℝ}
open Relief
open scoped ArithmeticFunction.vonMangoldt
variable (V : ∀ v : FinPlace K, Mosaic v.resPrime f) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    {Q : Finset Nat.Primes}
variable {u s : ℝ} {z : ZMod M}
open Edges Edges.Patch NumberField.ComplexEmbedding OAI.NumberTheory.Beal.Cone
open scoped ComplexConjugate
variable (τ : K →+* ℂ) (σ ρ : Gal(K/ℚ))
def screen (y t : ℝ) :=
  if ρ = σ then slopeLog (y⁻¹-t⁻¹)
  else if ρ = twin τ σ then slopeLog (y⁻¹+t⁻¹) else 0

lemma kernel_eq (x y : ℝ) :
    kernel τ σ ρ x y = if ρ = σ then hinge (y-x)
      else if ρ = twin τ σ then -hinge (y+x) else 0 := by
  have he : related (mark τ σ) (mark τ ρ) ↔ ρ = σ ∨ ρ = twin τ σ := by
    unfold related
    rw [← mark_twin,(mark_inj τ).eq_iff,(mark_inj τ).eq_iff,eq_comm (a:=σ),
      eq_comm (a:=twin τ σ)]
  by_cases h : ρ = σ
  · subst ρ; simp [Patch.kernel,he,hook,Carry.hinge]
  simp only [Patch.kernel,he,ite_eq_right (Ne.symm h),false_or,h]
  split <;> rfl

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
The screen contribution of an endpoint and a band.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas 
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
open Carry Kummer MeasureTheory
variable {a : Profile K α} {w : ℝ → Gal(K/ℚ) → ℝ}
open Relief
open scoped ArithmeticFunction.vonMangoldt
variable (V : ∀ v : FinPlace K, Mosaic v.resPrime f) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    {Q : Finset Nat.Primes}
variable {u s : ℝ} {z : ZMod M}
open Edges Edges.Patch NumberField.ComplexEmbedding OAI.NumberTheory.Beal.Cone
open scoped ComplexConjugate
variable (τ : K →+* ℂ) (σ ρ : Gal(K/ℚ))
lemma screen_score (hc : 0 < c) (hd : c ≤ d) (y : ℝ) :
    Scored c d (screen τ σ ρ y)
      (Patch.kernel τ σ ρ d⁻¹ y⁻¹ - Patch.kernel τ σ ρ c⁻¹ y⁻¹) := by
  rw [kernel_eq,kernel_eq]
  by_cases h : ρ = σ
  · rw [ite_eq_left h,ite_eq_left h]
    exact (minus_score hc hd y⁻¹).congr hd fun t _ => by rw [screen,ite_eq_left h]
  by_cases ht : ρ = twin τ σ
  · simp only [ite_eq_right h,ite_eq_left ht,neg_sub_neg]
    refine (plus_score hc hd y⁻¹).congr hd ?_
    intro t _
    rw [screen,ite_eq_right h,ite_eq_left ht]
  simp only [ite_eq_right h,ite_eq_right ht,sub_zero]
  have he := (Scored.whole hc hd).scale 0
  simp only [zero_mul] at he
  exact he.congr hd fun t _ => by rw [screen,ite_eq_right h,ite_eq_right ht]

def interaction (I J : Band) :=
  curl (Patch.kernel τ σ ρ) I.lo⁻¹ I.hi⁻¹ J.lo⁻¹ J.hi⁻¹

lemma band_score (I J : Band) :
    Scored I.lo I.hi (fun t => screen τ σ ρ J.lo t - screen τ σ ρ J.hi t)
      (interaction τ σ ρ I J) := by
  apply ((screen_score τ σ ρ I.pos I.lt.le J.lo).sub
    (screen_score τ σ ρ I.pos I.lt.le J.hi)).val
  unfold interaction curl
  ring

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
The two endpoint functionals contributing to a row.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas 
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
open Carry Kummer MeasureTheory
variable {a : Profile K α} {w : ℝ → Gal(K/ℚ) → ℝ}
open Relief
open scoped ArithmeticFunction.vonMangoldt
variable (V : ∀ v : FinPlace K, Mosaic v.resPrime f) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    {Q : Finset Nat.Primes}
variable {u s : ℝ} {z : ZMod M}
open Edges Edges.Patch NumberField.ComplexEmbedding OAI.NumberTheory.Beal.Cone
open scoped ComplexConjugate
variable (τ : K →+* ℂ) (σ ρ : Gal(K/ℚ))
def reflected (f : α → Band) (b : Profile K α) (t : ℝ) :=
  ∑ ρ, table f b ρ (fun y => screen τ σ ρ y t)

lemma two_sides [IsTotallyComplex K] (f : α → Band) (b : Profile K α) (t : ℝ) :
    reflected τ σ f b t =
      table f b σ (fun y => slopeLog (y⁻¹-t⁻¹)) +
      table f b (twin τ σ) (fun y => slopeLog (y⁻¹+t⁻¹)) := by
  let L := table f b
  have he (ρ : Gal(K/ℚ)) : table f b ρ (fun y => screen τ σ ρ y t) =
      (if ρ = σ then L ρ (fun y => slopeLog (y⁻¹-t⁻¹)) else 0) +
      (if ρ = twin τ σ then L ρ (fun y => slopeLog (y⁻¹+t⁻¹)) else 0) := by
    by_cases h : ρ = σ
    · subst ρ
      simp only [screen,ite_true,ite_eq_right (twin_ne τ σ).symm,add_zero,L]
    by_cases ht : ρ = twin τ σ
    · simp only [screen,ite_eq_right h,ite_eq_left ht,zero_add,L]
    simp only [screen,ite_eq_right h,ite_eq_right ht,add_zero,L]
    exact map_zero _
  simp only [reflected,he,sum_add_distrib]
  simp [L]

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
The local archimedean action on a clipped carry.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas 
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
open Carry Kummer MeasureTheory
variable {a : Profile K α} {w : ℝ → Gal(K/ℚ) → ℝ}
open Relief
open scoped ArithmeticFunction.vonMangoldt
variable (V : ∀ v : FinPlace K, Mosaic v.resPrime f) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    {Q : Finset Nat.Primes}
variable {u s : ℝ} {z : ZMod M}
open Edges Edges.Patch NumberField.ComplexEmbedding OAI.NumberTheory.Beal.Cone
open scoped ComplexConjugate
variable (τ : K →+* ℂ) (σ ρ : Gal(K/ℚ))
def tone (f : α → Band) (b : Profile K α) (B t : ℝ) :=
  axis t * B - reflected τ σ f b t / 2

lemma tone_clip [IsTotallyComplex K] (hs : Apart f) (hu : 0 < u) (hv : 0 < s)
    (hd : 0 < d) (hb : Encoded f hζ b (clip u s z d)) (ht : t < d) :
    tone τ σ f b (clip u s z d t (shade hζ σ)) t =
      archJ u s (phase (z*(shade hζ σ).val)) d t := by
  rw [tone,two_sides,table_clip hs hu hv hd hb,table_clip hs hu hv hd hb,twin_shade,
    mul_neg,phase_neg,clip,ite_eq_left ht]
  simp only [pattern,digit,carryBook,LinearMap.sub_apply,floor_eval,archJ,rowJ,fore,aft,
    mirror_zero,axis]
  ring

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
The archimedean cost for one occupied band.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas 
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
open Carry Kummer MeasureTheory
variable {a : Profile K α} {w : ℝ → Gal(K/ℚ) → ℝ}
open Relief
open scoped ArithmeticFunction.vonMangoldt
variable (V : ∀ v : FinPlace K, Mosaic v.resPrime f) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    {Q : Finset Nat.Primes}
variable {u s : ℝ} {z : ZMod M}
open Edges Edges.Patch NumberField.ComplexEmbedding OAI.NumberTheory.Beal.Cone
open scoped ComplexConjugate
variable (τ : K →+* ℂ) (σ ρ : Gal(K/ℚ))
def bandBill (f : α → Band) (b : Profile K α) (I : Band) (B : ℝ) :=
  B * (start I.lo⁻¹ - start I.hi⁻¹) -
    (∑ ρ, ∑ j, b j ρ * interaction τ σ ρ I (f j))/2

lemma bill_score (f : α → Band) (b : Profile K α) (I : Band) (B : ℝ) :
    Scored I.lo I.hi (tone τ σ f b B) (bandBill τ σ f b I B) := by
  have hp (ρ : Gal(K/ℚ)) (_ : ρ ∈ univ) := Scored.sum univ
    (fun j _ => (band_score τ σ ρ I (f j)).scale (b j ρ))
  have he := ((axis_score I.pos I.lt.le).scale B).sub ((Scored.sum univ hp).scale (1/2))
  unfold bandBill
  simp only [one_div,inv_mul_eq_div] at he
  refine he.congr I.lt.le ?_
  intro t _
  rw [tone,reflected,mul_comm B]
  simp only [table_eval]

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Weighted integration against a recorded step function.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas 
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
open Carry Kummer MeasureTheory
variable {a : Profile K α} {w : ℝ → Gal(K/ℚ) → ℝ}
open Relief
open scoped ArithmeticFunction.vonMangoldt
variable (V : ∀ v : FinPlace K, Mosaic v.resPrime f) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    {Q : Finset Nat.Primes}
variable {u s : ℝ} {z : ZMod M}
include hf in
omit [IsGalois ℚ K] in
lemma mesh_score (hs : Apart f) (hw : Records f a w) (σ : Gal(K/ℚ))
    (F : ℝ → ℝ) (Y : α → ℝ)
    (he : ∀ i, Scored (f i).lo (f i).hi F (Y i)) :
    Scored c d (fun t => w t σ * F t) (∑ i, a i σ * Y i) := by
  have h (i : α) (_ : i ∈ univ) :=
    ((he i).scale (a i σ)).cut (f i).lt.le hf.edge.le
      (show Set.Ico (f i).lo (f i).hi ⊆ Set.Ico c d from fun t ht => hf.fit i t ht)
  refine (Scored.sum univ h).congr hf.edge.le ?_
  intro t ht
  by_cases he' : ∃ i, t ∈ f i
  · obtain ⟨i,hi⟩ := he'
    rw [sum_eq_single i,ite_eq_left (show t ∈ Set.Ico (f i).lo (f i).hi from hi),hw.agree i t hi]
    · exact fun j _ hji => ite_eq_right (fun hj => hji (hs j i t hj hi))
    simp
  push Not at he'
  rw [hw.off t (hf.start.trans_le ht.1) he',Pi.zero_apply,zero_mul]
  exact sum_eq_zero fun i _ =>
    ite_eq_right (show t ∉ Set.Ico (f i).lo (f i).hi from he' i)

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Exact match of the endpoint form with the lifted archimedean observable.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas 
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
open Carry Kummer MeasureTheory
variable {a : Profile K α} {w : ℝ → Gal(K/ℚ) → ℝ}
open Relief
open scoped ArithmeticFunction.vonMangoldt
variable (V : ∀ v : FinPlace K, Mosaic v.resPrime f) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    {Q : Finset Nat.Primes}
variable {u s : ℝ} {z : ZMod M}
open Edges Edges.Patch NumberField.ComplexEmbedding OAI.NumberTheory.Beal.Cone
open scoped ComplexConjugate
variable (τ : K →+* ℂ) (σ ρ : Gal(K/ℚ))
def archAt (f : α → Band) (a b : Profile K α) :=
  ∑ σ, ∑ i, a i σ * bandBill τ σ f b (f i) (b i σ)

def realForm (f : α → Band) (a b : Profile K α) :=
  𝔼 τ : K →+* ℂ, archAt τ f a b

include hf in
lemma arch_at_clip [IsTotallyComplex K] (hs : Apart f) (hw : Records f a w)
    (hu : 0 < u) (hv : 0 < s) (hb : Encoded f hζ b (clip u s z d)) :
    Scored c d (fun t => ∑ σ, w t σ * archJ u s (phase (z*(shade hζ σ).val)) d t)
      (archAt τ f a b) := by
  unfold archAt
  apply Scored.sum
  intro σ _
  apply mesh_score hf hs hw
  intro i
  refine (bill_score τ σ f b (f i) (b i σ)).congr (f i).lt.le ?_
  intro t ht
  rw [hb.atBand i t ht,Function.comp_apply]
  exact tone_clip τ σ hs hu hv (hf.start.trans hf.edge) hb (hf.fit i t ht).2

include hf in
lemma arch_clip [IsTotallyComplex K] (hs : Apart f) (hw : Records f a w)
    (hu : 0 < u) (hv : 0 < s) (hb : Encoded f hζ b (clip u s z d)) :
    Scored c d (fun t => ∑ σ, w t σ * archJ u s (phase (z*(shade hζ σ).val)) d t)
      (realForm f a b) := by
  let τ : K →+* ℂ := Classical.arbitrary _
  apply (arch_at_clip hf τ hs hw hu hv hb).val
  have he (τ' : K →+* ℂ) : archAt τ' f a b = archAt τ f a b :=
    (arch_at_clip hf τ' hs hw hu hv hb).unique (arch_at_clip hf τ hs hw hu hv hb)
  simp [realForm,he]

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Exact mass and length against a clipped carry.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas 
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
open Carry Kummer MeasureTheory
variable {a : Profile K α} {w : ℝ → Gal(K/ℚ) → ℝ}
open Relief
open scoped ArithmeticFunction.vonMangoldt
variable (V : ∀ v : FinPlace K, Mosaic v.resPrime f) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    {Q : Finset Nat.Primes}
variable {u s : ℝ} {z : ZMod M}
lemma clip_mass (hs : Apart f) (hu : 0 < u) (hv : 0 < s) (hd : 0 < d)
    (hb : Encoded f hζ b (clip u s z d)) :
    mass f b = Module.finrank ℚ K * moment u s z lengthMoment d := by
  rw [table_mass]
  exact carry_mean _ _ (fun x _ => floor_mass x d) hs hu hv hd hb

lemma clip_length (hs : Apart f) (hu : 0 < u) (hv : 0 < s) (hd : 0 < d)
    (hb : Encoded f hζ b (clip u s z d)) :
    length f b = Module.finrank ℚ K * moment u s z logMoment d := by
  rw [table_len]
  exact carry_mean _ _ (fun _ h => floor_len h hd) hs hu hv hd hb

lemma moment_unit (z : ZMod M) (j : UnitsM M) (u v : ℝ) (H : ℝ → ℝ → ℝ) (d : ℝ) :
    moment u v (z*j.val) H d = moment u v z H d := by
  simp [moment,bar,j.ne_zero]

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Scores for the reciprocal and logarithmic lengths.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas 
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
open Carry Kummer MeasureTheory
variable {a : Profile K α} {w : ℝ → Gal(K/ℚ) → ℝ}
open Relief
open scoped ArithmeticFunction.vonMangoldt
variable (V : ∀ v : FinPlace K, Mosaic v.resPrime f) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    {Q : Finset Nat.Primes}
variable {u s : ℝ} {z : ZMod M}
omit [IsGalois ℚ K] in
lemma measure_len (I : Band) : Scored I.lo I.hi (fun t => t) I.len := by
  have h : (fun t => t * rho t) = fun t => t⁻¹ := by
    ext t
    by_cases ht : t = 0
    · simp [ht]
    unfold rho
    field_simp
  constructor
  · rw [h]
    exact Mertens.inv_int I.pos I.lt.le
  rw [h,integral_inv_of_pos I.pos (I.pos.trans I.lt)]
  rfl

include hf in
omit [IsGalois ℚ K] in
lemma measure_sum (hs : Apart f) (hw : Records f a w) (B : Band → ℝ)
    (Y : ℝ → ℝ) (h : ∀ I : Band, Scored I.lo I.hi Y (B I)) :
    Scored c d (fun t => ∑ σ, w t σ * Y t) (∑ i, B (f i) * ∑ σ, a i σ) := by
  have he (σ : Gal(K/ℚ)) (_ : σ ∈ univ) :=
    mesh_score hf hs hw σ Y (fun i => B (f i)) fun i => h _
  apply (Scored.sum univ he).val
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => by rw [← sum_mul,mul_comm]

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
The symmetric product of the two first moments.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas 
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
open Carry Kummer MeasureTheory
variable {a : Profile K α} {w : ℝ → Gal(K/ℚ) → ℝ}
open Relief
open scoped ArithmeticFunction.vonMangoldt
variable (V : ∀ v : FinPlace K, Mosaic v.resPrime f) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    {Q : Finset Nat.Primes}
variable {u s : ℝ} {z : ZMod M}
def joint (f : α → Band) (a b : Profile K α) :=
  length f b / Module.finrank ℚ K * mass f a + mass f b / Module.finrank ℚ K * length f a

include hf in
lemma product_score (hs : Apart f) (hw : Records f a w) (hu : 0 < u) (hv : 0 < s)
    (hb : Encoded f hζ b (clip u s z d)) :
    Scored c d (fun t => ∑ σ, w t σ * (moment u s z logMoment d +
      moment u s z lengthMoment d * t)) (joint f a b) := by
  have h0 (I : Band) : Scored I.lo I.hi (fun _ => 1) I.width := by
    simpa only [Band.width,one_div] using Scored.whole I.pos I.lt.le
  have hn : (Module.finrank ℚ K:ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  rw [joint,clip_length hs hu hv (hf.start.trans hf.edge) hb,
    clip_mass hs hu hv (hf.start.trans hf.edge) hb,mul_div_cancel_left₀ _ hn,
    mul_div_cancel_left₀ _ hn]
  refine (((measure_sum hf hs hw _ _ h0).scale _).add
    ((measure_sum hf hs hw _ _ measure_len).scale _)).congr hf.edge.le ?_
  intro t _
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
The complete augmented bilinear pairing and its carry density.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas 
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
open Carry Kummer MeasureTheory
variable {a : Profile K α} {w : ℝ → Gal(K/ℚ) → ℝ}
open Relief
open scoped ArithmeticFunction.vonMangoldt
variable (V : ∀ v : FinPlace K, Mosaic v.resPrime f) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    {Q : Finset Nat.Primes}
variable {u s : ℝ} {z : ZMod M}
def augmented (V : ∀ v : FinPlace K, Mosaic v.resPrime f)
    (L : ∀ v : FinPlace K, Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
    (Q : Finset Nat.Primes) (a b : Profile K α) :=
  realForm f a b + joint f a b + finite V L hζ Q a b

include hf hn in
lemma aug_score [IsTotallyComplex K] (hs : Apart f) (hw : Records f a w)
    (hQ : ∀ p : Nat.Primes, p.val ≤ N → p ∈ Q)
    (hm : (⟨M,Fact.out⟩:Nat.Primes) ∈ Q) (hu : 0 < u) (hv : 0 < s)
    (hM : M*((u+s)*d) ≤ (N:ℝ)) (hb : Encoded f hζ b (clip u s z d)) :
    Scored c d (fun t => ∑ σ, w t σ * density u s (z*(shade hζ σ).val) d t)
      (augmented V L hζ Q a b) := by
  refine (((arch_clip hf hs hw hu hv hb).add (product_score hf hs hw hu hv hb)).add
    (finite_clip hf hn V L hw hQ hm hu hv hM hb)).congr hf.edge.le ?_
  intro t _
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun σ _ => by rw [Carry.density,moment_unit,moment_unit]; ring

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Weak convergence of the finite Galois sum.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas 
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
open Carry Kummer MeasureTheory
variable {a : Profile K α} {w : ℝ → Gal(K/ℚ) → ℝ}
open Relief
open scoped ArithmeticFunction.vonMangoldt
variable (V : ∀ v : FinPlace K, Mosaic v.resPrime f) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    {Q : Finset Nat.Primes}
variable {u s : ℝ} {z : ZMod M}
def pairLimit (hζ : IsPrimitiveRoot ζ M) (w : ℝ → Gal(K/ℚ) → ℝ)
    (u s : ℝ) (z : ZMod M) (c d : ℝ) :=
  ∑ σ, against (fun t => w t σ) (Carry.density u s (z*(shade hζ σ).val) d) c d

omit [IsGalois ℚ K] in
lemma pair_limit (hζ : IsPrimitiveRoot ζ M) (hw : ∀ σ, Carry.Test (fun t => w t σ))
    (hu : 0 < u) (hv : 0 < s) (z : ZMod M) (hc : 0 < c) :
    Tendsto (pairLimit hζ w u s z c) atTop (𝓝 0) := by
  have h (σ : Gal(K/ℚ)) (_ : σ ∈ univ) :=
    (weak_density hu hv (z*(shade hζ σ).val)).lim (hw σ) hc
  simpa only [sum_const_zero] using! tendsto_finsetSum univ h

omit [IsGalois ℚ K] in
lemma pair_score (hζ : IsPrimitiveRoot ζ M) (hw : ∀ σ, Carry.Test (fun t => w t σ))
    (hu : 0 < u) (hv : 0 < s) (z : ZMod M) (hc : 0 < c) (hd : c ≤ d) :
    Scored c d (fun t => ∑ σ, w t σ * Carry.density u s (z*(shade hζ σ).val) d t)
      (pairLimit hζ w u s z c d) := by
  unfold pairLimit
  apply Scored.sum
  intro σ _
  constructor
  · simp only [mul_assoc]
    exact (hw σ).var.ii hc hd (weighted_int hc hd ((weak_density hu hv _).ii hc hd))
  simp only [against,mul_assoc]

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
The lifted pairing for an arbitrary mesh realizing the two profiles.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas 
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
open Carry Kummer MeasureTheory
variable {a : Profile K α} {w : ℝ → Gal(K/ℚ) → ℝ}
open Relief
open scoped ArithmeticFunction.vonMangoldt
variable (V : ∀ v : FinPlace K, Mosaic v.resPrime f) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    {Q : Finset Nat.Primes}
variable {u s : ℝ} {z : ZMod M}
lemma large_primes (N : ℕ) :
    ∀ᶠ Q : Finset Nat.Primes in atTop, ∀ p : Nat.Primes, p.val ≤ N → p ∈ Q := by
  have h : {p : Nat.Primes | p.val ≤ N}.Finite :=
    (Set.finite_Iic N).preimage (show Function.Injective (fun p : Nat.Primes => p.val)
      from Subtype.val_injective).injOn
  filter_upwards [eventually_ge_atTop h.toFinset] with Q hQ p hp
  exact hQ (h.mem_toFinset.mpr hp)

include hf in
lemma null_pair [IsTotallyComplex K] (hs : Apart f) (hw : Records f a w)
    {y : ℝ → Gal(K/ℚ) → ℝ} (hy : ∀ σ, Carry.Test (fun t => y t σ))
    (he : ∀ t ∈ Set.Ico c d, w t = y t)
    (hu : 0 < u) (hv : 0 < s) (hb : Encoded f hζ b (clip u s z d)) :
    ∀ᶠ Q : Finset Nat.Primes in atTop, augmented V L hζ Q a b = pairLimit hζ y u s z c d := by
  obtain ⟨N,hN⟩ := exists_nat_ge (max (d/c) (M*((u+s)*d)))
  have hn' := (div_le_iff₀ hf.start).mp ((le_max_left _ _).trans hN)
  have hM := (le_max_right _ _).trans hN
  filter_upwards [large_primes N,
    eventually_ge_atTop ({⟨M,Fact.out⟩} : Finset Nat.Primes)] with Q hQ hm
  have hc := aug_score hf hn' V L hs hw hQ (hm (mem_singleton_self _)) hu hv hM hb
  apply hc.unique
  exact (pair_score hζ hy hu hv z hf.start hf.edge.le).congr hf.edge.le fun t ht =>
    by rw [he t ht]

end OrderTriple.Torus
end
