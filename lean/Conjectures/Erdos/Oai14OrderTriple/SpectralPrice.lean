import Conjectures.Erdos.Oai14OrderTriple.Conjugates2

/-
SPDX-License-Identifier: Apache-2.0
The target multiplicities on the unit bands for the two local profiles.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Edges.Patch OrderTriple.Energy
variable {l Z i : ℕ} (c : Cover)
def shape : Cover → ℕ → ℕ
  | .D, i => if i < 1 then 2 else if i < 4 then 1 else 0
  | .X, i => if i < 3 then 2 else 0

lemma shape_short (h : 4 ≤ i) : shape c i = 0 := by
  cases c <;> simp only [shape] <;> split_ifs <;> omega

lemma shape_le (i : ℕ) : shape c i ≤ 2 := by
  cases c <;> simp only [shape] <;> split_ifs <;> omega

lemma edge_iff (h : edge i ≤ t) (ht : t < edge (i+1)) (q : ℕ) :
    t < (q:ℝ)+1 ↔ i < q := by
  rw [edge_add] at ht
  unfold edge at *
  constructor
  · intro h₁
    exact_mod_cast (show (i:ℝ) < q by linarith)
  intro hi
  have h₁ : (i:ℝ)+1 ≤ q := by exact_mod_cast hi
  linarith

lemma depicts_shape (hN : 4 ≤ N) : Depicts (units N) (fun i => shape c i.val) c where
  val i y hy := by
    obtain ⟨he,ht⟩ := (units_mem i).mp hy
    have h₁ : ¬ y < 1 := by unfold edge at he; linarith [(show 0 ≤ (i.val:ℝ) by positivity)]
    have h₂ := edge_iff he ht 1
    have h₄ := edge_iff he ht 3
    have h₅ := edge_iff he ht 4
    norm_num at h₂ h₄ h₅
    cases c <;> simp [shape,Column.multiplicity,h₁,h₂,h₄,h₅]
  cover y hy := by
    have h : 1 ≤ y ∧ y < 5 := by
      cases c <;> simp only [Column.multiplicity] at hy <;>
        split_ifs at hy <;> first | contradiction | exact ⟨by linarith,by linarith⟩
    apply units_cover h.1
    exact lt_of_lt_of_le h.2 ((show (5:ℝ) ≤ edge 4 by norm_num [edge]).trans
      (edge_mono.monotone hN))

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Restrict a mosaic to the first B unit bands without changing its subdivision or period.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {p : Nat.Primes} {v : FinPlace K} {Q : Finset Nat.Primes}
variable (hn : B ≤ N) (A : Mosaic p (units N))

def smaller (hn : B ≤ N) (A : Mosaic p (units N)) : Mosaic p (units B) where
  n := A.n
  pos := A.pos
  base := A.base
  period := A.period
  starts i := by rw [← units_prefix hn]; exact A.starts _
  stops i := by rw [← units_prefix hn]; exact A.stops _
  separate i j h t h₁ h₂ := h (units_apart _ i j t h₁ h₂)
  pieces := A.pieces
  inner := A.inner
  apart := A.apart
  cover := A.cover
  stable E h m i := by rw [← units_prefix hn]; exact A.stable E h m _

def includeHit (hn : B ≤ N) (A : Mosaic p (units N)) (E : ↥A.pieces)
    (j : (smaller hn A).Hits E) : A.Hits E :=
  ⟨(j.val.1, j.val.2.castLE hn),mem_filter.mpr ⟨mem_univ _, by
    change lift p j.val.1 E.val ≤ units N (j.val.2.castLE hn)
    rw [units_prefix]
    exact (smaller hn A).lies j⟩⟩

lemma hit_inj (E : ↥A.pieces) : Function.Injective (includeHit hn A E) := by
  intro i j he
  exact (smaller hn A).distinct E (congrArg (fun z : A.Hits E => z.val.1) he)

lemma hit_onto (E : ↥A.pieces) (j : A.Hits E) (hj : j.val.2.val < B) :
    ∃ i, includeHit hn A E i = j := by
  let i : Fin B := ⟨_,hj⟩
  have hi : lift p j.val.1 E.val ≤ units B i := by
    rw [← units_prefix hn]
    exact A.lies j
  exact ⟨⟨(j.val.1,i),mem_filter.mpr ⟨mem_univ _,hi⟩⟩,A.distinct E rfl⟩

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
The local bilinear fee of a supported stream is unchanged by extending the ambient mesh.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {p : Nat.Primes} {v : FinPlace K} {Q : Finset Nat.Primes}
variable (hn : B ≤ N) (A : Mosaic v.resPrime (units N))
def raiseHit (hn : B ≤ N) (A : Mosaic v.resPrime (units N)) (E : ↥A.pieces)
    (i : (smaller hn A).Bundle E) : A.Bundle E := (includeHit hn A E i.1,i.2)

omit [IsGalois ℚ K] in
lemma raise_inj (E : ↥A.pieces) : Function.Injective (raiseHit hn A E) :=
  fun _ _ he => Prod.ext (hit_inj hn A E (congrArg Prod.fst he)) (congrArg (fun z : A.Bundle E => z.2) he)

omit [IsGalois ℚ K] in
lemma omitted_zero (ha : OnCore B a) (E : ↥A.pieces) (i : A.Bundle E)
    (h : i ∉ Set.range (raiseHit hn A E)) : cut N a i.1.val.2 i.2 = 0 := by
  have he : B ≤ i.1.val.2.val := by
    by_contra! h'
    obtain ⟨k,hk⟩ := hit_onto hn A E i.1 h'
    exact h ⟨(k,i.2),Prod.ext hk rfl⟩
  simp [cut,ha _ he]

lemma cut_raw (ha : OnCore B a) (F : Fontaine v.resPrime) :
    raw A F (cut N a) (cut N a) = raw (smaller hn A) F (cut B a) (cut B a) := by
  symm
  refine sum_congr rfl fun E _ => congrArg (E.val.width * ·) ?_
  unfold Prism.bilinear
  refine Fintype.sum_of_injective _ (raise_inj hn A E) _ _ (fun i hi => ?_) (fun i => ?_)
  · simp [omitted_zero hn A ha E i hi]
  refine congrArg (cut B a i.1.val.2 i.2 * ·) ?_
  refine Fintype.sum_of_injective _ (raise_inj hn A E) _ _ (fun j hj => ?_) (fun j => ?_)
  · simp [omitted_zero hn A ha E j hj]
  rfl

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
The full augmented energy on a supported stream only sees the corresponding initial segment.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {p : Nat.Primes} {v : FinPlace K} {Q : Finset Nat.Primes}
lemma cut_energy (hn : B ≤ N) (ha : OnCore B a)
    (V : ∀ v : FinPlace K, Mosaic v.resPrime (units N)) :
    energy hζ a a ⟨N,V,Q⟩ = energy hζ a a ⟨B,fun v => smaller hn (V v),Q⟩ := by
  unfold energy augmented
  simp only [real_prefix hn ha,joint_prefix hn ha]
  unfold Torus.finite
  congr 1
  refine sum_congr rfl fun v _ => ?_
  unfold localForm
  rw [mul_sub,mul_sub,cut_raw hn _ ha]
  exact congrArg (· - _) (fee_prefix hζ hn ha v)

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
The zero phase has the same density for every auxiliary prime.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {p : Nat.Primes} {v : FinPlace K} {Q : Finset Nat.Primes}
lemma ascend_plain (x : ℝ) (n : ℕ) :
    ascend (0 : ZMod M) x n = (⌊n*x⌋₊ : ℝ) := by
  simp [ascend,averaged,phase_zero]

lemma density_plain (u v b : ℝ) :
    Carry.density u v (0 : ZMod M) b = Carry.density u v (0 : ZMod 2) b := by
  funext t
  simp [Carry.density,phase_zero,moment,bar,Carry.price,paid,salt_zero,Carry.upper,Carry.raised,ascend_plain]

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
The three unshifted binary carries used to form the central orders.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {p : Nat.Primes} {v : FinPlace K} {Q : Finset Nat.Primes}
variable (i j : Fin 3)
def freq (i : Fin 3) := ((2^(i.val+1) : ℕ):ℝ)⁻¹
lemma freq_pos : 0 < freq i := by unfold freq; positivity

lemma zero_jump (d : ℕ) : FixedJump ((2^d:ℕ):ℝ)⁻¹ 0 :=
  ⟨2^d,0,by positivity,rfl,by simp⟩

def lamp (M : ℕ) [Fact M.Prime] (i : Fin 3) : Pulse M where
  u := freq i
  v := freq i
  z := 0
  hu := freq_pos i
  hv := freq_pos i
  plus x := by
    have he : freq i + freq i = ((2^i.val:ℕ):ℝ)⁻¹ := by
      simp only [freq,pow_succ,Nat.cast_mul,Nat.cast_ofNat,mul_inv]
      ring
    rw [he,zero_mul,phase_zero]
    exact zero_jump _
  left x := by rw [zero_mul,phase_zero]; exact zero_jump _
  right := zero_jump _

def litBit (i : Fin 3) (t : ℝ) := Carry.digit (freq i) (freq i) 0 t

lemma signal_lamp (x : UnitsM M) (t : ℝ) : (lamp M i).signal t x = litBit i t := by
  simp [Pulse.signal,Torus.pattern,lamp,phase_zero,litBit]

def brightness (r : ℕ) := ∑ i : Fin 3, (lamp 2 i).count r 1

lemma brightness_le (r : ℕ) : brightness r ≤ 3 :=
  (sum_le_sum fun i _ => (lamp 2 i).count_le 1 r).trans_eq (by simp)

lemma brightness_pos (r : ℕ) (h : r < 4) : 1 ≤ brightness r := by
  rw [brightness,Fin.sum_univ_three]
  interval_cases r <;>
    norm_num [Pulse.count,signal_lamp,litBit,
      Carry.digit,stair,freq,edge]

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Separate the unshifted pairing into the Galois degree and a single scalar tending to zero.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {p : Nat.Primes} {v : FinPlace K} {Q : Finset Nat.Primes}
variable (i j : Fin 3)
def bitLimit (i j : Fin 3) (N : ℕ) :=
  against (litBit i) (Carry.density (freq j) (freq j) (0:ZMod 2) (edge N)) 1 (edge N)

lemma bit_zero : Tendsto (bitLimit i j) atTop (𝓝 0) :=
  ((weak_density (freq_pos j) (freq_pos j) (0:ZMod 2)).lim
    (test_digit (freq_pos i) (freq_pos i) (show (0:ℝ) ∈ Set.Ico 0 1 from
      ⟨le_rfl,one_pos⟩)) one_pos).comp edge_limit

def traceLimit (N : ℕ) := ∑ i, ∑ j, bitLimit i j N

lemma trace_zero : Tendsto traceLimit atTop (𝓝 0) := by
  simpa only [sum_const_zero] using! tendsto_finsetSum univ fun i _ =>
    tendsto_finsetSum univ fun j _ => bit_zero i j

omit [IsGalois ℚ K] in
lemma bit_value :
    pairLimit hζ ((lamp M i).stream hζ) (lamp M j).u (lamp M j).v (lamp M j).z 1 (edge N) =
      Fintype.card Gal(K/ℚ) * bitLimit i j N := by
  simp only [pairLimit,Pulse.stream,signal_lamp,show (lamp M j).z = 0 from rfl,
    zero_mul,density_plain,sum_const,card_univ,nsmul_eq_mul]
  rfl

lemma bit_pair [IsTotallyComplex K] (hn : 0 < N) (V : ∀ v : FinPlace K, Mosaic v.resPrime (units N)) :
    ∀ᶠ Q in atTop, energy hζ ((lamp M i).flow hζ) ((lamp M j).flow hζ) ⟨N,V,Q⟩ =
      Fintype.card Gal(K/ℚ) * bitLimit i j N := by
  filter_upwards [read_pair hζ (lamp M j) ((lamp M i).reads hζ) hn V] with Q hQ
  exact hQ.trans (bit_value hζ i j)

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Combine the short target profile and a nonnegative central shift on its support.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Edges.Patch OrderTriple.Energy
variable {l Z i : ℕ} (c : Cover)
def beam (B r : ℕ) := if r < B then brightness r else 0

lemma beam_le (B r : ℕ) : beam B r ≤ 3 := by
  unfold beam
  split
  · exact brightness_le _
  exact Nat.zero_le _

lemma beam_dom (hB : 4 ≤ B) (r : ℕ) : shape c r ≤ 2 * beam B r := by
  by_cases hr : r < 4
  · rw [beam,ite_eq_left (hr.trans_le hB)]
    exact (shape_le c r).trans (by have := brightness_pos r hr; omega)
  rw [shape_short c (le_of_not_gt hr)]
  exact Nat.zero_le _

def targetRecipe (hB : 4 ≤ B) (hZ : 8*l ≤ Z) : Recipe B l Z where
  base := shape c
  shift r := 2*l*beam B r - l*shape c r
  away r hr := by simp [shape_short c (hB.trans hr),beam,hr.not_gt]
  size r := by
    have he : l * shape c r ≤ 2*l*beam B r :=
      (Nat.mul_le_mul_left l (beam_dom c hB r)).trans_eq (by ring)
    have hv := Nat.mul_le_mul_left (2*l) (beam_le B r)
    have hw := Nat.mul_le_mul_left l (shape_le c r)
    rw [show shape c r * (2*l) = 2*(l*shape c r) by ring]
    omega

lemma target_mid (hB : 4 ≤ B) (hZ : 8*l ≤ Z) (r : ℕ) :
    (targetRecipe c hB hZ).atLevel l r = 2*l*beam B r := by
  change 2*l*beam B r - l*shape c r + shape c r*l = _
  rw [mul_comm (shape c r),Nat.sub_add_cancel]
  exact (Nat.mul_le_mul_left l (beam_dom c hB r)).trans_eq (by ring)

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Compute the exact full pairing of all three unshifted streams on their finite mesh.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {p : Nat.Primes} {v : FinPlace K} {Q : Finset Nat.Primes}
variable (i j : Fin 3)
def totalStream (K : Type) [Field K] [NumberField K] : Stream K := fun i _ => brightness i

omit [IsGalois ℚ K] in
lemma total_lamps : totalStream K = ∑ i, (lamp M i).flow hζ := by
  funext r σ
  simp only [totalStream,brightness,Nat.cast_sum,Finset.sum_apply,Pulse.flow]
  exact sum_congr rfl fun i _ => by simp only [Pulse.count_val,signal_lamp]

lemma total_energy [IsTotallyComplex K] (hn : 0 < N)
    (V : ∀ v : FinPlace K, Mosaic v.resPrime (units N)) :
    ∀ᶠ Q in atTop, energy hζ (totalStream K) (totalStream K) ⟨N,V,Q⟩ =
      Fintype.card Gal(K/ℚ) * traceLimit N := by
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j =>
    bit_pair hζ i j hn V] with Q hQ
  rw [total_lamps hζ,energy_sum,traceLimit,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [energy_symm,energy_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [energy_symm]
  exact hQ i j

end OrderTriple.Realization
end
