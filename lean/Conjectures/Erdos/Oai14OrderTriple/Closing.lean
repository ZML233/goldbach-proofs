import Conjectures.Erdos.Oai14OrderTriple.Conjugates2

/-
SPDX-License-Identifier: Apache-2.0
Single-conjugate changes supply the two sweeps of the symmetric clipping algorithm.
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
variable {x y : UnitsM M}
variable {τ σ ρ : Gal(K/ℚ)} {Z l k m : ℕ}
variable [IsTotallyComplex K] [NeZero B] {hw : wide M B} {s : Rates}
  {T : LeafMap Z (Portions B Z)} (a : Recipe B l s.Z)
variable {hζ : IsPrimitiveRoot ζ M} (hb : AllBanks hζ hw T s N)
variable [NeZero N]
include hb in
lemma supply_at (τ : Gal(K/ℚ)) :
    Supply K (region hζ N a (Torus.shade hζ τ))
      (sourceMenu hζ T N) (mayExit (units N) hζ (sortSize K))
      (realCost (units N)) s l (solo (a.coeff N)) (duet (a.coeff N))
      (slopeAt hζ a (Torus.shade hζ τ) N) :=
  ⟨serve_center a hb τ,fun _ hσ _ _ hm hk => serve_in a hb hσ hm hk,
    fun _ hσ m i k _ _ _ => region_motion hζ a _ hσ m i k⟩

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Combine the isolated clusters and all symmetric powers using the uniform catalogue.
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
variable {x y : UnitsM M}
variable {τ σ ρ : Gal(K/ℚ)} {Z l k m : ℕ}
variable [IsTotallyComplex K] [NeZero B] {hw : wide M B} {s : Rates}
  {T : LeafMap Z (Portions B Z)} (a : Recipe B l s.Z)
variable {hζ : IsPrimitiveRoot ζ M} (hb : AllBanks hζ hw T s N)
variable [NeZero N] {w : ℝ} {j d₀ : ℕ}

def Recipe.orders (a : Recipe B l Z) (N : ℕ) := fun i : Fin N => a.base i.val
def Recipe.shifts (a : Recipe B l Z) (N : ℕ) := fun i : Fin N => a.shift i.val

include hb in
lemma run_districts (F : Bases K Gal(K/ℚ) (MonoIdx l) w) (hc : Capacity (MonoIdx l) s w)
    (hj : j*d₀ = l) :
    Runs (sourceMenu hζ T N) (mayExit (units N) hζ (sortSize K)) (empty K _)
      (F.live Prod.snd (progression (2*l) (a.orders N) (a.shifts N)))
      (Fintype.card Gal(K/ℚ) * (rows l*s.packetQuota j))
      (Fintype.card Gal(K/ℚ) * (rows l*(solo (a.central N)+duet (a.central N)) +
        (capEnd (solo (a.coeff N)) (duet (a.coeff N)) l d₀ + rows l*s.costQuota j)))
      (overhead (Fintype.card Gal(K/ℚ)) j*w) := by
  have hM : 2 < M := by have := wide_nat hw; have := NeZero.ne B; omega
  exact gather_all (A:=realCost (units N)) F hc (zero_exit hζ hM) hj
    (fun τ => region hζ N a (Torus.shade hζ τ))
    (fun _ => rfl) (fun _ => in_circle.mpr (Or.inl rfl))
    (fun _ _ he => circle_eq hζ he) (fun _ => region_place hζ a _)
    (fun τ => ⟨_,supply_at a hb τ⟩) (fun _ => center_price hζ a _)

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Explicit normalization of the symmetric index and the row count.
-/
noncomputable section
namespace OrderTriple.Realization
open Real Filter Finset OrderTriple.Sym OrderTriple.Exchange
open scoped Classical BigOperators Topology
variable {B Z l d₀ e j k H a M d : ℕ} {s : Rates} {x w δ η ε C : ℝ}
lemma index_formula (n : ℕ) :
    Sym.index n = (n:ℝ)*(n+1)*(n+2)/6 := by
  let g : ℕ → ℝ := fun i => i*((i:ℝ)-1)*((2*i-1)/3 - n/2)
  have h (i : ℕ) : (i:ℝ)*(2*i-n) = g (i+1) - g i := by
    simp only [g,Nat.cast_add,Nat.cast_one]
    ring
  rw [Sym.index,Fin.sum_univ_eq_sum_range (fun i => (i:ℝ)*(2*i-n))]
  simp only [h,sum_range_sub]
  simp only [g,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
  ring

lemma count_rows (l : ℕ) : rows l = ((2*l:ℕ):ℝ)+1 := by
  simp [Exchange.rows,MonoIdx]

lemma rows_pos (l : ℕ) : 0 < rows l := by rw [count_rows]; positivity

lemma index_lower (l : ℕ) : rows l*(l:ℝ)^2/2 ≤ Sym.index (2*l) := by
  rw [index_formula,count_rows,Nat.cast_mul,Nat.cast_ofNat]
  have h : (0:ℝ) ≤ l := by positivity
  nlinarith [sq_nonneg (l:ℝ),pow_nonneg h 3]

lemma twice_rows (l : ℕ) : (Fintype.card (MonoIdx l ⊕ MonoIdx l):ℝ) = 2*rows l := by
  rw [Fintype.card_sum,Nat.cast_add,two_mul (Exchange.rows l)]
  rfl

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
The logarithmic allowance charged to the input packets and finite test flags.
-/
noncomputable section
namespace OrderTriple.Realization
open Real Filter Finset OrderTriple.Sym OrderTriple.Exchange
open scoped Classical BigOperators Topology
variable {B Z l d₀ e j k H a M d : ℕ} {s : Rates} {x w δ η ε C : ℝ}
def matrixFactor (e j : ℕ) (w : ℝ) : ℝ :=
  8*(overhead e j*w + e^2 + (overhead e j*w + e)) + 10

def matrixLoad (B Z e l : ℕ) (p x : ℝ) :=
  e * (rows l*p) * (e * ((Z:ℝ) + 2*B*(2*Z))) + x * (rows l * ((2*l:ℕ):ℝ))

def matrixError (B Z e l j : ℕ) (w p x : ℝ) :=
  matrixFactor e j w * matrixLoad B Z e l p x

def costMain (e l d₀ : ℕ) (trace β q : ℝ) :=
  e * rows l * (4*(l:ℝ)^2*trace + 2*d₀*|β| * l + q)

lemma simplify_price {I P X α β y z q R : ℝ}
    (hI : I = Sym.index (2*l)) (hX : α - β = 2*X)
    (h : 2*(e*I)*P ≤
      e*(rows l*y + (capEnd α β l d₀ + rows l*q)) +
      rows l * (e * (((2*l:ℕ):ℝ)^2 * z - y)) + R) :
    e * I * (2*P - X) ≤ costMain e l d₀ z β q + R := by
  rw [capEnd,hX,← hI,Nat.cast_mul,Nat.cast_ofNat] at h
  unfold costMain
  linear_combination h

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Pick the number of leaves and a residue threshold with controlled overshoot.
-/
noncomputable section
namespace OrderTriple.Realization
open Real Filter Finset OrderTriple.Sym OrderTriple.Exchange
open scoped Classical BigOperators Topology
variable {B Z l d₀ e j k H a M d : ℕ} {s : Rates} {x w δ η ε C : ℝ}
lemma select_slots (hl : 0 < l) :
    ∃ h : ℕ, 8*l ≤ 2^h-1 ∧ 2^h-1 ≤ 16*l := by
  obtain ⟨h,ha,hb⟩ := exists_nat_pow_near (show 1 ≤ 8*l by omega) (show 1 < (2:ℕ) by decide)
  refine ⟨h+1,by omega,?_⟩
  rw [pow_succ]
  omega

lemma select_threshold (hk : 1 ≤ k) (hkZ : k ≤ Z) :
    ∃ H : ℕ, 2*Z ≤ k*H ∧ k*H ≤ 3*Z := by
  refine ⟨2*Z/k+1,?_⟩
  have he := Nat.mod_add_div (2*Z) k
  have hm := Nat.mod_lt (2*Z) hk
  rw [Nat.mul_add,Nat.mul_one]
  omega

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Reduce the sum of prices to the total fee for one sequence of scalar operations.
-/
noncomputable section
namespace OrderTriple.Realization
open Real Filter Finset OrderTriple.Sym OrderTriple.Exchange
open scoped Classical BigOperators Topology
variable {B Z l d₀ e j k H a M d : ℕ} {s : Rates} {x w δ η ε C : ℝ}
structure Quiet (s : Rates) (η : ℝ) : Prop where
  pos : 1 ≤ s.k
  fees : s.k * s.fee ≤ 5*η*(s.Z:ℝ)^2
  tail : s.tail ≤ η*s.Z

lemma quiet_cost (h : Quiet s η) (hη : 0 ≤ η) (j : ℕ) :
    s.costQuota j ≤ 64*(1+2*j)*η*(s.Z:ℝ)^2 := by
  have hk : (1:ℝ) ≤ s.k := by exact_mod_cast h.pos
  have hp := s.pay0
  have hr := s.result0
  have ht := mul_nonneg s.tail0 (show (0:ℝ) ≤ s.T by positivity)
  have hf : s.pay + s.result ≤ 5*η*(s.Z:ℝ)^2 :=
    (show s.pay+s.result ≤ s.fee from le_add_of_nonneg_right ht).trans
      ((le_mul_of_one_le_left (show 0 ≤ s.fee by unfold Rates.fee; positivity) hk).trans h.fees)
  have he := mul_nonneg hη (sq_nonneg (s.Z:ℝ))
  have hs : s.sink ≤ 15*η*(s.Z:ℝ)^2 := by
    unfold Rates.sink
    linarith only [hf,hp,h.fees]
  have hu : s.supply ≤ 47*η*(s.Z:ℝ)^2 := by
    unfold Rates.supply
    linarith only [hs,hf,hr,mul_le_mul_of_nonneg_right h.tail (Nat.cast_nonneg (α:=ℝ) s.Z)]
  have hv : s.loose ≤ 62*η*(s.Z:ℝ)^2 := by
    unfold Rates.loose
    linarith only [hu,hs]
  rw [Rates.costQuota]
  have hj : 0 ≤ 2*(j:ℝ) := by positivity
  linarith only [he,hu,mul_le_mul_of_nonneg_left hv hj,mul_nonneg hj he]

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
The quadratic cost of the terminal residual is divided by the number of comparisons.
-/
noncomputable section
namespace OrderTriple.Realization
open Real Filter Finset OrderTriple.Sym OrderTriple.Exchange
open scoped Classical BigOperators Topology
variable {B Z l d₀ e j k H a M d : ℕ} {s : Rates} {x w δ η ε C : ℝ}
lemma fee_power {K H Z t : ℝ} (hc : 0 ≤ C) (hk : 0 < K)
    (hh : 0 ≤ H) (hz : 1 ≤ Z) (hη : 0 ≤ η)
    (hkH : K * H ≤ 3*Z) (hC : 9*C ≤ η*K) (hZ : K*(C+2) ≤ η*Z)
    (ht : t ≤ η*Z) :
    K*((Z*C+1)+(C*H^2+1)+t*H) ≤ 5*η*Z^2 := by
  have hz' := zero_le_one.trans hz
  have h₁ : K*(Z*C+2) ≤ η*Z^2 := by
    linarith only [mul_le_mul_of_nonneg_right hZ hz',mul_le_mul_of_nonneg_left hz hk.le]
  have h₂ : K*(C*H^2) ≤ η*Z^2 := by
    apply le_of_mul_le_mul_left _ hk
    have hb := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg hk.le hh) hkH 2) hc
    linarith only [hb,mul_le_mul_of_nonneg_right hC (sq_nonneg Z)]
  have h₃ : K*(t*H) ≤ 3*η*Z^2 := by
    linarith only [mul_le_mul_of_nonneg_left hkH (mul_nonneg hη hz'),
      mul_le_mul_of_nonneg_right ht (mul_nonneg hk.le hh)]
  linarith only [h₁,h₂,h₃]

def tolerance (δ : ℝ) (j : ℕ) := δ/(256*64*(1+2*j))

lemma tolerance_pos (hδ : 0 < δ) (j : ℕ) : 0 < tolerance δ j := by
  unfold tolerance
  positivity

lemma quota_bound (h : Quiet s (tolerance δ j)) (hδ : 0 < δ) (hz : s.Z ≤ 16*l) :
    s.costQuota j ≤ δ*(l:ℝ)^2 := by
  have hη := tolerance_pos hδ j
  have hZ : (s.Z:ℝ) ≤ 16*l := by exact_mod_cast hz
  refine (quiet_cost h hη.le j).trans ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hZ 2) (by positivity :
    0 ≤ 64*(1+2*(j:ℝ))*tolerance δ j)).trans_eq ?_
  unfold tolerance
  field_simp
  ring

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
A width growing linearly with a parameter covers rows growing quadratically.
-/
noncomputable section
namespace OrderTriple.Realization
open Real Filter Finset OrderTriple.Exchange
open scoped Classical BigOperators Topology
variable {B Z l d₀ e j k H a M d : ℕ} {s : Rates} {x w δ η ε C : ℝ}
def sampleRates (k : ℕ) : Rates :=
  ⟨0,0,k,0,by simp,0,0,0,le_rfl,le_rfl,le_rfl⟩

structure Tall (j k : ℕ) (U : ℝ) : Prop where
  jpos : 1 ≤ j
  slope : 6*j ≤ U
  inside : (sampleRates k).timeIn ≤ U
  outside : (sampleRates k).timeOut ≤ U

lemma exists_tall (hj : 1 ≤ j) (k : ℕ) : ∃ U, Tall j k U := by
  exact ⟨max (6*j) (max (sampleRates k).timeIn (sampleRates k).timeOut),
    hj,le_max_left _ _,le_trans (le_max_left _ _) (le_max_right _ _),
    le_trans (le_max_right _ _) (le_max_right _ _)⟩

def windowHeight (U : ℝ) (a : ℕ) : ℝ := 4+U*a

variable {U : ℝ}
lemma Tall.nonneg (h : Tall j k U) : 0 ≤ U := (by positivity : 0 ≤ 6*(j:ℝ)).trans h.slope

lemma Tall.doubles (h : Tall j k U) (ha : 1 ≤ a) :
    2*rows (j*a^2) ≤ exp (windowHeight U a - 4) := by
  have hj : (1:ℝ) ≤ j := by exact_mod_cast h.jpos
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hu := h.nonneg
  have h₁ : (1:ℝ) ≤ j*(a:ℝ)^2 :=
    one_le_mul_of_one_le_of_one_le hj (one_le_pow₀ ha')
  have h₂ := mul_le_mul_of_nonneg_right hj (show 0 ≤ j*(a:ℝ)^2 by positivity)
  rw [count_rows,windowHeight,add_sub_cancel_left]
  push_cast
  apply le_trans _ (pow_div_factorial_le_exp _ (by positivity) 2)
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ 6*(j:ℝ)*a)
    (mul_le_mul_of_nonneg_right h.slope (Nat.cast_nonneg a)) 2
  norm_num [Nat.factorial]
  linarith only [h₁,h₂,hs]

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Both the double rank and the two fixed scalar depths fit in the chosen width.
-/
noncomputable section
namespace OrderTriple.Realization
open Real Filter Finset OrderTriple.Exchange
open scoped Classical BigOperators Topology
variable {B Z l d₀ e j k H a M d : ℕ} {s : Rates} {x w δ η ε C : ℝ}
variable {U : ℝ}
lemma scalar_top (k : ℕ) (h : s.k = k) :
    s.timeIn = (sampleRates k).timeIn ∧ s.timeOut = (sampleRates k).timeOut := by
  subst k
  exact ⟨rfl,rfl⟩

lemma Tall.sufficient (h : Tall j k U) (ha : 1 ≤ a) (hs : s.k = k) :
    (Fintype.card (MonoIdx (j*a^2)):ℝ) ≤ exp (windowHeight U a - 4) ∧
    Capacity (MonoIdx (j*a^2)) s (windowHeight U a) := by
  have h₁ : U ≤ windowHeight U a := by
    have h₂ := le_mul_of_one_le_right h.nonneg (by exact_mod_cast ha : (1:ℝ) ≤ a)
    unfold windowHeight
    linarith
  have hp := h.nonneg
  have hw : 1 ≤ windowHeight U a := by
    unfold windowHeight
    linarith [show 0 ≤ U*a by positivity]
  refine ⟨le_trans ?_ (h.doubles ha),hw,(scalar_top k hs).1.le.trans (h.inside.trans h₁),
    (scalar_top k hs).2.le.trans (h.outside.trans h₁),?_⟩
  · exact le_mul_of_one_le_left (rows_pos _).le (by norm_num)
  rw [twice_rows]
  exact (h.doubles ha).trans (exp_le_exp.mpr (by linarith))

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
The multiplier for the matrix term grows at most linearly in the scale parameter.
-/
noncomputable section
namespace OrderTriple.Realization
open Real Filter Finset OrderTriple.Exchange
open scoped Classical BigOperators Topology
variable {B Z l d₀ e j k H a M d : ℕ} {s : Rates} {x w δ η ε C : ℝ}
variable {U : ℝ}

lemma overhead_pos (e j : ℕ) : 0 ≤ overhead e j := zero_le_one.trans (stack_one _ _)

lemma matrix_factor_pos (e j : ℕ) (h : 0 ≤ w) : 0 ≤ matrixFactor e j w := by
  unfold matrixFactor
  have := overhead_pos e j
  positivity

lemma matrix_factor_le (e j : ℕ) (U : ℝ) (ha : 1 ≤ a) :
    matrixFactor e j (windowHeight U a) ≤ matrixFactor e j (4+U) * a := by
  have hn : (1:ℝ) ≤ a := by exact_mod_cast ha
  unfold matrixFactor windowHeight
  linarith only [hn,mul_le_mul_of_nonneg_left hn (overhead_pos e j),
    mul_le_mul_of_nonneg_left hn (sq_nonneg (e:ℝ)),
    mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α:=ℝ) e)]

lemma scale_le (ha : 1 ≤ a) (hj : 1 ≤ j) : a ≤ j*a^2 := by
  have h₁ : a ≤ a^2 := by rw [pow_two]; exact le_mul_of_one_le_right (Nat.zero_le _) ha
  exact h₁.trans (le_mul_of_one_le_left (Nat.zero_le _) hj)

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Four small errors, divided by the symmetric index, give the pressure estimate.
-/
noncomputable section
namespace OrderTriple.Realization
open Real Filter Finset OrderTriple.Exchange
open scoped Classical BigOperators Topology
variable {B Z l d₀ e j k H a M d : ℕ} {s : Rates} {x w δ η ε C : ℝ}
lemma four_errors {P X z β q R : ℝ} (hδ : 0 < δ) (he : 1 ≤ e) (hl : 1 ≤ l)
    (hj : j*d₀ = l) (h₁ : 4*z ≤ δ) (h₂ : 2 * |β| ≤ δ*j)
    (h₃ : q ≤ δ*(l:ℝ)^2) (h₄ : R ≤ e*rows l*(δ*(l:ℝ)^2))
    (h : e * Sym.index (2*l) * (2*P-X) ≤ costMain e l d₀ z β q + R) :
    2*P ≤ X + 8*δ := by
  have he' : (0:ℝ) < e := by exact_mod_cast he
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have hv := rows_pos l
  have hs : 0 < Sym.index (2*l) := lt_of_lt_of_le (by positivity) (index_lower l)
  have h₀ : (j:ℝ)*d₀ = l := by exact_mod_cast hj
  have hx : 4*(l:ℝ)^2*z + 2*d₀ * |β| * l + q ≤ 3*(δ*(l:ℝ)^2) := by
    linarith only [h₃,mul_le_mul_of_nonneg_left h₁ (sq_nonneg (l:ℝ)),
      mul_le_mul_of_nonneg_right h₂ (show 0 ≤ d₀*(l:ℝ) by positivity),
      congrArg (fun y : ℝ => δ*y*l) h₀]
  apply le_of_mul_le_mul_left _ (mul_pos he' hs)
  unfold costMain at h
  linarith only [h,h₄,mul_le_mul_of_nonneg_left hx (mul_nonneg he'.le hv.le),
    mul_le_mul_of_nonneg_left (index_lower l) (show 0 ≤ e*δ by positivity)]

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
A single natural scale suffices for the rate and matrix inequalities.
-/
noncomputable section
namespace OrderTriple.Realization
open Real Filter Finset OrderTriple.Exchange
open scoped Classical BigOperators Topology
variable {B Z l d₀ e j k H a M d : ℕ} {s : Rates} {x w δ η ε C : ℝ}
variable {U : ℝ}
lemma large_scale (hδ : 0 < δ) (hη : 0 < η) (k : ℕ) (C D : ℝ) :
    ∃ a : ℕ, 1 ≤ a ∧ k ≤ a ∧ k*(C+2) ≤ η*a ∧ D ≤ δ*a := by
  obtain ⟨a,ha⟩ := exists_nat_ge (max (max (k:ℝ) 1) (max (k*(C+2)/η) (D/δ)))
  rw [max_le_iff,max_le_iff,max_le_iff] at ha
  exact ⟨a,by exact_mod_cast ha.1.2,by exact_mod_cast ha.1.1,
    (div_le_iff₀' hη).mp ha.2.1,(div_le_iff₀' hδ).mp ha.2.2⟩

lemma choose_sizes (hδ : 0 < δ) (hη : 0 < η) (hk : 1 ≤ k) (hj : 1 ≤ j)
    (C D : ℝ) :
    ∃ a h H : ℕ, let l := j*a^2
                 let Z := 2^h-1
                 1 ≤ a ∧ 1 ≤ l ∧ 8*l ≤ Z ∧ Z ≤ 16*l ∧
                   2*Z ≤ k*H ∧ k*H ≤ 3*Z ∧ k*(C+2) ≤ η*Z ∧ D ≤ δ*a := by
  obtain ⟨a,ha,hka,hC,hD⟩ := large_scale hδ hη k C D
  have hl := scale_le ha hj
  obtain ⟨h,hz,hz'⟩ := select_slots (ha.trans hl)
  have h₁ : a ≤ 2^h-1 := hl.trans ((show j*a^2 ≤ 8*(j*a^2) by omega).trans hz)
  obtain ⟨H,hH,hH'⟩ := select_threshold hk (hka.trans h₁)
  exact ⟨a,h,H,ha,ha.trans hl,hz,hz',hH,hH',
    hC.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h₁) hη.le),hD⟩

end OrderTriple.Realization
end
