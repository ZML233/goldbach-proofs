import Conjectures.Erdos.Oai14OrderTriple.Calibration
import Mathlib.Analysis.Matrix.LDL

/-
SPDX-License-Identifier: Apache-2.0
Bookkeeping for powers of a common growing base.
-/
noncomputable section
namespace OrderTriple.Scale
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {g : Rate} {i j k : ℤ} {x y z : ℝ}
def Limit (g : Rate) (i : ℤ) (x : ℝ) := |x| ≤ g.r i
def MinPow (g : Rate) (i : ℤ) (x : ℝ) := g.r i ≤ x

lemma power (g : Rate) (i : ℤ) : Limit g i (g.r i) := (abs_of_pos (g.r_pos _)).le
lemma reach (g : Rate) (i : ℤ) : MinPow g i (g.r i) := le_rfl
lemma cast (g : Rate) (n : ℕ) : Limit g n (g.n n) := by rw [g.cast_n]; exact power .. 
lemma cast_lo (g : Rate) (n : ℕ) : MinPow g n (g.n n) := by rw [g.cast_n]; exact reach .. 

lemma MinPow.pos (h : MinPow g i x) : 0 < x := (g.r_pos i).trans_le h
lemma Limit.le (h : Limit g i x) : x ≤ g.r i := (le_abs_self x).trans h
lemma Limit.widen (h : Limit g i x) (hi : i ≤ j := by decide) : Limit g j x :=
  le_trans h (g.r_strictMono.monotone hi)
lemma MinPow.lower (h : MinPow g i x) (hi : j ≤ i := by decide) : MinPow g j x :=
  le_trans (g.r_strictMono.monotone hi) h
lemma Limit.to (h : Limit g i x) (hy : MinPow g j y) (hi : i ≤ j := by decide) :
    x ≤ y := h.le.trans ((g.r_strictMono.monotone hi).trans hy)
lemma Limit.lt (h : Limit g i x) (hy : MinPow g j y) (hi : i < j := by decide) :
    x < y := h.le.trans_lt ((g.r_strictMono hi).trans_le hy)
lemma Limit.abs (h : Limit g i x) : Limit g i |x| := by simpa [Limit] using h
lemma Limit.neg (h : Limit g i x) : Limit g i (-x) := by simpa [Limit] using h
lemma Limit.of (h : Limit g i x) (hy : 0 ≤ y) (he : y ≤ x) : Limit g i y := by
  rw [Limit,abs_of_nonneg hy]; exact he.trans h.le
lemma MinPow.up (h : MinPow g i x) (he : x ≤ y) : MinPow g i y := le_trans h he
lemma Limit.mul (h : Limit g i x) (hy : Limit g j y) : Limit g (i+j) (x*y) := by
  rw [Limit,abs_mul,g.r_add]
  exact mul_le_mul h hy (abs_nonneg _) (g.r_pos _).le
lemma MinPow.mul (h : MinPow g i x) (hy : MinPow g j y) : MinPow g (i+j) (x*y) := by
  rw [MinPow,g.r_add]
  exact mul_le_mul h hy (g.r_pos _).le h.pos.le

end OrderTriple.Scale
end

/-
SPDX-License-Identifier: Apache-2.0
Stable pointwise rules for adding bounds and dividing by positive estimates.
-/
noncomputable section
namespace OrderTriple.Scale
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {g : Rate} {i j k : ℤ} {x y z : ℝ}
lemma large (g : Rate) {x : ℝ} (hl : 0 ≤ x := by norm_num)
    (hh : x ≤ 10^30 := by norm_num) : Limit g 1 x := by
  rw [Limit,abs_of_nonneg hl]; exact hh.trans g.big.le

lemma one (g : Rate) : Limit g 0 1 := by simp [Limit]
lemma one_hi (g : Rate) : MinPow g 0 1 := by simp [MinPow]
lemma trace_one (g : Rate) {i : ℤ} (hi : 0 ≤ i := by decide) : 1 ≤ g.r i :=
  (one g).to (reach g i) hi

lemma Limit.add (h : Limit g i x) (hy : Limit g j y) :
    Limit g (max i j + 1) (x+y) := by
  have h₁ : 2 ≤ g.r 1 := (large g (x:=2)).le
  rw [Limit,g.r_add]
  refine (abs_add_le x y).trans ((add_le_add (h.widen (le_max_left _ j))
    (hy.widen (le_max_right i _))).trans ?_)
  rw [← mul_two]
  exact mul_le_mul_of_nonneg_left h₁ (g.r_pos _).le

lemma Limit.sub (h : Limit g i x) (hy : Limit g j y) :
    Limit g (max i j + 1) (x-y) := by rw [sub_eq_add_neg]; exact h.add hy.neg
lemma Limit.div (h : Limit g i x) (hy : MinPow g j y) :
    Limit g (i-j) (x/y) := by
  rw [Limit,abs_div,abs_of_pos hy.pos,g.r_sub]
  exact div_le_div₀ (g.r_pos _).le h (g.r_pos _) hy
lemma MinPow.div (h : MinPow g i x) (hy : Limit g j y) (hp : 0 < y) :
    MinPow g (i-j) (x/y) := by
  rw [MinPow,g.r_sub]
  exact div_le_div₀ h.pos.le h hp hy.le
lemma Limit.pow (h : Limit g i x) (n : ℕ) : Limit g (i*n) (x^n) := by
  rw [Limit,abs_pow,← g.r_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h n
lemma Limit.max (h : Limit g i x) (hy : Limit g j y) :
    Limit g (max i j) (max x y) := by
  rcases max_choice x y with h'|h' <;> rw [h']
  · exact h.widen (le_max_left ..)
  exact hy.widen (le_max_right ..)

lemma eventual (x : ℝ) : ∀ᶠ g : Rate in atTop, Limit g 1 x := Rate.big_r _
lemma eventual_low (hx : 0 < x) : ∀ᶠ g : Rate in atTop, MinPow g (-1) x := Rate.small hx

end OrderTriple.Scale
end

/-
SPDX-License-Identifier: Apache-2.0
Exponentially small tolerances satisfy any fixed power budget.
-/
noncomputable section
namespace OrderTriple.Scale
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {g : Rate} {i j k : ℤ} {x y z : ℝ}
lemma tiny_exp {c : ℝ} (hc : 0 < c) (i : ℤ) :
    ∀ᶠ g : Rate in atTop, Limit g i (exp (-c*g.r 1)) := by
  filter_upwards [(Rate.tendsto_atTop (k:=1) zero_lt_one).eventually
    ((isLittleO_log_id_atTop.const_mul_left (i:ℝ)).def hc)] with g hg
  simp only [Real.norm_eq_abs,id_eq,abs_of_pos (g.r_pos 1)] at hg
  rw [Limit,abs_of_pos (exp_pos _),← log_le_log_iff (exp_pos _) (g.r_pos _),log_exp,g.log_r,neg_mul]
  exact (neg_le_neg hg).trans (neg_abs_le _)

lemma tiny_exp' (i : ℤ) : ∀ᶠ g : Rate in atTop, Limit g i (exp (-(g.r 1))) := by
  simpa using tiny_exp zero_lt_one i

lemma exp_min (i : ℤ) : ∀ᶠ g : Rate in atTop, MinPow g i (exp (g.r 1)) := by
  filter_upwards [tiny_exp' (-i)] with g h
  have he := h.le
  rw [exp_neg,g.r_neg,inv_le_inv₀ (exp_pos _) (g.r_pos _)] at he
  exact he

lemma tiny_rate {i : ℤ} (hi : i < 0) :
    Tendsto (fun g : Rate => g.r i) atTop (nhdsWithin (0:ℝ) (Set.Ioi 0)) :=
  tendsto_nhdsWithin_iff.mpr ⟨Rate.tendsto_zero hi,.of_forall fun g => g.r_pos _⟩

lemma Limit.sqrt (h : Limit g i x) (hj : i ≤ j*2 := by decide) :
    Limit g j (√x) := by
  rw [Limit,abs_of_nonneg (sqrt_nonneg _),Real.sqrt_le_iff,g.r_pow]
  exact ⟨(g.r_pos _).le,h.le.trans (g.r_strictMono.monotone (by simpa using hj))⟩

end OrderTriple.Scale
end

/-
SPDX-License-Identifier: Apache-2.0
Fitting the high-dimensional batch and the prescribed equal-mass tree.
-/
noncomputable section
namespace OrderTriple.Scale
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {g : Rate} {i j k : ℤ} {x y z : ℝ}
open OrderTriple.Placement OrderTriple.Shaping OrderTriple.Shaping.Batch
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D q n : ℕ} {S : Sites K D}
  {T : Layout} {I : Sector} {b : Batch S T q} {η ε C H ρ ξ : ℝ}
  {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {Y : ℕ → Pattern T K α}

lemma fan_mass (U : Fan η T I) : I.mass = η^2/100 := by
  cases U with
  | tip I h => exact h
  | join g h _ _ => rw [g.mass_mid,g.omega_eq,h]

lemma angle_floor (U : Fan (g.r (-12000000)) T I) : MinPow g (-24000001) I.mass := by
  rw [fan_mass U,g.r_pow]
  exact (reach g _).div (large g (x:=100)) (by norm_num)

lemma plenty (T : Layout) :
    ∀ᶠ g : Rate in atTop, ∃ I, Nonempty (Fan (g.r (-12000000)) T I) :=
  (tiny_rate (by decide : (-12000000:ℤ) < 0)).eventually (eventually_fan T)

def Sized (g : Rate) (q : ℕ) :=
  MinPow g 1000000 (q:ℝ) ∧ Limit g 1000001 (q:ℝ)

lemma sized {k : ℕ} (hk : 0 < k) :
    ∀ᶠ g : Rate in atTop, Sized g (g.n 1000000 * k) := by
  filter_upwards [eventual (k:ℝ)] with g h
  rw [Sized,Nat.cast_mul,g.cast_n]
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  exact ⟨(reach g 1000000).up (le_mul_of_one_le_right (g.r_pos _).le hk'),
    (power g 1000000).mul h⟩

lemma shape (S : Sites K D) :
    ∀ᶠ g : Rate in atTop, ∀ q : ℕ, Sized g q → BoxScale S.union q (g.r 20) := by
  filter_upwards [(Rate.tendsto_atTop (by decide : (0:ℤ)<20)).eventually
    (basis_at S.union),exp_min 1000002] with g h hm q hq
  exact h q (hq.2.to (hm.up (exp_le_exp.mpr (g.r_strictMono.monotone (by decide :
    (1:ℤ) ≤ 20)))))

end OrderTriple.Scale
end

/-
SPDX-License-Identifier: Apache-2.0
Exponential decay controls all join errors even after sector mass normalization.
-/
noncomputable section
namespace OrderTriple.Scale
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {g : Rate} {i j k : ℤ} {x y z : ℝ}
open OrderTriple.Placement OrderTriple.Shaping OrderTriple.Shaping.Batch
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D q n : ℕ} {S : Sites K D}
  {T : Layout} {I : Sector} {b : Batch S T q} {η ε C H ρ ξ : ℝ}
  {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {Y : ℕ → Pattern T K α}

lemma vertex_limit (K : Type) [Field K] [NumberField K] (T : Layout) :
    ∀ᶠ g : Rate in atTop, ∀ {q : ℕ} {I : Sector}, Sized g q →
      Fan (g.r (-12000000)) T I →
      T.joins * vertexFee K q (g.r 3000000+g.r 3000000) (g.r 100010) (g.r 20) ≤
        q*I.mass*g.r (-4000000) := by
  filter_upwards [eventual (T.joins : ℝ),eventual (finrank ℚ K:ℝ),tiny_exp' (-40000000)]
    with g ht he hx q I hq U
  have h₀ : g.r 1 ≤ g.r 20 := g.r_strictMono.monotone (by decide)
  have h₁ : Limit g (-40000000) (exp (-(g.r 20))) :=
    hx.of (exp_pos _).le (exp_le_exp.mpr (neg_le_neg h₀))
  have h₂ : Limit g (-40000000) (exp (-(g.r 20)/4)) := by
    apply hx.of (exp_pos _).le
    have h := ((power g 1).mul (large g (x:=4))).to (reach g 20)
    rw [exp_le_exp]
    linarith only [h]
  have hm : Limit g 1000002 (Nat.card (Fin q × (K →+* ℂ)) : ℝ) := by
    rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin,Embeddings.card,Nat.cast_mul]
    exact hq.2.mul he
  have h₂' := large g (x:=2)
  have hb := ((power g 100010).add (large g (x:=14))).add ((large g (x:=4)).mul h₂')
  have hh := (power g 3000000).add (power g 3000000)
  have ha := (((hh.mul hm).mul hb).mul h₂).add h₁
  exact (ht.mul (h₂'.mul ha)).to ((hq.1.mul (angle_floor U)).mul (reach g (-4000000)))

open BlockPrime
lemma lift_small (K : Type) [Field K] [NumberField K] (C : ℝ) :
    ∀ᶠ g : Rate in atTop, C ≤ exp (g.r 20) ∧
      exp (g.r 10)*(C+cell K+stock K) ≤ exp (g.r 20) := by
  filter_upwards [eventual C,eventual (C+cell K+stock K)] with g hc hb
  have ha : g.r 1 ≤ exp (g.r 1) :=
    (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  refine ⟨hc.le.trans (ha.trans (exp_le_exp.mpr (g.r_strictMono.monotone (by decide)))),?_⟩
  refine (mul_le_mul_of_nonneg_left (hb.le.trans ha) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  exact ((power g 10).add (power g 1)).to (reach g 20)

end OrderTriple.Scale
end

/-
SPDX-License-Identifier: Apache-2.0
Choice of scales for the packet factory and its marker costs.
-/
noncomputable section
namespace OrderTriple.Scale
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {g : Rate} {i j k : ℤ} {x y z : ℝ}
open OrderTriple.Placement OrderTriple.Shaping OrderTriple.Shaping.Batch
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D q n : ℕ} {S : Sites K D}
  {T : Layout} {I : Sector} {b : Batch S T q} {η ε C H ρ ξ : ℝ}
  {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {Y : ℕ → Pattern T K α}
open BlockPrime
variable {U : Fan η T I} {F : Shop b U H}

structure Scales (g : Rate) (F : Shop b U H) : Prop where
  count : Sized g q
  angle : η = g.r (-12000000)
  heat : H = g.r 3000000
  prime : F.A = g.r 10
  slack : F.d = g.r 20
  size : F.J₀ = g.r 100010
  span : F.L = g.r 10030
  cost : F.z = g.r 100020
  rate : F.B = g.r 100030
  drop : F.δ = g.r (-4000000)
  loss : F.t = g.r (-4000000)

lemma make_shop (S : Sites K D) (T : Layout) (C ε : ℝ) :
    ∀ᶠ g : Rate in atTop, ∀ {q : ℕ} {I : Sector}, Sized g q →
      ∀ (b : Batch S T q), b.Good (stock K) ε C → ∀ U : Fan (g.r (-12000000)) T I,
      ∃ F : Shop b U (g.r 3000000), Scales g F ∧ F.ε = ε ∧ F.C = C := by
  filter_upwards [shape S,vertex_limit K T,lift_small K C,eventual (Width.sphereTerm K),
    eventual ε] with g hs hv hl hm he q I hq b hb U
  have hh := (((power g 100010).add hm).add (he.add (power g 10))).to (reach g 100020)
  exact ⟨⟨ε,C,g.r 10,g.r 20,g.r 100010,g.r 10030,g.r 100020,g.r 100030,g.r (-4000000),
    g.r (-4000000),(g.r_pos _).le,hb.positive,(g.r_pos _).le,(g.r_pos _).le,
    (g.r_pos _).le,hb,hs q hq,hl.1,hl.2,hh,hv hq U⟩,
      ⟨hq,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

lemma Scales.small (h : Scales g F) : Limit g (-3800000) F.error := by
  rw [Shop.error]
  rw [h.span,h.drop,h.loss,h.rate]
  have ht := power g (-4000000)
  exact ((((power g 10030).mul ht).add ht).add
    (ht.mul ((power g 100030).mul (power g 10030)))).widen

end OrderTriple.Scale
end

/-
SPDX-License-Identifier: Apache-2.0
Marker spacing gives the required slack in the passage through each prime.
-/
noncomputable section
namespace OrderTriple.Scale
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {g : Rate} {i j k : ℤ} {x y z : ℝ}
open OrderTriple.Placement OrderTriple.Shaping OrderTriple.Shaping.Batch
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D q n : ℕ} {S : Sites K D}
  {T : Layout} {I : Sector} {b : Batch S T q} {η ε C H ρ ξ : ℝ}
  {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {Y : ℕ → Pattern T K α}
open BlockPrime
variable {U : Fan η T I} {F : Shop b U H}

lemma shop_gap (S : Sites K D) (T : Layout) :
    ∀ᶠ g : Rate in atTop, ∀ {q : ℕ} {I : Sector} {η H : ℝ} {b : Batch S T q}
      {U : Fan η T I} {F : Shop b U H}, Scales g F → Gap F (g.r 40) := by
  filter_upwards [eventual (finrank ℚ K:ℝ),eventual_low (log_pos (by norm_num : (1:ℝ)<2)),
    exp_min 8000000] with g he hl h q I η H b U F hs
  have hb := h.up (exp_le_exp.mpr (g.r_strictMono.monotone (by decide : (1:ℤ) ≤ 40)))
  unfold Gap
  rw [hs.prime,hs.drop,hs.heat]
  exact ((((power g 3000000).add (one g)).div hl).mul (he.add (power g 10))).to
    (hb.mul (reach g (-4000000)))

lemma Scales.overhead (hf : Scales g F) (ht : Limit g 1 (Fintype.card T.Loc))
    (hj : Limit g 1 T.joins) :
    Limit g 25 ((3*Fintype.card T.Loc+7*T.joins)*F.d) := by
  rw [hf.slack]
  exact ((((large g (x:=3)).mul ht).add ((large g (x:=7)).mul hj)).mul (power g 20)).widen

lemma Scales.qpos (hf : Scales g F) : 0 < q := Nat.cast_pos (α:=ℝ) |>.mp hf.count.1.pos

end OrderTriple.Scale
end

/-
SPDX-License-Identifier: Apache-2.0
The fixed field constants and the normalized block sizes.
-/
noncomputable section
namespace OrderTriple.Scale
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {g : Rate} {i j k : ℤ} {x y z : ℝ}
open OrderTriple.Placement OrderTriple.Shaping OrderTriple.Shaping.Batch
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D q n : ℕ} {S : Sites K D}
  {T : Layout} {I : Sector} {b : Batch S T q} {η ε C H ρ ξ : ℝ}
  {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {Y : ℕ → Pattern T K α}
open BlockPrime

lemma limit_sum {A : Type} [Fintype A] {f : A → ℝ}
    (ha : Limit g i (Fintype.card A)) (hf : ∀ a, Limit g j (f a)) :
    Limit g (i+j) (∑ a, f a) := by
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun a _ => show |f a| ≤ g.r j from hf a).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,g.r_add]
  exact mul_le_mul_of_nonneg_right ha.le (g.r_pos _).le

structure Sizes (S : Sites K D) (T : Layout) (g : Rate) : Prop where
  field : Limit g 1 (finrank ℚ K)
  height : Limit g 1 T.height
  factor : Limit g 1 T.factor
  two : Limit g 1 ((2:ℝ)^T.height)
  three : Limit g 1 ((3:ℝ)^T.height)
  count : Limit g 1 (Fintype.card S.union.ι)
  cost (i : S.union.ι) : Limit g 1 (log (Nat.card (S.union.k i)))
  base (i : S.base.ι) : Limit g 1 (S.base.m i)

lemma sizes (S : Sites K D) (T : Layout) : ∀ᶠ g : Rate in atTop, Sizes S T g := by
  filter_upwards [eventual (finrank ℚ K),eventual T.height,eventual T.factor,
    eventual ((2:ℝ)^T.height),eventual ((3:ℝ)^T.height),eventual (Fintype.card S.union.ι),
    eventually_all.mpr (fun i : S.union.ι => eventual (log (Nat.card (S.union.k i)))),
    eventually_all.mpr (fun i : S.base.ι => eventual (S.base.m i))] with g h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩

variable {a : ℕ}
lemma Sizes.length (hs : Sizes S T g) (hq : Sized g q) (ha : Limit g 100002 (a:ℝ))
    (b : Batch S T q) (i : S.union.ι) : Limit g 1100010 (b.N a i) := by
  rcases i with i|i
  · change Limit g _ (S.base.m i * a * q : ℕ)
    rw [Nat.cast_mul,Nat.cast_mul]
    exact (((hs.base i).mul ha).mul hq.2).widen
  change Limit g _ ((if i = S.choice then b.d else 0 : ℕ):ℝ)
  apply hq.2.widen (j:=1100010) |>.of (Nat.cast_nonneg _)
  exact_mod_cast (show (if i = S.choice then b.d else 0 : ℕ) ≤ q from by
    have := b.twice; split <;> omega)

end OrderTriple.Scale
end

/-
SPDX-License-Identifier: Apache-2.0
A square-root bound for the deficit of each coefficient block.
-/
noncomputable section
namespace OrderTriple.Scale
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {g : Rate} {i j k : ℤ} {x y z : ℝ}
open OrderTriple.Placement OrderTriple.Shaping OrderTriple.Shaping.Batch
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D q n : ℕ} {S : Sites K D}
  {T : Layout} {I : Sector} {b : Batch S T q} {η ε C H ρ ξ : ℝ}
  {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {Y : ℕ → Pattern T K α}
open BlockPrime
variable {a : ℕ}

lemma tree_loss_pos (T : Layout) (hη : 0 ≤ η) (a : ℕ) : 0 ≤ T.loss η a := by
  induction T generalizing a with
  | tip => exact le_rfl
  | join l r hl hr =>
    rw [Layout.loss]
    have := hl (a/2)
    have := hr (a/2)
    positivity

lemma Sizes.loss (hs : Sizes S T g) (hn : Limit g 1100010 (n:ℝ)) :
    Limit g 550010 (T.loss (g.r (-12000000)) n) := by
  have he := (g.r_pos (-12000000)).le
  have hsq : Limit g 550005 (√(n:ℝ)) := hn.sqrt
  exact (hs.factor.mul (((power g (-12000000)).mul hn).add hsq)).widen.of
    (tree_loss_pos _ he _) (T.loss_le he _)

lemma Sizes.deficit (hs : Sizes S T g) (hq : Sized g q) (ha : Limit g 100002 (a:ℝ))
    (b : Batch S T q) :
    Limit g 550012 (Readout.deficit S.union T (b.N a) (g.r (-12000000))) :=
  limit_sum hs.count (fun i => (hs.cost i).mul (hs.loss (hs.length hq ha b i)))

lemma Sizes.allowance (hs : Sizes S T g) (hq : Sized g q) (ha : Limit g 100002 (a:ℝ))
    (hb : Limit g 100005 (S.baseWidth a)) (b : Batch S T q) :
    b.allowance a (g.r (-12000000)) (g.r 250000) (g.r (-5000000)) ≤ q*g.r (-1) := by
  have h₁ := ((large g (x:=3)).mul hs.height).mul (power g (-5000000))
  have h₂ := (hq.2.mul hs.field).mul hb
  have h₃ := (large g (x:=4)).mul (power g 250000)
  have h₄ := hs.deficit hq ha b
  exact ((h₁.mul h₂).add (h₃.mul h₄)).to (hq.1.mul (reach g (-1)))

end OrderTriple.Scale
end

/-
SPDX-License-Identifier: Apache-2.0
Uniform separation between the marker height and all required initial segment heights.
-/
noncomputable section
namespace OrderTriple.Scale
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {g : Rate} {i j k : ℤ} {x y z : ℝ}
open OrderTriple.Placement OrderTriple.Shaping OrderTriple.Shaping.Batch
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D q n : ℕ} {S : Sites K D}
  {T : Layout} {I : Sector} {b : Batch S T q} {η ε C H ρ ξ : ℝ}
  {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {Y : ℕ → Pattern T K α}
open BlockPrime
variable {a : ℕ}

lemma Sizes.range (hs : Sizes S T g) (hq : Sized g q) (ha : Limit g 100002 (a:ℝ))
    (b : Batch S T q) :
    Readout.RangeOK S.union T (b.N a) (g.r (-12000000)) (g.r 3000000)
      (g.r 3000000) (g.r 250000) (g.r 2000000) (g.r (-5000000)) := by
  have h₁ := power g 3000000
  have h₂ := power g 2000000
  have h₃ := power g 250000
  have h₄ := large g (x:=2)
  have h₅ := hs.height.mul (power g (-5000000))
  have h₆ := hs.two.mul (h₃.add h₅)
  exact ⟨(g.r_pos _).le,(h₄.mul h₂).to (reach g 3000000),(g.r_pos _).le,(g.r_pos _).le,
    ((h₄.mul (power g (-12000000))).mul (h₁.add h₁)).to (reach g (-5000000)),
    ((h₃.add h₂).add h₅).to (reach g 3000000),(hs.three.mul h₃).to (reach g 3000000),
    h₆.to (reach g 3000000),fun i => (h₆.mul (hs.length hq ha b i)).to (reach g 2000000)⟩

lemma Sizes.pad (hs : Sizes S T g) :
    3*T.height*g.r (-12000000) ≤ 2*g.r (-5000000) := by
  have h : MinPow g 0 2 := (one_hi g).up (by norm_num)
  exact (((large g (x:=3)).mul hs.height).mul (power g (-12000000))).to
    (h.mul (reach g (-5000000)))

end OrderTriple.Scale
end

/-
SPDX-License-Identifier: Apache-2.0
Arithmetic progression of raw widths, clipped at the last possible reserve.
-/
noncomputable section
namespace OrderTriple.Scale
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {g : Rate} {i j k : ℤ} {x y z : ℝ}
open OrderTriple.Placement OrderTriple.Shaping OrderTriple.Shaping.Batch
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D q n : ℕ} {S : Sites K D}
  {T : Layout} {I : Sector} {b : Batch S T q} {η ε C H ρ ξ : ℝ}
  {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {Y : ℕ → Pattern T K α}
open BlockPrime
variable {a : ℕ}

def rawSteps (g : Rate) (T : Layout) (o : ℕ) :=
  2^T.height * (g.n 100000 - min o (g.n 10000) * g.n 1)

def separation (g : Rate) (T : Layout) (D : ℕ) :=
  2^T.height * g.r 1 * log D

lemma raw_min (g : Rate) (o : ℕ) :
    g.n 99999 + min o (g.n 10000) * g.n 1 ≤ g.n 100000 := by
  have hh : min o (g.n 10000) * g.n 1 ≤ g.n 99999 :=
    (Nat.mul_le_mul_right _ (min_le_right _ _)).trans
      ((g.n_add _ _).symm.le.trans (g.n_strictMono.monotone (by decide)))
  calc
    _ ≤ g.n 99999 * 2 := by omega
    _ ≤ g.n 99999 * g.n 1 := Nat.mul_le_mul_left _ (by rw [g.n_one]; exact g.one_lt_base)
    _ = _ := (g.n_add 99999 1).symm

lemma raw_range (g : Rate) (T : Layout) (o : ℕ) :
    g.n 99999 ≤ rawSteps g T o ∧ rawSteps g T o ≤ 2^T.height*g.n 100000 := by
  unfold rawSteps
  refine ⟨le_trans (Nat.le_sub_of_add_le (raw_min g o)) (Nat.le_mul_of_pos_left _ (by positivity)),
    Nat.mul_le_mul_left _ (Nat.sub_le _ _)⟩

lemma step_budget (g : Rate) (T : Layout) (o : ℕ) : 2*g.n 50000 ≤ rawSteps g T o := by
  refine le_trans ?_ (raw_range g T o).1
  have hh : 2 ≤ g.n 1 := by rw [g.n_one]; exact g.one_lt_base
  exact (Nat.mul_le_mul_right _ hh).trans
    ((g.n_add _ _).symm.le.trans (g.n_strictMono.monotone (by decide)))

lemma raw_eq (S : Sites K D) (T : Layout) {o : ℕ} (ho : o ≤ g.n 10000) :
    S.baseWidth (rawSteps g T o) = S.baseWidth (rawSteps g T 0) - o*separation g T D := by
  have hn := raw_min g o
  rw [min_eq_left ho] at hn
  have hm : o * g.n 1 ≤ g.n 100000 := by omega
  simp only [Sites.baseWidth,rawSteps,min_eq_left ho,min_eq_left (Nat.zero_le _),zero_mul,tsub_zero,
    Nat.cast_mul,Nat.cast_sub hm,Nat.cast_pow,Nat.cast_ofNat,g.cast_n,separation]
  ring_nf

end OrderTriple.Scale
end

/-
SPDX-License-Identifier: Apache-2.0
Uniform bounds for width, separation and code length.
-/
noncomputable section
namespace OrderTriple.Scale
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {g : Rate} {i j k : ℤ} {x y z : ℝ}
open OrderTriple.Placement OrderTriple.Shaping OrderTriple.Shaping.Batch
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D q n : ℕ} {S : Sites K D}
  {T : Layout} {I : Sector} {b : Batch S T q} {η ε C H ρ ξ : ℝ}
  {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {Y : ℕ → Pattern T K α}
open BlockPrime

structure Widths (S : Sites K D) (T : Layout) (g : Rate) : Prop where
  size (o : ℕ) : Limit g 100002 (rawSteps g T o)
  high (o : ℕ) : Limit g 100005 (S.baseWidth (rawSteps g T o))
  low (o : ℕ) : MinPow g 99998 (S.baseWidth (rawSteps g T o))
  sep : Limit g 3 (separation g T D)
  grow : MinPow g 0 (separation g T D)

lemma start_nn (v : FinPlace K) : 0 ≤ Width.start v := by
  exact div_nonneg (log_nonneg (by exact_mod_cast Fintype.card_pos)) (by positivity)

lemma widths (S : Sites K D) (T : Layout) (hd : 1 < D) :
    ∀ᶠ g : Rate in atTop, Widths S T g := by
  have hl : 0 < log (D:ℝ) := log_pos (by exact_mod_cast hd)
  filter_upwards [sizes S T,eventual (log D),eventual_low hl,eventual (Width.start S.aux)]
    with g hs hd' hl' ha
  have hu (o) : Limit g 100002 (rawSteps g T o) := by
    have hh := Nat.cast_le (α:=ℝ) |>.mpr (raw_range g T o).2
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hh
    exact ((hs.two.mul (cast g 100000)).of (Nat.cast_nonneg _) hh).widen
  refine ⟨hu,fun i => (ha.add ((hu i).mul hd')).widen,fun i => ?_,
    (hs.two.mul (power g 1)).mul hd',?_⟩
  · have h := (cast_lo g 99999).up (Nat.cast_le (α:=ℝ) |>.mpr (raw_range g T i).1)
    exact (h.mul hl').up (le_add_of_nonneg_left (start_nn _))
  have h₀ := (one_hi g).up (one_le_pow₀ (n:=T.height) (by norm_num : (1:ℝ) ≤ 2))
  exact (h₀.mul (reach g 1)).mul hl'

end OrderTriple.Scale
end

/-
SPDX-License-Identifier: Apache-2.0
Sufficient accuracy for spacing any fixed finite set of prime periods.
-/
noncomputable section
namespace OrderTriple.Scale
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {g : Rate} {i j k : ℤ} {x y z : ℝ}
open OrderTriple.Placement OrderTriple.Shaping OrderTriple.Shaping.Batch
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D q n : ℕ} {S : Sites K D}
  {T : Layout} {I : Sector} {b : Batch S T q} {η ε C H ρ ξ : ℝ}
  {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {Y : ℕ → Pattern T K α}
open BlockPrime

def clockPower (ι : Type) [Fintype ι] : ℤ := 6000000*(Fintype.card ι + 1)
def tinyPower (ι : Type) [Fintype ι] : ℤ := -(clockPower ι) - 12000000
def padding (g : Rate) := g.r (-5000000)
def radius (g : Rate) (ι : Type) [Fintype ι] := g.r (clockPower ι)

lemma tiny_lt (ι : Type) [Fintype ι] : tinyPower ι ≤ -10000000 := by
  unfold tinyPower clockPower
  omega

lemma radius_min (g : Rate) (ι : Type) [Fintype ι] : MinPow g 30000 (radius g ι) := by
  apply g.r_strictMono.monotone
  unfold clockPower
  omega

variable {ι : Type} [Fintype ι] {f v : ι → ℝ} {m : ℕ}
lemma capacity (hv : ∀ i, Limit g 1 (v i)) (hf : ∀ i, Limit g 20000 (f i)) :
    2*padding g*(∏ i, 2*(v i*f i/padding g)) ≤ radius g ι := by
  have ha (i : ι) : Limit g 5100000 (2*(v i*f i/padding g)) :=
    ((large g (x:=2)).mul (((hv i).mul (hf i)).div (reach g (-5000000)))).widen
  have hb : Limit g (5100000*(Fintype.card ι:ℤ)) (∏ i, 2*(v i*f i/padding g)) := by
    rw [Limit,Finset.abs_prod,← g.r_pow,← card_univ,← prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => ha i)
  exact (((large g (x:=2)).mul (power g (-5000000))).mul hb).to
    (reach g (clockPower ι)) (by unfold clockPower; omega)

lemma accuracy (hm : Limit g 12000 (m:ℝ)) (hv : ∀ i, Limit g 1 (v i))
    (hξ : Limit g (tinyPower ι) ξ) (i : ι) :
    (m+2:ℝ)*radius g ι*(v i*ξ) ≤ padding g^2 := by
  unfold padding
  rw [g.r_pow]
  exact (((hm.add (large g (x:=2))).mul (power g (clockPower ι))).mul ((hv i).mul hξ)).to
    (reach g _) (by unfold tinyPower; norm_num; omega)

end OrderTriple.Scale
end

/-
SPDX-License-Identifier: Apache-2.0
Separated logarithmic targets for the ordinary and sweep periods.
-/
noncomputable section
namespace OrderTriple.Scale
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {g : Rate} {i j k : ℤ} {x y z : ℝ}
open OrderTriple.Placement OrderTriple.Shaping OrderTriple.Shaping.Batch
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D q n : ℕ} {S : Sites K D}
  {T : Layout} {I : Sector} {b : Batch S T q} {η ε C H ρ ξ : ℝ}
  {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {Y : ℕ → Pattern T K α}
open BlockPrime
abbrev Axis (n : ℕ) := Option (Fin (n+1))
def speed (K : Type) [Field K] [NumberField K] (n : ℕ) : Axis n → ℝ :=
  fun i => i.elim 1 (fun _ => finrank ℚ K)
def tone (g : Rate) (a : ℕ) := (10:ℝ)^(a+1) * g.r 5
def targets (g : Rate) (n : ℕ) : Axis n → ℝ :=
  fun i => i.elim (g.r 20000) (fun j => tone g j.val)

lemma tone_start (g : Rate) (a : ℕ) : g.r 5 ≤ tone g a :=
  le_mul_of_one_le_left (g.r_pos _).le (one_le_pow₀ (by norm_num))

lemma tone_pos (g : Rate) (a : ℕ) : 0 < tone g a := (g.r_pos 5).trans_le (tone_start g a)

lemma tone_step (g : Rate) (a : ℕ) : tone g (a+1) = 10*tone g a := by
  unfold tone; rw [pow_succ _ (a+1)]; ring

lemma tone_gap {a b : ℕ} (hab : a < b) (g : Rate) :
    2*tone g a ≤ tone g b := by
  have h : tone g (a+1) ≤ tone g b := by
    unfold tone
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (g.r_pos _).le
  rw [tone_step] at h
  linarith only [h,tone_pos g a]

structure Targets (K : Type) [Field K] [NumberField K] (g : Rate) (n : ℕ) : Prop where
  degree : Limit g 1 (finrank ℚ K)
  pitch (j : ℕ) : j ≤ n → Limit g 6 (tone g j)

lemma high_targets (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∀ᶠ g : Rate in atTop, Targets K g n := by
  filter_upwards [eventual (finrank ℚ K),eventual ((10:ℝ)^(n+1))] with g he ht
  refine ⟨he,fun j hj => ?_⟩
  exact (ht.of (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hj))).mul
    (power g 5)

lemma Targets.gap (h : Targets K g n) {a b : Axis n} (hab : a ≠ b) :
    2*(speed K n a * targets g n a) ≤ speed K n b * targets g n b ∨
    2*(speed K n b * targets g n b) ≤ speed K n a * targets g n a := by
  have hh (i : Fin (n+1)) : 2*(finrank ℚ K*tone g i.val) ≤ 1*g.r 20000 := by
    rw [one_mul]
    exact ((large g (x:=2)).mul (h.degree.mul (h.pitch i (by omega)))).to (reach g 20000)
  rcases a with _|a <;> rcases b with _|b
  · exact (hab rfl).elim
  · exact Or.inr (hh b)
  · exact Or.inl (hh a)
  have he {i j : Fin (n+1)} (hij : i.val < j.val) :
      2*(finrank ℚ K*tone g i.val) ≤ finrank ℚ K*tone g j.val := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (tone_gap hij g) (Nat.cast_nonneg _)
  rcases lt_or_gt_of_ne (show a.val ≠ b.val from fun e => hab (congrArg _ (Fin.ext e))) with h'|h'
  · exact Or.inl (he h')
  exact Or.inr (he h')

end OrderTriple.Scale
end

/-
SPDX-License-Identifier: Apache-2.0
The simultaneous Diophantine approximation conditions for all periods.
-/
noncomputable section
namespace OrderTriple.Scale
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {g : Rate} {i j k : ℤ} {x y z : ℝ}
open OrderTriple.Placement OrderTriple.Shaping OrderTriple.Shaping.Batch
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D q n : ℕ} {S : Sites K D}
  {T : Layout} {I : Sector} {b : Batch S T q} {η ε C H ρ ξ : ℝ}
  {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {Y : ℕ → Pattern T K α}
open BlockPrime

lemma Targets.ready (h : Targets K g n) (hξ : Limit g (tinyPower (Axis n)) ξ)
    {m : ℕ} (hm : Limit g 12000 (m:ℝ)) :
    Desired (speed K n) (targets g n) (padding g) (g.r 2) ξ (radius g (Axis n)) m := by
  have hs (i : Axis n) : Limit g 1 (speed K n i) := by
    cases i
    · exact (one g).widen
    exact h.degree
  have ht (i : Axis n) : Limit g 20000 (targets g n i) := by
    cases i with
    | none => exact power ..
    | some i => exact (h.pitch i.val (by omega)).widen
  refine ⟨?_,?_,trace_one g,hξ.to (one_hi g) ((tiny_lt _).trans (by decide)),
    g.r_pos _,(power g (-5000000)).to (one_hi g),fun he => h.gap he,
    capacity hs ht,g.r_pos _,accuracy hm hs hξ⟩
  · rintro (_|i)
    · exact le_rfl
    change 1 ≤ (finrank ℚ K:ℝ)
    exact_mod_cast (show 1 ≤ finrank ℚ K from finrank_pos)
  rintro (_|i)
  · exact g.r_strictMono.monotone (by decide : (2:ℤ) ≤ 20000)
  exact (g.r_strictMono.monotone (by decide : (2:ℤ) ≤ 5)).trans (tone_start ..)

lemma limited_supply (K : Type) [Field K] [NumberField K] (hd : 0 < D) (n : ℕ) :
    ∀ᶠ g : Rate in atTop, ∃ ξ : ℝ, 0 < ξ ∧ Limit g (tinyPower (Axis n)) ξ ∧
      Supply K D (g.r 2) ξ := by
  obtain ⟨c,hc,h⟩ := prime_supply K hd
  filter_upwards [(Rate.tendsto_atTop (k:=1) zero_lt_one).eventually h,
    tiny_exp hc (tinyPower (Axis n))] with g hs ht
  have he : g.r 1 ^ 2 = g.r 2 := by rw [g.r_pow]; norm_num
  rw [he] at hs
  exact ⟨_,exp_pos _,ht,hs⟩

lemma block_size (K α : Type) [Field K] [NumberField K] [Fintype α] (T : Layout) (n : ℕ) :
    ∀ᶠ g : Rate in atTop,
      Limit g 11000 (blocks T K α n (g.n 100) (g.n 10000)) := by
  filter_upwards [eventual (Fintype.card (Key T K)*(Fintype.card α+1):ℕ),
    eventual (n*(Fintype.card (Key T K)*finrank ℚ K):ℕ)] with g h₁ h₂
  rw [blocks,scaffold,Nat.cast_mul,Nat.cast_add,Nat.cast_add]
  exact ((cast g 10000).mul (((cast g 100).add h₁).add h₂)).widen

end OrderTriple.Scale
end

/-
SPDX-License-Identifier: Apache-2.0
Simultaneous construction of the full placement clock and all ordinary prime targets.
-/
noncomputable section
namespace OrderTriple.Scale
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {g : Rate} {i j k : ℤ} {x y z : ℝ}
open OrderTriple.Placement OrderTriple.Shaping OrderTriple.Shaping.Batch
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D q n : ℕ} {S : Sites K D}
  {T : Layout} {I : Sector} {b : Batch S T q} {η ε C H ρ ξ : ℝ}
  {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {Y : ℕ → Pattern T K α}
open BlockPrime
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}

structure SpacedPrimes (K : Type) [Field K] [NumberField K]
    (D n : ℕ) (g : Rate) (P : ℕ → Nat.Primes) (p₀ : Nat.Primes) : Prop where
  targets : Targets K g n
  free : Free K D p₀
  min : g.r 20000 < log p₀.val
  max : log p₀.val ≤ 3*g.r 20000
  ordinary (i : ℕ) : i ≤ n → Free K D (P i) ∧ tone g i < log (P i).val ∧
    log (P i).val ≤ 3*tone g i

lemma get_periods (h : Targets K g n) (hξ : Limit g (tinyPower (Axis n)) ξ)
    (hs : Supply K D (g.r 2) ξ) {m : ℕ} (hm : Limit g 11000 (m:ℝ)) :
    ∃ P p₀, SpacedPrimes K D n g P p₀ ∧
      Nonempty (Slots K P p₀ n m (g.r 40) (radius g (Axis n)) (padding g)) := by
  have ha : Limit g 12000 ((2*m:ℕ):ℝ) := by
    rw [Nat.cast_mul,Nat.cast_ofNat]; exact ((large g (x:=2)).mul hm).widen
  obtain ⟨p,hp,⟨ht⟩⟩ := (h.ready hξ ha).grid hs
  let P : ℕ → Nat.Primes := fun j =>
    if hj : j ≤ n then p (some ⟨j,Nat.lt_succ_of_le hj⟩) else p none
  have he : (fun i => speed K n i * log (p i).val) = periods K n P (p none) := by
    funext i
    cases i with
    | none => simp [speed,periods]
    | some i =>
      have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
      simp [speed,periods,P,hi,ePeriod]
  rw [he] at ht
  have hn := hp none
  change Free K D (p none) ∧ g.r 20000 < log (p none).val ∧ log (p none).val ≤ 3*g.r 20000 at hn
  refine ⟨P,p none,⟨h,hn.1,hn.2.1,hn.2.2,?_⟩,⟨⟨g.r_pos _,
    ((large g (x:=10)).mul (power g 40)).to (radius_min ..),(g.r_pos _).le,
    ((large g (x:=2)).mul (power g (-5000000))).to (reach g 40),
    ?_,hn.2.2.trans (((large g (x:=3)).mul (power g 20000)).to (radius_min ..)),ht⟩⟩⟩
  · intro j hj
    simp only [P,dite_eq_left hj]
    exact hp (some ⟨j,Nat.lt_succ_of_le hj⟩)
  exact ((((large g (x:=4)).mul hm).mul (power g 40)).to (reach g 20000)).trans hn.2.1.le

end OrderTriple.Scale
end

/-
SPDX-License-Identifier: Apache-2.0
Constant factors and the total loss from the small log-prime tolerance.
-/
noncomputable section
namespace OrderTriple.Scale
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {g : Rate} {i j k : ℤ} {x y z : ℝ}
open OrderTriple.Placement OrderTriple.Shaping OrderTriple.Shaping.Batch
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D q n : ℕ} {S : Sites K D}
  {T : Layout} {I : Sector} {b : Batch S T q} {η ε C H ρ ξ : ℝ}
  {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {Y : ℕ → Pattern T K α}
open BlockPrime
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}

structure Terms (K : Type) [Field K] [NumberField K] (T : Layout) (n : ℕ) (ρ : ℝ) (g : Rate) : Prop where
  degree : Limit g 1 (finrank ℚ K)
  gal : Limit g 1 (Fintype.card Gal(K/ℚ))
  loc : Limit g 1 (Fintype.card T.Loc)
  join : Limit g 1 T.joins
  key : Limit g 1 (Fintype.card (Key T K))
  kind : Limit g 1 n
  count : Limit g 1 (levelCount T K n)
  shape : Limit g 1 (psi (exp (-ρ)))
  step : MinPow g (-1) ρ

lemma terms (K : Type) [Field K] [NumberField K] (T : Layout) (n : ℕ) (hr : 0 < ρ) :
    ∀ᶠ g : Rate in atTop, Terms K T n ρ g := by
  filter_upwards [eventual (finrank ℚ K),eventual (Fintype.card Gal(K/ℚ)),
    eventual (Fintype.card T.Loc),eventual T.joins,eventual (Fintype.card (Key T K)),
    eventual n,eventual (levelCount T K n),eventual (psi (exp (-ρ))),eventual_low hr] with
    g ha hb hc hd he hf hg hh hi
  exact ⟨ha,hb,hc,hd,he,hf,hg,hh,hi⟩

lemma Terms.expense (ht : Terms K T n ρ g) (hξ : Limit g (tinyPower (Axis n)) ξ) :
    Limit g (-9000000) (g.n 10000*levelExpense T K n ξ) := by
  have hs := hξ.widen (tiny_lt _)
  exact ((cast g 10000).mul (ht.kind.mul (ht.key.mul (ht.degree.mul hs)))).widen

lemma Scales.span_cost (hf : Scales g F) :
    Limit g 10011 (g.n 10000*(2*F.A)) := by
  rw [hf.prime]
  exact (cast g 10000).mul ((large g (x:=2)).mul (power g 10))

end OrderTriple.Scale
end
