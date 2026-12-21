import Conjectures.Erdos.Oai14OrderTriple.Trial3

/-
SPDX-License-Identifier: Apache-2.0
A voltage change fits under the selected floor and ceiling.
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
open OrderTriple.Tensor Terrace
variable {R : Ladder V} {v : FinPlace K}
open OrderTriple.Reduction OrderTriple.Polar OrderTriple.Polar.Slips
variable {J : Type} [Fintype J] {h₁ : ℝ}

lemma Mounted.residue (h : Mounted R v) : MinPow g 19000 (2*Width.start v) := by
  have hh : p₀.val ≤ Fintype.card (Width.Res v) := by
    rw [Width.Res.card,v.absNorm_eq,h.place]
    exact Nat.le_self_pow (by have := v.f_pos; omega) _
  have hp : 0 < (p₀.val:ℝ) := by exact_mod_cast p₀.prop.pos
  have h₀ : g.r 19000 * (finrank ℚ K:ℝ) ≤ log (Fintype.card (Width.Res v)) :=
    ((power g 19000).mul h.coeff.degree).to (reach g 20000) |>.trans
      (h.grid.min.le.trans (log_le_log hp (by exact_mod_cast hh)))
  have hd : 0 < (finrank ℚ K:ℝ) := by exact_mod_cast (finrank_pos (R:=ℚ) (M:=K))
  unfold MinPow Width.start
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [h₀]

lemma Mounted.swing [NeZero q] (h : Mounted R v) (hm : h₁ ≤ g.r 1) :
    SwingRoom R.office h₁ (g.n 10000*g.r 1) V.overhead (V.costError (g.r (-1))) := by
  have hx : R.office.floor = g.r 60000 := h.floor
  have ht : R.office.top = g.r 250000 := h.top
  refine ⟨hm.trans ((g.r_strictMono.monotone (by decide : (1:ℤ) ≤ 60000)).trans hx.ge),
    hx.symm ▸ g.r_pos _,?_,h.toll_pos,?_⟩
  · rw [hx,ht]
    exact (((power g 60000).add (power g 60000)).add
      ((cast g 10000).mul (power g 1))).to (reach g 250000)
  have hx₀ : MinPow g 0 (Tensor.toll K V.overhead) := by
    apply (one_hi g).up
    have hd : 1 ≤ (finrank ℚ K:ℝ) := by exact_mod_cast (show 1 ≤ finrank ℚ K from finrank_pos)
    exact one_le_mul_of_one_le_of_one_le hd (by linarith only [h.headroom_pos])
  rw [add_comm]
  exact neg_le_iff_add_nonneg.mp (h.cost.neg.to
    (((cast_lo g 10000).mul (reach g 1)).mul hx₀))

end OrderTriple.Scale
end

/-
SPDX-License-Identifier: Apache-2.0
All thresholds for the backward row system.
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
open OrderTriple.Tensor Terrace
variable {R : Ladder V} {v : FinPlace K}
open OrderTriple.Reduction OrderTriple.Polar OrderTriple.Polar.Slips
variable {J : Type} [Fintype J] {h₁ : ℝ}

lemma Mounted.turns (h : Mounted R v) (a : Axes K J g) :
    RoomFor K J v (g.r 1000) (g.r 100) (g.r 310) := by
  have hd := power g 100
  have hr := hd.max (a.dim.add (a.rot.add hd))
  have hc := ((a.dbl.mul a.e).add (one g)).mul (a.dbl.add ((large g (x:=3)).mul hr))
  have hp := ((one g).add (a.det.add (a.dim.mul hd))).mul a.chain
  have ht := (a.dim.add (hp.add (a.det.add (a.dim.mul a.rot)))).mul a.chain
  exact ⟨a.front.to (reach g 1000),hc.to (reach g 1000),hp.lt h.residue,ht.lt h.residue⟩

lemma Axes.count (a : Axes K J g) :
    Limit g 101 (Fintype.card (Fin (g.n 100) × J)) := by
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  exact (cast g 100).mul a.dim

end OrderTriple.Scale
end

/-
SPDX-License-Identifier: Apache-2.0
The reverse primes are mutually coprime and avoid both base moduli.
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
open OrderTriple.Tensor Terrace
variable {R : Ladder V} {v : FinPlace K}
open OrderTriple.Reduction OrderTriple.Polar OrderTriple.Polar.Slips
variable {J : Type} [Fintype J] {h₁ : ℝ}

lemma Mounted.prime_block (h : Mounted R v) (a : Axes K J g) :
    ∃ π₁ : Fin (g.n 100) → J → ℕ, PrimesFor v (Fintype.card T.Loc) π₁ (g.r 100) (g.r 310) ∧
      ∀ i j, D.Coprime (π₁ i j) := by
  obtain ⟨f,hi,hf⟩ := h.obtain_primes a.count
  have hc (x) : Nat.Coprime v.resPrime.val (f x).val := by
    rw [h.place]
    apply (Nat.coprime_primes p₀.prop (f x).prop).mpr
    have hh : log (f x).val < log p₀.val := (hf x).2.2.trans_lt
      ((g.r_strictMono (by decide : (310:ℤ) < 20000)).trans h.grid.min)
    intro he
    exact hh.ne (by rw [he])
  refine ⟨fun i j => (f (i,j)).val,⟨fun i j => (f _).prop,fun i j => ?_,?_,
    fun i j => (a.guard.to (reach g 300)).trans (hf (i,j)).2.1.le,fun i j => ?_⟩,
    fun i j => ((f (i,j)).prop.coprime_iff_not_dvd.mpr (hf _).1.1).symm⟩
  · have hl := (a.e.to (reach g 300)).trans_lt (hf (i,j)).2.1
    have ht := hl.trans_le (log_le_self (Nat.cast_nonneg _))
    exact_mod_cast ht
  · rintro (_|x) (_|y) hn
    · exact (hn rfl).elim
    · exact (hc y).pow_left _
    · exact ((hc x).pow_left _).symm
    exact (Nat.coprime_primes (f x).prop (f y).prop).mpr fun he =>
      hn (congrArg some (hi (Subtype.ext he)))
  rw [← log_le_iff_le_exp (by exact_mod_cast (f (i,j)).prop.pos)]
  exact (hf _).2.2

end OrderTriple.Scale
end

/-
SPDX-License-Identifier: Apache-2.0
The product of the auxiliary moduli still fits at the earliest initial segment.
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
open OrderTriple.Tensor Terrace
variable {R : Ladder V} {v : FinPlace K}
open OrderTriple.Reduction OrderTriple.Polar OrderTriple.Polar.Slips
variable {J : Type} [Fintype J] {h₁ : ℝ}
variable {π₁ : Fin (g.n 100) → J → ℕ}

lemma Mounted.product (h : Mounted R v) (a : Axes K J g)
    (p : PrimesFor v (Fintype.card T.Loc) π₁ (g.r 100) (g.r 310)) :
    cell K * ∏ r, (mods v (Fintype.card T.Loc) π₁ r:ℝ) ≤ exp (g.r 30000) := by
  have he := ((power g 20005).add (a.count.mul (power g 310))).to (reach g 30000)
  refine le_trans ?_ (exp_le_exp.mpr he)
  rw [Fintype.prod_option,← mul_assoc,exp_add,exp_nat_mul]
  have h₀ := cell_pos (K:=K)
  apply mul_le_mul _ _ (by positivity) (exp_pos _).le
  · rw [mods,h.place,Nat.cast_pow]; exact h.sweep
  have ht := Finset.prod_le_prod₀ (s:=univ) (f:=fun x : Fin (g.n 100) × J =>
    (π₁ x.1 x.2:ℝ)) (fun _ _ => Nat.cast_nonneg _) (fun x _ => p.high x.1 x.2)
  rw [prod_const,card_univ] at ht
  exact ht

lemma Mounted.enough [NeZero q] (h : Mounted R v) (a : Axes K J g)
    (p : PrimesFor v (Fintype.card T.Loc) π₁ (g.r 100) (g.r 310))
    (hd : ∀ i j, D.Coprime (π₁ i j)) {N : ℕ} (hn : N ≤ 2*g.n 50000) (i : Fin N) :
    EnoughFor v (Fintype.card T.Loc) (Ladder.prefixList D N i) π₁ (R.office.raw 0)
      V.overhead (g.n 10000*(g.r 1000+|V.addWidth|)) := by
  refine ⟨fun i j => (hd i j).pow_left _,(h.product a p).trans (exp_le_exp.mpr ?_)⟩
  have hu := (((power g 30000).add h.budget).add (h.initialPart hn i)).to (h.lower (Nat.zero_le _))
  linarith only [h.headroom_pos,hu]

end OrderTriple.Scale
end

/-
SPDX-License-Identifier: Apache-2.0
Decay estimates for both initial segment extension and the simultaneous net.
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
open OrderTriple.Tensor Terrace
variable {R : Ladder V} {v : FinPlace K}
open OrderTriple.Reduction OrderTriple.Polar OrderTriple.Polar.Slips
variable {J : Type} [Fintype J] {h₁ : ℝ}

lemma Placed.slide (h : Placed V) :
    Limit g 10040 (2*(V.costError (g.r (-1))+g.n 10000*g.r 1*Tensor.toll K V.overhead)) :=
  ((large g (x:=2)).mul (h.cost.add (((cast g 10000).mul (power g 1)).mul h.toll))).widen

lemma Mounted.extension (h : Mounted R v) {a : ℕ} (ha : Limit g 30000 a) :
    Limit g (-9000) (R.extendFee g (g.n 50000) a (g.r (-1))) :=
  ((ha.mul h.slide).div (cast_lo g 50000)).widen

lemma Mounted.net [NeZero q] (h : Mounted R v) (hj : Limit g 1 (Fintype.card J))
    (hh : Limit g 1 h₁) :
    Limit g (-60) (netError (g.n 100) R.office J h₁ (g.n 10000*g.r 1) V.overhead
      (V.costError (g.r (-1)))) := by
  have hf : MinPow g 60000 R.office.floor := h.floor.ge
  have ht := (hh.div hf).mul h.slide
  have hν : MinPow g 100 (Fintype.card (Fin (g.n 100))) := by
    rw [Fintype.card_fin]; exact cast_lo ..
  have hb := (hh.div ((one_hi g).up (by norm_num : (1:ℝ) ≤ 2))).div hν
  exact (((large g (x:=5)).mul (hj.mul ht)).add
    (((large g (x:=2)).mul hb).mul (hj.mul h.toll))).widen

end OrderTriple.Scale
end

/-
SPDX-License-Identifier: Apache-2.0
All three comparison errors tend to zero at the selected scales.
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
open OrderTriple.Tensor Terrace
variable {R : Ladder V} {v : FinPlace K}
open OrderTriple.Reduction OrderTriple.Polar OrderTriple.Polar.Slips
variable {J : Type} [Fintype J] {h₁ : ℝ}

structure Trial (K J : Type) [Field K] [NumberField K] [Fintype J] (D : ℕ)
    (h₁ : ℝ) (g : Rate) : Prop where
  axes : Axes K (J ⊕ J) g
  dim : Limit g 1 (Fintype.card J)
  height : Limit g 1 h₁
  nonneg : 0 ≤ h₁
  first : Limit g (-100) (exp (-(g.r 1)))
  last : Limit g (-100) (exp (-log D*g.r 1))

lemma trial (K J : Type) [Field K] [NumberField K] [Fintype J]
    (hd : 1 < D) (hh : 0 ≤ h₁) : ∀ᶠ g : Rate in atTop, Trial K J D h₁ g := by
  have hp : 0 < log D := log_pos (by exact_mod_cast hd)
  filter_upwards [eventually_axes K (J ⊕ J),eventual (Fintype.card J),eventual h₁,
    tiny_exp' (-100),tiny_exp hp (-100)] with g ha hj hb hu ht
  exact ⟨ha,hj,hb,hh,hu,ht⟩

lemma Mounted.fee [NeZero q] (h : Mounted R v) (a : Trial K J D h₁ g) :
    Limit g (-40) (R.feeBound (J ⊕ J) g (g.r (-1)) h₁ (g.r 100) (g.r (-50))) := by
  have ht := a.first.of (exp_pos (-(g.r 100))).le
    (exp_le_exp.mpr (neg_le_neg (g.r_strictMono.monotone (by decide))))
  have hu := a.axes.e.mul ((large g (x:=2)).mul ht)
  have ha := a.axes.dbl.mul ((power g (-50)).add h.change)
  exact (((h.net a.axes.dim a.height).add (a.axes.dim.mul (a.height.mul hu))).add ha).widen

lemma Mounted.excess (h : Mounted R v) (a : Trial K J D h₁ g) :
    Limit g (-40) (Ladder.excess V J (g.r (-50))) :=
  (a.axes.dbl.mul ((power g (-50)).add h.change)).widen

lemma Mounted.mixing (h : Mounted R v) (a : Trial K J D h₁ g) :
    Limit g (-80) (mixError K J h₁ R.reserve) := by
  have hd : 0 < log D := log_pos (by exact_mod_cast h.degree)
  have he : -2*R.reserve ≤ -log D*g.r 1 := by
    rw [h.reserve,separation]
    have ht := mul_le_mul_of_nonneg_right (one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num)
      (n:=T.height)) (mul_pos (g.r_pos 1) hd).le
    linarith only [ht,mul_pos (g.r_pos 1) hd]
  have ht := a.last.of (exp_pos _).le (exp_le_exp.mpr he)
  exact (a.dim.mul (a.height.mul (a.axes.e.mul ht))).widen

end OrderTriple.Scale
end

/-
SPDX-License-Identifier: Apache-2.0
All choices above a fixed shop, including the clock, terrace and ladder.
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
open OrderTriple.Tensor Terrace
variable {R : Ladder V} {v : FinPlace K}

structure SitePlan {q : ℕ} {I : Sector} {η H : ℝ} {b : Batch S T q} {U : Fan η T I}
    (F : Shop b U H) (n : ℕ) (G : Mesh α) (Y : ℕ → Pattern T K α)
    (g : Rate) (C : PriceSystem K) where
  ρ : ℝ
  ξ : ℝ
  P : ℕ → Nat.Primes
  p₀ : Nat.Primes
  Z : Slots K P p₀ n (blocks T K α n (g.n 100) (g.n 10000)) (g.r 40)
    (radius g (Axis n)) (padding g)
  V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)
  R : Ladder V
  v : FinPlace K
  ok : Mounted R v
  price : R.C = C

lemma site_plans [IsGalois ℚ K] (S : Sites K D) (n : ℕ) (G : Mesh α)
    (he : ∀ k, Y 0 k = ∅) (pr : Profiles) (lo : Jets.Lower K) (hd : 1 < D) :
    ∀ᶠ g : Rate in atTop, ∀ {q : ℕ} {I : Sector} {η H : ℝ} {b : Batch S T q}
      {U : Fan η T I} {F : Shop b U H}, Scales g F →
      ∀ C : PriceSystem K, Nonempty (SitePlan F n G Y g C) := by
  obtain ⟨ρ,hr,hc⟩ := cell_min G
  have hz : ∀ᶠ g : Rate in atTop, ∀ i, Limit g 1 (shade T i) :=
    eventually_all.mpr fun i => eventual _
  filter_upwards [terms K T n hr,sizes S T,widths S T hd,shop_gap S T,block_size K α T n,
    high_targets K n,limited_supply K (zero_lt_one.trans hd) n,eventual G.size,eventual ρ,hz,
    eventual (log D),eventual (cell K)] with g ha hb hw hg hm ht hs hj hρ hh hl hu q I η H b U F hf C
  let : NeZero q := ⟨hf.qpos.ne'⟩
  obtain ⟨ξ,hξ,hx,hp⟩ := hs
  obtain ⟨P,p₀,hg',⟨Z⟩⟩ := get_periods ht hx hp hm
  have hrm := hg'.room (Z:=Z) hf (hg hf) hp hx hξ.le hj hr hρ hc he hh
  obtain ⟨V⟩ := hrm.terrace pr lo (g.n_pos 100) (m₀:=g.n 10000) le_rfl
  have hu' : Placed V := ⟨ha,hg',hb,hw,hf,hx⟩
  obtain ⟨R,v,hv,hp'⟩ := mount hu' hd hl hu lo C
  exact ⟨ρ,ξ,P,p₀,Z,V,R,v,hv,hp'⟩

end OrderTriple.Scale
end

/-
SPDX-License-Identifier: Apache-2.0
Simultaneous realization on an arbitrary field and a fixed mesh.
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
open OrderTriple.Tensor Terrace
variable {R : Ladder V} {v : FinPlace K}

structure FullPlan (D n : ℕ) (G : Mesh α) (Y : ℕ → Pattern T K α)
    (g : Rate) (ε : ℝ) (C₁ : PriceSystem K) where
  S : Sites K D
  q : ℕ
  pos : NeZero q
  I : Sector
  b : Batch S T q
  U : Fan (g.r (-12000000)) T I
  F : Shop b U (g.r 3000000)
  tolerance : F.ε = ε
  bounded : Limit g 1 F.C
  data : SitePlan F n G Y g C₁

lemma full_plans [IsGalois ℚ K] (n : ℕ) (G : Mesh α)
    (he : ∀ k, Y 0 k = ∅) (pr : Profiles) (lo : Jets.Lower K) (hd : 1 < D) (hε : 0 < ε) :
    ∀ᶠ g : Rate in atTop, ∀ C₁ : PriceSystem K, Nonempty (FullPlan D n G Y g ε C₁) := by
  obtain ⟨S,C,k,hk,hb⟩ := Batch.exists_family (K:=K) T hd (stock_pos (K:=K)) hε
  filter_upwards [site_plans S n G he pr lo hd,make_shop S T C ε,sized hk,plenty T,
    eventual C] with g hs hf hq hu hc C₁
  obtain ⟨I,⟨U⟩⟩ := hu
  obtain ⟨b,hb'⟩ := hb _ (g.n_pos 1000000)
  obtain ⟨F,ha,ht,hl⟩ := hf hq b hb' U
  obtain ⟨d⟩ := hs ha C₁
  exact ⟨S,_,⟨ha.qpos.ne'⟩,I,b,U,F,ht,hl.symm ▸ hc,d⟩

end OrderTriple.Scale
end

/-
SPDX-License-Identifier: Apache-2.0
Admitting all fixed integral unimodular flags.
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
open OrderTriple.Tensor Terrace
variable {R : Ladder V} {v : FinPlace K}
open OrderTriple.Reduction OrderTriple.Polar OrderTriple.Polar.Slips
variable {J : Type} [Fintype J] {h₁ : ℝ}

open scoped Matrix
variable [DecidableEq J] {X : Tensor.RowData K J} {sym : J → Fin (n+1)}

omit [Fintype α] [LinearOrder α] in
lemma screened (hn : Normal X) (hi : Function.Injective X.rank)
    (hr : ∀ i j, X.rank i ≤ X.rank j → X.depth j ≤ X.depth i)
    (hu : ∀ j, X.depth j ∈ Set.Icc 0 h₁) (hs : X.size = bare G Y sym) :
    ∀ᶠ g : Rate in atTop, Screened G Y sym X (g.r 100) h₁ := by
  have hb : ∀ᶠ g : Rate in atTop, ∀ i, Limit g 1 (X.size i) :=
    eventually_all.mpr fun _ => eventual _
  have ha : ∀ᶠ g : Rate in atTop, ∀ i j, ∀ σ : K →+* ℂ,
      Limit g 1 ‖σ (X.mat i j : K)‖ :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventual _
  filter_upwards [hb,ha] with g hb ha
  refine ⟨hn,hi,hr,hu,fun i j σ => ?_,hs,fun i => (hb i).widen⟩
  exact ((ha i j σ).to (reach g 100)).trans
    ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))

end OrderTriple.Scale
end
