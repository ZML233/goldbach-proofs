import Conjectures.Erdos.Oai14OrderTriple.CommonSheet
import Conjectures.Erdos.Oai14OrderTriple.Orbit
import Conjectures.Erdos.Oai14OrderTriple.Presentation

/-
SPDX-License-Identifier: Apache-2.0
Realizable Teichmüller weights approximate every nonnegative depth from below.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Jets Jets.Prism
variable {p : Nat.Primes} {V : Prism p K} {u : Slot p K} {x y : V.R} {δ : ℝ}

def Pure (V : Prism p K) (x : V.R) := V.isTeich x ∧ ∀ i, V.ev i x ≠ 0

lemma Pure.mul (h : Pure V x) (h' : Pure V y) : Pure V (x*y) :=
  ⟨V.teich_mul h.1 h'.1,fun i => by rw [map_mul]; exact mul_ne_zero (h.2 i) (h'.2 i)⟩

lemma Pure.pow (h : Pure V x) (n : ℕ) : Pure V (x^n) :=
  ⟨V.teich_pow h.1 _,fun i => by rw [map_pow]; exact pow_ne_zero _ (h.2 i)⟩

lemma Pure.nz (h : Pure V x) (u : Slot p K) : x ≠ 0 := fun e => h.2 u (by rw [e,map_zero])

lemma weights (F : Fontaine p) (u : Slot p K) (w : ℝ) (hw : 0 ≤ w) (hδ : 0 < δ) :
    ∃ x, Pure V x ∧ V.w u x ∈ Set.Icc (w-δ) w := by
  rcases hw.eq_or_lt with he|he
  · subst w
    exact ⟨1,⟨V.teich_one,fun i => by simp⟩,by simp [hδ.le]⟩
  have hp := log_prime_pos p
  obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn (div_lt_div_of_pos_right
    (max_lt (show w-δ < w by linarith) he) hp)
  rw [div_lt_iff₀ hp,max_lt_iff] at h₁
  obtain ⟨z,_,hz⟩ := Column.realize_rat F (q:=q) (by
    exact_mod_cast (pos_of_mul_pos_left h₁.2 hp.le).le)
  have ht := V.isTeich_teich 0 (F.θ z)
  have hv := V.ev_teich 0 u.2 (F.θ z) (Column.zero_iff.mp (hz.bound.mono
    (pos_of_mul_pos_left h₁.2 hp.le).le))
  have hn : V.teich 0 (F.θ z) ≠ 0 := fun e => hz.ne (by rw [← hv,e,map_zero])
  refine ⟨_,⟨ht,V.teich_ne ht hn⟩,?_⟩
  rw [V.teich_w ht u (0,u.2),Prism.w,hv,hz,Real.log_rpow (by exact_mod_cast p.property.pos)]
  simp only [pow_zero,div_one,neg_mul,neg_neg]
  exact ⟨h₁.1.le,((lt_div_iff₀ hp).mp h₂).le⟩

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Uniform separation sufficient for rounding block temperatures.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Jets Jets.Prism
variable {p : Nat.Primes} {V : Prism p K} {u : Slot p K} {R : V.R}
    {D E : Band} {w r U δ : ℝ} {e t : H → ℝ} {F : Spectral.Flag}

def allowance (E : Band) (F : Spectral.Flag) := (E.hi-E.lo)*F.w
def dropBy (n : ℕ) (E : Band) (F : Spectral.Flag) (r : ℝ) :=
  (n:ℝ)/2*(r+allowance E F)

lemma margin_pos (E : Band) (F : Spectral.Flag) : 0 ≤ allowance E F :=
  mul_nonneg (sub_nonneg.mpr E.lt.le) F.w_nonneg

lemma drop_pos (E : Band) (F : Spectral.Flag) (hr : 0 ≤ r) (n : ℕ) :
    0 ≤ dropBy n E F r := mul_nonneg (by positivity) (add_nonneg hr (margin_pos ..))

lemma drop_bound (h : D ≤ E) (hr : r ∈ Set.Icc (E.lo*F.w) (E.hi*F.w)) (i : N n) :
    (i.val:ℝ)*r - dropBy n E F r ≤ D.lo*flagWeight F i := by
  have hx := Band.le_iff.mp h
  have hp := F.w_nonneg
  have hl := mul_le_mul_of_nonneg_right hx.1 hp
  have hu := mul_le_mul_of_nonneg_right (D.lt.le.trans hx.2) hp
  have h₁ : |r-D.lo*F.w| ≤ allowance E F := by
    rw [abs_le,allowance,sub_mul]; constructor <;> linarith [hr.1,hr.2]
  have h₂ : |(i.val:ℝ)-n/2| ≤ (n:ℝ)/2 := by
    have hi : (i.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i.val]
  have ht := mul_le_mul h₂ h₁ (abs_nonneg _) (by positivity)
  rw [← abs_mul] at ht
  have hs := (le_abs_self _).trans ht
  unfold flagWeight dropBy
  linarith

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Margins valid on every subinterval of one cell.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Jets Jets.Prism
variable {p : Nat.Primes} {V : Prism p K} {u : Slot p K} {R : V.R}
    {D E : Band} {w r U δ : ℝ} {e t : H → ℝ} {F : Spectral.Flag}

structure Clearance (rank : H → ℕ) (E : Band) (F : Spectral.Flag) (r : ℝ)
    (e : H → ℝ) (w : ℝ) : Prop where
  span (i : BlockIndex rank) : |flagWeight F i.2| ≤ w
  low (h : H) : dropBy (rank h) E F r ≤ E.lo*w
  top (h : H) : e h + 1 ≤ E.lo*w
  margin (h k : H) : e h + 1 + dropBy (rank k) E F r ≤ E.lo*w

lemma clearance (rank : H → ℕ) (E : Band) (F : Spectral.Flag) (r : ℝ) (e : H → ℝ) :
    ∀ᶠ w in atTop, Clearance rank E F r e w := by
  have ev (c : ℝ) : ∀ᶠ w in atTop, c ≤ E.lo*w := by
    filter_upwards [eventually_ge_atTop (c/E.lo)] with w hw
    exact (div_le_iff₀' E.pos).mp hw
  filter_upwards [eventually_all.mpr (fun i : BlockIndex rank =>
    eventually_ge_atTop |flagWeight F i.2|),eventually_all.mpr (fun h =>
    ev (dropBy (rank h) E F r)),eventually_all.mpr (fun h => ev (e h+1)),
    eventually_all.mpr (fun h => eventually_all.mpr (fun k =>
      ev (e h+1+dropBy (rank k) E F r)))] with w ha hb hc hd
  exact ⟨ha,hb,hc,hd⟩

variable [LinearOrder H]
omit [Fintype H] in
lemma Clearance.floor (hc : Clearance rank E F r e w) (ht : Tiers w U t)
    (hD : D ≤ E) (h) : 0 ≤ D.lo*t h - dropBy (rank h) E F r :=
  sub_nonneg.mpr ((hc.low h).trans (mul_le_mul (Band.le_iff.mp hD).1 (ht.bot h)
    ht.pos.le D.pos.le))

def layersAt (rank : H → ℕ) (y R : V.R) (z : H → V.R) : Channel P rank → V.R :=
  Sum.elim (fun _ => y) (fun i => z i.1 * R^i.2.val)

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Choosing all pure multipliers while preserving the required gaps.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Jets Jets.Prism
variable {p : Nat.Primes} {V : Prism p K} {u : Slot p K} {R : V.R}
    {D E : Band} {w r U δ : ℝ} {e t : H → ℝ} {F : Spectral.Flag}
variable [LinearOrder H]
omit [Fintype H] [Fintype P]

lemma tame (C : Fontaine p) (u : Slot p K) (hc : Clearance rank E F r e w)
    (ht : Tiers w U t) (hD : D ≤ E) (hR : Pure V R) (hr : V.w u R = r)
    (ha : r ∈ Set.Icc (E.lo*F.w) (E.hi*F.w)) (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∃ z : H → V.R, ∃ ρ : Channel P rank → V.R, Tempered V u R z ρ e ∧
      (∀ j, V.w u (ρ j) ≤ D.lo*tilted U t F j) ∧
      ∀ h, D.lo*t h - dropBy (rank h) E F r - δ ≤ V.w u (z h) := by
  have hp : 0 ≤ r := hr ▸ V.w_nonneg u R
  have hU := ht.pos.le.trans ht.top
  obtain ⟨y,hy,hy₁,hy₂⟩ := weights (V:=V) C u _ (mul_nonneg D.pos.le hU) hd
  choose z hz hw using fun h => weights (V:=V) C u _ (hc.floor ht hD h) hd
  let ρ : Channel P rank → V.R := layersAt (V:=V) rank y R z
  have hρ (j) : Pure V (ρ j) := by
    cases j with
    | inl p => exact hy
    | inr i => exact (hz i.1).mul (hR.pow _)
  have he (h) (i : N (rank h)) :
      V.w u (ρ (.inr ⟨h,i⟩)) = V.w u (z h) + (i.val:ℝ)*r := by
    change V.w u (z h * R^i.val) = _
    rw [V.w_mul ((hz h).2 _) ((hR.pow _).2 _),V.w_pow,hr]
  have hs : E.lo * w ≤ D.lo * w := mul_le_mul_of_nonneg_right (Band.le_iff.mp hD).1 ht.pos.le
  have hu (h) : V.w u (z h) ≤ D.lo*t h := (hw h).2.trans (sub_le_self _ (drop_pos _ _ hp _))
  refine ⟨z,ρ,⟨fun j => (hρ j).1,fun j => (hρ j).nz u,fun h => (hz h).1,
    fun h => (hz h).nz u,fun _ _ => rfl,?_,?_⟩,?_,fun h => (hw h).1⟩
  · intro h j
    change V.w u (z h) + e h ≤ V.w u y
    linarith only [hu h,hc.top h,hs,mul_le_mul_of_nonneg_left (ht.bound h) D.pos.le,hy₁,hd']
  · intro h g hg j
    rw [he]
    linarith only [hu h,hc.margin h g,hs,mul_le_mul_of_nonneg_left (ht.gap g h hg) D.pos.le,
      (hw g).1,hd',mul_nonneg (Nat.cast_nonneg (α:=ℝ) j.val) hp]
  · rintro (j|⟨h,i⟩)
    · exact hy₂
    rw [he]
    change _ ≤ D.lo*(t h+flagWeight F i)
    rw [mul_add]
    linarith only [(hw h).2,drop_bound hD ha i]

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Total order, first moment and the correction due to variation in one interval.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
variable [LinearOrder H] {L : Forms K P rank} {x : Fin 2 → 𝓞 K} {d : 𝓞 K}
    {p : Nat.Primes} (V : Jets.Prism p K) {κ : Type} [Fintype κ]
    {τ : κ → Gal(K/ℚ)} {w : κ → P → ℕ} {a : κ → BlockIndex rank → ℕ}
    (B : ∀ k, Board L x d (τ k) (w k) (a k)) (s : κ → Jets.Slot p K)
open Jets Jets.Prism Jets.Frame Matrix
variable {t : κ → ℕ} {o : H → κ → ℕ} {g r : ℝ} {E D : Band}
    {F : Spectral.Flag} {m N₀ : ℕ} {z : H → V.R} {R : V.R} {e u : H → ℝ}
    {U δ : ℝ} {ι : Slot p K}

def fuel (rank : H → ℕ) (t : κ → ℕ) (o : H → κ → ℕ) (h : H) :=
  ∑ k, loadAt t (o h) (rank h) k

def credit (rank : H → ℕ) (t : κ → ℕ) (o : H → κ → ℕ) (u : H → ℝ) :=
  ∑ h, fuel rank t o h * u h

def momentCost (rank : H → ℕ) (t : κ → ℕ) (o : H → κ → ℕ) :=
  credit rank t o (fun h => (rank h:ℝ)/2)

omit [LinearOrder H] [Fintype H] in
lemma load_pos (rank : H → ℕ) (t : κ → ℕ) (o : H → κ → ℕ) (h) : 0 ≤ fuel rank t o h := by
  unfold fuel
  exact sum_nonneg fun k _ => by rw [← sum_mult]; exact sum_nonneg fun _ _ => Nat.cast_nonneg _

omit [LinearOrder H] [Fintype H] in
lemma levy_bound (h : H) (hz : ∀ h, V.isTeich (z h))
    (hd : ∀ h, D.lo*u h - dropBy (rank h) E F r - δ ≤ V.w ι (z h)) :
    basic V s t (o h) x d τ g (rank h) +
      fuel rank t o h * (D.lo*u h - ((rank h:ℝ)/2 * allowance E F + δ)) ≤
    levy V s (mult rank t o) z (assessed V s t o x d τ g r rank) h := by
  rw [levy,assessed,scale_mult,add_assoc]
  apply add_le_add le_rfl
  rw [fuel,Finset.sum_mul,← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [V.teich_w (hz h) _ ι]
  have hn : 0 ≤ loadAt t (o h) (rank h) k := by
    rw [← sum_mult]; exact sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hh := mul_le_mul_of_nonneg_left (hd h) hn
  unfold dropBy at hh
  linarith only [hh]

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Summing across the triangular blocks and charging the packet determinant once.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
variable [LinearOrder H] {L : Forms K P rank} {x : Fin 2 → 𝓞 K} {d : 𝓞 K}
    {p : Nat.Primes} (V : Jets.Prism p K) {κ : Type} [Fintype κ]
    {τ : κ → Gal(K/ℚ)} {w : κ → P → ℕ} {a : κ → BlockIndex rank → ℕ}
    (B : ∀ k, Board L x d (τ k) (w k) (a k)) (s : κ → Jets.Slot p K)
open Jets Jets.Prism Jets.Frame Matrix
variable {t : κ → ℕ} {o : H → κ → ℕ} {g r : ℝ} {E D : Band}
    {F : Spectral.Flag} {m N₀ : ℕ} {z : H → V.R} {R : V.R} {e u : H → ℝ}
    {U δ : ℝ} {ι : Slot p K}
variable (B' : ∀ k, Board L x d (τ k) (w k) (mult rank t o k))

def revenue (N₀ : ℕ) (g : ℝ) :=
  (∑ h, basic V s t (o h) x d τ g (rank h)) -
    (connect V B' s).charge N₀ - packets V s w

lemma total_levy (hz : ∀ h, V.isTeich (z h))
    (hd : ∀ h, D.lo*u h - dropBy (rank h) E F r - δ ≤ V.w ι (z h)) :
    revenue V s B' N₀ g - momentCost rank t o * allowance E F + D.lo*credit rank t o u -
      (∑ h, fuel rank t o h)*δ ≤
    (∑ h, levy V s (mult rank t o) z (assessed V s t o x d τ g r rank) h) -
      (connect V B' s).charge N₀ - packets V s w := by
  have hs := sum_le_sum (s:=univ) fun h _ =>
    levy_bound (g:=g) (τ:=τ) (x:=x) (d:=d) (o:=o) (t:=t) V s h hz hd
  rw [sum_add_distrib] at hs
  have he :
      ∑ h, fuel rank t o h * (D.lo*u h - ((rank h:ℝ)/2*allowance E F+δ)) =
        D.lo*credit rank t o u - momentCost rank t o * allowance E F -
        (∑ h, fuel rank t o h)*δ := by
    simp only [momentCost,credit,Finset.mul_sum,Finset.sum_mul,← sum_sub_distrib]
    exact sum_congr rfl fun h _ => by ring
  rw [he] at hs
  unfold revenue
  linarith only [hs]

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Producing a local bid at any subinterval and any prescribed rounding tolerance.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
variable [LinearOrder H] {L : Forms K P rank} {x : Fin 2 → 𝓞 K} {d : 𝓞 K}
    {p : Nat.Primes} (V : Jets.Prism p K) {κ : Type} [Fintype κ]
    {τ : κ → Gal(K/ℚ)} {w : κ → P → ℕ} {a : κ → BlockIndex rank → ℕ}
    (B : ∀ k, Board L x d (τ k) (w k) (a k)) (s : κ → Jets.Slot p K)
open Jets Jets.Prism Jets.Frame Matrix
variable {t : κ → ℕ} {o : H → κ → ℕ} {g r : ℝ} {E D : Band}
    {F : Spectral.Flag} {m N₀ : ℕ} {z : H → V.R} {R : V.R} {e u : H → ℝ}
    {U δ : ℝ} {ι : Slot p K}
variable (B' : ∀ k, Board L x d (τ k) (w k) (mult rank t o k))

open scoped Topology
variable [DecidableEq P] {w₀ : ℝ}

lemma issue (C : Fontaine p) (i : Slot p K)
    (hc : V.Comparable) (hi : Function.Injective s) (hm : ∀ k, (s k).1 ≤ m)
    (hw : ∀ k j, w k j ≤ N₀) (hR : Pure V R) (hr : V.w i R = r)
    (ha : r ∈ Set.Icc (E.lo*F.w) (E.hi*F.w))
    (hs : Scheme V s (mult rank t o) x d τ F m R (assessed V s t o x d τ g r rank) e)
    (hk : Clearance rank E F r e w₀) (ht : Tiers w₀ U u)
    (hD : D ≤ E) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : SlotCase V m N₀ s w Sum.inl (flagged L F) (tilted U u F) U D
        (mult rank t o) (taps V B'),
      D.width*(revenue V s B' N₀ g - momentCost rank t o * allowance E F +
        D.lo*credit rank t o u) - ε ≤ A.value := by
  have hp : Tendsto (fun δ => D.width*((∑ h, fuel rank t o h)*δ)) (𝓝[>] 0) (𝓝 0) := by
    have hh : Continuous (fun δ => D.width*((∑ h, fuel rank t o h)*δ)) := by fun_prop
    simpa using (hh.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ ≤ 1 ∧ D.width*((∑ h, fuel rank t o h)*δ) < ε := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),hp.eventually (gt_mem_nhds hε)] with δ ha hb he
    exact ⟨ha,le_of_lt hb,he⟩
  obtain ⟨δ,hδ,lδ,hb⟩ := hev.exists
  obtain ⟨z,ρ,hw',hh,hd⟩ := tame (P:=P) C i hk ht hD hR hr ha hδ lδ
  refine ⟨graph_case V B' s hc hs hw' hi hm hw hh
    (ht.range (fun j : BlockIndex rank => flagWeight F j.2) hk.span),?_⟩
  have hb' := mul_le_mul_of_nonneg_left
    (total_levy (N₀:=N₀) (g:=g) V s B' hw'.pureZ hd) D.width_pos.le
  rw [mul_sub] at hb'
  exact le_trans (sub_le_sub_left (le_of_lt hb) _) hb'

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Local earnings are closed downwards, under limits, and under binary subdivisions.
-/
noncomputable section
namespace OrderTriple.Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets.Frame OrderTriple.Sweep OrderTriple.Scale
open Real Finset Filter NumberField
open scoped BigOperators Classical Matrix
variable {ι κ α β : Type} [Fintype ι] [Fintype α] [Fintype β]
    {K : Type} [Field K] [NumberField K] {v : FinPlace K} {P : Prism v.resPrime K}
    {f : ι → Band} {a : ι → Gal(K/ℚ) → α → ℕ}
    {e : α → β} {F : Matrix β β (𝓞 K)} {r : β → ℝ}
    {m N l : ℕ} {D E B : Band} {d t c U z y : ℝ}
    {Z : ScaledModel v c} {I : Sector} {b : Budget v.resPrime}
    {T : Frame Z.series P b} {M : Mosaic v.resPrime f} {A : ↥M.pieces}
    {W : World Z.series} {x : W.Val (fun _ => β → 𝓞 K)} {u : 𝓞 K}
open scoped Topology
omit [Fintype α] [Fintype ι]

lemma Approaches.add (hu : 0 ≤ U) (hc : Halves B D E)
    (hd : Approaches P f a e N F r U D z) (he : Approaches P f a e N F r U E y) :
    Approaches P f a e N F r U B (z+y) := by
  have hs (i j : Fin 2) (hij : i ≠ j) : ∀ v ∈ (![D,E] i : Band), v ∉ (![D,E] j : Band) := by
    intro v hv hv'
    fin_cases i <;> fin_cases j <;> simp at hij hv hv' <;>
      simp only [Band.mem_iff] at hv hv' <;> linarith [hc.mid]
  have hi (i : Fin 2) : ![D,E] i ≤ B := by
    fin_cases i
    · exact hc.first
    exact hc.last
  have hh (i : Fin 2) : Approaches P f a e N F r U (![D,E] i) (![z,y] i) := by
    fin_cases i
    · exact hd
    exact he
  simpa [Fin.sum_univ_two] using Approaches.join hu hi hs hh

lemma Approaches.lim {X : Type} {l : Filter X} [l.NeBot] {k : X → ℝ}
    (hl : Tendsto k l (𝓝 z))
    (hk : ∀ᶠ i in l, Approaches P f a e N F r U D (k i)) : Approaches P f a e N F r U D z := by
  intro ε hε
  obtain ⟨i,hi,hi'⟩ := (hk.and (hl.eventually (lt_mem_nhds (sub_lt_self z hε)))).exists
  have h1 : z-ε < k i := hi'
  simpa using hi (k i-(z-ε)) (sub_pos.mpr h1)

end OrderTriple.Atlas
end

/-
SPDX-License-Identifier: Apache-2.0
Integrating the contribution of the common block depths over a fixed cell.
-/
noncomputable section
namespace OrderTriple.Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets.Frame OrderTriple.Sweep OrderTriple.Scale
open Real Finset Filter NumberField
open scoped BigOperators Classical Matrix
variable {ι κ α β : Type} [Fintype ι] [Fintype α] [Fintype β]
    {K : Type} [Field K] [NumberField K] {v : FinPlace K} {P : Prism v.resPrime K}
    {f : ι → Band} {a : ι → Gal(K/ℚ) → α → ℕ}
    {e : α → β} {F : Matrix β β (𝓞 K)} {r : β → ℝ}
    {m N l : ℕ} {D E B : Band} {d t c U z y : ℝ}
    {Z : ScaledModel v c} {I : Sector} {b : Budget v.resPrime}
    {T : Frame Z.series P b} {M : Mosaic v.resPrime f} {A : ↥M.pieces}
    {W : World Z.series} {x : W.Val (fun _ => β → 𝓞 K)} {u : 𝓞 K}
open scoped Topology
lemma len_bound (D : Band) : D.len ≤ D.width*D.hi := by
  have hp := D.pos
  have hq := hp.trans D.lt
  refine (log_le_sub_one_of_pos (div_pos hq hp)).trans_eq ?_
  rw [Band.width]
  field_simp

omit [Fintype α] [Fintype ι] in
lemma Approaches.affine (hu : 0 ≤ U) (hy : 0 ≤ y)
    (h : ∀ D ≤ B, Approaches P f a e N F r U D (D.width*(z+D.lo*y))) :
    Approaches P f a e N F r U B (B.width*z+B.len*y) := by
  have ht : Tendsto (fun δ => B.width*(z-δ*y)+B.len*y) (𝓝[>] 0)
      (𝓝 (B.width*z+B.len*y)) := by
    have hc : Continuous (fun δ => B.width*(z-δ*y)+B.len*y) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  apply Approaches.lim ht
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  apply subdivide (B:=B) (fun D =>
    Approaches P f a e N F r U D (D.width*(z-δ*y)+D.len*y)) (δ:=δ) hδ
  · intro D hD hd
    apply (h D hD).lower
    have h₁ := mul_le_mul_of_nonneg_right (len_bound D) hy
    have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd hy) D.width_pos.le
    linarith only [h₁,h₂]
  intro A _ D E hc hd he
  apply (Approaches.add hu hc hd he).lower
  rw [hc.width,hc.len]
  exact le_of_eq (by ring)

end OrderTriple.Atlas
end

/-
SPDX-License-Identifier: Apache-2.0
Estimates valid for every sufficiently separated choice of temperatures.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Atlas Jets Jets.Prism Jets.Frame
variable [LinearOrder H] [DecidableEq P] {α : Type} [Fintype α]
    {f : α → Band} {v : FinPlace K} {V : Prism v.resPrime K} {M : Mosaic v.resPrime f}
    {L : Forms K P rank} {F : Spectral.Flag} {w : α → Gal(K/ℚ) → P → ℕ}
    {N₀ : ℕ} {D E B : Band} {z y : (H → ℝ) → ℝ}

def Late (V : Prism v.resPrime K) (f : α → Band) (w : α → Gal(K/ℚ) → P → ℕ) (N₀ : ℕ)
    (L : Forms K P rank) (F : Spectral.Flag) (D : Band) (z : (H → ℝ) → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ a in atTop, ∀ {U t}, Tiers a U t →
    Approaches V f w Sum.inl N₀ (flagged L F) (tilted U t F) U D (z t - ε)

omit [Fintype α] in
lemma Late.lower (h : Late V f w N₀ L F D z) (hy : ∀ t, y t ≤ z t) :
    Late V f w N₀ L F D y := by
  intro ε hε
  filter_upwards [h ε hε] with a ha U t ht
  exact (ha ht).lower (sub_le_sub_right (hy t) ε)

omit [Fintype α] in
lemma Late.add (hc : Halves B D E) (hd : Late V f w N₀ L F D z)
    (he : Late V f w N₀ L F E y) :
    Late V f w N₀ L F B (fun t => z t + y t) := by
  intro ε hε
  filter_upwards [hd (ε/2) (half_pos hε),he (ε/2) (half_pos hε)] with a ha hb U t ht
  refine (Approaches.add (ht.pos.le.trans ht.top) hc (ha ht) (hb ht)).lower ?_
  linarith

omit [Fintype α] in
lemma Late.of_loss
    (h : ∀ ε : ℝ, 0 < ε → Late V f w N₀ L F D (fun t => z t - ε)) :
    Late V f w N₀ L F D z := by
  intro ε hε
  filter_upwards [h (ε/2) (half_pos hε) (ε/2) (half_pos hε)] with a ha U t ht
  exact (ha ht).lower (by linarith)

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Turning a single realized primary pivot bound into the integrated graph estimate.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Atlas Jets Jets.Prism Jets.Frame
variable [LinearOrder H] [DecidableEq P] {α : Type} [Fintype α]
    {f : α → Band} {v : FinPlace K} {V : Prism v.resPrime K} {M : Mosaic v.resPrime f}
    {L : Forms K P rank} {F : Spectral.Flag} {w : α → Gal(K/ℚ) → P → ℕ}
    {N₀ : ℕ} {D E B : Band} {z y : (H → ℝ) → ℝ}
variable {A : ↥M.pieces} {x : Fin 2 → 𝓞 K} {d : 𝓞 K}
    {t : M.Bundle A → ℕ} {o : H → M.Bundle A → ℕ} {g r : ℝ}
    (J : ∀ k : M.Bundle A, Board L x d k.2 (M.input w A k) (mult rank t o k))

def Quote (V : Prism v.resPrime K) (M : Mosaic v.resPrime f) (A : ↥M.pieces)
    (x : Fin 2 → 𝓞 K) (F : Spectral.Flag) (t : M.Bundle A → ℕ) (g r : ℝ) :=
  ∃ R, Pure V R ∧ (∀ i, V.w i R = r) ∧
    V.Route (M.slot A) (primary (P:=V) (coreInput V x Prod.snd F R)).mulVecLin.range
      t 0 (gross V (M.slot A) t g r)

lemma tender (C : Fontaine v.resPrime) (hv : Available v V) (hc : V.Comparable)
    (hx : x 0 ≠ 0) (hd : d ≠ 0) (hw : ∀ i τ j, w i τ j ≤ N₀)
    (hE : E ≤ A.val) (ha : r ∈ Set.Icc (E.lo*F.w) (E.hi*F.w))
    (hq : Quote V M A x F t g r) :
    Late V f w N₀ L F E (fun u =>
      E.width*(revenue V (M.slot A) J N₀ g - momentCost rank t o * allowance E F) +
        E.len*credit rank t o u) := by
  obtain ⟨R,hR,hr,hp⟩ := hq
  have hm : ∀ k, (M.slot A k).1 ≤ M.n := fun k => k.1.val.1.isLt.le
  obtain ⟨e,he⟩ := assessment (rank:=rank) (d:=d) V (M.slot A) t o g r R Prod.snd F hm
    (M.slot_injective A) hx hd hR.2 hr hp
  intro ε hε
  filter_upwards [clearance rank E F r e] with b hb U u hu
  have hU := hu.pos.le.trans hu.top
  have hcr : 0 ≤ credit rank t o u :=
    sum_nonneg fun i _ => mul_nonneg (load_pos _ _ _ _) (hu.pos.le.trans (hu.bot i))
  apply Approaches.lower _ (sub_le_self _ hε.le)
  apply Approaches.affine hU hcr
  intro D hD ε hε
  let i : Slot v.resPrime K := (0,emb v 1)
  obtain ⟨Q,hQ⟩ := issue V (M.slot A) J C i hc (M.slot_injective A) hm
    (fun k j => hw _ _ j) hR (hr i) ha he hb hu hD hε
  exact (earns_case (A:=A) (a:=w) Q hv hc hU (hD.trans hE)).lower hQ

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
A single coherent Frobenius for the several possible starting shifts of a trajectory.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} (F : Fontaine p)
def advance : ℕ → F.A ≃+* F.A
  | 0 => RingEquiv.refl _
  | n+1 => (advance n).trans (F.frob 1)

lemma advance_mem (n) {x} (hx : x ∈ F.T) : (advance F n).symm x ∈ F.T := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih => exact ih (F.frob_mem 1 hx)

lemma advance_teich (n) {x} (hx : x ∈ F.T) : advance F n x = x ^ (p.val ^ n) := by
  induction n with
  | zero => simp [advance]
  | succ n ih =>
    change F.frob 1 (advance F n x) = _
    rw [ih,F.frob_teich 1 (F.T.pow_mem hx _),pow_one,← pow_mul,pow_succ]

def uniform : Fontaine p := { F with
  frob := advance F
  frob_mem := advance_mem F
  frob_teich := advance_teich F }

lemma advance_add (m n : ℕ) (x : F.A) :
    advance F (m+n) x = advance F n (advance F m x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (F.frob 1) ih

def Coherent := ∀ m : ℕ, rebase F m = F

lemma uniform_coherent : Coherent (uniform F) := by
  intro m
  have h : (fun k => (advance F m).symm.trans (advance F (m+k))) = advance F := by
    funext k
    ext x
    rw [RingEquiv.trans_apply,advance_add,RingEquiv.apply_symm_apply]
  unfold rebase uniform
  dsimp only
  congr 1

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
Certificates on a trajectory, priced additively before any packet rows are chosen.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Atlas Jets Jets.Prism Jets.Frame
variable [LinearOrder H] [DecidableEq P] {α : Type} [Fintype α]
    {f : α → Band} {v : FinPlace K} {V : Prism v.resPrime K} {M : Mosaic v.resPrime f}
    {L : Forms K P rank} {F : Spectral.Flag} {w : α → Gal(K/ℚ) → P → ℕ}
    {N₀ : ℕ} {D E B : Band} {z y : (H → ℝ) → ℝ}
variable {A : ↥M.pieces} {x : Fin 2 → 𝓞 K} {d : 𝓞 K}
    {t : M.Bundle A → ℕ} {o : H → M.Bundle A → ℕ} {g r : ℝ}
    (J : ∀ k : M.Bundle A, Board L x d k.2 (M.input w A k) (mult rank t o k))

def totalIndex (rank : H → ℕ) := ∑ h, index (rank h)
omit [LinearOrder H] in
lemma totalIndex_pos (rank : H → ℕ) : 0 ≤ totalIndex rank :=
  sum_nonneg fun _ _ => index_nonneg _

omit [DecidableEq P] in
lemma revenue_add (V : Prism v.resPrime K) (N₀ : ℕ) (g : ℝ) :
    revenue V (M.slot A) J N₀ g =
      revenue V (M.slot A) J N₀ 0 + totalIndex rank*g := by
  simp only [revenue,basic,Finset.sum_add_distrib,totalIndex,Finset.sum_mul,mul_zero,zero_add]
  ring

def RegularIncome (V : Prism v.resPrime K) (M : Mosaic v.resPrime f)
    (A : ↥M.pieces) (x : Fin 2 → 𝓞 K) (F : Spectral.Flag) (t : M.Bundle A → ℕ)
    (E : Band) (G : Band → ℝ) :=
  (∀ D ≤ E, ∀ ε : ℝ, 0 < ε →
    ∃ g r, Quote V M A x F t g r ∧ r ∈ Set.Icc (D.lo*F.w) (D.hi*F.w) ∧
      G D - ε ≤ D.width*g) ∧
  ∀ B ≤ E, ∀ D D', Halves B D D' → G B = G D + G D'

def windowValue (V : Prism v.resPrime K) (N₀ : ℕ) (D : Band) (g : ℝ) (u : H → ℝ) :=
  D.width*revenue V (M.slot A) J N₀ 0 + totalIndex rank*g + D.len*credit rank t o u

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Approximating a whole band's income using uniform diameter control.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Atlas Jets Jets.Prism Jets.Frame
variable [LinearOrder H] [DecidableEq P] {α : Type} [Fintype α]
    {f : α → Band} {v : FinPlace K} {V : Prism v.resPrime K} {M : Mosaic v.resPrime f}
    {L : Forms K P rank} {F : Spectral.Flag} {w : α → Gal(K/ℚ) → P → ℕ}
    {N₀ : ℕ} {D E B : Band} {z y : (H → ℝ) → ℝ}
variable {A : ↥M.pieces} {x : Fin 2 → 𝓞 K} {d : 𝓞 K}
    {t : M.Bundle A → ℕ} {o : H → M.Bundle A → ℕ} {g r : ℝ}
    (J : ∀ k : M.Bundle A, Board L x d k.2 (M.input w A k) (mult rank t o k))
variable (C : Fontaine v.resPrime) (hv : Available v V) (hc : V.Comparable)
    (hx : x 0 ≠ 0) (hd : d ≠ 0) (hw : ∀ i τ j, w i τ j ≤ N₀)
    {G : Band → ℝ}

def shaving (rank : H → ℕ) (F : Spectral.Flag) {κ : Type} [Fintype κ]
    (t : κ → ℕ) (o : H → κ → ℕ) :=
  totalIndex rank + momentCost rank t o * F.w

omit [LinearOrder H] in
lemma moment_nonneg (rank : H → ℕ) {κ : Type} [Fintype κ] (t : κ → ℕ) (o : H → κ → ℕ) :
    0 ≤ momentCost rank t o :=
  sum_nonneg fun h _ => mul_nonneg (load_pos _ _ _ h) (by positivity)

include C hv hc hx hd hw in
lemma limited_tender (hE : E ≤ A.val) (hG : RegularIncome V M A x F t E G)
    {δ : ℝ} (hδ : 0 < δ) :
    Late V f w N₀ L F E (fun u => windowValue J V N₀ E (G E) u -
      E.width*δ*shaving rank F t o) := by
  apply subdivide (B:=E) (fun D => Late V f w N₀ L F D (fun u =>
    windowValue J V N₀ D (G D) u - D.width*δ*shaving rank F t o)) hδ
  · intro D hD hdiam
    obtain ⟨g,r,hq,hr,hg⟩ := hG.1 D hD _ (mul_pos D.width_pos hδ)
    apply (tender J C hv hc hx hd hw (hD.trans hE) hr hq).lower
    intro u
    rw [revenue_add,windowValue,shaving,allowance]
    have hs := mul_le_mul_of_nonneg_left hg (totalIndex_pos rank)
    have he := mul_le_mul_of_nonneg_left hdiam
      (mul_nonneg (mul_nonneg D.width_pos.le (moment_nonneg rank t o)) F.w_nonneg)
    linarith only [hs,he]
  intro B hb D E' h' h₁ h₂
  apply (Late.add h' h₁ h₂).lower
  intro u
  unfold windowValue
  rw [h'.width,h'.len,hG.2 B hb D E' h']
  exact le_of_eq (by ring)

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Removing the diameter and rounding losses before summing over cells.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Atlas Jets Jets.Prism Jets.Frame
variable [LinearOrder H] [DecidableEq P] {α : Type} [Fintype α]
    {f : α → Band} {v : FinPlace K} {V : Prism v.resPrime K} {M : Mosaic v.resPrime f}
    {L : Forms K P rank} {F : Spectral.Flag} {w : α → Gal(K/ℚ) → P → ℕ}
    {N₀ : ℕ} {D E B : Band} {z y : (H → ℝ) → ℝ}
variable {A : ↥M.pieces} {x : Fin 2 → 𝓞 K} {d : 𝓞 K}
    {t : M.Bundle A → ℕ} {o : H → M.Bundle A → ℕ} {g r : ℝ}
    (J : ∀ k : M.Bundle A, Board L x d k.2 (M.input w A k) (mult rank t o k))
variable (C : Fontaine v.resPrime) (hv : Available v V) (hc : V.Comparable)
    (hx : x 0 ≠ 0) (hd : d ≠ 0) (hw : ∀ i τ j, w i τ j ≤ N₀)
    {G : Band → ℝ}

include C hv hc hx hd hw in
lemma integral_tender (hE : E ≤ A.val) (hG : RegularIncome V M A x F t E G) :
    Late V f w N₀ L F E (windowValue J V N₀ E (G E)) := by
  apply Late.of_loss
  intro ε hε
  let z := E.width*shaving rank F t o
  let δ := ε / (|z|+1)
  have hδ : 0 < δ := by unfold δ; positivity
  apply (limited_tender J C hv hc hx hd hw hE hG hδ).lower
  intro u
  apply sub_le_sub_left
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right ((le_abs_self z).trans (le_add_of_nonneg_right zero_le_one))
    hδ.le).trans_eq (mul_div_cancel₀ _ (by positivity))

omit [Fintype α] in
lemma Late.join {κ : Type} [Fintype κ] {b : κ → Band} {q : κ → (H → ℝ) → ℝ}
    (hi : ∀ i, b i ≤ D) (hs : ∀ i j, i ≠ j → ∀ r ∈ b i,r ∉ b j)
    (h : ∀ i, Late V f w N₀ L F (b i) (q i)) :
    Late V f w N₀ L F D (fun t => ∑ i, q i t) := by
  intro ε hε
  let δ := ε / (Fintype.card κ+1)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [eventually_all.mpr (fun i => h i δ hd)] with a ha U t ht
  refine (Approaches.join (ht.pos.le.trans ht.top) hi hs (fun i => ha i ht)).lower ?_
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  apply sub_le_sub_left
  refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le).trans ?_
  rw [show (↑(Fintype.card κ) + 1) * δ = ε from mul_div_cancel₀ _ (by positivity)]

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
The two entries of the transformed graph pole are its pivot and cross product.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Atlas Jets Jets.Prism Jets.Frame Matrix
variable {v : FinPlace K} {x : Fin 2 → 𝓞 K} {F : Spectral.Flag}
    {α : Type} [Fintype α] {f : α → Band} {M : Mosaic v.resPrime f} {A : ↥M.pieces}

def position (x : Fin 2 → 𝓞 K) := fun i => (x i : K)

lemma unflag_form (F : Spectral.Flag) :
    F.mat⁻¹ = !![F.β 1, -F.α 1;-F.β 0,F.α 0] := by
  rw [Matrix.inv_def,F.det,Ring.inverse_one,one_smul,Matrix.adjugate_fin_two]

lemma emb_twist (v : FinPlace K) (τ : Gal(K/ℚ)) (y : 𝓞 K) :
    emb v τ (twist τ y) = emb v 1 y := by
  rw [emb_apply,emb_apply]
  change algebraMap _ ℂ_[v.resPrime] (v.embedding (τ.symm (τ y))) = _
  rw [AlgEquiv.symm_apply_apply]
  rfl

lemma core_left (v : FinPlace K) (τ : Gal(K/ℚ)) (x : Fin 2 → 𝓞 K) (F : Spectral.Flag) :
    emb v τ ((atPole x τ * unflag K F) 0 0) = emb v 1 (F.pivot (position x)) := by
  simp [atPole,unflag,unflag_form,Matrix.mul_apply,Fin.sum_univ_two,pole,Flag.pivot,
    position,emb_twist,sub_eq_add_neg]

lemma core_right (v : FinPlace K) (τ : Gal(K/ℚ)) (x : Fin 2 → 𝓞 K) (F : Spectral.Flag) :
    emb v τ ((atPole x τ * unflag K F) 0 1) = emb v 1 (F.cross (position x)) := by
  simp [atPole,unflag,unflag_form,Matrix.mul_apply,Fin.sum_univ_two,pole,Flag.cross,
    position,emb_twist]
  ring

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
A common branch row over all the automorphisms of the global field.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Atlas Jets Jets.Prism Jets.Frame Matrix
variable {v : FinPlace K} {x : Fin 2 → 𝓞 K} {F : Spectral.Flag}
    {α : Type} [Fintype α] {f : α → Band} {M : Mosaic v.resPrime f} {A : ↥M.pieces}
variable [IsGalois ℚ K]
open OrderTriple.Column Jets.Fontaine

def branches (v : FinPlace K) : Gal(K/ℚ) ≃ Branch v.resPrime K :=
  Equiv.ofBijective (emb v) (by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨emb_inj v,?_⟩
    rw [NumberField.Embeddings.card,← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank])

def poleRow (v : FinPlace K) (hp : F.pivot (position x) ≠ 0) : Column.Row v.resPrime K where
  a σ := (atPole x ((branches v).symm σ) * unflag K F) 0 0
  b σ := (atPole x ((branches v).symm σ) * unflag K F) 0 1
  A := emb v 1 (F.pivot (position x))
  s := emb v 1 (F.slope (position x))
  nz := (map_ne_zero _).mpr hp
  left σ := by
    obtain ⟨τ,rfl⟩ := (branches v).surjective σ
    rw [Equiv.symm_apply_apply]
    exact core_left v τ x F
  right σ := by
    obtain ⟨τ,rfl⟩ := (branches v).surjective σ
    rw [Equiv.symm_apply_apply,← map_mul,Flag.slope,mul_div_cancel₀ _ hp]
    exact core_right v τ x F

def shiftAt (A : ↥M.pieces) (i : M.Hits A) := i.val.1.val

def pullBranch (A : ↥M.pieces) : M.Bundle A ≃ M.Hits A × Branch v.resPrime K :=
  Equiv.prodCongr (Equiv.refl _) (branches v)

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
The primary input over branch coordinates is precisely the Witt column of the common row.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Atlas Jets Jets.Prism Jets.Frame Matrix
variable {v : FinPlace K} {x : Fin 2 → 𝓞 K} {F : Spectral.Flag}
    {α : Type} [Fintype α] {f : α → Band} {M : Mosaic v.resPrime f} {A : ↥M.pieces}
variable [IsGalois ℚ K]
open OrderTriple.Column Jets.Fontaine
variable {C : Fontaine v.resPrime} {R : C.A} {t : M.Hits A → ℕ} {d g r : ℝ}
    (hp : F.pivot (position x) ≠ 0)

def carried (A : ↥M.pieces) (C : Fontaine v.resPrime) (x : Fin 2 → 𝓞 K)
    (F : Spectral.Flag) (R : C.A) (k : M.Hits A × Branch v.resPrime K) :=
  coreInput (C.prism K) x (Prod.snd ∘ (pullBranch A).symm) F (C.incl K R) k

lemma as_input (A : ↥M.pieces) (C : Fontaine v.resPrime) (R : C.A) :
    (poleRow v hp).Input C R (carried A C x F R) := by
  constructor
  · intro i σ
    simp only [carried,coreInput,stretch,Matrix.mul_diagonal]
    rfl
  intro i σ
  simp only [carried,coreInput,stretch,Matrix.mul_diagonal]
  change _ * (1 : (C.prism K).R) = _
  rw [mul_one]
  rfl

lemma primary_route
    (h : Plays C (emb v 1 (F.slope (position x))) R (shiftAt A) t d) :
    (C.prism K).Route (M.slot A)
      (primary (P:=C.prism K) (coreInput (C.prism K) x Prod.snd F (C.incl K R))).mulVecLin.range
      (Prism.across (Gal(K/ℚ)) t) 0
      (Fintype.card (Branch v.resPrime K)*d + (poleRow v hp).addition C (shiftAt A) t) := by
  let b := Fintype.equivFin (Branch v.resPrime K)
  let _ := LinearOrder.lift' b b.injective
  have h' := Plays.route (L:=poleRow v hp) h (as_input hp A C R).sub
  refine h'.change (pullBranch A) ?_
  rintro _ ⟨y,rfl⟩
  exact ⟨y,rfl⟩

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Converting a valuation at an arbitrary starting shift into the common discounted Teichmüller weight.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Atlas Jets Jets.Prism Jets.Frame Matrix
variable {v : FinPlace K} {x : Fin 2 → 𝓞 K} {F : Spectral.Flag}
    {α : Type} [Fintype α] {f : α → Band} {M : Mosaic v.resPrime f} {A : ↥M.pieces}
variable [IsGalois ℚ K]
open OrderTriple.Column Jets.Fontaine

variable (C : Fontaine v.resPrime) {R : C.A} {m : ℕ} {r : ℝ}
lemma at_weight (hR : R ∈ C.T) (hr : VExact v.resPrime (C.atShift m R) r) :
    Pure (C.prism K) (C.incl K R) ∧
      ∀ i, (C.prism K).w i (C.incl K R) = r * threshold v.resPrime m := by
  let V := C.prism K
  let i : Slot v.resPrime K := (m,emb v 1)
  let y : V.R := C.incl K R
  have he : V.ev i y = C.atShift m R := C.ev_incl m _ _
  have ht : V.isTeich y := ⟨R,hR,rfl⟩
  have hz : y ≠ 0 := fun h => hr.ne (by rw [← he,h,map_zero])
  refine ⟨⟨ht,V.teich_ne ht hz⟩,fun j => ?_⟩
  change V.w j y = _
  rw [V.teich_w ht j i,Prism.w,he,hr,Real.log_rpow (by exact_mod_cast v.resPrime.property.pos)]
  unfold threshold; dsimp [i]
  ring

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Separating the fixed branch correction from the variable primary income.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Atlas Jets Jets.Prism Jets.Frame Matrix
variable {v : FinPlace K} {x : Fin 2 → 𝓞 K} {F : Spectral.Flag}
    {α : Type} [Fintype α] {f : α → Band} {M : Mosaic v.resPrime f} {A : ↥M.pieces}
variable [IsGalois ℚ K]
open OrderTriple.Column Jets.Fontaine
variable {C : Fontaine v.resPrime} {R : C.A} {t : M.Hits A → ℕ} {d g r : ℝ}
    (hp : F.pivot (position x) ≠ 0)

def deltaBase (A : ↥M.pieces) (C : Fontaine v.resPrime) (hp : F.pivot (position x) ≠ 0)
    (t : M.Hits A → ℕ) :=
  (poleRow v hp).addition C (shiftAt A) t -
    (C.prism K).quadratic (M.slot A) (Prism.count (Prism.across (Gal(K/ℚ)) t)) / 2

def degreeR (v : FinPlace K) : ℝ := Fintype.card (Branch v.resPrime K)
omit [IsGalois ℚ K] in
lemma degreeR_pos (v : FinPlace K) : 0 < degreeR v := by
  let _ : Nonempty (Branch v.resPrime K) := ⟨emb v 1⟩
  unfold degreeR
  positivity

lemma across_mass (t : M.Hits A → ℕ) :
    ∑ i : M.Bundle A, (Prism.across (Gal(K/ℚ)) t i:ℝ) =
      degreeR v * ∑ i, (t i:ℝ) := by
  simp only [Fintype.sum_prod_type,Prism.across,sum_const,card_univ,nsmul_eq_mul,
    degreeR,Fintype.card_congr (branches v),mul_sum]

lemma play_quote (hR : Pure (C.prism K) (C.incl K R))
    (hr : ∀ i, (C.prism K).w i (C.incl K R) = r)
    (h : Plays C (emb v 1 (F.slope (position x))) R (shiftAt A) t
      (g + (∑ i,(t i:ℝ))*r/2)) :
    Quote (C.prism K) M A x F (Prism.across (Gal(K/ℚ)) t)
      (degreeR v*g + deltaBase A C hp t) r := by
  refine ⟨C.incl K R,hR,hr,?_⟩
  have he := primary_route hp h
  rw [gross,across_mass,deltaBase,degreeR]
  apply he.lower
  exact le_of_eq (by ring)

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
The input at an anchor and its flag cost have the same discount as the lifted interval.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Atlas Jets Jets.Prism Jets.Frame Matrix
variable {v : FinPlace K} {x : Fin 2 → 𝓞 K} {F : Spectral.Flag}
    {α : Type} [Fintype α] {f : α → Band} {M : Mosaic v.resPrime f} {A : ↥M.pieces}
variable [IsGalois ℚ K]
open OrderTriple.Column Jets.Fontaine
variable {C : Fontaine v.resPrime} {R : C.A} {t : M.Hits A → ℕ} {d g r : ℝ}
    (hp : F.pivot (position x) ≠ 0)
variable {w : ℝ} {l : ℕ} {D E : Band} {b : ℝ → ℝ} {a : Cadence}

omit [IsGalois ℚ K] in
lemma marker_discount (v : FinPlace K) (l : ℕ) (D : Band) :
    D.width * threshold v.resPrime l = (Atlas.lift v.resPrime l D).width * lp v := by
  rw [Atlas.lift,Band.width_scale,Atlas.factor,lp,threshold]; ring

omit [IsGalois ℚ K] in
lemma lifted_point (h : r ∈ Set.Icc (log (Atlas.lift v.resPrime l D).lo)
    (log (Atlas.lift v.resPrime l D).hi)) (hw : 0 ≤ w) (he : F.w = w*lp v) :
    w*exp r*threshold v.resPrime l ∈ Set.Icc (D.lo*F.w) (D.hi*F.w) := by
  let B := Atlas.lift v.resPrime l D
  have h₁ : B.lo ≤ exp r := (log_le_iff_le_exp B.pos).mp h.1
  have h₂ : exp r ≤ B.hi := (le_log_iff_exp_le (B.pos.trans B.lt)).mp h.2
  have hv := mul_nonneg hw (threshold_pos v.resPrime l).le
  have ha := mul_le_mul_of_nonneg_left h₁ hv
  have hb := mul_le_mul_of_nonneg_left h₂ hv
  rw [he]
  have hh : threshold v.resPrime l * Atlas.factor v.resPrime l = lp v :=
    div_mul_cancel₀ _ (positive _ _).ne'
  change w * _ * (Atlas.factor _ _ * D.lo) ≤ _ at ha
  change _ ≤ w * _ * (Atlas.factor _ _ * D.hi) at hb
  constructor
  · linarith only [ha,congrArg (fun x => D.lo * (w*x)) hh]
  · linarith only [hb,congrArg (fun x => D.hi * (w*x)) hh]

omit [IsGalois ℚ K] in
lemma marker_value (D : Band) (l : ℕ) (ε : ℝ) (b g c : ℝ)
    (h : b - ε/(degreeR v*lp v) ≤ (Atlas.lift v.resPrime l D).width*g) :
    degreeR v*lp v*b + D.width*c - ε ≤ D.width*(degreeR v*(g*threshold v.resPrime l)+c) := by
  have hp := mul_pos (degreeR_pos v) (lp_pos v)
  have he := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_sub,mul_div_cancel₀ _ hp.ne'] at he
  linarith only [he,congrArg (fun x => degreeR v*g*x) (marker_discount v l D)]

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
The full continuous payoff on one piece, with its branch correction and no discretization error.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Atlas Jets Jets.Prism Jets.Frame Matrix
variable {v : FinPlace K} {x : Fin 2 → 𝓞 K} {F : Spectral.Flag}
    {α : Type} [Fintype α] {f : α → Band} {M : Mosaic v.resPrime f} {A : ↥M.pieces}
variable [IsGalois ℚ K]
open OrderTriple.Column Jets.Fontaine
variable {C : Fontaine v.resPrime} {R : C.A} {t : M.Hits A → ℕ} {d g r : ℝ}
    (hp : F.pivot (position x) ≠ 0)
variable {w : ℝ} {l : ℕ} {D E : Band} {b : ℝ → ℝ} {a : Cadence}

def proceeds (C : Fontaine v.resPrime) (hp : F.pivot (position x) ≠ 0)
    (t : M.Hits A → ℕ) (l : ℕ) (b : ℝ → ℝ) (D : Band) :=
  degreeR v * lp v * cash (Atlas.lift v.resPrime l D) b + D.width * deltaBase A C hp t

lemma marker_yield (ht : Trace (shiftAt A) l a t) (hw : 0 ≤ w) (he : F.w = w*lp v)
    (hA : Atlas.lift v.resPrime l A ≤ E)
    (h : Segment (a.test (rebase C l) (emb v 1 (F.slope (position x)))) w E.lo E.hi b) :
    RegularIncome (C.prism K) M A x F (Prism.across (Gal(K/ℚ)) t) A (proceeds C hp t l b) := by
  constructor
  · intro D hd ε hε
    have h₀ := div_pos hε (mul_pos (degreeR_pos v) (lp_pos v))
    obtain ⟨z,hz,y,hy,hy',hg⟩ := realize_mark C hw h.1 h₀ (Atlas.lift v.resPrime l D)
    have hs : Atlas.lift v.resPrime l D ≤ E := by
      intro r hr
      exact hA (mem_lift.mpr (hd (mem_lift.mp hr)))
    have hu := Band.le_iff.mp hs
    have hz' : z ∈ Set.Icc (log E.lo) (log E.hi) :=
      ⟨(log_le_log E.pos hu.1).trans hz.1,hz.2.trans
        (log_le_log (lt_trans (Band.pos _) (Band.lt _)) hu.2)⟩
    obtain ⟨R,hR,hv,hp'⟩ := ht.play (h.2 _ hz') hy hy'
    obtain ⟨hpure,hr⟩ := at_weight (K:=K) C hR hv
    exact ⟨_,_,play_quote hp hpure hr hp',lifted_point hz hw he,marker_value D l ε _ _ _ hg⟩
  intro B _ D D' hs
  have hm : Halves (Atlas.lift v.resPrime l B) (Atlas.lift v.resPrime l D)
      (Atlas.lift v.resPrime l D') := by
    constructor
    · simp [Atlas.lift,hs.left]
    · simp [Atlas.lift,hs.right]
    · simp [Atlas.lift,hs.mid]
  unfold proceeds
  rw [cash_add h.1 hm,hs.width]; ring

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Matching each upper endpoint to its successor, including the two outer endpoints.
-/
noncomputable section
namespace OrderTriple.Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets.Frame OrderTriple.Sweep OrderTriple.Scale
open Real Finset Filter NumberField
open scoped BigOperators Classical Matrix
variable {ι κ α β : Type} [Fintype ι] [Fintype α] [Fintype β]
    {K : Type} [Field K] [NumberField K] {v : FinPlace K} {P : Prism v.resPrime K}
    {f : ι → Band} {a : ι → Gal(K/ℚ) → α → ℕ}
    {e : α → β} {F : Matrix β β (𝓞 K)} {r : β → ℝ}
    {m N l : ℕ} {D E B : Band} {d t c U z y : ℝ}
    {Z : ScaledModel v c} {I : Sector} {b : Budget v.resPrime}
    {T : Frame Z.series P b} {M : Mosaic v.resPrime f} {A : ↥M.pieces}
    {W : World Z.series} {x : W.Val (fun _ => β → 𝓞 K)} {u : 𝓞 K}
variable (M' : Mosaic v.resPrime f)
omit [Fintype ι]

namespace Mosaic
def topAt : Option ↥M'.pieces → ℝ
  | none => M'.base.lo
  | some A => A.val.hi
def bottomAt : Option ↥M'.pieces → ℝ
  | none => M'.base.hi
  | some A => A.val.lo

lemma inner' (A : ↥M'.pieces) : M'.base.lo ≤ A.val.lo ∧ A.val.hi ≤ M'.base.hi :=
  Band.le_iff.mp (M'.inner _ A.property)

lemma upper_injective : Function.Injective M'.topAt := by
  rintro (_|A) (_|B)
  · exact fun _ => rfl
  · exact fun h => ((M'.inner' B).1.trans_lt B.val.lt).ne h |>.elim
  · exact fun h => ((M'.inner' A).1.trans_lt A.val.lt).ne' h |>.elim
  intro he
  change A.val.hi = B.val.hi at he
  have hu : max A.val.lo B.val.lo < A.val.hi :=
    max_lt A.val.lt (he.symm ▸ B.val.lt)
  exact congrArg some (Subtype.ext (M'.apart _ _ A.property B.property _
    ⟨le_max_left _ _,hu⟩ ⟨le_max_right _ _,hu.trans_eq he⟩))

lemma after (i : Option ↥M'.pieces) : ∃ j, M'.topAt i = M'.bottomAt j := by
  cases i with
  | none =>
    obtain ⟨E,hE,he⟩ := M'.cover _ M'.base.lo_mem
    exact ⟨some ⟨E,hE⟩,le_antisymm (M'.inner' ⟨E,hE⟩).1 he.1⟩
  | some A =>
    rcases (M'.inner' A).2.eq_or_lt with h|h
    · exact ⟨none,h⟩
    obtain ⟨E,hE,he⟩ := M'.cover A.val.hi ⟨(M'.inner' A).1.trans A.val.lt.le,h⟩
    refine ⟨some ⟨E,hE⟩,le_antisymm (le_of_not_gt fun e => ?_) he.1⟩
    have hu := max_lt A.val.lt e
    have he' := M'.apart _ _ A.property hE (max A.val.lo E.lo)
      ⟨le_max_left _ _,hu⟩ ⟨le_max_right _ _,hu.trans he.2⟩
    exact he.2.ne (congrArg Band.hi he')
end Mosaic

end OrderTriple.Atlas
end

/-
SPDX-License-Identifier: Apache-2.0
Telescoping any endpoint potential over the orbit subdivision.
-/
noncomputable section
namespace OrderTriple.Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets.Frame OrderTriple.Sweep OrderTriple.Scale
open Real Finset Filter NumberField
open scoped BigOperators Classical Matrix
variable {ι κ α β : Type} [Fintype ι] [Fintype α] [Fintype β]
    {K : Type} [Field K] [NumberField K] {v : FinPlace K} {P : Prism v.resPrime K}
    {f : ι → Band} {a : ι → Gal(K/ℚ) → α → ℕ}
    {e : α → β} {F : Matrix β β (𝓞 K)} {r : β → ℝ}
    {m N l : ℕ} {D E B : Band} {d t c U z y : ℝ}
    {Z : ScaledModel v c} {I : Sector} {b : Budget v.resPrime}
    {T : Frame Z.series P b} {M : Mosaic v.resPrime f} {A : ↥M.pieces}
    {W : World Z.series} {x : W.Val (fun _ => β → 𝓞 K)} {u : 𝓞 K}
namespace Mosaic
variable (M' : Mosaic v.resPrime f)
omit [Fintype ι] in
lemma telescope (h : ℝ → ℝ) :
    ∑ A : ↥M'.pieces, (h A.val.hi - h A.val.lo) = h M'.base.hi - h M'.base.lo := by
  choose a ha using M'.after
  have hi : Function.Injective a := by
    intro i j e
    exact M'.upper_injective (by rw [ha,e,← ha])
  let b := Equiv.ofBijective a ((Fintype.bijective_iff_injective_and_card a).mpr ⟨hi,rfl⟩)
  have he : ∑ i, h (M'.topAt i) = ∑ i, h (M'.bottomAt i) :=
    Fintype.sum_equiv b _ _ fun i => congrArg h (ha i)
  rw [Fintype.sum_option,Fintype.sum_option] at he
  simp only [topAt,bottomAt] at he
  rw [sum_sub_distrib]
  linarith
end Mosaic

def Anchored (M : Mosaic v.resPrime f) (l : ℕ) (S : Finset ℝ) :=
  factor v.resPrime l * M.base.lo = 1 ∧
    ∀ A : ↥M.pieces, clear S (Atlas.lift v.resPrime l A)

omit [Fintype ι] in
lemma Anchored.hi {S : Finset ℝ} (h : Anchored M l S) :
    factor v.resPrime l * M.base.hi = v.resPrime.val := by
  rw [M.period,mul_left_comm,h.1,mul_one]

omit [Fintype ι] in
lemma Anchored.total {S : Finset ℝ} (h : Anchored M l S) (φ : ℝ → ℝ) :
    ∑ A : ↥M.pieces, (φ (Atlas.lift v.resPrime l A).hi -
      φ (Atlas.lift v.resPrime l A).lo) = φ v.resPrime.val - φ 1 := by
  have e := M.telescope fun x => φ (factor v.resPrime l*x)
  rw [h.1,h.hi] at e
  exact e

end OrderTriple.Atlas
end

/-
SPDX-License-Identifier: Apache-2.0
Aligning the active profile at frequency one and refining by all its breakpoints.
-/
noncomputable section
namespace OrderTriple.Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets.Frame OrderTriple.Sweep OrderTriple.Scale
open Real Finset Filter NumberField
open scoped BigOperators Classical Matrix
variable {ι κ α β : Type} [Fintype ι] [Fintype α] [Fintype β]
    {K : Type} [Field K] [NumberField K] {v : FinPlace K} {P : Prism v.resPrime K}
    {f : ι → Band} {a : ι → Gal(K/ℚ) → α → ℕ}
    {e : α → β} {F : Matrix β β (𝓞 K)} {r : β → ℝ}
    {m N l : ℕ} {D E B : Band} {d t c U z y : ℝ}
    {Z : ScaledModel v c} {I : Sector} {b : Budget v.resPrime}
    {T : Frame Z.series P b} {M : Mosaic v.resPrime f} {A : ↥M.pieces}
    {W : World Z.series} {x : W.Val (fun _ => β → 𝓞 K)} {u : 𝓞 K}
theorem anchored (v : FinPlace K) (f : α → Band) (R : Finset ℝ)
    (hd : ∀ i j, i ≠ j → ∀ r ∈ f i, r ∉ f j) :
    ∃ l, ∃ M : Mosaic v.resPrime f, Anchored M l R := by
  let p := v.resPrime
  have ht : Tendsto (factor p) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (prime_gt p)
  have hh : ∀ᶠ m in atTop, ∀ i, 1 / factor p m ≤ (f i).lo := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [ht.eventually (eventually_ge_atTop (1/(f i).lo))] with m hm
    rw [div_le_iff₀ (positive _ _),mul_comm]
    exact (div_le_iff₀ (f i).pos).mp hm
  obtain ⟨l,hs⟩ := hh.exists
  let t := 1 / factor p l
  have h := div_pos zero_lt_one (positive p l)
  let B : Band := ⟨t,p.val*t,h,lt_mul_of_one_lt_left h (prime_gt p)⟩
  obtain ⟨n,hn,he⟩ := enough_shifts p B f
  let S₀ := insert B.lo (insert B.hi ((univ : Finset (Fin n × α)).biUnion fun x =>
    {(fold p x.1 (f x.2)).lo,(fold p x.1 (f x.2)).hi}))
  have hl (m : Fin n) (i : α) : (fold p m (f i)).lo ∈ S₀ ∧ (fold p m (f i)).hi ∈ S₀ := by
    constructor <;> exact mem_insert_of_mem (mem_insert_of_mem
      (mem_biUnion.mpr ⟨(m,i),mem_univ _,by simp⟩))
  let S := S₀ ∪ R.image (fun x => x / factor p l)
  let M : Mosaic p f := ⟨n,hn,B,rfl,hs,he,hd,partition S B,
    fun _ h => (mem_partition.mp h).1, fun _ _ h h' _ => partition_apart h h',
    fun _ => partition_cover (by simp [S,S₀]) (by simp [S,S₀]),fun E h m i r hr hf =>
      lift_le.mpr (refine_band (mem_partition.mp h).2.2.2
        (mem_union_left _ (hl m i).1) (mem_union_left _ (hl m i).2)
        (mem_lift.mp hr) (mem_fold.mpr (by rwa [mul_div_cancel₀ _ (positive _ _).ne'])))⟩
  refine ⟨l,M,mul_one_div_cancel (positive p l).ne',?_⟩
  intro A x hx hA
  have he : clear S A.val := (mem_partition.mp A.property).2.2.2
  exact (le_div_iff₀' (positive p l)).mp (he (x / factor p l)
    (mem_union_right _ (mem_image_of_mem _ hx)) ((lt_div_iff₀' (positive p l)).mpr hA))

end OrderTriple.Atlas
end

/-
SPDX-License-Identifier: Apache-2.0
Folding isolated D tests into the small-prime orbit with the same total integral.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}
open Atlas
variable {k : Cover} {a : Cadence} {u v y z : ℝ} {D : Band}
variable {f h : ℝ → ℝ} {b c : ℝ} {τ : ℝ → ℝ → Prop}

def isoD2 (hp : p.val = 2) (hf : Segment (Two C s) w 1 2 f)
    (hh : Segment (One C s) w 2 5 h) (hg : g ≤ amount 1 2 f + amount 2 5 h) :
    Plan C s .D w 1 p.val g := by
  have hw : Segment (Two C s) w (5/4) 2 f :=
    hf.inside zero_lt_one (by norm_num) le_rfl (by norm_num)
  refine planD2 hp (extra_fold hp hf hh) (triple_fold hw hh
    (by norm_num) (by norm_num) (by norm_num [hp]) (by norm_num [hp])) (hg.trans_eq ?_)
  have hp' : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  rw [amount_add (f:=fun r => f r + moved p.val h r) (hf.1.add (moved_cont p.val hh.1)) (moved_cont _ hh.1),
    amount_add hf.1 (moved_cont _ hh.1),amount_add hf.1 (moved_cont _ hh.1),
    amount_move hp' zero_lt_one (by norm_num),
    amount_move (pow_pos hp' 2) zero_lt_one (by norm_num),
    amount_move hp' (by norm_num) (by norm_num)]
  norm_num [hp]
  linear_combination
    -amount_sum (u:=1) (y:=5/4) (v:=2) hf.1 -
    amount_sum (u:=2) (y:=5/2) (v:=4) hh.1 - amount_sum (u:=2) (y:=4) (v:=5) hh.1

def isoD3 (hp : p.val = 3) (hf : Segment (Two C s) w 1 2 f)
    (hh : Segment (One C s) w 2 5 h) (hg : g ≤ amount 1 2 f + amount 2 5 h) :
    Plan C s .D w 1 p.val g := by
  have hw : Segment (Two C s) w 1 (5/3) f :=
    hf.inside zero_lt_one le_rfl (by norm_num) (by norm_num)
  refine planD3 hp (triple_fold hw hh zero_lt_one (by norm_num)
    (by norm_num [hp]) (by norm_num [hp]))
    (hf.inside zero_lt_one (by norm_num) le_rfl (by norm_num))
    (hh.inside (by norm_num) le_rfl (by norm_num) (by norm_num)) (hg.trans_eq ?_)
  have hp' : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  rw [amount_add hf.1 (moved_cont _ hh.1),amount_move hp' zero_lt_one (by norm_num)]
  norm_num [hp]
  linear_combination -amount_sum (u:=1) (y:=5/3) (v:=2) hf.1 -
    amount_sum (u:=2) (y:=3) (v:=5) hh.1

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
Folding the two X tests into the small-prime orbit with the same total integral.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}
open Atlas
variable {k : Cover} {a : Cadence} {u v y z : ℝ} {D : Band}
variable {f h : ℝ → ℝ} {b c : ℝ} {τ : ℝ → ℝ → Prop}

def isoX2 (hp : p.val = 2) (hf : Segment (Two C s) w 1 4 f) (hg : g ≤ amount 1 4 f) :
    Plan C s .X w 1 p.val g := by
  rw [hp,Nat.cast_ofNat]
  have hw : Segment (Two C s) w 1 2 f := hf.inside zero_lt_one le_rfl (by norm_num) (by norm_num)
  refine (Plan.single zero_lt_one (lookX2a hp) (pair_fold hw hf zero_lt_one (by norm_num)
    (by norm_num [hp]) (by norm_num [hp]))).restrict (hg.trans_eq ?_)
  have hp' : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  rw [amount_add hf.1 (moved_cont _ hf.1),amount_move hp' zero_lt_one (by norm_num)]
  norm_num [hp]
  exact (amount_sum hf.1).symm

def isoX3 (hp : p.val = 3) (hf : Segment (Two C s) w 1 4 f) (hg : g ≤ amount 1 4 f) :
    Plan C s .X w 1 p.val g := by
  rw [hp,Nat.cast_ofNat]
  have hw : Segment (Two C s) w 1 (4/3) f :=
    hf.inside zero_lt_one le_rfl (by norm_num) (by norm_num)
  refine ((Plan.single zero_lt_one (lookX3a hp) (pair_fold hw hf zero_lt_one (by norm_num)
    (by norm_num [hp]) (by norm_num [hp]))).join
      (Plan.single (by norm_num) (lookX3b hp)
        (hf.inside zero_lt_one (by norm_num) (by norm_num) (by norm_num)))
      (by norm_num) (by norm_num)).restrict (hg.trans_eq ?_)
  have hp' : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  rw [amount_add hf.1 (moved_cont _ hf.1),amount_move hp' zero_lt_one (by norm_num)]
  norm_num [hp]
  linear_combination -amount_sum (u:=1) (y:=4/3) (v:=3) hf.1 -
    amount_sum (u:=1) (y:=3) (v:=4) hf.1

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
Every accepted pivot payoff gives an orbit plan, including unrestricted tests at small primes.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}
open Atlas
variable {k : Cover} {a : Cadence} {u v y z : ℝ} {D : Band}

lemma prime_cases (p : Nat.Primes) : p.val = 2 ∨ p.val = 3 ∨ 5 ≤ p.val := by
  have hn : p.val ≠ 4 := fun h => (show ¬ Nat.Prime 4 by decide) (h ▸ p.property)
  have ht := p.property.two_le
  omega

theorem Pay.plan (h : Pay C s k w g) : Nonempty (Plan C s k w 1 p.val g) := by
  cases h with
  | @isoD w g f h hf hh hg =>
    rcases prime_cases p with hp|hp|hp
    · exact ⟨isoD2 hp hf hh hg⟩
    · exact ⟨isoD3 hp hf hh hg⟩
    exact ⟨planD5 hp hf hh hg⟩
  | isoX hf hg =>
    rcases prime_cases p with hp|hp|hp
    · exact ⟨isoX2 hp hf hg⟩
    · exact ⟨isoX3 hp hf hg⟩
    exact ⟨planX5 hp hf hg⟩
  | d2 hp hf hh hg => exact ⟨planD2 hp hf hh hg⟩
  | d3 hp hf hh hj hg => exact ⟨planD3 hp hf hh hj hg⟩
  | x2 hp hu hg => exact ⟨planX2 hp hu hg⟩
  | x3 hp hu hv hg => exact ⟨planX3 hp hu hv hg⟩

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
Testing the exact two-stage profile on the graph mesh gives the required play trace.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Atlas Jets Jets.Prism Jets.Frame Matrix
variable {v : FinPlace K} {x : Fin 2 → 𝓞 K} {F : Spectral.Flag}
    {α : Type} [Fintype α] {f : α → Band} {M : Mosaic v.resPrime f} {A : ↥M.pieces}
open OrderTriple.Column
variable {k : Cover} {a : Cadence} {q : α → ℕ} {S : Finset ℝ} {l : ℕ}

structure Depicts (f : α → Band) (q : α → ℕ) (k : Cover) : Prop where
  val : ∀ i y, y ∈ f i → multiplicity k y = q i
  cover : ∀ y, 0 < multiplicity k y → ∃ i, y ∈ f i

def patternAt (A : ↥M.pieces) (q : α → ℕ) (i : M.Hits A) := q i.val.2

lemma has_shift (A : ↥M.pieces) (h : Depicts f q k) (n)
    (hn : 0 < multiplicity k (Atlas.factor v.resPrime n*A.val.lo)) :
    ∃ i : M.Hits A, shiftAt A i = n := by
  let x := Atlas.factor v.resPrime n*A.val.lo
  obtain ⟨i,hi⟩ := h.cover x hn
  obtain ⟨j,hj⟩ := level_cover M.period ((M.starts i).trans hi.1) (hi.2.trans_le (M.stops i))
  have hu : x ∈ Atlas.lift v.resPrime n A :=
    (Band.mul_mem_scale ..).mpr A.val.lo_mem
  have he := level_unique M.period hj
    (show x ∈ Atlas.lift v.resPrime n M.base from
      mem_lift.mpr (M.inner _ A.property (mem_lift.mp hu)))
  refine ⟨⟨(j,i),Finset.mem_filter.mpr ⟨mem_univ _,?_⟩⟩,he⟩
  exact M.stable _ A.property j i x (by rw [he]; exact hu) hi

lemma matches_pattern (h : Depicts f q k)
    (hp : Looks v.resPrime k a (Atlas.lift v.resPrime l A).lo)
    (hb : (Atlas.lift v.resPrime l A).lo < v.resPrime.val) :
    Trace (shiftAt A) l a (patternAt A q) := by
  have he := Looks.correct (y:=A.val.lo) (l:=l) hp A.val.pos hb
  have hq : patternAt A q = a.pattern l ∘ shiftAt A := by
    funext i
    have hh := M.lies i ((Atlas.lift v.resPrime i.val.1 A).lo_mem)
    exact (h.val _ _ hh).symm.trans (he _)
  rw [hq]
  apply trace_of_positions _ _ (fun _ _ h => M.distinct A (Fin.ext h))
  intro n hn
  exact has_shift A h _ (by rw [he,Cadence.after_start]; exact hn)

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
A single portfolio over all base cells supplying at least the accepted payoff.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Atlas Jets Jets.Prism Jets.Frame Matrix
variable {v : FinPlace K} {x : Fin 2 → 𝓞 K} {F : Spectral.Flag}
    {α : Type} [Fintype α] {f : α → Band} {M : Mosaic v.resPrime f} {A : ↥M.pieces}
open OrderTriple.Column
variable {k : Cover} {a : Cadence} {q : α → ℕ} {S : Finset ℝ} {l : ℕ}
variable [IsGalois ℚ K] {C : Fontaine v.resPrime} {w g : ℝ}
    (hp : F.pivot (position x) ≠ 0)

def intake (C : Fontaine v.resPrime) (M : Mosaic v.resPrime f) (q : α → ℕ)
    (hp : F.pivot (position x) ≠ 0) (g : ℝ) :=
  degreeR v*lp v*g + ∑ A, A.val.width*deltaBase (M:=M) A C hp (patternAt A q)

structure Portfolio (C : Fontaine v.resPrime) (M : Mosaic v.resPrime f)
    (q : α → ℕ) (hp : F.pivot (position x) ≠ 0) (g : ℝ) where
  G : ↥M.pieces → Band → ℝ
  cell : ∀ A, RegularIncome (C.prism K) M A x F
    (Prism.across (Gal(K/ℚ)) (patternAt A q)) A (G A)
  total : intake C M q hp g ≤ ∑ A, G A A

lemma portfolio (hs : Depicts f q k) (hc : Coherent C) (hw : 0 ≤ w) (hf : F.w = w * lp v)
    (h : Pay C (emb v 1 (F.slope (position x))) k w g)
    (hd : ∀ i j, i ≠ j → ∀ r ∈ f i, r ∉ f j) :
    ∃ M : Mosaic v.resPrime f, Nonempty (Portfolio C M q hp g) := by
  obtain ⟨P⟩ := h.plan
  obtain ⟨m,M,hm⟩ := anchored v f P.cuts hd
  let D (A : ↥M.pieces) := Atlas.lift v.resPrime m A
  have hl (A) : 1 ≤ (D A).lo :=
    hm.1.ge.trans (mul_le_mul_of_nonneg_left (M.inner' A).1 (Atlas.positive _ _).le)
  have hu (A) : (D A).hi ≤ v.resPrime.val :=
    (mul_le_mul_of_nonneg_left (M.inner' A).2 (Atlas.positive _ _).le).trans hm.hi.le
  choose a b ha hb he using fun A => P.offer (D A) (hl A) (hu A) (hm.2 A)
  refine ⟨M,⟨fun A => proceeds C hp (patternAt A q) m (b A),?_,?_⟩⟩
  · intro A
    have ht := matches_pattern (A:=A) (l:=m) hs (ha A) ((D A).lt.trans_le (hu A))
    apply marker_yield hp ht hw hf (E:=D A) le_rfl
    rw [hc]
    exact hb A
  unfold intake proceeds
  rw [sum_add_distrib,← mul_sum]
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (mul_pos (degreeR_pos v) (lp_pos v)).le
  exact P.value.trans_eq ((hm.total P.meter).symm.trans
    (sum_congr rfl fun A _ => (he A).symm))

end OrderTriple.Graph
end
