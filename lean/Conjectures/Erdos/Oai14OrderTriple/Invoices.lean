import Conjectures.Erdos.Oai14OrderTriple.Deductions
import Conjectures.Erdos.Oai14OrderTriple.Edges
import Conjectures.Erdos.Oai14OrderTriple.Scales

/-
SPDX-License-Identifier: Apache-2.0
Reciprocal-frequency patches for a single leaf, with its actual scale factor.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H U ε : ℝ}
    {g : Rate} {n : ℕ}
abbrev Row (K α : Type) [Field K] [NumberField K] := Gal(K/ℚ) → Finset α

variable (G : Mesh α) (z : ℝ) (Y : Row K α)
abbrev Mark := Σ σ, ↥(Y σ)
def tile (j : α) := (G.part (z+G.first j) j).band

lemma tile_le {i j : α} (h : i < j) : (tile G z i).hi ≤ (tile G z j).lo := by
  have hp : G.first i + G.step i ≤ G.first j :=
    prefix_order (fun t => (G.pos t).le) (mem_univ i) h
  change exp (z + G.first i + G.step i) ≤ exp (z + G.first j)
  exact exp_le_exp.mpr (by linarith)

def patch (hc : 0 < c) : Patch K (Mark Y) where
  label i := i.1
  p i := 1 / (tile G z i.2.val).lo / c
  q i := 1 / (tile G z i.2.val).hi / c
  pos i := div_pos (div_pos one_pos (tile G z i.2.val).hi_pos) hc
  lt i := div_lt_div_of_pos_right (one_div_lt_one_div_of_lt (tile G z i.2.val).pos
    (tile G z i.2.val).lt) hc
  sep := by
    rintro ⟨σ,i⟩ ⟨ρ,j⟩ (e : σ = ρ) hn
    subst ρ
    have he : i.val ≠ j.val := fun h => hn (congrArg (Sigma.mk σ) (Subtype.ext h))
    rcases he.lt_or_gt with h|h
    · exact Or.inr (div_le_div_of_nonneg_right
        (one_div_le_one_div_of_le (tile G z i.val).hi_pos (tile_le G z h)) hc.le)
    · exact Or.inl (div_le_div_of_nonneg_right
        (one_div_le_one_div_of_le (tile G z j.val).hi_pos (tile_le G z h)) hc.le)

def R := ∑ σ, ∑ j ∈ Y σ, (tile G z j).width

lemma patch_mass (hc : 0 < c) : (patch G z Y hc).R = R G z Y / c := by
  simp only [Patch.R,Patch.w,patch,← sub_div,← sum_div,R,Band.width,Fintype.sum_sigma]
  congr 1
  refine sum_congr rfl fun σ _ => ?_
  rw [← Finset.sum_attach (Y σ),attach_eq_univ]

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
The common dilation cancels the current anchor, retaining the leaf share and both padding factors.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H U ε : ℝ}
    {g : Rate} {n : ℕ}
variable (G : Mesh α) (z : ℝ) (Y : Row K α) (l : T.Loc)
open Scale Width
def actual (u t : ℝ) (i : Mark Y) :=
  stamp l i.1 t (G.part (u + G.first i.2.val) i.2.val)

lemma matches_grid (u : ℝ) (ht : 0 ≤ t) (i : Mark Y) :
    (actual G Y l u t i).band =
    (patch G z Y (T.share_pos l)).padded (exp_pos (u-z)) ht i := by
  apply Band.ext <;>
    simp only [actual,stamp,Arc.pad,abs_of_nonneg ht,patch,tile,Mesh.part,Arc.band,Arc.endPt,
      Patch.padded,Patch.padBand,← exp_shade,one_div,← exp_neg,← exp_sub,← exp_add] <;>
    congr 1 <;> ring

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Reading the entire current part of a printed leaf as a single finite group.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H U ε : ℝ}
    {g : Rate} {n : ℕ}
variable (G : Mesh α) (z : ℝ) (Y : Row K α) (l : T.Loc)
open Scale Width
variable {x : X → Fin n → 𝓞 K} (hx : A.Typed I x)

def marksHom (H : ℝ) : Multiset (Slot K) →+ Test K A where
  toFun M := marks hx M H
  map_zero' := marks_zero _ _
  map_add' _ _ := marks_add _ _ _ _

def surface (u t : ℝ) := ∑ σ, (G.row (Y σ) u).map (stamp l σ t)

lemma read_surface (u t H : ℝ) :
    marks hx (surface G Y l u t) H =
    ∑ i : Mark Y, ∑ j : Fin n,
      Test.win (marked hx (actual G Y l u t i) j) (actual G Y l u t i).band H := by
  change marksHom hx H (surface G Y l u t) = _
  rw [surface,map_sum,Fintype.sum_sigma]
  refine sum_congr rfl fun σ _ => ?_
  rw [← attach_eq_univ]
  unfold marksHom
  simp only [AddMonoidHom.coe_mk,ZeroHom.coe_mk,marks,Mesh.row,Multiset.map_map]
  change (∑ i ∈ Y σ, ∑ j, Test.win
    (marked hx (stamp l σ t (G.part (u+G.first i) i)) j)
    (stamp l σ t (G.part (u+G.first i) i)).band H) = _
  rw [← sum_attach (Y σ)]
  rfl

lemma echo (u t : ℝ) (j : Fin n) :
    (patch G z Y (T.share_pos l)).Echo I (fun a => x a j)
      (fun i => marked hx (actual G Y l u t i) j) :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ _ => rfl⟩

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
A uniform price for the current marks of an arbitrary leaf.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H U ε : ℝ}
    {g : Rate} {n : ℕ}
variable (G : Mesh α) (z : ℝ) (Y : Row K α) (l : T.Loc)
open Scale Width
variable [IsTotallyComplex K]
def unitRate := (patch G z Y (T.share_pos l)).rate 0
def leafFee (U ε : ℝ) := unitRate G z Y l + R G z Y / T.share l * (U + 1/2) + ε

def ValidAt (ε : ℝ) (g : Rate) : Prop :=
  ∀ {X : Type} [Fintype X] [Nonempty X] {A : Env X} {q : ℕ} [NeZero q] {I : Sector}
    {x : X → Fin q → 𝓞 K} (hx : A.Typed I x) {U : ℝ}, MinPow g 1 U →
    Limit g 2000000 U → Patch.ampVec x ≤ exp U^2 → ∀ u H : ℝ,
    let a := marks hx (surface G Y l u (2*padding g)) H
    Parcel (exp (u-z)) a (q * I.mass * leafFee G z Y l U ε)

lemma page_bound (hε : 0 < ε) :
    ∀ᶠ g : Rate in atTop, ValidAt G z Y l ε g := by
  filter_upwards [(patch G z Y (T.share_pos l)).general_price hε] with g hg
  intro X _ _ A q _ I x hx U hu hv hw u H
  have hr := (show 0 ≤ 2*padding g from mul_nonneg zero_le_two (g.r_pos _).le)
  have ht := hg (exp_pos (u-z)) hr (echo G z Y l hx u (2*padding g)) hu hv hw H
  dsimp only at ht ⊢
  rw [read_surface]
  simp only [matches_grid G z Y l u hr]
  rw [patch_mass] at ht
  exact ht

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
The price of a single old marker with only a pointwise height bound.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H U ε : ℝ}
    {g : Rate} {n : ℕ}
open Width Scale Shaping Shaping.Batch ProbeCalculus
variable {κ B C d : ℝ} [Fintype X] [Nonempty X] {x : X → Fin n → 𝓞 K}
    (hx : A.Typed I x)
lemma past_single {D : Band} (hk : 0 < κ) (hU : 0 ≤ U)
    {w : Win K A} (hd : w.d = 1) (hw : w.cut = Cut.full I)
    (hs : ∀ a (τ : K →+* ℂ), ‖τ (w.x a)‖ ≤ exp U) :
    Budget κ (Test.win w D H) (Test.win w D H)
      (I.mass * (κ/D.lo * (U + flatConst))) := by
  have hb := win_budget w D H 0 0 false hk le_rfl (by simp) (by rw [hw]; intros; rfl)
    (allowance_point hU hd hs)
  rw [sub_zero] at hb
  refine hb.mono ?_
  have hm : Fintype.card ↥w.cut.parts = 1 := by
    rw [Fintype.card_coe,Cut.parts,hw]
    simp [Cut.full,Cut.cell]
  rw [priceOne,hm,hw]
  change κ * (I.mass / D.lo * _) ≤ _
  rw [show I.mass * (κ / D.lo * (U+flatConst)) = κ * (I.mass / D.lo * (U+flatConst)) by ring]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (flat_bound (div_pos D.pos D.hi_pos)
      ((div_lt_one D.hi_pos).mpr D.lt) hU) (div_pos I.mass_pos D.pos).le) hk.le

lemma past_budget (hk : 0 < κ) (hU : 0 ≤ U)
    (hs : ∀ a, Small (exp U) (x a)) {M : Multiset (Slot K)}
    (hm : ∀ p ∈ M, κ/p.band.lo * (U+flatConst) ≤ d) :
    Budget κ (marks hx M H) (marks hx M H) (n*I.mass*(M.card*d)) := by
  induction M using Multiset.induction_on with
  | empty => simpa using (Budget.zero (κ:=κ) (A:=A) (K:=K))
  | cons p M ih =>
    have h := ih (fun y hy => hm y (Multiset.mem_cons_of_mem hy))
    have hu (j : Fin n) : Budget κ (Test.win (marked hx p j) p.band H)
        (Test.win (marked hx p j) p.band H) (I.mass*d) := by
      refine (past_single hk hU (w:=marked hx p j) (I:=I) rfl rfl ?_).mono
        (mul_le_mul_of_nonneg_left (hm p (Multiset.mem_cons_self ..)) I.mass_pos.le)
      exact fun a τ => hs a j (τ.comp (p.σ⁻¹).toRingHom)
    have he := Budget.sum _ _ _ hu
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
    simp only [marks,Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,Nat.cast_one]
    exact (he.add h).mono (le_of_eq (by ring))

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Remote bands may be combined at a negligible total cost, even for large alphabets.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H U ε : ℝ}
    {g : Rate} {n : ℕ}
open Width Scale Shaping Shaping.Batch ProbeCalculus
variable {κ B C d : ℝ} [Fintype X] [Nonempty X] {x : X → Fin n → 𝓞 K}
    (hx : A.Typed I x)
def Far (g : Rate) (κ : ℝ) (M : Multiset (Slot K)) :=
  ∀ p ∈ M, κ / p.band.lo ≤ exp (-(g.r 1))

def Remote (g : Rate) : Prop :=
  Limit g 1 flatConst ∧ Limit g (-5000000) (exp (-g.r 1))

lemma remote : ∀ᶠ g in atTop, Remote g :=
  (eventual flatConst).and (tiny_exp' _)

lemma remote_price (hs : Remote g) (hκ : 0 < κ) {M : Multiset (Slot K)}
    (hm : Far g κ M) (hc : Limit g 20000 M.card)
    (hw : ∀ a, Small (exp (g.r 2000000)) (x a)) :
    Budget κ (marks hx M H) (marks hx M H) (n*I.mass*g.r (-1000000)) := by
  have hb : ∀ p ∈ M, κ / p.band.lo * (g.r 2000000 + flatConst) ≤ g.r (-2000000) := by
    intro p hp
    have hu := add_nonneg (g.r_pos 2000000).le flat_pos.le
    refine (mul_le_mul_of_nonneg_right (hm p hp) hu).trans ?_
    exact (hs.2.mul ((power g 2000000).add hs.1)).to (reach g _)
  refine (past_budget hx hκ (g.r_pos _).le hw hb).mono ?_
  exact mul_le_mul_of_nonneg_left ((hc.mul (power g _)).to (reach g _))
    (mul_nonneg (Nat.cast_nonneg _) I.mass_pos.le)

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
The shaped input bound controls the mean over all leaf coordinates after a uniform projection.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H U ε : ℝ}
    {g : Rate} {n : ℕ}
open Width Scale Shaping Shaping.Batch ProbeCalculus
variable {κ B C d : ℝ} [Fintype X] [Nonempty X] {x : X → Fin n → 𝓞 K}
    (hx : A.Typed I x)
omit [Nonempty X] in
lemma tame_project {q : ℕ} (Y : Leaf K q) {f : X → Y.α} (hf : Uniform f)
    (hy : Tame Y 0 B ε C) :
    Patch.ampVec (Y.sig ∘ f) ≤ exp (Y.width + sphereTerm K + ε)^2 := by
  unfold Patch.ampVec
  rw [← add_zero Y.width]
  refine le_trans ?_ hy.mean
  refine le_trans ?_ (hf (fun a => Width.power B (Y.sig a))).le
  refine expect_le_expect fun a _ => expect_le_expect fun j _ =>
    expect_le_expect fun τ _ => ?_
  exact le_add_of_nonneg_of_le zero_le_one (pow_le_pow_left₀ (norm_nonneg _)
    (le_add_of_nonneg_right hy.pos) _)

variable {q : ℕ} {η : ℝ} (U : Fan η T I) (Y : T.Loc → Leaf K q)

lemma input_mean [Fintype (Labels Y)] (i : T.Loc) (hy : Tame (Y i) 0 B ε C) :
    Patch.ampVec (fun a : Labels Y => (Y i).sig (a i)) ≤
      exp ((Y i).width + sphereTerm K + ε)^2 :=
  tame_project _ (Uniform.eval (Y:=fun i => (Y i).α) i) hy

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Combining old and current prices under one uniform leaf projection.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H U ε : ℝ}
    {g : Rate} {n : ℕ}
open Width Scale Shaping Shaping.Batch ProbeCalculus
variable {κ B C d : ℝ} [Fintype X] [Nonempty X] {x : X → Fin n → 𝓞 K}
    (hx : A.Typed I x)
variable [IsTotallyComplex K] {G : Mesh α} {Y : Row K α} {l : T.Loc} [NeZero n]

def targetU (K : Type) [Field K] [NumberField K] (l : T.Loc) (W L ε : ℝ) :=
  T.share l * W + L / Module.finrank ℚ K + sphereTerm K + 2*ε

def due (G : Mesh α) (z : ℝ) (Y : Row K α) (l : T.Loc) (W L ε : ℝ) :=
  unitRate G z Y l + R G z Y / T.share l * (targetU K l W L ε + 1/2) + 2*ε

lemma combine_fee (hv : ValidAt G z Y l ε g) (hr : Remote g)
    (he : MinPow g (-1) ε) {W L : ℝ}
    (hu : MinPow g 1 (targetU K l W L ε)) (hu' : Limit g 2000000 (targetU K l W L ε))
    (hm : Patch.ampVec x ≤ exp (targetU K l W L ε)^2)
    (hw : ∀ a, Small (exp (g.r 2000000)) (x a))
    {M : Multiset (Slot K)} (ha : Far g (exp (u-z)) M)
    (hc : Limit g 20000 M.card) :
    let t := marks hx (surface G Y l u (2*padding g) + M) H
    Parcel (exp (u-z)) t (n*I.mass*due G z Y l W L ε) := by
  have hf := hv hx hu hu' hm u H
  have hp := remote_price hx (H:=H) hr (exp_pos _) ha hc hw
  dsimp only at hf ⊢
  rw [marks_add]
  refine (hf.add hp.parcel).mono ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) I.mass_pos.le)
  rw [leafFee,due]
  linarith only [(power g (-1000000)).to he]

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Simultaneous conditions on the shape constants and the finitely many current patterns.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
def row (Y : Pattern T K α) (l : T.Loc) : Row K α := fun σ => Y (l,σ)

structure Fixed (K : Type) [Field K] [NumberField K] (T : Layout) (g : Rate) (ε z : ℝ) : Prop where
  far : Remote g
  lower : MinPow g (-1) ε
  upper : Limit g 1 ε
  origin : Limit g 1 z
  sphere : Limit g 1 (sphereTerm K)
  share (i : T.Loc) : MinPow g (-1) (T.share i)

lemma fixed (K : Type) [Field K] [NumberField K] (T : Layout) (z : ℝ) (he : 0 < ε) :
    ∀ᶠ g in atTop, Fixed K T g ε z := by
  filter_upwards [remote,eventual_low he,eventual ε,eventual z,eventual (sphereTerm K),
    eventually_all.mpr fun i => eventual_low (T.share_pos i)] with g h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩

variable [IsTotallyComplex K]
structure Stage (G : Mesh α) (Y : ℕ → Pattern T K α) (n : ℕ) (g : Rate) (ε z : ℝ)
    : Prop extends Fixed K T g ε z where
  leaf (i : Fin (n+1)) (l : T.Loc) : ValidAt G z (row (Y i.val) l) l ε g

lemma stage (z : ℝ) (he : 0 < ε) :
    ∀ᶠ g in atTop, Stage G Y n g ε z := by
  filter_upwards [fixed K T z he,eventually_all.mpr fun i : Fin (n+1) => eventually_all.mpr fun l =>
    page_bound G z (row (Y i.val) l) l he] with g hg hw
  exact ⟨hg,hw⟩

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Uniform upper and lower estimates for a leaf and the number of remote markers.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
variable (hp : Placed V) (hs : Fixed K T g F.ε z)
    (hr : Record F (2*padding g) ρ (g.n 10000*(2*F.A)) (S.baseWidth (rawSteps g T o))
      (g.n 10000*levelExpense T K n ξ) M A₀) (i : T.Loc)
def priceLevel (K : Type) [Field K] [NumberField K] (T : Layout) (M : Book T K)
    (i : T.Loc) (ε w : ℝ) := targetU K i w (amount M i) ε

omit [NumberField K] in
lemma share_bound (i : T.Loc) : Limit g 0 (T.share i) :=
  (Scale.one g).of (T.share_pos i).le (pow_le_one₀ (by norm_num) (by norm_num))

include hp hr
lemma amount_bound : Limit g 10012 (amount M i) :=
  (hp.coeff.gal.mul hp.scales.span_cost).of (amount_pos ..) (hr.slim.limit i)

lemma printed_bound :
    Limit g 20000 (Multiset.card (printAt (2*padding g) M i)) := by
  have hd := (amount_bound hp hr i).div hp.coeff.step
  have he : ((printAt (2*padding g) M i).card:ℝ) = pieces M i := by
    rw [print_apply,Multiset.card_sum,pieces,Nat.cast_sum]
    simp
  rw [he]
  refine (hd.of ?_ ((le_div_iff₀ hp.coeff.step.pos).mpr (hr.slim.pieces_le i))).widen
  exact sum_nonneg fun _ _ => Nat.cast_nonneg _

include hs
lemma level_limits :
    MinPow g 1 (priceLevel K T M i F.ε (S.baseWidth (rawSteps g T o))) ∧
    Limit g 2000000 (priceLevel K T M i F.ε (S.baseWidth (rawSteps g T o))) := by
  have hv : MinPow g 0 (finrank ℚ K) :=
    (one_hi g).up (by exact_mod_cast (show 0 < finrank ℚ K from finrank_pos))
  have ha := (amount_bound hp hr i).div hv
  have h₁ := (share_bound i).mul (hp.widths.high o)
  refine ⟨?_,(((h₁.add ha).add hs.sphere).add ((large g).mul hs.upper)).widen⟩
  have hl := ((Scale.power g 1).sub hs.sphere).to ((hs.share i).mul (hp.widths.low o))
  rw [MinPow,priceLevel,targetU]
  linarith only [hl,div_nonneg (amount_pos M i) hv.pos.le,hs.lower.pos]

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Substituting the actual alphabet width and the deterministic error buffer.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
variable (hp : Placed V) (hs : Fixed K T g F.ε z)
    (hr : Record F (2*padding g) ρ (g.n 10000*(2*F.A)) (S.baseWidth (rawSteps g T o))
      (g.n 10000*levelExpense T K n ξ) M A₀) (i : T.Loc)
include hp hr
lemma leaf_small (x : (A₀.X i).α) :
    Small (exp (g.r 2000000)) ((A₀.X i).sig x) := by
  have h := Mild.small (F:=F) hr.fresh.mild i x
  have ht := hp.coeff.expense hp.small
  have ha := hp.coeff.gal.mul hp.scales.span_cost
  have hb := (hp.rich o).space
  have hu := ((share_bound (g:=g) i).mul (hp.widths.high o)).add (ha.add ht)
  have hw := hr.size i hb.small hb.near
  have hv : (A₀.X i).width + F.d ≤ g.r 2000000 := by
    refine (add_le_add_left hw _).trans ?_
    rw [hp.scales.slack]
    exact (hu.add (Scale.power g 20)).to (reach g _)
  exact fun j σ => (h j σ).trans (exp_le_exp.mpr hv)

include hs in
lemma sphere_width :
    (A₀.X i).width + sphereTerm K + F.ε ≤
      targetU K i (S.baseWidth (rawSteps g T o)) (amount M i) F.ε := by
  have hd : 1 ≤ (finrank ℚ K : ℝ) := by
    exact_mod_cast (show 0 < finrank ℚ K from finrank_pos)
  have ha := (abs_le.mp (hr.widths i)).2.trans ((hp.coeff.expense hp.small).to hs.lower)
  have hq := (le_div_iff₀ (zero_lt_one.trans_le hd)).mpr
    (show ((A₀.X i).width-T.share i*S.baseWidth (rawSteps g T o) - F.ε) * finrank ℚ K
      ≤ amount M i by nlinarith [hs.lower.pos])
  unfold targetU
  linarith

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
The old markers, including the just-added fillers, are all beyond the same boundary.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace
variable (V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000))
    (x : ℕ → Pick (g.n 100) n) (a : ℕ) (i : T.Loc)
def oldBook := V.bands x a + V.old (V.level a)
def barrier := boundary (radius g (Axis n)) (blocks T K α n (g.n 100) (V.level a)+g.n 100)
def origin := Z.anchor (lane (T:=T) (K:=K) (α:=α) (V.level a) (x a))

lemma split_print :
    printAt (2*padding g) (V.bands x (a+1)) i =
      surface G (row (Y (x a).2.val) i) i (origin V x a) (2*padding g) +
        printAt (2*padding g) (oldBook V x a) i := by
  rw [Terrace.bands,slab,oldBook,add_left_comm,map_add,Pi.add_apply]
  rfl

lemma beyond [NeZero q] (ha : a < g.n 10000) :
    Above (printAt (2*padding g) (oldBook V x a)) (exp (barrier V a)) := by
  rw [oldBook,map_add]
  apply Above.add
  · have h := V.above x 0 ha.le
    rw [(V.record x (dvd_zero _) ha.le).marks] at h
    apply h.mono
    rw [Terrace.cut,show g.n 10000-a = V.level a+1 by unfold level; omega,blocks_step]
    exact exp_le_exp.mpr (boundary_mono Z.clock.pos scaffold_le)
  · intro i y hy
    obtain ⟨σ,E,he,rfl⟩ := mem_print.mp hy
    have h := (V.stamped _ (V.level_lt ha)).puts _ _ he
    exact exp_le_exp.mpr (h.guard (V.room.shaded i)).1

lemma anchor_upper : origin V x a + g.r 40 ≤ barrier V a := by
  have he : shade Layout.tip () ≤ g.r 40 := by simpa [shade,Layout.depth] using (g.r_pos 40).le
  let j := lane (T:=T) (K:=K) (α:=α) (V.level a) (x a)
  have h := Z.high j (fun _ => 0) he
  have hh : boundary (radius g (Axis n)) (j+1) ≤ barrier V a :=
    boundary_mono Z.clock.pos (lane_range (V.level a) (x a)).2
  rw [show origin V x a = Z.point j (fun _ => 0) from rfl]
  rw [show shade Layout.tip () = 0 by simp [shade,Layout.depth]] at h
  linarith [abs_nonneg (2*padding g),g.r_pos 40]

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
The common lower frequency gives exponential decay throughout the history.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace
variable (V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000))
    (x : ℕ → Pick (g.n 100) n) (a : ℕ) (i : T.Loc)
variable [NeZero q]
lemma far (ha : a < g.n 10000) (hz : Limit g 1 z) :
    Far g (exp (origin V x a - z)) (printAt (2*padding g) (oldBook V x a) i) := by
  intro p hp
  have he := beyond V x a ha i p hp
  refine (div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _) he).trans ?_
  rw [← exp_sub]
  apply exp_le_exp.mpr
  linarith only [anchor_upper V x a,((Scale.power g 1).sub hz).to (reach g 40)]

lemma remote_count (hp : Placed V) (ha : a < g.n 10000) :
    Limit g 20000 (Multiset.card (printAt (2*padding g) (oldBook V x a) i)) := by
  have hc := printed_bound hp (V.max_record x (hp.rich 0).divides ha) i
  rw [split_print,Multiset.card_add,Nat.cast_add] at hc
  exact hc.of (Nat.cast_nonneg _) (le_add_of_nonneg_left (Nat.cast_nonneg _))

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Moving a joint price from the original leaf inputs to a packet and to a full product of panels.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
open OrderTriple.Hall
variable (C' : Crate b U H)

lemma paid_watch (hf : Parcel t (pigment U C'.X C'.M H) ε) :
    Paid t C'.panel.watch ε := by
  refine ⟨_,_,hf.pull C'.ok.attach.loc (Uniform.separate C'.ok.separate),
    C'.ok.attach.taps,?_⟩
  exact add_comm .. 

variable {J : Type} [Fintype J] (Q : J → Panel K q I)
lemma paid_orders {f : J → ℝ} (h : ∀ j, Paid t (Q j).watch (f j)) (m : ℕ) (H : ℝ) :
    Paid t (orders Q m H) (∑ j, f j) := by
  rw [orders,pool]
  refine Paid.sum _ _ fun j => ?_
  apply Paid.pull _ (pick_loc Q j) (Uniform.eval (Y:=fun j => (Q j).X) j)
  exact (h j).add_taps (lit_taps _)

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Putting the remote markers and the current bands together on each packet alphabet.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace
variable (V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000))
    (x : ℕ → Pick (g.n 100) n) (a : ℕ) (i : T.Loc)
variable [NeZero q] [IsTotallyComplex K] (hp : Placed V)
    (hs : Stage G Y n g F.ε z) (ha : a < g.n 10000)
def perLeaf (o : ℕ) (z : ℝ) :=
  due G z (row (Y (x a).2.val) i) i (S.baseWidth (rawSteps g T o))
    (amount (V.bands x (a+1)) i) F.ε

include hp hs ha
lemma panel_leaf (o : ℕ) :
    let c := V.product x (rawSteps g T o) (a+1)
    let d := marks (typed_leaf U c.X i (c.X i).sig) (c.M i) H
    Parcel (exp (origin V x a-z)) d (q*I.mass*perLeaf V x a i o z) := by
  let c := V.product x (rawSteps g T o) (a+1)
  let := Fintype.ofFinite (Labels c.X)
  have hr := V.max_record x (hp.rich o).divides ha
  have hq := input_mean c.X i (hr.fresh i)
  have hm := sphere_width hp hs.toFixed hr i
  have ht := level_limits hp hs.toFixed hr i
  have hb := leaf_small hp hr i
  dsimp only
  rw [hr.marks,split_print,← U.tag_mass i]
  refine combine_fee (typed_leaf U c.X i (c.X i).sig) (hs.leaf (x a).2 i) hs.far hs.lower
    ht.1 ht.2 ?_ (fun y => hb (y i)) (far V x a i ha hs.origin) (remote_count V x a i hp ha)
  exact hq.trans (pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr hm) 2)

lemma panel_full (o : ℕ) :
    Paid (exp (origin V x a-z)) (V.packet x (hp.rich o) ha).panel.watch
      (q*I.mass*∑ i, perLeaf V x a i o z) := by
  apply paid_watch
  rw [Finset.mul_sum]
  exact Parcel.sum _ _ fun i => panel_leaf V x a i hp hs ha o

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Writing the price of a calibrated packet using its old lengths and nominal current profile.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace Tensor
variable [NeZero q] [IsTotallyComplex K]
    {v₀ : FinPlace K} {L : Ladder V} (hp : Mounted L v₀)
    (hs : Stage G Y n g F.ε z) (ha : a < g.n 10000)
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) (j : Fin (g.n 100)) (k : Fin (n+1))
def span (G : Mesh α) (Y : Row K α) := ∑ σ, G.width (Y σ)
def invoice (G : Mesh α) (z ε : ℝ) (Y : Pattern T K α) (W : ℝ) (old : T.Loc → ℝ) :=
  ∑ i : T.Loc, due G z (row Y i) i W (old i + span G (row Y i)) ε

omit [NeZero q] [IsTotallyComplex K] in
lemma bands_post (V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000))
    (b : ℕ) (hb : b ≤ a) :
    V.bands (post x a (j,k)) b = V.bands x b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [bands,bands,ih (by omega),post,Function.update_of_ne (by omega : b ≠ a)]

omit [NeZero q] [IsTotallyComplex K] in
lemma input_post (V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)) :
    amount (V.bands (post x a (j,k)) (a+1)) i =
      amount (oldBook V x a) i + span G (row (Y k.val) i) := by
  rw [bands,slab,oldBook,bands_post x j k V a le_rfl,amount_add,amount_add,amount_add]
  rw [add_assoc,add_comm (amount (V.old _) i)]
  simp only [current,post,Function.update_self]
  exact congrArg (_ + ·) (congrArg (· + _) (sum_congr rfl fun σ _ => G.row_width _))

include hp hs ha in
lemma packet_invoice (ho : o ≤ g.n 10000) :
    Paid (exp (Z.anchor (blocks T K α n (g.n 100) (V.level a)+j.val)-z)) (L.unit (a+1) (post x a (j,k)) o).panel.watch
      (q*I.mass*invoice G z F.ε (Y k.val) (L.office.raw o) (amount (oldBook V x a))) := by
  rw [L.unit_eq ha]
  have h := panel_full V (post x a (j,k)) a hp.toPlaced hs ha o
  have e : L.u o = rawSteps g T o := congrFun hp.steps o
  have hw : S.baseWidth (rawSteps g T o) = L.office.raw o := by rw [← e]; exact L.raw o ho
  have hq : ∀ b, ∀ hh : V.Rich b, b = rawSteps g T o →
      V.packet (post x a (j,k)) hh ha = V.packet (post x a (j,k)) (hp.rich o) ha := by
    rintro _ _ rfl
    rfl
  rw [hq _ _ e]
  simp only [perLeaf,input_post,hw,origin] at h
  simp only [post,Function.update_self] at h
  exact h

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Nominal leaf bands and physical marker inclusions.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Relief Width ProbeCalculus Module Shaping Shaping.Batch
variable {G : Mesh α} {Y : Pattern T K α} {i : T.Loc} {d : ℝ} {M : Book T K}
    {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {q : ℕ} [Finite X] [Nonempty X] {x : X → Fin q → 𝓞 K}
def leafBand (i : T.Loc) (D : Arc) := (D.shift (shade T i)).band
def cellBand (G : Mesh α) (u : ℝ) (i : T.Loc) (j : α) :=
  leafBand i (G.part (u+G.first j) j)

lemma leaf_band (i : T.Loc) (D : Arc) : leafBand i D = D.band.scale (T.share i) (T.share_pos i) := by
  rw [leafBand,Arc.shift_scale]
  apply Band.ext <;> simp [exp_shade]

lemma cell_eq (G : Mesh α) (u : ℝ) (i : T.Loc) (j : α) :
    cellBand G u i j = (tile G u j).scale (T.share i) (T.share_pos i) := leaf_band _ _

lemma cell_apart (G : Mesh α) (u : ℝ) (i : T.Loc) (j k : α) (hne : j ≠ k)
    (r : ℝ) (hr : r ∈ cellBand G u i j) : r ∉ cellBand G u i k := by
  intro ht
  rw [cell_eq,Band.mem_scale] at hr ht
  rcases hne.lt_or_gt with h|h
  · exact hr.2.not_ge ((tile_le G u h).trans ht.1)
  exact ht.2.not_ge ((tile_le G u h).trans hr.1)

lemma leaf_pad (i : T.Loc) (D : Arc) (d : ℝ) : leafBand i D ≤ D.pad (shade T i) d := by
  rw [Band.le_iff]
  simp only [leafBand,Arc.band,Arc.pad,Arc.shift,Arc.endPt,exp_le_exp]
  constructor <;> linarith [abs_nonneg d]

lemma cell_mark (Y : Pattern T K α) (d u : ℝ) (τ : Gal(K/ℚ)) (j : α) (hj : j ∈ row Y i τ) :
    ∃ w ∈ printAt d (pattern G Y u) i, w.σ = τ ∧ cellBand G u i j ≤ w.band := by
  exact ⟨stamp i τ d (G.part (u+G.first j) j),include_print (Multiset.mem_map.mpr ⟨j,hj,rfl⟩),
    rfl,leaf_pad ..⟩

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Applying the transferred reciprocal lids to the actual leaf markers.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Relief Width ProbeCalculus Module Shaping Shaping.Batch
variable {G : Mesh α} {Y : Pattern T K α} {i : T.Loc} {d : ℝ} {M : Book T K}
    {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {q : ℕ} [Finite X] [Nonempty X] {x : X → Fin q → 𝓞 K}
def leaves (M : Book T K) (i : T.Loc) (σ : Gal(K/ℚ)) := M (i,σ)

def restored (M : Book T K) (G : Mesh α) (Y : Pattern T K α) (u κ : ℝ)
    (v : FinPlace K) (i : T.Loc) :=
  recovered (leaves M i) (leafBand i) (cellBand G u i) κ v.resPrime (frob v) (row Y i)

def EnoughDepth (G : Mesh α) (T : Layout) (u H κ : ℝ) (v : FinPlace K) :=
  ∀ (i : T.Loc) j, ∀ r ∈ cellBand G u i j, lip v κ / (v.resPrime.val*r) ≤ H

lemma restore_leaf [IsGalois ℚ K] [L.WindowLaws] (hx : A.Typed I x)
    (pr : Profiles) (lo : Jets.Lower K) (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    (hH : 0 ≤ H) (ht : EnoughDepth G T u H κ v) :
    Discount (L:=L) hx ⊥ (printAt d (M + pattern G Y u) i) H (restored M G Y u κ v i) := by
  rw [map_add,Pi.add_apply,print_apply (M:=M)]
  exact restore (L:=L) (O:=leaves M i) (F:=cellBand G u i) (D₀:=leafBand i) hx pr lo hk hu hH (printAt d (pattern G Y u) i)
    (row Y i) (fun σ => stamp i σ d)
    (fun σ b _ => leaf_pad i b d) (fun _ _ => rfl) (cell_mark (i:=i) (G:=G) Y d u)
    (cell_apart G u i) (ht i)

variable {η s : ℝ} {D : ℕ} {S : Sites K D} {b : Batch S T q}
    {U : Fan η T I} {p : Crate b U H}

lemma restore_crate [IsGalois ℚ K] [L.WindowLaws]
    (hp : p.M = printAt d (M + pattern G Y u))
    (pr : Profiles) (lo : Jets.Lower K) (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    (hH : 0 ≤ s*H) (ht : EnoughDepth G T u (s*H) κ v) :
    MarkSave p L s (∑ i, restored M G Y u κ v i) := by
  apply pigment_discount
  intro i
  rw [hp]
  exact restore_leaf _ pr lo hk hu hH ht

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
A single logarithmic interval covers every relevant current cell, independently of the leaf scale.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Relief Width ProbeCalculus Module Shaping Shaping.Batch
variable {G : Mesh α} {Y : Pattern T K α} {i : T.Loc} {d : ℝ} {M : Book T K}
    {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {q : ℕ} [Finite X] [Nonempty X] {x : X → Fin q → 𝓞 K}
open Jets
variable {p : Nat.Primes} {E : Arc} {j : α} {a : ℝ} {P : Finset Nat.Primes}

def touches (G : Mesh α) (u : ℝ) (E : Arc) (p : Nat.Primes) :=
  E.x-u-G.size ≤ log p.val ∧ log p.val ≤ E.endPt-u

lemma touches_lower (h : a ≤ E.x-u-G.size) :
    a ≤ log (leafBand i E).lo - log (cellBand G u i j).hi := by
  simp only [cellBand,leafBand,Arc.shift,Arc.band,Arc.endPt,Mesh.part,log_exp]
  linarith only [h,G.ends j]

lemma touches_of (h : meets p (leafBand i E) (cellBand G u i j)) : touches G u E p := by
  obtain ⟨r,hr,he⟩ := h
  have hr' := (cellBand G u i j).mem_pos hr
  rw [leafBand,Arc.band_log _ (mul_pos (one_pos.trans (prime_gt p)) hr'),
    log_mul (one_pos.trans (prime_gt p)).ne' hr'.ne'] at he
  rw [cellBand,leafBand,Arc.band_log _ hr'] at hr
  simp only [Arc.shift,Arc.endPt,Mesh.part] at he hr
  rw [touches,Arc.endPt]
  constructor <;> linarith only [hr.1,hr.2,he.1,he.2,G.ends j,G.first_ge j]

def distant (G : Mesh α) (u a : ℝ) (M : Book T K) :=
  ∀ k, ∀ E ∈ M k, a ≤ E.x-u-G.size

def relevant (G : Mesh α) (u : ℝ) (M : Book T K) (p : Nat.Primes) :=
  ∃ k, ∃ E ∈ M k, touches G u E p

lemma distant.complete (hd : distant G u a M) (hs : ∀ p, relevant G u M p → p ∈ P)
    (i : T.Loc) : Relief.complete P a (leaves M i) (leafBand i) (cellBand G u i) :=
  fun σ b hb _ => ⟨touches_lower (hd (i,σ) _ hb),fun p h =>
    hs p ⟨(i,σ),b,hb,touches_of h⟩⟩

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Uniformly reducing the marker height at each old prime.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Relief Width ProbeCalculus Module Shaping Shaping.Batch
variable {G : Mesh α} {Y : Pattern T K α} {i : T.Loc} {d : ℝ} {M : Book T K}
    {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {q : ℕ} [Finite X] [Nonempty X] {x : X → Fin q → 𝓞 K}
open Scale
variable {p : Nat.Primes} {r : ℝ}

def fraction (g : Rate) (p : Nat.Primes) := g.r (-2999996) * Relief.weight p

lemma fraction_range (g : Rate) (p : Nat.Primes) : fraction g p ∈ Set.Ioc (0:ℝ) 1 := by
  have h := one_pos.trans (Jets.prime_gt p)
  have hp : Relief.weight p ≤ 1 := (div_le_one h).mpr (log_le_self h.le)
  exact ⟨mul_pos (g.r_pos _) (Relief.weight_pos _),
    ((Scale.power g (-2999996)).mul ((Scale.one g).of (Relief.weight_pos p).le hp)).to
      (one_hi g)⟩

lemma cell_scale (G : Mesh α) (u z : ℝ) (i : T.Loc) (j : α) :
    cellBand G u i j =
      (tile G z j).scale (exp (u-z)*T.share i) (mul_pos (exp_pos _) (T.share_pos _)) := by
  rw [cell_eq]
  apply Band.ext
  · simp only [tile,Mesh.part,Arc.band,Band.lo_scale]
    rw [mul_right_comm _ (T.share i),← exp_add,show u-z+(z+G.first j)=u+G.first j by ring,
      mul_comm]
  simp only [tile,Mesh.part,Arc.band,Arc.endPt,Band.hi_scale]
  rw [mul_right_comm _ (T.share i),← exp_add,
    show u-z+(z+G.first j+G.step j)=u+G.first j+G.step j by ring,mul_comm]

lemma cell_width (G : Mesh α) (u z : ℝ) (i : T.Loc) (j : α) :
    exp (u-z)*(cellBand G u i j).width = (tile G z j).width / T.share i := by
  rw [cell_scale G u z,Band.width_scale]
  have := T.share_pos i
  field_simp

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Transferring savings for independent panels to a simultaneous survey of arbitrary rows.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    {I : Sector} {q m : ℕ} {B H t κ s : ℝ}
    {J R : Type} [Fintype J] [Fintype R] {v : FinPlace K}
open Hall Width ProbeCalculus SectorTap Module
variable {P : J → Panel K q I} {M : Matrix R J (𝓞 K)} {d : R → ℝ}
open Tensor

structure Allow (C : PriceSystem K) (v : FinPlace K) (κ s : ℝ) (m : ℕ) (H B e r : ℝ)
    (Q : Panel K q I) : Prop where
  small (y : Q.X) : Small B (Q.out y)
  saves : (C.W v κ).cost ((Q.prior m H).scale s) ≤
    s*(C.C.cost (Q.inspect m 0 H) + q*I.mass*e) - q*I.mass*r

variable {C : PriceSystem K} {e U : ℝ} {r : J → ℝ}

lemma survey_saving (h : ∀ i, Allow C v κ s m H B e (r i) (P i))
    (pr : Profiles) (hk : 0 < κ) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hR : C.C.cost (recordRows P M d) ≤ Fintype.card J * (q*I.mass*U)) :
    q*I.mass*((∑ i, r i) - Fintype.card J*(s*(U+e))) ≤
      C.C.cost (survey P m H M d) - (C.W v κ).cost (survey P m H M d) := by
  have ht := sum_le_sum (s:=univ) fun i _ => (h i).saves
  rw [sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,sum_add_distrib,
    ← orders_cost pr,sum_const,card_univ,nsmul_eq_mul] at ht
  refine le_trans ?_ (reduced_survey C v hk hs le_rfl hR)
  linear_combination ht

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
The range of old primes avoids the finitely many small and ramified places.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Relief Width ProbeCalculus Module Shaping Shaping.Batch
variable {G : Mesh α} {Y : Pattern T K α} {i : T.Loc} {d : ℝ} {M : Book T K}
    {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {q : ℕ} [Finite X] [Nonempty X] {x : X → Fin q → 𝓞 K}
variable [IsTotallyComplex K] {J : Type} [Fintype J]
    {Y' : J → Pattern T K α} {Q : Finset Nat.Primes} {a : ℝ}
open Scale
variable {S₀ : Finset (FinPlace K)}

structure Wide (G : Mesh α) (z : ℝ) (S₀ : Finset (FinPlace K)) (g : Rate) : Prop where
  estimate : Average (g.r 2) (g.r (-100000))
  size : Limit g 1 G.size
  lower : Limit g 1 (exp (-z))
  free (v : FinPlace K) : g.r 2 ≤ log v.resPrime.val →
    v ∉ S₀ ∧ v.abv (discr K) = 1

omit [IsTotallyComplex K] [LinearOrder α] in
lemma wide (G : Mesh α) (z : ℝ) (S₀ : Finset (FinPlace K)) :
    ∀ᶠ g in atTop, Wide G z S₀ g := by
  obtain ⟨b,hb⟩ := (((finite_toSet S₀).union (eventually_cofinite.mp
    (NeutralSubstitution.discr_unit (K:=K)))).image fun v => log v.resPrime.val).bddAbove
  filter_upwards [smooth (-100000),eventual G.size,eventual (exp (-z)),
    (Rate.tendsto_atTop (k:=2) (by decide)).eventually (eventually_gt_atTop b)]
    with g hm hs hz he
  refine ⟨hm,hs,hz,fun v h => ⟨fun hv => ?_,of_not_not fun hv => ?_⟩⟩
  · exact he.not_ge (h.trans (hb ⟨v,.inl hv,rfl⟩))
  exact he.not_ge (h.trans (hb ⟨v,.inr hv,rfl⟩))

end OrderTriple.Press
end
