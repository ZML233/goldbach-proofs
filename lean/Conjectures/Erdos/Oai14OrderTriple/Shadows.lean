import Conjectures.Erdos.Oai14OrderTriple.TreeField

/-
SPDX-License-Identifier: Apache-2.0
Dyadic subdivision of an affine temperature on a sector.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus ProbeCalculus.SectorTap
variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {v : FinPlace K} {κ : ℝ} {I J T : Sector} {p q : Plane} {s d ε H : ℝ}
lemma level_induction (P : Sector → Prop) (p : Plane) (he : 0 < ε)
    (one : ∀ U ≤ T, ∀ d : ℝ, (∀ r ∈ U, temp r p - ε ≤ d ∧ d ≤ temp r p) →
      (∃ r ∈ U, d = temp r p) → P U)
    (two : ∀ U ≤ T, ∀ V W, U.Split V W → P V → P W → P U) : P T := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((T.hi-T.lo)*|p 0|/ε) (by norm_num : (1:ℝ) < 2)
  have aux (m : ℕ) (U : Sector) (hU : U ≤ T)
      (hw : (U.hi-U.lo)*|p 0| ≤ 2^m * ε) : P U := by
    induction m generalizing U with
    | zero =>
      rw [pow_zero,one_mul] at hw
      rcases le_total 0 (p 0) with h | h
      · rw [abs_of_nonneg h] at hw
        apply one U hU (temp U.lo p) _ ⟨U.lo,⟨le_rfl,U.lt.le⟩,rfl⟩
        intro r hr
        obtain ⟨a,b⟩ := Sector.mem_iff.mp hr
        unfold temp
        constructor <;> nlinarith
      · rw [abs_of_nonpos h] at hw
        apply one U hU (temp U.hi p) _ ⟨U.hi,⟨U.lt.le,le_rfl⟩,rfl⟩
        intro r hr
        obtain ⟨a,b⟩ := Sector.mem_iff.mp hr
        unfold temp
        constructor <;> nlinarith
    | succ m ih =>
      rw [pow_succ] at hw
      let x := (U.lo+U.hi)/2
      let V : Sector := ⟨U.lo,x,by unfold x; linarith [U.lt]⟩
      let W : Sector := ⟨x,U.hi,by unfold x; linarith [U.lt]⟩
      have hs : U.Split V W := ⟨rfl,rfl,rfl⟩
      refine two U hU V W hs (ih V (hs.left_le.trans hU) ?_)
        (ih W (hs.right_le.trans hU) ?_) <;> dsimp [V,W,x] <;> linarith
  exact aux n T le_rfl ((div_lt_iff₀ he).mp hn).le

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Masks with arbitrary affine roof, after passage to every finite additive image.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus ProbeCalculus.SectorTap
variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {v : FinPlace K} {κ : ℝ} {I J T : Sector} {p q : Plane} {s d ε H : ℝ}
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {x y : W.Val (fun _ => 𝓞 K)} {c : Cut}

def Zone (W : World L) (c : Cut) (p : Plane) (x : W.Val (fun _ => 𝓞 K)) : Prop :=
  ∀ {G : ι → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    (φ : ∀ i, 𝓞 K →+ G i),
    W.Has (Probe.mask (I := c.I) c.J 0 p) (fun i w => φ i (x i w))

omit [NumberField K] in
lemma Zone.of_at (ht : W.Typed c.I x) (hf : W.At 0 x) (ha : W.At p x) : Zone W c p x := by
  intro G _ _ φ
  have htx := ht.map fun i => φ i
  refine (World.has_sup.mpr ⟨World.has_tap.mpr ⟨htx,hf.map _⟩,
    World.has_tap.mpr ⟨htx,ha.map _⟩⟩).mono ?_
  rw [Probe.mask, Probe.focus_le_iff c.le le_sup_left, Probe.res_sup _ _ c.le,
    Probe.res_tap p c.le]
  exact le_sup_right

omit [NumberField K] in
lemma Zone.mono (h : Zone W c p x) (hl : ∀ r ∈ c.J, temp r q ≤ temp r p) :
    Zone W c q x := fun φ => (h φ).mono (Probe.mask_mono c.le hl)

omit [NumberField K] in
lemma Zone.sub (h : Zone W c p x) (h' : Zone W c p y) : Zone W c p (x-y) := by
  intro G _ _ φ
  convert (h φ).sub (h' φ) using 1
  funext i w
  simp

omit [NumberField K] in
lemma Zone.merge {U V : Sector} (h : T.Split U V) (ht : T ≤ I)
    (hx : Zone W ⟨I,U,h.left_le.trans ht⟩ p x)
    (hy : Zone W ⟨I,V,h.right_le.trans ht⟩ p x)
    (hf : W.At 0 x) : Zone W ⟨I,T,ht⟩ p x := by
  intro G _ _ φ
  have hl := h.left_le.trans ht
  have hr := h.right_le.trans ht
  have hu := hx φ
  have hv := hy φ
  refine (World.has_sup.mpr ⟨World.has_sup.mpr ⟨hu,hv⟩,
    World.has_tap.mpr ⟨hu.typed,hf.map _⟩⟩).mono ?_
  change (Probe.mask (I := I) T 0 p : Probe L I G) ≤ _
  rw [Probe.mask, Probe.focus_le_iff ht le_sup_right, Probe.le_split h,
    Probe.res_tap p h.left_le, Probe.res_tap p h.right_le,
    Probe.res_res _ ht h.left_le, Probe.res_res _ ht h.right_le,
    Probe.res_sup _ _ hl, Probe.res_sup _ _ hr,
    Probe.res_sup _ _ hl, Probe.res_sup _ _ hr]
  constructor
  · refine le_sup_of_le_left (le_sup_of_le_left ?_)
    exact (Probe.res_mask _ _ hl).ge
  · refine le_sup_of_le_left (le_sup_of_le_right ?_)
    exact (Probe.res_mask _ _ hr).ge

lemma Zone.at_of_type (hx : Zone W c p x) (ht : W.Typed c.J x) : W.At p x := by
  have hex (i : ι) : ∃ m : ℕ, 0 < m ∧
      ((Set.range (x i)).Finite → Set.InjOn (modO m) (Set.range (x i))) := by
    by_cases h : (Set.range (x i)).Finite
    · obtain ⟨m,hm,hi⟩ := ((eventually_gt_atTop 0).and
        (SectorTap.eventually_injOn_modO h)).exists
      exact ⟨m,hm,fun _ => hi⟩
    · exact ⟨1,one_pos,fun h' => (h h').elim⟩
  choose m hm hi using hex
  have (i : ι) : NeZero (m i) := ⟨(hm i).ne'⟩
  have h := hx (fun i => (modO (m i)).toAddMonoidHom)
  refine (World.at_of_mask c.le (ht.map _) h).of_factors (ht.finite.mono fun i hf w v =>
    hi i hf (Set.mem_range_self w) (Set.mem_range_self v))

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Fixed height masks approximate the sloping site uniformly at every scale and place.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus ProbeCalculus.SectorTap
variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {v : FinPlace K} {κ : ℝ} {I J T : Sector} {p q : Plane} {s d ε H : ℝ}
def Terrace (c : Cut) (f : X → 𝓞 K) (p : Plane) (ε H : ℝ) (t : Test K A) : Prop :=
  t.Taps ∧ ∀ {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) {s : ℝ}, 0 ≤ s →
    ∀ (W : World L.series) (z : W.Val (fun _ => X)), W.Assigns (fun _ => A) z →
      let x := fun i w => f (z i w)
      (W.At (s • p) x → W.Sees ((t.scale s).read L) z) ∧
      (W.Sees ((t.scale s).read L) z →
        Zone W c (s • (p-up ε)) x ∧ Zone W c (up (s*H)) x)

lemma terrace {f : X → 𝓞 K} (hf : A.Typed I f) (ht : T ≤ I)
    (hp : ∀ r ∈ T, H ≤ temp r p) (he : 0 < ε) :
    ∃ t : Test K A, Terrace ⟨I,T,ht⟩ f p ε H t := by
  suffices ∀ h : T ≤ I, ∃ t : Test K A, Terrace ⟨I,T,h⟩ f p ε H t from this ht
  apply level_induction (fun U => ∀ h : U ≤ I, ∃ t : Test K A, Terrace ⟨I,U,h⟩ f p ε H t) p he
  · intro U hu d hd hw h
    let a : Tap K A := ⟨⟨I,U,h⟩,f,hf,0⟩
    refine ⟨Test.tap a d, Test.all_tap _ _ _, ?_⟩
    intro v κ L s hs W z hz
    simp only [Test.tap,Test.scale_run,Test.read_run,Cmd.read,Tap.read,a]
    have hz' := hz.typed (.of_forall fun _ => hf)
    constructor
    · intro ha
      exact World.sees_tapMod_of hf hz (World.hasTapMod_of_at hz'
        (hz.zero.map _) ha (fun r hr => by
          rw [temp_smul]; exact mul_le_mul_of_nonneg_left (hd r hr).2 hs))
    · intro hr
      have hm := ((World.sees_tapMod hf).mp hr).2
      have hx : Zone W ⟨I,U,h⟩ (up (s*d)) (fun i w => f (z i w)) := fun φ => hm.send_exact φ
      refine ⟨hx.mono ?_,hx.mono ?_⟩
      · intro r hr
        simp only [temp_smul,temp_sub,temp_up]
        exact mul_le_mul_of_nonneg_left (hd r hr).1 hs
      · obtain ⟨r,hrU,rfl⟩ := hw
        simp only [temp_up]
        exact fun _ _ => mul_le_mul_of_nonneg_left (hp r (hu hrU)) hs
  · intro U _ V V' h hv hv' hl
    obtain ⟨t,ht,ha⟩ := hv (h.left_le.trans hl)
    obtain ⟨t',ht',ha'⟩ := hv' (h.right_le.trans hl)
    refine ⟨t+t',(Test.all_add ..).mpr ⟨ht,ht'⟩,?_⟩
    intro v κ L s hs W z hz
    simp only [map_add,Test.read_add,World.sees_sup]
    obtain ⟨a,b⟩ := ha L hs W z hz
    obtain ⟨a',b'⟩ := ha' L hs W z hz
    refine ⟨fun e => ⟨a e,a' e⟩,fun ⟨e,e'⟩ => ?_⟩
    exact ⟨Zone.merge h hl (b e).1 (b' e').1 (hz.zero.map _),
      Zone.merge h hl (b e).2 (b' e').2 (hz.zero.map _)⟩

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Masks on a batch of coordinates, with a single joint cost.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus ProbeCalculus.SectorTap
variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {v : FinPlace K} {κ : ℝ} {I J T : Sector} {p q : Plane} {s d ε H : ℝ}
variable {α : Type} [Finite α] {c : Cut} {g : X → α → 𝓞 K} {t : Test K A}

structure Stencil (c : Cut) (g : X → α → 𝓞 K) (p q : Plane) (H : ℝ) (t : Test K A) : Prop where
  taps : t.Taps
  upper {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) {s : ℝ} (hs : 0 ≤ s) :
    (t.scale s).read L ≤ Read.tap (s • p) (fun _ => g)
  lower {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) {s : ℝ} (hs : 0 ≤ s)
    (W : World L.series) (z : W.Val (fun _ => X)) :
    W.Sees ((t.scale s).read L) z → ∀ j,
      Zone W c (s • q) (fun i w => g (z i w) j) ∧
      W.HasTapMod c (s*H) 0 (fun i w => g (z i w) j)

lemma stencil (hg : A.Typed c.I g) (hp : ∀ r ∈ c.J, H ≤ temp r p)
    (he : 0 < ε) : ∃ t : Test K A, Stencil c g p (p-up ε) H t := by
  let := Fintype.ofFinite α
  choose t ht using fun j => terrace (hg.post fun x => x j) c.le hp he
  refine ⟨∑ j, t j, (Test.all_sum ..).mpr (fun j _ => (ht j).1), ?_, ?_⟩
  · intro v κ L s hs
    rw [map_sum,Test.read_sum]
    refine Read.le_iff.mpr fun W z hz => ?_
    obtain ⟨ha,hx⟩ := World.sees_tap.mp hz
    exact World.sees_finset_sup.mpr ⟨ha,fun j _ =>
      ((ht j).2 L hs W z ha).1 (hx.map fun _ x => x j)⟩
  · intro v κ L s hs W z hz j
    rw [map_sum,Test.read_sum,World.sees_finset_sup] at hz
    obtain ⟨hm,hh⟩ := ((ht j).2 L hs W z hz.1).2 (hz.2 j (mem_univ _))
    exact ⟨hm,hz.1.typed (.of_forall fun _ => hg.post fun x => x j),
      hz.1.zero.map (fun _ z => g z j),fun φ _ => hh φ⟩

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Reconstruction on the fresh variable after supplying the original value.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus ProbeCalculus.SectorTap
variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {v : FinPlace K} {κ : ℝ} {I J T : Sector} {p q : Plane} {s d ε H : ℝ}
variable {Y : Type} [Finite Y] [Nonempty Y] {B : Env Y} {pr : Y → X} {α : Type} [Finite α]
variable {c : Cut} {f : X → α → 𝓞 K} {y : Y → α → 𝓞 K} {a b δ : ℝ}

def diffVal (f : X → α → 𝓞 K) (y : Y → α → 𝓞 K) (z : X × Y) := f z.1 - y z.2

omit [NumberField K] [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] [Finite α] in
lemma diff_typed (hf : A.Typed c.I f) (y : Y → α → 𝓞 K) :
    (A.prod (Env.atom c.J Y)).Typed c.I (diffVal f y) := by
  intro z z' h
  unfold diffVal
  rw [hf h.1,h.2 c.le]

lemma Stencil.cancel {t : Test K (A.prod (Env.atom c.J Y))}
    (ht : Stencil c (diffVal f y) p q H t) (hf : A.Typed c.I f)
    (hy : Function.Injective y) (L : ScaledModel v κ) (hs : 0 ≤ s) :
    (Read.tap (s • q) (fun _ => id) (L:=L.series) (A:=fun _ => Env.atom c.J Y)).right
      (fun _ => A) ≤ (t.scale s).read L ⊔
      (Read.tap (s • q) (fun _ => f) (A:=fun _ => A)).left (fun _ => Env.atom c.J Y) := by
  unfold Read.right Read.left
  rw [Read.comap_tap (.of_forall fun _ => Env.local_snd),
    Read.comap_tap (.of_forall fun _ => Env.local_fst)]
  refine Read.le_iff.mpr fun W z hz => ?_
  obtain ⟨he,hd⟩ := World.sees_sup.mp hz
  obtain ⟨ha,hx⟩ := World.sees_tap.mp hd
  have hz' := (World.assigns_atom.mp (World.assigns_prod.mp ha).2).1
  have hv : W.At (s • q) (fun i w => y (z i w).2) := by
    apply World.at_pi.mpr
    intro j
    let x : W.Val (fun _ => 𝓞 K) := fun i w => f (z i w).1 j
    let u : W.Val (fun _ => 𝓞 K) := fun i w => y (z i w).2 j
    have hu : Zone W c (s • q) (x-u) := (ht.lower L hs W z he j).1
    have hm : Zone W c (s • q) x := Zone.of_at
      (ha.typed (.of_forall fun _ => (hf.comp Env.local_fst).post (fun x => x j)))
      (ha.zero.map (fun _ z => f z.1 j)) (hx.map fun _ x => x j)
    have hy' : Zone W c (s • q) (x-(x-u)) := Zone.sub hm hu
    rw [sub_sub_cancel] at hy'
    exact hy'.at_of_type (hz'.map fun _ w => y w j)
  exact World.sees_tap.mpr ⟨ha,hv.of_factors (.of_forall fun _ _ _ h => hy h)⟩

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Transport and products of independent attachments.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] {A : Env X} {B : Env Y}
variable {Z : Type} [Finite Z] [Nonempty Z] {C : Env Z}
variable {D : Type} [Finite D] [Nonempty D] {E : Env D}
variable {p : Y → X} {q : Z → Y} {a b a' b' : Asymptotic u}
variable {P : Bill L B} {Q : Bill L C}

lemma Steady.rename {i : Z ≃ X} {j : D ≃ Y} {p' : D → Z}
    (h : Steady A p P a b) (hi : C.IsIso A i) (hj : E.IsIso B j)
    (hp' : ∀ w, i (p' w) = p (j w)) :
    Steady C p' (P.comap (B:=fun _ => E) (fun _ => j)) a b := by
  refine ⟨h.toMarginal.rename hi hj hp',?_⟩
  intro V _ _ U
  have li : (C.prod U).IsIso (A.prod U) (Equiv.prodCongr i (Equiv.refl V)) :=
    fun I x x' => and_congr (hi I x.1 x'.1) Iff.rfl
  have lj : (E.prod U).IsIso (B.prod U) (Equiv.prodCongr j (Equiv.refl V)) :=
    fun I x x' => and_congr (hj I x.1 x'.1) Iff.rfl
  have he := (h.side U).rename (p':=Prod.map p' id) li lj
    (fun w => Prod.ext (hp' w.1) rfl)
  unfold Read.left at he ⊢
  rw [Read.comap_comap (.of_forall fun _ => Env.local_fst) (.of_forall fun _ => lj.local)] at he
  rw [Read.comap_comap (.of_forall fun _ => hj.local) (.of_forall fun _ => Env.local_fst)]
  exact he

lemma Steady.right (h : Steady A p P a b) (C : Env Z) :
    Steady (C.prod A) (Prod.map id p) (P.right (fun _ => C)) a b := by
  have hi : (C.prod A).IsIso (A.prod C) (Equiv.prodComm Z X) := fun _ _ _ => and_comm
  have hj : (C.prod B).IsIso (B.prod C) (Equiv.prodComm Z Y) := fun _ _ _ => and_comm
  have he := (h.left C).rename (p':=Prod.map id p) hi hj (fun _ => rfl)
  unfold Read.left at he
  rw [Read.comap_comap (.of_forall fun _ => Env.local_fst) (.of_forall fun _ => hj.local)] at he
  exact he

lemma Steady.prod {q' : D → Z} {R : Bill L E}
    (h : Steady A p P a b) (k : Steady C q' R a' b') :
    Steady (A.prod C) (Prod.map p q') (P.prod R) (a+a') (b+b') := by
  have he := (h.left C).comp (k.right B)
  unfold Read.left at he
  rw [Read.comap_comap (.of_forall fun _ => Env.local_fst)
    (.of_forall fun _ => (k.right B).loc)] at he
  exact he

lemma Steady.cost (h : Steady A p P a b) : a ≤ P.cost ∧ P.cost ≤ b := by
  have ho := h.price ⊥
  dsimp only at ho
  rw [Read.comap_bot (.of_forall fun _ => h.loc),bot_sup_eq,Read.cost_bot,zero_add,zero_add] at ho
  exact ho

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
A common interval for the marginal cost of an attachment to arbitrary old data.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus ProbeCalculus.SectorTap
variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {v : FinPlace K} {κ : ℝ} {I J T : Sector} {p q : Plane} {s d ε H : ℝ}
variable {Y : Type} [Finite Y] [Nonempty Y] {B : Env Y} {pr : Y → X} {α : Type} [Finite α]
variable {c : Cut} {f : X → α → 𝓞 K} {y : Y → α → 𝓞 K} {a b δ : ℝ}

def measureTap (I : Sector) (p : Plane) := I.width fun r => max (temp r p) 0

lemma measureTap_smul (hs : 0 ≤ s) : measureTap I (s • p) = s * measureTap I p := by
  unfold measureTap
  rw [← Sector.width_const_mul]
  congr 1
  ext r
  rw [temp_smul,mul_max_of_nonneg _ _ hs,mul_zero]

lemma measureTap_down (he : 0 < ε) : measureTap I p ≤ measureTap I (p-up ε) + ε := by
  calc
    _ ≤ I.width (fun r => max (temp r (p-up ε)) 0 + ε) := by
      refine I.width_mono ?_ ((continuous_temp _).max continuous_const) (((continuous_temp _).max continuous_const).add continuous_const)
      intro r _
      simp only [temp_sub,temp_up]
      grind
    _ = measureTap I (p-up ε) + I.mass * ε := by
      rw [I.width_add (f:=fun r => max (temp r (p-up ε)) 0) (g:=fun _ => ε),Sector.width_const]; rfl
    _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_left he.le I.mass_le_one)

structure Attach (A : Env X) (pr : Y → X) (t : Test K B) (a b : ℝ) : Prop where
  loc : B.Local A pr
  taps : t.Taps
  steady {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) {s : ℝ} (hs : 0 ≤ s) :
    Steady A pr ((t.scale s).read L) (Asymptotic.const L.U (s*a)) (Asymptotic.const L.U (s*b))

omit [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] [NumberField K] in
lemma taps_pull (hl : B.Local A pr) {t : Test K A} (h : t.Taps) : (t.pull hl).Taps := by
  induction t using Test.induct2 <;> simp_all [Test.Taps,Test.tap,Test.win]

variable {Z : Type} [Finite Z] [Nonempty Z] {C : Env Z} {u : Test K B} {u' : Test K C}
    {pr' : Z → Y} {a' b' : ℝ}

lemma Attach.comp (h : Attach A pr u a b) (k : Attach B pr' u' a' b') :
    Attach A (pr ∘ pr') (u.pull k.loc + u') (a+a') (b+b') := by
  refine ⟨h.loc.comp k.loc,(Test.all_add ..).mpr ⟨taps_pull k.loc h.taps,k.taps⟩,?_⟩
  intro v κ L s hs
  rw [map_add,← Test.pull_scale,Test.read_add,Test.read_pull,
    mul_add,mul_add,map_add,map_add]
  exact (h.steady L hs).comp (k.steady L hs)

lemma Attach.prod {D : Type} [Finite D] [Nonempty D] {E : Env D}
    {r : D → Z} {z : Test K E}
    (h : Attach A pr u a b) (k : Attach C r z a' b') :
    Attach (A.prod C) (Prod.map pr r)
      (u.pull (Env.local_fst (B:=E)) + z.pull (Env.local_snd (A:=B))) (a+a') (b+b') := by
  refine ⟨fun _ _ _ e => ⟨h.loc e.1,k.loc e.2⟩,
    (Test.all_add ..).mpr ⟨taps_pull _ h.taps,taps_pull _ k.taps⟩,?_⟩
  intro v κ L s hs
  rw [map_add,← Test.pull_scale,← Test.pull_scale,Test.read_add,Test.read_pull,
    Test.read_pull,mul_add,mul_add,map_add,map_add]
  exact (h.steady L hs).prod (k.steady L hs)

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Heating every variable of an arbitrary finite environment has an affine price.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] {A : Env X} {B : Env Y}
variable {Z : Type} [Finite Z] [Nonempty Z] {C : Env Z}
variable {D : Type} [Finite D] [Nonempty D] {E : Env D}
variable {p : Y → X} {q : Z → Y} {a b a' b' : Asymptotic u}
def entropy (A : Env X) : ℝ :=
  ∑ j, (A.rows.tag j).mass * Real.log (Nat.card (A.rows.α j))

def heat (L : Series u) (A : Env X) (h : ℝ) : Bill L A :=
  Read.tap (up h) (fun _ => id)

omit [Finite X] [Nonempty X] in
lemma rows_split (A : Env X) : A.IsIso
    (Env.pi fun j => Env.atom (A.rows.tag j) (A.rows.α j)) A.rows.equiv := by
  intro I x x'
  exact (congrArg (fun E : Env X => E.rel I x x') A.rows_env.symm).to_iff

lemma heat_cost (A : Env X) (hh : 0 ≤ h) :
    (heat L A h).cost = Asymptotic.const u (h*entropy A) := by
  let B := Env.pi fun j => Env.atom (A.rows.tag j) (A.rows.α j)
  have he : A.IsIso B A.rows.equiv := rows_split A
  have hr := Read.cost_comap (L:=L) (.of_forall fun _ => he) (heat L B h)
  have hi : (heat L B h).comap (B:=fun _ => A) (fun _ => A.rows.equiv) = heat L A h := by
    unfold heat
    rw [Read.comap_tap (.of_forall fun _ => he.local)]
    refine Read.ext fun W z hz => ?_
    simp only [World.sees_tap,hz,true_and,id_eq]
    exact ⟨fun h => h.of_factors (.of_forall fun _ _ _ he => A.rows.equiv.injective he),
      fun h => h.map (fun _ => A.rows.equiv)⟩
  rw [← hi,hr,heat]
  unfold B entropy
  rw [Read.cost_tap_id_pi,Finset.mul_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Read.cost_tap_id_atom_up hh]
  congr 1
  ring

lemma heat_cost_prod (A : Env X) (B : Env Y) :
    (heat L (A.prod B) h).cost = (heat L A h).cost + (heat L B h).cost :=
  Read.cost_tap_id_prod _

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Temperature translation with the exact cancellation of all auxiliary variables.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] {A : Env X} {B : Env Y}
variable {Z : Type} [Finite Z] [Nonempty Z] {C : Env Z}
variable {D : Type} [Finite D] [Nonempty D] {E : Env D}
variable {p : Y → X} {q : Z → Y} {a b a' b' : Asymptotic u}
variable {P Q : Bill L B}

structure Reset (A : Env X) (p : Y → X) (P Q : Bill L B) (h : ℝ) : Prop where
  loc : B.Local A p
  pos : 0 ≤ h
  recover (W : World L) (z : W.Val (fun _ => Y)) :
    W.Sees P z → W.At (up h) (fun i w => p (z i w)) → W.At (up h) z
  shift (W : World L) (z : W.Val (fun _ => Y)) (hz : W.Assigns (fun _ => B) z) :
    (W.shift (-up h)).Sees Q z ↔ W.At (up h) z ∧ W.Sees P z

lemma Reset.raise (e : Reset A p P Q h) (R : Bill L A) :
    (R.comap (fun _ => p) ⊔ Q).raise h = (R.raise h).comap (fun _ => p) ⊔ P := by
  refine Read.ext fun W z hz => ?_
  have hf : ∀ᶠ _ in u.toFilter, B.Local A p := .of_forall fun _ => e.loc
  rw [World.sees_raise e.pos,World.sees_sup,World.sees_comap hf,
    e.shift W z hz,World.assigns_shift_iff hz,neg_neg,
    World.sees_sup,World.sees_comap hf,World.sees_raise e.pos]
  refine ⟨fun ⟨⟨_,a⟩,_,b⟩ => ⟨⟨hz,a⟩,b⟩,fun ⟨⟨_,a⟩,b⟩ => ?_⟩
  have hv := a.assigns
  rw [World.assigns_shift_iff (hz.map hf),neg_neg] at hv
  have hr := e.recover W z b hv
  exact ⟨⟨hr,a⟩,hr,b⟩

omit [Finite X] [Nonempty X] in
lemma Reset.side (e : Reset A p P Q h) (C : Env Z) :
    Reset (A.prod C) (Prod.map p id) (P.left (fun _ => C)) (Q.left (fun _ => C)) h := by
  refine ⟨fun _ _ _ r => ⟨e.loc r.1,r.2⟩,e.pos,?_,?_⟩
  · intro W z hz ha
    have hp := (World.sees_left.mp hz).2
    exact (e.recover W _ hp (ha.map fun _ => Prod.fst)).pair (ha.map fun _ => Prod.snd)
  · intro W z hz
    rw [World.sees_left,World.sees_left,World.assigns_shift_iff hz,neg_neg,
      e.shift _ _ (World.assigns_prod.mp hz).1]
    exact ⟨fun ⟨a,_,b⟩ => ⟨a,hz,b⟩,fun ⟨a,_,b⟩ => ⟨a,a.map (fun _ => Prod.fst),b⟩⟩

lemma Reset.adjust (e : Reset A p P Q h) (k : Marginal A p P a b) :
    Marginal A p Q (a + (heat L A h).cost - (heat L B h).cost)
      (b + (heat L A h).cost - (heat L B h).cost) := by
  refine ⟨e.loc,fun R => ?_⟩
  have ho := k.price (R.raise h)
  dsimp only at ho ⊢
  rw [← e.raise R,Read.cost_raise _ e.pos, Read.cost_raise _ e.pos] at ho
  unfold heat
  constructor
  · rw [← add_sub_assoc,sub_le_iff_le_add,← add_assoc,add_right_comm]
    exact ho.1
  · rw [← add_sub_assoc,le_sub_iff_add_le,← add_assoc,add_right_comm]
    exact ho.2

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
The unchanged spread in price after removing the common translation.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] {A : Env X} {B : Env Y}
variable {Z : Type} [Finite Z] [Nonempty Z] {C : Env Z}
variable {D : Type} [Finite D] [Nonempty D] {E : Env D}
variable {p : Y → X} {q : Z → Y} {a b a' b' : Asymptotic u}
variable {P Q : Bill L B}

lemma Reset.steady (e : Reset A p P Q h) (k : Steady A p P a b) :
    Steady A p Q (a + (heat L A h).cost - (heat L B h).cost)
      (b + (heat L A h).cost - (heat L B h).cost) := by
  refine ⟨e.adjust k.toMarginal,?_⟩
  intro Z _ _ C
  have hs := (e.side C).adjust (k.side C)
  rw [heat_cost_prod,heat_cost_prod,← add_assoc,add_sub_add_right_eq_sub,
      ← add_assoc,add_sub_add_right_eq_sub] at hs
  exact hs

lemma Reset.gap (e : Reset A p P Q h) {R S : Bill L B}
    (hr : ∀ (W : World L) (z : W.Val (fun _ => Y)), W.Sees P z → W.At (up h) z →
      ((W.shift (-up h)).Sees S z ↔ W.Sees R z)) :
    ((Read.tap (up h) (fun _ => p) ⊔ P) ⊔ R).cost -
      (Read.tap (up h) (fun _ => p) ⊔ P).cost = (Q ⊔ S).cost - Q.cost := by
  have hp : Q.raise h = Read.tap (up h) (fun _ => p) ⊔ P := by
    have he := e.raise ⊥
    rw [Read.comap_bot (.of_forall fun _ => e.loc),bot_sup_eq,Read.raise_bot e.pos,
      Read.comap_tap (.of_forall fun _ => e.loc)] at he
    exact he
  rw [← hp,← Read.cost_raise_sub (Q ⊔ S) Q e.pos]
  suffices Q.raise h ⊔ R = (Q ⊔ S).raise h by rw [this]
  refine Read.ext fun W z hz => ?_
  rw [World.sees_sup,World.sees_raise e.pos,World.sees_raise e.pos,
    World.sees_sup,e.shift W z hz]
  exact and_congr_right fun h => (hr W z h.2 h.1).symm

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
The cost bounds use the whole image in the upper bound and independent fresh data in the lower bound.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus ProbeCalculus.SectorTap
variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {v : FinPlace K} {κ : ℝ} {I J T : Sector} {p q : Plane} {s d ε H : ℝ}
variable {Y : Type} [Finite Y] [Nonempty Y] {B : Env Y} {pr : Y → X} {α : Type} [Finite α]
variable {c : Cut} {f : X → α → 𝓞 K} {y : Y → α → 𝓞 K} {a b δ : ℝ}

lemma Stencil.attach {t : Test K (A.prod (Env.atom c.J Y))}
    (ht : Stencil c (diffVal f y) p q H t) (hf : A.Typed c.I f)
    (hy : Function.Injective y) :
    Attach A Prod.fst t (measureTap c.J q * log (Nat.card Y))
      (measureTap c.I p * log (Set.range (diffVal f y)).ncard) := by
  refine ⟨Env.local_fst,ht.taps,?_⟩
  intro v κ L s hs
  have he : ((t.scale s).read L).UB ⊥ (Asymptotic.const L.U
      (measureTap c.I (s • p) * log (Set.range (diffVal f y)).ncard)) := by
    refine Read.UB.mono ?_ (ht.upper L hs) le_rfl
    simpa [Asymptotic.mk_const,measureTap] using
      Read.tap_ub (L:=L.series) (s • p) 0 (.of_forall fun _ => diff_typed hf y)
  have hc := steady_fresh he (ht.cancel hf hy L hs)
  rw [Read.cost_tap_atom,Asymptotic.mk_const] at hc
  rw [← mul_assoc,← mul_assoc,← measureTap_smul hs,← measureTap_smul hs]
  exact hc

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676
OAI/NumberTheory/Beal/SectorTap/Casting. Expose the numerical estimate for the two sided attachment.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus ProbeCalculus.SectorTap
variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {v : FinPlace K} {κ : ℝ} {I J T : Sector} {p q : Plane} {s d ε H : ℝ}

private theorem fee_absorb {D R ℓ : ℝ} (hD : 0 ≤ D) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ) :
    (4 * (1+D) + (R+2*ℓ+2)) * (exp (ℓ/2))⁻¹ ≤
      (R + 14 + 4*D) * exp (-ℓ/4) := by
  rw [← div_eq_mul_inv, div_le_iff₀ (exp_pos _), mul_assoc, ← exp_add,
    show -ℓ/4 + ℓ/2 = ℓ/4 by ring]
  have hv := Real.add_one_le_exp (ℓ/4)
  have hw : 1 ≤ exp (ℓ/4) := one_le_exp_iff.mpr (by positivity)
  nlinarith

theorem fee_bound {n H D R ℓ w v x y : ℝ}
    (hn : 0 ≤ n) (hH : 0 ≤ H) (hD : 0 ≤ D) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ)
    (hw : 0 ≤ w) (hy : 0 ≤ y)
    (hu : w ≤ H * (1 + exp (ℓ/2) * D))
    (hv : w ≤ v + H * (exp (ℓ/2))⁻¹)
    (hb : y ≤ n * (R+2*ℓ+2))
    (hx : x ≤ y + n * (4 * exp (-ℓ))) :
    w*x - v*y ≤ fee n H D R ℓ := by
  have hs : 1 ≤ exp (ℓ/2) := one_le_exp_iff.mpr (by positivity)
  have hu' : w ≤ H * (exp (ℓ/2) * (1+D)) :=
    hu.trans (mul_le_mul_of_nonneg_left (by linarith) hH)
  calc
    _ = w * (x-y) + (w-v)*y := by ring
    _ ≤ (H * (exp (ℓ/2) * (1+D))) * (n * (4 * exp (-ℓ)))
        + (H * (exp (ℓ/2))⁻¹) * (n * (R+2*ℓ+2)) := by
      refine add_le_add ?_ (mul_le_mul ((sub_le_iff_le_add').mpr hv) hb hy (by positivity))
      rw [mul_comm w, mul_comm (H * _)]
      exact mul_le_mul ((sub_le_iff_le_add').mpr hx) hu' hw (by positivity)
    _ = H*n * ((4 * (1+D) + (R+2*ℓ+2)) * (exp (ℓ/2))⁻¹) := by
      have he : exp (ℓ/2) * exp (-ℓ) = (exp (ℓ/2))⁻¹ := by
        rw [← exp_add, ← exp_neg]
        congr 1
        ring
      rw [← he]
      ring
    _ ≤ H*n * ((R + 14 + 4*D) * exp (-ℓ/4)) :=
      mul_le_mul_of_nonneg_left (fee_absorb hD hR hℓ) (by positivity)
    _ = _ := by rw [fee, mul_assoc (H*n)]
end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
One side of a cut with a fixed real baseline and all finite reductions simultaneously.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus ProbeCalculus.SectorTap
variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {v : FinPlace K} {κ : ℝ} {I J T : Sector} {p q : Plane} {s d ε H : ℝ}
variable {Y : Type} [Finite Y] [Nonempty Y] {B : Env Y} {pr : Y → X} {α : Type} [Finite α]
variable {c : Cut} {f : X → α → 𝓞 K} {y : Y → α → 𝓞 K} {a b δ : ℝ}
variable {S : Type} [Finite S] {r : α → ℝ} {ℓ D R : ℝ}

def levy (n H D R ℓ : ℝ) := fee n H D R ℓ + exp (-ℓ)

lemma levy_tendsto (n H D R : ℝ) :
    Tendsto (levy n H D R) atTop (𝓝 0) := by
  unfold levy
  simpa [Function.comp_def] using
    (fee_tendsto n H D R).add (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)

structure Shadow (c : Cut) (H : ℝ) (f : X → α → 𝓞 K) (pr : Y → X)
    (y : Y → α → 𝓞 K) (t : Test K B) : Prop where
  sees {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) {s : ℝ} (hs : 0 ≤ s)
    (W : World L.series) (z : W.Val (fun _ => Y)) :
    W.Sees ((t.scale s).read L) z → ∀ j, W.HasTapMod c (s*H) 0
      (fun i w => f (pr (z i w)) j - y (z i w) j)

lemma shadow_one (b : Module.Basis S ℤ (𝓞 K))
    (houter : I ≤ c.I) (hle : T ≤ I) (hinner : c.J ≤ T)
    (hside : T.lo = I.lo ∨ T.hi = I.hi) (hD : I.hi - I.lo ≤ D)
    (hH : 0 ≤ H) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ)
    (hf : A.Typed I f) (hr : ∀ j, 0 ≤ r j) (hub : ∀ j, r j + ℓ ≤ R + 2*ℓ)
    (hx : ∀ x j i, |(b.equivFun (f x j) i : ℝ)| ≤ exp (r j)) :
    ∃ (t : Test K (A.prod (Env.atom T (Box S (fun j => r j + ℓ))))) (l u : ℝ),
      Attach A Prod.fst t l u ∧ u-l ≤ levy (Nat.card (α × S)) H D R ℓ ∧
      Shadow c H f Prod.fst (fun z => z.2.val b) t := by
  let Y' := Box S (fun j => r j + ℓ)
  let g := diffVal f (Box.val (r:=fun j => r j + ℓ) b)
  obtain ⟨p,hp,hu,hv⟩ := exists_site hle hside hD hH (exp_pos (ℓ/2))
  let a := log (Nat.card Y')
  have ha : 0 ≤ a := Real.log_nonneg (by exact_mod_cast Nat.succ_le_iff.mpr Nat.card_pos)
  let e := exp (-ℓ) / (a+1)
  have he : 0 < e := by unfold e; positivity
  obtain ⟨t,ht⟩ := stencil (c:=⟨I,T,hle⟩)
    (diff_typed (c:=⟨I,T,hle⟩) hf (Box.val (r:=fun j => r j + ℓ) b)) hp he
  refine ⟨t,_,_,ht.attach hf (Box.val_injective b),?_,⟨?_⟩⟩
  · have hD0 := (sub_nonneg.mpr I.lt.le).trans hD
    have hv' : measureTap I p * log (Set.range g).ncard - measureTap T p * a ≤
        fee (Nat.card (α × S)) H D R ℓ :=
      fee_bound (by positivity) hH hD0 hR hℓ
        (I.width_nonneg (fun _ _ => le_max_right ..)) ha hu hv
        (log_card_Box_le (by positivity) hub) (log_range_sub b f hr hx hℓ)
    have hl := mul_le_mul_of_nonneg_right (measureTap_down (I:=T) (p:=p) he) ha
    have em : e*(a+1) = exp (-ℓ) := div_mul_cancel₀ _ (by positivity)
    change measureTap I p * log (Set.range g).ncard - measureTap T (p-up e) * a ≤ _
    unfold levy
    linarith
  · intro v κ L s hs W z hz j
    have hh := (ht.lower L hs W z hz j).2
    exact hh.change (hh.typed.mono houter) hinner

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Separate the observations from a pair of attachments.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus ProbeCalculus.SectorTap
variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {v : FinPlace K} {κ : ℝ} {I J T : Sector} {p q : Plane} {s d ε H : ℝ}
variable {Y : Type} [Finite Y] [Nonempty Y] {B : Env Y} {pr : Y → X} {α : Type} [Finite α]
variable {c : Cut} {f : X → α → 𝓞 K} {y : Y → α → 𝓞 K} {a b δ : ℝ}
variable {S : Type} [Finite S] {r : α → ℝ} {ℓ D R : ℝ}

lemma Attach.split {t : Test K B} (h : Attach A pr t a b)
    {u : Test K A} (L : ScaledModel v κ) {W : World L.series} {z : W.Val (fun _ => Y)}
    (hz : W.Sees (((u.pull h.loc+t).scale s).read L) z) :
    W.Sees ((u.scale s).read L) (fun i w => pr (z i w)) ∧ W.Sees ((t.scale s).read L) z := by
  rw [map_add,← Test.pull_scale,Test.read_add,Test.read_pull,World.sees_sup,
    World.sees_comap (.of_forall fun _ => h.loc)] at hz
  exact ⟨hz.1.2,hz.2⟩

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Lower the temperatures in an unmarked background by the common leaf translation.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus ProbeCalculus.SectorTap
variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {v : FinPlace K} {κ : ℝ} {I J T : Sector} {p q : Plane} {s d ε H : ℝ}
variable {Y : Type} [Finite Y] [Nonempty Y] {B : Env Y} {pr : Y → X} {a b : ℝ} {t : Test K B}

def lowerBy (H : ℝ) : Test K B →+ Test K B :=
  Multiset.mapAddMonoidHom fun ch => (ch.1,ch.2-H)

omit [Finite Y] [Nonempty Y] [NumberField K] in
lemma lower_run (c : Cmd K B) : lowerBy H (Test.run c d) = Test.run c (d-H) := by
  simp [lowerBy,Test.run]

omit [Finite Y] [Nonempty Y] [NumberField K] in
lemma lower_taps (ht : t.Taps) (H : ℝ) : (lowerBy H t).Taps := by
  induction t using Test.induct2 <;> simp_all [Test.Taps,Test.tap,Test.win,lower_run]

lemma lower_seen (ht : t.Taps) (L : ScaledModel v κ) (hh : 0 ≤ s*H)
    (W : World L.series) (z : W.Val (fun _ => Y)) (hz : W.Assigns (fun _ => B) z) :
    (W.shift (-up (s*H))).Sees (((lowerBy H t).scale s).read L) z ↔
      W.At (up (s*H)) z ∧ W.Sees ((t.scale s).read L) z := by
  induction t using Test.induct2 with
  | zero => simp [World.assigns_shift_iff hz,hz]
  | win => simp [Test.Taps] at ht
  | add x y hx hy =>
    obtain ⟨a,b⟩ := (Test.all_add ..).mp ht
    simp only [map_add,Test.read_add,World.sees_sup,hx a,hy b]
    tauto
  | tap c d =>
    have he : s*(d-H)+s*H=s*d := by ring
    simp only [Test.tap,lower_run,Test.scale_run,Test.read_run,Cmd.read,Tap.read,
      World.sees_tapMod c.typed,World.shift_hasTapMod hh,he,
      World.assigns_shift_iff hz,neg_neg,hz,true_and]
    exact and_congr_right fun hu => and_iff_right (hu.map fun _ => c.x)

lemma lower_transfer (ht : t.Taps) (L : ScaledModel v κ) (hh : 0 ≤ s*H)
    (W : World L.series) (z : W.Val (fun _ => Y))
    (hz : W.Sees (((lowerBy H t).scale s).read L) z) :
    (W.shift (up (s*H))).Sees ((t.scale s).read L) z := by
  have ha : (W.shift (up (s*H))).Assigns (fun _ => B) z := by
    rw [World.assigns_shift_iff hz.assigns]
    exact hz.assigns.zero.cool (by simp [hh])
  refine ((lower_seen ht L hh (W.shift (up (s*H))) z ha).mp ?_).2
  rwa [World.shift_shift,add_neg_cancel,World.shift_zero]

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Recovery of the entire assignment at a common leaf temperature.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus ProbeCalculus.SectorTap
variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {v : FinPlace K} {κ : ℝ} {I J T : Sector} {p q : Plane} {s d ε H : ℝ}
variable {Y : Type} [Finite Y] [Nonempty Y] {B : Env Y} {pr : Y → X} {a b : ℝ} {t : Test K B}

def Warmth (pr : Y → X) (t : Test K B) (H : ℝ) : Prop :=
  ∀ {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) {s : ℝ}, 0 ≤ s →
    ∀ {d : ℝ}, 0 ≤ d → d ≤ s*H →
      ∀ (W : World L.series) (z : W.Val (fun _ => Y)),
        W.Sees ((t.scale s).read L) z →
        W.At (up d) (fun i w => pr (z i w)) → W.At (up d) z

lemma Attach.reset (ha : Attach A pr t a b) (hw : Warmth pr t H) (hd : 0 ≤ d)
    (hh : d ≤ H) (L : ScaledModel v κ) (hs : 0 ≤ s) :
    Reset A pr ((t.scale s).read L) (((lowerBy d t).scale s).read L) (s*d) :=
  ⟨ha.loc,mul_nonneg hs hd,
    hw L hs (mul_nonneg hs hd) (mul_le_mul_of_nonneg_left hh hs),
    lower_seen ha.taps L (mul_nonneg hs hd)⟩

lemma Attach.lower (ha : Attach A pr t a b) (hw : Warmth pr t H) (hd : 0 ≤ d)
    (hh : d ≤ H) : Attach A pr (lowerBy d t)
      (a+d*entropy A-d*entropy B) (b+d*entropy A-d*entropy B) := by
  refine ⟨ha.loc,lower_taps ha.taps d,?_⟩
  intro v κ L s hs
  have h := (ha.reset hw hd hh L hs).steady (ha.steady L hs)
  rw [heat_cost _ (mul_nonneg hs hd),heat_cost _ (mul_nonneg hs hd)] at h
  simpa only [mul_sub,mul_add,map_sub,map_add,mul_assoc] using h

variable {Z : Type} [Finite Z] [Nonempty Z] {C : Env Z} {u : Test K C} {q : Z → Y}

omit [Finite X] [Nonempty X] in
lemma Warmth.comp (ht : Warmth pr t H) (hu : Warmth q u H) (hl : C.Local B q) :
    Warmth (pr ∘ q) (t.pull hl+u) H := by
  intro v κ L s hs d hd he W z hz hp
  rw [map_add,← Test.pull_scale,Test.read_add,Test.read_pull,World.sees_sup,
    World.sees_comap (.of_forall fun _ => hl)] at hz
  exact hu L hs hd he W z hz.2 (ht L hs hd he W _ hz.1.2 hp)

variable {D : Type} [Finite D] [Nonempty D] {E : Env D} {r : Z → D}

omit [Finite X] [Nonempty X] [Finite D] [Nonempty D] in
lemma Warmth.prod (ht : Warmth pr t H) (hu : Warmth r u H) :
    Warmth (Prod.map pr r)
      (t.pull (Env.local_fst (B:=C)) + u.pull (Env.local_snd (A:=B))) H := by
  intro v κ L s hs d hd he W z hz hp
  rw [map_add,← Test.pull_scale,← Test.pull_scale,Test.read_add,Test.read_pull,
    Test.read_pull,World.sees_sup,World.sees_left,World.sees_right] at hz
  exact (ht L hs hd he W _ hz.1.2 (hp.map (fun _ => Prod.fst))).pair
    (hu L hs hd he W _ hz.2.2 (hp.map (fun _ => Prod.snd)))

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Recovery at a full retained sector, and stability of congruences after translating the floor.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus ProbeCalculus.SectorTap
variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {v : FinPlace K} {κ : ℝ} {I J T : Sector} {p q : Plane} {s d ε H : ℝ}
variable {Y : Type} [Finite Y] [Nonempty Y] {B : Env Y} {pr : Y → X} {α : Type} [Finite α]
variable {c : Cut} {f : X → α → 𝓞 K} {y : Y → α → 𝓞 K} {a b δ : ℝ}

lemma Shadow.warm {t : Test K (A.prod (Env.atom c.J Y))}
    (h : Shadow c H f Prod.fst (fun z => y z.2) t) (hf : A.Typed c.I f)
    (hy : Function.Injective y) : Warmth Prod.fst t H := by
  intro v κ L s hs d _ he W z hz hp
  have ha := hz.assigns
  have ht := (World.assigns_atom.mp (World.assigns_prod.mp ha).2).1
  have hv : W.At (up d) (fun i w => y (z i w).2) := by
    apply World.at_pi.mpr
    intro j
    let x : W.Val (fun _ => 𝓞 K) := fun i w => f (z i w).1 j
    let v' : W.Val (fun _ => 𝓞 K) := fun i w => y (z i w).2 j
    have hm : W.HasTapMod c d 0 x :=
      World.hasTapMod_of_at
        (ha.typed (.of_forall fun _ => (hf.comp Env.local_fst).post fun x => x j))
        (ha.zero.map fun _ z => f z.1 j) (hp.map fun _ x => f x j) (by simp)
    have hx : W.HasTapMod c d 0 (x-v') := (h.sees L hs W z hz j).mono he
    have hh := hm.sub hx
    rw [sub_sub_cancel] at hh
    exact hh.at_exact (ht.map fun _ z => y z j)
  exact hp.pair (hv.of_factors (.of_forall fun _ _ _ h => hy h))

omit [Finite X] [Nonempty X] [Finite α] in
lemma Shadow.lower {t : Test K B} (h : Shadow c (H+d) f pr y t) (hd : 0 ≤ d) (ht : t.Taps) :
    Shadow c H f pr y (lowerBy d t) := by
  constructor
  intro v κ L s hs W z hz j
  have hv := h.sees L hs _ _ (lower_transfer ht L (mul_nonneg hs hd) W z hz) j
  have hu := hv.shift (t:=-(s*d)) (by
    rw [up_neg,neg_neg,World.shift_at,sub_self]
    exact hz.assigns.zero.map (fun _ z => f (pr z) j - y z j))
  rw [up_neg,World.shift_shift,add_neg_cancel,World.shift_zero,mul_add,add_neg_cancel_right] at hu
  exact hu

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Intersecting two end cuts gives a finite shadow on the desired output interval.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus ProbeCalculus.SectorTap
variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {v : FinPlace K} {κ : ℝ} {I J T : Sector} {p q : Plane} {s d ε H : ℝ}
variable {Y : Type} [Finite Y] [Nonempty Y] {B : Env Y} {pr : Y → X} {α : Type} [Finite α]
variable {c : Cut} {f : X → α → 𝓞 K} {y : Y → α → 𝓞 K} {a b δ : ℝ}
variable {S : Type} [Finite S] {r : α → ℝ} {ℓ D R : ℝ}

lemma double_cut (b : Module.Basis S ℤ (𝓞 K))
    (hD : c.I.hi - c.I.lo ≤ D)
    (hH : 0 ≤ H) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ)
    (hf : A.Typed c.I f) (hr : ∀ j, 0 ≤ r j) (hub : ∀ j, r j ≤ R)
    (hx : ∀ x j i, |(b.equivFun (f x j) i : ℝ)| ≤ exp (r j)) :
    ∃ (t : Test K ((A.prod (Env.atom ⟨c.J.lo,c.I.hi,
          c.J.lt.trans_le (Sector.le_iff.mp c.le).2⟩ (Box S (fun j => r j + ℓ)))).prod
        (Env.atom c.J (Box S (fun j => r j + ℓ + ℓ))))) (l u : ℝ),
      Attach A (Prod.fst ∘ Prod.fst) t l u ∧ u-l ≤ 2 * levy (Nat.card (α × S)) H D R ℓ ∧
      Warmth (Prod.fst ∘ Prod.fst) t H ∧
      Shadow c H f (Prod.fst ∘ Prod.fst) (fun z => z.2.val b) t := by
  obtain ⟨hl,hh⟩ := Sector.le_iff.mp c.le
  let T : Sector := ⟨c.J.lo,c.I.hi,c.J.lt.trans_le hh⟩
  have ho : T ≤ c.I := Sector.le_iff.mpr ⟨hl,le_rfl⟩
  have hi : c.J ≤ T := Sector.le_iff.mpr ⟨le_rfl,hh⟩
  obtain ⟨t₁,l₁,u₁,k₁,hu₁,s₁⟩ := shadow_one (c:=⟨c.I,T,ho⟩) b le_rfl ho le_rfl (.inr rfl)
    hD hH hR hℓ hf hr (fun j => by linarith [hub j]) hx
  let g (z : X × Box S (fun j => r j + ℓ)) := z.2.val b
  have hg : (A.prod (Env.atom T _)).Typed T g := by
    intro z z' h
    unfold g
    rw [h.2 le_rfl]
  have hD' : T.hi - T.lo ≤ D := (sub_le_sub_left hl _).trans hD
  obtain ⟨t₂,l₂,u₂,k₂,hu₂,s₂⟩ := shadow_one (c:=⟨T,c.J,hi⟩) (r:=fun j => r j + ℓ)
    b le_rfl hi le_rfl (.inl rfl) hD' hH hR hℓ hg
    (fun j => add_nonneg (hr j) hℓ) (fun j => by linarith [hub j])
    (fun z j i => z.2.val_bound b j i)
  refine ⟨_,_,_,k₁.comp k₂,by linarith,
    Warmth.comp (s₁.warm hf (Box.val_injective b)) (s₂.warm hg (Box.val_injective b)) k₂.loc,⟨?_⟩⟩
  intro v κ L s hs W z hz j
  obtain ⟨ha,hb⟩ := k₂.split L hz
  have hu := s₂.sees L hs W z hb j
  refine (((s₁.sees L hs W _ ha j).subtest hi).add
    (hu.change (c':=c) (hu.typed.mono ho) le_rfl)).congr <|
    .of_forall fun _ => funext fun _ => ?_
  exact sub_add_sub_cancel _ _ _

end OrderTriple.Tree
end
