import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC03ext5d

/- Reflection of tensor compatibility along strong maps.
   Based on the statement and mathematical setting of OpenAI math, family 386,
   commit 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
   BSD/RADCOM/C03/Strong/ReflectTilt and C03/Slope/StrongTilt.
   We pass from finite penalties to flag pairings by integration in
   the uniform norm, simultaneously on the two spaces of cuts. -/

noncomputable section
namespace Conjectures.Bsd.TiltReflection
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.ShaFiniteness Conjectures.Bsd.SeedC03.HeckeWeil.AR
open MeasureTheory
open scoped Topology

section Maps
variable {C D : Sheet} (G : C.Map D) [G.Total]

lemma dom (X : C.Ob) : G.Dom X := Map.Total.all X

lemma cutFull [G.PP] (X : C.Ob) : G.cut X.full = (G.ob X).full :=
  Map.PP.full X (dom G X)

omit [G.Total] in
lemma cutMono [G.PP] : Monotone G.cut := by
  intro x y h
  rw [← sup_eq_right]
  exact (Map.PP.sup (F := G) x y).symm.trans (congrArg G.cut (sup_eq_right.mpr h))

lemma cutIm [G.PP] (f : C.Arr) : G.cut f.im = (G.arr f).im := by
  have h : G.cut (f.map f.src.full) = (G.arr f).map (G.cut f.src.full) :=
    Map.PP.map f _ (dom G _) (dom G _) le_rfl
  rw [cutFull, ← G.src_arr] at h
  exact h

lemma cutKer [G.PP] (f : C.Arr) : G.cut f.ker = (G.arr f).ker := by
  have h : G.cut (f.comap ⊥) = (G.arr f).comap (G.cut ⊥) :=
    Map.PP.comap f _ (dom G _) (dom G _) bot_le
  have e : G.cut ⊥ = ⊥ := Map.PP.bot
  rw [e] at h
  exact h

lemma lenIm [C.Length] (f : C.Arr) (h : f.Mono) : len f.im = f.src.rk := by
  have p := f.len_map_add (U := f.src.full) le_rfl
  rw [show f.ker = ⊥ from h, inf_bot_eq, Cut.len_bot, add_zero] at p
  exact p

lemma cutLen [C.Reg] [C.Length] [D.Length] [G.PP]
    (hr : ∀ X, (G.ob X).rk = X.rk) {X : C.Ob} {U : C.Cut} (u : U ≤ X.full) :
    len (G.cut U) = len U := by
  let a := Reg.incl X U u
  have ha : a.Mono := Reg.incl_mono X U u
  have he : a.im = U := Reg.incl_im X U u
  have hb : (G.arr a).Mono := by
    change (G.arr a).ker = ⊥
    rw [← cutKer, show a.ker = ⊥ from ha]
    exact Map.PP.bot
  calc
    len (G.cut U) = len (G.cut a.im) := congrArg (fun Z => len (G.cut Z)) he.symm
    _ = len a.im := by rw [cutIm, lenIm _ hb, G.src_arr, hr, lenIm _ ha]
    _ = _ := congrArg len he

variable [C.Tensor] [D.Tensor] [G.Sym] [G.StrictMul]

lemma splitId (X Y : C.Ob) : G.split X Y = (G.ob X * G.ob Y).id :=
  Map.StrictMul.split_id X Y (dom G _) (dom G _)

lemma obMul (X Y : C.Ob) : G.ob (X * Y) = G.ob X * G.ob Y :=
  (G.splits.split_on X Y).src.symm.trans (congrArg Arr.src (splitId G X Y))

omit [C.Tensor] in
lemma compId (f : C.Arr) : f.comp f.src.id = f := by
  have h : f.run.comp (C.pr f.src) = f.run := AddMonoidHom.ext (C.src_rule f.good)
  change (⟨f.src, f.tgt, f.run.comp (C.pr f.src), _⟩ : C.Arr) = f
  cases f
  simp_all only

omit [C.Tensor] in
lemma idComp (f : C.Arr) : f.tgt.id.comp f = f := by
  have h : (C.pr f.tgt).comp f.run = f.run :=
    AddMonoidHom.ext (fun x => C.pr_self _ (C.tgt_rule f.good x))
  change (⟨f.src, f.tgt, (C.pr f.tgt).comp f.run, _⟩ : C.Arr) = f
  cases f
  simp_all only

lemma arrMul (f g : C.Arr) : G.arr (f * g) = G.arr f * G.arr g := by
  have h : (G.arr f * G.arr g).comp (G.split f.src g.src) =
      (G.split f.tgt g.tgt).comp (G.arr (f * g)) :=
    Map.Sym.natural f g (dom G _) (dom G _) (dom G _) (dom G _)
  have es : (G.arr f * G.arr g).src = G.ob f.src * G.ob g.src := by
    rw [Tensor.src_mul, G.src_arr, G.src_arr]
  have et : (G.arr (f * g)).tgt = G.ob f.tgt * G.ob g.tgt := by
    rw [G.tgt_arr, Tensor.tgt_mul, obMul]
  rw [splitId, splitId, ← es, ← et, compId, idComp] at h
  exact h.symm

lemma imMul [C.Rectangle] (f g : C.Arr) : (f * g).im = f.im * g.im := by
  unfold Arr.im
  rw [Tensor.src_mul, Rectangle.full_mul, Rectangle.map_mul le_rfl le_rfl]

lemma cutMul [C.Reg] [C.Rectangle] [D.Rectangle] [G.PP]
    {X Y : C.Ob} {U V : C.Cut} (u : U ≤ X.full) (v : V ≤ Y.full) :
    G.cut (U * V) = G.cut U * G.cut V := by
  have aux (f g : C.Arr) : G.cut (f.im * g.im) = G.cut f.im * G.cut g.im := by
    rw [← imMul, cutIm, arrMul, imMul, cutIm, cutIm]
  simpa only [Reg.incl_im] using aux (Reg.incl X U u) (Reg.incl Y V v)

end Maps

/- Increasing maps scaling length continuously transport filtrations.
For this step, no meet preservation is required. -/
section Scale
variable {L M : Type*} [RankLat L] [RankLat M] {g : L → M} {c : ℝ}

lemma lipScale (hc : 0 ≤ c) (hm : Monotone g) (he : ∀ a, len (g a) = c * len a) :
    LipschitzWith ⟨c, hc⟩ g := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  change dist _ _ ≤ c * dist a b
  rw [dist_eq_d1, dist_eq_d1, d1_eq_sub, d1_eq_sub, mul_sub, ← he, ← he]
  exact sub_le_sub (len_mono (sup_le (hm le_sup_left) (hm le_sup_right)))
    (len_mono (le_inf (hm inf_le_left) (hm inf_le_right)))

lemma filScale (hc : 0 ≤ c) (hm : Monotone g) (ht : g ⊤ = ⊤)
    (he : ∀ a, len (g a) = c * len a) {u : ℝ → L} (hu : IsFil u) :
    IsFil (fun t => g (u t)) where
  anti := hm.comp_antitone hu.anti
  left t := (lipScale hc hm he).continuous.continuousAt.comp_continuousWithinAt (hu.left t)
  tail := by
    have top : total M = c * total L := by unfold total; rw [← he, ht]
    have eq (t : ℝ) : (1 + |t|) * tailLen (fun s => g (u s)) t =
        c * ((1 + |t|) * tailLen u t) := by
      rw [tailLen, tailLen, he, top]
      split <;> ring
    simp_rw [eq]
    exact hu.tail.const_mul c

end Scale

section Flags
variable {C D : Sheet} [C.Length] [D.Length] [C.Complete] [D.Complete]
    {U : C.Cut} {V : D.Cut}

lemma atPush {g : C.Cut → D.Cut} {c : ℝ} (hc : 0 ≤ c) (hm : Monotone g)
    (ht : g U = V) (he : ∀ a, a ≤ U → len (g a) = c * len a)
    (x : U.Flag) (t : ℝ) :
    (V.ofCuts fun s => g (x.atCut s)).atCut t = g (x.atCut t) := by
  let k : Set.Iic U → Set.Iic V := fun a => ⟨g a, (hm a.property).trans_eq ht⟩
  have hk : Monotone k := fun _ _ h => hm h
  have ek : k ⊤ = ⊤ := Subtype.ext ht
  have lk : ∀ a, len (k a) = c * len a := fun a => he a a.property
  have q : (fun s => V.bound (g (x.atCut s))) = (fun s => k (cut x s)) :=
    funext fun s => Subtype.ext (inf_eq_left.mpr ((hm (x.atCut_le s)).trans_eq ht))
  unfold Cut.ofCuts
  rw [q]
  exact congrArg Subtype.val (congrFun
    (cut_assemble (X := V.Flag) (filScale hc hk ek lk (isFil_cut x))) t)

section Cylinders
variable [C.Tensor] [C.Rectangle] [C.ProductLength] (X Y : C.Ob)

lemma leftCut (x : X.Flag) (t : ℝ) :
    (X.lFlag Y x).atCut t = x.atCut t * Y.full := by
  have hm : Monotone (fun a : C.Cut => a * Y.full) := by
    intro a b h
    exact sup_eq_right.mp ((Rectangle.sup_mul a b Y.full).symm.trans
      (congrArg (· * Y.full) (sup_eq_right.mpr h)))
  exact atPush Y.rk_nonneg hm (Rectangle.full_mul X Y).symm
    (fun _ h => (ProductLength.len_mul h (le_refl Y.full)).trans (mul_comm ..)) x t

lemma rightCut (y : Y.Flag) (t : ℝ) :
    (X.rFlag Y y).atCut t = X.full * y.atCut t := by
  have hm : Monotone (fun a : C.Cut => X.full * a) := by
    intro a b h
    exact sup_eq_right.mp ((Rectangle.mul_sup X.full a b).symm.trans
      (congrArg (X.full * ·) (sup_eq_right.mpr h)))
  exact atPush X.rk_nonneg hm (Rectangle.full_mul X Y).symm
    (fun _ h => ProductLength.len_mul (le_refl X.full) h) y t
end Cylinders

variable [C.Reg] (G : C.Map D) [G.Total] [G.PP] (hr : ∀ X, (G.ob X).rk = X.rk)
include hr

lemma mapCut (X : C.Ob) (x : X.Flag) (t : ℝ) :
    (G.flag X x).atCut t = G.cut (x.atCut t) :=
  atPush zero_le_one (cutMono G) (cutFull G X)
    (fun _ h => (cutLen G hr h).trans (one_mul _).symm) x t

end Flags

section Pairings
variable {C D : Sheet} [C.Length] [D.Length] [C.Complete] [D.Complete]
    [C.Reg] (G : C.Map D) [G.Total] [G.PP] (hr : ∀ X, (G.ob X).rk = X.rk)
    (X : C.Ob)

def subCut (a : Set.Iic X.full) : Set.Iic (G.ob X).full :=
  ⟨G.cut a, ((cutMono G) a.property).trans_eq (cutFull G X)⟩

omit [C.Length] [D.Length] [C.Complete] [D.Complete] [C.Reg] in
lemma subTop : subCut G X ⊤ = ⊤ := Subtype.ext (cutFull G X)

include hr

lemma cutFlag (x : X.Flag) (t : ℝ) :
    cut (G.flag X x) t = subCut G X (cut x t) :=
  Subtype.ext (mapCut G hr X x t)

omit [C.Complete] [D.Complete] in
lemma subInf (a b : Set.Iic X.full) :
    len (subCut G X a ⊓ subCut G X b) = len (a ⊓ b) := by
  change len (G.cut a ⊓ G.cut b) = len (a.val ⊓ b.val)
  have e : G.cut (a.val ⊓ b.val) = G.cut a ⊓ G.cut b :=
    Map.PP.inf _ _ (dom G X) a.property b.property
  rw [← e, cutLen G hr (inf_le_left.trans a.property)]

lemma pairByCuts (x : X.Flag) {y : X.Flag} {z : (G.ob X).Flag}
    (h : ∀ a : Set.Iic X.full, pair (ind (subCut G X a)) z = pair (ind a) y) :
    pair (G.flag X x) z = pair x y := by
  rw [← integral_layer_pair, ← integral_layer_pair x]
  congr 1
  funext t
  simp only [layer]
  rw [cutFlag G hr, h, ← subTop G X, h]

lemma pairFlag (x y : X.Flag) :
    pair (G.flag X x) (G.flag X y) = pair x y := by
  apply pairByCuts G hr
  intro a
  rw [pair_comm, pair_comm _ y]
  apply pairByCuts G hr
  intro b
  rw [pair_ind, pair_ind, subInf G hr]

lemma isoFlag : Isometry (G.flag X) := by
  apply Isometry.of_dist_eq
  intro x y
  have e : dist (G.flag X x) (G.flag X y) ^ 2 = dist x y ^ 2 := by
    rw [dist_sq_eq, dist_sq_eq, ← pair_self, ← pair_self (G.flag X y),
      pairFlag G hr, pairFlag G hr, pairFlag G hr, pair_self, pair_self]
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp e

lemma addFlag (x y : X.Flag) :
    G.flag X (cadd x y) = cadd (G.flag X x) (G.flag X y) := by
  rw [cadd_eq, cadd_eq, ← (isoFlag G hr X).map_chord]
  apply atCut_ext
  intro t
  have d {E : Sheet} [E.Length] [E.Complete] {U : E.Cut} (z : U.Flag) :
      (dil 2 z).atCut t = z.atCut (t / 2) :=
    congrArg Subtype.val (cut_dil (by norm_num : (0 : ℝ) < 2) z t)
  rw [mapCut G hr, d, d, mapCut G hr]

end Pairings

/- A layer can be tested on all cuts at once. Its norm is controlled
by the integrable tail of the flag, with no compactness assumption. -/
section Layers
open BoundedContinuousFunction
variable {L : Type*} [RankLat L]

abbrev Tests (T : Type*) [TopologicalSpace T] := BoundedContinuousFunction T ℝ

def kernel (a : L) : Tests L :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun z => len (a ⊓ z), continuous_len.comp (continuous_const.inf continuous_id)⟩
    (total L) fun x y => by
      change dist (len (a ⊓ x)) (len (a ⊓ y)) ≤ total L
      rw [Real.dist_eq, abs_sub_le_iff]
      exact ⟨(sub_le_self _ (len_nonneg _)).trans (len_le_total _),
        (sub_le_self _ (len_nonneg _)).trans (len_le_total _)⟩

lemma kernelAt (a z : L) : kernel a z = len (a ⊓ z) := rfl

lemma kernelDist (a b : L) : dist (kernel a) (kernel b) ≤ dist a b := by
  refine (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun z => ?_
  rw [kernelAt, kernelAt, Real.dist_eq, dist_eq_d1]
  exact (abs_sub_le_d1 _ _).trans (d1_inf_right_le a b z)

lemma kernelNorm (a : L) : ‖kernel a‖ ≤ len a := by
  refine (BoundedContinuousFunction.norm_le (len_nonneg _)).mpr fun z => ?_
  rw [kernelAt, Real.norm_eq_abs, abs_of_nonneg (len_nonneg _)]
  exact len_mono inf_le_left

variable {T : Type*} [Flags T]

def slice (x : T) (t : ℝ) : Tests (Obj T) :=
  kernel (cut x t) - if t ≤ 0 then kernel ⊤ else 0

lemma sliceDom (x : T) (t : ℝ) : ‖slice x t‖ ≤ ‖tailLen (cut x) t‖ := by
  rw [slice, tailLen, Real.norm_eq_abs]
  split
  · rw [← dist_eq_norm, abs_of_nonpos (sub_nonpos.mpr (len_le_total _)), neg_sub]
    exact (kernelDist _ _).trans_eq (dist_rank_of_le le_top)
  · rw [sub_zero, sub_zero, abs_of_nonneg (len_nonneg _)]
    exact kernelNorm _

lemma sliceInt (x : T) : Integrable (slice x) := by
  have k : Continuous (kernel : Obj T → Tests (Obj T)) :=
    (show LipschitzWith 1 (kernel : Obj T → Tests (Obj T)) from
      LipschitzWith.of_dist_le_mul fun a b => by simpa using kernelDist a b).continuous
  have m : StronglyMeasurable (slice x) :=
    (k.comp_stronglyMeasurable (measurable_cut x)).sub
      (stronglyMeasurable_const.ite measurableSet_Iic stronglyMeasurable_const)
  exact (integrable_tail x).mono m.aestronglyMeasurable (.of_forall (sliceDom x))

def totalTest (x : T) : Tests (Obj T) := ∫ t : ℝ, slice x t

lemma totalTestAt (x : T) (a : Obj T) :
    totalTest x a = pair x (ind a) := by
  let e := BoundedContinuousFunction.evalCLM (β := ℝ) ℝ a
  change e (∫ t : ℝ, slice x t) = _
  rw [← e.integral_comp_comm (sliceInt x), ← integral_layer_pair]
  congr 1
  funext t
  simp only [slice, layer, pair_ind]
  split <;> rw [map_sub]
  · rfl
  · rw [map_zero]; rfl

end Layers

/- Finite pressure tests consist of positive combinations of cuts and
an arbitrary multiple of the length function. -/
section Cone
variable {L E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : L → E) (b : E)

def testCone : ConvexCone ℝ E := by
  refine ⟨{x | ∃ (ι : Type) (_ : Fintype ι) (p : Pens ι L) (r : ℝ),
    p.Nonneg ∧ x = (∑ i, p.w i • k (p.tgt i)) + r • b}, ?_, ?_⟩
  · rintro c hc _ ⟨ι, inst, p, r, hp, rfl⟩
    refine ⟨ι, inst, p.scale c, c * r, fun i => mul_nonneg hc.le (hp i), ?_⟩
    simp only [smul_add, Finset.smul_sum, smul_smul, Pens.scale]
  · rintro _ ⟨ι, _, p, r, hp, rfl⟩ _ ⟨κ, _, q, s, hq, rfl⟩
    refine ⟨ι ⊕ κ, inferInstance, p.append q, r + s, ?_, ?_⟩
    · rintro (i|j)
      · exact hp i
      · exact hq j
    · rw [Fintype.sum_sum_type, add_smul]
      change _ = ((∑ i, p.w i • k (p.tgt i)) + (∑ j, q.w j • k (q.tgt j))) + _
      abel

lemma inConeLine (r : ℝ) : r • b ∈ testCone k b := by
  refine ⟨Empty, inferInstance, Pens.empty, r, (fun i => nomatch i), ?_⟩
  rw [Fintype.sum_empty, zero_add]

lemma inConePos (a : L) : k a ∈ testCone k b := by
  refine ⟨Unit, inferInstance, Pens.single 1 a, 0, fun _ => zero_le_one, ?_⟩
  rw [Fintype.sum_unique, zero_smul, add_zero]
  exact (one_smul ℝ _).symm

lemma coneIncl {K : ConvexCone ℝ E} {x : E} (h : x ∈ K) : x ∈ K.closure :=
  ConvexCone.mem_closure.mpr (subset_closure h)

lemma coneSum {K : ConvexCone ℝ E} (h0 : (0 : E) ∈ K)
    {ι : Type*} [Fintype ι] (f : ι → E) (h : ∀ i, f i ∈ K) : ∑ i, f i ∈ K := by
  classical
  suffices ∀ s : Finset ι, ∑ i ∈ s, f i ∈ K from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | @insert a s ha ih => rw [Finset.sum_insert ha]; exact K.add_mem (h a) ih

/-- A separating functional bounded above on a cone is nonpositive
on every ray, hence also on integrals of integrable families of rays. -/
lemma coneIntegral [CompleteSpace E] (K : ConvexCone ℝ E)
    (h0 : (0 : E) ∈ K) {f : ℝ → E} (hi : Integrable f) (h : ∀ t, f t ∈ K) :
    (∫ t, f t) ∈ K.closure := by
  by_contra hn
  obtain ⟨l, u, hb, hu⟩ := geometric_hahn_banach_closed_point
    K.convex.closure isClosed_closure (mt ConvexCone.mem_closure.mpr hn)
  have pu : 0 < u := by simpa using hb 0 (subset_closure h0)
  have hn' : ∀ t, l (f t) ≤ 0 := by
    intro t
    by_contra! ht
    have he := hb _ (subset_closure (K.smul_mem (div_pos pu ht) (h t)))
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ ht.ne'] at he
    exact (lt_irrefl u) he
  have he : l (∫ t, f t) ≤ 0 := by
    rw [← l.integral_comp_comm hi]
    exact integral_nonpos hn'
  exact (pu.trans hu).not_ge he

end Cone

section Pressure
open BoundedContinuousFunction
variable {C : Sheet} [C.Length] [C.Complete] (d : Deg C.Cut ℝ) (U : C.Cut)

def value (f : Tests (Set.Iic U)) (z : C.Cut) := d.deg z + f (U.bound z)

def pressure (f : Tests (Set.Iic U)) : ℝ :=
  sSup (value d U f '' {z | d.Reg z})

omit [C.Complete] in
lemma pressureBd (hb : ∃ c, ∀ ⦃z⦄, d.Reg z → d.deg z ≤ c)
    (f : Tests (Set.Iic U)) : BddAbove (value d U f '' {z | d.Reg z}) := by
  obtain ⟨c, hc⟩ := hb
  refine ⟨c + ‖f‖, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact add_le_add (hc hz) ((le_abs_self _).trans
    ((Real.norm_eq_abs _).symm.le.trans (norm_coe_le_norm f _)))

omit [C.Complete] in
lemma pressureLe (hne : ∃ z, d.Reg z) (hb : ∃ c, ∀ ⦃z⦄, d.Reg z → d.deg z ≤ c)
    (f g : Tests (Set.Iic U)) :
    pressure d U f - pressure d U g ≤ dist f g := by
  obtain ⟨w, hw⟩ := hne
  apply sub_le_iff_le_add.mpr
  apply csSup_le (Set.Nonempty.image _ ⟨w, hw⟩)
  rintro _ ⟨z, hz, rfl⟩
  have hu : value d U g z ≤ pressure d U g :=
    le_csSup (pressureBd d U hb g) ⟨z, hz, rfl⟩
  apply le_trans _ (add_le_add_right hu _)
  rw [← sub_le_iff_le_add, value, value, add_sub_add_left_eq_sub]
  have h := dist_coe_le_dist (f := f) (g := g) (U.bound z)
  rw [Real.dist_eq] at h
  exact (le_abs_self _).trans h

omit [C.Complete] in
lemma continuousPressure (hne : ∃ z, d.Reg z) (hb : ∃ c, ∀ ⦃z⦄, d.Reg z → d.deg z ≤ c) :
    Continuous (pressure d U) := by
  refine (show LipschitzWith 1 (pressure d U) from LipschitzWith.of_dist_le_mul ?_).continuous
  intro f g
  rw [Real.dist_eq, abs_sub_le_iff, NNReal.coe_one, one_mul]
  exact ⟨pressureLe d U hne hb f g, (pressureLe d U hne hb g f).trans_eq (dist_comm ..)⟩

omit [C.Length] [C.Complete] in
lemma boundVal {z : C.Cut} (hz : z ≤ U) : (U.bound z).val = z := inf_eq_left.mpr hz

lemma fullKernel {z : C.Cut} (hz : z ≤ U) : kernel ⊤ (U.bound z) = len z := by
  rw [kernelAt, top_inf_eq]
  exact congrArg len (boundVal U hz)

lemma pressureFinite (hl : ∀ ⦃z⦄, d.Reg z → z ≤ U)
    {ι : Type} [Fintype ι] {L : Type*} (p : Pens ι L) (f : L → Set.Iic U) (r : ℝ) :
    pressure d U ((∑ i, p.w i • kernel (f (p.tgt i))) + r • kernel ⊤) =
      d.P (p.map (fun a => (f a).val)) (p.mass + r) := by
  unfold pressure Deg.P Deg.H
  apply congrArg sSup
  refine Set.image_congr fun z hz => ?_
  have h := hl hz
  have aux (a : L) : kernel (f a) (U.bound z) = len (z ⊓ (f a).val) := by
    rw [kernelAt, inf_comm]
    change len ((U.bound z).val ⊓ (f a).val) = _
    rw [boundVal U h]
  simp only [value, add_apply, sum_apply, smul_apply, smul_eq_mul, aux, fullKernel U h,
    Deg.score, Deg.penalize, Pens.loss, Pens.map, Pens.mass, Function.comp_apply,
    mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

lemma pressureTilt {n : ℕ} (hl : ∀ ⦃z⦄, d.Reg z → z ≤ U)
    (x : Fin n → U.Flag) (t : ℝ) :
    pressure d U ((∑ i, totalTest (x i)) + (-t) • kernel ⊤) = (d.tilt x).H t := by
  unfold pressure Deg.H
  apply congrArg sSup
  refine Set.image_congr fun z hz => ?_
  have e (i : Fin n) : totalTest (x i) (U.bound z) = pair (x i) (indic (U.bound z)) :=
    totalTestAt (x i) (U.bound z)
  simp only [value, add_apply, sum_apply, e, smul_apply, smul_eq_mul,
    fullKernel U (hl hz), Deg.score, Deg.deg_tilt]
  ring

end Pressure

section Joint
variable {L M : Type*} [RankLat L] [RankLat M] (g : L → M)

def joint (a : L) : Tests L × Tests M := (kernel a, kernel (g a))

def along : ConvexCone ℝ (Tests L × Tests M) :=
  testCone (joint g) (kernel ⊤, kernel ⊤)

lemma alongLine (r : ℝ) : r • (kernel ⊤, kernel ⊤) ∈ along g :=
  inConeLine (joint g) _ r

lemma alongZero : (0 : Tests L × Tests M) ∈ along g := by
  simpa using alongLine g 0

end Joint

section Integration
variable {T S : Type*} [Flags T] [Flags S] (g : Obj T → Obj S)

lemma jointSlice (x : T) (y : S) (h : ∀ t, cut y t = g (cut x t)) (t : ℝ) :
    (slice x t, slice y t) ∈ along g := by
  have k : joint g (cut x t) ∈ along g := inConePos _ _ _
  unfold slice
  rw [h]
  split
  · have ht := (along g).add_mem k (alongLine g (-1))
    let z : Tests (Obj T) × Tests (Obj S) := (kernel ⊤, kernel ⊤)
    have hn : (-1 : ℝ) • z = -z := neg_one_smul ℝ z
    have hs : joint g (cut x t) - z ∈ along g := by
      rw [sub_eq_add_neg, ← hn]
      exact ht
    exact hs
  · rw [sub_zero, sub_zero]
    exact k

lemma jointIntegral (x : T) (y : S) (h : ∀ t, cut y t = g (cut x t)) :
    (totalTest x, totalTest y) ∈ (along g).closure := by
  have hi := (sliceInt x).prodMk (sliceInt y)
  have e : (∫ t, (slice x t, slice y t)) = (totalTest x, totalTest y) :=
    Prod.ext ((ContinuousLinearMap.fst ℝ _ _).integral_comp_comm hi).symm
      ((ContinuousLinearMap.snd ℝ _ _).integral_comp_comm hi).symm
  rw [← e]
  exact coneIntegral (along g) (alongZero g) hi (jointSlice g x y h)

lemma jointTilt {n : ℕ} (x : Fin n → T) (y : Fin n → S)
    (h : ∀ i t, cut (y i) t = g (cut (x i) t)) (t : ℝ) :
    ((∑ i, totalTest (x i)) + (-t) • kernel ⊤,
      (∑ i, totalTest (y i)) + (-t) • kernel ⊤) ∈ (along g).closure := by
  have hs := coneSum (coneIncl (alongZero g)) (fun i => (totalTest (x i), totalTest (y i)))
    (fun i => jointIntegral g (x i) (y i) (h i))
  have he : (∑ i, (totalTest (x i), totalTest (y i))) =
      (∑ i, totalTest (x i), ∑ i, totalTest (y i)) := Prod.ext Prod.fst_sum Prod.snd_sum
  rw [he] at hs
  exact (along g).closure.add_mem hs (coneIncl (alongLine g (-t)))

end Integration

section Continuity
variable {C D : Sheet} [C.Length] [C.Complete] [D.Length] [D.Complete]
  {U : C.Cut} {V : D.Cut} {d : Deg C.Cut ℝ} {e : Deg D.Cut ℝ}

omit [C.Complete] in
lemma reindexPressure {ι κ : Type} [Fintype ι] [Fintype κ] (p : Pens ι C.Cut) (t : ℝ)
    (a : κ ≃ ι) : d.P (p.reindex a) t = d.P p t := by
  unfold Deg.P Deg.H
  apply congrArg sSup
  refine Set.image_congr fun z _ => ?_
  have hl : (p.reindex a).loss z = p.loss z :=
    a.sum_comp (fun i => p.w i * (len z - len (z ⊓ p.tgt i)))
  simp only [Deg.score, Deg.penalize, hl]

/-- Transport of pressure on finite cut tests extends to every tilt. -/
lemma liftPressure (g : Set.Iic U → Set.Iic V)
    (hd : ∀ ⦃z⦄, d.Reg z → z ≤ U) (he : ∀ ⦃z⦄, e.Reg z → z ≤ V)
    (cd : Continuous (pressure d U)) (ce : Continuous (pressure e V))
    (hp : ∀ {ι : Type} [Fintype ι] (p : Pens ι (Set.Iic U)), p.Nonneg → ∀ r : ℝ,
      e.P (p.map (fun a => (g a).val)) r = d.P (p.map Subtype.val) r)
    {n : ℕ} (x : Fin n → U.Flag) (y : Fin n → V.Flag)
    (h : ∀ i t, cut (y i) t = g (cut (x i) t)) :
    (e.tilt y).slope = (d.tilt x).slope := by
  have closed : IsClosed {p : Tests (Set.Iic U) × Tests (Set.Iic V) |
      pressure e V p.2 = pressure d U p.1} :=
    isClosed_eq (ce.comp continuous_snd) (cd.comp continuous_fst)
  have sub : (↑(along g) : Set (Tests (Set.Iic U) × Tests (Set.Iic V))) ⊆ {p | pressure e V p.2 = pressure d U p.1} := by
    rintro _ ⟨ι, inst, p, r, hn, rfl⟩
    simp only [Set.mem_ofPred_eq, Prod.snd_add, Prod.fst_add, Prod.snd_sum, Prod.fst_sum,
      Prod.smul_snd, Prod.smul_fst, joint]
    exact (pressureFinite e V he p g r).trans
      ((hp p hn (p.mass + r)).trans (pressureFinite d U hd p id r).symm)
  have aux (t : ℝ) : (e.tilt y).H t = (d.tilt x).H t := by
    rw [← pressureTilt e V he y t, ← pressureTilt d U hd x t]
    exact closure_minimal sub closed (ConvexCone.mem_closure.mp (jointTilt (T := U.Flag) (S := V.Flag) g x y h t))
  unfold Deg.slope
  rw [funext aux]

end Continuity

section Strong
variable {W V : Coh} [W.Metric] [V.Metric] {A : W.C.Ob} {X : W.G.Ob}

omit [W.Metric] in
lemma domBound (e : W.η.ob A = X) ⦃z⦄ (hz : (W.D A).Reg z) :
    z ≤ X.full := by
  subst X
  exact (show W.Reg A z from hz).le

lemma bundleContinuous (ha : W.Bundle A) (X : W.G.Ob) :
    Continuous (pressure (W.D A) X.full) := by
  have h : W.Reg A (W.η.ob A).full :=
    ⟨⟨ha, le_rfl⟩, A.full, le_rfl, cutFull W.η A⟩
  exact continuousPressure _ _ ⟨_, h⟩ (Coh.Metric.bdd ha)

variable [W.Strict] [V.Strict] (F : W.Strong V)

omit [W.Metric] [V.Metric] in
lemma strongFinite (ha : W.Bundle A) (e : W.η.ob A = X)
    {ι : Type} [Fintype ι] (p : Pens ι (Set.Iic X.full)) (hp : p.Nonneg) (r : ℝ) :
    (V.D (F.c.ob A)).P (p.map (fun a => (subCut F.g X a).val)) r =
      (W.D A).P (p.map Subtype.val) r := by
  subst X
  let a := (Fintype.equivFin ι).symm
  let q := p.map Subtype.val
  rw [← reindexPressure _ _ a, ← reindexPressure (d := W.D A) _ _ a]
  exact F.P_fin ha (q.reindex a) r (fun i => hp (a i)) (fun i => (p.tgt (a i)).property)

lemma strongSlope (ha : W.Bundle A) (e : W.η.ob A = X) {n : ℕ} (x : Fin n → X.Flag) :
    ((V.D (F.c.ob A)).tilt (fun i => F.g.flag X (x i))).slope =
      ((W.D A).tilt x).slope := by
  have h : V.η.ob (F.c.ob A) = F.g.ob X := (F.eta_ob A).trans (congrArg F.g.ob e)
  exact liftPressure (subCut F.g X) (domBound e) (domBound h)
    (bundleContinuous ha X) (bundleContinuous (F.bundle ha) (F.g.ob X))
    (strongFinite F ha e) x _ (fun i => cutFlag F.g F.rk X (x i))

end Strong

section Tensor
variable {C : Sheet} [C.Length] [C.Complete]

lemma sameTilt (d : Deg C.Cut ℝ) {U V : C.Ob} {n : ℕ}
    {x y : Fin n → U.Flag} {x' y' : Fin n → V.Flag}
    (e : U = V)
    (hx : ∀ i t, (x i).atCut t = (x' i).atCut t)
    (hy : ∀ i t, (y i).atCut t = (y' i).atCut t) :
    d.tilt (fun i => cadd (x i) (y i)) = d.tilt (fun i => cadd (x' i) (y' i)) := by
  subst V
  have ex : x = x' := funext fun i => atCut_ext (hx i)
  have ey : y = y' := funext fun i => atCut_ext (hy i)
  rw [ex, ey]

variable {W V : Coh} [W.Metric] [V.Metric] [W.Strict] [V.Strict]

lemma tensorTilt (F : W.Strong V) (d : Deg V.G.Cut ℝ) (X Y : W.G.Ob)
    {n : ℕ} (x : Fin n → X.Flag) (y : Fin n → Y.Flag) :
    d.tilt (fun i => F.g.flag (X * Y) (X.tensorFlag Y (x i) (y i))) =
      d.tilt (fun i => (F.g.ob X).tensorFlag (F.g.ob Y)
        (F.g.flag X (x i)) (F.g.flag Y (y i))) := by
  simp only [Ob.tensorFlag, addFlag F.g F.rk]
  apply sameTilt d (obMul F.g X Y)
  · intro i t
    rw [mapCut F.g F.rk, leftCut, leftCut, mapCut F.g F.rk,
      cutMul F.g ((x i).atCut_le t) le_rfl, cutFull]
  · intro i t
    rw [mapCut F.g F.rk, rightCut, rightCut, mapCut F.g F.rk,
      cutMul F.g le_rfl ((y i).atCut_le t), cutFull]

omit [V.Strict] in
lemma mulAt [V.TiltCompat] {A B : V.C.Ob} {X Y : V.G.Ob}
    (ha : V.Bundle A) (hb : V.Bundle B) (e : V.η.ob A = X) (f : V.η.ob B = Y)
    {n : ℕ} (x : Fin n → X.Flag) (y : Fin n → Y.Flag) :
    ((V.D (A * B)).tilt (fun i => X.tensorFlag Y (x i) (y i))).slope =
      ((V.D A).tilt x).slope * ((V.D B).tilt y).slope := by
  subst X Y
  exact Coh.TiltCompat.mul ha hb x y

end Tensor

end Conjectures.Bsd.TiltReflection
end

open Conjectures.Bsd.TiltReflection

theorem Conjectures.Bsd.ClosureTiltStrongReflect : (∀ {W V : Conjectures.Bsd.SeedC03.Coh} [W.Strict] [V.Strict] [W.Metric] [V.Metric] [V.TiltCompat] (F : W.Strong V), W.TiltCompat) := by
  intro W V _ _ _ _ _ F
  constructor
  intro A B ha hb n x y
  rw [← strongSlope F (ha.mul hb) (obMul W.η A B),
    ← strongSlope F ha rfl, ← strongSlope F hb rfl, obMul F.c,
    tensorTilt F]
  exact mulAt (F.bundle ha) (F.bundle hb) (F.eta_ob A) (F.eta_ob B) _ _
