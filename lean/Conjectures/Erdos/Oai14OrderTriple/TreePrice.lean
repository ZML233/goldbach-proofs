import Conjectures.Erdos.Oai14OrderTriple.TreeDigits2

/-
SPDX-License-Identifier: Apache-2.0
Standalone upper cost for the difference between two lists of input letters.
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
variable {η : ℝ} {T l r : Layout}
variable {U : Fan η T I} {P : Board L F T I n}
variable {c z δ ε : ℝ}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}

def letters (L : Series u) (A : Env X) (T : Layout) (n : ℕ)
    (f : T.Loc → X → ℕ → F) (a : T.Loc → ℕ → ℝ) : Bill L A :=
  univ.sup fun i => univ.sup fun j : Fin (T.count n i) =>
    Read.tap (up (a i j)) (fun _ x => f i x j)

omit [Field F] [Finite F] in
lemma sees_letters {x : W.Val (fun _ => X)} {f : T.Loc → X → ℕ → F} {a : T.Loc → ℕ → ℝ} :
    W.Sees (letters L A T n f a) x ↔ W.Assigns (fun _ => A) x ∧
      ∀ i j, j < T.count n i → W.At (up (a i j)) (fun k w => f i (x k w) j) := by
  rcases em (W.Assigns (fun _ => A) x) with h|h
  · simp only [letters,World.sees_finset_sup,h,true_and,World.sees_tap,mem_univ,
      forall_true_left,Fin.forall_iff]
  · exact iff_of_false (fun he => h he.assigns) (fun he => h he.1)

lemma letter_ub {f : X → F} (hf : A.Typed I f) (hh : 0 ≤ h) :
    (Read.tap (up h) (fun _ => f) : Bill L A).UB ⊥
      (Asymptotic.const u (I.mass * h * log (Nat.card F))) := by
  have h' := Probe.read_ub_bot (A:=fun _ => A) (f:=fun _ => f)
    (.of_forall fun _ => hf) (Probe.tap (up h) : Probe L I (fun _ => F))
  rw [Probe.read_tap (.of_forall fun _ => hf),← Probe.cost_read_id,
    Probe.read_tap (.of_forall fun _ => Env.typed_atom),Read.cost_tap_id_atom_up hh] at h'
  exact h'

lemma letters_ub {f : T.Loc → X → ℕ → F} {a : T.Loc → ℕ → ℝ}
    (hf : ∀ i j, A.Typed (U.tag i) (fun x => f i x j))
    (ha : ∀ i j, j < T.count n i → 0 ≤ a i j) :
    (letters L A T n f a).UB ⊥ (Asymptotic.const u (tariff T I F n a)) := by
  have h := Read.ub_finset_sup (L:=L) (A:=fun _ => A) (d:=univ)
    (fun i _ => Read.ub_finset_sup (d:=univ) (fun (j : Fin (T.count n i)) _ =>
      letter_ub (hf i j) (ha i j j.isLt)))
  simpa [letters,tariff,U.tag_mass,map_sum] using h

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Exchange a finite-field request for high taps on its actual source letters over any fixed background.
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
variable {η : ℝ} {T l r : Layout}
variable {U : Fan η T I} {P : Board L F T I n}
variable {c z δ ε : ℝ}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}

lemma exchange (hc : Circuit L F η U P) {f : T.Loc → X → ℕ → F}
    (hf : ∀ i j, A.Typed (U.tag i) (fun x => f i x j))
    (B O : Bill L A) (D : Bill L P.pin.env) (hH : 0 ≤ H)
    (ht : ∀ (W : World L) (x : W.Val (fun _ => X)) (y : W.Val (fun _ => P.pin.X)),
      W.Sees B x → W.Sees O x → W.Sees (P.pin.base H) y →
      (∀ v j, j < T.count n v → W.At (up H)
        ((fun k w => f v (x k w) j) - (fun k w => P.src v (y k w) j))) →
      W.Sees D y) :
    (B ⊔ letters L A T n f (fun _ _ => H)).cost + D.cost ≤
      (B ⊔ O).cost + (P.pin.base H).cost + Asymptotic.const u
        (tariff T I F n (fun _ _ => H)) := by
  let diff (v : T.Loc) (z : X × P.pin.X) (j : ℕ) := f v z.1 j - P.src v z.2 j
  have hd (v : T.Loc) (j : ℕ) :
      (A.prod P.pin.env).Typed (U.tag v) (fun z => diff v z j) :=
    fun _ _ e => congrArg₂ (· - ·) (hf v j e.1) (hc.typed v j e.2)
  let Z := (B ⊔ O).prod (P.pin.base H)
  let E := letters L (A.prod P.pin.env) T n diff (fun _ _ => H)
  have hub := ((letters_ub (U:=U) (f:=diff) (n:=n) (a:=fun _ _ => H) hd
    (fun _ _ _ => hH)).sup_left Z).cost
  rw [sup_bot_eq] at hub
  rw [← Read.prod_cost (B ⊔ O) (P.pin.base H)]
  refine le_trans ?_ hub
  have hs : D.right (fun _ => A) ≤ Z ⊔ E := by
    refine Read.le_iff.mpr fun W z hz => ?_
    obtain ⟨hZ,hE⟩ := World.sees_sup.mp hz
    obtain ⟨h₁,h₂⟩ := World.sees_prod.mp hZ
    obtain ⟨hb,ho⟩ := World.sees_sup.mp h₁
    exact World.sees_right.mpr ⟨hZ.assigns,ht W _ _ hb ho h₂ (sees_letters.mp hE).2⟩
  refine Read.cost_decouple hs (P.demand (fun _ _ => H)) ?_
  refine Read.le_iff.mpr fun W z hz => ?_
  obtain ⟨hZ,hy⟩ := World.sees_sup.mp hz
  obtain ⟨hZ,hE⟩ := World.sees_sup.mp hZ
  obtain ⟨h₁,h₂⟩ := World.sees_prod.mp hZ
  have hh := (P.sees_load _).mp (World.sees_sup.mpr ⟨h₂,(World.sees_right.mp hy).2⟩)
  refine World.sees_left.mpr ⟨hZ.assigns,World.sees_sup.mpr ⟨(World.sees_sup.mp h₁).1,
    sees_letters.mpr ⟨h₁.assigns,fun v j hj => ?_⟩⟩⟩
  have hm := (sees_letters.mp hE).2 v j hj
  exact (hm.add (hh.2 v j hj)).congr (.of_forall fun _ =>
    funext fun _ => sub_add_cancel _ _)

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
One set of input and output readings for each prime ideal of the batch.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open Width ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D : ℕ}
variable (R : Low K D) (i : R.ι) {m b q : ℕ}
variable [NeZero q]
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {c z δ ε : ℝ}
variable {η : ℝ} {T l r : Layout}
variable {U : Fan η T I} {P : Board L (R.k i) T I n}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {N : R.ι → ℕ}

structure Readout (K : Type) [Field K] (U : Fan η T I) (A : Env X) (q : ℕ) where
  src : T.Loc → X → Fin q → 𝓞 K
  out : X → Fin q → 𝓞 K
  typed (v : T.Loc) : A.Typed (U.tag v) (src v)

namespace Readout
variable (d : Readout K U A q)

def digitAt (v : T.Loc) (x : X) := splice R i (d.src v x)

def load (L : Series u) (N : R.ι → ℕ) (t z : ℝ) : Bill L A :=
  letters L A T (N i) (digitAt R i d) (pitch T (N i) t (-z))

def takeOut (L : Series u) (N : R.ι → ℕ) (t z : ℝ) : Bill L A :=
  univ.sup fun j : Fin (N i) => Read.tap (up (ramp t (-z) (N i) j))
    (fun _ x => splice R i (d.out x) j)

def allIn (L : Series u) (N : R.ι → ℕ) (t z : ℝ) : Bill L A :=
  univ.sup fun i => load R i d L N t z

def allOut (L : Series u) (N : R.ι → ℕ) (t z : ℝ) : Bill L A :=
  univ.sup fun i => takeOut R i d L N t z

def whole (N : R.ι → ℕ) (E : Bill L A) (t h z : ℝ) :=
  E ⊔ allIn R d L N t z ⊔ allOut R d L N (h+t) z

lemma sees_load {x : W.Val (fun _ => X)} :
    W.Sees (load R i d L N t z) x ↔ W.Assigns (fun _ => A) x ∧
      Receives R i W (fun v j w => d.src v (x j w)) (N i) t z := sees_letters

lemma sees_out {x : W.Val (fun _ => X)} (ha : W.Assigns (fun _ => A) x) :
    W.Sees (takeOut R i d L N t z) x ↔
      ReceivesOut R i W (fun j w => d.out (x j w)) (N i) t z := by
  simp only [takeOut,ReceivesOut,World.sees_finset_sup,ha,true_and,World.sees_tap,mem_univ,
    forall_true_left]

omit [Finite X] [Nonempty X] in
lemma typed_digit (v : T.Loc) (j : ℕ) :
    A.Typed (U.tag v) (fun x => d.digitAt R i v x j) :=
  fun _ _ e => congrArg (fun a => splice R i a j) (d.typed v e)

lemma take_out_mid {a b : ℝ} (he : a+b=2*z) :
    Read.Interp ((1:ℝ)/2) (d.takeOut R i L N t a) (d.takeOut R i L N t b)
      (d.takeOut R i L N t z) := by
  apply Read.interp_finset_sup
  intro j _
  apply Read.interp_tap
  apply thermal_mid
  unfold ramp
  rw [show b=2*z-a by linarith]
  ring

end Readout

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Convexity and price bounds for input and output tap lists.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open Width ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D : ℕ}
variable (R : Low K D) (i : R.ι) {m b q : ℕ}
variable [NeZero q]
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {c z δ ε : ℝ}
variable {η : ℝ} {T l r : Layout}
variable {U : Fan η T I} {P : Board L (R.k i) T I n}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {N : R.ι → ℕ}
namespace Readout
variable (d : Readout K U A q)
variable {E B : Bill L A}

lemma convex (N : R.ι → ℕ) (E : Bill L A) (t h z : ℝ) :
    (d.whole R N E t h z).cost + (d.whole R N E t h z).cost ≤
      (d.whole R N E t h 0).cost + (d.whole R N E t h (2*z)).cost := by
  apply midpoint_cost
  unfold whole allIn allOut load letters
  apply Read.Interp.sup
  · apply Read.Interp.sup (Read.interp_refl _ _)
    apply Read.interp_finset_sup
    intro i _
    apply Read.interp_finset_sup
    intro v _
    apply Read.interp_finset_sup
    intro j _
    apply Read.interp_tap
    apply thermal_mid
    unfold pitch ramp
    ring
  · apply Read.interp_finset_sup
    exact fun i _ => d.take_out_mid R i (zero_add _)

def feeIn (N : R.ι → ℕ) (I : Sector) (T : Layout) (t z : ℝ) :=
  ∑ i, tariff T I (R.k i) (N i) (pitch T (N i) t (-z))

lemma ub_in (ht : |z| ≤ t) :
    (d.allIn R L N t z).UB ⊥ (Asymptotic.const u (feeIn R N I T t z)) := by
  have h := Read.ub_finset_sup (L:=L) (A:=fun _ => A) (d:=univ)
    (fun i _ => letters_ub (U:=U) (d.typed_digit R i) (pitch_pos (n:=N i)
      (show |-z| ≤ t by rwa [abs_neg])))
  simpa [allIn,load,feeIn,map_sum] using h

lemma input_price (E : Bill L A) (ht : |z| ≤ t) :
    (E ⊔ d.allIn R L N t z).cost ≤ E.cost + Asymptotic.const u (feeIn R N I T t z) := by
  simpa using ((d.ub_in R ht (N:=N)).sup_left E).cost

def Works (E : Bill L A) (H : ℝ) :=
  ∀ (W : World L) (x : W.Val (fun _ => X)), W.Sees E x →
    Actual R W H U (fun v j w => d.src v (x j w)) (fun j w => d.out (x j w))

def Covers (N : R.ι → ℕ) :=
  ∀ {ι : Type} {u : Ultrafilter ι} {L : Series u} (W : World L)
    (x : W.Val (fun _ => X)) (s : ℝ), W.Sees (d.allIn R L N s 0) x →
      ∀ v, W.At (up s) (fun j w => d.src v (x j w))

lemma sees_all {x : W.Val (fun _ => X)} (ha : W.Assigns (fun _ => A) x) :
    W.Sees (d.allIn R L N t z) x ↔ ∀ i,
      Receives R i W (fun v j w => d.src v (x j w)) (N i) t z := by
  simp only [allIn,World.sees_finset_sup,ha,true_and,sees_load,mem_univ,forall_true_left]

end Readout

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Bound the cost of a tilted integral request by raising the leaf letters once.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open Width ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D : ℕ}
variable (R : Low K D) (i : R.ι) {m b q : ℕ}
variable [NeZero q]
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {c z δ ε : ℝ}
variable {η : ℝ} {T l r : Layout}
variable {U : Fan η T I} {P : Board L (R.k i) T I n}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {N : R.ι → ℕ}
namespace Readout
variable (d : Readout K U A q)
variable {E B : Bill L A}

structure Counts (T : Layout) (N : R.ι → ℕ) : Prop where
  div (i : R.ι) : 2^T.height ∣ N i

lemma gather (hd : d.Covers R N)
    (hz : ∀ i, δ*N i ≤ z) (hδ : 0 ≤ δ) {x : W.Val (fun _ => X)}
    (ha : W.Sees (d.allIn R L N t z) x) :
    ∀ v, W.At (up (t-z+δ)) (fun j w => d.src v (x j w)) := by
  refine hd W x _ ((d.sees_all R ha.assigns).mpr (fun i v j hj => ?_))
  have h := (d.sees_all R ha.assigns).mp ha i v j hj
  refine h.cool ?_
  simp only [temp_up,pitch,ramp,neg_zero,zero_mul,zero_div,add_zero]
  exact fun _ => pitch_low (a:=v) hδ (hz i) hj

lemma give_all (hc : Counts R T N) (hd : d.Covers R N) (hp : d.Works R E H)
    (hz : 0 ≤ z) (hh : 0 ≤ h) (hH : h+t+T.height*ε ≤ H)
    (hw : 2*η*H ≤ ε) (he : 0 ≤ ε) :
    d.whole R N E t h z ≤ E ⊔ d.allIn R L N (h+t+T.height*ε) z := by
  refine Read.le_iff.mpr fun W x hx => ?_
  obtain ⟨h₁,h₂⟩ := World.sees_sup.mp hx
  have h₃ := (d.sees_all R h₂.assigns).mp h₂
  have hall := d.gather R hd (δ:=0) (fun i => by simpa) le_rfl h₂
  simp only [add_zero] at hall
  refine World.sees_sup.mpr ⟨World.sees_sup.mpr ⟨h₁,(d.sees_all R h₁.assigns).mpr
    (fun i v j hj => (h₃ i v j hj).cool ?_)⟩,World.sees_finset_sup.mpr
      ⟨h₁.assigns,fun i _ => (d.sees_out R i h₁.assigns).mpr ?_⟩⟩
  · simp only [temp_up,pitch,ramp]
    intro
    linarith [show 0 ≤ (T.height:ℝ)*ε by positivity]
  · obtain ⟨P,hP⟩ := U.board L (R.k i) (hc.div i)
    by_cases hni : N i = 0
    · exact fun j => False.elim (Nat.not_lt_zero _ (j.isLt.trans_eq hni))
    exact run_high R i hP (Nat.pos_of_ne_zero hni) hz hH hw he (hp W _ h₁) (h₃ i) hall

lemma cost_high (hc : Counts R T N) (hd : d.Covers R N) (hp : d.Works R E H)
    (hz : 0 ≤ z) (ht : z ≤ t) (hh : 0 ≤ h) (hH : h+t+T.height*ε ≤ H)
    (hw : 2*η*H ≤ ε) (he : 0 ≤ ε) :
    (d.whole R N E t h z).cost ≤ E.cost + Asymptotic.const u
      (feeIn R N I T (h+t+T.height*ε) z) := by
  refine (Read.cost_mono (d.give_all R hc hd hp hz hh hH hw he)).trans (d.input_price R E ?_)
  rw [abs_of_nonneg hz]
  linarith [show 0 ≤ (T.height:ℝ)*ε by positivity]

end Readout

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Price of replacing the output of one place by its high input taps.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open Width ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D : ℕ}
variable (R : Low K D) (i : R.ι) {m b q : ℕ}
variable [NeZero q]
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {c z δ ε : ℝ}
variable {η : ℝ} {T l r : Layout}
variable {U : Fan η T I} {P : Board L (R.k i) T I n}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {N : R.ι → ℕ}
namespace Readout
variable (d : Readout K U A q)
variable {E B : Bill L A}

lemma pitch_flat (T : Layout) (n : ℕ) (c : ℝ) : pitch T n c 0 = fun _ _ => c := by
  funext i j
  simp [pitch,ramp]

def wage (T : Layout) (I : Sector) (F : Type) [Finite F] (η : ℝ) (n : ℕ) (h ε : ℝ) :=
  credit T I F η n h + credit T I F η n h -
    (h+T.height*ε) * I.mass * log (Nat.card F) * n

def toll (I : Sector) (T : Layout) (N : R.ι → ℕ) (η H t h z ε : ℝ) :=
  tariff T I (R.k i) (N i) (pitch T (N i) H 0) -
    tariff T I (R.k i) (N i) (pitch T (N i) t (-z)) - wage T I (R.k i) η (N i) h ε

lemma cost_trade {P : Board L (R.k i) T I (N i)}
    (hc : Circuit L (R.k i) η U P) (sat : Segre.Saturated L)
    (hH : 0 ≤ H) (hz : |z| ≤ t) (hh : 0 ≤ h)
    (hw : 2*η*(H+t) ≤ ε) (he : 0 ≤ ε)
    (hcap : h+t+|z|+T.height*ε ≤ H+t) (hh' : 3^T.height*h ≤ H)
    (ht : ∀ (W : World L) (x : W.Val (fun _ => X)) (y : W.Val (fun _ => P.pin.X)),
      W.Sees B x → W.Sees (d.takeOut R i L N (h+t) z) x → W.Sees (P.pin.base (H+t)) y →
      (∀ v j, j < T.count (N i) v → W.At (up (H+t))
        ((fun k w => d.digitAt R i v (x k w) j) - (fun k w => P.src v (y k w) j))) →
      W.Sees (P.request (H+t) (pitch T (N i) t (-z)) (ramp (h+t) (-z) (N i))) y) :
    (B ⊔ d.load R i L N (H+t) 0).cost ≤ (B ⊔ d.takeOut R i L N (h+t) z).cost +
      Asymptotic.const u (toll R i I T N η (H+t) t h z ε) := by
  have ht₀ := (abs_nonneg _).trans hz
  have h₀ := add_nonneg hH ht₀
  have hz' : |-z| ≤ t := by rwa [abs_neg]
  have hx := exchange hc (d.typed_digit R i) _ _ _ h₀ ht
  have hl := hc.net_lower sat hw he hz' hh (by rwa [abs_neg]) hh'
  unfold Board.net at hl
  rw [hc.load_price h₀ (pitch_pos hz')] at hl
  have hsum := add_le_add hx hl
  simp only [load,pitch_flat,toll,wage,neg_zero,
    map_sub,map_add] at hsum ⊢
  exact (show _ from (by
    apply le_of_sub_nonpos
    have h := sub_nonpos.mpr hsum
    convert h using 1
    abel))

end Readout

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Account for the tariff, including both interpolation steps and all places.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open Width ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D : ℕ}
variable (R : Low K D) (i : R.ι) {m b q : ℕ}
variable [NeZero q]
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {c z δ ε : ℝ}
variable {η : ℝ} {T l r : Layout}
variable {U : Fan η T I} {P : Board L (R.k i) T I n}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {N : R.ι → ℕ}
namespace Readout
variable (d : Readout K U A q)
variable {E B : Bill L A}

def volume (N : R.ι → ℕ) := ∑ i, log (Nat.card (R.k i)) * N i
def deficit (T : Layout) (N : R.ι → ℕ) (η : ℝ) :=
  ∑ i, log (Nat.card (R.k i)) * T.loss η (N i)
def earned (I : Sector) (T : Layout) (N : R.ι → ℕ) (η h ε : ℝ) :=
  I.mass * ((h-3*T.height*ε)*volume R N - 4*h*deficit R T N η)

lemma total_slots (v : T.Loc) (hn : 2^T.height ∣ n) :
    (T.count n v : ℝ) = T.share v * n := by
  have hv := (pow_dvd_pow (2:ℕ) (T.depth_le v)).trans hn
  have he := Nat.div_mul_cancel hv
  unfold Layout.count Layout.share
  rw [one_div,inv_pow,inv_mul_eq_div,eq_div_iff (by positivity)]
  exact_mod_cast he

lemma sum_slots (T : Layout) (hn : 2^T.height ∣ n) : ∑ v, (T.count n v : ℝ) = n := by
  simp only [fun v => total_slots v hn,← Finset.sum_mul,T.sum_share,one_mul]

lemma fee_flat (hc : Counts R T N) (t : ℝ) :
    feeIn R N I T t 0 = t * I.mass * volume R N := by
  unfold feeIn volume tariff
  simp only [neg_zero,pitch_flat,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.sum_mul,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_slots T (hc.div i)]
  ring

lemma fee_inner (hc : Counts R T N) :
    feeIn R N I T (h+t+T.height*ε) (2*z) + feeIn R N I T t 0 =
    2 * feeIn R N I T t z + (h+T.height*ε)*I.mass*volume R N := by
  unfold feeIn volume
  rw [← sum_add_distrib,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_slots T (hc.div i)] -- rewrite only the scalar total below
  unfold tariff
  rw [← sum_add_distrib,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  conv_rhs => rhs; rw [show (T.count (N i) v:ℝ) = ∑ _ : Fin (T.count (N i) v), (1:ℝ) by simp]
  rw [← sum_add_distrib,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold pitch ramp
  ring

end Readout

end OrderTriple.Tree
end
