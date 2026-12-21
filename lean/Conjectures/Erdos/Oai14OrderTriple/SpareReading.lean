import Conjectures.Erdos.Oai14OrderTriple.CommonSheet
import Conjectures.Erdos.Oai14OrderTriple.Polarized2
import Conjectures.Erdos.Oai14OrderTriple.Scales

/-
SPDX-License-Identifier: Apache-2.0
Arithmetic of the extra digits above a common initial segment.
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
def low (m : ℕ) [NeZero m] (x : 𝓞 K) :=
  ModO.rep (RingOfIntegers.basis K) (modO m x)

lemma cut_dvd (m : ℕ) [NeZero m] (x : 𝓞 K) : (m:𝓞 K) ∣ x-low m x := by
  rw [← modO_eq_zero,map_sub,low]
  simp

def dec (m : ℕ) [NeZero m] (x : 𝓞 K) : 𝓞 K := (cut_dvd m x).choose

variable [NeZero m] [NeZero l]

lemma cut_eq (x : 𝓞 K) : (m:𝓞 K) * dec m x = x-low m x :=
  (cut_dvd m x).choose_spec.symm

lemma cut_join (x : 𝓞 K) :
    modO (m*l) ((m:𝓞 K) * low l (dec m x) + low m x) = modO (m*l) x := by
  symm
  rw [← sub_eq_zero,← map_sub,modO_eq_zero,Nat.cast_mul]
  convert mul_dvd_mul_left (m:𝓞 K) (cut_dvd l (dec m x)) using 1
  rw [mul_sub,cut_eq]
  ring_nf

def digit (m : ℕ) [NeZero m] (l : ℕ) [NeZero l] (y : β → 𝓞 K) (j : β) :=
  modO l (dec m (y j))

def chunk (m : ℕ) [NeZero m] (y : β → 𝓞 K) (j : β) := modO m (y j)

end OrderTriple.Atlas
end

/-
SPDX-License-Identifier: Apache-2.0
A defect bound for completing a probe measured from a common positive level.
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
open ProbeCalculus.BProbe
open OrderTriple.Tree OAI.NumberTheory.Beal.WindowPrice
variable [NeZero m] [NeZero l] {y : W.Val (fun _ => β → 𝓞 K)}
omit [Fintype ι] [Fintype α]

variable {X : Type} [Finite X] [Nonempty X] {A' : Env X}
  {G : Type} [Finite G] [AddCommGroup G] {h : X → G}
  {R : Bill Z.series A'}

lemma shift_probe (hh : A'.Typed I h) (ht : 0 ≤ t)
    (Q : BProbe Z.series I (fun _ => G)) (hc : Q.Ceil t) :
    (Read.tap (up (d+t)) (fun _ => h) : Bill Z.series A').UB
      ((Q.raw.shift (up d)).read (fun _ => h))
      (Asymptotic.const Z.U (I.mass * (t * log (Nat.card G) - Q.cap))) := by
  have ha : ∀ᶠ (_ : Z.ι) in Z.U, A'.Typed I h := .of_forall fun _ => hh
  let F' : BProbe Z.series I (fun _ => G) := tap t
  have he := Probe.read_ub (A:=fun _ => A') (f:=fun _ => h) ha
    (F'.raw.shift (up d)) (Q.raw.shift (up d))
  rw [Probe.defect_shift,← scale_defect,defect_of_ge ((le_tap ht).mpr hc),cap_tap ht,
    scale_apply,raw_tap ht,Probe.shift_tap,add_comm (up t),← up_add,Probe.read_tap ha] at he
  exact he

lemma has_shifted {Q : Probe Z.series I (fun _ => G)} {x : W.Val (fun _ => G)}
    (h : (W.shift (-up d)).Has Q x) : W.Has (Q.shift (up d)) x := by
  have hh := (World.has_shift (a:=up d)).mpr h
  rwa [World.shift_shift,neg_add_cancel,World.shift_zero] at hh

end OrderTriple.Atlas
end

/-
SPDX-License-Identifier: Apache-2.0
Information on the high digits inherited from mixed rows after removing both prefixes.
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
open ProbeCalculus.BProbe
variable [NeZero m] [NeZero l] {y : W.Val (fun _ => β → 𝓞 K)}
omit [Fintype ι] [Fintype α]

def tailRow (m : ℕ) [NeZero m] (x : W.Val (fun _ => β → 𝓞 K)) :
    W.Val (fun _ => β → 𝓞 K) := fun i w j => dec m (x i w j)

def Knows (W : World Z.series) (x : W.Val (fun _ => β → 𝓞 K)) (m : ℕ) [NeZero m]
    (d t : ℝ) := W.At (up d) x ∧ W.At (up (d+t)) (fun i w => chunk m (x i w))

omit [Fintype β] in
lemma Knows.tail (hx : Knows W x m d t) :
    W.At (up d) (tailRow m x) := hx.1.map (fun _ y j => dec m (y j))

lemma Knows.joint (hx : Knows W x m d t) (hy : Knows W y m d t)
    (hr : ∀ j, r j ≤ t)
    (hf : ∀ j, W.At (up (d+r j)) (fun i w => (F *ᵥ (x+y) i w) j)) :
    ∀ j, W.At (up (d+r j)) (fun i w => (F *ᵥ (tailRow m x+tailRow m y) i w) j) := by
  intro j
  have hp := (hx.2.pair hy.2).cool (show ∀ s, temp s (up (d+r j)) ≤ temp s (up (d+t)) by simp [hr j])
  have he (i : Z.ι) (w : W.Ω) :
      (m:𝓞 K) * (F *ᵥ (tailRow m x+tailRow m y) i w) j =
        (F *ᵥ (x+y) i w) j - (F *ᵥ (fun k => low m (x i w k)+low m (y i w k))) j := by
    simp only [Matrix.mulVec,dotProduct,mul_sum,Pi.add_apply,tailRow,← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_left_comm,mul_add,cut_eq,cut_eq]
    ring
  refine ((hf j).pair hp).of_factors (.of_forall fun i w w' e => ?_)
  apply mul_left_cancel₀ (show (m:𝓞 K) ≠ 0 by exact_mod_cast NeZero.ne m)
  rcases Prod.mk.inj e with ⟨h₁,h₂⟩
  rcases Prod.mk.inj h₂ with ⟨h₂,h₃⟩
  rw [he,he,h₁]
  have h₄ : (fun k => low m (x i w k)+low m (y i w k)) =
      (fun k => low m (x i w' k)+low m (y i w' k)) := by
    funext k
    simp only [low]
    exact congrArg₂ (· + ·) (congrArg _ (congrFun h₂ k)) (congrArg _ (congrFun h₃ k))
  rw [h₄]

end OrderTriple.Atlas
end

/-
SPDX-License-Identifier: Apache-2.0
Two successive digit lists reconstruct the full residue vector.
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
open ProbeCalculus.BProbe
variable [NeZero m] [NeZero l] {y : W.Val (fun _ => β → 𝓞 K)}
omit [Fintype ι] [Fintype α]

omit [Fintype β] in
lemma at_chunk (hx : W.At (up d) (fun i w => chunk m (x i w)))
    (hy : W.At (up d) (fun i w => digit m l (x i w))) :
    W.At (up d) (fun i w => chunk (m*l) (x i w)) := by
  refine (hx.pair hy).of_factors (.of_forall fun i w w' h => ?_)
  rcases Prod.mk.inj h with ⟨h₁,h₂⟩
  funext j
  have h₃ : low m (x i w j) = low m (x i w' j) := congrArg (ModO.rep (RingOfIntegers.basis K)) (congrFun h₁ j)
  have h₄ : low l (dec m (x i w j)) = low l (dec m (x i w' j)) :=
    congrArg (ModO.rep (RingOfIntegers.basis K)) (congrFun h₂ j)
  unfold chunk
  rw [← cut_join (m:=m) (l:=l) (x i w j),h₃,h₄,cut_join]

lemma has_digit {Q : BProbe Z.series I (Residues K β l)} {n : ℕ} [NeZero n]
    (hn : l ∣ n) (hx : W.Typed I x) (hx' : W.At (up d) x)
    (hh : (W.shift (-up d)).Has Q.raw (fun i w => digit m l (x i w))) :
    (W.shift (-up d)).Has (Q.pull (reduceAll K β hn)).raw
      (fun i w => digit m n (x i w)) := by
  refine has_pull.mpr ⟨World.has_tap.mpr ⟨World.shift_typed.mpr
    (hx.map (fun _ => digit m n)),World.shift_at.mpr ?_⟩,?_⟩
  · rw [zero_sub,neg_neg]
    exact hx'.map (fun _ => digit m n)
  have he (i : Z.ι) (z : β → 𝓞 K) :
      reduceAll K β hn i (digit m n z) = digit m l z := funext fun _ => down_modO hn i _
  simpa only [he] using hh

end OrderTriple.Atlas
end

/-
SPDX-License-Identifier: Apache-2.0
Subtracting the common reading on the current signal from its value on the mixed rows.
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
open ProbeCalculus.BProbe
variable [NeZero m] [NeZero l] {y : W.Val (fun _ => β → 𝓞 K)}
omit [Fintype ι] [Fintype α]

omit [Fintype β] in
lemma Knows.served (hx : Knows W x m d t) (ht : W.Typed I x)
    (hs : served P f a e N Z I 1 (d+t) W x) :
    served P f a e N Z I (m:𝓞 K) (d+t) W (tailRow m x) := by
  intro b T hT hn i σ j hj k hk D hD
  have hh := hs hT hn i σ j hj k hk D hD
  simp only [one_mul] at hh
  have hp := Given.of_at (T:=T) (s:=(k,emb v σ)) (a:=a i σ j) (D:=D)
    (ht.map (fun _ y => low m (y (e j))))
    (hx.2.map (fun _ y => ModO.rep (RingOfIntegers.basis K) (y (e j))))
  simp only [tailRow,cut_eq]
  exact hh.sub hp

def Pays (W : World Z.series) (x : W.Val (fun _ => β → 𝓞 K))
    (m : ℕ) [NeZero m] (d : ℝ) (Q : BProbe Z.series I (Residues K β l)) :=
  (W.shift (-up d)).Has Q.raw (fun i w => digit m l (x i w))

lemma spare_digits (hx : Knows W x m d t) (hy : Knows W y m d t)
    (ht : W.Typed I x) (ht' : W.Typed I y) (hd : 0 ≤ d)
    (hs : served P f a e N Z I 1 (d+t) W x) (hr : ∀ j, r j ≤ t)
    (hf : ∀ j, W.At (up (d+r j)) (fun i w => (F *ᵥ (x+y) i w) j))
    {Q : BProbe Z.series I (Residues K β l)}
    (ho : ∀ (W : World Z.series) (x : W.Val (fun _ => β → 𝓞 K)),
      W.Typed I x → W.At (up d) x → sources P f a e N F r Z I (m:𝓞 K) d t W x →
        (W.shift (-up d)).Has Q.raw (fun i w j => modO l (x i w j))) :
    Pays W y m d Q := by
  have tx := ht.map (fun _ u j => dec m (u j))
  have ty := ht'.map (fun _ u j => dec m (u j))
  have ha := ho W (tailRow m x) tx hx.tail (.inl ⟨tx,hx.tail.cool (by simp [hd]),hx.served ht hs⟩)
  have hb := ho W (tailRow m x+tailRow m y) (tx.add ty) (hx.tail.add hy.tail)
    (.inr (hx.joint hy hr hf))
  have he : (fun i w j => modO l ((tailRow m x + tailRow m y) i w j)) -
      (fun i w j => modO l (tailRow m x i w j)) = fun i w => digit m l (y i w) := by
    funext i w j
    simp [tailRow,digit]
  unfold Pays
  rw [← he]
  exact hb.sub ha

end OrderTriple.Atlas
end

/-
SPDX-License-Identifier: Apache-2.0
Cost of completing one spare tuple with the mixed reading available on the product.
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
open ProbeCalculus.BProbe
variable [NeZero m] [NeZero l] {y : W.Val (fun _ => β → 𝓞 K)}
omit [Fintype ι] [Fintype α]
open OrderTriple.Tree OAI.NumberTheory.Beal.WindowPrice
variable {X Y : Type} [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]
    {A' : Env X} {B' : Env Y} {v' : X → β → 𝓞 K} {w' : Y → β → 𝓞 K}
    {R : Bill Z.series (A'.prod B')} {n : ℕ} [NeZero n]

def Crossed (P : Prism v.resPrime K) (f : ι → Band) (a : ι → Gal(K/ℚ) → α → ℕ)
    (e : α → β) (N : ℕ) (F : Matrix β β (𝓞 K)) (r : β → ℝ) (I : Sector)
    (m : ℕ) [NeZero m] (d t : ℝ) (R : Bill Z.series (A'.prod B'))
    (x : X → β → 𝓞 K) (y : Y → β → 𝓞 K) :=
  ∀ (W : World Z.series) (z : W.Val (fun _ => X × Y)), W.Sees R z →
    let x' := fun i w => x (z i w).1
    let y' := fun i w => y (z i w).2
    Knows W x' m d t ∧ Knows W y' m d t ∧ served P f a e N Z I 1 (d+t) W x' ∧
      ∀ j, W.At (up (d+r j)) (fun i w => (F *ᵥ (x'+y') i w) j)

def roomCost (K β : Type) [Field K] [NumberField K] [Fintype β] (n : ℕ) (t : ℝ) :=
  t * (Fintype.card β * (Module.finrank ℚ K * log n))

lemma one_exchange (hx : A'.Typed I v') (hy : B'.Typed I w')
    (hd : 0 ≤ d) (hu : 0 ≤ U) (ht : U ≤ t) (hr : ∀ j, r j ≤ t)
    (hn : l ∣ n) (he : Redeem I (sources P f a e N F r Z I (m:𝓞 K) d t) d U l z)
    (hc : Crossed P f a e N F r I m d t R v' w') :
    ∃ S : Bill Z.series B', S.right (fun _ => A') ≤ R ∧
      (Read.tap (up (d+t)) (fun _ y => digit m n (w' y)) : Bill Z.series B').UB S
        (Asymptotic.const Z.U (I.mass * (roomCost K β n t-z))) := by
  obtain ⟨Q,hQ,hz,ho⟩ := he
  let Q' := Q.pull (reduceAll K β hn)
  have hp : Q'.Ceil t := (hQ.pull hu _).mono ht
  have hb := shift_probe (d:=d) (hy.post (digit m n)) (hu.trans ht) Q' hp
  refine ⟨_,Read.le_iff.mpr ?_,hb.weaken ?_⟩
  · intro W u hu'
    obtain ⟨hk,hk',hs,hf⟩ := hc W u hu'
    obtain ⟨h₁,h₂⟩ := World.assigns_prod.mp hu'.assigns
    have ht₁ := h₁.typed (.of_forall fun _ => hx)
    have ht₂ := h₂.typed (.of_forall fun _ => hy)
    refine World.sees_right.mpr ⟨hu'.assigns,(World.sees_read
      (.of_forall fun _ => hy.post (digit m n))).mpr ⟨h₂,has_shifted ?_⟩⟩
    exact has_digit hn ht₂ hk'.1 (spare_digits hk hk' ht₁ ht₂ hd hs hr hf ho)
  · have hcap : Q'.cap = Q.cap := cap_pull _ _ (reduce_surj hn)
    rw [hcap,Nat.card_fun,ModO.card,Nat.card_eq_fintype_card,Nat.cast_pow,Nat.cast_pow,
      log_pow,log_pow]
    exact Asymptotic.const_le.mpr (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl hz) I.mass_pos.le)

end OrderTriple.Atlas
end

/-
SPDX-License-Identifier: Apache-2.0
Transporting common residue vectors across a priming matrix.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement OrderTriple.Atlas
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus OrderTriple.Polar Slips Bridge Matrix
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {A J : Type} [Fintype A] [Fintype J] [DecidableEq J] {u : J → ℝ}
  {P Q : A × J → Panel K q I} {M : Matrix A A (𝓞 K)}
  {B : Matrix J J (𝓞 K)} {d : A → ℝ} {x : W.Val (fun _ => Points P)}
variable [NeZero m]
def primed (P : A × J → Panel K q I) (M : Matrix A A (𝓞 K)) (a : A × Fin q)
    (x : Points P) := (input P M).out x a

lemma prime_residue (P : A × J → Panel K q I) (M : Matrix A A (𝓞 K))
    (a : A × Fin q) (x : Points P) (j : J) :
    chunk m (primed P M a x) j =
      ((M.map (modO m)) *ᵥ (fun b => modO m ((P (b,j)).out (x (b,j)) a.2))) a.1 := by
  simp only [chunk,primed,input_eq,map_sum,map_mul,mulVec,dotProduct,Matrix.map_apply]

lemma get_chunk (hp : W.Sees ((orders P m H).read Z) x) (M : Matrix A A (𝓞 K))
    (a : A × Fin q) :
    W.At (up H) (fun i w => chunk m (primed P M a (x i w))) := by
  rw [orders,pool_read] at hp
  have hp := sees_gather.mp hp
  rw [World.at_pi]
  intro j
  have he : W.At (up H) (fun i w b => modO m ((P (b,j)).out (x i w (b,j)) a.2)) :=
    World.at_pi.mpr fun b => World.at_pi.mp (prior_iff.mp (hp (b,j))).2 _
  simp only [prime_residue]
  exact he.map (fun _ y => ((M.map (modO m)) *ᵥ y) a.1)

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Reconstructing full prefixes in the original coordinates by unimodularity.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement OrderTriple.Atlas
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus OrderTriple.Polar Slips Bridge Matrix
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {A J : Type} [Fintype A] [Fintype J] [DecidableEq J] {u : J → ℝ}
  {P Q : A × J → Panel K q I} {M : Matrix A A (𝓞 K)}
  {B : Matrix J J (𝓞 K)} {d : A → ℝ} {x : W.Val (fun _ => Points P)}
variable [NeZero m] [NeZero n] [DecidableEq A]
lemma extend_orders (hm : IsUnit M)
    (hp : W.Sees ((orders P m H).read Z) x)
    (he : ∀ a, W.At (up H) (fun i w => digit m n (primed P M a (x i w)))) :
    W.Sees ((orders P (m*n) H).read Z) x := by
  have hh a := at_chunk (get_chunk hp M a) (he a)
  rw [orders,pool_read] at hp ⊢
  refine sees_gather.mpr fun ⟨b,j⟩ => prior_iff.mpr
    ⟨(prior_iff.mp (sees_gather.mp hp (b,j))).1,World.at_pi.mpr fun k => ?_⟩
  have hi : IsUnit (M.map (modO (m*n))) := hm.map (modO (K:=K) (m*n)).mapMatrix
  have ha : W.At (up H) (fun i w => (M.map (modO (m*n))) *ᵥ
      (fun b => modO (m*n) ((P (b,j)).out (x i w (b,j)) k))) := by
    rw [World.at_pi]
    intro i
    simpa only [prime_residue] using World.at_pi.mp (hh (i,k)) j
  exact ha.of_factors (.of_forall fun _ _ _ e =>
    congrFun (mulVec_injective_of_isUnit hi e) b)

lemma extend_prime (hm : IsUnit M)
    (hp : W.Sees ((primeTest P M 1 m H d 0).read Z) x)
    (he : ∀ a, W.At (up H) (fun i w => digit m n (primed P M a (x i w)))) :
    W.Sees ((primeTest P M 1 (m*n) H d 0).read Z) x := by
  rw [primeTest,← input_charge] at hp ⊢
  obtain ⟨hp,hr⟩ := World.sees_sup.mp hp
  exact World.sees_sup.mpr ⟨extend_orders hm hp he,hr⟩

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
The mixed matrix on the product of the two independent arrays.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus OrderTriple.Polar Slips Bridge Matrix
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {A J : Type} [Fintype A] [Fintype J] [DecidableEq J] {u : J → ℝ}
  {P Q : A × J → Panel K q I} {M : Matrix A A (𝓞 K)}
  {B : Matrix J J (𝓞 K)} {d : A → ℝ} {x : W.Val (fun _ => Points P)}
def together (Z : ScaledModel v κ) (P Q : A × J → Panel K q I) (M : Matrix A A (𝓞 K))
    (B : Matrix J J (𝓞 K)) (m : ℕ) (H : ℝ) (d : A → ℝ) (u : J → ℝ) :=
  ((orders P m H).read Z).prod ((primeTest Q M 1 m H d 0).read Z) ⊔
    (((input P M).both (input Q M)).act B).monitor Z.series (depthRow q d) u

lemma report_echo :
    (together Z P Q M B m H d u).cost ≤
      ((primeTest (join P Q) M (Reduction.echo B) m H d (Sum.elim u 0)).read Z).cost := by
  apply sep_cost
  intro W x hx
  rw [primeTest,← input_charge] at hx
  obtain ⟨hp,hy⟩ := World.sees_sup.mp hx
  obtain ⟨h₁,h₂⟩ := (joined_orders x).mp hp
  have hs := (ArrayOf.report.mp hy).2
  rw [together,primeTest,← input_charge]
  refine World.sees_sup.mpr ⟨World.sees_prod.mpr ⟨h₁,World.sees_sup.mpr
    ⟨h₂,ArrayOf.report.mpr ⟨h₂.assigns,fun a j => ?_⟩⟩⟩,ArrayOf.report.mpr
    ⟨hx.assigns.map (.of_forall fun _ => (sep_iso P Q).local),fun a j => ?_⟩⟩
  · convert hs a (.inr j) using 1 <;> try rfl
    funext i w
    simp only [ArrayOf.val,ArrayOf.act,Reduction.echo,right_block,nil,zero_add,ident,sep_right]
  convert hs a (.inl j) using 1 <;> try rfl
  funext i w
  simp only [ArrayOf.val,ArrayOf.act,Reduction.echo,left_block,sep_left,sep_right,
    ArrayOf.both,Pi.add_apply]
  exact mix_add _ _ _

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
All spare tuples together, without an independence assumption on the primed arrays.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement OrderTriple.Atlas
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus OrderTriple.Polar Slips Bridge Matrix
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {A J : Type} [Fintype A] [Fintype J] [DecidableEq J] {u : J → ℝ}
  {P Q : A × J → Panel K q I} {M : Matrix A A (𝓞 K)}
  {B : Matrix J J (𝓞 K)} {d : A → ℝ} {x : W.Val (fun _ => Points P)}
variable [NeZero m] [NeZero n] [DecidableEq A]
variable {R : Bill Z.series ((floorEnv P).prod (floorEnv Q))} {z : ℝ}

lemma sum_exchange (hm : IsUnit M)
    (hp : ((primeTest Q M 1 m H d 0).read Z).right (fun _ => floorEnv P) ≤ R)
    (he : ∀ a : A × Fin q, ∃ S : Bill Z.series (floorEnv Q),
      S.right (fun _ => floorEnv P) ≤ R ∧
      (Read.tap (up H) (fun _ y => digit m n (primed Q M a y)) : Bill Z.series (floorEnv Q)).UB S
        (Asymptotic.const Z.U (I.mass * (roomCost K J n (H-d a.1)-z)))) :
    ∃ S : Bill Z.series (floorEnv Q), S.right (fun _ => floorEnv P) ≤ R ∧
      ((primeTest Q M 1 (m*n) H d 0).read Z).cost ≤ S.cost +
        Asymptotic.const Z.U (∑ a : A × Fin q, I.mass * (roomCost K J n (H-d a.1)-z)) := by
  choose S hs hb using he
  have hu := (Read.ub_finset_sup (d:=univ) (fun a _ => hb a)).sup_left
    ((primeTest Q M 1 m H d 0).read Z)
  rw [map_sum]
  refine ⟨_,Read.le_iff.mpr ?_,le_trans (Read.cost_mono ?_) hu.cost⟩
  · intro W x hx
    obtain ⟨ha,ht⟩ := World.sees_right.mp ((Read.le_iff.mp hp) W x hx)
    refine World.sees_right.mpr ⟨ha,World.sees_sup.mpr ⟨ht,World.sees_finset_sup.mpr
      ⟨ht.assigns,fun a _ => ?_⟩⟩⟩
    exact (World.sees_right.mp (Read.le_iff.mp (hs a) W x hx)).2
  refine Read.le_iff.mpr fun W x hx => ?_
  obtain ⟨h₁,h₂⟩ := World.sees_sup.mp hx
  exact extend_prime hm h₁ fun a =>
    (World.sees_tap.mp ((World.sees_finset_sup.mp h₂).2 a (mem_univ _))).2

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Restriction to the current factor once the spare input is fixed.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement OrderTriple.Atlas
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus OrderTriple.Polar Slips Bridge Matrix
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {A J : Type} [Fintype A] [Fintype J] [DecidableEq J] {u : J → ℝ}
  {P Q : A × J → Panel K q I} {M : Matrix A A (𝓞 K)}
  {B : Matrix J J (𝓞 K)} {d : A → ℝ} {x : W.Val (fun _ => Points P)}
lemma left_ledger (hu : ∀ a j, d a + u j ≤ H) :
    ((primeTest P M B m H d u).read Z).left (fun _ => floorEnv Q) ≤
      together Z P Q M B m H d u ⊔
        (Read.tap (up H) (fun _ => id) : Bill Z.series (floorEnv Q)).right
          (fun _ => floorEnv P) := by
  refine Read.le_iff.mpr fun W x hx => ?_
  obtain ⟨ha,ht⟩ := World.sees_sup.mp hx
  obtain ⟨hp,hr⟩ := World.sees_sup.mp ha
  have he := (World.sees_prod.mp hp).1
  have hq := (World.sees_tap.mp (World.sees_right.mp ht).2).2
  rw [primeTest,← input_charge]
  refine World.sees_left.mpr ⟨ha.assigns,World.sees_sup.mpr ⟨he,ArrayOf.report.mpr
    ⟨he.assigns,fun a j => ?_⟩⟩⟩
  have hy := (ArrayOf.report.mp hr).2 a j
  have hz := (hq.map (fun _ y => ((input Q M).act B).out y a j)).cool
    (show ∀ s, temp s (up (depthRow q d a + u j)) ≤ temp s (up H) by
      simp [depthRow,hu a.1 j])
  convert hy.sub hz using 1
  funext i w
  simp [ArrayOf.val,ArrayOf.both,ArrayOf.act,enact,mix_add]

lemma right_ledger :
    ((primeTest Q M 1 m H d 0).read Z).right (fun _ => floorEnv P) ≤
      together Z P Q M B m H d u :=
  Read.le_iff.mpr fun _ _ hx => World.sees_right.mpr
    ⟨hx.assigns,(World.sees_prod.mp (World.sees_sup.mp hx).1).2⟩

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Both basal levels and the mixed literal rows over the product.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement OrderTriple.Atlas
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus OrderTriple.Polar Slips Bridge Matrix
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {A J : Type} [Fintype A] [Fintype J] [DecidableEq J] {u : J → ℝ}
  {P Q : A × J → Panel K q I} {M : Matrix A A (𝓞 K)}
  {B : Matrix J J (𝓞 K)} {d : A → ℝ} {x : W.Val (fun _ => Points P)}
variable {y : W.Val (fun _ => Points P × Points Q)}
    (hx : W.Sees (together Z P Q M B m H d u) y)

include hx in
lemma joint_rows (a : A × Fin q) (j : J) :
    W.At (up (d a.1 + u j)) (fun i w =>
      (B *ᵥ (primed P M a (y i w).1 + primed Q M a (y i w).2)) j) :=
  (ArrayOf.report.mp (World.sees_sup.mp hx).2).2 a j

include hx in
lemma both_floors (hb : IsUnit B) (hu : ∀ j, 0 ≤ u j) (a : A × Fin q) :
    W.At (up (d a.1)) (fun i w => primed P M a (y i w).1) ∧
    W.At (up (d a.1)) (fun i w => primed Q M a (y i w).2) := by
  have hp := (World.sees_prod.mp (World.sees_sup.mp hx).1).2
  rw [primeTest,← input_charge] at hp
  have hy : W.At (up (d a.1)) (fun i w => primed Q M a (y i w).2) := by
    rw [World.at_pi]
    intro j
    have ht := (ArrayOf.report.mp (World.sees_sup.mp hp).2).2 a j
    change W.At (up (d a.1 + 0)) (fun i w => enact (1 : Matrix J J (𝓞 K)) (primed Q M a (y i w).2) j) at ht
    simpa only [ident,add_zero] using ht
  have hs : W.At (up (d a.1)) (fun i w =>
      B *ᵥ (primed P M a (y i w).1 + primed Q M a (y i w).2)) :=
    World.at_pi.mpr fun j => (joint_rows hx a j).cool (by simp [hu j])
  refine ⟨(hs.pair hy).of_factors (.of_forall fun _ _ _ he => ?_),hy⟩
  obtain ⟨he,hf⟩ := Prod.mk.inj he
  exact add_right_cancel ((mulVec_injective_of_isUnit hb he).trans (congrArg (_ + ·) hf.symm))

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Decoupling the two independent factors with the spare extension charged only its unused length.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement OrderTriple.Atlas
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus OrderTriple.Polar Slips Bridge Matrix
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {A J : Type} [Fintype A] [Fintype J] [DecidableEq J] {u : J → ℝ}
  {P Q : A × J → Panel K q I} {M : Matrix A A (𝓞 K)}
  {B : Matrix J J (𝓞 K)} {d : A → ℝ} {x : W.Val (fun _ => Points P)}
def remainderCost (K J : Type) [Field K] [NumberField K] [Fintype J] (I : Sector) (q n : ℕ)
    (H : ℝ) (d : A → ℝ) (z : ℝ) :=
  ∑ a : A × Fin q, I.mass * (roomCost K J n (H-d a.1)-z)

variable [NeZero m] [NeZero n] [DecidableEq A] {z : ℝ}
lemma completion [Z.WindowLaws] (hm : IsUnit M) (hu : ∀ a j, d a + u j ≤ H)
    (he : ∀ a : A × Fin q, ∃ S : Bill Z.series (floorEnv Q),
      S.right (fun _ => floorEnv P) ≤ together Z P Q M B m H d u ∧
      (Read.tap (up H) (fun _ y => digit m n (primed Q M a y)) : Bill Z.series (floorEnv Q)).UB S
        (Asymptotic.const Z.U (I.mass * (roomCost K J n (H-d a.1)-z)))) :
    Z.testPrice.cost (primeTest P M B m H d u) + Z.testPrice.cost (primeTest Q M 1 (m*n) H d 0) ≤
      Z.testPrice.cost (primeTest (join P Q) M (Reduction.echo B) m H d (Sum.elim u 0)) +
        remainderCost K J I q n H d z := by
  obtain ⟨S,hS,hb⟩ := sum_exchange hm right_ledger he
  have ha := (Read.cost_decouple hS _ (left_ledger hu)).trans report_echo
  rw [← Asymptotic.const_le (u:=Z.U),map_add,map_add,Z.const_testPrice,Z.const_testPrice,
    Z.const_testPrice]
  exact (add_le_add le_rfl hb).trans (by rw [← add_assoc]; exact add_le_add ha le_rfl)

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Reduction to the two local hypotheses on each primed tuple.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement OrderTriple.Atlas
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus OrderTriple.Polar Slips Bridge Matrix
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {A J : Type} [Fintype A] [Fintype J] [DecidableEq J] {u : J → ℝ}
  {P Q : A × J → Panel K q I} {M : Matrix A A (𝓞 K)}
  {B : Matrix J J (𝓞 K)} {d : A → ℝ} {x : W.Val (fun _ => Points P)}
open Jets
variable {ι α : Type} {L : Prism v.resPrime K} {f : ι → Band}
    {a : ι → Gal(K/ℚ) → α → ℕ} {e : α → J} {N : ℕ} {U z : ℝ}
    [NeZero m] [NeZero n] {l : ℕ} [NeZero l]

def Current (L : Prism v.resPrime K) (f : ι → Band) (a : ι → Gal(K/ℚ) → α → ℕ)
    (e : α → J) (N : ℕ) (Z : ScaledModel v κ) (P : A × J → Panel K q I)
    (M : Matrix A A (𝓞 K)) (m : ℕ) (H : ℝ) :=
  ∀ (W : World Z.series) (x : W.Val (fun _ => Points P)), W.Sees ((orders P m H).read Z) x →
    ∀ i, served L f a e N Z I 1 H W (fun k w => primed P M i (x k w))

lemma Current.crossed (hc : Current L f a e N Z P M m H)
    (hb : IsUnit B) (hu : ∀ j, 0 ≤ u j) (i : A × Fin q) :
    Crossed L f a e N B u I m (d i.1) (H-d i.1) (together Z P Q M B m H d u)
      (primed P M i) (primed Q M i) := by
  intro W x hx
  obtain ⟨h₁,h₂⟩ := World.sees_prod.mp (World.sees_sup.mp hx).1
  rw [primeTest,← input_charge] at h₂
  have h₃ := (World.sees_sup.mp h₂).1
  obtain ⟨ha,hb'⟩ := both_floors hx hb hu i
  refine ⟨⟨ha,?_⟩,⟨hb',?_⟩,?_,joint_rows hx i⟩
  · rw [add_sub_cancel]
    exact get_chunk h₁ M i
  · rw [add_sub_cancel]
    exact get_chunk h₃ M i
  rw [add_sub_cancel]
  exact hc W _ h₁ i

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
The exchange inequality for a price system, prior to estimating the cost of the extended spare.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement OrderTriple.Atlas
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus OrderTriple.Polar Slips Bridge Matrix
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {A J : Type} [Fintype A] [Fintype J] [DecidableEq J] {u : J → ℝ}
  {P Q : A × J → Panel K q I} {M : Matrix A A (𝓞 K)}
  {B : Matrix J J (𝓞 K)} {d : A → ℝ} {x : W.Val (fun _ => Points P)}
open Jets
variable {ι α : Type} {L : Prism v.resPrime K} {f : ι → Band}
    {a : ι → Gal(K/ℚ) → α → ℕ} {e : α → J} {N : ℕ} {U z : ℝ}
    [NeZero m] [NeZero n] {l : ℕ} [NeZero l]

variable [DecidableEq A]
open Jets.Frame
lemma exchange_price (C : PriceSystem K) (pr : Profiles) (hk : 0 < κ)
    (hm : IsUnit M) (hb : IsUnit B) (hn : l ∣ n) (hU : 0 ≤ U)
    (hd : ∀ i, 0 ≤ d i ∧ U ≤ H-d i) (hu : ∀ j, 0 ≤ u j) (hw : ∀ i j, d i + u j ≤ H)
    (hc : ∀ Z : ScaledModel v κ, Current L f a e N Z P M m H)
    (he : ∀ (Z : ScaledModel v κ) (i : A),
      Redeem I (sources L f a e N B u Z I (m:𝓞 K) (d i) (H-d i)) (d i) U l z) :
    (C.W v κ).cost (primeTest P M B m H d u) +
      (C.W v κ).cost (primeTest Q M 1 (m*n) H d 0) ≤
      (C.W v κ).cost (primeTest (join P Q) M (Reduction.echo B) m H d (Sum.elim u 0)) +
        remainderCost K J I q n H d z := by
  refine TestPrice.transferLE (C.W_transfer v hk)
    (fun Y => Y.cost (primeTest P M B m H d u) + Y.cost (primeTest Q M 1 (m*n) H d 0))
    (fun Y => Y.cost (primeTest (join P Q) M (Reduction.echo B) m H d (Sum.elim u 0)) +
      remainderCost K J I q n H d z)
    ((TestPrice.Aff.cost _).add (.cost _)) ((TestPrice.Aff.cost _).add (.const _)) ?_
  intro Z
  let _ := pr.laws Z
  refine completion hm hw fun i => ?_
  have hx := one_exchange (A':=floorEnv P) (B':=floorEnv Q)
    ((input P M).typed.post fun x => x i) ((input Q M).typed.post fun y => y i)
    (hd i.1).1 hU (hd i.1).2 (fun j => le_sub_iff_add_le'.mpr (hw i.1 j))
    hn (he Z i.1) ((hc Z).crossed (Q:=Q) hb hu i)
  rw [add_sub_cancel] at hx
  exact hx

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Current markers on each original input supply the folded jets on transformed tuples.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement OrderTriple.Atlas
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus OrderTriple.Polar Slips Bridge Matrix
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {A J : Type} [Fintype A] [Fintype J] [DecidableEq J] {u : J → ℝ}
  {P Q : A × J → Panel K q I} {M : Matrix A A (𝓞 K)}
  {B : Matrix J J (𝓞 K)} {d : A → ℝ} {x : W.Val (fun _ => Points P)}
open Jets
variable {ι α : Type} {L : Prism v.resPrime K} {f : ι → Band}
    {a : ι → Gal(K/ℚ) → α → ℕ} {e : α → J} {N : ℕ} {U z : ℝ}
    [NeZero m] [NeZero n] {l : ℕ} [NeZero l]

omit [NeZero m] in
lemma current_of_supply {E : ι → Arc} (hf : ∀ i, folded v κ 0 (E i) = f i)
    (hs : ∀ (W : World Z.series) (x : W.Val (fun _ => Points P)),
      W.Sees ((orders P m H).read Z) x → ∀ i σ j, 0 < a i σ j → ∀ b k,
        Serves W I (E i) σ (a i σ j) N H
          (fun l w => (P (b,e j)).out (x l w (b,e j)) k)) :
    Current L f a e N Z P M m H := by
  intro W x hx y b T hT hn i σ j hj k hk D hD
  let X : A → W.Val (fun _ => 𝓞 K) := fun b l w => (P (b,e j)).out (x l w (b,e j)) y.2
  have ht : Serves W I (E i) σ (a i σ j) N H (∑ b, M y.1 b • X b) :=
    Serves.combine (fun b _ => hs W x hx i σ j hj b y.2)
  have he : (fun l w => (1 : 𝓞 K) * primed P M y (x l w) (e j)) =
      ∑ b, M y.1 b • X b := by
    funext l w
    simp [primed,input_eq,X,Finset.sum_apply]
  rw [he]
  intro F hF hH
  refine ht hT hn k hk F (hF.mono ?_) hH
  intro r hr
  have h₁ : Atlas.factor v.resPrime k * r ∈ f i := hD ((Band.mem_scale ..).mpr (by
    rwa [mul_div_cancel_left₀ _ (Atlas.positive v.resPrime k).ne']))
  rw [← hf i,folded_mem hT.pos] at h₁
  apply (folded_mem hT.pos).mpr
  simpa only [freq,Atlas.factor,pow_zero,mul_one,mul_assoc] using h₁

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Direct control of the weighted marker fee on a blank current layer.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Real Finset Filter NumberField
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
variable [NeZero q] (hp : Placed V) (ha : a < g.n 10000)
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) (j : Fin (g.n 100)) (k : Fin (n+1))
variable {a' : ℕ} {v : FinPlace K} {κ : ℝ} {Q : Finset Nat.Primes}
lemma marker_fee (h : Suited A₀ F) (hk : 0 < κ) {r : ℝ} (hr : 0 < r)
    (hM : Above A₀.M r) (hs : κ*finrank ℚ K ≤ r*F.δ) :
    κ*(h.build.panel.watch.fee / v.place.weight) ≤ q*I.mass*(F.δ*(F.B*F.L)) := by
  have ht : ∀ i, (h.build.X i).width + sphereTerm K + (F.ε+F.A) ≤ F.z :=
    fun i => (add_le_add (add_le_add (h.toEnough.width i) le_rfl) le_rfl).trans F.margin
  have hq := mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) I.mass_pos.le
  have ha := (h.build.fee h.shaped).trans (mul_le_mul_of_nonneg_left
    (ledger_le hr F.b_pos hM h.fees ht) hq)
  refine (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right ha v.place.weight_pos.le) hk.le).trans ?_
  convert mul_le_mul_of_nonneg_left (mul_le_mul (Crate.small_price (v:=v) hk hr hs)
    (mul_le_mul_of_nonneg_left h.length F.b_pos) (mul_nonneg F.b_pos (length_nn _))
    F.step) hq using 1
  rw [show h.build.M = A₀.M from rfl]
  ring

end OrderTriple.Press
end
