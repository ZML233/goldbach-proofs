import Conjectures.Goldbach.AlreadZetaCompositumC4.Block039
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block024
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block026
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block028
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block029
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block030

section FileRieszGBFlow
/-!
# 统一实现有限域树和整值乘法树

第一层先乘固定矩阵，后续层直接使用子节点整值代表。
不同素位允许不同的字母长度。每个节点只添加一个整数盒。
-/

noncomputable section
namespace Goldbach.Arithmetic
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter Finset WindowPrice NumberField
open Goldbach.Arithmetic.Gradient Gradient.Step Joint
open scoped Matrix Classical

variable (K : Type) [Field K] (b : ℕ)
variable {I : Type} (F : I → Type) [∀ p, Field (F p)]
variable (n B : I → ℕ) (D : ∀ p, Fin (B p) → Type) [∀ p j, AddCommGroup (D p j)]
variable (d : ℕ)

structure Source where
  leaf : Leaf K b
  stages : ℕ → Stage K b
  tape : ∀ p, Tape (Fin b → 𝓞 K) (F p) (D p)
  size : ∀ p, count (n p) d = B p
  low : ∀ p, n p ≤ B p
  placed : ∀ p i, ∃ (j : Fin b) (φ : 𝓞 K →+ D p i),
    ∀ x, (tape p).proj i x = φ (x j)
  leading : ∀ p i, Function.Injective ((tape p).top i)
  next : ∀ m x, (stages (m+1)).M *ᵥ x = x
  action : ∀ m p x y, (tape p).mul x y = (stages m).mul x y
  code : leaf.α ≃ Word F n
  ring : ∀ x p i, code x p i = (tape p).digit ((stages 0).M *ᵥ leaf.sig x) (i.castLE (low p))

namespace Source
variable {K b F n B D d} [NumberField K] [Fintype I] [∀ p, Finite (F p)]
variable [∀ p i, Finite (D p i)]
variable (R : Source K b F n B D d) {J : Sector} {η H t : ℝ}
variable {v : FinPlace K} {κ : ℝ} (M : ScaledModel v κ)
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}

def effective (m : ℕ) (P : Pack K b J) (x : P.X) :=
  (R.stages m).M *ᵥ P.out x

theorem result (m : ℕ) (P : Pack K b J) : R.effective (m+1) P = P.out :=
  funext fun x => R.next m (P.out x)

theorem code_iso (J : Sector) :
    (Env.atom J R.leaf.α).IsIso (Env.atom J (Word F n)) R.code :=
  fun _ _ _ => ⟨fun h hi => congrArg R.code (h hi),fun h hi => R.code.injective (h hi)⟩

def seed (J : Sector) : Twin (Env.atom J R.leaf.α) (Env.atom J (Word F n)) :=
  Twin.iso R.code (R.code_iso J) J

theorem raw_recover (J : Sector) (T : Read L (fun _ => Env.atom J R.leaf.α)) (H : ℝ) :
    (R.seed J).Recover T H := by
  intro W z _ _ hx
  exact hx.of_factors (.of_forall fun _ _ _ h => R.code.injective h)

theorem raw_cost (J : Sector) (hH : 0 ≤ H) :
    (R.seed J).right.fee L H = 0 := Split.fee_equiv L H R.code (R.code_iso J) J hH

theorem uncode {a : ℝ} {z : W.Val (fun _ => R.leaf.α)}
    (hx : ∀ p i, W.At (up a) (fun j w => R.code (z j w) p i)) : W.At (up a) z := by
  have hv : W.At (up a) (fun j w => R.code (z j w)) := by
    refine (World.at_pi (X := fun p => fun _ : ι => Fin (n p) → F p)).mpr fun p => ?_
    exact (World.at_pi (X := fun _ : Fin (n p) => fun _ : ι => F p)).mpr (hx p)
  exact hv.of_factors (.of_forall fun _ _ _ h => R.code.injective h)

theorem seed_drive (J : Sector) (T : Read L (fun _ => Env.atom J R.leaf.α)) :
    Drives (n := n) (m := 0) (J := J) R.tape (fun x => (R.stages 0).M *ᵥ R.leaf.sig x)
      (plant L F n J) (R.seed J) T d η H := by
  intro C t ht W z ha _ hs
  have hz : W.Sees (trace L F n (Env.atom J _) (C.input t) id)
      (fun i w => R.code (z i w)) := hs
  have hv := (observe L _ _ hz.assigns).mp hz
  have h : W.At (up t) z :=
    R.uncode fun p i => (hv p i).cool fun _ => by
      have hi : 0 ≤ (C.s p).heat (n p) 0 i := (C.s p).heat_nn (n p) 0 i
      simpa [Climate.input] using hi
  have hl (p) (i : Fin (n p)) : (W.shift (-up t)).At (up ((C.s p).heat (n p) 0 i))
      (fun j w => R.code (z j w) p i) := by
    rw [World.shift_at,sub_neg_eq_add,← up_add]
    exact hv p i
  have hz' : W.Typed J z := (World.assigns_atom.mp ha).1
  refine ⟨h,fun p => ?_⟩
  let f (z) := (R.stages 0).M *ᵥ R.leaf.sig z
  let g (z) := extend (B p) (R.code z p)
  change (R.tape p).Good (W.shift (-up t)) J (C.s p) (n p) 0
    (fun i w => f (z i w)) (fun i w => g (z i w))
  have hbase : (W.shift (-up t)).At (up ((C.s p).z/(C.s p).K)) z :=
    R.uncode fun q i => (hl q i).cool (fun _ => by simpa using C.common p q i)
  refine (R.tape p).first_read (C.pos p) (C.n_le p)
    (World.shift_typed.mpr (hz'.map fun _ => f)) (World.shift_typed.mpr (hz'.map fun _ => g))
    (hbase.map fun _ => f) ?_ ?_
  · intro i hi
    exact (hl p ⟨i.val,hi⟩).congr (.of_forall fun _ => funext fun _ => R.ring ..)
  · intro i w j
    by_cases hj : j.val < n p
    · simp only [g,extend,ite_eq_left hj,dite_eq_left hj]
      exact R.ring (z i w) p ⟨j.val,hj⟩
    · simp [g,extend,hj]

end Source
end Goldbach.Arithmetic
end

noncomputable section
namespace Goldbach.Arithmetic.Source
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter Finset WindowPrice NumberField SectorTap
open Goldbach.Arithmetic.Gradient Gradient.Step Joint Shadow Twin
open scoped Matrix Classical

variable {K : Type} [Field K] [NumberField K] {b : ℕ}
variable {I : Type} [Fintype I] {F : I → Type} [∀ p, Field (F p)] [∀ p, Finite (F p)]
variable {n B : I → ℕ} {D : ∀ p, Fin (B p) → Type} [∀ p j, AddCommGroup (D p j)]
variable [∀ p i, Finite (D p i)] {d m : ℕ}
variable (R : Source K b F n B D d) {g : Angle} {η H t : ℝ}
variable {v : FinPlace K} {κ : ℝ} {M : ScaledModel v κ}
variable {V : Type} [Finite V] (b₀ : Module.Basis V ℤ (𝓞 K)) (r : Fin b → ℝ) (ℓ : ℝ)
variable (P : Pack K b g.left) (Q : Pack K b g.right)
variable (X : TreeData M.series F n (depth n m) g.left)
variable (Y : TreeData M.series F n (depth n m) g.right)
variable (A : Twin P.env X.env) (A' : Twin Q.env Y.env)

theorem ring_shift {W : World M.series}
    {z : W.Val (fun _ => (P.X × Q.X) × Room V r ℓ)}
    (hz : W.Sees (readings M.series b₀ r (P.env.prod Q.env) g.cut H ℓ
      (Pack.value P Q (R.stages m))) z)
    (ha : W.At (up t) z) (p) (k : Fin (B p)) :
    (W.shift (-up t)).Has (Tape.view M.series g (D p k) (H-t)) (fun i w =>
      (R.tape p).proj k ((R.tape p).mul (R.effective m P (z i w).1.1)
        (R.effective m Q (z i w).1.2)) -
      (R.tape p).proj k ((z i w).2.val b₀)) := by
  let a (x : (P.X × Q.X) × Room V r ℓ) := (R.tape p).proj k
    ((R.tape p).mul (R.effective m P x.1.1) (R.effective m Q x.1.2)) -
      (R.tape p).proj k (x.2.val b₀)
  refine move_mask ?_ (ha.map fun _ => a)
  obtain ⟨j,φ,hφ⟩ := R.placed p k
  have he := ((sees M.series b₀ r (Pack.value_typed P Q (R.stages m))).mp hz).2 j
  refine (he.send_exact (fun _ => φ)).congr (.of_forall fun i => funext fun w => ?_)
  simp only [R.action m,hφ,error,Pi.sub_apply,map_sub]
  rfl

set_option maxHeartbeats 1000000 in
theorem step_drive (he : g.η = η) (hm : m+1 ≤ d)
    (hp : Drives R.tape (R.effective m P) X A (P.base.read M) d η H)
    (hq : Drives R.tape (R.effective m Q) Y A' (Q.base.read M) d η H) :
    Drives (n := n) (m := m+1) (J := g.mid) R.tape (R.effective (m+1) (Pack.combine P Q (R.stages m) b₀ r H ℓ))
      (TreeData.combine X Y) (weave b₀ r H ℓ P Q (R.stages m) X Y A A')
      ((Pack.combine P Q (R.stages m) b₀ r H ℓ).base.read M) d η H := by
  rw [R.result]
  intro C t ht W z ha hx hy
  let Z := weave b₀ r H ℓ P Q (R.stages m) X Y A A'
  let xr := fun i w => Z.r (z i w)
  let xf := fun i w => Z.f (z i w)
  obtain ⟨h₁,h₂,h₃⟩ := strands b₀ P Q (R.stages m) hx
  obtain ⟨k₁,k₂,k₃⟩ := (TreeData.attuned X Y (C.input t)).mp hy
  have h0 := World.assigns_prod.mp (World.assigns_prod.mp ha).1
  obtain ⟨ht₁,hu₁⟩ := hp C t ht W (fun i w => (z i w).1.1) h0.1 h₁ k₁
  obtain ⟨ht₂,hu₂⟩ := hq C t ht W (fun i w => (z i w).1.2) h0.2 h₂ k₂
  have h₄ := room_at b₀ (Pack.value_typed P Q (R.stages m)) h₃ ht.2.1
    ((ht₁.pair ht₂).map fun _ x => (A.r x.1,A'.r x.2))
  have k₄ : W.At (up t) xf := Slice.full M.series g.cut _ (TreeData.typed_result X Y)
    ht.2.1 k₃ ((ht₁.pair ht₂).map fun _ x => (A.f x.1,A'.f x.2))
  have h₅ : W.At (up t) z := (ht₁.pair ht₂).pair (h₄.pair (k₄.map fun _ x => x.2))
  have ha' : W.At (up t) xr := h₅.map fun _ => Z.r
  have hf := ((Slice.evaluate M.series g.cut _ (TreeData.typed_result X Y)).mp k₃).2
  have hfm := move_mask (g := g) hf (k₄.map fun _ x => TreeData.result X Y x.1 - x.2)
  have hout : W.Typed g.mid (fun i w => (xr i w).2.val b₀) :=
    h₃.assigns.typed (.of_forall fun _ => output b₀ r)
  have hout' : W.Typed g.mid (fun i w => (xf i w).2) := (World.assigns_atom.mp
    (World.assigns_prod.mp k₃.assigns).2).1
  refine ⟨h₅,fun p => ?_⟩
  have hN := C.room_at p hm
  exact Joint.join C.pos (hN.trans (C.size p)) (hN.trans_eq (R.size p))
    (he.trans (C.agree p).symm) (ht.2.2 p) (hu₁ p) (hu₂ p)
    (World.shift_typed.mpr hout) (World.shift_typed.mpr hout')
    (R.ring_shift (M := M) b₀ r ℓ P Q h₃ ha' p) hfm

end Goldbach.Arithmetic.Source
end

noncomputable section
namespace Goldbach.Arithmetic.Source
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter Finset WindowPrice NumberField SectorTap
open Goldbach.Arithmetic.Gradient Gradient.Step Joint Shadow Twin Fan RangeBound
open scoped Matrix Classical

variable {K : Type} [Field K] [NumberField K] {b : ℕ}
variable {I : Type} [Fintype I] {F : I → Type} [∀ p, Field (F p)] [∀ p, Finite (F p)]
variable {n B : I → ℕ} {D : ∀ p, Fin (B p) → Type} [∀ p j, AddCommGroup (D p j)]
variable [∀ p i, Finite (D p i)] {d m : ℕ}
variable (R : Source K b F n B D d) {g : Angle} {J : Sector}
variable {v : FinPlace K} {κ : ℝ} (M : ScaledModel v κ)
variable (η H c ℓ : ℝ)

structure Cover (m : ℕ) (P : Pack K b J) (X : TreeData M.series F n (depth n m) J) where
  a : Twin P.env X.env
  recover : a.Recover (P.base.read M) H
  flow : Drives R.tape (R.effective m P) X a (P.base.read M) d η H
  bound : Bounded R.leaf c ℓ m P
  fee : (P.base.read M).cost ≤ a.right.fee M.series H +
    Asymptotic.const M.U (costError R.leaf c ℓ η H d m)

variable {η H c ℓ} (β : Module.Basis (K →+* ℂ) ℤ (𝓞 K))
variable {E : Type} [Fintype E] (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ)) (Z : E → Band)
variable (C : RangeBound R.leaf R.stages β c ℓ) (hH : 0 ≤ H)

include C hH in
theorem origin (J : Sector) (a : E → ℕ) :
    Nonempty (R.Cover M η H c ℓ 0 (Pack.raw J R.leaf s a Z H) (plant M.series F n J)) := by
  refine ⟨⟨R.seed J,R.raw_recover J _ H,R.seed_drive J _,C.signal,?_⟩⟩
  change (Test.read M (0 : Test K (Env.atom J R.leaf.α))).cost ≤ _
  rw [Test.read_zero,Read.cost_bot,R.raw_cost J hH]
  simp [costError]

include C hH in
set_option maxHeartbeats 1000000 in
theorem pair {P : Pack K b g.left} {Q : Pack K b g.right}
    {X : TreeData M.series F n (depth n m) g.left}
    {Y : TreeData M.series F n (depth n m) g.right}
    (hx : R.Cover M η H c ℓ m P X) (hy : R.Cover M η H c ℓ m Q Y)
    (he : g.η = η) (hm : m+1 ≤ d) :
    Nonempty (R.Cover M η H c ℓ (m+1)
      (Pack.combine P Q (R.stages m) β (radius R.leaf c ℓ m) H ℓ)
      (TreeData.combine X Y)) := by
  let r := radius R.leaf c ℓ m
  refine ⟨⟨weave β r H ℓ P Q (R.stages m) X Y hx.a hy.a,
    recovered β r H ℓ P Q (R.stages m) X Y hx.a hy.a hx.recover hy.recover,
    R.step_drive β r ℓ P Q X Y hx.a hy.a he hm hx.flow hy.flow,
    fun x => C.box m x.2,?_⟩⟩
  have ht : g.all.hi-g.all.lo ≤ 2 := by linarith [g.all_lo,g.all_hi]
  have hu := Twin.charge β r H ℓ P Q (R.stages m) X Y hx.a hy.a ht hH
    (C.nonneg d) C.margin (C.rad_nn m) (C.rad_le hm) (C.value hx.bound hy.bound)
    hx.fee hy.fee
  rw [one_more]
  have he' : excess g.cut (Nat.card (Fin b × (K →+* ℂ))) H 2 (span R.leaf c ℓ d) ℓ =
      unitError R.leaf c ℓ η H d := by
    unfold excess unitError
    rw [show g.cut.J = g.mid from rfl,g.mass_mid,g.omega_eq,he]
  rw [he'] at hu
  exact hu

abbrev build {m : ℕ} (T : Fan.Tree η m J) (a : Path m → E → ℕ) (c H ℓ : ℝ) :=
  assemble R.leaf R.stages β (radius R.leaf c ℓ) H ℓ s Z T a

include C hH in
theorem assemble_all (T : Fan.Tree η m J) (hm : m ≤ d) (a : Path m → E → ℕ) :
    Nonempty (R.Cover M η H c ℓ m (R.build β s Z T a c H ℓ) (make M.series F n T)) := by
  induction T with
  | @leaf J _ =>
    rw [build,assemble,make]
    exact R.origin M β s Z C hH J (a default)
  | @join m g he x y ix iy =>
    have hl := (Nat.le_succ m).trans hm
    obtain ⟨hx⟩ := ix hl (a ∘ addBit false)
    obtain ⟨hy⟩ := iy hl (a ∘ addBit true)
    rw [build,assemble,make]
    exact R.pair M β C hH hx hy he hm

variable {h t w : ℝ}

include C hH in
theorem measure (T : Fan.Tree η d J) (a : Path d → E → ℕ)
    (W : Adjusted n d η H w h t) (sat : Segre.Saturated M.series) :
    let P := R.build β s Z T a c H ℓ
    Asymptotic.const M.U (lowerPrice F n η J d h t (costError R.leaf c ℓ η H d d)) ≤
      (flatRequest R.tape (R.effective d P) (P.base.read M) h).cost - (P.base.read M).cost := by
  obtain ⟨hP⟩ := R.assemble_all M β s Z C hH T le_rfl a
  exact Joint.compare R.tape _ _ T hP.a W (fun p => (R.size p).le) R.leading
    hP.flow hP.recover sat hP.fee

end Goldbach.Arithmetic.Source
end

noncomputable section
namespace Goldbach.Arithmetic.Launch
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter Finset WindowPrice NumberField SectorTap Module Width
open Goldbach.Arithmetic.Gradient Gradient.Step Joint Shadow Twin Fan RangeBound
open scoped Matrix Classical

variable {K : Type} [Field K] [NumberField K] {q D : ℕ} {v : FinPlace K}
variable (A : Shape v D q) (L : Low K D) (β : Basis (K →+* ℂ) ℤ (𝓞 K))
variable {δ : 𝓞 K} (hs : ∀ p, LocalDigits (place L v p) δ) (l d : ℕ)
variable [NeZero (D^l)] (hv : (D:Res v) ≠ 0)

def machine (hv : (D:Res v) ≠ 0) :
    Source K q (Letters L v) (size A L l) (fun p => exponent L l d p*q)
      (fun p i => LocalDigits.Residue (place L v p) (LocalDigits.level i)) (d+1) where
  leaf := leaf A β l
  stages := stages A δ
  tape := tape A L hs l d
  size p := (exact_total A L l d p).symm
  low := enough A L l d
  placed p i := ⟨LocalDigits.slot i,
    (LocalDigits.project (place L v p) (LocalDigits.level i)).toAddMonoidHom,fun _ => rfl⟩
  leading p := (hs p).tape_inj (stages A δ 0) (exponent L l d p) rfl
  next m x := by simp [stages]
  action _ _ _ _ := rfl
  code := alphabet A L β hs l d hv
  ring _ _ _ := rfl

variable {J : Sector} {η H c ℓ h t w : ℝ}
variable {E : Type} [Fintype E] (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ)) (Z : E → Band)

def total (P : Pack K q J) (x : P.X) (j : Fin q) :=
  Purse.send v (Purse.modulus D l d) d (P.out x j)

variable [NeZero (Purse.modulus D l d)]

def literal (P : Pack K q J) (h : ℝ) : Test K P.env :=
  Purse.test K (J := J) (g := total (v := v) (D := D) l d P) (P.typed.post
    (fun x j => Purse.send v (Purse.modulus D l d) d (x j))) h

theorem tap {v' : FinPlace K} {κ : ℝ} (M : ScaledModel v' κ) (P : Pack K q J) (h : ℝ) :
    (literal (v := v) (D := D) l d P h).read M =
      Read.tap (up h) (fun _ => total (v := v) (D := D) l d P) :=
  Purse.real_read M _ h

theorem literal_taps (P : Pack K q J) (h : ℝ) :
    (literal (v := v) (D := D) l d P h).Taps := Purse.taps K _ h

theorem covers {v' : FinPlace K} {κ : ℝ} (M : ScaledModel v' κ) (P : Pack K q J) (h : ℝ) :
    flatRequest (tape A L hs l d) P.out (P.base.read M) h ≤
      (P.base + literal (v := v) (D := D) l d P h).read M := by
  rw [flatRequest,Test.read_add,tap]
  refine sup_le_sup le_rfl (Read.le_iff.mpr fun W z hz => ?_)
  obtain ⟨ha,hx⟩ := World.sees_tap.mp hz
  exact (report_iff _ _ _ ha).mpr fun p i => hx.of_factors
    (.of_forall fun _ _ _ he => Purse.project_all A L hs (fun j => congrFun he j) p i)

set_option maxHeartbeats 1400000 in
include hs hv in
/-- 这里 δ 与 machine 取同一组局部参数。共同的 δ 可由 Launch.common 选取。 -/
theorem initial (Ξ : PriceSystem K) (T : Fan.Tree η (d+1) J) (a : Path (d+1) → E → ℕ)
    (C : RangeBound (leaf A β l) (stages A δ) β c ℓ) (hH : 0 ≤ H)
    (W : Adjusted (size A L l) (d+1) η H w h t) :
    let P := assemble (leaf A β l) (stages A δ) β (radius (leaf A β l) c ℓ) H ℓ s Z T a
    lowerPrice (Letters L v) (size A L l) η J (d+1) h t (costError (leaf A β l) c ℓ η H (d+1) (d+1)) ≤
      Ξ.C.cost (P.base + literal (v := v) (D := D) l d P h) - Ξ.C.cost P.base := by
  let _ : Profiles := @profiles (@bose Cone.costs)
  let R := machine A L β hs l d hv
  let P := R.build β s Z T a c H ℓ
  let g := P.base + literal (v := v) (D := D) l d P h
  let cost := lowerPrice (Letters L v) (size A L l) η J (d+1) h t
    (costError (leaf A β l) c ℓ η H (d+1) (d+1))
  change cost ≤ Ξ.C.cost g-Ξ.C.cost P.base
  refine Ξ.C_transfer'.le (.const cost) ((TestPrice.Aff.cost g).sub (.cost P.base)) fun M => ?_
  change cost ≤ M.val.testPrice.cost g - M.val.testPrice.cost P.base
  rw [← Asymptotic.const_le (u := M.val.U),map_sub,M.val.const_testPrice,M.val.const_testPrice]
  have hi := R.measure M.val β s Z C hH T a W (Prices.cold Ξ M.val M.property)
  change Asymptotic.const M.val.U cost ≤
    (flatRequest R.tape (R.effective (d+1) P) (P.base.read M.val) h).cost - _ at hi
  rw [R.result] at hi
  exact hi.trans (sub_le_sub (Read.cost_mono (covers A L hs l d M.val P h)) le_rfl)

end Goldbach.Arithmetic.Launch
end

/-!
# 标准化初值

下界直接以根的完整商的对数表示。每个系数都扣相同的误差，
无须指定树内各个扇区的位置。
-/

noncomputable section
namespace Goldbach.Arithmetic.Launch
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter Finset WindowPrice NumberField SectorTap Module Width
open Goldbach.Arithmetic.Gradient Gradient.Step Joint Shadow Twin Fan RangeBound
open Real (log exp)
open scoped Matrix Classical

variable {K : Type} [Field K] [NumberField K] {q D : ℕ} {v : FinPlace K}
variable (A : Shape v D q) (L : Low K D) (β : Basis (K →+* ℂ) ℤ (𝓞 K))
variable {δ : 𝓞 K} (hs : ∀ p, LocalDigits (place L v p) δ)
variable {l d : ℕ} {η c H h t a ℓ : ℝ} {J : Sector}

theorem minimum (hl : 0 < l) (i : Option L.ι) : q ≤ 2 * size A L l i := by
  cases i with
  | none => exact A.len.le
  | some i =>
    have ht := Nat.le_mul_of_pos_left q (Nat.mul_pos (L.pos i) hl)
    rw [size]
    omega

theorem sufficient (hl : 0 < l) (hq : 4 ≤ a^2*q) (p : Option L.ι) :
    2 ≤ a^2*(size A L l p:ℝ) := by
  have hx : (q:ℝ) ≤ 2*(size A L l p:ℝ) := by exact_mod_cast minimum A L hl p
  linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg a),hq]

def residue (K : Type) [Field K] [NumberField K] (d : ℕ) (η H R ℓ : ℝ) :=
  2*(2^d-1:ℝ) * Nat.card (K →+* ℂ) * H *
    (4*exp (-ℓ) + (200/η^2)*(R+22)*exp (-ℓ/4))

theorem box_price (R : Leaf K q) (T : Tree η d J) (he : 0 < η) :
    2*costError R c ℓ η H d d =
      J.mass * q * residue K d η H (span R c ℓ d) ℓ := by
  rw [T.mass,costError,unitError,residue]
  simp only [Nat.card_prod,Nat.card_fin,Nat.cast_mul,SectorTap.fee]
  field_simp
  ring

def deficiency (R : Leaf K q) (c ℓ η H a h t : ℝ) (d : ℕ) :=
  ((2*waste η a d*h + 2^d*(t-h)) * finrank ℚ K * R.width) +
    residue K d η H (span R c ℓ d) ℓ

variable [NeZero (D^l)] [NeZero (Purse.modulus D l d)] (hv : (D:Res v) ≠ 0)
include hs hv in
theorem normalize (T : Tree η (d+1) J) (he : 0 < η) (hh : 0 ≤ h)
    (hl : 0 < l) (hq : 0 < q) (ha : 0 ≤ a) (hb : 4 ≤ a^2*q) :
    let R := leaf A β l
    J.mass * q * (h * log (Nat.card (Purse.Q v (Purse.modulus D l d) d)) -
      deficiency R c ℓ η H a h t (d+1)) ≤
      lowerPrice (Letters L v) (size A L l) η J (d+1) h t
        (costError R c ℓ η H (d+1) (d+1)) := by
  dsimp only
  have hlb := score_defect (Letters L v) (size A L l) (size_pos A L hq hl) he.le ha
    (sufficient A L hl hb) hh (d+1) t
  have hd : log (Nat.card (Joint.Word (Letters L v) (size A L l))) =
      (q:ℝ) * finrank ℚ K * (leaf A β l).width := by
    rw [total_log,input_log A L β hs l d hv,Leaf.width,Nat.card_eq_fintype_card]
    have ht : 0 < finrank ℚ K := Module.finrank_pos
    field_simp
  -- 保留两侧相同的质量因子，盒费按每个系数分别扣除。
  rw [lowerPrice,box_price _ T he,deficiency,Purse.amount A β l d hq,hd]
  simp only [hd] at hlb
  linear_combination (mul_le_mul_of_nonneg_left hlb J.mass_pos.le)

end Goldbach.Arithmetic.Launch
end
end FileRieszGBFlow

section FileRieszTreeGrowth
/-!
# 一次加位与整树抬升

在每个叶信号的每个坐标加一个独立剩余类。读取旧标记时只损失 ε。
升到父节点时乘子平方，温度除三，所有门的坐标盒共用新树的总上界。
-/
noncomputable section
namespace Goldbach.Arithmetic.TreePrice
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField Module WindowPrice SectorTap Fan Shadow
open Real (exp log)
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {b : ℕ}
  {R : Leaf K b} {S : ℕ → Stage K b} {β : Basis (K →+* ℂ) ℤ (𝓞 K)}
  {p : ℕ} [NeZero p] {c c' ℓ H η ε : ℝ}

/-- 加入一个代表元所需的指数裕量。 -/
def debit (R : Leaf K b) (β : Basis (K →+* ℂ) ℤ (𝓞 K)) :=
  ModO.repConstant β * exp (-R.width)

theorem debit_nn : 0 ≤ debit R β :=
  mul_nonneg (ModO.repConstant_nonneg β) (Real.exp_pos _).le

theorem grow_range (C : RangeBound R S β c ℓ) (hb : 0 < b)
    (hc : exp c + debit R β ≤ exp c') :
    RangeBound (Launch.grow R β p) S β c' ℓ := by
  have hh : exp c ≤ exp c' := (le_add_of_nonneg_right debit_nn).trans hc
  have h := Real.exp_le_exp.mp hh
  refine ⟨C.pos.trans h,C.margin,C.length.trans hh,fun m i j σ => (C.mat m i j σ).trans hh,
    fun m σ => (C.twist m σ).trans hh,?_,?_,?_⟩
  · intro x j σ
    have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
    have hbound : exp (R.width+c) + ModO.repConstant β ≤ exp (R.width+c') := by
      have hmul := mul_le_mul_of_nonneg_left hc (Real.exp_pos R.width).le
      unfold debit at hmul
      rw [mul_add,← mul_assoc,mul_right_comm (exp R.width) (ModO.repConstant β),
        ← Real.exp_add R.width (-R.width),add_neg_cancel,Real.exp_zero,one_mul] at hmul
      simpa only [Real.exp_add] using hmul
    change ‖Width.embO σ ((p:𝓞 K)*R.sig x.1 j + ModO.rep β (x.2 j))‖ ≤ _
    rw [map_add,map_mul,map_natCast,Launch.gross R β p hb,add_right_comm R.width,
      Real.exp_add (R.width+c'),Real.exp_log hp]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,Complex.norm_natCast,mul_comm (p:ℝ)]
    refine (add_le_add (mul_le_mul_of_nonneg_right (C.signal x.1 j σ) hp.le)
      (ModO.norm_rep_le β (x.2 j) σ)).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hbound hp.le
  · exact fun x r hx i => (C.code x r hx i).trans
      (Real.exp_le_exp.mpr (add_le_add le_rfl h))
  · exact fun x r hx σ => (C.decode x r hx σ).trans
      (Real.exp_le_exp.mpr (add_le_add le_rfl h))

/-- 宽度增加 log p，所以下一个代表元的相对代价恰除以 p。 -/
theorem debit_grow (hb : 0 < b) :
    debit (Launch.grow R β p) β = debit R β / (p:ℝ) := by
  rw [debit,debit,Launch.gross R β p hb,neg_add,Real.exp_add,Real.exp_neg (log (p:ℝ)),
    Real.exp_log (Nat.cast_pos.mpr (NeZero.pos p)),div_eq_mul_inv,mul_assoc]

variable (R β p c)

def raised : ℕ → Leaf K b
  | 0 => R
  | k+1 => Launch.grow (raised k) β p

def marginAt : ℕ → ℝ
  | 0 => c
  | k+1 => log (exp (marginAt k) + debit (raised R β p k) β)

theorem raised_width (hb : 0 < b) (k : ℕ) :
    (raised R β p k).width = R.width + k*log p := by
  induction k with
  | zero => simp [raised]
  | succ k ih => rw [raised,Launch.gross _ _ _ hb,ih,Nat.cast_succ]; ring

theorem margin_step (k : ℕ) :
    exp (marginAt R β p c (k+1)) = exp (marginAt R β p c k) + debit (raised R β p k) β := by
  rw [marginAt,Real.exp_log (add_pos_of_pos_of_nonneg (Real.exp_pos _) debit_nn)]

theorem raised_range (C : RangeBound R S β c ℓ) (hb : 0 < b) (k : ℕ) :
    RangeBound (raised R β p k) S β (marginAt R β p c k) ℓ := by
  induction k with
  | zero => exact C
  | succ k ih => exact grow_range ih hb (margin_step R β p c k).ge

/-- 把将来仍需的两倍代价留在左侧，无需估计有限几何级数的尾端。 -/
theorem margin_reserve (hb : 0 < b) (hp : 2 ≤ p) (k : ℕ) :
    exp (marginAt R β p c k) + 2*debit (raised R β p k) β ≤ exp c + 2*debit R β := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [margin_step,show raised R β p (k+1) = Launch.grow (raised R β p k) β p from rfl,
      debit_grow hb]
    have ht : 2 ≤ (p:ℝ) := by exact_mod_cast hp
    have hd : 2 * (debit (raised R β p k) β / (p:ℝ)) ≤ debit (raised R β p k) β := by
      rw [← mul_div_assoc,div_le_iff₀ (by linarith : (0:ℝ) < p),mul_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_left ht debit_nn
    linarith only [hd,ih]

theorem margin_le (hb : 0 < b) (hp : 2 ≤ p) (k : ℕ) :
    marginAt R β p c k ≤ log (exp c + 2*debit R β) := by
  have h := margin_reserve R β p c hb hp k
  refine Real.exp_le_exp.mp ?_
  rw [Real.exp_log (add_pos_of_pos_of_nonneg (Real.exp_pos _)
    (mul_nonneg (by norm_num) debit_nn))]
  exact (le_add_of_nonneg_right (mul_nonneg (by norm_num) debit_nn)).trans h

variable {R β p c}

theorem span_le {R' : Leaf K b} (hw : R.width ≤ R'.width) (hc : c ≤ c') (m : ℕ) :
    span R c ℓ m ≤ span R' c' ℓ m := by
  induction m with
  | zero => simp only [span]; exact add_le_add hw hc
  | succ m ih => rw [span,span]; linarith

variable {J : Sector} {d m : ℕ} {E F : Type} [Fintype E] [Fintype F]
  {s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ)} {Z : E → Band}
  {s' : F → Goldbach.Cubic.Period.Band Gal(K/ℚ)} {Z' : F → Band}

/-- 每次组装都使用本树实际的半径。不要求两树的叶宽相同。 -/
abbrev packet (R : Leaf K b) (S : ℕ → Stage K b) (β : Basis (K →+* ℂ) ℤ (𝓞 K))
    (c ℓ H : ℝ) (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ)) (Z : E → Band)
    (T : Tree η m J) (a : Path m → E → ℕ) :=
  assemble R S β (radius R c ℓ) H ℓ s Z T a

theorem packet_bound (C : RangeBound R S β c ℓ) (T : Tree η m J) (a : Path m → E → ℕ) :
    RangeBound.Bounded R c ℓ m (packet R S β c ℓ H s Z T a) := by
  cases T with
  | leaf => exact C.signal
  | @join n g _ _ _ =>
    unfold packet
    rw [assemble]
    exact fun x => C.box n x.2

def losses (J : Sector) (b : ℕ) (Z : E → Band) (a : Path m → E → ℕ) (ε : ℝ) :=
  ∑ i, Pack.loss J b (a i) Z ε

theorem losses_join (g : Angle) (a : Path (m+1) → E → ℕ) :
    losses g.mid b Z a ε =
      losses g.left b Z (a ∘ addBit false) ε + losses g.right b Z (a ∘ addBit true) ε := by
  unfold losses
  rw [split_paths]
  simp only [Pack.loss,g.mass_left,g.mass_right,g.mass_mid,Function.comp_apply]

omit [NeZero p] in
theorem gain_join (g : Angle) :
    (2:ℝ)^(m+1) * Launch.gain K b p g.mid H =
      2^m * Launch.gain K b p g.left H + 2^m * Launch.gain K b p g.right H := by
  simp only [Launch.gain,g.mass_left,g.mass_right,g.mass_mid,pow_succ]
  ring

/-- 把两棵子树的坐标界送到实际乘法门。 -/
theorem fits_gate (C : RangeBound R S β c ℓ) (hH : 0 ≤ H)
    {g : Angle} (x : Tree η m g.left) (y : Tree η m g.right)
    (a : Path (m+1) → E → ℕ) (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ))
    (Z : E → Band) {U : ℝ} (hu : span R c ℓ (m+1) ≤ U) :
    Lift.Fits β (S m) H U ℓ (radius R c ℓ m)
      (packet R S β c ℓ H s Z x (a ∘ addBit false))
      (packet R S β c ℓ H s Z y (a ∘ addBit true)) :=
  ⟨hH,(C.nonneg _).trans hu,C.margin,C.rad_nn m,fun j => (C.rad_le le_rfl j).trans hu,
    C.value (packet_bound (s := s) (Z := Z) (H := H) C x (a ∘ addBit false))
      (packet_bound (s := s) (Z := Z) (H := H) C y (a ∘ addBit true))⟩

section Lift
variable [IsGalois ℚ K] {v : FinPlace K} {κ : ℝ} (M : ScaledModel v κ) [M.WindowLaws]

set_option maxHeartbeats 1800000 in
/-- 以最终深度 d 封顶，各子树都在同一上界下收费。
    乘子在父节点平方，温度逐层除三，末层不再额外收费。 -/
theorem lift_aux (C : RangeBound R S β c ℓ)
    (C' : RangeBound (Launch.grow R β v.resPrime.val) S β c' ℓ)
    (hH : 0 ≤ H)
    (hU : span R c ℓ d ≤ span (Launch.grow R β v.resPrime.val) c' ℓ d)
    (T : Tree η m J) (hm : m ≤ d) (a : Path m → E → ℕ) (a' : Path m → F → ℕ)
    (chg : ∀ i, Launch.Changes s (a i) Z s' (a' i) Z' v κ H ε) :
    Nonempty (Lift M (packet R S β c ℓ H s Z T a)
      (packet (Launch.grow R β v.resPrime.val) S β c' ℓ H s' Z' T a')
      ((v.resPrime.val : 𝓞 K)^(2^m)) H (H/3^m)
      (2^m * Launch.gain K b v.resPrime.val J H)
      (costError (Launch.grow R β v.resPrime.val) c' ℓ η H d m)
      (losses J b Z a ε)) := by
  induction T with
  | @leaf J _ =>
    unfold packet losses
    rw [assemble,assemble,Finset.sum_eq_single_of_mem (default : Path 0) (Finset.mem_univ _)
      (fun i _ hi => (hi (Subsingleton.elim ..)).elim)]
    simp only [costError,pow_zero,pow_one,div_one,one_mul,sub_self,zero_mul]
    exact Launch.leaf_lift R β J M (chg default)
  | @join m g he x y ih ik =>
    have hl := (Nat.le_succ m).trans hm
    obtain ⟨px⟩ := ih hl (a ∘ addBit false) (a' ∘ addBit false)
      (fun i => chg (addBit false i))
    obtain ⟨py⟩ := ik hl (a ∘ addBit true) (a' ∘ addBit true)
      (fun i => chg (addBit true i))
    have h₁ := fits_gate C hH x y a s Z ((C.increasing hm).trans hU)
    have h₂ := fits_gate C' hH x y a' s' Z' (C'.increasing hm)
    have h₃ : 3 * (H / 3^(m+1)) ≤ H / 3^m := by
      rw [pow_succ]
      exact le_of_eq (by field_simp)
    have h₄ : H / 3^(m+1) ≤ H :=
      div_le_self hH (one_le_pow₀ (by norm_num))
    have q := Lift.combine β (S m) px py h₁ h₂ (by positivity) h₃ h₄
    have hx : excess g.cut (Nat.card (Fin b × (K →+* ℂ))) H 2
        (span (Launch.grow R β v.resPrime.val) c' ℓ d) ℓ =
        unitError (Launch.grow R β v.resPrime.val) c' ℓ η H d := by
      unfold excess unitError
      rw [show g.cut.J = g.mid from rfl,g.mass_mid,g.omega_eq,he]
    rw [gain_join g,losses_join g,one_more,← hx,
      show (2:ℕ)^(m+1) = 2^m*2 from pow_succ _ _,pow_mul]
    exact ⟨q⟩

/-- 真正的加位只需旧树的坐标界。 -/
theorem tree_lift (C : RangeBound R S β c ℓ) (hb : 0 < b)
    (hc : exp c + debit R β ≤ exp c') (hH : 0 ≤ H)
    (T : Tree η d J) (a : Path d → E → ℕ) (a' : Path d → F → ℕ)
    (chg : ∀ i, Launch.Changes s (a i) Z s' (a' i) Z' v κ H ε) :
    Nonempty (Lift M (packet R S β c ℓ H s Z T a)
      (packet (Launch.grow R β v.resPrime.val) S β c' ℓ H s' Z' T a')
      ((v.resPrime.val : 𝓞 K)^(2^d)) H (H/3^d)
      (2^d * Launch.gain K b v.resPrime.val J H)
      (costError (Launch.grow R β v.resPrime.val) c' ℓ η H d d)
      (losses J b Z a ε)) := by
  have hw : R.width ≤ (Launch.grow R β v.resPrime.val).width := by
    rw [Launch.gross _ _ _ hb]
    exact le_add_of_nonneg_right (Real.log_nonneg
      (by exact_mod_cast (show 1 ≤ v.resPrime.val from v.resPrime.property.pos)))
  have hc' := Real.exp_le_exp.mp ((le_add_of_nonneg_right debit_nn).trans hc)
  exact lift_aux M C (grow_range C hb hc) hH (span_le hw hc' d) T le_rfl a a' chg

end Lift
end Goldbach.Arithmetic.TreePrice
end
end FileRieszTreeGrowth

section FileRieszTreePrice
/-!
# 从树上的恢复到真实价格

保留同一根商读数。用差向量及新读数恢复旧读数只需消去一个可逆乘子。
对每个模型先做恢复，再转移到素位价格。共同底账全为 taps，故冷热价格相等。
-/
noncomputable section
namespace Goldbach.Arithmetic.TreePrice
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Module WindowPrice Fan Shadow
open Width Goldbach.Arithmetic.Gradient
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {b : ℕ} {J : Sector}
  {P Q : Pack K b J} {H t h : ℝ}

section Root
variable (v₀ : FinPlace K) (D l k : ℕ) [NeZero (D^l)] [NeZero (Purse.modulus D l k)]

/-- 标记连同根商的净价。 -/
def net (B : TestPrice K) (P : Pack K b J) (h : ℝ) : ℝ :=
  B.cost (P.all + Launch.literal (v := v₀) (D := D) l k P h) - B.cost P.base

variable {v : FinPlace K} {κ : ℝ} (M : ScaledModel v κ)
  {p a : ℕ} {W : World M.series}
  {x : W.Val (fun _ => P.X)} {y : W.Val (fun _ => Q.X)}

/-- 乘子可逆时，由新商与差读数恢复旧商。无需逆映射的选取。 -/
theorem root_pull (hp : (p : Res v₀) ≠ 0) (hc : p.Coprime (Purse.modulus D l k))
    (ht : h ≤ t) (hx : W.Assigns (fun _ => P.env) x)
    (hs : Decode.Tracks J ((p:𝓞 K)^a) t
      (fun i w => P.out (x i w)) (fun i w => Q.out (y i w)))
    (hy : W.Sees ((Launch.literal (v := v₀) (D := D) l k Q h).read M) y) :
    W.Sees ((Launch.literal (v := v₀) (D := D) l k P h).read M) x := by
  rw [Launch.tap] at hy ⊢
  have hz := (World.sees_tap.mp hy).2
  refine World.sees_tap.mpr ⟨hx,(hz.pair (hs.known.cool (b := up h) (fun _ => by simpa using ht))).of_factors ?_⟩
  refine .of_forall fun i u w he => ?_
  obtain ⟨hnew,herr⟩ := Prod.mk.inj he
  funext j
  have hyj : Purse.send v₀ (Purse.modulus D l k) k (Q.out (y i u) j) =
      Purse.send v₀ (Purse.modulus D l k) k (Q.out (y i w) j) := congrFun hnew j
  have heq : Q.out (y i u) j - (p:𝓞 K)^a * P.out (x i u) j =
      Q.out (y i w) j - (p:𝓞 K)^a * P.out (x i w) j := congrFun herr j
  have hm := congrArg (Purse.send v₀ (Purse.modulus D l k) k) heq
  rw [map_sub,map_sub,hyj,sub_eq_add_neg,sub_eq_add_neg] at hm
  exact Purse.back v₀ k hp hc (a := a) (neg_injective (add_left_cancel hm))

variable {gain err loss : ℝ}

theorem model_step [M.WindowLaws]
    (u : Lift M P Q ((p:𝓞 K)^a) H t gain err loss)
    (hp : (p : Res v₀) ≠ 0) (hc : p.Coprime (Purse.modulus D l k)) (ht : h ≤ t) :
    net v₀ D l k M.testPrice P h + gain ≤
      net v₀ D l k M.testPrice Q h + (loss+2*err) := by
  unfold net
  rw [← Asymptotic.const_le (u := M.U),map_add,map_sub,map_add,map_sub,
    M.const_testPrice,M.const_testPrice,M.const_testPrice,M.const_testPrice,
    Test.read_add,Test.read_add]
  exact u.bound _ _ fun W x y hx _ hs hy =>
    root_pull v₀ D l k M (P := P) (Q := Q) hp hc ht hx hs hy

omit [NeZero (D^l)] in
theorem net_aff (P : Pack K b J) (h : ℝ) :
    TestPrice.Aff (fun B => net v₀ D l k B P h) :=
  (TestPrice.Aff.cost _).sub (.cost _)

theorem warm_step (Ξ : PriceSystem K) (hk : 0 < κ)
    (u : ∀ M : ScaledModel v κ, Nonempty (Lift M P Q ((p:𝓞 K)^a) H t gain err loss))
    (hp : (p : Res v₀) ≠ 0) (hc : p.Coprime (Purse.modulus D l k)) (ht : h ≤ t) :
    net v₀ D l k (Ξ.W v κ) P h + gain ≤ net v₀ D l k (Ξ.W v κ) Q h + (loss+2*err) := by
  let _ : Profiles := @profiles (@bose Cone.costs)
  refine (Ξ.W_transfer v hk).le ((net_aff v₀ D l k P h).add (.const gain))
    ((net_aff v₀ D l k Q h).add (.const (loss+2*err))) fun M => ?_
  exact (u M).elim fun y => model_step v₀ D l k M y hp hc ht

/-- 将单处的冷暖差精确留在旧包一侧。根商是 tap，不计标记费。 -/
theorem cold_step (Ξ : PriceSystem K) (hk : 0 < κ)
    (hP : P.all.Pure) (hQ : Q.all.Pure) (hp : P.base.Taps) (hq : Q.base.Taps)
    (hu : net v₀ D l k (Ξ.W v κ) P h + gain ≤ net v₀ D l k (Ξ.W v κ) Q h + (loss+2*err)) :
    net v₀ D l k Ξ.C P h + gain ≤ net v₀ D l k Ξ.C Q h +
      (loss+2*err) + κ * (P.all.fee / v.place.weight) := by
  have ht := Launch.literal_taps (v := v₀) (D := D) l k P h
  have ht' := Launch.literal_taps (v := v₀) (D := D) l k Q h
  have po : (P.all + Launch.literal (v := v₀) (D := D) l k P h).Pure := by
    rw [Test.Pure,Test.all_add]
    exact ⟨hP,ht.pure⟩
  have pn : (Q.all + Launch.literal (v := v₀) (D := D) l k Q h).Pure := by
    rw [Test.Pure,Test.all_add]
    exact ⟨hQ,ht'.pure⟩
  have ho := Ξ.pf_single v hk po
  have hn := Ξ.dom v hk pn
  rw [map_add,ht.fee,add_zero] at ho
  unfold net at hu ⊢
  rw [Ξ.taps v hk hp,Ξ.taps v hk hq] at hu
  linarith only [hu,ho,hn]

/-- 根商可并入公共 taps。只收一次平凡的对数基数费。 -/
def ground (P : Pack K b J) (h : ℝ) : Test K P.env :=
  P.base + Launch.literal (v := v₀) (D := D) l k P h

theorem ground_taps (hp : P.base.Taps) : (ground v₀ D l k P h).Taps := by
  rw [ground,Test.Taps,Test.all_add]
  exact ⟨hp,Launch.literal_taps (v := v₀) (D := D) l k P h⟩

theorem ground_bound (Ξ : PriceSystem K) (P : Pack K b J) (hh : 0 ≤ h) :
    Ξ.C.cost (ground v₀ D l k P h) ≤ Ξ.C.cost P.base +
      J.mass * b * (h * Real.log (Nat.card (Purse.Q v₀ (Purse.modulus D l k) k))) := by
  let _ : Profiles := @profiles (@bose Cone.costs)
  apply Ξ.C_transfer.cost_le_of_ub
  intro M
  rw [ground,Test.read_add,Launch.tap]
  have hg : P.env.Typed J (Launch.total (v := v₀) (D := D) l k P) :=
    P.typed.post (fun x j => Purse.send v₀ (Purse.modulus D l k) k (x j))
  have hu := (Fresh.single M.series h hg hh).sup_left (P.base.read M)
  rw [sup_bot_eq,Nat.card_fun,Nat.card_fin,Nat.cast_pow,Real.log_pow] at hu
  rw [show J.mass * h * ((b:ℝ) * Real.log (Nat.card (Purse.Q v₀ (Purse.modulus D l k) k))) =
    J.mass * b * (h * Real.log (Nat.card (Purse.Q v₀ (Purse.modulus D l k) k))) by ring] at hu
  exact hu

theorem net_drop (Ξ : PriceSystem K) (P : Pack K b J) (hh : 0 ≤ h) :
    net v₀ D l k Ξ.C P h -
      J.mass * b * (h * Real.log (Nat.card (Purse.Q v₀ (Purse.modulus D l k) k))) ≤
      Ξ.C.cost (ground v₀ D l k P h + P.mark) - Ξ.C.cost (ground v₀ D l k P h) := by
  have he : ground v₀ D l k P h + P.mark =
      P.all + Launch.literal (v := v₀) (D := D) l k P h := add_right_comm _ _ _
  rw [he,net]
  linarith only [ground_bound v₀ D l k Ξ P hh]

end Root

section Trees
variable {R : Leaf K b} {S : ℕ → Stage K b} {β : Basis (K →+* ℂ) ℤ (𝓞 K)}
  {E F : Type} [Fintype E] [Fintype F] {η c c' ℓ ε : ℝ}
  {s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ)} {Z : E → Band}
  {s' : F → Goldbach.Cubic.Period.Band Gal(K/ℚ)} {Z' : F → Band}
  {d : ℕ}

/-- 底账只含门掩码。两侧投影下的 taps 由 Literal.tap_pull 保持。 -/
theorem base_taps (T : Tree η d J) (a : Path d → E → ℕ) :
    (packet R S β c ℓ H s Z T a).base.Taps := by
  unfold packet
  induction T with
  | @leaf J _ =>
    rw [assemble]
    change (0 : Test K (Env.atom J R.α)).Taps
    simp [Test.Taps]
  | @join m g he x y ih ik =>
    rw [assemble,Pack.combine]
    simp only [Test.Taps,Test.all_add]
    exact ⟨⟨Literal.tap_pull _ (ih (a ∘ addBit false)) _,
      Literal.tap_pull _ (ik (a ∘ addBit true)) _⟩,by simp [Shadow.tests]⟩

variable [IsGalois ℚ K] {v : FinPlace K} {κ : ℝ}
  (v₀ : FinPlace K) (D l k : ℕ) [NeZero (D^l)] [NeZero (Purse.modulus D l k)]
  (Ξ : PriceSystem K)

set_option maxHeartbeats 1600000 in
/-- 真实冷价比较。给定每条路径的标记变化即可，不假设模型上的费用比较。 -/
theorem packet_step (C : RangeBound R S β c ℓ) (hb : 0 < b)
    (hc : Real.exp c + debit R β ≤ Real.exp c') (hH : 0 ≤ H)
    (T : Tree η d J) (a : Path d → E → ℕ) (a' : Path d → F → ℕ)
    (chg : ∀ i, Launch.Changes s (a i) Z s' (a' i) Z' v κ H ε)
    (hp : (v.resPrime.val : Res v₀) ≠ 0)
    (hD : v.resPrime.val.Coprime (Purse.modulus D l k)) (ht : h ≤ H/3^d) :
    let X := packet R S β c ℓ H s Z T a
    let Y := packet (Launch.grow R β v.resPrime.val) S β c' ℓ H s' Z' T a'
    net v₀ D l k Ξ.C X h + 2^d * Launch.gain K b v.resPrime.val J H ≤
      net v₀ D l k Ξ.C Y h +
        (losses J b Z a ε + 2 * costError (Launch.grow R β v.resPrime.val) c' ℓ η H d d) +
        κ * (X.all.fee / v.place.weight) := by
  let _ : Profiles := @profiles (@bose Cone.costs)
  have hu := fun M : ScaledModel v κ => tree_lift M C hb hc hH T a a' chg
  have hk := (chg default).pos
  have hw := warm_step v₀ D l k Ξ hk hu hp hD ht
  exact cold_step v₀ D l k Ξ hk
    (Fan.pure R S β (radius R c ℓ) H ℓ s Z T a)
    (Fan.pure _ S β (radius _ c' ℓ) H ℓ s' Z' T a')
    (base_taps T a) (base_taps T a') hw

end Trees
end Goldbach.Arithmetic.TreePrice
end
end FileRieszTreePrice

section FileRieszTreeReserve
/-!
# 统一的均方储备

记 B 为任意模数下代表元范数除以模数的上界。信号保留 2B 的储备。
加一位时支付 pB 后仍有 pB ≥ 2B，故不需要随轮次放宽球形误差。
-/
noncomputable section
namespace Goldbach.Arithmetic.TreePrice
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField Module WindowPrice Width Finset Fan Launch
open Real (exp log)
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {b : ℕ}
  {R : Leaf K b} {β : Basis (K →+* ℂ) ℤ (𝓞 K)} {e : ℝ}

def Reserve (R : Leaf K b) (β : Basis (K →+* ℂ) ℤ (𝓞 K)) (e : ℝ) : Prop :=
  𝔼 x, power (2 * ModO.repConstant β) (R.sig x) ≤ exp (R.width + sphereTerm K + e)^2

theorem Reserve.shaped (h : Reserve R β e) (hb : 0 < b) : R.Shaped e := by
  have hn := ModO.repConstant_nonneg β
  have h₀ : 𝔼 x, power 0 (R.sig x) ≤ exp (R.width + sphereTerm K + e)^2 := by
    refine le_trans ?_ h
    unfold power
    refine expect_le_expect fun x _ => expect_le_expect fun i _ => expect_le_expect fun σ _ => ?_
    rw [add_zero]
    exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_right (by positivity)) _)
  rw [Leaf.Shaped,div_le_iff₀' two_pos,Real.log_le_iff_le_exp (by positivity),
    two_mul,Real.exp_add,← pow_two,add_sub_assoc]
  refine le_trans ?_ h₀
  have : NeZero b := ⟨hb.ne'⟩
  simp only [power,add_zero,Finset.expect_add_distrib,Fintype.expect_const]
  refine le_of_eq (congrArg (fun x : ℝ => 1+x) ?_)
  refine Eq.trans ?_ (Finset.expect_comm ..).symm
  exact Finset.expect_congr rfl fun _ _ => Finset.expect_comm ..

private theorem reserveAmplify {x y B C : ℝ} {n : ℕ} [NeZero n] (hx : 0 ≤ x) (hB : 0 ≤ B)
    (hz : x ≤ n * (y+B)) (hr : B*n + 2*B ≤ C*n) :
    1 + (x + 2*B)^2 ≤ (n:ℝ)^2 * (1+(y+C)^2) := by
  rw [mul_add,mul_one,← mul_pow]
  refine add_le_add (one_le_pow₀ (by exact_mod_cast NeZero.pos n))
    (pow_le_pow_left₀ (by positivity) ?_ _)
  linarith only [hz,hr]

theorem Reserve.grow (h : Reserve R β e) (hb : 0 < b) (p : ℕ) [NeZero p] (hp : 2 ≤ p) :
    Reserve (Launch.grow R β p) β e := by
  letI := Fintype.ofFinite (ModO K p)
  have hn := ModO.repConstant_nonneg β
  have h₂ : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hp' : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  unfold Reserve
  rw [Launch.gross _ _ _ hb,add_comm _ (log p),add_assoc (log p),add_assoc (log p),
    Real.exp_add (log p),Real.exp_log hp',mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  change 𝔼 x : R.α × Digit K p b, power (2 * ModO.repConstant β)
    (fun i => (p:𝓞 K) * R.sig x.1 i + ModO.rep β (x.2 i)) ≤ _
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.mul_expect]
  refine expect_le_expect fun x _ => expect_le Finset.univ_nonempty fun z _ => ?_
  simp only [power,Finset.mul_expect]
  refine expect_le_expect fun i _ => expect_le_expect fun σ _ => ?_
  refine reserveAmplify (norm_nonneg _) hn ?_ ?_
  · rw [map_add,map_mul,map_natCast,mul_add]
    refine (norm_add_le ..).trans (add_le_add ?_ ?_)
    · rw [norm_mul,Complex.norm_natCast]
    · rw [mul_comm]
      exact ModO.norm_rep_le β (z i) σ
  · linarith only [mul_le_mul_of_nonneg_left h₂ hn]

theorem Reserve.iterate (h : Reserve R β e) (hb : 0 < b) (p : ℕ) [NeZero p]
    (hp : 2 ≤ p) (j : ℕ) : Reserve (raised R β p j) β e := by
  induction j with
  | zero => exact h
  | succ j ih => exact ih.grow hb p hp

variable {D : ℕ} {v₀ : FinPlace K} {A : Shape v₀ D b} {r C : ℝ}

/-- 若有低位因子，可直接以 r ≥ (1 + 2/D^l)B 启动。 -/
theorem start_reserve (β : Basis (K →+* ℂ) ℤ (𝓞 K)) (hb : 0 < b)
    (ha : A.Bounds r e C) (l : ℕ) [NeZero (D^l)]
    (hr : ModO.repConstant β * (D^l:ℕ) + 2*ModO.repConstant β ≤ r * (D^l:ℕ)) :
    Reserve (leaf A β l) β e := by
  letI := Fintype.ofFinite (ModO K (D^l))
  have hp : (0:ℝ) < (D^l:ℕ) := by exact_mod_cast NeZero.pos _
  unfold Reserve
  rw [Launch.width _ _ hb,add_comm _ (log (D^l:ℕ)),add_assoc (log (D^l:ℕ)),
    (add_assoc (log (D^l:ℕ))),Real.exp_add (log (D^l:ℕ)),Real.exp_log hp,mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha.power_le (sq_nonneg _))
  change 𝔼 x : (Fin A.d → Res v₀) × (Fin b → ModO K (D^l)),
    power (2 * ModO.repConstant β) (signal A β x) ≤ _
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.mul_expect]
  refine expect_le_expect fun x _ => expect_le Finset.univ_nonempty fun z _ => ?_
  simp only [power,Finset.mul_expect]
  refine expect_le_expect fun i _ => expect_le_expect fun σ _ => ?_
  exact reserveAmplify (norm_nonneg _) (ModO.repConstant_nonneg β)
    (feedback β le_rfl (A := A) (l := l) (x,z) i σ) hr

theorem start_uniform (β : Basis (K →+* ℂ) ℤ (𝓞 K)) (hb : 0 < b)
    (ha : A.Bounds r e C) (hr : 3*ModO.repConstant β ≤ r) (l : ℕ) [NeZero (D^l)] :
    Reserve (leaf A β l) β e := by
  have h₁ : (1:ℝ) ≤ (D^l:ℕ) := by exact_mod_cast NeZero.pos (D^l)
  refine start_reserve β hb ha l ?_
  linarith only [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (D^l) : (0:ℝ) ≤ (D^l:ℕ)),
    mul_le_mul_of_nonneg_left h₁ (ModO.repConstant_nonneg β)]

variable {η : ℝ} {d : ℕ} {J : Sector} {E : Type} [Fintype E]

/-- 第 j 轮实际整树的标记费上界。宽度为初值加 j log p。 -/
theorem Reserve.fee (h : Reserve R β e) (hb : 0 < b) (p : ℕ) [NeZero p] (hp : 2 ≤ p)
    (j : ℕ) (S : ℕ → Stage K b) (c ℓ H : ℝ) (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ))
    (Z : E → Band) (T : Tree η d J) (a : Path d → E → ℕ) :
    (packet (raised R β p j) S β c ℓ H s Z T a).all.fee ≤
      ∑ i, Pack.charge (b := b) (a i) Z J.mass (Pack.baseband R e + j * log p) := by
  have hf := Fan.fee (raised R β p j) S β (radius (raised R β p j) c ℓ)
    H ℓ s Z T a ((h.iterate hb p hp j).shaped hb)
  have he : Pack.baseband (raised R β p j) e = Pack.baseband R e + j * log p := by
    rw [Pack.baseband,Pack.baseband,raised_width R β p hb]
    ring
  rwa [he] at hf

end Goldbach.Arithmetic.TreePrice
end
end FileRieszTreeReserve

section FileRieszTreeHistory
/-!
# 逐轮加位的真实对数下界

标记表及标记的有限索引类型均可随轮改变。共同的扩张素位 v 与初始
商的素位 v₀ 分开。每轮的温度 κ 和旧标记的降温量 ε 也可各不相同。
-/
noncomputable section
namespace Goldbach.Arithmetic.TreePrice
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField Module WindowPrice Width Fan Finset
open Goldbach.Arithmetic.Gradient Goldbach.Arithmetic.Joint
open scoped Classical

structure Page (K : Type) [Field K] [NumberField K] (d : ℕ) where
  I : Type
  [fin : Fintype I]
  bands : I → Goldbach.Cubic.Period.Band Gal(K/ℚ)
  windows : I → Band
  live : Path d → I → ℕ

instance {K : Type} [Field K] [NumberField K] {d : ℕ} (P : Page K d) :
    Fintype P.I := P.fin

/-- 所有字段都是原始数据，不包含价格不等式。 -/
structure Plan (K : Type) [Field K] [NumberField K] (b d : ℕ) (η : ℝ) (J : Sector) where
  R : Leaf K b
  S : ℕ → Stage K b
  β : Basis (K →+* ℂ) ℤ (𝓞 K)
  v : FinPlace K
  T : Tree η d J
  c : ℝ
  ℓ : ℝ
  H : ℝ
  page : ℕ → Page K d
  κ : ℕ → ℝ
  ε : ℕ → ℝ

variable {K : Type} [Field K] [NumberField K] {b d : ℕ} {η : ℝ} {J : Sector}

namespace Plan
variable (A : Plan K b d η J)

abbrev leafAt (j : ℕ) := raised A.R A.β A.v.resPrime.val j
abbrev upper (j : ℕ) := marginAt A.R A.β A.v.resPrime.val A.c j

def stage (j : ℕ) :=
  packet (A.leafAt j) A.S A.β (A.upper j) A.ℓ A.H
    (A.page j).bands (A.page j).windows A.T (A.page j).live

def toll (j : ℕ) : ℝ :=
  losses J b (A.page j).windows (A.page j).live (A.ε j) +
    2 * costError (A.leafAt (j+1)) (A.upper (j+1)) A.ℓ η A.H d d +
    A.κ j * ((A.stage j).all.fee / A.v.place.weight)

def reward : ℝ := 2^d * Launch.gain K b A.v.resPrime.val J A.H

theorem width (hb : 0 < b) (j : ℕ) :
    (A.leafAt j).width = A.R.width + j * Real.log A.v.resPrime.val :=
  raised_width A.R A.β A.v.resPrime.val hb j

theorem funded (C : RangeBound A.R A.S A.β A.c A.ℓ) (hb : 0 < b) (j : ℕ) :
    RangeBound (A.leafAt j) A.S A.β (A.upper j) A.ℓ :=
  raised_range A.R A.β A.v.resPrime.val A.c C hb j

theorem capped (hb : 0 < b) (j : ℕ) :
    A.upper j ≤ Real.log (Real.exp A.c + 2 * debit A.R A.β) :=
  margin_le A.R A.β A.v.resPrime.val A.c hb A.v.resPrime.property.two_le j

theorem taps (j : ℕ) : (A.stage j).base.Taps :=
  base_taps A.T (A.page j).live

theorem pure (j : ℕ) : (A.stage j).all.Pure :=
  Fan.pure (A.leafAt j) A.S A.β _ A.H A.ℓ (A.page j).bands (A.page j).windows A.T (A.page j).live

variable [IsGalois ℚ K]

def changes (j : ℕ) : Prop :=
  ∀ i, Launch.Changes (A.page j).bands ((A.page j).live i) (A.page j).windows
    (A.page (j+1)).bands ((A.page (j+1)).live i) (A.page (j+1)).windows A.v (A.κ j) A.H (A.ε j)

variable (v₀ : FinPlace K) (D l k : ℕ) [NeZero (D^l)] [NeZero (Purse.modulus D l k)]
  (Ξ : PriceSystem K) {h : ℝ}

/-- 用 Band 的显式 tariff 取代旧树的模型费用。 -/
def bill (e : ℝ) (j : ℕ) : ℝ :=
  losses J b (A.page j).windows (A.page j).live (A.ε j) +
    2 * costError (A.leafAt (j+1)) (A.upper (j+1)) A.ℓ η A.H d d +
    A.κ j * ((∑ i, Pack.charge (b := b) ((A.page j).live i) (A.page j).windows
      J.mass (Pack.baseband A.R e + j * Real.log A.v.resPrime.val)) / A.v.place.weight)

theorem toll_le {e : ℝ} (hs : Reserve A.R A.β e) (hb : 0 < b) (j : ℕ) (hc : A.changes j) :
    A.toll j ≤ A.bill e j := by
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right ?_ A.v.place.weight_pos.le) (hc default).pos.le)
  exact hs.fee hb A.v.resPrime.val A.v.resPrime.property.two_le j A.S (A.upper j)
    A.ℓ A.H (A.page j).bands (A.page j).windows A.T (A.page j).live

theorem advance (C : RangeBound A.R A.S A.β A.c A.ℓ) (hb : 0 < b)
    (hp : (A.v.resPrime.val : Res v₀) ≠ 0)
    (hD : A.v.resPrime.val.Coprime (Purse.modulus D l k))
    (ht : h ≤ A.H / 3^d) (j : ℕ) (hc : A.changes j) :
    net v₀ D l k Ξ.C (A.stage j) h + A.reward ≤
      net v₀ D l k Ξ.C (A.stage (j+1)) h + A.toll j := by
  have hh := packet_step v₀ D l k Ξ (A.funded C hb j) hb
    (margin_step A.R A.β A.v.resPrime.val A.c j).ge (hc default).nonneg A.T
    (A.page j).live (A.page (j+1)).live hc hp hD ht
  exact hh.trans_eq (add_assoc _ _ _)

/-- 对历史长度严格归纳。只要求实际经过的轮次有标记覆盖。 -/
theorem history (C : RangeBound A.R A.S A.β A.c A.ℓ) (hb : 0 < b)
    (hp : (A.v.resPrime.val : Res v₀) ≠ 0)
    (hD : A.v.resPrime.val.Coprime (Purse.modulus D l k))
    (ht : h ≤ A.H / 3^d) (n : ℕ) (hc : ∀ j < n, A.changes j) :
    net v₀ D l k Ξ.C (A.stage 0) h + n * A.reward ≤
      net v₀ D l k Ξ.C (A.stage n) h + ∑ j ∈ range n, A.toll j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun j hj => hc j (Nat.lt_succ_of_lt hj))
    have step := A.advance v₀ D l k Ξ C hb hp hD ht n (hc n (Nat.lt_succ_self n))
    rw [sum_range_succ,Nat.cast_succ]
    linarith only [prev,step]

end Plan

open Launch
variable {v₀ : FinPlace K} {D l k : ℕ} [NeZero (D^l)] [NeZero (Purse.modulus D l k)]
  {c ℓ H a h t : ℝ} {δ : 𝓞 K} {β : Basis (K →+* ℂ) ℤ (𝓞 K)}

/-- 仅含启动时的局部算术条件与显式标量界。这里 k+1 是树深，k 是根商次数。 -/
structure Start (A : Shape v₀ D b) (L : Low K D) (β : Basis (K →+* ℂ) ℤ (𝓞 K))
    (δ : 𝓞 K) (l k : ℕ) (c ℓ η H a h t : ℝ) : Prop where
  digits : ∀ p, LocalDigits (place L v₀ p) δ
  unit : (D : Res v₀) ≠ 0
  rows : 0 < b
  rounds : 0 < l
  limits : ∃ R C e, Limits β v₀ δ R C c ∧ A.Bounds R e C
  length : (b:ℝ) ≤ Real.exp c
  margin : 0 ≤ ℓ
  weight : 0 ≤ a
  large : 4 ≤ a^2*b
  temp : 0 ≤ h
  room : h < t
  angle : 0 < η
  narrow : η < 1/10
  center : centerBound (size A L l) (k+1) t + 3^(k+1)*h ≤ H
  cap : t + 8*centerBound (size A L l) (k+1) t ≤ H
  drift : h + (1-(1-η)^(k+1)) * (4*centerBound (size A L l) (k+1) t) ≤ t

variable {A : Shape v₀ D b} {L : Low K D}
  (B : Start A L β δ l k c ℓ η H a h t)

include B in
theorem Start.rangeBound : RangeBound (leaf A β l) (stages A δ) β c ℓ := by
  obtain ⟨_,_,_,limits,shape⟩ := B.limits
  exact limits.shape shape B.rows B.length B.margin l

include B in
theorem Start.cutoff : h ≤ H / 3^(k+1) := by
  have ht := B.temp.trans B.room.le
  have hC : 0 ≤ centerBound (size A L l) (k+1) t := by
    unfold centerBound
    positivity
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 3^(k+1)), mul_comm]
  exact (le_add_of_nonneg_left hC).trans B.center

/-- 根商对数项。扣除初值梯度缺陷和启动时的分盒误差。 -/
def floorPrice (A : Shape v₀ D b) (β : Basis (K →+* ℂ) ℤ (𝓞 K)) (l k : ℕ)
    [NeZero (D^l)] [NeZero (Purse.modulus D l k)] (J : Sector) (c ℓ η H a h t : ℝ) :=
  J.mass * b * (h * Real.log (Nat.card (Purse.Q v₀ (Purse.modulus D l k) k)) -
    deficiency (leaf A β l) c ℓ η H a h t (k+1))

set_option maxHeartbeats 1600000 in
include B in
theorem opening (Ξ : PriceSystem K) (T : Tree η (k+1) J) (P : Page K (k+1)) :
    floorPrice A β l k J c ℓ η H a h t ≤
      net v₀ D l k Ξ.C (packet (leaf A β l) (stages A δ) β c ℓ H P.bands P.windows T P.live) h := by
  let _ : Profiles := @profiles (@bose Cone.costs)
  obtain ⟨W⟩ := Joint.precise (size A L l) (k+1) (size_pos A L B.rows B.rounds)
    B.temp B.room B.center B.cap B.angle B.narrow B.drift
  have hH : 0 ≤ H := by
    have hc := (le_div_iff₀ (by positivity : (0:ℝ) < 3^(k+1))).mp B.cutoff
    exact (mul_nonneg B.temp (by positivity)).trans hc
  have h₁ := Launch.normalize A L β B.digits B.unit (l := l) (d := k)
    (c := c) (ℓ := ℓ) (H := H) (t := t) T B.angle B.temp B.rounds B.rows B.weight B.large
  have h₂ := Launch.initial A L β B.digits l k B.unit P.bands P.windows Ξ T P.live B.rangeBound hH W
  refine h₁.trans (h₂.trans (sub_le_sub ?_ le_rfl))
  apply Ξ.C_transfer.cost_le
  intro M
  rw [Pack.all,Test.read_add,Test.read_add,Test.read_add]
  exact sup_le_sup le_sup_left le_rfl

def schedule (A : Shape v₀ D b) (β : Basis (K →+* ℂ) ℤ (𝓞 K)) (δ : 𝓞 K)
    (l : ℕ) [NeZero (D^l)] (v : FinPlace K) (T : Tree η d J) (c ℓ H : ℝ)
    (pages : ℕ → Page K d) (κ ε : ℕ → ℝ) : Plan K b d η J :=
  ⟨leaf A β l,stages A δ,β,v,T,c,ℓ,H,pages,κ,ε⟩

variable [IsGalois ℚ K]

set_option maxHeartbeats 1800000 in
include B in
/-- 从局部数字、实际叶初值及每轮保留和新增的标记，推出第 n 轮冷价下界。 -/
theorem actual (Ξ : PriceSystem K) (v : FinPlace K) (T : Tree η (k+1) J)
    (pages : ℕ → Page K (k+1)) (κ ε : ℕ → ℝ)
    (hp : (v.resPrime.val : Res v₀) ≠ 0) (hD : v.resPrime.val.Coprime D)
    (n : ℕ) (hc : ∀ j < n, (schedule A β δ l v T c ℓ H pages κ ε).changes j) :
    let U := schedule A β δ l v T c ℓ H pages κ ε
    floorPrice A β l k J c ℓ η H a h t + n * U.reward - ∑ j ∈ range n, U.toll j ≤
      net v₀ D l k Ξ.C (U.stage n) h := by
  let U := schedule A β δ l v T c ℓ H pages κ ε
  have h₀ : floorPrice A β l k J c ℓ η H a h t ≤ net v₀ D l k Ξ.C (U.stage 0) h :=
    opening B Ξ T (pages 0)
  have h₁ := U.history v₀ D l k Ξ B.rangeBound B.rows hp
    (show v.resPrime.val.Coprime (Purse.modulus D l k) from hD.pow_right _) B.cutoff n hc
  exact sub_le_iff_le_add.mpr ((add_le_add h₀ le_rfl).trans h₁)

set_option maxHeartbeats 1800000 in
include B in
/-- 整树的显式对数下界。左端在指定各页后不再引用任何测试的价格或费用。 -/
theorem actual_billed (Ξ : PriceSystem K) (v : FinPlace K) (T : Tree η (k+1) J)
    (pages : ℕ → Page K (k+1)) (κ ε : ℕ → ℝ)
    (hp : (v.resPrime.val : Res v₀) ≠ 0) (hD : v.resPrime.val.Coprime D)
    {r e C : ℝ} (ha : A.Bounds r e C) (hr : 3*ModO.repConstant β ≤ r)
    (n : ℕ) (hc : ∀ j < n, (schedule A β δ l v T c ℓ H pages κ ε).changes j) :
    let U := schedule A β δ l v T c ℓ H pages κ ε
    floorPrice A β l k J c ℓ η H a h t + n * U.reward - ∑ j ∈ range n, U.bill e j ≤
      net v₀ D l k Ξ.C (U.stage n) h := by
  let U := schedule A β δ l v T c ℓ H pages κ ε
  have hs : Reserve U.R U.β e := start_uniform β B.rows ha hr l
  refine le_trans (sub_le_sub le_rfl ?_) (actual B Ξ v T pages κ ε hp hD n hc)
  exact sum_le_sum fun j hj => U.toll_le hs B.rows j (hc j (mem_range.mp hj))

end Goldbach.Arithmetic.TreePrice
end
end FileRieszTreeHistory

section FileRieszTreeZoom
/-!
# 在小高度启动后恢复实际前缀高度

零顶根商在底账上没有增量。对同一未加标记的底账，将零顶与真实顶
作凸组合，故小顶的净价下界可以等比放大。加标记与逐轮推进均在
放大之后操作，避免把历史上的逐轮支出放大。
-/
noncomputable section
namespace Goldbach.Arithmetic.TreePrice
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField Module WindowPrice Width Fan Finset
open Goldbach.Arithmetic.Gradient Goldbach.Arithmetic.Joint Launch
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {b : ℕ} {J : Sector}
  {v₀ : FinPlace K} {D l k : ℕ} [NeZero (D^l)] [NeZero (Purse.modulus D l k)]
  {c ℓ H a h t η z : ℝ} {δ : 𝓞 K} {β : Basis (K →+* ℂ) ℤ (𝓞 K)}

section
variable (v₀ : FinPlace K) (D l k : ℕ) [NeZero (D^l)] [NeZero (Purse.modulus D l k)]

def bare (Ξ : PriceSystem K) (P : Pack K b J) (h : ℝ) :=
  Ξ.C.cost (P.base + literal (v := v₀) (D := D) l k P h) - Ξ.C.cost P.base

theorem amplify (Ξ : PriceSystem K) (P : Pack K b J) (hz : 1 ≤ z) (h : ℝ) :
    z * bare v₀ D l k Ξ P (h/z) ≤ net v₀ D l k Ξ.C P h := by
  let _ : Profiles := @profiles (@bose Cone.costs)
  let g := literal (v := v₀) (D := D) l k P
  have hp : 0 < z := zero_lt_one.trans_le hz
  have hs : z⁻¹ ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity, inv_le_one_of_one_le₀ hz⟩
  have hmix : Test.Mix (1-z⁻¹) z⁻¹ (g 0) (g h) (g (h/z)) := by
    apply Test.Mix.run
    rw [div_eq_mul_inv,mul_zero,zero_add,mul_comm]
  have hc := Ξ.C_transfer.mix hs ((Test.Mix.refl P.base _).add hmix)
  have hzero : Ξ.C.cost (P.base + g 0) = Ξ.C.cost P.base := by
    apply Ξ.C_transfer.cost_congr
    intro M
    dsimp only [g]
    rw [Test.read_add,Launch.tap,up_zero,Read.tap_zero,sup_bot_eq]
  rw [hzero] at hc
  have hu : z * (Ξ.C.cost (P.base + g (h/z)) - Ξ.C.cost P.base) ≤
      Ξ.C.cost (P.base + g h) - Ξ.C.cost P.base := by
    rw [mul_comm,← le_div_iff₀ hp]
    conv_rhs => rw [div_eq_mul_inv]
    linarith only [hc]
  refine hu.trans (sub_le_sub ?_ le_rfl)
  apply Ξ.C_transfer.cost_le
  intro M
  rw [Pack.all,Test.read_add,Test.read_add,Test.read_add]
  exact sup_le_sup le_sup_left le_rfl

end

variable {A : Shape v₀ D b} {L : Low K D}

set_option maxHeartbeats 1700000 in
theorem opening_zoom (B : Start A L β δ l k c ℓ η H a (h/z) t) (hz : 1 ≤ z)
    (Ξ : PriceSystem K) (T : Tree η (k+1) J) (P : Page K (k+1)) :
    z * floorPrice A β l k J c ℓ η H a (h/z) t ≤
      net v₀ D l k Ξ.C (packet (leaf A β l) (stages A δ) β c ℓ H P.bands P.windows T P.live) h := by
  obtain ⟨W⟩ := Joint.precise (size A L l) (k+1) (size_pos A L B.rows B.rounds)
    B.temp B.room B.center B.cap B.angle B.narrow B.drift
  have hH : 0 ≤ H := by
    have hc := (le_div_iff₀ (by positivity : (0:ℝ) < 3^(k+1))).mp B.cutoff
    exact (mul_nonneg B.temp (by positivity)).trans hc
  have h₁ := Launch.normalize A L β B.digits B.unit (l := l) (d := k)
    (c := c) (ℓ := ℓ) (H := H) (t := t) T B.angle B.temp B.rounds B.rows B.weight B.large
  have h₂ := Launch.initial A L β B.digits l k B.unit P.bands P.windows Ξ T P.live B.rangeBound hH W
  refine le_trans ?_ (amplify v₀ D l k Ξ _ hz h)
  exact mul_le_mul_of_nonneg_left (h₁.trans h₂) (zero_le_one.trans hz)

variable [IsGalois ℚ K]
set_option maxHeartbeats 1700000 in
theorem zoom_billed (B : Start A L β δ l k c ℓ η H a (h/z) t) (hz : 1 ≤ z)
    (ht : h ≤ H / 3^(k+1)) (Ξ : PriceSystem K) (v : FinPlace K) (T : Tree η (k+1) J)
    (pages : ℕ → Page K (k+1)) (κ ε : ℕ → ℝ)
    (hp : (v.resPrime.val : Res v₀) ≠ 0) (hD : v.resPrime.val.Coprime D)
    {r e C : ℝ} (ha : A.Bounds r e C) (hr : 3*ModO.repConstant β ≤ r)
    (n : ℕ) (hc : ∀ j < n, (schedule A β δ l v T c ℓ H pages κ ε).changes j) :
    let U := schedule A β δ l v T c ℓ H pages κ ε
    z * floorPrice A β l k J c ℓ η H a (h/z) t + n * U.reward - ∑ j ∈ range n, U.bill e j ≤
      net v₀ D l k Ξ.C (U.stage n) h := by
  let U := schedule A β δ l v T c ℓ H pages κ ε
  have hs : Reserve U.R U.β e := start_uniform β B.rows ha hr l
  have h₀ : z * floorPrice A β l k J c ℓ η H a (h/z) t ≤ net v₀ D l k Ξ.C (U.stage 0) h :=
    opening_zoom B hz Ξ T (pages 0)
  have h₁ := U.history v₀ D l k Ξ B.rangeBound B.rows hp
    (show v.resPrime.val.Coprime (Purse.modulus D l k) from hD.pow_right _) ht n hc
  refine le_trans (sub_le_sub le_rfl ?_) (sub_le_iff_le_add.mpr ((add_le_add h₀ le_rfl).trans h₁))
  exact sum_le_sum fun j hj => U.toll_le hs B.rows j (hc j (mem_range.mp hj))

end Goldbach.Arithmetic.TreePrice
end
end FileRieszTreeZoom

section FileRieszTreeBudget
/-!
# 小顶启动的显式常数

r 是大尺度，b 是叶长。用 b² 放大价格，预留 r⁻⁴⁰⁰ 的相对顶差。
当 b ≥ r^810，实际的 η=b⁻⁴ 和 ℓ=64 log b 可同时吸收梯度误差和门费。
-/
noncomputable section
namespace Goldbach.Arithmetic.TreePrice.Zoom
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField Module WindowPrice Width Fan Finset
open Joint Launch Terminal.Scale
open Real (exp log)
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {b n : ℕ}
  {r B c ℓ η h H y x e : ℝ}

def bump (r : ℝ) := (r^400)⁻¹

def top (r B h : ℝ) := (1+bump r)*(h/B^2)

theorem room (hr : 120 ≤ r) (hb : r^810 ≤ B) :
    r ≤ B ∧ 4 ≤ bump r ^ 2 * B ∧ (B^4)⁻¹ ≤ bump r := by
  have h₁ : 1 ≤ r := by linarith
  have h₀ : 0 < r := by linarith
  have hB : r ≤ B := (le_self_pow₀ h₁ (by decide : 810 ≠ 0)).trans hb
  refine ⟨hB,?_,?_⟩
  · rw [bump,inv_pow,← pow_mul,inv_mul_eq_div,le_div_iff₀ (by positivity)]
    exact (Terminal.Scale.grow h₁ (by decide : 400 * 2 < 810) 4 (by linarith)).trans hb
  · unfold bump
    apply inv_anti₀ (by positivity : 0 < r^400)
    exact (pow_le_pow_right₀ h₁ (by decide : 400 ≤ 810)).trans
      (hb.trans (le_self_pow₀ (h₁.trans hB) (by decide : 4 ≠ 0)))

set_option maxHeartbeats 1000000 in
theorem gradient (hr : 120 ≤ r) (hd : (2:ℝ)^n ≤ r)
    (hη : η ≤ bump r) (hh : 0 ≤ h) (hu : h ≤ r^250)
    (he : 0 ≤ e) (he' : e ≤ r) (hx : 0 ≤ x) (hx' : x ≤ r^101)
    (hB : 0 < B) :
    B^2 * ((2*waste η (bump r) n*(h/B^2) + 2^n*(top r B h - h/B^2))*e*x) ≤ 1/2 := by
  have h₁ : 1 ≤ r := by linarith
  have h₀ : 0 < r := by linarith
  have ha : 0 ≤ bump r := by unfold bump; positivity
  have h₆ : (6:ℝ)^n ≤ r^3 := by
    refine (pow_le_pow_left₀ (by norm_num) (by norm_num : (6:ℝ) ≤ 2^3) n).trans ?_
    rw [← pow_mul,mul_comm 3 n,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hd _
  have h₂ : (2:ℝ)^n ≤ r^3 := hd.trans (le_self_pow₀ h₁ (by decide))
  have hw : 2*waste η (bump r) n + 2^n*bump r ≤ 43*bump r*r^3 := by
    have hh₁ : 0 ≤ (6:ℝ)^n-2^n :=
      sub_nonneg.mpr (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    have hh₂ := mul_le_mul_of_nonneg_right hη hh₁
    unfold waste
    linarith only [hh₂,mul_le_mul_of_nonneg_left h₆ ha,mul_le_mul_of_nonneg_left h₂ ha,
      mul_nonneg ha (by positivity : (0:ℝ) ≤ 2^n),mul_nonneg ha (by positivity : 0 ≤ r^3)]
  calc
    _ = (2*waste η (bump r) n + 2^n*bump r)*h*e*x := by unfold top; field_simp; ring
    _ ≤ 43*bump r*r^3 * r^250*r*r^101 := by
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hw hh) he) hx).trans (by gcongr)
    _ = (43*r^355)/r^400 := by unfold bump; rw [div_eq_mul_inv]; ring
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [Terminal.Scale.grow h₁ (by decide : 355 < 400) 86 (by linarith)]

set_option maxHeartbeats 1000000 in
theorem gates (hB : 120 ≤ B) (hd : (2:ℝ)^n ≤ B) (he : (finrank ℚ K:ℝ) ≤ B)
    (hH : 0 ≤ H) (hH' : H ≤ B) (hy : 0 ≤ y) (hy' : y+22 ≤ B) :
    B^2 * residue K n (B^4)⁻¹ H y (64*log B) ≤ 1/2 := by
  have hp : 0 < B := by linarith
  have hb : 1 ≤ B := by linarith
  have hg : exp (-(64*log B)/4) = (B^16)⁻¹ := by
    rw [show -(64*log B)/4 = -((16:ℕ)*log B) by push_cast; ring,
      Real.exp_neg,Real.exp_nat_mul,Real.exp_log hp]
  have hu : exp (-(64*log B)) ≤ (B^16)⁻¹ := by
    rw [← hg,Real.exp_le_exp]
    linarith only [Real.log_nonneg hb]
  have hdiv : (200:ℝ)/((B^4)⁻¹)^2 = 200*B^8 := by rw [div_eq_mul_inv,inv_pow,inv_inv,← pow_mul]
  have hd' : 0 ≤ (2:ℝ)^n - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have hd'' : (2:ℝ)^n - 1 ≤ B := by linarith only [hd]
  have hs : (4:ℝ) ≤ 4*B^8*B := by
    simpa only [mul_one,← mul_assoc] using mul_le_mul_of_nonneg_left
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb : 1 ≤ B^8) hb) (by norm_num : (0:ℝ) ≤ 4)
  unfold residue
  rw [Nat.card_eq_fintype_card,NumberField.Embeddings.card,hg,hdiv]
  calc
    _ ≤ B^2*(2*B*B*B*(4*B^8*B*(B^16)⁻¹+200*B^8*B*(B^16)⁻¹)) := by gcongr
    _ = 408/B^2 := by field_simp; ring
    _ ≤ _ := by rw [div_le_iff₀ (by positivity)]; nlinarith only [hB]

set_option maxHeartbeats 1000000 in
theorem span_room (R : Leaf K b) (hr : 120 ≤ r) (hb : r^810 ≤ B)
    (hd : (2:ℝ)^n ≤ r) (hw : R.width ≤ 2*r^101)
    (hc : 0 ≤ c) (hc' : c ≤ r^101) (hl : 0 ≤ ℓ) (hl' : ℓ ≤ r^101) :
    0 ≤ span R c ℓ n ∧ span R c ℓ n + 22 ≤ B := by
  have h₁ : 1 ≤ r := by linarith
  have hd₀ : 0 ≤ (2:ℝ)^n-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have hd' : (2:ℝ)^n - 1 ≤ r := by linarith only [hd]
  have hw₀ := RangeBound.width_nn R
  rw [span_formula]
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ r*(2*r^101+r^101)+r*(9*r^101+3*r^101)+22 := by gcongr
    _ ≤ 37*r^102 := by linarith only [one_le_pow₀ h₁ (n := 102)]
    _ ≤ B := (Terminal.Scale.grow h₁ (by decide : 102 < 810) 37 (by linarith)).trans hb

set_option maxHeartbeats 1000000 in
theorem small (R : Leaf K b) (hr : 120 ≤ r) (hb : r^810 ≤ (b:ℝ))
    (hd : (2:ℝ)^n ≤ r) (he : (finrank ℚ K:ℝ) ≤ r) (hw : R.width ≤ r^101)
    (hc : 0 ≤ c) (hc' : c ≤ r^101) (hl : ℓ = 64*log b) (hl' : ℓ ≤ r^101)
    (hη : η = ((b:ℝ)^4)⁻¹) (hh : 0 ≤ h) (hu : h ≤ r^250) (hH : 0 ≤ H) (hH' : H ≤ r^300) :
    (b:ℝ)^2 * deficiency R c ℓ η H (bump r) (h/b^2) (top r b h) n ≤ 1 := by
  obtain ⟨hbr,_,heps⟩ := room hr hb
  have hb₀ : 0 < (b:ℝ) := by linarith only [hbr,hr]
  have hl₀ : 0 ≤ ℓ := by rw [hl]; exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  obtain ⟨hs,hs'⟩ := span_room R hr hb hd (hw.trans (le_mul_of_one_le_left (by positivity) (by norm_num))) hc hc' hl₀ hl'
  have hH'' := hH'.trans ((pow_le_pow_right₀ (by linarith : 1 ≤ r) (by decide : 300 ≤ 810)).trans hb)
  have h₁ := gradient hr hd (hη.le.trans heps) hh hu (Nat.cast_nonneg _) he
    (RangeBound.width_nn R) hw hb₀
  have h₂ := gates (hr.trans hbr) (hd.trans hbr) (he.trans hbr) hH hH'' hs hs'
  rw [deficiency,mul_add]
  rw [← hη,← hl] at h₂
  exact (add_le_add h₁ h₂).trans (by norm_num)

end Goldbach.Arithmetic.TreePrice.Zoom
end

/-!
# 从实际字母表构造小顶启动参数

每一位的字母表至少有两个元素。因而初始叶的总对数宽度已经
限制了所有门的位置数，无须另设素因子个数或分歧次数上界。
-/
noncomputable section
namespace Goldbach.Arithmetic.TreePrice.Zoom
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField Module WindowPrice Width Fan Finset
open Gradient Gradient.Step Joint Launch Terminal.Scale
open Real (log exp)
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {b n D l k : ℕ}
  {v : FinPlace K} {G : Shape v D b} {L : Low K D}
  {β : Basis (K →+* ℂ) ℤ (𝓞 K)} {δ : 𝓞 K} {r B c ℓ η h H : ℝ}

private theorem alphabet (F : Type) [Field F] [Finite F] :
    1 ≤ 2*log (Nat.card F) := by
  letI := Fintype.ofFinite F
  have ht : 2 ≤ Nat.card F := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have hc : (2:ℝ) ≤ Nat.card F := by exact_mod_cast ht
  have hu := (Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)).trans
    (Real.log_le_log (by norm_num) hc)
  linarith only [hu]

variable [NeZero (D^l)]

set_option maxHeartbeats 1000000 in
theorem letter_count (hd : ∀ p, LocalDigits (place L v p) δ) (hv : (D:Res v) ≠ 0)
    (hb : 0 < b) (he : (finrank ℚ K:ℝ) ≤ r) (hw : (leaf G β l).width ≤ r^101) :
    (∑ i, (size G L l i:ℝ)) ≤ 2*b*r^102 := by
  have hm : 0 < finrank ℚ K := Module.finrank_pos
  have hr := (Nat.cast_pos.mpr hm : (0:ℝ) < finrank ℚ K).trans_le he
  have hw₀ := RangeBound.width_nn (leaf G β l)
  have hlog : (∑ p, (size G L l p:ℝ)*log (Nat.card (Letters L v p))) =
      (b:ℝ)*finrank ℚ K*(leaf G β l).width := by
    rw [input_log G L β hd l 0 hv,Leaf.width,Nat.card_eq_fintype_card]
    field_simp
  calc
    _ ≤ ∑ i, 2*((size G L l i:ℝ)*log (Nat.card (Letters L v i))) := by
      refine sum_le_sum fun i _ => ?_
      linarith only [mul_le_mul_of_nonneg_left (alphabet (Letters L v i))
        (Nat.cast_nonneg (size G L l i) : (0:ℝ) ≤ _)]
    _ = 2*((b:ℝ)*finrank ℚ K*(leaf G β l).width) := by rw [← Finset.mul_sum,hlog]
    _ ≤ 2*((b:ℝ)*r*r^101) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
theorem center_unit (hd : ∀ p, LocalDigits (place L v p) δ) (hv : (D:Res v) ≠ 0)
    (hr : 120 ≤ r) (hb : r^810 ≤ (b:ℝ)) (he : (finrank ℚ K:ℝ) ≤ r)
    (hm : (2:ℝ)^n ≤ r) (hw : (leaf G β l).width ≤ r^101) :
    centerBound (size G L l) n 1 ≤ (b:ℝ)^2 := by
  have hr₁ : 1 ≤ r := by linarith
  have hbr := (room hr hb).1
  have hb₁ := hr₁.trans hbr
  have hb₀ : 0 < b := Nat.cast_pos.mp (zero_lt_one.trans_le hb₁)
  have hx := letter_count hd hv hb₀ he hw
  have h₃ : (3:ℝ)^n ≤ r^2 := by
    refine (pow_le_pow_left₀ (by norm_num) (by norm_num : (3:ℝ) ≤ 2^2) n).trans ?_
    rw [← pow_mul,mul_comm 2 n,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hm _
  unfold centerBound Gradient.Step.count
  rw [← Finset.mul_sum,mul_one]
  push_cast
  calc
    _ ≤ r^2*(2*(1+r*(2*(b:ℝ)*r^102))) := by gcongr
    _ ≤ 6*r^105*b := by
      have hq : r^2 ≤ r^105*(b:ℝ) :=
        (pow_le_pow_right₀ hr₁ (by decide : 2 ≤ 105)).trans
          (le_mul_of_one_le_right (by positivity) hb₁)
      linarith only [hq]
    _ ≤ (b:ℝ)^2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right
        ((Terminal.Scale.grow hr₁ (by decide : 105 < 810) 6 (by linarith)).trans hb) (by positivity)

section
variable {I : Type} [Fintype I] {a : I → ℕ}

theorem center_cost (hB : 1 ≤ B) (hc : centerBound a n 1 ≤ B^2)
    (hr : 1 ≤ r) (hh : 0 ≤ h) :
    centerBound a n (top r B h) ≤ 2*h ∧ top r B h ≤ 2*h := by
  have hp : 0 < B := by linarith
  have ha : bump r ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hr)
  have ht : 0 ≤ top r B h := by unfold top bump; positivity
  have hu : B^2 * top r B h ≤ 2*h := by
    rw [top,show B^2*((1+bump r)*(h/B^2)) = (1+bump r)*h by field_simp]
    exact mul_le_mul_of_nonneg_right (by linarith only [ha]) hh
  refine ⟨?_,(le_mul_of_one_le_left ht (one_le_pow₀ hB)).trans hu⟩
  have he := (mul_le_mul_of_nonneg_right hc ht).trans hu
  simpa only [centerBound,mul_one] using he

set_option maxHeartbeats 1000000 in
theorem fine_drift (hr : 120 ≤ r) (hb : r^810 ≤ B) (hd : (n:ℝ) ≤ r)
    (hη : η = (B^4)⁻¹) (hh : 0 ≤ h) (hc : centerBound a n (top r B h) ≤ 2*h) :
    h/B^2 + (1-(1-η)^n)*(4*centerBound a n (top r B h)) ≤ top r B h := by
  have hr₁ : 1 ≤ r := by linarith
  have hB := hr₁.trans (room hr hb).1
  have hp : 0 < B := by linarith
  have hr₀ : 0 < r := by linarith
  have he : η ≤ 1 := hη.le.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hB))
  have h₀ : 0 ≤ η := by rw [hη]; positivity
  have hx : 1-(1-η)^n ≤ n*η := by
    rw [sub_eq_add_neg (1:ℝ) η]
    linarith only [one_add_mul_le_pow (by linarith : -2 ≤ -η) n]
  have ht : 0 ≤ centerBound a n (top r B h) := by unfold centerBound top bump; positivity
  have hcost : 8*r*r^400 ≤ B^2 := by
    rw [show 8*r*r^400 = 8*r^401 by ring]
    exact ((Terminal.Scale.grow hr₁ (by decide : 401 < 810) 8 (by linarith)).trans hb).trans
      (le_self_pow₀ hB (by decide))
  have hu : r*η*(4*(2*h)) ≤ bump r*(h/B^2) := by
    rw [hη,bump]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hcost hh]
  conv_rhs => rw [top,add_mul,one_mul]
  refine add_le_add le_rfl (le_trans ?_ hu)
  exact mul_le_mul (hx.trans (mul_le_mul_of_nonneg_right hd h₀))
    (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 4))
    (mul_nonneg (by norm_num) ht) (mul_nonneg hr₀.le h₀)
end

/-- 仅有原始算术资料和半径条件，启动价格及门界在下文推出。 -/
structure Seed (G : Shape v D b) (L : Low K D) (β : Basis (K →+* ℂ) ℤ (𝓞 K))
    (δ : 𝓞 K) (l : ℕ) (c : ℝ) : Prop where
  digits : ∀ p, LocalDigits (place L v p) δ
  unit : (D:Res v) ≠ 0
  rows : 0 < b
  rounds : 0 < l
  limits : ∃ R C e, Limits β v δ R C c ∧ G.Bounds R e C
  length : (b:ℝ) ≤ exp c

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem launch (S : Seed G L β δ l c)
    (hr : 120 ≤ r) (hb : r^810 ≤ (b:ℝ)) (he : (finrank ℚ K:ℝ) ≤ r)
    (hm : (2:ℝ)^(k+1) ≤ r) (hw : (leaf G β l).width ≤ r^101)
    (hl : 0 ≤ ℓ) (hη : η = ((b:ℝ)^4)⁻¹) (hh : 0 < h) (hH : 18*h ≤ H) :
    Start G L β δ l k c ℓ η H (bump r) (h/b^2) (top r b h) := by
  obtain ⟨hbr,hlarge,heta⟩ := room hr hb
  have hb₀ : 0 < (b:ℝ) := Nat.cast_pos.mpr S.rows
  have hr₁ : 1 ≤ r := by linarith
  have hr₀ : 0 < r := by linarith
  have hn : ((k+1:ℕ):ℝ) ≤ r :=
    (by exact_mod_cast (k+1).lt_two_pow_self.le : ((k+1:ℕ):ℝ) ≤ 2^(k+1)).trans hm
  have hu := center_unit S.digits S.unit hr hb he hm hw
  obtain ⟨hc,ht⟩ := center_cost (hr₁.trans hbr) hu hr₁ hh.le
  have ha : 0 < bump r := by unfold bump; positivity
  refine ⟨S.digits,S.unit,S.rows,S.rounds,S.limits,S.length,hl,ha.le,hlarge,
    by positivity,?_,by rw [hη]; positivity,?_,?_,?_,fine_drift hr hb hn hη hh.le hc⟩
  · change h/(b:ℝ)^2 < (1+bump r)*(h/(b:ℝ)^2)
    exact lt_mul_of_one_lt_left (div_pos hh (pow_pos hb₀ 2)) (lt_add_of_pos_right _ ha)
  · have hx : bump r ≤ r⁻¹ := inv_anti₀ hr₀ (le_self_pow₀ hr₁ (by decide : 400 ≠ 0))
    exact ((hη.le.trans heta).trans hx).trans_lt (by rw [← one_div,div_lt_div_iff₀ hr₀ (by norm_num)]; linarith)
  · have h₃ : (3:ℝ)^(k+1) ≤ (b:ℝ)^2 := by
      refine (pow_le_pow_left₀ (by norm_num) (by norm_num : (3:ℝ) ≤ 2^2) _).trans ?_
      rw [← pow_mul,mul_comm 2 (k+1),pow_mul]
      exact pow_le_pow_left₀ (by positivity) (hm.trans hbr) _
    have hx := mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ h/(b:ℝ)^2)
    rw [mul_div_cancel₀ _ (by positivity : (b:ℝ)^2 ≠ 0)] at hx
    linarith only [hx,hc,hH,hh]
  · linarith only [hc,ht,hH]

end Goldbach.Arithmetic.TreePrice.Zoom
end
end FileRieszTreeBudget

section FileRieszTreeDepth
/-!
# 共同深度的满商补齐费

前缀在高度 h，逐坐标整值在高度 t。先把整值投进满商，再只为
投影到前缀的核支付 h−t 的差额。保留旧读数中的所有标记与门。
-/
noncomputable section
namespace Goldbach.Arithmetic.TreePrice.Depth
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField WindowPrice Filter
open Real (log)

variable {K : Type} [Field K] [NumberField K] {b : ℕ} {I : Sector}
  (w : FinPlace K) {N P : ℕ} (k : ℕ)

def capacity (w : FinPlace K) (N k : ℕ) : ℝ :=
  log (Nat.card (Purse.Q w N k))

def vectorPref (b : ℕ) (hp : P ∣ N) :
    (Fin b → Purse.Q w N k) →+ (Fin b → ModO K P) where
  toFun x i := Purse.pref w k hp (x i)
  map_zero' := by funext i; exact map_zero (Purse.pref w k hp)
  map_add' := by intro x y; funext i; exact map_add (Purse.pref w k hp) _ _

theorem onto (b : ℕ) (hp : P ∣ N) : Function.Surjective (vectorPref w k b hp) := by
  intro y
  choose x hx using fun i => Purse.onto w k hp (y i)
  exact ⟨x,funext hx⟩

theorem log_full (N b : ℕ) :
    log (Nat.card (Fin b → Purse.Q w N k)) = b * capacity w N k := by
  rw [Nat.card_fun,Nat.card_fin,Nat.cast_pow,Real.log_pow,capacity]

section Vector
variable {ι : Type} {u : Ultrafilter ι} (L : Series u)
  {X : Type} [Finite X] [Nonempty X] {A : Env X} {h t : ℝ}
  [NeZero N] [NeZero P] {x : X → Fin b → 𝓞 K}

def vector (w : FinPlace K) (N k : ℕ) (x : X → Fin b → 𝓞 K) (z : X) (i : Fin b) :=
  Purse.send w N k (x z i)

theorem refill (hp : P ∣ N) (hx : A.Typed I x) (ht : t ≤ h) :
    (Read.tap (up h) (fun _ => vector w N k x) : Read L (fun _ => A)).UB
      (Read.tap (up h) (fun _ z i => modO P (x z i)) ⊔ Read.tap (up t) (fun _ => x))
      (Asymptotic.const u (I.mass * b * ((h-t) * (capacity w N k - Plain.slope K P)))) := by
  have hg : A.Typed I (vector w N k x) :=
    hx.post (fun y i => Purse.send w N k (y i))
  have hu := Purse.refill L (vectorPref w k b hp) (onto w k b hp) hg ht
  have he (z : X) : vectorPref w k b hp (vector w N k x z) =
      (fun i => modO P (x z i)) := funext fun i => Purse.read w k hp (x z i)
  simp only [he] at hu
  rw [log_full,Plain.log_mod,
    show I.mass*(h-t)*(b * capacity w N k - b * Plain.slope K P) =
      I.mass*b*((h-t)*(capacity w N k-Plain.slope K P)) by ring] at hu
  refine hu.mono le_rfl (sup_le_sup le_rfl ?_)
  refine Read.le_iff.mpr fun W z hz => World.sees_tap.mpr ⟨hz.assigns,?_⟩
  exact (World.sees_tap.mp hz).2.map (fun _ y i => Purse.send w N k (y i))

/-- 任意已有背景可同时用于多行的补齐，不要求行独立。 -/
theorem above (hp : P ∣ N) (hx : A.Typed I x) (ht : t ≤ h)
    (old : Read L (fun _ => A))
    (high : Read.tap (up h) (fun _ z i => modO P (x z i)) ≤ old)
    (low : Read.tap (up t) (fun _ => x) ≤ old) :
    (old ⊔ Read.tap (up h) (fun _ => vector w N k x)).cost ≤ old.cost +
      Asymptotic.const u (I.mass*b*((h-t)*(capacity w N k - Plain.slope K P))) :=
  (((refill w k L hp hx ht).sup_left old).mono le_rfl
    (sup_le le_rfl (sup_le high low))).cost

end Vector

section One
variable (D l : ℕ) [NeZero (D^l)] [NeZero (Purse.modulus D l k)] [NeZero P]
  (F : Pack K b I) {h t : ℝ} {v : FinPlace K} {κ : ℝ}

def full (w : FinPlace K) (D l k : ℕ) [NeZero (Purse.modulus D l k)]
    (F : Pack K b I) (h : ℝ) :=
  F.all + Launch.literal (v := w) (D := D) l k F h

theorem assay_ub (M : ScaledModel v κ) (hp : P ∣ Purse.modulus D l k) (ht : t ≤ h) :
    ((full w D l k F h).read M).UB ((Plain.assay F P h t).read M)
      (Asymptotic.const M.U
        (I.mass*b*((h-t)*(capacity w (Purse.modulus D l k) k - Plain.slope K P)))) := by
  rw [full,Test.read_add,Launch.tap,Plain.read_assay,sup_assoc]
  exact (refill w k M.series hp F.typed ht).sup_left _

theorem assay_read (M : ScaledModel v κ) (hp : P ∣ Purse.modulus D l k) (ht : t ≤ h) :
    ((full w D l k F h).read M).cost ≤ ((Plain.assay F P h t).read M).cost +
      Asymptotic.const M.U
        (I.mass*b*((h-t)*(capacity w (Purse.modulus D l k) k - Plain.slope K P))) :=
  (assay_ub w k D l F M hp ht).cost

/-- (7.13) 下侧，直接使用 GBPlain 上侧的同一 assay 和同一 F.base。 -/
theorem assay_price {Ξ : TestPrice K} (hΞ : Ξ.At v κ)
    (hp : P ∣ Purse.modulus D l k) (ht : t ≤ h) :
    net w D l k Ξ F h -
      I.mass*b*((h-t)*(capacity w (Purse.modulus D l k) k - Plain.slope K P)) ≤
      Ξ.cost (Plain.assay F P h t) - Ξ.cost F.base := by
  let _ : Profiles := @profiles (@bose Cone.costs)
  have hu := hΞ.cost_le_of_ub (fun M => assay_ub w k D l F M hp ht)
  unfold net
  unfold full at hu
  linarith only [hu]

end One
end Goldbach.Arithmetic.TreePrice.Depth
end
end FileRieszTreeDepth

section FileRieszTreeRows
/-!
# 异顶共同深度

在同一个背景中按变换后的行逐一补齐满商。所有行补齐后才逆变换。
前缀由正向取模交换律提供，反向恢复只用满商上的确定性。
-/
noncomputable section
namespace Goldbach.Arithmetic.TreePrice.Depth
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField WindowPrice Finset Board
open Terminal Terminal.Batch
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {I : Sector} {b : ℕ}
  (w : FinPlace K) (D l k : ℕ) [NeZero (D^l)] [NeZero (Purse.modulus D l k)]
  {P : ℕ} [NeZero P] {v : FinPlace K} {κ : ℝ}

section General
variable {A : Type} [Fintype A] (F : A → Pack K b I)
  (M : ScaledModel v κ) (h : ℝ) (y : A → Domain F → Fin b → 𝓞 K)

def together := bundle F (fun a => full w D l k (F a) h)

def recoverable (w : FinPlace K) (N k : ℕ) {A : Type} [Fintype A]
    (F : A → Pack K b I) (y : A → Domain F → Fin b → 𝓞 K) : Prop :=
  ∀ ⦃x z : Domain F⦄, (∀ a i, Purse.send w N k (y a x i) = Purse.send w N k (y a z i)) →
    ∀ a i, Purse.send w N k (raw F a x i) = Purse.send w N k (raw F a z i)

/-- 只要所有补齐的行共同确定原商，就能读出旧包的全部试验。 -/
theorem unpack_full (old : Read M.series (fun _ => env F))
    (paid : (prepaid F P h).read M ≤ old)
    (rows : ∀ a, Read.tap (up h) (fun _ => vector w (Purse.modulus D l k) k (y a)) ≤ old)
    (back : recoverable w (Purse.modulus D l k) k F y) :
    (together w D l k F h).read M ≤ old := by
  rw [together,read_group]
  refine Read.le_iff.mpr fun W z hz => ?_
  have hv : W.At (up h)
      (fun j u a => vector w (Purse.modulus D l k) k (y a) (z j u)) :=
    World.at_pi.mpr fun a => (World.sees_tap.mp (hz.mono (rows a))).2
  refine World.sees_finset_sup.mpr ⟨hz.assigns,fun a _ => ?_⟩
  refine (World.sees_comap (.of_forall fun _ => project F a)).mpr ⟨hz.assigns,?_⟩
  have he := pick F M (g := fun a => (F a).all + Plain.prior (F a) P h) (hz.mono paid) a
  rw [Test.read_add,World.sees_sup] at he
  rw [full,Test.read_add,Launch.tap,World.sees_sup]
  refine ⟨he.1,World.sees_tap.mpr ⟨he.1.assigns,hv.of_factors ?_⟩⟩
  refine .of_forall fun j u u' heq => ?_
  exact funext (back (x := z j u) (z := z j u')
    (fun r i => congrFun (congrFun heq r) i) a)

/-- 允许任意异顶读数和任意共同背景。这里的高端前缀也必须在该背景内。 -/
theorem rows_read (t : A → ℝ) (old : Read M.series (fun _ => env F))
    (hp : P ∣ Purse.modulus D l k) (ht : ∀ a, t a ≤ h)
    (typed : ∀ a, (env F).Typed I (y a))
    (paid : (prepaid F P h).read M ≤ old)
    (high : ∀ a, Read.tap (up h) (fun _ z i => modO P (y a z i)) ≤ old)
    (low : ∀ a, Read.tap (up (t a)) (fun _ => y a) ≤ old)
    (back : recoverable w (Purse.modulus D l k) k F y) :
    ((together w D l k F h).read M).cost ≤ old.cost +
      Asymptotic.const M.U (I.mass*b*∑ a, (h-t a)*
        (capacity w (Purse.modulus D l k) k - Plain.slope K P)) := by
  let out (a : A) : Read M.series (fun _ => env F) :=
    Read.tap (up h) (fun _ => vector w (Purse.modulus D l k) k (y a))
  let price (a : A) := I.mass*b*((h-t a)*
    (capacity w (Purse.modulus D l k) k - Plain.slope K P))
  rw [Finset.mul_sum]
  have hu := unpack_full w D l k F M h y (old ⊔ univ.sup out)
    (paid.trans le_sup_left) (fun a => le_sup_of_le_right
      (Finset.le_sup (f := out) (mem_univ a))) back
  refine (Read.cost_mono hu).trans (read_all old out (fun _ => 0) price ?_)
  exact fun R hR a _ => above w k M.series hp (typed a) (ht a) R
    ((high a).trans hR) ((low a).trans hR)

theorem together_cost :
    ((together w D l k F h).read M).cost = ∑ a, ((full w D l k (F a) h).read M).cost := by
  rw [together,read_group]
  exact Read.cost_pi (fun a => (full w D l k (F a) h).read M)

end General

section Mixer
variable {B J : Type} [Fintype B] [Fintype J] [DecidableEq J]
  (U : Mixer B) (c : J → ℕ) (F : (J → Row B) → Pack K b I)
  (h : ℝ) (t : (J → Row B) → ℝ)

/-- 与上侧共用 Batch.finish、同一前缀及逐行整值 tap。 -/
theorem finish_read (M : ScaledModel v κ)
    (hp : P ∣ Purse.modulus D l k) (ht : ∀ a, t a ≤ h) :
    (∑ a, ((full w D l k (F a) h).read M).cost) ≤
      ((finish U c F P h t).read M).cost + Asymptotic.const M.U
        (I.mass*b*∑ a, (h-t a)*(capacity w (Purse.modulus D l k) k - Plain.slope K P)) := by
  rw [← together_cost w D l k F M h]
  refine rows_read w D l k F M h (transformed U c (raw F)) t _
    hp ht (fun a => (result U c F a).typed)
    (advance_paid U c F P h t M) ?_ (advance_row U c F P h t M) ?_
  · exact fun a => vector_read fun i =>
      residue_signal U c (raw F) h ((finish U c F P h t).read M) a
        (advance_high U c F P h t M) i
  · intro x z he
    exact recover_full U c F w (Purse.modulus D l k) k (x := x) (y := z) he

theorem finish_cost {Ξ : TestPrice K} (hΞ : Ξ.At v κ)
    (hp : P ∣ Purse.modulus D l k) (ht : ∀ a, t a ≤ h) :
    (∑ a, Ξ.cost (full w D l k (F a) h)) ≤ Ξ.cost (finish U c F P h t) +
      I.mass*b*∑ a, (h-t a)*(capacity w (Purse.modulus D l k) k - Plain.slope K P) := by
  let _ : Profiles := @profiles (@bose Cone.costs)
  rw [← group_cost F hΞ (fun a => full w D l k (F a) h)]
  let bill := I.mass*b*∑ a, (h-t a)*(capacity w (Purse.modulus D l k) k - Plain.slope K P)
  refine hΞ.le (.cost (together w D l k F h))
    ((TestPrice.Aff.cost (finish U c F P h t)).add (.const bill)) fun M => ?_
  rw [← Asymptotic.const_le (u := M.U),map_add,M.const_testPrice,M.const_testPrice,
    together_cost]
  exact finish_read w D l k U c F h t M hp ht

/-- 异顶净价。无正温、标记饱和、包数非空或额外分离条件。 -/
theorem finish_net {Ξ : TestPrice K} (hΞ : Ξ.At v κ)
    (hp : P ∣ Purse.modulus D l k) (ht : ∀ a, t a ≤ h) :
    (∑ a, net w D l k Ξ (F a) h) -
        I.mass*b*∑ a, (h-t a)*(capacity w (Purse.modulus D l k) k - Plain.slope K P) ≤
      Ξ.cost (finish U c F P h t) - ∑ a, Ξ.cost (F a).base := by
  have ha := finish_cost w D l k U c F h t hΞ hp ht
  unfold full at ha
  simp only [net,sum_sub_distrib]
  linarith only [ha]

end Mixer
end Goldbach.Arithmetic.TreePrice.Depth
end
end FileRieszTreeRows

section FileRieszTreeTerminal
/-!
# 接入实际终端的净价

逐包与联合两条下界共用同一个缺口 gap。它只用满商、标记和基底，
不含前缀 P 与截顶 t。对异顶直接求平均，避免在下侧引入一次升顶余量。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Inputs
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch
open TreePrice TreePrice.Depth
open Real (log)
open scoped Classical BigOperators

variable {K B J E : Type} [Field K] [NumberField K]
  [Fintype B] [Fintype J] [DecidableEq J] [Fintype E]
  {n k s j : ℕ} {η C ℓ H h d W z ρ : ℝ}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ}
  (A : Inputs u q J n k C ℓ η W z)

abbrev original (H : ℝ) :=
  packets A.R A.S A.β C ℓ H A.V A.g A.hk A.T A.a

def marked (H : ℝ) (i : J → Row B) :=
  H * Plain.bands (live A.V ∘ A.a i) (windows A.V A.g n A.hk)

variable (w : FinPlace K) (D l r : ℕ)
  [NeZero (D^l)] [NeZero (Purse.modulus D l r)]
  (Ξ : PriceSystem K) (P : ℕ) [NeZero P]

/-- 满商深度 h 的未截顶损失。r 为根商次数，和 Inputs 中的 k 独立。 -/
def gap (H h : ℝ) (i : J → Row B) :=
  A.marked H i + h * capacity w (Purse.modulus D l r) r -
    net w D l r Ξ.C (A.original H i) h / (A.I.mass*A.b)

theorem gap_identity (H h : ℝ) (i : J → Row B) :
    h * (capacity w (Purse.modulus D l r) r - Plain.slope K P) -
      A.gap w D l r Ξ H h i =
      net w D l r Ξ.C (A.original H i) h / (A.I.mass*A.b) -
        fixed H A.V A.g A.hk A.a P h i := by
  unfold gap marked fixed
  ring

theorem single_lower (H : ℝ) {t : ℝ} (hp : P ∣ Purse.modulus D l r) (ht : t ≤ h)
    (i : J → Row B) :
    t * (capacity w (Purse.modulus D l r) r - Plain.slope K P) -
      A.gap w D l r Ξ H h i ≤ A.single Ξ P H h t i := by
  let slope := capacity w (Purse.modulus D l r) r - Plain.slope K P
  let F := A.original H i
  have hs : 0 < A.I.mass*A.b := mul_pos A.I.mass_pos (Nat.cast_pos.mpr A.hb)
  have hu := assay_price w r D l F Ξ.C_transfer hp ht
  calc
    _ = (net w D l r Ξ.C F h - A.I.mass*A.b*((h-t)*slope))/(A.I.mass*A.b) -
        fixed H A.V A.g A.hk A.a P h i := by
          rw [sub_div,mul_div_cancel_left₀ _ hs.ne']
          unfold slope F gap marked fixed
          ring
    _ ≤ _ := sub_le_sub (div_le_div_of_nonneg_right hu hs.le) le_rfl

theorem shortage_le [Nonempty B] (H : ℝ) {t : ℝ}
    (hp : P ∣ Purse.modulus D l r) (ht : t ≤ h) :
    A.shortage Ξ P H h t ≤
      t * (finrank ℚ K * W - capacity w (Purse.modulus D l r) r) +
        𝔼 i, A.gap w D l r Ξ H h i := by
  have hu := expect_le_expect (s := univ) fun i _ =>
    A.single_lower w D l r Ξ P H hp ht i
  rw [expect_sub_distrib,Fintype.expect_const,Plain.slope] at hu
  unfold shortage
  linarith only [hu]

variable (M : Mixer B) (m : J → Bool) (Y : Schedule.Layout M ρ s j (M.notch u q))

set_option maxHeartbeats 1300000 in
/-- 上下侧都以 Inputs.nominal 内的 Batch.finish 记账。 -/
theorem nominal_lower (H : ℝ) (hp : P ∣ Purse.modulus D l r)
    (ht : ∀ i, height (board M u q m Y) d i ≤ h) :
    (d + center (board M u q m Y)) *
      (capacity w (Purse.modulus D l r) r - Plain.slope K P) -
      (𝔼 i, A.gap w D l r Ξ H h i) ≤ A.nominal M m Y Ξ P H h d := by
  let _ : Nonempty B := ⟨M.root⟩
  let F := A.original H
  let t := height (board M u q m Y) d
  let slope := capacity w (Purse.modulus D l r) r - Plain.slope K P
  have hb := finish_cost w D l r M A.c F h t Ξ.C_transfer hp ht
  have hu : (𝔼 i, (h*slope - A.gap w D l r Ξ H h i)) ≤
      A.nominal M m Y Ξ P H h d + (𝔼 i, (h-t i)*slope) := by
    simp_rw [show ∀ i, h*slope - A.gap w D l r Ξ H h i =
      net w D l r Ξ.C (F i) h / (A.I.mass*A.b) -
        fixed H A.V A.g A.hk A.a P h i from A.gap_identity w D l r Ξ P H h]
    exact reverse_average (fun i => Ξ.C.cost (Depth.full w D l r (F i) h))
      (fun i => Ξ.C.cost (F i).base) (fixed H A.V A.g A.hk A.a P h)
      (fun i => (h-t i)*slope) _ (A.I.mass*A.b)
      (mul_pos A.I.mass_pos (Nat.cast_pos.mpr A.hb)) hb
  rw [expect_sub_distrib,Fintype.expect_const,← expect_mul,expect_sub_distrib,
    Fintype.expect_const] at hu
  dsimp only [t,slope] at hu
  rw [mean_height] at hu
  linarith only [hu]

theorem value_lower (hH : 0 ≤ H) (hρ : 0 < ρ)
    (hp : P ∣ Purse.modulus D l r) (ht : d + Fintype.card J*Y.U ≤ h) :
    (d + center (board M u q m Y)) *
      (capacity w (Purse.modulus D l r) r - Plain.slope K P) -
      (𝔼 i, A.gap w D l r Ξ H h i) - margin J E n H A.step ≤
        A.value M m Y Ξ P H h d :=
  A.below M m Y Ξ P hH h d
    (A.nominal_lower w D l r Ξ P M m Y H hp fun i =>
      (height_limits M u q m Y hρ d i).2.trans ht)

end Goldbach.Arithmetic.Terminal.Inputs
end
end FileRieszTreeTerminal

section FileRieszTreeShortage
/-!
# 从真实启动数据和逐页变化控制终端缺额

空历史直接用三梯度的启动界，无需任何新增周期。一般历史以相同叶、
同一组门和同一张末页组装。补齐前缀改变整值斜率，不改变满商损失。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Inputs
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width
open TreePrice TreePrice.Depth Launch
open scoped Classical BigOperators

variable {K B J E : Type} [Field K] [NumberField K] [Fintype B] [Fintype J]
  [DecidableEq J] [Fintype E] {k r D l : ℕ} {η C ℓ W z H h : ℝ}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ}
  (A : Inputs u q J (r+1) k C ℓ η W z)
  {w : FinPlace K} [NeZero (D^l)] [NeZero (Purse.modulus D l r)]
  (Ξ : PriceSystem K)

def dataPage (i : J → Row B) : Page K (r+1) where
  I := J × E
  bands := A.V
  windows := windows A.V A.g (r+1) A.hk
  live := A.activeAt i

theorem reassemble (i : J → Row B) :
    A.original H i = packet (A.R i) (A.S i) A.β C ℓ H
      (A.dataPage i).bands (A.dataPage i).windows (A.T i) (A.dataPage i).live := rfl

section Empty
variable {A} (A₀ : Inputs u q (Fin 0) (r+1) k C ℓ η W z)
  {G : Shape w D A₀.b} {L : Low K D} {δ : 𝓞 K} {a t₀ : ℝ}

theorem empty_marked (H : ℝ) (i : Fin 0 → Row B) : A₀.marked H i = 0 := by
  simp [marked,Plain.bands,Plain.weight]

theorem empty_gap (st : Start G L A₀.β δ l r C ℓ η H a h t₀)
    (i : Fin 0 → Row B) (hR : A₀.R i = leaf G A₀.β l) (hS : A₀.S i = stages G δ) :
    A₀.gap w D l r Ξ H h i ≤ deficiency (leaf G A₀.β l) C ℓ η H a h t₀ (r+1) := by
  have hu : floorPrice G A₀.β l r A₀.I C ℓ η H a h t₀ ≤
      net w D l r Ξ.C (A₀.original H i) h := by
    rw [A₀.reassemble,hR,hS]
    exact opening st Ξ (A₀.T i) (A₀.dataPage i)
  have hs := mul_pos A₀.I.mass_pos (Nat.cast_pos.mpr A₀.hb : (0:ℝ) < A₀.b)
  rw [gap,A₀.empty_marked,zero_add,sub_le_comm,le_div_iff₀ hs,mul_comm]
  exact hu

variable [Nonempty B]

theorem empty_shortage (st : Start G L A₀.β δ l r C ℓ η H a h t₀)
    (hR : ∀ i, A₀.R i = leaf G A₀.β l) (hS : ∀ i, A₀.S i = stages G δ)
    {P : ℕ} [NeZero P] (hp : P ∣ Purse.modulus D l r) {t : ℝ} (ht : t ≤ h) :
    A₀.shortage Ξ P H h t ≤
      t * (finrank ℚ K * W - capacity w (Purse.modulus D l r) r) +
        deficiency (leaf G A₀.β l) C ℓ η H a h t₀ (r+1) := by
  exact (A₀.shortage_le w D l r Ξ P H hp ht).trans
    (add_le_add le_rfl (expect_le univ_nonempty fun i _ =>
      A₀.empty_gap Ξ st i (hR i) (hS i)))

open Moving

/-- 空史的双平均。在对齐 W 时，所有网格点只支付一次初始梯度损失。 -/
theorem empty_table (st : Start G L A₀.β δ l r C ℓ η H a h t₀)
    (hR : ∀ i, A₀.R i = leaf G A₀.β l) (hS : ∀ i, A₀.S i = stages G δ)
    (hW : W = 2^(r+1) * (leaf G A₀.β l).width)
    (P : ℕ → ℕ) [∀ j, NeZero (P j)] (d : ℕ → ℝ) {N : ℕ} (hN : 0 < N)
    (hp : ∀ j < N, P j ∣ Purse.modulus D l r) (ht : ∀ i < N, d i ≤ h) :
    table N (fun i j => A₀.shortage Ξ (P j) H h (d i)) ≤
      deficiency (leaf G A₀.β l) C ℓ η H a h t₀ (r+1) := by
  have he : finrank ℚ K * W = capacity w (Purse.modulus D l r) r := by
    rw [capacity,Purse.amount G A₀.β l r st.rows,mul_assoc]
    exact congrArg (fun x : ℝ => (finrank ℚ K:ℝ) * x) hW
  refine le_trans (Moving.mono N (w := fun _ _ =>
    deficiency (leaf G A₀.β l) C ℓ η H a h t₀ (r+1)) ?_) (Moving.constant N hN _).le
  intro i hi j hj
  simpa only [he,sub_self,mul_zero,zero_add] using
    A₀.empty_shortage Ξ st hR hS (hp j hj) (ht i hi)

/-- 接 GBBack 的空历史入口，无需另给 shortage 假设。 -/
theorem start_earned (st : Start G L A₀.β δ l r C ℓ η H a h t₀)
    (hR : ∀ i, A₀.R i = leaf G A₀.β l) (hS : ∀ i, A₀.S i = stages G δ)
    (hW : W = 2^(r+1) * (leaf G A₀.β l).width)
    (P : ℕ → ℕ) [∀ j, NeZero (P j)] (d : ℕ → ℝ) {N : ℕ} (hN : 0 < N)
    (hp : ∀ j < N, P j ∣ Purse.modulus D l r) (ht : ∀ i < N, d i ≤ h)
    {ρ : ℝ} {s j : ℕ} (M : Mixer B) (m : Fin 0 → Bool)
    (Y : Schedule.Layout M ρ s j (M.notch u q)) (hρ : 0 < ρ)
    (hP : ∀ j < N, Real.log (P j) ≤ W) (hz : 0 ≤ z) :
    table N (fun i j => d i * prices K W P j) ≤
      table N (fun i j => A₀.nominal M m Y Ξ (P j) H h (d i)) +
        deficiency (leaf G A₀.β l) C ℓ η H a h t₀ (r+1) :=
  A₀.start_from_shortage M m Y Ξ P d hρ ht hP hz
    (A₀.empty_table Ξ st hR hS hW P d hN hp ht)

end Empty

section Radii
open Real (exp log)

private theorem margin_difference (R : Leaf K A.b) (p : ℕ) [NeZero p] (x y : ℝ) (m : ℕ) :
    exp (marginAt R A.β p x m) - exp (marginAt R A.β p y m) = exp x - exp y := by
  induction m with
  | zero => rfl
  | succ m ih => rw [margin_step,margin_step,add_sub_add_right_eq_sub,ih]

/-- 共同上界 C 只需一次性储备。反求各列的初始裕量，使末轮半径精确相同。 -/
theorem fit_radius {G : Shape w D A.b} {L : Low K D} {δ : 𝓞 K} {a t₀ c : ℝ}
    (st : Start G L A.β δ l r c ℓ η H a h t₀)
    (hc : exp c + 2*debit (leaf G A.β l) A.β ≤ exp C)
    (p : ℕ) [NeZero p] (hp : 2 ≤ p) (m : ℕ) :
    ∃ x, Start G L A.β δ l r x ℓ η H a h t₀ ∧ marginAt (leaf G A.β l) A.β p x m = C := by
  let R := leaf G A.β l
  let z := exp C - exp (marginAt R A.β p c m) + exp c
  have h₀ : exp (marginAt R A.β p c m) ≤ exp C :=
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) debit_nn)).trans
      ((margin_reserve R A.β p c A.hb hp m).trans hc)
  have hz : exp c ≤ z := le_add_of_nonneg_left (sub_nonneg.mpr h₀)
  have he := Real.exp_log ((Real.exp_pos _).trans_le hz)
  have hx := Real.exp_le_exp.mp (hz.trans_eq he.symm)
  obtain ⟨R₀,C₀,e,hL,hG⟩ := st.limits
  refine ⟨log z,⟨st.digits,st.unit,st.rows,st.rounds,⟨R₀,C₀,e,hL.raise hx,hG⟩,
    st.length.trans (Real.exp_le_exp.mpr hx),st.margin,st.weight,st.large,st.temp,
    st.room,st.angle,st.narrow,st.center,st.cap,st.drift⟩,?_⟩
  have hv := margin_difference A R p (log z) c m
  rw [he] at hv
  apply Real.exp_injective
  change exp (marginAt R A.β p (log z) m) = exp C
  unfold z at hv ⊢
  linarith only [hv]

end Radii

section Active
variable [IsGalois ℚ K]

/-- 末页对齐只检查原始数据，不检查价格。允许各列经历不同轮数。 -/
structure Growth (w : FinPlace K) (D l : ℕ) [NeZero (D^l)] (H h : ℝ) (i : J → Row B) where
  G : Shape w D A.b
  L : Low K D
  δ : 𝓞 K
  c : ℝ
  a : ℝ
  t₀ : ℝ
  st : Start G L A.β δ l r c ℓ η H a h t₀
  v : FinPlace K
  hp : (v.resPrime.val : Res w) ≠ 0
  hd : v.resPrime.val.Coprime D
  R₀ : ℝ
  e : ℝ
  C₀ : ℝ
  shape : G.Bounds R₀ e C₀
  reserve : 3 * ModO.repConstant A.β ≤ R₀
  m : ℕ
  pages : ℕ → Page K (r+1)
  κ : ℕ → ℝ
  ε : ℕ → ℝ
  steps : ∀ j < m, (schedule G A.β δ l v (A.T i) c ℓ H pages κ ε).changes j
  terminal : pages m = A.dataPage i
  leaves : raised (leaf G A.β l) A.β v.resPrime.val m = A.R i
  gates : stages G δ = A.S i
  radius : marginAt (leaf G A.β l) A.β v.resPrime.val c m = C

namespace Growth
variable {A} {i : J → Row B} (X : A.Growth w D l H h i)

abbrev history := schedule X.G A.β X.δ l X.v (A.T i) X.c ℓ H X.pages X.κ X.ε

theorem same : X.history.stage X.m = A.original H i := by
  rw [A.reassemble]
  change packet (raised (leaf X.G A.β l) A.β X.v.resPrime.val X.m) (stages X.G X.δ) A.β
    (marginAt (leaf X.G A.β l) A.β X.v.resPrime.val X.c X.m) ℓ H
    (X.pages X.m).bands (X.pages X.m).windows (A.T i) (X.pages X.m).live = _
  rw [X.terminal,X.leaves,X.gates,X.radius]

/-- 显式损失，依次为标记名义费减新字母收益、启动损失与逐页支出。 -/
def loss :=
  A.marked H i - X.m * X.history.reward / (A.I.mass*A.b) +
    deficiency (leaf X.G A.β l) X.c ℓ η H X.a h X.t₀ (r+1) +
      (∑ j ∈ range X.m, X.history.bill X.e j) / (A.I.mass*A.b)

set_option maxHeartbeats 1400000 in
theorem gap_le : A.gap w D l r Ξ H h i ≤ X.loss := by
  have hu : floorPrice X.G A.β l r A.I X.c ℓ η H X.a h X.t₀ +
      X.m * X.history.reward - (∑ j ∈ range X.m, X.history.bill X.e j) ≤
      net w D l r Ξ.C (X.history.stage X.m) h :=
    actual_billed X.st Ξ X.v (A.T i) X.pages X.κ X.ε X.hp X.hd X.shape X.reserve X.m X.steps
  rw [X.same,floorPrice] at hu
  have hs := mul_pos A.I.mass_pos (Nat.cast_pos.mpr A.hb : (0:ℝ) < A.b)
  have hv := div_le_div_of_nonneg_right hu hs.le
  rw [sub_div,add_div,mul_div_cancel_left₀ _ hs.ne'] at hv
  unfold gap capacity loss
  linarith only [hv]

end Growth

theorem grown_shortage [Nonempty B] (X : ∀ i, A.Growth w D l H h i)
    {P : ℕ} [NeZero P] (hp : P ∣ Purse.modulus D l r) {t : ℝ} (ht : t ≤ h) :
    A.shortage Ξ P H h t ≤ t * (finrank ℚ K * W - capacity w (Purse.modulus D l r) r) +
      𝔼 i, (X i).loss :=
  (A.shortage_le w D l r Ξ P H hp ht).trans
    (add_le_add le_rfl (expect_le_expect fun i _ => (X i).gap_le Ξ))

/-- 固定末页后同时适用于全部允许的前缀和整值顶。
    宽度错位只按实际 t 计费，无须以 h 代替 t。 -/
theorem uniform_shortage [Nonempty B] (X : ∀ i, A.Growth w D l H h i)
    {P : ℕ} [NeZero P] (hp : P ∣ Purse.modulus D l r) {t T y : ℝ}
    (ht : t ≤ h) (h₀ : 0 ≤ t) (hT : t ≤ T)
    (hy : T * max (finrank ℚ K * W - capacity w (Purse.modulus D l r) r) 0 +
      (𝔼 i, (X i).loss) ≤ y) : A.shortage Ξ P H h t ≤ y := by
  refine (A.grown_shortage Ξ X hp ht).trans (le_trans (add_le_add ?_ le_rfl) hy)
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) h₀).trans
    (mul_le_mul_of_nonneg_right hT (le_max_right _ _))

end Active
end Goldbach.Arithmetic.Terminal.Inputs
end
end FileRieszTreeShortage

section FileRieszTreeEntry
/-!
# 深前缀的空历史下界

在终端 Inputs 原有的叶和门上启动。各个网格点都只损失 1，
因而也满足 GBBack 和 GBDeep 使用的双平均入口。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width
open TreePrice TreePrice.Depth TreePrice.Zoom Launch Scale Moving
open scoped Classical BigOperators

variable {K B E : Type} [Field K] [NumberField K] [Fintype B] [Fintype E]
  {M : Mixer B} {k r n D l b : ℕ} {η C c ℓ W z h x : ℝ}
  {w : FinPlace K} {β : Basis (K →+* ℂ) ℤ (𝓞 K)} {δ : 𝓞 K}
  {G : Shape w D b} {L : Low K D}

/-- 副帅的 b=b₀·2^(ν²)、r=2^ν。只需把起始 ν 取到 810。 -/
theorem long_shape (ν b₀ : ℕ) (hν : 810 ≤ ν) (hb : 0 < b₀) :
    ((2^ν : ℕ):ℝ)^810 ≤ ((b₀*2^(ν^2) : ℕ):ℝ) := by
  push_cast
  rw [← pow_mul,sq ν]
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.mul_le_mul_left ν hν)).trans
    (le_mul_of_one_le_left (by positivity) (by exact_mod_cast (show 1 ≤ b₀ from hb)))

/-- 逐前缀整除仅需一次检查最大指数。 -/
theorem prefix_dvd {m a N : ℕ} (hm : m ∣ D) (hl : 1+N*a ≤ 2^(r+1)*l)
    (j : ℕ) (hj : j ≤ N) : m^(1+j*a) ∣ Purse.modulus D l r :=
  pow_dvd_pow_of_dvd_of_le hm ((Nat.add_le_add (le_refl 1) (Nat.mul_le_mul_right a hj)).trans hl)

namespace Scale.Deep
variable (F : Deep M K E n (r+1) k x C ℓ η W z h)
include F

theorem margin_small : ℓ ≤ (n:ℝ)^101 := by
  have he : 1 ≤ (finrank ℚ K:ℝ) := by
    exact_mod_cast (show 1 ≤ finrank ℚ K from Module.finrank_pos)
  have hx : ℓ ≤ (2:ℝ)^(r+1)*(11*C+3*ℓ) + M.excess + Real.log 7 := by
    have hs := le_mul_of_one_le_left
      (show 0 ≤ 11*C+3*ℓ by linarith only [F.c0,F.l0])
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := r+1))
    linarith only [hs,F.c0,F.l0,M.extra_nonneg,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 7)]
  have hl : ℓ ≤ Terminal.cap M C ℓ (finrank ℚ K) (r+1) :=
    hx.trans (le_mul_of_one_le_left (F.l0.trans hx) he)
  exact ((hl.trans F.cap).trans F.time.le).trans (le_self_pow₀ F.time.oneR (by decide))

theorem base_space : 18*h ≤ (n:ℝ)^300 :=
  (mul_le_mul_of_nonneg_left F.bound (by norm_num : (0:ℝ) ≤ 18)).trans
    (Scale.grow F.time.oneR (by decide : 250 < 300) 18 (by linarith only [F.time.rank]))

variable [NeZero (D^l)]
theorem seed_start (S : Seed G L β δ l c)
    (hb : (n:ℝ)^810 ≤ b) (hw : (leaf G β l).width ≤ (n:ℝ)^101)
    (hη : η = ((b:ℝ)^4)⁻¹) (hh : 0 < h) :
    Start G L β δ l r c ℓ η ((n:ℝ)^300) (bump n) (h/b^2) (top n b h) :=
  Zoom.launch S F.time.rank hb F.deg F.mult hw F.l0 hη hh F.base_space

theorem initial_cost (R : Leaf K b) (hb : (n:ℝ)^810 ≤ b)
    (hw : R.width ≤ (n:ℝ)^101) (hc : 0 ≤ c) (hc' : c ≤ C)
    (hl : ℓ = 64*Real.log b) (hη : η = ((b:ℝ)^4)⁻¹) (hh : 0 ≤ h) :
    (b:ℝ)^2 * deficiency R c ℓ η ((n:ℝ)^300) (bump n) (h/b^2) (top n b h) (r+1) ≤ 1 :=
  Zoom.small R F.time.rank hb F.mult F.deg hw hc
    ((hc'.trans F.width).trans (le_self_pow₀ F.time.oneR (by decide))) hl F.margin_small
    hη hh F.bound (by positivity) le_rfl
end Scale.Deep

theorem unit_floor [NeZero (D^l)] [NeZero (Purse.modulus D l r)] {I : Sector}
    {a t H : ℝ} (hb : 0 < b)
    (hd : (b:ℝ)^2 * deficiency (leaf G β l) c ℓ η H a (h/b^2) t (r+1) ≤ 1) :
    I.mass*b*(h * capacity w (Purse.modulus D l r) r - 1) ≤
      (b:ℝ)^2 * floorPrice G β l r I c ℓ η H a (h/b^2) t := by
  have hp : 0 < (b:ℝ) := Nat.cast_pos.mpr hb
  unfold capacity floorPrice
  refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl hd)
    (mul_pos I.mass_pos hp).le) ?_
  apply le_of_eq
  field_simp
  <;> ring

namespace Inputs
variable {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ}
  (A : Inputs u q (Fin 0) (r+1) k C ℓ η W z)
  {G : Shape w D A.b} [NeZero (D^l)] [NeZero (Purse.modulus D l r)]
  (Ξ : PriceSystem K) (F : Deep M K E n (r+1) k x C ℓ η W z h)
  (S : Seed G L A.β δ l C)
  (hb : (n:ℝ)^810 ≤ A.b) (hl : ℓ = 64*Real.log A.b)
  (hη : η = ((A.b:ℝ)^4)⁻¹) (hh : 0 < h)
  (hW : W = 2^(r+1) * (leaf G A.β l).width)
  (hR : ∀ i, A.R i = leaf G A.β l) (hS : ∀ i, A.S i = stages G δ)

include F S hb hl hη hh hW hR hS
set_option maxHeartbeats 1500000 in
theorem first_gap (i : Fin 0 → Row B) :
    A.gap w D l r Ξ ((n:ℝ)^300) h i ≤ 1 := by
  have hw : (leaf G A.β l).width ≤ (n:ℝ)^101 :=
    ((le_mul_of_one_le_left (RangeBound.width_nn _)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans_eq hW.symm).trans F.hi
  have st := F.seed_start S hb hw hη hh
  have hd := F.initial_cost (leaf G A.β l) hb hw F.c0 le_rfl hl hη hh.le
  have hs := mul_pos A.I.mass_pos (Nat.cast_pos.mpr A.hb : (0:ℝ) < A.b)
  have hz : 1 ≤ (A.b:ℝ)^2 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ A.b from A.hb) : 1 ≤ (A.b:ℝ))
  rw [gap,A.empty_marked,zero_add,sub_le_comm,le_div_iff₀ hs,mul_comm]
  rw [A.reassemble,hR i,hS i]
  exact (unit_floor A.hb hd).trans (opening_zoom st hz Ξ (A.T i) (A.dataPage i))

variable [Nonempty B]

theorem first_shortage {P : ℕ} [NeZero P] (hp : P ∣ Purse.modulus D l r)
    {t : ℝ} (ht : t ≤ h) : A.shortage Ξ P ((n:ℝ)^300) h t ≤ 1 := by
  have he : finrank ℚ K * W = capacity w (Purse.modulus D l r) r := by
    rw [capacity,Purse.amount G A.β l r A.hb,mul_assoc]
    exact congrArg (fun x : ℝ => (finrank ℚ K:ℝ) * x) hW
  refine (A.shortage_le w D l r Ξ P _ hp ht).trans ?_
  rw [he,sub_self,mul_zero,zero_add]
  exact expect_le univ_nonempty fun i _ => A.first_gap Ξ F S hb hl hη hh hW hR hS i

theorem first_table (P : ℕ → ℕ) [∀ j, NeZero (P j)] (d : ℕ → ℝ) {N : ℕ}
    (hN : 0 < N) (hp : ∀ j < N, P j ∣ Purse.modulus D l r) (ht : ∀ i < N, d i ≤ h) :
    table N (fun i j => A.shortage Ξ (P j) ((n:ℝ)^300) h (d i)) ≤ 1 := by
  refine le_trans (Moving.mono N (w := fun _ _ => (1:ℝ)) ?_) (Moving.constant N hN _).le
  exact fun i hi j hj => A.first_shortage Ξ F S hb hl hη hh hW hR hS (hp j hj) (ht i hi)

theorem first_nominal (P : ℕ → ℕ) [∀ j, NeZero (P j)] (d : ℕ → ℝ)
    (hp : ∀ j < n^6, P j ∣ Purse.modulus D l r) (ht : ∀ i < n^6, d i ≤ h)
    {ρ : ℝ} {s j : ℕ} (m : Fin 0 → Bool)
    (Y : Schedule.Layout M ρ s j (M.notch u q)) (hρ : 0 < ρ)
    (hP : ∀ j < n^6, Real.log (P j) ≤ W) :
    table (n^6) (fun i j => d i * prices K W P j) ≤
      table (n^6) (fun i j => A.nominal M m Y Ξ (P j) ((n:ℝ)^300) h (d i)) + 1 :=
  A.start_from_shortage M m Y Ξ P d hρ ht hP F.z0
    (A.first_table Ξ F S hb hl hη hh hW hR hS P d (pow_pos F.time.pos _) hp ht)

end Inputs
end Goldbach.Arithmetic.Terminal
end
end FileRieszTreeEntry
