import Conjectures.Goldbach.AlreadZetaCompositumC4.Block002
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Conjectures.Erdos.Oai14Beal.JetsPart02
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.RingTheory.Frobenius
import Conjectures.Erdos.Oai14Beal.JetsPart03
import Conjectures.Erdos.Oai14Beal.ConePart03
import Conjectures.Erdos.Oai14Beal.BosePart03
import Conjectures.Erdos.Oai14Beal.ProfilePart04
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PrimesSelect
import Conjectures.Goldbach.AlpogeExtendedRiemannHypothesis
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithThesis3
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.AbsMax

section FileGBGraph
/-!
# 互斥的标记行共用一个标量

坐标为 x_i 及 y，测试 x_i−c y 和 y。
一个槽只需一个活动行，高延迟与低延迟可以来自不同输入。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Jets

open ProbeCalculus Cone Filter NumberField Finset
open ProbeCalculus.BProbe Goldbach.Arithmetic

namespace Graph

variable {B F D A : Type} [AddCommGroup F]

def adjust (c : ℕ) (x : Option B → F) : Option B → F
  | none => x none
  | some i => x (some i) - c • x none

def basis (B F : Type) [AddCommGroup F] (c : ℕ) :
    (Option B → F) ≃+ (Option B → F) where
  toFun := adjust c
  invFun x := fun
    | none => x none
    | some i => x (some i) + c • x none
  left_inv x := by funext i; cases i <;> simp [adjust]
  right_inv x := by funext i; cases i <;> simp [adjust]
  map_add' x y := by funext i; cases i <;> simp [adjust]; abel

theorem corrected (i : B) (c : ℕ) :
    projection (some i) - c • valueAt (basis B F c) none = valueAt (basis B F c) (some i) := by
  apply AddMonoidHom.ext
  intro x
  rfl

def extend (q : B → D → A → ℕ) : Option B → D → A → ℕ
  | none => fun _ _ => 0
  | some i => q i

def heights (U t : ℝ) : Option B → ℝ
  | none => t
  | some _ => U

def single (w : D × A → B) : Unit → D × A → RowMap (Option B) F :=
  fun _ i => projection (some (w i))

theorem earlier (w : D × A → B) (c : ℕ) (U t u : ℝ) (hu : u ≤ U) :
    LowerRows (single w) (fun _ => u) (basis B F c) (heights U t) (fun _ => none) c := by
  intro j i S hh
  change projection (some (w i)) - c • valueAt (basis B F c) none ∈ S
  rw [corrected]
  exact hh (some (w i)) hu

variable [Fintype B]

def profile (q : B → D → A → ℕ) (d : D) (a : A) : ℕ := ∑ i, q i d a

theorem match_orders (q : B → D → A → ℕ) :
    Matched (extend q) (fun _ : Unit => profile q) := by
  intro d a
  simp [Fintype.sum_option,extend,profile]

theorem spans {q : B → D → A → ℕ} {w : D × A → B}
    (h : ∀ d a i, 0 < q i d a → i = w (d,a)) :
    Spans (extend q) (fun _ : Unit => profile q) (single w (F := F)) := by
  intro d a l hl S hs
  cases l with
  | none => exact (lt_irrefl 0 hl).elim
  | some i =>
    have hi : 0 < q i d a := hl
    have ho : q i d a ≤ profile q d a :=
      single_le_sum (f := fun j => q j d a) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have ht := hs () ho
    change projection (some (w (d,a))) ∈ S at ht
    rw [h d a i hi]
    exact ht

theorem bound {q : B → D → A → ℕ} {w : D × A → B} {r : ℕ}
    (h : ∀ d a i, 0 < q i d a → i = w (d,a))
    (h₁ : ∀ i d a, q i d a ≤ r) (d : D) (a : A) : profile q d a ≤ r := by
  classical
  rw [profile,sum_eq_single_of_mem (w (d,a)) (mem_univ _)]
  · exact h₁ _ _ _
  · intro i _ ne
    exact Nat.eq_zero_of_not_pos (mt (h d a i) ne)

omit [Fintype B] in
theorem all_cases {q : B → D → A → ℕ} (R : D → A → ℕ → Prop)
    (h0 : ∀ d a, R d a 0) (h : ∀ i d a, R d a (q i d a)) :
    ∀ i d a, R d a (extend q i d a)
  | none => h0
  | some i => h i

end Graph

namespace Table
variable {ι : Type} {v : Ultrafilter ι} {L : Series v} {p : Nat.Primes}
variable {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
variable {B D A : Type} [Fintype B] [Fintype D] [Fintype A] [LinearOrder A]
variable (G : Table p K D A) (T : Frame L P b) (I : Sector)
variable {n : ℕ} [NeZero n] (hd : p.val ^ b.n ∣ n)
variable {q : B → D → A → ℕ} {r m k j c : ℕ} {t U H : ℝ}

theorem cross_extend (P : Prism p K) (q : B → D → A → ℕ) :
    ∑ i, G.cross P (Graph.extend q i) = ∑ i, G.cross P (q i) := by
  rw [Fintype.sum_option]
  have h0 : G.cross P (Graph.extend q none) = 0 := by simp [Graph.extend,cross,pair]
  rw [h0,zero_add]
  rfl

theorem cost_disjoint
    (divs : p.val^m * p.val^k ∣ n)
    (hl : G.legal b) (hr : 1 ≤ r) (h2 : 2*r ≤ b.n)
    (hQ : ∀ i d a, q i d a ≤ r)
    (w : D × A → B) (hs : ∀ d a i, 0 < q i d a → i = w (d,a))
    (hH : G.fits b H) (hu : G.fits b U) (ht : 0 ≤ t) (htu : t ≤ U) (hU : U ≤ H)
    (hc : 0 < c)
    (hv : ∀ d, ((r+r-1:ℕ):ℝ) * P.contacts univ (G.pos d) +
        ((r+j-1:ℕ):ℝ) * ∑ a, P.w (G.pos d a) c ≤ (G.band d).lo*(U-t))
    (hrise : ∀ d a, ((r+m-1:ℕ):ℝ)*threshold p (G.pos d a).1 ≤
         (G.band d).lo*(H-U))
    (ν : D → A → ℕ)
    (hfall : ∀ d a, (G.band d).hi*U ≤ (ν d a:ℝ)*threshold p (G.pos d a).1)
    (hk : ∀ d a, r+ν d a-1 ≤ k) :
    G.gain P (Graph.profile q) t (c^j) - ∑ i, G.cross P (q i) ≤
      (Capacity.Pull.common (tupleCut K (Option B) ((dvd_mul_right _ _).trans divs) H)
        (tuple (fun i => G.bundle T I hd (Graph.extend q i) H))
        (flag (Graph.basis B _ (c^j)) (Graph.heights U t))
        (tupleCut K (Option B) divs U)).cap -
      (tupleCut K (Option B) ((dvd_mul_right _ _).trans divs) H :
        BProbe L I (fun _ => Option B → ModO K n)).cap := by
  have hq := Graph.all_cases (q := q) (fun _ _ q => q ≤ r) (fun _ _ => Nat.zero_le _) hQ
  have hh₀ : ∀ i : Option B, 0 ≤ Graph.heights U t i
    | none => ht
    | some _ => hu.1
  have hh₁ : ∀ i : Option B, Graph.heights U t i ≤ U
    | none => htu
    | some _ => le_rfl
  have hw (d) : ((r+r-1:ℕ):ℝ) * P.contacts univ (G.pos d) ≤ (G.band d).lo*U := by
    apply le_trans _ ((hv d).trans (mul_le_mul_of_nonneg_left (sub_le_self _ ht) (G.band d).pos.le))
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun a _ => P.w_nonneg (G.pos d a) (c : P.R)))
  have hbig i d a : ((Graph.extend q i d a+m-1:ℕ):ℝ)*threshold p (G.pos d a).1 ≤
      (G.band d).lo*(H-U) := by
    have he := hq i d a
    refine le_trans ?_ (hrise d a)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (threshold_pos ..).le
  have hsmall i d a : Graph.extend q i d a+ν d a-1 ≤ k := by
    have h := hq i d a
    have := hk d a
    omega
  have hcore := G.local_bound T I hd (q := Graph.extend q)
    (f := fun _ : Unit => Graph.profile q) (u := fun _ => U) (t := U)
    (h := Graph.heights U t) (x := Graph.single w) (j := j) (c := c) divs hl hr h2 hq (fun _ => Graph.bound hs hQ)
    hH hu hu.1 hU hh₀ hh₁ (Graph.basis B _ (c^j)) (fun _ : Unit => none)
    (fun _ => htu) (fun _ => le_rfl) hc (Graph.match_orders q)
    (Graph.spans hs) (Graph.earlier w (c^j) U t U le_rfl)
    hw (fun _ => hv) hbig ν hfall hsmall
  rw [G.cross_extend,Fintype.sum_unique] at hcore
  exact hcore

end Table
end OAI.NumberTheory.Beal.Jets
end
end FileGBGraph

section FileGBDepth
/-!
# 同时选定接触、前缀和清零的高度

固定频带、标记和底数后，一个常数适用于所有重复次数和前缀深度。
末端额外需要的素数次幂只依赖中段高度和最高阶数。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Table
open ProbeCalculus Cone Filter NumberField Finset

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {D A : Type} [Fintype A] [LinearOrder A]
variable (G : Table p K D A) (P : Prism p K) (c : ℕ)

structure Rate (R : ℝ) : Prop where
  pos : 0 < R
  contacts : ∀ d, 2 * P.contacts univ (G.pos d) + ∑ a, P.w (G.pos d a) c ≤
    (G.band d).lo * R
  up : ∀ d a, threshold p (G.pos d a).1 ≤ (G.band d).lo * R
  down : ∀ d a, (G.band d).hi ≤ R * threshold p (G.pos d a).1

theorem exists_rate [Finite D] : ∃ R, G.Rate P c R := by
  let f (d : D) :=
    (2 * P.contacts univ (G.pos d) + ∑ a, P.w (G.pos d a) c) / (G.band d).lo
  let g (x : D × A) := threshold p (G.pos x.1 x.2).1 / (G.band x.1).lo
  let h (x : D × A) := (G.band x.1).hi / threshold p (G.pos x.1 x.2).1
  obtain ⟨a, ha⟩ := (Set.finite_range f).bddAbove
  obtain ⟨b, hb⟩ := (Set.finite_range g).bddAbove
  obtain ⟨u, hu⟩ := (Set.finite_range h).bddAbove
  let R := max (max 1 a) (max b u)
  have h₁ : max 1 a ≤ R := le_max_left ..
  have h₂ : max b u ≤ R := le_max_right ..
  refine ⟨R, lt_of_lt_of_le one_pos ((le_max_left ..).trans h₁), ?_, ?_, ?_⟩
  · intro d
    rw [mul_comm (G.band d).lo R, ← div_le_iff₀ (G.band d).pos]
    exact (ha ⟨d,rfl⟩).trans ((le_max_right ..).trans h₁)
  · intro d i
    rw [mul_comm (G.band d).lo R, ← div_le_iff₀ (G.band d).pos]
    exact (hb ⟨(d,i),rfl⟩).trans ((le_max_left ..).trans h₂)
  · intro d i
    rw [← div_le_iff₀ (threshold_pos ..)]
    exact (hu ⟨(d,i),rfl⟩).trans ((le_max_right ..).trans h₂)

variable {G P c} {R U H t : ℝ} {r j m : ℕ}

theorem Rate.contact_bound (hr : G.Rate P c R)
    (hu : ((r:ℝ)+j)*R ≤ U-t) (d : D) :
    ((r+r-1:ℕ):ℝ) * P.contacts univ (G.pos d) +
        ((r+j-1:ℕ):ℝ) * ∑ a, P.w (G.pos d a) c ≤ (G.band d).lo*(U-t) := by
  have h₁ : ((r+r-1:ℕ):ℝ) ≤ ((r:ℝ)+j)*2 := by
    exact_mod_cast (show r+r-1 ≤ (r+j)*2 by omega)
  have h₂ : ((r+j-1:ℕ):ℝ) ≤ (r:ℝ)+j := by
    exact_mod_cast (show r+j-1 ≤ r+j by omega)
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_right h₁ (P.contacts_nonneg _ _))
    (mul_le_mul_of_nonneg_right h₂ (Finset.sum_nonneg fun a _ => P.w_nonneg (G.pos d a) (c:P.R)))) ?_
  rw [mul_assoc, ← mul_add]
  refine le_trans (mul_le_mul_of_nonneg_left (hr.contacts d) (by positivity : 0 ≤ (r:ℝ)+j)) ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hu (G.band d).pos.le

theorem Rate.rise_bound (hr : G.Rate P c R)
    (hh : ((r:ℝ)+m)*R ≤ H-U) (d : D) (a : A) :
    ((r+m-1:ℕ):ℝ)*threshold p (G.pos d a).1 ≤ (G.band d).lo*(H-U) := by
  have h₁ : ((r+m-1:ℕ):ℝ) ≤ (r:ℝ)+m := by
    exact_mod_cast (show r+m-1 ≤ r+m by omega)
  refine le_trans (mul_le_mul h₁ (hr.up d a) (threshold_pos ..).le (by positivity)) ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hh (G.band d).pos.le

theorem Rate.fall_bound (hr : G.Rate P c R) (hu : 0 ≤ U) (d : D) (a : A) :
    (G.band d).hi * U ≤ (⌈R*U⌉₊:ℝ) * threshold p (G.pos d a).1 := by
  refine le_trans (mul_le_mul_of_nonneg_right (hr.down d a) hu) ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (threshold_pos ..).le

omit [LinearOrder A] in
theorem ready [Finite D] (G : Table p K D A) (r : ℕ) (hh : 0 ≤ H) :
    ∀ᶠ b in ample p, G.fits b H ∧ G.legal b ∧ 2*r ≤ b.n := by
  have hf : ∀ᶠ b in ample p, ∀ d, (G.band d).hi * H ≤ b.energy :=
    eventually_all.mpr fun d => ample_energy p _
  have hl : ∀ᶠ b in ample p, ∀ d a, (G.pos d a).1 ≤ b.shifts :=
    eventually_all.mpr fun d => eventually_all.mpr fun a => ample_shifts p _
  filter_upwards [hf, hl, ample_ge p 0 0 (2*r)] with b h h' h''
  exact ⟨⟨hh,h⟩,h',h''.2.2⟩

end OAI.NumberTheory.Beal.Jets.Table
end
end FileGBDepth

section FileGBPrefix
/-!
# 多个底素数的前缀

乘 m 清掉的、读到高度 H 的全部信息恰由模 m 的读数给出。
两个前缀的交只保留公因数。扩大其他素数的已有前缀不减小本步的容量差。
-/

noncomputable section
namespace OAI.NumberTheory.Beal
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe Goldbach.Arithmetic

variable {ι : Type} {v : Ultrafilter ι} {L : Series v} {I : Sector}
variable {m d k l n : ℕ}

namespace ProbeCalculus.BProbe
variable {Y : Type} [Finite Y] [AddCommGroup Y] {Q : BProbe L I (fun _ => Y)}

theorem clear_dvd (hm : Q.pull (integerMul m) = ⊥) (h : m ∣ d) :
    Q.pull (integerMul d) = ⊥ := by
  obtain ⟨a, rfl⟩ := h
  rw [← integerMul_composite, hm, pull_bot]

theorem clear_gcd (hm : Q.pull (integerMul m) = ⊥) (hd : Q.pull (integerMul d) = ⊥) :
    Q.pull (integerMul (Nat.gcd m d)) = ⊥ := by
  let S := Q.supplied (⊥ : BProbe L I (fun _ => Y))
  let e := AddMonoidHom.id Y
  have hm' : m • e ∈ S := hm.le
  have hd' : d • e ∈ S := hd.le
  have he := congrArg (fun z : ℤ => z • e) (Nat.gcd_eq_gcd_ab m d)
  simp only [add_smul, mul_comm (m : ℤ) (Nat.gcdA m d), mul_comm (d : ℤ) (Nat.gcdB m d),
    mul_smul, natCast_zsmul] at he
  apply le_bot_iff.mp
  change Nat.gcd m d • e ∈ S
  rw [he]
  exact S.add_mem (S.zsmul_mem hm' _) (S.zsmul_mem hd' _)

end ProbeCalculus.BProbe

namespace Jets
variable {K B : Type} [Field K] [NumberField K] [Fintype B] [NeZero n]
variable [NeZero m] [NeZero d] [NeZero k] [NeZero l] {U H : ℝ}
variable {Q : BProbe L I (fun _ => B → ModO K n)}

theorem prefix_max (hd : m ∣ n) (hH : 0 ≤ H) (hq : Q ≤ tap H)
    (h0 : Q.pull (integerMul m) = ⊥) : Q ≤ tupleCut K B hd H := by
  let φ := pullModel L I (X := fun _ => B → ModO K n) (integerMul m)
  refine φ.recover (prefix_le hd hH) ?_ hq h0
  change (tap H : BProbe L I (fun _ => B → ModO K n)).cap -
      ((tap H : BProbe L I (fun _ => B → ModO K n)).pull (integerMul m)).cap ≤
    (tupleCut K B hd H : BProbe L I (fun _ => B → ModO K n)).cap -
      ((tupleCut K B hd H : BProbe L I (fun _ => B → ModO K n)).pull (integerMul m)).cap
  rw [prefix_clear hd, cap_bot, sub_zero, prefix_loss hH hd]

theorem prefix_mono (hm : m ∣ n) (hd : d ∣ n) (h : m ∣ d) (hU : 0 ≤ U) (hu : U ≤ H) :
    (tupleCut K B hm U : BProbe L I (fun _ => B → ModO K n)) ≤ tupleCut K B hd H :=
  prefix_max hd (hU.trans hu) ((prefix_le hm hU).trans (tap_mono hu))
    (clear_dvd (prefix_clear hm U) h)

theorem prefix_inter (hm : m ∣ n) (hd : d ∣ n) (hk : k ∣ n)
    (hg : Nat.gcd d k ∣ m) (hH : 0 ≤ H) :
    (tupleCut K B hd H : BProbe L I (fun _ => B → ModO K n)) ⊓ tupleCut K B hk H ≤
      tupleCut K B hm H := by
  refine prefix_max hm hH (inf_le_left.trans (prefix_le hd hH)) (clear_dvd (clear_gcd ?_ ?_) hg)
  · exact le_bot_iff.mp ((pull_mono _ inf_le_left).trans_eq (prefix_clear hd H))
  · exact le_bot_iff.mp ((pull_mono _ inf_le_right).trans_eq (prefix_clear hk H))

def increment (hm : m ∣ n) (hk : k ∣ n) (H U : ℝ)
    (M A : BProbe L I (fun _ => B → ModO K n)) : ℝ :=
  (Capacity.Pull.common (tupleCut K B hm H) M A (tupleCut K B hk U)).cap -
    (tupleCut K B hm H : BProbe L I (fun _ => B → ModO K n)).cap

theorem increment_mono (hm : m ∣ n) (hd : d ∣ n) (hk : k ∣ n) (hl : l ∣ n)
    (hmd : m ∣ d) (hmk : m ∣ k) (hkl : k ∣ l) (hg : Nat.gcd d k ∣ m)
    (hU : 0 ≤ U) (hu : U ≤ H) (M A : BProbe L I (fun _ => B → ModO K n)) :
    increment hm hk H U M A ≤ increment hd hl H U M A := by
  let F := fun (a : ℕ) [NeZero a] (ha : a ∣ n) (t : ℝ) =>
    (tupleCut K B ha t : BProbe L I (fun _ => B → ModO K n))
  let R := Capacity.Pull.common (F m hm H) M A (F k hk U)
  let W := Capacity.Pull.common (F d hd H) M A (F l hl U)
  have hH := hU.trans hu
  have hp : F m hm H ≤ F d hd H := prefix_mono hm hd hmd hH le_rfl
  have ht : F k hk U ≤ F l hl U := prefix_mono hk hl hkl hU le_rfl
  have hj : R ⊔ F d hd H ≤ W := by
    refine sup_le ?_ (le_inf (le_inf le_sup_left le_sup_left) le_sup_left)
    exact inf_le_inf (inf_le_inf (sup_le_sup hp le_rfl) (sup_le_sup hp le_rfl)) (sup_le_sup hp ht)
  have hr : R ≤ F k hk H :=
    inf_le_right.trans (sup_le (prefix_mono hm hk hmk hH le_rfl)
      (prefix_mono hk hk dvd_rfl hU hu))
  have hi : R ⊓ F d hd H ≤ F m hm H :=
    (inf_le_inf_right _ hr).trans (prefix_inter hm hk hd (by rw [Nat.gcd_comm]; exact hg) hH)
  change R.cap - (F m hm H).cap ≤ W.cap - (F d hd H).cap
  linarith only [cap_modular R (F d hd H), cap_mono hj, cap_mono hi]

end Jets
end OAI.NumberTheory.Beal
end
end FileGBPrefix

section FileGBStep
/-!
# 带实际前缀、任意相交素数集和统一高度的局部单步

把输入、输出分开。二次项记录接触，一次项记录对数长度和缩放行列式。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Table
open ProbeCalculus Cone Filter NumberField Finset
open ProbeCalculus.BProbe Goldbach.Arithmetic

variable {ι : Type} {v : Ultrafilter ι} {L : Series v} {p : Nat.Primes}
variable {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
variable {B D A : Type} [Fintype B] [Fintype D] [Fintype A]
variable (G : Table p K D A)

def volume (q : D → A → ℕ) : ℝ :=
  ∑ d, (∑ a, (q d a:ℝ)) * (G.band d).len

def radial (q : D → A → ℕ) : ℝ :=
  ∑ d, (G.band d).width * ∑ a, (q d a:ℝ) / p.val ^ (G.pos d a).1

variable [LinearOrder A]

theorem gain_split (P : Prism p K) (q : D → A → ℕ) (t : ℝ) (c j : ℕ) :
    G.gain P q t (c^j) =
      G.volume q * t + G.cross P q + j * (-Real.log ‖(c:ℂ_[p])‖) * G.radial q := by
  rw [gain,volume,cross,radial,sum_mul,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [mul_add, ← add_assoc, ← mul_assoc]
  congr 1
  rw [mul_left_comm ((j:ℝ) * _)]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Nat.cast_pow, P.w_pow, Prism.w, map_natCast]
  ring

variable (T : Frame L P b) (I : Sector)
variable {n l z : ℕ} [NeZero n] [NeZero l] [NeZero z] (hd : p.val ^ b.n ∣ n)
variable {q : B → D → A → ℕ} {r m k j c : ℕ} {t U H R : ℝ}

theorem step (ha : l ∣ n) (hz : z ∣ n)
    (hm : p.val^m ∣ l) (hk : p.val^m * p.val^k ∣ z)
    (hg : Nat.gcd l (p.val^m * p.val^k) ∣ p.val^m)
    (hR : G.Rate P c R) (hc : 0 < c)
    (hr : 1 ≤ r) (hQ : ∀ i d a, q i d a ≤ r)
    (w : D × A → B) (hs : ∀ d a i, 0 < q i d a → i = w (d,a))
    (ht : 0 ≤ t) (hbase : ((r:ℝ)+j)*R ≤ U-t)
    (hup : ((r:ℝ)+m)*R ≤ H-U) (hdown : r+⌈R*U⌉₊ ≤ k)
    (hready : G.fits b H ∧ G.legal b ∧ 2*r ≤ b.n) :
    G.volume (Graph.profile q) * t + G.cross P (Graph.profile q) +
        j * (-Real.log ‖(c:ℂ_[p])‖) * G.radial (Graph.profile q) - ∑ i, G.cross P (q i) ≤
      increment ha hz H U
        (tuple (fun i => G.bundle T I hd (Graph.extend q i) H))
        (flag (Graph.basis B _ (c^j)) (Graph.heights U t)) := by
  have htu : t ≤ U := sub_nonneg.mp <| le_trans (mul_nonneg (by positivity) hR.pos.le) hbase
  have hUH : U ≤ H := sub_nonneg.mp <| le_trans (mul_nonneg (by positivity) hR.pos.le) hup
  have hu := ht.trans htu
  rw [← G.gain_split]
  have h₁ := G.cost_disjoint T I hd (hk.trans hz) hready.2.1 hr hready.2.2 hQ w hs
    hready.1 (G.restrict hready.1 hu hUH) ht htu hUH hc (hR.contact_bound hbase)
    (hR.rise_bound hup) (fun _ _ => ⌈R*U⌉₊) (hR.fall_bound hu)
    (fun _ _ => le_trans (Nat.sub_le ..) hdown)
  exact h₁.trans (increment_mono (hm.trans ha) ha (hk.trans hz) hz hm (dvd_mul_right ..) hk hg hu hUH _ _)

end OAI.NumberTheory.Beal.Jets.Table
end
end FileGBStep

section FileGBMix
/-!
# 可在不同频率上反复使用的整数消元

rank 越大，行的目标深度越大。每个槽可单独选择有用的原行，
但固定坐标变换和先后次序不依赖槽的标记。
-/

noncomputable section
namespace Goldbach.Arithmetic
open Finset Layers
open scoped Classical

structure Mixer (B : Type) [Fintype B] where
  root : B
  rank : B → ℤ
  center : rank root = 0
  order : (B → ℕ) → B → ℕ
  act : ∀ (A : Type) [AddCommGroup A], (B → A) ≃+ (B → A)
  vary : ∀ (A : Type) [AddCommGroup A], (B → ℕ) → (B → A) → B → A
  balance : ∀ q (w : ℕ → ℕ), ∑ i, w (order q i) = ∑ i, w (q i)
  commute : ∀ {A X : Type} [AddCommGroup A] [AddCommGroup X] (f : A →+ X) (x : B → A) (i : B),
    f (act A x i) = act X (fun k => f (x k)) i
  generate : ∀ {A : Type} [AddCommGroup A] (q : B → ℕ) (x : B → A) (H : AddSubgroup A) (d : ℕ),
    (∀ j, d ≤ order q j → vary A q x j ∈ H) → ∀ i, d ≤ q i → x i ∈ H
  earlier : ∀ {A : Type} [AddCommGroup A] (q : B → ℕ) (x : B → A) (H : AddSubgroup A) (i : B),
    (∀ j, rank i < rank j → act A x j ∈ H) → vary A q x i - act A x i ∈ H

namespace Mixer
variable {B C A X : Type} [Fintype B] [Fintype C] [AddCommGroup A] [AddCommGroup X]

def one : Mixer Unit where
  root := ()
  rank _ := 0
  center := rfl
  order := id
  act _ := AddEquiv.refl _
  vary _ _ _ := id
  balance _ _ := rfl
  commute _ _ _ := rfl
  generate _ _ _ _ h := h
  earlier _ _ H _ _ := by simp

variable (L : Mixer B) (R : Mixer C)
open Sum

def part (x : B → A) (y : C → A) (a b : A) : B ⊕ C → A :=
  Sum.elim (Function.update x L.root a) (Function.update y R.root b)

omit [AddCommGroup A] in
theorem atL (x : B → A) (y : C → A) (a b : A) :
    part L R x y a b (inl L.root) = a := Function.update_self ..

omit [AddCommGroup A] in
theorem atR (x : B → A) (y : C → A) (a b : A) :
    part L R x y a b (inr R.root) = b := Function.update_self ..

omit [AddCommGroup A] in
theorem offL (x : B → A) (y : C → A) (a b : A) {i : B} (h : i ≠ L.root) :
    part L R x y a b (inl i) = x i := Function.update_of_ne h ..

omit [AddCommGroup A] in
theorem offR (x : B → A) (y : C → A) (a b : A) {i : C} (h : i ≠ R.root) :
    part L R x y a b (inr i) = y i := Function.update_of_ne h ..

def joined (x : B → A) (y : C → A) : B ⊕ C → A :=
  part L R x y (x L.root + y R.root) (y R.root)

def back (z : B ⊕ C → A) : B → A :=
  Function.update (z ∘ inl) L.root (z (inl L.root) - z (inr R.root))

theorem back_joined (x : B → A) (y : C → A) :
    back L R (joined L R x y) = x := by
  funext i
  by_cases hi : i = L.root
  · subst i
    rw [back,Function.update_self,joined,atL,atR,add_sub_cancel_right]
  · rw [back,Function.update_of_ne hi,Function.comp_apply,joined,offL _ _ _ _ _ _ hi]

theorem right_joined (x : B → A) (y : C → A) :
    joined L R x y ∘ inr = y := by
  funext i
  by_cases hi : i = R.root
  · subst i
    rw [Function.comp_apply,joined,atR]
  · rw [Function.comp_apply,joined,offR _ _ _ _ _ _ hi]

theorem joined_back (z : B ⊕ C → A) :
    joined L R (back L R z) (z ∘ inr) = z := by
  funext i
  cases i with
  | inl i =>
    by_cases hi : i = L.root
    · subst i
      rw [joined,atL,back,Function.update_self,Function.comp_apply,sub_add_cancel]
    · rw [joined,offL _ _ _ _ _ _ hi,back,Function.update_of_ne hi,Function.comp_apply]
  | inr i => exact congrFun (right_joined L R _ _) i

theorem joined_map (f : A →+ X) (x : B → A) (y : C → A) (i : B ⊕ C) :
    f (joined L R x y i) = joined L R (fun k => f (x k)) (fun k => f (y k)) i := by
  unfold joined
  cases i with
  | inl i =>
    by_cases hi : i = L.root
    · subst i; rw [atL,atL,map_add]
    · rw [offL _ _ _ _ _ _ hi,offL _ _ _ _ _ _ hi]
  | inr i =>
    by_cases hi : i = R.root
    · subst i; rw [atR,atR]
    · rw [offR _ _ _ _ _ _ hi,offR _ _ _ _ _ _ hi]

def basis (A : Type) [AddCommGroup A] : (B ⊕ C → A) ≃+ (B ⊕ C → A) where
  toFun x := joined L R (L.act A (x ∘ inl)) (R.act A (x ∘ inr))
  invFun z := Sum.elim ((L.act A).symm (back L R z)) ((R.act A).symm (z ∘ inr))
  left_inv x := by
    dsimp only
    rw [back_joined,right_joined,AddEquiv.symm_apply_apply,AddEquiv.symm_apply_apply]
    funext i
    cases i <;> rfl
  right_inv z := by
    change joined L R (L.act A ((L.act A).symm _)) (R.act A ((R.act A).symm _)) = z
    rw [AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply,joined_back]
  map_add' x y := by
    change joined L R (L.act A (x ∘ inl + y ∘ inl)) (R.act A (x ∘ inr + y ∘ inr)) = _
    rw [map_add,map_add]
    funext i
    simp only [Pi.add_apply,joined]
    cases i with
    | inl i =>
      by_cases hi : i = L.root
      · subst i; simp only [atL]; abel
      · simp only [offL _ _ _ _ _ _ hi,Pi.add_apply]
    | inr i =>
      by_cases hi : i = R.root
      · subst i; simp only [atR]
      · simp only [offR _ _ _ _ _ _ hi,Pi.add_apply]

theorem basis_map (f : A →+ X) (x : B ⊕ C → A) (i : B ⊕ C) :
    f (basis L R A x i) = basis L R X (fun k => f (x k)) i := by
  change f (joined L R _ _ i) = joined L R _ _ i
  rw [joined_map]
  simp only [L.commute,R.commute]
  rfl

end Mixer
end Goldbach.Arithmetic
end

/-!
# 两棵树合并时的阶数与生成关系

取大行在左侧阶数较大时选左行的负，其余情形选右行。
-/

noncomputable section
namespace Goldbach.Arithmetic.Mixer
open Finset Sum Layers
open scoped Classical

variable {B C A : Type} [Fintype B] [Fintype C] [AddCommGroup A]
variable (L : Mixer B) (R : Mixer C)

def merged (q : B ⊕ C → ℕ) : B ⊕ C → ℕ :=
  let s := L.order (q ∘ inl)
  let t := R.order (q ∘ inr)
  part L R s t (min (s L.root) (t R.root)) (max (s L.root) (t R.root))

def chosen (A : Type) [AddCommGroup A] (q : B ⊕ C → ℕ) (x : B ⊕ C → A) : B ⊕ C → A :=
  let a := L.vary A (q ∘ inl) (x ∘ inl)
  let b := R.vary A (q ∘ inr) (x ∘ inr)
  part L R a b (a L.root + b R.root)
    (if R.order (q ∘ inr) R.root < L.order (q ∘ inl) L.root then -a L.root else b R.root)

theorem shuffled (s : B → ℕ) (t : C → ℕ) (w : ℕ → ℕ) :
    ∑ i, w (part L R s t (min (s L.root) (t R.root)) (max (s L.root) (t R.root)) i) =
      ∑ i, w (Sum.elim s t i) := by
  rcases le_total (s L.root) (t R.root) with h|h
  · rw [min_eq_left h,max_eq_right h]
    simp [part]
  · rw [min_eq_right h,max_eq_left h]
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.swap (inl L.root) (inr R.root)) (fun j => w (Sum.elim s t j)))
    refine Finset.sum_congr rfl fun i _ => ?_
    cases i with
    | inl i =>
      by_cases hi : i = L.root
      · subst i; rw [atL,Equiv.swap_apply_left]; rfl
      · rw [offL _ _ _ _ _ _ hi,Equiv.swap_apply_of_ne_of_ne (by simpa using hi) (by simp)]
        rfl
    | inr i =>
      by_cases hi : i = R.root
      · subst i; rw [atR,Equiv.swap_apply_right]; rfl
      · rw [offR _ _ _ _ _ _ hi,Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using hi)]
        rfl

theorem balance_merged (q : B ⊕ C → ℕ) (w : ℕ → ℕ) :
    ∑ i, w (merged L R q i) = ∑ i, w (q i) := by
  refine (shuffled L R (L.order (q ∘ inl)) (R.order (q ∘ inr)) w).trans ?_
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  exact congrArg₂ (·+·) (L.balance _ w) (R.balance _ w)

theorem generate_roots (a b : A) {H : AddSubgroup A} {d s t : ℕ}
    (hs : d ≤ min s t → a+b ∈ H) (hl : d ≤ max s t → (if t < s then -a else b) ∈ H) :
    (d ≤ s → a ∈ H) ∧ (d ≤ t → b ∈ H) := by
  by_cases h : t < s
  · rw [ite_eq_left h,max_eq_left h.le,H.neg_mem_iff] at hl
    refine ⟨hl,fun hd => ?_⟩
    have hm := hd.trans h.le
    simpa using H.sub_mem (hs (le_min hm hd)) (hl hm)
  · have h' := le_of_not_gt h
    rw [ite_eq_right h,max_eq_right h'] at hl
    refine ⟨fun hd => ?_,hl⟩
    have hm := hd.trans h'
    simpa using H.sub_mem (hs (le_min hd hm)) (hl hm)

theorem generate_merged (q : B ⊕ C → ℕ) (x : B ⊕ C → A) (H : AddSubgroup A) (d : ℕ)
    (h : ∀ j, d ≤ merged L R q j → chosen L R A q x j ∈ H) :
    ∀ i, d ≤ q i → x i ∈ H := by
  simp only [merged,chosen] at h
  have hp := h (inl L.root)
  have hp' := h (inr R.root)
  rw [atL,atL] at hp
  rw [atR,atR] at hp'
  obtain ⟨hl,hr⟩ := generate_roots _ _ hp hp'
  intro i
  cases i with
  | inl i =>
    refine L.generate (q ∘ inl) (x ∘ inl) H d (fun j => ?_) i
    by_cases hj : j = L.root
    · subst j; exact hl
    have he := h (inl j)
    rwa [offL _ _ _ _ _ _ hj,offL _ _ _ _ _ _ hj] at he
  | inr i =>
    refine R.generate (q ∘ inr) (x ∘ inr) H d (fun j => ?_) i
    by_cases hj : j = R.root
    · subst j; exact hr
    have he := h (inr j)
    rwa [offR _ _ _ _ _ _ hj,offR _ _ _ _ _ _ hj] at he

end Goldbach.Arithmetic.Mixer
end

/-!
# 根的前后次序与可重复消元

取小和取大固定同一坐标变换。下一轮保留不同的根。
-/

noncomputable section
namespace Goldbach.Arithmetic.Mixer
open Finset Sum Layers
open scoped Classical

variable {B C A : Type} [Fintype B] [Fintype C] [AddCommGroup A]
variable (L : Mixer B) (R : Mixer C)

def level (n : ℤ) : B ⊕ C → ℤ :=
  part L R (fun i => 3*L.rank i) (fun i => 3*R.rank i) n (n-1)

theorem earlier_pair (q : B ⊕ C → ℕ) (x : B ⊕ C → A) (H : AddSubgroup A)
    (n : ℤ) (r : ℤ) (hr : r ≤ 1)
    (h : ∀ j, r < level L R n j → basis L R A x j ∈ H) :
    L.vary A (q ∘ inl) (x ∘ inl) L.root - L.act A (x ∘ inl) L.root ∈ H ∧
    R.vary A (q ∘ inr) (x ∘ inr) R.root - R.act A (x ∘ inr) R.root ∈ H := by
  constructor
  · apply L.earlier
    intro j hj
    have ne : j ≠ L.root := fun he => (ne_of_gt hj) (congrArg L.rank he)
    rw [L.center] at hj
    have hp := h (inl j) (by rw [level,offL _ _ _ _ _ _ ne]; omega)
    change joined L R (L.act A (x ∘ inl)) (R.act A (x ∘ inr)) (inl j) ∈ H at hp
    rwa [joined,offL _ _ _ _ _ _ ne] at hp
  · apply R.earlier
    intro j hj
    have ne : j ≠ R.root := fun he => (ne_of_gt hj) (congrArg R.rank he)
    rw [R.center] at hj
    have hp := h (inr j) (by rw [level,offR _ _ _ _ _ _ ne]; omega)
    change joined L R (L.act A (x ∘ inl)) (R.act A (x ∘ inr)) (inr j) ∈ H at hp
    rwa [joined,offR _ _ _ _ _ _ ne] at hp

theorem earlier_merged (n : ℤ) (hn : n ∈ Set.Icc (0:ℤ) 1)
    (q : B ⊕ C → ℕ) (x : B ⊕ C → A) (H : AddSubgroup A) (i : B ⊕ C)
    (h : ∀ j, level L R n i < level L R n j → basis L R A x j ∈ H) :
    chosen L R A q x i - basis L R A x i ∈ H := by
  let a : Row A := ⟨L.order (q ∘ inl) L.root,L.vary A (q ∘ inl) (x ∘ inl) L.root,
    L.act A (x ∘ inl) L.root⟩
  let b : Row A := ⟨R.order (q ∘ inr) R.root,R.vary A (q ∘ inr) (x ∘ inr) R.root,
    R.act A (x ∘ inr) R.root⟩
  have old (hr : level L R n i < n-1) : a.y ∈ H ∧ b.y ∈ H := by
    have hs := h (inl L.root) (by rw [level,atL]; exact hr.trans (by omega))
    have hl := h (inr R.root) (by rw [level,atR]; exact hr)
    change joined L R (L.act A (x ∘ inl)) (R.act A (x ∘ inr)) (inl L.root) ∈ H at hs
    change joined L R (L.act A (x ∘ inl)) (R.act A (x ∘ inr)) (inr R.root) ∈ H at hl
    rw [joined,atL] at hs
    rw [joined,atR] at hl
    exact Row.recover (a := a) (b := b) hs hl
  obtain ⟨h0,h1⟩ := hn
  change chosen L R A q x i - joined L R (L.act A (x ∘ inl)) (R.act A (x ∘ inr)) i ∈ H
  simp only [chosen,joined]
  cases i with
  | inl i =>
    by_cases hi : i = L.root
    · subst i
      rw [atL,atL]
      obtain ⟨hl,hr⟩ := earlier_pair L R q x H n _ (by rw [level,atL]; omega) h
      exact Row.small_ok (a := a) (b := b) hl hr
    rw [offL _ _ _ _ _ _ hi,offL _ _ _ _ _ _ hi]
    apply L.earlier
    intro j hj
    by_cases he : j = L.root
    · subst j
      rw [L.center] at hj
      exact (old (by rw [level,offL _ _ _ _ _ _ hi]; omega)).1
    have hp := h (inl j) (by rw [level,offL _ _ _ _ _ _ hi,offL _ _ _ _ _ _ he]; omega)
    change joined L R (L.act A (x ∘ inl)) (R.act A (x ∘ inr)) (inl j) ∈ H at hp
    rwa [joined,offL _ _ _ _ _ _ he] at hp
  | inr i =>
    by_cases hi : i = R.root
    · subst i
      rw [atR,atR]
      obtain ⟨hl,hr⟩ := earlier_pair L R q x H n _ (by rw [level,atR]; omega) h
      have hs := h (inl L.root) (by rw [level,atR,atL]; omega)
      change joined L R (L.act A (x ∘ inl)) (R.act A (x ∘ inr)) (inl L.root) ∈ H at hs
      rw [joined,atL] at hs
      exact Row.large_ok (a := a) (b := b) hl hr hs
    rw [offR _ _ _ _ _ _ hi,offR _ _ _ _ _ _ hi]
    apply R.earlier
    intro j hj
    by_cases he : j = R.root
    · subst j
      rw [R.center] at hj
      exact (old (by rw [level,offR _ _ _ _ _ _ hi]; omega)).2
    have hp := h (inr j) (by rw [level,offR _ _ _ _ _ _ hi,offR _ _ _ _ _ _ he]; omega)
    change joined L R (L.act A (x ∘ inl)) (R.act A (x ∘ inr)) (inr j) ∈ H at hp
    rwa [joined,offR _ _ _ _ _ _ he] at hp

def combine (keepMax : Bool) : Mixer (B ⊕ C) where
  root := if keepMax then inr R.root else inl L.root
  rank := level L R (if keepMax then 1 else 0)
  center := by cases keepMax <;> simp [level,atL,atR]
  order := merged L R
  act := basis L R
  vary := chosen L R
  balance := balance_merged L R
  commute f := basis_map L R f
  generate q := generate_merged L R q
  earlier q := earlier_merged L R _ (by cases keepMax <;> norm_num) q

theorem small_at (q : B ⊕ C → ℕ) :
    (combine L R false).order q (combine L R false).root =
      min (L.order (q ∘ inl) L.root) (R.order (q ∘ inr) R.root) := by
  simp [combine,merged,atL]

theorem large_at (q : B ⊕ C → ℕ) :
    (combine L R true).order q (combine L R true).root =
      max (L.order (q ∘ inl) L.root) (R.order (q ∘ inr) R.root) := by
  simp [combine,merged,atR]

end Goldbach.Arithmetic.Mixer
end

/-!
# 多输出、不同高度的实际共同容量

只要逐槽换元是整三角的，每行允许单独指定输出高度。
接触和行缩放所需的净间隔都只线性依赖放大阶数。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Table
open ProbeCalculus Cone Filter NumberField Finset
open ProbeCalculus.BProbe Goldbach.Arithmetic

variable {ι : Type} {v : Ultrafilter ι} {L : Series v} {p : Nat.Primes}
variable {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
variable {B C D A : Type} [Fintype B] [Fintype C] [Fintype D] [Fintype A]
variable [LinearOrder A] (G : Table p K D A)
variable (T : Frame L P b) (I : Sector)
variable {n l z : ℕ} [NeZero n] [NeZero l] [NeZero z] (hd : p.val^b.n ∣ n)
variable {q : B → D → A → ℕ} {f : C → D → A → ℕ}
variable {r m k j c : ℕ} {U H R : ℝ}
variable {h : B → ℝ} {u : C → ℝ} {x : C → D × A → RowMap B (ModO K n)}

theorem step_many (ha : l ∣ n) (hz : z ∣ n)
    (hm : p.val^m ∣ l) (hk : p.val^m * p.val^k ∣ z)
    (hg : Nat.gcd l (p.val^m * p.val^k) ∣ p.val^m)
    (hR : G.Rate P c R) (hc : 0 < c) (hr : 1 ≤ r)
    (hQ : ∀ i d a, q i d a ≤ r) (hF : ∀ i d a, f i d a ≤ r)
    (e : (B → ModO K n) ≃+ (B → ModO K n)) (y : C → B)
    (hmat : Matched q f) (hs : Spans q f x) (hrow : LowerRows x u e h y (c^j))
    (h0 : ∀ i, 0 ≤ h i) (h1 : ∀ i, h i ≤ U) (hhi : ∀ i, u i ≤ U)
    (hbase : ∀ i, ((r:ℝ)+j)*R ≤ u i-h (y i)) (htop : ((r:ℝ)+j)*R ≤ U)
    (hup : ((r:ℝ)+m)*R ≤ H-U) (hdown : r+⌈R*U⌉₊ ≤ k)
    (hready : G.fits b H ∧ G.legal b ∧ 2*r ≤ b.n) :
    (∑ i, (G.volume (f i) * h (y i) + G.cross P (f i) +
        j * (-Real.log ‖(c:ℂ_[p])‖) * G.radial (f i))) - ∑ i, G.cross P (q i) ≤
      increment ha hz H U (tuple (fun i => G.bundle T I hd (q i) H)) (flag e h) := by
  have hp := mul_nonneg (by positivity : 0 ≤ (r:ℝ)+j) hR.pos.le
  have hu := hp.trans htop
  have hUH : U ≤ H := sub_nonneg.mp <| (mul_nonneg (by positivity) hR.pos.le).trans hup
  have hlo i := sub_nonneg.mp (hp.trans (hbase i))
  have hw d : ((r+r-1:ℕ):ℝ) * P.contacts univ (G.pos d) ≤ (G.band d).lo*U := by
    have hB := hR.contact_bound (j := j) (r := r) (t := 0) (U := U)
      (by simpa using htop) d
    rw [sub_zero] at hB
    exact le_trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun a _ => P.w_nonneg (G.pos d a) (c : P.R)))) hB
  have hbig i d a : ((q i d a+m-1:ℕ):ℝ)*threshold p (G.pos d a).1 ≤ (G.band d).lo*(H-U) := by
    have ho := hQ i d a
    refine le_trans ?_ (hR.rise_bound hup d a)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (threshold_pos ..).le
  have hsmall i d a : q i d a + ⌈R*U⌉₊ - 1 ≤ k := by
    have ho := hQ i d a
    omega
  have hcore := G.local_bound T I hd (q := q) (f := f) (u := u) (t := U) (j := j)
    (c := c) (hk.trans hz) hready.2.1 hr hready.2.2 hQ hF
    hready.1 (G.restrict hready.1 hu hUH) hu hUH h0 h1 e y hlo hhi hc hmat hs hrow
    hw (fun i => hR.contact_bound (hbase i)) hbig (fun _ _ => ⌈R*U⌉₊)
    (hR.fall_bound hu) hsmall
  simp_rw [G.gain_split] at hcore
  exact hcore.trans (increment_mono (hm.trans ha) ha (hk.trans hz) hz hm
    (dvd_mul_right ..) hk hg hu hUH _ _)

end OAI.NumberTheory.Beal.Jets.Table
end

/-!
# 在任意阶函数上应用同一棵整数消元树

差分行是变换后的标记行减去固定倍数的空白行。所有槽使用同一组差分。
-/

noncomputable section
namespace Goldbach.Arithmetic.Mixer
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus.BProbe Finset Sum
open scoped Classical

variable {B F D A : Type} [Fintype B] [AddCommGroup F] (L : Mixer B)

def shift (F : Type) [AddCommGroup F] (c : ℕ) : (B ⊕ B → F) ≃+ (B ⊕ B → F) where
  toFun x := Sum.elim (L.act F (x ∘ inl) - c • (x ∘ inr)) (x ∘ inr)
  invFun z := Sum.elim ((L.act F).symm (z ∘ inl + c • (z ∘ inr))) (z ∘ inr)
  left_inv x := by
    change Sum.elim ((L.act F).symm (L.act F (x ∘ inl) - c • (x ∘ inr) + c • (x ∘ inr)))
      (x ∘ inr) = x
    rw [sub_add_cancel,AddEquiv.symm_apply_apply]
    funext j
    cases j <;> rfl
  right_inv z := by
    change Sum.elim (L.act F ((L.act F).symm (z ∘ inl + c • (z ∘ inr))) - c • (z ∘ inr))
      (z ∘ inr) = z
    rw [AddEquiv.apply_symm_apply,add_sub_cancel_right]
    funext j
    cases j <;> rfl
  map_add' x y := by
    change Sum.elim (L.act F (x ∘ inl + y ∘ inl) - c • (x ∘ inr + y ∘ inr)) _ = _
    rw [map_add,smul_add]
    funext j
    cases j with
    | inl i => simp only [Sum.elim_inl,Pi.add_apply,Pi.sub_apply]; abel
    | inr i => rfl

def left (i : B) : RowMap (B ⊕ B) F := projection (inl i)

def evalRow (x : B ⊕ B → F) : RowMap (B ⊕ B) F →+ F where
  toFun g := g x
  map_zero' := rfl
  map_add' _ _ := rfl

theorem corrected (i : B) (c : ℕ) :
    L.act (RowMap (B ⊕ B) F) left i - c • valueAt (L.shift F c) (inr i) =
      valueAt (L.shift F c) (inl i) := by
  apply AddMonoidHom.ext
  intro x
  change evalRow x (L.act (RowMap (B ⊕ B) F) left i) - c • x (inr i) =
    L.act F (x ∘ inl) i - c • x (inr i)
  rw [L.commute]
  rfl

def extend (q : B → D → A → ℕ) : B ⊕ B → D → A → ℕ :=
  Sum.elim q (fun _ _ _ => 0)

def profile (q : B → D → A → ℕ) (i : B) (d : D) (a : A) :=
  L.order (fun j => q j d a) i

def rows (q : B → D → A → ℕ) (i : B) (z : D × A) : RowMap (B ⊕ B) F :=
  L.vary _ (fun j => q j z.1 z.2) left i

def height (U : ℝ) (h : B → ℝ) : B ⊕ B → ℝ := Sum.elim (fun _ => U) h

theorem same (q : B → D → A → ℕ) : Matched (extend q) (L.profile q) := by
  intro d a
  rw [Fintype.sum_sum_type]
  simp only [extend,Sum.elim_inl,Sum.elim_inr,Finset.sum_const_zero,add_zero]
  exact (L.balance (fun i => q i d a) id).symm

theorem orders_le {q : B → D → A → ℕ} {r : ℕ} (hq : ∀ i d a, q i d a ≤ r) :
    ∀ i d a, L.profile q i d a ≤ r := by
  intro i d a
  have h : ∑ j, (L.profile q j d a - r) = 0 := by
    refine (L.balance (fun j => q j d a) (fun n => n-r)).trans ?_
    exact Finset.sum_eq_zero fun j _ => Nat.sub_eq_zero_of_le (hq j d a)
  have hh := Finset.single_le_sum (f := fun j => L.profile q j d a - r)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [h] at hh
  omega

theorem span (q : B → D → A → ℕ) : Spans (extend q) (L.profile q) (L.rows (F := F) q) := by
  intro d a i hi S h
  cases i with
  | inl i => exact L.generate (fun j => q j d a) left S (q i d a) h i le_rfl
  | inr i => exact (lt_irrefl 0 hi).elim

theorem triangular (q : B → D → A → ℕ) (c : ℕ) {U : ℝ} {t u : B → ℝ}
    (hu : ∀ i, u i ≤ U) (hp : ∀ i j, L.rank i < L.rank j → u i ≤ t j) :
    LowerRows (L.rows q) u (L.shift F c) (height U t) inr c := by
  intro i z S h
  have ha j : valueAt (L.shift F c) (inl j) ∈ S := h (inl j) (hu i)
  have he : L.act (RowMap (B ⊕ B) F) left i - c • valueAt (L.shift F c) (inr i) ∈ S := by
    rw [L.corrected]
    exact ha i
  have hm (j : B) (hj : L.rank i < L.rank j) : L.act (RowMap (B ⊕ B) F) left j ∈ S := by
    have h₁ := h (inr j) (hp i j hj)
    have h₂ := ha j
    rw [← L.corrected] at h₂
    simpa only [sub_add_cancel] using S.add_mem h₂ (S.nsmul_mem h₁ c)
  have hh := L.earlier (fun j => q j z.1 z.2) left S i hm
  simpa only [rows,sub_add_sub_cancel] using S.add_mem hh he

end Goldbach.Arithmetic.Mixer
end

noncomputable section
namespace Goldbach.Arithmetic.Mixer
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus.BProbe ProbeCalculus Cone Filter NumberField Finset Sum

variable {B F X D A : Type} [Fintype B] [AddCommGroup F] [AddCommGroup X] (M : Mixer B)

theorem direct (f : F →+ X) (x : B ⊕ B → F) (c : ℕ) (i : B ⊕ B) :
    f (M.shift F c x i) = M.shift X c (fun j => f (x j)) i := by
  cases i with
  | inl i =>
    change f (M.act F (x ∘ inl) i - c • (x (inr i))) =
      M.act X (fun j => f (x (inl j))) i - c • f (x (inr i))
    rw [map_sub,map_nsmul,M.commute]
    rfl
  | inr i => rfl

variable {ι : Type} {v : Ultrafilter ι} {L : Series v} {p : Nat.Primes}
variable {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
variable [Fintype D] [Fintype A] [LinearOrder A]
variable (G : Table p K D A) (T : Frame L P b) (I : Sector)
variable {n l z : ℕ} [NeZero n] [NeZero l] [NeZero z] (hd : p.val^b.n ∣ n)
variable {q : B → D → A → ℕ}
variable {r m k j c : ℕ} {U H R : ℝ} {t u : B → ℝ}

def price (P : Prism p K) (q : B → D → A → ℕ) (c j : ℕ) (t : B → ℝ) : ℝ :=
  (∑ i, (G.volume (M.profile q i) * t i + G.cross P (M.profile q i) +
    j * (-Real.log ‖(c:ℂ_[p])‖) * G.radial (M.profile q i))) - ∑ i, G.cross P (q i)

theorem cost (ha : l ∣ n) (hz : z ∣ n)
    (hm : p.val^m ∣ l) (hk : p.val^m * p.val^k ∣ z)
    (hg : Nat.gcd l (p.val^m * p.val^k) ∣ p.val^m)
    (hR : G.Rate P c R) (hc : 0 < c) (hr : 1 ≤ r)
    (hQ : ∀ i d a, q i d a ≤ r)
    (h0 : ∀ i, 0 ≤ t i) (hu : ∀ i, u i ≤ U)
    (hp : ∀ i j, M.rank i < M.rank j → u i ≤ t j)
    (hbase : ∀ i, ((r:ℝ)+j)*R ≤ u i-t i) (htop : ((r:ℝ)+j)*R ≤ U)
    (hup : ((r:ℝ)+m)*R ≤ H-U) (hdown : r+⌈R*U⌉₊ ≤ k)
    (hready : G.fits b H ∧ G.legal b ∧ 2*r ≤ b.n) :
    M.price G P q c j t ≤
    increment ha hz H U (tuple (fun i => G.bundle T I hd (extend q i) H))
      (flag (M.shift (ModO K n) (c^j)) (height U t)) := by
  have hn := mul_nonneg (by positivity : 0 ≤ (r:ℝ)+j) hR.pos.le
  have hU := hn.trans htop
  have htu i := (sub_nonneg.mp (hn.trans (hbase i))).trans (hu i)
  have hq : ∀ i d a, extend q i d a ≤ r
    | inl i => hQ i
    | inr _ => fun _ _ => Nat.zero_le _
  have ha₀ : ∀ i, 0 ≤ height U t i
    | inl _ => hU
    | inr i => h0 i
  have ha₁ : ∀ i, height U t i ≤ U
    | inl _ => le_rfl
    | inr i => htu i
  have h := G.step_many T I hd ha hz hm hk hg hR hc hr hq (M.orders_le hQ)
    (M.shift (ModO K n) (c^j)) inr (M.same q) (M.span q) (M.triangular q (c^j) hu hp)
    ha₀ ha₁ hu hbase htop hup hdown hready
  have hcross : ∑ i, G.cross P (extend q i) = ∑ i, G.cross P (q i) := by
    rw [Fintype.sum_sum_type]
    have hz' (i : B) : G.cross P (extend q (inr i)) = 0 :=
      by simp [extend,Table.cross,Table.pair]
    simp only [hz',Finset.sum_const_zero,add_zero]
    rfl
  rw [hcross] at h
  exact h

end Goldbach.Arithmetic.Mixer
end
end FileGBMix

section FileGBPrism
/-!
# 局部接触的检验、对称性与总量

沿用公开的 Prism 约定。一个 Teichmüller 代表给出任意位移的同余限制。
高位求值作用于低层整组乘积，给出每一行的总量。
Extends the local definitions of OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Prism

open NumberField OAI.NumberTheory.Transcendence.Arith.Local
open Finset
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] (P : Prism p K)
variable (s d : ℕ) (σ τ : K →+* ℂ_[p])

def contactAt : ℝ :=
  -Real.log ‖P.ev (s+d,σ) (P.eta (s,τ))‖

theorem contactAt_eq :
    P.w (s+d,σ) (P.eta (s,τ)) = P.contactAt s d σ τ / p.val ^ (s+d) := rfl

theorem contactAt_nonneg : 0 ≤ P.contactAt s d σ τ :=
  neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) (P.norm_ev_le_one ..))

theorem contact_test (z : P.R) :
    ‖P.ev (s+d,σ) z - (P.ev (s,τ) z)^(p.val^d)‖ ≤
      ‖P.ev (s+d,σ) (P.eta (s,τ))‖ := by
  let c := P.teich s (P.ev (s,τ) z)
  have h0 : P.ev (s,τ) c = P.ev (s,τ) z :=
    P.ev_teich s τ _ (P.norm_ev_le_one ..)
  have h1 : P.ev (s+d,σ) c = (P.ev (s,τ) z)^(p.val^d) := by
    rw [P.teich_consistent (P.isTeich_teich ..) _ _ τ, h0]
  obtain ⟨a, ha⟩ := (P.ker (s,τ) (z-c)).mp (by rw [map_sub, h0, sub_self])
  rw [← h1, ← map_sub, ha, map_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (P.norm_ev_le_one ..)

theorem integral_test (x : 𝓞 K) :
    ‖σ x - (τ x)^(p.val^d)‖ ≤ ‖P.ev (s+d,σ) (P.eta (s,τ))‖ := by
  simpa only [P.ev_of] using P.contact_test s d σ τ (P.of x)

theorem contact_support (h : P.contactAt s d σ τ ≠ 0) (x : 𝓞 K) :
    ‖σ x - (τ x)^(p.val^d)‖ < 1 := by
  apply (P.integral_test s d σ τ x).trans_lt
  exact (P.norm_ev_le_one ..).eq_or_lt.resolve_left fun he =>
    h (by rw [contactAt, he, Real.log_one, neg_zero])

theorem contactAt_upper (x : 𝓞 K) {r : ℝ} (hr : 0 < r)
    (hx : r ≤ ‖σ x - (τ x)^(p.val^d)‖) :
    P.contactAt s d σ τ ≤ -Real.log r :=
  neg_le_neg (Real.log_le_log hr (hx.trans (P.integral_test s d σ τ x)))

theorem contactAt_diagonal : P.contactAt s 0 σ σ = 0 := by simp [contactAt]

theorem contactAt_symm : P.contactAt s 0 σ τ = P.contactAt s 0 τ σ := by
  have he (i j : K →+* ℂ_[p]) :
      ‖P.ev (s,j) (P.eta (s,i))‖ ≤ ‖P.ev (s,i) (P.eta (s,j))‖ := by
    simpa only [Nat.add_zero, pow_zero, pow_one, P.ev_eta_self, zero_sub, norm_neg]
      using P.contact_test s 0 i j (P.eta (s,i))
  rw [contactAt, contactAt, Nat.add_zero, le_antisymm (he τ σ) (he σ τ)]

theorem ev_shift_teich (x : ℂ_[p]) (h : ‖x‖ ≤ 1) :
    P.ev (s+d,σ) (P.teich s x) = x^(p.val^d) := by
  exact (P.teich_consistent (P.isTeich_teich s x) s d σ σ).trans
    (congrArg (fun a : ℂ_[p] => a ^ (p.val^d)) (P.ev_teich s σ x h))

theorem ev_shift_xi :
    P.ev (s+d,σ) (P.xi s) = (p.val : ℂ_[p]) - (p.val : ℂ_[p])^(p.val^d) := by
  rw [P.xi_def, map_sub, map_natCast]
  exact congrArg ((p.val : ℂ_[p]) - ·)
    (P.ev_shift_teich s d σ p.val (norm_p_lt_one p ℂ_[p]).le)

theorem norm_cast_diff (n : ℕ) (hn : 1 < n) :
    ‖(p.val : ℂ_[p]) - (p.val : ℂ_[p])^n‖ = ‖(p.val : ℂ_[p])‖ :=
  Fontaine.norm_sub_of_lt (Fontaine.normP_pow_lt hn)

theorem norm_xi_shift (hd : 0 < d) :
    ‖P.ev (s+d,σ) (P.xi s)‖ = ‖(p.val : ℂ_[p])‖ := by
  have hk : 1 < p.val ^ d := one_lt_pow₀ p.prop.one_lt hd.ne'
  exact (congrArg norm (P.ev_shift_xi s d σ)).trans (norm_cast_diff _ hk)

theorem row_total (hd : 0 < d) :
    (∑ τ : K →+* ℂ_[p], P.contactAt s d σ τ) = Real.log p.val := by
  have hn (τ : K →+* ℂ_[p]) (_ : τ ∈ (Finset.univ : Finset (K →+* ℂ_[p]))) :
      ‖P.ev (s+d,σ) (P.eta (s,τ))‖ ≠ 0 := by
    refine norm_ne_zero_iff.mpr (P.ev_eta_ne fun he => ?_)
    have he' : s+d = s := congrArg Prod.fst he
    omega
  unfold contactAt
  rw [Finset.sum_neg_distrib, ← Real.log_prod hn, ← norm_prod, ← map_prod,
    ← P.xi_eq_prod, P.norm_xi_shift s d σ hd, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]),
    norm_algebraMap', Padic.norm_p, Real.log_inv, neg_neg]

variable [LinearOrder (K →+* ℂ_[p])]

theorem discr_total :
    -Real.log ‖(discr K : ℂ_[p])‖ ≤
      ∑ σ : K →+* ℂ_[p], ∑ τ : K →+* ℂ_[p], P.contactAt s 0 σ τ := by
  let L (i j : K →+* ℂ_[p]) := if j < i then P.contactAt s 0 i j else 0
  have he (i j : K →+* ℂ_[p]) : P.contactAt s 0 i j = L i j + L j i := by
    rcases lt_trichotomy i j with h | h | h
    · simp only [L, h, not_lt.mpr h.le, ite_true, ite_false, zero_add, P.contactAt_symm s j i]
    · subst j
      simp [L, P.contactAt_diagonal]
    · simp only [L, h, not_lt.mpr h.le, ite_true, ite_false, add_zero]
  have hp : (∑ i, ∑ j, P.contactAt s 0 i j) = 2 * ∑ i, ∑ j, L i j := by
    calc
      _ = ∑ i, ∑ j, (L i j + L j i) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => he ..
      _ = _ := by
        simp only [Finset.sum_add_distrib, two_mul]
        exact congrArg ((∑ i, ∑ j, L i j) + ·) Finset.sum_comm
  rw [hp]
  have he' : (∑ i, ∑ j, L i j) =
      -∑ i, ∑ j ∈ Finset.univ.filter (· < i), Real.log ‖P.ev (s,i) (P.eta (s,j))‖ := by
    simp only [← Finset.sum_neg_distrib, Finset.sum_filter, L, contactAt, Nat.add_zero, neg_ite, neg_zero]
  rw [he', mul_neg]
  exact neg_le_neg (P.contact_discr s)

end OAI.NumberTheory.Beal.Jets.Prism
end
end FileGBPrism

section FileGBContact
/-!
# 等频和跨频接触

同时右移高低标签，行和和列和均由总质量给出。
等频接触只需对称性及判别式的一个方向。
在圆分素数处，作用于同一底域标签内的完全图给出所需的极化密度。
-/

noncomputable section

namespace Goldbach.Arithmetic.Contact
open Finset

variable {G B C : Type*} [Fintype G]

def mixed (K : G → G → ℝ) (x y : G → ℝ) : ℝ :=
  ∑ g, ∑ h, K g h * (x g * y h)

def spread (K : G → G → ℝ) (x y : G → ℝ) : ℝ :=
  ∑ g, ∑ h, K g h * ((x g - x h) * (y g - y h))

def density (K : G → G → ℝ) : ℝ :=
  (∑ g, ∑ h, K g h) / (Fintype.card G : ℝ)

section Shift
variable [Group G] (K : G → G → ℝ)

def shifted (g h : G) : ℝ :=
  (∑ r : G, K (g*r) (h*r)) / (Fintype.card G : ℝ)

theorem shifted_row (g : G) : (∑ h, shifted K g h) = density K := by
  unfold shifted density
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  calc
    _ = ∑ r : G, ∑ h, K (g*r) h := Finset.sum_congr rfl fun r _ =>
      Fintype.sum_equiv (Equiv.mulRight r) _ _ fun _ => rfl
    _ = _ := Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ => rfl

theorem shifted_col (h : G) : (∑ g, shifted K g h) = density K := by
  unfold shifted density
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  calc
    _ = ∑ r : G, ∑ g, K g (h*r) := Finset.sum_congr rfl fun r _ =>
      Fintype.sum_equiv (Equiv.mulRight r) _ _ fun _ => rfl
    _ = ∑ h, ∑ g, K g h := Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun _ => rfl
    _ = _ := Finset.sum_comm

theorem density_of_rows {t : ℝ} (ht : ∀ g, (∑ h, K g h) = t) :
    density K = t := by
  have hc : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [density, div_eq_iff hc]
  simp_rw [ht]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

theorem shifted_symm (hk : ∀ i j, K i j = K j i) (g h : G) :
    shifted K g h = shifted K h g := by
  unfold shifted
  exact congrArg (fun z : ℝ => z / (Fintype.card G : ℝ))
    (Finset.sum_congr rfl fun _ _ => hk ..)

theorem shifted_zero {g h : G} (hk : ∀ r, K (g*r) (h*r) = 0) :
    shifted K g h = 0 := by simp [shifted, hk]

theorem shifted_le {g h : G} {t : ℝ} (hk : ∀ r, K (g*r) (h*r) ≤ t) :
    shifted K g h ≤ t := by
  have hc : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [shifted, div_le_iff₀ hc]
  refine (Finset.sum_le_sum fun r _ => hk r).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

theorem shifted_nonneg (hk : ∀ g h, 0 ≤ K g h) (g h : G) :
    0 ≤ shifted K g h :=
  div_nonneg (Finset.sum_nonneg fun _ _ => hk ..) (Nat.cast_nonneg _)

/-- 二次费用在平移后的平均正是换核后的费用。 -/
theorem shift_mixed (x y : G → ℝ) :
    mixed (shifted K) x y =
      (∑ r : G, mixed K (fun g => x (g*r⁻¹)) (fun g => y (g*r⁻¹))) /
        (Fintype.card G : ℝ) := by
  unfold mixed shifted
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  congr 1
  conv_lhs =>
    arg 2
    ext g
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  refine Fintype.sum_equiv (Equiv.mulRight r) _ _ fun g => ?_
  refine Fintype.sum_equiv (Equiv.mulRight r) _ _ fun h => ?_
  simp only [Equiv.coe_mulRight, mul_inv_cancel_right]

end Shift

theorem spread_symm (K : G → G → ℝ) (hk : ∀ g h, K g h = K h g) (x y : G → ℝ) :
    spread K x y = 2 * ∑ g, y g * ∑ h, K g h * (x g - x h) := by
  let a g h := K g h * (x g - x h) * y g
  have he : spread K x y = ∑ g, ∑ h, (a g h + a h g) := by
    unfold spread
    apply Finset.sum_congr rfl
    intro g _
    apply Finset.sum_congr rfl
    intro h _
    dsimp only [a]
    rw [hk h g]
    ring
  rw [he]
  simp only [Finset.sum_add_distrib]
  have hs : (∑ g, ∑ h, a h g) = ∑ g, ∑ h, a g h := Finset.sum_comm
  rw [hs, ← two_mul]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  dsimp only [a]
  rw [← Finset.sum_mul, mul_comm]

theorem spread_identity (K : G → G → ℝ) (hk : ∀ g h, K g h = K h g)
    {t : ℝ} (ht : ∀ g, (∑ h, K g h) = t) (x : G → ℝ) :
    spread K x x = 2 * (t * ∑ g, (x g)^2) - 2 * mixed K x x := by
  rw [spread_symm K hk, ← mul_sub]
  congr 1
  rw [mixed, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← ht g, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  ring

theorem spread_le {K Q : G → G → ℝ} (h : ∀ g k, K g k ≤ Q g k) (x : G → ℝ) :
    spread K x x ≤ spread Q x x :=
  Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (h ..) (mul_self_nonneg _)

/-- 等频项只要求平均行和不低于指定的局部判别式质量。 -/
theorem discr_upper [Group G] (K Q : G → G → ℝ)
    (hk : ∀ g h, K g h = K h g) (hq : ∀ g h, shifted K g h ≤ Q g h)
    {d : ℝ} (hd : d ≤ density K) (x : G → ℝ) :
    d / 2 * (∑ g, (x g)^2) - mixed (shifted K) x x / 2 ≤ spread Q x x / 4 := by
  have hn := Finset.sum_nonneg (s := Finset.univ) fun g _ => sq_nonneg (x g)
  have hl := mul_le_mul_of_nonneg_right hd hn
  have hh := spread_le hq x
  rw [spread_identity _ (shifted_symm K hk) (shifted_row K)] at hh
  linarith only [hl, hh]

/-- 将跨频作用移到低端。只需非零项上取值相同。 -/
theorem at_low (K : G → G → ℝ) {t : ℝ}
    (ht : ∀ h, (∑ g, K g h) = t) (x y z : G → ℝ)
    (he : ∀ g h, K g h ≠ 0 → x g = z h) :
    mixed K x y = t * ∑ h, z h * y h := by
  rw [mixed, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← ht h, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases h0 : K g h = 0
  · rw [h0, zero_mul, zero_mul]
  · rw [he g h h0]

theorem at_high (K : G → G → ℝ) {t : ℝ}
    (ht : ∀ g, (∑ h, K g h) = t) (x y z : G → ℝ)
    (he : ∀ g h, K g h ≠ 0 → y h = z g) :
    mixed K x y = t * ∑ g, x g * z g := by
  rw [mixed, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← ht g, Finset.sum_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases h0 : K g h = 0
  · rw [h0, zero_mul, zero_mul]
  · rw [he g h h0]

theorem uniform_on_fiber (K : G → ℝ) (S : Finset G) {c : ℝ}
    (ho : ∀ i ∉ S, K i = 0) (hb : ∀ i ∈ S, K i ≤ c)
    (he : (∑ i, K i) = (S.card : ℝ) * c) :
    ∀ i ∈ S, K i = c := by
  apply (Finset.sum_eq_sum_iff_of_le hb).mp
  have he' : ∑ i ∈ S, K i = ∑ i, K i :=
    Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ho _ hi
  rw [he', he, Finset.sum_const, nsmul_eq_mul]

section Fiber
variable [Fintype B] [Fintype C] [Nonempty C] [DecidableEq B]

def fiber (t : ℝ) (i j : B × C) : ℝ :=
  if i.1 = j.1 then t / (Fintype.card C : ℝ) else 0

def mean (x : B × C → ℝ) (b : B) : ℝ :=
  (∑ r : C, x (b,r)) / (Fintype.card C : ℝ)

omit [Fintype B] [Nonempty C] in
theorem fiber_symm (t : ℝ) (g h : B × C) : fiber t g h = fiber t h g := by
  simp only [fiber, eq_comm]

theorem fiber_action (t : ℝ) (x : B × C → ℝ) (i : B × C) :
    ∑ j, fiber t i j * (x i - x j) = t * (x i - mean x i.1) := by
  have hc : (Fintype.card C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem i.1 (Finset.mem_univ _)]
  · simp only [fiber, if_true]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mean, mul_sub, div_mul_eq_mul_div, mul_left_comm, mul_div_cancel_left₀ _ hc,
      mul_sub, div_mul_eq_mul_div, mul_div_assoc]
  · intro b _ hb
    simp [fiber, Ne.symm hb]

/-- 圆分素数的极化项。 -/
theorem fiber_polar (t : ℝ) (x y : B × C → ℝ) :
    spread (fiber t) x y / 2 = t * ∑ i, y i * (x i - mean x i.1) := by
  rw [spread_symm _ (fiber_symm t), mul_div_cancel_left₀ _ two_ne_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fiber_action, mul_left_comm]

end Fiber
end Goldbach.Arithmetic.Contact
end
end FileGBContact

section FileGBFrobenius
/-!
# 非分歧处所有素数幂的算术 Frobenius

高端标签 g 和低端标签 h 在同一位移有接触时，必有 g=φ^d h。
去掉基带的高端缩放后任一列质量等于 log p。
-/

noncomputable section

namespace OAI.NumberTheory.Beal.Jets.Prism

open NumberField Goldbach.Arithmetic.Contact
open Finset
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] (P : Prism p K)
variable {G : Type*} [Group G] [Fintype G]
variable (e : G ≃ (K →+* ℂ_[p])) (φ : G) (s d : ℕ)

theorem residue_join {x y z : ℂ_[p]} (hx : ‖x - y‖ < 1) (hz : ‖y - z‖ < 1) :
    ‖x - z‖ < 1 := by
  rw [← sub_add_sub_cancel x y z]
  exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt hx hz)

theorem residue_power {x y : ℂ_[p]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (he : ‖x - y‖ < 1) (n : ℕ) : ‖x^n - y^n‖ < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ : ‖x*(x^n-y^n)‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans_lt ih
    have h₂ : ‖(x-y)*y^n‖ < 1 := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hy)).trans_lt he
    rw [show x^(n+1)-y^(n+1)=x*(x^n-y^n)+(x-y)*y^n by rw [pow_succ,pow_succ]; ring]
    exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt h₁ h₂)

omit [Fintype G] in
theorem power_step
    (hf : ∀ g, ∀ x : 𝓞 K, ‖e (φ*g) x - (e g x)^p.val‖ < 1) (g : G) (x : 𝓞 K) :
    ‖e (φ^d*g) x - (e g x)^(p.val^d)‖ < 1 := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' φ, mul_assoc, pow_succ p.val, pow_mul]
    exact residue_join (hf (φ^n*g) x) (residue_power (Fontaine.branch_norm ..)
      (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (Fontaine.branch_norm ..)) ih _)

def indexed (g h : G) : ℝ := P.contactAt s d (e g) (e h)

theorem positions (hu : ‖(discr K : ℂ_[p])‖ = 1)
    (hf : ∀ g, ∀ x : 𝓞 K, ‖e (φ*g) x - (e g x)^p.val‖ < 1)
    {g h : G} (he : P.indexed e s d g h ≠ 0) : g = φ^d * h := by
  apply e.injective
  apply Fontaine.unram_ext hu
  intro x
  refine residue_join (P.contact_support s d (e g) (e h) he x) ?_
  rw [norm_sub_rev]
  exact power_step e φ d hf h x

omit [Group G] in
theorem indexed_row (hd : 0 < d) (g : G) :
    ∑ h, P.indexed e s d g h = Real.log p.val := by
  refine Eq.trans ?_ (P.row_total s d (e g) hd)
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem frob_mixed (hu : ‖(discr K : ℂ_[p])‖ = 1)
    (hf : ∀ g, ∀ x : 𝓞 K, ‖e (φ*g) x - (e g x)^p.val‖ < 1)
    (hd : 0 < d) (x y : G → ℝ) :
    mixed (shifted (P.indexed e s d)) x y =
      Real.log p.val * ∑ h, x (φ^d*h) * y h := by
  refine at_low _ ?_ x y (fun h => x (φ^d*h)) ?_
  · intro h
    rw [shifted_col, density_of_rows _ (P.indexed_row e s d hd)]
  · intro g h he
    apply congrArg x
    by_contra hne
    refine he (shifted_zero _ fun r => ?_)
    by_contra hn
    have hk := P.positions e φ s d hu hf hn
    rw [← mul_assoc] at hk
    exact hne (mul_right_cancel hk)

omit [Group G] in
theorem indexed_discr [LinearOrder (K →+* ℂ_[p])] :
    -Real.log ‖(discr K : ℂ_[p])‖ / (Fintype.card G : ℝ) ≤ Goldbach.Arithmetic.Contact.density (P.indexed e s 0) := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (P.discr_total s).trans_eq ?_
  symm
  exact Fintype.sum_equiv e _ _ fun _ => Fintype.sum_equiv e _ _ fun _ => rfl

theorem indexed_upper [LinearOrder (K →+* ℂ_[p])] (Q : G → G → ℝ)
    (hq : ∀ g h, shifted (P.indexed e s 0) g h ≤ Q g h) (x : G → ℝ) :
    (-Real.log ‖(discr K : ℂ_[p])‖ / (Fintype.card G : ℝ)) / 2 * (∑ g, (x g)^2)
      - mixed (shifted (P.indexed e s 0)) x x / 2 ≤ spread Q x x / 4 :=
  discr_upper _ _ (fun _ _ => P.contactAt_symm s _ _) hq (P.indexed_discr e s) x

/-- 若给定的提升已经满足 d 次同余，直接用该提升，不必先选择一次 Frobenius。 -/
theorem mixed_of_congruence (hu : ‖(discr K : ℂ_[p])‖ = 1)
    (hf : ∀ g, ∀ x : 𝓞 K, ‖e (φ*g) x - (e g x)^(p.val^d)‖ < 1)
    (hd : 0 < d) (x y : G → ℝ) :
    mixed (shifted (P.indexed e s d)) x y =
      Real.log p.val * ∑ h, x (φ*h) * y h := by
  have hpos {g h : G} (he : P.indexed e s d g h ≠ 0) : g = φ*h := by
    apply e.injective
    apply Fontaine.unram_ext hu
    intro z
    refine residue_join (P.contact_support s d (e g) (e h) he z) ?_
    rw [norm_sub_rev]
    exact hf h z
  refine at_low _ ?_ x y (fun h => x (φ*h)) ?_
  · intro h
    rw [shifted_col, density_of_rows _ (P.indexed_row e s d hd)]
  · intro g h he
    apply congrArg x
    by_contra hne
    refine he (shifted_zero _ fun r => ?_)
    by_contra hn
    have hk := hpos hn
    rw [← mul_assoc] at hk
    exact hne (mul_right_cancel hk)

variable [IsGalois ℚ K]

def branchEquiv (σ : K →+* ℂ_[p]) : Gal(K/ℚ) ≃ (K →+* ℂ_[p]) :=
  Equiv.ofBijective (fun g : Gal(K/ℚ) => σ.comp g.toRingHom) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · intro g h he
      ext z
      exact σ.injective (DFunLike.congr_fun he z)
    · rw [Embeddings.card, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank])

theorem branchEquiv_apply (σ : K →+* ℂ_[p]) (g : Gal(K/ℚ)) (z : K) :
    branchEquiv σ g z = σ (g z) := rfl

/-- 任何一个合法的上方素理想和同余提升都给出同向的左乘式。 -/
theorem mixed_at_ideal (σ : K →+* ℂ_[p]) (Q : Ideal (𝓞 K)) (φ : Gal(K/ℚ))
    (hu : ‖(discr K : ℂ_[p])‖ = 1) (hd : 0 < d)
    (hQ : ∀ z : 𝓞 K, z ∈ Q → ‖σ z‖ < 1)
    (hf : ∀ z : 𝓞 K, φ • z - z^(p.val^d) ∈ Q)
    (x y : Gal(K/ℚ) → ℝ) :
    mixed (shifted (P.indexed (branchEquiv σ) s d)) x y =
      Real.log p.val * ∑ h, x (φ*h) * y h := by
  refine P.mixed_of_congruence (branchEquiv σ) φ s d hu ?_ hd x y
  intro g z
  have h := hQ _ (hf (g • z))
  change ‖σ (algebraMap (𝓞 K) K (φ • (g • z) - (g • z)^(p.val^d)))‖ < 1 at h
  rw [map_sub, map_pow, map_sub, map_pow] at h
  exact h

end OAI.NumberTheory.Beal.Jets.Prism
end
end FileGBFrobenius

section FileGBLevels
/-!
# 分离同层接触和各个正幂的接触

槽按层号、标签排列。对角项由核的对称性合并，跨层项有方向。
-/

noncomputable section
namespace Goldbach.Arithmetic.Contact
open Finset

variable {S G : Type} [Fintype S] [Fintype G]
variable [LinearOrder S] [LinearOrder G]

omit [LinearOrder S] [LinearOrder G] in
theorem lex_sum (f : S ×ₗ G → ℝ) :
    ∑ z, f z = ∑ s, ∑ g, f (toLex (s,g)) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv toLex _ f (fun _ => rfl)).symm

theorem half_pairs (K : G → G → ℝ) (hs : ∀ i j, K i j = K j i) (h0 : ∀ i, K i i = 0)
    (x : G → ℝ) :
    (∑ i, ∑ j, if j < i then K i j * (x i * x j) else 0) = mixed K x x / 2 := by
  let F i j := if j < i then K i j * (x i * x j) else 0
  have he (i j) : K i j * (x i * x j) = F i j + F j i := by
    unfold F
    rcases lt_trichotomy j i with h|h|h
    · rw [ite_eq_left h, ite_eq_right h.not_gt, add_zero]
    · subst j
      simp [h0]
    · rw [ite_eq_right h.not_gt, ite_eq_left h, zero_add, hs i j, mul_comm (x i)]
  have hf : mixed K x x = (∑ i, ∑ j, F i j) + ∑ i, ∑ j, F i j := by
    unfold mixed
    simp_rw [he, Finset.sum_add_distrib]
    exact congrArg ((∑ i, ∑ j, F i j) + ·) Finset.sum_comm
  change (∑ i, ∑ j, F i j) = _
  rw [hf,add_self_div_two]

def ordered (f : S ×ₗ G → S ×ₗ G → ℝ) : ℝ :=
  ∑ i, ∑ j ∈ univ.filter (· < i), f i j

def block (f : S ×ₗ G → S ×ₗ G → ℝ) (s u : S) : ℝ :=
  ∑ g, ∑ h, if toLex (u,h) < toLex (s,g) then f (toLex (s,g)) (toLex (u,h)) else 0

theorem block_split (f : S ×ₗ G → S ×ₗ G → ℝ) :
    ordered f = ∑ s, ∑ u, block f s u := by
  rw [ordered,lex_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Finset.sum_filter, lex_sum,block]
  exact Finset.sum_comm

omit [Fintype S] in
theorem block_lt (f : S ×ₗ G → S ×ₗ G → ℝ) {s u : S} (h : u < s) :
    block f s u = ∑ g, ∑ i, f (toLex (s,g)) (toLex (u,i)) := by
  simp [block,Prod.Lex.toLex_lt_toLex,h]

omit [Fintype S] in
theorem block_gt (f : S ×ₗ G → S ×ₗ G → ℝ) {s u : S} (h : s < u) :
    block f s u = 0 := by
  simp [block,Prod.Lex.toLex_lt_toLex,h.not_gt,h.ne']

def levels (K : S → S → G → G → ℝ) (x : S → G → ℝ) (w : S → ℝ) : ℝ :=
  ∑ s, (mixed (K s s) (x s) (x s) / 2 +
    ∑ u ∈ univ.filter (· < s), mixed (K s u) (x s) (x u)) / w s

theorem ordered_eq (f : S ×ₗ G → S ×ₗ G → ℝ)
    (K : S → S → G → G → ℝ) (x : S → G → ℝ) (w : S → ℝ)
    (hs : ∀ s g h, K s s g h = K s s h g) (h0 : ∀ s g, K s s g g = 0)
    (hf : ∀ s u, u ≤ s → ∀ g h,
      f (toLex (s,g)) (toLex (u,h)) = K s u g h * (x s g * x u h) / w s) :
    ordered f = levels K x w := by
  rw [block_split,levels]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.add_sum_erase _ _ (mem_univ s),add_div]
  congr 1
  · rw [block,← half_pairs _ (hs s) (h0 s)]
    simp only [Prod.Lex.toLex_lt_toLex,lt_self_iff_false, true_and, false_or,
      hf s s le_rfl,Finset.sum_div,ite_div,zero_div]
  · rw [Finset.sum_div]
    refine (Finset.sum_subset_zero_on_sdiff ?_ ?_ ?_).symm
    · intro u hu
      exact mem_erase.mpr ⟨(mem_filter.mp hu).2.ne, mem_univ u⟩
    · intro u hu
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hu
      have hn := (mem_erase.mp h₁).1
      have h : s < u := lt_of_le_of_ne (le_of_not_gt (fun hu => h₂ <| mem_filter.mpr ⟨mem_univ _,hu⟩)) hn.symm
      exact block_gt f h
    · intro u hu
      have h := (mem_filter.mp hu).2
      rw [block_lt f h,mixed]
      simp only [hf s u h.le,Finset.sum_div]

omit [LinearOrder G] in
theorem average_levels [Group G] (K : S → S → G → G → ℝ) (x : S → G → ℝ) (w : S → ℝ) :
    levels (fun s u => shifted (K s u)) x w =
      (∑ r : G, levels K (fun s g => x s (g*r⁻¹)) w) / (Fintype.card G:ℝ) := by
  unfold levels
  rw [Finset.sum_comm (s := (univ : Finset G)), Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_div,div_right_comm, Finset.sum_add_distrib]
  congr 1
  rw [add_div]
  congr 1
  · rw [shift_mixed, ← Finset.sum_div,div_right_comm]
  · rw [Finset.sum_comm,Finset.sum_div]
    exact Finset.sum_congr rfl fun u _ => shift_mixed _ _ _

end Goldbach.Arithmetic.Contact
end
end FileGBLevels

section FileGBReadout
/-!
# 从频率表的实际接触还原算术和

列依次为有限层号和群元素。未分歧处任意选择一位和一次算术提升，
同层项全为零，每一个正层差给出对应幂的算术 Frobenius。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open Goldbach.Arithmetic.Contact Finset NumberField

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] (P : Prism p K)
variable {G : Type} [Fintype G] (e : G ≃ (K →+* ℂ_[p]))
variable {N : ℕ}

namespace Prism

def stack (s u : Fin N) : G → G → ℝ :=
  P.indexed e u.val (s.val-u.val)

omit [Fintype G] in
theorem w_stack (s u : Fin N) (hle : u ≤ s) (g h : G) :
    P.w (s.val,e g) (P.eta (u.val,e h)) = P.stack e s u g h / p.val ^ s.val := by
  unfold stack indexed
  have he := P.contactAt_eq u.val (s.val-u.val) (e g) (e h)
  rw [Nat.add_sub_of_le hle] at he
  exact he

omit [Fintype G] in
theorem stack_symm (s : Fin N) (g h : G) : P.stack e s s g h = P.stack e s s h g := by
  simp only [stack,Nat.sub_self,indexed]
  exact P.contactAt_symm ..

omit [Fintype G] in
theorem stack_zero (s : Fin N) (g : G) : P.stack e s s g g = 0 := by
  simp only [stack,Nat.sub_self,indexed,contactAt_diagonal]

omit [Fintype G] in
theorem stack_free (hu : ‖(discr K : ℂ_[p])‖ = 1) (s : Fin N) (g h : G) :
    P.stack e s s g h = 0 := by
  by_cases he : g = h
  · subst h
    exact P.stack_zero e s g
  · rw [stack, Nat.sub_self, indexed, contactAt, Nat.add_zero,
      P.contact_unram hu s (e.injective.ne he), Real.log_one, neg_zero]

variable [Group G] (φ : G)

theorem cross_free (hu : ‖(discr K : ℂ_[p])‖ = 1)
    (hf : ∀ g, ∀ x : 𝓞 K, ‖e (φ*g) x - (e g x)^p.val‖ < 1)
    (s u : Fin N) (hs : u < s) (x y : G → ℝ) :
    mixed (P.stack e s u) x y =
      Real.log p.val * ∑ h, x (φ^(s.val-u.val)*h) * y h := by
  let z := φ^(s.val-u.val)
  have hd : 0 < s.val-u.val := Nat.sub_pos_of_lt hs
  rw [stack, at_high _ (P.indexed_row e _ _ hd) x y (fun g => y (z⁻¹*g)) ?_]
  · congr 1
    symm
    refine Fintype.sum_equiv (Equiv.mulLeft z) _ _ fun h => ?_
    simp only [Equiv.coe_mulLeft,inv_mul_cancel_left,z]
  · intro g h hpos
    rw [P.positions e φ _ _ hu hf hpos, show φ^(s.val-u.val) = z from rfl, inv_mul_cancel_left]

def powers (p : Nat.Primes) (x : Fin N → G → ℝ) : ℝ :=
  ∑ s : Fin N, (∑ u ∈ univ.filter (· < s),
    Real.log p.val * ∑ h, x s (φ^(s.val-u.val)*h) * x u h) / p.val ^ s.val

theorem levels_free (hu : ‖(discr K : ℂ_[p])‖ = 1)
    (hf : ∀ g, ∀ x : 𝓞 K, ‖e (φ*g) x - (e g x)^p.val‖ < 1)
    (x : Fin N → G → ℝ) :
    levels (P.stack e) x (fun s => p.val ^ s.val) = powers φ p x := by
  unfold levels powers
  refine Finset.sum_congr rfl fun s _ => ?_
  have h0 : mixed (P.stack e s s) (x s) (x s) = 0 := by
    simp [mixed,P.stack_free e hu]
  rw [h0,zero_div,zero_add]
  congr 1
  exact Finset.sum_congr rfl fun u h => P.cross_free e φ hu hf s u (mem_filter.mp h).2 _ _

end Prism

namespace Table
variable {D : Type} [LinearOrder G]
variable (T : Table p K D (Fin N ×ₗ G))
variable (q : D → Fin N ×ₗ G → ℕ)

def sample (d : D) (s : Fin N) (g : G) : ℝ := (q d (toLex (s,g)) : ℝ)

theorem pair_levels (d : D)
    (he : ∀ s g, T.pos d (toLex (s,g)) = (s.val,e g)) :
    T.pair P q d = levels (P.stack e) (sample q d) (fun s => p.val ^ s.val) := by
  let f := fun a i => (q d a:ℝ) * ((q d i:ℝ) * P.w (T.pos d a) (P.eta (T.pos d i)))
  change ordered f = _
  refine ordered_eq f _ _ _ (P.stack_symm e) (P.stack_zero e) ?_
  intro s u hu g h
  unfold f sample
  rw [he,he,P.w_stack e s u hu]
  ring

theorem pair_powers [Group G] (φ : G) (hu : ‖(discr K : ℂ_[p])‖ = 1)
    (hf : ∀ g, ∀ x : 𝓞 K, ‖e (φ*g) x - (e g x)^p.val‖ < 1)
    (d : D) (he : ∀ s g, T.pos d (toLex (s,g)) = (s.val,e g)) :
    T.pair P q d = Prism.powers φ p (sample q d) := by
  rw [T.pair_levels P e q d he,P.levels_free e φ hu hf]

end Table
end OAI.NumberTheory.Beal.Jets
end
end FileGBReadout

section FileGBPlace
/-!
# 从底素数上的实际理想和算术提升到逐表读数

使用公开 FinPlace 的规范化绝对值，所有数乘之前先固定上方素理想。
The local embedding follows OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open Goldbach.Arithmetic.Contact Finset NumberField
open OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable {Q : Ideal (𝓞 K)} {φ : Gal(K/ℚ)}

theorem as_place (hp : n.Prime) (hQ : Q ∈ (Ideal.span {(n:ℤ)}).primesOver (𝓞 K)) :
    ∃ v : FinPlace K, v.asIdeal = Q ∧ v.resPrime.val = n := by
  have h0 : Ideal.span {(n:ℤ)} ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.mpr (Int.natCast_ne_zero.mpr hp.ne_zero)
  let v : FinPlace K := ⟨Q,hQ.1,Ideal.ne_bot_of_mem_primesOver h0 hQ⟩
  refine ⟨v,rfl,(v.prime_mem_iff n hp).mp ?_⟩
  have : Q.LiesOver (Ideal.span {(n:ℤ)}) := hQ.2
  have hm := (Q.mem_of_liesOver (Ideal.span {(n:ℤ)}) (n:ℤ)).mp (Ideal.subset_span (by simp))
  simpa using hm

namespace Prism

variable (v : FinPlace K)

def atPlace : K →+* ℂ_[v.resPrime] := (algebraMap _ _).comp v.embedding

theorem norm_atPlace (x : K) : ‖atPlace v x‖ = v.abv x := by
  exact (PadicComplex.norm_extends v.resPrime.val (v.embedding x)).trans (v.norm_embedding x)

theorem norm_atPlace_int (a : ℤ) : ‖(a:ℂ_[v.resPrime])‖ = v.abv a := by
  simpa using norm_atPlace v (a:K)

theorem norm_atPlace_nat (a : ℕ) : ‖(a:ℂ_[v.resPrime])‖ = v.abv a := by
  simpa using norm_atPlace v (a:K)

theorem unit_place (hd : ¬ (v.resPrime.val:ℤ) ∣ discr K) :
    ‖(discr K:ℂ_[v.resPrime])‖ = 1 := by
  rw [norm_atPlace_int]
  simpa using (v.abv_eq_one_iff (discr K : 𝓞 K)).mpr (by rwa [v.intCast_mem])

theorem residue_place (hf : IsArithFrobAt ℤ φ v.asIdeal) (x : 𝓞 K) :
    ‖atPlace v (φ x) - atPlace v x ^ v.resPrime.val‖ < 1 := by
  have hx := hf x
  rw [← Ideal.absNorm_eq_natCard] at hx
  rw [← map_pow, ← map_sub, norm_atPlace]
  exact (v.abv_lt_one_iff (φ • x - x ^ v.resPrime.val)).mpr hx

variable [IsGalois ℚ K]

theorem frob_place (hf : IsArithFrobAt ℤ φ v.asIdeal) (g : Gal(K/ℚ)) (x : 𝓞 K) :
    ‖branchEquiv (atPlace v) (φ*g) x -
      (branchEquiv (atPlace v) g x)^v.resPrime.val‖ < 1 :=
  residue_place v hf (g • x)

end Prism

namespace Table
open Prism

variable (v : FinPlace K) [IsGalois ℚ K] [LinearOrder Gal(K/ℚ)]
variable {N : ℕ} {D : Type} [Fintype D] (P : Prism v.resPrime K)
variable (T : Table v.resPrime K D (Fin N ×ₗ Gal(K/ℚ)))
variable (q : D → Fin N ×ₗ Gal(K/ℚ) → ℕ)

theorem cross_place (hd : ¬ (v.resPrime.val:ℤ) ∣ discr K)
    (hf : IsArithFrobAt ℤ φ v.asIdeal)
    (he : ∀ d s g, T.pos d (toLex (s,g)) = (s.val,branchEquiv (atPlace v) g)) :
    T.cross P q =
      ∑ d, (T.band d).width * powers φ v.resPrime (sample q d) := by
  unfold cross
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [T.pair_powers P (branchEquiv (atPlace v)) q φ (unit_place v hd)
    (frob_place v hf) d (he d)]

end Table
end OAI.NumberTheory.Beal.Jets
end
end FileGBPlace

section FileGBRealize
/-!
# 正尺度上的任意阶读数

局部棱镜先于精度选取。叶片采用与接触表一致的群标签。
门运算把两个输入阶数相加，零阶也包括在内。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField Finset
open ProbeCalculus.BProbe
open OAI.NumberTheory.Transcendence.Arith Profile

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Frame L.series P b} {x y : W.Val (fun _ => 𝓞 K)}
variable {C : Cut} {D A : Type}

theorem simultaneous [Profiles] (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ P : ∀ v : FinPlace K, Prism v.resPrime K, ∀ v, Available v (P v) :=
  ⟨fun v => (lower K (prisms K) v).choose,fun v => (lower K (prisms K) v).choose_spec⟩

theorem all_places (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ P : ∀ v : FinPlace K, Prism v.resPrime K, ∀ v, Available v (P v) := by
  let _ : Cone.Costs := Cone.costs
  let _ : Bose := bose
  let _ : Profiles := profiles
  exact simultaneous K

theorem Table.sized [Finite D] [Finite A]
    (G : Table v.resPrime K D A) {H : ℝ} (hH : 0 ≤ H) (r : ℕ) :
    ∃ b, G.fits b H ∧ G.legal b ∧ 2*r ≤ b.n := by
  obtain ⟨E,hE⟩ := (Set.finite_range fun d => (G.band d).hi * H).bddAbove
  obtain ⟨m,hm⟩ := (Set.finite_range fun i : D × A => (G.pos i.1 i.2).1).bddAbove
  obtain ⟨b,he,hs,hn⟩ := exists_budget v.resPrime E m (2*r)
  exact ⟨b,⟨hH,fun d => (hE ⟨d,rfl⟩).trans he⟩,fun d a => (hm ⟨(d,a),rfl⟩).trans hs,hn⟩

theorem choose_ready (h : Available v P) (L : ScaledModel v κ) (hk : 0 < κ)
    (b : Budget v.resPrime) : ∃ T : Frame L.series P b, Ready T := by
  obtain ⟨T,ht⟩ := h L hk b
  exact ⟨T,hk,ht⟩

theorem Prism.same_emb [IsGalois ℚ K] (v : FinPlace K) (g : Gal(K/ℚ)) :
    Prism.branchEquiv (Prism.atPlace v) g = emb v g⁻¹ := by
  ext x
  rw [Prism.branchEquiv_apply,emb_apply,inv_inv]
  rfl

theorem Ready.marker [Profiles] [IsGalois ℚ K] (hr : Ready T)
    {s : ℕ} (hs : s ≤ b.shifts) {g : Gal(K/ℚ)} {f : ℝ → ℝ} {q : Strip b}
    (hx : L.RealizesProfile W C f (g • x)) (hw : Window 0 f)
    (he : ∀ r, 0 < r → q r ≤ f (freq v κ s*r)) :
    W.Supplies C (T.jet C.J (s,Prism.branchEquiv (Prism.atPlace v) g) 1 q) (T.push W x) := by
  rw [Prism.same_emb]
  exact hr.of_realizesProfile hs (by rw [inv_inv]; exact hx) hw he

theorem Frame.product_order {s : Slot v.resPrime K} {a : Angle} {f g k : Strip b}
    {m n : ℕ} (hs : s.1 ≤ b.shifts) (hmn : 2*(m+n) ≤ b.n)
    (hf : Strip.Gate a f ⊥ k) (hg : Strip.Gate a ⊥ g k)
    (hx : W.Supplies (.full a.left) (T.jet a.left s m f) (T.push W x))
    (hy : W.Supplies (.full a.right) (T.jet a.right s n g) (T.push W y)) :
    W.Has ((T.jet a.mid s (m+n) k).raw.focus a.all 0) (T.push W (x*y)) := by
  rw [map_mul]
  exact T.gate_sum hs hmn hf hg (World.supplies_full.mp hx) (World.supplies_full.mp hy)

variable {n : ℕ} [NeZero n]

theorem Frame.from_literal (hn : v.resPrime.val ^ b.n ∣ n)
    {Q : BProbe L.series C.J T.X} {d : ℝ} (ht : W.HasTapMod C d 0 x)
    (h : W.Supplies C Q (T.push W x)) :
    W.Supplies C (T.liftProbe C.J hn Q) (fun i w => modO n (x i w)) := by
  unfold Frame.liftProbe
  refine World.supplies_pull.mpr ⟨?_,?_⟩
  · exact World.supplies_bot.mpr (World.has_tap.mpr ⟨ht.typed.map _,ht.floor.map _⟩)
  · simp_rw [down_modO]
    exact Frame.supply_lit ht.typed ht.floor h

theorem Table.from_cells [Fintype D] [Fintype A] (G : Table v.resPrime K D A)
    (hn : v.resPrime.val ^ b.n ∣ n) (q : D → A → ℕ) (H : ℝ) {d : ℝ}
    (ht : W.HasTapMod C d 0 x)
    (h : ∀ i j, W.Supplies C (T.jet C.J (G.pos i j) (q i j) (G.rect b H i)) (T.push W x)) :
    W.Supplies C (G.bundle T C.J hn q H) (fun i w => modO n (x i w)) := by
  rw [G.bundle_entries,World.supplies_finset_sup
    (World.supplies_bot.mpr (World.has_tap.mpr ⟨ht.typed.map _,ht.floor.map _⟩))]
  exact fun i _ => Frame.from_literal hn ht (h i.1 i.2)

end OAI.NumberTheory.Beal.Jets
end
end FileGBRealize

section FileHeckeOrbit
/-!
SPDX-License-Identifier: Apache-2.0

# 同一循环族上的两个 Frobenius 权

改写已合入 B05 的 PrimesSelect 中 Primes.frobExpansion 与 frobZeta。
来源 OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1，公开移植的
版本和摘要见 zeros/complete_imports.tsv。关键是先固定全部字符，再变动所选元素。
-/

noncomputable section

open Finset Filter Module NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.Transcendence Arith Local PeriodRelations.Frobenius Chebotarev.Abelian
open Arith.Prime.PIT (ones)
open scoped Classical

namespace Goldbach.Cubic.HeckeFamily

/-- 在恒等嵌入下，完全分裂的质量乘域次数等于一次素位数，允许有限个例外。 -/
theorem identity_mass (M : Type) [Field M] [NumberField M] [IsGalois ℚ M] :
    ∀ᶠ p : Nat.Primes in cofinite,
      (finrank ℚ M : ℂ) * (Primes.mass (1 : Gal(M/ℚ)) p : ℂ) = (ones M p).card := by
  let := Fintype.ofFinite Gal(M/ℚ)
  let C (u : Gal(M/ℚ)) : ℂ := if u = 1 then 1 else 0
  have hid (u : Gal(M/ℚ)) : (∀ x, u (RingHom.id M x) = RingHom.id M x) ↔ u = 1 := by
    refine ⟨fun hu => AlgEquiv.ext hu, ?_⟩
    rintro rfl x
    rfl
  have hsum := eventually_sum_ones (RingHom.id M) C (fun _ => 1)
    (Eventually.of_forall fun _ v _ u hu => by
      simp only [C, ← hid u, hu.fixes_iff (RingHom.id M)])
  filter_upwards [hsum] with p hp
  simpa [C] using hp.symm

section Cyclic

local instance (priority := high) orbitModule.{u, v} :
    {R : Type u} → {A : Type v} → {x : CommSemiring R} → {y : Semiring A} →
      [Algebra R A] → Module R A := @Algebra.toModule

/-- 权为 g 的展开和权为 1 的展开使用同一族。第二个展开不再有字符系数。 -/
theorem same_family (K : IntermediateField ℚ ℂ) [NumberField K] [IsGalois ℚ K]
    (g : Gal(K/ℚ)) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L)
      (I : Type) (_ : Fintype I) (χ : I → CFT.Hecke L) (c : I → ℂ),
      (∑ i, if χ i = 1 then c i else 0) = 1 ∧
      (∀ᶠ p : Nat.Primes in cofinite,
        ∑ i, c i * CharacterSums.weight (χ i) p = finrank ℚ K * (Primes.mass g p : ℂ)) ∧
      (∀ᶠ p : Nat.Primes in cofinite,
        ∑ i, CharacterSums.weight (χ i) p = (ones K p).card) := by
  have := classFieldTheory
  obtain ⟨L, h, hL, hc, x, hx⟩ := abelian_subextension g
  let := incAlg h
  have : IsGalois L K := IsGalois.tower_top_of_isGalois ℚ _ _
  have : (GKrel L K).Normal := (normal_GKrel_iff h).mpr inferInstance
  have ho : IsOpen ((restrictRel h).ker : Set (GK L)) := by
    rw [ker_restrictRel]
    exact isOpen_GKrel
  have := finite_dual Gal(K/L)
  let := Fintype.ofFinite (Gal(K/L) →* (↥qbar)ˣ)
  let χ := ψ (restrictRel h) ho
  -- χ 固定在量词外，恒等元与指定元素只影响取值系数。
  have selectWeight (y : Gal(K/L)) (u : Gal(K/ℚ)) (hy : y.restrictScalars ℚ = u) :
      ∀ᶠ p : Nat.Primes in cofinite,
        ∑ i, eval i y⁻¹ * CharacterSums.weight (χ i) p = finrank ℚ K * (Primes.mass u p : ℂ) := by
    let c := (eval · y⁻¹)
    let C (g' : Gal(K/ℚ)) : ℂ := if g' = u then (Nat.card Gal(K/L) : ℂ) else 0
    let W u := ∑ i, c i * ((χ i).euler u : ℂ)
    have hloc : ∀ᶠ p : Nat.Primes in cofinite,
        ∀ v ∈ pPlaces K p.val, ∀ g', IsFrob v g' →
          C g' = if (v.comap (inc h)).f = 1 then W (v.comap (inc h)) else 0 := by
      have hu := eventually_all.mpr (fun i => (χ i).eventually_unramified)
      filter_upwards [((eventually_cofinite.mp hu).image FinPlace.resPrime).compl_mem_cofinite]
        with p hp v hv g' hg
      split
      · rename_i hf
        have huv : ∀ i, (χ i).Unramified (v.comap (inc h)) :=
          of_not_not fun hn => hp ⟨_, hn, by simp [mem_pPlaces_iff.mp hv]⟩
        obtain ⟨σ, hσ, rfl⟩ := hg.lift h hf
        dsimp only [W, χ, c, C]
        rw [local_sum _ ho _ _ huv σ hσ, ← hy,
          (AlgEquiv.restrictScalars_injective ℚ).eq_iff, inv_eq_iff_eq_inv]
      · rename_i hf
        refine ite_eq_right ?_
        rintro rfl
        exact hf ((hg.fixes_iff _).mp (by rw [← hy]; exact y.commutes))
    let := Fintype.ofFinite Gal(K/ℚ)
    filter_upwards [eventually_sum_ones _ C W hloc] with p hp
    simp only [CharacterSums.weight, mul_sum]
    rw [sum_comm, hp, ← finrank_mul_finrank ℚ L K, ← IsGalois.card_aut_eq_finrank L K]
    simp [C, mul_assoc]
  refine ⟨L, hL, _, inferInstance, χ, (eval · x⁻¹), ?_, selectWeight x g hx, ?_⟩
  · simp [χ, ψ_eq_one _ (restrictRel_surjective h) ho, eval]
  have hident := selectWeight 1 1 (AlgEquiv.ext fun _ => rfl)
  filter_upwards [hident, identity_mass K] with p hp he
  simpa only [inv_one, map_one, one_mul] using hp.trans he

end Cyclic

/-- 比较同一 Dirichlet 系数的留数。阶取带符号整数，在 1 点也成立。 -/
theorem sum_orders {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    {I : Type} [Fintype I] (χ : I → CFT.Hecke L)
    (hone : ∀ᶠ p : Nat.Primes in cofinite,
      ∑ i, CharacterSums.weight (χ i) p = (ones K p).card)
    {G : ℂ → ℂ} (hG : IsContinuation K G) {s : ℂ} (hs : 1 / 2 < s.re) :
    ∑ i, (meromorphicOrderAt ((χ i).L ∅) s).untop₀ =
      (meromorphicOrderAt (meromorphicZeta G) s).untop₀ := by
  have ht := HasResidues.sum (t := univ) (fun i _ => hecke_hasResidues (χ i))
  have he : (fun p => ∑ i, CharacterSums.weight (χ i) p * dLog p) =ᶠ[cofinite]
      (fun p => ((ones K p).card : ℂ) * dLog p) := by
    filter_upwards [hone] with p hp
    rw [← Finset.sum_mul, hp]
  have h := (ht.congr_cofinite he).unique (zeta_hasResidues hG) hs
  simpa only [Finset.sum_neg_distrib, ← Int.cast_sum, neg_inj, Int.cast_inj] using h

end Goldbach.Cubic.HeckeFamily
end
end FileHeckeOrbit

section FileHeckeFree
/-!
SPDX-License-Identifier: Apache-2.0

# 同族中每个 Hecke 函数的整正则化

使用已合入的 AlpogeExtendedRiemannHypothesis 和 B05 的平凡特征公式、
留数与正规形。s = 1 单独处理，在其他点用一份全体字符的无权阶和。
出处及公开依赖摘要见 zeros/HECKE.md、zeros/complete_imports.tsv。
-/

noncomputable section

open Finset Filter Module NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Arith PeriodRelations.Frobenius
open scoped Classical

namespace Goldbach.Cubic.HeckeFamily

open Arith.Prime.PIT (ones)

local instance heckeTheory : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

/-- 固定公开 ERH 给出的整函数。仅平凡特征需要用它替换极点值。 -/
private def removed (K : Type) [Field K] [NumberField K] : ℂ → ℂ :=
  Classical.choose (Conjectures.Goldbach.AlpogeExtendedRiemannHypothesis K)

private theorem removed_spec (K : Type) [Field K] [NumberField K] :
    IsContinuation K (removed K) ∧ ∀ s : ℂ, 1 / 2 < s.re → removed K s ≠ 0 := by
  obtain ⟨ha, hv, hloc⟩ :=
    Classical.choose_spec (Conjectures.Goldbach.AlpogeExtendedRiemannHypothesis K)
  have hfree (s : ℂ) (hs : 1 / 2 < s.re) : removed K s ≠ 0 :=
    fun hz => hs.ne' (hloc s (by linarith) hz)
  exact ⟨⟨ha, hfree 1 (by norm_num), hv⟩, hfree⟩

/-- 在 1 以外，每项的阶非负，而无权阶和为零。 -/
theorem member_nonzero {I : Type} [Fintype I] (χ : I → CFT.Hecke L)
    (hone : ∀ᶠ p : Nat.Primes in cofinite,
      ∑ i, CharacterSums.weight (χ i) p = (ones K p).card)
    (i : I) {s : ℂ} (hs : 1 / 2 < s.re) (hne : s ≠ 1) :
    CharacterSums.L (χ i) s ≠ 0 := by
  obtain ⟨hG, hfree⟩ := removed_spec K
  have hζ : meromorphicOrderAt (meromorphicZeta (removed K)) s = 0 :=
    (hG.meromorphicNFAt s).meromorphicOrderAt_eq_zero_iff.mpr
      (fun hz => hfree s hs ((meromorphicZeta_zero_iff hne).mp hz))
  have total : ∑ j, -CharacterSums.res (χ j) s = 0 := by
    simpa [CharacterSums.res, CharacterSums.L, hζ] using sum_orders χ hone hG hs
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j (_ : j ∈ univ) => neg_nonneg.mpr (CharacterSums.res_nonpos (χ j) hne))).mp
      total i (mem_univ i)
  have ho : meromorphicOrderAt (CharacterSums.L (χ i)) s = 0 := by
    rw [CharacterSums.order_eq, hi, WithTop.coe_zero]
  exact ((χ i).L_meromorphicNFAt ∅ s).meromorphicOrderAt_eq_zero_iff.mp ho

/-- 同一字符总是选取同一个整函数，与选择哪一个 Frobenius 元素无关。 -/
def regularized (χ : CFT.Hecke L) : ℂ → ℂ :=
  if χ = 1 then removed L else CharacterSums.L χ

theorem regularized_entire (χ : CFT.Hecke L) : Differentiable ℂ (regularized χ) := by
  by_cases h : χ = 1
  · rw [regularized, if_pos h]
    exact (removed_spec L).1.entire
  rw [regularized, if_neg h]
  exact fun s => (χ.L_analyticAt ∅ (s := s) (fun h' => (h h').elim)).differentiableAt

theorem regularized_right (χ : CFT.Hecke L) (s : ℂ) (hs : 1 < s.re) :
    regularized χ s = (if χ = 1 then s - 1 else 1) * CharacterSums.L χ s := by
  by_cases h : χ = 1
  · subst χ
    rw [regularized, if_pos rfl, if_pos rfl, CharacterSums.L,
      trivialL_eq_dedekindZeta L hs, (removed_spec L).1.eqOn _ hs]
  rw [regularized, if_neg h, if_neg h, one_mul]

/-- 平凡特征在 1 的值由延拓决定；非平凡特征在 1 的阶由 L_order_one 给出。 -/
theorem regularized_nonzero {I : Type} [Fintype I] (χ : I → CFT.Hecke L)
    (hone : ∀ᶠ p : Nat.Primes in cofinite,
      ∑ i, CharacterSums.weight (χ i) p = (ones K p).card)
    (i : I) (s : ℂ) (hs : 1 / 2 < s.re) : regularized (χ i) s ≠ 0 := by
  by_cases h : χ i = 1
  · rw [regularized, if_pos h]
    exact (removed_spec L).2 s hs
  rw [regularized, if_neg h]
  rcases eq_or_ne s 1 with rfl | hne
  · apply ((χ i).L_meromorphicNFAt ∅ 1).meromorphicOrderAt_eq_zero_iff.mp
    rw [CFT.Hecke.L_order_one, if_neg h]
  exact member_nonzero χ hone i hs hne

/-- 复子域版本。见证取 regularized，右侧保持 CharacterSums.L 的原始规范。 -/
theorem frobExpansion_subfield (M : IntermediateField ℚ ℂ) [NumberField M] [IsGalois ℚ M] (g : Gal(M/ℚ)) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L)
      (I : Type) (_ : Fintype I) (χ : I → CFT.Hecke L) (c : I → ℂ) (Z : I → ℂ → ℂ),
      (∑ i, if χ i = 1 then c i else 0) = 1 ∧
      (∀ᶠ p : Nat.Primes in cofinite,
        ∑ i, c i * CharacterSums.weight (χ i) p = finrank ℚ M * (Primes.mass g p : ℂ)) ∧
      ∀ i, (∀ s : ℂ, 0 < s.re → AnalyticAt ℂ (Z i) s) ∧
        (∀ s : ℂ, 1 < s.re → Z i s = (if χ i = 1 then s - 1 else 1) * CharacterSums.L (χ i) s) ∧
        (∀ s : ℂ, 1 / 2 < s.re → Z i s ≠ 0) := by
  obtain ⟨L, hL, I, hI, χ, c, hc, hp, hone⟩ := same_family M g
  exact ⟨L, hL, I, hI, χ, c, fun i => regularized (χ i), hc, hp, fun i =>
    ⟨fun s _ => (regularized_entire _).analyticAt s, regularized_right _,
      regularized_nonzero χ hone i⟩⟩

end Goldbach.Cubic.HeckeFamily
end
end FileHeckeFree

section FileHeckeFamily
/-!
SPDX-License-Identifier: Apache-2.0

# 把同一个循环 Hecke 族搬回任意有限 Galois 数域

使用已合入 B05 的有限素位与 Primes.mass，沿数域同构逐个素位搬运，
保留全部素数上的算术 Frobenius 约定与局部权重。源版本见 zeros/HECKE.md。
-/

noncomputable section

open Finset Filter Module NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Arith PeriodRelations.Frobenius
open scoped Classical

namespace Goldbach.Cubic.HeckeFamily

open Arith.Prime.PIT (ones)

section Transport

variable {M K : Type} [Field M] [NumberField M] [Field K] [NumberField K]

/-- 同构反向搬运素位，两个复合都由 comap 的函子性给出。 -/
private def pull (e : M ≃+* K) : FinPlace K ≃ FinPlace M where
  toFun v := v.comap e.toRingHom
  invFun w := w.comap e.symm.toRingHom
  left_inv v := by
    change (v.comap e.toRingHom).comap e.symm.toRingHom = v
    rw [← FinPlace.comap_comp, e.toRingHom_comp_symm_toRingHom, FinPlace.comap_id]
  right_inv w := by
    change (w.comap e.symm.toRingHom).comap e.toRingHom = w
    rw [← FinPlace.comap_comp, e.symm_toRingHom_comp_toRingHom, FinPlace.comap_id]

private theorem ramification (e : M ≃+* K) (v : FinPlace K) :
    (pull e v).e = v.e := by
  have h := FinPlace.e_eq (w := v) (i := e.toRingHom) rfl
  rw [FinPlace.relE_equiv, mul_one] at h
  exact h.symm

private theorem inertia (e : M ≃+* K) (v : FinPlace K) :
    (pull e v).f = v.f := by
  have h := FinPlace.f_eq (w := v) (i := e.toRingHom) rfl
  rw [FinPlace.relF_equiv, mul_one] at h
  exact h.symm

/-- 若 e 交织 g 与 h，则 h 的素位拉回后为 g 的素位。 -/
private theorem pull_frob (e : M ≃ₐ[ℚ] K) {g : Gal(M/ℚ)} {h : Gal(K/ℚ)}
    (he : ∀ x, e (g x) = h (e x)) {v : FinPlace K} (hv : Primes.IsFrob v h) :
    Primes.IsFrob (pull e.toRingEquiv v) g := by
  refine ⟨(ramification e.toRingEquiv v).trans hv.1, fun x => ?_⟩
  let f := e.toRingEquiv.toRingHom
  change g • x - x ^ (v.comap f).resPrime.val ∈ (v.comap f).asIdeal
  rw [FinPlace.resPrime_comap, FinPlace.mem_comap_asIdeal, map_sub, map_pow]
  have hg : RingOfIntegers.mapRingHom f (g • x) =
      h • RingOfIntegers.mapRingHom f x := Subtype.ext (he (x : M))
  rw [hg]
  exact hv.2 (RingOfIntegers.mapRingHom f x)

/-- 质量逐素数相等，不增加新的有限例外集。 -/
theorem mass_equiv (e : M ≃ₐ[ℚ] K) {g : Gal(M/ℚ)} {h : Gal(K/ℚ)}
    (he : ∀ x, e (g x) = h (e x)) (p : Nat.Primes) :
    Primes.mass h p = Primes.mass g p := by
  have hr (y : K) : e.symm (h y) = g (e.symm y) := by
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  unfold Primes.mass
  refine Finset.sum_equiv (pull e.toRingEquiv) ?_ ?_
  · intro v
    have hp : (pull e.toRingEquiv v).resPrime = v.resPrime :=
      FinPlace.resPrime_comap e.toRingEquiv.toRingHom v
    rw [Primes.mem_frobPlaces, Primes.mem_frobPlaces, hp]
    refine and_congr_right fun _ => ⟨pull_frob e he, fun hv => ?_⟩
    have hback := pull_frob e.symm hr hv
    change Primes.IsFrob ((pull e.toRingEquiv).symm (pull e.toRingEquiv v)) h at hback
    rwa [Equiv.symm_apply_apply] at hback
  · intro v _
    simp only [FinPlace.place, Place.weight, Place.deg_fin, FinPlace.deg,
      ramification, inertia, e.toLinearEquiv.finrank_eq]

end Transport

/-- 加权与无权公式都针对原始 M。后者可直接传给 sum_orders。 -/
theorem same_family_of_galois (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]
    (g : Gal(M/ℚ)) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L)
      (I : Type) (_ : Fintype I) (χ : I → CFT.Hecke L) (c : I → ℂ),
      (∑ i, if χ i = 1 then c i else 0) = 1 ∧
      (∀ᶠ p : Nat.Primes in cofinite,
        ∑ i, c i * CharacterSums.weight (χ i) p = finrank ℚ M * (Primes.mass g p : ℂ)) ∧
      (∀ᶠ p : Nat.Primes in cofinite,
        ∑ i, CharacterSums.weight (χ i) p = (ones M p).card) := by
  let ι : M →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let K := ι.fieldRange
  let e : M ≃ₐ[ℚ] K := ι.equivFieldRange
  have : NumberField K := NumberField.of_ringEquiv _ _ e.toRingEquiv
  have : IsGalois ℚ K := IsGalois.of_algEquiv e
  let h : Gal(K/ℚ) := (e.symm.trans g).trans e
  have he (x : M) : e (g x) = h (e x) := by
    change e (g x) = e (g (e.symm (e x)))
    rw [e.symm_apply_apply]
  obtain ⟨L, hL, I, hI, χ, c, hc, hp, hone⟩ := same_family K h
  refine ⟨L, hL, I, hI, χ, c, hc, ?_, ?_⟩
  · filter_upwards [hp] with p hval
    rw [hval, mass_equiv e he, e.toLinearEquiv.finrank_eq]
  · filter_upwards [hone, identity_mass K, identity_mass M] with p hw hK hM
    have hm := mass_equiv e (g := 1) (h := 1) (fun _ => rfl) p
    rw [hw, ← hK, ← hM, hm, e.toLinearEquiv.finrank_eq]

/-- 全称接口，见证在整个复平面上可微，右侧公式完全保留原归一化。 -/
theorem frobExpansion_entire (M : Type) [Field M] [NumberField M] [IsGalois ℚ M] (g : Gal(M/ℚ)) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L)
      (I : Type) (_ : Fintype I) (χ : I → CFT.Hecke L) (c : I → ℂ) (Z : I → ℂ → ℂ),
      (∑ i, if χ i = 1 then c i else 0) = 1 ∧
      (∀ᶠ p : Nat.Primes in cofinite,
        ∑ i, c i * CharacterSums.weight (χ i) p = finrank ℚ M * (Primes.mass g p : ℂ)) ∧
      ∀ i, Differentiable ℂ (Z i) ∧
        (∀ s : ℂ, 1 < s.re → Z i s = (if χ i = 1 then s - 1 else 1) * CharacterSums.L (χ i) s) ∧
        (∀ s : ℂ, 1 / 2 < s.re → Z i s ≠ 0) := by
  obtain ⟨L, hL, I, hI, χ, c, hc, hp, hone⟩ := same_family_of_galois M g
  exact ⟨L, hL, I, hI, χ, c, fun i => regularized (χ i), hc, hp, fun i =>
    ⟨regularized_entire _, regularized_right _, regularized_nonzero χ hone i⟩⟩

/-- 与右半平面增长、圆盘及 Euler 系数三个下游接口同形。 -/
theorem frobExpansion (M : Type) [Field M] [NumberField M] [IsGalois ℚ M] (g : Gal(M/ℚ)) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L)
      (I : Type) (_ : Fintype I) (χ : I → CFT.Hecke L) (c : I → ℂ) (Z : I → ℂ → ℂ),
      (∑ i, if χ i = 1 then c i else 0) = 1 ∧
      (∀ᶠ p : Nat.Primes in cofinite,
        ∑ i, c i * CharacterSums.weight (χ i) p = finrank ℚ M * (Primes.mass g p : ℂ)) ∧
      ∀ i, (∀ s : ℂ, 0 < s.re → AnalyticAt ℂ (Z i) s) ∧
        (∀ s : ℂ, 1 < s.re → Z i s = (if χ i = 1 then s - 1 else 1) * CharacterSums.L (χ i) s) ∧
        (∀ s : ℂ, 1 / 2 < s.re → Z i s ≠ 0) := by
  obtain ⟨L, hL, I, hI, χ, c, Z, hc, hp, hZ⟩ := frobExpansion_entire M g
  exact ⟨L, hL, I, hI, χ, c, Z, hc, hp, fun i =>
    ⟨fun s _ => (hZ i).1.analyticAt s, (hZ i).2⟩⟩

end Goldbach.Cubic.HeckeFamily
end
end FileHeckeFamily

section FileHeckeTate
/-!
Closed-strip control of the twice-centred Tate transform.

Source: Goldbach-Proofs contributors, OaiDec12B05ExtendedRiemannHypothesis,
ArithThesis2 (Tate.Pair.center_integrable, zeta_centered) and ArithThesis3
(Test.zetaPair, standard test, L_eq_arch_mul_Z), public index review0437.
The majorant uses the same two functions for the entire strip.
-/

noncomputable section
open Filter MeasureTheory Set NumberField
open scoped Classical Topology
open OAI.NumberTheory.Transcendence.Arith
open CFT Idele Thesis Thesis.Tate

namespace Goldbach.Cubic.HeckeGrowth
variable {K : Type*} [Field K] [NumberField K]

/-- The auxiliary exponential denominator, with no dependence on the field. -/
def divisor (s : ℂ) := (1 - Complex.exp (-s)) * (1 - Complex.exp (1-s))

/-- Both normalizations are admitted, including the removable value at 1. -/
def pole (ψ : Hecke K) (s : ℂ) : ℂ := if ψ = 1 then s - 1 else 1

def Matches (ψ : Hecke K) (F : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 1 < s.re → F s = pole ψ s * ψ.L ∅ s

theorem pole_analytic (ψ : Hecke K) (s : ℂ) : AnalyticAt ℂ (pole ψ) s := by
  unfold pole
  by_cases h : ψ = 1
  · simpa only [h,ite_true] using
      (show AnalyticAt ℂ (fun z : ℂ => z-1) s from analyticAt_id.sub analyticAt_const)
  · simpa only [h,ite_false] using
      (show AnalyticAt ℂ (fun _ : ℂ => (1:ℂ)) s from analyticAt_const)

theorem centered_bound (ψ : Hecke K) {f g : Idele K → ℂ}
    (h : ZetaPair f g) (a : Idele K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℂ, -5 ≤ s.re → s.re ≤ 5 →
      ‖Tate.zeta (Tate.centered f a) ψ s‖ ≤ M := by
  obtain ⟨_, _, hp⟩ := h.pair
  have hi (s : ℂ) : Integrable (twist (Tate.centered f a) ψ s) (classSlice K) :=
    (hp.centered a).center_integrable ψ (h.left.centered _) (h.right.centered _) s
  let f₀ := Tate.centered f a
  let major := fun t => ‖twist f₀ ψ (5:ℂ) t‖ + ‖twist f₀ ψ (-5:ℂ) t‖
  have hm : Integrable major (classSlice K) := (hi 5).norm.add (hi (-5)).norm
  have hpos (t : Idele K) : 0 ≤ major t := add_nonneg (norm_nonneg _) (norm_nonneg _)
  refine ⟨∫ t, major t ∂classSlice K, integral_nonneg hpos, ?_⟩
  intro s hlo hhi
  change ‖∫ t, twist f₀ ψ s t ∂classSlice K‖ ≤ _
  refine norm_integral_le_of_norm_le hm (.of_forall fun t => ?_)
  simp only [major, twist, norm_mul, Hecke.norm_zetaTwist, Complex.neg_re, ← mul_add]
  rw [show (5:ℂ).re = 5 by norm_num]
  have ht := moduleCharacter_pos t
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rcases le_total 1 (moduleCharacter t) with ht' | ht'
  · exact le_add_of_le_of_nonneg
      (Real.rpow_le_rpow_of_exponent_le ht' hhi) (by positivity)
  · exact le_add_of_nonneg_of_le (by positivity)
      (Real.rpow_le_rpow_of_exponent_ge ht ht' hlo)

theorem divisor_analytic (s : ℂ) : AnalyticAt ℂ divisor s := by
  have h : Differentiable ℂ divisor := by
    unfold divisor
    fun_prop
  exact h.analyticAt s

theorem denom_eq (ψ : Hecke K) {a : Idele K}
    (ha : moduleCharacter a = Real.exp 1) (he : ψ a = 1) (s : ℂ) :
    denom ψ a s = divisor s := by
  have hp (z : ℂ) : ψ.zetaTwist z a = Complex.exp z := by
    rw [Hecke.zetaTwist_apply, he, Complex.cpow_def_of_ne_zero (mc_ne a),
      ← Complex.ofReal_log (moduleCharacter_pos _).le, ha, Real.log_exp]
    simp
  simp only [denom, delta, map_inv, hp, divisor, ← Complex.exp_neg, neg_sub]

/-- F need only be regular on the open right half-plane. We never divide
by the periodic denominator inside this region. -/
theorem tate_identity (ψ : Hecke K) {F : ℂ → ℂ}
    (ha : ∀ s : ℂ, 0 < s.re → AnalyticAt ℂ F s) (he : Matches ψ F) :
    ∃ B : ℂ → ℂ, Differentiable ℂ B ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℂ, -5 ≤ s.re → s.re ≤ 5 → ‖B s‖ ≤ M) ∧
      ∀ s : ℂ, 0 < s.re → divisor s * F s = pole ψ s * ψ.invArch s * B s := by
  obtain ⟨a, hm, ht⟩ := Tate.exists_exp ψ 1
  let f := thetaStar ψ.standard
  let B := Tate.zeta (Tate.centered f a) ψ
  have hz := ψ.test_standard.zetaPair
  have hb (s : ℂ) : AnalyticAt ℂ B s := hz.center_analytic ψ a s
  refine ⟨B, fun s => (hb s).differentiableAt, centered_bound ψ hz a, ?_⟩
  let R := {s : ℂ | 0 < s.re}
  have lhs : AnalyticOnNhd ℂ (fun s => divisor s * F s) R :=
    fun s hs => (divisor_analytic s).mul (ha s hs)
  have rhs : AnalyticOnNhd ℂ (fun s => pole ψ s * ψ.invArch s * B s) R :=
    fun s _ => ((pole_analytic ψ s).mul (ψ.analyticAt_invArch s)).mul (hb s)
  have hagree : (fun s => divisor s * F s) =ᶠ[𝓝 (2:ℂ)]
      (fun s => pole ψ s * ψ.invArch s * B s) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2:ℂ) ∈ {z : ℂ | (1:ℝ) < z.re} by norm_num)] with s hs
    change 1 < s.re at hs
    have hB : B s = divisor s * Thesis.Z ψ.standard ψ s := by
      unfold B f Thesis.Z
      rw [hz.left.zeta_centered ψ a hs, hz.completed_eq ψ hs, denom_eq ψ hm ht]
    rw [he s hs, ψ.L_eq_arch_mul_Z (ψ.invArch_ne (zero_lt_one.trans hs)), hB]
    ring
  exact fun s hs => lhs.eqOn_of_preconnected_of_eventuallyEq rhs
    (convex_halfSpace_re_gt 0).isPreconnected
    (show (2:ℂ) ∈ R by change (0:ℝ) < (2:ℂ).re; norm_num) hagree hs

end Goldbach.Cubic.HeckeGrowth
end
end FileHeckeTate

section FileHeckeArch
/-!
A uniform inverse archimedean factor bound for the B05 standard test.

The elementary GammaSeq estimate is adapted from the public project-zeros
Arithmetic source P/M85840.lean, lines 11–169. Here only Re z ≥ 0 is needed.
We telescope the inverse squares directly, use the duplication formula for
complex places, and keep the measure-normalizing π in B05.ArithThesis3.
-/

noncomputable section
open Filter Complex NumberField
open scoped Topology
open OAI.NumberTheory.Transcendence.Arith
open CFT

namespace Goldbach.Cubic.HeckeGrowth

private theorem factor_le (z : ℂ) (m : ℝ) (hm : 0 < m) :
    ‖z + (m:ℂ)‖ ≤ m * Real.exp (z.re * m⁻¹ + ‖z‖^2 / 2 * (m⁻¹)^2) := by
  let a := z.re * m⁻¹ + ‖z‖^2 / 2 * (m⁻¹)^2
  have hid : ‖z + (m:ℂ)‖^2 = m^2 * (2*a+1) := by
    unfold a
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [add_re, add_im, ofReal_re, ofReal_im]
    field_simp
    <;> ring
  have hs : ‖z + (m:ℂ)‖^2 ≤ (m * Real.exp a)^2 := by
    rw [hid, mul_pow, sq (Real.exp a), ← Real.exp_add, ← two_mul]
    exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (sq_nonneg _)
  have hn : 0 ≤ m * Real.exp a := by positivity
  exact le_of_sq_le_sq hs hn

private theorem square_series (n : ℕ) :
    ∑ j ∈ Finset.range n, (((j:ℝ)+1)⁻¹)^2 ≤ 2 := by
  have aux (k : ℕ) :
      (∑ j ∈ Finset.range k, (((j:ℝ)+1)⁻¹)^2) + 2 / (k+1:ℝ) ≤ 2 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ, add_assoc]
      refine le_trans (add_le_add le_rfl ?_) ih
      field_simp
      <;> linarith [Nat.cast_nonneg (α:=ℝ) k]
  exact (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 2/(n+1:ℝ))).trans (aux n)

private theorem seq_inv (z : ℂ) (hz : 0 ≤ z.re) (n : ℕ) (hn : 1 ≤ n) :
    ‖(GammaSeq z n)⁻¹‖ ≤ ‖z‖ * Real.exp (‖z‖ + ‖z‖^2) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let H := ∑ j ∈ Finset.range n, ((j:ℝ)+1)⁻¹
  let Q := ∑ j ∈ Finset.range n, (((j:ℝ)+1)⁻¹)^2
  have hh : H ≤ 1 + Real.log n := by
    have he : ((harmonic n : ℚ):ℝ) = H := by
      unfold harmonic H
      push_cast
      rfl
    exact he ▸ harmonic_le_one_add_log n
  have hq : Q ≤ 2 := square_series n
  let W := z.re*H + ‖z‖^2 / 2 * Q
  have hl : W ≤ ‖z‖ + ‖z‖^2 + Real.log n * z.re := by
    unfold W
    linarith only [mul_le_mul_of_nonneg_left hh hz,
      mul_le_mul_of_nonneg_left hq (sq_nonneg ‖z‖), Complex.re_le_norm z]
  have hf (j : ℕ) : ‖z + ((j+1:ℕ):ℂ)‖ ≤ ((j:ℝ)+1) *
      Real.exp (z.re*((j:ℝ)+1)⁻¹ + ‖z‖^2/2 * (((j:ℝ)+1)⁻¹)^2) := by
    have h := factor_le z ((j:ℝ)+1) (by positivity)
    push_cast at h ⊢
    exact h
  have hp : (∏ j ∈ Finset.range n, ‖z + ((j+1:ℕ):ℂ)‖) ≤
      (n.factorial:ℝ) * Real.exp W := by
    refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hf j)).trans_eq ?_
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    rw [← Finset.prod_range_add_one_eq_factorial]
    push_cast
    rfl
  rw [GammaSeq, inv_div, norm_div, norm_mul, norm_prod, Finset.prod_range_succ',
    norm_natCast_cpow_of_pos (by omega), Complex.norm_natCast, Real.rpow_def_of_pos hn']
  simp only [Nat.cast_zero, add_zero]
  have hnf : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right hp (norm_nonneg z)).trans ?_
  calc
    _ ≤ (n.factorial:ℝ) * Real.exp (‖z‖+‖z‖^2 + Real.log n * z.re) * ‖z‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hl) hnf.le) (norm_nonneg z)
    _ = _ := by rw [Real.exp_add (‖z‖+‖z‖^2)]; ring

theorem gamma_inv (z : ℂ) (hz : 0 ≤ z.re) :
    ‖(Gamma z)⁻¹‖ ≤ Real.exp (1 + 2*‖z‖^2) := by
  by_cases he : Gamma z = 0
  · rw [he, inv_zero, norm_zero]
    exact (Real.exp_pos _).le
  have h := ((GammaSeq_tendsto_Gamma z).inv₀ he).norm
  calc
    _ ≤ ‖z‖ * Real.exp (‖z‖ + ‖z‖^2) :=
      le_of_tendsto h (eventually_atTop.2 ⟨1, seq_inv z hz⟩)
    _ ≤ Real.exp ‖z‖ * Real.exp (‖z‖ + ‖z‖^2) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp ‖z‖]) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [sq_nonneg (‖z‖-1)])

theorem gammaR_inv (z : ℂ) (hz : 0 ≤ z.re) :
    ‖(Gammaℝ z)⁻¹‖ ≤ Real.exp (3 + 3*‖z‖^2) := by
  have hπ : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hp : ‖(((Real.pi:ℂ)^(-z/2))⁻¹)‖ ≤ Real.exp (Real.pi*(‖z‖/2)) := by
    rw [norm_inv, norm_cpow_eq_rpow_re_of_pos Real.pi_pos, Real.rpow_def_of_pos Real.pi_pos,
      ← Real.exp_neg]
    refine Real.exp_le_exp.mpr ?_
    have hh : -(-z/2).re ≤ ‖z‖/2 := by
      have hs := (neg_le_abs (-z/2).re).trans (Complex.abs_re_le_norm (-z/2))
      simpa [norm_div] using hs
    have hl : Real.log Real.pi ≤ Real.pi := by
      linarith [Real.log_le_sub_one_of_pos Real.pi_pos]
    linarith only [mul_le_mul_of_nonneg_left hh (Real.log_nonneg hπ),
      mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ ‖z‖/2)]
  have hg := gamma_inv (z/2) (by simp; linarith)
  rw [norm_div, Complex.norm_ofNat] at hg
  rw [Gammaℝ, mul_inv, norm_mul]
  refine (mul_le_mul hp hg (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  nlinarith [mul_le_mul_of_nonneg_right Real.pi_le_four (norm_nonneg z),
    sq_nonneg (‖z‖-1), sq_nonneg ‖z‖]

variable {K : Type*} [Field K] [NumberField K]

theorem place_bound (ψ : Hecke K) (w : InfinitePlace K) (s : ℂ)
    (hl : 1/4 ≤ s.re) (hu : s.re ≤ 4) :
    ‖(ψ.gammaFactor w s)⁻¹‖ ≤ Real.exp (156*(1+s.im^2)) := by
  have aux (z : ℂ) (h : 0 ≤ z.re) (h' : z.re ≤ 5) (hi : z.im = s.im) :
      ‖(Gammaℝ z)⁻¹‖ ≤ Real.exp (78*(1+s.im^2)) := by
    refine (gammaR_inv z h).trans (Real.exp_le_exp.mpr ?_)
    rw [Complex.sq_norm, Complex.normSq_apply, hi]
    nlinarith [sq_nonneg s.im]
  have ha := aux s (by linarith) (by linarith) rfl
  have hb := aux (s+1) (by simp; linarith) (by simp; linarith) (by simp)
  unfold Hecke.gammaFactor
  split
  · have step : ‖(Gammaℝ (s + ψ.parityBit w))⁻¹‖ ≤ Real.exp (78*(1+s.im^2)) := by
      rcases ψ.parityBit_small w with he | he
      · simpa [he] using ha
      · simpa [he] using hb
    exact step.trans (Real.exp_le_exp.mpr (by linarith [sq_nonneg s.im]))
  · rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one, mul_inv, mul_inv, norm_mul, norm_mul]
    have hπ : ‖(Real.pi:ℂ)⁻¹‖ ≤ 1 := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
    refine (mul_le_mul hπ (mul_le_mul ha hb (norm_nonneg _) (Real.exp_pos _).le)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one).trans_eq ?_
    rw [one_mul, ← Real.exp_add]
    congr 1
    ring

theorem invArch_bound (ψ : Hecke K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 1/4 ≤ s.re → s.re ≤ 4 →
      ‖ψ.invArch s‖ ≤ Real.exp (C*(1+s.im^2)) := by
  refine ⟨(Fintype.card (InfinitePlace K):ℝ)*156, by positivity, ?_⟩
  intro s hl hu
  rw [Hecke.invArch, norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun w _ => place_bound ψ w s hl hu)).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
  congr 1
  ring

end Goldbach.Cubic.HeckeGrowth
end
end FileHeckeArch

section FileHeckeRect
/-!
Maximum modulus on symmetric rectangles at odd multiples of π.
The only division estimate is on the boundary. In particular the estimate
covers every removable zero of the exponential denominator at Re s = 1.
-/

noncomputable section
open Complex Set NumberField
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith
open CFT

namespace Goldbach.Cubic.HeckeGrowth

def QuadraticExp (F : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 1/4 ≤ z.re → z.re ≤ 4 →
    ‖F z‖ ≤ Real.exp (C*(1+z.im^2))

private def box (H : ℝ) : Set ℂ := {z | 1/4 ≤ z.re ∧ z.re ≤ 4 ∧ |z.im| ≤ H}

private theorem box_closed (H : ℝ) : IsClosed (box H) :=
  (isClosed_le continuous_const continuous_re).inter
    ((isClosed_le continuous_re continuous_const).inter
      (isClosed_le continuous_im.abs continuous_const))

private theorem box_bounded (H : ℝ) : Bornology.IsBounded (box H) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨4+H, ?_⟩
  rintro z ⟨hl,hu,ht⟩
  apply (norm_le_abs_re_add_abs_im z).trans
  rw [abs_of_nonneg (by linarith : 0 ≤ z.re)]
  exact add_le_add hu ht

private theorem height (t : ℝ) :
    ∃ H : ℝ, |t| ≤ H ∧ H ≤ |t| + 12 ∧ Real.cos H = -1 := by
  let n := ⌈|t| / (2*Real.pi)⌉₊
  have hp : 0 < 2*Real.pi := by positivity
  have hl : |t| ≤ n * (2*Real.pi) := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have hu : ((n:ℝ)-1)*(2*Real.pi) < |t| := by
    rw [← lt_div_iff₀ hp]
    exact sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (by positivity))
  refine ⟨n*(2*Real.pi)+Real.pi, ?_, ?_, Real.cos_nat_mul_two_pi_add_pi n⟩
  · exact hl.trans (le_add_of_nonneg_right Real.pi_pos.le)
  · linarith [Real.pi_le_four]

private theorem away_left {w : ℂ} (h : w.re ≤ -(1/4)) :
    (1:ℝ)/5 ≤ ‖1 - exp w‖ := by
  have hn := norm_sub_norm_le (1:ℂ) (exp w)
  rw [norm_one, norm_exp] at hn
  have he : Real.exp w.re ≤ (4:ℝ)/5 := by
    apply (Real.exp_le_exp.mpr h).trans
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (1/4)]
  linarith

private theorem divisor_boundary {H : ℝ} (hc : Real.cos H = -1)
    {z : ℂ} (hz : z ∈ frontier (box H)) : (1:ℝ)/25 ≤ ‖divisor z‖ := by
  have hmem := (box_closed H).frontier_subset hz
  obtain ⟨hl,hu,ht⟩ := hmem
  have h₁ : (1:ℝ)/5 ≤ ‖1-exp (-z)‖ := away_left (by rw [neg_re]; linarith)
  have h₂ : (1:ℝ)/5 ≤ ‖1-exp (1-z)‖ := by
    rcases hl.eq_or_lt with he | hlt
    · have hn := norm_sub_norm_le (exp (1-z)) (1:ℂ)
      rw [norm_exp, norm_one, norm_sub_rev, sub_re, one_re] at hn
      linarith [Real.add_one_le_exp (1-z.re)]
    rcases hu.eq_or_lt with he | hut
    · exact away_left (by rw [sub_re, one_re]; linarith)
    have hh : |z.im| = H := ht.eq_or_lt.resolve_right (by
      intro hlt'
      have ho : IsOpen {w : ℂ | 1/4 < w.re ∧ w.re < 4 ∧ |w.im| < H} :=
        (isOpen_lt (show Continuous (fun _ : ℂ => (1/4:ℝ)) from continuous_const)
          continuous_re).inter ((isOpen_lt continuous_re
          (show Continuous (fun _ : ℂ => (4:ℝ)) from continuous_const)).inter
            (isOpen_lt continuous_im.abs (show Continuous (fun _ : ℂ => H) from continuous_const)))
      have hsub : {w : ℂ | 1/4 < w.re ∧ w.re < 4 ∧ |w.im| < H} ⊆ box H :=
        fun _ h => ⟨h.1.le,h.2.1.le,h.2.2.le⟩
      exact hz.2 (mem_interior.mpr ⟨_, hsub, ho, hlt, hut, hlt'⟩))
    have hcos : Real.cos z.im = -1 := by
      rw [← hh] at hc
      rcases le_total 0 z.im with he | he
      · rwa [abs_of_nonneg he] at hc
      · rwa [abs_of_nonpos he,Real.cos_neg] at hc
    have hn := re_le_norm (1-exp (1-z))
    rw [sub_re, one_re, exp_re, sub_im, one_im, zero_sub, Real.cos_neg, hcos] at hn
    linarith [Real.exp_pos (1-z).re]
  rw [divisor, norm_mul]
  exact (show (1:ℝ)/25 = 1/5 * (1/5) by norm_num).le.trans
    (mul_le_mul h₁ h₂ (by norm_num) (norm_nonneg _))

/-- Transfer a bound on D·F to F without assuming anything about the order
of the two factors of D. -/
theorem remove_divisor {F : ℂ → ℂ}
    (ha : ∀ s : ℂ, 0 < s.re → AnalyticAt ℂ F s)
    {M C : ℝ} (hm : 0 ≤ M) (hc : 0 ≤ C)
    (hb : ∀ z : ℂ, 1/4 ≤ z.re → z.re ≤ 4 →
      ‖divisor z * F z‖ ≤ M*(1+z.im^2)*Real.exp (C*(1+z.im^2))) :
    QuadraticExp F := by
  refine ⟨(25*M+C)*300, by positivity, ?_⟩
  intro s hs ht
  obtain ⟨H,hh,hu,hcos⟩ := height s.im
  have hd : DiffContOnCl ℂ F (box H) := by
    apply (box_closed H).diffContOnCl_iff.mpr
    intro z hz
    exact (ha z (lt_of_lt_of_le (by norm_num) hz.1)).differentiableAt.differentiableWithinAt
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (box_bounded H) hd ?_
    (subset_closure (show s ∈ box H from ⟨hs, ht, hh⟩))
  intro z hz
  obtain ⟨hl,hr,hi⟩ := (box_closed H).frontier_subset hz
  have hz' := hb z hl hr
  rw [norm_mul] at hz'
  have inner : ‖F z‖ ≤ 25*M*(1+z.im^2)*Real.exp (C*(1+z.im^2)) := by
    have hx := (mul_le_mul_of_nonneg_right (divisor_boundary hcos hz) (norm_nonneg (F z))).trans hz'
    linarith only [hx]
  have ht' : 1+z.im^2 ≤ 300*(1+s.im^2) := by
    have hy : z.im^2 ≤ (|s.im|+12)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg z.im) (hi.trans hu) 2
    have hx := sq_nonneg (|s.im|-12)
    nlinarith [sq_abs s.im, sq_nonneg s.im]
  refine inner.trans ?_
  calc
    _ ≤ Real.exp (25*M*(1+z.im^2)) * Real.exp (C*(1+z.im^2)) :=
      mul_le_mul_of_nonneg_right
        (by linarith only [Real.add_one_le_exp (25*M*(1+z.im^2))]) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, ← add_mul, mul_assoc (25*M+C)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht' (by positivity))

variable {K : Type*} [Field K] [NumberField K]

theorem growth (ψ : Hecke K) {F : ℂ → ℂ}
    (ha : ∀ s : ℂ, 0 < s.re → AnalyticAt ℂ F s) (he : Matches ψ F) :
    QuadraticExp F := by
  obtain ⟨B, _, ⟨M,hM,hB⟩, h⟩ := tate_identity ψ ha he
  obtain ⟨C,hC,harch⟩ := invArch_bound ψ
  refine remove_divisor ha (show 0 ≤ 6*M by positivity) hC ?_
  intro s hl hu
  have hn : ‖pole ψ s‖ ≤ 6*(1+s.im^2) := by
    unfold pole
    split
    · have hs := norm_le_abs_re_add_abs_im s
      rw [abs_of_nonneg (by linarith : 0 ≤ s.re)] at hs
      refine (norm_sub_le s 1).trans ?_
      rw [norm_one]
      nlinarith [sq_abs s.im, sq_nonneg (|s.im|-1), sq_nonneg s.im]
    · rw [norm_one]
      linarith [sq_nonneg s.im]
  rw [h s (by linarith), norm_mul, norm_mul]
  refine (mul_le_mul (mul_le_mul hn (harch s hl hu) (norm_nonneg _) (by positivity))
    (hB s (by linarith) (by linarith)) (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

end Goldbach.Cubic.HeckeGrowth
end
end FileHeckeRect
