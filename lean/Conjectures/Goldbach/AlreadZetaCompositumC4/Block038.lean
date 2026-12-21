import Conjectures.Goldbach.AlreadZetaCompositumC4.Block030
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block037
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block020
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block027
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block029
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block023

section FileRieszClockBase
/-!
SPDX-License-Identifier: Apache-2.0

# 小素数乘积与同一棵树
-/

noncomputable section
namespace Goldbach.Arithmetic.Diagonal
open Goldbach.Cubic.Period
open NumberField Finset Filter
open scoped Classical

/-- 底积包含二，但不含唯一被分出的素数。 -/
theorem modulus_ok {a n : ℕ} {p : Nat.Primes} (hp : 2 < p.val) (ha : p.val ≤ a) :
    1 < Book.modulus a p.val n ∧ p.val.Coprime (Book.modulus a p.val n) := by
  have h₂ : 2 ∈ Book.run a p.val n :=
    mem_union_right _ (mem_filter.mpr ⟨mem_Iic.mpr (hp.le.trans ha),Nat.prime_two,hp.ne⟩)
  have hpos : 0 < Book.modulus a p.val n := NeZero.pos _
  have hd : 2 ∣ Book.modulus a p.val n := by
    rw [Book.modulus_prod]
    exact dvd_prod_of_mem (fun i : ℕ => i) h₂
  refine ⟨Nat.le_of_dvd hpos hd, Nat.Coprime.symm ?_⟩
  rw [Book.modulus_prod]
  refine Nat.coprime_prod_left_iff.mpr fun r hr =>
    (Nat.coprime_primes (Book.prime_run r hr) p.property).mpr ?_
  rcases mem_union.mp hr with hr | hr
  · exact (ha.trans_lt (mem_filter.mp hr).2.2).ne'
  · exact (mem_filter.mp hr).2.2

/-- 同一树深用于复制数、树、误差评估，行指数的留量另计。 -/
theorem dyadic_size {z : ℕ} (hz : ∃ w : ℕ, z = 2^w) :
    ∀ᶠ d : ℕ in atTop, ∃ a : ℕ, 2^(a+1) = copies d*z ∧
      a+1 ≤ copies d ∧ (2:ℝ)^(a+1) ≤ rounds d := by
  obtain ⟨w,hw⟩ := hz
  filter_upwards [eventually_ge_atTop 1,clocks,fits_linear (z:ℝ),
    tend_digits.eventually (eventually_ge_atTop (w+2))] with d hd C h h'
  have hx : d*2+w-1+1 = d*2+w := Nat.sub_add_cancel (by omega)
  refine ⟨d*2+w-1,?_⟩
  rw [hx]
  have hn := (binary hw d).symm
  refine ⟨hn,?_,?_⟩
  · have h₁ : d < digits d := d.lt_two_pow_self
    show d*2+w ≤ digits d^2
    by_cases h₃ : 3 ≤ digits d
    · exact le_trans (by omega : d*2+w ≤ 3 * digits d)
        ((Nat.mul_le_mul_right (digits d) h₃).trans_eq (sq (digits d)).symm)
    · have h₂ : digits d = 2 := by omega
      rw [h₂]
      omega
  · rw [show (2:ℝ)^(d*2+w) = (copies d:ℝ)*z by exact_mod_cast hn]
    exact le_trans (by linarith only [h] : (copies d:ℝ)*z ≤ clock d) C.le

/-- 每一次候选增加同一小段。总共 r² 段恰好到顶。 -/
theorem increments {r : ℕ} {x U : ℝ} (C : Terminal.Scale.Clock r x)
    (h0 : 0 ≤ U) (hU : 1+U ≤ x) :
    ∃ w : ℝ, 0 ≤ w ∧ w ≤ (r:ℝ) ∧ ((r^2:ℕ):ℝ) ≤ x*(r:ℝ)^2 ∧
      ((r^2:ℕ):ℝ)*w = U ∧ w ≤ x/(r:ℝ)^2 := by
  have hu : U ≤ x := by linarith only [hU]
  have hr : 0 < (r:ℝ)^2 := pow_pos (zero_lt_one.trans_le C.oneR) _
  refine ⟨U/(r:ℝ)^2,div_nonneg h0 hr.le,?_,?_,?_,div_le_div_of_nonneg_right hu hr.le⟩
  · exact (div_le_self h0 (one_le_pow₀ C.oneR)).trans (hu.trans C.le)
  · rw [Nat.cast_pow]
    exact le_mul_of_one_le_left hr.le C.one
  · rw [Nat.cast_pow,mul_div_cancel₀ _ hr.ne']

end Goldbach.Arithmetic.Diagonal
end

noncomputable section
namespace Goldbach.Carry.Cyc.Fiber.Assembly

open Finset Filter NumberField
open Goldbach.Cubic.Period
open Goldbach.Cubic.Period.Arch
open Goldbach.Cubic.Period.Arch.Far
open Goldbach.Cubic.Period.Arch.Cap
open Goldbach.Cyclotomic
open Goldbach.Arithmetic (Mixer)
open Goldbach.Arithmetic.Diagonal
open OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical Topology

section Columns

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois ℚ F] [IsGalois ℚ E]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]
variable {I : Type} [Fintype I] {J z : ℕ}
variable (d : Ledger Gal(E/ℚ) I J) (act : Rows I J → Finset (Fin z))

def AtGrid (w : Window) (T : Mixer (Rows I J)) (p : Nat.Primes)
    (D : RealBook.Schedule) (z n : ℕ) : Prop :=
  letI := Lens.galOrder E
  let X := (p.val:ℝ)^n
  letI := (d.whole w X).finite
  let u := (d.whole w X).terms
  let F₀ := RealBook.mainData F E M (places E) (Lens.bound E p)
  let N := max (Lens.bound E p) (Family.capIndex u)
  ∀ Q : ∀ v : FinPlace E, Prism v.resPrime E, (∀ v, Available v (Q v)) →
    ∀ e : ℝ, 0 < e →
      Realized u (d.orders w z) T D Q F₀ p N X (fun i (l : Fin z) => d.bits w i l) z e

def OnGrids : Prop :=
  ∃ N : ℕ, ∀ (w : Window) (c : I) (T : Mixer (Rows I J))
    (p : Nat.Primes) (D : RealBook.Schedule), N < p.val → Setup E d act w c T p D →
      ∃ᶠ n : ℕ in atTop, AtGrid F E M d w T p D z n

variable {E d act} {w : Window} {c : I} {T : Mixer (Rows I J)}
variable {p : Nat.Primes} {D : RealBook.Schedule}

theorem Setup.pay (h : Setup E d act w c T p D) {n : ℕ} (hn : 1 ≤ n)
    (hG : AtGrid F E M d w T p D z n) {ε : ℝ} (he : 0 < ε) :
    AtClock F E M d w T p D z n ε := by
  let _ := Lens.galOrder E
  let X := (p.val:ℝ)^n
  let _ := (d.whole w X).finite
  let u := (d.whole w X).terms
  let F₀ := RealBook.mainData F E M (places E) (Lens.bound E p)
  let N := max (Lens.bound E p) (Family.capIndex u)
  obtain ⟨hx,hc⟩ := h.power n hn
  exact payment u (d.orders w z) T D (Lens.family E) F₀ p N X
    (fun i (l : Fin z) => d.bits w i l) z (d.apart_whole w hx)
    (fun l => (hc l).columns) he hG

theorem OnGrids.discount (h : OnGrids F E M d act) : Discount F E M d act := by
  obtain ⟨N,h⟩ := h
  apply Calibrated.discount
  refine ⟨N,fun w c T p D hp hs ε hε => ?_⟩
  exact ((h w c T p D hp hs).and_eventually (eventually_ge_atTop 1)).mono
    fun _ hn => hs.pay F M hn.2 hn.1 hε

end Columns

theorem binary_height {m J : ℕ} (h : ∃ q : ℕ, J = 2^q) :
    ∃ w : ℕ, Dyadic.Batch.Z J m = 2^w := by
  obtain ⟨q,hq⟩ := h
  exact ⟨q+(m/2+1),by rw [Dyadic.Batch.Z,Dyadic.Batch.heightN,hq,pow_add (2:ℕ) q (m/2+1)]⟩

end Goldbach.Carry.Cyc.Fiber.Assembly
end
end FileRieszClockBase

section FileGBInsertion
/-!
# 从非空的旧前缀到下一格

相邻模数列由同一批素数产生。第一格已经含各个素数一次。
步长不依赖平均格号，探针可在每个旧位置的实际底上构造。
-/
noncomputable section
namespace Goldbach.Arithmetic.Schedule
open Finset Terminal.Scale
open scoped Classical BigOperators

variable (S : Finset Nat.Primes) (f t : ℕ)

theorem extend_power :
    powers (base S) f (1+t) = powers (base S) f t * base S ^ f := by
  rw [powers,powers,← pow_add]
  congr 1
  ring

theorem extend_dvd : powers (base S) f t ∣ powers (base S) f (1+t) := by
  rw [extend_power]
  exact dvd_mul_right ..

theorem adjacent {p : Nat.Primes} (hp : p ∈ S) :
    p.val ^ (1+t*f) ∣ powers (base S) f t ∧
    p.val ^ (1+t*f) * p.val ^ f ∣ powers (base S) f (1+t) ∧
    Nat.gcd (powers (base S) f t) (p.val ^ (1+t*f) * p.val ^ f) ∣ p.val ^ (1+t*f) := by
  have he : base S = p.val * base (S.erase p) :=
    (Finset.mul_prod_erase S (fun p => p.val) hp).symm
  have hg : Nat.Coprime (base (S.erase p)) p.val := by
    refine Nat.coprime_prod_left_iff.mpr fun q hq =>
      (Nat.coprime_primes q.property p.property).mpr ?_
    exact fun h => (mem_erase.mp hq).1 (Subtype.ext h)
  have hd : p.val ∣ base S := by rw [he]; exact dvd_mul_right ..
  refine ⟨pow_dvd_pow_of_dvd hd _,?_,?_⟩
  · rw [extend_power]
    exact Nat.mul_dvd_mul (pow_dvd_pow_of_dvd hd _) (pow_dvd_pow_of_dvd hd _)
  · rw [powers,he,mul_pow,Nat.gcd_mul_left,(hg.pow (1+t*f) f).gcd_eq_one,mul_one]

end Goldbach.Arithmetic.Schedule
end

/-!
# 用独立旧副本补齐储备的第二组坐标

按坐标把旧副本从输入右半减掉。读数仍然是原来那组差分与右行，
引入的副本只需要底和旧前缀。整个步骤不要求乘数在当地为单位。
-/
noncomputable section
namespace Goldbach.Arithmetic.Schedule
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField Finset Sum Terminal.Scale
open ProbeCalculus.BProbe
open FlagOverlap (Gets reduceTuple)
open OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic.Period.Family
open scoped Classical

variable {B E : Type} [Fintype B] [Fintype E]
  {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [LinearOrder Gal(K/ℚ)]
  {v : FinPlace K} {κ ρ : ℝ} {r j : ℕ} {δ : B → ℝ}
  (M : Mixer B) (G : Layout M ρ r j δ)
  (u : E → Goldbach.Cubic.Period.Band Gal(K/ℚ)) (q : B → E → ℕ)
  (L : ScaledModel v κ) (hk : 0 < κ) (C : Cut) (d H : ℝ) (c : ℕ)

def joinRows {X : Type*} [AddCommGroup X] (x y : B ⊕ B → X) : B ⊕ B → X :=
  Sum.elim (fun i => x (inl i)+y (inl i)) (fun i => x (inr i))

def offsetRows {X : Type*} [AddCommGroup X] (x y : B ⊕ B → X) : B ⊕ B → X :=
  Sum.elim (fun i => x (inl i)) (fun i => x (inr i)-y (inr i))

theorem cancel_rows {X : Type*} [AddCommGroup X] (x y : B ⊕ B → X) :
    offsetRows x y + y = joinRows x y := by
  funext i
  cases i with
  | inl i => rfl
  | inr i => exact sub_add_cancel _ _

theorem offset_tapped {W : World L.series} {x y : B ⊕ B → W.Val (fun _ => 𝓞 K)}
    {m : ℕ} (hx : ∀ i, W.HasTapMod C d m (x i)) (hy : ∀ i, W.HasTapMod C d m (y i)) :
    ∀ i, W.HasTapMod C d m (offsetRows x y i) := by
  rintro (i|i)
  · exact hx _
  · exact (hx _).sub (hy _)

structure Both (m z : ℕ) [NeZero m] [NeZero z] (bill : ℝ) where
  probe : BProbe L.series C.J (fun _ => B ⊕ B → ModO K z)
  ceil : probe.Ceil (H-d)
  gain : bill ≤ probe.cap - Fintype.card (B ⊕ B) *
    ((H-d) * (Module.finrank ℚ K * Real.log m))
  supplied : ∀ {W : World L.series} {x y : B ⊕ B → W.Val (fun _ => 𝓞 K)},
    (∀ i, W.HasTapMod C d 0 (x i)) → (∀ i, W.HasTapMod C d 0 (y i)) →
    (∀ i, W.HasTapMod C H m (x i)) → (∀ i, W.HasTapMod C H m (y i)) →
    (∀ i, markedOn u (q i) L W C hk H (x (inl i))) →
    (∀ i, W.HasTapMod C (d+Mixer.height G.U G.t i) 0 (M.test (c^j) (joinRows x y) i)) →
    Gets W C d probe (reduceTuple z W y)

instance base_ne (S : Finset Nat.Primes) : NeZero (base S) := ⟨(base_pos _).ne'⟩

variable {N : ℕ} {D : Type} [Fintype D] (J : Mesh v.resPrime N D)
  (P : Prism v.resPrime K) (S : Finset Nat.Primes) (f t : ℕ)

set_option maxHeartbeats 750000 in
theorem insert_at (av : Available v P) (hp : v.resPrime ∈ S) (hd : 0 ≤ d)
    (hR : (actual v J).Rate P c ρ) (hc : 0 < c) (hr : 1 ≤ r)
    (hQ : ∀ i, ∑ e, q i e ≤ r) (hJ : onMesh u J)
    (hu : ((r:ℝ)+↑(1+t*f:ℕ))*ρ ≤ H-d-G.U) (hf : r+⌈ρ*G.U⌉₊ ≤ f) :
    Nonempty (Both M G u q L hk C d H c (powers (base S) f t) (powers (base S) f (1+t))
      (M.price (actual v J) P (fun i => marks u J (q i)) c j G.t)) := by
  obtain ⟨hm,hn,hg⟩ := adjacent S f t hp
  obtain ⟨Q,_,_,h₃,h₄,h₅⟩ := M.coupled (fun _ => u) q J av L hk C
    (extend_dvd S f t) hm hn hg hR hc hr hQ (fun _ => hJ)
    G.bot G.high G.prev G.gap G.top hu hf hd
  refine ⟨⟨Q,h₃,h₄,?_⟩⟩
  intro W x y hx hy hp₁ hp₂ hm₁ ht
  simp only [sub_add_cancel,show d+(H-d) = H by ring] at h₅
  exact h₅ (offset_tapped L C d hx hy) hy (offset_tapped L C H hp₁ hp₂) hp₂
    hm₁ (by rw [cancel_rows]; exact ht)

end Goldbach.Arithmetic.Schedule
end

/-!
# 完成探针所余的容量

先移动读数再比较亏损。移动不改变亏损，故只需把已得的容量从
同一新模数的整列容量扣掉。分母中的底可以逐行不同。
-/
noncomputable section
namespace Goldbach.Arithmetic.Small
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField Finset
open FlagOverlap (Gets)
open Real (log)
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {X A : Type} [Finite X] [Nonempty X] [Finite A] [AddCommGroup A]
  {E : Env X} {I : Sector} {d H : ℝ}

def listen (E : Env X) (d : ℝ) (P : BProbe L I (fun _ => A)) (f : X → A) :
    Read L (fun _ => E) :=
  (P.raw.shift (up d)).read (fun _ => f)

theorem listen_iff (P : BProbe L I (fun _ => A)) {f : X → A} (hf : E.Typed I f)
    {W : World L} {z : W.Val (fun _ => X)} :
    W.Sees (listen E d P f) z ↔ W.Assigns (fun _ => E) z ∧
      Gets W (.full I) d P (fun i w => f (z i w)) := by
  have he := World.sees_read (W := W) (x := z)
    (P := P.raw.shift (up d)) (A := fun _ => E) (f := fun _ => f)
    (.of_forall fun _ => hf)
  simpa only [listen,Gets,Cut.full,Probe.focus_self] using he

theorem listen_rest (P : BProbe L I (fun _ => A)) {f : X → A}
    (hf : E.Typed I f) (hd : d ≤ H) (hp : P.Ceil (H-d)) :
    (Read.tap (up H) (fun _ => f) : Read L (fun _ => E)).UB (listen E d P f)
      (Asymptotic.const u (I.mass*((H-d)*log (Nat.card A)-P.cap))) := by
  have h := sub_nonneg.mpr hd
  have he : ∀ᶠ i in u, ((fun _ : ι => E) i).Typed I ((fun _ : ι => f) i) :=
    .of_forall fun _ => hf
  have heq := Probe.read_ub he
    ((BProbe.tap (H-d) : BProbe L I (fun _ => A)).raw.shift (up d)) (P.raw.shift (up d))
  rw [Probe.defect_shift,BProbe.defect_raw,
    BProbe.defect_of_ge ((BProbe.le_tap h).mpr hp),BProbe.cap_tap h,
    BProbe.raw_tap h,Probe.shift_tap,← up_add,sub_add_cancel,Probe.read_tap he] at heq
  exact heq

variable {K B : Type} [Field K] [NumberField K] [Fintype B]
  {m z : ℕ} [NeZero m] [NeZero z] {a : ℝ}

def extra (K B : Type) [Field K] [NumberField K] [Fintype B] (H : ℝ) (m z : ℕ) :=
  Fintype.card B * (H * (Module.finrank ℚ K * (log z-log m)))

theorem complete (P : BProbe L I (fun _ => B → ModO K z)) {f : X → B → ModO K z}
    (hf : E.Typed I f) (hh : 0 ≤ d) (hd : d ≤ H) (hp : P.Ceil (H-d)) (hz : m ∣ z)
    (ha : a ≤ P.cap - Fintype.card B*((H-d)*(Module.finrank ℚ K*log m))) :
    (Read.tap (up H) (fun _ => f) : Read L (fun _ => E)).UB (listen E d P f)
      (Asymptotic.const u (I.mass*(extra K B H m z-a))) := by
  refine (listen_rest P hf hd hp).weaken (Asymptotic.const_le.mpr
    (mul_le_mul_of_nonneg_left ?_ I.mass_pos.le))
  rw [Nat.card_fun,ModO.card,Nat.cast_pow,Nat.cast_pow,Real.log_pow,
    Real.log_pow,Nat.card_eq_fintype_card,extra]
  have hl : log m ≤ log z := Real.log_le_log
    (Nat.cast_pos.mpr (NeZero.pos m)) (Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos z) hz))
  have hu := mul_nonneg (Nat.cast_nonneg (Fintype.card B) : 0 ≤ (Fintype.card B:ℝ))
    (mul_nonneg hh (mul_nonneg (Nat.cast_nonneg (Module.finrank ℚ K)) (sub_nonneg.mpr hl)))
  linarith only [ha,hu]

end Goldbach.Arithmetic.Small
end

/-!
# 先读共同探针再作解耦

X 是前两组，Y 是一组独立的储备。给混合试验附上一份旧储备后，
从 X 与两个 Y 的直积读同一探针。把两个新前缀一起补齐，仍只给
原来的储备收一次抬升费用。所有不等式先在同一个模型中比较。
-/
noncomputable section
namespace Goldbach.Arithmetic.Small
open OAI.NumberTheory.Beal ProbeCalculus Cone Filter Finset
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
  {A : Env X} {B : Env Y}
  (R : Read L (fun _ => A.prod B)) (Z : Read L (fun _ => B))

def both := Z.left (fun _ => B) ⊔ Z.right (fun _ => B)

theorem both_cost : (both Z).cost = Z.cost + Z.cost := Read.cost_prod Z Z

def adjoin : Read L (fun _ => A.prod (B.prod B)) :=
  (R.left (fun _ => B) ⊔ Z.right (fun _ => A.prod B)).comap
    (fun _ => (Equiv.prodAssoc X Y Y).symm)

theorem adjoin_cost : (adjoin R Z).cost = R.cost + Z.cost := by
  have he : (A.prod (B.prod B)).IsIso ((A.prod B).prod B) (Equiv.prodAssoc X Y Y).symm :=
    fun _ _ _ => and_assoc.symm
  exact (Read.cost_comap (.of_forall fun _ => he) _).trans (Read.cost_prod R Z)

theorem adjoin_iff {W : World L} {z : W.Val (fun _ => X × Y × Y)} :
    W.Sees (adjoin R Z) z ↔ W.Sees R (fun i w => ((z i w).1,(z i w).2.1)) ∧
      W.Sees Z (fun i w => (z i w).2.2) := by
  have he : (A.prod (B.prod B)).IsIso ((A.prod B).prod B) (Equiv.prodAssoc X Y Y).symm :=
    fun _ _ _ => and_assoc.symm
  rw [adjoin,World.sees_comap (.of_forall fun _ => he.local),World.sees_sup,
    World.sees_comap (.of_forall fun _ => Env.local_fst),
    World.sees_comap (.of_forall fun _ => Env.local_snd)]
  constructor
  · exact fun h => ⟨h.2.1.2,h.2.2.2⟩
  rintro ⟨hr,hz⟩
  have hh := World.assigns_prod.mp hr.assigns
  have h₁ : W.Assigns (fun _ => A.prod (B.prod B)) z :=
    World.assigns_prod.mpr ⟨hh.1,World.assigns_prod.mpr ⟨hh.2,hz.assigns⟩⟩
  have h₂ : W.Assigns (fun _ => (A.prod B).prod B)
      (fun i w => (((z i w).1,(z i w).2.1),(z i w).2.2)) :=
    World.assigns_prod.mpr ⟨hr.assigns,hz.assigns⟩
  exact ⟨h₁,⟨h₂,hr⟩,h₂,hz⟩

theorem isolate {S : Read L (fun _ => A)}
    {F D : Read L (fun _ => B)} {T : Read L (fun _ => B.prod B)}
    {e : Asymptotic u}
    (ht : T.right (fun _ => A) ≤ adjoin R Z)
    (hs : S.left (fun _ => B.prod B) ≤ adjoin R Z ⊔ (both D).right (fun _ => A))
    (hf : (both F).UB T e) :
    (S.left (fun _ => B) ⊔ D.right (fun _ => A)).cost + (F.cost + F.cost) ≤
      R.cost + Z.cost + D.cost + e := by
  have h := Read.cost_decouple ht (both D) hs
  rw [adjoin_cost] at h
  have hy := hf.cost
  rw [both_cost] at hy
  rw [Read.cost_prod]
  calc
    _ ≤ S.cost + D.cost + (T.cost + e) := add_le_add le_rfl hy
    _ = S.cost + T.cost + D.cost + e := by abel
    _ ≤ _ := add_le_add (add_le_add h le_rfl) le_rfl

end Goldbach.Arithmetic.Small
end
end FileGBInsertion

section FileGBDivide
/-!
# 按首行分离两组输入和一组独立储备

原试验的下标可以是任何与三组行乘旧下标等价的有限类型。
重排只移动现有数据，不增加或删除输入。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Batch.Divide
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField Filter WindowPrice Finset Board Mixer Sum
open scoped Classical BigOperators

variable {K B D J : Type} [Field K] [NumberField K]
  [Fintype B] [Fintype D] [Fintype J] {b : ℕ} {I : Sector}
  (e : Row B × J ≃ D) (F : D → Pack K b I)

abbrev Pair (B J : Type) := (B ⊕ B) × J

def key (u : B ⊕ B) : Row B := Sum.elim inl (fun i => inr (inl i)) u

def order (B J : Type) : Pair B J ⊕ (B × J) ≃ Row B × J where
  toFun := Sum.elim (fun t => (key t.1,t.2)) (fun t => (inr (inr t.1),t.2))
  invFun := fun t => t.1.elim (fun z => inl (inl z,t.2))
    (Sum.elim (fun z => inl (inr z,t.2)) (fun z => inr (z,t.2)))
  left_inv := by rintro (⟨x|x,j⟩|⟨x,j⟩) <;> rfl
  right_inv := by rintro ⟨x|x|x,j⟩ <;> rfl

def first (s : Pair B J) := F (e (key s.1,s.2))
def last (s : B × J) := F (e (inr (inr s.1),s.2))

def arrange : Domain F ≃ Domain (first e F) × Domain (last e F) :=
  let h := (order B J).trans e
  (Equiv.piCongrLeft (fun d => (F d).X) h).symm.trans
    (Equiv.sumPiEquivProdPi (fun i => (F (h i)).X))

theorem isIso :
    (env F).IsIso ((env (first e F)).prod (env (last e F))) (arrange e F) := by
  intro I x y
  constructor
  · intro h
    exact ⟨fun i => h (e (key i.1,i.2)),fun i => h (e (inr (inr i.1),i.2))⟩
  rintro ⟨h,k⟩ d
  obtain ⟨⟨a|a|a,j⟩,rfl⟩ := e.surjective d
  · exact h (inl a,j)
  · exact h (inr a,j)
  · exact k (a,j)

variable {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
  {W : World L.series}

def pairRead (R : Read L.series (fun _ => env F)) :
    Read L.series (fun _ => (env (first e F)).prod (env (last e F))) :=
  R.comap (fun _ => (arrange e F).symm)

theorem pair_cost (R : Read L.series (fun _ => env F)) :
    (pairRead e F L R).cost = R.cost :=
  Read.cost_comap (.of_forall fun _ => (isIso e F).symm) R

theorem pair_iff {R : Read L.series (fun _ => env F)}
    {z : W.Val (fun _ => Domain (first e F) × Domain (last e F))} :
    W.Sees (pairRead e F L R) z ↔
      W.Assigns (fun _ => (env (first e F)).prod (env (last e F))) z ∧
      W.Sees R (fun i w => (arrange e F).symm (z i w)) :=
  World.sees_comap (.of_forall fun _ => (isIso e F).symm.local)

theorem recover_first (z : Domain (first e F) × Domain (last e F)) (x : B ⊕ B) (j : J) :
    (arrange e F).symm z (e (key x,j)) = z.1 (x,j) :=
  congrFun (congrArg Prod.fst ((arrange e F).apply_symm_apply z)) (x,j)

theorem recover_last (z : Domain (first e F) × Domain (last e F)) (x : B) (j : J) :
    (arrange e F).symm z (e (inr (inr x),j)) = z.2 (x,j) :=
  congrFun (congrArg Prod.snd ((arrange e F).apply_symm_apply z)) (x,j)

theorem gather {z : W.Val (fun _ => Domain F)} {g : ∀ a, Test K (F a).env}
    (ha : W.Assigns (fun _ => env F) z)
    (h : ∀ a, W.Sees ((g a).read L) (fun i w => z i w a)) :
    W.Sees ((bundle F g).read L) z := by
  rw [read_group,World.sees_finset_sup]
  exact ⟨ha,fun a _ => (World.sees_comap (.of_forall fun _ => project F a)).mpr ⟨ha,h a⟩⟩

variable (m : ℕ) [NeZero m] (H : ℝ)

theorem pair_prepaid :
    pairRead e F L ((prepaid F m H).read L) =
      ((prepaid (first e F) m H).read L).left (fun _ => env (last e F)) ⊔
      ((prepaid (last e F) m H).read L).right (fun _ => env (first e F)) := by
  apply Read.ext
  intro W z ha
  rw [pair_iff,World.sees_sup,World.sees_comap (.of_forall fun _ => Env.local_fst),
    World.sees_comap (.of_forall fun _ => Env.local_snd)]
  constructor
  · rintro ⟨_,h⟩
    refine ⟨⟨ha,gather _ L (World.assigns_prod.mp ha).1 ?_⟩,
      ha,gather _ L (World.assigns_prod.mp ha).2 ?_⟩
    · rintro ⟨x,j⟩
      have hh := pick F L h (e (key x,j))
      simp only [recover_first] at hh
      exact hh
    · rintro ⟨x,j⟩
      have hh := pick F L h (e (inr (inr x),j))
      simp only [recover_last] at hh
      exact hh
  rintro ⟨⟨_,h⟩,_,k⟩
  refine ⟨ha,gather _ L ?_ ?_⟩
  · exact ha.map (.of_forall fun _ => (isIso e F).symm.local)
  intro d
  obtain ⟨⟨x|x|x,j⟩,rfl⟩ := e.surjective d
  · change W.Sees _ (fun i w => (arrange e F).symm (z i w) (e (key (.inl x),j)))
    simp only [recover_first]
    exact pick _ L h (.inl x,j)
  · change W.Sees _ (fun i w => (arrange e F).symm (z i w) (e (key (.inr x),j)))
    simp only [recover_first]
    exact pick _ L h (.inr x,j)
  · simp only [recover_last]
    exact pick _ L k (x,j)

end Goldbach.Arithmetic.Terminal.Batch.Divide
end
end FileGBDivide

section FileGBSeparate
/-!
# 差分行和储备行的共同抬升

记第一列为已经扣掉右行的差分，第二列为右行。
两者可任意相关。第三列只依赖储备输入。共同抬升时，
第一列可以整行消掉第三列。混合顶只在额外给出储备后消去。
-/
noncomputable section
namespace Goldbach.Arithmetic.Small.Join
open OAI.NumberTheory.Beal ProbeCalculus Cone Filter Finset
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {D X Y Z : Type} [Fintype D] [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
  [AddCommGroup Z]
  {A : Env X} {B : Env Y} {W : World L}
  (P : Read L (fun _ => A)) (Q : Read L (fun _ => B))
  (x y : D → X → Z) (z : D → Y → Z) (h t d : D → ℝ)

def rows (A : Env X) (x : D → X → Z) (h : D → ℝ) : Read L (fun _ => A) :=
  univ.sup fun a => Read.tap (up (h a)) (fun _ => x a)

def shows (W : World L) (x : D → X → Z) (h : D → ℝ) (s : W.Val (fun _ => X)) :=
  ∀ a, W.At (up (h a)) (fun i w => x a (s i w))

theorem rows_iff {s : W.Val (fun _ => X)} (hs : W.Assigns (fun _ => A) s) :
    W.Sees (rows A x h) s ↔ shows W x h s := by
  simp only [rows,shows,World.sees_finset_sup,World.sees_tap,mem_univ,forall_true_left,hs,
    true_and]

def plain := P ⊔ rows A x h ⊔ rows A y t
def raiseBy := Q ⊔ rows B z d

def combined (a : D) (s : X × Y) := x a s.1 + z a s.2

def together :=
  P.left (fun _ => B) ⊔ (raiseBy Q z d).right (fun _ => A) ⊔
    rows (A.prod B) (combined x z) h ⊔ (rows A y t).left (fun _ => B)

theorem plain_iff {s : W.Val (fun _ => X)} (hs : W.Assigns (fun _ => A) s) :
    W.Sees (plain P x y h t) s ↔ W.Sees P s ∧ shows W x h s ∧ shows W y t s := by
  rw [plain,World.sees_sup,World.sees_sup,rows_iff _ _ hs,rows_iff _ _ hs,and_assoc]

theorem raise_iff {s : W.Val (fun _ => Y)} (hs : W.Assigns (fun _ => B) s) :
    W.Sees (raiseBy Q z d) s ↔ W.Sees Q s ∧ shows W z d s := by
  rw [raiseBy,World.sees_sup,rows_iff _ _ hs]

theorem together_iff {s : W.Val (fun _ => X × Y)}
    (hs : W.Assigns (fun _ => A.prod B) s) :
    W.Sees (together P Q x y z h t d) s ↔
    W.Sees P (fun i w => (s i w).1) ∧ W.Sees Q (fun i w => (s i w).2) ∧
    shows W z d (fun i w => (s i w).2) ∧ shows W (combined x z) h s ∧
    shows W y t (fun i w => (s i w).1) := by
  obtain ⟨ha,hb⟩ := World.assigns_prod.mp hs
  simp only [together,World.sees_sup,World.sees_comap (.of_forall fun _ => Env.local_fst),
    World.sees_comap (.of_forall fun _ => Env.local_snd),hs,true_and,raise_iff Q z d hb,
    rows_iff _ _ hs,rows_iff _ _ ha,and_assoc]

theorem remove {s : W.Val (fun _ => X × Y)}
    (hs : W.Sees (together P Q x y z h t d) s)
    (hz : shows W z h (fun i w => (s i w).2)) :
    W.Sees (plain P x y h t) (fun i w => (s i w).1) := by
  obtain ⟨hp,_,_,hr,hy⟩ := (together_iff P Q x y z h t d hs.assigns).mp hs
  refine (plain_iff P x y h t hp.assigns).mpr ⟨hp,fun a => ?_,hy⟩
  have hu := (hr a).sub (hz a)
  exact hu.congr (.of_forall fun i => funext fun w => add_sub_cancel_right
    (x a (s i w).1) (z a (s i w).2))

theorem split :
    together P Q x y z h t h =
      (plain P x y h t).left (fun _ => B) ⊔ (raiseBy Q z h).right (fun _ => A) := by
  refine Read.ext fun W s hs => ?_
  rw [World.sees_sup,World.sees_comap (.of_forall fun _ => Env.local_fst),
    World.sees_comap (.of_forall fun _ => Env.local_snd)]
  obtain ⟨ha,hb⟩ := World.assigns_prod.mp hs
  constructor
  · intro ht
    obtain ⟨_,hq,hz,_,_⟩ := (together_iff P Q x y z h t h hs).mp ht
    exact ⟨⟨hs,remove P Q x y z h t h ht hz⟩,hs,(raise_iff Q z h hb).mpr ⟨hq,hz⟩⟩
  rintro ⟨⟨_,hp⟩,_,hq⟩
  obtain ⟨hp,hx,hy⟩ := (plain_iff P x y h t ha).mp hp
  obtain ⟨hq,hz⟩ := (raise_iff Q z h hb).mp hq
  exact (together_iff P Q x y z h t h hs).mpr ⟨hp,hq,hz,fun a => (hx a).add (hz a),hy⟩

theorem charged :
    (together P Q x y z h t h).cost = (plain P x y h t).cost + (raiseBy Q z h).cost := by
  rw [split,Read.cost_prod]

end Goldbach.Arithmetic.Small.Join
end
end FileGBSeparate

section FileGBPairRead
/-!
# 以共同读数支付双份前缀扩展

只需在混合读数上取得探针。旧前缀沿独立副本原样传递。
收费项里两份扩展对应两份底，储备抬升仍只发生在第一份上。
-/
noncomputable section
namespace Goldbach.Arithmetic.Small.Join
open OAI.NumberTheory.Beal ProbeCalculus Cone Filter Finset
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {D X Y Z : Type} [Fintype D] [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
  [AddCommGroup Z]
  {A : Env X} {B : Env Y} {W : World L}
  (P : Read L (fun _ => A)) (Q : Read L (fun _ => B))
  (x y : D → X → Z) (z : D → Y → Z) (h t d : D → ℝ)

theorem old_both {Q : Read L (fun _ => B)} {s : W.Val (fun _ => Y × Y)}
    (ha : W.Assigns (fun _ => B.prod B) s)
    (h : W.Sees Q (fun i w => (s i w).1)) (k : W.Sees Q (fun i w => (s i w).2)) :
    W.Sees (Small.both Q) s := by
  exact World.sees_sup.mpr
    ⟨(World.sees_comap (.of_forall fun _ => Env.local_fst)).mpr ⟨ha,h⟩,
     (World.sees_comap (.of_forall fun _ => Env.local_snd)).mpr ⟨ha,k⟩⟩

theorem separate {T : Read L (fun _ => B.prod B)} {F : Read L (fun _ => B)}
    {e : Asymptotic u}
    (ht : ∀ {W : World L} (s : W.Val (fun _ => X × Y × Y)),
      W.Sees (together P Q x y z h t d) (fun i w => ((s i w).1,(s i w).2.1)) →
      W.Sees (raiseBy Q z d) (fun i w => (s i w).2.2) →
      W.Sees T (fun i w => (s i w).2))
    (hf : (Small.both F).UB (Small.both (raiseBy Q z d) ⊔ T) e) :
    (together P Q x y z h t h).cost + (F.cost+F.cost) ≤
      (together P Q x y z h t d).cost + (raiseBy Q z d).cost + (raiseBy Q z h).cost + e := by
  rw [split]
  refine Small.isolate _ _ ?_ ?_ hf
  · refine Read.le_iff.mpr fun W s hs => ?_
    obtain ⟨hr,hv⟩ := (Small.adjoin_iff _ _).mp hs
    obtain ⟨_,hq,hz,_,_⟩ := (together_iff _ _ _ _ _ _ _ _ hr.assigns).mp hr
    have hh := (World.assigns_prod.mp hs.assigns).2
    refine (World.sees_comap (.of_forall fun _ => Env.local_snd)).mpr
      ⟨hs.assigns,World.sees_sup.mpr ⟨old_both hh ?_ hv,ht s hr hv⟩⟩
    exact (raise_iff Q z d hq.assigns).mpr ⟨hq,hz⟩
  · refine Read.le_iff.mpr fun W s hs => ?_
    obtain ⟨hm,hu⟩ := World.sees_sup.mp hs
    obtain ⟨hr,_⟩ := (Small.adjoin_iff _ _).mp hm
    have hd := ((World.sees_comap (.of_forall fun _ => Env.local_snd)).mp hu).2
    have he := ((World.sees_comap (.of_forall fun _ => Env.local_fst)).mp
      (World.sees_sup.mp hd).1).2
    exact (World.sees_comap (.of_forall fun _ => Env.local_fst)).mpr
      ⟨hs.assigns,remove P Q x y z h t d hr ((raise_iff Q z h he.assigns).mp he).2⟩

end Goldbach.Arithmetic.Small.Join
end

/-!
# 多个不同底的并读

新旧模数和顶高固定，探针容量的下界可以逐行给。
即使底行的全部坐标相关，仍然可按容量差逐项完成。
-/
noncomputable section
namespace Goldbach.Arithmetic.Small
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField Finset
open FlagOverlap (Gets)
open scoped Classical BigOperators

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {K B D X : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
  [Fintype B] [Fintype D] {E : Env X} {I : Sector} {d a : D → ℝ} {H : ℝ}
  {m z : ℕ} [NeZero m] [NeZero z]
  (P : D → BProbe L I (fun _ => B → ModO K z)) (f : D → X → B → ModO K z)

def listenAll (E : Env X) (d : D → ℝ) :=
  univ.sup fun i => listen E (d i) (P i) (f i)

theorem listenAll_iff (hf : ∀ i, E.Typed I (f i))
    {W : World L} {v : W.Val (fun _ => X)} (hv : W.Assigns (fun _ => E) v) :
    W.Sees (listenAll P f E d) v ↔
      ∀ i, Gets W (.full I) (d i) (P i) (fun j w => f i (v j w)) := by
  rw [listenAll,World.sees_finset_sup,and_iff_right hv]
  simp only [mem_univ,forall_true_left]
  exact forall_congr' fun i => (listen_iff (P i) (hf i)).trans (and_iff_right hv)

theorem finishAll (hf : ∀ i, E.Typed I (f i)) (hh : ∀ i, 0 ≤ d i)
    (hd : ∀ i, d i ≤ H) (hp : ∀ i, (P i).Ceil (H-d i)) (hz : m ∣ z)
    (ha : ∀ i, a i ≤ (P i).cap -
      Fintype.card B*((H-d i)*(Module.finrank ℚ K*Real.log m))) :
    (Join.rows E f (fun _ => H) : Read L (fun _ => E)).UB (listenAll P f E d)
      (Asymptotic.const u (I.mass*(Fintype.card D*extra K B H m z - ∑ i, a i))) := by
  have hs : I.mass*(Fintype.card D*extra K B H m z - ∑ i, a i) =
      ∑ i, I.mass*(extra K B H m z - a i) := by
    rw [← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  rw [hs,map_sum]
  exact Read.ub_finset_sup (d := univ) fun i _ =>
    complete (P i) (hf i) (hh i) (hd i) (hp i) hz (ha i)

end Goldbach.Arithmetic.Small
end
end FileGBPairRead

section FileGBParallel
/-!
# 在旧张量行上读取实际前缀

前缀试验先按原包读，补齐时可以先读变换后的列再逐坐标恢复。
这里不把变换后行的联合分布拆成乘积。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Batch.Parallel
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField Filter WindowPrice Finset Board Mixer Sum
open Goldbach.Arithmetic.Small
open scoped Classical BigOperators

variable {K B D J : Type} [Field K] [NumberField K]
  [Fintype B] [Fintype D] [Fintype J] [DecidableEq J] {b : ℕ} {I : Sector}
  (M : Mixer B) (c : J → ℕ) (F : D × (J → Row B) → Pack K b I)
  {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
  {W : World L.series} (m : ℕ) [NeZero m] (H : ℝ) (d : (J → Row B) → ℝ)

abbrev Site (B J : Type) (b : ℕ) := (J → Row B) × Fin b

def line (a : D × Site B J b) (x : Domain F) :=
  M.tensor c (fun i => raw F (a.1,i) x a.2.2) a.2.1

theorem typed_line (a : D × Site B J b) : (env F).Typed I (line M c F a) := by
  intro x y he
  exact congrArg (fun w => M.tensor c w a.2.1) (funext fun i =>
    congrFun (typed_raw F (a.1,i) he) a.2.2)

def paid :=
  Join.raiseBy ((prepaid F m H).read L) (line M c F) (fun a => d a.2.1)

theorem paid_iff {x : W.Val (fun _ => Domain F)} (hx : W.Assigns (fun _ => env F) x) :
    W.Sees (paid M c F L m H d) x ↔ W.Sees ((prepaid F m H).read L) x ∧
      ∀ a, W.At (up (d a.2.1)) (fun i w => line M c F a (x i w)) :=
  Join.raise_iff _ _ _ hx

theorem from_raw {x : W.Val (fun _ => Domain F)}
    (h : W.Sees ((prepaid F m H).read L) x) (a : D × Site B J b) :
    W.At (up H) (fun i w => modO m (line M c F a (x i w))) := by
  have hv : W.At (up H) (fun i w j => modO m (raw F (a.1,j) (x i w) a.2.2)) := by
    refine World.at_pi.mpr fun j => ?_
    have hh := pick F L (g := fun r => (F r).all + Plain.prior (F r) m H) h (a.1,j)
    rw [Test.read_add,Plain.read_prior,World.sees_sup,World.sees_tap] at hh
    exact (World.at_pi.mp hh.2.2) a.2.2
  refine (hv.map (fun _ y => M.tensor c y a.2.1)).congr ?_
  exact .of_forall fun i => funext fun w =>
    (M.tensor_map c (modO m).toAddMonoidHom (fun j => raw F (a.1,j) (x i w) a.2.2) a.2.1).symm

theorem to_raw {x : W.Val (fun _ => Domain F)}
    (h : ∀ a, W.At (up H) (fun i w => modO m (line M c F a (x i w))))
    (a : D × (J → Row B)) :
    W.At (up H) (fun i w k => modO m (raw F a (x i w) k)) := by
  refine World.at_pi.mpr fun k => ?_
  have hv : W.At (up H) (fun i w j => modO m (line M c F (a.1,j,k) (x i w))) :=
    World.at_pi.mpr fun j => h (a.1,j,k)
  refine (hv.map (fun _ y => M.backward c y a.2)).congr ?_
  refine .of_forall fun i => funext fun w => ?_
  have he :
      (fun j => modO m (line M c F (a.1,j,k) (x i w))) =
      M.tensor c (fun j => modO m (raw F (a.1,j) (x i w) k)) := by
    funext j
    exact M.tensor_map c (modO m).toAddMonoidHom (fun j => raw F (a.1,j) (x i w) k) j
  change M.backward c (fun j => modO m (line M c F (a.1,j,k) (x i w))) a.2 = _
  rw [he,M.undo]

theorem upgrade (n : ℕ) [NeZero n] {x : W.Val (fun _ => Domain F)}
    (hp : W.Sees (paid M c F L m H d) x)
    (h : ∀ a, W.At (up H) (fun i w => modO n (line M c F a (x i w)))) :
    W.Sees (paid M c F L n H d) x := by
  obtain ⟨hb,ha⟩ := (paid_iff M c F L m H d hp.assigns).mp hp
  refine (paid_iff M c F L n H d hp.assigns).mpr ⟨Divide.gather F L hp.assigns ?_,ha⟩
  intro a
  have he := pick F L (g := fun r => (F r).all + Plain.prior (F r) m H) hb a
  rw [Test.read_add,World.sees_sup] at he
  rw [Test.read_add,Plain.read_prior,World.sees_sup,World.sees_tap]
  exact ⟨he.1,he.1.assigns,to_raw M c F L n H h a⟩

end Goldbach.Arithmetic.Terminal.Batch.Parallel
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Batch.Parallel
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField Filter WindowPrice Finset Board Mixer Sum
open Goldbach.Arithmetic.Small OAI.NumberTheory.Beal.Jets
open scoped Classical BigOperators

variable {K B D J : Type} [Field K] [NumberField K]
  [Fintype B] [Fintype D] [Fintype J] [DecidableEq J] {b : ℕ} {I : Sector}
  (M : Mixer B) (c : J → ℕ) (F : B × (J → Row B) → Pack K b I)
  {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
  {W : World L.series} (m : ℕ) [NeZero m] (H : ℝ) (d : (J → Row B) → ℝ)

variable (n : ℕ) [NeZero n]

def twins (a : Site B J b) (x : Domain F × Domain F) : B ⊕ B → ModO K n :=
  Sum.elim (fun i => modO n (line M c F (i,a) x.1))
    (fun i => modO n (line M c F (i,a) x.2))

theorem twins_typed (a : Site B J b) :
    ((env F).prod (env F)).Typed I (twins M c F n a) := by
  intro x y h
  funext i
  cases i with
  | inl i => exact congrArg (modO n) (typed_line M c F (i,a) h.1)
  | inr i => exact congrArg (modO n) (typed_line M c F (i,a) h.2)

theorem double_read :
    Small.both (paid M c F L n H d) ≤ Small.both (paid M c F L m H d) ⊔
      Join.rows ((env F).prod (env F)) (twins M c F n) (fun _ => H) := by
  refine Read.le_iff.mpr fun W x hx => ?_
  obtain ⟨hp,hr⟩ := World.sees_sup.mp hx
  have hv := (Join.rows_iff _ _ hx.assigns).mp hr
  have h₁ := ((World.sees_comap (.of_forall fun _ => Env.local_fst)).mp
    (World.sees_sup.mp hp).1).2
  have h₂ := ((World.sees_comap (.of_forall fun _ => Env.local_snd)).mp
    (World.sees_sup.mp hp).2).2
  refine Join.old_both hx.assigns (upgrade M c F L m H d n h₁ ?_)
    (upgrade M c F L m H d n h₂ ?_)
  · rintro ⟨i,a⟩
    exact (World.at_pi.mp (hv a)) (inl i)
  · rintro ⟨i,a⟩
    exact (World.at_pi.mp (hv a)) (inr i)

set_option maxHeartbeats 900000 in
theorem double_price
    (P : Site B J b → BProbe L.series I (fun _ => B ⊕ B → ModO K n)) (a : Site B J b → ℝ)
    (hh : ∀ i, 0 ≤ d i) (hd : ∀ i, d i ≤ H)
    (hp : ∀ i, (P i).Ceil (H-d i.1)) (hz : m ∣ n)
    (ha : ∀ i, a i ≤ (P i).cap -
      Fintype.card (B ⊕ B)*((H-d i.1)*(Module.finrank ℚ K*Real.log m))) :
    (Small.both (paid M c F L n H d)).UB (Small.both (paid M c F L m H d) ⊔
      listenAll P (twins M c F n) ((env F).prod (env F)) (fun i => d i.1))
      (Asymptotic.const L.U (I.mass*
        (Fintype.card (Site B J b)*Small.extra K (B ⊕ B) H m n - ∑ i, a i))) := by
  have h := finishAll (K := K) (B := B ⊕ B) (D := Site B J b) (E := (env F).prod (env F))
    (I := I) (L := L.series) (a := a) (H := H) (m := m) (z := n)
    (d := fun i : Site B J b => d i.1) P (twins M c F n) (twins_typed M c F n)
    (fun i => hh i.1) (fun i => hd i.1) hp hz ha
  exact (h.sup_left _).mono (double_read M c F L m H d n) le_rfl

end Goldbach.Arithmetic.Terminal.Batch.Parallel
end
end FileGBParallel

section FileGBTagRule
/-!
# 从整棵树只取当前标签的分支

旧行可能带有任意其他标签。对选中标签逐叶递推，足够覆盖
该标签的母带就可读出它的全部阶数，不要求新网格切开旧行的标签。
-/
noncomputable section
namespace Goldbach.Arithmetic.Fan
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Jets Profile
open Goldbach.Cubic.Period.Family
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {b n : ℕ} {J : Sector}
  {η κ : ℝ} {E : Type} [Fintype E]
  (R : Leaf K b) (S : ℕ → Stage K b) {V : Type} [Finite V]
  (B : Module.Basis V ℤ (𝓞 K)) (r : ℕ → Fin b → ℝ) (H ℓ : ℝ)
  (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ)) (Z : E → Band)

theorem individual (h : Stretch η)
    (T : Tree η n J) (a : Path n → E → ℕ) (e : E) (ha : ∀ i, a i e ≤ 1)
    (D : Band) (hz : h.wide n D ≤ Z e) (t : ℝ) (ht : 0 ≤ t) (hh : 3^n*t ≤ H) :
    (assemble R S B r H ℓ s Z T a).Gives (s e).tag D (∑ i, a i e) t := by
  induction T generalizing D t with
  | @leaf J _ =>
    rw [assemble,Finset.sum_eq_single_of_mem (default : Path 0) (mem_univ _)
      (fun i _ hi => (hi (Subsingleton.elim ..)).elim)]
    simp only [pow_zero,one_mul] at hh
    rw [Stretch.zero] at hz
    rcases Nat.eq_zero_or_pos (a default e) with he|he
    · rw [he]
      exact Pack.zero _ _ _ _
    have ho : a default e = 1 := Nat.le_antisymm (ha _) he
    rw [ho]
    intro v κ L hl W x hx i
    exact Pack.raw_one J R s (a default) Z e he hz hh L hx i
  | @join n g he u v ih ik =>
    have ht' : 0 ≤ 3*t := by positivity
    have h₁ : 3^n*(3*t) ≤ H := by rwa [← mul_assoc,← pow_succ]
    have h₂ : t ≤ H := le_trans (le_mul_of_one_le_left ht (one_le_pow₀ (by norm_num))) hh
    have hz' : h.wide n (g.leaf D) ≤ Z e := by rw [h.succ g he]; exact hz
    rw [assemble,split_paths]
    intro v' κ' L hl W x hx i
    exact Pack.together _ _ (S n) B (r n) H ℓ le_rfl h₂
      (ih (a ∘ addBit false) (fun i => ha _) _ hz' _ ht' h₁)
      (ik (a ∘ addBit true) (fun i => ha _) _ hz' _ ht' h₁) L hx i


variable {D : Type} [Fintype D]

theorem chosen (h : Stretch η) (T : Tree η n J) (a : Path n → E → ℕ)
    (u : D → Goldbach.Cubic.Period.Band Gal(K/ℚ)) (p : D → E) (q : D → ℕ)
    (hu : Goldbach.Cubic.Period.Arch.DisjointTags u) (hp : ∀ i, s (p i) = u i)
    (ha : ∀ i j, a j (p i) ≤ 1) (hq : ∀ i, ∑ j, a j (p i) = q i)
    (hk : 0 < κ) (hz : ∀ e, windows s h n hk e ≤ Z e)
    (t : ℝ) (ht : 0 ≤ t) (hh : 3^n*t ≤ H) :
    (assemble R S B r H ℓ s Z T a).Marks u q (fun I => I.scale κ hk) t := by
  intro g I hc
  rcases Mixer.pick_cell u hu g I.lo with h₀|⟨i,h₀⟩
  · rw [h₀]
    exact Pack.zero _ _ _ _
  have hm : (u i).tag = g ∧ I.lo ∈ Set.Ico (u i).lo (u i).hi := by
    let z : D → ℕ := Pi.single i 1
    have he := h₀ z
    rw [counts,Finset.sum_eq_single_of_mem i (mem_univ _)] at he
    · split_ifs at he with h₁ h₂
      · exact ⟨h₁,h₂⟩
      · simp [z] at he
      · simp [z] at he
    · intro j _ hj
      simp [z,hj]
  have hv : h.wide n (I.scale κ hk) ≤ Z (p i) := by
    refine le_trans ?_ (hz _)
    apply h.monotone
    have he : actualBand s (p i) = actualBand u i := by simp only [actualBand,hp]
    rw [he]
    have h₁ := Band.le_iff.mp (inside u hc hm.2)
    exact Band.le_iff.mpr ⟨mul_le_mul_of_nonneg_left h₁.1 hk.le,
      mul_le_mul_of_nonneg_left h₁.2 hk.le⟩
  rw [h₀,← hq i,← hm.1,← hp i]
  intro v' κ' L hl W x hx k
  exact individual R S B r H ℓ s Z h T a (p i) (ha i) _ hv t ht hh L hx k

end Goldbach.Arithmetic.Fan
end

/-!
# 同一首标签经任意旧张量门保留

只在固定首行的旧坐标内作整数线性组合。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Batch.Parallel
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField Filter WindowPrice Finset Board Mixer Sum
open Goldbach.Arithmetic.Small OAI.NumberTheory.Beal.Jets
open scoped Classical BigOperators

variable {K B J : Type} [Field K] [NumberField K]
  [Fintype B] [Fintype J] [DecidableEq J] {b : ℕ} {I : Sector}
  (M : Mixer B) (c : J → ℕ)
  (F : (B ⊕ B) × (J → Row B) → Pack K b I)
  (R : B × (J → Row B) → Pack K b I)
  {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
  {W : World L.series} (m : ℕ) [NeZero m] (H : ℝ) (d : (J → Row B) → ℝ)
  {E : Type} [Fintype E] (u : E → Goldbach.Cubic.Period.Band Gal(K/ℚ))
  (q : B → E → ℕ) (hk : 0 < κ)
open Goldbach.Cubic.Period.Family

theorem tensor_marks (x : (J → Row B) → W.Val (fun _ => 𝓞 K)) (a : J → Row B)
    (k : B) (hx : ∀ i, markedOn u (q k) L W (.full I) hk H (x i)) :
    markedOn u (q k) L W (.full I) hk H (fun i w => M.tensor c (fun j => x j i w) a) := by
  intro g D hc
  simp only [Mixer.tensor,zsmul_eq_mul]
  exact Branches.point_sum univ
    (x := fun j i w => ((∏ t, M.entry (c t) (a t) (j t) : ℤ) : 𝓞 K) * x j i w)
    fun j => (hx j g D hc).linear _

theorem line_marks [L.WindowLaws]
    (hm : ∀ k i, (F (inl k,i)).Marks u (q k) (fun D => D.scale κ hk) H)
    {x : W.Val (fun _ => Domain F)} (hx : W.Sees ((prepaid F m H).read L) x)
    (a : Site B J b) (k : B) :
    markedOn u (q k) L W (.full I) hk H (fun i w => line M c F (inl k,a) (x i w)) := by
  refine tensor_marks M c L H u q hk (I := I)
    (fun j i w => raw F (inl k,j) (x i w) a.2) a.1 k fun j => ?_
  have hp := pick F L (g := fun r => (F r).all + Plain.prior (F r) m H) hx (inl k,j)
  rw [Test.read_add,World.sees_sup] at hp
  exact Pack.actual _ u _ hk (hm k j) hp.1 a.2

end Goldbach.Arithmetic.Terminal.Batch.Parallel
end

/-!
# 右平移回到同一组原整数

把输入和储备统一施以逆自同构。分支上的标号乘回该自同构，
整数门与取模均相容。探针沿满射拉回，故不损失任何容量。
-/
noncomputable section
namespace Goldbach.Arithmetic.Schedule.Shift
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField Finset Sum
open ProbeCalculus.BProbe
open FlagOverlap (Gets reduceTuple gets_pull basal)
open OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.LatticeData
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
  {C : Cut} {D : Band} {d : ℝ} {m n : ℕ}
  {x : W.Val (fun _ => 𝓞 K)} (z : Gal(K/ℚ))

def action : 𝓞 K →+ 𝓞 K where
  toFun r := z⁻¹ • r
  map_zero' := smul_zero _
  map_add' := smul_add _

theorem tap (h : W.HasTapMod C d m x) : W.HasTapMod C d m (z⁻¹ • x) :=
  h.map fun _ => action z

theorem branches {g : Gal(K/ℚ)} (h : Branches L W g C D n d x) :
    Branches L W (g*z) C D n d (z⁻¹ • x) := by
  induction h with
  | basal h => exact .basal (tap z h)
  | known h => exact .known (tap z h)
  | leaf h =>
    apply Branches.leaf
    rw [mul_smul,smul_inv_smul]
    exact h
  | add _ _ hx hy =>
    rw [smul_add]
    exact .add hx hy
  | @linear _ _ _ _ y _ c ih =>
    have he : z⁻¹ • (c • y) = (z⁻¹ • c) • (z⁻¹ • y) := by
      funext i w
      exact smul_mul' z⁻¹ c (y i w)
    rw [he]
    exact ih.linear _
  | narrow _ hy hdx ih =>
    refine .narrow ih (hy.map (fun _ => action z)) ?_
    rw [← smul_sub]
    exact tap z hdx
  | @product _ _ _ _ _ _ y w ht _ _ hy hw =>
    have he : z⁻¹ • (y*w) = (z⁻¹ • y)*(z⁻¹ • w) := by
      funext i r
      exact smul_mul' z⁻¹ (y i r) (w i r)
    rw [he]
    exact .product ht hy hw


variable {E B : Type} [Fintype E] [Fintype B]
  {u : E → Goldbach.Cubic.Period.Band Gal(K/ℚ)} {a : E → ℕ} {hk : 0 < κ}

theorem translated (h : markedOn u a L W C hk d x) :
    markedOn (rotate u z) a L W C hk d (z⁻¹ • x) := by
  intro g I hc
  have he : counts (rotate u z) a g I.lo = counts u a (g*z⁻¹) I.lo := by
    refine sum_congr rfl fun e _ => ?_
    have hh : (rotate u z e).tag = g ↔ (u e).tag = g*z⁻¹ := eq_mul_inv_iff_mul_eq.symm
    simp only [hh]
    rfl
  have hp := branches z (h (g*z⁻¹) I hc)
  rw [inv_mul_cancel_right] at hp
  rw [he]
  exact hp

def residue (n : ℕ) : ModO K n →+ ModO K n :=
  ModO.liftAdd ((modO n).toAddMonoidHom.comp (action z)) ModO.smul_self

theorem sample (n : ℕ) (r : 𝓞 K) :
    residue z n (modO n r) = modO n (z⁻¹ • r) := by
  rw [residue,ModO.liftAdd_modO]
  rfl

theorem onto (n : ℕ) : Function.Surjective (residue z n) := by
  intro r
  obtain ⟨s,rfl⟩ := modO_surjective r
  exact ⟨modO n (z • s),by rw [sample,inv_smul_smul]⟩

def rows (B : Type) (n : ℕ) : (B → ModO K n) →+ (B → ModO K n) where
  toFun r j := residue z n (r j)
  map_zero' := funext fun _ => map_zero _
  map_add' r s := funext fun j => map_add _ (r j) (s j)

theorem full (B : Type) (n : ℕ) : Function.Surjective (rows z B n) := by
  intro x
  choose y hy using fun j => onto z n (x j)
  exact ⟨y,funext hy⟩

theorem reduce (n : ℕ) (s : B → W.Val (fun _ => 𝓞 K)) :
    (fun i w => rows z B n (reduceTuple n W s i w)) =
      reduceTuple n W (fun j => z⁻¹ • s j) := by
  funext i w j
  exact sample z n (s j i w)


theorem test_join (M : Mixer B) (c : ℕ) (s t : B ⊕ B → W.Val (fun _ => 𝓞 K)) (k : B ⊕ B) :
    M.test c (joinRows (fun i => z⁻¹ • s i) (fun i => z⁻¹ • t i)) k =
      z⁻¹ • M.test c (joinRows s t) k := by
  funext i w
  have he : (fun j => joinRows (fun a => z⁻¹ • s a) (fun a => z⁻¹ • t a) j i w) =
      (action z) ∘ (fun j => joinRows s t j i w) := by
    funext j
    cases j with
    | inl j => exact (smul_add z⁻¹ (s (inl j) i w) (t (inl j) i w)).symm
    | inr j => rfl
  rw [Mixer.test,he]
  exact (M.direct (action z) (fun j => joinRows s t j i w) c k).symm

variable [IsGalois ℚ K] [LinearOrder Gal(K/ℚ)] [NeZero m] [NeZero n]
  {M : Mixer B} {ρ : ℝ} {r j c : ℕ} {δ : B → ℝ}
  {G : Layout M ρ r j δ} {q : B → E → ℕ} {H b : ℝ}

set_option maxHeartbeats 1000000 in
theorem pull_back (hd : 0 ≤ d) (hh : d ≤ H)
    (P : Both M G (rotate u z) q L hk C d H c m n b) :
    Nonempty (Both M G u q L hk C d H c m n b) := by
  refine ⟨⟨P.probe.pull (fun _ => rows z (B ⊕ B) n),
    P.ceil.pull (sub_nonneg.mpr hh) _,?_,?_⟩⟩
  · rw [cap_pull _ _ (.of_forall fun _ => full z _ _)]
    exact P.gain
  intro W x y hx hy hm hn hv ht
  rw [gets_pull hd (basal hy n),reduce]
  refine P.supplied (x := fun j => z⁻¹ • x j) (y := fun j => z⁻¹ • y j)
    (fun j => tap z (hx j)) (fun j => tap z (hy j)) (fun j => tap z (hm j))
    (fun j => tap z (hn j)) (fun j => translated z (hv j)) ?_
  intro k
  rw [test_join]
  exact tap z (ht k)

end Goldbach.Arithmetic.Schedule.Shift
end

/-!
# 把平均费放入同一把探针

固定素位选择一笔不低于平均的旋转费。只下调容量的声明值，
同一右平移用于所有底行和所有批坐标。
-/
noncomputable section
namespace Goldbach.Arithmetic.Schedule
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField Finset Terminal.Scale
open OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic.Period Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.LatticeData
open scoped Classical

variable {B E : Type} [Fintype B] [Fintype E]
  {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [LinearOrder Gal(K/ℚ)]
  {v : FinPlace K} {κ ρ : ℝ} {r j : ℕ} {δ : B → ℝ}
  (M : Mixer B) (G : Layout M ρ r j δ)
  (u : E → Goldbach.Cubic.Period.Band Gal(K/ℚ)) (q : B → E → ℕ)
  (rates : ∀ p : Nat.Primes, ℝ → LatticeData p)
  (labs : ∀ v : FinPlace K, Prism v.resPrime K) (x : ℝ)
  (S : Finset Nat.Primes) (f t : ℕ)

theorem best (v : FinPlace K) :
    ∃ z, M.assessed rates labs x u q 2 j G.t v ≤ M.bill rates labs x u q 2 j G.t v z := by
  obtain ⟨z,_,hz⟩ := exists_max_image univ (M.bill rates labs x u q 2 j G.t v) univ_nonempty
  refine ⟨z,?_⟩
  rw [Mixer.assessed,div_le_iff₀ (by positivity),mul_comm,← card_univ,← nsmul_eq_mul,
    ← sum_const]
  exact sum_le_sum hz

def priced (v : FinPlace K) : Prop :=
  let _ := (rates v.resPrime x).sized
  (actual v (rates v.resPrime x).mesh).Rate (labs v) 2 ρ

set_option maxHeartbeats 1250000 in
theorem at_average (av : Available v (labs v)) (hp : v.resPrime ∈ S)
    (hR : priced (ρ := ρ) rates labs x v) (hr : 1 ≤ r)
    (hQ : ∀ i, ∑ e, q i e ≤ r) (hJ : (rates v.resPrime x).covers u)
    (L : ScaledModel v κ) (hk : 0 < κ) (C : Cut) (d H : ℝ) (hd : 0 ≤ d) (he : d ≤ H)
    (hu : ((r:ℝ)+↑(1+t*f:ℕ))*ρ ≤ H-d-G.U) (hf : r+⌈ρ*G.U⌉₊ ≤ f) :
    Nonempty (Both M G u q L hk C d H 2 (powers (base S) f t) (powers (base S) f (1+t))
      (M.assessed rates labs x u q 2 j G.t v)) := by
  let _ := (rates v.resPrime x).sized
  obtain ⟨z,hz⟩ := best M G u q rates labs x v
  obtain ⟨P⟩ := insert_at M G (rotate u z) q L hk C d H 2 (rates v.resPrime x).mesh
    (labs v) S f t av hp hd hR (by decide) hr hQ hJ hu hf
  obtain ⟨Q⟩ := Shift.pull_back z (u := u) hd he P
  exact ⟨⟨Q.probe,Q.ceil,hz.trans Q.gain,Q.supplied⟩⟩

end Goldbach.Arithmetic.Schedule
end
end FileGBTagRule

section FileGBPriorJet
/-!
# 一个素位上的前缀扣除

在共同商环上先读标记，再加前缀。只取已包含的素数幂所给的核，
对其余互素部分不要求容量达到等号。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset
open ProbeCalculus.BProbe
open Real (log)

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
  {K : Type} [Field K] [NumberField K]
  {m n d : ℕ} [NeZero m] [NeZero d] [NeZero n] {t : ℝ}

theorem cut_inside (hd : d ∣ n) (hm : m ∣ n) (h : d ∣ m) (ht : 0 ≤ t) :
    (cut K hd t : BProbe L I (fun _ => ModO K n)) ≤ cut K hm t := by
  let φ := pullModel L I (X := fun _ => ModO K n) (integerMul m)
  refine φ.recover (cut_le hm ht) ?_ (cut_le hd ht) (clear_dvd (cut_clear hd t) h)
  change (tap t : BProbe L I (fun _ => ModO K n)).cap -
      ((tap t : BProbe L I (fun _ => ModO K n)).pull (integerMul m)).cap ≤
    (cut K hm t : BProbe L I (fun _ => ModO K n)).cap -
      ((cut K hm t : BProbe L I (fun _ => ModO K n)).pull (integerMul m)).cap
  rw [cut_clear,cap_bot,sub_zero,cap_drop ht hm,cap_cut hm ht]

theorem cut_saving (P : BProbe L I (fun _ => ModO K n)) (hm : m ∣ n)
    (hd : d ∣ m) (ht : 0 ≤ t) (hp : P.Ceil t) :
    (cut K hm t).defect P ≤ t*(Module.finrank ℚ K * log m) -
      (P.cap - (P.pull (integerMul d)).cap) := by
  let φ := pullModel L I (X := fun _ => ModO K n) (integerMul d)
  have h := hd.trans hm
  have he : (P.pull (integerMul d)).cap = P.defect (cut K h t) := by
    have ha : (tap t : BProbe L I (fun _ => ModO K n)).cap -
        ((tap t : BProbe L I (fun _ => ModO K n)).pull (integerMul d)).cap ≤
        (cut K h t : BProbe L I (fun _ => ModO K n)).cap := by
      rw [cap_drop ht h,cap_cut h ht]
    have hw : ((P ⊔ cut K h t).pull (integerMul d)).cap = P.defect (cut K h t) :=
      φ.between (cut_clear h t) ha le_sup_right (sup_le ((le_tap ht).mpr hp) (cut_le h ht))
    rwa [pull_sup,cut_clear,sup_bot_eq] at hw
  have hl := BProbe.defect_mono (le_refl P) (cut_inside h hm hd ht)
  rw [he]
  unfold BProbe.defect at hl ⊢
  rw [sup_comm (cut K hm t) P]
  rw [cap_cut hm ht] at hl
  linarith only [hl]

end OAI.NumberTheory.Beal.Jets
end


noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Table
open OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset
open ProbeCalculus.BProbe
open Real (log)
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} {P : Prism v.resPrime K} {b : Budget v.resPrime}
  {A D : Type} [Fintype D] [Fintype A] [LinearOrder A]
  (G : Table v.resPrime K D A) (T : Frame L.series P b)
  {m n j r : ℕ} [NeZero m] [NeZero n] {t R : ℝ}
  (hn : v.resPrime.val^b.n ∣ n) (I : Sector) {q : D → A → ℕ}

set_option maxHeartbeats 760000 in
theorem local_digits (hl : G.legal b) (hr : 1 ≤ r) (hb : 2*r ≤ b.n)
    (hq : ∀ d a, q d a ≤ r) (ht : G.fits b t)
    (h₁ : G.Rate P 1 R) (hp : G.Rate P v.resPrime.val R)
    (hu : ((r:ℝ)+j)*R ≤ t) :
    (G.bundle T I hn q t).cap -
      ((G.bundle T I hn q t).pull (integerMul (v.resPrime.val^j))).cap =
      j*log v.resPrime.val*G.radial q := by
  have hu₀ : (r:ℝ)*R ≤ t :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg j)) h₁.pos.le).trans hu
  have hc := G.leaf_cost (L := L) T hn I hr hl hb hq ht h₁ hu₀
  have hx := G.bundle_gain T I hn hl hr hb hq ht (c := v.resPrime.val)
    (j := j) v.resPrime.property.pos (t := 0) le_rfl ht.1
    (hp.contact_bound (by simpa only [sub_zero] using hu))
  have hmass : (∑ i, G.mass q t i) = G.volume q * t := by
    rw [G.sum_mass,volume,Finset.sum_mul]
    simp only [mul_assoc]
  rw [tap_zero,defect_bot,G.gain_split,cp_norm_p,Real.log_inv,hmass] at hx
  rw [hc,hx]
  ring

set_option maxHeartbeats 800000 in
theorem prefix_bill (hm : m ∣ n) (hd : v.resPrime.val^j ∣ m)
    (hl : G.legal b) (hr : 1 ≤ r) (hb : 2*r ≤ b.n)
    (hq : ∀ d a, q d a ≤ r) (ht : G.fits b t)
    (h₁ : G.Rate P 1 R) (hp : G.Rate P v.resPrime.val R)
    (hu : ((r:ℝ)+j)*R ≤ t) :
    (cut K hm t).defect (G.bundle T I hn q t) ≤
      t*(Module.finrank ℚ K*log m) - j*log v.resPrime.val*G.radial q := by
  letI : NeZero (v.resPrime.val^j) := ⟨pow_ne_zero _ v.resPrime.property.ne_zero⟩
  rw [← G.local_digits (L := L) T hn I hl hr hb hq ht h₁ hp hu]
  exact cut_saving _ hm hd ht.1 (G.bundle_ceiling T I hn q ht)

end OAI.NumberTheory.Beal.Jets.Table
end


noncomputable section
namespace Goldbach.Arithmetic.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField WindowPrice Finset Jets
open scoped Classical BigOperators

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
  {X K : Type} [Finite X] [Nonempty X] [Field K] [NumberField K] {E : Env X}
  {m n : ℕ} [NeZero m] [NeZero n] {t : ℝ}

theorem at_digit (R : Read L (fun _ => E)) (P : BProbe L I (fun _ => ModO K n))
    {x : X → 𝓞 K} (hx : E.Typed I x) (hm : m ∣ n) (ht : 0 ≤ t)
    (hp : ∀ {W : World L} {y : W.Val (fun _ => X)}, W.Sees R y →
      W.Supplies (.full I) P (fun i z => modO n (x (y i z)))) :
    (Read.tap (up t) (fun _ z => modO m (x z)) : Read L (fun _ => E)).UB R
      (Asymptotic.const u (I.mass*(cut K hm t).defect P)) := by
  have he : ∀ᶠ i in u, ((fun _ : ι => E) i).Typed I (fun z => modO n (x z)) :=
    .of_forall fun _ => hx.post (modO n)
  have h := Probe.read_ub he (cut K hm t : BProbe L I (fun _ => ModO K n)).raw P.raw
  rw [BProbe.defect_raw] at h
  refine h.mono (Read.le_iff.mpr fun W z hz => ?_) (Read.le_iff.mpr fun W z hz => ?_)
  · have hl := (World.sees_read he).mp hz
    rw [cut,BProbe.raw_pull,BProbe.raw_tap ht,World.has_pull] at hl
    have ha := (World.has_tap.mp hl.2.2).2
    simp_rw [down_modO] at ha
    exact World.sees_tap.mpr ⟨hl.1,ha⟩
  exact (World.sees_read he).mpr ⟨hz.assigns,World.supplies_full.mp (hp hz)⟩

variable {b : ℕ} {v : FinPlace K} {κ : ℝ} (M : ScaledModel v κ)
  (F : Pack K b I)

set_option maxHeartbeats 1050000 in
theorem add_digits (P : BProbe M.series I (fun _ => ModO K n))
    (hm : m ∣ n) (ht : 0 ≤ t) {d : ℝ} (hd : (cut K hm t).defect P ≤ d)
    (hp : ∀ {W : World M.series} {y : W.Val (fun _ => F.X)}, W.Sees (F.all.read M) y →
      ∀ i, W.Supplies (.full I) P (fun j z => modO n (F.out (y j z) i))) :
    ((Plain.prior F m t).read M).UB (F.all.read M)
      (Asymptotic.const M.U (I.mass*b*d)) := by
  let g := fun i : Fin b => (Read.tap (up t) (fun _ z => modO m (F.out z i)) :
    Read M.series (fun _ => F.env))
  have h (i : Fin b) : (g i).UB (F.all.read M) (Asymptotic.const M.U (I.mass*d)) :=
    (at_digit _ P (F.typed.post (fun w => w i)) hm ht (fun hx => hp hx i)).weaken
      (Asymptotic.const_le.mpr (mul_le_mul_of_nonneg_left hd I.mass_pos.le))
  have h₁ : (Plain.prior F m t).read M ≤ univ.sup g := by
    rw [Plain.read_prior]
    refine Read.le_iff.mpr fun W z hz => World.sees_tap.mpr ⟨hz.assigns,World.at_pi.mpr ?_⟩
    exact fun i => (World.sees_tap.mp ((World.sees_finset_sup.mp hz).2 i (mem_univ _))).2
  have h₂ := Read.ub_finset_sup (d := (univ : Finset (Fin b))) (R := g) (S := fun _ => F.all.read M)
    (e := fun _ => Asymptotic.const M.U (I.mass*d)) (fun i _ => h i)
  rw [← map_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h₂
  rw [show I.mass*(b:ℝ)*d = b*(I.mass*d) by ring]
  exact h₂.mono h₁ (Finset.sup_le fun _ _ => le_rfl)

end Goldbach.Arithmetic.Prior
end


noncomputable section
namespace Goldbach.Arithmetic.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Jets ProbeCalculus Cone Filter NumberField WindowPrice Finset
open Goldbach.Cubic.Period.Family
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [LinearOrder Gal(K/ℚ)]
variable {b m N r j : ℕ} [NeZero m] {I : Sector} {v : FinPlace K}
  {κ t R : ℝ} (M : ScaledModel v κ) [M.WindowLaws] (F : Pack K b I)
  {E D : Type} [Fintype E] [Fintype D] (u : E → Goldbach.Cubic.Period.Band Gal(K/ℚ))
  (a : E → ℕ) (J : Mesh v.resPrime N D) {P : Prism v.resPrime K}

theorem bounded_orders (hq : ∑ e, a e ≤ r) :
    ∀ d z, marks u J a d z ≤ r := by
  intro d z
  refine le_trans ?_ hq
  unfold marks Mesh.orders
  refine Finset.sum_le_sum fun e _ => ?_
  split_ifs <;> simp

set_option maxHeartbeats 1550000 in
theorem prefix_allowance (av : Available v P) (hk : 0 < κ) (hr : 1 ≤ r)
    (hm : v.resPrime.val^j ∣ m) (hq : ∑ e, a e ≤ r)
    (hu : onMesh u J) (h₁ : (actual v J).Rate P 1 R)
    (hp : (actual v J).Rate P v.resPrime.val R)
    (ht : ((r:ℝ)+j)*R ≤ t)
    (hmarks : F.Marks u a (fun D => D.scale κ hk) t) :
    ((Plain.prior F m t).read M).UB (F.all.read M)
      (Asymptotic.const M.U (I.mass*b*(t*Plain.slope K m -
        j*Real.log v.resPrime.val * depth (withOrders u a)))) := by
  have ht₀ : 0 ≤ t := (mul_nonneg (by positivity) h₁.pos.le).trans ht
  obtain ⟨b',hh,hlegal,hb⟩ := (actual v J).sized ht₀ r
  obtain ⟨T,hT⟩ := choose_ready av M hk b'
  let n := v.resPrime.val^b'.n*m
  haveI : NeZero n := ⟨mul_ne_zero (pow_ne_zero _ v.resPrime.prop.ne_zero) (NeZero.ne _)⟩
  have hn : v.resPrime.val^b'.n ∣ n := dvd_mul_right ..
  have hz : m ∣ n := dvd_mul_left ..
  have hd := (actual v J).prefix_bill (L := M) T hn I hz hm hlegal hr hb
    (bounded_orders u a J hq) hh h₁ hp ht
  have he : (actual v J).radial (marks u J a) = depth (withOrders u a) :=
    (moments u a hu (Prism.branchEquiv (Prism.atPlace v))).2
  rw [he] at hd
  refine add_digits M F _ hz ht₀ hd ?_
  intro W y hx i
  exact give u a J (d := 0) hT hn hu hh hlegal ((Nat.mul_le_mul_left 2 hq).trans hb)
    (World.hasTapMod_of_nonpos (hx.assigns.typed (.of_forall fun _ => F.typed.post (fun z => z i)))
      (hx.assigns.zero.map fun _ z => F.out z i) le_rfl) (F.actual u a hk hmarks hx i)

end Goldbach.Arithmetic.Prior
end
end FileGBPriorJet

section FileRieszLensRates
/-!
SPDX-License-Identifier: Apache-2.0

# Simultaneous local prices for a growing dyadic tree

Use the original finite meshes throughout. The local rate is chosen before the
tree size, the depth and the dyadic rounding. An entire layout can be enlarged
homothetically, including the notch correction. Both the old digits and the
new insertion use the same product modulus and the same step.
-/

noncomputable section
namespace Goldbach.Arithmetic.Schedule.SmallPlaces

open Goldbach.Cubic.Period Goldbach.Cubic.Period.Family Goldbach.Carry.Cyc.Fiber
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField WindowPrice Finset Terminal.Scale
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [LinearOrder Gal(K/ℚ)]
variable {B E : Type} [Fintype B] [Fintype E]

structure Common (H : Finset ℕ) (D : RealBook.Schedule) (x : ℝ)
    (P : ∀ w : FinPlace K, Prism w.resPrime K) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  local_rates : ∀ w ∈ Book.above K H,
    (actual w (D w.resPrime x).mesh).Rate (P w) 1 ρ ∧
    (actual w (D w.resPrime x).mesh).Rate (P w) 2 ρ ∧
    (actual w (D w.resPrime x).mesh).Rate (P w) w.resPrime.val ρ
  inverse : ∀ w ∈ Book.above K H, w.place.weight⁻¹ ≤ ρ

theorem common (H : Finset ℕ) (D : RealBook.Schedule) (x : ℝ)
    (P : ∀ w : FinPlace K, Prism w.resPrime K) : ∃ ρ, Common H D x P ρ := by
  let V := Book.above K H
  obtain ⟨s,hs,h⟩ := uniform (fun i : V => i.val)
    (fun i => D i.val.resPrime x) (fun i => P i.val) 2
  have hp (w : FinPlace K) :
      ∃ b, (actual w (D w.resPrime x).mesh).Rate (P w) w.resPrime.val b := by
    let _ := (D w.resPrime x).sized
    exact Table.exists_rate ..
  let bound := fun i : V => max (hp i.val).choose i.val.place.weight⁻¹
  obtain ⟨m,hm⟩ := (Set.finite_range bound).bddAbove
  have hb (w : FinPlace K) (hw : w ∈ V) : bound ⟨w,hw⟩ ≤ max s m :=
    (hm ⟨⟨w,hw⟩,rfl⟩).trans (le_max_right ..)
  refine ⟨max s m,hs.trans_le (le_max_left ..),fun w hw => ?_,fun w hw => ?_⟩
  · exact ⟨bigger (h ⟨w,hw⟩).2 (le_max_left ..),bigger (h ⟨w,hw⟩).1 (le_max_left ..),
      bigger (hp w).choose_spec ((le_max_left ..).trans (hb w hw))⟩
  · exact (le_max_right ..).trans (hb w hw)

variable {M : Mixer B} {ρ : ℝ} {l j J : ℕ} {δ : B → ℝ}

theorem enlarge (G : Layout M ρ l J δ) (hρ : 0 < ρ) {A : ℕ}
    (hA : 0 < A) (hj : j ≤ A*J) :
    ∃ G' : Layout M ρ (A*l) j (fun i => A * δ i),
      G'.U = A * G.U ∧ G'.t = fun i => A * G.t i := by
  have ha : 0 < (A:ℝ) := by exact_mod_cast hA
  have h : ((↑(A*l:ℕ):ℝ)+j)*ρ ≤ A * (((l:ℝ)+J)*ρ) := by
    rw [← mul_assoc, mul_add, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (by exact_mod_cast hj)) hρ.le
  refine ⟨⟨fun i => A*G.t i,fun i => A*G.u i,A*G.U,
    fun i => mul_nonneg ha.le (G.bot i),?_,?_,?_,
    fun i k e => mul_le_mul_of_nonneg_left (G.prev i k e) ha.le,
    fun i => mul_le_mul_of_nonneg_left (G.high i) ha.le,
    h.trans (mul_le_mul_of_nonneg_left G.top ha.le)⟩,rfl,rfl⟩
  · intro i
    rw [← mul_sub]
    exact mul_nonneg ha.le (G.reduced i)
  · intro i k e
    rw [← mul_sub,← mul_sub]
    exact mul_lt_mul_of_pos_left (G.order i k e) ha
  · intro i
    rw [← mul_sub]
    exact h.trans (mul_le_mul_of_nonneg_left (G.gap i) ha.le)

theorem price_bound {p : Nat.Primes} {z a A : ℕ} (hf : Mixer.Fits p z a A j) :
    j ≤ A*(z*p.val) := by
  apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
  have hp : (p.val:ℝ) ≤ 2^p.val := by exact_mod_cast p.val.lt_two_pow_self.le
  rw [← mul_assoc,mul_comm (A*z),pow_mul]
  exact (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans
    (hf.1.trans (pow_le_pow_left₀ (by positivity) hp _))

/-- All numerical requirements of the finite places, including the price
of one full modulus step. Here r is the large clock and X is its small scale. -/
structure Bounds (m r n : ℕ) (X : ℝ) (G : Layout M ρ l j δ) : Prop where
  orders : l ≤ r
  index : j ≤ r
  size : (2:ℝ)^n ≤ r
  height : 1+G.U ≤ X
  nonneg : 0 ≤ G.U
  rate : ρ ≤ r
  digits : (r:ℝ)*ρ*2^n ≤ (r:ℝ)^110
  step : G.stepSize ≤ r
  base_log : Real.log m ≤ r
  step_log : G.stepSize * Real.log m ≤ r
  room : ((l:ℝ)+1+(r:ℝ)^6*G.stepSize)*ρ ≤ (r:ℝ)^60

theorem estimates {r n m : ℕ} {X : ℝ} (G : Layout M ρ l j δ)
    (C : Clock r X) (hX : 3 ≤ X) (hρ : 0 < ρ) (hR : ρ ≤ X)
    (hl : (l:ℝ) ≤ X) (hj : (j:ℝ) ≤ X) (hn : (2:ℝ)^n ≤ X)
    (hU : 1+G.U ≤ X) (hm : Real.log m ≤ X) : Bounds m r n X G := by
  have h0 : 0 ≤ G.U := le_trans (by positivity) G.top
  have hL := hl.trans C.le
  have hB := hR.trans C.le
  have hN := hn.trans C.le
  have h2 : X ≤ X^2 := le_self_pow₀ C.one (by decide)
  have hstep : (G.stepSize:ℝ) ≤ X^3 := by
    have hc : (↑⌈ρ*G.U⌉₊:ℝ) ≤ X^2+1 := by
      refine (Nat.ceil_lt_add_one (mul_nonneg hρ.le h0)).le.trans (add_le_add ?_ le_rfl)
      rw [sq]
      exact mul_le_mul hR (by linarith only [hU]) h0 (zero_le_one.trans C.one)
    unfold Layout.stepSize
    push_cast
    have h3 : 3*X^2 ≤ X^3 := by
      rw [mul_comm 3, pow_succ _ 2]
      exact mul_le_mul_of_nonneg_left hX (sq_nonneg _)
    linarith only [hl,h2,hc,h3,hX]
  have hf := hstep.trans ((pow_le_pow_right₀ C.one (by decide : 3 ≤ 8)).trans C.power)
  refine ⟨by exact_mod_cast hL,by exact_mod_cast hj.trans C.le,hN,hU,h0,hB,?_,
    by exact_mod_cast hf,hm.trans C.le,?_,?_⟩
  · calc
      _ ≤ (r:ℝ)*r*r := mul_le_mul (mul_le_mul_of_nonneg_left hB (by positivity))
        hN (by positivity) (by positivity)
      _ = (r:ℝ)^3 := by ring
      _ ≤ _ := pow_le_pow_right₀ C.oneR (by decide)
  · calc
      _ ≤ (G.stepSize:ℝ)*X := mul_le_mul_of_nonneg_left hm (by positivity)
      _ ≤ X^3*X := mul_le_mul_of_nonneg_right hstep (by linarith)
      _ = X^4 := (pow_succ ..).symm
      _ ≤ _ := (pow_le_pow_right₀ C.one (by decide : 4 ≤ 8)).trans C.power
  · have h7 : (r:ℝ) ≤ (r:ℝ)^7 := le_self_pow₀ C.oneR (by decide)
    have hc : (r:ℝ)^6*G.stepSize ≤ (r:ℝ)^7 := by
      rw [show (r:ℝ)^7 = (r:ℝ)^6*r from pow_succ ..]
      exact mul_le_mul_of_nonneg_left hf (by positivity)
    have h8 : 3*(r:ℝ)^7 ≤ (r:ℝ)^8 := by
      rw [mul_comm 3, pow_succ _ 7]
      exact mul_le_mul_of_nonneg_left (by linarith only [C.rank]) (by positivity)
    calc
      _ ≤ (r:ℝ)^8*r := mul_le_mul (by linarith only [hL,h7,hc,h8,C.oneR])
        hB hρ.le (by positivity)
      _ = (r:ℝ)^9 := (pow_succ ..).symm
      _ ≤ _ := pow_le_pow_right₀ C.oneR (by decide)


variable {H : Finset ℕ} {D : RealBook.Schedule} {x : ℝ}
    {P : ∀ w : FinPlace K, Prism w.resPrime K}
    {u : E → Goldbach.Cubic.Period.Band Gal(K/ℚ)} {q : B → E → ℕ}
    {r n : ℕ} {X : ℝ}

structure Ready (H : Finset ℕ) (D : RealBook.Schedule) (x : ℝ)
    (P : ∀ w : FinPlace K, Prism w.resPrime K)
    (u : E → Goldbach.Cubic.Period.Band Gal(K/ℚ)) (q : B → E → ℕ)
    (r n : ℕ) (X : ℝ) (G : Layout M ρ l j (M.notch u q)) : Prop where
  rates : Common H D x P ρ
  available : ∀ w ∈ Book.above K H, Available w (P w)
  grid : ∀ p, (D p x).covers u
  positive : 1 ≤ l
  rows : ∀ i, ∑ e, q i e ≤ l
  limits : Bounds (base (support H)) r n X G

variable {G : Layout M ρ l j (M.notch u q)} {t : ℕ}

theorem Ready.allow (R : Ready H D x P u q r n X G) (ht : t ≤ r^6) :
    ((l:ℝ)+↑(1+t*G.stepSize:ℕ))*ρ ≤ (r:ℝ)^60 := by
  refine le_trans ?_ R.limits.room
  apply mul_le_mul_of_nonneg_right _ R.rates.pos.le
  push_cast
  rw [← add_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity))

variable {v : FinPlace K} {κ : ℝ}

theorem Ready.insertion (R : Ready H D x P u q r n X G) (hv : v ∈ Book.above K H)
    (ht : t ≤ r^6) (hs : Arch.DisjointTags u)
    (W : ∀ w : FinPlace K, Prism w.resPrime K)
    (L : ScaledModel v κ) (hk : 0 < κ) (C : Cut) {d T : ℝ}
    (hd : 0 ≤ d) (hT : (r:ℝ)^60 ≤ T-d-G.U) :
    Nonempty (Both M G u q L hk C d T 2
      (powers (base (support H)) G.stepSize t)
      (powers (base (support H)) G.stepSize (1+t))
      (M.assessed D W x u q 2 j G.t v)) := by
  let _ := (D v.resPrime x).sized
  rw [M.assessed_price v (P v) u D W x q 2 j G.t hs R.grid]
  exact insert_at M G u q L hk C d T 2 (D v.resPrime x).mesh (P v)
    (support H) G.stepSize t (R.available v hv) (mem_support H v hv) hd
    (R.rates.local_rates v hv).2.1 (by decide) R.positive R.rows (R.grid _)
    ((R.allow ht).trans hT) G.clearing

/-- The very same modulus as the left endpoint of insertion. The old row
may have any order vector bounded by l, including a subrow of a leaf. -/
theorem Ready.old_digits (R : Ready H D x P u q r n X G) (hv : v ∈ Book.above K H)
    (ht : t ≤ r^6) (L : ScaledModel v κ) [L.WindowLaws] (hk : 0 < κ)
    {b : ℕ} {I : Sector} (F : Pack K b I) (a : E → ℕ) (ha : ∑ e, a e ≤ l)
    {T : ℝ} (hT : (r:ℝ)^60 ≤ T) (hm : F.Marks u a (fun d => d.scale κ hk) T) :
    ((Plain.prior F (powers (base (support H)) G.stepSize t) T).read L).UB (F.all.read L)
      (Asymptotic.const L.U (I.mass*b*(T*Plain.slope K (powers (base (support H)) G.stepSize t) -
        ↑(1+t*G.stepSize:ℕ)*Real.log v.resPrime.val * Goldbach.Cubic.Period.Family.depth (withOrders u a)))) := by
  let _ := (D v.resPrime x).sized
  have hc := R.rates.local_rates v hv
  exact Prior.prefix_allowance L F u a (D v.resPrime x).mesh (R.available v hv) hk R.positive
    (adjacent (support H) G.stepSize t (mem_support H v hv)).1 ha (R.grid _)
    hc.1 hc.2.2 ((R.allow ht).trans hT) hm

theorem Ready.weight (R : Ready H D x P u q r n X G) (hv : v ∈ Book.above K H) :
    v.place.weight⁻¹ ≤ r := (R.rates.inverse v hv).trans R.limits.rate

theorem eventually_large (c : ℝ) : ∀ᶠ ν : ℕ in atTop, c ≤ ν := by
  obtain ⟨k,hk⟩ := exists_nat_gt c
  filter_upwards [eventually_ge_atTop k] with ν hν
  exact hk.le.trans (by exact_mod_cast hν)

theorem times_square {ν : ℕ} (hν : 1 ≤ ν) {c : ℝ} (hc : c ≤ ν) :
    (↑(ν^2:ℕ):ℝ)*c ≤ (ν:ℝ)^10 := by
  push_cast
  refine (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans ?_
  rw [← pow_succ]
  exact pow_le_pow_right₀ (by exact_mod_cast hν) (by decide)

/-- The rate and reference layout precede ν. Every admissible rounding j
and every compatible tree depth can then be used. -/
theorem prepare (M : Mixer B) (hM : M.Scalable)
    (u : E → Goldbach.Cubic.Period.Band Gal(K/ℚ)) (q : B → E → ℕ)
    (H : Finset ℕ) (D : RealBook.Schedule) (x : ℝ)
    (P : ∀ w : FinPlace K, Prism w.resPrime K)
    (hav : ∀ w ∈ Book.above K H, Available w (P w)) (hD : ∀ p, (D p x).covers u)
    (z J : ℕ) :
    ∃ ρ, Common H D x P ρ ∧
      ∀ᶠ ν : ℕ in atTop, ∀ n : ℕ, 2^n = ν^2*z → n ≤ ν^2 ∧
        ∀ j : ℕ, j ≤ ν^2*J →
          ∃ G : Layout M ρ (ν^2*rowBound q) j (M.notch u (Mixer.inflate q (ν^2))),
            Ready H D x P u (Mixer.inflate q (ν^2)) (2^ν) n ((ν:ℝ)^10) G := by
  obtain ⟨ρ,hρ⟩ := common H D x P
  obtain ⟨Y⟩ := layout M hρ.pos (rowBound q) J (M.notch u q)
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [clocks,eventually_ge_atTop 3,eventually_large ρ,eventually_large z,
    eventually_large (rowBound q),eventually_large J,eventually_large (1+Y.U),
    eventually_large (Real.log (base (support H)))] with ν C hν hR hz hl hJ hY hm
  have h1 : 1 ≤ ν := by omega
  have h2 : 1 ≤ ν^2 := one_le_pow₀ h1
  have hx : (ν:ℝ) ≤ (ν:ℝ)^10 := le_self_pow₀ (by exact_mod_cast h1) (by decide)
  intro n hn
  have hn' : (2:ℝ)^n ≤ (ν:ℝ)^10 := by
    have hn'' : (2:ℝ)^n = ↑(ν^2:ℕ)*(z:ℝ) := by exact_mod_cast hn
    exact hn''.le.trans (times_square h1 hz)
  have hsmall : 2^n ≤ (2:ℕ)^ν := by exact_mod_cast hn'.trans C.le
  refine ⟨((pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp hsmall).trans
    (le_self_pow₀ h1 (by decide)),?_⟩
  intro j hj
  obtain ⟨Y',hu,_⟩ := enlarge Y hρ.pos h2 hj
  have he : M.notch u (Mixer.inflate q (ν^2)) = fun i => ↑(ν^2:ℕ)*M.notch u q i :=
    funext (M.notch_inflated u q hM _)
  have hex : ∃ G : Layout M ρ (ν^2*rowBound q) j (M.notch u (Mixer.inflate q (ν^2))),
      G.U = ↑(ν^2:ℕ)*Y.U := by
    rw [he]
    exact ⟨Y',hu⟩
  obtain ⟨G,hG⟩ := hex
  refine ⟨G,hρ,hav,hD,Nat.mul_pos h2 (rowBound_pos q),?_,?_⟩
  · intro i
    unfold Mixer.inflate
    rw [← Finset.mul_sum]
    exact Nat.mul_le_mul_left _ (row_le q i)
  · refine estimates G C ((show 3 ≤ (ν:ℝ) by exact_mod_cast hν).trans hx) hρ.pos (hR.trans hx)
      (by rw [Nat.cast_mul]; exact times_square h1 hl) ?_ hn' ?_ (hm.trans hx)
    · exact (show (j:ℝ) ≤ ↑(ν^2:ℕ)*(J:ℝ) by exact_mod_cast hj).trans (times_square h1 hJ)
    · rw [hG]
      refine le_trans ?_ (times_square h1 hY)
      rw [mul_add,mul_one]
      exact add_le_add (by exact_mod_cast h2) le_rfl


/-- Fixed book and genuine local labs. Only the product base is tied to H.
The prism used for the assessed price in Ready.insertion is still free. -/
theorem tree (M : Mixer B) (hM : M.Scalable)
    (u : E → Goldbach.Cubic.Period.Band Gal(K/ℚ)) (q : B → E → ℕ)
    (H : Finset ℕ) (D : RealBook.Schedule) (x : ℝ) (hD : ∀ p, (D p x).covers u)
    (p : Nat.Primes) {z : ℕ} (hz : 0 < z)
    (hw : ∀ i, Mixer.src u q i = Fintype.card Gal(K/ℚ) * ((z:ℝ) * Real.log p.val)) :
    ∃ (P : ∀ w : FinPlace K, Prism w.resPrime K) (ρ : ℝ), Common H D x P ρ ∧
      ∀ᶠ ν : ℕ in atTop, ∀ a : ℕ, 2^(a+1) = ν^2*z →
        ∃ j, Mixer.Fits p z a (ν^2) j ∧
          Mixer.error u (Mixer.inflate q (ν^2)) (j*Real.log 2) ∈
            Set.Icc 0 (↑(ν^2:ℕ) * Mixer.gapCost u q a) ∧
          ∃ G : Layout M ρ (ν^2*rowBound q) j (M.notch u (Mixer.inflate q (ν^2))),
            Ready H D x P u (Mixer.inflate q (ν^2)) (2^ν) (a+1) ((ν:ℝ)^10) G := by
  obtain ⟨P,hP⟩ := all_places K
  obtain ⟨ρ,hρ,h⟩ := prepare M hM u q H D x P (fun w _ => hP w) hD z (z*p.val)
  refine ⟨P,ρ,hρ,?_⟩
  filter_upwards [h] with ν hν
  intro a ha
  obtain ⟨hl,hj⟩ := hν (a+1) ha
  obtain ⟨j,hf,he⟩ := Mixer.rounded u q hz hw a (ν^2) (le_trans (Nat.le_succ _) hl)
  exact ⟨j,hf,he,hj j (price_bound hf)⟩

end Goldbach.Arithmetic.Schedule.SmallPlaces
end
end FileRieszLensRates

section FileRieszClockCost
/-!
SPDX-License-Identifier: Apache-2.0

# 固定原表后的统一尾项

局部余项先逐个素位合并。原表及底素数集在放大时均不变。
均值允许有符号。行数、底素数数目以及缺口常数都可进入最后的三次项。
-/

noncomputable section
namespace Goldbach.Arithmetic.Diagonal
open Goldbach.Cubic.Period Goldbach.Cubic.Period.Family
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open Finset Filter NumberField Mixer
open scoped Classical

variable (B : Type) [Fintype B]

def overhead (h : ℕ) (k : ℝ) :=
  Board.scale B * 3 + (1+(h:ℝ))*(Board.scale B*125 + k) +
    (h:ℝ)*(Board.scale B + (Fintype.card B:ℝ)*14)

/-- W 是叶读数和预选精度的总额。左右两条均值估计取同一段历史。 -/
structure Expenses (r x D : ℝ) (h : ℕ) (k W P : ℝ) : Prop where
  pay : ∃ m u : ℝ, P ≤ W + Board.scale B*(2/r + (r^40)⁻¹) +
    (1+(h:ℝ))*(Board.scale B*(125/x) + m) + u ∧
    m ≤ D*k ∧
    u ≤ (h:ℝ)*(Board.scale B*(r^40)⁻¹ +
      (Fintype.card B:ℝ)*(3*(4/x^7) + 2*((r^40)⁻¹)))

variable {B} {r x D W P k : ℝ} {h : ℕ}

set_option maxHeartbeats 800000 in
theorem Expenses.bound (E : Expenses B r x D h k W P)
    (hr : 1 ≤ r) (hx : 1 ≤ x) (hd : 1 ≤ D) : P ≤ W + D*overhead B h k := by
  obtain ⟨m,u,hP,hm,hu⟩ := E.pay
  have hs : 0 ≤ Board.scale B := by unfold Board.scale; positivity
  have hh : 0 ≤ 1+(h:ℝ) := by positivity
  have hi : (r^40)⁻¹ ≤ D :=
    (inv_le_one_of_one_le₀ (one_le_pow₀ hr)).trans hd
  have h₂ : 2/r ≤ 2*D :=
    (div_le_self (by norm_num : (0:ℝ) ≤ 2) hr).trans
      (le_mul_of_one_le_right (by norm_num) hd)
  have h₄ : 4/x^7 ≤ 4*D :=
    (div_le_self (by norm_num : (0:ℝ) ≤ 4) (one_le_pow₀ hx)).trans
      (le_mul_of_one_le_right (by norm_num) hd)
  have h₅ : 125/x ≤ 125*D :=
    (div_le_self (by norm_num : (0:ℝ) ≤ 125) hx).trans
      (le_mul_of_one_le_right (by norm_num) hd)
  have h₁₄ : 3*(4/x^7)+2*((r^40)⁻¹) ≤ D*14 := by linarith only [h₄,hi]
  have h₃ : 2/r+(r^40)⁻¹ ≤ D*3 := by linarith only [h₂,hi]
  have hu' := hu.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hi hs)
      (mul_le_mul_of_nonneg_left h₁₄ (Nat.cast_nonneg _))) (Nat.cast_nonneg _))
  refine hP.trans ((add_le_add (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₃ hs))
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h₅ hs) hm) hh))
    hu').trans_eq ?_)
  unfold overhead
  ring

variable {K H U : Type} [Field K] [NumberField K] [IsGalois ℚ K] [LinearOrder Gal(K/ℚ)]
  [Fintype H] [Fintype U]
  (u : H → Band Gal(K/ℚ)) (q : B → H → ℕ) (R : Mixer B)
  (L : ∀ p : Nat.Primes, ℝ → LatticeData p)
  (Q : ∀ v : FinPlace K, Prism v.resPrime K)
  (F : FormData K) (p : Nat.Primes) (T : ℕ) (X : ℝ) (s : B → U → H → ℕ)
  (z : ℕ) (e : ℝ)

def Counted (d j n : ℕ) (k : ℝ) : Prop :=
  ∃ b h t, Expenses B (rounds d) (clock d) ((copies d:ℝ)*digits d)
    (Book.run F.cutoff p.val T).card k
    ((2:ℝ)^n*copies d*sheets u L Q F p X s + depthSum u (inflate q (copies d))*(2^n*e))
    (R.atTwo u q L Q F p T X (copies d) j b h t)

/-- 对任意可用行指数只需给出一次实际计费。 -/
theorem realize
    (h : ∃ k : ℝ, ∃ᶠ d : ℕ in atTop, ∀ j, Fits p z (digits d) (copies d) j →
      ∃ n, 2^n = copies d*z ∧ Counted u q R L Q F p T X s e d j n k) :
    Realized u q R L Q F p T X s z e := by
  obtain ⟨k,hk⟩ := h
  refine ⟨overhead B (Book.run F.cutoff p.val T).card k,
    (hk.and_eventually clocks).mono fun d hd j hj => ?_⟩
  obtain ⟨n,hn,b,h,t,hp⟩ := hd.1 j hj
  have h₁ : 1 ≤ (copies d:ℝ) := by exact_mod_cast (show 1 ≤ copies d from copies_pos d)
  have h₂ : 1 ≤ (digits d:ℝ) := by exact_mod_cast (show 1 ≤ digits d from positive d)
  exact ⟨n,hn,b,h,t,hp.bound hd.2.oneR hd.2.one (one_le_mul_of_one_le_of_one_le h₁ h₂)⟩

end Goldbach.Arithmetic.Diagonal
end

noncomputable section
namespace Goldbach.Arithmetic.Diagonal

open Goldbach.Cubic.Period Goldbach.Cubic.Period.Family
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open Goldbach.Carry.Cyc.Fiber
open Finset Filter NumberField Mixer Schedule.SmallPlaces
open Real (log)
open scoped Classical

variable {K B H U : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [LinearOrder Gal(K/ℚ)] [Fintype B] [Fintype H] [Fintype U]
  (u : H → Band Gal(K/ℚ)) (q : B → H → ℕ) (R : Mixer B)
  (L : RealBook.Schedule) (Q : ∀ v : FinPlace K, Prism v.resPrime K)
  (F : FormData K) (p : Nat.Primes) (T : ℕ) (X : ℝ)
  (s : B → U → H → ℕ) (z : ℕ) (e : ℝ)

abbrev Plan (d j : ℕ) (ρ : ℝ) :=
  Schedule.Layout R ρ (copies d*Schedule.rowBound q) j (R.notch u (inflate q (copies d)))

/-- 同一布局及同一步长供所有历史、相位与有限位使用。 -/
structure Ticket (d a j : ℕ) (ρ : ℝ) (G : Plan u q R d j ρ) (w : ℝ) : Prop where
  ready : Ready (Book.run F.cutoff p.val T) L X Q u (inflate q (copies d))
    (rounds d) (a+1) (clock d) G
  tick : Terminal.Scale.Clock (rounds d) (clock d)
  width : 2^(a+1) = copies d*z
  height : a+1 ≤ copies d
  exponent : Fits p z (digits d) (copies d) j
  orders : 0 < ((copies d*Schedule.rowBound q:ℕ):ℝ)+j
  base_log : log (Book.modulus F.cutoff p.val T) ≤ rounds d
  step_log : (G.stepSize:ℝ)*log (Book.modulus F.cutoff p.val T) ≤ rounds d
  advance : 0 ≤ w
  small : w ≤ rounds d
  moves : (((rounds d)^2:ℕ):ℝ) ≤ clock d * (rounds d:ℝ)^2
  total : (((rounds d)^2:ℕ):ℝ)*w = G.U
  cap : w ≤ clock d/(rounds d:ℝ)^2
  cutoff : F.cutoff ≤ (rounds d)^500
  horizon : T ≤ (rounds d)^500

theorem funds (A : ℕ) : ∀ᶠ d : ℕ in atTop, A ≤ (rounds d)^500 := by
  filter_upwards [tend_digits.eventually (eventually_ge_atTop A)] with d hd
  exact (hd.trans (digits d).lt_two_pow_self.le).trans
    (le_self_pow₀ (show 1 ≤ rounds d from Nat.succ_le_of_lt (by unfold rounds; positivity)) (by decide))

variable {u q R L Q F p T X z}

theorem ticket {d a j : ℕ} {ρ : ℝ} {G : Plan u q R d j ρ}
    (h : Ready (Book.run F.cutoff p.val T) L X Q u (inflate q (copies d))
      (rounds d) (a+1) (clock d) G)
    (C : Terminal.Scale.Clock (rounds d) (clock d))
    (hn : 2^(a+1) = copies d*z) (ha : a+1 ≤ copies d)
    (hj : Fits p z (digits d) (copies d) j)
    (hf : F.cutoff ≤ (rounds d)^500) (ht : T ≤ (rounds d)^500) :
    ∃ w, Ticket u q R L Q F p T X z d a j ρ G w := by
  obtain ⟨w,h₀,h₁,h₂,h₃,h₄⟩ := increments C h.limits.nonneg h.limits.height
  have hl : 0 < ((copies d*Schedule.rowBound q:ℕ):ℝ) := by
    exact_mod_cast (show 0 < copies d*Schedule.rowBound q from h.positive)
  refine ⟨w,h,C,hn,ha,hj,add_pos_of_pos_of_nonneg hl (Nat.cast_nonneg _),
    ?_,?_,h₀,h₁,h₂,h₃,h₄,hf,ht⟩
  · rw [Book.modulus,bag_eq]
    exact h.limits.base_log
  · rw [Book.modulus,bag_eq]
    exact h.limits.step_log

theorem Ticket.priced {d a j : ℕ} {ρ w : ℝ} {G : Plan u q R d j ρ}
    (h : Ticket u q R L Q F p T X z d a j ρ G w)
    (v : FinPlace K) (hv : v ∈ Book.above K (Book.run F.cutoff p.val T)) :
    Schedule.priced (ρ := ρ) L Q X v := (h.ready.rates.local_rates v hv).2.1

variable (u q R L Q F p T X z)

set_option maxHeartbeats 1300000 in
theorem via_tickets (hr : R.Scalable) (hL : ∀ l, (L l X).covers u)
    (hQ : ∀ v, Available v (Q v)) (hz : ∃ t : ℕ, z = 2^t)
    (pay : ∀ ρ, Common (Book.run F.cutoff p.val T) L X Q ρ →
      ∃ k : ℝ, ∀ᶠ d : ℕ in atTop, ∀ (a j : ℕ) (G : Plan u q R d j ρ) (w : ℝ),
        Ticket u q R L Q F p T X z d a j ρ G w →
          Counted u q R L Q F p T X s e d j (a+1) k) :
    Realized u q R L Q F p T X s z e := by
  obtain ⟨ρ,hρ,hy⟩ := Schedule.SmallPlaces.prepare R hr u q (Book.run F.cutoff p.val T)
    L X Q (fun v _ => hQ v) hL z (z*p.val)
  obtain ⟨k,hk⟩ := pay ρ hρ
  apply realize
  refine ⟨k,?_⟩
  apply Filter.Eventually.frequently
  filter_upwards [hk,tend_digits.eventually hy,dyadic_size hz,clocks,funds F.cutoff,funds T]
    with d hd hy' ht C hc hh
  obtain ⟨a,hn,ha,_⟩ := ht
  intro j hj
  obtain ⟨G,hG⟩ := (hy' (a+1) hn).2 j (ceiling hj)
  obtain ⟨w,hw⟩ := ticket (F := F) (p := p) (T := T) (q := q) (R := R)
    (d := d) (a := a) (G := G) hG C hn ha hj hc hh
  exact ⟨a+1,hn,hd a j G w hw⟩

end Goldbach.Arithmetic.Diagonal
end
end FileRieszClockCost

section FileRieszClockGrid
/-!
SPDX-License-Identifier: Apache-2.0

# 原问题的网格接口

从原题的任意测试选择带、原分裂素数、同一组局部模型及统一倍率。
有限网格上的实际合账仍作为显式前提。不会用不同历史的估计拼接同一张表。
-/

noncomputable section
namespace Goldbach.Arithmetic.Diagonal
open Goldbach.Cubic.Period Goldbach.Cubic.Period.Arch
open Goldbach.Cyclotomic.AtPrism
open Goldbach.Carry.Cyc.Fiber
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open Finset Filter NumberField Mixer Schedule.SmallPlaces
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

structure Record (p : Nat.Primes) (F : FormData K) (T : ℕ) where
  unram : ¬ (p.val:ℤ) ∣ discr K
  split : IdentityFrob K p.val
  excludes : ∀ l : ℕ, l.Prime → F.cutoff < l → ¬ (l:ℤ) ∣ discr K
  large : 2 < p.val
  low : p.val ≤ F.cutoff
  beyond : F.cutoff ≤ T
  positive : 1 < Book.modulus F.cutoff p.val T
  unit : p.val.Coprime (Book.modulus F.cutoff p.val T)
  plain : F.disc = Terminal.Chorus.discriminant K
  chi : (K →+* ℂ) → Gal(K/ℚ)
  invol : ∀ σ, chi σ * chi σ = 1
  actual : ∀ σ, ComplexEmbedding.IsConj σ (chi σ)
  index : Gal(K/ℚ) ≃ (K →+* ℂ)
  matching : F.conj = fun g => chi (index g)

/-- 固定原网格后只需对任意充分大的二次复制数给一次实测账。 -/
def GridCost : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    [LinearOrder Gal(K/ℚ)] (B : Type) [Fintype B] (ι : B → Type) [∀ b, Fintype (ι b)]
    (w : Cap.Window) (f : ∀ b, ι b → Band Gal(K/ℚ)) (z : ℕ)
    (R : Mixer B) (F : FormData K) (p : Nat.Primes) (T n : ℕ)
    (L : RealBook.Schedule) (Q : ∀ v : FinPlace K, Prism v.resPrime K)
    (e ρ : ℝ),
      let X := (p.val:ℝ)^n
      let u := Cap.Grid.u w f X
      let q := Cap.Grid.q w f z
      let s := fun i (l : Fin z) => Cap.Grid.a w f i l
      let S := Book.run F.cutoff p.val T
      Record p F T → Cap.Route.Valid w f z → w.hi = p.val*w.lo →
      2 ≤ z → (∃ t : ℕ, z = 2^t) → 0 < n → R.Scalable →
      Family.capIndex u ≤ T → (∀ l, (L l X).covers u) →
      (∀ v, Available v (Q v)) → 0 < e → Common S L X Q ρ →
      ∃ k : ℝ, ∀ᶠ d : ℕ in atTop, ∀ (a j : ℕ) (G : Plan u q R d j ρ) (v : ℝ),
        Ticket u q R L Q F p T X z d a j ρ G v →
          Counted u q R L Q F p T X s e d j (a+1) k

end Goldbach.Arithmetic.Diagonal
end

noncomputable section
namespace Goldbach.Carry.Cyc.Fiber.Assembly
open Finset Filter NumberField
open Goldbach.Cubic.Period
open Goldbach.Cubic.Period.Arch
open Goldbach.Cubic.Period.Arch.Far
open Goldbach.Cubic.Period.Arch.Cap
open Goldbach.Cyclotomic
open Goldbach.Arithmetic (Mixer)
open Goldbach.Arithmetic.Diagonal
open scoped Classical Topology

section Columns

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois ℚ F] [IsGalois ℚ E]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]
variable {I : Type} [Fintype I] {J z : ℕ}
variable {d : Ledger Gal(E/ℚ) I J} {act : Rows I J → Finset (Fin z)}
  {w : Window} {c : I} {T : Mixer (Rows I J)}
  {p : Nat.Primes} {D : RealBook.Schedule}

variable {E}

def Setup.record (h : Setup E d act w c T p D) (N : ℕ) (hN : Lens.bound E p ≤ N) :
    Record p (RealBook.mainData F E M (places E) (Lens.bound E p)) N := by
  have hm := modulus_ok (n := N) h.large (le_max_left p.val (discr E).natAbs)
  refine ⟨h.unram,h.split,Lens.unramified_above E p,h.large,le_max_left ..,hN,
    hm.1,hm.2,rfl,conjugation F E M,?_,conjugation_spec F E M,places E,rfl⟩
  intro σ
  simpa only [mul_one] using conjugation_involutive F E M σ 1

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1900000 in
theorem Setup.grid_cost (h : Setup E d act w c T p D)
    (hM : 2 < M) (hz : ∃ t : ℕ, z = 2^t) (H : GridCost)
    (n : ℕ) (hn : 1 ≤ n) : AtGrid F E M d w T p D z n := by
  let _ := Lens.galOrder E
  let _ := totallyComplex F E M hM
  let X := (p.val:ℝ)^n
  let _ := (d.whole w X).finite
  let _ : ∀ i, Fintype (d.supplied i).shape := fun i => (d.supplied i).finite
  let u := (d.whole w X).terms
  let F₀ := RealBook.mainData F E M (places E) (Lens.bound E p)
  let N := max (Lens.bound E p) (Family.capIndex u)
  obtain ⟨_,hc⟩ := h.power n hn
  have hl : ∀ l, (D l X).covers u := fun l => (hc l).columns
  intro Q hQ e he
  refine via_tickets u (d.orders w z) T D Q F₀ p N X
    (fun i (l : Fin z) => d.bits w i l) z e h.routed.1 hl hQ hz ?_
  intro ρ hρ
  exact H E (Rows I J) (fun i => (d.supplied i).shape) w d.bank z T F₀ p N n D Q e ρ
    (h.record F M N (le_max_left ..)) h.occupied.on_grid h.period h.many hz hn h.routed.1
    (le_max_right ..) hl hQ he hρ

theorem at_grid (hM : 2 < M) (hz : ∃ t : ℕ, z = 2^t) (H : GridCost) :
    OnGrids F E M d act := by
  refine ⟨0,fun w c T p D _ hs => ?_⟩
  exact ((eventually_ge_atTop 1).mono fun n hn => hs.grid_cost F M hM hz H n hn).frequently

end Columns

theorem all_grids (H : GridCost) : FullTrial := by
  intro F E _ _ _ _ _ _ _ _ M _ _ hd hM m hm t r hr hi
  filter_upwards [eventually_gt_atTop 0] with J hj
  intro hp
  apply Filter.Eventually.frequently
  filter_upwards with X
  refine from_discount F E M hd t r hr hM X J hj hi ?_
  exact OnGrids.discount F M (at_grid F M (by omega) (binary_height (m := m) hp) H)

theorem grid_lower (H : GridCost) : NetLower := full_trial (all_grids H)

end Goldbach.Carry.Cyc.Fiber.Assembly
end
end FileRieszClockGrid
