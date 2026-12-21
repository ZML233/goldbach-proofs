import Conjectures.Goldbach.AlreadZetaCompositumC4.Block042
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block039
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block038
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block041

section FileRieszClockSample
/-!
SPDX-License-Identifier: Apache-2.0

# 从原窗口产生有足够余量的一批试验

固定低位模数、水平平移及误差后再放大。所有行系数、斜率和历史共用这批试验。
-/

noncomputable section
namespace Goldbach.Arithmetic.Diagonal
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Arch
open NumberField Finset Filter Mixer
open Terminal.Scale.BatchWidth
open scoped Classical

private theorem batch_sizes : Tendsto (fun d : ℕ => (2:ℕ)^d) atTop atTop :=
  tendsto_atTop.2 fun n => (eventually_ge_atTop n).mono fun d hd =>
    hd.trans d.lt_two_pow_self.le

theorem room_at (c : ℝ) : ∀ᶠ d : ℕ in atTop, c ≤ ((2^(2^d:ℕ):ℕ):ℝ) := by
  obtain ⟨n,hn⟩ := exists_nat_gt c
  filter_upwards [batch_sizes.eventually (eventually_ge_atTop n)] with d hd
  exact hn.le.trans (Nat.cast_le.mpr (hd.trans (2^d:ℕ).lt_two_pow_self.le))

theorem reserve_rows (B : Type) [Fintype B] (d : ℕ) :
    24*(Fintype.card B:ℝ) ≤ (((2^d:ℕ)^2:ℕ):ℝ)*((2^d:ℕ):ℝ)*(24*Fintype.card B) := by
  have h₀ : (1:ℝ) ≤ (((2^d:ℕ)^2:ℕ):ℝ) := by
    exact_mod_cast (show 1 ≤ (2^d:ℕ)^2 from Nat.one_le_iff_ne_zero.mpr (by positivity))
  have h₁ : (1:ℝ) ≤ ((2^d:ℕ):ℝ) := by
    exact_mod_cast (show 1 ≤ (2^d:ℕ) from Nat.one_le_iff_ne_zero.mpr (by positivity))
  exact le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le h₀ h₁)

variable {K B : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Fintype B]
  {ι : B → Type} [∀ b, Fintype (ι b)]
  {w : Cap.Window} {f : ∀ b, ι b → Period.Band Gal(K/ℚ)} {z D n : ℕ} [NeZero D]
  {p : Nat.Primes} {ε : ℝ}

set_option maxRecDepth 7200 in
set_option maxHeartbeats 1900000 in
theorem sample (M : Mixer B) (hD : 1 < D) (hc : p.val.Coprime D)
    (hu : ¬ (p.val:ℤ) ∣ NumberField.discr K)
    (hf : ∃ Q ∈ (Ideal.span {(p.val:ℤ)}).primesOver (𝓞 K),
      IsArithFrobAt ℤ (1 : Gal(K/ℚ)) Q)
    (h : Cap.Route.Valid w f z) (hw : w.hi = p.val*w.lo) (hn : 0 < n)
    (he : 0 < ε) (ρ C : ℝ) :
    ∃ (v : FinPlace K) (_ : v.resPrime = p)
      (L : Width.Low K D)
      (Y : Grounds L v.resPrime.val ε)
      (P : LeafPeriod (tiles w f p n) (bits w f z) v.resPrime (frob v)),
      ∀ᶠ d : ℕ in atTop, 1/ρ ≤ ((2^(2^d:ℕ):ℕ):ℝ) ∧ C ≤ ((2^(2^d:ℕ):ℕ):ℝ) ∧
        ∀ a : ℕ, 2^(a+1) = (2^d:ℕ)^2*z →
          Nonempty (Terminal.Scale.BatchWidth.Trial Y P (Cap.Grid.q w f z) M a (2^d)) := by
  obtain ⟨v,hv,L,Y,P,hT⟩ := grid_trials M hD he hc hu hf h hw hn
  refine ⟨v,hv,L,Y,P,?_⟩
  filter_upwards [room_at (1/ρ),room_at C,batch_sizes.eventually hT] with d hρ hc ht
  refine ⟨hρ,hc,fun a ha => ?_⟩
  obtain ⟨T,_⟩ := ht a ha 1 one_pos
  exact ⟨T⟩

end Goldbach.Arithmetic.Diagonal
end

noncomputable section
namespace Goldbach.Arithmetic.Diagonal
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Arch
open NumberField Finset Mixer
open Terminal.Scale.BatchWidth
open Real (log exp)
open scoped Classical

variable {K B E U : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Fintype B] [Fintype E] [Fintype U] {D ν a : ℕ} [NeZero D]
  {ε : ℝ} {L : Width.Low K D} {v : FinPlace K} {Y : Grounds L v.resPrime.val ε}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ} {M : Mixer B}
  {R : B → U → E → ℕ} {P : LeafPeriod u R v.resPrime (frob v)}

set_option maxRecDepth 5800 in
set_option maxHeartbeats 1900000 in
/-- 同一个素位先于模数及步长选定，对所有允许的整数前缀同时有效。 -/
theorem uniform_place (T : Terminal.Scale.BatchWidth.Trial Y P q M a ν) :
    ∃ y : FinPlace K, ‖(NumberField.discr K : ℂ_[y.resPrime])‖ = 1 ∧
      exp (((2^ν:ℕ):ℝ)^7) ≤ y.resPrime.val ∧
      (∀ n : ℕ, (2^n).Coprime y.resPrime.val) ∧
      ∀ (m f : ℕ) [NeZero m], log m ≤ ((2^ν:ℕ):ℝ) →
        (f:ℝ)*log m ≤ ((2^ν:ℕ):ℝ) → ∀ t ≤ (2^ν:ℕ)^6,
          (Terminal.Scale.powers m f t).Coprime y.resPrime.val ∧
          ((y.resPrime.val^(2^ν):ℕ):ℝ) ≤
            exp (target Y.w D (2^ν) (a+1) - log (Terminal.Scale.powers m f t)) := by
  obtain ⟨p,A⟩ := auxiliary T.work.time.time T.work.time.bad
  obtain ⟨⟨y,hy⟩,h⟩ := A.fiber
  have V := h y hy
  refine ⟨y,V.norm,V.covers,V.binary,?_⟩
  intro m f _ hl hf t ht
  have hb : log (Terminal.Scale.powers m f t) ≤ 2*((2^ν:ℕ):ℝ)^7 :=
    advance_log T.work.time.time.oneR hl hf ht
  exact ⟨V.coprime hb,(V.fits hb T.work.time.lo).2⟩

end Goldbach.Arithmetic.Diagonal
end
end FileRieszClockSample

section FileGBReserveCost
/-!
# 独立储备的实际总价

先抹去首行标签，固定这一个标签看到一份旧试验。
只有独立的整份储备按标签相加，保留每一旧试验内部的所有耦合。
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
  (F : (J → Row B) → Pack K b I)
  (R : B × (J → Row B) → Pack K b I)
  {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
  {W : World L.series} (m : ℕ) [NeZero m] (H : ℝ) (d : (J → Row B) → ℝ)

theorem finish_iff {x : W.Val (fun _ => Domain F)} (ha : W.Assigns (fun _ => env F) x) :
    W.Sees ((finish M c F m H d).read L) x ↔ W.Sees ((prepaid F m H).read L) x ∧
      ∀ a k, W.At (up (d a)) (fun i w => transformed M c (raw F) a (x i w) k) := by
  rw [read_finish,tops,World.sees_sup,World.sees_finset_sup,and_iff_right ha]
  refine and_congr_right fun _ => ?_
  simp only [mem_univ,forall_true_left,World.sees_tap,and_iff_right ha]
  exact forall_congr' fun _ => World.at_pi

def per (z : B) (i : J → Row B) := R (z,i)

def separate : Domain R ≃ (∀ z, Domain (per R z)) where
  toFun x z i := x (z,i)
  invFun y p := y p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

theorem separate_iso :
    (env R).IsIso (Env.pi fun z => env (per R z)) (separate R) := by
  intro I x y
  exact ⟨fun h z i => h (z,i),fun h p => h p.1 p.2⟩

def copiesRead : Read L.series (fun _ => Env.pi fun z => env (per R z)) :=
  Read.pi fun z => (finish M c (per R z) m H d).read L

theorem copies_cost :
    (copiesRead M c R L m H d).cost = ∑ z, ((finish M c (per R z) m H d).read L).cost :=
  Read.cost_pi (fun z => (finish M c (per R z) m H d).read L)


set_option maxHeartbeats 1400000 in
theorem copies_eq :
    paid M c R L m H d = (copiesRead M c R L m H d).comap (fun _ => separate R) := by
  apply Read.ext
  intro W x ha
  have hb : W.Assigns (fun _ => Env.pi fun z => env (per R z))
      (fun i w => separate R (x i w)) :=
    ha.map (.of_forall fun _ => (separate_iso R).local)
  rw [paid_iff M c R L m H d ha,World.sees_comap (.of_forall fun _ => (separate_iso R).local),
    and_iff_right ha,copiesRead,World.sees_pi]
  constructor
  · rintro ⟨ht,hv⟩ z
    have he := World.assigns_pi.mp hb z
    refine (finish_iff M c (per R z) L m H d he).mpr ⟨Divide.gather _ L he ?_,?_⟩
    · exact fun i => pick R L ht (z,i)
    · exact fun a k => hv (z,a,k)
  intro h
  have hs z := (finish_iff M c (per R z) L m H d (World.assigns_pi.mp hb z)).mp (h z)
  refine ⟨Divide.gather R L ha ?_,?_⟩
  · rintro ⟨z,i⟩
    exact pick (per R z) L (hs z).1 i
  · rintro ⟨z,a,k⟩
    exact (hs z).2 a k

theorem paid_cost :
    (paid M c R L m H d).cost = ∑ z, ((finish M c (per R z) m H d).read L).cost := by
  rw [copies_eq,Read.cost_comap (.of_forall fun _ => separate_iso R),copies_cost]

theorem repeat_cost (hr : ∀ z i, R (z,i) = F i) :
    (paid M c R L m H d).cost =
      Fintype.card B • ((finish M c F m H d).read L).cost := by
  have he (z : B) : per R z = F := funext (hr z)
  rw [paid_cost,← card_univ,← sum_const]
  exact sum_congr rfl fun z _ => congrArg
    (fun A : (J → Row B) → Pack K b I => ((finish M c A m H d).read L).cost) (he z)

end Goldbach.Arithmetic.Terminal.Batch.Parallel
end
end FileGBReserveCost

section FileGBPresent
/-!
# 三组原包的实际行读数

在每条旧路径、每个批坐标上使用相同的整数可逆矩阵。
只在差分行的共同顶高做换基，各个右行保留自己的高度。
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
  (l : ℕ) (U : ℝ) (t : B → ℝ)

def difference (a : B × Site B J b) (x : Domain F) :=
  line M c F (inl a.1,a.2) x -
    l • (M.act (𝓞 K)).symm (fun j => line M c F (inr j,a.2) x) a.1

def side (a : B × Site B J b) :=
  line M c F (inr a.1,a.2)

def readRows (r : (J → Row B) → ℝ) :=
  Join.together ((prepaid F m H).read L) ((prepaid R m H).read L)
    (difference M c F l) (side M c F) (line M c R)
    (fun a => d a.2.1+U) (fun a => d a.2.1+t a.1) (fun a => r a.2.1)

def combined (a : B × Site B J b) (x : Domain F × Domain R) :=
  difference M c F l a x.1 + line M c R a x.2

variable {x : W.Val (fun _ => Domain F × Domain R)}

theorem observations (r : (J → Row B) → ℝ)
    (hx : W.Sees (readRows M c F R L m H d l U t r) x) :
    W.Sees ((prepaid F m H).read L) (fun i w => (x i w).1) ∧
    W.Sees (paid M c R L m H r) (fun i w => (x i w).2) ∧
    (∀ a, W.At (up (d a.2.1+U)) (fun i w => combined M c F R l a (x i w))) ∧
    (∀ a, W.At (up (d a.2.1+t a.1)) (fun i w => side M c F a (x i w).1)) := by
  have he := (Join.together_iff _ _ _ _ _ _ _ _ hx.assigns).mp hx
  exact ⟨he.1,(paid_iff M c R L m H r he.2.1.assigns).mpr ⟨he.2.1,he.2.2.1⟩,he.2.2.2⟩

theorem front_base (ht : ∀ i, 0 ≤ t i) (hu : 0 ≤ U)
    (hx : W.Sees (readRows M c F R L m H d l U t d) x) (a : Site B J b) :
    ∀ j, W.At (up (d a.1)) (fun i w => line M c F (j,a) (x i w).1) := by
  obtain ⟨_,hz,hg,hy⟩ := observations M c F R L m H d l U t d hx
  have hs (j : B) : W.At (up (d a.1)) (fun i w => side M c F (j,a) (x i w).1) :=
    (hy (j,a)).cool (fun _ => by simpa using le_add_of_nonneg_right (a := d a.1) (ht j))
  rintro (j|j)
  · have h₁ : W.At (up (d a.1)) (fun i w => combined M c F R l (j,a) (x i w)) :=
      (hg (j,a)).cool (fun _ => by simpa using le_add_of_nonneg_right (a := d a.1) hu)
    have h₂ := ((paid_iff M c R L m H d hz.assigns).mp hz).2 (j,a)
    have h₃ : W.At (up (d a.1)) (fun i w k => side M c F (k,a) (x i w).1) :=
      World.at_pi.mpr hs
    have h₄ := h₃.map (fun _ y => l • (M.act (𝓞 K)).symm y j)
    refine ((h₁.sub h₂).add h₄).congr (.of_forall fun i => funext fun w => ?_)
    simp only [combined,difference,Pi.sub_apply,Pi.add_apply,side,add_sub_cancel_right,
      sub_add_cancel]
  · exact hs j

variable {D : Type} [Fintype D]

theorem prior_tap (A : D × (J → Row B) → Pack K b I)
    {z : W.Val (fun _ => Domain A)}
    (h : W.Sees ((prepaid A m H).read L) z)
    (a : D × Site B J b) :
    W.HasTapMod (.full I) H m (fun i w => line M c A a (z i w)) := by
  have ht := h.assigns.typed (.of_forall fun _ => typed_line M c A a)
  rw [World.hasTapMod_iff_mod ht (h.assigns.zero.map (fun _ => line M c A a))]
  rw [Cut.full,Probe.mask_self,World.has_tap]
  exact ⟨ht.map (fun _ => modO m),from_raw M c A L m H h a⟩

theorem exact_tap {X : Type} [Finite X] [Nonempty X] {E : Env X}
    {f : X → 𝓞 K} (hf : E.Typed I f) {z : W.Val (fun _ => X)}
    (hz : W.Assigns (fun _ => E) z) {r : ℝ} (h : W.At (up r) (fun i w => f (z i w))) :
    W.HasTapMod (.full I) r 0 (fun i w => f (z i w)) :=
  World.hasTapMod_of_at (hz.typed (.of_forall fun _ => hf))
    (hz.zero.map (fun _ => f)) h (by simp)

def sourceRows (W : World L.series) (x : W.Val (fun _ => Domain F × Domain R))
    (a : Site B J b) (j : B ⊕ B) : W.Val (fun _ => 𝓞 K) :=
  fun i w => line M c F (j,a) (x i w).1

def storeRows (W : World L.series) (x : W.Val (fun _ => Domain F × Domain R))
    (y : W.Val (fun _ => Domain R)) (a : Site B J b) (j : B ⊕ B) :
    W.Val (fun _ => 𝓞 K) :=
  j.elim (fun k i w => line M c R (k,a) (x i w).2) (fun k i w => line M c R (k,a) (y i w))

theorem combined_typed (a : B × Site B J b) :
    ((env F).prod (env R)).Typed I (combined M c F R l a) := by
  intro x y he
  have h₀ (i : B ⊕ B) : line M c F (i,a.2) x.1 = line M c F (i,a.2) y.1 :=
    typed_line M c F _ he.1
  have hy : (fun i => line M c F (inr i,a.2) x.1) =
      fun i => line M c F (inr i,a.2) y.1 := funext fun _ => h₀ _
  rw [combined,combined,difference,difference,h₀,hy,typed_line M c R a he.2]

set_option maxHeartbeats 1000000 in
theorem test_rows (hx : W.Sees (readRows M c F R L m H d l U t d) x)
    (y : W.Val (fun _ => Domain R)) (a : Site B J b) :
    ∀ j, W.HasTapMod (.full I) (d a.1+Mixer.height U t j) 0
      (M.test l (Schedule.joinRows (sourceRows M c F R L W x a) (storeRows M c F R L W x y a)) j) := by
  obtain ⟨hp,_,hg,hy⟩ := observations M c F R L m H d l U t d hx
  intro j
  cases j with
  | inr j =>
    exact exact_tap L (typed_line M c F (inr j,a)) hp.assigns (hy (j,a))
  | inl j =>
    have he : M.test l
        (Schedule.joinRows (sourceRows M c F R L W x a) (storeRows M c F R L W x y a)) (inl j) =
        (fun i w => M.act (𝓞 K) (fun k => combined M c F R l (k,a) (x i w)) j) := by
      funext i w
      exact (congrFun (M.same_top l (fun k => line M c F (inl k,a) (x i w).1)
        (fun k => line M c F (inr k,a) (x i w).1)
        (fun k => line M c R (k,a) (x i w).2)) j).symm
    rw [he]
    have hu : W.At (up (d a.1+U)) (fun i w k => combined M c F R l (k,a) (x i w)) :=
      World.at_pi.mpr fun k => hg (k,a)
    refine exact_tap L (f := fun z => M.act (𝓞 K)
      (fun k => combined M c F R l (k,a) z) j) ?_ hx.assigns
      (hu.map (fun _ v => M.act (𝓞 K) v j))
    intro z z' hh
    exact congrArg (fun v => M.act (𝓞 K) v j) (funext fun k =>
      combined_typed M c F R l (k,a) hh)

end Goldbach.Arithmetic.Terminal.Batch.Parallel
end
end FileGBPresent

section FileGBGateRead
/-!
# 以首行门分解实际试验

在值域同构下同时传递原包预付项与所有输出。两种顶高共用
同一原包、变换、模型和行索引，结论在取任何平均之前成立。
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
  {J' : Type} [Fintype J'] [DecidableEq J']
  (e : Row B × (J → Row B) ≃ (J' → Row B))
  (F : (J' → Row B) → Pack K b I) (c' : J' → ℕ)
  {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
  {W : World L.series} (m : ℕ) [NeZero m] (H : ℝ) (d : (J → Row B) → ℝ)
  (l : ℕ) (U : ℝ) (t : B → ℝ) (r : (J → Row B) → ℝ)
open Divide

def topAt (a : J → Row B) : Row B → ℝ :=
  three (fun _ => d a + U) (fun i => d a + t i) (fun _ => r a)

def vector (x : Domain (first e F) × Domain (last e F)) (a : Site B J b) : Row B → 𝓞 K :=
  three (fun i => combined M c (first e F) (last e F) l (i,a) x)
    (fun i => side M c (first e F) (i,a) x.1)
    (fun i => line M c (last e F) (i,a) x.2)

def Applied :=
  ∀ (z : (J' → Row B) → 𝓞 K) (a : J → Row B) (y : Row B),
    M.tensor c' z (e (y,a)) =
      M.gate (𝓞 K) l (fun w => M.tensor c (fun j => z (e (w,j))) a) y

set_option maxHeartbeats 1000000 in
theorem vector_eq (h : Applied (K := K) M c e c' l)
    (x : Domain (first e F) × Domain (last e F)) (a : J → Row B) (y : Row B) (k : Fin b) :
    transformed M c' (raw F) (e (y,a)) ((arrange e F).symm x) k =
      vector M c e F l x (a,k) y := by
  rw [transformed,signal,h]
  have he : (fun w => M.tensor c (fun j => raw F (e (w,j)) ((arrange e F).symm x) k) a) =
      three (fun i => line M c (first e F) (inl i,a,k) x.1)
        (fun i => line M c (first e F) (inr i,a,k) x.1)
        (fun i => line M c (last e F) (i,a,k) x.2) := by
    have hf (w : B ⊕ B) : M.tensor c
        (fun j => raw F (e (key w,j)) ((arrange e F).symm x) k) a =
          line M c (first e F) (w,a,k) x.1 := by
      simp only [raw,recover_first]
      rfl
    funext w
    rcases w with i|i|i
    · exact hf (inl i)
    · exact hf (inr i)
    · simp only [raw,recover_last]
      rfl
  rw [he]
  rcases y with i|i|i <;> rfl


set_option maxHeartbeats 1200000 in
theorem transformed_iff (h : Applied (K := K) M c e c' l)
    (g : (J' → Row B) → ℝ) (hg : ∀ y a, g (e (y,a)) = topAt d U t r a y)
    (x : W.Val (fun _ => Domain (first e F) × Domain (last e F))) :
    (∀ a k, W.At (up (g a))
      (fun i w => transformed M c' (raw F) a ((arrange e F).symm (x i w)) k)) ↔
    (∀ y a k, W.At (up (topAt d U t r a y))
      (fun i w => vector M c e F l (x i w) (a,k) y)) := by
  constructor
  · intro hs y a k
    have hp := hs (e (y,a)) k
    simp only [hg,vector_eq M c e F c' l h] at hp
    exact hp
  intro hs j k
  obtain ⟨⟨y,a⟩,rfl⟩ := e.surjective j
  simp only [hg,vector_eq M c e F c' l h]
  exact hs y a k

set_option maxHeartbeats 900000 in
theorem pair_prior (x : W.Val (fun _ => Domain (first e F) × Domain (last e F)))
    (ha : W.Assigns (fun _ => (env (first e F)).prod (env (last e F))) x) :
    W.Sees ((prepaid F m H).read L) (fun i w => (arrange e F).symm (x i w)) ↔
      W.Sees ((prepaid (first e F) m H).read L) (fun i w => (x i w).1) ∧
      W.Sees ((prepaid (last e F) m H).read L) (fun i w => (x i w).2) := by
  have h := pair_iff e F L (R := (prepaid F m H).read L) (z := x)
  rw [pair_prepaid,World.sees_sup,World.sees_comap (.of_forall fun _ => Env.local_fst),
    World.sees_comap (.of_forall fun _ => Env.local_snd),and_iff_right ha,and_iff_right ha,
    and_iff_right ha] at h
  exact h.symm


set_option maxHeartbeats 1650000 in
theorem readRows_eq (h : Applied (K := K) M c e c' l)
    (g : (J' → Row B) → ℝ) (hg : ∀ y a, g (e (y,a)) = topAt d U t r a y) :
    pairRead e F L ((finish M c' F m H g).read L) =
      readRows M c (first e F) (last e F) L m H d l U t r := by
  apply Read.ext
  intro W x ha
  have hb : W.Assigns (fun _ => env F) (fun i w => (arrange e F).symm (x i w)) :=
    ha.map (.of_forall fun _ => (isIso e F).symm.local)
  rw [pair_iff,and_iff_right ha,finish_iff M c' F L m H g hb,
    pair_prior e F L m H x ha,transformed_iff M c e F c' L d l U t r h g hg x,
    readRows,Join.together_iff _ _ _ _ _ _ _ _ ha]
  constructor
  · rintro ⟨⟨hp,hq⟩,hx⟩
    refine ⟨hp,hq,?_,?_,?_⟩
    · exact fun a => hx (inr (inr a.1)) a.2.1 a.2.2
    · exact fun a => hx (inl a.1) a.2.1 a.2.2
    · exact fun a => hx (inr (inl a.1)) a.2.1 a.2.2
  rintro ⟨hp,hq,hz,hv,ht⟩
  refine ⟨⟨hp,hq⟩,?_⟩
  rintro (y|y|y) a k
  · exact hv (y,a,k)
  · exact ht (y,a,k)
  · exact hz (y,a,k)

theorem real_cost (h : Applied (K := K) M c e c' l)
    (g : (J' → Row B) → ℝ) (hg : ∀ y a, g (e (y,a)) = topAt d U t r a y) :
    (readRows M c (first e F) (last e F) L m H d l U t r).cost =
      ((finish M c' F m H g).read L).cost := by
  rw [← readRows_eq M c e F c' L m H d l U t r h g hg,pair_cost]

end Goldbach.Arithmetic.Terminal.Batch.Parallel
end
end FileGBGateRead

section FileGBTwinFamily
/-!
# 按独立包合并恢复证书

将每个包的辅助变量一起放入同一乘积环境。保留各自的基线读数和
丢失带宽，其他附加读数可以跨越多个包且处于不同高度。
-/
noncomputable section
namespace Goldbach.Arithmetic
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField WindowPrice Finset
open scoped Classical BigOperators

variable {D : Type} [Fintype D] {X Y : D → Type}
  [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
  {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {p : ∀ i, X i → Y i}
  {ι : Type} {u : Ultrafilter ι} (L : Series u) (H : ℝ)

namespace Split
variable (a : ∀ i, Split (A i) (B i) (p i))

def familyEquiv : (∀ i, X i) ≃ (∀ i, Y i) × (∀ i, (a i).Z) where
  toFun x := (fun i => ((a i).e (x i)).1,fun i => ((a i).e (x i)).2)
  invFun y i := (a i).e.symm (y.1 i,y.2 i)
  left_inv x := funext fun i => (a i).e.symm_apply_apply _
  right_inv y := by
    apply Prod.ext
    · exact funext fun i => congrArg Prod.fst ((a i).e.apply_symm_apply (y.1 i,y.2 i))
    exact funext fun i => congrArg Prod.snd ((a i).e.apply_symm_apply (y.1 i,y.2 i))

def family : Split (Env.pi A) (Env.pi B) (fun x i => p i (x i)) where
  Z := ∀ i, (a i).Z
  other := Env.pi fun i => (a i).other
  e := familyEquiv a
  iso I x y := by
    constructor
    · intro h
      exact ⟨fun i => (((a i).iso I _ _).mp (h i)).1,
        fun i => (((a i).iso I _ _).mp (h i)).2⟩
    exact fun h i => ((a i).iso I _ _).mpr ⟨h.1 i,h.2 i⟩
  eq x := funext fun i => (a i).eq (x i)

theorem fee_family :
    (family a).fee L H = ∑ i, (a i).fee L H :=
  Read.cost_tap_id_pi (A := fun i _ => (a i).other) (up H)

end Split

namespace Twin
variable (a : ∀ i, Twin (A i) (B i))

def family : Twin (Env.pi A) (Env.pi B) where
  Z := ∀ i, (a i).Z
  env := Env.pi fun i => (a i).env
  r x i := (a i).r (x i)
  f x i := (a i).f (x i)
  left := Split.family (fun i => (a i).left)
  right := Split.family (fun i => (a i).right)

variable {L H}

theorem recover_family {R : ∀ i, Read L (fun _ => A i)}
    (h : ∀ i, (a i).Recover (R i) H) :
    (family a).Recover (Read.pi R) H := by
  intro W z hz hx hy
  exact World.at_pi.mpr fun i => h i W (fun j w => z j w i)
    (World.assigns_pi.mp hz i) (World.sees_pi.mp hx i) (World.at_pi.mp hy i)

theorem family_ub (R S : ∀ i, Read L (fun _ => A i)) (e : D → Asymptotic u)
    (h : ∀ i, (R i).UB (S i) (e i)) :
    (Read.pi R).UB (Read.pi S) (∑ i, e i) := by
  have hm (i : D) : ∀ᶠ _ in u.toFilter, (Env.pi A).Local (A i) (fun x => x i) :=
    .of_forall fun _ _ _ _ hx => hx i
  unfold Read.pi
  exact Read.ub_finset_sup fun i _ => (h i).comap (hm i)

theorem family_bot :
    Read.pi (fun i => (⊥ : Read L (fun _ => A i))) = ⊥ := by
  refine le_bot_iff.mp ?_
  refine Read.le_iff.mpr fun W x hx => World.sees_pi.mpr fun i => ?_
  exact World.sees_bot.mpr (World.assigns_pi.mp hx.assigns i)

theorem family_sup (R S : ∀ i, Read L (fun _ => A i)) :
    Read.pi (fun i => R i ⊔ S i) = Read.pi R ⊔ Read.pi S := by
  refine Read.ext fun W x _ => ?_
  simp only [World.sees_pi,World.sees_sup,forall_and]

end Twin
end Goldbach.Arithmetic
end
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Batch.Restore
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField WindowPrice Finset Board Mixer
open scoped Classical BigOperators

variable {K D : Type} [Field K] [NumberField K] [Fintype D] {b : ℕ} {I : Sector}
  {v : FinPlace K} {κ H t : ℝ} (L : ScaledModel v κ)
  (P Q : D → Pack K b I) {a : 𝓞 K} {g e f : D → ℝ}

def basal : Read L.series (fun _ => env P) :=
  Read.pi (fun i => (P i).base.read L)

def whole : Read L.series (fun _ => env P) :=
  Read.pi (fun i => (P i).all.read L)

theorem basal_cost :
    (basal L P).cost = ∑ i, ((P i).base.read L).cost :=
  Read.pi_cost _

theorem whole_eq :
    whole L P = basal L P ⊔ Read.pi (fun i => (P i).mark.read L) := by
  simp only [whole,Pack.all,Test.read_add,basal]
  exact Twin.family_sup (fun i => (P i).base.read L) (fun i => (P i).mark.read L)

variable (U : ∀ i, Lift L (P i) (Q i) a H t (g i) (e i) (f i))

def collect := Twin.family (fun i => (U i).via)

def mild : Read L.series (fun _ => env P) :=
  Read.pi (fun i => (U i).mild)

include U in
theorem budget :
    (basal L P).UB ⊥ ((basal L P).cost + Asymptotic.const L.U (∑ i, e i)) := by
  have h := Twin.family_ub (fun i => (P i).base.read L) (fun _ => ⊥)
    (fun i => ((P i).base.read L).cost + Asymptotic.const L.U (e i))
    (fun i => (U i).budget)
  rw [Twin.family_bot,sum_add_distrib,← map_sum] at h
  rw [basal_cost]
  exact h

theorem spend :
    (basal L Q).cost + Asymptotic.const L.U (∑ i, g i) ≤
      (collect L P Q U).right.fee L.series H + Asymptotic.const L.U (∑ i, e i) := by
  rw [basal_cost,map_sum,map_sum]
  have hv : (collect L P Q U).right.fee L.series H =
      ∑ i, (U i).via.right.fee L.series H :=
    Split.fee_family L.series H (fun i => (U i).via.right)
  rw [hv,← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun i _ => (U i).spend

theorem leak :
    (whole L P).UB (basal L P ⊔ mild L P Q U) (Asymptotic.const L.U (∑ i, f i)) := by
  rw [whole_eq,map_sum]
  exact (Twin.family_ub (fun i => (P i).mark.read L) (fun i => (U i).mild)
    (fun i => Asymptotic.const L.U (f i)) (fun i => (U i).leak)).sup_left _

theorem full : (collect L P Q U).Recover (whole L Q) H :=
  Twin.recover_family (fun i => (U i).via) (fun i => (U i).full)

def Tracks {W : World L.series} (x : W.Val (fun _ => Domain P))
    (y : W.Val (fun _ => Domain Q)) (a : 𝓞 K) (t : ℝ) : Prop :=
  ∀ i, Decode.Tracks I a t (fun j w => raw P i (x j w)) (fun j w => raw Q i (y j w))

set_option maxHeartbeats 1700000 in
theorem read_back {W : World L.series} (z : W.Val (fun _ => (collect L P Q U).Z))
    (hz : W.Assigns (fun _ => (collect L P Q U).env) z)
    (hx : W.Sees (whole L Q) (fun i w => (collect L P Q U).r (z i w)))
    (hy : W.Sees (basal L P) (fun i w => (collect L P Q U).f (z i w))) :
    W.Sees (mild L P Q U) (fun i w => (collect L P Q U).f (z i w)) ∧
      Tracks L P Q (fun i w => (collect L P Q U).f (z i w))
        (fun i w => (collect L P Q U).r (z i w)) a t := by
  have hi (i : D) := (U i).recover W (fun j w => z j w i)
    (World.assigns_pi.mp hz i) (World.sees_pi.mp hx i) (World.sees_pi.mp hy i)
  exact ⟨World.sees_pi.mpr fun i => (hi i).1,fun i => (hi i).2⟩

include U in
set_option maxHeartbeats 2000000 in
theorem family_bound
    (T : Read L.series (fun _ => env P)) (T' : Read L.series (fun _ => env Q))
    (pull : ∀ (W : World L.series) (x : W.Val (fun _ => Domain P))
      (y : W.Val (fun _ => Domain Q)), W.Assigns (fun _ => env P) x →
      W.Assigns (fun _ => env Q) y → Tracks L P Q x y a t →
      W.Sees T' y → W.Sees T x) :
    (whole L P ⊔ T).cost - (basal L P).cost + Asymptotic.const L.U (∑ i, g i) ≤
      (whole L Q ⊔ T').cost - (basal L Q).cost +
        Asymptotic.const L.U ((∑ i, f i)+2*∑ i, e i) := by
  let Y := basal L P ⊔ mild L P Q U ⊔ T
  let C := collect L P Q U
  have hb : (whole L P ⊔ T).cost ≤ Y.cost + Asymptotic.const L.U (∑ i, f i) :=
    ((leak L P Q U).sup_right T).cost
  have hl : Y.cost + C.right.fee L.series H ≤
      (C.both (whole L Q ⊔ T') (basal L P)).cost := by
    refine C.floor (full L P Q U) le_sup_left ?_
    intro W z hz hx hy
    obtain ⟨hq,hu⟩ := World.sees_sup.mp hx
    obtain ⟨hm,ht⟩ := read_back L P Q U z hz hq hy
    exact World.sees_sup.mpr ⟨World.sees_sup.mpr ⟨hy,hm⟩,pull W _ _ hy.assigns hq.assigns ht hu⟩
  have hh := hl.trans (C.ceiling _ _ (budget L P Q U))
  have hs := spend L P Q U
  have balance (p q x y z : Asymptotic L.U) :
      p + (q + x) + y + x - q - z = p - z + (y + (x + x)) := by abel
  rw [two_mul,map_add,map_add]
  calc
    _ = (whole L P ⊔ T).cost + ((basal L Q).cost + Asymptotic.const L.U (∑ i, g i))
        - (basal L P).cost - (basal L Q).cost := by abel
    _ ≤ Y.cost + Asymptotic.const L.U (∑ i, f i) +
        (C.right.fee L.series H + Asymptotic.const L.U (∑ i, e i))
        - (basal L P).cost - (basal L Q).cost :=
      sub_le_sub (sub_le_sub (add_le_add hb hs) le_rfl) le_rfl
    _ = (Y.cost + C.right.fee L.series H) + Asymptotic.const L.U (∑ i, f i) +
        Asymptotic.const L.U (∑ i, e i) - (basal L P).cost - (basal L Q).cost := by abel
    _ ≤ _ := (sub_le_sub (sub_le_sub (add_le_add (add_le_add hh le_rfl) le_rfl)
      le_rfl) le_rfl).trans_eq (balance _ _ _ _ _)

end Goldbach.Arithmetic.Terminal.Batch.Restore
end
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Batch.Restore
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField WindowPrice Finset Board Mixer Jets
open scoped Classical BigOperators

variable {K B J : Type} [Field K] [NumberField K]
  [Fintype B] [Fintype J] [DecidableEq J] {b : ℕ} {I : Sector}
  {v : FinPlace K} {κ t : ℝ} (L : ScaledModel v κ)
  (M : Mixer B) (c : J → ℕ) (P Q : (J → Row B) → Pack K b I)
  (m : ℕ) [NeZero m] (h : ℝ) (d : (J → Row B) → ℝ)
  {a : 𝓞 K} {W : World L.series} {x : W.Val (fun _ => Domain P)}
  {y : W.Val (fun _ => Domain Q)}

def added : Read L.series (fun _ => env P) :=
  Read.pi (fun i => (Plain.prior (P i) m h).read L) ⊔
    univ.sup (fun i => Read.tap (up (d i)) (fun _ => transformed M c (raw P) i))

theorem expand :
    (finish M c P m h d).read L = whole L P ⊔ added L M c P m h d := by
  rw [read_finish,tops,prepaid,read_group]
  change Read.pi (fun i => ((P i).all + Plain.prior (P i) m h).read L) ⊔ _ = _
  simp only [Test.read_add,Twin.family_sup,whole,added]
  exact sup_assoc _ _ _

theorem added_iff (hx : W.Assigns (fun _ => env P) x) :
    W.Sees (added L M c P m h d) x ↔
      (∀ i k, W.At (up h) (fun j w => modO m (raw P i (x j w) k))) ∧
      ∀ i k, W.At (up (d i)) (fun j w => transformed M c (raw P) i (x j w) k) := by
  erw [added,World.sees_sup,World.sees_pi,World.sees_finset_sup,and_iff_right hx]
  refine and_congr (forall_congr' fun i => ?_) ?_
  · rw [Plain.read_prior,World.sees_tap,and_iff_right (World.assigns_pi.mp hx i)]
    exact World.at_pi
  simp only [mem_univ,forall_true_left,World.sees_tap,and_iff_right hx]
  exact forall_congr' fun _ => World.at_pi

theorem known (hs : Tracks L P Q x y a t) (i : J → Row B) (k : Fin b) :
    W.At (up t) (fun j w => raw Q i (y j w) k - a * raw P i (x j w) k) :=
  (hs i).known.map (fun _ z => z k)

theorem prefix_back (hs : Tracks L P Q x y a t) (ha : IsUnit (modO m a)) (ht : h ≤ t)
    (i : J → Row B) (k : Fin b)
    (hy : W.At (up h) (fun j w => modO m (raw Q i (y j w) k))) :
    W.At (up h) (fun j w => modO m (raw P i (x j w) k)) := by
  have hk := (known L P Q hs i k).cool (b := up h) (fun _ => by simpa using ht)
  refine (hy.pair hk).of_factors (.of_forall fun j u w he => ?_)
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  have hm := congrArg (modO m) h₂
  rw [map_sub,map_sub,h₁,map_mul,map_mul,sub_eq_add_neg,sub_eq_add_neg] at hm
  exact ha.mul_left_cancel (neg_injective (add_left_cancel hm))

theorem transform_sub (a : 𝓞 K) (u z : (J → Row B) → 𝓞 K) (i : J → Row B) :
    M.tensor c (fun j => z j - a * u j) i = M.tensor c z i - a * M.tensor c u i := by
  simp only [Mixer.tensor,Finset.mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [zsmul_eq_mul]
  ring

theorem known_output (hs : Tracks L P Q x y a t) (i : J → Row B) (k : Fin b) :
    W.At (up t) (fun j w => transformed M c (raw Q) i (y j w) k -
      a * transformed M c (raw P) i (x j w) k) := by
  have hu : W.At (up t) (fun j w z => raw Q z (y j w) k - a * raw P z (x j w) k) :=
    World.at_pi.mpr fun z => known L P Q hs z k
  refine (hu.map (fun _ z => M.tensor c z i)).congr ?_
  exact .of_forall fun j => funext fun w =>
    transform_sub M c a (fun z => raw P z (x j w) k) (fun z => raw Q z (y j w) k) i

theorem output_back (hs : Tracks L P Q x y a t) (ha : a ≠ 0)
    (i : J → Row B) (hi : d i ≤ t) (k : Fin b)
    (hy : W.At (up (d i)) (fun j w => transformed M c (raw Q) i (y j w) k)) :
    W.At (up (d i)) (fun j w => transformed M c (raw P) i (x j w) k) := by
  have hk := (known_output L M c P Q hs i k).cool (b := up (d i)) (fun _ => by simpa using hi)
  refine (hy.pair hk).of_factors (.of_forall fun j u w he => ?_)
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  rw [h₁,sub_eq_add_neg,sub_eq_add_neg] at h₂
  exact mul_left_cancel₀ ha (neg_injective (add_left_cancel h₂))

theorem pull (ha : a ≠ 0) (hu : IsUnit (modO m a))
    (ht : h ≤ t) (hd : ∀ i, d i ≤ h)
    (hx : W.Assigns (fun _ => env P) x) (hy : W.Assigns (fun _ => env Q) y)
    (hs : Tracks L P Q x y a t) (hq : W.Sees (added L M c Q m h d) y) :
    W.Sees (added L M c P m h d) x := by
  obtain ⟨h₁,h₂⟩ := (added_iff L M c Q m h d hy).mp hq
  exact (added_iff L M c P m h d hx).mpr
    ⟨fun i k => prefix_back L P Q m h hs hu ht i k (h₁ i k),
      fun i k => output_back L M c P Q d hs ha i ((hd i).trans ht) k (h₂ i k)⟩

end Goldbach.Arithmetic.Terminal.Batch.Restore
end
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Batch.Restore
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField WindowPrice Finset Board Mixer Jets
open scoped Classical BigOperators

variable {K B J : Type} [Field K] [NumberField K]
  [Fintype B] [Fintype J] [DecidableEq J] {b : ℕ} {I : Sector}
  {v : FinPlace K} {κ t : ℝ} (L : ScaledModel v κ)
  (M : Mixer B) (c : J → ℕ) (P Q : (J → Row B) → Pack K b I)
  (m : ℕ) [NeZero m] (h : ℝ) (d : (J → Row B) → ℝ)
  {a : 𝓞 K} {W : World L.series} {x : W.Val (fun _ => Domain P)}
  {y : W.Val (fun _ => Domain Q)}
variable {g e f : (J → Row B) → ℝ} {H : ℝ}

def net (Ξ : TestPrice K) :=
  Ξ.cost (finish M c P m h d) - ∑ i, Ξ.cost (P i).base

theorem net_aff : TestPrice.Aff (net M c P m h d) :=
  (TestPrice.Aff.cost _).sub (TestPrice.Aff.sum univ
    (f := fun Ξ i => Ξ.cost (P i).base) (fun i _ => TestPrice.Aff.cost _))

set_option maxHeartbeats 1900000 in
theorem at_model [L.WindowLaws]
    (u : ∀ i, Nonempty (Lift L (P i) (Q i) a H t (g i) (e i) (f i)))
    (ha : a ≠ 0) (hu : IsUnit (modO m a)) (ht : h ≤ t) (hd : ∀ i, d i ≤ h) :
    net M c P m h d L.testPrice + (∑ i, g i) ≤
      net M c Q m h d L.testPrice + ((∑ i, f i)+2*∑ i, e i) := by
  have hb := family_bound L P Q (fun i => Classical.choice (u i))
    (added L M c P m h d) (added L M c Q m h d)
    (fun _ _ _ hx hy hs hh => pull L M c P Q m h d ha hu ht hd hx hy hs hh)
  rw [← Asymptotic.const_le (u := L.U)]
  simp only [net,map_add,map_sub,map_sum,L.const_testPrice,expand]
  rw [basal_cost,basal_cost] at hb
  simpa only [map_add,map_sum] using hb

variable (Ω : PriceSystem K)

theorem at_scale (hk : 0 < κ)
    (u : ∀ (L : ScaledModel v κ) [L.WindowLaws], ∀ i,
      Nonempty (Lift L (P i) (Q i) a H t (g i) (e i) (f i)))
    (ha : a ≠ 0) (hu : IsUnit (modO m a)) (ht : h ≤ t) (hd : ∀ i, d i ≤ h) :
    net M c P m h d (Ω.W v κ) + (∑ i, g i) ≤
      net M c Q m h d (Ω.W v κ) + ((∑ i, f i)+2*∑ i, e i) := by
  let _ : Profiles := @profiles (@bose Cone.costs)
  exact (Ω.W_transfer v hk).le ((net_aff M c P m h d).add (.const _))
    ((net_aff M c Q m h d).add (.const _)) (fun A => at_model A M c P Q m h d (u A) ha hu ht hd)

theorem taps (hk : 0 < κ) (hp : ∀ i, (P i).base.Taps) :
    (∑ i, (Ω.W v κ).cost (P i).base) = ∑ i, Ω.C.cost (P i).base :=
  sum_congr rfl fun i _ => Ω.taps v hk (hp i)

theorem cold_step (hk : 0 < κ)
    (hp : ∀ i, (P i).base.Taps ∧ (P i).all.Pure)
    (hq : ∀ i, (Q i).base.Taps ∧ (Q i).all.Pure)
    (u : ∀ (L : ScaledModel v κ) [L.WindowLaws], ∀ i,
      Nonempty (Lift L (P i) (Q i) a H t (g i) (e i) (f i)))
    (ha : a ≠ 0) (hu : IsUnit (modO m a)) (ht : h ≤ t) (hd : ∀ i, d i ≤ h) :
    net M c P m h d Ω.C + (∑ i, g i) ≤ net M c Q m h d Ω.C +
      ((∑ i, f i)+2*∑ i, e i) + κ*((∑ i, (P i).all.fee) / v.place.weight) := by
  have hw := at_scale M c P Q m h d Ω hk u ha hu ht hd
  have ho := Ω.pf_single v hk (finish_pure M c P m h d (fun i => (hp i).2))
  have hn := Ω.dom v hk (finish_pure M c Q m h d (fun i => (hq i).2))
  rw [finish_fee] at ho
  unfold net at hw ⊢
  rw [taps P Ω hk (fun i => (hp i).1),taps Q Ω hk (fun i => (hq i).1)] at hw
  linarith only [hw,ho,hn]

theorem of_prime (N : ℕ) (hc : v.resPrime.val.Coprime m) :
    (v.resPrime.val : 𝓞 K)^N ≠ 0 ∧ IsUnit (modO m ((v.resPrime.val : 𝓞 K)^N)) := by
  rw [map_pow,map_natCast]
  exact ⟨pow_ne_zero N (Nat.cast_ne_zero.mpr v.resPrime.property.ne_zero),
    (Purse.unit_low hc).pow N⟩

end Goldbach.Arithmetic.Terminal.Batch.Restore
end
end FileGBTwinFamily

section FileGBChoice
/-!
# 选一条共用历史

每个新位置可以自由指定行系数、每个标签的叶排列以及纯或混合读法。
旧位置的实测值直接充当两类读法的共同参照。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width Moving
open Real (log)
open scoped Classical BigOperators

variable {K B E U : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Fintype B] [Fintype E] [Fintype U] {D a ν s p l j : ℕ} [NeZero D]
  {ε ρ : ℝ} {L : Low K D} {v : FinPlace K}
  {Y : Grounds L v.resPrime.val ε} {M : Mixer B}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ} {R : B → U → E → ℕ}
  {P : LeafPeriod u R v.resPrime (frob v)}
  (T : Trial Y P q M a ν)

abbrev Entry (B U : Type) (a ν p : ℕ) := Bool × OptionAt B U a ν p

def letters (z : List (Entry B U a ν p)) (i : Fin z.length) :=
  (z.get i).2

def colors (z : List (Entry B U a ν p)) (i : Fin z.length) :=
  (z.get i).1

theorem letters_cons (z : List (Entry B U a ν p)) (b : Bool)
    (t : OptionAt B U a ν p) :
    letters ((b,t)::z) = prepend t (letters z) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [head]
    rfl
  rw [back]
  rfl

theorem colors_cons (z : List (Entry B U a ν p)) (b : Bool)
    (t : OptionAt B U a ν p) :
    colors ((b,t)::z) = prepend b (colors z) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [head]
    rfl
  rw [back]
  rfl

def inputs (z : List (Entry B U a ν v.resPrime.val)) (_ : True) (h : z.length ≤ 2^ν) :=
  T.input (letters z) h

variable (G : Schedule.Layout M ρ l j (M.notch u (multiple q ν))) (Ξ : PriceSystem K)
  (m f : ℕ) [NeZero m] (w : ℝ)

def value (c : Fin s → OptionAt B U a ν v.resPrime.val) (b : Fin s → Bool)
    (hs : s ≤ 2^ν) : Cell :=
  fun i t => (T.input c hs).value M b G Ξ (powers m f t) (((2^ν:ℕ):ℝ)^300)
    (((2^ν:ℕ):ℝ)^250) (Scale.depth (2^ν) w i)

def current :=
  actual M G Ξ (powers m f) (Scale.depth (2^ν) w) Prod.fst (fun _ => True)
    T.inputs (((2^ν:ℕ):ℝ)^300) (((2^ν:ℕ):ℝ)^250)

theorem current_eq (z : List (Entry B U a ν v.resPrime.val)) (hs : z.length ≤ 2^ν) :
    T.current G Ξ m f w z = T.value G Ξ m f w (letters z) (colors z) hs :=
  actual_eq M G Ξ (powers m f) (Scale.depth (2^ν) w) Prod.fst (fun _ => True) T.inputs
    z trivial hs _ _

def invoice (W : ℝ) (i : Bool) : Cell :=
  fun _ t => M.tagged u (multiple q ν)
    (prices K W (powers m f) t) G.U G.t i

def excess (c : Fin s → OptionAt B U a ν v.resPrime.val) (b : Fin s → Bool)
    (hs : s < 2^ν) (t : OptionAt B U a ν v.resPrime.val) (i : Bool) : Cell :=
  fun h r => Board.scale B *
    (T.value G Ξ m f w (prepend t c) (prepend i b) hs h r -
     T.value G Ξ m f w c b hs.le h r) - invoice G m f (target Y.w D (2^ν) (a+1)) i h r

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem choose (hρ : 0 < ρ) (hG : 1+G.U ≤ (ν:ℝ)^10)
    (hw₀ : 0 ≤ w) (hw : w ≤ ((2^ν:ℕ):ℝ))
    (hm : m ∣ D) (hl : log m ≤ ((2^ν:ℕ):ℝ)) (hf : (f:ℝ)*log m ≤ ((2^ν:ℕ):ℝ)) :
    ∃ (s : ℕ) (hs : s < 2^ν) (c : Fin s → OptionAt B U a ν v.resPrime.val) (b : Fin s → Bool),
      ∀ t i, table ((2^ν:ℕ)^6) (T.excess G Ξ m f w c b hs t i) ≤
        Board.scale B * (125/(ν:ℝ)^10) := by
  let live : List (Entry B U a ν v.resPrime.val) → Prop := fun _ => True
  let ok : List (Entry B U a ν v.resPrime.val) → Entry B U a ν v.resPrime.val → Prop :=
    fun _ _ => True
  let base := fun z (_ : Entry B U a ν v.resPrime.val) => T.current G Ξ m f w z
  have hε : 0 ≤ 1/(ν:ℝ)^10 := by positivity
  obtain ⟨z,_,hs,hz⟩ := Scale.launch G Ξ Prod.fst live T.inputs T.work.time hρ hG hw₀ hw
    hl hf T.input_width (fun z _ hr => T.work.stageEnds T.layout (letters z) hr.le)
    ok trivial (fun _ _ _ _ _ => trivial) base (T.start Ξ hm hf hw (letters []))
    (fun _ _ _ _ _ => le_add_of_nonneg_right hε)
  refine ⟨z.length,hs,letters z,colors z,fun t i => ?_⟩
  have hx := hz (i,t) trivial
  change table ((2^ν:ℕ)^6) (fun h r => Board.scale B *
    (T.current G Ξ m f w ((i,t)::z) h r - T.current G Ξ m f w z h r) -
    invoice G m f (target Y.w D (2^ν) (a+1)) i h r) ≤ _ at hx
  rw [T.current_eq G Ξ m f w _ (show ((i,t)::z).length ≤ 2^ν from hs),
    T.current_eq G Ξ m f w z hs.le,letters_cons,colors_cons] at hx
  exact hx

end Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
end

/-!
# 当前位的整行恒等式

先沿旧历史做张量变换，再对每一条旧行同时做当前门。
这与一次做全长变换逐项相等，包括空历史。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open ProbeCalculus Cone NumberField WindowPrice Finset Board Mixer Fan Batch Width Moving
open scoped Classical BigOperators

variable {B A : Type} [Fintype B] [AddCommGroup A] {s : ℕ} (M : Mixer B)

abbrev splitAtZero (X : Type) (s : ℕ) : X × (Fin s → X) ≃ (Fin (s+1) → X) :=
  Fin.consEquiv fun _ => X

theorem sum_prepend (X : Type) [Fintype X] (g : (Fin (s+1) → X) → A) :
    ∑ k, g k = ∑ x, ∑ i, g (prepend x i) := by
  rw [← Equiv.sum_comp (splitAtZero X s) g,Fintype.sum_prod_type]
  rfl

include M in
theorem scaled_prepend (g : (Fin (s+1) → Row B) → ℝ) :
    Board.scale B * (𝔼 k, g k) = ∑ x, 𝔼 i, g (prepend x i) := by
  have h : (𝔼 k, g k) = 𝔼 y : Row B × (Fin s → Row B), g (prepend y.1 y.2) :=
    (Fintype.expect_equiv (splitAtZero (Row B) s) _ _ (fun _ => rfl)).symm
  rw [h,← univ_product_univ,expect_product,Fintype.expect_eq_sum_div_card,Board.count]
  exact mul_div_cancel₀ _ M.scale_positive.ne'

theorem tensor_prepend (c : Fin s → ℕ) (d : ℕ)
    (z : (Fin (s+1) → Row B) → A) (i : Fin s → Row B) (x : Row B) :
    M.tensor (prepend d c) z (prepend x i) =
      M.gate A d (fun y => M.tensor c (fun a => z (prepend y a)) i) x := by
  rw [Mixer.tensor,sum_prepend (Row B),M.matrix]
  refine sum_congr rfl fun y _ => ?_
  rw [Mixer.tensor,Finset.smul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [Fin.prod_univ_succ,head,back,smul_smul]

variable {K E U : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Fintype E] [Fintype U] {D a ν l j : ℕ} [NeZero D]
  {ε ρ : ℝ} {L : Low K D} {v : FinPlace K}
  {Y : Grounds L v.resPrime.val ε}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ} {R : B → U → E → ℕ}
  {P : LeafPeriod u R v.resPrime (frob v)}

theorem height_prepend (b : Fin s → Bool) (k : Bool) (d : ℝ)
    (G : Schedule.Layout M ρ l j (M.notch u q)) (x : Row B) (i : Fin s → Row B) :
    height (board M u q (prepend k b) G) d (prepend x i) =
      height (board M u q b G) d i + roof G.t (M.notch u q) G.U k x := by
  simp only [height,board,total,Fin.sum_univ_succ,head,back]
  ring

namespace Trial
variable {M} (T : Trial Y P q M a ν) (c : Fin s → OptionAt B U a ν v.resPrime.val)
  (hs : s < 2^ν) (t : OptionAt B U a ν v.resPrime.val)

theorem c_prepend :
    (T.input (prepend t c) hs).c = prepend t.coefficient (T.input c hs.le).c := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [head]
    change (prepend t c 0).coefficient = t.coefficient
    rw [head]
  rw [back]
  exact T.layout.old_coefficient c hs t j

theorem current_gate (z : (Fin (s+1) → Row B) → A) (i : Fin s → Row B) (x : Row B) :
    M.tensor (T.input (prepend t c) hs).c z (prepend x i) =
      M.gate A t.coefficient
        (fun y => M.tensor (T.input c hs.le).c (fun j => z (prepend y j)) i) x := by
  rw [T.c_prepend c hs t]
  exact tensor_prepend ..

theorem current_output {b : ℕ} {I : Sector}
    (F : (Fin (s+1) → Row B) → Pack K b I)
    (z : Domain F) (i : Fin s → Row B) (x : Row B) (d : Fin b) :
    (result M (T.input (prepend t c) hs).c F (prepend x i)).out z d =
      M.gate (𝓞 K) t.coefficient
        (fun y => M.tensor (T.input c hs.le).c (fun j => raw F (prepend y j) z d) i) x :=
  T.current_gate c hs t (fun j => raw F j z d) i x

end Trial
end Goldbach.Arithmetic.Terminal.Scale.BatchWidth
end

/-!
# 去掉空标记的当前位

标记试验和标记费用都只读正重数项。新增位置没有标记时，
连同叶树、整数差分和基线读数在内，原包逐项保留。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open ProbeCalculus Cone NumberField WindowPrice Finset Board Fan Batch Width
open scoped Classical BigOperators

variable {K E A : Type} [Field K] [NumberField K] [Fintype E]
  {b n s : ℕ} {I : Sector} {η : ℝ}

theorem terms_prepend [AddCommMonoid A]
    (c : Fin (s+1) × E → ℕ) (d : Fin s × E → ℕ)
    (F : Fin (s+1) × E → A) (G : Fin s × E → A)
    (hc : ∀ j : Fin s, ∀ e, c (j.succ,e) = d (j,e)) (hF : ∀ j : Fin s, ∀ e, F (j.succ,e) = G (j,e)) :
    ∑ i ∈ univ.filter (fun i => 0 < c i), F i =
      (∑ e ∈ univ.filter (fun e => 0 < c (0,e)), F (0,e)) +
        ∑ i ∈ univ.filter (fun i => 0 < d i), G i := by
  simp only [sum_filter,Fintype.sum_prod_type,Fin.sum_univ_succ,hc,hF]

theorem weight_prepend (c : Fin (s+1) × E → ℕ) (d : Fin s × E → ℕ)
    (F : Fin (s+1) × E → Band) (G : Fin s × E → Band)
    (hc : ∀ j : Fin s, ∀ e, c (j.succ,e) = d (j,e)) (hF : ∀ j : Fin s, ∀ e, F (j.succ,e) = G (j,e)) :
    Plain.weight c F = Plain.weight (fun e => c (0,e)) (fun e => F (0,e)) +
      Plain.weight d G :=
  terms_prepend c d (fun i => (F i).len) (fun i => (G i).len) hc
    (fun j e => congrArg Band.len (hF j e))

variable (V : Fin (s+1) × E → Period.Band Gal(K/ℚ)) (W : Fin s × E → Period.Band Gal(K/ℚ))
  (F : Fin (s+1) × E → Band) (G : Fin s × E → Band)
  (hv : ∀ j : Fin s, ∀ e, (V (j.succ,e)).tag = (W (j,e)).tag)
  (hf : ∀ j : Fin s, ∀ e, F (j.succ,e) = G (j,e))
  (A₀ : Leaf K b) (H : ℝ)

include hv hf
theorem raw_same (I : Sector) (c : Fin (s+1) × E → ℕ) (d : Fin s × E → ℕ)
    (hc : ∀ j : Fin s, ∀ e, c (j.succ,e) = d (j,e)) (h0 : ∀ e, c (0,e) = 0) :
    Pack.raw I A₀ V c F H = Pack.raw I A₀ W d G H := by
  let f := fun i => ∑ l, Test.win (Pack.window I A₀ V i l) (F i) H
  let g := fun i => ∑ l, Test.win (Pack.window I A₀ W i l) (G i) H
  have hp : ∀ j : Fin s, ∀ e, f (j.succ,e) = g (j,e) := by
    intro j e
    refine sum_congr rfl fun l _ => ?_
    have he : Pack.window I A₀ V (j.succ,e) l = Pack.window I A₀ W (j,e) l := by
      simp only [Pack.window,hv]
    rw [hf,he]
  have h : (Pack.raw I A₀ V c F H).mark = (Pack.raw I A₀ W d G H).mark := by
    change ∑ i ∈ univ.filter (fun i => 0 < c i), f i =
      ∑ i ∈ univ.filter (fun i => 0 < d i), g i
    rw [terms_prepend c d f g hc hp]
    simp [h0]
  exact congrArg (Pack.raw I A₀ V c F H).stamp h

set_option maxHeartbeats 1050000 in
theorem tree_same (S : ℕ → Stage K b) (β : Module.Basis (K →+* ℂ) ℤ (𝓞 K))
    (r : ℕ → Fin b → ℝ) (ℓ : ℝ) (U : Tree η n I)
    (c : Path n → Fin (s+1) × E → ℕ) (d : Path n → Fin s × E → ℕ)
    (hc : ∀ t, ∀ j : Fin s, ∀ e, c t (j.succ,e) = d t (j,e)) (h0 : ∀ t e, c t (0,e) = 0) :
    Fan.assemble A₀ S β r H ℓ V F U c = Fan.assemble A₀ S β r H ℓ W G U d := by
  induction U with
  | leaf =>
    rw [Fan.assemble,Fan.assemble]
    exact raw_same V W F G hv hf A₀ H _ _ _ (hc _) (h0 _)
  | join g he u v ih ik =>
    rw [Fan.assemble,Fan.assemble,ih (c ∘ addBit false) (d ∘ addBit false)
      (fun t => hc (addBit false t)) (fun t => h0 (addBit false t)),
      ik (c ∘ addBit true) (d ∘ addBit true)
      (fun t => hc (addBit true t)) (fun t => h0 (addBit true t))]

end Goldbach.Arithmetic.Terminal.Scale.BatchWidth
end

/-!
# 两类伴随行的实际包和各行的扣项
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open ProbeCalculus Cone NumberField WindowPrice Finset Board Fan Batch Width Mixer
open scoped Classical BigOperators

variable {K B E U : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Fintype B] [Fintype E] [Fintype U] {D a ν s : ℕ} [NeZero D]
  {ε : ℝ} {L : Low K D} {v : FinPlace K}
  {Y : Grounds L v.resPrime.val ε} {M : Mixer B}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ} {R : B → U → E → ℕ}
  {P : LeafPeriod u R v.resPrime (frob v)}
  (T : Trial Y P q M a ν) (c : Fin s → OptionAt B U a ν v.resPrime.val)

def packet (hs : s ≤ 2^ν) (H : ℝ) :
    (Fin s → Row B) → Pack K (blocks Y.base ν) T.Z.sector :=
  let A := T.input c hs
  prepared A.V A.R A.S A.β (box Y.base ν) (box Y.base ν) H A.T A.activeAt A.grid.mother

def credit (hs : s ≤ 2^ν) (m : ℕ) [NeZero m] (H h : ℝ) :=
  let A := T.input c hs
  reference (K := K) H A.activeAt m h A.grid.mother

variable (hs : s < 2^ν) (t : OptionAt B U a ν v.resPrime.val)

def strip (x : Row B) (r : Path (a+1)) (e : E) :=
  x.elim (fun b => repeated R ν b (t.pick x r) e) (fun _ => 0)

def fresh (x : Row B) :=
  Plain.bands (strip (R := R) t x)
    (fun e => (T.input (prepend t c) hs).grid.mother (0,e))

set_option maxRecDepth 4600 in
set_option maxHeartbeats 1600000 in
theorem old_packet (H : ℝ) (i : Fin s → Row B) (x : B ⊕ B) :
    T.packet (prepend t c) hs H (prepend (.inr x) i) = T.packet c hs.le H i := by
  have hr : (T.input (prepend t c) hs).R (prepend (.inr x) i) = (T.input c hs.le).R i :=
    T.layout.old_row c hs t i x
  dsimp only [packet,prepared]
  rw [hr]
  refine tree_same _ _ _ _ (T.layout.old_tag c hs t) (T.layout.old_mother c hs t)
    _ _ _ _ _ _ _ _ _ (fun r => T.layout.old_marks c hs t i (.inr x) r) ?_
  exact fun r e => T.layout.new_marks c hs t i (.inr x) r e

set_option maxRecDepth 4600 in
set_option maxHeartbeats 1400000 in
theorem expanded (i : Fin s → Row B) (x : Row B) :
    Plain.bands ((T.input (prepend t c) hs).activeAt (prepend x i))
      (T.input (prepend t c) hs).grid.mother =
    T.fresh c hs t x +
      Plain.bands ((T.input c hs.le).activeAt i) (T.input c hs.le).grid.mother := by
  rw [fresh,Plain.bands,Plain.bands,Plain.bands,← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  have hu : (fun e => (T.input (prepend t c) hs).activeAt (prepend x i) r (0,e)) =
      strip (R := R) t x r := funext (T.layout.new_marks c hs t i x r)
  erw [weight_prepend ((T.input (prepend t c) hs).activeAt (prepend x i) r)
      ((T.input c hs.le).activeAt i r) (T.input (prepend t c) hs).grid.mother (T.input c hs.le).grid.mother
      (T.layout.old_marks c hs t i x r) (T.layout.old_mother c hs t),hu]

theorem zero_fresh (x : B ⊕ B) : T.fresh c hs t (.inr x) = 0 := by
  simp [fresh,strip,Plain.bands,Plain.weight]

theorem credit_prepend (m : ℕ) [NeZero m] (H h : ℝ) (x : Row B) (i : Fin s → Row B) :
    T.credit (prepend t c) hs m H h (prepend x i) =
      H*T.fresh c hs t x + T.credit c hs.le m H h i := by
  dsimp only [credit,reference]
  rw [T.expanded c hs t i x,mul_add,add_assoc]

theorem credit_all (m : ℕ) [NeZero m] (H h : ℝ) :
    Board.scale B * (𝔼 i, T.credit (prepend t c) hs m H h i) =
      (∑ x : B, H * T.fresh c hs t (.inl x)) +
        Board.scale B * (𝔼 i, T.credit c hs.le m H h i) := by
  let _ : Nonempty B := ⟨M.root⟩
  rw [scaled_prepend M]
  simp only [T.credit_prepend c hs t,expect_add_distrib,Fintype.expect_const,
    sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Board.count]
  congr 1
  rw [Fintype.sum_sum_type]
  simp [T.zero_fresh c hs t]

end Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
end

/-!
# 单列增量的实测总价

保持同一项试验价格，消去所有旧行的基线和所有共同扣项。
留下全表的顶读数与源行基线的净变化，以及当前标记的扣项。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open ProbeCalculus Cone NumberField WindowPrice Finset Board Fan Batch Width Mixer
open scoped Classical BigOperators

variable {K B E U : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Fintype B] [Fintype E] [Fintype U] {D a ν s l j : ℕ} [NeZero D]
  {ε ρ : ℝ} {L : Low K D} {v : FinPlace K}
  {Y : Grounds L v.resPrime.val ε} {M : Mixer B}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ} {R : B → U → E → ℕ}
  {P : LeafPeriod u R v.resPrime (frob v)}
  (T : Trial Y P q M a ν)
  (c : Fin s → OptionAt B U a ν v.resPrime.val)
  (b : Fin s → Bool) (G : Schedule.Layout M ρ l j (M.notch u (multiple q ν)))
  (Ξ : TestPrice K) (m : ℕ) [NeZero m] (H h d : ℝ)

def size (s : ℕ) := volume T.Z.sector (blocks Y.base ν) (Fin s → Row B)

def paid (hs : s ≤ 2^ν) :=
  Ξ.cost (finish M (T.input c hs).c (T.packet c hs H) m h
    (height (board M u (multiple q ν) b G) d))

def spent (hs : s ≤ 2^ν) := ∑ i, Ξ.cost (T.packet c hs H i).base

def measured (hs : s ≤ 2^ν) :=
  (T.paid c b G Ξ m H h d hs - T.spent c Ξ H hs) / T.size s - (𝔼 i, T.credit c hs m H h i)

theorem measured_global (Ω : PriceSystem K) (hs : s ≤ 2^ν) :
    T.measured c b G Ω.C m H h d hs =
      (T.input c hs).value M b G Ω m H h d := rfl

theorem measured_local (Z : Glass.Realization K) (w : FinPlace K) (hs : s ≤ 2^ν) :
    T.measured c b G (Z.posted.W w (T.input c hs).κ) m H h d hs =
      (T.input c hs).local_value M b G Z m H h d w := rfl

theorem size_step (s : ℕ) : T.size (s+1) = Board.scale B * T.size s := by
  have he := Fintype.card_congr (splitAtZero (Row B) s)
  rw [Fintype.card_prod] at he
  rw [size,size,volume,volume,← he,Nat.cast_mul,Board.count]
  ring

variable (hs : s < 2^ν) (t : OptionAt B U a ν v.resPrime.val) (k : Bool)

def deposit := ∑ x : B, ∑ i : Fin s → Row B,
  (Ξ.cost (T.packet (prepend t c) hs H (prepend (.inl x) i)).base -
   Ξ.cost (T.packet c hs.le H i).base)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
theorem spent_step :
    T.spent (prepend t c) Ξ H hs = T.deposit c Ξ H hs t + Board.scale B*T.spent c Ξ H hs.le := by
  rw [← sub_eq_iff_eq_add,spent,sum_prepend]
  have hc : Board.scale B*T.spent c Ξ H hs.le = ∑ _ : Row B, T.spent c Ξ H hs.le := by
    rw [sum_const,card_univ,nsmul_eq_mul,Board.count]
  rw [hc,← sum_sub_distrib,Fintype.sum_sum_type]
  have he (x : B ⊕ B) :
      (∑ i : Fin s → Row B, Ξ.cost (T.packet (prepend t c) hs H (prepend (.inr x) i)).base) -
        T.spent c Ξ H hs.le = 0 := by
    apply sub_eq_zero.mpr
    refine sum_congr rfl fun i _ => ?_
    have hq := congrArg (fun Q : Pack K (blocks Y.base ν) T.Z.sector => Ξ.cost Q.base)
      (T.old_packet c hs t H i x)
    exact hq
  simp only [he,sum_const_zero,add_zero]
  simp only [spent,deposit,sum_sub_distrib]

def increase :=
  (T.paid (prepend t c) (prepend k b) G Ξ m H h d hs -
    Board.scale B * T.paid c b G Ξ m H h d hs.le - T.deposit c Ξ H hs t) / T.size s -
      ∑ x : B, H*T.fresh c hs t (.inl x)

private theorem cancel_paid (S V p q a w y z r : ℝ) (hs : 0 < S) (hy : S*y = r+S*z) :
    S * ((p-(w+S*a))/(S*V) - y - ((q-a)/V - z)) =
      (p-S*q-w)/V - r := by
  rw [mul_sub,mul_sub,← mul_div_assoc,mul_div_mul_left _ _ hs.ne',hy]
  ring

set_option maxRecDepth 5200 in
set_option maxHeartbeats 1400000 in
theorem increase_eq :
    Board.scale B * (T.measured (prepend t c) (prepend k b) G Ξ m H h d hs -
      T.measured c b G Ξ m H h d hs.le) = T.increase c b G Ξ m H h d hs t k := by
  rw [measured,measured,T.size_step,T.spent_step c Ξ H hs t,increase]
  exact cancel_paid _ _ _ _ _ _ _ _ _ M.scale_positive (T.credit_all c hs t m H h)

end Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
end

/-!
# 按所选首位的母窗计算扣项

每个候选从同一总表中取自己的母格。逐叶的二值重数按各自的排列归并，
得到预先给定的列重数。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open ProbeCalculus Cone NumberField WindowPrice Finset Board Fan Batch Width Mixer Moving
open Real (log)
open scoped Classical BigOperators

variable {K B E U : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Fintype B] [Fintype E] [Fintype U] {D a ν s l j : ℕ} [NeZero D]
  {ε ρ : ℝ} {L : Low K D} {v : FinPlace K}
  {Y : Grounds L v.resPrime.val ε} {M : Mixer B}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ} {R : B → U → E → ℕ}
  {P : LeafPeriod u R v.resPrime (frob v)}
  (T : Trial Y P q M a ν)
  (c : Fin s → OptionAt B U a ν v.resPrime.val)
  (b : Fin s → Bool) (G : Schedule.Layout M ρ l j (M.notch u (multiple q ν)))
  (Ξ : PriceSystem K) (m f : ℕ) [NeZero m] (w : ℝ)
  (hs : s < 2^ν) (t : OptionAt B U a ν v.resPrime.val)

def width_now (e : E) :=
  ((T.input (prepend t c) hs).grid.mother (0,e)).len

theorem binary_size {a : ℕ} (ha : a ≤ 1) (z : ℝ) :
    (if 0 < a then z else 0) = (a:ℝ)*z := by
  rcases Nat.eq_zero_or_pos a with h|h
  · simp [h]
  have he : a = 1 := by omega
  simp [he]

private theorem full_weight {J : Type} [Fintype J] (a : J → ℕ) (Z : J → Band) :
    Plain.weight a Z = ∑ j, if 0 < a j then (Z j).len else 0 := by
  simp only [Plain.weight,Finset.sum_filter]

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1250000 in
theorem fresh_eq (x : B) :
    T.fresh c hs t (.inl x) = ∑ e, multiple q ν x e * T.width_now c hs t e := by
  rw [fresh,Plain.bands]
  simp only [full_weight,strip,Sum.elim_inl]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  have hu : (∑ r, repeated R ν x (t.pick (.inl x) r) e) = multiple q ν x e := by
    rw [Equiv.sum_comp (t.pick (.inl x)) (fun i => repeated R ν x i e)]
    have he := congrFun (T.layout.total x) e
    rwa [Finset.sum_apply] at he
  rw [← hu,Nat.cast_sum,Finset.sum_mul]
  refine sum_congr rfl fun r _ => ?_
  exact binary_size (T.layout.binary x _ e) _

def charge (k : Bool) : Cell :=
  fun i j => T.increase c b G Ξ.C (powers m f j) (((2^ν:ℕ):ℝ)^300)
    (((2^ν:ℕ):ℝ)^250) (Scale.depth (2^ν) w i) hs t k -
      invoice G m f (target Y.w D (2^ν) (a+1)) k i j

set_option maxRecDepth 5200 in
set_option maxHeartbeats 1300000 in
theorem charge_eq (k : Bool) :
    T.charge c b G Ξ m f w hs t k = T.excess G Ξ m f w c b hs t k := by
  funext i j
  rw [charge,← T.increase_eq,T.measured_global,T.measured_global]
  rfl

set_option maxRecDepth 5200 in
set_option maxHeartbeats 1200000 in
theorem pick (hρ : 0 < ρ) (hG : 1+G.U ≤ (ν:ℝ)^10)
    (hw₀ : 0 ≤ w) (hw : w ≤ ((2^ν:ℕ):ℝ))
    (hm : m ∣ D) (hl : log m ≤ ((2^ν:ℕ):ℝ)) (hf : (f:ℝ)*log m ≤ ((2^ν:ℕ):ℝ)) :
    ∃ (s : ℕ) (hs : s < 2^ν) (c : Fin s → OptionAt B U a ν v.resPrime.val) (b : Fin s → Bool),
      ∀ t k, table ((2^ν:ℕ)^6) (T.charge c b G Ξ m f w hs t k) ≤
        Board.scale B * (125/(ν:ℝ)^10) := by
  obtain ⟨s,hs,c,b,hb⟩ := T.choose G Ξ m f w hρ hG hw₀ hw hm hl hf
  exact ⟨s,hs,c,b,fun t k => (congrArg (table _) (T.charge_eq c b G Ξ m f w hs t k)).trans_le
    (hb t k)⟩

end Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
end

/-!
# 消去两候选共有的整行基线

把包的标记清空后，合包只依赖两个子包清空后的数据。
这样可同时比较不同排列、不同门系数和两种读法。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open ProbeCalculus Cone NumberField WindowPrice Finset Board Fan Batch Width Mixer
open scoped Classical BigOperators

variable {K E : Type} [Field K] [NumberField K] [Fintype E]
  {b n : ℕ} {I : Sector} {η : ℝ}

def bare (P : Pack K b I) := P.stamp 0

set_option maxRecDepth 3400 in
set_option maxHeartbeats 1300000 in
theorem bare_tree (L : Leaf K b) (S : ℕ → Stage K b)
    (β : Module.Basis (K →+* ℂ) ℤ (𝓞 K)) (r : ℕ → Fin b → ℝ) (H ℓ : ℝ)
    (V V' : E → Period.Band Gal(K/ℚ)) (F F' : E → Band) (U : Tree η n I)
    (c d : Path n → E → ℕ) :
    bare (Fan.assemble L S β r H ℓ V F U c) = bare (Fan.assemble L S β r H ℓ V' F' U d) := by
  induction U with
  | leaf =>
    rw [Fan.assemble,Fan.assemble]
    rfl
  | @join n g he u v ih ik =>
    rw [Fan.assemble,Fan.assemble]
    have heq := congrArg₂ (fun P Q => bare (Pack.combine (a := g) P Q (S n) β (r n) H ℓ))
      (ih (c ∘ addBit false) (d ∘ addBit false))
      (ik (c ∘ addBit true) (d ∘ addBit true))
    exact heq

end Goldbach.Arithmetic.Terminal.Scale.BatchWidth
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open ProbeCalculus Cone NumberField WindowPrice Finset Board Fan Batch Width Mixer
open scoped Classical BigOperators

variable {K B E U : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Fintype B] [Fintype E] [Fintype U] {D a ν s l j : ℕ} [NeZero D]
  {ε ρ : ℝ} {L : Low K D} {v : FinPlace K}
  {Y : Grounds L v.resPrime.val ε} {M : Mixer B}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ} {R : B → U → E → ℕ}
  {P : LeafPeriod u R v.resPrime (frob v)}
  (T : Trial Y P q M a ν)
  (c c' : Fin s → OptionAt B U a ν v.resPrime.val)
  (b : Fin s → Bool) (G : Schedule.Layout M ρ l j (M.notch u (multiple q ν)))
  (Ξ : TestPrice K) (m : ℕ) [NeZero m] (H h d : ℝ)

set_option maxRecDepth 4800 in
set_option maxHeartbeats 1300000 in
theorem same_base (hs : s ≤ 2^ν) (i : Fin s → Row B) :
    Ξ.cost (T.packet c hs H i).base = Ξ.cost (T.packet c' hs H i).base := by
  have hb : bare (T.packet c hs H i) = bare (T.packet c' hs H i) := by
    dsimp only [packet,prepared]
    exact bare_tree _ _ _ _ _ _ _ _ _ _ _ _ _
  have heq := congrArg (fun Q : Pack K (blocks Y.base ν) T.Z.sector => Ξ.cost Q.base) hb
  exact heq

variable (hs : s < 2^ν) (t t' : OptionAt B U a ν v.resPrime.val)

theorem same_deposit :
    T.deposit c Ξ H hs t = T.deposit c' Ξ H hs t' := by
  refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
  rw [T.same_base (prepend t c) (prepend t' c') Ξ H hs,T.same_base c c' Ξ H hs.le]

set_option maxRecDepth 5400 in
set_option maxHeartbeats 1250000 in
theorem compare_with_width (k k' : Bool) :
    T.increase c b G Ξ m H h d hs t k - T.increase c b G Ξ m H h d hs t' k' =
      (T.paid (prepend t c) (prepend k b) G Ξ m H h d hs -
       T.paid (prepend t' c) (prepend k' b) G Ξ m H h d hs) / T.size s -
        ((∑ x : B, H*T.fresh c hs t (.inl x)) - ∑ x : B, H*T.fresh c hs t' (.inl x)) := by
  rw [increase,increase,T.same_deposit c c Ξ H hs t t']
  ring

set_option maxRecDepth 5400 in
set_option maxHeartbeats 1250000 in
theorem compare_two (he : t.slot = t'.slot) (k k' : Bool) :
    T.increase c b G Ξ m H h d hs t k - T.increase c b G Ξ m H h d hs t' k' =
      (T.paid (prepend t c) (prepend k b) G Ξ m H h d hs -
       T.paid (prepend t' c) (prepend k' b) G Ξ m H h d hs) / T.size s := by
  have hw (e : E) : T.width_now c hs t e = T.width_now c hs t' e := by
    change (T.layout.grid.mother (Station.mapPair (slotMap (prepend t c)) hs (0,e))).len =
      (T.layout.grid.mother (Station.mapPair (slotMap (prepend t' c)) hs (0,e))).len
    rw [slot_prepend,slot_prepend,he]
  rw [T.compare_with_width c b G Ξ m H h d hs t t' k k']
  simp only [T.fresh_eq c hs t,T.fresh_eq c hs t',hw,sub_self,sub_zero]

end Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
end
end FileGBChoice

section FileGBWarmPrice
/-!
# 当前尺度下重新读取旧列

先在实际外扩母窗上给整行求一个统一的费用上界。窗口的共同尺度
取旧历史的尺度。新历史再缩小一次，有限地权重也保留到最后。
-/

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Warm
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic ProbeCalculus Cone NumberField Module Finset WindowPrice Fan
open scoped Classical BigOperators

variable {K E : Type} [Field K] [NumberField K] [Fintype E] {b n : ℕ}
  {C ℓ κ η L R H : ℝ} {I : Sector}
  {β : Basis (K →+* ℂ) ℤ (𝓞 K)}

theorem round_charge (a : E → ℕ) (Z : E → Band)
    (hk : 0 < κ) (hl : 0 < L) (hz : ∀ e, κ*L ≤ (Z e).lo)
    (hc : 0 ≤ C) (hr : fixedCost + C ≤ R) :
    κ * Pack.charge (b := b) a Z I.mass C ≤
      I.mass*b*(Fintype.card E * (R/L)) := by
  let d := I.mass*b*(R/L)
  have hn : 0 ≤ R := (add_nonneg fixed_pos.le hc).trans hr
  have hd : 0 ≤ d := mul_nonneg (mul_nonneg I.mass_pos.le (Nat.cast_nonneg _))
    (div_nonneg hn hl.le)
  have ht (e : E) : κ * Pack.tariff (b := b) I.mass C (Z e) ≤ d := by
    have hh := (scale_price (Z e) hc le_rfl hk hl (hz e)).trans
      (div_le_div_of_nonneg_right hr hl.le)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hh
      (mul_nonneg I.mass_pos.le (Nat.cast_nonneg b)))
    unfold Pack.tariff
    ring
  rw [Pack.charge,Finset.mul_sum]
  refine le_trans (sum_le_sum (g := fun _ => d) (fun e _ => ht e)) ?_
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => hd)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  unfold d
  ring

set_option maxHeartbeats 700000 in
theorem round_packet (u : E → Period.Band Gal(K/ℚ)) (Z : E → Band)
    (T : Tree η n I) (a : Path n → E → ℕ)
    {F : Leaf K b} {S : ℕ → Stage K b} (h : RangeBound F S β C ℓ)
    (hb : 0 < b) (hk : 0 < κ) (hl : 0 < L) (hz : ∀ e, κ*L ≤ (Z e).lo)
    (hr : fixedCost + (F.width+C+1) ≤ R) :
    κ * (Fan.assemble F S β (Goldbach.Arithmetic.radius F C ℓ) H ℓ u Z T a).all.fee ≤
      I.mass*b*(2^n*(Fintype.card E * (R/L))) := by
  have hp : 0 ≤ F.width + C + 1 := add_nonneg (add_nonneg (RangeBound.width_nn F) h.pos) one_pos.le
  have hf := Fan.fee F S β (Goldbach.Arithmetic.radius F C ℓ) H ℓ u Z T a (shaped F hb h)
  rw [rate] at hf
  refine (mul_le_mul_of_nonneg_left hf hk.le).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (s := univ) (fun i _ =>
    round_charge (b := b) (I := I) (a i) Z hk hl hz hp hr)).trans_eq ?_
  rw [sum_const,card_univ,Fan.cardinal,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring

end Goldbach.Arithmetic.Terminal.Warm
end


noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.Clock
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField Module Finset WindowPrice Fan EqualEdge
open scoped Classical BigOperators

variable {K E : Type} [Field K] [NumberField K] [Fintype E]
  {n r : ℕ} {x κ A C w : ℝ} (F : Clock r x)

include F

theorem drift_floor (D : Band) (hk : 0 < κ) (hm : (2:ℝ)^n ≤ r)
    (ht : 1/D.lo*unitAt κ n ≤ 2*(r:ℝ)^10) :
    κ*((r:ℝ)^12)⁻¹ ≤ D.lo := by
  have hp := F.pos
  have hb := D.pos
  have hκ : κ ≤ 2*(r:ℝ)^10 * D.lo * 2^n := by
    rw [unitAt,one_div,inv_mul_le_iff₀ hb,div_le_iff₀ (by positivity)] at ht
    rw [mul_comm (2*(r:ℝ)^10)]
    exact ht
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  refine hκ.trans ?_
  rw [mul_comm _ D.lo,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hb.le
  calc
    _ ≤ (r:ℝ)*r^10*r := by
      gcongr
      linarith only [F.rank]
    _ = (r:ℝ)^12 := by ring

theorem row_total (hw : w ≤ 2*(r:ℝ)^101) (hc : C ≤ r) (hf : Warm.fixedCost+1 ≤ r) :
    Warm.fixedCost + (w+C+1) ≤ (r:ℝ)^102 := by
  have ha := le_self_pow₀ F.oneR (by decide : (101:ℕ) ≠ 0)
  have hr : (4:ℝ) ≤ r := by linarith only [F.rank]
  rw [pow_succ]
  linarith only [hw,hc,hf,ha,mul_le_mul_of_nonneg_left hr
    (by positivity : 0 ≤ (r:ℝ)^101)]

theorem row_cost (hn : (2:ℝ)^n ≤ r) (he : (Fintype.card E:ℝ) ≤ (r:ℝ)^2) :
    (2:ℝ)^n * (Fintype.card E * ((r:ℝ)^102 / ((r:ℝ)^12)⁻¹)) ≤ (r:ℝ)^117 := by
  rw [div_inv_eq_mul]
  calc
    _ ≤ (r:ℝ)*(r^2*((r:ℝ)^102*r^12)) := by gcongr
    _ = _ := by ring

theorem place_size (v : FinPlace K) (he : (finrank ℚ K:ℝ) ≤ r) :
    1 ≤ v.place.weight*(r:ℝ) := by
  have ht : 1 ≤ (v.place.deg:ℝ) := by exact_mod_cast (show 1 ≤ v.place.deg from v.place.deg_pos)
  have hd : 0 < finrank ℚ K := Module.finrank_pos
  refine ht.trans ?_
  rw [OAI.NumberTheory.Transcendence.Arith.Place.weight,div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)

end Goldbach.Arithmetic.Terminal.Scale.Clock
end


noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width
open TreePrice TreePrice.Depth TreePrice.Zoom Launch EqualEdge
open Moving
open Real (log)
open scoped Classical BigOperators

variable {K B E U : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  [Fintype B] [Fintype E] [Fintype U] [LinearOrder Gal(K/ℚ)]
  {D a ν s l j : ℕ} [NeZero D]
  {ε ρ : ℝ} {L : Low K D} {v : FinPlace K}
  {Y : Grounds L v.resPrime.val ε} {M : Mixer B}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ} {R : B → U → E → ℕ}
  {P : LeafPeriod u R v.resPrime (frob v)}
  (T : Trial Y P q M a ν)

variable (c : Fin s → OptionAt B U a ν v.resPrime.val) (hs : s ≤ 2^ν) (H : ℝ)

theorem old_grid :
    (T.input c hs).ScheduleBound (fun _ => ε) (((2^ν:ℕ):ℝ)^10) (2^ν) ((ν:ℝ)^10) := by
  have hj : Fintype.card (Fin s) ≤ 2^ν := by simpa only [Fintype.card_fin] using hs
  have hi (i : Fin s × E) : 1/((T.input c hs).V i).lo ≤ ((2^ν:ℕ):ℝ)^10 := by
    have h := T.work.fit.initial i.2
    refine le_trans ?_ (h.trans (le_self_pow₀ T.work.fit.rank (by decide)))
    exact one_div_le_one_div_of_le (u i.2).pos
      (le_mul_of_one_le_right (u i.2).pos.le (Station.loc_one (slotMap c) i.1))
  exact Inputs.route_schedule (A := T.input c hs) T.work.time (T.work.stageRoutes T.layout c hs)
    hj T.Z.size rfl rfl T.span hi (T.work.stageEnds T.layout c hs).2.2
    (fun _ => T.positive.le) (fun _ => T.small)

theorem floor_old (e : Fin s × E) :
    (T.input c hs).κ * (((2^ν:ℕ):ℝ)^12)⁻¹ ≤ ((T.input c hs).grid.mother e).lo :=
  T.work.time.time.drift_floor _ (T.input c hs).hk T.work.time.mult
    (((T.old_grid c hs).grid.left (T.input c hs).grid e).top)

set_option maxRecDepth 5800 in
set_option maxHeartbeats 2200000 in
theorem base_row (i : Fin s → Row B) :
    (T.packet c hs H i).base.Taps ∧ (T.packet c hs H i).all.Pure := by
  let A := T.input c hs
  let C := box Y.base ν
  exact ⟨(Fan.trace (A.R i) (A.S i) A.β (Goldbach.Arithmetic.radius (A.R i) C C)
    H C A.V A.grid.mother (A.T i) (A.activeAt i)).1,
    Fan.pure (A.R i) (A.S i) A.β (Goldbach.Arithmetic.radius (A.R i) C C)
      H C A.V A.grid.mother (A.T i) (A.activeAt i)⟩

set_option maxRecDepth 5800 in
set_option maxHeartbeats 2200000 in
theorem older_row (i : Fin s → Row B) :
    (T.input c hs).κ * (T.packet c hs H i).all.fee ≤
      T.Z.sector.mass * blocks Y.base ν * ((2^ν:ℕ):ℝ)^117 := by
  let A := T.input c hs
  let r : ℕ := 2^ν
  have hr : 0 < (r:ℝ) := Nat.cast_pos.mpr T.work.time.time.pos
  have hj : Fintype.card (Fin s) ≤ r := by simpa only [Fintype.card_fin] using hs
  have he : (Fintype.card (Fin s × E):ℝ) ≤ (r:ℝ)^2 := by
    rw [Fintype.card_prod,Nat.cast_mul,pow_two]
    exact mul_le_mul (Nat.cast_le.mpr hj) T.work.time.cardE
      (Nat.cast_nonneg _) hr.le
  have hc := T.work.time.time.row_total
    ((T.work.stageRoutes T.layout c hs i).max_width T.work.time hj)
    T.work.time.width T.work.time.cheb
  have hu := Warm.round_packet (H := H) A.V A.grid.mother (A.T i) (A.activeAt i)
    (A.hbox i) A.hb A.hk (by positivity : 0 < ((r:ℝ)^12)⁻¹) (T.floor_old c hs) hc
  exact hu.trans (mul_le_mul_of_nonneg_left (T.work.time.time.row_cost T.work.time.mult he)
    (mul_nonneg A.I.mass_pos.le (Nat.cast_nonneg A.b)))

theorem older_fee :
    (T.input c hs).κ * (∑ i, (T.packet c hs H i).all.fee) ≤
      T.size s * ((2^ν:ℕ):ℝ)^117 := by
  rw [Finset.mul_sum]
  refine (sum_le_sum (s := univ) fun i _ => T.older_row c hs H i).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,size,volume]
  ring

end Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
end


noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField Module Finset WindowPrice Fan EqualEdge
open scoped Classical BigOperators

theorem weight_covered {r : ℕ} (hr : 120 ≤ r) {w : ℝ}
    (hw : 1 ≤ w*(r:ℝ)) :
    (r:ℝ)^117*r^40 ≤ stride r*w := by
  have hu : 1 ≤ (r:ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hu)
  rw [← pow_add,← pow_succ,mul_assoc]
  exact ((pow_le_pow_right₀ hu (by decide : 117+40+1 ≤ 504)).trans
    (stride_large hr)).trans (le_mul_of_one_le_right (stride_pos _).le hw)

theorem reset_fee {r : ℕ} {x y V w a b : ℝ}
    (hr : 120 ≤ r) (hv : 0 < V) (hp : 0 < w) (hw : 1 ≤ w*(r:ℝ))
    (ha₀ : 0 < a) (ha : stride r*a ≤ b) (hh : b*x ≤ V*r^117)
    (hy : y ≤ a*(x/w)) :
    y/V ≤ ((r:ℝ)^40)⁻¹ := by
  have h₀ : 0 < r := by omega
  have h₁ := weight_covered hr hw
  have h₂ := stride_pos r
  rw [← mul_div_assoc,le_div_iff₀ hp] at hy
  rw [div_le_iff₀ hv]
  rcases le_total 0 x with hx|hx
  · apply le_of_mul_le_mul_right _ (mul_pos h₂ hp)
    calc
      _ = stride r * (y*w) := by ring
      _ ≤ stride r * (a*x) := mul_le_mul_of_nonneg_left hy h₂.le
      _ ≤ b*x := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ha hx
      _ ≤ V*r^117 := hh
      _ = (((r:ℝ)^40)⁻¹*V)*(r^117*r^40) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by positivity)
  have hy₀ : y*w ≤ 0 := hy.trans (mul_nonpos_of_nonneg_of_nonpos ha₀.le hx)
  have hy' : y ≤ 0 := le_of_mul_le_mul_right (hy₀.trans_eq (zero_mul w).symm) hp
  exact hy'.trans (by positivity)

end Goldbach.Arithmetic.Terminal.Scale.BatchWidth
end
end FileGBWarmPrice

section FileGBOneMore
/-!
# 实际网格上的一次恒等延伸

新的母窗可以略宽于树给出的叶窗。用同一个正尺度覆盖全部新标签，
再用相邻位置的间隔保留旧标记。这个尺度与当前行和旧行的取值均无关。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField Module Finset WindowPrice Fan EqualEdge
open Real (exp log)
open scoped Classical BigOperators

theorem mother_high {I : Type} {V : I → Band} {h : ℝ}
    (G : Grid h V) (hh : 6*h ≤ 1/2) (i : I) :
    (G.mother i).hi ≤ 2*(V i).hi := by
  have hl : log ((G.mother i).hi/(V i).hi) ≤ 1/2 := by
    rw [Real.log_div (G.mother i).hi_pos.ne' (V i).hi_pos.ne']
    exact (G.ends i).2.2.trans (by linarith only [hh,G.pos])
  have he : exp (1/2) ≤ 2 := by
    have h₀ := Real.add_one_le_exp (-(1/2))
    rw [Real.exp_neg] at h₀
    have hp := mul_le_mul_of_nonneg_right h₀ (Real.exp_pos (1/2)).le
    rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at hp
    linarith only [hp]
  have hq := (Real.exp_le_exp.mpr hl).trans he
  rw [Real.exp_log (div_pos (G.mother i).hi_pos (V i).hi_pos)] at hq
  exact (div_le_iff₀ (V i).hi_pos).mp hq

theorem stride_six {r : ℕ} (hr : 120 ≤ r) : (r:ℝ)^600 ≤ stride r := by
  have ht : 600 ≤ r^2 :=
    (by decide : 600 ≤ (120:ℕ)^2).trans (Nat.pow_le_pow_left hr _)
  have hu := pow_le_pow_left₀ (Nat.cast_nonneg r : (0:ℝ) ≤ r) (stride_le r) 600
  rw [← pow_mul] at hu
  refine hu.trans (pow_le_pow_right₀ (by norm_num) ?_)
  rw [pow_succ' r 2]
  exact Nat.mul_le_mul_left _ ht

theorem right_small {η κ : ℝ} (g : Stretch η) (hk : 0 < κ) (d : ℕ) :
    Factors.right η κ d ≤ κ :=
  mul_le_of_le_one_left hk.le (pow_le_one₀ g.pos_hi.le
    (by have := g.pos_lo; linarith))

theorem high_cap {r κ x : ℝ} (hr : 2 ≤ r) (hk : 0 < κ) (hx : x ≤ κ*r) :
    r^300 * (2*x) ≤ κ*r^303 := by
  have hp : 0 ≤ r := by linarith
  have hu : 2 ≤ r^2 := hr.trans (le_self_pow₀ (by linarith only [hr]) (by decide))
  calc
    _ ≤ r^300*(2*(κ*r)) := by gcongr
    _ ≤ r^300*(r^2*(κ*r)) := by gcongr
    _ = _ := by ring

theorem change_room {r a b x : ℝ} (hr : 1 ≤ r) (ha : 0 < a)
    (hab : r^600*a ≤ b) (hx : b*(r^12)⁻¹ ≤ x) :
    a*r^303 ≤ x*(r^200)⁻¹ := by
  have hp := zero_lt_one.trans_le hr
  calc
    _ ≤ a*r^388 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by decide)) ha.le
    _ = (r^600*a)*(r^12)⁻¹*(r^200)⁻¹ := by field_simp
    _ ≤ b*(r^12)⁻¹*(r^200)⁻¹ := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right hx (by positivity)

set_option maxRecDepth 7800 in
theorem change_cover {r k a b l w V x : ℝ}
    (hr : 1 ≤ r) (hk : 0 < k) (ha : 0 < a) (hw : 0 < w)
    (hl : 0 < l) (hv : 0 < V) (hab : r^600*a ≤ b) (hf : b*x ≤ V*r^117)
    (he : k*l = a*r^303) (hp : (l*w)⁻¹ ≤ r) :
    k*(x/w) ≤ V := by
  have hr₀ := zero_lt_one.trans_le hr
  rcases le_total x 0 with hx|hx
  · exact (mul_nonpos_of_nonneg_of_nonpos hk.le (div_nonpos_of_nonpos_of_nonneg hx hw.le)).trans hv.le
  have h₀ : k*(x/w) = a*r^303*x*(l*w)⁻¹ := by rw [← he]; field_simp
  refine le_of_mul_le_mul_right ?_ (show 0 < r^117 from pow_pos hr₀ 117)
  rw [h₀]
  calc
    _ ≤ a*r^303*x*r*r^117 := by gcongr
    _ ≤ a*r^303*x*r*r^117*r^179 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr)
    _ = r^600*a*x := by ring
    _ ≤ b*x := mul_le_mul_of_nonneg_right hab hx
    _ ≤ V*r^117 := hf

end Goldbach.Arithmetic.Terminal.Scale.BatchWidth
end
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width
open TreePrice TreePrice.Depth TreePrice.Zoom Launch EqualEdge
open OAI.NumberTheory.Beal.Jets Goldbach.Cubic.Period.LatticeData
open Moving
open Real (exp log)
open scoped Classical BigOperators

variable {K B E U : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  [Fintype B] [Fintype E] [Fintype U] [LinearOrder Gal(K/ℚ)]
  {D a ν s l j : ℕ} [NeZero D]
  {ε ρ : ℝ} {L : Low K D} {v : FinPlace K}
  {Y : Grounds L v.resPrime.val ε} {M : Mixer B}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ} {R : B → U → E → ℕ}
  {P : LeafPeriod u R v.resPrime (frob v)}
  (T : Trial Y P q M a ν)

variable (c : Fin s → OptionAt B U a ν v.resPrime.val)
  (hs : s < 2^ν) (o : OptionAt B U a ν v.resPrime.val)


def turnScale :=
  (T.input (prepend o c) hs).κ * ((2^ν:ℕ):ℝ)^303 / log v.resPrime.val

def turnBand :=
  P.batch (Station.loc (slotMap (prepend o c))) (Station.loc_pos _)
    T.Z.stretch (T.input (prepend o c) hs).hk (a+1) 0

theorem turn_pos : 0 < T.turnScale c hs o := by
  have hk := (T.input (prepend o c) hs).hk
  have hp := Real.log_pos (Jets.prime_gt v.resPrime)
  unfold turnScale
  positivity

theorem turn_eq :
    T.turnScale c hs o * log v.resPrime.val =
      (T.input (prepend o c) hs).κ * ((2^ν:ℕ):ℝ)^303 :=
  div_mul_cancel₀ _ (Real.log_pos (Jets.prime_gt v.resPrime)).ne'

theorem turn_step :
    ((2^ν:ℕ):ℝ)^600 * (T.input (prepend o c) hs).κ ≤ (T.input c hs.le).κ := by
  refine (mul_le_mul_of_nonneg_right (stride_six T.work.fit.min)
    (T.input (prepend o c) hs).hk.le).trans ?_
  change stride (2^ν) * Station.carrier (slotMap (prepend o c)) T.layout.κ ≤
    Station.carrier (slotMap c) T.layout.κ
  rw [slot_prepend]
  exact Station.carrier_step _ _ hs T.layout.hk

theorem turn_old (i : Fin s × E) :
    T.turnScale c hs o * log v.resPrime.val ≤
      ((T.input c hs.le).grid.mother i).lo * (((2^ν:ℕ):ℝ)^200)⁻¹ := by
  rw [T.turn_eq]
  exact change_room T.work.fit.rank (T.input (prepend o c) hs).hk
    (T.turn_step c hs o) (T.floor_old c hs.le i)

set_option maxRecDepth 7800 in
theorem turn_fee (H : ℝ) (hV : 0 < T.size s) :
    T.turnScale c hs o *
      ((∑ i, (T.packet c hs.le H i).all.fee) / v.place.weight) ≤ T.size s :=
  change_cover T.work.fit.rank (T.turn_pos c hs o) (T.input (prepend o c) hs).hk
    v.place.weight_pos (Real.log_pos (Jets.prime_gt v.resPrime)) hV (T.turn_step c hs o)
    (T.older_fee c hs.le H) (T.turn_eq c hs o) T.work.weight

end Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
end
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width
open TreePrice TreePrice.Depth TreePrice.Zoom Launch EqualEdge
open OAI.NumberTheory.Beal.Jets Goldbach.Cubic.Period.LatticeData
open Moving
open Real (exp log)
open scoped Classical BigOperators

variable {K B E U : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  [Fintype B] [Fintype E] [Fintype U] [LinearOrder Gal(K/ℚ)]
  {D a ν s l j : ℕ} [NeZero D]
  {ε ρ : ℝ} {L : Low K D} {v : FinPlace K}
  {Y : Grounds L v.resPrime.val ε} {M : Mixer B}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ} {R : B → U → E → ℕ}
  {P : LeafPeriod u R v.resPrime (frob v)}
  (T : Trial Y P q M a ν)

variable (c : Fin s → OptionAt B U a ν v.resPrime.val)
  (hs : s < 2^ν) (o : OptionAt B U a ν v.resPrime.val)


theorem peak_at :
    P.peak (Station.loc (slotMap (prepend o c))) (slack Y.base ν)
      (T.input (prepend o c) hs).κ (a+1) 0 ≤
        (T.input (prepend o c) hs).κ * (2^ν:ℕ) := by
  rw [LeafPeriod.peak,Station.loc_zero,mul_one]
  exact mul_le_mul (right_small T.Z.stretch (T.input (prepend o c) hs).hk (a+1))
    T.work.fit.high P.positive.le (T.input (prepend o c) hs).hk.le

theorem turn_fits :
    ((2^ν:ℕ):ℝ)^300 * (T.turnBand c hs o).hi ≤
      T.turnScale c hs o * log v.resPrime.val := by
  let A := T.input (prepend o c) hs
  have hb : (T.turnBand c hs o).hi ≤ A.κ * (2^ν:ℕ) :=
    (P.batch_bound (Station.loc (slotMap (prepend o c))) (Station.loc_pos _) T.Z.stretch A.hk (a+1) 0).trans (T.peak_at c hs o)
  have hp := (T.turnBand c hs o).hi_pos
  rw [T.turn_eq]
  exact (mul_le_mul_of_nonneg_left (show (T.turnBand c hs o).hi ≤
    2*(T.turnBand c hs o).hi by linarith) (by positivity :
      0 ≤ ((2^ν:ℕ):ℝ)^300)).trans (high_cap (by linarith only [T.Z.large]) A.hk hb)

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 6300 in
theorem turn_new (e : E) :
    ((2^ν:ℕ):ℝ)^300 * ((T.input (prepend o c) hs).grid.mother (0,e)).hi ≤
      T.turnScale c hs o * log v.resPrime.val := by
  let A := T.input (prepend o c) hs
  have hi : (windows A.V A.g (a+1) A.hk (0,e)).hi ≤ A.κ * (2^ν:ℕ) :=
    (P.limits (Station.loc (slotMap (prepend o c))) (Station.loc_pos _) T.Z.stretch
      A.hk (a+1) 0 e (T.layout.strict e)).2.trans (T.peak_at c hs o)
  have hu := mother_high A.grid (T.old_grid (prepend o c) hs).grid.small (0,e)
  rw [T.turn_eq]
  exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ ((2^ν:ℕ):ℝ)^300)).trans
    (high_cap (by linarith only [T.Z.large]) A.hk hi)

variable (k : B) (i : Fin s → Row B) (t : Path (a+1))

def activeFront :=
  univ.filter fun z : Fin (s+1) × E => z.1 = 0 ∧
    0 < (T.input (prepend o c) hs).activeAt (prepend (.inl k) i) t z

theorem front_mem (z : Fin (s+1) × E) :
    z ∈ T.activeFront c hs o k i t ↔ z.1 = 0 ∧
      0 < (T.input (prepend o c) hs).activeAt (prepend (.inl k) i) t z := by
  rw [activeFront,mem_filter,and_iff_right (mem_univ _)]

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 6500 in
theorem covers :
    Decode.Coverage (T.activeFront c hs o k i t)
      (fun z => ((T.input (prepend o c) hs).V z).tag) (T.input (prepend o c) hs).grid.mother
      (fun z => P.turn z.2) v.resPrime.val (frob v) (T.turnBand c hs o) := by
  let A := T.input (prepend o c) hs
  intro σ r hr
  obtain ⟨e,ha,_,hg,hy⟩ := P.lifted (Station.loc (slotMap (prepend o c))) (Station.loc_pos _)
    T.Z.stretch A.hk (a+1) 0 k (o.pick (.inl k) t).2 σ r hr
  refine ⟨(0,e),(T.front_mem c hs o k i t _).mpr ⟨rfl,?_⟩,hg,A.grid.cover (0,e) hy⟩
  have ht : A.activeAt (prepend (.inl k) i) t (0,e) = R k (o.pick (.inl k) t).2 e :=
    T.layout.new_marks c hs o i (.inl k) t e
  exact ha.trans_eq ht.symm

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 6800 in
theorem changes :
    Launch.Changes (T.input c hs.le).V ((T.input c hs.le).activeAt i t)
      (T.input c hs.le).grid.mother (T.input (prepend o c) hs).V
      ((T.input (prepend o c) hs).activeAt (prepend (.inl k) i) t)
      (T.input (prepend o c) hs).grid.mother v (T.turnScale c hs o)
      (((2^ν:ℕ):ℝ)^300) (((2^ν:ℕ):ℝ)^200)⁻¹ := by
  refine ⟨T.turn_pos c hs o,T.work.unram,by positivity,by positivity,?_,
    fun z _ => T.turn_old c hs o z,?_⟩
  · rintro ⟨j,e⟩ hj
    refine ⟨(j.succ,e),?_,T.layout.old_tag c hs o j e,(T.layout.old_mother c hs o j e).symm.le⟩
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2.trans_eq
      (T.layout.old_marks c hs o i (.inl k) t j e).symm⟩
  refine ⟨T.activeFront c hs o k i t,fun z => P.turn z.2,T.turnBand c hs o,?_,
    P.period_scaled (Station.loc (slotMap (prepend o c))) (Station.loc_pos _) T.Z.stretch
      (T.input (prepend o c) hs).hk (a+1) 0,
    T.turn_fits c hs o,T.covers c hs o k i t,?_⟩
  · exact fun z hz => mem_filter.mpr ⟨mem_univ _,((T.front_mem c hs o k i t z).mp hz).2⟩
  rintro ⟨j,e⟩ hj
  have hj₀ : j = 0 := ((T.front_mem c hs o k i t _).mp hj).1
  subst j
  exact T.turn_new c hs o e

end Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
end
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width
open TreePrice TreePrice.Depth TreePrice.Zoom Launch EqualEdge
open OAI.NumberTheory.Beal.Jets Goldbach.Cubic.Period.LatticeData
open Moving
open Real (exp log)
open scoped Classical BigOperators

variable {K B E U : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  [Fintype B] [Fintype E] [Fintype U] [LinearOrder Gal(K/ℚ)]
  {D a ν s l j : ℕ} [NeZero D]
  {ε ρ : ℝ} {L : Low K D} {v : FinPlace K}
  {Y : Grounds L v.resPrime.val ε} {M : Mixer B}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ} {R : B → U → E → ℕ}
  {P : LeafPeriod u R v.resPrime (frob v)}
  (T : Trial Y P q M a ν)

variable (c : Fin s → OptionAt B U a ν v.resPrime.val)
  (hs : s < 2^ν) (o : OptionAt B U a ν v.resPrime.val)


def turnGain :=
  (2:ℝ)^(a+1) * Launch.gain K (blocks Y.base ν) v.resPrime.val T.Z.sector
    (((2^ν:ℕ):ℝ)^300)

def turnLoss (i : Fin s → Row B) :=
  TreePrice.losses T.Z.sector (blocks Y.base ν) (T.input c hs.le).grid.mother
    ((T.input c hs.le).activeAt i) (((2^ν:ℕ):ℝ)^200)⁻¹

def turnError (k : B) (i : Fin s → Row B) :=
  costError ((T.input (prepend o c) hs).R (prepend (.inl k) i))
    (box Y.base ν) (box Y.base ν) (slack Y.base ν) (((2^ν:ℕ):ℝ)^300) (a+1) (a+1)

def turnPacket (k : B) (i : Fin s → Row B) :=
  T.packet (prepend o c) hs (((2^ν:ℕ):ℝ)^300) (prepend (.inl k) i)

set_option maxHeartbeats 2700000 in
set_option maxRecDepth 7000 in
theorem turn_lift (k : B) (L' : ScaledModel v (T.turnScale c hs o)) [L'.WindowLaws]
    (i : Fin s → Row B) :
    Nonempty (Goldbach.Arithmetic.Lift L'
      (T.packet c hs.le (((2^ν:ℕ):ℝ)^300) i) (T.turnPacket c hs o k i)
      ((v.resPrime.val:𝓞 K)^(2^(a+1))) (((2^ν:ℕ):ℝ)^300)
      (((2^ν:ℕ):ℝ)^300 / 3^(a+1)) T.turnGain (T.turnError c hs o k i) (T.turnLoss c hs i)) := by
  let A := T.input c hs.le
  let B' := T.input (prepend o c) hs
  let C := box Y.base ν
  let j := prepend (.inl k) i
  have hr : B'.R j = Launch.grow (A.R i) A.β v.resPrime.val :=
    T.layout.new_row c hs o i k
  have hb : RangeBound (Launch.grow (A.R i) A.β v.resPrime.val) (A.S i) A.β C C := by
    rw [← hr]
    exact B'.hbox j
  have hu : (A.R i).width ≤ (Launch.grow (A.R i) A.β v.resPrime.val).width := by
    rw [Launch.gross _ _ _ A.hb]
    exact le_add_of_nonneg_right (Real.log_nonneg (Jets.prime_gt v.resPrime).le)
  have h₀ : 0 ≤ ((2^ν:ℕ):ℝ)^300 := by positivity
  have hv := TreePrice.lift_aux L' (A.hbox i) hb h₀
    (TreePrice.span_le hu (le_refl C) (a+1)) (A.T i) le_rfl (A.activeAt i)
      (B'.activeAt j) (T.changes c hs o k i)
  have hx : (T.input (prepend o c) hs).R (prepend (.inl k) i) =
      Launch.grow ((T.input c hs.le).R i) (T.input c hs.le).β v.resPrime.val := hr
  dsimp only [turnPacket,packet,prepared,turnError]
  rw [hx]
  exact hv

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1700000 in
theorem turn_loss_limit (i : Fin s → Row B) :
    T.turnLoss c hs i ≤ T.Z.sector.mass * blocks Y.base ν := by
  let A := T.input c hs.le
  let r : ℕ := 2^ν
  have hr := T.work.fit.rank
  have hj : (Fintype.card (Fin s):ℝ) ≤ (r:ℝ) := by
    rw [Fintype.card_fin]
    exact Nat.cast_le.mpr hs.le
  have hE : (Fintype.card (Fin s × E):ℝ) ≤ (r:ℝ)^3 := by
    rw [Fintype.card_prod,Nat.cast_mul]
    exact (mul_le_mul hj T.work.time.cardE (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans
      (by rw [← sq]; exact pow_le_pow_right₀ hr (by decide))
  refine TreePrice.Cooling.debit A.grid.mother (A.activeAt i) hr T.Z.depth hE
    (by positivity) le_rfl ?_
  intro _ e _
  have hx := (T.old_grid c hs.le).grid
  have h₀ := hx.lengths A.grid e
  have hl := T.span.maximum A.hv hr e
  have hh : 6*A.step ≤ 1/2 := hx.small
  rw [Grid.length]
  exact h₀.trans (le_trans (by nlinarith only [hl,hh,T.Z.large] :
    (actualBand A.V e).len + 5*A.step ≤ ((2^ν:ℕ):ℝ)^2)
    (pow_le_pow_right₀ hr (by decide)))

end Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
end
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width
open TreePrice TreePrice.Depth TreePrice.Zoom Launch EqualEdge
open OAI.NumberTheory.Beal.Jets Goldbach.Cubic.Period.LatticeData
open Moving
open Real (exp log)
open scoped Classical BigOperators

variable {K B E U : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  [Fintype B] [Fintype E] [Fintype U] [LinearOrder Gal(K/ℚ)]
  {D a ν s l j : ℕ} [NeZero D]
  {ε ρ : ℝ} {L : Low K D} {v : FinPlace K}
  {Y : Grounds L v.resPrime.val ε} {M : Mixer B}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ} {R : B → U → E → ℕ}
  {P : LeafPeriod u R v.resPrime (frob v)}
  (T : Trial Y P q M a ν)

variable (c : Fin s → OptionAt B U a ν v.resPrime.val)
  (hs : s < 2^ν) (o : OptionAt B U a ν v.resPrime.val)


set_option maxHeartbeats 2400000 in
set_option maxRecDepth 6500 in
theorem turn_error_limit (k : B) (i : Fin s → Row B) :
    2*T.turnError c hs o k i ≤ T.Z.sector.mass * blocks Y.base ν := by
  let A := T.input (prepend o c) hs
  let z := prepend (.inl k) i
  let r : ℕ := 2^ν
  have hj : Fintype.card (Fin (s+1)) ≤ r := by rw [Fintype.card_fin]; exact hs
  have hw := (T.work.stageRoutes T.layout (prepend o c) hs z).max_width T.work.time hj
  have hc := T.work.time.width.trans (le_self_pow₀ T.work.fit.rank (by decide : 101 ≠ 0))
  have hh : (r:ℝ)^300 ≤ blocks Y.base ν :=
    (pow_le_pow_right₀ T.work.fit.rank (by decide : 300 ≤ 810)).trans T.Z.size
  obtain ⟨hi,ht⟩ := Zoom.span_room (A.R z) T.Z.large T.Z.size T.Z.depth
    hw T.Z.nonneg hc T.Z.nonneg hc
  have hg := Zoom.gates (T.Z.large.trans T.Z.tall) (T.Z.depth.trans T.Z.tall)
    (T.work.time.deg.trans T.Z.tall) (by positivity) hh hi ht
  rw [turnError,Launch.box_price _ T.Z.tree T.Z.stretch.pos]
  have h₀ : 0 < (blocks Y.base ν:ℝ) := Nat.cast_pos.mpr T.Z.rows
  refine mul_le_of_le_one_right (mul_nonneg T.Z.sector.mass_pos.le h₀.le) ?_
  rw [mul_comm,← le_div_iff₀ (by positivity : 0 < (blocks Y.base ν:ℝ)^2)] at hg
  exact hg.trans ((div_le_one (by positivity)).mpr
    ((by norm_num : (1:ℝ)/2 ≤ 1).trans (one_le_pow₀ (T.work.fit.rank.trans T.Z.tall))))

theorem turn_limits (k : B) :
    (∑ i, T.turnLoss c hs i) + 2*∑ i, T.turnError c hs o k i ≤ 2*T.size s := by
  have hv : (∑ _ : Fin s → Row B, T.Z.sector.mass * blocks Y.base ν) = T.size s := by
    rw [sum_const,card_univ,nsmul_eq_mul,size,volume,mul_comm (Fintype.card _ : ℝ)]
  rw [Finset.mul_sum,two_mul (T.size s)]
  exact add_le_add ((sum_le_sum fun i _ => T.turn_loss_limit c hs i).trans_eq hv)
    ((sum_le_sum fun i _ => T.turn_error_limit c hs o k i).trans_eq hv)

theorem turn_gain_eq (k : B) :
    (∑ _ : Fin s → Row B, T.turnGain) =
      T.size s * (((2^ν:ℕ):ℝ)^300 * src u (multiple q ν) k) := by
  rw [sum_const,card_univ,nsmul_eq_mul,T.input_width,size,volume,turnGain,Launch.gain]
  ring

variable (Ω : PriceSystem K) (m : ℕ) [NeZero m] (h : ℝ)
  (d : (Fin s → Row B) → ℝ)

def turnBase (k : B) :=
  ∑ i, (Ω.C.cost (T.turnPacket c hs o k i).base -
    Ω.C.cost (T.packet c hs.le (((2^ν:ℕ):ℝ)^300) i).base)

def turnPay (k : B) :=
  Ω.C.cost (finish M (T.input c hs.le).c (T.turnPacket c hs o k) m h d)

def oldPay :=
  Ω.C.cost (finish M (T.input c hs.le).c (T.packet c hs.le (((2^ν:ℕ):ℝ)^300)) m h d)

set_option maxHeartbeats 3800000 in
set_option maxRecDepth 7800 in
theorem identity_row (k : B) (hv : 0 < T.size s) (hc : v.resPrime.val.Coprime m)
    (ht : 3^(a+1)*h ≤ ((2^ν:ℕ):ℝ)^300) (hd : ∀ i, d i ≤ h) :
    T.oldPay c hs Ω m h d + T.turnBase c hs o Ω k +
      T.size s * (((2^ν:ℕ):ℝ)^300 * src u (multiple q ν) k) ≤
      T.turnPay c hs o Ω m h d k + 3*T.size s := by
  let F := T.packet c hs.le (((2^ν:ℕ):ℝ)^300)
  let G := T.turnPacket c hs o k
  have hp := Restore.of_prime (K := K) m (2^(a+1)) hc
  have hx : h ≤ ((2^ν:ℕ):ℝ)^300 / 3^(a+1) := (le_div_iff₀' (by positivity)).mpr ht
  have hstep := Restore.cold_step M (T.input c hs.le).c F G m h d Ω (T.turn_pos c hs o)
    (T.base_row c hs.le _) (fun i =>
      T.base_row (prepend o c) hs (((2^ν:ℕ):ℝ)^300) (prepend (.inl k) i))
    (fun L' _ => T.turn_lift c hs o k L') hp.1 hp.2 hx hd
  have hl := T.turn_limits c hs o k
  have hf := T.turn_fee c hs o (((2^ν:ℕ):ℝ)^300) hv
  rw [T.turn_gain_eq (s := s) k] at hstep
  dsimp only [Restore.net,F,G] at hstep
  rw [oldPay,turnPay,turnBase,sum_sub_distrib]
  linarith only [hstep,hl,hf]

end Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
end
end FileGBOneMore

section FileGBFrontSpace
/-!
# 共同辅助素数所需的实际覆盖

保留全部 r³ 个绝对位置时，任一初始带的移动也在同一包围带内。
这个包围带容许任意正的共同缩放，所需的对数宽度最多为 r⁷。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open ProbeCalculus Cone NumberField WindowPrice Finset Board Mixer Fan Batch Width
open scoped Classical BigOperators
open Real (exp log)

variable {G B E U : Type} [Group G] {p : Nat.Primes} {g : G}
  {u : E → Period.Band G} {R : B → U → E → ℕ}
  {P : LeafPeriod u R p g} {r s : ℕ} {κ : ℝ}

namespace Station

def cap (r : ℕ) := stride r ^ (r^3)

theorem cap_one (r : ℕ) : 1 ≤ cap r := one_le_pow₀ (stride_one r)

theorem exp_cap (hr : 120 ≤ r) : (r:ℝ)^2 * cap r ≤ exp ((r:ℝ)^7) := by
  have h₁ : 1 ≤ r := by omega
  have h₂ : 3 ≤ r := by omega
  have he : r*2 + r^3*r^3 ≤ r^7 := by
    calc
      _ ≤ r^6*2 + r^6 := by
        rw [← pow_add,show 3+3=(6:ℕ) by decide]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (le_self_pow₀ h₁ (by decide))) _
      _ = r^6*3 := by ring
      _ ≤ r^6*r := Nat.mul_le_mul_left _ h₂
      _ = _ := (pow_succ _ _).symm
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg r) (stride_le r) 2)
    (zero_le_one.trans (cap_one r))).trans ?_
  rw [cap,stride,← pow_mul,← pow_mul,← pow_add]
  have ha : (2:ℝ) ≤ exp 1 := by linarith only [Real.add_one_le_exp 1]
  calc
    _ ≤ (2:ℝ)^(r^7) := pow_le_pow_right₀ (by norm_num) he
    _ ≤ (exp 1)^(r^7) := pow_le_pow_left₀ (by norm_num) ha _
    _ = exp ((r:ℝ)^7) := by rw [← Real.exp_nat_mul,mul_one,Nat.cast_pow]

def anchor (r s : ℕ) (κ : ℝ) := κ*stride r^((r-(s+1))*r^2)

def front (s : ℕ) (κ : ℝ) (j : Fin (r^2)) := anchor r s κ * position r j

theorem anchor_pos (r s : ℕ) (hk : 0 < κ) : 0 < anchor r s κ :=
  mul_pos hk (pow_pos (stride_pos r) _)

theorem front_pos (s : ℕ) (hk : 0 < κ) (j : Fin (r^2)) : 0 < front s κ j :=
  mul_pos (anchor_pos _ _ hk) (position_pos r j)

theorem carrier_front (c : Fin s → Fin (r^2)) (i : Fin (r^2)) :
    carrier (prepend i c) κ = front s κ i := by
  rw [carrier,base_head,front,anchor,position,pow_add,mul_assoc]

theorem carrier_ticket {a ν p : ℕ} (c : Fin s → Ticket B U a ν p) (t : Ticket B U a ν p) :
    carrier (slotMap (prepend t c)) κ = front s κ t.slot := by
  rw [slot_prepend,carrier_front]

end Station

namespace LeafPeriod

def hull (P : LeafPeriod u R p g) (r : ℕ) : Band :=
  ⟨P.zone.lo,P.top*Station.cap r,P.zone.pos,P.zone.lt.trans_le
    (P.bound.trans (le_mul_of_one_le_right P.positive.le (Station.cap_one _)))⟩

namespace Fits
variable (F : P.Fits r)
include F

theorem hull_small : (P.hull r).hi ≤ exp ((r:ℝ)^7) * (P.hull r).lo := by
  have hp := P.zone.pos
  have hv := Station.cap_one r
  have h₁ : 1 ≤ (r:ℝ)*P.zone.lo := (div_le_iff₀ hp).mp F.small
  change P.top * Station.cap r ≤ exp ((r:ℝ)^7) * P.zone.lo
  calc
    _ ≤ r * Station.cap r := mul_le_mul_of_nonneg_right F.high (zero_le_one.trans hv)
    _ ≤ (r * Station.cap r) * ((r:ℝ)*P.zone.lo) :=
      le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hv)) h₁
    _ = ((r:ℝ)^2 * Station.cap r) * P.zone.lo := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Station.exp_cap F.min) hp.le

theorem fits_hull (hk : 0 < κ) {w : ℝ} (hw : exp ((r:ℝ)^7) ≤ w) :
    ((P.hull r).scale κ hk).hi ≤ w * ((P.hull r).scale κ hk).lo := by
  rw [Band.hi_scale,Band.lo_scale,mul_left_comm w]
  exact mul_le_mul_of_nonneg_left (F.hull_small.trans
    (mul_le_mul_of_nonneg_right hw (P.hull r).pos.le)) hk.le

theorem covers_hull {m : ℕ} (hm : m ≤ r^3) (i : Fin m) (e : E) :
    Set.Ico ((u e).lo*position r i) ((u e).hi*position r i) ⊆ (P.hull r : Set ℝ) := by
  have he : position r i ≤ Station.cap r :=
    pow_le_pow_right₀ (stride_one r) (i.isLt.le.trans hm)
  intro x hx
  exact ⟨((P.side e).1.trans (le_mul_of_one_le_right (u e).pos.le (position_one r i))).trans hx.1,
    hx.2.trans_le (mul_le_mul (P.side e).2 he (position_pos r _).le P.positive.le)⟩

theorem contains (hs : s ≤ r) (c : Fin s → Fin (r^2)) (i : Fin s) (e : E) :
    Set.Ico ((u e).lo*Station.loc c i) ((u e).hi*Station.loc c i) ⊆ (P.hull r : Set ℝ) :=
  F.covers_hull (le_refl (r^3)) ⟨Station.gap c i,
    lt_of_le_of_lt (Nat.sub_le _ _) (Station.index_bound c hs i)⟩ e

end Fits
end LeafPeriod
end Goldbach.Arithmetic.Terminal.Scale.BatchWidth
end


noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Station
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open ProbeCalculus Cone Jets NumberField WindowPrice Finset Board Mixer Fan Batch Width
open scoped Classical BigOperators

variable {K B E U : Type} [Field K] [NumberField K] {p : Nat.Primes} {g : Gal(K/ℚ)}
  {R : B → U → E → ℕ} (u : E → Period.Band Gal(K/ℚ))
  {r : ℕ} (s : ℕ) {κ : ℝ} (hk : 0 < κ)

abbrev Spots (r : ℕ) (E : Type) := Fin (r^2) × E

def pane (i : Spots r E) : Band :=
  (actualBand u i.2).scale (Station.front s κ i.1) (front_pos s hk i.1)

def branchAt [IsGalois ℚ K] (v : FinPlace K) (i : Spots r E) :=
  Prism.branchEquiv (Prism.atPlace v) (u i.2).tag

variable {u} (hs : ∀ e, (u e).lo < (u e).hi)
  {P : LeafPeriod u R p g} (F : P.Fits r)

include hs in
theorem pane_lo (i : Spots r E) :
    (pane u s hk i).lo = anchor r s κ * ((u i.2).lo * position r i.1) := by
  rw [pane,Band.lo_scale,actualBand,dif_pos (hs i.2),Station.front]
  dsimp only
  ring

include hs in
theorem pane_hi (i : Spots r E) :
    (pane u s hk i).hi = anchor r s κ * ((u i.2).hi * position r i.1) := by
  rw [pane,Band.hi_scale,actualBand,dif_pos (hs i.2),Station.front]
  dsimp only
  ring

include hs F in
theorem pane_below (i : Spots r E) :
    pane u s hk i ≤ (P.hull r).scale (anchor r s κ) (anchor_pos _ _ hk) := by
  have h₁ : 1 ≤ r := by have := F.min; omega
  have h₂ : r^2 ≤ r^3 := pow_le_pow_right₀ h₁ (by decide)
  have hu : position r i.1 ≤ cap r := pow_le_pow_right₀ (stride_one r) (i.1.isLt.le.trans h₂)
  have hi := (anchor_pos r s hk).le
  rw [Band.le_iff,Band.lo_scale,Band.hi_scale,pane_lo s hk hs,pane_hi s hk hs]
  constructor
  · exact mul_le_mul_of_nonneg_left
      ((P.side i.2).1.trans (le_mul_of_one_le_right (u i.2).pos.le (position_one r i.1))) hi
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (P.side i.2).2 hu (position_pos r i.1).le P.positive.le) hi

include hs F in
theorem pane_apart [IsGalois ℚ K] (hd : DisjointTags u) (v : FinPlace K) (S : Finset (Spots r E)) :
    (S : Set (Spots r E)).Pairwise fun i j => branchAt u v i = branchAt u v j →
      Disjoint (pane u s hk i : Set ℝ) (pane u s hk j : Set ℝ) := by
  intro i _ j _ hn he
  have htag : (u i.2).tag = (u j.2).tag :=
    (Prism.branchEquiv (Prism.atPlace v)).injective he
  have hv := F.disjoint hd (r^2) i j hn htag
  have hp := (anchor_pos r s hk).le
  refine Set.disjoint_left.mpr fun y hy hz => ?_
  change (pane u s hk i).lo ≤ y ∧ y < (pane u s hk i).hi at hy
  change (pane u s hk j).lo ≤ y ∧ y < (pane u s hk j).hi at hz
  rw [pane_lo s hk hs,pane_hi s hk hs] at hy hz
  rcases hv with hij|hji
  · exact hy.2.not_ge ((mul_le_mul_of_nonneg_left hij hp).trans hz.1)
  exact hz.2.not_ge ((mul_le_mul_of_nonneg_left hji hp).trans hy.1)

variable [Fintype B] [Fintype E] (M : Mixer B) (q : B → E → ℕ)

def orderAt (i : B) (e : Spots r E) := M.column q i e.2

def used (r : ℕ) (i : B) : Finset (Spots r E) :=
  univ.filter fun e => 0 < orderAt M q i e

theorem mem_used (i : B) (e : Spots r E) :
    e ∈ used M q r i ↔ 0 < orderAt M q i e := by simp [used]

theorem order_le {d : ℕ} (hq : ∀ k e, q k e ≤ d) (i : B) (e : Spots r E) :
    orderAt M q i e ≤ d :=
  M.supply_le (fun j => hq j e.2) false (.inr (.inl i))

include hs in
theorem earned (r : ℕ) (i : B) :
    gain (used M q r i) (pane u s hk) (orderAt M q i) =
      (Fintype.card (Fin (r^2)):ℝ) * M.dst u q i := by
  have hw (e : Spots r E) :
      (if 0 < orderAt M q i e then (orderAt M q i e:ℝ) * (pane u s hk e).len else 0) =
        (M.column q i e.2:ℝ) * Real.log ((u e.2).hi / (u e.2).lo) := by
    rw [orderAt,pane,Band.len_scale,actualBand,dif_pos (hs e.2)]
    split
    · rfl
    rename_i hn
    rw [Nat.eq_zero_of_not_pos hn,Nat.cast_zero,zero_mul]
  rw [gain,used,sum_filter]
  simp only [hw]
  rw [Fintype.sum_prod_type]
  change (∑ _ : Fin (r^2), M.dst u q i) = _
  rw [sum_const,card_univ,nsmul_eq_mul]

end Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Station
end


/-!
# 原包标记在共同模型中的读取

物理带是原始带按本候选频率放大后的带。各候选共用的
局部模型另有自己的频率，取 jet 时只用该模型的零偏移。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Batch.Parallel
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField Filter WindowPrice Finset Board Mixer Sum
open Goldbach.Arithmetic.Small OAI.NumberTheory.Beal.Jets
open Goldbach.Cubic.Period.Family
open scoped Classical BigOperators

variable {K B J : Type} [Field K] [NumberField K]
  [Fintype B] [Fintype J] [DecidableEq J] {b : ℕ} {I : Sector}
  (M : Mixer B) (c : J → ℕ)
  (F : (B ⊕ B) × (J → Row B) → Pack K b I)
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {W : World L.series} {m : ℕ} [NeZero m] {H : ℝ}
  {g : Gal(K/ℚ)} {D : Band} {q : ℕ} {x : W.Val (fun _ => Domain F)}

theorem exact_band [L.WindowLaws] (k : B) (a : Site B J b)
    (hm : ∀ i, (F (inl k,i)).Gives g D q H)
    (hx : W.Sees ((prepaid F m H).read L) x) :
    Branches L W g (.full I) D q H (fun i w => line M c F (inl k,a) (x i w)) := by
  have hb (j : J → Row B) :
      Branches L W g (.full I) D q H (fun i w => raw F (inl k,j) (x i w) a.2) := by
    have hp := pick F L (g := fun r => (F r).all + Plain.prior (F r) m H) hx (inl k,j)
    rw [Test.read_add,World.sees_sup] at hp
    exact hm j L hp.1 a.2
  simp only [line,Mixer.tensor,zsmul_eq_mul]
  exact Branches.point_sum univ
    (x := fun j i w => ((∏ t, M.entry (c t) (a.1 t) (j t) : ℤ) : 𝓞 K) *
      raw F (inl k,j) (x i w) a.2) fun j => (hb j).linear _

variable {P : Prism v.resPrime K} {d : Budget v.resPrime}
  (T : Frame L.series P d) {U : Band} {H₀ t : ℝ} (C : Chart d κ U H₀)

set_option maxHeartbeats 700000 in
theorem band_jet [IsGalois ℚ K] [L.WindowLaws] (k : B) (a : Site B J b)
    (hm : ∀ i, (F (inl k,i)).Gives g D q H)
    (hx : W.Sees ((prepaid F m H).read L) x)
    (hr : Ready T) (hb : 2*q ≤ d.n) (ht : 0 ≤ t) (hh : t ≤ H)
    {j : ℕ} (hj : j ≤ q) :
    W.Has ((T.jet I (0,Prism.branchEquiv (Prism.atPlace v) g) j
      (C.rect D t)).pull T.lit).raw
        (fun i w => modO (v.resPrime.val^d.n) (line M c F (inl k,a) (x i w))) := by
  have hw : (C.rect D t).Wants (freq v κ 0) D t := by
    rw [freq_zero]
    exact C.wants ht
  have he : (C.rect D t).Wants (freq v κ 0) D H := ⟨hw.1.mono hh,hw.2⟩
  have hp := exact_band M c F k a hm hx
  have hh' := (hp.supplies hr (Nat.zero_le _) hb he).mono
    (T.jet_order I (s := (0,_)) (Nat.zero_le _) hj hb (C.rect D t))
  exact Mixer.finite_lit (hx.assigns.typed (.of_forall fun _ => typed_line M c F (inl k,a)))
    (hx.assigns.zero.map (fun _ => line M c F (inl k,a))) hh'

end Goldbach.Arithmetic.Terminal.Batch.Parallel
end
end FileGBFrontSpace
