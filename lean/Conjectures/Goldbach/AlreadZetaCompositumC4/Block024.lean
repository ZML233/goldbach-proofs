import Conjectures.Goldbach.AlreadZetaCompositumC4.Block023
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block013
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

section FileGBPack
/-!
# 由有限字母表和可传递试验构造输出

同一包可带多个不同尺度的试验。每次合并只添一个有限盒和一组整差分。
-/

noncomputable section
namespace Goldbach.Arithmetic
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Jets Profile
open Goldbach.Cubic.Period.Family
open scoped Classical Matrix BigOperators

structure Pack (K : Type) [Field K] [NumberField K] (b : ℕ) (J : Sector) where
  X : Type
  [fin : Finite X]
  [ne : Nonempty X]
  env : Env X
  out : X → Fin b → 𝓞 K
  typed : env.Typed J out
  base : Test K env
  mark : Test K env

instance {K : Type} [Field K] [NumberField K] {b : ℕ} {J : Sector} (P : Pack K b J) :
    Finite P.X := P.fin
instance {K : Type} [Field K] [NumberField K] {b : ℕ} {J : Sector} (P : Pack K b J) :
    Nonempty P.X := P.ne

namespace Pack
variable {K : Type} [Field K] [NumberField K] {b : ℕ} {J : Sector} (P : Pack K b J)
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {g : Gal(K/ℚ)} {D : Band} {t u H : ℝ} {m n : ℕ}
variable {E : Type} [Fintype E]

def all := P.base+P.mark

def Gives (g : Gal(K/ℚ)) (D : Band) (n : ℕ) (t : ℝ) : Prop :=
  ∀ {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) [L.WindowLaws]
    {W : World L.series} {x : W.Val (fun _ => P.X)}, W.Sees (P.all.read L) x →
      ∀ i, Branches L W g (.full J) D n t (fun j w => P.out (x j w) i)

theorem zero (g : Gal(K/ℚ)) (D : Band) (t : ℝ) : P.Gives g D 0 t := by
  intro v κ L _ W x h i
  exact .basal (World.hasTapMod_of_nonpos
    (h.assigns.typed (.of_forall fun _ => P.typed.post (fun y => y i)))
    (h.assigns.zero.map fun _ z => P.out z i) le_rfl)

theorem row [L.WindowLaws] (hg : P.Gives g D n t)
    {x : W.Val (fun _ => P.X)} (hx : W.Sees (P.all.read L) x) (M : Matrix (Fin b) (Fin b) (𝓞 K))
    (i : Fin b) : Branches L W g (.full J) D n t (fun j w => (M *ᵥ P.out (x j w)) i) :=
  Branches.row M (hg L hx) i

def Marks (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ)) (q : E → ℕ)
    (D : Band → Band) (t : ℝ) : Prop :=
  ∀ (g : Gal(K/ℚ)) (I : Band), cell s I → P.Gives g (D I) (counts s q g I.lo) t

theorem actual [L.WindowLaws] (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ)) (q : E → ℕ)
    (hk : 0 < κ) (hm : P.Marks s q (fun I => I.scale κ hk) t)
    {x : W.Val (fun _ => P.X)} (hx : W.Sees (P.all.read L) x) (i : Fin b) :
    markedOn s q L W (.full J) hk t (fun j w => P.out (x j w) i) :=
  fun g I h => hm g I h L hx i

section Raw
variable (J : Sector) (R : Leaf K b)
variable (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ)) (a : E → ℕ) (V : E → Band)

def window (e : E) (i : Fin b) : Win K (Env.atom J R.α) :=
  Win.marker J (fun x => (s e).tag • R.sig x i) Env.typed_atom

abbrev raw (H : ℝ) : Pack K b J where
  X := R.α
  env := Env.atom J R.α
  out := R.sig
  typed := Env.typed_atom
  base := 0
  mark := ∑ e ∈ univ.filter (fun j => 0 < a j), ∑ i, Test.win (window J R s e i) (V e) H

theorem raw_pure : (raw J R s a V H).all.Pure := by
  change Test.Pure ((0:Test K (Env.atom J R.α)) + ∑ e ∈ univ.filter (fun j => 0 < a j),
    ∑ i, Test.win (window J R s e i) (V e) H)
  rw [zero_add,Test.Pure,Test.all_sum]
  intro e he
  rw [Test.all_sum]
  intro i hi
  rw [Test.all_win]
  exact ⟨rfl,rfl⟩

theorem raw_one (e : E) (ha : 0 < a e) (hD : D ≤ V e) (ht : t ≤ H) :
    (raw J R s a V H).Gives (s e).tag D 1 t := by
  intro v κ L hl W x hx i
  change W.Sees (Test.read L ((0:Test K (Env.atom J R.α)) +
    ∑ e ∈ univ.filter (fun j => 0 < a j), ∑ i, Test.win (window J R s e i) (V e) H)) x at hx
  rw [zero_add,Test.read_sum] at hx
  have h := (World.sees_finset_sup.mp hx).2 e (mem_filter.mpr ⟨mem_univ _,ha⟩)
  rw [Test.read_sum] at h
  have hi := (World.sees_finset_sup.mp h).2 i (mem_univ _)
  rw [Test.read_win,Win.slope_one (w := window J R s e i) rfl] at hi
  have hr := hi.mono ((window J R s e i).read_mono_band L (h := t) (s := 0) hD
    (fun _ _ => by simpa using ht))
  have hw := (Win.sees_read (w := window J R s e i) (L := L) (W := W)
    (D := D) (h := t) (s := 0) (x := x)).mp hr
  rw [Band.lid_zero] at hw
  exact Branches.leaf hw.2

theorem raw_marks (hs : Goldbach.Cubic.Period.Arch.DisjointTags s) (ha : ∀ e, a e ≤ 1)
    (F : Band → Band) (hv : ∀ e I, cell s I → I.lo ∈ Set.Ico (s e).lo (s e).hi → F I ≤ V e)
    (ht : t ≤ H) : (raw J R s a V H).Marks s a F t := by
  intro g I hc
  rcases Mixer.pick_cell s hs g I.lo with h|⟨i,h⟩
  · rw [h]
    intro v κ L hl W x hx k
    exact zero _ _ _ _ L hx k
  rw [h]
  rcases Nat.eq_zero_or_pos (a i) with hz|hp
  · rw [hz]
    intro v κ L hl W x hx k
    exact zero _ _ _ _ L hx k
  have hm : (s i).tag = g ∧ I.lo ∈ Set.Ico (s i).lo (s i).hi := by
    let d : E → ℕ := Pi.single i 1
    have he := h d
    rw [counts,Finset.sum_eq_single_of_mem i (mem_univ _)] at he
    · split_ifs at he with h₁ h₂
      · exact ⟨h₁,h₂⟩
      · simp [d] at he
      · simp [d] at he
    · intro j _ hj
      simp [d,hj]
  rw [le_antisymm (ha i) hp,← hm.1]
  intro v κ L hl W x hx k
  exact raw_one J R s a V i hp (hv i I hc hm.2) ht L hx k

end Raw
end Pack
end Goldbach.Arithmetic
end

noncomputable section
namespace Goldbach.Arithmetic.Pack
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Jets Profile
open Goldbach.Cubic.Period.Family SectorTap Shadow
open scoped Classical Matrix BigOperators

variable {K : Type} [Field K] [NumberField K] {b : ℕ} {a : Angle}
variable (P : Pack K b a.left) (Q : Pack K b a.right)
variable (S : Stage K b) {V : Type} [Finite V] (B : Module.Basis V ℤ (𝓞 K))
variable (r : Fin b → ℝ) (H ℓ : ℝ)

def value (z : P.X × Q.X) := S.gate (P.out z.1) (Q.out z.2)

theorem value_typed : (P.env.prod Q.env).Typed a.cut.I (value P Q S) := by
  intro z z' h
  unfold value
  rw [P.typed.mono a.left_le h.1,Q.typed.mono a.right_le h.2]

abbrev pairEnv := points (P.env.prod Q.env) V a.cut r ℓ

omit [Finite V] in
theorem left : (pairEnv (V := V) P Q r ℓ).Local P.env (fun z => z.1.1) :=
  Env.local_fst.comp Env.local_fst

omit [Finite V] in
theorem right : (pairEnv (V := V) P Q r ℓ).Local Q.env (fun z => z.1.2) :=
  Env.local_snd.comp Env.local_fst

abbrev combine : Pack K b a.mid where
  X := (P.X × Q.X) × Room V r ℓ
  env := pairEnv (V := V) P Q r ℓ
  out := fun z => z.2.val B
  typed := output B r
  base := P.base.pull (left P Q r ℓ) + Q.base.pull (right P Q r ℓ) +
    tests B r H ℓ (value_typed P Q S)
  mark := P.mark.pull (left P Q r ℓ) + Q.mark.pull (right P Q r ℓ)

theorem all_combine :
    (combine P Q S B r H ℓ).all =
      P.all.pull (left P Q r ℓ) + Q.all.pull (right P Q r ℓ) +
        tests B r H ℓ (value_typed P Q S) := by
  simp only [all,combine,map_add]
  ac_rfl

omit [NumberField K] in
theorem pure_pull {X Y : Type} {A : Env X} {E : Env Y} {f : Y → X}
    (hf : E.Local A f) {s : Test K A} (h : s.Pure) : (s.pull hf).Pure := by
  have h₁ (p : Win K E → Prop) :
      (s.pull hf).All p ↔ s.All (fun w => p (w.pull hf)) := by
    induction s using Test.induct2 <;> simp_all
  exact (h₁ (fun w => w.d = 1 ∧ w.tau = 0)).mpr h

theorem pure (h : P.all.Pure) (k : Q.all.Pure) : (combine P Q S B r H ℓ).all.Pure := by
  rw [all_combine,Test.Pure,Test.all_add,Test.all_add]
  exact ⟨⟨pure_pull _ h,pure_pull _ k⟩,by simp [tests]⟩

variable {g : Gal(K/ℚ)} {D : Band} {m n : ℕ} {t u : ℝ}

set_option maxHeartbeats 600000 in
theorem together (ht : 3*t ≤ u) (hh : t ≤ H)
    (hp : P.Gives g (a.leaf D) m u) (hq : Q.Gives g (a.leaf D) n u) :
    (combine P Q S B r H ℓ).Gives g D (m+n) t := by
  intro v κ L hl W x hx i
  rw [all_combine,Test.read_add,Test.read_add,Test.read_pull,Test.read_pull,
    read_tests,World.sees_sup,World.sees_sup,
    World.sees_comap (.of_forall fun _ => left (V := V) P Q r ℓ),
    World.sees_comap (.of_forall fun _ => right (V := V) P Q r ℓ)] at hx
  obtain ⟨⟨⟨_,h₁⟩,⟨_,h₂⟩⟩,hs⟩ := hx
  obtain ⟨ha,hv⟩ := (sees L.series B r (value_typed P Q S)).mp hs
  exact Branches.joined (a := a) (D := D) (z := fun k j w => (x j w).2.val B k) S ht
    (hp L h₁) (hq L h₂) (fun k => ha.typed <| .of_forall fun _ =>
      (output (A := P.env.prod Q.env) (c := a.cut) (ℓ := ℓ) B r).post (fun y => y k))
    (fun k => (hv k).mono hh) i

variable {E : Type} [Fintype E]
variable (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ)) (p q : E → ℕ)
variable (F : Band → Band)

theorem counts_add (g : Gal(K/ℚ)) (x : ℝ) :
    counts s (p+q) g x = counts s p g x + counts s q g x := by
  unfold counts
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ => by split_ifs <;> simp

theorem propagate (ht : 3*t ≤ u) (hh : t ≤ H)
    (hp : P.Marks s p (a.leaf ∘ F) u) (hq : Q.Marks s q (a.leaf ∘ F) u) :
    (combine P Q S B r H ℓ).Marks s (p+q) F t := by
  intro g I h
  rw [counts_add]
  exact together P Q S B r H ℓ ht hh (hp g I h) (hq g I h)

end Goldbach.Arithmetic.Pack
end

noncomputable section
namespace Goldbach.Arithmetic.Fan
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Jets Profile
open Goldbach.Cubic.Period.Family
open scoped Classical

abbrev Path (n : ℕ) := Fin n → Bool

variable {K : Type} [Field K] [NumberField K] {b n : ℕ} {J : Sector}
variable {η κ : ℝ} {E : Type} [Fintype E]

theorem cardinal (n : ℕ) : Fintype.card (Path n) = 2^n := by
  simp [Path]

def addBit (a : Bool) (p : Path n) : Path (n+1) :=
  Fin.cons (α := fun _ => Bool) a p

theorem split_paths {M : Type} [AddCommMonoid M] (f : Path (n+1) → M) :
    ∑ i, f i = (∑ j, f (addBit false j)) + (∑ j, f (addBit true j)) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)) f,
    Fintype.sum_prod_type,Fintype.sum_bool,add_comm]
  rfl

structure Stretch (η : ℝ) : Prop where
  pos : 0 < η
  lt : η < 1

namespace Stretch

variable (h : Stretch η)
include h

theorem pos_lo : 0 < (1-η)/2 := by linarith [h.lt]
theorem pos_hi : 0 < (1+η)/2 := by linarith [h.pos]

def wide (n : ℕ) (D : Band) : Band where
  lo := ((1-η)/2)^n*D.lo
  hi := ((1+η)/2)^n*D.hi
  pos := mul_pos (pow_pos h.pos_lo _) D.pos
  lt := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
    (pow_le_pow_left₀ h.pos_lo.le (show (1-η)/2 ≤ (1+η)/2 by linarith [h.pos]) n)
    D.lt D.pos.le (pow_pos h.pos_hi _)

theorem zero (D : Band) : h.wide 0 D = D := by
  apply Band.ext <;> simp [wide]

theorem succ (a : Angle) (ha : a.η = η) (D : Band) :
    h.wide n (a.leaf D) = h.wide (n+1) D := by
  apply Band.ext <;> simp only [wide,Angle.leaf_lo,Angle.leaf_hi,ha,pow_succ,mul_assoc]

theorem monotone (n : ℕ) : Monotone (h.wide n) := by
  intro D D' hd
  exact Band.le_iff.mpr ⟨mul_le_mul_of_nonneg_left (Band.le_iff.mp hd).1
    (pow_pos h.pos_lo _).le,mul_le_mul_of_nonneg_left (Band.le_iff.mp hd).2
      (pow_pos h.pos_hi _).le⟩

theorem length (n : ℕ) (D : Band) :
    (h.wide n D).len = D.len + n*Real.log ((1+η)/(1-η)) := by
  have hp : 0 < 1-η := sub_pos.mpr h.lt
  have hq : 0 < 1+η := by linarith [h.pos]
  rw [Band.len,Band.len]
  simp only [wide,mul_div_mul_comm,← div_pow,div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0),
    Real.log_mul (pow_pos (div_pos hq hp) _).ne' (div_pos D.hi_pos D.pos).ne',Real.log_pow]
  ring

end Stretch

variable (R : Leaf K b) (S : ℕ → Stage K b) {V : Type} [Finite V]
variable (B : Module.Basis V ℤ (𝓞 K)) (r : ℕ → Fin b → ℝ) (H ℓ : ℝ)
variable (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ))
variable (Z : E → Band)

def assemble : ∀ {n J}, Tree η n J → (Path n → E → ℕ) → Pack K b J
  | 0, J, .leaf _, a => Pack.raw J R s (a default) Z H
  | n+1, _, .join _ _ u v, a =>
    Pack.combine
      (assemble u (a ∘ addBit false)) (assemble v (a ∘ addBit true)) (S n) B (r n) H ℓ

theorem pure (T : Tree η n J) (a : Path n → E → ℕ) :
    (assemble R S B r H ℓ s Z T a).all.Pure := by
  induction T with
  | leaf => rw [assemble]; exact Pack.raw_pure _ _ _ _ _
  | join g he u v ih ik => rw [assemble]; exact Pack.pure _ _ _ _ _ _ _ (ih _) (ik _)

theorem raises (hs : Goldbach.Cubic.Period.Arch.DisjointTags s) (h : Stretch η)
    (T : Tree η n J) (a : Path n → E → ℕ) (ha : ∀ i e, a i e ≤ 1) (F : Band → Band)
    (hz : ∀ e I, cell s I → I.lo ∈ Set.Ico (s e).lo (s e).hi → h.wide n (F I) ≤ Z e)
    (t : ℝ) (ht : 0 ≤ t) (hh : 3^n*t ≤ H) :
    (assemble R S B r H ℓ s Z T a).Marks s (∑ i, a i) F t := by
  induction T generalizing F t with
  | @leaf J _ =>
    rw [assemble,Finset.sum_eq_single_of_mem (default : Path 0) (mem_univ _)
      (fun i _ hi => (hi (Subsingleton.elim ..)).elim)]
    simp only [pow_zero,one_mul] at hh
    simp only [Stretch.zero] at hz
    exact Pack.raw_marks J R s (a default) Z hs (ha default) F hz hh
  | @join n g he u v ih ik =>
    have ht' : 0 ≤ 3*t := by positivity
    have h₁ : 3^n*(3*t) ≤ H := by rwa [← mul_assoc,← pow_succ]
    have h₂ : t ≤ H :=
      le_trans (le_mul_of_one_le_left ht (one_le_pow₀ (by norm_num))) hh
    have hz' : ∀ e I, cell s I → I.lo ∈ Set.Ico (s e).lo (s e).hi →
        h.wide n ((g.leaf ∘ F) I) ≤ Z e := by
      intro e I hc hm
      rw [Function.comp_apply,h.succ g he]
      exact hz e I hc hm
    rw [assemble,split_paths]
    exact Pack.propagate _ _ (S n) B (r n) H ℓ s _ _ F le_rfl h₂
      (ih (a ∘ addBit false) (fun i => ha _) _ hz' _ ht' h₁)
      (ik (a ∘ addBit true) (fun i => ha _) _ hz' _ ht' h₁)

def actualBand (e : E) : Band :=
  if he : (s e).lo < (s e).hi then ⟨(s e).lo,(s e).hi,(s e).pos,he⟩ else default

def live (a : E → ℕ) (e : E) := if (s e).lo < (s e).hi then a e else 0

theorem live_counts (a : E → ℕ) (g : Gal(K/ℚ)) (x : ℝ) :
    counts s (live s a) g x = counts s a g x := by
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold live
  by_cases h : (s e).lo < (s e).hi
  · simp [h]
  have hn : x ∉ Set.Ico (s e).lo (s e).hi := fun he => h (he.1.trans_lt he.2)
  simp [hn]

omit [Fintype E] in
theorem inside {e : E} {I : Band} (hc : cell s I)
    (hx : I.lo ∈ Set.Ico (s e).lo (s e).hi) : I ≤ actualBand s e := by
  rw [actualBand,dite_eq_left (hx.1.trans_lt hx.2)]
  exact fun y hy => (hc e y hy).mpr hx

def windows (h : Stretch η) (n : ℕ) (hk : 0 < κ) (e : E) :=
  h.wide n ((actualBand s e).scale κ hk)

theorem package (hs : Goldbach.Cubic.Period.Arch.DisjointTags s) (h : Stretch η)
    (T : Tree η n J) (a : Path n → E → ℕ) (ha : ∀ i e, a i e ≤ 1) (hk : 0 < κ)
    (t : ℝ) (ht : 0 ≤ t) (hh : 3^n*t ≤ H) :
    (assemble R S B r H ℓ s (windows s h n hk) T (live s ∘ a)).Marks s
      (∑ i, a i) (fun I => I.scale κ hk) t := by
  have ha' : ∀ i e, (live s ∘ a) i e ≤ 1 := by
    intro i e
    simp only [Function.comp_apply,live]
    split <;> simp [ha]
  have hr := raises R S B r H ℓ s (windows s h n hk) hs h T (live s ∘ a)
    ha' (fun I => I.scale κ hk) (by
      intro e I hc hx
      apply h.monotone
      have hu := Band.le_iff.mp (inside s hc hx)
      exact Band.le_iff.mpr ⟨mul_le_mul_of_nonneg_left hu.1 hk.le,
        mul_le_mul_of_nonneg_left hu.2 hk.le⟩) t ht hh
  intro g I hc
  have he : (∑ i, (live s ∘ a) i) = live s (∑ i, a i) := by
    funext e
    simp only [Finset.sum_apply,Function.comp_apply,live]
    split <;> simp
  intro v κ' L hl W z hx j
  have hv := hr g I hc L hx j
  rw [he,live_counts] at hv
  exact hv

end Goldbach.Arithmetic.Fan
end

noncomputable section
namespace Goldbach.Arithmetic.Shadow
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Jets Profile
open Real (exp log)
open scoped Classical Matrix BigOperators

variable {ι : Type} {u : Ultrafilter ι} (L : Series u) [Fact (¬ CountableInterFilter u.toFilter)]
variable {K : Type} [Field K] [NumberField K] {b : ℕ} {a : Angle}
variable (P : Pack K b a.left) (Q : Pack K b a.right)
variable (S : Stage K b) {V : Type} [Finite V] (B : Module.Basis V ℤ (𝓞 K))
variable (r : Fin b → ℝ) (H ℓ : ℝ)
variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
variable {A : Env X} {A' : Env Y}

def fixed (J : Sector) (V : Type) (r : Fin b → ℝ) (H ℓ : ℝ) : ℝ :=
  J.mass * H * log (Nat.card (Room V r ℓ))

def branch (R : Read L (fun _ => P.env)) (T : Read L (fun _ => Q.env)) :
    Read L (fun _ => Pack.pairEnv (V := V) P Q r ℓ) :=
  (R.left (fun _ => Q.env) ⊔ T.right (fun _ => P.env)).left
      (fun _ => Env.atom a.mid (Room V r ℓ)) ⊔
    readings L B r (P.env.prod Q.env) a.cut H ℓ (Pack.value P Q S)

theorem lower (hH : 0 ≤ H) (R : Read L (fun _ => P.env)) (T : Read L (fun _ => Q.env)) :
    R.cost + T.cost + Asymptotic.const u (fixed a.mid V r H ℓ) ≤
      (branch L P Q S B r H ℓ R T).cost := by
  rw [← Read.cost_prod,fixed,← Read.cost_tap_id_atom_up (L := L) hH]
  have h := recover L B r (H := H) (ℓ := ℓ) (Pack.value_typed P Q S)
  refine Read.cost_decouple' le_sup_left (Read.tap (up H) (fun _ => id)) ?_
  exact le_trans h (sup_le_sup le_sup_right le_rfl)

theorem upper {D U : ℝ} (hD : a.all.hi-a.all.lo ≤ D)
    (hH : 0 ≤ H) (hU : 0 ≤ U) (hℓ : 0 ≤ ℓ) (hr : ∀ j, 0 ≤ r j) (hub : ∀ j, r j ≤ U)
    (hx : ∀ x j i, |(B.equivFun (Pack.value P Q S x j) i : ℝ)| ≤ exp (r j))
    (R : Read L (fun _ => P.env)) (T : Read L (fun _ => Q.env)) :
    (branch L P Q S B r H ℓ R T).cost ≤ R.cost + T.cost +
      Asymptotic.const u (fixed a.mid V r H ℓ + excess a.cut (Nat.card (Fin b × V)) H D U ℓ) := by
  have he := cost_upper L B r hD hH hU hℓ (Pack.value_typed P Q S) hr hub hx
  have h := (he.sup_left ((R.left (fun _ => Q.env) ⊔ T.right (fun _ => P.env)).left
    (fun _ => Env.atom a.mid (Room V r ℓ)))).cost
  have h' : ((R.left (fun _ => Q.env) ⊔ T.right (fun _ => P.env)).left
      (fun _ => Env.atom a.mid (Room V r ℓ)) ⊔ (⊥ : Read L
        (fun _ => (P.env.prod Q.env).prod (Env.atom a.mid (Room V r ℓ))))).cost =
      R.cost + T.cost := by rw [sup_bot_eq,Read.cost_left,Read.cost_prod]
  exact h.trans (add_le_add h'.le le_rfl)

omit [Fact (¬ CountableInterFilter u.toFilter)] in
theorem pull_pair {Z : Type} [Finite Z] [Nonempty Z] {C : Env Z}
    (R : Read L (fun _ => A)) (T : Read L (fun _ => A')) :
    (R.left (fun _ => A') ⊔ T.right (fun _ => A)).left (fun _ => C) =
      R.comap (fun _ z => z.1.1) ⊔ T.comap (fun _ z => z.1.2) := by
  simp only [Read.left,Read.right,Read.comap_sup (.of_forall fun _ => Env.local_fst),
    Read.comap_comap (.of_forall fun _ => Env.local_fst) (.of_forall fun _ => Env.local_fst),
    Read.comap_comap (.of_forall fun _ => Env.local_snd) (.of_forall fun _ => Env.local_fst)]

variable {v : FinPlace K} {κ : ℝ} (M : ScaledModel v κ)

theorem base_read :
    (Pack.combine P Q S B r H ℓ).base.read M = branch M.series P Q S B r H ℓ
      (P.base.read M) (Q.base.read M) := by
  change Test.read M (P.base.pull (Pack.left P Q r ℓ) + Q.base.pull (Pack.right P Q r ℓ) +
    tests B r H ℓ (Pack.value_typed P Q S)) = _
  rw [Test.read_add,Test.read_add,Test.read_pull,Test.read_pull,read_tests,branch,pull_pair]
  rfl

theorem all_read :
    (Pack.combine P Q S B r H ℓ).all.read M = branch M.series P Q S B r H ℓ
      (P.all.read M) (Q.all.read M) := by
  rw [Pack.all_combine,Test.read_add,Test.read_add,Test.read_pull,Test.read_pull,read_tests,
    branch,pull_pair]
  rfl

end Goldbach.Arithmetic.Shadow
end

/-!
# 叶宽的精确收费

The conditional expectation and logarithm estimates use
OpenAI/math d8a83e95f2784780115951f4e26343f0de305676,
OAI/NumberTheory/Beal/Packet/Laws and WindowPrice/Reduce.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
namespace Goldbach.Arithmetic.Pack
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Jets Profile
open scoped Classical Matrix BigOperators

variable {K : Type} [Field K] [NumberField K] {b : ℕ} {J : Sector}
variable {X Y Zsrc : Type} [Finite X] [Finite Y] [Finite Zsrc] [Nonempty X] [Nonempty Y]
variable {A : Env X} {Denv : Env Y} {U : Env Zsrc}

theorem rms_first (w : Win K A) :
    (w.pull (Env.local_fst (B := Denv))).rms = w.rms := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  have hu : @univ (X × Y) (Fintype.ofFinite _) = (univ : Finset X) ×ˢ (univ : Finset Y) :=
    by ext; simp
  simp only [Win.rms,Win.pull,hu,Finset.expect_product,Function.comp_apply,Fintype.expect_const]
  rfl

theorem rms_second (w : Win K Denv) :
    (w.pull (Env.local_snd (A := A))).rms = w.rms := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  have hu : @univ (X × Y) (Fintype.ofFinite _) = (univ : Finset X) ×ˢ (univ : Finset Y) :=
    by ext; simp
  simp only [Win.rms,Win.pull,hu,Finset.expect_product,Function.comp_apply,Fintype.expect_const]
  rfl

theorem fee_first (t : Test K A) : (t.pull (Env.local_fst (B := Denv))).fee = t.fee := by
  induction t using Test.induct2 <;> simp_all [rms_first] <;> exact Or.inl (Or.inl rfl)

theorem fee_second (t : Test K Denv) : (t.pull (Env.local_snd (A := A))).fee = t.fee := by
  induction t using Test.induct2 <;> simp_all [rms_second] <;> exact Or.inl (Or.inl rfl)

omit [Finite X] [Finite Y] [Finite Zsrc] [Nonempty X] [Nonempty Y] [NumberField K] in
theorem pull_chain (t : Test K A) {f : Y → X} {g : Zsrc → Y} (hf : Denv.Local A f) (hg : U.Local Denv g) :
    t.pull (hf.comp hg) = (t.pull hf).pull hg := by
  induction t using Test.induct2 <;> simp_all <;> rfl

variable {a : Angle} (P : Pack K b a.left) (Q : Pack K b a.right)
variable (S : Stage K b) {V : Type} [Finite V] (B : Module.Basis V ℤ (𝓞 K))
variable (r : Fin b → ℝ) (H ℓ : ℝ)

theorem fee_combine :
    (combine P Q S B r H ℓ).all.fee = P.all.fee + Q.all.fee := by
  rw [all_combine,map_add,map_add]
  have hl : (P.all.pull (left (V := V) P Q r ℓ)).fee = P.all.fee := by
    change (P.all.pull ((Env.local_fst (B := Q.env)).comp
      (Env.local_fst (B := Env.atom a.mid (Shadow.Room V r ℓ))))).fee = _
    rw [pull_chain _ (Env.local_fst (B := Q.env)) Env.local_fst,fee_first,fee_first]
  have hr : (Q.all.pull (right (V := V) P Q r ℓ)).fee = Q.all.fee := by
    change (Q.all.pull ((Env.local_snd (A := P.env)).comp
      (Env.local_fst (B := Env.atom a.mid (Shadow.Room V r ℓ))))).fee = _
    rw [pull_chain _ (Env.local_snd (A := P.env)) Env.local_fst,fee_first,fee_second]
  rw [hl,hr]
  have ht : (Shadow.tests B r H ℓ (value_typed P Q S)).Taps := by
    simp [Test.Taps,Shadow.tests]
  rw [ht.fee,add_zero]

variable {E : Type} [Fintype E] (R : Leaf K b)
variable (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ)) (m : E → ℕ) (Z : E → Band)

theorem marker_rms (J : Sector) (e : E) (i : Fin b) :
    (window J R s e i).rms =
      Real.log (1 + 𝔼 σ : K →+* ℂ, 𝔼 x, ‖σ (R.sig x i)‖ ^ 2) / 2 := by
  simp [window,Win.marker,Win.rms,Cut.full]
  apply congrArg (fun x : ℝ => Real.log (1 + x))
  refine Eq.trans ?_ (Emb.expect_comp (s e).tag.toRingHom _)
  refine Finset.expect_congr rfl fun σ _ => ?_
  exact Finset.expect_congr (by ext; simp) fun _ _ => rfl

def tariff (w c : ℝ) (D : Band) :=
  w * b * D.width * (psi (D.lo / D.hi) + c)

def baseband (ε : ℝ) := R.width + OAI.NumberTheory.ABC.logRootDiscriminant K / 2 -
  Real.log (2 * Real.pi * Real.exp 1) / 2 + ε

theorem single_band (J : Sector) (e : E) (D : Band) {ε : ℝ} (hs : R.Shaped ε) :
    (∑ i, Test.win (window J R s e i) D H).fee ≤ tariff (b := b) J.mass (baseband R ε) D := by
  let W (i : Fin b) := 1 + 𝔼 σ : K →+* ℂ, 𝔼 x, ‖σ (R.sig x i)‖ ^ 2
  have price : (∑ i, Test.win (window J R s e i) D H).fee =
      ∑ i, J.mass * D.width * (psi (D.lo / D.hi) + Real.log (W i) / 2) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Test.win,Test.fee_run,Cmd.fee,marker_rms]
    rfl
  rw [price,tariff]
  obtain rfl | hb := eq_or_ne b 0
  · simp
  have : NeZero b := ⟨hb⟩
  rw [← Finset.mul_sum,← Fintype.card_mul_expect,Fintype.card_fin,
    Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,← Finset.expect_div]
  simp only [← mul_assoc]
  rw [mul_right_comm J.mass D.width (b:ℝ)]
  have hJ := J.mass_pos
  have hD := D.width_pos
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add le_rfl
  have hW (i) : 0 < W i := by unfold W; positivity
  refine (div_le_div_of_nonneg_right (expect_log_le hW) (by norm_num)).trans ?_
  unfold W
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  exact hs

def charge (w c : ℝ) :=
  ∑ e ∈ univ.filter (fun i => 0 < m i), tariff (b := b) w c (Z e)

theorem fee_raw (J : Sector) {ε : ℝ} (hs : R.Shaped ε) :
    (raw J R s m Z H).all.fee ≤ charge (b := b) m Z J.mass (baseband R ε) := by
  change Test.fee ((0:Test K (Env.atom J R.α)) +
    ∑ e ∈ univ.filter (fun i => 0 < m i), ∑ i, Test.win (window J R s e i) (Z e) H) ≤ _
  rw [zero_add,map_sum]
  exact Finset.sum_le_sum fun e _ => single_band H R s J e (Z e) hs

end Goldbach.Arithmetic.Pack
end

noncomputable section
namespace Goldbach.Arithmetic.Fan
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Jets Profile
open Pack
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {b n : ℕ} {J : Sector}
variable {η κ : ℝ} {E : Type} [Fintype E]
variable (R : Leaf K b) (S : ℕ → Stage K b) {V : Type} [Finite V]
variable (B : Module.Basis V ℤ (𝓞 K)) (r : ℕ → Fin b → ℝ) (H ℓ : ℝ)
variable (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ))
variable (Z : E → Band)

theorem fee (T : Tree η n J) (a : Path n → E → ℕ) {ε : ℝ} (hs : R.Shaped ε) :
    (assemble R S B r H ℓ s Z T a).all.fee ≤
      ∑ i, Pack.charge (b := b) (a i) Z J.mass (baseband R ε) := by
  induction T with
  | @leaf J _ =>
    rw [assemble,Finset.sum_eq_single_of_mem (default : Path 0) (mem_univ _)
      (fun i _ hi => (hi (Subsingleton.elim ..)).elim)]
    exact fee_raw H R s (a default) Z J hs
  | @join n g he u v ih ik =>
    rw [assemble,fee_combine,split_paths]
    refine add_le_add ?_ ?_
    · simpa only [g.mass_left,g.mass_mid,Function.comp_apply] using ih (a ∘ addBit false)
    · simpa only [g.mass_right,g.mass_mid,Function.comp_apply] using ik (a ∘ addBit true)

end Goldbach.Arithmetic.Fan
end


/-!
# 两套独立扩充的费用比较

数值输出与有限域输出共用每个叶片的均匀字母。将各自的内部坐标
分组为独立因子。不要求这两组内部坐标之间有任何双射。
-/

noncomputable section
namespace Goldbach.Arithmetic
open OAI.NumberTheory.Beal ProbeCalculus Cone Filter
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} (L : Series u) (H : ℝ)
variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
variable (A : Env X) (B : Env Y)

abbrev hot := (Read.tap (up H) (fun _ => id) : Read L (fun _ => A))

structure Split (p : X → Y) where
  Z : Type
  [fin : Finite Z]
  [ne : Nonempty Z]
  other : Env Z
  e : X ≃ Y × Z
  iso : A.IsIso (B.prod other) e
  eq : ∀ x, (e x).1 = p x

namespace Split
variable {A B} {p : X → Y}
instance (a : Split A B p) : Finite a.Z := a.fin
instance (a : Split A B p) : Nonempty a.Z := a.ne

def ofEquiv (e : X ≃ Y) (h : A.IsIso B e) (J : Sector) : Split A B e where
  Z := Unit
  other := Env.atom J Unit
  e := e.trans (Equiv.prodUnique Y Unit).symm
  iso _ _ _ := (h ..).trans ⟨fun k => ⟨k,fun _ => rfl⟩,fun k => k.1⟩
  eq _ := rfl

def fst (A : Env X) (B : Env Y) : Split (A.prod B) A Prod.fst where
  Z := Y
  other := B
  e := Equiv.refl _
  iso _ _ _ := Iff.rfl
  eq _ := rfl

def snd (A : Env X) (B : Env Y) : Split (A.prod B) B Prod.snd where
  Z := X
  other := A
  e := Equiv.prodComm _ _
  iso _ _ _ := and_comm
  eq _ := rfl

variable {U V : Type} [Finite U] [Nonempty U] [Finite V] [Nonempty V]
variable {C : Env U} {D : Env V} {q : U → V}

def prod (a : Split A B p) (b : Split C D q) :
    Split (A.prod C) (B.prod D) (fun z => (p z.1,q z.2)) where
  Z := a.Z × b.Z
  other := a.other.prod b.other
  e := (a.e.prodCongr b.e).trans (Equiv.prodProdProdComm _ _ _ _)
  iso I x y := by
    refine (and_congr (a.iso I x.1 y.1) (b.iso I x.2 y.2)).trans ?_
    exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩,
      fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩⟩
  eq x := Prod.ext (a.eq x.1) (b.eq x.2)

def fee (a : Split A B p) := (hot L H a.other).cost

theorem fee_prod (a : Split A B p) (b : Split C D q) :
    (a.prod b).fee L H = a.fee L H + b.fee L H :=
  Read.cost_tap_id_prod (up H)

theorem fee_equiv (e : X ≃ Y) (h : A.IsIso B e) (J : Sector) (ht : 0 ≤ H) :
    (ofEquiv e h J).fee L H = 0 := by
  change (hot L H (Env.atom J Unit)).cost = 0
  rw [hot,Read.cost_tap_id_atom_up ht]
  simp

variable (a : Split A B p)

include a in
theorem maps : A.Local B p := by
  intro I x y he
  rw [← a.eq x,← a.eq y]
  exact (a.iso.local he).1

theorem inverse (x : Y × a.Z) : p (a.e.symm x) = x.1 := by
  rw [← a.eq,a.e.apply_symm_apply]

include a in
theorem cost (R : Read L (fun _ => B)) :
    (R.comap (fun _ => p) : Read L (fun _ => A)).cost = R.cost := by
  have he := Read.cost_comap (L := L) (.of_forall fun _ => a.iso)
    (R.left (fun _ => a.other))
  rw [Read.cost_left,Read.left,Read.comap_comap (.of_forall fun _ => Env.local_fst)
    (.of_forall fun _ => a.iso.local)] at he
  simpa only [a.eq] using he

theorem lower (R : Read L (fun _ => B)) (T : Read L (fun _ => A))
    (hr : R.comap (fun _ => p) ≤ T)
    (hh : hot L H A ≤ T ⊔ (hot L H B).comap (fun _ => p)) :
    R.cost + a.fee L H ≤ T.cost := by
  let f := fun _ : ι => (a.e.symm : Y × a.Z → X)
  let M := (T.comap f : Read L (fun _ => B.prod a.other))
  have hf : ∀ᶠ i in u, (B.prod a.other).Local A (f i) :=
    .of_forall fun _ => a.iso.symm.local
  have hm : M.cost = T.cost := Read.cost_comap (.of_forall fun _ => a.iso.symm) T
  have comp (C : Read L (fun _ => B)) :
      ((C.comap (fun _ => p) : Read L (fun _ => A)).comap f :
        Read L (fun _ => B.prod a.other)) = C.left (fun _ => a.other) := by
    rw [Read.comap_comap (.of_forall fun _ => a.maps) hf]
    simp only [f,a.inverse,Read.left]
  rw [← hm]
  apply Read.cost_decouple' (T := hot L H a.other) (D := hot L H B)
  · rw [← comp R]
    exact Read.comap_mono hf hr
  have he := Read.comap_mono hf hh
  rw [Read.comap_sup hf,comp] at he
  refine le_trans ?_ he
  rw [hot,Read.right,Read.comap_tap (.of_forall fun _ => Env.local_snd),
    hot,Read.comap_tap hf]
  refine Read.le_iff.mpr fun W z hz => ?_
  obtain ⟨ha,ht⟩ := World.sees_tap.mp hz
  exact World.sees_tap.mpr ⟨ha,(ht.map (fun _ x => (a.e x).2)).congr
    (.of_forall fun _ => funext fun _ => by simp [f])⟩

end Split
end Goldbach.Arithmetic
end
end FileGBPack

section FileRieszGBSize
/-!
# 一致有界的分层扇区盒

Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676,
Width, Stage.gate estimate, Apache-2.0. The bound here is uniform in depth
and the degree of each input may grow with the shape parameter.
-/

noncomputable section
namespace Goldbach.Arithmetic
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus NumberField Module Width WindowPrice SectorTap Finset Cone Shadow
open Real (exp log)
open scoped Matrix Classical

variable {K : Type} [Field K] [NumberField K] {b : ℕ}
variable (R : Leaf K b) (S : ℕ → Stage K b) (β : Basis (K →+* ℂ) ℤ (𝓞 K)) (c ℓ : ℝ)

structure RangeBound : Prop where
  pos : 0 ≤ c
  margin : 0 ≤ ℓ
  length : (b : ℝ) ≤ exp c
  mat : ∀ m i, Width.Small (exp c) ((S m).M i)
  twist : ∀ m σ, ‖embO σ (S m).δ‖ ≤ exp c
  signal : ∀ x, Width.Small (exp (R.width+c)) (R.sig x)
  code : ∀ (x : 𝓞 K) r, (∀ σ : K →+* ℂ, ‖σ x‖ ≤ exp r) →
      ∀ i, |(β.equivFun x i : ℝ)| ≤ exp (r + c)
  decode : ∀ (x : 𝓞 K) r, (∀ i, |(β.equivFun x i : ℝ)| ≤ exp r) →
      ∀ σ : K →+* ℂ, ‖σ x‖ ≤ exp (r + c)

def span : ℕ → ℝ
  | 0 => R.width+c
  | m+1 => 2 * span m + 9*c + 3*ℓ

def radius (m : ℕ) (_ : Fin b) := 2 * span R c ℓ m + 8*c

def unitError (η H : ℝ) (d : ℕ) : ℝ :=
  let n := Nat.card (Fin b × (K →+* ℂ))
  η^2/100 * H * (n * (4 * exp (-ℓ))) +
    2 * SectorTap.fee n H 2 (span R c ℓ d) ℓ

def costError (η H : ℝ) (d m : ℕ) := ((2:ℝ)^m-1) * unitError R c ℓ η H d

theorem span_formula (m : ℕ) :
    span R c ℓ m = 2^m*(R.width+c)+(2^m-1)*(9*c+3*ℓ) := by
  induction m with
  | zero => simp [span]
  | succ m ih => rw [span,ih,pow_succ]; ring

theorem one_more (η H : ℝ) (d m : ℕ) :
    costError R c ℓ η H d (m+1) =
      costError R c ℓ η H d m + costError R c ℓ η H d m + unitError R c ℓ η H d := by
  simp only [costError,pow_succ]
  ring

namespace RangeBound
variable {R S β c ℓ}

theorem width_nn (R : Leaf K b) : 0 ≤ R.width := by
  unfold Leaf.width
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast Fintype.card_pos)) (by positivity)

theorem sum_le {f : Fin b → 𝓞 K} {σ : K →+* ℂ} {u t : ℝ}
    (hb : (b:ℝ) ≤ t) (hu : 0 ≤ u) (h : ∀ i, ‖embO σ (f i)‖ ≤ u) :
    ‖embO σ (∑ i, f i)‖ ≤ t * u := by
  rw [map_sum]
  refine (norm_sum_le_of_le _ (fun i _ => h i)).trans ?_
  simpa using mul_le_mul_of_nonneg_right hb hu

variable (C : RangeBound R S β c ℓ)
include C

theorem gate {m : ℕ} {x y : Fin b → 𝓞 K} {u : ℝ}
    (hx : Width.Small (exp u) x) (hy : Width.Small (exp u) y) :
    Width.Small (exp (2*u+7*c)) ((S m).gate x y) := by
  let t := exp c
  let V := t * (t * exp u)
  have h₀ : 0 ≤ t := (Real.exp_pos c).le
  have h₁ : 1 ≤ t := Real.one_le_exp_iff.mpr C.pos
  have hV : 0 ≤ V := by unfold V; positivity
  intro k σ
  have hv (z : Fin b → 𝓞 K) (hz : Width.Small (exp u) z) (i) :
      ‖embO σ (((S m).M *ᵥ z) i)‖ ≤ V := by
    rw [Matrix.mulVec, dotProduct]
    refine sum_le C.length (by positivity) (fun j => ?_)
    rw [map_mul,norm_mul]
    exact mul_le_mul (C.mat m i j σ) (hz j σ) (norm_nonneg _) h₀
  have he : exp (2*u+7*c) = t * (t * (t * (V * V))) := by
    unfold V t
    simp only [← Real.exp_add]
    congr 1
    ring
  rw [Stage.gate,Stage.mul,he]
  refine sum_le C.length (by positivity) fun i => sum_le C.length (by positivity) fun j => ?_
  have h := mul_le_mul (hv x hx i) (hv y hy j) (norm_nonneg _) hV
  split_ifs
  · rw [map_mul,norm_mul]
    exact h.trans (le_mul_of_one_le_left (by positivity) h₁)
  · rw [map_mul,norm_mul,map_mul,norm_mul]
    exact mul_le_mul (C.twist m σ) h (by positivity) h₀
  · rw [map_zero,norm_zero]
    positivity

theorem nonneg (m : ℕ) : 0 ≤ span R c ℓ m := by
  induction m with
  | zero => exact add_nonneg (width_nn R) C.pos
  | succ m ih => rw [span]; linarith [C.pos,C.margin]

theorem increasing : Monotone (span R c ℓ) := by
  apply monotone_nat_of_le_succ
  intro m
  rw [span]
  linarith [C.pos,C.margin,C.nonneg m]

theorem rad_nn (m : ℕ) (i : Fin b) : 0 ≤ radius R c ℓ m i := by
  unfold radius
  linarith [C.pos,C.nonneg m]

theorem rad_le {m d : ℕ} (hm : m+1 ≤ d) (i : Fin b) :
    radius R c ℓ m i ≤ span R c ℓ d := by
  refine le_trans ?_ (C.increasing hm)
  rw [span,radius]
  linarith [C.pos,C.margin]

variable {J : Sector} {g : Angle} {m : ℕ} {H : ℝ}

def Bounded (R : Leaf K b) (c ℓ : ℝ) (m : ℕ) (P : Pack K b J) : Prop :=
  ∀ x, Width.Small (exp (span R c ℓ m)) (P.out x)

theorem box (m : ℕ) (x : Room (K →+* ℂ) (radius R c ℓ m) ℓ) :
    Width.Small (exp (span R c ℓ (m+1))) (x.val β) := by
  intro j σ
  have he : span R c ℓ (m+1) = (radius R c ℓ m j+ℓ+ℓ+ℓ)+c := by
    rw [span,radius]
    ring
  rw [he]
  exact C.decode _ _ (x.val_bound β j) σ

theorem value {P : Pack K b g.left} {Q : Pack K b g.right}
    (hp : Bounded R c ℓ m P) (hq : Bounded R c ℓ m Q) (x : P.X × Q.X) (j : Fin b) (i) :
    |(β.equivFun (Pack.value P Q (S m) x j) i : ℝ)| ≤ exp (radius R c ℓ m j) := by
  rw [radius,show 2*span R c ℓ m + 8*c = (2*span R c ℓ m+7*c)+c by ring]
  exact C.code _ _ (C.gate (m := m) (hp x.1) (hq x.2) j) i

end RangeBound
end Goldbach.Arithmetic
end

noncomputable section
namespace Goldbach.Arithmetic.Launch
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus NumberField Module Width WindowPrice SectorTap Finset Cone Shadow Filter
open Real (exp log)
open scoped Matrix Classical

variable {K : Type} [Field K] [NumberField K] {q D : ℕ} {v : FinPlace K}
variable {R C ε c c₀ ℓ : ℝ} {δ : 𝓞 K}
variable (β : Basis (K →+* ℂ) ℤ (𝓞 K))

structure Limits (v : FinPlace K) (δ : 𝓞 K) (R C c : ℝ) : Prop where
  pos : 0 ≤ c
  delta : ∀ σ, ‖embO σ δ‖ ≤ exp c
  rep : ModO.repConstant β ≤ R
  matrix : C ≤ exp c
  launch : C+R ≤ exp (start v+c)
  read : ∀ (x : 𝓞 K) r, (∀ σ : K →+* ℂ, ‖σ x‖ ≤ exp r) →
      ∀ i, |(β.equivFun x i : ℝ)| ≤ exp (r+c)
  write : ∀ (x : 𝓞 K) r, (∀ i, |(β.equivFun x i : ℝ)| ≤ exp r) →
      ∀ σ : K →+* ℂ, ‖σ x‖ ≤ exp (r+c)

variable {β}

theorem Limits.raise (L : Limits β v δ R C c₀) (hc : c₀ ≤ c) :
    Limits β v δ R C c :=
  ⟨L.pos.trans hc,fun σ => (L.delta σ).trans (Real.exp_le_exp.mpr hc),
    L.rep,L.matrix.trans (Real.exp_le_exp.mpr hc),
    L.launch.trans (Real.exp_le_exp.mpr (add_le_add le_rfl hc)),
    fun x r h i => (L.read x r h i).trans (Real.exp_le_exp.mpr (add_le_add le_rfl hc)),
    fun x r h σ => (L.write x r h σ).trans (Real.exp_le_exp.mpr (add_le_add le_rfl hc))⟩

theorem Limits.shape (L : Limits β v δ R C c) {A : Shape v D q} (ha : A.Bounds R ε C)
    (hq : 0 < q) (hb : (q:ℝ) ≤ exp c) (hℓ : 0 ≤ ℓ)
    (l : ℕ) [NeZero (D^l)] :
    RangeBound (leaf A β l) (stages A δ) β c ℓ := by
  refine ⟨L.pos,hℓ,hb,?_,fun _ => L.delta,?_,L.read,L.write⟩
  · intro m i j σ
    unfold stages
    by_cases hm : m=0
    · simpa only [if_pos hm] using (ha.mat i j σ).trans L.matrix
    simp only [if_neg hm,Matrix.one_apply]
    split
    · simpa only [map_one,norm_one] using (Real.one_le_exp_iff.mpr L.pos)
    · simp [(Real.exp_pos c).le]
  · intro x j σ
    refine (feedback β L.rep x j σ).trans ?_
    rw [width _ _ hq,add_comm _ (log (D^l:ℕ)),add_assoc,Real.exp_add,
      Real.exp_log (by exact_mod_cast NeZero.pos (D^l))]
    exact mul_le_mul_of_nonneg_left ((add_le_add (ha.signal x.1 j σ) le_rfl).trans L.launch)
      (Nat.cast_nonneg _)

def shrink (p : ℕ) (A : Shape v (D*p) q) : Shape v D q where
  d := A.d
  len := A.len
  M := A.M
  sig := A.sig
  target := A.target
  sub_dvd x i := by
    refine dvd_trans ?_ (A.sub_dvd x i)
    rw [Nat.cast_mul,mul_pow]
    exact dvd_mul_right ..

theorem settings (L : Low K D) (p : ℕ) (hp : 0 < p) (he : 0 < ε) :
    ∃ (β : Basis (K →+* ℂ) ℤ (𝓞 K)) (v : FinPlace K) (δ : 𝓞 K)
      (R C c₀ : ℝ) (b : ℕ), 0 < b ∧ (D:Res v) ≠ 0 ∧ (p:Res v) ≠ 0 ∧
      (∀ p, Gradient.LocalDigits (place L v p) δ) ∧ Limits β v δ R C c₀ ∧
      ∀ m : ℕ, 0 < m → ∃ A : Shape v D (m*b), A.Bounds R ε C := by
  obtain ⟨d,⟨β,hx,hy⟩,hd⟩ := ((sweep_basis K).and (eventually_ge_atTop 0)).exists
  obtain ⟨v,R,C,hD,hr,hC,b,hb,hb'⟩ := shapes β (Nat.mul_pos (lt_trans Nat.zero_lt_one L.gt) hp) he
  rw [Nat.cast_mul] at hD
  obtain ⟨hdv,hpv⟩ := mul_ne_zero_iff.mp hD
  obtain ⟨δ,hδ⟩ := common (v := v) L
  have hq : ∀ᶠ c : ℝ in atTop, ∀ σ : K →+* ℂ, ‖embO σ δ‖ ≤ exp c :=
    eventually_all.mpr fun σ => Real.tendsto_exp_atTop.eventually (eventually_ge_atTop _)
  have hs : ∀ᶠ c : ℝ in atTop, C+R ≤ exp (start v+c) :=
    (Real.tendsto_exp_atTop.comp (tendsto_atTop_mono
      (f := fun x : ℝ => x) (g := fun x => start v+x)
      (fun x => le_add_of_nonneg_left (div_nonneg (Real.log_nonneg
        (by exact_mod_cast Fintype.card_pos (α := Res v))) (by positivity))) tendsto_id)).eventually
        (eventually_ge_atTop _)
  obtain ⟨c,ht,hc,hu,hv⟩ := (hq.and ((eventually_ge_atTop d).and
    ((Real.tendsto_exp_atTop.eventually (eventually_ge_atTop C)).and hs))).exists
  refine ⟨β,v,δ,R,C,c,b,hb,hdv,hpv,hδ,⟨hd.trans hc,ht,hr,hu,hv,?_,?_⟩,?_⟩
  · exact fun x r h i => (hx x r h i).trans (Real.exp_le_exp.mpr (add_le_add le_rfl hc))
  · exact fun x r h σ => (hy x r h σ).trans (Real.exp_le_exp.mpr (add_le_add le_rfl hc))
  · intro m hm
    obtain ⟨A,ha⟩ := hb' m hm
    exact ⟨shrink p A,ha.mat,ha.signal,ha.power_le⟩

end Goldbach.Arithmetic.Launch
end

/-!
# 完整饱和用的有限商

系数的辅助位与所有普通低位分别保留。两部分合起来的大小与输入总字母
精确相等。任意旧前缀在普通低位上投影，剩下的价格只按投影的核收费。
-/

noncomputable section
namespace Goldbach.Arithmetic.Purse
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField Module Width WindowPrice Jets Finset
open Goldbach.Arithmetic.Gradient Gradient.LocalDigits
open Real (log)
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K) (N d : ℕ)

abbrev Q := Residue v (2^d-1) × ModO K N

def send : 𝓞 K →+* Q v N d :=
  (project v (2^d-1)).prod (modO N)

theorem order [NeZero N] :
    Nat.card (Q v N d) = Nat.card (Res v) ^ (2^d) * N ^ finrank ℚ K := by
  rw [Nat.card_prod,LocalDigits.size,ModO.card,Nat.sub_add_cancel (show 1 ≤ (2:ℕ)^d from one_le_pow₀ (by norm_num))]

variable {N} {m p : ℕ}

def pref (h : m ∣ N) : Q v N d →+ ModO K m :=
  ((reduce h).toAddMonoidHom).comp (AddMonoidHom.snd _ _)

theorem read (h : m ∣ N) (x : 𝓞 K) : pref v d h (send v N d x) = modO m x :=
  reduce_modO h x

theorem onto (h : m ∣ N) : Function.Surjective (pref v d h) := by
  intro x
  obtain ⟨y,rfl⟩ := modO_surjective x
  exact ⟨send v N d y,read v d h y⟩

theorem unit_low (h : p.Coprime N) : IsUnit (p : ModO K N) := by
  have hc : IsCoprime (p : ModO K N) (N : ModO K N) := by
    simpa only [map_natCast] using h.isCoprime.map (Int.castRingHom (ModO K N))
  rw [ModO.cast_self,isCoprime_zero_right] at hc
  exact hc

theorem unit_high (hp : (p : Res v) ≠ 0) :
    IsUnit (p : Residue v (2^d-1)) := by
  have h : (p:𝓞 K) ∉ v.asIdeal := by
    rw [← Res.red_eq_zero,map_natCast]
    exact hp
  rw [← map_natCast (project v (2^d-1)) p]
  exact Ideal.Quotient.isUnit_mk_pow_of_notMem v.asIdeal h

theorem unit (hp : (p : Res v) ≠ 0) (h : p.Coprime N) :
    IsUnit (p : Q v N d) :=
  Prod.isUnit_iff.mpr ⟨unit_high v d hp,unit_low h⟩

theorem back (hp : (p : Res v) ≠ 0) (h : p.Coprime N) {x y : 𝓞 K} {a : ℕ}
    (he : send v N d ((p:𝓞 K)^a*x) = send v N d ((p:𝓞 K)^a*y)) :
    send v N d x = send v N d y := by
  rw [map_mul,map_pow,map_natCast,map_mul,map_pow,map_natCast] at he
  exact ((unit v d hp h).pow a).mul_left_cancel he

variable {v d} {D q l : ℕ} (A : Shape v D q) (L : Low K D)
variable {δ : 𝓞 K} (hs : ∀ p, LocalDigits (Launch.place L v p) δ)
variable (β : Basis (K →+* ℂ) ℤ (𝓞 K))

def modulus (D l d : ℕ) := D^(2^(d+1)*l)

theorem count (l d : ℕ) [NeZero (D^l)] [NeZero (modulus D l d)] :
    Nat.card (Fin q → Q v (modulus D l d) d) = Nat.card (Launch.leaf A β l).α ^ (2^(d+1)) := by
  have hv : Nat.card (Launch.leaf A β l).α =
      Nat.card (Res v)^A.d * ((D^l)^finrank ℚ K)^q := by
    change Nat.card (Launch.Args A l) = _
    rw [Nat.card_prod,Nat.card_fun,Nat.card_fun,ModO.card,Nat.card_fin,Nat.card_fin]
  rw [Nat.card_fun,Nat.card_fin,order,hv,mul_pow,mul_pow]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [← pow_mul,← pow_mul,show 2^d*q=A.d*2^(d+1) by
      calc
        2^d*q = 2^d*(2*A.d) := congrArg (2^d*·) A.len
        _ = _ := by rw [pow_succ]; ring]
  · unfold modulus
    simp only [← pow_mul]
    congr 1
    ring

theorem amount (l d : ℕ) [NeZero (D^l)] [NeZero (modulus D l d)] (hq : 0 < q) :
    log (Nat.card (Q v (modulus D l d) d)) =
      finrank ℚ K * (2^(d+1):ℝ) * (Launch.leaf A β l).width := by
  have hn : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have he : (0:ℝ) < finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  have ht := congrArg (fun k : ℕ => log k) (count A β l d)
  rw [Nat.card_fun,Nat.card_fin,Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow,
    Nat.cast_pow,Nat.cast_ofNat,Nat.card_eq_fintype_card (α := (Launch.leaf A β l).α)] at ht
  rw [Leaf.width]
  field_simp
  linarith

theorem project_all {x y : Fin q → 𝓞 K}
    (he : ∀ j, send v (modulus D l d) d (x j) = send v (modulus D l d) d (y j))
    (p) (i : Fin (Launch.exponent L l d p * q)) :
    (Launch.tape A L hs l d p).proj i x = (Launch.tape A L hs l d p).proj i y := by
  change project (Launch.place L v p) (level i) (x (slot i)) =
    project (Launch.place L v p) (level i) (y (slot i))
  cases p with
  | none =>
    have hb : (level i).val < 2^d := (level i).isLt
    have hu : project v (2^d-1) (x (slot i)) = project v (2^d-1) (y (slot i)) :=
      congrArg Prod.fst (he (slot i))
    exact LocalDigits.down (by omega) hu
  | some p =>
    have hb : (level i).val < 2^(d+1)*(L.m p*l) := (level i).isLt
    have hu : modO (modulus D l d) (x (slot i)) = modO (modulus D l d) (y (slot i)) :=
      congrArg Prod.snd (he (slot i))
    rw [← sub_eq_zero,← map_sub,modO_eq_zero,modulus,Nat.cast_pow,Launch.low_modulus L] at hu
    rw [← sub_eq_zero,← map_sub,LocalDigits.vanishes]
    refine Ideal.pow_le_pow_right ?_ (hu p)
    rw [show L.m p*(2^(d+1)*l) = 2^(d+1)*(L.m p*l) by ring]
    exact hb

end Goldbach.Arithmetic.Purse
end

noncomputable section
namespace Goldbach.Arithmetic.Purse
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField Filter WindowPrice
open Real (log)
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} (L : Series u)
variable {X Y Z : Type} [Finite X] [Nonempty X] [Finite Y]
variable {A : Env X} {J : Sector} {H t : ℝ}

theorem counted {g : X → Y} (hg : A.Typed J g) (ht : t ≤ H) :
    (Read.tap (up H) (fun _ => g) : Read L (fun _ => A)).UB
      (Read.tap (up t) (fun _ => g))
      (Asymptotic.const u (J.mass*(H-t)*log (Nat.card Y))) := by
  have hu := Read.tap_ub (L := L) (up H) (up t) (.of_forall fun _ => hg)
  simp only [temp_up,max_eq_left (sub_nonneg.mpr ht),Sector.width_const,Asymptotic.mk_const] at hu
  have hn : (Set.range g).ncard ≤ Nat.card Y := by
    simpa only [Set.ncard_univ] using
      (Set.ncard_le_ncard (Set.subset_univ (Set.range g)) (Set.finite_univ))
  have hp : 0 < (Set.range g).ncard :=
    (Set.ncard_pos (Set.finite_range g)).mpr (Set.range_nonempty _)
  exact hu.weaken (Asymptotic.const_le.mpr (mul_le_mul_of_nonneg_left
    (Real.log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr hn))
      (mul_nonneg J.mass_pos.le (sub_nonneg.mpr ht))))

section Refill
variable [AddCommGroup Y] [Finite Z] [AddCommGroup Z] (p : Y →+ Z)
variable (hp : Function.Surjective p)

def rest (y : Y) : p.ker :=
  ⟨y-(hp (p y)).choose,by
    rw [AddMonoidHom.mem_ker,map_sub,(hp (p y)).choose_spec,sub_self]⟩

def parts : Y ≃ Z × p.ker where
  toFun y := (p y,rest p hp y)
  invFun z := z.2.val+(hp z.1).choose
  left_inv y := sub_add_cancel ..
  right_inv z := by
    have h := AddMonoidHom.mem_ker.mp z.2.property
    have he : p (z.2.val+(hp z.1).choose) = z.1 := by
      rw [map_add,h,(hp z.1).choose_spec,zero_add]
    refine Prod.ext he (Subtype.ext ?_)
    change z.2.val+(hp z.1).choose-(hp (p (z.2.val+(hp z.1).choose))).choose = z.2.val
    rw [he,add_sub_cancel_right]

include hp in
theorem charge :
    log (Nat.card p.ker) = log (Nat.card Y) - log (Nat.card Z) := by
  rw [Nat.card_congr (parts p hp),Nat.card_prod,Nat.cast_mul,
    Real.log_mul (Nat.cast_ne_zero.mpr (Nat.card_pos (α := Z)).ne')
      (Nat.cast_ne_zero.mpr (Nat.card_pos (α := p.ker)).ne'),add_sub_cancel_left]

include hp in
theorem refill {g : X → Y} (hg : A.Typed J g) (ht : t ≤ H) :
    (Read.tap (up H) (fun _ => g) : Read L (fun _ => A)).UB
      (Read.tap (up H) (fun _ x => p (g x)) ⊔ Read.tap (up t) (fun _ => g))
      (Asymptotic.const u (J.mass*(H-t)*(log (Nat.card Y)-log (Nat.card Z)))) := by
  let P : Read L (fun _ => A) := Read.tap (up H) (fun _ x => p (g x))
  rw [← charge p hp]
  refine ((counted L (hg.post (rest p hp)) ht).sup_left P).mono ?_ (sup_le_sup_left ?_ P)
  · refine Read.le_iff.mpr fun W z hz => ?_
    obtain ⟨ha,hb⟩ := World.sees_sup.mp hz
    obtain ⟨_,hv⟩ := World.sees_tap.mp ha
    obtain ⟨_,hw⟩ := World.sees_tap.mp hb
    exact World.sees_tap.mpr ⟨ha.assigns,(hv.pair hw).of_factors
      (.of_forall fun _ _ _ he => (parts p hp).injective he)⟩
  · refine Read.le_iff.mpr fun W z hz => ?_
    exact World.sees_tap.mpr ⟨hz.assigns,(World.sees_tap.mp hz).2.map (fun _ => rest p hp)⟩

end Refill

variable (K : Type) [Field K] [NumberField K]

def label (y : Y) : 𝓞 K :=
  letI := Fintype.ofFinite Y
  ((Fintype.equivFin Y y).val : 𝓞 K)

theorem unique : Function.Injective (label K (Y := Y)) := by
  letI := Fintype.ofFinite Y
  exact fun _ _ h => (Fintype.equivFin Y).injective (Fin.ext (Nat.cast_injective h))

def test {g : X → Y} (hg : A.Typed J g) (h : ℝ) : Test K A :=
  Test.tap ⟨.full J,label K ∘ g,hg.post _,0⟩ h

theorem taps {g : X → Y} (hg : A.Typed J g) (h : ℝ) : (test K hg h).Taps := by
  simp [Test.Taps,test]

variable {K} {v : FinPlace K} {κ : ℝ} (M : ScaledModel v κ)

theorem real_read {g : X → Y} (hg : A.Typed J g) (h : ℝ) :
    (test K hg h).read M = Read.tap (up h) (fun _ => g) := by
  rw [test,Test.read_tap,Tap.read,Read.tapMod_eq_tap (hg.post (label K))]
  refine Read.ext fun W z hz => ?_
  rw [World.sees_tap,World.sees_tap,and_iff_right hz,and_iff_right hz]
  exact ⟨fun hv => hv.of_factors (.of_forall fun _ _ _ he => unique K he),
    fun hv => hv.map fun _ => label K⟩

end Goldbach.Arithmetic.Purse
end
end FileRieszGBSize

section FileGBPlain
/-!
# 共同深度的整值试验

只在前缀值上使用有限字母编码。整值本身逐坐标读取。
每次合并在同一平面上使用两个侧扇区，门的误差读数属于原基底。
-/
noncomputable section
namespace Goldbach.Arithmetic.Plain
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField WindowPrice SectorTap Shadow Fan Finset
open Real (log)
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {b : ℕ} {J : Sector} (P : Pack K b J)
  {v : FinPlace K} {κ : ℝ} (M : ScaledModel v κ)

def letter (P : Pack K b J) (i : Fin b) : Tap K P.env :=
  ⟨.full J,fun x => P.out x i,P.typed.post (fun y => y i),0⟩

def root (t : ℝ) : Test K P.env := ∑ i, Test.tap (letter P i) t

def prior (p : ℕ) [NeZero p] (H : ℝ) : Test K P.env :=
  Purse.test K (J := J) (g := fun z i => modO p (P.out z i))
    (P.typed.post (fun y i => modO p (y i))) H

def assay (p : ℕ) [NeZero p] (H t : ℝ) : Test K P.env :=
  (P.all + prior P p H) + root P t

theorem read_root (t : ℝ) :
    (root P t).read M = Read.tap (up t) (fun _ => P.out) := by
  simp only [root,Test.read_sum,Test.read_tap,Tap.read,letter]
  have he (i : Fin b) := Read.tapMod_eq_tap (L := M.series) (c := Cut.full J)
    (P.typed.post (fun y => y i)) (d := t)
  simp only [Function.comp_def] at he
  simp_rw [he]
  refine Read.ext fun W z ha => ?_
  simp only [World.sees_finset_sup,World.sees_tap,mem_univ,forall_true_left,ha,true_and]
  exact World.at_pi.symm

theorem read_prior (p : ℕ) [NeZero p] (H : ℝ) :
    (prior P p H).read M = Read.tap (up H) (fun _ z i => modO p (P.out z i)) :=
  Purse.real_read M _ H

theorem read_assay (p : ℕ) [NeZero p] (H t : ℝ) :
    (assay P p H t).read M = P.all.read M ⊔ Read.tap (up H)
      (fun _ z i => modO p (P.out z i)) ⊔ Read.tap (up t) (fun _ => P.out) := by
  rw [assay,Test.read_add,Test.read_add,read_prior,read_root]

theorem root_taps (t : ℝ) : (root P t).Taps := by
  simp [Test.Taps,root]

theorem prior_taps (p : ℕ) [NeZero p] (H : ℝ) : (prior P p H).Taps :=
  Purse.taps K _ H

def warmed (t : ℝ) := P.all.read M ⊔ Read.tap (up t) (fun _ => P.out)

theorem add_prior (p : ℕ) [NeZero p] {H t : ℝ} (hh : t ≤ H) :
    ((assay P p H t).read M).UB (warmed P M t)
      (Asymptotic.const M.U (J.mass*(H-t)*log (Nat.card (Fin b → ModO K p)))) := by
  let f (z : P.X) (j : Fin b) := modO p (P.out z j)
  have ht : P.env.Typed J f := P.typed.post (fun y j => modO p (y j))
  have hv : Read.tap (up t) (fun _ => f) ≤ warmed P M t := by
    refine le_trans ?_ le_sup_right
    refine Read.le_iff.mpr fun W z hz => ?_
    exact World.sees_tap.mpr ⟨hz.assigns,(World.sees_tap.mp hz).2.map
      (fun _ y j => modO p (y j))⟩
  have hu := (Purse.counted M.series ht hh).sup_left (warmed P M t)
  rw [sup_eq_left.mpr hv] at hu
  rw [read_assay,sup_right_comm]
  exact hu

end Goldbach.Arithmetic.Plain
end

noncomputable section
namespace Goldbach.Arithmetic.Plain
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField Filter WindowPrice SectorTap Shadow Fan Finset
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {b : ℕ} {g : Angle}
  {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
  {X Y : Type} {x : W.Val (fun _ => X)} {y : W.Val (fun _ => Y)}
  {t : ℝ}

def lift (η t : ℝ) := (1+2*η)*t

theorem lift_nonneg {η : ℝ} (he : 0 ≤ η) (ht : 0 ≤ t) : 0 ≤ lift η t := by
  unfold lift
  positivity

theorem gate_site (ht : 0 ≤ t) (hx : W.Typed g.left x) (hy : W.Typed g.right y)
    (hx' : W.At (up (lift g.η t)) x) (hy' : W.At (up (lift g.η t)) y)
    (f : X → Y → 𝓞 K) :
    W.HasTapMod g.cut t 0 (fun i w => f (x i w) (y i w)) := by
  have hp := lift_nonneg g.pos.le ht
  have hh : t ≤ (1-g.η)/2 * (lift g.η t + lift g.η t) := by
    have h₁ : 0 ≤ g.η * (1-2*g.η) := mul_nonneg g.pos.le (by linarith [g.small])
    unfold lift
    linarith only [mul_nonneg h₁ ht]
  obtain ⟨a,ha,hb,hc⟩ := Fresh.exists_site g hp hp hh
  have h₁ := hx'.cool_on (b := a) hx (by simpa using ha)
  have h₂ := hy'.cool_on (b := a) hy (by simpa using hb)
  have h₃ : W.At 0 x := hx'.cool (by simpa using hp)
  have h₄ : W.At 0 y := hy'.cool (by simpa using hp)
  exact World.hasTapMod_of_at ((hx.mono g.left_le).map₂ (hy.mono g.right_le) (fun _ => f))
    (h₃.map₂ h₄ (fun _ => f)) (h₁.map₂ h₂ (fun _ => f)) hc

variable {v : FinPlace K} {κ : ℝ} (M : ScaledModel v κ)
  (P : Pack K b g.left) (Q : Pack K b g.right)
  (S : Stage K b) {V : Type} [Finite V] (β : Module.Basis V ℤ (𝓞 K))
  (r : Fin b → ℝ) (H ℓ : ℝ)

set_option maxHeartbeats 580000 in
theorem propagate (ht : 0 ≤ t) (hh : t ≤ H) :
    warmed (Pack.combine P Q S β r H ℓ) M t ≤
      branch M.series P Q S β r H ℓ (warmed P M (lift g.η t)) (warmed Q M (lift g.η t)) := by
  refine Read.le_iff.mpr fun W z hz => ?_
  obtain ⟨hc,he⟩ := World.sees_sup.mp hz
  obtain ⟨hz₀,hp⟩ := World.sees_left.mp hc
  obtain ⟨hl,hr⟩ := World.sees_prod.mp hp
  obtain ⟨hl,htl⟩ := World.sees_sup.mp hl
  obtain ⟨hr,htr⟩ := World.sees_sup.mp hr
  refine World.sees_sup.mpr ⟨?_,World.sees_tap.mpr ⟨hz.assigns,?_⟩⟩
  · rw [all_read]
    exact World.sees_sup.mpr ⟨World.sees_left.mpr ⟨hz₀,World.sees_prod.mpr ⟨hl,hr⟩⟩,he⟩
  · obtain ⟨ha,hv⟩ := (Shadow.sees M.series β r (Pack.value_typed P Q S)).mp he
    have hleft := hl.assigns.typed (.of_forall fun _ => P.typed)
    have hright := hr.assigns.typed (.of_forall fun _ => Q.typed)
    refine World.at_pi.mpr fun j => ?_
    have read := gate_site ht hleft hright (World.sees_tap.mp htl).2
      (World.sees_tap.mp htr).2 (fun x y => S.gate x y j)
    have sub := read.sub ((hv j).mono hh)
    have got : W.HasTapMod g.cut t 0 (fun i w => (z i w).2.val β j) := by
      refine sub.congr (.of_forall fun _ => funext fun _ => ?_)
      simp only [Shadow.error,Pi.sub_apply,Pack.value,sub_sub_cancel]
    exact got.at_exact (ha.typed (.of_forall fun _ =>
      (Shadow.output (A := P.env.prod Q.env) (c := g.cut) (ℓ := ℓ) β r).post (fun y => y j)))

theorem grow {e f : ℝ} (ht : 0 ≤ t) (hh : t ≤ H)
    (hl : (warmed P M (lift g.η t)).UB (P.base.read M) (Asymptotic.const M.U e))
    (hr : (warmed Q M (lift g.η t)).UB (Q.base.read M) (Asymptotic.const M.U f)) :
    (warmed (Pack.combine P Q S β r H ℓ) M t).UB
      ((Pack.combine P Q S β r H ℓ).base.read M) (Asymptotic.const M.U (e+f)) := by
  rw [map_add,base_read]
  have hleft := hl.comap (.of_forall fun _ => Env.local_fst (B := Q.env))
  have hright := hr.comap (.of_forall fun _ => Env.local_snd (A := P.env))
  have h := (hleft.sup hright).comap (.of_forall fun _ =>
    Env.local_fst (B := Env.atom g.mid (Room V r ℓ)))
  exact (h.sup_right _).mono (propagate M P Q S β r H ℓ ht hh) le_rfl

end Goldbach.Arithmetic.Plain
end

noncomputable section
namespace Goldbach.Arithmetic.Plain
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField WindowPrice SectorTap Shadow Fan Finset
open Real (log)
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {b : ℕ} {E : Type} [Fintype E]
  (J : Sector) (R : Leaf K b) (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ))
  (a : E → ℕ) (Z : E → Band) {v : FinPlace K} {κ : ℝ} (M : ScaledModel v κ)
  [M.WindowLaws] {t H : ℝ}

def weight (a : E → ℕ) (Z : E → Band) := ∑ e ∈ univ.filter (fun i => 0 < a i), (Z e).len

def rent (J : Sector) (R : Leaf K b) (a : E → ℕ) (Z : E → Band) (H t : ℝ) :=
  J.mass*t*log (Nat.card R.α) + J.mass*b*weight a Z*(H-t)

theorem mark (hh : t ≤ H) :
    ((Pack.raw J R s a Z H).mark.read M).UB ((Pack.raw J R s a Z t).mark.read M)
      (Asymptotic.const M.U (J.mass*b*weight a Z*(H-t))) := by
  have e : J.mass*b*weight a Z*(H-t) =
      ∑ j ∈ univ.filter (fun i => 0 < a i), ∑ _ : Fin b, J.mass * (Z j).len * (H-t) := by
    simp only [weight,Finset.mul_sum,Finset.sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  rw [e]
  simp only [Pack.raw,Test.read_sum,Test.read_win,map_sum]
  refine Read.ub_finset_sup fun j _ => Read.ub_finset_sup fun i _ => ?_
  exact (Pack.window J R s j i).read_ub M hh

theorem low (t : ℝ) :
    (Pack.raw J R s a Z t).mark.read M ≤ Read.tap (up t) (fun _ => id) := by
  simp only [Pack.raw,Test.read_sum,Test.read_win]
  refine Finset.sup_le fun j _ => Finset.sup_le fun i _ => ?_
  rw [Win.slope_one (w := Pack.window J R s j i) rfl]
  refine ((Pack.window J R s j i).read_le_tap M le_rfl).trans ?_
  refine Read.le_iff.mpr fun W z hz => ?_
  exact World.sees_tap.mpr ⟨hz.assigns,(World.sees_tap.mp hz).2.map
    (fun _ => (Pack.window J R s j i).x)⟩

theorem leaf (ht : 0 ≤ t) (hh : t ≤ H) :
    (warmed (Pack.raw J R s a Z H) M t).UB ((Pack.raw J R s a Z H).base.read M)
      (Asymptotic.const M.U (rent J R a Z H t)) := by
  let D : Read M.series (fun _ => Env.atom J R.α) := Read.tap (up t) (fun _ => id)
  have hd := Fresh.single M.series t (B := Env.atom J R.α) (g := id) Env.typed_atom ht
  have hb : Read.tap (up t) (fun _ => R.sig) ≤ D := by
    refine Read.le_iff.mpr fun W z hz => ?_
    exact World.sees_tap.mpr ⟨hz.assigns,(World.sees_tap.mp hz).2.map (fun _ => R.sig)⟩
  have ha := ((mark J R s a Z M hh).sup_right D)
  rw [sup_eq_right.mpr (low J R s a Z M t)] at ha
  rw [warmed,Pack.all,Test.read_add,rent,add_comm (J.mass*t*_),map_add]
  change ((Test.read M (0 : Test K (Env.atom J R.α)) ⊔ _) ⊔ _).UB
    (Test.read M (0 : Test K (Env.atom J R.α))) _
  rw [Test.read_zero,bot_sup_eq]
  exact (ha.trans hd).mono (sup_le_sup le_rfl hb) le_rfl

end Goldbach.Arithmetic.Plain
end

noncomputable section
namespace Goldbach.Arithmetic.Plain
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField Module WindowPrice Fan Finset
open Real (log)
open scoped Classical BigOperators

variable {K V E : Type} [Field K] [NumberField K] [Finite V] [Fintype E]
  {η t κ : ℝ} {b n : ℕ} {J : Sector} {v : FinPlace K}
  (R : Leaf K b) (S : ℕ → Stage K b) (β : Basis V ℤ (𝓞 K))
  (r : ℕ → Fin b → ℝ) (H ℓ : ℝ)
  (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ)) (Z : E → Band)
  (T : Tree η n J) (a : Path n → E → ℕ) (M : ScaledModel v κ) [M.WindowLaws]

def rise (η : ℝ) (n : ℕ) (t : ℝ) := (1+2*η)^n*t

theorem rise_low (he : 0 ≤ η) (ht : 0 ≤ t) : t ≤ rise η n t :=
  le_mul_of_one_le_left ht (one_le_pow₀ (by linarith))

theorem rise_next (η : ℝ) (n : ℕ) (t : ℝ) :
    rise η n (lift η t) = rise η (n+1) t := by
  rw [rise,rise,lift,pow_succ,mul_assoc]

theorem rise_le (he : η ≤ 1) (hp : 0 ≤ η) (ht : 0 ≤ t) :
    rise η n t ≤ 3^n*t :=
  mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) n) ht

def wages (J : Sector) (R : Leaf K b) (a : Path n → E → ℕ)
    (Z : E → Band) (H t : ℝ) := ∑ i, rent J R (a i) Z H t

set_option maxHeartbeats 1000000 in
theorem tree (ht : 0 ≤ t) (hh : rise η n t ≤ H) :
    (warmed (assemble R S β r H ℓ s Z T a) M t).UB
      ((assemble R S β r H ℓ s Z T a).base.read M)
      (Asymptotic.const M.U (wages J R a Z H (rise η n t))) := by
  induction T generalizing t with
  | @leaf J _ =>
    rw [assemble,wages,sum_eq_single_of_mem (default : Path 0) (mem_univ _)
      (fun i _ hi => (hi (Subsingleton.elim ..)).elim)]
    simp only [rise,pow_zero,one_mul] at hh ⊢
    exact leaf J R s (a default) Z M ht hh
  | @join n g he u v ih ik =>
    subst η
    have hm := lift_nonneg g.pos.le ht
    have hs : rise g.η n (lift g.η t) ≤ H := (rise_next ..).trans_le hh
    have hl := ih (a ∘ addBit false) hm hs
    have hr := ik (a ∘ addBit true) hm hs
    rw [assemble]
    have h := grow M _ _ (S n) β (r n) H ℓ ht ((rise_low g.pos.le ht).trans hh) hl hr
    rw [wages,split_paths]
    simpa only [wages,rent,Function.comp_apply,rise_next,g.mass_left,g.mass_mid,g.mass_right] using h

def bands (a : Path n → E → ℕ) (Z : E → Band) := ∑ i, weight (a i) Z

def price (J : Sector) (R : Leaf K b) (a : Path n → E → ℕ)
    (Z : E → Band) (H h t η : ℝ) (p : ℕ) :=
  J.mass*(rise η n t)*((2:ℝ)^n*log (Nat.card R.α)) +
    J.mass*b*bands a Z*(H-rise η n t) +
    J.mass*(h-t)*log (Nat.card (Fin b → ModO K p))

theorem wages_eq (t : ℝ) :
    wages J R a Z H t = J.mass*t*((2:ℝ)^n * log (Nat.card R.α)) +
      J.mass*b*bands a Z*(H-t) := by
  simp only [wages,rent,bands,sum_add_distrib,sum_const,card_univ,Fan.cardinal,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,← Finset.sum_mul,← Finset.mul_sum]
  ring

set_option maxHeartbeats 580000 in
theorem model (p : ℕ) [NeZero p] {h : ℝ}
    (ht : 0 ≤ t) (hh : t ≤ h) (hH : rise η n t ≤ H) :
    let P := assemble R S β r H ℓ s Z T a
    ((assay P p h t).read M).UB (P.base.read M)
      (Asymptotic.const M.U (price J R a Z H h t η p)) := by
  intro P
  rw [price,← wages_eq,add_comm,map_add]
  exact (add_prior P M p hh).trans (tree R S β r H ℓ s Z T a M ht hH)

theorem quote_at {B : TestPrice K} (hb : B.At v κ)
    (p : ℕ) [NeZero p] {h : ℝ} (ht : 0 ≤ t) (hh : t ≤ h) (hH : rise η n t ≤ H) :
    let P := assemble R S β r H ℓ s Z T a
    B.cost (assay P p h t) - B.cost P.base ≤ price J R a Z H h t η p := by
  let _ : Profiles := @profiles (@bose Cone.costs)
  intro P
  refine hb.le ((TestPrice.Aff.cost (assay P p h t)).sub (.cost P.base))
    (.const (price J R a Z H h t η p)) fun L => ?_
  rw [← Asymptotic.const_le (u := L.U),map_sub,L.const_testPrice,L.const_testPrice,
    sub_le_iff_le_add,add_comm]
  exact (model R S β r H ℓ s Z T a L p ht hh hH).cost

theorem cold (Ξ : PriceSystem K)
    (p : ℕ) [NeZero p] {h : ℝ} (ht : 0 ≤ t) (hh : t ≤ h) (hH : rise η n t ≤ H) :
    let P := assemble R S β r H ℓ s Z T a
    Ξ.C.cost (assay P p h t) - Ξ.C.cost P.base ≤ price J R a Z H h t η p :=
  quote_at R S β r H ℓ s Z T a Ξ.C_transfer p ht hh hH

end Goldbach.Arithmetic.Plain
end

noncomputable section
namespace Goldbach.Arithmetic.Plain
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open ProbeCalculus Cone NumberField Module WindowPrice Fan Finset
open Real (log)
open scoped Classical BigOperators

variable {K V E : Type} [Field K] [NumberField K] [Finite V] [Fintype E]
  {η h t κ : ℝ} {b n : ℕ} {J : Sector} {v : FinPlace K}
  (R : Leaf K b) (S : ℕ → Stage K b) (β : Basis V ℤ (𝓞 K))
  (r : ℕ → Fin b → ℝ) (H ℓ : ℝ)
  (s : E → Period.Band Gal(K/ℚ)) (Z : E → Band) (T : Tree η n J) (a : Path n → E → ℕ)

def cost (R : Leaf K b) (n : ℕ) := (finrank ℚ K:ℝ)*2^n*R.width

def slope (K : Type) [Field K] [NumberField K] (p : ℕ) : ℝ :=
  finrank ℚ K * log p

theorem log_all (hb : 0 < b) (n : ℕ) :
    (2:ℝ)^n * log (Nat.card R.α) = b * cost R n := by
  have h₁ : 0 < (b:ℝ) := by exact_mod_cast hb
  have h₂ : 0 < (finrank ℚ K:ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  rw [Nat.card_eq_fintype_card,cost,Leaf.width]
  field_simp

theorem log_mod (K : Type) [Field K] [NumberField K] (p b : ℕ) :
    log (Nat.card (Fin b → ModO K p)) = b * slope K p := by
  rw [Nat.card_fun,Nat.card_fin,ModO.card,Nat.cast_pow,Nat.cast_pow,
    Real.log_pow,Real.log_pow,slope]

theorem price_eq (H h t η : ℝ) (p : ℕ) (hb : 0 < b) :
    price J R a Z H h t η p =
      J.mass*b*(H*bands a Z + h*slope K p +
        rise η n t * (cost R n - bands a Z) - t*slope K p) := by
  rw [price,log_all R hb,log_mod]
  ring

theorem piece (a : E → ℕ) (ha : ∀ i, a i ≤ 1) (i : E)
    (hz : (s i).lo < (s i).hi → log ((s i).hi/(s i).lo) ≤ (Z i).len) :
    (withOrders s a i).width ≤ if 0 < live s a i then (Z i).len else 0 := by
  change (a i:ℝ) * log ((s i).hi/(s i).lo) ≤ _
  rcases (s i).ordered.eq_or_lt with he|he
  · simp [live,he,div_self (show (s i).hi ≠ 0 by rw [← he]; exact (s i).pos.ne')]
  by_cases h : a i = 0
  · simp [h,live,he]
  · have ht : a i = 1 := by have := ha i; omega
    simpa only [live,he,ite_true,ht,Nat.cast_one,one_mul,one_pos] using hz he

theorem covered (ha : ∀ j i, a j i ≤ 1)
    (hz : ∀ i, (s i).lo < (s i).hi → log ((s i).hi/(s i).lo) ≤ (Z i).len) :
    width (withOrders s (∑ j, a j)) ≤ bands (live s ∘ a) Z := by
  have he : width (withOrders s (∑ j, a j)) = ∑ j, width (withOrders s (a j)) := by
    simp only [Period.Family.width,Period.Band.width,withOrders,Finset.sum_apply,
      Nat.cast_sum,Finset.sum_mul]
    exact Finset.sum_comm
  rw [he,bands]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [weight,sum_filter]
  exact Finset.sum_le_sum fun i _ => piece s Z (a j) (ha j) i (hz i)

theorem wide (g : Stretch η) (n : ℕ) (hk : 0 < κ) (i : E)
    (hi : (s i).lo < (s i).hi) :
    log ((s i).hi/(s i).lo) ≤ (windows s g n hk i).len := by
  rw [windows,g.length,Band.len_scale]
  have he : 0 ≤ log ((1+η)/(1-η)) :=
    Real.log_nonneg ((one_le_div (sub_pos.mpr g.lt)).mpr (by linarith [g.pos]))
  have h : (actualBand s i).len = log ((s i).hi/(s i).lo) := by
    simp [actualBand,hi,Band.len]
  rw [h]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) he)

def forecast (C L W H h t y : ℝ) := H*W + h*L + t*(C-L) + (y-t)*C

theorem compare (p : ℕ) (hb : 0 < b) (ht : 0 ≤ t) (he : 0 ≤ η) {c : ℝ}
    (hc : cost R n ≤ c + bands a Z) :
    price J R a Z H h t η p ≤ J.mass*b*forecast c (slope K p) (bands a Z)
      H h t (rise η n t) := by
  rw [price_eq R Z a H h t η p hb,forecast]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg J.mass_pos.le (Nat.cast_nonneg _))
  have hr : 0 ≤ rise η n t := ht.trans (rise_low he ht)
  linarith only [mul_le_mul_of_nonneg_left hc hr]

set_option maxHeartbeats 740000 in
theorem common {B : TestPrice K} (hB : B.At v κ)
    (p : ℕ) [NeZero p] (hb : 0 < b) (ht : 0 ≤ t) (hh : t ≤ h)
    (hp : 0 ≤ η) (he : η ≤ 1) (hH : 3^n*h ≤ H)
    (ha : ∀ j i, a j i ≤ 1)
    (hz : ∀ i, (s i).lo < (s i).hi → log ((s i).hi/(s i).lo) ≤ (Z i).len)
    {c : ℝ} (hc : cost R n ≤ c + width (withOrders s (∑ j, a j))) :
    let P := assemble R S β r H ℓ s Z T (live s ∘ a)
    B.cost (assay P p h t) - B.cost P.base ≤
      J.mass*b*forecast c (slope K p) (bands (live s ∘ a) Z) H h t (rise η n t) := by
  have hh' := (rise_le (n := n) he hp ht).trans
    ((mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 3^n)).trans hH)
  exact (quote_at R S β r H ℓ s Z T _ hB p ht hh hh').trans
    (compare R H Z _ p hb ht hp (hc.trans (add_le_add le_rfl (covered s Z a ha hz))))

end Goldbach.Arithmetic.Plain
end

noncomputable section
namespace Goldbach.Arithmetic.Plain
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open ProbeCalculus Cone NumberField Module WindowPrice Fan Finset Width
open Real (log)
open scoped Classical BigOperators

variable {K E : Type} [Field K] [NumberField K] [Fintype E]
  {η h t κ : ℝ} {b n : ℕ} {J : Sector} {v v₀ : FinPlace K}

theorem loss_factor (hp : 0 ≤ η) (hn : 4*(n:ℝ)*η ≤ 1) :
    (1+2*η)^n ≤ 1+4*(n:ℝ)*η := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ] at hn ⊢
    have hh : 4*(n:ℝ)*η ≤ 1 := by linarith
    rw [pow_succ]
    refine (mul_le_mul_of_nonneg_right (ih hh) (by positivity : 0 ≤ 1+2*η)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hh hp]

def target (C L W H h t : ℝ) := H*W + h*L + t*(C-L)

theorem forecast_le {C L W H : ℝ} (hp : 0 ≤ η) (ht : 0 ≤ t)
    (hn : 4*(n:ℝ)*η ≤ 1) (hc : 0 ≤ C) :
    forecast C L W H h t (rise η n t) ≤
      target C L W H h t + 4*n*η*t*C := by
  unfold forecast target rise
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hc)
  linarith only [mul_le_mul_of_nonneg_right (loss_factor hp hn) ht]

variable {D l k : ℕ} [NeZero (D^l)] [NeZero (Purse.modulus D l k)]
  (A : Shape v₀ D b) (β : Basis (K →+* ℂ) ℤ (𝓞 K))

def capacity (v₀ : FinPlace K) (D l k : ℕ) : ℝ :=
  log (Nat.card (Purse.Q v₀ (Purse.modulus D l k) k))

theorem capacity_nonneg (v₀ : FinPlace K) (D l k : ℕ) :
    0 ≤ capacity v₀ D l k := by
  unfold capacity
  rcases Nat.eq_zero_or_pos (Nat.card (Purse.Q v₀ (Purse.modulus D l k) k)) with he|he
  · simp [he]
  exact Real.log_nonneg (by exact_mod_cast he)

theorem cost_exact (R : Leaf K b) (hb : 0 < b) {x : ℝ}
    (hr : R.width = (Launch.leaf A β l).width + x) :
    cost R (k+1) = capacity v₀ D l k + finrank ℚ K * (2:ℝ)^(k+1)*x := by
  rw [cost,hr,capacity,Purse.amount A β l k hb,mul_add]

set_option maxHeartbeats 820000 in
theorem full (R : Leaf K b) (S : ℕ → Stage K b) (r : ℕ → Fin b → ℝ) (H ℓ : ℝ)
    (s : E → Period.Band Gal(K/ℚ)) (T : Tree η (k+1) J) (a : Path (k+1) → E → ℕ)
    {B : TestPrice K} (hB : B.At v κ)
    (p : ℕ) [NeZero p] (hb : 0 < b) (ht : 0 ≤ t) (hh : t ≤ h)
    (g : Stretch η) (hk : 0 < κ) (hH : 3^(k+1)*h ≤ H)
    (hn : 4*((k+1:ℕ):ℝ)*η ≤ 1) (ha : ∀ j i, a j i ≤ 1)
    {x : ℝ} (hr : R.width = (Launch.leaf A β l).width + x)
    (hw : finrank ℚ K * (2:ℝ)^(k+1)*x ≤ width (withOrders s (∑ j, a j))) :
    let Z := windows s g (k+1) hk
    let P := assemble R S β r H ℓ s Z T (live s ∘ a)
    let C := capacity v₀ D l k
    B.cost (assay P p h t) - B.cost P.base ≤
      J.mass*b*(target C (slope K p) (bands (live s ∘ a) Z) H h t +
        4*((k+1:ℕ):ℝ)*η*t*C) := by
  intro Z P C
  have hc : cost R (k+1) ≤ C + width (withOrders s (∑ j, a j)) := by
    rw [cost_exact (k := k) A β R hb hr]
    exact add_le_add le_rfl hw
  refine (common R S β r H ℓ s Z T a hB p hb ht hh g.pos.le g.lt.le hH ha
    (wide s g (k+1) hk) hc).trans ?_
  exact mul_le_mul_of_nonneg_left (forecast_le g.pos.le ht hn (capacity_nonneg v₀ D l k))
    (mul_nonneg J.mass_pos.le (Nat.cast_nonneg _))

end Goldbach.Arithmetic.Plain
end
end FileGBPlain
