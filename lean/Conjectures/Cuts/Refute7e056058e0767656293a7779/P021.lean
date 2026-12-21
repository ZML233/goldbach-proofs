import Conjectures.Cuts.Refute7e056058e0767656293a7779.P001

noncomputable section
open scoped Classical
open Finset Filter
namespace R3

/- Section 6 of Alweiss, Hexagon 2612.02598v2. The first density is on O.
The second density is normalized over the other positions. -/
structure StarInput (p : ℕ) (χ : ℝ) (I V : Type) [Fintype I] [DecidableEq I] [Fintype V] where
  O : Finset I
  old : Finset (Finset I)
  mix : Finset (Finset I)
  π : I → Prob V
  T : Prob (I → V)
  good : (I → V) → Prop
  tO : (I → V) → ℝ
  R : (I → V) → ℝ
  H : Fac I V
  U : Fac I V
  L : Finset I → ℝ
  a : I → ℝ
  size : Fintype.card I ≤ scN p 3
  edges : ∀ e ∈ old ∪ mix, e.card = 2
  sep : Disjoint old mix
  base : pairs O ⊆ old
  incident : ∀ e ∈ mix, ∃ i ∈ O, i ∈ e
  boundedH : BoundedFac H old (sc p 400)
  boundedU : BoundedFac U mix (sc p 400)
  limits : ∀ e ∈ mix, 0 ≤ L e ∧ L e ≤ sc p 240
  coeff : ∀ i, Real.exp (-sc p 10) ≤ a i ∧ a i ≤ 1
  small : (sc p 162)⁻¹ ^ 2 ≤ χ ∧ χ ≤ (sc p 142)⁻¹ ^ 2
  mass : 1 - χ ≤ T.mass good
  source : ∀ x, T.w x = (Prob.pi π).w x * tO x * R x
  tdep : Depends O tO
  tnn : ∀ x, 0 ≤ tO x
  rnn : ∀ x, 0 ≤ R x
  rnorm : ∀ g : (I → V) → ℝ, Depends O g →
    (Prob.pi π).avg (fun x => g x * R x) = (Prob.pi π).avg g
  core : (Prob.pi π).avg (kg H O) ≤ 2
  tbound : ∀ x, good x → tO x ≤ Real.exp (sc p 165) * kg H O x
  rbound : ∀ x, good x →
    R x ≤ Real.exp (sc p 242) * mulF H (old \ pairs O) x
  ubound : ∀ e ∈ mix, ∀ x, good x → U e x ≤ Real.exp (L e + sc p 165)
  isolate : ∀ i ∈ O, ∃ W : (I → V) → ℝ, Depends (univ.erase i) W ∧
    (∀ x, 0 ≤ W x) ∧
    (∀ g : (I → V) → ℝ, Depends O g → (∀ x, 0 ≤ g x) →
      (Prob.pi π).avg (fun x => g x * W x) ≤ 4 * (Prob.pi π).avg g) ∧
    ∀ x, good x →
      R x ≤ Real.exp (sc p 167) * mulF U (mix.filter (fun e => i ∈ e)) x * W x
  powers : ∀ i ∈ O, ∀ e ∈ mix, i ∈ e → ∀ e' ∈ mix, i ∈ e' → e' ≠ e →
    RectPower π U e' (fun j => a j / sc p 680) 4

variable {p : ℕ} {χ : ℝ} {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]

def starKernel (Q : Prob (I → V)) : Fac I V :=
  fun e x => Q.within e x / (Prob.pi Q.marg).within e x

structure StarOutput (S : StarInput p χ I V) (B : PathBundle I V) : Prop where
  masks : B.Masks (S.old ∪ S.mix)
  dom : B.Dom S.T (S.old ∪ S.mix)
  lower : 1-4*χ ≤ B.wsum
  support : ∀ z x, 0 < (B.Q z).w x → S.good x
  prob : ∀ z, Real.exp (-(sc p 660 * Real.exp (sc p 10))) ≤ B.w z
  marginal : ∀ z i, ((B.Q z).marg i).dom (sc p 660 / S.a i) (S.π i)
  cap : ∀ z, (B.Q z).dom (sc p 420) (Prob.pi (B.Q z).marg)
  power : ∀ z, ∀ e ∈ S.old ∪ S.mix,
    PairPower (B.Q z) e (fun i => S.a i / sc p 610) (1+1/(10*sc p 175))
  ku : ∀ z, ∀ e ∈ S.old ∪ S.mix,
    KU (B.Q z).marg (starKernel (B.Q z)) e (1+1/sc p 175) (sc p 600)
  mixed : ∀ z, ∀ e ∈ S.mix,
    (B.Q z).avg (fun x => max 0
      (Real.log (starKernel (B.Q z) e x) - (S.L e + sc p 220))) ≤ 1/sc p 175
  prior : ∀ z, (B.Q z).avg (fun x => max 0
      ((∑ e ∈ S.old, max 0 (Real.log (starKernel (B.Q z) e x))) -
       (Real.log (mulF S.H S.old x) + sc p 250))) ≤ 1/sc p 175

end R3

end

/-! Independent groups of coordinates under a finite product law. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Prob
variable {G V J : Type} [Fintype G] [DecidableEq G] [Fintype V]

theorem avg_pi_disjoint (π : G → Prob V) {A B : Finset G} (hd : Disjoint A B)
    {f g : (G → V) → ℝ} (hf : Depends A f) (hg : Depends B g) :
    (Prob.pi π).avg (fun y => f y * g y) = (Prob.pi π).avg f * (Prob.pi π).avg g := by
  have h1 (x y : G → V) : f (splice A x y) = f x :=
    hf _ _ fun i hi => by simp [splice,hi]
  have h2 (x y : G → V) : g (splice A x y) = g y :=
    hg _ _ fun i hi => by
      have hn : i ∉ A := fun ha => Finset.disjoint_left.mp hd ha hi
      simp [splice,hn]
  rw [← avg_pi_splice π A (fun y => f y * g y)]
  simp only [h1,h2,avg_const_mul,avg_mul]

theorem avg_pi_blocks_finset (π : G → Prob V) (T : Finset J) (D : J → Finset G)
    (hd : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (D i) (D j))
    (f : J → (G → V) → ℝ) (hf : ∀ j ∈ T, Depends (D j) (f j)) :
    (Prob.pi π).avg (fun y => ∏ j ∈ T, f j y) = ∏ j ∈ T, (Prob.pi π).avg (f j) := by
  induction T using Finset.induction_on with
  | empty => simp [avg_one]
  | @insert j T hj ih =>
    have hdis : Disjoint (D j) (T.biUnion D) := by
      refine Finset.disjoint_left.mpr fun x hx h => ?_
      obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp h
      exact Finset.disjoint_left.mp
        (hd _ (mem_insert_self ..) i (mem_insert_of_mem hi)
          (ne_of_mem_of_not_mem hi hj).symm) hx hxi
    have hm : Depends (T.biUnion D) (fun y => ∏ i ∈ T, f i y) := by
      intro x y h
      exact prod_congr rfl fun i hi => hf _ (mem_insert_of_mem hi) x y
        (fun k hk => h k (mem_biUnion.mpr ⟨i,hi,hk⟩))
    simp only [prod_insert hj]
    rw [avg_pi_disjoint π hdis (hf j (mem_insert_self ..)) hm,
      ih (fun i hi k hk => hd i (mem_insert_of_mem hi) k (mem_insert_of_mem hk))
        (fun i hi => hf _ (mem_insert_of_mem hi))]

theorem avg_pi_blocks [Fintype J] (π : G → Prob V) (D : J → Finset G)
    (hd : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (f : J → (G → V) → ℝ) (hf : ∀ j, Depends (D j) (f j)) :
    (Prob.pi π).avg (fun y => ∏ j, f j y) = ∏ j, (Prob.pi π).avg (f j) :=
  avg_pi_blocks_finset π univ D (fun i _ j _ => hd i j) f (fun j _ => hf j)

end R3.Prob

end

/-! Pulling the tests from a joint star to the coordinates of one block. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Transfer
variable {G I V : Type} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
    [Fintype V]

private theorem proj_ext {X : Type} [Fintype X] {P Q : Prob X} (h : ∀ x, P.w x = Q.w x) :
    P = Q := by
  cases P
  cases Q
  congr 1
  exact funext h

theorem project_marg (Q : Prob (G → V)) (σ : I → G) (i : I) :
    (Q.map (fun x => x ∘ σ)).marg i = Q.marg (σ i) := by
  apply proj_ext
  intro v
  rw [Prob.marg,Prob.marg,Prob.map_w,Prob.map_w]
  unfold Prob.mass
  rw [Prob.avg_map]
  rfl

theorem project_within (Q : Prob (G → V)) (σ : I → G) (e : Finset I) (x : G → V) :
    (Q.map (fun y => y ∘ σ)).within e (x ∘ σ) = Q.within (e.image σ) x := by
  unfold Prob.within Prob.mass
  rw [Prob.avg_map]
  simp only [Finset.forall_mem_image,Function.comp_apply]
  congr 1
  funext z
  split_ifs <;> rfl

omit [DecidableEq G] [Fintype G] in
private theorem proj_univ (P : Prob (I → V)) (x : I → V) : P.within univ x = P.w x := by
  have he (y : I → V) : (∀ i ∈ univ, y i = x i) ↔ y = x :=
    ⟨fun h => funext fun i => h i (mem_univ i),fun h _ _ => by rw [h]⟩
  simp only [Prob.within,Prob.mass,he]
  simp [Prob.avg]

variable [Nonempty V]

theorem project_pi (π : G → Prob V) (σ : I → G) (hs : Function.Injective σ) :
    (Prob.pi π).map (fun x => x ∘ σ) = Prob.pi (π ∘ σ) := by
  apply proj_ext
  intro y
  obtain ⟨v⟩ := ‹Nonempty V›
  let x := Function.extend σ y (fun _ => v)
  have he : x ∘ σ = y := funext fun i => hs.extend_apply y (fun _ => v) i
  rw [← proj_univ _ y, ← he, project_within, Prob.within_pi, prod_image hs.injOn]
  rfl

omit [Nonempty V] in
theorem project_kernel (Q : Prob (G → V)) (σ : I → G) (hs : Function.Injective σ)
    (e : Finset I) (x : G → V) :
    kernel (Q.map (fun y => y ∘ σ)) e (x ∘ σ) = starKernel Q (e.image σ) x := by
  rw [kernel,starKernel,project_within,Prob.within_pi,prod_image hs.injOn]
  simp only [project_marg,Function.comp_apply]

theorem project_ku (Q : Prob (G → V)) (σ : I → G) (hs : Function.Injective σ)
    (e : Finset I) {lam H : ℝ} (hk : KU Q.marg (starKernel Q) (e.image σ) lam H) :
    let P := Q.map (fun x => x ∘ σ)
    KU P.marg (kernel P) e lam H := by
  intro P f hf
  let g : G → V → ℝ := Function.extend σ f (fun _ _ => 1)
  have hg (i : I) : g (σ i) = f i := hs.extend_apply _ _ i
  have hu : ∀ j ∈ e.image σ, Mask (g j) := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    rw [hg]
    exact hf i hi
  have hν : P.marg = Q.marg ∘ σ := funext (project_marg Q σ)
  rw [hν,← project_pi _ _ hs,Prob.avg_map]
  have h := hk g hu
  simp only [maskOne,prod_image hs.injOn,hg] at h
  simpa only [P,project_kernel Q σ hs,maskOne,Function.comp_apply] using h

theorem projection (Q : Prob (G → V)) (σ : I → G) (hs : Function.Injective σ) :
    let P := Q.map (fun x => x ∘ σ)
    (∀ i, P.marg i = Q.marg (σ i)) ∧
    (∀ C : ℝ, Q.dom C (Prob.pi Q.marg) → P.dom C (Prob.pi P.marg)) ∧
    ∀ e : Finset I, e.card = 2 →
      (∀ d : G → ℝ, ∀ c : ℝ, PairPower Q (e.image σ) d c → PairPower P e (d ∘ σ) c) ∧
      (∀ lam H : ℝ, KU Q.marg (starKernel Q) (e.image σ) lam H →
        KU P.marg (kernel P) e lam H) ∧
      (∀ f : ℝ → ℝ, P.avg (fun x => f (kernel P e x)) =
        Q.avg (fun x => f (starKernel Q (e.image σ) x))) := by
  intro P
  refine ⟨project_marg Q σ,?_,?_⟩
  · intro C h y
    have hν : P.marg = Q.marg ∘ σ := funext (project_marg Q σ)
    rw [hν,← project_pi _ _ hs]
    change (Q.map _).w y ≤ _
    rw [Prob.map_w,Prob.map_w]
    unfold Prob.mass
    rw [← Prob.avg_const_mul]
    unfold Prob.avg
    refine sum_le_sum fun x _ => ?_
    dsimp only
    split
    · simpa only [mul_one,one_mul,mul_comm] using h x
    · simp
  · intro e _
    refine ⟨?_,fun _ _ => project_ku Q σ hs e,?_⟩
    · intro d c h i j hij he A B
      have he' : e.image σ = {σ i,σ j} := by rw [he]; simp
      have h' := h _ _ (hs.ne hij) he' A B
      simp only [P,project_marg,Prob.mass,Prob.avg_map,Function.comp_apply]
      exact h'
    · intro f
      unfold P
      rw [Prob.avg_map]
      simp only [project_kernel Q σ hs]

end R3.Transfer

end

/-! A separating family in a nonnegative product. The outside pieces
meet the visible positions on at most two coordinates each (§7). -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Transfer

variable {I G V : Type} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  [Fintype V]

structure Outside (P : Prob (G → V)) (E : Finset (Finset G)) (σ : I → G)
    (active : Finset I) (J : Type) [Fintype J] where
  inj : Function.Injective σ
  π : G → Prob V
  D : J → Finset G
  port : J → Finset G
  internal : (G → V) → ℝ
  sideFactor : J → (G → V) → ℝ
  disj : ∀ j, Disjoint (univ.image σ) (D j)
  distinct : ∀ i j, i ≠ j → Disjoint (D i) (D j)
  cover : ∀ v : G, v ∈ univ.image σ ∨ ∃ j, v ∈ D j
  port_sub : ∀ j, port j ⊆ univ.image σ
  port_size : ∀ j, (port j).card ≤ 2
  i_dep : Depends (univ.image σ) internal
  i_nn : ∀ x, 0 ≤ internal x
  e_dep : ∀ j, Depends (D j ∪ port j) (sideFactor j)
  e_nn : ∀ j x, 0 ≤ sideFactor j x
  factor : ∀ x, P.w x = (Prob.pi π).w x * internal x * ∏ j, sideFactor j x
  edges : ∀ e ∈ E, e.card = 2 ∧
    (e ⊆ univ.image σ ∨ ∃ j, e ⊆ D j ∪ port j)
  fixed : ∀ i ∉ active, ∀ x z, 0 < P.w x → 0 < P.w z → x (σ i) = z (σ i)

def visible (S O : Finset I) := insert O (Fitting.scopes O ((pairs S).filter (fun e => ¬e ⊆ O)))

end R3.Transfer

end

/-!
The conditional densities used in the star experiment of §6 of
Hexagon 2612.02598v2. All functions here are on the full product space.
-/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3

variable {I V J : Type} [Fintype I] [DecidableEq I] [Fintype V] [Fintype J]
variable {π : I → Prob V} {O : Finset I} {X : I} {Y : J → I} {D : J → Finset I}

def fibreAvg (π : I → Prob V) (S : Finset I) (f : (I → V) → ℝ) (x : I → V) :=
  (Prob.pi π).avg (fun y => f (splice S y x))

structure StarFibres (π : I → Prob V) (O : Finset I) (X : I) (Y : J → I)
    (D : J → Finset I) where
  xout : X ∉ O
  old : ∀ j, Y j ∈ O
  inj : Function.Injective Y
  priv : ∀ j, Disjoint (D j) (insert X O)
  sep : ∀ j k, j ≠ k → Disjoint (D j) (D k)
  tX : (I → V) → ℝ
  tB : J → (I → V) → ℝ
  dx : Depends (insert X O) tX
  db : ∀ j, Depends (insert X (insert (Y j) (D j))) (tB j)
  nx : ∀ x, 0 ≤ tX x
  nb : ∀ j x, 0 ≤ tB j x
  ux : ∀ x, fibreAvg π {X} tX x = 1
  ub : ∀ j x, fibreAvg π (D j) (tB j) x = 1

namespace StarFibres
variable (S : StarFibres π O X Y D)

def R (x : I → V) : ℝ := S.tX x * ∏ j, S.tB j x

lemma rnn (x : I → V) : 0 ≤ S.R x :=
  mul_nonneg (S.nx x) (prod_nonneg fun j _ => S.nb j x)

variable {p : ℕ} {G : (I → V) → Prop}
variable {U : I → (I → V) → ℝ} {H : J → (I → V) → ℝ}

structure Covers (p : ℕ) (G : (I → V) → Prop) (U : I → (I → V) → ℝ)
    (H : J → (I → V) → ℝ) (A : I → (I → V) → ℝ) : Prop where
  du : ∀ i ∈ O, Depends (insert X (O.erase i)) (U i)
  nu : ∀ i ∈ O, ∀ x, 0 ≤ U i x
  uh : ∀ i ∈ O, ∀ x, G x → fibreAvg π {X} (U i) x ≤ 2
  dh : ∀ j, Depends (insert X (D j)) (H j)
  nh : ∀ j x, 0 ≤ H j x
  hh : ∀ j x, G x → fibreAvg π (D j) (H j) x ≤ 2
  na : ∀ i ∈ O, ∀ x, 0 ≤ A i x
  left : ∀ i ∈ O, (∀ j, Y j ≠ i) → ∀ x, G x →
    S.tX x ≤ Real.exp (sc p 167) * A i x * U i x
  right : ∀ j x, G x →
    S.tX x * S.tB j x ≤ Real.exp (sc p 167) * A (Y j) x * U (Y j) x * H j x

private def Free (A : Finset I) (f : (I → V) → ℝ) :=
  ∀ x y, f (splice A y x) = f x

omit [Fintype I] [Fintype V] in
private lemma free_of {Z A : Finset I} {f : (I → V) → ℝ}
    (hf : Depends Z f) (ha : Disjoint A Z) : Free A f := by
  intro x y
  exact hf _ _ fun i hi => by simp [splice, disjoint_right.mp ha hi]

omit [Fintype I] [Fintype V] in
private lemma free_mul {A : Finset I} {f g : (I → V) → ℝ}
    (hf : Free A f) (hg : Free A g) : Free A (fun x => f x * g x) := by
  intro x y
  dsimp only
  rw [hf x y,hg x y]

private lemma average (A : Finset I) {g : (I → V) → ℝ} (hg : Free A g)
    (π : I → Prob V) (f : (I → V) → ℝ) :
    (Prob.pi π).avg (fun x => g x * f x) =
      (Prob.pi π).avg (fun x => g x * fibreAvg π A f x) := by
  rw [← Prob.avg_pi_splice π A (fun x => g x * f x)]
  rw [Prob.avg_comm _ _ (fun y x => g (splice A y x) * f (splice A y x))]
  simp only [hg _ _, Prob.avg_const_mul, fibreAvg]

private lemma average_one (A : Finset I) {g : (I → V) → ℝ} (hg : Free A g)
    {f : (I → V) → ℝ} (h : ∀ x, fibreAvg π A f x = 1) :
    (Prob.pi π).avg (fun x => g x * f x) = (Prob.pi π).avg g := by
  rw [average A hg π]
  simp only [h,mul_one]

omit [Fintype J] in
private lemma db_free {j k : J} (h : j ≠ k) : Free (D j) (S.tB k) := by
  apply free_of (S.db k)
  refine disjoint_left.mpr fun i hi hi' => ?_
  rcases mem_insert.mp hi' with rfl|hi'
  · exact disjoint_left.mp (S.priv j) hi (mem_insert_self ..)
  rcases mem_insert.mp hi' with rfl|hi'
  · exact disjoint_left.mp (S.priv j) hi (mem_insert_of_mem (S.old k))
  exact disjoint_left.mp (S.sep j k h) hi hi'

omit [Fintype J] in
private lemma integrate (T : Finset J) (g : (I → V) → ℝ) (hg : ∀ j ∈ T, Free (D j) g) :
    (Prob.pi π).avg (fun x => g x * ∏ j ∈ T, S.tB j x) = (Prob.pi π).avg g := by
  induction T using Finset.induction with
  | empty => simp
  | @insert j T hj ih =>
    have h : Free (D j) (fun x => g x * ∏ k ∈ T, S.tB k x) := by
      apply free_mul (hg _ (mem_insert_self ..))
      intro x y
      exact prod_congr rfl fun k hk => S.db_free (by rintro rfl; contradiction) x y
    have he (x : I → V) :
        g x * ∏ k ∈ insert j T, S.tB k x = (g x * ∏ k ∈ T, S.tB k x) * S.tB j x := by
      rw [prod_insert hj]
      ring
    simp only [he]
    exact (average_one _ h (S.ub j)).trans (ih fun k hk => hg _ (mem_insert_of_mem hk))

lemma central (g : (I → V) → ℝ) (hg : Depends (insert X O) g) :
    (Prob.pi π).avg (fun x => g x * S.R x) =
      (Prob.pi π).avg (fun x => g x * S.tX x) := by
  simp only [R, ← mul_assoc]
  exact S.integrate _ _ fun j _ => free_mul (free_of hg (S.priv j)) (free_of S.dx (S.priv j))

lemma leaf (j : J) (g : (I → V) → ℝ) (hg : Depends ((insert X O) ∪ D j) g) :
    (Prob.pi π).avg (fun x => g x * S.R x) =
      (Prob.pi π).avg (fun x => g x * (S.tX x * S.tB j x)) := by
  have he (x : I → V) : g x * S.R x =
      (g x * (S.tX x * S.tB j x)) * (∏ k ∈ univ.erase j, S.tB k x) := by
    rw [R, ← mul_prod_erase _ _ (mem_univ j)]
    ring
  simp only [he]
  refine S.integrate _ _ fun k hk => ?_
  have h := (mem_erase.mp hk).1
  exact free_mul (free_of hg (disjoint_union_right.mpr ⟨S.priv k, S.sep k j h⟩))
    (free_mul (free_of S.dx (S.priv k)) (S.db_free h))

lemma rnorm (g : (I → V) → ℝ) (hg : Depends O g) :
    (Prob.pi π).avg (fun x => g x * S.R x) = (Prob.pi π).avg g := by
  refine (S.central g (fun x y h => hg x y fun i hi => h i (mem_insert_of_mem hi))).trans ?_
  exact average_one _ (free_of hg (disjoint_singleton_left.mpr S.xout)) S.ux

private def clip (π : I → Prob V) (Z : Finset I) (f : (I → V) → ℝ) (x : I → V) :=
  if fibreAvg π Z f x ≤ 2 then f x else 0

private lemma clip_nn {Z : Finset I} {f : (I → V) → ℝ}
    (hf : ∀ x, 0 ≤ f x) (x : I → V) : 0 ≤ clip π Z f x := by
  unfold clip
  split
  · exact hf _
  · exact le_rfl

private lemma clip_dep {Z A : Finset I} {f : (I → V) → ℝ}
    (hf : Depends A f) : Depends A (clip π Z f) := by
  intro x y hxy
  have he : fibreAvg π Z f x = fibreAvg π Z f y := by
    unfold fibreAvg
    congr 1
    funext a
    apply hf
    intro i hi
    simp [splice,hxy i hi]
  simp only [clip,he,hf x y hxy]

private lemma clip_le (π : I → Prob V) {Z : Finset I} {g : (I → V) → ℝ}
    (hg : Free Z g) (hn : ∀ x, 0 ≤ g x) (f : (I → V) → ℝ) :
    (Prob.pi π).avg (fun x => g x * clip π Z f x) ≤ 2 * (Prob.pi π).avg g := by
  rw [average Z hg π, mul_comm, ← Prob.avg_mul]
  refine (Prob.pi π).avg_mono fun x => mul_le_mul_of_nonneg_left ?_ (hn x)
  have he (y : I → V) : fibreAvg π Z f (splice Z y x) = fibreAvg π Z f x := by
    unfold fibreAvg
    congr 1
    funext z
    congr 1
    funext i
    by_cases hi : i ∈ Z <;> simp [splice,hi]
  unfold fibreAvg
  simp only [clip,he]
  split
  next h => exact h
  next => rw [Prob.avg_zero]; norm_num

omit [Fintype V] in
private lemma skip_out {Z : Finset I} {i : I} {f : (I → V) → ℝ}
    (h : Depends Z f) (hi : i ∉ Z) : Depends (univ.erase i) f :=
  fun x y hxy => h x y fun k hk => hxy k (mem_erase.mpr
    ⟨by rintro rfl; contradiction, mem_univ _⟩)

omit [Fintype J] in
private lemma private_skip {i : I} (hi : i ∈ O) (j : J) (h : Y j ≠ i) :
    Depends (univ.erase i) (S.tB j) := by
  apply skip_out (S.db j)
  have hX : i ≠ X := by rintro rfl; exact S.xout hi
  have hD : i ∉ D j := disjoint_right.mp (S.priv j) (mem_insert_of_mem hi)
  simp [hX,h.symm,hD]

omit [Fintype V] in
private lemma center_skip {i : I} (hxo : X ∉ O) (hi : i ∈ O) {f : (I → V) → ℝ}
    (hf : Depends (insert X (O.erase i)) f) :
    Depends (univ.erase i) f := by
  apply skip_out hf
  have hX : i ≠ X := by rintro rfl; exact hxo hi
  simp [hX]

omit [Fintype I] in
private lemma erase_sub (i : I) : insert X (O.erase i) ⊆ insert X O :=
  insert_subset_insert X (erase_subset ..)

private lemma mean_left {i : I} (h : Depends (insert X (O.erase i)) (U i))
    (g : (I → V) → ℝ) (hg : Depends O g) (hn : ∀ x, 0 ≤ g x) :
    (Prob.pi π).avg (fun x => g x * (clip π {X} (U i) x * ∏ j, S.tB j x))
      ≤ 4 * (Prob.pi π).avg g := by
  have hU : Depends (insert X (O.erase i)) (clip π {X} (U i)) := clip_dep h
  let f := fun x => g x * clip π {X} (U i) x
  have hd : Depends (insert X O) f := by
    intro x y hxy
    exact congrArg₂ (· * ·) (hg x y (fun _ hk => hxy _ (mem_insert_of_mem hk)))
      (hU x y (fun _ hk => hxy _ (erase_sub _ hk)))
  have he := S.integrate univ f (fun j _ => free_of hd (S.priv j))
  simp only [← mul_assoc]
  apply he.le.trans
  exact (clip_le π (free_of hg (disjoint_singleton_left.mpr S.xout)) hn _).trans
    (mul_le_mul_of_nonneg_right (by norm_num) ((Prob.pi π).avg_nonneg hn))

private lemma mean_right (j : J) (hu : Depends (insert X (O.erase (Y j))) (U (Y j)))
    (nu : ∀ x, 0 ≤ U (Y j) x) (hh : Depends (insert X (D j)) (H j))
    (g : (I → V) → ℝ) (hg : Depends O g) (hn : ∀ x, 0 ≤ g x) :
    (Prob.pi π).avg (fun x => g x * (clip π {X} (U (Y j)) x * clip π (D j) (H j) x *
      ∏ k ∈ univ.erase j, S.tB k x)) ≤ 4 * (Prob.pi π).avg g := by
  let f := fun x => g x * clip π {X} (U (Y j)) x
  let h := clip π (D j) (H j)
  have hU : Depends (insert X (O.erase (Y j))) (clip π {X} (U (Y j))) := clip_dep hu
  have hd : Depends (insert X O) f := by
    intro x y hxy
    exact congrArg₂ (· * ·) (hg x y (fun _ hk => hxy _ (mem_insert_of_mem hk)))
      (hU x y (fun _ hk => hxy _ (erase_sub _ hk)))
  have hD : Depends (insert X (D j)) h := clip_dep hh
  have he := S.integrate (univ.erase j) (fun x => f x * h x) (fun k hk =>
    free_mul (free_of hd (S.priv k)) (free_of hD (disjoint_left.mpr (by
      intro i hi hi'
      rcases mem_insert.mp hi' with rfl|hi'
      · exact disjoint_left.mp (S.priv k) hi (mem_insert_self ..)
      exact disjoint_left.mp (S.sep k j (mem_erase.mp hk).1) hi hi'))))
  simp only [← mul_assoc]
  apply he.le.trans
  have hfn (x : I → V) : 0 ≤ f x := mul_nonneg (hn x) (clip_nn nu _)
  apply (clip_le π (free_of hd (S.priv j)) hfn (H j)).trans
  rw [show (4:ℝ)=2*2 by norm_num,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (clip_le π (free_of hg (disjoint_singleton_left.mpr S.xout)) hn _) (by norm_num)

lemma isolate {A : I → (I → V) → ℝ} (hc : S.Covers p G U H A) :
    ∀ i ∈ O, ∃ W : (I → V) → ℝ, Depends (univ.erase i) W ∧
    (∀ x, 0 ≤ W x) ∧
    (∀ g : (I → V) → ℝ, Depends O g → (∀ x, 0 ≤ g x) →
      (Prob.pi π).avg (fun x => g x * W x) ≤ 4 * (Prob.pi π).avg g) ∧
    ∀ x, G x → S.R x ≤ Real.exp (sc p 167) * A i x * W x := by
  intro i hi
  have hd : Depends (univ.erase i) (clip π {X} (U i)) :=
    center_skip S.xout hi (clip_dep (hc.du _ hi))
  by_cases he : ∃ j, Y j = i
  · obtain ⟨j,rfl⟩ := he
    refine ⟨fun x => clip π {X} (U (Y j)) x * clip π (D j) (H j) x *
      ∏ k ∈ univ.erase j, S.tB k x, ?_, ?_, S.mean_right j (hc.du _ hi) (hc.nu _ hi)
        (hc.dh j), ?_⟩
    · have hj : Y j ∉ insert X (D j) := by
        have hX : Y j ≠ X := by intro h; exact S.xout (h ▸ hi)
        have hD : Y j ∉ D j := disjoint_right.mp (S.priv j) (mem_insert_of_mem hi)
        simp [hX,hD]
      have hd' : Depends (univ.erase (Y j)) (clip π (D j) (H j)) :=
        skip_out (clip_dep (hc.dh j)) hj
      intro x y hxy
      dsimp only
      rw [hd x y hxy,hd' x y hxy]
      exact congrArg (_ * ·) (prod_congr rfl fun k hk =>
        S.private_skip hi k (S.inj.ne (mem_erase.mp hk).1) x y hxy)
    · intro x
      exact mul_nonneg (mul_nonneg (clip_nn (hc.nu _ hi) x) (clip_nn (hc.nh j) x))
        (prod_nonneg fun k _ => S.nb k x)
    · intro x hx
      dsimp only
      rw [R, ← mul_prod_erase _ _ (mem_univ j), clip, clip, ite_eq_left (hc.uh _ hi x hx),
        ite_eq_left (hc.hh j x hx), ← mul_assoc, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hc.right j x hx)
        (prod_nonneg fun k _ => S.nb k x)
  · push Not at he
    refine ⟨fun x => clip π {X} (U i) x * ∏ j, S.tB j x, ?_, ?_, S.mean_left (hc.du _ hi), ?_⟩
    · intro x y hxy
      exact congrArg₂ (· * ·) (hd x y hxy)
        (prod_congr rfl fun j _ => S.private_skip hi j (he j) x y hxy)
    · intro x
      exact mul_nonneg (clip_nn (hc.nu _ hi) x) (prod_nonneg fun j _ => S.nb j x)
    · intro x hx
      dsimp only
      rw [R, clip, ite_eq_left (hc.uh _ hi _ hx), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hc.left i hi he x hx)
        (prod_nonneg fun j _ => S.nb j x)

lemma rbound (hp : 4 ≤ p) (hJ : Fintype.card J ≤ scN p 3)
    (hH : ∀ j x, 0 ≤ H j x)
    (ht : ∀ x, G x → S.tX x ≤ Real.exp (sc p 241))
    (hb : ∀ j x, G x → S.tB j x ≤ Real.exp (sc p 241) * H j x) :
    ∀ x, G x → S.R x ≤ Real.exp (sc p 242) * ∏ j, H j x := by
  intro x hx
  have h1 : 1 ≤ p := by omega
  have hj : (Fintype.card J:ℝ) ≤ sc p 241 := by
    exact (show (Fintype.card J:ℝ) ≤ (scN p 3:ℝ) by exact_mod_cast hJ).trans
      (Params.sc_mono (i:=3) h1 (by decide))
  have h2 := Params.sc_two h1 241
  refine (mul_le_mul (ht _ hx)
    (Finset.prod_le_prod₀ (fun j _ => S.nb j x) (fun j _ => hb j x hx))
      (prod_nonneg fun j _ => S.nb j x) (Real.exp_pos _).le).trans ?_
  rw [prod_mul_distrib, ← Real.exp_sum, ← mul_assoc, ← Real.exp_add, sum_const,
    nsmul_eq_mul, card_univ]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun j _ => hH j x)
  apply Real.exp_le_exp.mpr
  apply le_trans _ (Params.sc_pow_le (i:=241) (C:=3) h1 (by decide) (by omega))
  nlinarith [mul_nonneg (show 0 ≤ sc p 241-2 by linarith) (sq_nonneg (sc p 241))]

end StarFibres
end R3

end

/- Finite conditional integration for the transfer in Section 7 of
Hexagon 2612.02598v2. The zero mass fibers use total division. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Transfer
namespace PM

variable {I G V J : Type} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
    [Fintype V] [Fintype J]

/- Bundle arbitrary tests of at most two active coordinates by their
assigned visible scopes. -/
omit [Fintype G] [DecidableEq G] [Fintype V] [Fintype J] in
private theorem scope_exists {S : Finset I} (O R : Finset I)
    (hs : R ⊆ S) (hc : R.card ≤ 2) :
    ∃ T ∈ visible S O, R ⊆ T := by
  by_cases ho : R ⊆ O
  · exact ⟨O, mem_insert_self .., ho⟩
  rcases eq_or_lt_of_le hc with he | hl
  · refine ⟨R, mem_insert_of_mem ?_, Subset.rfl⟩
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hs,he⟩,ho⟩))
  obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp ho
  refine ⟨{i},mem_insert_of_mem ?_,?_⟩
  · exact mem_union_left _ (mem_union_right _
      (mem_image.mpr ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi'⟩,rfl⟩))
  · intro j hj
    exact mem_singleton.mpr (Finset.card_le_one.mp (by omega : R.card ≤ 1) _ hj _ hi)

omit [Fintype G] [DecidableEq G] [Fintype V] in
theorem localize (S O : Finset I) (f : J → (I → V) → ℝ)
    (hf : ∀ j, Mask (f j))
    (hs : ∀ j, ∃ D : Finset I, D ⊆ S ∧ D.card ≤ 2 ∧ Depends D (f j)) :
    ∃ g : Fac I V, BoundedFac g (visible S O) 0 ∧
      ∀ x, mulF g (visible S O) x = ∏ j, f j x := by
  have hp (j : J) : ∃ T ∈ visible S O, Depends T (f j) := by
    obtain ⟨D,hD,hd,hdep⟩ := hs j
    obtain ⟨T,hT,ht⟩ := scope_exists O D hD hd
    exact ⟨T,hT,fun x y h => hdep x y (fun i hi => h i (ht hi))⟩
  choose T hT hdep using hp
  let g := fun (e : Finset I) x => ∏ j ∈ univ.filter (fun j => T j = e), f j x
  refine ⟨g, ?_, fun x =>
    prod_fiberwise_of_maps_to (fun j _ => hT j) (fun j => f j x)⟩
  intro e _
  constructor
  · intro x y h
    exact prod_congr rfl fun j hj => hdep j x y (by rw [(mem_filter.mp hj).2]; exact h)
  · intro x
    rw [Real.exp_zero]
    exact ⟨prod_nonneg fun j _ => (hf j x).1,
      prod_le_one₀ (fun j _ => (hf j x).1) (fun j _ => (hf j x).2)⟩

variable {P : Prob (G → V)} {E : Finset (Finset G)} {σ : I → G} {S : Finset I}
    (L : Outside P E σ S J)

private def fill (σ : I → G) (S : Finset I) (x₀ : G → V) (x : I → V) :=
  Function.extend σ (splice S x (x₀ ∘ σ)) x₀

include L in
theorem fill_eq {x₀ y : G → V} (h₀ : 0 < P.w x₀) (hy : 0 < P.w y)
    (i : I) : fill σ S x₀ (y ∘ σ) (σ i) = y (σ i) := by
  rw [fill,L.inj.extend_apply]
  by_cases h : i ∈ S
  · simp [splice,h]
  · simpa only [splice,h,ite_false,Function.comp_apply] using L.fixed i h x₀ y h₀ hy

include L in
theorem local_dep {A : Finset G} (x₀ : G → V) (ha : A ⊆ univ.image σ)
    (hc : A.card ≤ 2) {f : (G → V) → ℝ} (hf : Depends A f) :
    ∃ D : Finset I, D ⊆ S ∧ D.card ≤ 2 ∧ Depends D (fun x => f (fill σ S x₀ x)) := by
  let D := S.filter (fun i => σ i ∈ A)
  have hd : D.card ≤ 2 := by
    rw [← card_image_of_injective D L.inj]
    refine (card_le_card ?_).trans hc
    intro g hg
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hg
    exact (mem_filter.mp hi).2
  refine ⟨D,filter_subset _ _,hd,?_⟩
  intro x y he
  refine hf _ _ fun g hg => ?_
  obtain ⟨i,_,rfl⟩ := mem_image.mp (ha hg)
  rw [fill,fill,L.inj.extend_apply,L.inj.extend_apply]
  by_cases h : i ∈ S
  · simp only [splice,h,ite_true]
    exact he i (mem_filter.mpr ⟨h,hg⟩)
  · simp [splice,h]
section
omit [DecidableEq I]

/- Conditioning on the observed arguments amounts to keeping them fixed
and redrawing all remaining coordinates. -/
private def outside (x : G → V) : ℝ := ∏ j, L.sideFactor j x

private def cond (f : (G → V) → ℝ) (x : G → V) : ℝ :=
  (Prob.pi L.π).avg fun y =>
    outside L (splice (univ.image σ) x y) * f (splice (univ.image σ) x y)

private def den (x : G → V) := cond L (fun _ => 1) x

private def ratio (f : (G → V) → ℝ) (x : G → V) := cond L f x / den L x

private theorem outside_nn (x : G → V) : 0 ≤ outside L x :=
  prod_nonneg fun j _ => L.e_nn j x

private theorem den_nn (x : G → V) : 0 ≤ den L x :=
  (Prob.pi L.π).avg_nonneg fun _ => mul_nonneg (outside_nn L _) zero_le_one

private theorem cond_bounds {f : (G → V) → ℝ} (hf : Mask f) (x : G → V) :
    0 ≤ cond L f x ∧ cond L f x ≤ den L x := by
  exact ⟨(Prob.pi L.π).avg_nonneg fun y => mul_nonneg (outside_nn L _) (hf _).1,
    (Prob.pi L.π).avg_mono fun _ => mul_le_mul_of_nonneg_left (hf _).2 (outside_nn L _)⟩

private theorem ratio_mul {f : (G → V) → ℝ} (hf : Mask f) (x : G → V) :
    ratio L f x * den L x = cond L f x := by
  by_cases h : den L x = 0
  · have he := (cond_bounds L hf x).2.trans_eq h
    rw [h, mul_zero]
    exact ((cond_bounds L hf x).1.antisymm he)
  exact div_mul_cancel₀ _ h

private theorem cond_dep (f : (G → V) → ℝ) :
    Depends (univ.image σ) (cond L f) := by
  intro x y h
  have e (w : G → V) : splice (univ.image σ) x w = splice (univ.image σ) y w := by
    funext i
    by_cases hi : i ∈ univ.image σ
    · simp [splice,hi,h i hi]
    · simp [splice,hi]
  simp only [cond,e]

private theorem ratio_dep (f : (G → V) → ℝ) :
    Depends (univ.image σ) (ratio L f) := by
  intro x y h
  unfold ratio den
  rw [cond_dep L f x y h, cond_dep L (fun _ => 1) x y h]

private theorem ratio_sum {Z : Type} [Fintype Z] (f : Z → (G → V) → ℝ)
    (hf : ∀ x, ∑ z, f z x ≤ 1) (x : G → V) :
    ∑ z, ratio L (f z) x ≤ 1 := by
  unfold ratio
  rw [← sum_div]
  apply div_le_one_of_le₀ _ (den_nn L x)
  let T := fun y => splice (univ.image σ) x y
  change ∑ z, (Prob.pi L.π).avg (fun y => outside L (T y) * f z (T y)) ≤ _
  rw [← Prob.avg_sum _ univ (fun z y => outside L (T y) * f z (T y))]
  refine (Prob.pi L.π).avg_mono ?_
  intro y
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (hf (T y)) (outside_nn L _)

private theorem condition_avg (f g : (G → V) → ℝ) (hg : Depends (univ.image σ) g) :
    P.avg (fun y => g y * f y) =
    (Prob.pi L.π).avg (fun y => L.internal y * g y * cond L f y) := by
  let π := Prob.pi L.π
  let Q := fun y => L.internal y * g y * (outside L y * f y)
  have hbase : P.avg (fun y => g y * f y) = π.avg Q := by
    unfold Prob.avg
    refine sum_congr rfl fun i _ => ?_
    rw [L.factor]
    unfold π Q outside
    ring
  rw [hbase, ← Prob.avg_pi_splice L.π (univ.image σ) Q]
  unfold Prob.avg
  refine sum_congr rfl fun y _ => congrArg ((Prob.pi L.π).w y * ·) ?_
  have he (w : G → V) (i : G) (hi : i ∈ univ.image σ) :
      splice (univ.image σ) y w i = y i := by simp [splice,hi]
  change π.avg (fun w => Q (splice (univ.image σ) y w)) = _
  have ht (w : G → V) : Q (splice (univ.image σ) y w) =
      L.internal y * g y * (outside L (splice (univ.image σ) y w) *
        f (splice (univ.image σ) y w)) := by
    unfold Q
    rw [L.i_dep _ _ (he w), hg _ _ (he w)]
  simp only [ht,Prob.avg_const_mul]
  rfl

private theorem ratio_integral (f g : (G → V) → ℝ) (hf : Mask f)
    (hg : Depends (univ.image σ) g) :
    P.avg (fun y => g y * f y) = P.avg (fun y => g y * ratio L f y) := by
  have hd : Depends (univ.image σ) (fun y => g y * ratio L f y) :=
    fun x y h => congrArg₂ (· * ·) (hg x y h) (ratio_dep L f x y h)
  have hs := condition_avg L (fun _ => 1) _ hd
  simp only [mul_one] at hs
  rw [condition_avg L _ _ hg, hs]
  unfold Prob.avg
  refine sum_congr rfl fun x _ => ?_
  change (Prob.pi L.π).w x * (L.internal x * g x * cond L f x) = _ * (L.internal x * (g x * ratio L f x) * den L x)
  rw [← ratio_mul L hf x]
  ring

private def piece (f : (G → V) → ℝ) (j : J) (x : G → V) :=
  (Prob.pi L.π).avg fun y => L.sideFactor j (splice (univ.image σ) x y) *
    f (splice (univ.image σ) x y)

private def normalized (f : (G → V) → ℝ) (j : J) (x : G → V) :=
  piece L f j x / piece L (fun _ => 1) j x

private theorem part_mask (f : (G → V) → ℝ) (j : J) (hf : Mask f) :
    Mask (normalized L f j) := by
  intro x
  have hn : 0 ≤ piece L f j x :=
    (Prob.pi L.π).avg_nonneg fun _ => mul_nonneg (L.e_nn j _) (hf _).1
  have hu : piece L f j x ≤ piece L (fun _ => 1) j x :=
    (Prob.pi L.π).avg_mono fun _ => mul_le_mul_of_nonneg_left (hf _).2 (L.e_nn j _)
  exact ⟨div_nonneg hn (hn.trans hu), div_le_one_of_le₀ hu (hn.trans hu)⟩

private theorem splice_dep {j : J} (f : (G → V) → ℝ)
    (hf : Depends (L.D j ∪ L.port j) f) (x : G → V) :
    Depends (L.D j) (fun y => f (splice (univ.image σ) x y)) := by
  intro y y' h
  apply hf
  intro i hi
  rcases mem_union.mp hi with hd|hp
  · have hn : i ∉ univ.image σ := fun hm => disjoint_left.mp (L.disj j) hm hd
    simp [splice,hn,h i hd]
  · simp [splice,L.port_sub j hp]

private theorem part_dep (f : (G → V) → ℝ) (j : J)
    (hf : Depends (L.D j ∪ L.port j) f) :
    Depends (L.port j) (piece L f j) := by
  intro x x' h
  have he (y : G → V) (i : G) (hi : i ∈ L.D j ∪ L.port j) :
      splice (univ.image σ) x y i = splice (univ.image σ) x' y i := by
    rcases mem_union.mp hi with hd|hp
    · have hn : i ∉ univ.image σ := fun hm => disjoint_left.mp (L.disj j) hm hd
      simp [splice,hn]
    · simp [splice,L.port_sub j hp,h i hp]
  unfold piece
  exact congrArg (Prob.pi L.π).avg <| funext fun y =>
    congrArg₂ (· * ·) (L.e_dep j _ _ (he y)) (hf _ _ (he y))

private theorem normal_dep (f : (G → V) → ℝ) (j : J)
    (hf : Depends (L.D j ∪ L.port j) f) :
    Depends (L.port j) (normalized L f j) := by
  intro x y h
  unfold normalized
  rw [part_dep L f j hf x y h, part_dep L (fun _ => 1) j (fun _ _ _ => rfl) x y h]

private theorem cond_fact (f : J → (G → V) → ℝ)
    (hf : ∀ j, Depends (L.D j ∪ L.port j) (f j)) (x : G → V) :
    cond L (fun y => ∏ j, f j y) x = ∏ j, piece L (f j) j x := by
  let g := fun j y => L.sideFactor j (splice (univ.image σ) x y) *
    f j (splice (univ.image σ) x y)
  have hg (j : J) : Depends (L.D j) (g j) := fun y z h =>
    congrArg₂ (· * ·) (splice_dep L (L.sideFactor j) (L.e_dep j) x y z h)
      (splice_dep L (f j) (hf j) x y z h)
  unfold cond outside
  simp only [← prod_mul_distrib]
  exact Prob.avg_pi_blocks L.π L.D L.distinct g hg

private theorem ratio_fact (g : (G → V) → ℝ) (hg : Depends (univ.image σ) g)
    (f : J → (G → V) → ℝ) (hf : ∀ j, Depends (L.D j ∪ L.port j) (f j)) (x : G → V) :
    ratio L (fun y => g y * ∏ j, f j y) x =
        g x * ∏ j, normalized L (f j) j x := by
  have he (y : G → V) : g (splice (univ.image σ) x y) = g x :=
    hg _ _ fun i hi => by simp [splice,hi]
  have ht : cond L (fun y => g y * ∏ j, f j y) x =
      g x * cond L (fun y => ∏ j, f j y) x := by
    unfold cond
    simp only [he,mul_left_comm _ (g x),Prob.avg_const_mul]
  have hz : den L x = ∏ j, piece L (fun _ => 1) j x := by
    simpa only [den,prod_const_one] using
      cond_fact L (fun _ _ => 1) (fun _ _ _ _ => rfl) x
  unfold ratio normalized
  rw [ht, cond_fact L f hf x, hz, prod_div_distrib, mul_div_assoc]

variable {K : Type} [Fintype K]

private theorem grouped (F : K → (G → V) → ℝ) (D : K → Finset G)
    (hF : ∀ k, Mask (F k)) (hD : ∀ k, Depends (D k) (F k))
    (hc : ∀ k, (D k).card ≤ 2)
    (h : ∀ k, D k ⊆ univ.image σ ∨ ∃ j, D k ⊆ L.D j ∪ L.port j) :
    ∃ U : K ⊕ J → (G → V) → ℝ,
      (∀ x, ratio L (fun y => ∏ k, F k y) x = ∏ i, U i x) ∧
      (∀ i, Mask (U i)) ∧
      ∀ i, ∃ R ⊆ univ.image σ, R.card ≤ 2 ∧ Depends R (U i) := by
  have hex (k : K) : ∃ a : Option J, D k ⊆ a.elim (univ.image σ)
      (fun j => L.D j ∪ L.port j) := by
    rcases h k with hs | ⟨j,hj⟩
    · exact ⟨none,hs⟩
    · exact ⟨some j,hj⟩
  choose a ha using hex
  let Tin := fun (k : K) x => if a k = none then F k x else 1
  let Tout := fun (j : J) x => ∏ k ∈ univ.filter (fun k => a k = some j), F k x
  have out_dep (j : J) : Depends (L.D j ∪ L.port j) (Tout j) := by
    intro x y hx
    refine prod_congr rfl fun k hk => hD k _ _ (fun i hi => hx i ?_)
    have hb := ha k
    rw [(mem_filter.mp hk).2] at hb
    exact hb hi
  have out_bd (j : J) : Mask (Tout j) := by
    intro x
    exact ⟨prod_nonneg fun k _ => (hF k x).1,
      prod_le_one₀ (fun k _ => (hF k x).1) (fun k _ => (hF k x).2)⟩
  have in_dep (k : K) : Depends (univ.image σ) (Tin k) := by
    intro x y hx
    unfold Tin
    split
    · rename_i he
      have hb := ha k
      rw [he] at hb
      exact hD k _ _ fun i hi => hx i (hb hi)
    · rfl
  have hid : (fun y => ∏ k, F k y) = (fun y => (∏ k, Tin k y) * ∏ j, Tout j y) := by
    funext y
    rw [← Finset.prod_fiberwise univ a (fun k => F k y), Fintype.prod_option]
    simp only [Tin,Tout,prod_filter]
  refine ⟨Sum.elim Tin (fun j => normalized L (Tout j) j), ?_, ?_, ?_⟩
  · intro x
    rw [hid, Fintype.prod_sum_type]
    exact ratio_fact L (fun y => ∏ k, Tin k y)
      (fun y z hh => prod_congr rfl fun i _ => in_dep i y z hh) Tout out_dep x
  · rintro (i|j)
    · change Mask (Tin i)
      by_cases he : a i = none
      · simpa only [Tin,he,ite_true] using hF i
      · intro x
        simp [Tin,he]
    · exact part_mask L _ j (out_bd j)
  · rintro (i|j)
    · by_cases he : a i = none
      · have hb := ha i
        rw [he] at hb
        refine ⟨D i, hb, hc i, ?_⟩
        simpa only [Sum.elim_inl,Tin,he,ite_true] using hD i
      · refine ⟨∅,empty_subset _,by simp,?_⟩
        intro x y _
        simp [Tin,he]
    · exact ⟨L.port j,L.port_sub j,L.port_size j,normal_dep L _ j (out_dep j)⟩

variable (B : PathBundle G V) (hm : B.Masks E)

private def localD (E : Finset (Finset G)) : G ⊕ ↥E → Finset G :=
  Sum.elim (fun i => {i}) (fun e => e.val)

private def localF (B : PathBundle G V) (E : Finset (Finset G)) (z : B.Ω) :
    G ⊕ ↥E → (G → V) → ℝ :=
  Sum.elim (fun i x => B.single z i (x i)) (fun e => B.edge z e.val)

private theorem local_product (z : B.Ω) :
    B.lik E z = (fun y => ∏ k, localF B E z k y) := by
  funext y
  rw [Fintype.prod_sum_type]
  unfold PathBundle.lik mulF
  exact congrArg (fun u => _ * u) (Finset.prod_coe_sort E (fun e => B.edge z e y)).symm

include hm in
private theorem local_bd (z : B.Ω) (k : G ⊕ ↥E) : Mask (localF B E z k) := by
  intro x
  cases k with
  | inl i => exact hm.1 z i (x i)
  | inr e =>
    have h := (hm.2.1 z e e.property).2 x
    rw [Real.exp_zero] at h
    exact h

include hm in
private theorem lik_mask (z : B.Ω) : Mask (B.lik E z) := by
  rw [local_product]
  intro x
  exact ⟨prod_nonneg (fun k _ => (local_bd B hm z k x).1),
    prod_le_one₀ (fun k _ => (local_bd B hm z k x).1) (fun k _ => (local_bd B hm z k x).2)⟩

include hm L in
private theorem grouped_lik (z : B.Ω) :
    ∃ U : (G ⊕ ↥E) ⊕ J → (G → V) → ℝ,
      (∀ x, ratio L (B.lik E z) x = ∏ i, U i x) ∧
      (∀ i, Mask (U i)) ∧
      ∀ i, ∃ R ⊆ univ.image σ, R.card ≤ 2 ∧ Depends R (U i) := by
  rw [local_product]
  refine grouped L (localF B E z) (localD E) (local_bd B hm z) ?_ ?_ ?_
  · rintro (g|e)
    · intro x y h
      exact congrArg (B.single z g) (h g (mem_singleton_self _))
    · exact (hm.2.1 z e e.property).1
  · rintro (g|e)
    · simp [localD]
    · exact (L.edges e e.property).1.le
  · rintro (g|e)
    · rcases L.cover g with h|⟨j,hj⟩
      · exact Or.inl (singleton_subset_iff.mpr h)
      · exact Or.inr ⟨j,singleton_subset_iff.mpr (mem_union_left _ hj)⟩
    · exact (L.edges e e.property).2

end
variable (B : PathBundle G V) (hm : B.Masks E)
theorem place_scope (O : Finset I) (x₀ : G → V) (z : B.Ω) (hm : B.Masks E) :
    ∃ g : Fac I V, BoundedFac g (visible S O) 0 ∧
      ∀ x, mulF g (visible S O) x = ratio L (B.lik E z) (fill σ S x₀ x) := by
  obtain ⟨f,hf,hm',hd⟩ := grouped_lik L B hm z
  let F := fun i x => f i (fill σ S x₀ x)
  have hl (i) : ∃ D : Finset I, D ⊆ S ∧ D.card ≤ 2 ∧ Depends D (F i) := by
    obtain ⟨R,hR,hc,hd'⟩ := hd i
    exact local_dep L x₀ hR hc hd'
  obtain ⟨g,hg,he⟩ := localize S O F (fun i x => hm' i _) hl
  exact ⟨g,hg,fun x => (he x).trans (hf _).symm⟩

private theorem path_event (z : B.Ω) (x : I → V) (hd : B.Dom P E) :
    B.w z * ((B.Q z).map (fun y => y ∘ σ)).w x ≤
      P.avg (fun y => (if y ∘ σ = x then (1:ℝ) else 0) * B.lik E z y) := by
  simp only [Prob.map,Prob.avg,mul_sum]
  refine sum_le_sum fun y _ => ?_
  by_cases he : y ∘ σ = x
  · simp only [he,ite_true,one_mul]
    exact (hd z y).trans_eq (mul_comm _ _)
  · simp [he]

include hm in
private theorem integrated (z : B.Ω) (x : I → V) (x₀ : G → V) (hx : 0 < P.w x₀) :
    P.avg (fun y => (if y ∘ σ = x then (1:ℝ) else 0) * B.lik E z y) =
      ratio L (B.lik E z) (fill σ S x₀ x) * (P.map (fun y => y ∘ σ)).w x := by
  let g := fun y : G → V => if y ∘ σ = x then (1:ℝ) else 0
  have hg : Depends (univ.image σ) g := by
    intro y y' h
    have he : y ∘ σ = y' ∘ σ := funext fun i => h _ (mem_image_of_mem σ (mem_univ i))
    unfold g
    rw [he]
  rw [ratio_integral L _ g (lik_mask B hm z) hg]
  simp only [Prob.avg, Prob.map, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : y ∘ σ = x
  · subst x
    have he := ratio_dep L (B.lik E z) (fill σ S x₀ (y ∘ σ)) y
    simp only [g,ite_true,one_mul]
    rcases (P.nn y).eq_or_lt with hy | hy
    · simp only [← hy,zero_mul,mul_zero]
    · have hh : ∀ i ∈ univ.image σ, fill σ S x₀ (y ∘ σ) i = y i := by
        intro i hi
        obtain ⟨j,_,rfl⟩ := mem_image.mp hi
        exact fill_eq L hx hy j
      rw [he hh,mul_comm]
  · simp [g,h]

end PM

theorem project_masks {I G V J : Type} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
    [Fintype V] [Fintype J] [Nonempty V]
    {P : Prob (G → V)} {E : Finset (Finset G)} {σ : I → G}
    {S : Finset I} (L : Outside P E σ S J)
    (B : PathBundle G V) (hm : B.Masks E) (hd : B.Dom P E)
    (O : Finset I) :
    ∃ f : B.Ω → Fac I V, (∀ z, BoundedFac (f z) (visible S O) 0) ∧
      (∀ x, ∑ z, mulF (f z) (visible S O) x ≤ 1) ∧
      ∀ z x, B.w z * ((B.Q z).map (fun y => y ∘ σ)).w x ≤
        mulF (f z) (visible S O) x * (P.map (fun y => y ∘ σ)).w x := by
  obtain ⟨x₀,_,h₀⟩ := exists_ne_zero_of_sum_ne_zero (f := P.w) (s := univ)
    (by rw [P.total]; exact one_ne_zero)
  have hx₀ : 0 < P.w x₀ := lt_of_le_of_ne (P.nn x₀) (Ne.symm h₀)
  choose f hf h using fun z => PM.place_scope L B O x₀ z hm
  refine ⟨f,hf,?_,?_⟩
  · intro x
    simp only [h]
    exact PM.ratio_sum L (B.lik E) hm.2.2 _
  · intro z x
    rw [h]
    exact (PM.path_event B z x hd).trans_eq (PM.integrated L B hm z x x₀ hx₀)
end R3.Transfer

end

/-! Fixed slots for a centre and its neighbours. Each neighbour shares
just the central future and one central old slot, in reverse order. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Transfer

structure Wire (I J : Type) where
  O : Option J → Finset I
  y : Option J → I
  X : J → I
  Y : J → I
  yout : ∀ j, y j ∉ O j
  inj : Function.Injective Y
  own : ∀ j, Y j ∈ O none
  recv : ∀ j, X j ∈ O (some j)

namespace Wire
abbrev Space (I J : Type) := Option J × I
variable {I J : Type} [DecidableEq I] (D : Wire I J)

def σ : Option J → I → Space I J
  | none, i => (none,i)
  | some j, i => if i = D.X j then (none,D.y none)
      else if i = D.y (some j) then (none,D.Y j) else (some j,i)

def live (b : Option J) := insert (D.y b) (D.O b)
def old (b : Option J) := (D.O b).image (D.σ b)
def hub : Space I J := (none,D.y none)
def leaf (j : J) : Space I J := (none,D.Y j)
def priv (j : J) := ((D.O (some j)).erase (D.X j)).image (D.σ (some j))

def oldEdges (b : Option J) := pairs (D.O b)
def mixEdges : Option J → Finset (Finset I)
  | none => arms (D.O none) (D.y none)
  | some j => arms ((D.O (some j)).erase (D.X j)) (D.y (some j))

def dye (u : Option J × Finset I) := u.2.image (D.σ u.1)

variable [Fintype J]

def entries (E : Option J → Finset (Finset I)) : Finset (Option J × Finset I) :=
  univ.biUnion fun j => (E j).image (fun e => (j,e))

def oldAll := (entries D.oldEdges).image D.dye
def mixAll := (entries D.mixEdges).image D.dye

variable {V : Type}

/-- Lift the factors owned by the local scopes to the global system. -/
def lift (E : Option J → Finset (Finset I)) (F : Option J → Fac I V) :
    Fac (Space I J) V :=
  fun e x =>
    if h : ∃ u ∈ entries E, D.dye u = e then
      F h.choose.1 h.choose.2 (x ∘ D.σ h.choose.1)
    else 1

end Wire
end R3.Transfer

end

noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Transfer.Wire

variable {I J V : Type} [DecidableEq I] [Fintype J] (D : Wire I J)

/- Global slots for overlapping blocks. Distinct owners are recovered
from the private endpoint of any noncentral registered edge. -/

theorem mem_entries {E : Option J → Finset (Finset I)} {b : Option J} {e : Finset I} :
    (b,e) ∈ entries E ↔ e ∈ E b := by
  simp [entries]

section
omit [Fintype J]

omit [DecidableEq I] in
theorem y_ne_X (j : J) : D.y (some j) ≠ D.X j :=
  fun h => D.yout _ (h.symm ▸ D.recv j)

omit [DecidableEq I] in
theorem hub_ne (j : J) : D.y none ≠ D.Y j := fun h => D.yout none (h.symm ▸ D.own j)

theorem σ_X (j : J) : D.σ (some j) (D.X j) = D.hub := by simp [σ,hub]

theorem σ_y (j : J) : D.σ (some j) (D.y (some j)) = D.leaf j := by
  simp [σ,leaf,D.y_ne_X j]

theorem σ_private (j : J) {i : I} (hi : i ∈ (D.O (some j)).erase (D.X j)) :
    D.σ (some j) i = (some j,i) := by
  have h := mem_erase.mp hi
  have he : i ≠ D.y (some j) := fun e => D.yout _ (e ▸ h.2)
  simp [σ,h.1,he]

theorem slot_inj (b : Option J) : Function.Injective (D.σ b) := by
  cases b with
  | none => exact fun _ _ h => congrArg Prod.snd h
  | some j =>
    intro i k e
    simp only [σ] at e
    split_ifs at e <;> simp_all [D.hub_ne j,Ne.symm (D.hub_ne j)]

theorem private_eq (j : J) :
    D.priv j = ((D.O (some j)).erase (D.X j)).image (fun i => (some j,i)) :=
  image_congr fun _ h => D.σ_private j h

private theorem shape (b : Option J) (e : Finset I)
    (he : e ∈ D.oldEdges b ∨ e ∈ D.mixEdges b) :
    e.card = 2 ∧ e ⊆ D.live b := by
  rcases he with he|he
  · obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp he
    exact ⟨hcard,hsub.trans (subset_insert ..)⟩
  · have ha : e ∈ arms (D.O b) (D.y b) := by
      cases b with
      | none => exact he
      | some j => exact image_subset_image (erase_subset ..) he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    have hn : i ≠ D.y b := fun h => D.yout _ (h ▸ hi)
    exact ⟨card_eq_two.mpr ⟨i,_,hn,rfl⟩,by intro k hk; simp only [mem_insert,mem_singleton] at hk; rcases hk with rfl|rfl <;> simp_all [live]⟩

private theorem has_private (j : J) (e : Finset I)
    (he : e ∈ D.oldEdges (some j) ∨ e ∈ D.mixEdges (some j)) :
    ∃ i : I, (some j,i) ∈ e.image (D.σ (some j)) := by
  suffices ∃ i ∈ e, i ∈ (D.O (some j)).erase (D.X j) by
    obtain ⟨i,hi,hk⟩ := this
    exact ⟨i,mem_image.mpr ⟨i,hi,D.σ_private j hk⟩⟩
  rcases he with he|he
  · obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp he
    by_contra! h
    have h1 : e ⊆ {D.X j} := fun i hi =>
      mem_singleton.mpr <| Classical.byContradiction fun hn => h i hi (mem_erase.mpr ⟨hn,hsub hi⟩)
    have := card_le_card h1
    simp [hcard] at this
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact ⟨i,mem_insert_self ..,hi⟩

private theorem recover (b : Option J) (i : I) (j : J) (k : I)
    (h : D.σ b i = (some j,k)) : b = some j := by
  cases b with
  | none => simp [σ] at h
  | some r =>
    simp only [σ] at h
    split_ifs at h <;> simp_all

private theorem same_block (b b' : Option J) (e e' : Finset I)
    (he : e ∈ D.oldEdges b ∨ e ∈ D.mixEdges b)
    (he' : e' ∈ D.oldEdges b' ∨ e' ∈ D.mixEdges b')
    (h : e.image (D.σ b) = e'.image (D.σ b')) : b = b' := by
  cases b with
  | some j =>
    obtain ⟨i,hi⟩ := D.has_private j e he
    rw [h] at hi
    obtain ⟨k,_,hk⟩ := mem_image.mp hi
    exact (D.recover b' k j i hk).symm
  | none =>
    cases b' with
    | none => rfl
    | some j =>
      obtain ⟨i,hi⟩ := D.has_private j e' he'
      rw [← h] at hi
      obtain ⟨k,_,hk⟩ := mem_image.mp hi
      exact D.recover none k j i hk

theorem old_apart (i j : Option J) (hne : i ≠ j) :
    Disjoint ((pairs (D.O i)).image (fun e => e.image (D.σ i)))
      ((pairs (D.O j)).image (fun e => e.image (D.σ j))) := by
  refine disjoint_left.mpr fun z hz hz' => ?_
  obtain ⟨e,he,rfl⟩ := mem_image.mp hz
  obtain ⟨f,hf,h⟩ := mem_image.mp hz'
  exact hne (D.same_block i j e f (.inl he) (.inl hf) h.symm)

theorem pairs_old (b : Option J) :
    pairs (D.old b) = (pairs (D.O b)).image (fun e => e.image (D.σ b)) := by
  refine Finset.ext fun e => ?_
  constructor
  · intro he
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp he
    have hs' : e ⊆ (D.O b).image (D.σ b) := hs
    let R := (D.O b).filter fun i => D.σ b i ∈ e
    have hr : R.image (D.σ b) = e := by
      ext x
      constructor
      · intro hx
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        exact (mem_filter.mp hi).2
      · intro hx
        obtain ⟨i,hi,rfl⟩ := mem_image.mp (hs' hx)
        exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hx⟩,rfl⟩
    refine mem_image.mpr ⟨R,mem_powersetCard.mpr ⟨filter_subset ..,?_⟩,hr⟩
    rw [← card_image_of_injective R (D.slot_inj b), hr,hc]
  · intro he
    obtain ⟨e,hh,rfl⟩ := mem_image.mp he
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hh
    exact mem_powersetCard.mpr ⟨image_subset_image hs, (card_image_of_injective _ (D.slot_inj b)).trans hc⟩
end

theorem dye_inj : Set.InjOn D.dye (↑(entries D.oldEdges ∪ entries D.mixEdges)) := by
  rintro ⟨b,e⟩ he ⟨b',e'⟩ he' h
  rw [mem_coe,mem_union,mem_entries,mem_entries] at he he'
  change e.image (D.σ b) = e'.image (D.σ b') at h
  have hb := D.same_block b b' e e' he he' h
  subst b'
  exact Prod.ext rfl (image_injective (D.slot_inj b) h)

theorem dye_disjoint : Disjoint D.oldAll D.mixAll := by
  refine disjoint_left.mpr fun e he he' => ?_
  obtain ⟨⟨b,u⟩,hu,h⟩ := mem_image.mp he
  obtain ⟨⟨c,v⟩,hv,h'⟩ := mem_image.mp he'
  have hi : (b,u) = (c,v) := D.dye_inj (mem_union_left _ hu) (mem_union_right _ hv)
    (h.trans h'.symm)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hi
  have hsub : u ⊆ D.O b := (mem_powersetCard.mp (mem_entries.mp hu)).1
  have ha : u ∈ arms (D.O b) (D.y b) := by
    have hm := mem_entries.mp hv
    cases b with
    | none => exact hm
    | some j => exact image_subset_image (erase_subset ..) hm
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  exact D.yout _ (hsub (mem_insert_of_mem (mem_singleton_self _)))

theorem old_keep (b : Option J) (e : Finset I) (h : e ∈ pairs (D.O b)) :
    e.image (D.σ b) ∈ D.oldAll :=
  mem_image.mpr ⟨(b,e),mem_entries.mpr h,rfl⟩

theorem mix_keep (b : Option J) (e : Finset I) (h : e ∈ arms (D.O b) (D.y b)) :
    e.image (D.σ b) ∈ D.mixAll := by
  have hkeep (u : Option J) (s : Finset I) (h : s ∈ D.mixEdges u) :
      s.image (D.σ u) ∈ D.mixAll := mem_image.mpr ⟨(u,s),mem_entries.mpr h,rfl⟩
  cases b with
  | none => exact hkeep none _ h
  | some j =>
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    by_cases he : i = D.X j
    · subst i
      have ht : {D.Y j, D.y none} ∈ D.mixEdges none :=
        mem_image.mpr ⟨_,D.own j,rfl⟩
      have hr := hkeep none _ ht
      rw [image_insert, image_singleton, D.σ_X, D.σ_y]
      simpa only [image_insert,image_singleton,σ,hub,leaf,Finset.pair_comm] using hr
    · exact hkeep _ _ (mem_image.mpr ⟨i,mem_erase.mpr ⟨he,hi⟩,rfl⟩)

theorem root_old : pairs (D.old none) ⊆ D.oldAll := by
  rw [D.pairs_old]
  exact image_subset_iff.mpr fun e he => D.old_keep _ _ he

private theorem source_edge (e : Finset (Space I J)) (he : e ∈ D.oldAll ∪ D.mixAll) :
    ∃ b u, (u ∈ D.oldEdges b ∨ u ∈ D.mixEdges b) ∧ e = u.image (D.σ b) := by
  rcases mem_union.mp he with h|h
  · obtain ⟨⟨b,u⟩,hu,rfl⟩ := mem_image.mp h
    exact ⟨b,u,.inl (mem_entries.mp hu),rfl⟩
  · obtain ⟨⟨b,u⟩,hu,rfl⟩ := mem_image.mp h
    exact ⟨b,u,.inr (mem_entries.mp hu),rfl⟩

theorem wire_edges (e : Finset (Space I J)) (he : e ∈ D.oldAll ∪ D.mixAll) :
    e.card = 2 := by
  obtain ⟨b,u,hu,rfl⟩ := D.source_edge e he
  exact (card_image_of_injective _ (D.slot_inj b)).trans (D.shape _ _ hu).1

private theorem mix_cases (e : Finset (Space I J)) (he : e ∈ D.mixAll) :
    (∃ i ∈ D.O none, e = {(none,i),D.hub}) ∨
    ∃ (j : J) (i : I), e = {(some j,i),D.leaf j} := by
  obtain ⟨⟨b,u⟩,hu,h⟩ := mem_image.mp he
  have hm := mem_entries.mp hu
  change u.image (D.σ b) = e at h
  cases b with
  | none =>
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    rw [image_insert,image_singleton] at h
    exact .inl ⟨i,hi,h.symm⟩
  | some j =>
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    rw [image_insert,image_singleton,D.σ_private j hi,D.σ_y] at h
    exact .inr ⟨j,i,h.symm⟩

theorem wire_incident (e : Finset (Space I J)) (he : e ∈ D.mixAll) :
    ∃ i ∈ D.old none, i ∈ e := by
  rcases D.mix_cases e he with ⟨i,hi,rfl⟩|⟨j,_,rfl⟩
  · exact ⟨_,mem_image_of_mem (D.σ none) hi,mem_insert_self ..⟩
  · exact ⟨_,mem_image_of_mem (D.σ none) (D.own j),mem_insert_of_mem (mem_singleton_self _)⟩

private theorem find_leaf (i : Space I J) (hi : i ∈ D.old none)
    (e : Finset (Space I J)) (he : e ∈ D.mixAll) (h : i ∈ e) :
    e = {i,D.hub} ∨ ∃ j, D.leaf j = i := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
  rcases D.mix_cases e he with ⟨l,_,rfl⟩|⟨j,_,rfl⟩
  · rcases mem_insert.mp h with h|h
    · exact .inl (by rw [h])
    · exact (D.yout _ ((show k = D.y none from congrArg Prod.snd
        (mem_singleton.mp h)) ▸ hk)).elim
  · rcases mem_insert.mp h with h|h
    · simp [σ] at h
    · exact .inr ⟨j,(mem_singleton.mp h).symm⟩

theorem repeated_arm (i : Space I J) (hi : i ∈ D.old none)
    (e e' : Finset (Space I J)) (he : e ∈ D.mixAll) (he' : e' ∈ D.mixAll)
    (h : i ∈ e) (h' : i ∈ e') (hne : e ≠ e') : ∃ j, D.leaf j = i := by
  rcases D.find_leaf i hi e he h with h1|r
  · rcases D.find_leaf i hi e' he' h' with h2|r
    · exact (hne (h1.trans h2.symm)).elim
    · exact r
  · exact r

private theorem inj_local {E : Option J → Finset (Finset I)}
    (hE : E = D.oldEdges ∨ E = D.mixEdges) :
    Set.InjOn D.dye (↑(entries E)) := by
  refine D.dye_inj.mono ?_
  rintro u hu
  rcases hE with rfl|rfl
  · exact mem_union_left _ hu
  · exact mem_union_right _ hu

theorem lift_on {E : Option J → Finset (Finset I)}
    (hE : E = D.oldEdges ∨ E = D.mixEdges) (F : Option J → Fac I V)
    (b : Option J) (e : Finset I) (he : e ∈ E b) (x : Space I J → V) :
    D.lift E F (e.image (D.σ b)) x = F b e (x ∘ D.σ b) := by
  have hm : (b,e) ∈ entries E := mem_entries.mpr he
  have hx : ∃ u ∈ entries E, D.dye u = e.image (D.σ b) := ⟨(b,e),hm,rfl⟩
  have eq : hx.choose = (b,e) := D.inj_local hE hx.choose_spec.1 hm hx.choose_spec.2
  rw [lift,dite_eq_left hx,eq]

private theorem product_eq {E : Option J → Finset (Finset I)}
    (hE : E = D.oldEdges ∨ E = D.mixEdges) (F : Option J → Fac I V)
    (x : Space I J → V) (t : Finset (Space I J) → Prop) [DecidablePred t] :
    mulF (D.lift E F) (((entries E).image D.dye).filter t) x =
      ∏ b, ∏ e ∈ E b, if t (e.image (D.σ b)) then F b e (x ∘ D.σ b) else 1 := by
  have hd : (↑(univ : Finset (Option J)) : Set (Option J)).PairwiseDisjoint
      (fun j => (E j).image (fun e => (j,e))) := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun u h k => ?_
    obtain ⟨e,_,rfl⟩ := mem_image.mp h
    obtain ⟨f,_,he⟩ := mem_image.mp k
    exact hij (congrArg Prod.fst he.symm)
  unfold mulF
  rw [prod_filter,prod_image (D.inj_local hE)]
  unfold entries
  rw [prod_biUnion hd]
  refine prod_congr rfl fun b _ => ?_
  rw [prod_image (show Set.InjOn (fun e : Finset I => (b,e)) ((E b : Finset (Finset I)) : Set (Finset I)) from
    fun _ _ _ _ h => congrArg Prod.snd h)]
  refine prod_congr rfl fun e he => ?_
  simp only [dye,D.lift_on hE F b e he x]

theorem old_prod (F : Option J → Fac I V) (x : Space I J → V) :
    mulF (D.lift D.oldEdges F) D.oldAll x =
      ∏ b, kg (F b) (D.O b) (x ∘ D.σ b) := by
  simpa only [oldAll, filter_true, ite_true,kg,mulF,oldEdges] using
    D.product_eq (.inl rfl) F x (fun _ => True)

theorem old_hub (F : Option J → Fac I V) (x : Space I J → V) :
    kg (D.lift D.oldEdges F) (D.old none) x =
      kg (F none) (D.O none) (x ∘ D.σ none) := by
  unfold kg mulF
  rw [D.pairs_old none, prod_image (Finset.image_injective (D.slot_inj none)).injOn]
  exact prod_congr rfl fun e he => D.lift_on (.inl rfl) F none e he x

theorem old_rest (F : Option J → Fac I V) (x : Space I J → V) :
    mulF (D.lift D.oldEdges F) (D.oldAll \ pairs (D.old none)) x =
      ∏ j, kg (F (some j)) (D.O (some j)) (x ∘ D.σ (some j)) := by
  rw [sdiff_eq_filter, oldAll, D.product_eq (.inl rfl), Fintype.prod_option]
  have hh : (∏ e ∈ D.oldEdges none, if e.image (D.σ none) ∉ pairs (D.old none)
      then F none e (x ∘ D.σ none) else 1) = 1 := by
    refine prod_eq_one fun e he => ite_eq_right (not_not.mpr ?_)
    rw [D.pairs_old]
    exact mem_image_of_mem _ he
  rw [hh,one_mul]
  refine prod_congr rfl fun j _ => prod_congr rfl fun e he => ?_
  apply ite_eq_left
  rw [D.pairs_old]
  exact fun h => disjoint_left.mp (D.old_apart (some j) none (by simp))
    (mem_image_of_mem _ he) h

theorem incident_prod (F : Option J → Fac I V) (i : I) (hi : i ∈ D.O none)
    (x : Space I J → V) :
    mulF (D.lift D.mixEdges F) (D.mixAll.filter fun e => (none,i) ∈ e) x =
      F none {i,D.y none} (x ∘ D.σ none) *
      ∏ j, if D.Y j = i then mulF (F (some j)) (D.mixEdges (some j))
        (x ∘ D.σ (some j)) else 1 := by
  rw [mixAll, D.product_eq (.inr rfl), Fintype.prod_option]
  have hne : i ≠ D.y none := fun h => D.yout none (h ▸ hi)
  congr 1
  · let v := D.y none
    have hm : {i,v} ∈ D.mixEdges none := mem_image.mpr ⟨i,hi,rfl⟩
    rw [prod_eq_single_of_mem _ hm]
    · simp [v,σ]
    · intro e he h
      obtain ⟨k,_,rfl⟩ := mem_image.mp he
      have hk : i ≠ k := by intro e; subst k; exact h rfl
      simp [σ,hk,hne]
  · refine prod_congr rfl fun j _ => ?_
    by_cases h : D.Y j = i
    · rw [ite_eq_left h]
      refine prod_congr rfl fun e he => ?_
      apply ite_eq_left
      obtain ⟨k,_,rfl⟩ := mem_image.mp he
      rw [image_insert,image_singleton,D.σ_y]
      simp [leaf,h]
    · rw [ite_eq_right h]
      refine prod_eq_one fun e he => ?_
      obtain ⟨k,hk,rfl⟩ := mem_image.mp he
      rw [image_insert,image_singleton,D.σ_y,D.σ_private j hk]
      simp [leaf,Ne.symm h]

private def sides (j : J) : Finset (Space I J) := {D.hub,D.leaf j}

variable [Fintype I]

private def traceSet (b : Option J) : Finset (Space I J) := univ.image (D.σ b)

private def sector (j : J) : Finset (Space I J) :=
  (univ : Finset I).image fun i => (some j,i)

section
omit [Fintype J]
private theorem trace_center (v : Space I J) :
    v ∈ D.traceSet none ↔ v.1 = none := by
  rcases v with ⟨b,i⟩
  simp [traceSet,σ,eq_comm]

private theorem mem_sector (j : J) (v : Space I J) :
    v ∈ sector j ↔ v.1 = some j := by
  rcases v with ⟨b,i⟩
  simp [sector,eq_comm]

private theorem sectors_disjoint (j k : J) (h : j ≠ k) : Disjoint (sector (I:=I) j) (sector k) :=
  disjoint_left.mpr fun _ hj hk =>
    h (Option.some.inj ((mem_sector _ _ |>.mp hj).symm.trans (mem_sector _ _ |>.mp hk)))

private theorem excludes (j : J) : Disjoint (D.traceSet none) (sector j) := by
  refine disjoint_left.mpr fun v h h' => ?_
  rw [D.trace_center] at h
  rw [mem_sector,h] at h'
  contradiction

private theorem old_in (b : Option J) : D.old b ⊆ D.traceSet b :=
  image_subset_image (subset_univ _)

private theorem inside_center : insert D.hub (D.old none) ⊆ D.traceSet none := by
  intro x hx
  rcases mem_insert.mp hx with rfl|h
  · exact (D.trace_center _).mpr rfl
  · exact D.old_in none h

private theorem sides_center (j : J) : D.sides j ⊆ D.traceSet none := by
  intro x hx
  simp only [sides,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl <;> exact (D.trace_center _).mpr rfl

private theorem sides_child (j : J) : D.sides j ⊆ D.traceSet (some j) := by
  intro x hx
  simp only [sides,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact mem_image.mpr ⟨D.X j,mem_univ _,D.σ_X _⟩
  · exact mem_image.mpr ⟨D.y (some j),mem_univ _,D.σ_y _⟩

private theorem trace_sector (j : J) : D.traceSet (some j) ⊆ sector j ∪ D.sides j := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  by_cases h : i = D.X j
  · subst i
    rw [D.σ_X]
    exact mem_union_right _ (mem_insert_self ..)
  by_cases k : i = D.y (some j)
  · subst i
    rw [D.σ_y]
    exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))
  exact mem_union_left _ ((mem_sector j _).mpr (by simp [σ,h,k]))

private theorem private_sub (j : J) :
    insert D.hub (insert (D.leaf j) (D.priv j)) ⊆ D.traceSet (some j) := by
  intro x hx
  rcases mem_insert.mp hx with rfl|h
  · exact D.sides_child j (mem_insert_self ..)
  rcases mem_insert.mp h with rfl|h'
  · exact D.sides_child j (mem_insert_of_mem (mem_singleton_self _))
  exact image_subset_image (subset_univ _) h'

end
private theorem base_port (j : J) :
    D.traceSet none ⊆ (D.traceSet (some j))ᶜ ∪ D.sides j := by
  intro x hx
  by_cases h : x ∈ D.traceSet (some j)
  · rcases mem_union.mp (D.trace_sector j h) with h'|h'
    · exact (disjoint_left.mp (D.excludes j) hx h').elim
    · exact mem_union_right _ h'
  exact mem_union_left _ (mem_compl.mpr h)

private theorem child_port (j k : J) (hjk : k ≠ j) :
    D.traceSet (some k) ⊆ (D.traceSet (some j))ᶜ ∪ D.sides j := by
  intro x hx
  rcases mem_union.mp (D.trace_sector k hx) with h|h
  · refine mem_union_left _ (mem_compl.mpr fun he => ?_)
    rcases mem_union.mp (D.trace_sector j he) with h'|h'
    · exact disjoint_left.mp (sectors_disjoint k j hjk) h h'
    · exact disjoint_left.mp (D.excludes k) (D.sides_center _ h') h
  exact D.base_port j (D.sides_center k h)

private theorem edge_inside (e : Finset (Space I J)) (he : e ∈ D.oldAll ∪ D.mixAll) :
    ∃ b, e ⊆ D.traceSet b := by
  obtain ⟨b,u,_,rfl⟩ := D.source_edge e he
  exact ⟨b,image_subset_image (subset_univ _)⟩
variable [Fintype V]
theorem outside_family (π : Space I J → Prob V)
    (S : StarFibres π (D.old none) D.hub D.leaf D.priv)
    (a : (Space I J → V) → ℝ) (ha : Depends (D.old none) a) (hn : ∀ x, 0 ≤ a x)
    (P : Prob (Space I J → V)) (hp : ∀ x, P.w x = (Prob.pi π).w x * a x * S.R x)
    (b : Option J)
    (hf : ∀ i ∉ D.live b, ∀ x z, 0 < P.w x → 0 < P.w z → x (D.σ b i) = z (D.σ b i)) :
    ∃ (K : Type) (_ : Fintype K),
      Nonempty (Outside P (D.oldAll ∪ D.mixAll) (D.σ b) (D.live b) K) := by
  have hbase : Depends (D.traceSet none) (fun x => a x * S.tX x) := by
    intro x y h
    exact congrArg₂ (· * ·) (ha _ _ (fun i hi => h i (D.old_in none hi)))
      (S.dx _ _ (fun i hi => h i (D.inside_center hi)))
  have hsub (j : J) : Depends (D.traceSet (some j)) (S.tB j) := by
    intro x y h
    exact S.db j x y fun i hi => h i (D.private_sub j hi)
  cases b with
  | none =>
    refine ⟨J, inferInstance, ⟨{
      inj := D.slot_inj none
      π := π
      D := sector
      port := D.sides
      internal := fun x => a x * S.tX x
      sideFactor := S.tB
      disj := D.excludes
      distinct := sectors_disjoint
      cover := ?_
      port_sub := D.sides_center
      port_size := fun j => Finset.card_le_two
      i_dep := hbase
      i_nn := fun x => mul_nonneg (hn _) (S.nx _)
      e_dep := ?_
      e_nn := S.nb
      factor := ?_
      edges := ?_
      fixed := hf
    }⟩⟩
    · rintro ⟨b,i⟩
      cases b with
      | none => exact .inl ((D.trace_center _).mpr rfl)
      | some j => exact .inr ⟨j,(mem_sector j _).mpr rfl⟩
    · exact fun j x y h => hsub j x y fun i hi => h i (D.trace_sector j hi)
    · intro x
      rw [hp]
      unfold StarFibres.R
      ring
    · intro e he
      refine ⟨D.wire_edges _ he,?_⟩
      obtain ⟨b,hb⟩ := D.edge_inside e he
      cases b with
      | none => exact .inl hb
      | some j => exact .inr ⟨j,hb.trans (D.trace_sector j)⟩
  | some j =>
    let U := D.traceSet (some j)
    let R := Uᶜ ∪ D.sides j
    let ext := fun x => a x * S.tX x * ∏ k ∈ univ.erase j, S.tB k x
    have hdep : Depends R ext := by
      intro x y h
      refine congrArg₂ (· * ·) (hbase x y fun i hi => h i (D.base_port j hi)) ?_
      refine prod_congr rfl fun k hk => hsub k _ _ ?_
      exact fun i hi => h i (D.child_port j k (mem_erase.mp hk).1 hi)
    refine ⟨Unit,inferInstance,⟨{
      inj := D.slot_inj (some j)
      π := π
      D := fun _ => Uᶜ
      port := fun _ => D.sides j
      internal := S.tB j
      sideFactor := fun _ => ext
      disj := fun _ => disjoint_compl_right
      distinct := fun _ _ h => (h (Subsingleton.elim _ _)).elim
      cover := ?_
      port_sub := fun _ => D.sides_child j
      port_size := fun _ => Finset.card_le_two
      i_dep := hsub j
      i_nn := S.nb j
      e_dep := fun _ => hdep
      e_nn := fun _ x => mul_nonneg (mul_nonneg (hn x) (S.nx x))
        (prod_nonneg fun k _ => S.nb k x)
      factor := ?_
      edges := ?_
      fixed := hf
    }⟩⟩
    · intro i
      by_cases hi : i ∈ U
      · exact .inl hi
      · exact .inr ⟨(),mem_compl.mpr hi⟩
    · intro x
      rw [hp, Fintype.prod_unique]
      unfold ext StarFibres.R
      rw [← mul_prod_erase univ (fun k => S.tB k x) (mem_univ j)]
      ring
    · intro e he
      refine ⟨D.wire_edges _ he,?_⟩
      obtain ⟨b,hb⟩ := D.edge_inside e he
      cases b with
      | none => exact .inr ⟨(), hb.trans (D.base_port j)⟩
      | some k =>
        by_cases hk : k = j
        · subst k
          exact .inl hb
        · exact .inr ⟨(), hb.trans (D.child_port j k hk)⟩
end R3.Transfer.Wire

end

/- Bounds transferred to the shared slots of the star in Section 7 of
Hexagon 2612.02598v2. All pair powers are tested on the original measures. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Transfer.Wire

variable {I J V : Type} [DecidableEq I] [Fintype J] (D : Wire I J)

theorem lift_bound {E : Option J → Finset (Finset I)} (he : E = D.oldEdges ∨ E = D.mixEdges)
    {L : ℝ} {F : Option J → Fac I V} (h : ∀ b, BoundedFac (F b) (E b) L) :
    BoundedFac (D.lift E F) ((entries E).image D.dye) L := by
  intro t ht
  obtain ⟨⟨b,e⟩,he',rfl⟩ := mem_image.mp ht
  have he0 := mem_entries.mp he'
  change Depends (e.image (D.σ b)) (D.lift E F (e.image (D.σ b))) ∧
    ∀ x, 0 ≤ D.lift E F (e.image (D.σ b)) x ∧
      D.lift E F (e.image (D.σ b)) x ≤ Real.exp L
  constructor
  · intro x y hy
    rw [D.lift_on he F b e he0 x,D.lift_on he F b e he0 y]
    exact (h b e he0).1 _ _ fun i hi => hy _ (mem_image_of_mem _ hi)
  · intro x
    rw [D.lift_on he F b e he0 x]
    exact (h b e he0).2 _

private theorem log_prod_upper {T : Type} (s : Finset T) (f g : T → ℝ)
    (hn : ∀ t ∈ s, 0 ≤ g t) (h : ∀ t ∈ s, Real.log (f t) ≤ g t) :
    Real.log (∏ t ∈ s, f t) ≤ ∑ t ∈ s, g t := by
  by_cases hz : ∏ t ∈ s, f t = 0
  · rw [hz,Real.log_zero]
    exact sum_nonneg hn
  rw [Real.log_prod (fun i hi e => hz (prod_eq_zero hi e))]
  exact sum_le_sum h

theorem lift_log (F : Option J → Fac I V) (x : Space I J → V) :
    Real.log (mulF (D.lift D.oldEdges F) D.oldAll x) ≤
      ∑ b, ∑ e ∈ pairs (D.O b), max 0 (Real.log (F b e (x ∘ D.σ b))) := by
  rw [D.old_prod]
  apply log_prod_upper
  · exact fun _ _ => sum_nonneg fun _ _ => le_max_left ..
  · intro b _
    unfold kg mulF
    exact log_prod_upper _ _ _ (fun _ _ => le_max_left ..) (fun _ _ => le_max_right ..)

theorem lift_mixed_limit (F : Option J → Fac I V) (ℓ : Option J → Finset I → ℝ)
    (x : Space I J → V) (c : ℝ)
    (h : ∀ b, ∀ e ∈ D.mixEdges b, F b e (x ∘ D.σ b) ≤ Real.exp (ℓ b e + c)) :
    ∀ e ∈ D.mixAll, D.lift D.mixEdges F e x ≤
      Real.exp (D.lift D.mixEdges (fun b e _ => ℓ b e) e x + c) := by
  intro t ht
  obtain ⟨⟨b,e⟩,he,rfl⟩ := mem_image.mp ht
  change D.lift D.mixEdges F (e.image (D.σ b)) x ≤
    Real.exp (D.lift D.mixEdges (fun b e _ => ℓ b e) (e.image (D.σ b)) x + c)
  rw [D.lift_on (.inr rfl) _ b e (mem_entries.mp he),
    D.lift_on (.inr rfl) _ b e (mem_entries.mp he)]
  exact h b e (mem_entries.mp he)

theorem mix_contact (i : Space I J) (hi : i ∈ D.old none)
    (e e' : Finset (Space I J)) (he : e ∈ D.mixAll) (he' : e' ∈ D.mixAll)
    (h : i ∈ e) (h' : i ∈ e') (hne : e ≠ e') :
    (∃ j, e' = D.dye (none,{D.Y j,D.y none})) ∨
      ∃ j f, f ∈ D.mixEdges (some j) ∧ e' = D.dye (some j,f) := by
  obtain ⟨j,rfl⟩ := D.repeated_arm i hi e e' he he' h h' hne
  obtain ⟨⟨b,u⟩,hu,hs⟩ := mem_image.mp he'
  have hmm := mem_entries.mp hu
  cases b with
  | some k => exact .inr ⟨k,u,hmm,hs.symm⟩
  | none =>
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hmm
    have hh : D.leaf j ∈ ({a,D.y none} : Finset I).image (D.σ none) :=
      by rw [← hs] at h'
         exact h'
    rw [image_insert,image_singleton] at hh
    rcases mem_insert.mp hh with h1|h2
    · have ea : D.Y j = a := congrArg Prod.snd h1
      subst a
      exact .inl ⟨j,hs.symm⟩
    · exact (D.hub_ne j (congrArg Prod.snd (mem_singleton.mp h2).symm)).elim

variable [Fintype I] [Fintype V] [Nonempty V]

private theorem project_pair (π : Space I J → Prob V) (a : Space I J → ℝ)
    (U : Option J → Fac I V) (b : Option J) (s : Finset I) (hs : s ∈ D.mixEdges b)
    (hr : RectPower (π ∘ D.σ b) (U b) s (a ∘ D.σ b) 4) :
    RectPower π (D.lift D.mixEdges U) (D.dye (b,s)) a 4 := by
  intro i j hij he A B
  change s.image (D.σ b) = {i,j} at he
  obtain ⟨k,_,rfl⟩ := mem_image.mp (show i ∈ s.image (D.σ b) by rw [he]; simp)
  obtain ⟨l,_,rfl⟩ := mem_image.mp (show j ∈ s.image (D.σ b) by rw [he]; simp)
  have hkl : k ≠ l := fun e => hij (congrArg (D.σ b) e)
  have es : s = {k,l} := by
    apply image_injective (D.slot_inj b)
    rw [image_insert,image_singleton,he]
  have h := hr k l hkl es A B
  rw [← project_pi π (D.σ b) (D.slot_inj b),Prob.avg_map] at h
  refine le_trans (le_of_eq ?_) h
  apply congrArg (Prob.pi π).avg
  funext x
  change (if A (x (D.σ b k)) ∧ B (x (D.σ b l)) then
    D.lift D.mixEdges U (s.image (D.σ b)) x else 0) = _
  rw [D.lift_on (.inr rfl) U b s hs]
  rfl

theorem lift_power (π : Space I J → Prob V) (a : Space I J → ℝ)
    (U : Option J → Fac I V)
    (h₀ : ∀ j, RectPower (π ∘ D.σ none) (U none) {D.Y j,D.y none}
        (a ∘ D.σ none) 4)
    (h₁ : ∀ j e, e ∈ D.mixEdges (some j) →
      RectPower (π ∘ D.σ (some j)) (U (some j)) e (a ∘ D.σ (some j)) 4) :
    ∀ i ∈ D.old none, ∀ e ∈ D.mixAll, i ∈ e → ∀ e' ∈ D.mixAll, i ∈ e' → e' ≠ e →
      RectPower π (D.lift D.mixEdges U) e' a 4 := by
  intro i hi e he h e' he' h' hne
  rcases D.mix_contact i hi e e' he he' h h' hne.symm with ⟨j,rfl⟩|⟨j,s,hs,rfl⟩
  · exact D.project_pair π a U none _ (mem_image.mpr ⟨_,D.own j,rfl⟩) (h₀ j)
  · exact D.project_pair π a U (some j) _ hs (h₁ j s hs)

end R3.Transfer.Wire

end
