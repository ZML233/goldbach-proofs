import Conjectures.Cuts.Refute7e056058e0767656293a7779.P004
import Conjectures.Cuts.Refute7e056058e0767656293a7779.P012

/-! At a joint step each uncertified role uses one fixed label.
Each receiver remembers its actual incident label. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Site
open Params

variable {V : Type} [Fintype V] {p k q : ℕ} {G : Input V p k q}

namespace Choice

abbrev J (x : Choice G) := ↥(x.x.f.A \ x.x.f.C)

def tag (x : Choice G) (j : x.J) : Slot p k q := (j.val,0)

def send (x : Choice G) (j : x.J) : Park G :=
  ⟨x,x.tag j,(Finset.mem_sdiff.mp j.property).1,(Finset.mem_sdiff.mp j.property).2⟩

end Choice

structure Team (x : Choice G) where
  cold : ¬ x.x.f.hot
  recv : x.J → Park G
  link : ∀ j, (recv j).face = x.x.f.port (x.tag j)

namespace Team
variable {x : Choice G} (w : Team x)

def block : Option x.J → Choice G
  | none => x
  | some j => (w.recv j).toChoice

def X (j : x.J) : Idx p k q := Sum.inl (w.recv j).i

def Y (x : Choice G) (j : x.J) : Idx p k q := Sum.inl (x.tag j)

theorem same_role (j : x.J) : (w.recv j).i.1 = j.val := by
  have he := congrArg Port.role (w.link j)
  exact he.trans (x.x.ports _ (x.send j).active).1

def retained : Prop :=
  ∃ y : Live G, y.age = x.x.age + 1 ∧ y.f.need ⊆ x.x.f.need

def promoted (x : Choice G) : Prop :=
  ∃ b : Birth G, b.face.age = x.x.age + 1 ∧ b.ports ⊆ x.x.f.need ∧
    ∃ y : Live G, y.age = x.x.age + 1 ∧ y.f.need ⊆ insert b.face x.x.f.need

def received (w : Team x) : Prop :=
  ∃ j : x.J, ∃ y : Live G, y.age = (w.recv j).x.age + 1 ∧
    y.f.need ⊆ insert (x.send j).face (w.recv j).ports

def outcome : Prop := Goal G ∨ retained (x := x) ∨ promoted x ∨ received w

end Team

end R3.Site

end

/-!
Uniform choice of screens at the end of Section 11 of Hexagon 2612.02598v2.
The failure graphs need only cover inactive pairs. Allowing overlaps makes
their definition independent of the order of the roles.
-/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3
open Params

variable {V : Type} [Fintype V] {p k q : ℕ}

def OnScreen (ν : Prob V) (S : V → Prop) (r : ℝ) (ξ : Prob V) : Prop :=
  ξ.dom r ν ∧ ∀ x, 0 < ξ.w x → S x

private def markFlag (S : V → Prop) (x : V) : ℝ :=
  if S x then 1 else 0

omit [Fintype V] in
private theorem markFlag_nn (S : V → Prop) (x : V) : 0 ≤ markFlag S x := by
  unfold markFlag
  split <;> norm_num

theorem restrict_screen (ν : Prob V) (S : V → Prop)
    (h : ν.mass (fun x => ¬ S x) ≤ 1/2) :
    ∃ μ : Prob V, μ.dom 1 ν ∧ ∀ x, 0 < μ.w x → S x := by
  let m := ν.mass S
  have htot : m + ν.mass (fun x => ¬ S x) = 1 := by
    change ν.avg (markFlag S) + ν.avg (markFlag (fun x => ¬ S x)) = 1
    rw [← Prob.avg_add]
    refine Eq.trans ?_ ν.avg_one
    apply congrArg ν.avg
    funext x
    by_cases hs : S x <;> simp [markFlag,hs]
  have hm : 1/2 ≤ m := by linarith
  have hp : 0 < m := by linarith
  let μ : Prob V := {
    w := fun x => ν.w x * markFlag S x / m
    nn := fun x => div_nonneg (mul_nonneg (ν.nn x) (markFlag_nn S x)) hp.le
    total := by
      rw [← sum_div]
      exact div_self hp.ne' }
  refine ⟨μ, dom_double ?_, ?_⟩
  · intro x
    change ν.w x * markFlag S x / m ≤ _
    apply (div_le_iff₀ hp).mpr
    by_cases hs : S x
    · rw [show markFlag S x = 1 by simp [markFlag,hs]]
      linarith only [mul_le_mul_of_nonneg_left hm (ν.nn x)]
    rw [show markFlag S x = 0 by simp [markFlag,hs], mul_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (ν.nn x)) hp.le
  · intro x hx
    by_contra h'
    change 0 < ν.w x * markFlag S x / m at hx
    simp [markFlag, h'] at hx

theorem screen_union {I : Type} (ν : Prob V) (A : Finset I)
    (S₀ : V → Prop) (S : I → V → Prop) (δ : ℝ)
    (h0 : ν.mass (fun x => ¬ S₀ x) ≤ δ)
    (h : ∀ i ∈ A, ν.mass (fun x => ¬ S i x) ≤ δ) :
    ν.mass (fun x => ¬ (S₀ x ∧ ∀ i ∈ A, S i x)) ≤ (A.card + 1 : ℝ) * δ := by
  let f := fun i => markFlag (fun x => ¬ S i x)
  let f0 := markFlag (fun x => ¬ S₀ x)
  let F := markFlag (fun x => ¬ (S₀ x ∧ ∀ i ∈ A, S i x))
  have point (x) : F x ≤ f0 x + ∑ i ∈ A, f i x := by
    have hn (i) (_ : i ∈ A) : 0 ≤ f i x := markFlag_nn _ _
    have hn0 : 0 ≤ f0 x := markFlag_nn _ _
    by_cases he : S₀ x ∧ ∀ i ∈ A, S i x
    · rw [show F x = 0 by unfold F markFlag; split; contradiction; rfl]
      exact add_nonneg hn0 (sum_nonneg hn)
    rw [show F x = 1 by simp [F,markFlag,he]]
    by_cases hs : S₀ x
    · obtain ⟨i,hi,hi'⟩ := not_forall.mp (fun H => he ⟨hs,H⟩) |>.imp
        (fun i => fun h' => not_imp.mp h')
      have low := single_le_sum hn hi
      rw [show f i x = 1 by simp [f,markFlag,hi']] at low
      exact low.trans (le_add_of_nonneg_left hn0)
    rw [show f0 x = 1 by simp [f0,markFlag,hs]]
    exact le_add_of_nonneg_right (sum_nonneg hn)
  have ht := ν.avg_mono point
  rw [Prob.avg_add, Prob.avg_sum] at ht
  refine ht.trans ?_
  have h1 : ∑ i ∈ A, ν.avg (f i) ≤ ∑ _i ∈ A, δ := sum_le_sum h
  apply (add_le_add h0 h1).trans
  rw [sum_const, nsmul_eq_mul]
  exact le_of_eq (by ring)

def roleClass (A : Finset (Site.Label p q)) (j : Fin q) : Finset (Fin (2^p)) :=
  univ.filter fun s => (j,s) ∈ A

theorem roleClass_mem {A : Finset (Site.Label p q)} {j : Fin q} {s : Fin (2^p)} :
    s ∈ roleClass A j ↔ (j,s) ∈ A := by simp [roleClass]

theorem screen_to_parent {G : Site.Input V p k q} {ν ξ : Prob V}
    (hν : ν.dom (lawCost p k - 1) G.π) (hξ : ξ.dom (rCost p k+1) ν) :
    ξ.dom (rCost p (k+1)) G.π := by
  apply dom_via hξ hν
  rw [lawCost, r_step]
  have hp : 1 ≤ p := G.hk.trans G.small.le
  have hs := mul_le_mul_of_nonneg_left (sc_two hp 900) (r_pos p k).le
  linarith only [hs,r_pos p k]

def SplitActive (G : Site.Input V p k q) (A C : Finset (Site.Label p q))
    (t₀ : Fin (2^k)) (g : Site.Label p q → Fin (2^k) → V → V → ℝ)
    (p₀ : ℝ) (j : Fin q) : V → V → Prop :=
  activePair (G.E j) (roleClass A j) (roleClass C j) t₀ (fun s => g (j,s)) p₀

def ChildTest (G : Site.Input V p k q) (Move : Prop)
    (C : Finset (Site.Label p q)) (t₀ : Fin (2^k))
    (g : Site.Label p q → Fin (2^k) → V → V → ℝ) (ν : Prob V) (p₀ : ℝ)
    (r : Site.Label p q) (S : V → Prop) : Prop :=
  ∀ B : V → V → Prop, PairOK B →
    (∀ x y, B x y → G.E r.1 x y ∧ ∀ i, (r ∈ C ∨ i = t₀) → g r i x y < p₀) →
    ∀ ξ : Fin (2^k) → Prob V, (∀ i, OnScreen ν S (rCost p k+1) (ξ i)) →
    ∀ W : Fin (2^k) → Fin (2^k) → V → V → ℝ,
      (∀ i j, i < j → Weight p (dCost p k) (ξ i) (ξ j) (W i j)) →
    Real.exp (-(dCost p k)) <
      (Prob.pi ξ).avg (fun x => if Clique G.c true B x then pairProd W x else 0) →
    Move

private theorem empty_rare (G : Site.Input V p k q) (μ : Prob V) {B : V → V → Prop}
    (h : ∀ v w, ¬ B v w) : Rare p G.c k μ B := by
  have hk : 2 ≤ 2^k := by
    simpa only [pow_one] using Nat.pow_le_pow_right (n := 2) (by decide) G.hk
  let i : Fin (2^k) := ⟨0,by omega⟩
  let j : Fin (2^k) := ⟨1,by omega⟩
  have hne : i ≠ j := fun he => Nat.zero_ne_one (congrArg Fin.val he)
  have hc (x : Fin (2^k) → V) : ¬ Clique G.c true B x :=
    fun h' => h _ _ (h'.2.1 i j hne)
  intro ξ _ W _
  simp only [hc,ite_false,Prob.avg_zero]
  exact (Real.exp_pos _).le

/-- The common screen is formed before choosing a failing law or a failing weighted list. -/
theorem split_or_move (G : Site.Input V p k q) (Move : Prop)
    (A C : Finset (Site.Label p q)) (t₀ : Fin (2^k))
    (g : Site.Label p q → Fin (2^k) → V → V → ℝ) (ν : Prob V) (p₀ δ : ℝ)
    (hs : ∀ r i x y, g r i x y = g r i y x)
    (hν : ν.dom (lawCost p k - 1) G.π)
    (hδ : (A.card + 1 : ℝ)*δ ≤ 1/2)
    (hp : ∃ S : V → Prop, ν.mass (fun x => ¬ S x) ≤ δ ∧
      ∀ ξ : Prob V, OnScreen ν S (rCost p k+1) ξ → ∀ j,
        (sc p 3)⁻¹ < ξ.pairMass (SplitActive G A C t₀ g p₀ j) → Move)
    (ht : ∀ r ∈ A, ∃ S : V → Prop, ν.mass (fun x => ¬ S x) ≤ δ ∧
        ChildTest G Move C t₀ g ν p₀ r S) :
    Site.Goal G ∨ Move := by
  by_cases move : Move
  · exact Or.inr move
  left
  obtain ⟨S₀,h₀,hp⟩ := hp
  have chooseS (r : Site.Label p q) :
      ∃ S : V → Prop, r ∈ A → ν.mass (fun x => ¬ S x) ≤ δ ∧
        ChildTest G Move C t₀ g ν p₀ r S := by
    by_cases hr : r ∈ A
    · obtain ⟨S,hs'⟩ := ht r hr
      exact ⟨S,fun _ => hs'⟩
    exact ⟨fun _ => True,fun h => (hr h).elim⟩
  choose S hS using chooseS
  have hsum := screen_union ν A S₀ S δ h₀ (fun r hr => (hS r hr).1)
  obtain ⟨μ,hμ,hμS⟩ := restrict_screen _ _ (hsum.trans hδ)
  have sub (ξ : Prob V) (h : ξ.dom (rCost p k) μ) :
      ξ.dom (rCost p k+1) ν := dom_chain h hμ
  have good (ξ : Prob V) (h : ξ.dom (rCost p k) μ) (x : V) (hx : 0 < ξ.w x) :
      S₀ x ∧ ∀ r ∈ A, S r x :=
    hμS x ((μ.nn x).lt_of_ne (Ne.symm (dom_support h hx.ne')))
  choose B hB hb ha using fun j : Fin q => cover_pairs (G.E j) (G.valid j)
    (roleClass A j) (roleClass C j) t₀ (fun s => g (j,s)) p₀ (fun s => hs (j,s))
  refine ⟨μ,B,hB,?_,fun ξ h => screen_to_parent (G:=G) hν (sub ξ h),?_⟩
  · intro j l
    by_cases hr : (j,l) ∈ A
    · intro ξ hξ W hW
      apply le_of_not_gt
      intro hbad
      apply move
      refine (hS (j,l) hr).2 _ (hB j l) ?_ ξ ?_ W hW hbad
      · intro x y h
        have hw := hb j l x y h
        refine ⟨hw.1, fun i hi => hw.2.2 i ?_⟩
        exact hi.imp_left roleClass_mem.mpr
      · exact fun i => ⟨sub _ (hξ i),fun x hx => (good _ (hξ i) x hx).2 _ hr⟩
    · exact empty_rare G μ (fun x y he => hr (roleClass_mem.mp (hb j l x y he).2.1))
  · intro ξ hξ j
    have hon : OnScreen ν S₀ (rCost p k+1) ξ :=
      ⟨sub ξ hξ,fun x hx => (good ξ hξ x hx).1⟩
    have hact : ξ.pairMass (SplitActive G A C t₀ g p₀ j) ≤ (sc p 3)⁻¹ :=
      le_of_not_gt (fun h => move (hp ξ hon j h))
    exact le_trans ((ξ.prod ξ).mass_mono (fun z h => ha j z.1 z.2 h.1 h.2)) hact

end R3

end

/-! The receiver's certificate and copied trial in Section 8. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Pressure
open Params
variable {q n a : ℕ} {V : Type} [Fintype V]
  {A : OptProblem (Pos q n a) V}

def leafCost (p : ℕ) : ℝ := 1/(10^4 * (t p:ℝ)^3)
def leafTol (p : ℕ) : ℝ := 1/(1000 * (t p:ℝ))^6

def insertMap (L : Finset (Role q n)) (r : Role q n) (i₀ : Fin a) :=
  relabel L {r} (fun _ => i₀) (some (fstY q n a))

def insertPrior (Z : OptResult A) (L : Finset (Role q n)) (r : Role q n) (i₀ : Fin a)
    (ξ : Fin a → Prob V) (i : Pos q n a) : Prob V :=
  match i with
  | .inl (s,j) => if s = r then ξ j else Z.ν (insertMap L r i₀ i)
  | .inr _ => Z.ν (insertMap L r i₀ i)

def insertRate (p : ℕ) (A : OptProblem (Pos q n a) V)
    (r : Role q n) (i : Pos q n a) : ℝ :=
  match i with
  | .inl (s,_) => if s = r then alphaPacket p else A.α i
  | .inr _ => A.α i

def install (p : ℕ) (Z : OptResult A) (c : Finset V → Bool)
    (E : Fin q → V → V → Prop) (L C : Finset (Role q n)) (gate : Gate q n a V)
    (r : Role q n) (i₀ : Fin a) (ξ : Fin a → Prob V) :
    OptProblem (Pos q n a) V :=
  target A A.future (hard c E L (insert r C) (gate ∘ copy {r} (fun _ => i₀)))
    (insertPrior Z L r i₀ ξ) (insertRate p A r) (copyCap p A (insertMap L r i₀))

def Packet (p k : ℕ) (Z : OptResult A) (c : Finset V → Bool)
    (E : Fin q → V → V → Prop) (r : Role q n) (i₀ : Fin a) (ξ : Fin a → Prob V)
    (F : (Fin a → V) → Prop) (W : Fin a → Fin a → V → V → ℝ) : Prop :=
  let X : Pos q n a := .inl (r,i₀)
  let Y := fstY q n a
  let M := packetMask F W (cap p)
  let G := response (Z.ν Y) (pairAt Z.K X Y) (blueMark c)
  (∀ x, F x → Clique c true (E r.1) x) ∧
  (∀ i j, i < j → Weight p (dCost p k) (ξ i) (ξ j) (W i j)) ∧
  Real.exp (-(dCost p k))/2 ≤ (Prob.pi ξ).avg (fun x => if F x then pairProd W x else 0) ∧
  ∀ i j, i ≠ j →
    (Prob.pi ξ).avg (fun x => M x * G (x i) (x j)) ≤
      5 * leafCost p * (Prob.pi ξ).avg M

def Insertable (p k : ℕ) (Z : OptResult A) (c : Finset V → Bool)
    (E : Fin q → V → V → Prop) (L C : Finset (Role q n)) (gate : Gate q n a V)
    (r : Role q n) (i₀ : Fin a) : Prop :=
  let X : Pos q n a := .inl (r,i₀)
  ∃ S : V → Prop, (Z.ν X).mass (fun x => ¬ S x) ≤ leafTol p ∧
    ∀ ξ : Fin a → Prob V,
      (∀ i, (ξ i).dom (rCost p k + 2) (Z.ν X)) →
      (∀ i x, 0 < (ξ i).w x → S x) →
    ∀ F W, Packet p k Z c E r i₀ ξ F W →
      let B := install p Z c E L C gate r i₀ ξ
      ∃ T : OptTrial B, B.energy T.Q T.M ≤ Z.E + ins p k / 2

def InsertionAt (p : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (q n a k : ℕ),
    1 ≤ k → k ≤ p → 2 ≤ a →
    ∀ (A : OptProblem (Pos q n a) V) (Z : OptResult A),
    Post p k Z → ∀ (c : Finset V → Bool) (E : Fin q → V → V → Prop)
      (L C : Finset (Role q n)) (gate : Gate q n a V) (r : Role q n) (i₀ : Fin a),
    C ⊆ L → r ∈ L → r ∉ C → A.future = future a L → A.hard = hard c E L C gate →
    A.α (.inl (r,i₀)) = alphaOne p k →
    Cheap p Z c E L C {r} gate 1 ∨ Insertable p k Z c E L C gate r i₀
end R3.Pressure

end

/-!
For each local choice we fill the labelled ports from any supplied set
of messages. Equal port summaries may use the same message. A return to a
neighbour constructs its new record using only its other summaries and the
one newly parked sender. This implements the branch copying in Section 12
without retaining a global tree.
-/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Site
open Params

variable {V : Type} [Fintype V] {p k q : ℕ} {G : Input V p k q}

def Start (G : Input V p k q) : Prop := ∃ x : Live G, x.f.need = ∅
def Down (x : Live G) : Prop := ∃ y : Live G, y.age = x.age+1 ∧ y.f.need ⊆ x.f.need
def Decide (G : Input V p k q) : Prop :=
  ∀ x : Live G, Down x ∨ ∃ S : Transfer.Sender x.z.Q x.A.future,
    Transfer.Valid p x.z S ∧ S.acceptable x.A.old (Transfer.centreLoss p)
def Evaluate (G : Input V p k q) : Prop := ∀ (x : Choice G) (w : Team x), w.outcome

lemma Live.younger (y : Live G) {i : ℕ} (hy : y.age = i+1) :
    y.credit < nloc p - i := by
  have := y.age_le
  unfold credit
  omega

lemma Park.sub (w : Park G) : w.ports ⊆ w.x.f.need := by
  rintro _ ⟨j,hj,_,rfl⟩
  exact ⟨j,hj,rfl⟩

lemma Park.not_fresh (w : Park G) : w.face.kind ≠ .fresh := by
  unfold face
  dsimp only
  split <;> simp

private theorem park_fill (x : Choice G) (cold : ¬x.x.f.hot)
    (W : Set (Msg G)) (hw : x.x.f.need ⊆ Msg.face '' W) :
    ∃ f : Team x, ∀ j, Msg.park (f.recv j) ∈ W := by
  have h (j : x.J) :
      ∃ w : Park G, Msg.park w ∈ W ∧ w.face = x.x.f.port (x.tag j) := by
    have hm : x.x.f.port (x.tag j) ∈ x.x.f.need :=
      ⟨x.tag j,(x.send j).active,rfl⟩
    obtain ⟨m,hmem,he⟩ := hw hm
    cases m with
    | park r => exact ⟨r,hmem,he⟩
    | birth b =>
      exfalso
      apply cold
      exact ⟨x.tag j,(x.send j).active, (congrArg Port.kind he.symm).trans b.fresh⟩
  choose f hmem hf using h
  exact ⟨⟨cold,f,hf⟩,hmem⟩

private def Escapes (x : Live G) (W : Set (Msg G)) : Prop :=
  Goal G ∨
  (∃ y : Live G, y.credit < x.credit ∧ ∀ u ∈ y.f.need, u ∈ x.f.need ∨
    ∃ m : Msg G, m.face = u ∧ m.credit ≤ x.credit ∧ m.ports ⊆ x.f.need) ∨
  ∃ r ∈ W, ∃ s : Msg G, s.credit ≤ x.credit ∧ s.ports ⊆ x.f.need ∧
    ∃ y : Live G, y.credit < r.credit ∧ y.f.need ⊆ insert s.face r.ports

private lemma escapes_down (x : Live G) (W : Set (Msg G)) (h : Down x) :
    Escapes x W := by
  obtain ⟨y,hy,hs⟩ := h
  exact Or.inr (Or.inl ⟨y,y.younger hy,fun _ h' => Or.inl (hs h')⟩)

private lemma escapes_hot (x : Choice G)
    (W : Set (Msg G)) (hw : x.x.f.need ⊆ Msg.face '' W)
    (hh : x.x.f.hot) : Escapes x.x W := by
  obtain ⟨i,hi,hk⟩ := hh
  obtain ⟨m,hm,he⟩ := hw (show x.x.f.port i ∈ x.x.f.need from ⟨i,hi,rfl⟩)
  cases m with
  | park w =>
    exact (w.not_fresh ((congrArg Port.kind he).trans hk)).elim
  | birth b =>
    let w : Park G := ⟨x,i,hi,(x.x.ports i hi).2.2 hk⟩
    obtain ⟨y,hy,hn⟩ := b.reply w he.symm
    exact Or.inr (Or.inr ⟨.birth b,hm,.park w,le_rfl,w.sub,y,y.younger hy,hn⟩)

private lemma escapes_team (x : Choice G) (f : Team x)
    (W : Set (Msg G)) (hw : ∀ j, Msg.park (f.recv j) ∈ W)
    (h : f.outcome) : Escapes x.x W := by
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact escapes_down x.x W h
  · obtain ⟨b,ha,hb,y,hy,hs⟩ := h
    refine Or.inr (Or.inl ⟨y,y.younger hy,?_⟩)
    intro u hu
    rcases Set.mem_insert_iff.mp (hs hu) with rfl | hmem
    · refine Or.inr ⟨.birth b,rfl,?_,hb⟩
      change nloc p - b.face.age ≤ nloc p - x.x.age
      omega
    exact Or.inl hmem
  · obtain ⟨j,y,hy,hsub⟩ := h
    exact Or.inr (Or.inr ⟨.park (f.recv j),hw j,.park (x.send j),le_rfl,
      (x.send j).sub,y,y.younger hy,hsub⟩)

theorem resolve (G : Input V p k q)
    (start : Start G) (decideStep : Decide G) (work : Evaluate G) : Goal G := by
  apply Station.close Live.credit Msg.credit Msg.face (fun x : Live G => x.f.need)
    Msg.ports (Goal G) start
  intro x W hw
  rcases decideStep x with h | ⟨S,hs,hacc⟩
  · exact escapes_down _ _ h
  let c : Choice G := ⟨x,S,hs,hacc⟩
  by_cases hh : c.x.f.hot
  · exact escapes_hot c W hw hh
  obtain ⟨f,hf⟩ := park_fill c hh W hw
  exact escapes_team c f W hf (work c f)

theorem assemble
    (h : ∀ᶠ p : ℕ in atTop, ∀ (V : Type) [Fintype V] [Nonempty V],
      ∀ k q : ℕ, ∀ G : Input V p k q, Start G ∧ Decide G ∧ Evaluate G) :
    Splitting := by
  filter_upwards [h,carry_scale,eventually_ge_atTop 1] with p hp hs hp1
  intro V _ _ _ c blue red
  refine ⟨Rare p c,rare_top red,fun _ _ hE he => rare_first hp1 hE he,?_⟩
  intro k q hk hkp hq hq' π E hE he
  let G : Input V p k q := ⟨c,π,E,hE,he,blue,hk,hkp,hq,hq',hs k hkp.le⟩
  obtain ⟨h₁,h₂,h₃⟩ := hp V k q G
  exact resolve G h₁ h₂ h₃

end R3.Site

end

/-! Fill the star of blocks with the present choices of receivers. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Site

open Params

variable {V : Type} [Fintype V] {p k q : ℕ} {G : Input V p k q}

lemma Live.ordinary (l : Live G) (i : Idx p k q) (hi : i ∈ l.A.old) :
    l.A.α i = alphaPre p := by
  have ho : i ∉ l.A.future := (mem_sdiff.mp hi).2
  rw [l.future_eq] at ho
  rw [l.rate, Frame.rate, ite_eq_right ho]

lemma Live.future_rate (l : Live G) (i : Idx p k q) (hi : i ∈ l.A.future) :
    l.A.α i = if l.f.hot then alphaMid p else alphaTwo p k := by
  rw [l.future_eq] at hi
  rw [l.rate, Frame.rate, ite_eq_left hi]

lemma Live.future_rate_le (l : Live G) (i : Idx p k q) (hi : i ∈ l.A.future) :
    l.A.α i ≤ alphaPre p := by
  rw [l.future_rate i hi]
  obtain ⟨_,h₁,h₂,h₃,_⟩ := G.scale.alpha_ok
  split
  · exact h₃
  · exact h₁.trans (h₂.trans h₃)

namespace Team
variable {x : Choice G} (w : Team x)

lemma labels_small (x : Choice G) : Fintype.card (Option x.J) ≤ 1+q*2^p := by
  have h : Fintype.card x.J ≤ Fintype.card (Label p q) := by
    exact Fintype.card_le_of_injective (fun a : x.J => a.val) Subtype.val_injective
  simp only [Label, Role, Fintype.card_prod, Fintype.card_fin] at h
  rw [Fintype.card_option]
  omega

lemma y_injective (x : Choice G) : Function.Injective (Y x) := by
  intro j l h
  exact Subtype.ext (congrArg Prod.fst (Sum.inl.inj h))

lemma y_mem (x : Choice G) (j : x.J) : Y x j ∈ x.x.A.old :=
  x.x.old_inl _ (x.send j).active

lemma y_acceptable (x : Choice G) :
    x.S.acceptable (univ.image (Y x)) (Transfer.centreLoss p) := by
  have hs : univ.image (Y x) ⊆ x.x.A.old := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact y_mem x j
  refine ⟨fun i hi => x.accept.1 i (hs hi), ?_⟩
  apply le_trans _ x.accept.2
  apply x.x.z.Q.mass_mono
  rintro u ⟨i,hi,h⟩
  exact ⟨i,hs hi,h⟩

lemma accept_gate (j : x.J) (u : Idx p k q → V) (hu : 0 < x.x.z.Q.w u) :
    (w.recv j).S.gate (w.X j) (u (Y x j)) (u x.S.sel) := by
  have hy := (congrArg (fun S => x.S.sel ∈ S) x.x.future_eq).mp x.S.sel_mem
  have hg := (x.x.supports u hu x.S.sel hy).2.1 (x.tag j).1 (x.send j).active (x.tag j).2
  change x.x.f.gate (x.tag j) (u (Y x j)) (u x.S.sel) at hg
  unfold Frame.gate at hg
  rw [← w.link j] at hg
  exact hg

def inc (j : x.J) : ℝ :=
  oldShift p k (w.recv j).face.kind x.x.age

lemma inc_nn (j : x.J) : 0 ≤ w.inc j := by
  have h₁ := r_pos p k
  have h₂ := carryPre_one p
  have h₃ := carryOne_one p k
  unfold inc
  cases (w.recv j).face.kind <;> simp only [oldShift] <;> positivity

lemma inc_bound (j : x.J) : w.inc j ≤ shiftPre p k := by
  unfold inc
  linarith only [G.scale.old_le x.x.age_le (w.recv j).face.kind]

lemma prior_shift (j : x.J) :
    (x.x.z.Q.marg (Y x j)).dom (w.inc j) ((w.recv j).x.z.ν (w.recv j).S.sel) := by
  have h := (x.x.density (Y x j)).2.1 (x.tag j) rfl (x.send j).active
  rw [← w.link j] at h
  exact h.1

lemma small (j : x.J) :
    (w.recv j).x.A.α (w.recv j).S.sel * (w.inc j + 10) ≤ (sc p 710)⁻¹ := by
  rw [(w.recv j).x.future_rate _ (w.recv j).S.sel_mem]
  unfold inc Park.face
  dsimp only
  split
  · exact G.scale.first_small x.x.age_le
  · exact G.scale.joint_small x.x.age_le

def meeting (hs : SizeScale p k q) : Transfer.Meeting p k (Idx p k q) V x.J where
  A j := (w.block j).x.A
  Z j := (w.block j).x.z
  S j := (w.block j).S
  pre j := (w.block j).x.pre
  val j := (w.block j).valid
  first := fstY q (2^p) (2^k)
  first_in j := (w.block j).x.first
  Y := Y x
  X := w.X
  inj := y_injective x
  Yold := y_mem x
  Xold j := (w.recv j).x.old_inl _ (w.recv j).active
  size := (Nat.mul_le_mul_right _ (labels_small x)).trans hs.team
  passed := y_acceptable x
  accepted := w.accept_gate
  inc := w.inc
  inc_nn := w.inc_nn
  inc_bound := w.inc_bound
  prior_shift := w.prior_shift
  small := w.small
  ordinary j := (w.block j).x.ordinary
  cent := by
    change x.x.A.α x.S.sel = _
    rw [x.x.future_rate _ x.S.sel_mem, ite_eq_right w.cold]
  neigh j := (w.recv j).x.future_rate_le _ (w.recv j).S.sel_mem

end Team
end R3.Site

end

/-!
An uncertified role either issues a certificate request on the other site
or has small weighted clique mass for every admissible list of leaf laws.
-/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3
open Params Site

variable {V : Type} [Fintype V] {p k q : ℕ}

structure PairedRow (ν μ : Prob V) (K : V → V → ℝ) : Prop where
  nn : ∀ x y, 0 ≤ K x y
  row : ∀ x, 0 < ν.w x → μ.avg (K x) = 1
  col : ∀ y, 0 < μ.w y → ν.avg (fun x => K x y) = 1

def RowGap (νv μv νw μw : Prob V) (Kv Kw : V → V → ℝ) : ℝ :=
  ∑ x, ∑ y, |νv.w x * μv.w y * Kv x y - νw.w x * μw.w y * Kw x y|

def InsertRequest (G : Input V p k q) (Move : Prop) (r : Label p q)
    (ν μ : Prob V) (S : V → Prop) (K : V → V → ℝ) (p₀ : ℝ) : Prop :=
  ∀ ξ : Fin (2^k) → Prob V, (∀ i, OnScreen ν S (rCost p k+2) (ξ i)) →
    ∀ F : (Fin (2^k) → V) → Prop, (∀ x, F x → Clique G.c true (G.E r.1) x) →
    ∀ W : Fin (2^k) → Fin (2^k) → V → V → ℝ,
      (∀ i j, i < j → Weight p (dCost p k) (ξ i) (ξ j) (W i j)) →
    Real.exp (-(dCost p k))/2 ≤ (Prob.pi ξ).avg (fun x => if F x then pairProd W x else 0) →
    (∀ i j, i ≠ j →
      (Prob.pi ξ).avg (fun x => packetMask F W (cap p) x *
        response μ K (blueMark G.c) (x i) (x j)) ≤
      5*p₀*(Prob.pi ξ).avg (packetMask F W (cap p))) → Move

private theorem marker_rebase {νv νw ξ : Prob V} {S R : V → Prop} {r : ℝ}
    (h : ∀ x, S x → R x ∧ 0 < νv.w x ∧ νv.w x ≤ 2*νw.w x)
    (ha : OnScreen νv S (r+1) ξ) : OnScreen νw R (r+2) ξ := by
  refine ⟨?_,fun x hx => (h x (ha.2 _ hx)).1⟩
  intro x
  rcases (ξ.nn x).eq_or_lt with hz|hp
  · rw [← hz]
    exact mul_nonneg (Real.exp_pos _).le (νw.nn _)
  have hb := (h x (ha.2 _ hp)).2.2
  calc
    ξ.w x ≤ _ := ha.1 x
    _ ≤ Real.exp (r+1) * (Real.exp 1 * νw.w x) :=
      mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp 1]) (νw.nn _))) (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc, ← Real.exp_add, show r+1+1 = r+2 by ring]

theorem marker_pass (G : Input V p k q) (Move : Prop)
    (C : Finset (Label p q)) (r : Label p q) (t₀ : Fin (2^k))
    (g : Label p q → Fin (2^k) → V → V → ℝ)
    (νv μv νw μw : Prob V) (Kv Kw : V → V → ℝ)
    (hv : PairedRow νv μv Kv) (hw : PairedRow νw μw Kw)
    (hg : ∀ x y, g r t₀ x y = response μv Kv (blueMark G.c) x y)
    (δ τ ε p₀ : ℝ) (hd : 0 < δ) (ht : 0 < τ) (ht' : τ ≤ 1)
    (htp : 6*τ ≤ p₀)
    (he : 2*Real.exp (cap p)*ε ≤
      p₀ * Real.exp (-(dCost p k) - ((2^k : ℕ):ℝ)^2 * cap p))
    (hcap : ∀ x y, Kw x y ≤ Real.exp (cap p))
    (htv : RowGap νv μv νw μw Kv Kw ≤ δ*τ/100)
    (hu : ∀ ξ : Prob V, ξ.dom (rCost p k+2) νw → ShiftUpper ξ μw Kw ε)
    (hins : ∃ R : V → Prop, νw.mass (fun x => ¬ R x) ≤ δ ∧
      InsertRequest G Move r νw μw R Kw p₀) :
    ∃ S : V → Prop, νv.mass (fun x => ¬ S x) ≤ 3*δ ∧
      ChildTest G Move C t₀ g νv p₀ r S := by
  obtain ⟨R,hR,hreq⟩ := hins
  obtain ⟨S,hs,hrow,L,hL,hcmp⟩ := marker_rows νv νw μv μw Kv Kw hv.nn hw.nn
    hv.row hw.row hv.col hw.col hcap htv R hR ht ht' hd
  refine ⟨S,hs,?_⟩
  intro B _ hb ξ hξ W hW hhi
  let F : (Fin (2^k) → V) → Prop := Clique G.c true B
  let M := packetMask F W (cap p)
  have hon (i) := marker_rebase hrow (hξ i)
  have hred (x : Fin (2^k) → V) (hx : F x) : Clique G.c true (G.E r.1) x :=
    ⟨hx.1,fun i j hij => (hb _ _ (hx.2.1 i j hij)).1,hx.2.2⟩
  have hlow := (half_le_self (Real.exp_pos _).le).trans hhi.le
  refine hreq ξ hon F hred W hW hlow ?_
  intro i j hij
  have hscale : 1 ≤ p := G.hk.trans G.small.le
  have hmask : Mask M := packetMask_mask F (sc_mono hscale (by decide : 280 ≤ 400)) hW
  have hp : 0 < p₀ := by linarith
  have hmass := packetMask_lower (Prob.pi ξ) F W (cap p) (dCost p k) hlow
  have hcost : 2 * Real.exp (cap p)*ε ≤ (3*p₀-6*τ)*(Prob.pi ξ).avg M := by
    have he' := mul_le_mul_of_nonneg_left hmass hp.le
    have hn := (Prob.pi ξ).avg_nonneg (f:=M) (fun x => (hmask x).1)
    change _ ≤ p₀*(Prob.pi ξ).avg M at he'
    linarith only [he, he', mul_le_mul_of_nonneg_right htp hn]
  refine marker_average ξ μv μw i j hij Kv Kw L S (blueMark G.c) M hmask
    (Real.exp (cap p)) τ ε p₀ (Real.exp_pos _).le (fun k => (hξ k).2)
    hL (fun k => hu _ (hon k).1) (hcmp _ (blueMark_bd G.c)) ?_ hcost
  intro x _ hx
  have hc : F x := packetMask_pos hx
  rw [← hg]
  exact ((hb _ _ (hc.2.1 i j hij)).2 t₀ (Or.inr rfl)).le

end R3

end

/-! The site with no occupied slots. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Site
open Params

variable {V : Type} [Fintype V] {p k q : ℕ} (G : Input V p k q)

def emptyFrame : Frame V p k q :=
  ⟨∅,∅,fun i => ⟨i.1,.joint,0,G.π,fun _ _ => True,fun _ => True,0⟩⟩

theorem empty_future : future (2^k) (emptyFrame G).A = univ := by
  simp [emptyFrame, future, old]

theorem empty_hard (x : Idx p k q → V) : (emptyFrame G).localHard G x := by
  simp [Frame.localHard,hard,hardOne,emptyFrame]

theorem empty_need : (emptyFrame G).need = ∅ := by
  ext h
  simp [Frame.need, emptyFrame]

theorem start :
    ∀ᶠ p : ℕ in atTop, ∀ (V : Type) [Fintype V] [Nonempty V],
      ∀ k q : ℕ, ∀ G : Input V p k q, Start G := by
  filter_upwards [size_scale,init_exists] with p hs hi V _ _ k q g
  obtain ⟨Z,he,hpre,hd⟩ := hi V k g.small.le q (2^p) (2^k)
    (hs k g.small.le q g.bound).site g.π
  let x : Live g :=
    { f := emptyFrame g
      age := 0
      A := initProblem p k q (2^p) (2^k) g.π
      z := Z
      pre := hpre
      hard := funext fun t => propext ⟨fun _ => empty_hard g t,fun _ => trivial⟩
      future_eq := (empty_future g).symm
      rate := by
        funext u
        rw [Frame.rate, empty_future, ite_eq_left (Finset.mem_univ _)]
        have hn : ¬(emptyFrame g).hot := by simp [Frame.hot,emptyFrame]
        rw [ite_eq_right hn]
        rfl
      cert := Finset.empty_subset _
      paid := by
        rw [he]
        exact g.scale.clock.initial
      lower := by rw [he]; norm_num
      count := Nat.zero_le _
      ports := by simp [emptyFrame]
      costs := by simp [emptyFrame]
      density := by
        intro i
        simp only [Frame.InRange,empty_need]
        simp [emptyFrame,(hd i).1,(hd i).2] }
  exact ⟨x,empty_need g⟩

end R3.Site

end

/-! Individual changes at the current site and per-coordinate budgets. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Site
open Params Transfer
variable {V : Type} [Fintype V] {p k q : ℕ} {G : Input V p k q}

def Bound {I : Type} [Fintype I] [DecidableEq I] {A : OptProblem I V}
    (p : ℕ) (Z : OptResult A) : Prop :=
  -1 ≤ Z.E ∧ ∀ i, (Z.ν i).dom (sc p 700 / A.α i) (A.π i) ∧
    (Z.Q.marg i).dom (sc p 700 / A.α i) (A.π i)

def PreBound (_G : Input V p k q) : Prop :=
  ∀ (A : OptProblem (Idx p k q) V) (Z : OptResult A), Pre p k Z → Bound p Z

theorem preserve {μ ν : Prob V} {s : ℝ} (h : μ.dom s ν)
    {P : V → Prop} (hp : ∀ v, 0 < ν.w v → P v) : ∀ v, 0 < μ.w v → P v :=
  fun v hv => hp v (lt_of_le_of_ne (ν.nn v) (dom_support h hv.ne').symm)

theorem not_old_of_future {I : Type} [Fintype I] [DecidableEq I]
    {A : OptProblem I V} {u : I} (hu : u ∈ A.future) : u ∉ A.old :=
  fun h => (Finset.mem_sdiff.mp h).2 hu

theorem bump_arm {I : Type} [Fintype I] [DecidableEq I] (p : ℕ)
    {A : OptProblem I V} (i : I) {u : I} (hu : u ∈ A.future) :
    bump p A {i,u} = A.L {i,u} + sc p 220 := by
  have h : ¬ ({i,u}:Finset I) ⊆ A.old :=
    fun hs => not_old_of_future hu (hs (by simp))
  rw [bump, ite_eq_right h]

theorem bumped_pre {I : Type} [Fintype I] [DecidableEq I] {A : OptProblem I V}
    {Z : OptResult A} (h : Pre p k Z) {π : I → Prob V} {α : I → ℝ}
    (hr : Rates p k A.future α)
    (hc : ∀ i ∈ A.old, ∀ u ∈ A.future, A.L {i,u} + sc p 220 ≤ mixedCap p)
    {W : OptResult (renew p A π α)} (he : W.E ≤ energy p k) : Pre p k W := by
  refine ⟨h.sz,h.be,h.gap,h.eta,h.ref,rfl,hr,?_,?_,?_,h.swap,he⟩
  · intro e he'
    change e ∈ pairs A.old at he'
    change bump p A e = _
    rw [bump,ite_eq_left (Finset.mem_powersetCard.mp he').1,h.old _ he']
  · intro i hi u hu
    change bump p A {i,u} ≤ _
    rw [bump_arm p i (A := A) hu]
    exact hc i hi u hu
  · intro i hi u hu v hv
    change bump p A {i,u} = bump p A {i,v}
    rw [bump_arm p i (A := A) hu, bump_arm p i (A := A) hv, h.same i hi u hu v hv]

namespace Live
variable (x : Live G)

theorem time_spare (i : Idx p k q) (hi : i ∈ x.A.old)
    (u : Idx p k q) (hu : u ∈ x.A.future) :
    x.A.L {i,u} + 10*(stepCost p+1) ≤ mixedCap p := by
  rw [x.old_eq] at hi
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hi
  have hai := (Finset.mem_product.mp ht).1
  exact price_spare G.scale.price x.age_le (x.ports t hai).2.1.1
    ((x.costs t hai).2 u hu)

theorem follows (i : Idx p k q) (u : Idx p k q) (hu : u ∈ x.A.future)
    (μ : Prob V) (hd : μ.dom (2*(sc p 700 / x.A.α i)) (source x.z u i)) :
    x.f.InRange G (x.age+1) i μ := by
  constructor
  · intro t hti ht
    subst i
    rw [source, ite_eq_right (x.old_not t ht), x.ordinary _ (x.old_inl t ht)] at hd
    have hsmall : μ.dom (carryPre p) (x.z.ν (Sum.inl t)) :=
      dom_raise hd (by linarith only [G.scale.charges.1,carryPre_one p])
    have h := (x.density (Sum.inl t)).1.1 t rfl ht
    exact ⟨old_copy hsmall h.1,fun he => preserve hsmall (h.2 he)⟩
  · intro hi
    rw [← x.future_eq] at hi
    rw [source,ite_eq_left hi,x.future_rate i hi] at hd
    have h := (x.density u).1.2 (by rwa [← x.future_eq])
    have hglobal : μ.dom (carryTwo p k) (x.z.ν u) := by
      apply dom_raise hd
      split
      · linarith only [G.scale.charges.2.1,carryMid_one p,carryMid_two p k]
      · linarith only [G.scale.charges.2.2.2,carryTwo_one p k]
    refine ⟨global_copy hglobal h.1,?_⟩
    intro a ha hf
    obtain ⟨t,ht,rfl⟩ := ha
    have hh : x.f.hot := ⟨t,ht,hf⟩
    rw [ite_eq_left hh] at hd
    have hmid : μ.dom (carryMid p) (x.z.ν u) :=
      dom_raise hd (by linarith only [G.scale.charges.2.1,carryMid_one p])
    have hm := h.2 _ ⟨t,ht,rfl⟩ hf
    exact ⟨hot_copy hmid hm.1,preserve hmid hm.2⟩

theorem downward (est : PreBound G) (hc : 10 * sc p 220 ≤ stepCost p)
    (u : Idx p k q) (hu : u ∈ x.A.future)
    (h : Changed p x.z u x.A.α (x.z.E - epsDrop p)) : Down x := by
  obtain ⟨π,hπ,Z,hZ⟩ := h
  have hl : sigma p ≤ epsDrop p := by
    rw [sigma, epsDrop, ← one_div]
    exact one_div_le_one_div_of_le (sc_pos _ _) (by linarith [sc_pos p 150])
  have hle : Z.E ≤ x.z.E - sigma p := by linarith only [hl,hZ]
  have hpre : Pre p k Z := by
    apply bumped_pre x.pre x.pre.rates
    · intro i hi v hv
      linarith only [x.time_spare i hi v hv,hc,step_pos p]
    · linarith only [x.pre.cost,hle,sigma_pos p]
  obtain ⟨hmin,hd⟩ := est _ Z hpre
  let y : Live G :=
    { f := x.f
      age := x.age + 1
      A := renew p x.A π x.A.α
      z := Z
      pre := hpre
      hard := x.hard
      future_eq := x.future_eq
      rate := x.rate
      cert := x.cert
      paid := x.paid.drop hle
      lower := hmin
      count := x.count
      ports := x.ports
      costs := by
        intro t ht
        obtain ⟨h₁,h₂⟩ := x.costs t ht
        refine ⟨h₁.trans (price_mono p (Nat.le_succ _) le_rfl),?_⟩
        intro v hv
        change bump p x.A {Sum.inl t,v} ≤ _
        rw [bump_arm p _ (A := x.A) hv]
        exact old_price (h₂ v hv) (add_le_add_right (by linarith [sc_pos p 220] : sc p 220 ≤ stepCost p) _)
      density := by
        intro i
        constructor
        · apply x.follows i u hu
          exact dom_via (hd i).1 (hπ.shift i) (by simp only [renew]; linarith)
        · apply x.follows i u hu
          exact dom_via (hd i).2 (hπ.shift i) (by simp only [renew]; linarith) }
  exact ⟨y,rfl,Set.Subset.rfl⟩

end Live

theorem decide_of_sender (est : PreBound G) (hc : 10 * sc p 220 ≤ stepCost p)
    (hs : ∀ (A : OptProblem (Idx p k q) V) (Z : OptResult A), Pre p k Z →
      ∃ S : Sender Z.Q A.future, Valid p Z S ∧
        (Changed p Z S.sel A.α (Z.E - epsDrop p) ∨ S.acceptable A.old (centreLoss p))) :
    Decide G := by
  intro x
  obtain ⟨S,hv,hc' | ha⟩ := hs x.A x.z x.pre
  · exact Or.inl (x.downward est hc S.sel S.sel_mem hc')
  · exact Or.inr ⟨S,hv,ha⟩

end R3.Site

end

/-! Ordered kernels in the row-transfer argument are the actual smoothed
marginals of the two optimizers. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3
open Params

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
  {p k : ℕ} {A B : OptProblem I V}

theorem pair_KU {ν : I → Prob V} {K : Fac I V} {i j : I} (hij : i ≠ j)
    (hd : Depends {i,j} (K {i,j})) {lam H : ℝ} (hl : lam ≤ 3/2)
    (h : KU ν K {i,j} lam H) : ShiftUpper (ν i) (ν j) (pairAt K i j) (Real.exp (-H)) := by
  intro u v hu hv
  let w := fun l : I => if l = i then u else v
  have hm (l : I) (_ : l ∈ ({i,j} : Finset I)) : Mask (w l) := by
    unfold w
    split <;> assumption
  have hw := h w hm
  have hf (x : I → V) : K {i,j} x * maskOne {i,j} w x =
      u (x i) * (pairAt K i j (x i) (x j) * v (x j)) := by
    rw [pairAt_eq hij hd,maskOne,prod_insert (by simp [hij]),prod_singleton]
    simp only [w,ite_eq_left (rfl : i = i),ite_eq_right (Ne.symm hij)]
    ring
  have h' := Opt.pair_avg ν hij (fun x y => u x * (pairAt K i j x y * v y))
  rw [Prob.avg_prod] at h'
  simp only [Prob.avg_const_mul] at h'
  simp only [hf] at hw
  rw [h',prod_insert (by simp [hij]),prod_singleton] at hw
  simp only [w,ite_eq_left (rfl : i = i),ite_eq_right (Ne.symm hij)] at hw
  apply hw.trans
  have hn₁ := (ν i).avg_nonneg (fun x => (hu x).1)
  have hn₂ := (ν j).avg_nonneg (fun x => (hv x).1)
  linarith only [mul_le_mul_of_nonneg_right hl (mul_nonneg hn₁ hn₂)]

namespace OptResult
variable (Z : OptResult A)

theorem pair_w {i j : I} (hij : i ≠ j) (he : ({i,j} : Finset I) ∈ A.edges)
    (x y : V) :
    (Z.ν i).w x * (Z.ν j).w y * pairAt Z.K i j x y =
      (Transfer.sep Z.Qtilde i j).w (x,y) := by
  have h := Z.K_sep i j hij he (fun l => if l = i then x else y)
  simp only [ite_eq_right (Ne.symm hij)] at h
  exact h

theorem paired_row {i j : I} (hij : i ≠ j) (he : ({i,j} : Finset I) ∈ A.edges) :
    PairedRow (Z.ν i) (Z.ν j) (pairAt Z.K i j) := by
  refine ⟨?_,?_,?_⟩
  · intro x y
    rw [pairAt,K,ite_eq_left he]
    exact Opt.kernel_nn _ _ _
  · intro x hx
    apply mul_left_cancel₀ hx.ne'
    rw [Prob.avg, mul_sum, mul_one]
    simp only [← mul_assoc, Z.pair_w hij he]
    rw [Transfer.sep_fst,Z.Qtilde_marg]
  · intro y hy
    apply mul_left_cancel₀ hy.ne'
    rw [Prob.avg,mul_sum,mul_one]
    have ht (x : V) : (Z.ν j).w y * ((Z.ν i).w x * pairAt Z.K i j x y) =
        (Transfer.sep Z.Qtilde i j).w (x,y) := by
      rw [← Z.pair_w hij he]
      ring
    simp only [ht]
    rw [Transfer.sep_snd,Z.Qtilde_marg]

theorem row_gap (W : OptResult B) {i j l m : I} (hij : i ≠ j) (hlm : l ≠ m)
    (he : ({i,j} : Finset I) ∈ A.edges) (he' : ({l,m} : Finset I) ∈ B.edges) :
    RowGap (Z.ν i) (Z.ν j) (W.ν l) (W.ν m) (pairAt Z.K i j) (pairAt W.K l m) ≤
      4*A.γ + Transfer.discrepancy (Transfer.sep Z.Q i j) (Transfer.sep W.Q l m) + 4*B.γ := by
  have h₁ := Z.smooth_pair i j hij
  have h₂ := W.smooth_pair l m hlm
  unfold RowGap
  simp only [Z.pair_w hij he, W.pair_w hlm he']
  refine le_trans ?_ (add_le_add (add_le_add_left h₁ _) h₂)
  unfold Transfer.discrepancy
  rw [← sum_add_distrib, ← sum_add_distrib, Fintype.sum_prod_type]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  have h (a b c d : ℝ) : |a-d| ≤ |b-a| + |b-c| + |c-d| := by
    rw [abs_sub_comm b a]
    exact (abs_sub_le _ c _).trans (add_le_add_left (abs_sub_le _ b _) _)
  exact h _ _ _ _

theorem shifted_row (tests : OptEstimates p k Z) (hp : 1 ≤ p)
    {i j : I} (hij : i ≠ j) (he : ({i,j} : Finset I) ∈ A.edges)
    (hα : A.α i = alphaOne p k) (ξ : Prob V) (hξ : ξ.dom (rCost p k + 2) (Z.ν i)) :
    ShiftUpper ξ (Z.ν j) (pairAt Z.K i j) (Real.exp (-sharp p)) := by
  have hv : 2 ≤ vbase p := sc_two hp _
  have hr := r_one p k
  have hα' : A.α i * (rCost p k + 2) ≤ 1 / vbase p ^ 2 := by
    rw [hα,alphaOne]
    have hv0 : 0 < vbase p := sc_pos _ _
    have hr0 := r_pos p k
    field_simp
    have h4 : 4 ≤ vbase p ^ 28 := by
      have hpow := pow_le_pow_right₀ (show 1 ≤ vbase p by linarith) (by decide : 2 ≤ 28)
      nlinarith only [hpow,hv]
    nlinarith only [mul_le_mul_of_nonneg_left h4 hr0.le,hr]
  have hprec : 1 + optPrec p A ≤ 3 / 2 := by
    have lo (s : ℕ) : (sc p s)⁻¹ ≤ 1/2 := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (sc_two hp s)
    unfold optPrec
    split <;> linarith [lo 170,lo 90]
  have hu := pair_KU hij (tests.bounded _ he).1 hprec
    (tests.shiftKU i _ (by linarith) hα' ξ hξ _ he)
  rw [Function.update_self,Function.update_of_ne hij.symm] at hu
  exact hu

end OptResult
end R3

end

/-! Conversion of an approved trial into a live site. The committed
budget includes the single-site transfer and its density costs. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Site

open Params Transfer
variable {V : Type} [Fintype V] {p k q : ℕ}

structure Ready (G : Input V p k q) (f : Frame V p k q) (j : ℕ)
    {A : OptProblem (Idx p k q) V} (Q : OptTrial A) : Prop where
  future_eq : A.future = future (2^k) f.A
  hard : A.hard = f.localHard G
  sz : A.t = Params.t p
  be : A.β = Params.beta p
  gap : A.g = Params.gap p
  eta : A.η = Params.eta p
  ref : A.γ = Params.refresh p
  ord : A.ω = 0
  targets : A.targets = ∅
  rates : Rates p k A.future A.α
  old : ∀ e ∈ pairs A.old, A.L e = oldCap p
  arm : ∀ i ∈ A.old, ∀ u ∈ A.future, 0 ≤ A.L {i,u}
  same : ∀ i ∈ A.old, ∀ u ∈ A.future, ∀ v ∈ A.future, A.L {i,u} = A.L {i,v}
  cert : f.C ⊆ f.A
  age : j ≤ nloc p + 1
  paid : G.scale.clock.Paid j f.A.card f.C.card (A.energy Q.Q Q.M + epsOne p)
  ports : ∀ i, i.1 ∈ f.A →
    (f.port i).role = i.1 ∧ (f.port i).Good p k G.π ∧
    ((f.port i).kind = .fresh → i.1 ∉ f.C)
  costs : ∀ i : Slot p k q, i.1 ∈ f.A →
    (f.port i).allowance ≤ priceBound p j (f.port i).age ∧
    ∀ y ∈ A.future, A.L {Sum.inl i,y} + sc p 220 ≤ priceBound p j (f.port i).age
  density : ∀ (i u : Idx p k q) (μ : Prob V),
    (if i ∈ A.future then u ∈ A.future else u = i) →
    μ.dom (sc p 700 / A.α u + 2*(sc p 700 / f.rate i)) (A.π u) →
    f.InRange G j i μ

structure CommitScale (p : ℕ) : Prop where
  beta : 0 < Params.beta p ∧ Params.beta p < 1/4
  gap : 0 < Params.gap p ∧ Params.gap p < Params.beta p/2
  eta : 0 < Params.eta p ∧ Params.eta p < 1/10
  refresh : 0 < Params.refresh p ∧ Params.refresh p < 1/10

variable {G : Input V p k q} {f : Frame V p k q} {j : ℕ}
    {A : OptProblem (Idx p k q) V}

def SingleAt (_G : Input V p k q) : Prop :=
  ∀ (A : OptProblem (Idx p k q) V) (Z : OptResult A), Pre p k Z →
    ∀ α : Idx p k q → ℝ, Rates p k A.future α →
    ∃ u ∈ A.future, Changed p Z u α (Z.E + Params.epsOne p)

theorem commit_scale : ∀ᶠ p : ℕ in atTop, CommitScale p := by
  filter_upwards [sc_large (by decide : 1 ≤ 80) 5, sc_large (by decide : 1 ≤ 740) 10,
    sc_absorb_one (by decide : 80 < 260) 3] with p hb he hg
  have hb' : 0 < sc p 80 := sc_pos _ _
  have hm : 0 < Params.eta p := Real.exp_pos _
  have hm' : Params.eta p < 1/10 := by
    rw [Params.eta, Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [Real.add_one_le_exp (sc p 740)])
  refine ⟨⟨inv_pos.mpr hb',?_⟩,⟨inv_pos.mpr (sc_pos _ _),?_⟩,⟨hm,hm'⟩,⟨pow_pos hm _,?_⟩⟩
  · rw [Params.beta,← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  · rw [Params.gap, Params.beta, ← one_div, ← one_div, div_div]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  · apply lt_of_le_of_lt _ hm'
    unfold Params.refresh
    simpa using pow_le_pow_of_le_one hm.le (by linarith) (by decide : 1 ≤ 3)

lemma Frame.regular_rate (f : Frame V p k q) (hs : CarryScale p k) :
    Rates p k (future (2^k) f.A) f.rate := by
  obtain ⟨_,h₁,h₂,h₃,h₄,h₅,_⟩ := hs.alpha_ok
  refine ⟨?_,?_,?_⟩
  · intro i
    unfold Frame.rate
    split
    · split
      · exact h₁.trans h₂
      · exact le_rfl
    · exact h₁.trans (h₂.trans h₃)
  · intro i
    unfold Frame.rate
    split
    · split
      · exact h₃.trans (h₄.trans h₅)
      · exact h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅)))
    · exact h₄.trans h₅
  · intro i hi j hj
    simp only [Frame.rate, ite_eq_left hi, ite_eq_left hj]

lemma Ready.old_eq {Q : OptTrial A} (h : Ready G f j Q) :
    A.old = R3.old (2^k) f.A := by
  rw [OptProblem.old,h.future_eq,future,Finset.sdiff_sdiff_eq_self (subset_univ _)]

lemma Ready.interchangeable {Q : OptTrial A} (h : Ready G f j Q) :
    Transfer.interchangeable A := by
  unfold Transfer.interchangeable
  rw [h.old_eq, h.future_eq, h.hard]
  exact fun _ hx => hard_cross_splice h.cert hx

lemma Ready.feasible (Q : OptTrial A) : ∃ x, 0 < A.prior.w x ∧ A.hard x := by
  have hex : ∃ x, 0 < Q.Q.w x := by
    by_contra! h
    have he := sum_nonpos (s := univ) (fun i _ => h i)
    rw [Q.Q.total] at he
    exact (not_le_of_gt zero_lt_one) he
  obtain ⟨x,hx⟩ := hex
  exact ⟨x,(Opt.ac_iff.mp Q.ac) x hx,Q.hard x hx⟩

lemma Ready.nonneg {Q : OptTrial A} (h : Ready G f j Q) (e : Finset (Idx p k q))
    (he : e ∈ A.edges) : 0 ≤ A.L e := by
  obtain ⟨hs,ha⟩ := mem_filter.mp he
  have hc : e.card = 2 := (mem_powersetCard.mp hs).2
  by_cases hold : e ⊆ A.old
  · rw [h.old _ (mem_powersetCard.mpr ⟨hold,hc⟩)]
    exact (sc_pos p 280).le
  obtain ⟨i,u,hiu,rfl⟩ := card_eq_two.mp hc
  by_cases hi : i ∈ A.future
  · by_cases hu : u ∈ A.future
    · have hs' : ({i,u}:Finset (Idx p k q)) ⊆ A.future := by
        intro l hl
        simp only [mem_insert,mem_singleton] at hl
        rcases hl with rfl|rfl
        · exact hi
        · exact hu
      unfold OptProblem.allowed at ha
      rw [inter_eq_left.mpr hs',hc] at ha
      omega
    · rw [Finset.pair_comm]
      exact h.arm _ (mem_sdiff.mpr ⟨mem_univ _,hu⟩) _ hi
  · have hu : u ∈ A.future := by
      by_contra h'
      apply hold
      intro l hl
      simp only [mem_insert,mem_singleton] at hl
      rcases hl with rfl|rfl
      · exact mem_sdiff.mpr ⟨mem_univ _,hi⟩
      · exact mem_sdiff.mpr ⟨mem_univ _,h'⟩
    exact h.arm _ (mem_sdiff.mpr ⟨mem_univ _,hi⟩) _ hu

theorem Ready.good {Q : OptTrial A} (h : Ready G f j Q) (hs : SizeScale p k q)
    (hc : CommitScale p) : A.Good := by
  refine ⟨by rw [h.sz]; exact hs.site, ?_, by rw [h.be]; exact hc.beta,
    by rw [h.be,h.gap]; exact hc.gap, ?_, by rw [h.eta]; exact hc.eta,
    by rw [h.ref]; exact hc.refresh, by rw [h.ord], h.nonneg, by rw [h.targets]; simp,
    Ready.feasible Q, ?_⟩
  · rw [h.future_eq]
    exact le_trans (by decide : 2 ≤ 4) (four_le_future ..)
  · intro i
    rw [h.be]
    exact ⟨G.scale.alpha_ok.1.trans_le (h.rates.lo i),
      (h.rates.hi i).trans_lt G.scale.alpha_ok.2.2.2.2.2.2⟩
  · intro x hx
    apply h.interchangeable x
    intro y hy
    obtain ⟨z,hz,he⟩ := hx y hy
    exact ⟨z,y,hy,hz,fun i hi => he i (mem_insert_of_mem hi),he y (mem_insert_self _ _)⟩

lemma Ready.space {Q : OptTrial A} (h : Ready G f j Q)
    (i : Idx p k q) (hi : i ∈ A.old) (u : Idx p k q) (hu : u ∈ A.future) :
    A.L {i,u} + sc p 220 ≤ mixedCap p := by
  rw [h.old_eq] at hi
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  have hai := (mem_product.mp ha).1
  have hb := (h.ports a hai).2.1.1
  apply le_trans ((h.costs a hai).2 u hu)
  apply le_trans _ G.scale.price
  apply mul_le_mul_of_nonneg_right _ (add_nonneg (step_pos p).le zero_le_one)
  push_cast
  have h₁ : (j:ℝ) ≤ (nloc p:ℝ)+1 := by exact_mod_cast h.age
  have h₂ : ((f.port a).age:ℝ) ≤ nloc p := by exact_mod_cast hb
  linarith

lemma Ready.count {Q : OptTrial A} (_h : Ready G f j Q) (hs : SizeScale p k q) :
    f.A.card ≤ Params.t p := by
  have h := card_le_univ f.A
  simp only [Label,Role,Fintype.card_prod,Fintype.card_fin] at h
  exact h.trans hs.roles

lemma Ready.room {Q : OptTrial A} (h : Ready G f j Q) (hs : SizeScale p k q) :
    A.energy Q.Q Q.M + epsOne p ≤ energy p k := by
  have he := (h.paid.bound (h.count hs)
    ((card_le_card h.cert).trans (h.count hs))).trans G.scale.cap
  have hp := mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) G.scale.clock.pos.le
  have hd : 0 ≤ energy p k :=
    mul_nonneg (pow_nonneg (sc_pos _ _).le _) (d_pos _ _).le
  linarith only [he,hp,hd]

theorem commit (Q : OptTrial A) (h : Ready G f j Q) (hs : SizeScale p k q)
    (hc : CommitScale p) (est : PreBound G) (one : SingleAt G) :
    ∃ y : Live G, y.age = j ∧ y.f = f := by
  obtain ⟨Z⟩ := optimize A (h.good hs hc)
  have hE : Z.E ≤ A.energy Q.Q Q.M := by
    have H := Z.optimal Q
    simpa only [OptResult.E, OptProblem.penalty, h.ord, zero_mul, add_zero] using H
  have hpre : Pre p k Z := by
    refine ⟨h.sz,h.be,h.gap,h.eta,h.ref,h.ord,h.rates,h.old,?_,h.same,h.interchangeable,?_⟩
    · intro i hi u hu
      linarith only [h.space i hi u hu, sc_pos p 220]
    · have hε : 0 < epsOne p := inv_pos.mpr (sc_pos _ _)
      linarith only [h.room hs,hE,hε]
  obtain ⟨_,hd⟩ := est A Z hpre
  have hr : Rates p k A.future f.rate := by
    rw [h.future_eq]
    exact f.regular_rate G.scale
  obtain ⟨u,hu,π,hπ,W,hW⟩ := one A Z hpre f.rate hr
  have he : W.E ≤ A.energy Q.Q Q.M + epsOne p := hW.trans (add_le_add_left hE _)
  have hwpre : Pre p k W := bumped_pre hpre hr h.space (he.trans (h.room hs))
  obtain ⟨hlo,hdom⟩ := est _ W hwpre
  have hh (i : Idx p k q) (μ : Prob V) (hm : μ.dom (sc p 700 / f.rate i) (π i)) :
      f.InRange G j i μ := by
    have H := dom_chain hm (hπ.shift i)
    by_cases hi : i ∈ A.future
    · rw [source,ite_eq_left hi] at H
      exact h.density i u μ (by simpa only [ite_eq_left hi] using hu)
        (dom_via H (hd u).1 (by linarith))
    · rw [source,ite_eq_right hi] at H
      exact h.density i i μ (by simp only [ite_eq_right hi])
        (dom_via H (hd i).1 (by linarith))
  let y : Live G :=
    { f := f
      age := j
      A := renew p A π f.rate
      z := W
      pre := hwpre
      hard := h.hard
      future_eq := h.future_eq
      rate := rfl
      cert := h.cert
      paid := (add_le_add_left he _).trans h.paid
      lower := hlo
      count := h.count hs
      ports := h.ports
      costs := by
        intro i hi
        refine ⟨(h.costs i hi).1, ?_⟩
        intro v hv
        change bump p A {Sum.inl i,v} ≤ _
        rw [bump_arm p _ (A:=A) hv]
        exact (h.costs i hi).2 v hv
      density := fun i => ⟨hh i _ (hdom i).1, hh i _ (hdom i).2⟩ }
  exact ⟨y,rfl,rfl⟩

end R3.Site

end

/-! At a return the transmitted pair restriction implies the receiver's
earlier restriction. This is a statement about the fixed support of the
sender, before making any choice of new priors. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Site
open Params Transfer

variable {V : Type} [Fintype V] {p k q : ℕ} {G : Input V p k q}

theorem scaled_pre {A : OptProblem (Idx p k q) V} {Z : OptResult A}
    (h : Pre p k Z) : OptScaled p k Z :=
  ⟨h.sz,h.be,h.gap,h.eta,h.ref,h.ord.trans_le (by
    unfold omegaPrice
    exact inv_nonneg.mpr (sc_pos _ _).le), h.rates.lo,h.rates.hi,h.old,h.arm,h.cost⟩

theorem pre_bound [Nonempty V] (G : Input V p k q) (opt : OptAt p) : PreBound G := by
  intro A Z h
  have he := opt _ _ _ G.hk G.small.le A Z (scaled_pre h)
  exact ⟨he.lower,fun i => ⟨he.nu_dom i,he.q_dom i⟩⟩

lemma pos_point {α : Type} [Fintype α] (P : Prob α) (E : α → Prop) (h : 0 < P.mass E) :
    ∃ x, 0 < P.w x ∧ E x := by
  by_contra! hbad
  apply h.not_ge
  rw [Prob.mass, Prob.avg]
  apply sum_nonpos
  intro i hi
  split
  · rename_i he
    rw [mul_one]
    exact le_of_not_gt fun hi' => hbad i hi' he
  · rw [mul_zero]

lemma Park.project (w : Park G) (v y : V) (h : w.face.screen v y) :
    ∃ u, 0 < w.x.z.Q.w u ∧ u w.S.sel = v ∧ u (Sum.inl w.i) = y := by
  have hn := w.x.old_not _ w.active
  have hne : Sum.inl w.i ≠ w.S.sel := fun e => hn (e.symm ▸ w.S.sel_mem)
  let u : Idx p k q → V := Function.update (fun _ => y) w.S.sel v
  have hs : u w.S.sel = v := Function.update_self _ _ _
  have ho : u (Sum.inl w.i) = y := Function.update_of_ne hne _ _
  have hq := w.S.closed (Sum.inl w.i) hn u (by rw [hs,ho]; exact h)
  obtain ⟨z,hz,he⟩ := pos_point _ _ hq
  exact ⟨z,hz,(he _ (by simp)).trans hs,(he _ (by simp)).trans ho⟩

lemma Park.implies (w : Park G) {v y : V} (h : w.face.screen v y) :
    w.x.f.gate w.i y v := by
  obtain ⟨u,hu,hv,hy⟩ := w.project v y h
  have hf := (congrArg (fun S => w.S.sel ∈ S) w.x.future_eq).mp w.S.sel_mem
  rw [← hv, ← hy]
  exact (w.x.supports _ hu _ hf).2.1 _ w.active _

namespace Frame
variable (f : Frame V p k q) (i : Slot p k q) (s : Summary V p q)

def modify : Frame V p k q :=
  { f with port := fun t => if t = i then s else f.port t }

@[simp] theorem port_modify : (f.modify i s).port i = s := by simp [modify]

theorem port_modify_of_ne {t : Slot p k q} (hne : t ≠ i) :
    (f.modify i s).port t = f.port t := by simp [modify,hne]

theorem modify_need : (f.modify i s).need ⊆ insert s (f.except i) := by
  rintro _ ⟨j,hj,rfl⟩
  by_cases he : j = i
  · subst j
    rw [port_modify]
    exact Set.mem_insert _ _
  rw [port_modify_of_ne _ _ _ he]
  exact Set.mem_insert_of_mem _ ⟨j,hj,he,rfl⟩

theorem except_sub : f.except i ⊆ f.need := by
  rintro _ ⟨t,ht,_,rfl⟩
  exact ⟨t,ht,rfl⟩

theorem modify_hot (hn : s.kind ≠ .fresh) {h : Summary V p q}
    (hh : h ∈ (f.modify i s).need) (he : h.kind = .fresh) :
    h ∈ f.need := by
  rcases Set.mem_insert_iff.mp (f.modify_need i s hh) with rfl | ht
  · exact (hn he).elim
  exact f.except_sub i ht

theorem modify_hard (G : Input V p k q) (hi : i.1 ∈ f.A)
    (hs : ∀ v y, s.screen v y → f.gate i v y) :
    (f.modify i s).localHard G =
      (fun u => f.localHard G u ∧ ∀ y ∈ future (2^k) f.A, s.screen (u (Sum.inl i)) (u y)) := by
  funext u
  apply propext
  constructor
  · intro h
    constructor
    · intro y hy
      obtain ⟨h1,h2,h3⟩ := h y hy
      refine ⟨h1,?_,h3⟩
      intro r hr j
      have hp := h2 r hr j
      unfold gate at hp
      by_cases he : (r,j) = i
      · rw [he, port_modify] at hp
        rw [he]
        exact hs _ _ hp
      rw [port_modify_of_ne _ _ _ he] at hp
      exact hp
    · intro y hy
      have ht := (h y hy).2.1 i.1 hi i.2
      unfold gate at ht
      rw [Prod.mk.eta, port_modify] at ht
      exact ht
  · rintro ⟨h,hs'⟩ y hy
    obtain ⟨h1,h2,h3⟩ := h y hy
    refine ⟨h1,?_,h3⟩
    intro r hr j
    unfold gate
    by_cases he : (r,j) = i
    · rw [he,port_modify]
      exact hs' y hy
    rw [port_modify_of_ne _ _ _ he]
    exact h2 r hr j
end Frame

namespace Team
variable {x : Choice G} (w : Team x)

def frame : Option x.J → Frame V p k q
  | none => x.x.f
  | some j => (w.recv j).x.f.modify (w.recv j).i (x.send j).face

theorem receiver_implies (j : x.J) (v y : V) (h : (x.send j).face.screen v y) :
    (w.recv j).x.f.gate (w.recv j).i v y := by
  have hh := (x.send j).implies h
  change (x.x.f.port (x.tag j)).screen y v at hh
  rw [← w.link j] at hh
  exact (w.recv j).implies hh

theorem support_eq (hs : SizeScale p k q) (j : Option x.J) :
    (w.meeting hs).support j = (w.frame j).localHard G := by
  cases j with
  | none => exact x.x.hard
  | some j =>
    change (fun z => (w.recv j).x.A.hard z ∧
      ∀ y ∈ (w.recv j).x.A.future, (x.send j).face.screen (z (Sum.inl (w.recv j).i)) (z y)) = _
    rw [(w.recv j).x.hard, (w.recv j).x.future_eq]
    exact (Frame.modify_hard _ _ _ _ (w.recv j).active (w.receiver_implies j)).symm

end Team
end R3.Site

end

/-! A record of the temporary simultaneous optimizations. Only a
single selected block is ever installed after an action. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Site
open Params Transfer

variable {V : Type} [Fintype V] {p k q : ℕ} {G : Input V p k q}
  {x : Choice G}

structure Visit (w : Team x) where
  sz : SizeScale p k q
  π : Option x.J → Idx p k q → Prob V
  T : Option x.J → Prob (Idx p k q → V)
  comp : (w.meeting sz).compatible π
  exactTrial : (w.meeting sz).exactTrial T
  U : ∀ j, OptResult ((w.meeting sz).after j (π j) (T j))

namespace Visit
variable {w : Team x} (v : Visit w)
abbrev M := w.meeting v.sz
abbrev A (j : Option x.J) := v.M.after j (v.π j) (v.T j)
abbrev Z (j : Option x.J) : OptResult (v.A j) := v.U j

def Low (j : Option x.J) : Prop :=
  (v.Z j).E < (w.block j).x.z.E - decrease p

def Small (j : Option x.J) : Prop :=
  (v.Z j).E ≤ (w.block j).x.z.E + Meeting.loss p

def Good : Prop :=
  (∀ j, v.Small j) ∧ v.M.close (fun j => (v.Z j).Q)

lemma old (j : Option x.J) : (v.A j).old = (w.block j).x.A.old := rfl

lemma future_eq (j : Option x.J) :
    (v.A j).future = future (2^k) (w.frame j).A := by
  cases j with
  | none => exact x.x.future_eq
  | some j => exact (w.recv j).x.future_eq

lemma hard (j : Option x.J) : (v.A j).hard = (w.frame j).localHard G :=
  w.support_eq v.sz j

lemma first (j : Option x.J) : fstY q (2^p) (2^k) ∈ (v.A j).future :=
  (w.block j).x.first

end Visit

theorem visit_of_success (w : Team x) (hs : SizeScale p k q) (h : (w.meeting hs).success) :
    ∃ v : Visit w, (∃ j, v.Low j) ∨ v.Good := by
  obtain ⟨π,T,hπ,hT,U,hu⟩ := h
  exact ⟨⟨hs,π,T,hπ,hT,U⟩,hu⟩

end R3.Site

end

/-! Price and scale invariants for the simultaneous optimizations at
a site. The incoming price always comes from the transmitting side. -/

noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Site

open Params Transfer
variable {V : Type} [Fintype V] {p k q : ℕ} {G : Input V p k q}
  {x : Choice G} {w : Team x}

namespace Visit
variable (v : Visit w)

lemma old_cap (j : Option x.J) (e : Finset (Idx p k q))
    (he : e ∈ pairs (v.A j).old) :
    (v.A j).L e = oldCap p := by
  have hs := (mem_powersetCard.mp he).1
  change e ⊆ (w.block j).x.A.old at hs
  have ho := (w.block j).x.pre.old e he
  cases j with
  | none =>
    change e ⊆ x.x.A.old at hs
    change bump p x.x.A e = _
    rw [bump, ite_eq_left hs]
    exact ho
  | some j =>
    change e ⊆ (w.recv j).x.A.old at hs
    change (if w.X j ∈ e ∧ ¬e ⊆ (w.recv j).x.A.old then _
      else bump p (w.recv j).x.A e) = _
    rw [ite_eq_right (fun h => h.2 hs), bump, ite_eq_left hs]
    exact ho

lemma arm_centre (i : Idx p k q) (u : Idx p k q) (hu : u ∈ (v.A none).future) :
    (v.A none).L {i,u} = x.x.A.L {i,u} + sc p 220 :=
  bump_arm p i (A:=x.x.A) hu

lemma arm_shared (j : x.J) (u : Idx p k q) (hu : u ∈ (v.A (some j)).future) :
    (v.A (some j)).L {w.X j,u} = x.x.A.L {Team.Y x j,x.S.sel} + sc p 220 := by
  have he : ¬({w.X j,u}:Finset (Idx p k q)) ⊆ (w.recv j).x.A.old :=
    fun hs => not_old_of_future (A:=(w.recv j).x.A) hu (hs (by simp))
  change (if w.X j ∈ ({w.X j,u}:Finset (Idx p k q)) ∧
    ¬({w.X j,u}:Finset (Idx p k q)) ⊆ (w.recv j).x.A.old then _ else _) = _
  rw [ite_eq_left ⟨by simp,he⟩]
  rfl

lemma arm_private (j : x.J) (i : Idx p k q) (hi : i ≠ w.X j)
    (u : Idx p k q) (hu : u ∈ (v.A (some j)).future) :
    (v.A (some j)).L {i,u} = (w.recv j).x.A.L {i,u} + sc p 220 := by
  have hn : w.X j ≠ u := by
    intro h
    exact not_old_of_future (A:=(w.recv j).x.A) hu (h ▸ v.M.Xold j)
  have he : w.X j ∉ ({i,u}:Finset (Idx p k q)) := by simp [hi.symm,hn]
  change (if w.X j ∈ ({i,u}:Finset (Idx p k q)) ∧
    ¬({i,u}:Finset (Idx p k q)) ⊆ (w.recv j).x.A.old then _
      else bump p (w.recv j).x.A {i,u}) = _
  rw [ite_eq_right (fun h => he h.1)]
  exact bump_arm p i (A:=(w.recv j).x.A) hu

lemma same (j : Option x.J) (i : Idx p k q) (hi : i ∈ (v.A j).old)
    (u : Idx p k q) (hu : u ∈ (v.A j).future) (z : Idx p k q)
    (hz : z ∈ (v.A j).future) : (v.A j).L {i,u} = (v.A j).L {i,z} := by
  cases j with
  | none =>
    rw [v.arm_centre i u hu, v.arm_centre i z hz, x.x.pre.same i hi u hu z hz]
  | some j =>
    by_cases he : i = w.X j
    · subst i
      rw [v.arm_shared j u hu, v.arm_shared j z hz]
    rw [v.arm_private j i he u hu, v.arm_private j i he z hz,
      (w.recv j).x.pre.same i hi u hu z hz]

lemma arm_budget (j : Option x.J) (t : Slot p k q) (ht : t.1 ∈ (w.frame j).A)
    (u : Idx p k q) (hu : u ∈ (v.A j).future) :
    (v.A j).L {Sum.inl t,u} ≤
      priceBound p (w.block j).x.age ((w.frame j).port t).age + sc p 220 := by
  cases j with
  | none =>
    rw [v.arm_centre _ u hu]
    exact add_le_add_left ((x.x.costs t ht).2 u hu) _
  | some j =>
    by_cases he : t = (w.recv j).i
    · subst t
      change (v.A (some j)).L {w.X j,u} ≤ priceBound p (w.recv j).x.age
        (((w.recv j).x.f.modify (w.recv j).i (x.send j).face).port (w.recv j).i).age + _
      rw [v.arm_shared j u hu, Frame.port_modify, price_comm]
      have h := (x.x.costs (x.tag j) (x.send j).active).2 x.S.sel x.S.sel_mem
      rw [← w.link j] at h
      exact add_le_add_left h _
    have hx : Sum.inl t ≠ w.X j := fun h => he (Sum.inl.inj h)
    rw [v.arm_private j _ hx u hu]
    change _ ≤ priceBound p (w.recv j).x.age
      (((w.recv j).x.f.modify (w.recv j).i (x.send j).face).port t).age + _
    rw [Frame.port_modify_of_ne _ _ _ he]
    exact add_le_add_left (((w.recv j).x.costs t ht).2 u hu) _

lemma arm_le (j : Option x.J) (i : Idx p k q) (hi : i ∈ (v.A j).old)
    (u : Idx p k q) (hu : u ∈ (v.A j).future)
    (hc : 10*sc p 220 ≤ stepCost p) : (v.A j).L {i,u} ≤ mixedCap p := by
  have haux : sc p 220 ≤ 10*(stepCost p+1) := by
    linarith only [hc, step_pos p]
  cases j with
  | none =>
    rw [v.arm_centre i u hu]
    exact (add_le_add_right haux _).trans (x.x.time_spare i hi u hu)
  | some j =>
    by_cases he : i = w.X j
    · subst i
      rw [v.arm_shared j u hu]
      exact (add_le_add_right haux _).trans
        (x.x.time_spare (Team.Y x j) (Team.y_mem x j) x.S.sel x.S.sel_mem)
    rw [v.arm_private j i he u hu]
    exact (add_le_add_right haux _).trans ((w.recv j).x.time_spare i hi u hu)

lemma rates (j : Option x.J) (i : Idx p k q) :
    alphaOne p k ≤ (v.A j).α i ∧ (v.A j).α i ≤ alphaZero p := by
  have H := G.scale.alpha_ok.2.2.1.trans
    (G.scale.alpha_ok.2.2.2.1.trans G.scale.alpha_ok.2.2.2.2.1)
  change _ ≤ v.M.coeff j i ∧ v.M.coeff j i ≤ _
  cases j <;> simp only [Meeting.coeff] <;> split <;> first | exact ⟨le_rfl,H⟩ | exact ⟨H,le_rfl⟩

lemma equal (j : Option x.J) (i : Idx p k q) (hi : i ∈ (v.A j).future)
    (u : Idx p k q) (hu : u ∈ (v.A j).future) :
    (v.A j).α i = (v.A j).α u := by
  change v.M.coeff j i = v.M.coeff j u
  cases j with
  | none =>
    change i ∈ (v.M.A none).future at hi
    change u ∈ (v.M.A none).future at hu
    rw [Meeting.coeff, Meeting.coeff, ite_eq_left hi, ite_eq_left hu]
  | some j =>
    have H (y : Idx p k q) (h : y ∈ (v.A (some j)).future) : y ≠ v.M.X j :=
      fun he => not_old_of_future (A:=v.M.A (some j)) h (he.symm ▸ v.M.Xold j)
    rw [Meeting.coeff, Meeting.coeff, ite_eq_right (H i hi), ite_eq_right (H u hu)]

lemma loss_small (hp : 1000 ≤ p) : Meeting.loss p ≤ 1 := by
  have ho : 1 ≤ p := by omega
  have ht : 2 ≤ (t p:ℝ) := sc_two ho 3
  have hh : (t p:ℝ)^2 ≤ sc p 140 := sc_pow_le ho (by decide : 3 < 140) (by omega)
  have hk := sc_pos p 140
  unfold Meeting.loss decrease
  field_simp
  nlinarith only [ht,hh]

lemma cost (j : Option x.J) (hv : v.Small j) (hp : 1000 ≤ p) :
    (v.Z j).E ≤ energy p k := by
  have hr : 0 < energy p k :=
    mul_pos (pow_pos (sc_pos _ _) _) (d_pos _ _)
  unfold Small at hv
  linarith only [hv, loss_small hp, (w.block j).x.tiny, hr]

theorem post [Nonempty V] (j : Option x.J) (hv : v.Small j) (hp : 1000 ≤ p)
    (ho : OptAt p) (hc : 10*sc p 220 ≤ stepCost p) :
    Pressure.Post p k (v.Z j) ∧ OptEstimates p k (v.Z j) := by
  have ht := (w.block j).x.pre
  have hm := v.cost j hv hp
  have hb : ∀ i ∈ (v.A j).old, ∀ u ∈ (v.A j).future, (v.A j).L {i,u} ≤ mixedCap p :=
    fun i hi u hu => v.arm_le j i hi u hu hc
  have hs : OptScaled p k (v.Z j) :=
    ⟨ht.sz, ht.be, ht.gap, ht.eta, ht.ref, le_rfl,
      fun i => G.scale.alpha_ok.2.1.trans (v.rates j i).1,
      fun i => (v.rates j i).2.trans G.scale.alpha_ok.2.2.2.2.2.1,
      v.old_cap j, hb, hm⟩
  have H := ho _ _ k G.hk G.small.le _ _ hs
  exact ⟨⟨ht.sz,ht.be,ht.gap,ht.eta,ht.ref,rfl,v.rates j,v.equal j,v.old_cap j,hb,
    v.same j,H.lower,hm⟩,H⟩

end Visit
end R3.Site

end

/-! Slack for the conversion of one local comparison into a committed state. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Site
open Params Transfer

variable {V : Type} [Fintype V] {p k q : ℕ} {G : Input V p k q}

structure Limits (p : ℕ) : Prop where
  big : 1000 ≤ p
  bump : 10 * sc p 220 ≤ stepCost p
  fall : sigma p + epsOne p ≤ decrease p
  rise : Meeting.loss p + sigma p + epsOne p ≤ 1/2

theorem limits : ∀ᶠ p : ℕ in atTop, Limits p := by
  filter_upwards [eventually_ge_atTop 1000, bump_scale, sc_absorb_one (by decide : 3 < 140) 16,
    sc_absorb_one (by decide : 140 < 150) 4, sc_absorb_one (by decide : 140 < 160) 4]
    with p hp hc h1 h2 h3
  have hf : sigma p + epsOne p ≤ decrease p := by
    have h4 : sigma p ≤ (sc p 150)⁻¹ := by
      rw [sigma, ← one_div]
      exact one_div_le_one_div_of_le (sc_pos _ _) (by linarith [sc_pos p 150])
    have he (r : ℕ) (h : 4 * sc p 140 ≤ sc p r) : (sc p r)⁻¹ ≤ decrease p / 4 := by
      calc
        _ ≤ (4 * sc p 140)⁻¹ := (inv_le_inv₀ (sc_pos p r) (by have := sc_pos p 140; positivity)).mpr h
        _ = _ := by rw [decrease,mul_inv,div_eq_mul_inv,mul_comm]
    have h5 := he 150 h2
    have h6 := he 160 h3
    unfold epsOne
    linarith only [h4,h5,h6,inv_pos.mpr (sc_pos p 150)]
  refine ⟨hp,hc,hf,?_⟩
  have hlo : 1 ≤ (t p:ℝ) := sc_one p 3
  have ht : 16 * (t p : ℝ) ≤ sc p 140 := h1
  have he : (2 + (t p:ℝ)) * decrease p ≤ 1/2 := by
    rw [decrease, ← div_eq_mul_inv, div_le_iff₀ (sc_pos _ _)]
    linarith
  unfold Meeting.loss
  linarith only [he,hf]

theorem loss_nn (p : ℕ) : 0 ≤ Meeting.loss p := by
  have h : 0 < decrease p := inv_pos.mpr (sc_pos _ _)
  unfold Meeting.loss
  positivity

theorem Limits.drop {z e : ℝ} (h : Limits p)
    (he : e < z - decrease p) : e + epsOne p ≤ z - sigma p := by
  linarith only [h.fall,he]

theorem Limits.discount {z e : ℝ} (h : Limits p)
    (he : e ≤ z + Meeting.loss p - 1) : e + epsOne p ≤ z - sigma p := by
  linarith only [h.rise,he]

theorem Limits.clear {z e : ℝ} (h : Limits p) (hc : CarryScale p k)
    (he : e ≤ z + Meeting.loss p - clearCost p k) :
    e + epsOne p ≤ z - 4 * hc.clock.B := by
  change _ ≤ z - 4 * (ins p k + 1)
  linarith only [h.rise,hc.clear,he,ins_pos p k,sigma_pos p]

theorem Limits.favor {z e : ℝ} (h : Limits p)
    (he : e ≤ z + Meeting.loss p + ins p k/2) : e + epsOne p ≤ z + ins p k := by
  have hi : 1 ≤ ins p k := one_le_mul_of_one_le_of_one_le (sc_one p 4) (d_one p k)
  linarith only [h.rise,he,hi,sigma_pos p]

theorem Limits.grow {z e : ℝ} (h : Limits p)
    (he : e ≤ z + Meeting.loss p + prom p k/2) : e + epsOne p ≤ z + prom p k := by
  have hi : 1 ≤ prom p k :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (sc_one p 4)) (d_one p k)
  linarith only [h.rise,he,hi,sigma_pos p]

structure Run (G : Input V p k q) : Prop where
  small : Limits p
  sz : SizeScale p k q
  hnum : CommitScale p
  opt : OptAt p
  one : SingleAt G

lemma Run.finish [Nonempty V] (run : Run G) {f : Frame V p k q}
    {j : ℕ} {A : OptProblem (Idx p k q) V} {T : OptTrial A}
    (h : Ready G f j T) : ∃ y : Live G, y.age = j ∧ y.f = f :=
  commit T h run.sz run.hnum (pre_bound _ run.opt) run.one

lemma rate_caps (G : Input V p k q) :
    alphaOne p k ≤ alphaZero p ∧ alphaPre p ≤ alphaZero p ∧
    alphaTwo p k ≤ alphaMid p ∧ alphaOne p k ≤ alphaPre p := by
  obtain ⟨_,a,b,c,d,_⟩ := G.scale.alpha_ok
  exact ⟨b.trans (c.trans d),d,a.trans b,b.trans c⟩

def fee (p : ℕ) (r : ℝ) := sc p 700 / r

lemma fee_anti {s t : ℝ} (p : ℕ) (hs : 0 < s) (h : s ≤ t) :
    fee p t ≤ fee p s := div_le_div_of_nonneg_left (sc_pos _ _).le hs h

lemma fee_nn {s : ℝ} (p : ℕ) (hs : 0 < s) : 0 ≤ fee p s :=
  div_nonneg (sc_pos _ _).le hs.le

lemma half_charge {u r : ℝ} (hr : 0 < r) (hu : 10 * fee p r ≤ u) :
    5 * fee p r ≤ u := by linarith only [hu,fee_nn p hr]

end R3.Site

end

/-!
Slotted copies of a finite interaction system. Projecting to any chosen
subconfiguration commutes with relabeling, including for a noninjective
map of the full set of positions. This is used in the promotion argument
of Section 9 of Hexagon 2612.02598v2.
-/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Promotion

variable {I J D V : Type} [DecidableEq I] [DecidableEq J] [DecidableEq D]
  [Fintype J] [Fintype D]

def slots (m : J → I) (S : Finset J) (E : Finset (Finset I)) : Finset (Finset J) :=
  (Copies.retained m E).filter (· ⊆ S)

theorem slot_iff {m : J → I} {S : Finset J} {E : Finset (Finset I)} {T : Finset J} :
    T ∈ slots m S E ↔ T.image m ∈ E ∧ Set.InjOn m (T : Set J) ∧ T ⊆ S := by
  rw [slots,mem_filter,Copies.retained_iff,and_assoc]

theorem slots_mono (m : J → I) {S T : Finset J} (hst : S ⊆ T)
    (E : Finset (Finset I)) : slots m S E ⊆ slots m T E := by
  intro U hu
  obtain ⟨h,h',h''⟩ := slot_iff.mp hu
  exact slot_iff.mpr ⟨h,h',h''.trans hst⟩

theorem slots_card {m : J → I} {S : Finset J} {E : Finset (Finset I)}
    {k : ℕ} (hc : ∀ e ∈ E, e.card = k) : slots m S E ⊆ S.powersetCard k := by
  intro T ht
  obtain ⟨h,hi,hs⟩ := slot_iff.mp ht
  exact mem_powersetCard.mpr ⟨hs,(card_image_iff.mpr hi).symm.trans (hc _ h)⟩

theorem slots_simple (m : J → I) (S : Finset J) {E T : Finset (Finset I)}
    (h : SimpleScopes E T) : SimpleScopes (slots m S E) (slots m S T) := by
  refine ⟨fun e he => (mem_powersetCard.mp (slots_card h.1 he)).2,?_⟩
  intro t ht
  obtain ⟨h₀,h₁,h₂⟩ := slot_iff.mp ht
  obtain ⟨h3,hp⟩ := h.2 _ h₀
  refine ⟨(card_image_iff.mpr h₁).symm.trans h3, ?_⟩
  intro e he
  obtain ⟨hsub,hc⟩ := mem_powersetCard.mp he
  have hi : Set.InjOn m (e : Set J) := h₁.mono hsub
  have ha : e.image m ∈ pairs (t.image m) :=
    mem_powersetCard.mpr ⟨image_mono m hsub,(card_image_iff.mpr hi).trans hc⟩
  exact slot_iff.mpr ⟨hp ha,hi,hsub.trans h₂⟩

theorem slots_image (m : J → I) {u : D → J} {S : Finset D}
    (hu : Set.InjOn u (S : Set D)) (E : Finset (Finset I)) :
    slots m (S.image u) E = (slots (m ∘ u) S E).image (Finset.image u) := by
  ext T
  constructor
  · intro ht
    obtain ⟨hE,hi,hS⟩ := slot_iff.mp ht
    let A := S.filter fun x => u x ∈ T
    have ha : A ⊆ S := filter_subset _ _
    have he : A.image u = T := by
      refine Subset.antisymm (fun y hy => ?_) (fun y hy => ?_)
      · obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        exact (mem_filter.mp hx).2
      · obtain ⟨x,hx,rfl⟩ := mem_image.mp (hS hy)
        exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hy⟩,rfl⟩
    refine mem_image.mpr ⟨A,slot_iff.mpr ⟨?_,?_,ha⟩,he⟩
    · rw [← image_image,he]
      exact hE
    · intro x hx y hy h
      exact hu (ha hx) (ha hy) (hi (mem_filter.mp hx).2 (mem_filter.mp hy).2 h)
  · intro ht
    obtain ⟨A,hA,rfl⟩ := mem_image.mp ht
    obtain ⟨hE,hi,hS⟩ := slot_iff.mp hA
    refine slot_iff.mpr ⟨?_,?_,image_mono u hS⟩
    · rw [image_image]
      exact hE
    · intro x hx y hy h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      exact congrArg u (hi ha hb h)

variable [Nonempty V]

theorem slot_factors (m : J → I) {u : D → J} {S : Finset D}
    (hu : Set.InjOn u (S : Set D)) (E : Finset (Finset I)) (K : Fac I V)
    (hd : ∀ e ∈ E, Depends e (K e)) (x : J → V) :
    mulF (relabelFac m K) (slots m (S.image u) E) x =
      mulF (relabelFac (m ∘ u) K) (slots (m ∘ u) S E) (x ∘ u) := by
  rw [slots_image m hu E]
  have ha : ∀ e ∈ slots (m ∘ u) S E, e ⊆ S := fun _ he => (slot_iff.mp he).2.2
  rw [← copy_mul hu ha (fun e _ => relabel_depends m K (e.image u))]
  unfold mulF
  refine prod_congr rfl fun e he => ?_
  obtain ⟨hE,hi,hS⟩ := slot_iff.mp he
  rw [relabel_eq (relabel_depends m K _) (hu.mono hS) (x ∘ u) x (fun _ _ => rfl)]
  have hm : Set.InjOn m (e.image u : Set J) := by
    intro w hw v hv hh
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    exact congrArg u (hi ha hb hh)
  have he' : (e.image u).image m ∈ E := by rwa [image_image]
  rw [relabel_eq (hd _ he') hm x (fillFrom (m ∘ u) e (x ∘ u)) ?_]
  · rw [image_image]
    rfl
  · intro w hw
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
    exact fillFrom_apply hi _ ha

def view (m : J → I) (S : Finset J) (E T : Finset (Finset I))
    (K F : Fac I V) (x : J → V) : ℝ :=
  mulF (relabelFac m K) (slots m S E) x * mulF (relabelFac m F) (slots m S T) x

theorem view_dep (m : J → I) (S : Finset J) (E T : Finset (Finset I))
    (K F : Fac I V) : Depends S (view m S E T K F) := by
  intro x y h
  unfold view
  rw [copy_mul_dep K m (fun e he => (slot_iff.mp he).2.2) x y h,
    copy_mul_dep F m (fun e he => (slot_iff.mp he).2.2) x y h]

theorem view_nn (m : J → I) (S : Finset J) {E T : Finset (Finset I)}
    {K F : Fac I V} {L D : ℝ} (hK : BoundedFac K E L) (hF : BoundedFac F T D)
    (x : J → V) : 0 ≤ view m S E T K F x := by
  have he := hK.relabel m (slots m S E) (fun _ h => (slot_iff.mp h).1)
  have ht := hF.relabel m (slots m S T) (fun _ h => (slot_iff.mp h).1)
  exact mul_nonneg (prod_nonneg fun i hi => ((he i hi).2 x).1)
    (prod_nonneg fun i hi => ((ht i hi).2 x).1)

variable [Fintype I] [Fintype V]

omit [Fintype I] in
theorem project_slots (ν : I → Prob V) (m : J → I) {u : D → J} {S : Finset D}
    (hu : Set.InjOn u (S : Set D)) (E T : Finset (Finset I)) (K F : Fac I V)
    (hK : ∀ e ∈ E, Depends e (K e)) (hF : ∀ e ∈ T, Depends e (F e))
    (M : (D → V) → ℝ) (hM : Depends S M) :
    (Prob.pi (ν ∘ m)).avg (fun x => view m (S.image u) E T K F x * M (x ∘ u)) =
    (Prob.pi (ν ∘ (m ∘ u))).avg (fun z => view (m ∘ u) S E T K F z * M z) := by
  have hx : Depends S (fun z => view (m ∘ u) S E T K F z * M z) := by
    intro x y h
    exact congrArg₂ (· * ·) (view_dep _ _ _ _ _ _ x y h) (hM x y h)
  apply Eq.trans _ (avg_comp_injOn (ν ∘ m) hu hx).symm
  congr 1
  funext x
  unfold view
  rw [slot_factors m hu _ _ hK x,slot_factors m hu _ _ hF x]


structure PromoInput (p : ℕ) (ν : I → Prob V) (K F : Fac I V)
    (E T : Finset (Finset I)) : Prop where
  simple : SimpleScopes E T
  capK : BoundedFac K E (sc p 400)
  capF : BoundedFac F T (sc p 9)
  ku : ∀ e ∈ E, KU ν K e (1+(sc p 40)⁻¹) (sc p 500)
  fu : ∀ f ∈ T, FU ν K F f (1+(sc p 40)⁻¹) (sc p 60) (sc p 500)
  meanK : ∀ e ∈ E, 1-(sc p 40)⁻¹ ≤ (Prob.pi ν).avg (K e)
  meanF : ∀ f ∈ T, 1-(sc p 40)⁻¹ ≤ (Prob.pi ν).avg (fun x => kg K f x * F f x)

variable {p : ℕ} {ν : I → Prob V} {K F : Fac I V} {E T : Finset (Finset I)}

theorem PromoInput.lift (H : PromoInput p ν K F E T) (m : J → I) (S : Finset J) :
    PromoInput p (ν ∘ m) (relabelFac m K) (relabelFac m F) (slots m S E) (slots m S T) := by
  refine ⟨slots_simple m S H.simple,
    H.capK.relabel m _ (fun _ h => (slot_iff.mp h).1),
    H.capF.relabel m _ (fun _ h => (slot_iff.mp h).1),?_,?_,?_,?_⟩
  · intro e he
    obtain ⟨h,hi,_⟩ := slot_iff.mp he
    exact (H.ku _ h).relabel hi (H.capK _ h).1
  · intro e he
    obtain ⟨h,hi,_⟩ := slot_iff.mp he
    exact (H.fu _ h).relabel hi (fun _ h' => (H.capK _ ((H.simple.2 _ h).2 h')).1)
      (H.capF _ h).1
  · intro e he
    obtain ⟨h,hi,_⟩ := slot_iff.mp he
    rw [avg_relabel ν hi (H.capK _ h).1]
    exact H.meanK _ h
  · intro e he
    obtain ⟨h,hi,_⟩ := slot_iff.mp he
    have hK : ∀ a ∈ pairs (e.image m), Depends a (K a) :=
      fun _ h' => (H.capK _ ((H.simple.2 _ h).2 h')).1
    rw [avg_relabel_face ν hi hK (H.capF _ h).1]
    exact H.meanF _ h

theorem PromoInput.mass (H : PromoInput p ν K F E T) (hp : ProductEstimate p)
    (m : J → I) (S : Finset J) (hs : (S.card:ℝ) ≤ sc p 4) :
    |(Prob.pi (ν ∘ m)).avg (view m S E T K F) - 1| ≤ (sc p 20)⁻¹ := by
  have B := H.lift m S
  exact hp _ _ _ S _ _ hs (slots_card H.simple.1) (slots_card (fun i hi => (H.simple.2 i hi).1))
    B.simple B.capK B.capF B.ku B.fu B.meanK B.meanF

omit [Fintype I] in
theorem slot_bound (m : J → I) (S : Finset J) {k : ℕ} {A : Finset (Finset I)}
    (hc : ∀ e ∈ A, e.card = k) : (slots m S A).card ≤ S.card^k := by
  apply le_trans (card_le_card (slots_card hc))
  rw [card_powersetCard]
  exact Nat.choose_le_pow _ _

/-- Uniform deletion data. The costs are independent of the supports of
    individual masks and of the particular maps used for their copies. -/
structure Drop (p : ℕ) (u δ : ℝ) : Prop where
  pos : 0 ≤ u
  add : 0 ≤ δ
  scale : 1 ≤ sc p 4
  lam : 1 ≤ 1+(sc p 40)⁻¹
  lam' : 1+(sc p 40)⁻¹ ≤ 10
  capK : 0 ≤ sc p 400
  capF : 0 ≤ sc p 9
  middle : ∃ b : ℝ, 0 ≤ b ∧ 2*Real.exp (-b) ≤ δ ∧
    b + (sc p 4)^3 * sc p 9 + 100*((sc p 4)^2+(sc p 4)^3+1) ≤ sc p 60 ∧
    b + (sc p 4)^3 * sc p 9 + (sc p 4)^2 * sc p 400 +
      100*((sc p 4)^2+(sc p 4)^3+1) ≤ sc p 500
  power : ∀ n : ℕ, (n:ℝ) ≤ (sc p 4)^2+(sc p 4)^3 →
    (1+(sc p 40)⁻¹)^n ≤ 1+u

theorem PromoInput.drop (H : PromoInput p ν K F E T) {u δ : ℝ} (hd : Drop p u δ)
    (m : J → I) (S A : Finset J) (hs : (S.card:ℝ) ≤ sc p 4)
    (ha : A ⊆ S) (M : (J → V) → ℝ) (hM : Mask M) (hdep : Depends A M) :
    (Prob.pi (ν ∘ m)).avg (fun x => view m S E T K F x * M x) ≤
      (1+u)*(Prob.pi (ν ∘ m)).avg (fun x => view m A E T K F x * M x) + δ := by
  have B := H.lift m S
  obtain ⟨b,hb,hsmall,hB,hH⟩ := hd.middle
  have h₂ : ((slots m S E).card:ℝ) ≤ (sc p 4)^2 := by
    apply le_trans _ (pow_le_pow_left₀ (by positivity) hs 2)
    exact_mod_cast slot_bound m S H.simple.1
  have h₃ : ((slots m S T).card:ℝ) ≤ (sc p 4)^3 := by
    apply le_trans _ (pow_le_pow_left₀ (by positivity) hs 3)
    exact_mod_cast slot_bound m S (k := 3) (fun i hi => (H.simple.2 i hi).1)
  have aux := product_delete_exp (ν ∘ m) (relabelFac m K) (relabelFac m F)
    (slots m S E) (slots m S T) (slots m A E) (slots m A T)
    (1+(sc p 40)⁻¹) (sc p 400) (sc p 9) (sc p 60) (sc p 500) b b
    ∅ A (fun _ => 1) M (slots_mono _ ha _) (slots_mono _ ha _) B.simple
    (slots_simple m A H.simple) B.capK B.capF hd.lam hd.lam' hd.capK hd.capF
    B.ku (fun f hf => B.fu f (mem_sdiff.mp hf).1) (fun _ _ _ => rfl)
    (fun _ => ⟨zero_le_one,le_rfl⟩) hdep hM
    (fun e he h => by have := B.simple.1 _ he; simp [subset_empty.mp h] at this)
    (fun e he h => (mem_sdiff.mp he).2 (slot_iff.mpr
      ⟨(slot_iff.mp (mem_sdiff.mp he).1).1,(slot_iff.mp (mem_sdiff.mp he).1).2.1,h⟩))
    (fun f hf h => (mem_sdiff.mp hf).2 (slot_iff.mpr
      ⟨(slot_iff.mp (mem_sdiff.mp hf).1).1,(slot_iff.mp (mem_sdiff.mp hf).1).2.1,h⟩))
    hb (by have := hd.capF; exact le_trans (by gcongr) hB)
    (by have := hd.capF; have := hd.capK; exact le_trans (by gcongr) hH)
  simp only [mul_one,Prob.avg_one] at aux
  have hp := hd.power ((slots m S E \ slots m A E).card + (slots m S T \ slots m A T).card)
    (by rw [Nat.cast_add]
        exact add_le_add ((Nat.cast_le.mpr (card_le_card sdiff_subset)).trans h₂)
          ((Nat.cast_le.mpr (card_le_card sdiff_subset)).trans h₃))
  have hm₀ : 0 ≤ (Prob.pi (ν ∘ m)).avg (fun x => view m A E T K F x * M x) :=
    Prob.avg_nonneg _ fun x => mul_nonneg (view_nn _ _ H.capK H.capF x) (hM x).1
  unfold view at *
  exact aux.trans (by linarith only [mul_le_mul_of_nonneg_right hp hm₀,hsmall])

theorem PromoInput.project (H : PromoInput p ν K F E T) {u δ : ℝ} (hd : Drop p u δ)
    (m : J → I) (S : Finset J) (hs : (S.card:ℝ) ≤ sc p 4)
    (i : D → J) (A : Finset D) (hi : Set.InjOn i (A : Set D)) (ha : A.image i ⊆ S)
    (M : (D → V) → ℝ) (hM : Mask M) (hdep : Depends A M) :
    (Prob.pi (ν ∘ m)).avg (fun x => view m S E T K F x * M (x ∘ i)) ≤
      (1+u)*(Prob.pi (ν ∘ (m ∘ i))).avg (fun z => view (m ∘ i) A E T K F z * M z) + δ := by
  rw [← project_slots ν m hi _ _ K F (fun _ he => (H.capK _ he).1)
    (fun _ he => (H.capF _ he).1) M hdep]
  apply H.drop hd m S _ hs ha _ (fun x => hM (x ∘ i))
  intro x y he
  exact hdep _ _ fun j hj => he _ (mem_image_of_mem i hj)

omit [Fintype I] [Fintype V] [Nonempty V] in
theorem slots_univ (m : J → I) (E : Finset (Finset I)) :
    slots m univ E = Copies.retained m E := by
  ext T
  simp only [slot_iff,Copies.retained_iff,subset_univ,and_true]

omit [Fintype I] [Fintype V] [Nonempty V] in
theorem slots_empty (m : J → I) (E : Finset (Finset I)) (he : ∀ e ∈ E, e.Nonempty) :
    slots m ∅ E = ∅ := by
  apply eq_empty_of_forall_notMem
  intro e h
  obtain ⟨h₁,_,h₂⟩ := slot_iff.mp h
  have hem := he _ h₁
  rw [subset_empty.mp h₂,image_empty] at hem
  exact not_nonempty_empty hem

theorem PromoInput.bound (H : PromoInput p ν K F E T) {u δ : ℝ} (hd : Drop p u δ)
    (he : u+δ ≤ 1) (m : J → I) (S : Finset J) (hs : (S.card:ℝ) ≤ sc p 4) :
    (Prob.pi (ν ∘ m)).avg (view m S E T K F) ≤ 2 := by
  have he₁ (e : Finset I) (h : e ∈ E) : e.Nonempty :=
    card_pos.mp (by rw [H.simple.1 _ h]; decide)
  have he₂ (e : Finset I) (h : e ∈ T) : e.Nonempty :=
    card_pos.mp (by rw [(H.simple.2 _ h).1]; decide)
  have hm := H.drop hd m S ∅ hs (empty_subset _) (fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩)
    (fun _ _ _ => rfl)
  have heq : view m ∅ E T K F = fun _ => 1 := by
    funext x
    simp only [view,slots_empty m E he₁, slots_empty m T he₂,mulF,prod_empty,mul_one]
  rw [heq] at hm
  simp only [mul_one,Prob.avg_one] at hm
  exact hm.trans (by linarith)

omit [Fintype V] in
theorem view_id (S : Finset I) (hK : ∀ e ∈ E, Depends e (K e)) (hF : ∀ f ∈ T, Depends f (F f))
    (x : I → V) : view id S E T K F x =
      mulF K (E.filter (· ⊆ S)) x * mulF F (T.filter (· ⊆ S)) x := by
  have he (U : Finset (Finset I)) : slots id S U = U.filter (· ⊆ S) := by
    ext e
    simp only [slot_iff,image_id,Set.injOn_id,true_and,mem_filter]
  unfold view
  rw [he,he]
  congr 1
  · refine prod_congr rfl fun e h => ?_
    have hh : e.image id ∈ E := by simpa using (mem_filter.mp h).1
    simpa only [image_id] using relabel_eq (σ := id) (hK _ hh) (Set.injOn_id _) x x
      (fun _ _ => rfl)
  · refine prod_congr rfl fun e h => ?_
    have hh : e.image id ∈ T := by simpa using (mem_filter.mp h).1
    simpa only [image_id] using relabel_eq (σ := id) (hF _ hh) (Set.injOn_id _) x x
      (fun _ _ => rfl)

end R3.Promotion

end

/-! The frozen role and pair data for promotion and its first reversal.
    The two coordinates of the sending law are (future, old tag). -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Promotion
open Params Site

variable {V : Type} [Fintype V] [Nonempty V] {p k q : ℕ}

def testLoss (p : ℕ) : ℝ := (1000*(t p:ℝ))⁻¹ ^ 6
def pzero (p : ℕ) : ℝ := (10^4*(t p:ℝ)^3)⁻¹
def deficit (p : ℕ) : ℝ := (alphaPre p + eta p) / beta p

structure Sender (p : ℕ) (ν σ : Prob V) (S D : V → V → Prop) (L : ℝ)
    (P : Prob (V × V)) : Prop where
  left : P.map Prod.fst = ν
  right : P.map Prod.snd = σ
  seed : ∀ x y, 0 < P.w (x,y) → D x y
  gate : 9/10 ≤ P.mass (fun z => S z.1 z.2)
  lo : 0 ≤ L
  hi : L ≤ mixedCap p
  caps : P.mass (fun z => Real.exp (L+sc p 220) <
      P.w z / (ν.w z.1 * σ.w z.2)) ≤ 1/20
  power : ∀ A B : V → Prop, P.mass (fun z => A z.1 ∧ B z.2) ≤
    (1+postTol p) * (ν.mass A)^(1-deficit p) * (σ.mass B)^(1-deficit p)

variable {A : OptProblem (Idx p k q) V}

def first (p k q : ℕ) := fstY q (2^p) (2^k)

def useRep (L : Finset (Label p q)) (rep : Label p q → Fin (2^k)) :
    Idx p k q → Idx p k q := relabel L L rep (some (first p k q))

def nextPrior (Z : OptResult A) (L : Finset (Label p q)) (r : Label p q)
    (rep : Label p q → Fin (2^k)) (ν σ : Prob V) (i : Idx p k q) : Prob V :=
  if i ∈ old (2^k) L then Z.ν (useRep L rep i)
  else if i ∈ future (2^k) (insert r L) then σ else ν

def nextCap (A : OptProblem (Idx p k q) V) (L : Finset (Label p q)) (r : Label p q)
    (rep : Label p q → Fin (2^k)) (l : ℝ) (e : Finset (Idx p k q)) : ℝ :=
  if e ⊆ old (2^k) (insert r L) then oldCap p
  else if e ⊆ future (2^k) L then l
  else A.L (e.image (useRep L rep))

def nextBlock (G : Input V p k q) (Z : OptResult A) (L : Finset (Label p q))
    (gate : Gate q (2^p) (2^k) V) (r : Label p q) (rep : Label p q → Fin (2^k))
    (ν σ : Prob V) (S : V → V → Prop) (l : ℝ) : OptProblem (Idx p k q) V :=
  Pressure.target A (future (2^k) (insert r L))
    (hard G.c G.E (insert r L) ∅ (putGate (gate ∘ copy L rep) r S))
    (nextPrior Z L r rep ν σ) (fun _ => alphaZero p) (nextCap A L r rep l)

def Feasible (G : Input V p k q) (Z : OptResult A) (L : Finset (Label p q))
    (gate : Gate q (2^p) (2^k) V) (r : Label p q) (rep : Label p q → Fin (2^k))
    (ν σ : Prob V) (S : V → V → Prop) (l : ℝ) : Prop :=
  let B := nextBlock G Z L gate r rep ν σ S l
  ∃ Q : OptTrial B, B.energy Q.Q Q.M ≤ Z.E + prom p k/2

structure Record (G : Input V p k q) (Z : OptResult A) (L : Finset (Label p q))
    (gate : Gate q (2^p) (2^k) V) (r : Label p q)
    (screen : V → Prop) (ξ : Prob V) where
  rep : Label p q → Fin (2^k)
  D : V → V → Prop
  symm : ∀ x y, D x y → D y x
  kept : ∀ x y, D x y → screen x ∧ screen y
  forward : Feasible G Z L gate r rep ξ ξ D 0
  reverse : ∀ (ν σ : Prob V) (S : V → V → Prop) (l : ℝ) (P : Prob (V × V)),
    OnScreen (Z.ν (first p k q)) screen (shiftPost p k) ν →
    OnScreen (Z.ν (first p k q)) screen (shiftPost p k) σ →
    Sender p ν σ S D l P →
    Feasible G Z L gate r rep ν σ S (l + sc p 220)

def Switch (p k : ℕ) {I : Type} [Fintype I] [DecidableEq I]
    {A : OptProblem I V} (Z : OptResult A) (Y : I) (T : V → Prop) : Prop :=
  ∀ ξ : Prob V, OnScreen (Z.ν Y) T (shiftPost p k) ξ →
    PromoInput p (Function.update Z.ν Y ξ) Z.K (Z.F (Params.energy p k)) A.edges A.faces

def PromotionAt (p : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (k q : ℕ) (G : Input V p k q)
    (A : OptProblem (Idx p k q) V) (Z : OptResult A)
    (L C : Finset (Label p q)) (gate : Gate q (2^p) (2^k) V),
    Pressure.Post p k Z → C ⊆ L → A.future = future (2^k) L →
    A.hard = hard G.c G.E L C gate →
    (∀ i ∈ A.future, A.α i = alphaOne p k) →
    Pressure.GoodMass p k Z L L (clearCost p k) →
    ∀ T₀ : V → Prop, (Z.ν (first p k q)).mass (fun x => ¬T₀ x) ≤ testLoss p/2 →
    Switch p k Z (first p k q) T₀ →
    ∃ T : V → Prop, (∀ x, T x → T₀ x) ∧
      (Z.ν (first p k q)).mass (fun x => ¬T x) ≤ testLoss p ∧
      ∀ (ξ : Prob V), OnScreen (Z.ν (first p k q)) T (rCost p k+1) ξ →
      ∀ (r : Label p q), r ∉ L →
      (sc p 3)⁻¹ < ξ.pairMass (SplitActive G L C 0 (roleSignal Z.ν Z.K G.c) (pzero p) r.1) →
      Nonempty (Record G Z L gate r T ξ)

end R3.Promotion

end

/-! Obtaining the common switch from the one-coordinate optimizer estimates. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Promotion
open Params

theorem base_large {p : ℕ} (hp : 1000 ≤ p) {j : ℕ} (hj : 1 ≤ j) :
    1000 ≤ sc p j :=
  le_trans (by exact_mod_cast hp : (1000:ℝ) ≤ p) (le_sc (by omega) hj)

theorem face_small {p k : ℕ} (hp : 1000 ≤ p) (hk : k ≤ p) :
    faceCap p k ≤ sc p 9 := by
  have hi : 1 ≤ p := by omega
  have h := base_large hp (show 1 ≤ 6 by decide)
  have h₄ : 0 ≤ sc p 4 := (sc_pos ..).le
  have hd : 0 ≤ dCost p k := (d_pos ..).le
  have h₆ : 0 ≤ sc p 6 := (sc_pos ..).le
  have ht : Params.energy p k ≤ sc p 6 ^ 11 := by
    unfold Params.energy
    rw [show 11 = 10+1 by decide, pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ h₄ (sc_mono hi (by decide : 4 ≤ 6)) 10)
      (d_upper hi hk) hd (pow_nonneg h₆ 10)
  have hl := one_le_pow₀ (sc_one p 6) (n := 11)
  unfold faceCap
  calc
    _ ≤ sc p 6 ^ 12 := by rw [show 12 = 11+1 by decide, pow_succ]; nlinarith
    _ ≤ _ := sc_pow_le hi (by decide) (by omega)

theorem delta_small {p : ℕ} (hp : 1000 ≤ p) : delta p ≤ testLoss p / 2 := by
  have ht := base_large hp (show 1 ≤ 3 by decide)
  have hp' : 0 ≤ sc p 3 := by linarith
  have hu : 2 * (1000 * sc p 3)^6 ≤ sc p 40 := by
    calc
      _ ≤ sc p 3 * (sc p 3 * sc p 3)^6 := by gcongr; linarith
      _ = sc p 3 ^ 13 := by ring
      _ ≤ _ := sc_pow_le (by omega) (by decide) (by omega)
  unfold delta testLoss
  rw [t_cast, inv_pow, ← one_div, ← one_div, div_div, mul_comm _ (2:ℝ)]
  exact one_div_le_one_div_of_le (by have := sc_pos p 3; positivity) hu

theorem shift_bound (p k : ℕ) : alphaOne p k * shiftPost p k ≤ 1 / vbase p ^ 2 := by
  have h := r_pos p k
  have hv : 1 ≤ vbase p := sc_one ..
  have hp : 0 < vbase p := by linarith
  unfold alphaOne shiftPost
  field_simp
  exact one_le_pow₀ hv

variable {V I : Type} [Fintype I] [DecidableEq I] [Fintype V]
  {A : OptProblem I V} {p k : ℕ}

theorem simple (A : OptProblem I V) : SimpleScopes A.edges A.faces := by
  refine ⟨fun _ h => (mem_powersetCard.mp (mem_filter.mp h).1).2, ?_⟩
  intro t ht
  obtain ⟨h₁,h₂⟩ := mem_filter.mp ht
  refine ⟨(mem_powersetCard.mp h₁).2,?_⟩
  intro e he
  obtain ⟨h,h'⟩ := mem_powersetCard.mp he
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,h'⟩,
    (card_le_card (inter_subset_inter h (Subset.refl _))).trans h₂⟩

theorem of_tests {Z : OptResult A} (hest : OptEstimates p k Z)
    {ν : I → Prob V} (tests : OptTests p k Z ν) (hp : 1000 ≤ p) (hk : k ≤ p) :
    PromoInput p ν Z.K (Z.F (energy p k)) A.edges A.faces := by
  have hx : Real.exp (-(sharp p)) ≤ Real.exp (-(sc p 500)) :=
    Real.exp_le_exp.mpr (neg_le_neg (sc_mono (by omega) (by decide : 500 ≤ 710)))
  refine ⟨simple A,hest.bounded,?_,?_,?_,?_,tests.faceMean⟩
  · intro f hf
    obtain ⟨h,h'⟩ := hest.boundedF f hf
    exact ⟨h,fun x => ⟨(h' x).1,(h' x).2.trans (Real.exp_le_exp.mpr (face_small hp hk))⟩⟩
  · intro e he u hu
    exact (tests.ku e he u hu).trans (add_le_add le_rfl hx)
  · intro f hf u v hu hv
    exact (tests.fu f hf u v hu hv).trans (add_le_add le_rfl hx)
  · intro e he
    rw [tests.pairMean e he]
    exact sub_le_self _ (inv_nonneg.mpr (sc_pos ..).le)

theorem switch_of_estimates {Z : OptResult A} (hest : OptEstimates p k Z)
    {Y : I} (hy : A.α Y = alphaOne p k) (hp : 1000 ≤ p) (hk : k ≤ p) :
    ∃ S : V → Prop, (Z.ν Y).mass (fun x => ¬S x) ≤ testLoss p/2 ∧ Switch p k Z Y S := by
  have hlo : 0 ≤ shiftPost p k := mul_nonneg (r_pos ..).le (by unfold vbase; positivity)
  obtain ⟨S,hS,h⟩ := hest.shifted Y (shiftPost p k) hlo (by rw [hy]; exact shift_bound p k)
  have he : (Z.ν Y).mass (fun x => ¬S x) + (Z.ν Y).mass S = 1 := by
    unfold Prob.mass
    rw [← Prob.avg_add]
    convert (Z.ν Y).avg_one using 1
    congr 1
    funext x
    by_cases hx : S x <;> simp [hx]
  exact ⟨S,by linarith [delta_small hp],fun ξ hξ => of_tests hest (h ξ hξ.1 hξ.2) hp hk⟩

end R3.Promotion

end

/-! The three possible actions after comparing the optimizers.
The centre may copy arbitrary roles. At a receiver only its
uncertified incoming role may be replaced. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Site
open Params
variable {V : Type} [Fintype V] {p k q : ℕ} {G : Input V p k q} {x : Choice G}

namespace Team
variable (w : Team x)
def permitted : Option x.J → Finset (Label p q)
  | none => x.x.f.A
  | some j => {(w.recv j).i.1}

def saving : Option x.J → ℝ
  | none => clearCost p k
  | some _ => 1
end Team

namespace Visit
variable {w : Team x} (v : Visit w)

def CheapCall : Prop :=
  ∀ j : Option x.J,
    Pressure.Cheap p (v.Z j) G.c G.E (w.frame j).A (w.frame j).C (w.permitted j)
      (w.frame j).gate (Team.saving j) → w.outcome

def InsertCall : Prop :=
  ∀ (j : x.J) (ξ : Fin (2^k) → Prob V),
    (∀ i, (ξ i).dom (rCost p k + 2) ((v.Z (some j)).ν (w.X j))) →
    let f := w.frame (some j)
    let B := Pressure.install p (v.Z (some j)) G.c G.E f.A f.C f.gate
      (w.recv j).i.1 (w.recv j).i.2 ξ
    ∀ T : OptTrial B, B.energy T.Q T.M ≤ (v.Z (some j)).E + ins p k / 2 → w.outcome

def PromoteCall [Nonempty V] : Prop :=
  ∀ (r : Label p q), r ∉ x.x.f.A → ∀ (screen : V → Prop) (ξ : Prob V),
    OnScreen ((v.Z none).ν (fstY q (2^p) (2^k))) screen (rCost p k + 1) ξ →
    Promotion.Record G (v.Z none) x.x.f.A x.x.f.gate r screen ξ → w.outcome

def Delivery : Prop :=
  ((v.Z none).ν (fstY q (2^p) (2^k))).dom (lawCost p k-1) G.π ∧
  ∀ i : Slot p k q, i.1 ∈ x.x.f.A →
    ((v.Z none).ν (Sum.inl i)).dom (lawCost p k) G.π

end Visit
end R3.Site

end

/-! The raw joint law of a parked sender meets the assumptions
of the construction upon first arrival (Section 10). -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Site
open Params Transfer

variable {V : Type} [Fintype V] {p k q : ℕ} {G : Input V p k q}

lemma mixed_mem {I : Type} [Fintype I] [DecidableEq I] {A : OptProblem I V}
    {i y : I} (hi : i ∈ A.old) (hy : y ∈ A.future) :
    ({i,y} : Finset I) ∈ A.edges := by
  have h := (mem_sdiff.mp hi).2
  have hne : i ≠ y := fun he => h (he.symm ▸ hy)
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by simp [hne]⟩,?_⟩
  have he : ({i,y} : Finset I) ∩ A.future ⊆ {y} := by
    intro a ha
    obtain ⟨hs,hf⟩ := mem_inter.mp ha
    rcases mem_insert.mp hs with rfl | ht
    · exact (h hf).elim
    exact ht
  exact (card_le_card he).trans_eq (card_singleton _)

private theorem raw_pair {I : Type} [Fintype I] [DecidableEq I] (Q : Prob (I → V))
    (i j : I) (x : I → V) : (sep Q i j).w (x i,x j) = Q.within {i,j} x := by
  rw [sep,Prob.map_w,Prob.within]
  congr 1
  funext u
  simp

private theorem sep_mass {I : Type} [Fintype I] [DecidableEq I] (Q : Prob (I → V))
    (i j : I) (H : V × V → Prop) :
    (sep Q i j).mass H = Q.mass (fun x => H (x i,x j)) := by
  unfold Prob.mass sep
  rw [Prob.avg_map]

private theorem sep_marg {I : Type} [Fintype I] [DecidableEq I] (Q : Prob (I → V))
    (i j : I) :
    (sep Q i j).map Prod.fst = Q.marg i ∧ (sep Q i j).map Prod.snd = Q.marg j := by
  constructor
  · apply Opt.prob_ext
    funext x
    rw [Prob.marg,Prob.map_w,Prob.map_w,sep_mass]
  · apply Opt.prob_ext
    funext x
    rw [Prob.marg,Prob.map_w,Prob.map_w,sep_mass]

private lemma change_exp (P : Prob V) (E : V → Prop) {s t : ℝ} (h : t ≤ s)
    (hp : 0 < P.mass E) : P.mass E ^ s ≤ P.mass E ^ t :=
  Real.rpow_le_rpow_of_exponent_ge hp (P.mass_le_one E) h

namespace Park
variable (w : Park G)

abbrev raw := sep w.x.z.Q w.S.sel (Sum.inl w.i)
abbrev left := w.x.z.Q.marg w.S.sel
abbrev right := w.x.z.Q.marg (Sum.inl w.i)

lemma raw_gate :
    9/10 ≤ w.raw.mass (fun z => w.face.screen z.1 z.2) := by
  have h := w.accept.1 _ (w.x.old_inl _ w.active)
  unfold Sender.failure at h
  rw [raw,sep_mass]
  change 9/10 ≤ w.x.z.Q.mass (fun u => w.S.gate (Sum.inl w.i) (u w.S.sel) (u (Sum.inl w.i)))
  have htot (P : (Idx p k q → V) → Prop) :
      w.x.z.Q.mass P + w.x.z.Q.mass (fun x => ¬ P x) = 1 := by
    unfold Prob.mass
    rw [← Prob.avg_add]
    apply Eq.trans _ w.x.z.Q.avg_one
    congr 1
    funext x
    by_cases hP : P x <;> simp [hP]
  linarith only [h,htot (fun u => w.S.gate (Sum.inl w.i) (u w.S.sel) (u (Sum.inl w.i)))]

lemma raw_seed (x y : V) (h : 0 < w.raw.w (x,y)) : w.x.f.gate w.i y x := by
  rw [raw,sep,Prob.map_w] at h
  obtain ⟨z,hz,he⟩ := pos_point _ _ h
  obtain ⟨h1,h2⟩ := Prod.mk.inj he
  have hs := (congrArg (fun U => w.S.sel ∈ U) w.x.future_eq).mp w.S.sel_mem
  rw [← h1,← h2]
  exact (w.x.supports _ hz _ hs).2.1 _ w.active _

lemma raw_caps (hp : 100 ≤ p) (he : OptEstimates p k w.x.z) :
    w.raw.mass (fun z => Real.exp (w.face.allowance + sc p 220) <
      w.raw.w z / (w.left.w z.1 * w.right.w z.2)) ≤ 1/20 := by
  rw [raw,sep_mass]
  apply le_trans _ (le_trans he.inputcaps ?_)
  · apply Prob.mass_mono
    intro x hx hg
    have h := (hg.2 _ (w.x.old_inl _ w.active) _ w.S.sel_mem).2
    let i := (Sum.inl w.i : Idx p k q)
    have hn : i ≠ w.S.sel := fun hi => w.x.old_not _ w.active (show i ∈ w.x.A.future from hi.symm ▸ w.S.sel_mem)
    unfold kernel at h
    rw [prod_insert (by simpa using hn : i ∉ ({w.S.sel}:Finset _)),prod_singleton] at h
    change Real.exp (w.x.A.L {i,w.S.sel} + sc p 220) <
      (sep w.x.z.Q w.S.sel i).w (x w.S.sel,x i) /
        ((w.x.z.Q.marg w.S.sel).w (x w.S.sel) * (w.x.z.Q.marg i).w (x i)) at hx
    rw [raw_pair,Finset.pair_comm w.S.sel i, mul_comm] at hx
    have hlt := Real.log_lt_log (Real.exp_pos _) hx
    rw [Real.log_exp] at hlt
    exact hlt.not_ge (h.trans (add_le_add_right
      (sc_mono G.scale.p_pos (by decide : 165 ≤ 220)) _))
  · have hn := le_sc G.scale.p_pos (by decide : 1 ≤ 164)
    have hge : (100:ℝ) ≤ p := by exact_mod_cast hp
    calc
      _ ≤ ((100:ℝ)⁻¹)^2 := pow_le_pow_left₀ (inv_nonneg.mpr (sc_pos _ _).le)
        (one_div_le_one_div_of_le (by norm_num) (hge.trans hn) |> (fun h => by simpa only [one_div] using h)) 2
      _ ≤ _ := by norm_num

lemma raw_power (he : OptEstimates p k w.x.z) (U D : V → Prop) :
    w.raw.mass (fun z => U z.1 ∧ D z.2) ≤
      (1+postTol p) * (w.left.mass U)^(1-Promotion.deficit p) *
        (w.right.mass D)^(1-Promotion.deficit p) := by
  have hi := w.x.old_inl w.i w.active
  have hy := w.S.sel_mem
  have hne : w.S.sel ≠ Sum.inl w.i := fun h => w.x.old_not _ w.active (h ▸ hy)
  have hem : ({w.S.sel, Sum.inl w.i} : Finset (Idx p k q)) ∈ w.x.A.edges := by
    rw [Finset.pair_comm]
    exact mixed_mem hi hy
  rw [raw,sep_mass]
  have h := he.rawPower _ hem _ _ hne rfl U D
  have h0 := w.left.mass_nonneg U
  have h1 := w.right.mass_nonneg D
  have hp : 0 < postTol p := inv_pos.mpr (sc_pos _ _)
  by_cases hx : 0 < w.left.mass U
  · have hl : w.x.A.deficit w.S.sel ≤ Promotion.deficit p := by
      unfold OptProblem.deficit Promotion.deficit
      rw [w.x.pre.eta,w.x.pre.be]
      exact div_le_div_of_nonneg_right
        (add_le_add_left (w.x.future_rate_le _ hy) _) (inv_nonneg.mpr (sc_pos _ _).le)
    have hr : w.x.A.deficit (Sum.inl w.i) = Promotion.deficit p := by
      rw [OptProblem.deficit, Promotion.deficit, w.x.ordinary _ hi,w.x.pre.eta,w.x.pre.be]
    have hc : optPrec p w.x.A ≤ postTol p := by
      rw [optPrec,w.x.pre.ord,ite_eq_left rfl,postTol]
      exact (inv_le_inv₀ (sc_pos _ _) (sc_pos _ _)).mpr
        (sc_mono G.scale.p_pos (by decide))
    rw [hr] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg h1 _))
    exact mul_le_mul (add_le_add_right hc _)
      (change_exp w.left U (sub_le_sub_left hl 1) hx)
      (Real.rpow_nonneg h0 _) (by linarith)
  · have hm : w.x.z.Q.mass (fun u => U (u w.S.sel)) = w.left.mass U := by
      unfold left Prob.marg Prob.mass
      rw [Prob.avg_map]
    apply le_trans _ (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg h0 _))
      (Real.rpow_nonneg h1 _))
    exact (w.x.z.Q.mass_mono (fun _ hu => hu.1)).trans (hm.trans_le (le_of_not_gt hx))

lemma sender_of_pre [Nonempty V] (hp : 100 ≤ p) (opt : OptAt p)
    {D : V → V → Prop} (eq : w.x.f.gate w.i = D) (hs : ∀ x y, D x y → D y x) :
    Promotion.Sender p w.left w.right w.face.screen D w.face.allowance w.raw := by
  have h := opt _ _ _ G.hk G.small.le _ _ (scaled_pre w.x.pre)
  have hm := sep_marg w.x.z.Q w.S.sel (Sum.inl w.i)
  have hi := w.x.old_inl w.i w.active
  have hy := w.S.sel_mem
  refine ⟨hm.1,hm.2,?_,w.raw_gate,w.x.z.good.caps _ (mixed_mem hi hy),
    w.x.pre.arm _ hi _ hy,w.raw_caps hp h,w.raw_power h⟩
  intro x y hxy
  apply hs
  rw [← eq]
  exact w.raw_seed x y hxy

end Park
end R3.Site

end

/-! Uniform tolerances for projecting large collections of independent copies.
    The multiplier only needs inverse polynomial precision. The small
    event selected at the very end uses the additive error separately. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Promotion
open Params

def tiny (p : ℕ) : ℝ := ((t p : ℝ)^60)⁻¹
def priceA (p : ℕ) : ℝ := (t p : ℝ)^3
def err (p : ℕ) : ℝ := Real.exp (-(priceA p+5))
def batch (p : ℕ) := (t p)^9

theorem t_high {p : ℕ} (hp : 1000 ≤ p) : 1000 ≤ (t p:ℝ) := base_large hp (by decide)

theorem tiny_pos (p : ℕ) : 0 < tiny p :=
  inv_pos.mpr (pow_pos (sc_pos p 3) 60)

theorem exp_tiny {p : ℕ} (hp : 1000 ≤ p) : Real.exp (-priceA p) ≤ tiny p := by
  have ht := t_high hp
  have ht₀ : (0:ℝ) < t p := by linarith
  have hl : Real.log ((t p:ℝ)^60) ≤ priceA p := by
    rw [Real.log_pow,priceA]
    push_cast
    have ha : 60 ≤ (t p:ℝ)^2 := by nlinarith
    have hb := mul_le_mul_of_nonneg_right ha ht₀.le
    linarith [Real.log_le_sub_one_of_pos ht₀]
  rw [Real.exp_neg,tiny,inv_le_inv₀ (Real.exp_pos _) (pow_pos ht₀ 60)]
  exact (Real.log_le_iff_le_exp (pow_pos ht₀ 60)).mp hl

theorem err_tiny {p : ℕ} (hp : 1000 ≤ p) : err p ≤ tiny p :=
  (Real.exp_le_exp.mpr (show -(priceA p+5) ≤ -priceA p by linarith)).trans (exp_tiny hp)

theorem tiny_s20 {p : ℕ} (hp : 1000 ≤ p) : (sc p 20)⁻¹ ≤ tiny p := by
  rw [tiny,t_cast,inv_le_inv₀ (sc_pos ..) (pow_pos (sc_pos p 3) 60)]
  exact sc_pow_le (by omega) (by decide) (by omega)

theorem tiny_half {p : ℕ} (hp : 1000 ≤ p) : tiny p ≤ 1/2 := by
  have ht := t_high hp
  rw [tiny,← one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    ((show (2:ℝ) ≤ t p by linarith).trans (le_self_pow₀ (by linarith) (by decide)))

theorem weak_power {x y : ℝ} (n : ℕ)
    (hx : 0 < x) (hy' : y ≤ 1)
    (he : 2 * n / x ≤ y) : (1+x⁻¹)^n ≤ 1+y := by
  let a := (n:ℝ)*x⁻¹
  have ha : 0 ≤ a := by unfold a; positivity
  have hu : 2*a ≤ y := by simpa only [a,div_eq_mul_inv,mul_assoc] using he
  have hv : a ≤ 1/2 := by linarith
  have h : Real.exp a ≤ 1+2*a := by
    rw [← mul_le_mul_iff_left₀ (Real.exp_pos (-a)),← Real.exp_add,add_neg_cancel,
      Real.exp_zero]
    calc
      _ ≤ (1+2*a)*(-a+1) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)
  refine (pow_le_pow_left₀ (by positivity) (show 1+x⁻¹ ≤ Real.exp x⁻¹ from
    by linarith [Real.add_one_le_exp x⁻¹]) n).trans ?_
  rw [← Real.exp_nat_mul]
  exact h.trans (by linarith)

theorem product_power {p : ℕ} (hp : 1000 ≤ p) (n : ℕ)
    (hn : (n:ℝ) ≤ (sc p 4)^2+(sc p 4)^3) :
    (1 + (sc p 40)⁻¹)^n ≤ 1 + tiny p := by
  have hs := base_large hp (show 1 ≤ 4 by decide)
  have hs' := sc_pos p 4
  apply weak_power n (sc_pos p 40) ((tiny_half hp).trans (by norm_num))
  rw [tiny,t_cast,← one_div,div_le_div_iff₀ (sc_pos ..) (pow_pos (sc_pos p 3) 60),one_mul]
  have ht : (sc p 3)^60 ≤ sc p 4 := sc_pow_le (by omega) (by decide) (by omega)
  calc
    _ ≤ 2*((sc p 4)^2+(sc p 4)^3)*sc p 4 := by gcongr
    _ ≤ (sc p 4)^5 := by
      have h₁ := pow_le_pow_right₀ (sc_one p 4) (show 2 ≤ 3 by decide)
      have h₂ := mul_le_mul_of_nonneg_right (show 4 ≤ sc p 4 by linarith) (pow_pos hs' 4).le
      linarith only [h₂,mul_le_mul_of_nonneg_right h₁ hs'.le]
    _ ≤ _ := sc_pow_le (by omega) (by decide) (by omega)

theorem additive_small {p : ℕ} (hp : 1000 ≤ p) : 2*Real.exp (-sc p 20) ≤ err p := by
  have ht := t_high hp
  have hs : priceA p+6 ≤ sc p 20 := by
    apply le_trans _ (sc_pow_le (C:=4) (i:=3) (by omega) (by decide) (by omega))
    have hm := mul_le_mul_of_nonneg_right ht (pow_pos (sc_pos p 3) 3).le
    have h := one_le_pow₀ (sc_one p 3) (n := 3)
    rw [t_cast] at hm
    unfold priceA
    rw [t_cast]
    linarith
  calc
    _ ≤ Real.exp 1 * Real.exp (-sc p 20) := by
      exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le
    _ ≤ err p := by rw [← Real.exp_add,err]; apply Real.exp_le_exp.mpr; linarith

theorem coarse {X : ℝ} (h : 1000 ≤ X) :
    X + X^3*X + X^2*X + 100*(X^2+X^3+1) ≤ X^5 := by
  have h₀ : 1 ≤ X := by linarith
  have h₁ : X ≤ X^4 := le_self_pow₀ h₀ (by decide)
  have h₂ := pow_le_pow_right₀ h₀ (show 2 ≤ 4 by decide)
  have h₃ := pow_le_pow_right₀ h₀ (show 3 ≤ 4 by decide)
  have h₄ := mul_le_mul_of_nonneg_right h (pow_nonneg (show 0 ≤ X by linarith) 4)
  linarith

theorem drop_ready {p : ℕ} (hp : 1000 ≤ p) : Drop p (tiny p) (err p) := by
  have hp₁ : 1 ≤ p := by omega
  have h₄ := sc_pos p 4
  have h₉ := sc_pos p 9
  have h₂₀ := sc_pos p 20
  have h₄₀₀ := sc_pos p 400
  refine ⟨(tiny_pos _).le,(Real.exp_pos _).le,sc_one ..,
    le_add_of_nonneg_right (inv_nonneg.mpr (sc_pos ..).le),?_,h₄₀₀.le,h₉.le,
    ⟨sc p 20,h₂₀.le,additive_small hp,?_,?_⟩,product_power hp⟩
  · have h := inv_le_one_of_one_le₀ (sc_one p 40)
    linarith
  · have h := sc_mono hp₁ (show 4 ≤ 20 by decide)
    have h' := sc_mono hp₁ (show 9 ≤ 20 by decide)
    calc
      _ ≤ sc p 20 + (sc p 20)^3*sc p 20 + (sc p 20)^2*sc p 20 +
          100*((sc p 20)^2+(sc p 20)^3+1) := by
        have h₀ := mul_nonneg (sq_nonneg (sc p 20)) h₂₀.le
        exact add_le_add ((add_le_add le_rfl (by gcongr)).trans
          (le_add_of_nonneg_right h₀)) (by gcongr)
      _ ≤ _ := (coarse (base_large hp (by decide))).trans (sc_pow_le hp₁ (by decide) (by omega))
  · have h := sc_mono hp₁ (show 4 ≤ 400 by decide)
    have h' := sc_mono hp₁ (show 9 ≤ 400 by decide)
    have h'' := sc_mono hp₁ (show 20 ≤ 400 by decide)
    calc
      _ ≤ sc p 400 + (sc p 400)^3*sc p 400 + (sc p 400)^2*sc p 400 +
          100*((sc p 400)^2+(sc p 400)^3+1) := by gcongr
      _ ≤ _ := (coarse (base_large hp (by decide))).trans (sc_pow_le hp₁ (by decide) (by omega))

theorem drop_margin {p : ℕ} (hp : 1000 ≤ p) : tiny p + err p ≤ 1 := by
  linarith only [tiny_half hp,err_tiny hp]

theorem first_shift {p k : ℕ} (hp : 1000 ≤ p) : rCost p k+1 ≤ shiftPost p k := by
  have hv := base_large hp (show 1 ≤ 800 by decide)
  have hn : 2 ≤ (vbase p)^26 :=
    le_trans (show 2 ≤ vbase p from by unfold vbase;linarith)
      (le_self_pow₀ (sc_one ..) (by decide))
  exact le_trans (show rCost p k+1 ≤ rCost p k * 2 by linarith [r_one p k])
    (mul_le_mul_of_nonneg_left hn (r_pos p k).le)

theorem budget_floor {p : ℕ} (hp : 1000 ≤ p) :
    2*Pressure.tol p ≤ (testLoss p / 2) * tiny p := by
  have ht := t_high hp
  let X := (t p:ℝ)
  have hx : 1000 ≤ X := ht
  have hx₀ : 0 < X := by linarith
  have hx₁ : 1 ≤ X := by linarith
  change 2*(1/X^100) ≤ ((1000*X)⁻¹^6/2)*(X^60)⁻¹
  rw [inv_pow]
  field_simp
  have hh : 1000^6 ≤ X^6 := by gcongr
  have hj : 4 * (1000:ℝ)^6 ≤ X^34 := by
    calc
      _ ≤ X*X^6 := by gcongr;linarith
      _ = X^7 := by ring
      _ ≤ X^34 := pow_le_pow_right₀ hx₁ (by decide)
  nlinarith

theorem large_t {p : ℕ} (hp : 10000 ≤ p) : 10000 ≤ (t p:ℝ) :=
  (show (10000:ℝ) ≤ p by exact_mod_cast hp).trans (le_sc (by omega) (by decide))

theorem pzero_large {p : ℕ} (hp : 10000 ≤ p) :
    ((t p:ℝ)^4)⁻¹ ≤ pzero p := by
  have h := large_t hp
  have h₀ : 0 < (t p:ℝ) := by linarith
  unfold pzero
  rw [inv_le_inv₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h (pow_pos h₀ 3).le]

theorem pzero_le {p : ℕ} (hp : 1000 ≤ p) : pzero p ≤ 1 := by
  unfold pzero
  exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ ((show 1 ≤ (1000:ℝ) by norm_num).trans (t_high hp))))

theorem pzero_pos (p : ℕ) : 0 < pzero p := by
  have h : 0 < (t p:ℝ) := sc_pos .. 
  unfold pzero
  positivity

theorem tiny_bound {p : ℕ} (hp : 1000 ≤ p) {k : ℕ} (hk : k ≤ 60) :
    tiny p ≤ ((t p:ℝ)^k)⁻¹ := by
  have h := t_high hp
  have h₀ : 0 < (t p:ℝ) := by linarith
  rw [tiny,inv_le_inv₀ (by positivity) (by positivity)]
  exact pow_le_pow_right₀ (by linarith) hk

theorem response_tol {p : ℕ} (hp : 10000 ≤ p) : tiny p ≤ pzero p / 4 := by
  have ht := large_t hp
  have hz : 0 < (t p:ℝ) := by linarith
  apply le_trans (tiny_bound (by omega : 1000 ≤ p) (show 5 ≤ 60 by decide))
  exact le_trans (by field_simp; linarith : ((t p:ℝ)^5)⁻¹ ≤ ((t p:ℝ)^4)⁻¹/4)
    (by gcongr; exact pzero_large hp)

theorem batch_bound {p : ℕ} (hp : 10000 ≤ p) :
    (1-pzero p/2)^batch p ≤ ((t p:ℝ)^4)⁻¹ := by
  have ht := large_t hp
  have hz : 0 < (t p:ℝ) := by linarith
  have h₀ := pzero_pos p
  have h₁ := pzero_le (by omega : 1000 ≤ p)
  have h : (1-pzero p/2) ≤ Real.exp (-(pzero p/2)) := by
    linarith [Real.add_one_le_exp (-(pzero p/2))]
  apply le_trans (pow_le_pow_left₀ (by linarith) h (batch p))
  rw [← Real.exp_nat_mul,mul_neg,Real.exp_neg,inv_le_inv₀ (Real.exp_pos _) (by positivity)]
  apply le_trans _ (Real.add_one_le_exp _)
  apply le_trans _ (le_add_of_nonneg_right zero_le_one)
  rw [batch,Nat.cast_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (pzero_large hp) (by norm_num : (0:ℝ) ≤ 2)) (pow_pos hz 9).le)
  field_simp
  linarith

theorem last_loss (p : ℕ) :
    err p ≤ Real.exp (-priceA p) / 5 := by
  have he : 5 ≤ Real.exp 5 := by linarith [Real.add_one_le_exp 5]
  unfold err
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 5)]
  exact (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans
    (by rw [← Real.exp_add,show -(priceA p+5)+5 = -priceA p by ring])

theorem final_choice {p : ℕ} (hp : 1000 ≤ p) :
    5*(t p:ℝ)*((t p:ℝ)^(10:ℕ))^(t p) ≤ Real.exp (priceA p) := by
  have ht := t_high hp
  have hz : 0 < (t p:ℝ) := by linarith
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) hz.ne',Real.log_pow,Real.log_pow]
  push_cast
  have hh := Real.log_le_sub_one_of_pos hz
  have h₁ : 0 ≤ (t p:ℝ) - 100 := by linarith
  have h₂ : (t p:ℝ) ≤ (t p:ℝ)^2 := le_self_pow₀ (by linarith) (by decide)
  unfold priceA
  linarith only [ht,h₂,mul_nonneg h₁ (sq_nonneg (t p:ℝ)),
    hh, Real.log_le_sub_one_of_pos (show (0:ℝ) < 5 by norm_num),
    mul_le_mul_of_nonneg_left hh hz.le]

end R3.Promotion

end

/-! The centre and all certified labels retain the original input
density bound, including the reserve for restricting the centre. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Site.Visit

open Params Transfer
variable {V : Type} [Fintype V] {p k q : ℕ} {G : Input V p k q}
  {x : Choice G} {w : Team x} (v : Visit w)

theorem centre_dom [Nonempty V] (he : OptEstimates p k (v.Z none))
    (i : Idx p k q) :
    ((v.Z none).ν i).dom (carryTwo p k) (source x.x.z x.S.sel i) := by
  have h₁ := he.nu_dom i
  have h₂ := (v.comp.1 none).shift i
  change ((v.Z none).ν i).dom (sc p 700 / v.M.coeff none i) (v.π none i) at h₁
  change (v.π none i).dom (sc p 700 / v.M.coeff none i) (source x.x.z x.S.sel i) at h₂
  apply dom_via h₁ h₂
  have ht : alphaTwo p k ≤ v.M.coeff none i :=
    G.scale.alpha_ok.2.1.trans (v.rates none i).1
  have hd := div_le_div_of_nonneg_left (sc_pos p 700).le G.scale.alpha_ok.1 ht
  linarith only [hd, G.scale.charges.2.2.2, carryTwo_one p k]

theorem delivery [Nonempty V] (he : OptEstimates p k (v.Z none)) : v.Delivery := by
  constructor
  · have h := v.centre_dom he (fstY q (2^p) (2^k))
    rw [source,ite_eq_left x.x.first] at h
    have hu := (congrArg (fun Y => x.S.sel ∈ Y) x.x.future_eq).mp x.S.sel_mem
    have hm := (x.x.density x.S.sel).1.2 hu
    apply dom_via h hm.1
    have hbig := (all_mono p k (Nat.succ_le_succ x.x.age_le)).trans
      ((all_mono p k (show nloc p+1 ≤ nloc p+5 by omega)).trans G.scale.all)
    rw [all_next p k x.x.age] at hbig
    unfold unitShift at hbig
    linarith only [hbig,carryTwo_one p k,shiftPre_one p k]
  · intro i hi
    have h := v.centre_dom he (Sum.inl i)
    rw [source,ite_eq_right (x.x.old_not i hi)] at h
    have hd := (x.x.density (Sum.inl i)).1.1 i rfl hi
    obtain ⟨hj,hbase,_⟩ := (x.x.ports i hi).2.1
    have hg := G.scale.old_global x.x.age_le hj hd.1 hbase
    exact G.scale.output (by omega) (dom_raise h (by linarith)) hg

end R3.Site.Visit

end

/-! Tracking of old and future position laws through one simultaneous
experiment. A shared tag is distinguished from the other old positions. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Site
open Params Transfer
variable {V : Type} [Fintype V] {p k q : ℕ} {G : Input V p k q}
  {x : Choice G} {w : Team x}

def oldOK (k j : ℕ) (h : Summary V p q) (μ : Prob V) : Prop :=
  μ.dom (oldShift p k h.kind j) h.base ∧
  (h.kind = .fresh → ∀ v, 0 < μ.w v → h.keep v)

def warmOK (k j : ℕ) (h : Summary V p q) (μ : Prob V) : Prop :=
  μ.dom (hotShift p k j) h.base ∧ ∀ v, 0 < μ.w v → h.keep v

theorem oldOK_mono {h : Summary V p q} {μ : Prob V} {i j : ℕ}
    (hi : i ≤ j) (ho : oldOK k i h μ) : oldOK k j h μ :=
  ⟨dom_raise ho.1 (old_mono p k _ hi),ho.2⟩

theorem oldOK_shift {h : Summary V p q} {μ ν : Prob V} {j : ℕ}
    (hs : μ.dom (carryPre p) ν) (ho : oldOK k j h ν) : oldOK k (j+1) h μ :=
  ⟨old_copy hs ho.1,fun hf => preserve hs (ho.2 hf)⟩

lemma Live.old_ok (l : Live G) {i : Slot p k q} (hi : i.1 ∈ l.f.A) :
    oldOK k l.age (l.f.port i) (l.z.ν (Sum.inl i)) :=
  (l.density _).1.1 i rfl hi

lemma Live.all_ok (l : Live G) {u : Idx p k q} (hu : u ∈ l.A.future) :
    (l.z.ν u).dom (allShift p k l.age) G.π :=
  ((l.density _).1.2 (by rwa [← l.future_eq])).1

lemma Live.warm_ok (l : Live G) {u : Idx p k q} (hu : u ∈ l.A.future)
    {h : Summary V p q} (hh : h ∈ l.f.need) (hk : h.kind = .fresh) :
    warmOK k l.age h (l.z.ν u) :=
  ((l.density _).1.2 (by rwa [← l.future_eq])).2 h hh hk

namespace Team
variable (v : Team x)

abbrev anchor (j : Option x.J) : Live G := (v.block j).x

def origin : Option x.J → Option (Slot p k q)
  | none => none
  | some j => some (v.recv j).i

lemma frame_A (j : Option x.J) : (v.frame j).A = (v.anchor j).f.A := by
  cases j <;> rfl

lemma frame_C (j : Option x.J) : (v.frame j).C = (v.anchor j).f.C := by
  cases j <;> rfl

lemma cert (j : Option x.J) : (v.frame j).C ⊆ (v.frame j).A := by
  rw [v.frame_A,v.frame_C]
  exact (v.anchor j).cert

lemma fresh_inherited (j : Option x.J) {h : Summary V p q}
    (hh : h ∈ (v.frame j).need) (hk : h.kind = .fresh) :
    h ∈ (v.anchor j).f.need := by
  cases j with
  | none => exact hh
  | some j => exact Frame.modify_hot _ _ _ (x.send j).not_fresh hh hk

lemma eligible (j : Option x.J) {i : Slot p k q} (hi : i.1 ∈ (v.frame j).A) :
    i.1 ∈ (v.anchor j).f.A := v.frame_A j ▸ hi

lemma crossing_limit (j : x.J) :
    (x.send j).face.allowance ≤ priceBound p (v.recv j).x.age (x.send j).face.age := by
  have h := (x.x.costs (x.tag j) (x.send j).active).2 _ x.S.sel_mem
  rw [← v.link j] at h
  rw [price_comm]
  exact h

include v in
lemma crossing_base (j : x.J) : (x.send j).face.Good p k G.π := by
  refine Port.good_of_price x.x.age_le (x.x.all_ok x.S.sel_mem) ?_
    (v.recv j).x.age_le (v.crossing_limit j)
  exact x.x.z.good.caps _ (mixed_mem (Team.y_mem x j) x.S.sel_mem)

lemma frame_port (j : Option x.J) {i : Slot p k q} (hi : i.1 ∈ (v.frame j).A) :
    ((v.frame j).port i).role = i.1 ∧ ((v.frame j).port i).Good p k G.π ∧
    (((v.frame j).port i).kind = .fresh → i.1 ∉ (v.frame j).C) ∧
    ((v.frame j).port i).allowance ≤ priceBound p (v.anchor j).age ((v.frame j).port i).age := by
  have ho := (v.anchor j).ports i (v.eligible j hi)
  have ha := ((v.anchor j).costs i (v.eligible j hi)).1
  cases j with
  | none => exact ⟨ho.1,ho.2.1,ho.2.2,ha⟩
  | some j =>
    rw [frame]
    by_cases he : i = (v.recv j).i
    · subst i
      rw [Frame.port_modify]
      exact ⟨(v.same_role j).symm,v.crossing_base j,
        fun h => ((x.send j).not_fresh h).elim,v.crossing_limit j⟩
    · rw [Frame.port_modify_of_ne _ _ _ he]
      exact ⟨ho.1,ho.2.1,ho.2.2,ha⟩

lemma installs (j : Option x.J) (y : Live G) (ha : y.age = (v.anchor j).age+1)
    (hn : y.f.need ⊆ (v.frame j).need) : v.outcome := by
  cases j with
  | none => exact Or.inr (Or.inl ⟨y,ha,hn⟩)
  | some j =>
    exact Or.inr (Or.inr (Or.inr ⟨j,y,ha,hn.trans
      (Frame.modify_need _ (v.recv j).i (x.send j).face)⟩))

end Team

end R3.Site

end

/-! Numerical margins in the test of a proposed split. The integrated
row test allows a loss of one sixth of the response threshold per row. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Marker
open Params Promotion

variable {p k : ℕ}

theorem cost_eq (p : ℕ) : Pressure.leafCost p = pzero p := by
  rw [Pressure.leafCost,pzero,one_div]

theorem tol_eq (p : ℕ) : Pressure.leafTol p = testLoss p := by
  rw [Pressure.leafTol,testLoss,inv_pow,one_div]

theorem loss_pos (p : ℕ) : 0 < testLoss p := by
  have h : 0 < (t p:ℝ) := sc_pos p 3
  unfold testLoss
  positivity

theorem screen_bound (p : ℕ) :
    ((t p : ℝ)+1)*(3*testLoss p) ≤ 1/2 := by
  have ht : 1 ≤ (t p:ℝ) := sc_one p 3
  have h₀ : 0 < (t p:ℝ) := by linarith
  unfold testLoss
  rw [inv_pow]
  have hh := le_self_pow₀ (show 1 ≤ 1000*(t p:ℝ) by linarith) (by decide : 6 ≠ 0)
  field_simp
  linarith

private theorem tol_lower (hp : 10000 ≤ p) :
    ((t p:ℝ)^17)⁻¹ ≤ testLoss p * (pzero p/6) / 100 := by
  have ht := large_t hp
  have h₀ : 0 < (t p:ℝ) := by linarith
  have h : ((t p:ℝ)^12)⁻¹ ≤ testLoss p := by
    rw [testLoss, inv_pow, inv_le_inv₀ (by positivity) (by positivity)]
    calc
      _ ≤ ((t p:ℝ)*t p)^6 := by gcongr;linarith
      _ = _ := by ring
  apply le_trans _ (show ((t p:ℝ)^12)⁻¹ * (((t p:ℝ)^4)⁻¹/6) / 100 ≤
    testLoss p * (pzero p/6) / 100 by
      exact div_le_div_of_nonneg_right (mul_le_mul h
        (div_le_div_of_nonneg_right (pzero_large hp) (by norm_num))
        (by positivity) (loss_pos p).le) (by norm_num))
  field_simp
  linarith

private theorem refresh_le {p : ℕ} : refresh p ≤ (sc p 740)⁻¹ := by
  have he : eta p ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sc_pos p 740).le)
  refine (pow_le_of_le_one (Real.exp_pos _).le he (by decide : 3 ≠ 0)).trans ?_
  change Real.exp (-(sc p 740)) ≤ _
  rw [Real.exp_neg]
  exact (inv_le_inv₀ (Real.exp_pos _) (sc_pos _ _)).mpr
    (by linarith [Real.add_one_le_exp (sc p 740)])

theorem total_margin (hp : 10000 ≤ p) :
    4*refresh p + Transfer.Meeting.loss p / omegaPrice p + 4*refresh p ≤
      testLoss p * (pzero p/6) / 100 := by
  have h1 : 1 ≤ p := by omega
  have hX := base_large (by omega : 1000 ≤ p) (show 1 ≤ 120 by decide)
  have hpos := sc_pos p 120
  have ht : (t p:ℝ) ≤ sc p 120 := sc_mono h1 (by decide : 3 ≤ 120)
  have h140 := sc_pos p 140
  have h740 := sc_pos p 740
  have hd : 4 * sc p 120 ^ 19 ≤ sc p 140 := by
    calc
      _ ≤ sc p 120 * sc p 120^19 := by gcongr; linarith
      _ = sc p 120^20 := by ring
      _ ≤ _ := sc_pow_le h1 (by decide) (by omega)
  have he : 16 * sc p 120 ^ 17 ≤ sc p 740 := by
    calc
      _ ≤ sc p 120 * sc p 120^17 := by gcongr; linarith
      _ = sc p 120^18 := by ring
      _ ≤ _ := sc_pow_le h1 (by decide) (by omega)
  have hδ : Transfer.Meeting.loss p / omegaPrice p ≤ (sc p 120 ^ 17)⁻¹ / 2 := by
    have h2 : 2 * (1+(t p:ℝ)) * sc p 120 ^ 18 ≤ sc p 140 := by
      calc
        _ ≤ 2 * (2 * sc p 120) * sc p 120 ^ 18 := by gcongr; linarith
        _ = 4 * sc p 120 ^ 19 := by ring
        _ ≤ _ := hd
    rw [Transfer.Meeting.loss, decrease, omegaPrice]
    field_simp
    linarith only [h2]
  have hs : refresh p ≤ (sc p 120 ^ 17)⁻¹ / 16 := by
    refine refresh_le.trans ?_
    field_simp
    linarith only [he]
  apply le_trans _ (tol_lower hp)
  apply le_trans _ ((inv_le_inv₀ (by positivity) (pow_pos (sc_pos p 3) 17)).mpr
    (pow_le_pow_left₀ (sc_pos p 3).le ht 17))
  linarith only [hδ,hs]

theorem cap_margin (hp : 10000 ≤ p) (hk : k ≤ p) :
    2*Real.exp (cap p)*Real.exp (-sharp p) ≤
      pzero p * Real.exp (-(dCost p k) - ((2^k:ℕ):ℝ)^2 * cap p) := by
  have h1 : 1 ≤ p := by omega
  have ht := large_t hp
  have ht0 : 0 < (t p:ℝ) := by linarith
  have hc : 0 < cap p := sc_pos _ _
  have hc1 : 1 ≤ cap p := sc_one _ _
  have ht' : (t p:ℝ) ≤ cap p := sc_mono h1 (by decide : 3 ≤ 400)
  have hd : dCost p k ≤ cap p := (d_upper h1 hk).trans (sc_mono h1 (by decide : 6 ≤ 400))
  have ha : ((2^k:ℕ):ℝ) ≤ cap p := by
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk).trans
      ((n_eq p).trans_le (sc_mono h1 (by decide : 1 ≤ 400)))
  have he : 2 * (t p:ℝ)^4 + cap p + dCost p k + ((2^k:ℕ):ℝ)^2 * cap p ≤ sharp p := by
    have hx : 5 ≤ cap p := by linarith
    have ha' : ((2^k:ℕ):ℝ)^2 * cap p ≤ cap p^3 := by
      rw [show 3 = 2+1 by decide,pow_succ (cap p) 2]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha 2) hc.le
    have hj := pow_le_pow_right₀ hc1 (by decide : 3 ≤ 4)
    have hk' := le_self_pow₀ hc1 (by decide : 4 ≠ 0)
    calc
      _ ≤ 5*cap p ^ 4 := by linarith only [pow_le_pow_left₀ ht0.le ht' 4,hd,ha',hj,hk']
      _ ≤ cap p * cap p^4 := by gcongr
      _ = cap p^5 := by ring
      _ ≤ _ := sc_pow_le h1 (by decide : 400 < 710) (by omega)
  apply le_trans _ (mul_le_mul_of_nonneg_right (pzero_large hp) (Real.exp_pos _).le)
  rw [inv_mul_eq_div,le_div_iff₀ (by positivity)]
  calc
    _ = 2 * (t p:ℝ)^4 * (Real.exp (cap p) * Real.exp (-sharp p)) := by ring
    _ ≤ Real.exp (2*(t p:ℝ)^4) * (Real.exp (cap p) * Real.exp (-sharp p)) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (2*(t p:ℝ)^4)]) (by positivity)
    _ ≤ _ := by rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [he])

end R3.Marker

end
