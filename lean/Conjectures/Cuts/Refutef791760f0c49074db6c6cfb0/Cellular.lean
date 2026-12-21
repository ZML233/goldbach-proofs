import Conjectures.Cuts.Refutef791760f0c49074db6c6cfb0.Separation
import Conjectures.Cuts.Refutef791760f0c49074db6c6cfb0.Thinning

/- SPDX-License-Identifier: Apache-2.0

A single control in an open set gives an entire pair of preparation
channels at the next level, with the first coordinate fixed. After
thinning, build a track assembling countably many compatible meetings.
This forces two of the opens to intersect at the following level.
-/

open Set Filter Function
open scoped Classical
noncomputable section
namespace CellBound

abbrev Location := ℕ × Zone × ℕ × Code

def Ready (U : Set Tower) (l : Location) (v : VectorC) : Prop :=
  ∀ b w, original w = render l.2.2.2 v →
    Full (slice U (l.1+1)) (prep l.2.1 l.2.2.1 l.2.2.2 b) w

theorem ready_exists {U : Set Tower} (hu : IsOpen U) (hne : U.Nonempty) :
    ∃ l v, Sparse l.2.2.2 v ∧ Ready U l v := by
  obtain ⟨⟨n,c,a⟩,ha⟩ := hne
  have ht := open_iff.mp hu n (c,a) ha
  obtain ⟨j,hj⟩ := (a.val.steps.tendsto_atTop.eventually ht).exists
  obtain ⟨d,v,hv,hp⟩ := dense (a.val.piece_steady _) (a.val.own j)
  let p := a.val.rank j
  refine ⟨(n,c,p,d),v,hv,?_⟩
  intro b w hw z hz
  apply hj
  refine ⟨render d v,hp,wire_prep_iff.mpr ⟨rfl,rfl,?_⟩⟩
  exact hw.symm.trans (congrArg original hz.symm)

theorem Ready.left {U : Set Tower} {n c p : ℕ} {d : Code} {v : VectorC}
    (h : Ready U (n,c,p,d) v) (hu : IsOpen U) (f : Track) (g : ℕ → ℕ) :
    ∀ᶠ r in atTop, Covered (slice U (n+2)) (prep c p d true) r (leftParam d v f g) :=
  (open_iff.mp hu (n+1)).tail (h true _ (original_pack _ _ _ _))

theorem Ready.right {U : Set Tower} {n c p : ℕ} {d : Code} {v : VectorC}
    (h : Ready U (n,c,p,d) v) (hu : IsOpen U) (r : ℕ) (f : Track) :
    ∀ᶠ s in atTop, Covered (slice U (n+2)) (prep c p d false) s (rightParam d v f r) :=
  (open_iff.mp hu (n+1)).tail (h false _ (original_pack _ _ _ _))

theorem overlap {U V : Set Tower} {n c p : ℕ} {d : Code} {x y : VectorC}
    {f h : Track} {g : ℕ → ℕ} {r s : ℕ}
    (hl : Covered (slice U (n+2)) (prep c p d true) r (leftParam d x f g))
    (hr : Covered (slice V (n+2)) (prep c p d false) s (rightParam d y h r))
    (hy : sample f r = y) (hx : sample h (s+1) = x)
    (e : sample f (r+1) = sample h s) (l : s ≤ g r) : (U ∩ V).Nonempty := by
  obtain ⟨w,hw,hw'⟩ := Meeting.realize d e l
  rw [hx] at hw
  rw [hy] at hw'
  let b : Site := (joint c p d r s,point w)
  refine ⟨⟨n+2,b⟩,hl b ?_,hr b ?_⟩
  · change Wire _ _ _ _ (point w).val.base
    rw [point_base, ← hw]
    exact wire_left _ _ _ _ _ _
  · change Wire _ _ _ _ (point w).val.base
    rw [point_base, ← hw']
    exact wire_right _ _ _ _ _ _

variable {I : Type} [LinearOrder I]

theorem common_jump (ht : Tall I) (i : I) (v : I → VectorC) (hv : Monotone v)
    (P : I → Track → (ℕ → ℕ) → ℕ → Prop) (Q : I → ℕ → Track → ℕ → Prop)
    (hp : ∀ j f g, ∀ᶠ r in atTop, P j f g r) (hq : ∀ j r h, ∀ᶠ s in atTop, Q j r h s) :
    ∃ x y, y < x ∧ ∃ f g r h s, P x f g r ∧ Q y r h s ∧
      sample f r = v y ∧ sample h (s+1) = v x ∧ sample f (r+1) = sample h s ∧ s ≤ g r := by
  choose next hnext hstep using fun k j => one_jump ht v hv j (Q j k) (hq j k)
  let u : ℕ → I := Nat.rec (motive := fun _ => I) i next
  have hu : StrictMono u := strictMono_nat_of_lt_succ fun k => hnext k (u k)
  obtain ⟨x,hx⟩ := ht u
  choose h s hq' hnow hafter using fun k => hstep k (u k) x (hx (k+1))
  let f := tracing v hv u hu
  obtain ⟨r,hr⟩ := (hp x f s).exists
  exact ⟨x,u r,hx r,f,s,r,h r,s r,hr,hq' r,rfl,hafter r,(hnow r).symm,le_rfl⟩

theorem two_meet (ht : Tall I) (i : I) (v : I → VectorC) (hv : Monotone v)
    (U : I → Set Tower) (hu : ∀ j, IsOpen (U j)) (l : Location)
    (hr : ∀ j, Ready (U j) l (v j)) :
    ∃ x y, y < x ∧ (U x ∩ U y).Nonempty := by
  obtain ⟨n,c,p,d⟩ := l
  let P := fun j f g r =>
    Covered (slice (U j) (n+2)) (prep c p d true) r (leftParam d (v j) f g)
  let Q := fun j r h s =>
    Covered (slice (U j) (n+2)) (prep c p d false) s (rightParam d (v j) h r)
  obtain ⟨x,y,e,f,g,r,h,s,h1,h2,h3,h4,h5,h6⟩ := common_jump ht i v hv P Q
    (fun j => (hr j).left (hu j)) (fun j => (hr j).right (hu j))
  exact ⟨x,y,e,overlap h1 h2 h3 h4 h5 h6⟩

theorem wide_meet {S : Set I} (hw : Wide S) (U : I → Set Tower)
    (hu : ∀ i, IsOpen (U i) ∧ (U i).Nonempty) :
    ∃ x y, y ≠ x ∧ (U x ∩ U y).Nonempty := by
  choose loc v hv hr using fun i => ready_exists (hu i).1 (hu i).2
  obtain ⟨l,T,_,ht,he⟩ := hw.constant loc
  have hsp : ∀ i ∈ T, Sparse l.2.2.2 (v i) := by
    intro i hi
    rw [← he i hi]
    exact hv i
  obtain ⟨A,ha,hw',hm⟩ := ht.sparse hsp
  obtain ⟨i,hi⟩ := hw'.nonempty
  have hready : ∀ a : ↥A, Ready (U a.val) l (v a.val) := by
    intro a
    rw [← he _ (ha a.property)]
    exact hr _
  obtain ⟨x,y,e,h⟩ := two_meet (I := ↥A) hw'.upper ⟨i,hi⟩ (fun a => v a.val)
    (fun a b hab => hm a.property b.property hab)
    (fun a => U a.val) (fun a => (hu a.val).1) l hready
  exact ⟨x.val,y.val,fun he => e.ne (Subtype.ext he),h⟩

theorem cellular (F : Set (Set Tower)) (hd : F.PairwiseDisjoint id)
    (hu : ∀ U ∈ F, IsOpen U ∧ U.Nonempty) : F.Countable := by
  by_contra e
  let : LinearOrder ↥F := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨S,hs⟩ := wide_exists (I := ↥F) (mt countable_coe_iff.mp e)
    WellOrderingRel.isWellOrder.wf
  obtain ⟨x,y,hxy,z,hx,hy⟩ := wide_meet hs (fun a => a.val) (fun a => hu _ a.property)
  have hne : x.val ≠ y.val := fun he => hxy (Subtype.ext he.symm)
  exact disjoint_left.mp (hd x.property y.property hne) hx hy

end CellBound
