import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part45

/- GleamLayer -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Fork
open Jet Coin Probe Beacon Layers

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y z : Plan} {i : ℕ} {s t v : Site}

def total (F : Site → Block → R) (x : Plan) :=
  F x.A (x.p ::ₘ 0) + F x.B (x.q ::ₘ 0) + F x.C (x.p ::ₘ x.q ::ₘ x.r ::ₘ 0) +
    F x.D (x.r ::ₘ x.s ::ₘ 0) + F x.E (x.s ::ₘ 0)

structure Signal (x z : Plan) : Prop where
  j : Joint x z
  w : Weights x z
  arms : x.arms=z.arms
  read : ∀ {K : Type} [Field K] {u c : K}, OpenAt u c → total (intens u c) x=total (intens u c) z

lemma Signal.swap (h : Signal x z) : Signal x.swap z.swap := by
  refine ⟨h.j.swap,h.w.swap,?_,?_⟩
  · have e := h.arms
    simp only [Plan.arms,Plan.swap] at e ⊢
    rw [add_comm x.B.L,add_comm z.B.L]
    exact e
  intro K k u c g
  simp only [total,Plan.swap]
  rw [add_comm (intens _ _ x.B _),add_comm (intens _ _ z.B _),
    Multiset.cons_swap x.q x.p,Multiset.cons_swap z.q z.p]
  exact h.read g

structure Mark (i : ℕ) (s t v : Site) : Prop where
  moved : s≠v → s.w=i ∧ v=t
  still : s=v → s≠t → i< s.w
  defer : s≠t → i≤ s.w
  same : s=t → s=v

structure Layer (G H : SimpleGraph (Fin n)) (x y z : Plan) (i : ℕ) : Prop where
  h : Panel G H .fork x y
  s : Signal x z
  a : Mark i x.A y.A z.A
  b : Mark i x.B y.B z.B
  c : Mark i x.C y.C z.C
  d : Mark i x.D y.D z.D
  e : Mark i x.E y.E z.E
  moves : x.A≠z.A ∨ x.B≠z.B ∨ x.C≠z.C ∨ x.D≠z.D ∨ x.E≠z.E

lemma Layer.swap (q : Layer G H x y z i) : Layer G H x.swap y.swap z.swap i :=
  ⟨q.h.swap,q.s.swap,q.b,q.a,q.c,q.d,q.e,by
    simp only [Plan.swap]
    exact or_left_comm.mp q.moves⟩

namespace Layer

def slide (i : ℕ) (s t : Site) : Site := if s.w=i then t else s

lemma note (q : s≠t → i≤ s.w) : Mark i s t (slide i s t) := by
  unfold slide
  by_cases e : s.w=i
  · simp only [ite_eq_left e]
    exact ⟨fun _ => ⟨e,rfl⟩,fun v z => False.elim (z v),q,id⟩
  simp only [ite_eq_right e]
  exact ⟨fun v => False.elim (v rfl),fun _ z => lt_of_le_of_ne (q z) (Ne.symm e),q,fun _ => rfl⟩

lemma weight (i : ℕ) (e : s.w=t.w) : s.w=(slide i s t).w := by
  unfold slide
  split_ifs <;> simp [e]

def change (i : ℕ) (x y : Plan) : Plan :=
  ⟨slide i x.A y.A,slide i x.B y.B,slide i x.C y.C,slide i x.D y.D,slide i x.E y.E,
   x.p,x.q,x.r,x.s,x.hp,x.hq,x.hr,x.hs⟩

def screen (i : ℕ) (x : Plan) : Mask :=
  ⟨decide (i≤x.A.w),decide (i≤x.B.w),decide (i≤x.C.w),decide (i≤x.D.w),decide (i≤x.E.w)⟩

lemma allowance (i : ℕ) (x : Plan) : Allowed (screen i x) x i :=
  ⟨of_decide_eq_true,of_decide_eq_true,of_decide_eq_true,of_decide_eq_true,of_decide_eq_true⟩

lemma watchSlot (w : ℕ) (v : R) : Coin.listen i (decide (i≤w)) w v=assign i w v := by
  simp only [Coin.listen,decide_eq_true_eq,assign]
  split_ifs <;> first | rfl | omega

lemma pencil {M : Type} [AddCommMonoid M] (i : ℕ) (s t : Site) (f : Site → M) :
    f s + assign i s.w (f t)=f (slide i s t)+assign i s.w (f s) := by
  unfold slide assign
  split_ifs <;> first | rfl | exact add_comm _ _

lemma merge {M : Type} [AddCancelCommMonoid M]
    {a b c d e u v k j l A B C D E U V K J L : M}
    (p : a+U=u+A) (q : b+V=v+B) (r : c+K=k+C) (s : d+J=j+D) (t : e+L=l+E)
    (f : A+B+C+D+E=U+V+K+J+L) : a+b+c+d+e=u+v+k+j+l := by
  apply add_right_cancel (show a+b+c+d+e+(U+V+K+J+L)=u+v+k+j+l+(U+V+K+J+L) from ?_)
  calc
    _ = a+U+(b+V)+(c+K)+(d+J)+(e+L) := by ac_rfl
    _ = u+A+(v+B)+(k+C)+(j+D)+(l+E) := by rw [p,q,r,s,t]
    _ = u+v+k+j+l+(A+B+C+D+E) := by ac_rfl
    _ = _ := by rw [f]

lemma signal (h : Panel G H .fork x y) (q : Known x y (screen i x)) : Signal x (change i x y) := by
  refine ⟨⟨rfl,rfl,rfl,rfl⟩,
    ⟨weight i h.w.a,weight i h.w.b,weight i h.w.c,weight i h.w.d,weight i h.w.e⟩,?_,?_⟩
  · have z := h.bags i
    simp only [byWeight,← h.w.a,← h.w.b,← h.w.c,← h.w.d,← h.w.e] at z
    exact merge (pencil i x.A y.A Site.L) (pencil i x.B y.B Site.L)
      (pencil i x.C y.C Site.L) (pencil i x.D y.D Site.L) (pencil i x.E y.E Site.L) z
  intro K k u c g
  have a := h.read g q (allowance i x)
  simp only [response,mass,watch,screen,Coin.weights,shades,seats,
    ← h.w.a,← h.w.b,← h.w.c,← h.w.d,← h.w.e,
    ← h.j.p,← h.j.q,← h.j.r,← h.j.s,watchSlot] at a
  exact merge (pencil i x.A y.A (fun s => intens u c s (x.p ::ₘ 0)))
    (pencil i x.B y.B (fun s => intens u c s (x.q ::ₘ 0)))
    (pencil i x.C y.C (fun s => intens u c s (x.p ::ₘ x.q ::ₘ x.r ::ₘ 0)))
    (pencil i x.D y.D (fun s => intens u c s (x.r ::ₘ x.s ::ₘ 0)))
    (pencil i x.E y.E (fun s => intens u c s (x.s ::ₘ 0))) a

def need (x y : Plan) (i : ℕ) : Prop :=
  (x.A≠y.A ∧ x.A.w=i) ∨ (x.B≠y.B ∧ x.B.w=i) ∨ (x.C≠y.C ∧ x.C.w=i) ∨
  (x.D≠y.D ∧ x.D.w=i) ∨ (x.E≠y.E ∧ x.E.w=i)

lemma dawn (h : Panel G H .fork x y) (a : need x y i) (m : ∀ j, need x y j → i≤j) :
    Layer G H x y (change i x y) i := by
  have A : x.A≠y.A → i≤x.A.w := fun f => m _ (Or.inl ⟨f,rfl⟩)
  have B : x.B≠y.B → i≤x.B.w := fun f => m _ (Or.inr (Or.inl ⟨f,rfl⟩))
  have C : x.C≠y.C → i≤x.C.w := fun f => m _ (Or.inr (Or.inr (Or.inl ⟨f,rfl⟩)))
  have D : x.D≠y.D → i≤x.D.w := fun f => m _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨f,rfl⟩))))
  have E : x.E≠y.E → i≤x.E.w := fun f => m _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨f,rfl⟩))))
  have eq {s t : Site} (e : s≠t → i≤ s.w) (z : decide (i≤ s.w)=false) : s=t := by
    by_contra f
    exact of_decide_eq_false z (e f)
  refine ⟨h,signal h ⟨eq A,eq B,eq C,eq D,eq E⟩,note A,note B,note C,note D,note E,?_⟩
  rcases a with ⟨e,r⟩|⟨e,r⟩|⟨e,r⟩|⟨e,r⟩|⟨e,r⟩ <;> simp [change,slide,r,e]

lemma first (h : Panel G H .fork x y) :
    Nonempty (G ≃g H) ∨ ∃ z i, Layer G H x y z i := by
  classical
  by_cases e : ∃ i, need x y i
  · exact Or.inr ⟨_,_,dawn h (Nat.find_spec e) (fun _ => Nat.find_min' e)⟩
  apply Or.inl
  have f (j : ℕ) : ¬need x y j := fun a => e ⟨j,a⟩
  apply h.equal
  · by_contra a; exact f _ (Or.inl ⟨a,rfl⟩)
  · by_contra a; exact f _ (Or.inr (Or.inl ⟨a,rfl⟩))
  · by_contra a; exact f _ (Or.inr (Or.inr (Or.inl ⟨a,rfl⟩)))
  · by_contra a; exact f _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨a,rfl⟩))))
  · by_contra a; exact f _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨a,rfl⟩))))

end Layer

end Fork

end LeafSplit.Atlas.Gleam
end

/- GleamSignal -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Fork
open Jet Coin Probe Beacon Layers

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y z : Plan} {i k : ℕ}

def upfront (x : Plan) :=
  head x.A (x.p ::ₘ 0) + head x.B (x.q ::ₘ 0) + head x.E (x.s ::ₘ 0)

lemma frontTip (x : Plan) : Tip (total (current 0) x) 1 (upfront x) :=
  ((((leaf_tip x.A x.hp).plus (leaf_tip x.B x.hq)).plus_right
    (three_tip x.C x.hp x.hq x.hr) (by decide)).plus_right
      (pair_tip x.D x.hr x.hs) (by decide)).plus (leaf_tip x.E x.hs)

lemma Signal.front (h : Signal x z) : upfront x = upfront z := by
  have v := frontTip x
  have e : total (current 0) x=total (current 0) z := h.read (valid 0)
  rw [e] at v
  exact v.unique (frontTip z)

lemma Signal.inner (h : Signal x z) (a : x.A=z.A) (b : x.B=z.B) (e : x.E=z.E) :
    x.C=z.C ∧ x.D=z.D := by
  have v := h.read (valid 0)
  simp only [total,← h.j.p,← h.j.q,← h.j.r,← h.j.s,a,b,e,add_left_inj] at v
  simp only [add_assoc,add_right_inj] at v
  have p (s t : Site) := (three_tip s x.hp x.hq x.hr).plus_left
    (pair_tip t x.hr x.hs) (by decide)
  have u := p x.C x.D
  unfold current at u
  rw [v] at u
  have d := Site.eq h.w.d (head_eq (pair_good x.hr x.hs) (u.unique (p z.C z.D)))
  have w := h.arms
  simp only [Plan.arms,a,b,d,e,add_left_inj,add_right_inj] at w
  exact ⟨Site.eq h.w.c w,d⟩

lemma Layer.one (q : Layer G H x y z i) (a : x.A=z.A) (b : x.B=z.B) : False := by
  have p := q.s.front
  rw [upfront,upfront,← q.s.j.p,← q.s.j.q,← q.s.j.s,a,b] at p
  have e := Site.eq q.s.w.e (head_eq (singleton x.hs) (add_left_cancel p))
  obtain ⟨c,d⟩ := q.s.inner a b e
  have w := q.moves
  simp [a,b,c,d,e] at w

lemma Layer.two (q : Layer G H x y z i) (a : x.A=z.A) (e : x.E=z.E) : False := by
  have p := q.s.front
  rw [upfront,upfront,← q.s.j.p,← q.s.j.q,← q.s.j.s,a,e] at p
  have b := Site.eq q.s.w.b (head_eq (singleton x.hq) (add_left_cancel (add_right_cancel p)))
  exact q.one a b

lemma settled (h : Panel G H .fork x y) (a : x.A=y.A) (b : x.B=y.B) :
    Nonempty (G ≃g H) := by
  rcases Layer.first h with v|⟨z,i,q⟩
  · exact v
  exact (q.one (q.a.same a) (q.b.same b)).elim

def peak (i k : ℕ) (s t : Site) (I : Block) :=
  if I.count i=k then res i s I-res i t I else 0

variable {s t : Site} {I : Block}

lemma peak_low (s t : Site) (a : I.count i<k) : peak i k s t I=0 := by
  rw [peak,ite_eq_right a.ne]

lemma peak_off (i k : ℕ) (I : Block) (e : s=t) : peak i k s t I=0 := by
  simp [peak,e]

lemma peak_eq (g : 0< i) (m : TwigTree.good I) (p : I.count i=k)
    (w : s.w=t.w) (e : peak i k s t I=0) : s=t := by
  rw [peak,ite_eq_left p,sub_eq_zero] at e
  exact Site.eq w (res_eq m g e)

lemma peak_tip (g : 0< i) (m : TwigTree.good I) (p : s≠t → I.count i≤k) :
    Tip (current (U^i) s I-current (U^i) t I) (-(k:ℤ)) (peak i k s t I) := by
  by_cases d : s=t
  · rw [peak_off _ _ _ d,d,sub_self]
    exact Tip.empty _
  have e := (tipPole s m g).minus (tipPole t m g)
  rcases (p d).eq_or_lt with f|f
  · rw [peak,ite_eq_left f,← f]
    exact e
  rw [peak_low s t f]
  exact e.down (by omega)

lemma Signal.pole (h : Signal x z) (g : 0< i)
    (a : x.A≠z.A → Multiset.count i (x.p ::ₘ 0) ≤ k)
    (b : x.B≠z.B → Multiset.count i (x.q ::ₘ 0) ≤ k)
    (c : x.C≠z.C → Multiset.count i (x.p ::ₘ x.q ::ₘ x.r ::ₘ 0) ≤ k)
    (d : x.D≠z.D → Multiset.count i (x.r ::ₘ x.s ::ₘ 0) ≤ k)
    (e : x.E≠z.E → Multiset.count i (x.s ::ₘ 0) ≤ k) :
    peak i k x.A z.A (x.p ::ₘ 0) + peak i k x.B z.B (x.q ::ₘ 0) +
    peak i k x.C z.C (x.p ::ₘ x.q ::ₘ x.r ::ₘ 0) +
    peak i k x.D z.D (x.r ::ₘ x.s ::ₘ 0) + peak i k x.E z.E (x.s ::ₘ 0) = 0 := by
  have v := ((((peak_tip g (singleton x.hp) a).plus (peak_tip g (singleton x.hq) b)).plus
    (peak_tip g (three_good x.hp x.hq x.hr) c)).plus
      (peak_tip g (pair_good x.hr x.hs) d)).plus (peak_tip g (singleton x.hs) e)
  have w : total (current (U^i)) x=total (current (U^i)) z := h.read (valid _)
  rw [total,total,← h.j.p,← h.j.q,← h.j.r,← h.j.s] at w
  simp only [← add_sub_add_comm] at v
  rw [w,sub_self] at v
  exact v.unique (Tip.empty _)

end Fork

end LeafSplit.Atlas.Gleam
end

/- GleamIntact -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Fork
open Probe
open Multiset (count)

variable {x z : Plan} {i k : ℕ}

lemma lowOff {s t : Site} {I : Block} (v : s≠t → I.count i<k) : peak i k s t I=0 := by
  by_cases g : s=t
  · exact peak_off _ _ _ g
  exact peak_low s t (v g)

namespace Signal
variable (h : Signal x z)
include h

lemma intactA (g : 0< i) (f : count i (x.p ::ₘ 0)=k)
    (b : x.B≠z.B → count i (x.q ::ₘ 0)<k)
    (c : x.C≠z.C → count i (x.p ::ₘ x.q ::ₘ x.r ::ₘ 0)<k)
    (d : x.D≠z.D → count i (x.r ::ₘ x.s ::ₘ 0)<k)
    (e : x.E≠z.E → count i (x.s ::ₘ 0)<k) :
    x.A=z.A := by
  have j := h.pole (k:=k) g
    (fun _ => f.le) (fun m => (b m).le) (fun m => (c m).le) (fun m => (d m).le) (fun m => (e m).le)
  rw [lowOff b,lowOff c,lowOff d,lowOff e] at j
  simp only [zero_add,add_zero] at j
  exact peak_eq g (singleton x.hp) f h.w.a j

lemma intactB (g : 0< i) (f : count i (x.q ::ₘ 0)=k)
    (a : x.A≠z.A → count i (x.p ::ₘ 0)<k)
    (c : x.C≠z.C → count i (x.p ::ₘ x.q ::ₘ x.r ::ₘ 0)<k)
    (d : x.D≠z.D → count i (x.r ::ₘ x.s ::ₘ 0)<k)
    (e : x.E≠z.E → count i (x.s ::ₘ 0)<k) :
    x.B=z.B := by
  have j := h.pole (k:=k) g
    (fun m => (a m).le) (fun _ => f.le) (fun m => (c m).le) (fun m => (d m).le) (fun m => (e m).le)
  rw [lowOff a,lowOff c,lowOff d,lowOff e] at j
  simp only [zero_add,add_zero] at j
  exact peak_eq g (singleton x.hq) f h.w.b j

lemma intactC (g : 0< i) (f : count i (x.p ::ₘ x.q ::ₘ x.r ::ₘ 0)=k)
    (a : x.A≠z.A → count i (x.p ::ₘ 0)<k)
    (b : x.B≠z.B → count i (x.q ::ₘ 0)<k)
    (d : x.D≠z.D → count i (x.r ::ₘ x.s ::ₘ 0)<k)
    (e : x.E≠z.E → count i (x.s ::ₘ 0)<k) :
    x.C=z.C := by
  have j := h.pole (k:=k) g
    (fun m => (a m).le) (fun m => (b m).le) (fun _ => f.le) (fun m => (d m).le) (fun m => (e m).le)
  rw [lowOff a,lowOff b,lowOff d,lowOff e] at j
  simp only [zero_add,add_zero] at j
  exact peak_eq g (three_good x.hp x.hq x.hr) f h.w.c j

lemma intactD (g : 0< i) (f : count i (x.r ::ₘ x.s ::ₘ 0)=k)
    (a : x.A≠z.A → count i (x.p ::ₘ 0)<k)
    (b : x.B≠z.B → count i (x.q ::ₘ 0)<k)
    (c : x.C≠z.C → count i (x.p ::ₘ x.q ::ₘ x.r ::ₘ 0)<k)
    (e : x.E≠z.E → count i (x.s ::ₘ 0)<k) :
    x.D=z.D := by
  have j := h.pole (k:=k) g
    (fun m => (a m).le) (fun m => (b m).le) (fun m => (c m).le) (fun _ => f.le) (fun m => (e m).le)
  rw [lowOff a,lowOff b,lowOff c,lowOff e] at j
  simp only [zero_add,add_zero] at j
  exact peak_eq g (pair_good x.hr x.hs) f h.w.d j

lemma intactE (g : 0< i) (f : count i (x.s ::ₘ 0)=k)
    (a : x.A≠z.A → count i (x.p ::ₘ 0)<k)
    (b : x.B≠z.B → count i (x.q ::ₘ 0)<k)
    (c : x.C≠z.C → count i (x.p ::ₘ x.q ::ₘ x.r ::ₘ 0)<k)
    (d : x.D≠z.D → count i (x.r ::ₘ x.s ::ₘ 0)<k) :
    x.E=z.E := by
  have j := h.pole (k:=k) g
    (fun m => (a m).le) (fun m => (b m).le) (fun m => (c m).le) (fun m => (d m).le) (fun _ => f.le)
  rw [lowOff a,lowOff b,lowOff c,lowOff d] at j
  simp only [zero_add,add_zero] at j
  exact peak_eq g (singleton x.hs) f h.w.e j

lemma twins (pq : x.p=x.q) : x.C=z.C := by
  apply h.intactC x.hp rfl
  all_goals
    intro _
    simp only [pq,Multiset.count_cons,Multiset.count_zero]
    split_ifs <;> omega

lemma aligned (ps : x.p=x.s) (b : x.B=z.B) : x.C=z.C := by
  refine h.intactC x.hq rfl ?_ (fun e => False.elim (e b)) ?_ ?_
  all_goals
    intro _
    simp only [ps,Multiset.count_cons,Multiset.count_zero]
    split_ifs <;> omega

lemma short_r (c : x.C≠z.C) (ps : x.p≠x.s ∨ x.D=z.D) : x.p≠x.r := by
  intro pr
  apply c
  apply h.intactC x.hp rfl
  all_goals
    intro xx
    simp only [pr,Multiset.count_cons,Multiset.count_zero]
    split_ifs <;> grind

lemma distal (c : x.C≠z.C) (d : x.D=z.D) :
    x.r=x.s ∧ x.A≠z.A ∧ x.B≠z.B ∧ x.E≠z.E := by
  have pq : x.p≠x.q := fun v => c (h.twins v)
  have pr := h.short_r c (Or.inr d)
  have qr : x.q≠x.r := h.swap.short_r c (Or.inr d)
  have z₁ : x.r=x.s ∧ x.E≠z.E := by
    by_contra v
    apply c
    refine h.intactC x.hr rfl ?_ ?_ (fun f => False.elim (f d)) ?_
    all_goals
      intro xx
      simp only [Multiset.count_cons,Multiset.count_zero]
      split_ifs <;> grind
  obtain ⟨rs,e⟩ := z₁
  refine ⟨rs,?_,?_,e⟩
  · intro a
    apply c
    refine h.intactC x.hp rfl (fun f => False.elim (f a)) ?_ (fun f => False.elim (f d)) ?_
    all_goals
      intro _
      simp only [Multiset.count_cons,Multiset.count_zero]
      split_ifs <;> omega
  intro b
  apply c
  refine h.intactC x.hq rfl ?_ (fun f => False.elim (f b)) (fun f => False.elim (f d)) ?_
  all_goals
    intro _
    simp only [Multiset.count_cons,Multiset.count_zero]
    split_ifs <;> omega

lemma elbow (c : x.C=z.C) (d : x.D≠z.D) :
    x.r≠x.s ∧ ((x.A≠z.A ∧ x.p=x.r) ∨ (x.B≠z.B ∧ x.q=x.r)) ∧
    ((x.A≠z.A ∧ x.p=x.s) ∨ (x.B≠z.B ∧ x.q=x.s) ∨ x.E≠z.E) := by
  have rs : x.r≠x.s := by
    intro p
    apply d
    refine h.intactD x.hr rfl ?_ ?_ (fun f => False.elim (f c)) ?_
    all_goals
      intro _
      simp only [p,Multiset.count_cons,Multiset.count_zero]
      split_ifs <;> omega
  refine ⟨rs,?_,?_⟩
  · by_contra z₁
    apply d
    refine h.intactD x.hr rfl ?_ ?_ (fun f => False.elim (f c)) ?_
    all_goals
      intro z₂
      simp only [Multiset.count_cons,Multiset.count_zero]
      split_ifs <;> grind
  by_contra z₁
  apply d
  refine h.intactD x.hs rfl ?_ ?_ (fun f => False.elim (f c)) ?_
  all_goals
    intro z₂
    simp only [Multiset.count_cons,Multiset.count_zero]
    split_ifs <;> grind

lemma matched (c : x.C=z.C) (pa : x.A≠z.A → x.p=i) (pb : x.B≠z.B → x.q=i)
    (pe : x.E≠z.E → x.s=i) : x.D=z.D := by
  by_contra d
  obtain ⟨rs,a,b⟩ := h.elbow c d
  grind

lemma apart (pq : x.p≠x.q) (ps : x.p≠x.s) (qs : x.q≠x.s) (a : x.A≠z.A) (b : x.B≠z.B) :
    x.C≠z.C ∧ x.p≠x.r ∧ x.q≠x.r ∧ (x.r=x.s → x.D=z.D) := by
  have c : x.C≠z.C := by
    intro v
    by_cases pr : x.p=x.r
    · apply b
      refine h.intactB x.hq rfl ?_ (fun f => False.elim (f v)) ?_ ?_
      all_goals
        intro _
        simp only [Multiset.count_cons,Multiset.count_zero]
        split_ifs <;> omega
    apply a
    refine h.intactA x.hp rfl ?_ (fun f => False.elim (f v)) ?_ ?_
    all_goals
      intro _
      simp only [Multiset.count_cons,Multiset.count_zero]
      split_ifs <;> omega
  have pr := h.short_r c (Or.inl ps)
  have qr : x.q≠x.r := h.swap.short_r c (Or.inl qs)
  refine ⟨c,pr,qr,?_⟩
  intro rs
  apply h.intactD x.hr rfl
  all_goals
    intro _
    simp only [rs,Multiset.count_cons,Multiset.count_zero]
    split_ifs <;> omega

end Signal
end Fork

end LeafSplit.Atlas.Gleam
end

/- GleamBalance -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Fork
open Jet Coin Probe Beacon Layers Patch Avenue

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y z : Plan} {i k : ℕ}
variable {s t v : Site}

def delta (s t : Site) := Dial.base s.L - Dial.base t.L
def price (i : ℕ) := (U^i)⁻¹

lemma delta_ne (m : s.w=t.w) (e : s≠t) : delta s t≠0 :=
  sub_ne_zero.mpr (fun g => e (Site.eq m (Dial.base_unique s.good t.good g)))

lemma price_ne (h : i≠k) : price i ≠ price k := fun e => pow_ne h (inv_injective e)

lemma invd (s : Site) : invD U s = Dial.base s.L * (1-U)^s.m := by
  rw [Dial.base,level_steps,Site.m,invD]
  have a := (pin_free (K:=ℚ)).one
  have b := steps_ne (pin_free (K:=ℚ)) s.good
  field_simp

lemma due (m : 0<k) (b : s≠t → s.m=i+1 ∧ t.m=i+1) :
    (ticket U s k - ticket U t k)*(1-U) =
      (price k-U⁻¹)*delta s t*(1-U)^(i+1) := by
  by_cases j : s=t
  · simp only [delta,j,sub_self,zero_mul,mul_zero]
  obtain ⟨r,l⟩ := b j
  rw [sub_mul,ticket_shift pin_free pin_ne _ m,ticket_shift pin_free pin_ne _ m,
    shifted,shifted,invd,invd,r,l,price,delta]
  ring

structure Balance (x z : Plan) : Prop where
  low : delta x.A z.A + delta x.B z.B + delta x.E z.E = 0
  high : price x.p*delta x.A z.A + price x.q*delta x.B z.B + price x.s*delta x.E z.E = 0

lemma Signal.frontline (v : Signal x z) :
    (price x.p-1)*delta x.A z.A + (price x.q-1)*delta x.B z.B +
      (price x.s-1)*delta x.E z.E = 0 := by
  have e := v.front
  simp only [upfront,← v.j.p,← v.j.q,← v.j.s,head,road,Multiset.map_cons,
    Multiset.map_zero,Multiset.prod_cons,Multiset.prod_zero,mul_one,prefixFactor] at e
  simp only [price,delta,Dial.base]
  linear_combination -e

lemma Mark.actual (a : Mark i s t v) (f : s≠v) : s.w=i ∧ v=t ∧ s≠t :=
  ⟨(a.moved f).1,(a.moved f).2,fun h => f (a.same h)⟩

lemma Layer.balance (q : Layer G H x y z i)
    (a : z.A=y.A) (b : z.B=y.B) (e : z.E=y.E) : Balance x z := by
  have v := q.h.t
  have u (s t l : Site) (f : Mark i s t l) (d : s.w=t.w)
      (r : s.m=s.w+1) (m : t.m=t.w+1) :
      s≠l → s.m=i+1 ∧ l.m=i+1 := by
    intro j
    obtain ⟨g,k⟩ := f.moved j
    rw [k,r,m,← d,g]
    exact ⟨rfl,rfl⟩
  have p := terminals pin_free (pin_ne (K:=ℚ)) v
  rw [ends,ends,← q.h.j.p,← q.h.j.q,← q.h.j.s,← a,← b,← e] at p
  have t : (ticket U x.A x.p-ticket U z.A x.p)*(1-U) +
      (ticket U x.B x.q-ticket U z.B x.q)*(1-U) +
      (ticket U x.E x.s-ticket U z.E x.s)*(1-U) = 0 := by linear_combination (1-U)*p
  rw [due x.hp (u _ _ _ q.a q.h.w.a v.row.fst v.col.fst),
    due x.hq (u _ _ _ q.b q.h.w.b v.row.mid.1 v.col.mid.1),
    due x.hs (u _ _ _ q.e q.h.w.e v.row.last v.col.last),
    ← add_mul,← add_mul] at t
  have z₀ := (mul_eq_zero.mp t).resolve_right (pow_ne_zero _ (pin_free (K:=ℚ)).one)
  have g := q.s.frontline
  have l : delta x.A z.A + delta x.B z.B + delta x.E z.E = 0 := by
    apply mul_left_cancel₀ (show 1-U⁻¹≠0 from (free_inv pin_free).one)
    linear_combination z₀-g
  exact ⟨l,by linear_combination g+l⟩

namespace Balance
variable (j : Balance x z) (sig : Signal x z)
include j sig

lemma both_short (a : x.A≠z.A) (e : x.E=z.E) : x.p=x.q := by
  have s := j.low
  have t := j.high
  have p : delta x.E z.E=0 := by rw [delta,e,sub_self]
  by_contra m
  apply mul_ne_zero (sub_ne_zero.mpr (price_ne m)) (delta_ne sig.w.a a)
  linear_combination t - price x.q*s - (price x.s-price x.q)*p

lemma across (a : x.A≠z.A) (b : x.B=z.B) : x.p=x.s := by
  have s := j.low
  have t := j.high
  have p : delta x.B z.B=0 := by rw [delta,b,sub_self]
  by_contra m
  apply mul_ne_zero (sub_ne_zero.mpr (price_ne m)) (delta_ne sig.w.a a)
  linear_combination t - price x.s*s - (price x.q-price x.s)*p

lemma three (a : x.A≠z.A) (b : x.B≠z.B) (e : x.E≠z.E) :
    (x.p=x.q ∧ x.p=x.s) ∨ (x.p≠x.q ∧ x.p≠x.s ∧ x.q≠x.s) := by
  have s := j.low
  have t := j.high
  by_cases pq : x.p=x.q
  · refine Or.inl ⟨pq,?_⟩
    rw [pq] at t ⊢
    by_contra m
    apply mul_ne_zero (sub_ne_zero.mpr (price_ne m)) (delta_ne sig.w.e e)
    linear_combination price x.q*s-t
  refine Or.inr ⟨pq,?_,?_⟩
  · intro m
    rw [← m] at t
    apply mul_ne_zero (sub_ne_zero.mpr (price_ne pq)) (delta_ne sig.w.b b)
    linear_combination price x.p*s-t
  intro m
  rw [← m] at t
  apply mul_ne_zero (sub_ne_zero.mpr (price_ne pq)) (delta_ne sig.w.a a)
  linear_combination t-price x.q*s

end Balance
end Fork

end LeafSplit.Atlas.Gleam
end
