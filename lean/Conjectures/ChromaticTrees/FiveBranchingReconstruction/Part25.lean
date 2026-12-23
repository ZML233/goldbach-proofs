import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part16

/- GleamTrio -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Probe
open Jet Coin

variable {s t u s' t' u' : Site} {i j k i' j' k' : ℕ}

lemma pair_pole (g : 0< i) (h : 0< j) (d : i≠j)
    (e : ∀ a, current a s (i ::ₘ 0)+current a t (j ::ₘ 0) =
      current a s' (i ::ₘ 0)+current a t' (j ::ₘ 0)) : s.L=s'.L := by
  have p := (leaf_pole s g).plus (leaf_away t g h d)
  rw [e] at p
  have z := p.unique ((leaf_pole s' g).plus (leaf_away t' g h d))
  rw [add_zero,add_zero] at z
  exact res_eq (singleton g) g z

lemma triple_pole (g : 0< i) (h : 0< j) (m : 0< k) (d : i≠j) (f : i≠k)
    (e : ∀ a, current a s (i ::ₘ 0)+current a t (j ::ₘ 0)+current a u (k ::ₘ 0) =
      current a s' (i ::ₘ 0)+current a t' (j ::ₘ 0)+current a u' (k ::ₘ 0)) :
    s.L=s'.L := by
  have p := ((leaf_pole s g).plus (leaf_away t g h d)).plus (leaf_away u g m f)
  rw [e] at p
  have z := p.unique (((leaf_pole s' g).plus (leaf_away t' g h d)).plus (leaf_away u' g m f))
  simp only [add_zero] at z
  exact res_eq (singleton g) g z

lemma head_prod (i : ℕ) (p : s.L+t.L=s'.L+t'.L) :
    head s (i ::ₘ 0)*head t (i ::ₘ 0) = head s' (i ::ₘ 0)*head t' (i ::ₘ 0) := by
  have a := congrArg (Spin.level U) p
  simp only [Spin.level,Multiset.map_add,Multiset.prod_add] at a
  rw [head,head,head,head,mul_mul_mul_comm,mul_mul_mul_comm (Spin.level U s'.L)⁻¹,
    ← mul_inv,← mul_inv]
  simp only [Spin.level,a]

lemma roots {K : Type} [Field K] {a b c d : K} (p : a+b=c+d) (q : a*b=c*d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have z : (a-c)*(a-d)=0 := by linear_combination a*p-q
  rcases mul_eq_zero.mp z with i|i
  · rw [sub_eq_zero.mp i] at p ⊢
    exact Or.inl ⟨rfl,add_left_cancel p⟩
  rw [sub_eq_zero.mp i,add_comm c] at p
  exact Or.inr ⟨sub_eq_zero.mp i,add_left_cancel p⟩

lemma pair_ends (g : 0< i) (h : 0< j) (a : s.w=1) (b : t.w=1)
    (c : s'.w=1) (d : t'.w=1)
    (p : s.L+t.L=s'.L+t'.L)
    (e : ∀ v, current v s (i ::ₘ 0)+current v t (j ::ₘ 0) =
      current v s' (i ::ₘ 0)+current v t' (j ::ₘ 0)) (F : Site → ℕ → R) :
    F s i * F t j = F s' i * F t' j := by
  by_cases u : i=j
  · subst j
    have x := (leaf_tip s g).plus (leaf_tip t g)
    rw [e] at x
    have y := x.unique ((leaf_tip s' g).plus (leaf_tip t' g))
    rcases roots y (head_prod i p) with ⟨z,w⟩|⟨z,w⟩
    · rw [Site.eq (a.trans c.symm) (head_eq (singleton g) z),
        Site.eq (b.trans d.symm) (head_eq (singleton g) w)]
    rw [Site.eq (a.trans d.symm) (head_eq (singleton g) z),
      Site.eq (b.trans c.symm) (head_eq (singleton g) w),mul_comm]
  have z := pair_pole g h u e
  rw [z] at p
  rw [Site.eq (a.trans c.symm) z,Site.eq (b.trans d.symm) (add_left_cancel p)]

lemma separate_first (g : 0< i) (h : 0< j) (m : 0< k)
    (d : i≠j) (f : i≠k) (a : s.w=1) (b : t.w=1) (c : u.w=1)
    (a' : s'.w=1) (b' : t'.w=1) (c' : u'.w=1)
    (p : s.L+t.L+u.L=s'.L+t'.L+u'.L)
    (e : ∀ v, current v s (i ::ₘ 0)+current v t (j ::ₘ 0)+current v u (k ::ₘ 0) =
      current v s' (i ::ₘ 0)+current v t' (j ::ₘ 0)+current v u' (k ::ₘ 0))
    (F : Site → ℕ → R) :
    F s i * F t j * F u k = F s' i * F t' j * F u' k := by
  have z := Site.eq (a.trans a'.symm) (triple_pole g h m d f e)
  subst s'
  rw [add_assoc,add_assoc] at p
  have w := pair_ends h m b c b' c' (add_left_cancel p)
    (fun v => by have l := e v; rw [add_assoc,add_assoc] at l; exact add_left_cancel l) F
  rw [mul_assoc,mul_assoc,w]

lemma trio (g : 0< i) (h : 0< j) (m : 0< k)
    (v : i≠k ∨ j≠k) (a : s.w=1) (b : t.w=1) (c : u.w=1)
    (a' : s'.w=1) (b' : t'.w=1) (c' : u'.w=1)
    (p : s.L+t.L+u.L=s'.L+t'.L+u'.L)
    (e : ∀ v, current v s (i ::ₘ 0)+current v t (j ::ₘ 0)+current v u (k ::ₘ 0) =
      current v s' (i ::ₘ 0)+current v t' (j ::ₘ 0)+current v u' (k ::ₘ 0))
    (F : Site → ℕ → R) :
    F s i * F t j * F u k = F s' i * F t' j * F u' k := by
  by_cases r : i=j
  · have w := separate_first m g h (by omega) (by omega) c a b c' a' b'
      (by simpa only [add_comm,add_left_comm,add_assoc] using p)
      (by intro l; simpa only [add_comm,add_left_comm,add_assoc] using e l) F
    simpa only [mul_comm,mul_left_comm,mul_assoc] using w
  by_cases z : i=k
  · have w := separate_first h g m (by omega) (by omega) b a c b' a' c'
      (by simpa only [add_comm,add_left_comm,add_assoc] using p)
      (by intro l; simpa only [add_comm,add_left_comm,add_assoc] using e l) F
    simpa only [mul_comm,mul_left_comm,mul_assoc] using w
  exact separate_first g h m r z a b c a' b' c' p e F


set_option maxHeartbeats 1600000 in
theorem trio_product (g : 0< i) (h : 0< j) (m : 0< k)
    (v : i≠k ∨ j≠k) (a : s.w=1) (b : t.w=1) (c : u.w=1)
    (a' : s'.w=1) (b' : t'.w=1) (c' : u'.w=1)
    (p : s.L+t.L+u.L=s'.L+t'.L+u'.L)
    (l : i ::ₘ j ::ₘ k ::ₘ 0 = i' ::ₘ j' ::ₘ k' ::ₘ 0)
    (e : ∀ v, current v s (i ::ₘ 0)+current v t (j ::ₘ 0)+current v u (k ::ₘ 0) =
      current v s' (i' ::ₘ 0)+current v t' (j' ::ₘ 0)+current v u' (k' ::ₘ 0))
    (F : Site → ℕ → R) :
    F s i * F t j * F u k = F s' i' * F t' j' * F u' k' := by
  rcases Counts.triple l with ⟨hi,hj,hk⟩|⟨hi,hj,hk⟩|⟨hi,hj,hk⟩|
    ⟨hi,hj,hk⟩|⟨hi,hj,hk⟩|⟨hi,hj,hk⟩
  · rw [← hi,← hj,← hk] at e ⊢
    have z := trio g h m v a b c a' b' c'
      (by simpa only [add_comm,add_left_comm,add_assoc] using p)
      (by intro l; simpa only [add_comm,add_left_comm,add_assoc] using e l) F
    simpa only [mul_comm,mul_left_comm,mul_assoc] using z
  · rw [← hi,← hj,← hk] at e ⊢
    have z := trio g h m v a b c a' c' b'
      (by simpa only [add_comm,add_left_comm,add_assoc] using p)
      (by intro l; simpa only [add_comm,add_left_comm,add_assoc] using e l) F
    simpa only [mul_comm,mul_left_comm,mul_assoc] using z
  · rw [← hi,← hj,← hk] at e ⊢
    have z := trio g h m v a b c b' a' c'
      (by simpa only [add_comm,add_left_comm,add_assoc] using p)
      (by intro l; simpa only [add_comm,add_left_comm,add_assoc] using e l) F
    simpa only [mul_comm,mul_left_comm,mul_assoc] using z
  · rw [← hi,← hj,← hk] at e ⊢
    have z := trio g h m v a b c b' c' a'
      (by simpa only [add_comm,add_left_comm,add_assoc] using p)
      (by intro l; simpa only [add_comm,add_left_comm,add_assoc] using e l) F
    simpa only [mul_comm,mul_left_comm,mul_assoc] using z
  · rw [← hi,← hj,← hk] at e ⊢
    have z := trio g h m v a b c c' a' b'
      (by simpa only [add_comm,add_left_comm,add_assoc] using p)
      (by intro l; simpa only [add_comm,add_left_comm,add_assoc] using e l) F
    simpa only [mul_comm,mul_left_comm,mul_assoc] using z
  · rw [← hi,← hj,← hk] at e ⊢
    have z := trio g h m v a b c c' b' a'
      (by simpa only [add_comm,add_left_comm,add_assoc] using p)
      (by intro l; simpa only [add_comm,add_left_comm,add_assoc] using e l) F
    simpa only [mul_comm,mul_left_comm,mul_assoc] using z

end Probe
namespace Fork
open Probe Jet Coin

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}

def innerMask : Mask := ⟨false,false,true,true,false⟩
def tripleMask : Mask := ⟨false,true,true,true,false⟩

def oneLeaf (p : Paint R) (s : Site) (i : ℕ) := 1+activity p s (i ::ₘ 0)

lemma board_core {K : Type} [Field K] (x : Plan) (p : Paint K) :
    board p x .fork innerMask =
      oneLeaf p x.A x.p * oneLeaf p x.B x.q * oneLeaf p x.E x.s := by
  simp [board,mix,wing,innerMask,rest,hold,colors,seats,oneLeaf]

lemma board_triple {K : Type} [Field K] (x : Plan) (p : Paint K) :
    board p x .fork tripleMask = oneLeaf p x.A x.p * oneLeaf p x.E x.s := by
  simp [board,mix,wing,tripleMask,rest,hold,colors,seats,oneLeaf]

def Matched (x y : Plan) : Prop :=
  ∀ (K : Type) [Field K] (F : Site → ℕ → K), F x.A x.p*F x.B x.q*F x.E x.s =
    F y.A y.p*F y.B y.q*F y.E y.s

def Coupled (x y : Plan) : Prop :=
  ∀ (K : Type) [Field K] (F : Site → ℕ → K), F x.A x.p*F x.E x.s = F y.A y.p*F y.E y.s

lemma Matched.read {K : Type} [Field K] {u v : K} (g : OpenAt u v)
    (m : Matched x y) (t : Contest G H .fork .fork x y) (w : Weights x y)
    (c : x.C.w=x.D.w) :
    intens u v x.C (x.p ::ₘ x.q ::ₘ x.r ::ₘ 0)+intens u v x.D (x.r ::ₘ x.s ::ₘ 0) =
    intens u v y.C (y.p ::ₘ y.q ::ₘ y.r ::ₘ 0)+intens u v y.D (y.r ::ₘ y.s ::ₘ 0) := by
  have a : Allowed innerMask x x.D.w :=
    ⟨by simp [innerMask],by simp [innerMask],fun _ => c.ge,fun _ => le_rfl,
      by simp [innerMask]⟩
  have b : Allowed innerMask y x.D.w :=
    ⟨by simp [innerMask],by simp [innerMask],fun _ => by rw [← w.c,c],fun _ => w.d.le,
      by simp [innerMask]⟩
  have e := g.read t a b (by rw [board_core,board_core ]; exact m _ _)
  simp only [response,mass,watch,Coin.listen,innerMask,Coin.weights,shades,seats,← w.c,← w.d,c,
    assign_eq,Bool.false_eq_true,ite_false,ite_true,zero_add,add_zero] at e
  exact e

lemma Matched.elbow (m : Matched x y) (t : Contest G H .fork .fork x y) (w : Weights x y)
    (c : x.C.w=x.D.w) : x.r+x.s=y.r+y.s := by
  have e := m.read (valid 0) t w c
  have p := (three_tip x.C x.hp x.hq x.hr).plus_left (pair_tip x.D x.hr x.hs) (by decide)
  have q := (three_tip y.C y.hp y.hq y.hr).plus_left (pair_tip y.D y.hr y.hs) (by decide)
  unfold current at p q
  rw [e] at p
  have z := head_sum (pair_good x.hr x.hs) (pair_good y.hr y.hs) (p.unique q)
  simpa only [Multiset.sum_cons,Multiset.sum_zero,add_zero] using z

lemma move_middle {a b c d e f : R} (i : a*c=d*f) (j : b=e) : a*b*c=d*e*f := by
  rw [mul_right_comm,i,j,mul_right_comm]

lemma Coupled.match_B (m : Coupled x y) (b : x.B=y.B) (q : x.q=y.q) : Matched x y := by
  intro K _ F
  exact move_middle (m K F) (congrArg₂ F b q)

lemma Coupled.listenB {K : Type} [Field K] {u v : K} (g : OpenAt u v)
    (m : Coupled x y) (t : Contest G H .fork .fork x y) (w : Weights x y)
    (c : x.C.w=x.D.w) (i : ℕ) (b : i≤x.B.w) (d : i≤x.D.w) :
    assign i x.B.w (intens u v x.B (x.q ::ₘ 0)) +
    (assign i x.D.w (intens u v x.C (x.p ::ₘ x.q ::ₘ x.r ::ₘ 0)) +
      assign i x.D.w (intens u v x.D (x.r ::ₘ x.s ::ₘ 0))) =
    assign i x.B.w (intens u v y.B (y.q ::ₘ 0)) +
    (assign i x.D.w (intens u v y.C (y.p ::ₘ y.q ::ₘ y.r ::ₘ 0)) +
      assign i x.D.w (intens u v y.D (y.r ::ₘ y.s ::ₘ 0))) := by
  have a : Allowed tripleMask x i :=
    ⟨by simp [tripleMask],fun _ => b,fun _ => by rw [c]; exact d,fun _ => d,
      by simp [tripleMask]⟩
  have f : Allowed tripleMask y i :=
    ⟨by simp [tripleMask],fun _ => by rw [← w.b]; exact b,
      fun _ => by rw [← w.c,c]; exact d,fun _ => by rw [← w.d]; exact d,
      by simp [tripleMask]⟩
  have e := g.read t a f (by rw [board_triple,board_triple ]; exact m _ _)
  simp only [response,mass,watch,Coin.listen,tripleMask,Coin.weights,shades,seats,← w.b,← w.c,← w.d,c,
    Bool.false_eq_true,ite_false,ite_true,zero_add,add_zero,add_assoc] at e
  exact e

lemma Coupled.elbow (m : Coupled x y) (t : Contest G H .fork .fork x y) (w : Weights x y)
    (c : x.C.w=x.D.w) (b : x.q=y.q) : x.r+x.s=y.r+y.s := by
  have p := (three_tip x.C x.hp x.hq x.hr).plus_left (pair_tip x.D x.hr x.hs) (by decide)
  have q := (three_tip y.C y.hp y.hq y.hr).plus_left (pair_tip y.D y.hr y.hs) (by decide)
  unfold current at p q
  rcases lt_or_ge x.D.w x.B.w with d|d
  · have e := m.listenB (valid 0) t w c _ d.le le_rfl
    rw [assign_ne d.ne.symm,assign_ne d.ne.symm,assign_eq,assign_eq,assign_eq,assign_eq,
      zero_add,zero_add] at e
    rw [e] at p
    have z := head_sum (pair_good x.hr x.hs) (pair_good y.hr y.hs) (p.unique q)
    simpa only [Multiset.sum_cons,Multiset.sum_zero,add_zero] using z
  have e := m.listenB (valid 0) t w c _ le_rfl d
  rw [assign_eq,assign_eq] at e
  rw [← b] at e q
  have u := leaf_tip x.B x.hq
  have v := leaf_tip y.B x.hq
  unfold current at u v
  have z : x.B.L=y.B.L := by
    by_cases i : x.D.w=x.B.w
    · rw [i,assign_eq,assign_eq,assign_eq,assign_eq] at e
      have t := u.plus_right p (by decide)
      rw [e] at t
      exact head_eq (singleton x.hq) (t.unique (v.plus_right q (by decide)))
    simp only [assign_ne i,add_zero] at e
    exact read_eq (singleton x.hq) e
  exact (m.match_B (Site.eq w.b z) b).elbow t w c

end Fork

end LeafSplit.Atlas.Gleam
end
