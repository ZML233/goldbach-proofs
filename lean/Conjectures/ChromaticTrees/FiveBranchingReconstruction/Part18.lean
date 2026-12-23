import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part17

/- ThinSides -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

open Coin
namespace Panel

open Avenue Patch Dial

variable (h : Panel G H .path x y)
include h


lemma low_center (f : Plateau x y) (u : x.B.w = x.D.w) (c : x.C.w = 1) :
    x.C = y.C := by
  have z := Avenue.same_center h.t h.w (by rw [f.w,u]) f.reads (by rw [h.j.p,h.j.s])
  exact Site.eq h.w.c (one_length (h.t.row.mid.2.1.trans c)
    (h.t.col.mid.2.1.trans (h.w.c.symm.trans c)) z)

omit h in
lemma erase_mid {S : Type} [AddCancelCommMonoid S] {a b c d j l : S}
    (e : a+c+b=d+j+l) (f : c=j) : a+b=d+l := by
  subst j
  rw [add_right_comm,add_right_comm d] at e
  exact add_right_cancel e

lemma thin_sides (a : 1 < x.A.w) (e : 1 < x.E.w) (b : x.B.w = 1) (d : x.D.w = 1)
    (c : x.C.w = 1 → x.C = y.C) : x.B.L+x.D.L = y.B.L+y.D.L := by
  have r := h.bags 1
  simp only [byWeight,← h.w.a,← h.w.b,← h.w.c,← h.w.d,← h.w.e,b,d,assign_eq,
    assign_ne a.ne.symm,assign_ne e.ne.symm,zero_add,add_zero] at r
  apply erase_mid r
  by_cases g : x.C.w = 1
  · rw [c g]
  rw [assign_ne g,assign_ne g]

lemma thin_read (a : 1 < x.A.w) (e : 1 < x.E.w) (b : x.B.w = 1) (d : x.D.w = 1)
    (c : x.C.w = 1 → x.C = y.C) {u z : K} (g : OpenAt u z) :
    intens u z x.B (x.p ::ₘ x.q ::ₘ 0) + intens u z x.D (x.r ::ₘ x.s ::ₘ 0) =
    intens u z y.B (x.p ::ₘ x.q ::ₘ 0) + intens u z y.D (x.r ::ₘ x.s ::ₘ 0) := by
  have r := g.first h.t
  simp only [Coin.response,Coin.mass,Coin.watch,Coin.listen,Coin.weights,shades,seats,Coin.all,
    ite_true,← h.j.p,← h.j.q,← h.j.r,← h.j.s,← h.w.a,← h.w.b,← h.w.c,← h.w.d,← h.w.e,
    b,d,assign_eq,assign_ne a.ne.symm,assign_ne e.ne.symm,zero_add,add_zero] at r
  apply erase_mid r
  by_cases v : x.C.w = 1
  · rw [c v]
  rw [assign_ne v,assign_ne v]

lemma thin_both (f : Plateau x y) (a : 1 < x.A.w) (b : x.B.w = 1) (d : x.D.w = 1) :
    Nonempty (G ≃g H) := by
  have u := b.trans d.symm
  have c := h.low_center f u
  have e : 1 < x.E.w := by rw [← f.w]; exact a
  rcases Gauge.paired (Gauge.two_roads x.hp x.hq) (Gauge.two_roads x.hr x.hs) h.w.b h.w.d
      (h.thin_sides a e b d c) u (h.thin_read a e b d c Gauge.valid) with v|⟨v,w,r⟩
  · exact h.complete_middle v.1 v.2 f.p
  have p := f.p
  have z := Gauge.roads r
  have q : x.q = x.r := by omega
  have g : Panel G H .path x y.reverse :=
    ⟨h.t.turn.reverse.turn,
      ⟨f.w.trans h.w.e,u.trans h.w.d,h.w.c,u.symm.trans h.w.b,f.w.symm.trans h.w.a⟩,
      ⟨p.trans h.j.s,q.trans h.j.r,q.symm.trans h.j.q,p.symm.trans h.j.p⟩⟩
  exact g.complete_middle v w p

end Panel

end Atlas
end LeafSplit
end

/- Canopy -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}


namespace Canopy

variable (μ : ℕ → R)


def grow (s : R[X]) : ℕ → R[X]
  | 0 => s
  | k+1 => center μ (X*grow s k)

def leg (k : ℕ) := grow μ 1 k
def bunch (L : Block) := (L.map (leg μ)).prod
def fan (L : Block) := X * bunch μ L

def draw : Shape → R[X]
  | .fan L => fan μ L
  | .link a b k => draw a * grow μ (center μ (draw b)) k

def worth (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (v : Fin n) :=
  root (X : R[X]) (costs μ X) G A v

lemma shift (s : R[X]) (k : ℕ) :
    grow μ (center μ (X*s)) k = grow μ s (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [grow,ih]; rfl

lemma tip (G : SimpleGraph (Fin n)) (v : Fin n) : worth μ G {v} v = X :=
  root_tip _ _ _ _

lemma join (ht : G.IsTree) (h : Join G A B v w) :
    worth μ G (A ∪ B) v = worth μ G A v * center μ (worth μ G B w) :=
  join_law _ _ ht h

lemma across {k : ℕ} (ht : G.IsTree) (h : Span G A v B w D k) :
    worth μ G D v = worth μ G A v * grow μ (center μ (worth μ G B w)) k := by
  induction h with
  | direct h => exact join _ ht h
  | step h _ ih => rw [ih,join _ ht h,tip,shift]

lemma stick {k : ℕ} (ht : G.IsTree) (h : Stick G B w k) :
    center μ (worth μ G B w) = leg μ k := by
  induction h with
  | one => rw [tip,leg,grow,grow,mul_one]
  | step _ j ih => rw [join _ ht j,tip,ih]; rfl

lemma arms {L : Block} (ht : G.IsTree) (s : Spider G v A L) :
    worth μ G A v = fan μ L := by
  induction s with
  | one => simp [tip,fan,bunch]
  | add _ q j ih =>
    rw [join _ ht j,ih,stick _ ht q,fan,fan,bunch,bunch,Multiset.map_cons,Multiset.prod_cons]
    ac_rfl

lemma read {a : Shape} (ht : G.IsTree) (d : Draw G A v a) :
    worth μ G A v = draw μ a := by
  induction d with
  | fan h => exact arms _ ht h
  | link _ _ _ j ih ig => rw [across _ ht j,ih,ig,draw]

theorem inventory (t : Contest G H k l x y) :
    mom μ (draw μ (x.pack k).tree) = mom μ (draw μ (y.pack l).tree) := by
  obtain ⟨i,f⟩ := t.seen.left.1
  obtain ⟨j,g⟩ := t.seen.right.1
  have r : mom μ (worth μ G univ i) = mom μ (worth μ H univ j) :=
    recover _ _ t.seen.tree t.seen.tree' t.seen.same i j
  rw [read _ t.seen.tree f,read _ t.seen.tree' g] at r
  exact r

end Canopy

end Atlas
end LeafSplit
end

/- Crown -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}


namespace Canopy

variable (μ : ℕ → R)


structure Top (p : R[X]) (n : ℕ) (a : R) : Prop where
  bound : p.natDegree ≤ n
  top : p.coeff n = a

variable {p q : R[X]} {a b : R} {i j k : ℕ}

lemma Top.node : Top (X : R[X]) 1 1 := ⟨natDegree_X_le,by simp⟩

lemma Top.scalar (a : R) : Top (C a) 0 a := ⟨by simp,by simp⟩

lemma Top.mul (s : Top p i a) (t : Top q j b) : Top (p*q) (i+j) (a*b) :=
  ⟨natDegree_mul_le_of_le s.bound t.bound,by
    rw [coeff_mul_add_eq_of_natDegree_le s.bound t.bound,s.top,t.top]⟩

lemma Top.times (s : Top p i 1) (t : Top q j 1) : Top (p*q) (i+j) 1 :=
  by simpa only [one_mul] using s.mul t

lemma Top.off (s : Top p i a) (h : 0 < i) (z : R) : Top (p-C z) i a := by
  exact ⟨(natDegree_sub_le _ _).trans (max_le s.bound (by simp)),by
    rw [coeff_sub,coeff_C_of_ne_zero h.ne.symm,s.top,sub_zero]⟩

lemma Top.insert (s : Top p i a) (h : 0 < i) : Top (center μ p) i a :=
  s.off h _

lemma Top.extend (s : Top p i a) (k : ℕ) : Top (grow μ p k) (i+k) a := by
  induction k with
  | zero => exact s
  | succ k ih =>
    rw [grow,← Nat.add_assoc,add_comm (i+k) 1]
    simpa only [one_mul] using (Top.node.mul ih).insert μ (by omega)

lemma cap_leg (j : ℕ) : Top (leg μ j) j 1 := by
  simpa only [leg,map_one,zero_add] using (Top.scalar (1:R)).extend μ j

lemma cap_bunch (L : Block) : Top (bunch μ L) L.sum 1 := by
  induction L using Multiset.induction_on with
  | empty => simpa [bunch] using Top.scalar (1:R)
  | cons j l ih =>
    rw [bunch,Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons]
    exact (cap_leg μ j).times ih

lemma cap_fan (L : Block) : Top (fan μ L) (L.sum+1) 1 := by
  rw [add_comm]
  exact Top.node.times (cap_bunch μ L)

def mark (k i : ℕ) := μ i + if i=k then 1 else 0

theorem mark_eval (k : ℕ) (p : R[X]) : mom (mark μ k) p = mom μ p + p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,hp,hq,map_add,coeff_add]; abel
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial,mom_mul,mom_pow,mom_mul,mom_pow,mark,coeff_C_mul,
      coeff_X_pow,mul_add] <;> simp only [eq_comm]

end Canopy

end Atlas
end LeafSplit
end

/- Below -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}


namespace Canopy

variable (μ : ℕ → R)


variable {p : R[X]} {k j : ℕ}

lemma mark_center (h : p.natDegree < k) : center (mark μ k) p = center μ p := by
  rw [center,center,mark_eval,coeff_eq_zero_of_natDegree_lt h,add_zero]

lemma mark_grow (h : p.natDegree + j < k) :
    grow (mark μ k) p j = grow μ p j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [grow,grow,ih (by omega)]
    apply mark_center
    have w : Top p p.natDegree (p.coeff p.natDegree) := ⟨le_rfl,rfl⟩
    have z := (Top.node.mul (w.extend μ j)).bound
    omega

lemma mark_bunch (L : Block) (h : L.sum < k) :
    bunch (mark μ k) L = bunch μ L := by
  induction L using Multiset.induction_on with
  | empty => simp [bunch]
  | cons i m ih =>
    rw [Multiset.sum_cons] at h
    rw [bunch,bunch,Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons]
    rw [leg,leg,mark_grow μ (show (1:R[X]).natDegree + i < k by rw [natDegree_one]; omega)]
    exact congrArg (_ * ·) (ih (by omega))

lemma mark_fan {L : Block} (h : L.sum < k) : fan (mark μ k) L = fan μ L := by
  rw [fan,fan,mark_bunch _ _ h]

def branch (A B : Block) := fan μ B * center μ (fan μ A)
def tail (P : R[X]) (j : ℕ) := grow μ (center μ P) j - X^j * P

lemma fan_prod {A B C D : Block} (h : A+B = C+D) :
    fan μ A * fan μ B = fan μ C * fan μ D := by
  rw [fan,fan,fan,fan,mul_mul_mul_comm,mul_mul_mul_comm X (bunch μ C)]
  simp only [bunch,← Multiset.prod_add,← Multiset.map_add,h]

lemma cap_branch (A B : Block) :
    Top (branch μ A B) (A.sum+B.sum+2) 1 := by
  rw [show A.sum+B.sum+2 = (B.sum+1)+(A.sum+1) by omega]
  exact (cap_fan μ B).times ((cap_fan μ A).insert μ (by omega))

lemma mark_chain (A B : Block) (h : A.sum+B.sum+2+j < k) :
    grow (mark μ k) (center (mark μ k) (branch (mark μ k) A B)) j =
    grow μ (center μ (branch μ A B)) j := by
  have v := cap_fan μ A
  have r := cap_branch μ A B
  have b := v.bound
  have c := r.bound
  have d := (r.insert μ (by omega)).bound
  have e : branch (mark μ k) A B = branch μ A B := by
    rw [branch,branch,mark_fan μ (by omega),mark_fan μ (by omega),mark_center μ (by omega)]
  rw [e,mark_center μ (by omega),mark_grow μ (by omega)]

lemma cap_tail (p : R[X]) (j : ℕ) :
    Top (tail μ p j) j (-mom μ p) := by
  induction j with
  | zero =>
    rw [tail,grow,center,pow_zero,one_mul,sub_right_comm,sub_self,zero_sub,← map_neg]
    exact Top.scalar _
  | succ j ih =>
    have e : tail μ p (j+1) =
        X * tail μ p j - C (mom μ (X * grow μ (center μ p) j)) := by
      rw [tail,tail,grow,center,pow_succ']
      ring
    rw [e,add_comm j 1]
    simpa only [one_mul] using
      (Top.node.mul ih).off (by omega) (mom μ (X * grow μ (center μ p) j))

end Canopy

end Atlas
end LeafSplit
end

/- HighestPart -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}


namespace Canopy

variable (μ : ℕ → R)


def whole (A B C D E : Block) (k : ℕ) :=
  fan μ C * grow μ (center μ (branch μ A B)) k * center μ (branch μ E D)

def upper (A B C D E : Block) (k : ℕ) :=
  fan μ C * (X^k * branch μ A B) * branch μ E D

def cutoff (C D E : Block) (k : ℕ) := C.sum+1+k+(E.sum+D.sum+2)

lemma mark_whole {A B C D E : Block} {k : ℕ}
    (h : A.sum+B.sum < E.sum+D.sum) :
    whole (mark μ (cutoff C D E k)) A B C D E k = whole μ A B C D E k := by
  have j := mark_chain μ (j:=0) (k:=cutoff C D E k) E D (by unfold cutoff; omega)
  rw [grow,grow] at j
  rw [whole,whole,mark_fan μ (by unfold cutoff; omega),j,
    mark_chain μ A B (by unfold cutoff; omega)]

lemma upper_swap (A B C D E : Block) (k : ℕ) :
    upper μ A B C D E k = upper μ E C B D A k := by
  simp only [upper,branch]
  ac_rfl

lemma leading_gap {A B C D E : Block} {k : ℕ}
    (h : A.sum+B.sum < E.sum+D.sum) :
    (whole μ A B C D E k - upper μ A B C D E k).coeff (cutoff C D E k) =
      -mom μ (branch μ A B) := by
  have g := cap_fan μ C
  have l := ((cap_branch μ A B).insert μ (by omega)).extend μ k
  have r := cap_branch μ E D
  have v := ((g.mul (cap_tail μ (branch μ A B) k)).mul r)
  have z := ((g.times l).mul (Top.scalar (mom μ (branch μ E D)))).bound
  have a : (fan μ C * grow μ (center μ (branch μ A B)) k *
      Polynomial.C (mom μ (branch μ E D))).natDegree < cutoff C D E k := by
    unfold cutoff
    omega
  have m : whole μ A B C D E k - upper μ A B C D E k =
      fan μ C * tail μ (branch μ A B) k * branch μ E D -
      fan μ C * grow μ (center μ (branch μ A B)) k * Polynomial.C (mom μ (branch μ E D)) := by
    unfold whole upper Canopy.tail center
    ring
  rw [m,coeff_sub,coeff_eq_zero_of_natDegree_lt a,sub_zero]
  simpa only [one_mul,mul_one,cutoff] using v.top

lemma high_coefficient {A B C D E : Block} {k : ℕ} (f : A+B=E+C)
    (h : A.sum+B.sum < E.sum+D.sum) (j : E.sum+C.sum < A.sum+D.sum)
    (p : ∀ ν : ℕ → R, mom ν (whole ν A B C D E k) = mom ν (whole ν E C B D A k)) :
    mom μ (branch μ A B) = mom μ (branch μ E C) := by
  have l := congrArg Multiset.sum f
  rw [Multiset.sum_add,Multiset.sum_add] at l
  have u : cutoff C D E k = cutoff B D A k := by unfold cutoff; omega
  have m := p (mark μ (cutoff C D E k))
  rw [mark_whole μ h,u,mark_whole μ j,mark_eval,mark_eval,p μ,add_right_inj] at m
  have a := leading_gap μ (k:=k) (C:=C) h
  have b := leading_gap μ (k:=k) (C:=B) j
  rw [coeff_sub,upper_swap,u,m] at a
  rw [coeff_sub] at b
  exact neg_injective (a.symm.trans b)

lemma closed_product {A B C D E : Block} {k : ℕ} (f : A+B=E+C)
    (h : A.sum+B.sum < E.sum+D.sum) (j : E.sum+C.sum < A.sum+D.sum)
    (p : ∀ ν : ℕ → R, mom ν (whole ν A B C D E k) = mom ν (whole ν E C B D A k)) :
    mom μ (fan μ A)*mom μ (fan μ B) = mom μ (fan μ E)*mom μ (fan μ C) := by
  have a := high_coefficient μ f h j p
  have e := fan_prod μ f
  rw [branch,branch,center,center,mul_sub,mul_sub,
    mul_comm (fan μ B) (fan μ A),e,mul_comm (fan μ C) (fan μ E),
    mul_comm (fan μ B),mul_comm (fan μ C),map_sub,map_sub,mom_mul,mom_mul] at a
  exact sub_right_inj.mp a

end Canopy

end Atlas
end LeafSplit
end

/- Sprouts -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}


namespace Canopy

variable (μ : ℕ → R)


open Beacon Layers

variable (u t : R)

def costsAt (i : ℕ) : R := -((0:R)^(i-1) + t * u^(i-1))

lemma special (p : R[X]) :
    mom (costsAt u t) (X*p) = -(p.eval 0 + t*p.eval u) := by
  induction p using Polynomial.induction_on' with
  | add p q a b =>
    rw [mul_add,map_add,a,b,eval_add,eval_add]
    ring
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial,mul_left_comm,← pow_succ',mom_mul,mom_pow,costsAt,
      Nat.add_sub_cancel,eval_mul,eval_mul,eval_C,eval_C,eval_pow,eval_pow,eval_X,eval_X]
    ring

lemma special_step (p : R[X]) (v : R) :
    (center (costsAt u t) (X*p)).eval v =
      v * p.eval v + p.eval 0 + t*p.eval u := by
  rw [center,eval_sub,eval_mul,eval_X,eval_C,special]
  ring

variable {t} (h : t*t = 0)
include h

lemma leg_single (i : ℕ) : t * (leg (costsAt u t) i).eval 0 = t := by
  induction i with
  | zero => simp [leg,grow]
  | succ i ih =>
    rw [leg,grow,special_step,zero_mul,zero_add,mul_add,← mul_assoc,h,zero_mul,add_zero]
    exact ih

lemma leg_trade (i : ℕ) :
    t * (leg (costsAt u t) i).eval u = t * Layers.geo u (i+1) := by
  induction i with
  | zero => simp [leg,grow,Layers.geo]
  | succ i ih =>
    change t * (center (costsAt u t) (X * leg (costsAt u t) i)).eval u = _
    rw [special_step,mul_add,← mul_assoc t t,h,zero_mul,add_zero,mul_add,
      mul_left_comm t u,ih,leg_single u h,geo_shift u (i+1)]
    ring

def raiseArms (L : Block) := L.map (fun i => i+1)

lemma sum_single (L : Block) : t * (bunch (costsAt u t) L).eval 0 = t := by
  induction L using Multiset.induction_on with
  | empty => simp [bunch]
  | cons i L ih =>
    rw [bunch,Multiset.map_cons,Multiset.prod_cons,eval_mul,← mul_assoc,leg_single u h]
    exact ih

lemma sum_trade (L : Block) :
    t * (bunch (costsAt u t) L).eval u = t * steps u (raiseArms L) := by
  induction L using Multiset.induction_on with
  | empty => simp [bunch,raiseArms,steps]
  | cons i L ih =>
    rw [bunch,Multiset.map_cons,Multiset.prod_cons,eval_mul,← mul_assoc,leg_trade u h,
      mul_right_comm]
    unfold bunch raiseArms at ih
    rw [ih,raiseArms,Multiset.map_cons,steps_cons]
    ring

lemma joint_trade {A B : Block} :
    mom (costsAt u t) (fan (costsAt u t) A)*mom (costsAt u t) (fan (costsAt u t) B) =
    (bunch (costsAt u t) (A+B)).eval 0 + t*(steps u (raiseArms A)+steps u (raiseArms B)) := by
  have r : bunch (costsAt u t) (A+B) =
      bunch (costsAt u t) A * bunch (costsAt u t) B := by
    rw [bunch,bunch,bunch,Multiset.map_add,Multiset.prod_add]
  rw [fan,fan,special,special,neg_mul_neg,r,eval_mul]
  have s (x y : R) : t*x*(t*y) = 0 :=
    by rw [mul_mul_mul_comm,h,zero_mul]
  let x := bunch (costsAt u t) A
  let y := bunch (costsAt u t) B
  linear_combination x.eval u*(sum_single u h B) + y.eval u*(sum_single u h A) +
    sum_trade u h A + sum_trade u h B + s (x.eval u) (y.eval u)

end Canopy

end Atlas
end LeafSplit
end

/- Altitude -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

open Avenue Dial
namespace Mirror


def massAt (s : Site) := ((2:FieldU)^s.w * U^s.size) * (Spin.cuts (-1) U s.L)⁻¹

lemma minusUnit : Tip (-1 : FieldU) 0 (-1) :=
  by simpa only [zero_sub] using (Tip.empty (K:=ℚ) 0).minus Tip.one

lemma two_tip : Tip (2 : FieldU) 0 2 := by
  simpa only [one_add_one_eq_two] using (Tip.one (K:=ℚ)).plus Tip.one

lemma nz2 : (2:FieldU) ≠ 0 := two_tip.ne (by norm_num)

lemma mass_tip (s : Site) : Tip (massAt s) s.size ((2:ℚ)^s.w) := by
  have w := two_tip
  simpa only [massAt,U,mul_one] using (((w.pow s.w).twist (Tip.degree s.size)).mul
    (Tip.cuts s.good minusUnit).unit_inv)

lemma mass_match {s t : Site} (a : s.w = t.w) (e : massAt s = massAt t) : s = t := by
  have v := mass_tip s
  rw [e] at v
  have i := v.index (mass_tip t) (by positivity) (by positivity)
  have r : s.size = t.size := by omega
  rw [massAt,massAt,a,r] at e
  have f := inv_injective (mul_left_cancel₀
    (mul_ne_zero (pow_ne_zero t.w nz2) (pow_ne_zero t.size pin_ne)) e)
  apply Site.eq a
  exact ratio_injective t.good s.good minusUnit (Tip.empty 0) (by norm_num)
    (by simp only [Jet.ratio,f]; simp [Spin.cuts])

lemma mulMass {a b c d : Site} (f : a.w+b.w = c.w+d.w) (e : a.L+b.L = c.L+d.L) :
    massAt a * massAt b = massAt c * massAt d := by
  have g : a.size+b.size = c.size+d.size := by
    simp only [Site.size,← Multiset.sum_add,e]
  rw [massAt,massAt,massAt,massAt,mul_mul_mul_comm,
    mul_mul_mul_comm ((2:FieldU)^c.w * U^c.size),
    mul_mul_mul_comm ((2:FieldU)^a.w),mul_mul_mul_comm ((2:FieldU)^c.w)]
  simp only [← pow_add,← mul_inv,← Patch.cuts_add,f,g,e]

lemma normalize (L : Block) :
    Spin.cuts (-1) U⁻¹ L * U^L.sum = Spin.cuts (-1) U L := by
  induction L using Multiset.induction_on with
  | empty => simp [Spin.cuts]
  | cons i L ih =>
    rw [cuts_cons,cuts_cons,Multiset.sum_cons,pow_add,mul_mul_mul_comm,ih,
      inv_pow,neg_one_mul,neg_one_mul,sub_neg_eq_add,sub_neg_eq_add,add_mul,one_mul,
      inv_mul_cancel₀ (pow_ne_zero _ (pin_ne (K:=ℚ))),add_comm (U^i)]

theorem infinite (t : Contest G H k l x y) :
    (Patch.recipe massAt (fun i => U^i) x k).total =
    (Patch.recipe massAt (fun i => U^i) y l).total := by
  have w : U⁻¹ ≠ -1 := by
    intro e
    have g : U = -1 := by simpa using congrArg Inv.inv e
    have r := Tip.raised (K:=ℚ) Nat.zero_lt_one
    rw [pow_one,show pin ℚ = -1 from g] at r
    have v := r.unique minusUnit
    norm_num at v
  refine Patch.identity (u:=U⁻¹) (c:=-1) t ?_ ?_ (Coin.Tip_equal minusUnit Tip.one (by norm_num))
    (by simpa only [ne_eq,inv_eq_one] using (pin_one (K:=ℚ))) (inv_ne_zero pin_ne) w
  · intro s
    rw [massAt,sub_neg_eq_add,one_add_one_eq_two,inv_pow]
    have h := (Tip.cuts s.good minusUnit).atOne
    have e : Spin.cuts (-1) U⁻¹ s.L * U^s.size = Spin.cuts (-1) U s.L := normalize s.L
    rw [show ((2:FieldU)^s.w)⁻¹ * Spin.cuts (-1) U⁻¹ s.L *
        (2^s.w * U^s.size * (Spin.cuts (-1) U s.L)⁻¹) =
      ((2:FieldU)^s.w)⁻¹*2^s.w*(Spin.cuts (-1) U⁻¹ s.L * U^s.size)*(Spin.cuts (-1) U s.L)⁻¹
      by ac_rfl,e,inv_mul_cancel₀ (pow_ne_zero _ nz2),one_mul,mul_inv_cancel₀ h]
  intro j
  rw [inv_pow,mul_inv_cancel₀ (pow_ne_zero _ pin_ne)]

end Mirror

end Atlas
end LeafSplit
end

/- HighBank -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

open Avenue Dial
namespace Mirror


open Patch

def swing (a e z v t : R) :=
  1 + (a+z+v*a+v*t*a) + (e+t*e+t*z+t*v*e) +
    a*e + z*e + a*(t*e) + v*a*e + a*(t*z) + z*(t*e)

lemma turn_swing (a e z v t : R) :
    swing a e z v t - swing e a z v t = (a-e) * (v-t-z) := by
  rw [swing,swing]
  ring

def scheme (a b c d e p q : R) :=
  (((Patch.unit c).bind ((Patch.unit b).bind (Patch.unit a) p) q).bind ((Patch.unit d).bind (Patch.unit e) p) p).total

set_option maxHeartbeats 1800000 in
lemma swing_scheme (a b c d e p q : R) (r : a*b = e*c) :
    scheme a b c d e p q =
    swing (a*(p-1)) (e*(p-1)) (a*b*p*(q-1)) (b*c*p*q) (d*p) := by
  simp only [scheme,swing,Patch.total,Patch.unit,Patch.bind]
  linear_combination -(d*p)*(1+a*(p-1)) * (p*(q-1))*r

lemma slope (a b c d e p q : K) (h : a ≠ e) (k : p ≠ 1)
    (w : p ≠ 0) (r : a*b = e*c) (v : scheme a b c d e p q = scheme e c b d a p q) :
    d = b*c*q + a*b*(1-q) := by
  rw [swing_scheme _ _ _ _ _ _ _ r,swing_scheme _ _ _ _ _ _ _ r.symm,← r,mul_comm c b] at v
  have z := turn_swing (a*(p-1)) (e*(p-1)) (a*b*p*(q-1)) (b*c*p*q) (d*p)
  rw [v,sub_self,← sub_mul] at z
  have f := (mul_eq_zero.mp z.symm).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr h) (sub_ne_zero.mpr k))
  apply mul_right_cancel₀ w
  linear_combination -f

lemma above_left {a b c d : Site} (u : 0 < a.size) {q : ℕ} (hq : 0 < q)
    (r : massAt d = massAt b*massAt c*U^q + massAt a*massAt b*(1-U^q)) :
    b.size < d.size := by
  by_contra! g
  have f := (mass_tip d)
  have m := ((mass_tip b).times (mass_tip c)).times (Tip.degree q)
  have w : Tip (1-U^q) 0 1 := Tip.small hq
  have l := ((mass_tip a).times (mass_tip b)).mul w
  have x := (m.down (show (d.size:ℤ) < b.size+c.size+(q:ℤ) by omega)).plus
    (l.down (show (d.size:ℤ) < a.size+(b.size:ℤ) by omega))
  rw [r] at f
  have z := f.unique x
  rw [add_zero] at z
  exact (by positivity : (2:ℚ)^d.w ≠ 0) z

end Mirror

end Atlas
end LeafSplit
end

/- Switch -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

open Avenue Dial
namespace Mirror


structure Switch (G H : SimpleGraph (Fin n)) (x y : Plan) : Prop where
  h : Panel G H .path x y
  a : x.A = y.E
  b : x.B = y.C
  c : x.C = y.B
  d : x.D = y.D
  e : x.E = y.A
  p : x.p = x.s
  r : x.p = x.r
  fixed : x.A.L+x.B.L = x.E.L+x.C.L
  alt : x.A ≠ x.E

namespace Switch
variable (v : Switch G H x y)

lemma turn (v : Switch G H x y) : Switch H G y x := by
  refine ⟨v.h.turn,v.e.symm,v.c.symm,v.b.symm,v.d.symm,v.a.symm,
    v.h.j.p.symm.trans (v.p.trans v.h.j.s),v.h.j.p.symm.trans (v.r.trans v.h.j.r),?_,?_⟩
  · rw [← v.e,← v.c,← v.a,← v.b,v.fixed]
  rw [← v.e,← v.a]
  exact Ne.symm v.alt

include v

lemma outside : x.A.w = x.E.w := v.h.w.a.trans (congrArg Site.w v.e.symm)
lemma inside : x.B.w = x.C.w := v.h.w.b.trans (congrArg Site.w v.c.symm)

lemma unit_side : x.p = 1 := by
  have g : EndsSame x y := Or.inr ⟨v.a,v.e⟩
  have j := v.h.j
  have w := congrArg (coeff x.p) (v.h.shares v.p g)
  rw [near_inner _ v.p,j.p,near_inner _ v.turn.p,← j.p,← j.q,← j.r,
    ← v.e,← v.c,← v.a,← v.d,← v.r,← v.fixed] at w
  have z := add_left_cancel w
  have e := v.outside
  have u : (x.E.L+x.D.L).card = (x.A.L+x.D.L).card := by
    rw [Multiset.card_add,Multiset.card_add]
    change x.E.m+x.D.m = x.A.m+x.D.m
    rw [v.h.t.row.last,v.h.t.row.fst,e]
  have y := Ridge.of_fare x.hp x.hp Site.to_good Site.to_good u z
  have p := x.hp
  by_contra h
  exact v.alt (Site.eq e (add_right_cancel (y.packet (by omega))).symm)

lemma large : x.B.size < x.D.size := by
  have h := infinite v.h.t
  have j := v.h.j
  have u : scheme (massAt x.A) (massAt x.B) (massAt x.C) (massAt x.D) (massAt x.E)
      (U^x.p) (U^x.q) =
      scheme (massAt x.E) (massAt x.C) (massAt x.B) (massAt x.D) (massAt x.A)
      (U^x.p) (U^x.q) := by
    simpa only [Patch.recipe,scheme,← j.p,← j.q,← j.r,← j.s,← v.r,← v.p,
      ← v.a,← v.b,← v.c,← v.d,← v.e] using h
  have m : massAt x.A ≠ massAt x.E := fun g => v.alt (mass_match v.outside g)
  have f := slope _ _ _ _ _ _ _ m (sub_ne_zero.mp (pin_free _ x.hp)).symm
    (pow_ne_zero _ pin_ne) (mulMass (by rw [v.outside,v.inside]) v.fixed) u
  have g := x.A.bound
  have w := v.h.t.row.fst
  exact above_left (by omega) x.hq f

lemma further : x.C.size < x.D.size := by
  have z := v.turn.large
  rw [← v.c,← v.d] at z
  exact z

end Switch

end Mirror

end Atlas
end LeafSplit
end

/- Bottom -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

open Avenue Dial
namespace Mirror


def lowMass (s : Site) := (2:FieldU)^s.w * (Spin.cuts (-1) U s.L)⁻¹

lemma low_tip (s : Site) : Tip (lowMass s) 0 ((2:ℚ)^s.w) := by
  simpa only [lowMass,U,mul_one] using (two_tip.pow s.w).mul
    (Tip.cuts s.good minusUnit).unit_inv

lemma low_inj {s t : Site} (a : s.w = t.w) (e : lowMass s = lowMass t) : s = t := by
  rw [lowMass,lowMass,a] at e
  have f := inv_injective (mul_left_cancel₀ (pow_ne_zero t.w nz2) e)
  exact Site.eq a (ratio_injective t.good s.good minusUnit (Tip.empty 0) (by norm_num)
    (by simp only [Jet.ratio,f]; simp [Spin.cuts]))

lemma low_prod {a b c d : Site} (f : a.w+b.w = c.w+d.w) (e : a.L+b.L = c.L+d.L) :
    lowMass a * lowMass b = lowMass c * lowMass d := by
  rw [lowMass,lowMass,lowMass,lowMass,mul_mul_mul_comm,
    mul_mul_mul_comm ((2:FieldU)^c.w)]
  simp only [← pow_add,← mul_inv,← Patch.cuts_add,f,e]

theorem finite (t : Contest G H k l x y) :
    (Patch.recipe lowMass (fun i => (U^i)⁻¹) x k).total =
    (Patch.recipe lowMass (fun i => (U^i)⁻¹) y l).total := by
  have a : Tip U 0 0 := by simpa only [U,pow_one] using Tip.raised (K:=ℚ) Nat.zero_lt_one
  refine Patch.identity (u:=U) (c:=-1) t ?_ ?_ (Coin.Tip_equal minusUnit Tip.one (by norm_num))
    pin_one pin_ne (Coin.Tip_equal a minusUnit (by norm_num))
  · intro s
    rw [lowMass,sub_neg_eq_add,one_add_one_eq_two,inv_pow,mul_mul_mul_comm,
      inv_mul_cancel₀ (pow_ne_zero _ nz2),mul_inv_cancel₀ (Tip.cuts s.good minusUnit).atOne,one_mul]
  intro j
  exact inv_mul_cancel₀ (pow_ne_zero j pin_ne)

lemma Switch.level (s : Switch G H x y) : x.A.w = x.C.w := by
  have h := finite s.h.t
  have j := s.h.j
  have u : scheme (lowMass x.A) (lowMass x.B) (lowMass x.C) (lowMass x.D) (lowMass x.E)
      (U^x.p)⁻¹ (U^x.q)⁻¹ =
      scheme (lowMass x.E) (lowMass x.C) (lowMass x.B) (lowMass x.D) (lowMass x.A)
      (U^x.p)⁻¹ (U^x.q)⁻¹ := by
    simpa only [Patch.recipe,scheme,← j.p,← j.q,← j.r,← j.s,← s.r,← s.p,
      ← s.a,← s.b,← s.c,← s.d,← s.e] using h
  have m : lowMass x.A ≠ lowMass x.E := fun g => s.alt (low_inj s.outside g)
  have z := slope _ _ _ _ _ _ _ m (sub_ne_zero.mp (inc_nonzero x.hp))
    (inv_ne_zero (pow_ne_zero _ pin_ne)) (low_prod (by rw [s.outside,s.inside]) s.fixed) u
  have f : lowMass x.D * U^x.q =
      lowMass x.B*lowMass x.C - lowMass x.A*lowMass x.B*(1-U^x.q) := by
    rw [z,add_mul,mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ pin_ne)]
    rw [mul_assoc _ (1-(U^x.q)⁻¹),sub_mul,inv_mul_cancel₀ (pow_ne_zero _ pin_ne)]
    ring
  have w := (low_tip x.D).mul (Tip.raised x.hq)
  rw [f,mul_zero] at w
  have g := ((low_tip x.B).mul (low_tip x.C)).minus
    (((low_tip x.A).mul (low_tip x.B)).mul (Tip.small x.hq))
  have e := g.unique w
  rw [mul_one,sub_eq_zero,mul_comm] at e
  have r := mul_right_cancel₀ (by positivity : (2:ℚ)^x.B.w ≠ 0) e
  exact (pow_right_strictMono₀ (show (1:ℚ)<2 by norm_num)).injective r.symm

end Mirror

end Atlas
end LeafSplit
end

/- Grove -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

open Avenue Dial
namespace Mirror


open Canopy

namespace Switch
variable (v : Switch G H x y)
include v

lemma whole_ok (μ : ℕ → R) :
    mom μ (whole μ x.A.L x.B.L x.C.L x.D.L x.E.L (x.q-1)) =
    mom μ (whole μ x.E.L x.C.L x.B.L x.D.L x.A.L (x.q-1)) := by
  have z := inventory μ v.h.t
  have j := v.h.j
  simpa only [Plan.pack,Five.tree,Canopy.draw,Canopy.whole,Canopy.branch,← j.p,← j.q,← j.r,← j.s,
    ← v.p,← v.r,v.unit_side,Nat.sub_self,grow,← v.a,← v.b,← v.c,← v.d,← v.e] using z

lemma squares (μ : ℕ → R) :
    mom μ (fan μ x.A.L)*mom μ (fan μ x.B.L) =
    mom μ (fan μ x.E.L)*mom μ (fan μ x.C.L) := by
  have f := congrArg Multiset.sum v.fixed
  rw [Multiset.sum_add,Multiset.sum_add] at f
  have a := v.large
  have b := v.further
  unfold Site.size at a b
  exact closed_product μ v.fixed (by omega) (by omega) v.whole_ok

lemma nil (u t : R) (h : t*t = 0) :
    t * (steps u (raiseArms x.A.L)+steps u (raiseArms x.B.L)) =
    t * (steps u (raiseArms x.E.L)+steps u (raiseArms x.C.L)) := by
  have w := v.squares (costsAt u t)
  rw [joint_trade u h,joint_trade u h,v.fixed,add_right_inj] at w
  exact w

open TrivSqZeroExt DualNumber

lemma united (z : K) :
    steps z (raiseArms x.A.L)+steps z (raiseArms x.B.L) =
    steps z (raiseArms x.E.L)+steps z (raiseArms x.C.L) := by
  have w := v.nil (inlHom K K z) ε eps_mul_eps
  rw [← map_steps,← map_steps,← map_steps,← map_steps,← map_add,← map_add] at w
  have m := congrArg TrivSqZeroExt.snd w
  simpa only [DualNumber.snd_mul,fst_eps,snd_eps,zero_mul,one_mul,zero_add,
    inlHom_apply,fst_inl] using m

end Switch

end Mirror

end Atlas
end LeafSplit
end

/- Spring -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

open Avenue Dial
namespace Mirror


open Canopy

lemma pad (n : ℕ) (L : Block) (h : TwigTree.good L) :
    TwigTree.good (raiseArms L+Multiset.replicate n 1) ∧
    (raiseArms L+Multiset.replicate n 1).count 1 = n ∧
    steps U (raiseArms L+Multiset.replicate n 1) = steps U (raiseArms L) := by
  have g : TwigTree.good (raiseArms L) := by
    intro i w
    obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp w
    omega
  have c : (raiseArms L).count 1 = 0 := by
    apply Multiset.count_eq_zero_of_notMem
    intro w
    obtain ⟨j,hj,u⟩ := Multiset.mem_map.mp w
    have := h j hj
    omega
  induction n with
  | zero => simp only [Multiset.replicate_zero,add_zero]; exact ⟨g,c,trivial⟩
  | succ n ih =>
    rw [Multiset.replicate_succ,Multiset.add_cons]
    refine ⟨?_,?_,?_⟩
    · intro i p
      rcases Multiset.mem_cons.mp p with rfl|r
      · exact Nat.one_pos
      exact ih.1 _ r
    · rw [Multiset.count_cons_self,ih.2.1]
    rw [steps_cons,ih.2.2]
    simp [geo]

lemma identify {L M : Block} (h : TwigTree.good L) (g : TwigTree.good M)
    (r : steps U (raiseArms L) = steps U (raiseArms M)) : L = M := by
  obtain ⟨a,b,c⟩ := pad M.card L h
  obtain ⟨d,e,f⟩ := pad L.card M g
  have t := steps_injective (K:=ℚ) a d (by simp [raiseArms,add_comm]) (c.trans (r.trans f.symm))
  rw [t,e] at b
  rw [b] at t
  exact Multiset.map_injective Nat.succ_injective (add_right_cancel t)

end Mirror

end Atlas
end LeafSplit
end

/- NoSwitch -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

open Avenue Dial
namespace Mirror


open Canopy

theorem Switch.ruled (v : Switch G H x y) : False := by
  have t := v.united U
  have f : steps U (raiseArms x.A.L)*steps U (raiseArms x.B.L) =
      steps U (raiseArms x.E.L)*steps U (raiseArms x.C.L) := by
    rw [← steps_add,← steps_add]
    unfold raiseArms
    rw [← Multiset.map_add,← Multiset.map_add,v.fixed]
  rcases Coin.Gauge.twins t f with ⟨a,_⟩|⟨a,_⟩
  · exact v.alt (Site.eq v.outside (identify x.A.good x.E.good a))
  have m : x.A.m = x.C.m := congrArg Multiset.card (identify x.A.good x.C.good a)
  rw [v.h.t.row.fst,v.h.t.row.mid.2.1,v.level] at m
  omega

end Mirror

end Atlas
end LeafSplit
end

/- Criss -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

open Coin
namespace Panel

open Avenue Patch Dial

variable (h : Panel G H .path x y)
include h


lemma displaced (a : x.A = y.E) (e : x.E = y.A)
    (b : x.B.w < x.D.w) (f : x.B ≠ y.B) :
    x.B.w = x.C.w ∧ x.B.L+x.C.L = y.B.L+y.C.L ∧ x.D = y.D := by
  have g := h.bags x.B.w
  simp only [byWeight,a,e,← h.w.b,← h.w.c,← h.w.d,assign_eq,
    assign_ne b.ne.symm,add_zero,zero_add] at g
  have s : x.B.L + assign x.B.w x.C.w x.C.L = y.B.L + assign x.B.w x.C.w y.C.L := by
    apply Multiset.ext.mpr
    intro i
    have u := congrArg (Multiset.count i) g
    simp only [Multiset.count_add] at u ⊢
    omega
  by_cases c : x.C.w = x.B.w
  · rw [c,assign_eq,assign_eq] at s
    refine ⟨c.symm,s,Site.eq h.w.d ?_⟩
    apply Multiset.ext.mpr
    intro i
    have u := congrArg (Multiset.count i) h.t.arms
    have z := congrArg (Multiset.count i) s
    simp only [Plan.arms,a,e,Multiset.count_add] at u z
    omega
  rw [assign_ne c,assign_ne c,add_zero,add_zero] at s
  exact (f (Site.eq h.w.b s)).elim

lemma byClose (p : x.p = x.s) (a : x.A = y.E) (e : x.E = y.A)
    {u z : K} (g : OpenAt u z) (b : x.B.w = x.C.w) (d : x.B.w < x.D.w) :
    intens u z x.B (x.p ::ₘ x.q ::ₘ 0) + intens u z x.C (x.q ::ₘ x.r ::ₘ 0) =
    intens u z y.B (x.p ::ₘ x.q ::ₘ 0) + intens u z y.C (x.q ::ₘ x.r ::ₘ 0) := by
  let m : Mask := ⟨false,true,true,true,false⟩
  have j : Allowed m x x.B.w := ⟨by simp [m],fun _ => le_rfl,fun _ => b.le,
    fun _ => d.le,by simp [m]⟩
  have s : board (onset u z) x .path m = board (onset u z) y .path m := by
    simp only [board,m,Coin.mix,wing,Coin.rest,colors,seats,links,hold,ite_true,
      Bool.false_eq_true,ite_false,mul_zero,zero_mul,add_zero,← h.j.p,← h.j.q,← h.j.r,← h.j.s,p,a,e]
    ring
  have w := g.read h.t j (h.issue j) s
  simp only [Coin.response,Coin.mass,Coin.watch,Coin.listen,Coin.weights,shades,seats,m,
    Bool.false_eq_true,ite_true,ite_false,add_zero,zero_add,← h.j.p,← h.j.q,← h.j.r,← h.j.s,
    ← h.w.b,← h.w.d,← h.w.c,← b,assign_eq,assign_ne d.ne.symm] at w
  exact w

end Panel

end Atlas
end LeafSplit
end

/- Immobile -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

open Coin
namespace Panel

open Avenue Patch Dial

variable (h : Panel G H .path x y)
include h


lemma outer_swap (a : x.A = y.E) (e : x.E = y.A)
    (m : x.A.w = x.E.w) (p : x.p = x.s) (b : x.B.w < x.D.w) : x.A = x.E := by
  have r := h.left_union ((h.frame m p).packet (.inr ⟨a,e⟩)) (by omega)
  by_contra alt
  have f : x.B ≠ y.B := by
    intro v
    rw [v,← e] at r
    exact alt (Site.eq m (add_right_cancel r))
  obtain ⟨c,g,d⟩ := h.displaced a e b f
  rcases Gauge.paired (Gauge.two_roads x.hp x.hq) (Gauge.two_roads x.hq x.hr) h.w.b h.w.c
      g c (h.byClose p a e Gauge.valid c b) with u|⟨v,w,j⟩
  · exact f u.1
  rw [← e,← w] at r
  exact (show Mirror.Switch G H x y from
    ⟨h,a,v,w,d,e,p,Gauge.dual_road j,r,alt⟩).ruled

theorem unordered (m : x.A.w = x.E.w) (p : x.p = x.s) (r : EndsSame x y) :
    Nonempty (G ≃g H) := by
  rcases r with ⟨a,e⟩|⟨a,e⟩
  · exact h.two_ends a e
  rcases lt_trichotomy x.B.w x.D.w with b|b|b
  · have u := h.outer_swap a e m p b
    exact h.two_ends (u.trans e) (u.symm.trans a)
  · exact h.unordered_square m b p (.inr ⟨a,e⟩)
  have u : x.E = x.A := h.reverse.outer_swap e a m.symm p.symm b
  exact h.two_ends (u.symm.trans e) (u.trans a)

end Panel

end Atlas
end LeafSplit
end

/- Counterweight -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

namespace Avenue
open Patch

open Dial


lemma slope_vs_chase {A E D L M : Block} {p q : ℕ} (ha : TwigTree.good A)
    (he : TwigTree.good E) (hl : TwigTree.good L) (hm : TwigTree.good M) (hd : TwigTree.good D)
    (hp : 0 < p) (hq : 0 < q) (r : base A+base E = base L+base M)
    (s : (derivative A - derivative L - (derivative M - derivative E)) * ((U^p)⁻¹-1) =
      ((base A - base L)*base D) * ((U^p)⁻¹*((U^q)⁻¹-1))) : A = L := by
  by_contra n
  obtain ⟨j,g⟩ := first_of_ne n
  have t := base_delta ha hl g.prev
  have e : base A - base L = base M - base E := by linear_combination r
  have u := transfer ha hl t g.coef
  have k := (t.mul (base_tip hd)).times
    (((Tip.degree (K:=ℚ) p).inv one_ne_zero).times (shift_spot hq))
  rw [e] at t
  have v := (u.minus (transfer hm he t g.coef)).times (shift_spot hp)
  rw [s] at v
  simp only [inv_one,mul_one] at k
  exact g.coef (k.unique (v.down (by omega)))

theorem at_rise (x : Plan) (a : x.A.w = x.E.w) (p : x.p = x.s)
    (l : 1 < x.A.w) (b : x.B.w = 1) (d : 1 < x.D.w) :
    coeff (x.A.w+1) (drop U x .path) =
      coeff (x.A.w+1) (1 : FieldU⟦X⟧) + -derivative x.A.L * ((U^x.p)⁻¹-1) +
        -derivative x.E.L * ((U^x.p)⁻¹-1) +
        base x.A.L * base x.B.L * ((U^x.p)⁻¹*((U^x.q)⁻¹-1)) := by
  rw [← b,first_actual U x (by omega) (by omega),strike_tail x.A (by omega),
    strike_tail x.E (by omega),← p,chase_fact,base_add]

lemma Plateau.rise (f : Plateau x y) (h : Panel G H .path x y)
    (l : 1 < x.A.w) (b : x.B.w = 1) (d : 1 < x.D.w) : x.A = y.A := by
  have t := h.t
  have g := h.frame f.w f.p
  have r := f.w
  have z := at_strip f.reads (by omega)
    (by rw [← h.w.a,← h.w.b,← h.w.e,← h.w.d]; omega) (by rw [h.w.a,h.w.b])
  rw [strip,strip,f.a,h.j.p] at z
  have m := Panel.one_length (t.row.mid.1.trans b)
    (t.col.mid.1.trans (h.w.b.symm.trans b)) (by omega)
  have k := congrArg (coeff (x.A.w+1)) (series (u:=U) t pin_free pin_ne)
  rw [at_rise x f.w f.p l b d,h.w.a,at_rise y g.turn.a g.turn.ps
    (by rw [← h.w.a]; exact l) (h.w.b.symm.trans b) (by rw [← h.w.d]; exact d),
    ← h.j.p,← h.j.q,m] at k
  apply Site.eq h.w.a
  apply slope_vs_chase x.A.good x.E.good y.A.good y.E.good y.B.good
    x.hp x.hq (g.bases t)
  linear_combination -k
end Avenue


end Atlas
end LeafSplit
end

/- EvenEnds -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

open Coin
namespace Panel

open Avenue Patch Dial

variable (h : Panel G H .path x y)
include h


lemma rise_done (f : Plateau x y) (a : 1 < x.A.w) (b : x.B.w = 1) (d : 1 < x.D.w) :
    Nonempty (G ≃g H) := by
  have g := f.rise h a b d
  have z := (h.frame f.w f.p).bases h.t
  rw [g] at z
  exact h.two_ends g (Site.eq h.w.e (base_unique x.E.good y.E.good (add_left_cancel z)))

theorem even_ends (m : x.A.w = x.E.w) : Nonempty (G ≃g H) := by
  by_cases p : x.p = x.s
  · have g := h.frame m p
    rcases eq_or_lt_of_le (show 1 ≤ x.A.w from x.A.pos) with a|a
    · exact h.unordered m p (g.doubles h.t a.symm)
    rcases g.aligned h.t h.j with e|f
    · exact h.unordered m p e
    rcases eq_or_lt_of_le (show 1 ≤ x.B.w from x.B.pos) with b|b <;>
      rcases eq_or_lt_of_le (show 1 ≤ x.D.w from x.D.pos) with d|d
    · exact h.thin_both f a b.symm d.symm
    · exact h.rise_done f a b.symm d
    · exact h.reverse.rise_done f.reverse (a.trans_eq m) d.symm b
    exact h.unordered m p (g.slow h.t b d)
  obtain ⟨a,e⟩ := equal_packets h.t m h.w.a (m.trans h.w.e) h.j.p h.j.s p
  exact h.two_ends a e

end Panel

end Atlas
end LeafSplit
end
