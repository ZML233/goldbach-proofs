import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part44
import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part33
import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part35
import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part16

/- GleamFinish -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Cubic
open Probe Jet

variable {u v a b : Bundle} {x y : Code}

def other (d : Base) (u v : Bundle) := (d-u.mask U)*(d-v.mask U)

lemma other_eq (d : Base) (g : u.raw ::ₘ v.raw ::ₘ 0=a.raw ::ₘ b.raw ::ₘ 0) :
    other d u v=other d a b := by
  rcases Counts.twin g with ⟨i,j⟩|⟨i,j⟩
  · rw [other,other,mask_eq U i,mask_eq U j]
  rw [other,other,mask_eq U i,mask_eq U j,mul_comm]

lemma other_ne (h : u.raw≠a.raw) (g : u.raw≠b.raw) :
    other (u.mask U) a b≠0 :=
  mul_ne_zero (sub_ne_zero.mpr (fun k => h (mask_raw k)))
    (sub_ne_zero.mpr (fun k => g (mask_raw k)))

lemma at_long (x : Code) :
    x.band U (x.z.mask U) =
      U^x.s * (1-U*U^x.h) * (x.z.mask U-1) * (x.z.color U*other (x.z.mask U) x.a x.b) := by
  unfold Code.band other
  ring

lemma at_left (x : Code) :
    x.band U (x.a.mask U) =
      U^x.p * (x.a.mask U-(1-U*U^x.h)) * (x.a.color U*other (x.a.mask U) x.b x.z) := by
  unfold Code.band other
  ring

lemma at_right (x : Code) :
    x.band U (x.b.mask U) =
      U^x.q * (x.b.mask U-(1-U*U^x.h)) * (x.b.color U*other (x.b.mask U) x.a x.z) := by
  unfold Code.band other
  ring

lemma elbow_ne (i : ℕ) : 1-U*U^i ≠ 0 := by
  rw [← pow_succ']
  exact pin_free _ (by omega)

lemma at_elbow (x : Code) :
    x.band U (1-U*U^x.h) = U^x.s * ((1-U*U^x.h-1)*(1-U*U^x.h)*x.z.color U*
      other (1-U*U^x.h) x.a x.b) := by
  unfold Code.band other
  ring

def Profile (x y : Code) : Prop :=
  x.h=y.h ∧
  x.a.raw ::ₘ x.b.raw ::ₘ x.z.raw ::ₘ 0=y.a.raw ::ₘ y.b.raw ::ₘ y.z.raw ::ₘ 0 ∧
  ∀ d : Base, d≠0 → x.band U d = y.band U d

lemma Profile.turn (h : Profile x y) : Profile y x :=
  ⟨h.1.symm,h.2.1.symm,fun _ g => (h.2.2 _ g).symm⟩

lemma solo (h : Profile x y) (a : x.z.raw≠x.a.raw) (b : x.z.raw≠x.b.raw) :
    x.z.raw=y.z.raw := by
  have p := h.2.1
  have q : x.z.raw ::ₘ x.a.raw ::ₘ x.b.raw ::ₘ 0=y.a.raw ::ₘ y.b.raw ::ₘ y.z.raw ::ₘ 0 :=
    by simpa only [Multiset.cons_swap] using p
  have j := (h.2.2 _ (mask_ne x.z)).symm
  rw [at_long] at j
  have m := mul_ne_zero (color_ne x.z) (other_ne a b)
  rcases Counts.pick3 q with ⟨i,l⟩|⟨i,l⟩|⟨i,_⟩
  · have d := at_left y
    rw [← mask_eq U i,← h.1,← color_eq i,← other_eq _ l] at d
    rw [d] at j
    exact False.elim (no_move _ _ _ _ (mul_right_cancel₀ m j))
  · have d := at_right y
    rw [← mask_eq U i,← h.1,← color_eq i,← other_eq _ l] at d
    rw [d] at j
    exact False.elim (no_move _ _ _ _ (mul_right_cancel₀ m j))
  exact i

lemma unique {A B E L M N : Block} (z : A ::ₘ B ::ₘ E ::ₘ 0=L ::ₘ M ::ₘ N ::ₘ 0)
    (g : E≠N) : (E≠A ∧ E≠B) ∨ (N≠L ∧ N≠M) := by
  rcases Counts.triple z with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> grind

lemma long (h : Profile x y) : x.z.raw=y.z.raw := by
  by_contra g
  rcases unique h.2.1 g with ⟨a,b⟩|⟨a,b⟩
  · exact g (solo h a b)
  exact g (solo h.turn a b).symm

lemma gap (h : Profile x y) : x.s=y.s := by
  have g := long h
  have p := h.2.1
  have q : x.a.raw ::ₘ x.b.raw ::ₘ 0=y.a.raw ::ₘ y.b.raw ::ₘ 0 := by
    rw [g] at p
    apply (Multiset.cons_inj_right y.z.raw).mp
    simpa only [Multiset.cons_swap] using p
  have m := h.2.2 _ (elbow_ne x.h)
  rw [at_elbow,h.1,at_elbow,color_eq g,other_eq _ q] at m
  have u : 1-U*U^y.h-1 ≠ 0 := by
    rw [sub_right_comm,sub_self,zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero pin_ne (pow_ne_zero _ pin_ne))
  have o : other (1-U*U^y.h) y.a y.b≠0 :=
    mul_ne_zero (sub_ne_zero.mpr (mask_elbow _ _).symm)
      (sub_ne_zero.mpr (mask_elbow _ _).symm)
  have e := mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero u (elbow_ne _))
    (color_ne _)) o) m
  by_contra z
  exact Probe.pow_ne z e

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {v w : Plan}

theorem finish (t : Contest G H .fork .fork v w) (a : Fork.Stub v) (b : Fork.Stub w)
    (c : v.C.w=1) (d : w.C.w=1) (e : v.D.size=w.D.size)
    (f : v.E.size+v.r+v.s=w.E.size+w.r+w.s) : v.r=w.r ∧ v.s=w.s := by
  obtain ⟨x,y,h,k,m⟩ := encode t a b c d
  simp only [Site.size,h.h,k.h,Multiset.sum_cons,Multiset.sum_zero] at e
  have u : x.h=y.h := by omega
  have r : Profile x y :=
    ⟨u,short_packets m u,fun l z => compare_at m U l pin_ne pin_free.one z⟩
  have s := gap r
  have l : x.z.legs=y.z.legs := by rw [← x.z.raw_eq,← y.z.raw_eq,long r]
  rw [h.s,k.s,s] at f ⊢
  simp only [Site.size,h.z,k.z,l] at f
  omega

end Cubic
namespace Fork
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}

theorem middle_gaps (t : Contest G H .fork .fork x y) (w : Weights x y)
    (b : x.B.w=x.A.w) : x.r=y.r ∧ x.s=y.s := by
  rcases aligned t w b with p|⟨a,h,c,d,e,f⟩
  · exact p
  exact Cubic.finish t a h c d e f

theorem roads (t : Contest G H .fork .fork x y) (w : Weights x y) :
    Joint x y ∨ (x.A.w=x.B.w ∧ Joint x y.swap) := by
  by_cases h : x.A.w=x.B.w
  swap
  · exact Or.inl (unequal t w h)
  obtain ⟨r,s⟩ := middle_gaps t w h.symm
  have z := tail3 t r
  rw [s] at z
  have p : x.p ::ₘ x.q ::ₘ 0=y.p ::ₘ y.q ::ₘ 0 := by
    apply (Multiset.cons_inj_right y.s).mp
    simpa only [Multiset.cons_swap] using z
  rcases Counts.twin p with ⟨a,b⟩|⟨a,b⟩
  · exact Or.inl ⟨a,b,r,s⟩
  exact Or.inr ⟨h,⟨a,b,r,s⟩⟩

end Fork

end LeafSplit.Atlas.Gleam
end

/- ThreeMoments -/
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

namespace Dial

variable {L M A₁ A₂ B₁ B₂ : Block} {j d : ℕ}


lemma coeff_two (P Q : R⟦X⟧) :
    coeff 2 (P*Q) = (constantCoeff P)*coeff 2 Q + coeff 1 P * coeff 1 Q +
      coeff 2 P * constantCoeff Q := by
  have s : Finset.HasAntidiagonal.antidiagonal (2:ℕ) = {(0,2),(1,1),(2,0)} := by decide
  rw [coeff_mul,s]
  simp only [Finset.sum_insert (by decide : (0,2) ∉ ({(1,1),(2,0)} : Finset (ℕ × ℕ))),
    Finset.sum_insert (by decide : (1,1) ∉ ({(2,0)} : Finset (ℕ × ℕ))),Finset.sum_singleton,
    coeff_zero_eq_constantCoeff,add_assoc]

lemma coeff_three (P Q : R⟦X⟧) :
    coeff 3 (P*Q) = (constantCoeff P)*coeff 3 Q + coeff 1 P * coeff 2 Q +
      coeff 2 P * coeff 1 Q + coeff 3 P * constantCoeff Q := by
  have s : Finset.HasAntidiagonal.antidiagonal (3:ℕ) = {(0,3),(1,2),(2,1),(3,0)} := by decide
  rw [coeff_mul,s]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,coeff_zero_eq_constantCoeff,add_assoc]

lemma sample_pair (a b c : Block) :
    coeff 2 (samples a * samples b * samples c) =
    coeff 2 (samples a + samples b + samples c) +
    (speed a * speed b + speed a * speed c + speed b * speed c) := by
  simp only [coeff_two,coeff_one_mul,map_add,map_mul,(samples_rate _).1,(samples_rate _).2]
  ring

lemma sample_triple (a b c : Block) :
    coeff 3 (samples a * samples b * samples c) =
    coeff 3 (samples a + samples b + samples c) -
     (speed a + speed b + speed c)*coeff 2 (samples a + samples b + samples c) +
     coeff 2 (C (speed a)*samples a + C (speed b)*samples b + C (speed c)*samples c) -
     speed a * speed b * speed c := by
  simp only [map_add,coeff_C_mul,coeff_three,coeff_two,coeff_one_mul,map_mul,
    (samples_rate _).1,(samples_rate _).2]
  ring

lemma speed_add (a b : Block) : speed (a+b) = speed a + speed b :=
  by simp only [speed,Multiset.map_add,Multiset.sum_add]
end Dial


end Atlas
end LeafSplit
end

/- TripleSpeed -/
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

namespace Dial

variable {L M A₁ A₂ B₁ B₂ : Block} {j d : ℕ}


lemma match_pair {a b c d : Block} (i : TwigTree.good a) (j : TwigTree.good b)
    (k : TwigTree.good c) (l : TwigTree.good d)
    (e : speed a+speed b=speed c+speed d) (s : speed a*speed b=speed c*speed d) :
    a ::ₘ b ::ₘ (0:Multiset Block) = c ::ₘ d ::ₘ 0 := by
  rcases Coin.Gauge.twins e s with ⟨m,n⟩|⟨m,n⟩
  · rw [speed_unique i k m,speed_unique j l n]
  rw [speed_unique i l m,speed_unique j k n,Multiset.cons_swap]

lemma first_two {a b c d e : Block} (j : TwigTree.good b)
    (k : TwigTree.good c) (l : TwigTree.good d) (m : TwigTree.good e)
    (u : speed a + speed b + speed c = speed a + speed d + speed e)
    (v : speed a * speed b + speed a * speed c + speed b * speed c =
      speed a * speed d + speed a * speed e + speed d * speed e) :
    a ::ₘ b ::ₘ c ::ₘ (0:Multiset Block) = a ::ₘ d ::ₘ e ::ₘ 0 := by
  rw [Multiset.cons_inj_right]
  exact match_pair j k l m (by linear_combination u) (by linear_combination v - speed a*u)

variable {A B C₀ D E F : Block}

set_option maxHeartbeats 1100000 in
theorem recover_three (ha : TwigTree.good A) (hb : TwigTree.good B)
    (hc : TwigTree.good C₀) (hd : TwigTree.good D) (he : TwigTree.good E) (hf : TwigTree.good F)
    (u : A+B+C₀=D+E+F)
    (r : trial A+trial B+trial C₀ = trial D+trial E+trial F)
    (s : massTrial A+massTrial B+massTrial C₀ = massTrial D+massTrial E+massTrial F) :
    A ::ₘ B ::ₘ C₀ ::ₘ (0:Multiset Block) = D ::ₘ E ::ₘ F ::ₘ 0 := by
  have p := congrArg samples u
  have q := congrArg speed u
  simp only [samples_add] at p
  simp only [speed_add] at q
  rw [← lift_samples ha,← lift_samples hb,← lift_samples hc,← lift_samples hd,
    ← lift_samples he,← lift_samples hf,← map_add,← map_add,← map_add,← map_add] at r
  rw [← lift_weighted ha,← lift_weighted hb,← lift_weighted hc,← lift_weighted hd,
    ← lift_weighted he,← lift_weighted hf,← map_add,← map_add,← map_add,← map_add] at s
  have a := congrArg (coeff 2) p
  have b := congrArg (coeff 3) p
  rw [sample_pair,sample_pair,embed r,add_right_inj] at a
  rw [sample_triple,sample_triple,embed r,embed s,q,sub_right_inj] at b
  have f : (speed A-speed D)*(speed A-speed E)*(speed A-speed F) = 0 := by
    linear_combination speed A^2*q-speed A*a+b
  rcases mul_eq_zero.mp f with m|m
  · rcases mul_eq_zero.mp m with n|n
    · have g := speed_unique ha hd (sub_eq_zero.mp n)
      subst D
      exact first_two hb hc he hf q a
    have g := speed_unique ha he (sub_eq_zero.mp n)
    subst E
    rw [Multiset.cons_swap D A]
    apply first_two hb hc hd hf
    · linear_combination q
    · linear_combination a
  have g := speed_unique ha hf (sub_eq_zero.mp m)
  subst F
  rw [Multiset.cons_swap E A,Multiset.cons_swap D A]
  apply first_two hb hc hd he
  · linear_combination q
  · linear_combination a
end Dial


end Atlas
end LeafSplit
end

/- GleamPackets -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Slope
open Jet Coin Probe Beacon Layers Patch

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan} {w g r : ℕ}

def Align (x y : Plan) := x.A.L ::ₘ x.B.L ::ₘ x.E.L ::ₘ 0 =
  y.A.L ::ₘ y.B.L ::ₘ y.E.L ::ₘ 0

def Bundle (x y : Plan) := x.A.L+x.B.L+x.E.L=y.A.L+y.B.L+y.E.L

lemma combine (t : Contest G H .fork .fork x y) (c : x.C=y.C) (d : x.D=y.D) :
    Bundle x y := by
  have e := t.arms
  simp only [Plan.arms,c,d] at e
  apply add_right_cancel (show x.A.L+x.B.L+x.E.L+(y.C.L+y.D.L) =
      y.A.L+y.B.L+y.E.L+(y.C.L+y.D.L) from ?_)
  exact Eq.trans (by ac_rfl) (e.trans (by ac_rfl))

lemma High.combine (h : Panel G H .fork x y) (a : High x w g r) (b : High y w g r) :
    Bundle x y := by
  have e := h.bags w
  simp only [byWeight,a.a,a.b,a.e,b.a,b.b,b.e,assign_eq,
    assign_ne a.c.ne.symm,assign_ne a.d.ne.symm,assign_ne b.c.ne.symm,
    assign_ne b.d.ne.symm,add_zero] at e
  exact e

lemma all_ends (h : Panel G H .fork x y) (a : Group x w g r) (b : Group y w g r) :
    sum Dial.base x=sum Dial.base y := by
  have j := x.A.pos
  have z := x.D.pos
  have m := a.a
  have k := a.b
  have l := a.e
  have e := Fork.Separate.scan h.t h.w (j:=w) (by omega) (by omega) (by omega) (by omega)
  dsimp only at e
  rw [strike_at _ a.a.ge,strike_at _ a.b.ge,strike_at _ a.e.ge,
    strike_at _ b.a.ge,strike_at _ b.b.ge,strike_at _ b.e.ge] at e
  simp only [a.a,a.b,a.e,b.a,b.b,b.e,a.p,a.q,a.s,b.p,b.q,b.s,assign_eq,
    lead,← add_mul] at e
  have n : (U^g)⁻¹-1≠0 := by
    rw [sub_ne_zero,ne_eq,inv_eq_one]
    exact (sub_ne_zero.mp (pin_free g a.gpos)).symm
  exact mul_right_cancel₀ n e

open Plot Avenue in
lemma count_row (a : Group x 1 g r) (f : ℕ → ℤ) (N : ℕ) :
    Plot.trace (Avenue.pay 1 f) N x.total (x.limbs .fork) =
      f x.A.size+f x.B.size+f x.E.size := by
  have := x.C.pos
  have := x.D.pos
  have := a.a
  have := a.b
  have := a.e
  simp (disch := omega) only [Plot.trace,Plan.limbs,Plan.total,a.a,a.b,a.e,
    Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,
    twig_row,twin_row,assign_eq,add_zero,← add_assoc]

lemma light (h : Panel G H .fork x y) (a : Group x 1 g r) (b : Group y 1 g r)
    (u : Bundle x y) : Align x y := by
  have m := h.t.row
  have l := h.t.col
  refine Weave.recover x.A.good x.B.good x.E.good y.A.good y.B.good y.E.good
    (m.fst.trans (by rw [a.a])) (m.mid.1.trans (by rw [a.b])) (m.last.trans (by rw [a.e]))
    (l.fst.trans (by rw [b.a])) (l.mid.1.trans (by rw [b.b])) (l.last.trans (by rw [b.e]))
    u ?_ (all_ends h a b)
  intro f
  have z := Plot.invariant (Avenue.pay 1 f) h.t
  rw [count_row a,h.t.total,count_row b] at z
  exact z

lemma oneEnd (h : Panel G H .fork x y) (a : Group x w g r) (b : Group y w g r)
    (u : Bundle x y) (z : x.E=y.E) : Align x y := by
  have e := all_ends h a b
  unfold Bundle at u
  unfold sum at e
  rw [z] at u e
  have q := congrArg Dial.base (add_right_cancel u)
  rw [Dial.base_add,Dial.base_add] at q
  unfold Align
  rw [z]
  rcases Probe.roots (add_right_cancel e) q with ⟨j,k⟩|⟨j,k⟩
  · rw [Dial.base_unique x.A.good y.A.good j,Dial.base_unique x.B.good y.B.good k]
  rw [Dial.base_unique x.A.good y.B.good j,Dial.base_unique x.B.good y.A.good k,
    Multiset.cons_swap y.B.L y.A.L]

lemma byTrial (u : Bundle x y)
    (a : paint V (near 1) x=paint V (near 1) y)
    (k : sum (scaled V (near 1)) x=sum (scaled V (near 1)) y) :
    Align x y := by
  simp only [sum,trial] at k
  exact Dial.recover_three x.A.good x.B.good x.E.good y.A.good y.B.good y.E.good u a k

lemma finished (h : Panel G H .fork x y) (a : Group x w g r) (b : Group y w g r)
    (c : x.C=y.C) (d : x.D=y.D) : Align x y := by
  have u := combine h.t c d
  have z := x.A.pos
  have e := a.a
  by_cases l : w=1
  · rw [l] at a b
    exact light h a b u
  have m : 1<w := by omega
  by_cases p : x.C.w=1 ∨ x.D.w=1
  · exact oneEnd h a b u (fixLong h.t a b c d m p)
  push Not at p
  obtain ⟨j,k⟩ := fixed h.t a b c d m (valid 1)
  simp only [surge,flash,← c,← d,ite_eq_right p.1,ite_eq_right p.2,mul_zero,add_zero] at k
  exact byTrial u j (mul_left_cancel₀ (neg_ne_zero.mpr (sub_ne_zero.mpr (valid 1).co.symm)) k)

lemma merge_left (t : Contest G H .fork .fork x y) (u : Bundle x y) :
    x.C.L+x.D.L=y.C.L+y.D.L := by
  have v := t.arms
  unfold Plan.arms at v
  have e : x.A.L+x.B.L+x.E.L+(x.C.L+x.D.L) = y.A.L+y.B.L+y.E.L+(y.C.L+y.D.L) :=
    Eq.trans (by ac_rfl) (v.trans (by ac_rfl))
  unfold Bundle at u
  rw [u] at e
  exact add_left_cancel e

lemma advanced (h : Panel G H .fork x y) (a : High x w g r) (b : High y w g r)
    (cd : x.C.w=x.D.w) : Align x y := by
  have u := a.combine h b
  have z := x.A.pos
  have e := a.a
  have j := a.c
  have m := h.w.c
  have n := h.w.d
  by_cases l : w=1
  · rw [l] at a b
    exact light h a.toGroup b.toGroup u
  have k : 1<w := by omega
  by_cases p : x.C.w=w+1
  · have c := fixCenter h.t a b k p (by omega) (by omega) (by omega)
    have v := merge_left h.t u
    rw [c] at v
    exact finished h a.toGroup b.toGroup c (Site.eq n (add_left_cancel v))
  obtain ⟨i,f⟩ := higher h.t a b k (valid 1)
  simp only [stripe,middleTerm,pulse,← m,← n,← cd,ite_eq_right p,zero_add] at f
  exact byTrial u i (mul_left_cancel₀ (neg_ne_zero.mpr (sub_ne_zero.mpr (valid 1).co.symm))
    (mul_left_cancel₀ (glow_ne (valid 1) a.gpos) f))

end Slope

end LeafSplit.Atlas.Gleam
end

/- GleamAlign -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Fork
open Jet Coin Probe Beacon Layers

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}

def Tokens (x : Plan) : Multiset (Site × ℕ) :=
  (x.A,x.p) ::ₘ (x.B,x.q) ::ₘ (x.E,x.s) ::ₘ 0

def Same (x y : Plan) := Tokens x=Tokens y

lemma Same.matched (s : Same x y) : Matched x y := by
  intro K k F
  have j := congrArg (fun L : Multiset (Site × ℕ) => (L.map (fun z => F z.1 z.2)).prod)
    (show Tokens x=Tokens y from s)
  simpa only [Tokens,Multiset.map_cons,Multiset.map_zero,Multiset.prod_cons,Multiset.prod_zero,
    mul_one,← mul_assoc] using j

lemma Same.bags (s : Same x y) : Slope.Bundle x y := by
  have j := congrArg (fun L : Multiset (Site × ℕ) => (L.map (fun z => z.1.L)).sum)
    (show Tokens x=Tokens y from s)
  simpa only [Slope.Bundle,Tokens,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,
    Multiset.sum_zero,add_zero,← add_assoc] using j

lemma Same.middle (s : Same x y) (h : Panel G H .fork x y) : x.C=y.C ∧ x.D=y.D := by
  have u := Slope.merge_left h.t s.bags
  by_cases c : x.C.w=x.D.w
  · have e := s.matched.read (valid 0) h.t h.w c
    rw [← h.j.p,← h.j.q,← h.j.r,← h.j.s] at e
    have f (v z : Site) := (three_tip v x.hp x.hq x.hr).plus_left
      (pair_tip z x.hr x.hs) (by decide)
    have p := f x.C x.D
    unfold current at p
    rw [e] at p
    have d := Site.eq h.w.d (head_eq (pair_good x.hr x.hs) (p.unique (f y.C y.D)))
    rw [d] at u
    exact ⟨Site.eq h.w.c (add_right_cancel u),d⟩
  have j := congrArg (fun L : Multiset (Site × ℕ) =>
    (L.map (fun z => assign x.C.w z.1.w z.1.L)).sum) (show Tokens x=Tokens y from s)
  simp only [Tokens,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero, add_zero,← add_assoc] at j
  have m := h.bags x.C.w
  simp only [byWeight,← h.w.d,← h.w.c,assign_eq,assign_ne (Ne.symm c),add_zero, add_right_comm _ x.C.L,add_right_comm _ y.C.L,j] at m
  have z := Site.eq h.w.c (add_left_cancel m)
  rw [z] at u
  exact ⟨z,Site.eq h.w.d (add_left_cancel u)⟩

open Gauge in
lemma across (t : Contest G H .fork .fork x y) (j : Joint x y)
    (a : x.A=y.E) (b : x.B=y.B) (c : x.C=y.C) (d : x.D=y.D) (e : x.E=y.A)
    (p : x.p=x.s) : Nonempty (G ≃g H) := by
  by_cases u : x.A=x.E
  · exact t.equal j (u.trans e) b c d (u.symm.trans a)
  have g := Gauge.clear
  have f := g.same t
  simp only [score,seats,links,← j.p,← j.q,← j.r,← j.s,← a,← d,← e,← b,← c,← p] at f
  have v := cross_fork _ _ _ _ _ _ _ _ f
  have k := (mul_eq_zero.mp v).resolve_left
    (mul_ne_zero (g.unequal (one_road x.hp) u) (g.join_ne x.hp))
  have m := g.van x.B (one_road x.hq)
  obtain ⟨_,w⟩ := g.distinct (s:=x.C) (t:=x.D) (three_roads x.hp x.hq x.hr)
    (two_roads x.hr x.hp) (Clear.raise (g.edge_van m x.hq)) (Clear.raise m) (sub_eq_zero.mp k)
  have z := congrArg Multiset.card w
  simp at z

lemma Same.finish (s : Same x y) (h : Panel G H .fork x y) : Nonempty (G ≃g H) := by
  obtain ⟨c,d⟩ := s.middle h
  unfold Same Tokens at s
  rcases Counts.triple s with ⟨a,b,e⟩|⟨a,b,e⟩|⟨a,b,e⟩|⟨a,b,e⟩|⟨a,b,e⟩|⟨a,b,e⟩ <;>
    rw [Prod.mk.injEq] at a b e
  · exact h.equal a.1 b.1 c d e.1
  · exact across h.t.paired_swap h.j.swap b.1 a.1 c d e.1 (b.2.trans h.j.s.symm)
  · exact h.t.turn.swap.turn.equal ⟨a.2,b.2,h.j.r,e.2⟩ a.1 b.1 c d e.1
  · have z := b.2.trans h.j.s.symm
    exact across h.t.swap ⟨z.trans e.2,a.2,h.j.r,h.j.s⟩ b.1 a.1 c d e.1 z
  · have z := a.2.trans h.j.s.symm
    exact across h.t.turn.swap.turn ⟨z.trans e.2,b.2,h.j.r,h.j.s⟩ a.1 b.1 c d e.1 z
  · exact across h.t h.j a.1 b.1 c d e.1 (a.2.trans h.j.s.symm)

lemma from_alignment {w g r : ℕ} (a : Slope.Group x w g r) (b : Slope.Group y w g r)
    (e : Slope.Align x y) : Same x y := by
  unfold Same Tokens
  rw [a.p,a.q,a.s,b.p,b.q,b.s]
  unfold Slope.Align at e
  rcases Counts.triple e with ⟨u,v,z⟩|⟨u,v,z⟩|⟨u,v,z⟩|⟨u,v,z⟩|⟨u,v,z⟩|⟨u,v,z⟩
  · rw [Site.eq (a.a.trans b.a.symm) u,Site.eq (a.b.trans b.b.symm) v,
      Site.eq (a.e.trans b.e.symm) z]
  · rw [Site.eq (a.a.trans b.a.symm) u,Site.eq (a.b.trans b.e.symm) v,
      Site.eq (a.e.trans b.b.symm) z]
    simp only [Multiset.cons_swap]
  · rw [Site.eq (a.a.trans b.b.symm) u,Site.eq (a.b.trans b.a.symm) v,
      Site.eq (a.e.trans b.e.symm) z]
    simp only [Multiset.cons_swap]
  · rw [Site.eq (a.a.trans b.b.symm) u,Site.eq (a.b.trans b.e.symm) v,
      Site.eq (a.e.trans b.a.symm) z]
    simp only [Multiset.cons_swap]
  · rw [Site.eq (a.a.trans b.e.symm) u,Site.eq (a.b.trans b.a.symm) v,
      Site.eq (a.e.trans b.b.symm) z]
    simp only [Multiset.cons_swap]
  · rw [Site.eq (a.a.trans b.e.symm) u,Site.eq (a.b.trans b.b.symm) v,
      Site.eq (a.e.trans b.a.symm) z]
    simp only [Multiset.cons_swap]

end Fork

end LeafSplit.Atlas.Gleam
end
