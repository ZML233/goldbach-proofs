import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part10

/- Lowest -/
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

namespace Patch
variable (u : K)


set_option maxHeartbeats 1300000 in
lemma path_band {w : ℕ} {x : Plan}
    (hAE : w < x.A.w+x.E.w)
    (hABC : w < x.A.w+x.B.w+x.C.w)
    (hCDE : w < x.C.w+x.D.w+x.E.w) :
    coeff w (drop u x .path) = coeff w (1 : K⟦X⟧) +
      coeff w (strike u x.A x.p) +
      coeff w (strike u x.E x.s) +
      coeff w (follow u x.A x.B x.p x.q) +
      coeff w (follow u x.E x.D x.s x.r) := by
  rw [path_drop]
  simp (disch := omega) only [map_add,above,add_zero]

lemma path_light {w : ℕ} {x : Plan}
    (hA : w ≤ x.A.w) (hE : w ≤ x.E.w) :
    coeff w (drop u x .path) = coeff w (1 : K⟦X⟧) +
      assign w x.A.w (lead u x.A x.p) +
      assign w x.E.w (lead u x.E x.s) := by
  have pA := x.A.pos
  have pB := x.B.pos
  have pC := x.C.pos
  have pD := x.D.pos
  have pE := x.E.pos
  rw [path_band u (by omega) (by omega) (by omega),
    strike_at u hA,strike_at u hE]
  simp (disch := omega) only [follow,above,add_zero]


set_option maxHeartbeats 1300000 in
lemma fork_band {w : ℕ} {x : Plan}
    (hAB : w < x.A.w+x.B.w)
    (hAE : w < x.A.w+x.E.w)
    (hBE : w < x.B.w+x.E.w) :
    coeff w (drop u x .fork) = coeff w (1 : K⟦X⟧) +
      coeff w (strike u x.A x.p) +
      coeff w (strike u x.B x.q) +
      coeff w (strike u x.E x.s) +
      coeff w (follow u x.E x.D x.s x.r) := by
  rw [fork_drop]
  simp (disch := omega) only [map_add,above,add_zero]

lemma fork_light {w : ℕ} {x : Plan}
    (hA : w ≤ x.A.w) (hB : w ≤ x.B.w) (hE : w ≤ x.E.w) :
    coeff w (drop u x .fork) = coeff w (1 : K⟦X⟧) +
      assign w x.A.w (lead u x.A x.p) +
      assign w x.B.w (lead u x.B x.q) +
      assign w x.E.w (lead u x.E x.s) := by
  have pA := x.A.pos
  have pB := x.B.pos
  have pC := x.C.pos
  have pD := x.D.pos
  have pE := x.E.pos
  rw [fork_band u (by omega) (by omega) (by omega),
    strike_at u hA,strike_at u hB,strike_at u hE]
  simp (disch := omega) only [follow,above,add_zero]


set_option maxHeartbeats 1300000 in
lemma star_band {w : ℕ} {x : Plan}
    (hAB : w < x.A.w+x.B.w)
    (hAD : w < x.A.w+x.D.w)
    (hAE : w < x.A.w+x.E.w)
    (hBD : w < x.B.w+x.D.w)
    (hBE : w < x.B.w+x.E.w)
    (hDE : w < x.D.w+x.E.w) :
    coeff w (drop u x .star) = coeff w (1 : K⟦X⟧) +
      coeff w (strike u x.A x.p) +
      coeff w (strike u x.B x.q) +
      coeff w (strike u x.D x.r) +
      coeff w (strike u x.E x.s) := by
  rw [star_drop]
  simp (disch := omega) only [map_add,above,add_zero]

lemma star_light {w : ℕ} {x : Plan}
    (hA : w ≤ x.A.w) (hB : w ≤ x.B.w) (hD : w ≤ x.D.w) (hE : w ≤ x.E.w) :
    coeff w (drop u x .star) = coeff w (1 : K⟦X⟧) +
      assign w x.A.w (lead u x.A x.p) +
      assign w x.B.w (lead u x.B x.q) +
      assign w x.D.w (lead u x.D x.r) +
      assign w x.E.w (lead u x.E x.s) := by
  have pA := x.A.pos
  have pB := x.B.pos
  have pC := x.C.pos
  have pD := x.D.pos
  have pE := x.E.pos
  rw [star_band u (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    strike_at u hA,strike_at u hB,strike_at u hD,strike_at u hE]

end Patch


end Atlas
end LeafSplit
end

/- Beacon -/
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

namespace Beacon
open Layers

variable (u v : R)


def steps (L : Block) := (L.map (geo u)).prod

lemma steps_add (L M : Block) : steps u (L+M) = steps u L * steps u M :=
  by simp [steps]

lemma steps_nil : steps u 0 = 1 := by simp [steps]

lemma steps_cons (m : ℕ) (L : Block) :
    steps u (m ::ₘ L) = geo u m * steps u L := by simp [steps]

lemma steps_sign {L : Block} (d : TwigTree.good L) :
    Layers.group L u = (-1)^L.card * steps u L := by
  induction L using Multiset.induction_on with
  | empty => simp [Layers.group,steps]
  | cons m L ih =>
    have a := ih (fun i e => d i (Multiset.mem_cons_of_mem e))
    have z := d m (by simp)
    obtain _ | m := m
    · omega
    have b : Layers.group ((m+1) ::ₘ L) u =
        Layers.sign u (m+1) * Layers.group L u := by simp [Layers.group]
    rw [b,geo_ray,a,steps_cons,Multiset.card_cons,pow_succ]
    ring

def foot (a : Shape) := u^(Spin.gaps a).sum * steps u (Spin.tips a)

def profile : Shape → R
  | .fan _ => 0
  | .link a b j =>
    u^(j+1)*(profile a * foot u b + foot u a * profile b) +
      kernel u v j * foot u a * foot v b

lemma foot_link (a b : Shape) (j : ℕ) :
    foot u (a.link b j) = u^(j+1)*foot u a*foot u b := by
  simp only [foot,Spin.tips,Spin.gaps,Multiset.sum_cons,Multiset.sum_add,pow_add,steps_add]
  ac_rfl

lemma foot_fan (L : Block) :
    foot u (.fan L) = steps u L := by simp [foot,Spin.tips,Spin.gaps]

lemma face_step {a : Shape} (f : Draw G A w a) :
    face a u = u*(-1)^(Spin.tips a).card * foot u a := by
  rw [face,shaft,steps_sign u (Spin.valid f).1,foot,pow_succ]
  ring

lemma cut_sum {a : Shape} (f : Draw G A w a) :
    skew a u v = u*v*(-1)^(Spin.tips a).card * profile u v a := by
  induction f with
  | fan _ => simp [skew,profile]
  | link f g _ _ ih ig =>
    rw [skew,ih,ig,face_step u f,face_step u g,face_step v g,profile,
      Spin.tips,Multiset.card_add,pow_add]
    ring

lemma paired [IsDomain R] (hu : u ≠ 0) (hv : v ≠ 0) (t : Contest G H k l x y) :
    profile u v (x.pack k).tree + profile v u (x.pack k).tree =
      profile u v (y.pack l).tree + profile v u (y.pack l).tree := by
  obtain ⟨_,a⟩ := t.seen.left.1
  obtain ⟨_,b⟩ := t.seen.right.1
  have e := Layers.equality u v t.seen
  rw [cut_sum u v a,cut_sum v u a,cut_sum u v b,cut_sum v u b,
    mul_comm v u,t.seen.read.2.1,← mul_add,← mul_add] at e
  exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hu hv) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))) e

end Beacon


end Atlas
end LeafSplit
end

/- Reeds -/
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

namespace Beacon
open Layers

variable (u v : R)


structure Reed where
  near : Block
  far : Block
  close : ℕ
  other : ℕ
  gap : ℕ

def Reed.invert (a : Reed) : Reed := ⟨a.far,a.near,a.other,a.close,a.gap⟩

def Reed.cost (u v : R) (a : Reed) :=
  u^a.close * (kernel u v (a.gap-1) * v^a.other * steps u a.near * steps v a.far)

def Reed.sound (x : Plan) (a : Reed) :=
  a.near+a.far = x.arms ∧ a.close+a.gap+a.other = x.span ∧
  TwigTree.good a.near ∧ TwigTree.good a.far ∧ 0 < a.gap

def Reed.pair (u v : R) (a : Reed) := a.cost u v + a.invert.cost u v

def pipeline (x : Plan) (k : Lens.Topology) : Multiset Reed :=
  match k with
  | .path =>
      ⟨(x.A.L),(x.B.L+x.C.L+x.D.L+x.E.L),(0),(x.q+x.r+x.s),x.p⟩ ::ₘ
      ⟨(x.E.L),(x.A.L+x.B.L+x.C.L+x.D.L),(0),(x.p+x.q+x.r),x.s⟩ ::ₘ
      ⟨(x.A.L+x.B.L),(x.C.L+x.D.L+x.E.L),(x.p),(x.r+x.s),x.q⟩ ::ₘ
      ⟨(x.E.L+x.D.L),(x.A.L+x.B.L+x.C.L),(x.s),(x.p+x.q),x.r⟩ ::ₘ 0
  | .fork =>
      ⟨(x.A.L),(x.B.L+x.C.L+x.D.L+x.E.L),(0),(x.q+x.r+x.s),x.p⟩ ::ₘ
      ⟨(x.B.L),(x.A.L+x.C.L+x.D.L+x.E.L),(0),(x.p+x.r+x.s),x.q⟩ ::ₘ
      ⟨(x.E.L),(x.A.L+x.B.L+x.C.L+x.D.L),(0),(x.p+x.q+x.r),x.s⟩ ::ₘ
      ⟨(x.E.L+x.D.L),(x.A.L+x.B.L+x.C.L),(x.s),(x.p+x.q),x.r⟩ ::ₘ 0
  | .star =>
      ⟨(x.A.L),(x.B.L+x.C.L+x.D.L+x.E.L),(0),(x.q+x.r+x.s),x.p⟩ ::ₘ
      ⟨(x.B.L),(x.A.L+x.C.L+x.D.L+x.E.L),(0),(x.p+x.r+x.s),x.q⟩ ::ₘ
      ⟨(x.D.L),(x.A.L+x.B.L+x.C.L+x.E.L),(0),(x.p+x.q+x.s),x.r⟩ ::ₘ
      ⟨(x.E.L),(x.A.L+x.B.L+x.C.L+x.D.L),(0),(x.p+x.q+x.r),x.s⟩ ::ₘ 0

set_option maxHeartbeats 1100000 in
lemma profile_eq (x : Plan) (k : Lens.Topology) :
    profile u v (x.pack k).tree + profile v u (x.pack k).tree =
      ((pipeline x k).map (Reed.pair u v)).sum := by
  have p := Nat.sub_add_cancel x.hp
  have q := Nat.sub_add_cancel x.hq
  have r := Nat.sub_add_cancel x.hr
  have s := Nat.sub_add_cancel x.hs
  cases k <;>
    simp only [Plan.pack,Five.tree,pipeline,Multiset.map_cons,Multiset.map_zero,
      Multiset.sum_cons,Multiset.sum_zero,Reed.pair,Reed.cost,Reed.invert,
      profile,foot_link,foot_fan,p,q,r,s,steps_add,pow_add,pow_zero,swap v u] <;>
    ring

lemma directed [IsDomain R] (hu : u ≠ 0) (hv : v ≠ 0) (t : Contest G H k l x y) :
    ((pipeline x k).map (Reed.pair u v)).sum =
    ((pipeline y l).map (Reed.pair u v)).sum := by
  rw [← profile_eq,← profile_eq]
  exact paired u v hu hv t

end Beacon


end Atlas
end LeafSplit
end

/- Roads -/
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

namespace Beacon
open Layers

variable {u v : K} {a : Reed}


lemma arms_good (x : Plan) : TwigTree.good x.arms := by
  simp only [Plan.arms,good_plus,x.A.good,x.B.good,x.C.good,x.D.good,x.E.good,and_self]

lemma read_sound (x : Plan) (k : Lens.Topology) :
    ∀ a ∈ pipeline x k, a.sound x := by
  have p := x.hp
  have q := x.hq
  have r := x.hr
  have s := x.hs
  cases k <;> intro a h <;>
    simp only [pipeline,Multiset.mem_cons,Multiset.notMem_zero,or_false] at h <;>
    rcases h with rfl|rfl|rfl|rfl <;>
    simp only [Reed.sound,Plan.arms,Plan.span,good_plus,x.A.good,x.B.good,x.C.good,x.D.good,
      x.E.good,zero_add,true_and,and_true] <;>
    exact ⟨by ac_rfl,by omega,by omega⟩

lemma Reed.sound.flip (h : a.sound x) : a.invert.sound x := by
  obtain ⟨m,n,p,q,r⟩ := h
  exact ⟨(add_comm _ _).trans m,by simp only [invert]; omega,q,p,r⟩

lemma map_steps {T : Type} [CommRing T] (f : R →+* T) (z : R) (L : Block) :
    f (steps z L) = steps (f z) L := by
  induction L using Multiset.induction_on with
  | empty => rw [steps_nil,map_one,steps_nil]
  | cons i L h =>
    rw [steps_cons,steps_cons,map_mul,h,geo,geo,map_sum]
    simp only [map_pow]

lemma map_kernel {T : Type} [CommRing T] (f : R →+* T) (z p : R) (j : ℕ) :
    f (kernel z p j) = kernel (f z) (f p) j := by
  induction j with
  | zero => rw [kernel,kernel,map_zero]
  | succ i h =>
    rw [kernel_step,kernel_step,map_add,map_mul,h,geo,geo,map_sum]
    simp only [map_pow]

lemma zero_steps {L : Block} (h : TwigTree.good L) : steps (0:R) L = 1 := by
  induction L using Multiset.induction_on with
  | empty => rw [steps_nil]
  | cons i L ih =>
    have z := h i (by simp)
    rw [steps_cons,ih (fun j e => h j (Multiset.mem_cons_of_mem e))]
    obtain _|i := i
    · omega
    rw [geo_zero,one_mul]

lemma geo_identity (z : R) (j : ℕ) : geo z j * (1-z) = 1-z^j := by
  unfold geo
  linear_combination -geom_sum_mul z j

lemma level_steps (z : K) (L : Block) :
    Spin.level z L = steps z L * (1-z)^L.card := by
  induction L using Multiset.induction_on with
  | empty => simp [Spin.level,steps]
  | cons i L ih =>
    have m : Spin.level z (i ::ₘ L) = (1-z^i)*Spin.level z L := by simp [Spin.level]
    rw [m,ih,← geo_identity,steps_cons,Multiset.card_cons,pow_succ]
    ring

lemma steps_ne {L : Block} (f : Spin.Free u) (h : TwigTree.good L) : steps u L ≠ 0 := by
  have q := Spin.level_ne f h
  rw [level_steps] at q
  exact left_ne_zero_of_mul q

lemma geo_ne {j : ℕ} (f : Spin.Free u) (h : 0 < j) : geo u j ≠ 0 := by
  have q := f _ h
  rw [← geo_identity] at q
  exact left_ne_zero_of_mul q

end Beacon


end Atlas
end LeafSplit
end

/- Water -/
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

namespace Beacon
open Layers

variable {u v : K} {a : Reed}


def toll (v : K) (d g : ℕ) (L : Block) : K⟦X⟧ :=
  X^d * (kernel X (C v) (g-1) * steps X L * C (v^(d+g)*steps v L)⁻¹)

def both (v : K) (a : Reed) : K⟦X⟧ :=
  toll v a.close a.gap a.near + toll v a.other a.gap a.far

def fee (v : K) (x : Plan) : K⟦X⟧ := C (v^x.span * steps v x.arms)

lemma fee_ne (x : Plan) (f : Spin.Free v) (z : v ≠ 0) : fee v x ≠ 0 :=
  fun e => mul_ne_zero (pow_ne_zero x.span z) (steps_ne f (arms_good x))
    (by simpa [fee] using congrArg constantCoeff e)

lemma local_pay (f : Spin.Free v) (z : v ≠ 0) (h : a.sound x) :
    fee v x * toll v a.close a.gap a.near = a.cost X (C v) := by
  obtain ⟨m,n,p,q,r⟩ := h
  have r₁ : v^(a.close+a.gap) * steps v a.near ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ z) (steps_ne f p)
  have g : fee v x * C (v^(a.close+a.gap)*steps v a.near)⁻¹ =
      C (v^a.other * steps v a.far) := by
    rw [fee,← map_mul,← n,← m,steps_add,pow_add v (a.close+a.gap)]
    congr 1
    field_simp [steps_ne f p]
  rw [map_mul,map_pow,map_steps] at g
  rw [toll,Reed.cost]
  linear_combination X^a.close * kernel X (C v) (a.gap-1) * steps X a.near * g

lemma both_pay (f : Spin.Free v) (z : v ≠ 0) (h : a.sound x) :
    fee v x * both v a = a.pair X (C v) := by
  rw [both,mul_add,local_pay f z h,Reed.pair]
  exact congrArg (_ + ·) (local_pay f z h.flip)

lemma full_pay (f : Spin.Free v) (z : v ≠ 0) {L : Multiset Reed}
    (h : ∀ a ∈ L, a.sound x) :
    fee v x * (L.map (both v)).sum = (L.map (Reed.pair X (C v))).sum := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons a L ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons,mul_add,both_pay f z (h a (by simp)),
      ih (fun j e => h j (Multiset.mem_cons_of_mem e))]

def channel (v : K) (x : Plan) (k : Lens.Topology) :=
  ((pipeline x k).map (both v)).sum

lemma flux (f : Spin.Free v) (z : v ≠ 0) (t : Contest G H k l x y) :
    channel v x k = channel v y l := by
  have cv : C v ≠ 0 := fun e => z (by simpa using congrArg constantCoeff e)
  have g : fee v x = fee v y := by rw [fee,fee,t.arms,t.span]
  apply mul_left_cancel₀ (fee_ne x f z)
  rw [channel,channel,full_pay f z (read_sound x k),g,full_pay f z (read_sound y l)]
  exact directed X (C v) X_ne_zero cv t

end Beacon


end Atlas
end LeafSplit
end

/- Bank -/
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

namespace Beacon
open Layers

variable {u v : K} {a : Reed}


def fare (v : K) (d g : ℕ) (L : Block) := geo v (g-1) * (v^(d+g)*steps v L)⁻¹

lemma low {d i : ℕ} (h : i < d) (g : ℕ) (L : Block) :
    coeff i (toll v d g L) = 0 := Patch.above h _

lemma first {L : Block} (h : TwigTree.good L) (d g : ℕ) :
    coeff d (toll v d g L) = fare v d g L := by
  rw [toll,Patch.next le_rfl,assign_eq,map_mul,map_mul,map_kernel,map_steps,
    constantCoeff_X,constantCoeff_C,constantCoeff_C,kernel_zero,zero_steps h,mul_one]
  rfl

lemma no_toll (v : K) (d : ℕ) (L : Block) : toll v d 1 L = 0 := by
  simp [toll,kernel]

lemma no_fare (v : K) (d : ℕ) (L : Block) : fare v d 1 L = 0 := by
  simp [fare,geo]

lemma cost_ne (f : Spin.Free v) (z : v ≠ 0) {g : ℕ} (h : 1 < g)
    {L : Block} (d : ℕ) (m : TwigTree.good L) : fare v d g L ≠ 0 :=
  mul_ne_zero (geo_ne f (by omega)) (inv_ne_zero (mul_ne_zero (pow_ne_zero _ z) (steps_ne f m)))

lemma toll_ne (f : Spin.Free v) (z : v ≠ 0) {g : ℕ} (h : 1 < g)
    {L : Block} (d : ℕ) (m : TwigTree.good L) : toll v d g L ≠ 0 := by
  intro e
  exact cost_ne f z h d m (by rw [← first m,e,map_zero])

lemma expand (v : K) (x : Plan) (k : Lens.Topology) :
    channel v x k =
    match k with
    | .path =>
      toll v (0) x.p (x.A.L) + toll v (x.q+x.r+x.s) x.p (x.B.L+x.C.L+x.D.L+x.E.L) +
      toll v (0) x.s (x.E.L) + toll v (x.p+x.q+x.r) x.s (x.A.L+x.B.L+x.C.L+x.D.L) +
      toll v (x.p) x.q (x.A.L+x.B.L) + toll v (x.r+x.s) x.q (x.C.L+x.D.L+x.E.L) +
      toll v (x.s) x.r (x.E.L+x.D.L) + toll v (x.p+x.q) x.r (x.A.L+x.B.L+x.C.L)
    | .fork =>
      toll v (0) x.p (x.A.L) + toll v (x.q+x.r+x.s) x.p (x.B.L+x.C.L+x.D.L+x.E.L) +
      toll v (0) x.q (x.B.L) + toll v (x.p+x.r+x.s) x.q (x.A.L+x.C.L+x.D.L+x.E.L) +
      toll v (0) x.s (x.E.L) + toll v (x.p+x.q+x.r) x.s (x.A.L+x.B.L+x.C.L+x.D.L) +
      toll v (x.s) x.r (x.E.L+x.D.L) + toll v (x.p+x.q) x.r (x.A.L+x.B.L+x.C.L)
    | .star =>
      toll v (0) x.p (x.A.L) + toll v (x.q+x.r+x.s) x.p (x.B.L+x.C.L+x.D.L+x.E.L) +
      toll v (0) x.q (x.B.L) + toll v (x.p+x.r+x.s) x.q (x.A.L+x.C.L+x.D.L+x.E.L) +
      toll v (0) x.r (x.D.L) + toll v (x.p+x.q+x.s) x.r (x.A.L+x.B.L+x.C.L+x.E.L) +
      toll v (0) x.s (x.E.L) + toll v (x.p+x.q+x.r) x.s (x.A.L+x.B.L+x.C.L+x.D.L) := by
  cases k <;> simp only [channel,pipeline,both,Multiset.map_cons,Multiset.map_zero,
    Multiset.sum_cons,Multiset.sum_zero,add_zero] <;> abel

def ticket (v : K) (s : Site) (g : ℕ) := fare v 0 g s.L

def ends (v : K) (x : Plan) (k : Lens.Topology) :=
  match k with
  | .path => ticket v x.A x.p + ticket v x.E x.s
  | .fork => ticket v x.A x.p + ticket v x.B x.q + ticket v x.E x.s
  | .star => ticket v x.A x.p + ticket v x.B x.q + ticket v x.D x.r + ticket v x.E x.s

lemma sample (v : K) (x : Plan) (k : Lens.Topology) :
    coeff 0 (channel v x k) = ends v x k := by
  have p := x.hp
  have q := x.hq
  have r := x.hr
  have s := x.hs
  rw [expand]
  cases k <;>
    simp (disch := omega) only [ends,ticket,map_add,low,add_zero,
      first x.A.good,first x.B.good,first x.D.good,first x.E.good]

theorem terminals (f : Spin.Free v) (z : v ≠ 0) (t : Contest G H k l x y) :
    ends v x k = ends v y l := by rw [← sample,← sample,flux f z t]

end Beacon


end Atlas
end LeafSplit
end

/- Jet -/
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

namespace Jet
open Beacon Layers


/-- Local computations are carried out with fractions of power series. -/
abbrev Tube (K : Type) [Field K] := FractionRing K⟦X⟧
abbrev lift : K⟦X⟧ →+* Tube K := algebraMap _ _
lemma embed : Function.Injective (lift (K:=K)) := IsFractionRing.injective _ _

def pin (K : Type) [Field K] : Tube K := lift X
def dot : K →+* Tube K := lift.comp C

lemma pin_ne : pin K ≠ 0 := by rw [pin,← map_zero lift]; exact embed.ne X_ne_zero
lemma dot_injective : Function.Injective (dot (K:=K)) := RingHom.injective _

def Tip (p : Tube K) (i : ℤ) (b : K) : Prop :=
  ∃ f : K⟦X⟧, constantCoeff f = b ∧ p = (pin K)^i * lift f

namespace Tip

variable {p q : Tube K} {a b : K} {i j : ℤ}

lemma start (f : K⟦X⟧) : Tip (lift f) 0 (constantCoeff f) :=
  ⟨f,rfl,by rw [zpow_zero,one_mul]⟩

lemma along (a : K) : Tip (dot a) 0 a := ⟨C a,constantCoeff_C _,by rw [zpow_zero,one_mul]; rfl⟩

lemma empty (i : ℤ) : Tip (0 : Tube K) i 0 := ⟨0,map_zero _,by rw [map_zero,mul_zero]⟩

lemma one : Tip (1 : Tube K) 0 1 := ⟨1,map_one _,by rw [map_one,zpow_zero,mul_one]⟩

lemma power (i : ℤ) : Tip ((pin K)^i) i 1 := ⟨1,map_one _,by rw [map_one,mul_one]⟩

lemma degree (d : ℕ) : Tip ((pin K)^d) (d : ℤ) 1 := by simpa using (power (K:=K) (d:ℤ))

lemma raised {d : ℕ} (hd : 0 < d) : Tip ((pin K)^d) 0 0 := by
  refine ⟨X^d,by rw [map_pow,constantCoeff_X,zero_pow hd.ne'],?_⟩
  rw [zpow_zero,one_mul,map_pow,pin]

lemma times (h : Tip p i a) (g : Tip q j b) : Tip (p*q) (i+j) (a*b) := by
  obtain ⟨x,rfl,rfl⟩ := h
  obtain ⟨y,rfl,rfl⟩ := g
  refine ⟨x*y,map_mul _ _ _,?_⟩
  rw [map_mul,zpow_add₀ pin_ne,mul_mul_mul_comm]

lemma plus (h : Tip p i a) (g : Tip q i b) : Tip (p+q) i (a+b) := by
  obtain ⟨x,rfl,rfl⟩ := h
  obtain ⟨y,rfl,rfl⟩ := g
  exact ⟨x+y,map_add _ _ _,by rw [map_add,mul_add]⟩

lemma minus (h : Tip p i a) (g : Tip q i b) : Tip (p-q) i (a-b) := by
  obtain ⟨x,rfl,rfl⟩ := h
  obtain ⟨y,rfl,rfl⟩ := g
  exact ⟨x-y,map_sub _ _ _,by rw [map_sub,mul_sub]⟩

lemma inv (h : Tip p i a) (ha : a ≠ 0) : Tip p⁻¹ (-i) a⁻¹ := by
  obtain ⟨x,rfl,rfl⟩ := h
  refine ⟨x⁻¹,constantCoeff_inv _,?_⟩
  have k : lift x * lift x⁻¹ = 1 := by
    rw [← map_mul,PowerSeries.mul_inv_cancel x ha,map_one]
  rw [mul_inv,zpow_neg,inv_eq_of_mul_eq_one_right k]

lemma div (h : Tip p i a) (g : Tip q j b) (hb : b ≠ 0) : Tip (p/q) (i-j) (a/b) := by
  rw [div_eq_mul_inv,div_eq_mul_inv,sub_eq_add_neg]
  exact h.times (g.inv hb)

lemma down (h : Tip p i a) (g : j < i) : Tip p j 0 := by
  obtain ⟨x,z,rfl⟩ := h
  let d := (i-j).toNat
  have hd : d ≠ 0 := by unfold d; omega
  have dj : j+(d:ℤ) = i := by unfold d; omega
  refine ⟨X^d*x,by rw [map_mul,map_pow,constantCoeff_X,zero_pow hd,zero_mul],?_⟩
  rw [map_mul,map_pow,← mul_assoc,← dj,zpow_add₀ pin_ne,zpow_natCast,pin]

lemma unique (h : Tip p i a) (g : Tip p i b) : a = b := by
  obtain ⟨x,rfl,e⟩ := h
  obtain ⟨y,rfl,f⟩ := g
  exact congrArg constantCoeff (embed (mul_left_cancel₀ (zpow_ne_zero _ pin_ne) (e.symm.trans f)))

lemma ne (h : Tip p i a) (ha : a ≠ 0) : p ≠ 0 := by
  intro z
  subst p
  exact ha (h.unique (empty i))

lemma index (h : Tip p i a) (g : Tip p j b) (ha : a ≠ 0) (hb : b ≠ 0) : i = j := by
  rcases lt_trichotomy i j with t|t|t
  · exact (ha (h.unique (g.down t))).elim
  · exact t
  · exact (hb (g.unique (h.down t))).elim

lemma plus_right (h : Tip p i a) (g : Tip q j b) (e : i < j) : Tip (p+q) i a :=
  by simpa only [add_zero] using h.plus (g.down e)

lemma plus_left (h : Tip p i a) (g : Tip q j b) (e : j < i) : Tip (p+q) j b :=
  by rw [add_comm]; exact g.plus_right h e

end Tip

end Jet


end Atlas
end LeafSplit
end

/- Tilt -/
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

namespace Jet
open Beacon Layers


variable {a b : K} {p q : Tube K} {i j : ℤ} {d e : ℕ}
variable {L M : Block}

lemma Tip.twist (h : Tip p 0 a) (g : Tip q i b) : Tip (p*q) i (a*b) :=
  by simpa only [zero_add] using h.times g

lemma Tip.mul (h : Tip p i a) (g : Tip q 0 b) : Tip (p*q) i (a*b) :=
  by simpa only [add_zero] using h.times g

lemma Tip.pow (h : Tip p 0 a) (k : ℕ) : Tip (p^k) 0 (a^k) := by
  induction k with
  | zero => rw [pow_zero,pow_zero]; exact .one
  | succ k ih => rw [pow_succ,pow_succ]; exact ih.mul h

lemma Tip.unit_inv (h : Tip p 0 1) : Tip p⁻¹ 0 1 :=
  by simpa only [neg_zero,inv_one] using h.inv one_ne_zero

lemma Tip.sum_one (h : Tip p i 1) (g : Tip q i 1) : Tip (p+q) i (1+1) :=
  h.plus g

lemma Tip.atOne (h : Tip p i 1) : p ≠ 0 := h.ne one_ne_zero

lemma Tip.difference (h : Tip p 0 a) (d : ℕ) (g : 0 < d) :
    Tip (1-p*pin K^d) 0 1 := by
  simpa only [mul_zero,sub_zero] using Tip.one.minus (h.mul (.raised g))

lemma Tip.small (g : 0 < d) : Tip (1-(pin K)^d) 0 1 :=
  by simpa only [sub_zero] using Tip.one.minus (raised (K:=K) g)

lemma pin_free : Spin.Free (pin K) := fun _ h => (Tip.small h).atOne

lemma pin_one : pin K ≠ 1 := (sub_ne_zero.mp pin_free.one).symm

lemma free_inv {p : K} (h : Spin.Free p) : Spin.Free p⁻¹ := by
  intro m t
  rw [inv_pow]
  exact sub_ne_zero.mpr (fun y => h _ t (sub_eq_zero.mpr (by simpa using congrArg Inv.inv y)))

lemma Tip.geometric (g : 0 < d) : Tip (geo (pin K) d) 0 1 := by
  have h := (small (K:=K) g).mul (small (K:=K) (Nat.zero_lt_one)).unit_inv
  rw [← geo_identity,pow_one,mul_assoc,mul_inv_cancel₀ pin_free.one,mul_one,one_mul] at h
  exact h

lemma Tip.walk (m : TwigTree.good L) : Tip (steps (pin K) L) 0 1 := by
  induction L using Multiset.induction_on with
  | empty => rw [steps_nil]; exact .one
  | cons i L ih =>
    have h := ih (fun j e => m j (Multiset.mem_cons_of_mem e))
    rw [steps_cons]
    simpa only [one_mul] using (geometric (m i (by simp))).mul h

lemma Tip.cuts (m : TwigTree.good L) (h : Tip p 0 a) : Tip (Spin.cuts p (pin K) L) 0 1 := by
  induction L using Multiset.induction_on with
  | empty => simp only [Spin.cuts,Multiset.map_zero,Multiset.prod_zero]; exact .one
  | cons i L ih =>
    have y := ih (fun j e => m j (Multiset.mem_cons_of_mem e))
    rw [Spin.cuts,Multiset.map_cons,Multiset.prod_cons]
    simpa only [Spin.cuts,one_mul] using (h.difference i (m i (by simp))).mul y

lemma Tip.level (m : TwigTree.good L) : Tip (Spin.level (pin K) L) 0 1 := by
  simpa only [Spin.level,Spin.cuts,one_mul] using cuts m (one (K:=K))

lemma Tip.lead (s : Site) (g : 0 < d) :
    Tip (Patch.lead (pin K) s d) (-(d:ℤ)) 1 := by
  have t := (degree (K:=K) d).inv one_ne_zero
  have w := (one (K:=K)).down (show -(d:ℤ) < 0 by omega)
  simpa only [Patch.lead,inv_one,sub_zero,one_mul] using
    (level s.good).unit_inv.twist (t.minus w)

lemma Tip.fare (L : Block) (m : TwigTree.good L) (d : ℕ) (g : 1 < e) :
    Tip (Beacon.fare (pin K) d e L) (-((d+e:ℕ):ℤ)) 1 := by
  have z := (degree (K:=K) (d+e)).mul (walk m)
  simpa only [Beacon.fare,one_mul,inv_one] using
    (geometric (show 0 < e-1 by omega)).twist (z.inv (by simp))

end Jet


end Atlas
end LeafSplit
end

/- Locate -/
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

namespace Jet
open Beacon Layers

variable {a b : K} {p q : Tube K} {i j : ℤ} {d e : ℕ}
variable {L M : Block}


lemma cuts_cons (p z : R) (d : ℕ) (L : Block) :
    Spin.cuts p z (d ::ₘ L) = (1-p*z^d)*Spin.cuts p z L := by simp [Spin.cuts]

lemma Tip.front (h : Tip p 0 a) (m : TwigTree.good L) (w : d ≤ e) :
    Tip (p*pin K^e*Spin.cuts p (pin K) L) d (if d = e then a else 0) := by
  have t := (h.twist (degree e)).mul (cuts m h)
  rw [mul_one,mul_one] at t
  rcases eq_or_lt_of_le w with rfl|w
  · rw [ite_eq_left rfl]; exact t
  · rw [ite_eq_right w.ne]; exact t.down (by omega)

lemma Tip.starting (h : Tip p 0 a) (m : TwigTree.good L) (b : ∀ i ∈ L, d ≤ i) :
    Tip (1-Spin.cuts p (pin K) L) d ((L.count d : K)*a) := by
  induction L using Multiset.induction_on with
  | empty => simpa [Spin.cuts] using empty (K:=K) (d:ℤ)
  | cons j L ih =>
    have g : TwigTree.good L := fun i e => m i (Multiset.mem_cons_of_mem e)
    have y := ih g (fun i e => b i (Multiset.mem_cons_of_mem e))
    have z := h.front g (b j (by simp))
    rw [cuts_cons,sub_mul,one_mul,← sub_add,Multiset.count_cons]
    by_cases q : d = j <;> simpa [q,add_mul] using y.plus z

lemma Tip.delta (h : Tip p 0 a) (m : TwigTree.good L) (n : TwigTree.good M)
    (b : ∀ i < d, L.count i = M.count i) :
    Tip (Spin.cuts p (pin K) M - Spin.cuts p (pin K) L) d
      (((L.count d:K) - M.count d)*a) := by
  induction L using Multiset.induction_on generalizing M with
  | empty =>
    have y := h.starting n (d:=d) (by
      intro i e
      have j := Multiset.count_pos.mpr e
      by_contra! w
      have g := b i w
      rw [Multiset.count_zero] at g
      omega)
    simpa only [Spin.cuts,Multiset.map_zero,Multiset.prod_zero,Multiset.count_zero,
      Nat.cast_zero,zero_sub,neg_mul,neg_sub] using (empty (K:=K) (d:ℤ)).minus y
  | cons j L ih =>
    have g : TwigTree.good L := fun i e => m i (Multiset.mem_cons_of_mem e)
    by_cases w : j < d
    · have e : j ∈ M := by
        rw [← Multiset.count_pos,← b _ w,Multiset.count_cons_self]
        omega
      obtain ⟨M,rfl⟩ := Multiset.exists_cons_of_mem e
      have t := ih g (show TwigTree.good M from fun i s => n i (Multiset.mem_cons_of_mem s))
        (by intro i r; have z := b i r; simp only [Multiset.count_cons] at z; omega)
      rw [cuts_cons,cuts_cons,← mul_sub,Multiset.count_cons_of_ne (Ne.symm w.ne),
        Multiset.count_cons_of_ne (Ne.symm w.ne)]
      simpa only [one_mul] using (h.difference j (m j (by simp))).twist t
    have t := ih g n (by
      intro i r
      have z := b i r
      rw [Multiset.count_cons_of_ne (show i ≠ j by omega)] at z
      exact z)
    have z := h.front g (show d ≤ j by omega)
    rw [cuts_cons,sub_mul,one_mul,← sub_add,Multiset.count_cons]
    by_cases e : d = j
    · simp only [ite_eq_left e,Nat.cast_add,Nat.cast_one] at z ⊢
      rw [show ((L.count d : K)+1-M.count d)*a = ((L.count d : K)-M.count d)*a+a by ring]
      exact t.plus z
    · simpa [e] using t.plus z

structure First (L M : Block) (d : ℕ) : Prop where
  diff : L.count d ≠ M.count d
  prev : ∀ i < d, L.count i = M.count i

lemma first_of_ne (h : L ≠ M) : ∃ d, First L M d := by
  have e : ∃ i, L.count i ≠ M.count i := by
    by_contra! y
    exact h (Multiset.ext.mpr y)
  exact ⟨Nat.find e,Nat.find_spec e,fun _ i => not_ne_iff.mp (Nat.find_min e i)⟩

lemma First.coef [CharZero K] (e : First L M d) : (L.count d:K) - M.count d ≠ 0 :=
  sub_ne_zero.mpr (Nat.cast_injective.ne e.diff)

lemma First.pos (e : First L M d) (m : TwigTree.good L) (n : TwigTree.good M) : 0 < d := by
  rcases Nat.eq_zero_or_pos d with rfl|r
  · have a : 0 ∉ L := fun h => lt_irrefl 0 (m 0 h)
    have b : 0 ∉ M := fun h => lt_irrefl 0 (n 0 h)
    exact (e.diff (by simp [a,b])).elim
  · exact r

end Jet


end Atlas
end LeafSplit
end

/- ContrastAt -/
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

namespace Jet
open Beacon Layers

variable {a b : K} {p q : Tube K} {i j : ℤ} {d e : ℕ}
variable {L M : Block}


def ratio (x y u : K) (L : Block) := Spin.cuts x u L / Spin.cuts y u L

lemma Tip.ratio (h : Tip p 0 a) (k : Tip q 0 b) (m : TwigTree.good L) :
    Tip (Jet.ratio p q (pin K) L) 0 1 := by
  simpa only [Jet.ratio,sub_zero,div_one] using (cuts m h).div (cuts m k) one_ne_zero

lemma First.change (e : First L M d) (m : TwigTree.good L) (n : TwigTree.good M)
    (h : Tip p 0 a) (k : Tip q 0 b) :
    Tip (ratio p q (pin K) M - ratio p q (pin K) L) d
      (((L.count d : K)-M.count d)*(a-b)) := by
  have f := Tip.cuts m k
  have g := Tip.cuts n k
  have v := ((h.delta m n e.prev).mul f).minus ((k.delta m n e.prev).mul (Tip.cuts m h))
  have r := v.div (g.mul f) (by simp)
  simp only [mul_one,div_one,sub_zero,← mul_sub] at r
  convert r using 2
  unfold ratio
  field_simp [f.atOne,g.atOne]
  <;> ring

lemma ratio_injective [CharZero K] (m : TwigTree.good L) (n : TwigTree.good M)
    (h : Tip p 0 a) (k : Tip q 0 b) (g : a ≠ b)
    (r : ratio p q (pin K) M = ratio p q (pin K) L) : M = L := by
  by_contra z
  obtain ⟨_,e⟩ := first_of_ne (Ne.symm z)
  exact (e.change m n h k).ne (mul_ne_zero e.coef (sub_ne_zero.mpr g)) (sub_eq_zero.mpr r)

lemma level_injective [CharZero K] (m : TwigTree.good L) (n : TwigTree.good M)
    (r : Spin.level (pin K) L = Spin.level (pin K) M) : L = M := by
  by_contra z
  obtain ⟨_,e⟩ := first_of_ne z
  have a := (Tip.one (K:=K)).delta m n e.prev
  apply a.ne (mul_ne_zero e.coef one_ne_zero)
  simpa only [Spin.cuts,Spin.level,one_mul,sub_eq_zero] using r.symm

lemma steps_injective [CharZero K] (m : TwigTree.good L) (n : TwigTree.good M)
    (c : L.card = M.card) (r : steps (pin K) L = steps (pin K) M) : L = M :=
  level_injective (K:=K) m n (by rw [level_steps,level_steps,c,r])

lemma inc_nonzero {g : ℕ} (h : 0 < g) :
    (pin K^g)⁻¹ - 1 ≠ 0 := by
  intro e
  exact pin_free g h (sub_eq_zero.mpr (by simpa using (congrArg Inv.inv (sub_eq_zero.mp e)).symm))

lemma lead_injective {s b : Site} (hd : 0 < d) (he : 0 < e)
    (r : Patch.lead (pin ℚ) s d = Patch.lead (pin ℚ) b e) :
    d = e ∧ s.L = b.L := by
  have g := Tip.lead (K:=ℚ) s hd
  rw [r] at g
  have q := g.index (Tip.lead b he) one_ne_zero one_ne_zero
  have y : d = e := by omega
  subst e
  exact ⟨rfl,level_injective s.good b.good (inv_injective
    (mul_right_cancel₀ (inc_nonzero (K:=ℚ) hd) r))⟩

lemma fare_injective {p q : ℕ} (g : 1 < d) (h : 1 < e)
    (m : TwigTree.good L) (n : TwigTree.good M)
    (r : fare (pin ℚ) p d L = fare (pin ℚ) q e M) : p+d = q+e := by
  have y := Tip.fare (K:=ℚ) _ m p g
  rw [r] at y
  have z := y.index (Tip.fare _ n q h) one_ne_zero one_ne_zero
  omega

lemma ticket_injective {s b : Site} (g : 0 < d) (h : 0 < e)
    (r : ticket (pin ℚ) s d = ticket (pin ℚ) b e) :
    d = e ∧ (1 < d → steps (pin ℚ) s.L = steps (pin ℚ) b.L) := by
  rcases eq_or_lt_of_le (show 1 ≤ d from g) with g|g <;> rcases eq_or_lt_of_le (show 1 ≤ e from h) with h|h
  · subst d e; simp
  · subst d
    rw [ticket,ticket,no_fare] at r
    exact (cost_ne pin_free pin_ne h 0 b.good r.symm).elim
  · subst e
    rw [ticket,ticket,no_fare] at r
    exact (cost_ne pin_free pin_ne g 0 s.good r).elim
  have z : d = e := by simpa using fare_injective (p:=0) (q:=0) g h s.good b.good r
  subst e
  refine ⟨rfl,fun _ => ?_⟩
  unfold ticket fare at r
  exact mul_left_cancel₀ (pow_ne_zero _ pin_ne) (inv_injective
    (mul_left_cancel₀ (geo_ne pin_free (by omega)) r))

end Jet


end Atlas
end LeafSplit
end

/- Ridge -/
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


structure Joint (x y : Plan) : Prop where
  p : x.p = y.p
  q : x.q = y.q
  r : x.r = y.r
  s : x.s = y.s

lemma Joint.turn (g : Joint x y) : Joint y x := ⟨g.p.symm,g.q.symm,g.r.symm,g.s.symm⟩
lemma Joint.reverse (g : Joint x y) : Joint x.reverse y.reverse := ⟨g.s,g.r,g.q,g.p⟩
lemma Joint.swap (g : Joint x y) : Joint x.swap y.swap := ⟨g.q,g.p,g.r,g.s⟩

lemma Weights.reverse (g : Weights x y) : Weights x.reverse y.reverse := ⟨g.e,g.d,g.c,g.b,g.a⟩
lemma Weights.swap (g : Weights x y) : Weights x.swap y.swap := ⟨g.b,g.a,g.c,g.d,g.e⟩

lemma Contest.paired_reverse (t : Contest G H .path .path x y) :
    Contest G H .path .path x.reverse y.reverse := t.reverse.turn.reverse.turn

lemma Contest.paired_swap (t : Contest G H .fork .fork x y) :
    Contest G H .fork .fork x.swap y.swap := t.swap.turn.swap.turn

lemma Contest.equal (t : Contest G H k k x y) (g : Joint x y)
    (a : x.A = y.A) (b : x.B = y.B) (c : x.C = y.C)
    (d : x.D = y.D) (e : x.E = y.E) : Nonempty (G ≃g H) := by
  apply t.iso rfl
  cases x; cases y
  simp only [Plan.mk.injEq]
  exact ⟨a,b,c,d,e,g.p,g.q,g.r,g.s⟩

lemma Site.to_good {s z : Site} : TwigTree.good (s.L+z.L) :=
  (good_plus _ _).mpr ⟨s.good,z.good⟩

/-- Outside a unit gap, both the gap and the entire outer packet are visible. -/
structure Ridge (d : ℕ) (L : Block) (e : ℕ) (M : Block) : Prop where
  gap : d = e
  packet : 1 < d → L = M

namespace Ridge

variable {i j d e : ℕ} {L M P Q : Block}

lemma turn (h : Ridge d L e M) : Ridge e M d L :=
  ⟨h.gap.symm,fun u => (h.packet (by rw [h.gap]; exact u)).symm⟩

lemma of_ticket {s z : Site} (g : 0 < d) (h : 0 < e) (c : s.m = z.m)
    (r : ticket (pin ℚ) s d = ticket (pin ℚ) z e) : Ridge d s.L e z.L := by
  have a := ticket_injective g h r
  exact ⟨a.1,fun u => steps_injective s.good z.good c (a.2 u)⟩

lemma of_fare (g : 0 < d) (h : 0 < e) (m : TwigTree.good L) (n : TwigTree.good M)
    (c : L.card = M.card) (r : fare (pin ℚ) i d L = fare (pin ℚ) i e M) :
    Ridge d L e M := by
  rcases eq_or_lt_of_le (show 1 ≤ d from g) with g|g <;>
    rcases eq_or_lt_of_le (show 1 ≤ e from h) with h|h
  · exact ⟨by omega,by omega⟩
  · subst d
    rw [no_fare] at r
    exact (cost_ne pin_free pin_ne h i n r.symm).elim
  · subst e
    rw [no_fare] at r
    exact (cost_ne pin_free pin_ne g i m r).elim
  have z := Nat.add_left_cancel (fare_injective g h m n r)
  subst e
  unfold fare at r
  exact ⟨rfl,fun _ => steps_injective m n c (mul_left_cancel₀ (pow_ne_zero _ pin_ne)
    (inv_injective (mul_left_cancel₀ (geo_ne pin_free (by omega)) r)))⟩

lemma toll_eq (v : K) (g : 0 < d) (h : Ridge d L e M) (a : i = j) :
    toll v i d L = toll v j e M := by
  rw [a,← h.gap]
  rcases eq_or_lt_of_le (show 1 ≤ d from g) with g|g
  · rw [← g,no_toll,no_toll]
  rw [h.packet g]

lemma opp (h : Ridge d L e M) (a : L+P = M+Q) : Ridge d P e Q := by
  refine ⟨h.gap,fun g => ?_⟩
  rw [h.packet g] at a
  exact add_left_cancel a

end Ridge


end Atlas
end LeafSplit
end

/- Margins -/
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


structure Margins (x y : Plan) : Prop where
  a : Ridge x.p x.A.L y.p y.A.L
  e : Ridge x.s x.E.L y.s y.E.L

lemma Margins.turn (h : Margins x y) : Margins y x := ⟨h.a.turn,h.e.turn⟩
lemma Margins.reverse (h : Margins x y) : Margins x.reverse y.reverse := ⟨h.e,h.a⟩

theorem light (t : Contest G H .path .path x y) (a : x.A.w = y.A.w)
    (b : x.A.w < x.E.w) (c : y.A.w < y.E.w) : x.p = y.p ∧ x.A = y.A := by
  have r := congrArg (coeff x.A.w) (series (u:=pin ℚ) t pin_free pin_ne)
  rw [path_light _ le_rfl b.le,path_light _ a.le (a.le.trans c.le),
    assign_eq,assign_ne b.ne.symm,assign_ne ((a.trans_lt c).ne.symm),
    a,assign_eq,add_zero,add_zero] at r
  have z := lead_injective x.hp y.hp (add_left_cancel r)
  exact ⟨z.1,Site.eq a z.2⟩

theorem unequal (t : Contest G H .path .path x y) (a : x.A.w = y.A.w)
    (e : x.E.w = y.E.w) (b : x.A.w < x.E.w) :
    Margins x y ∧ x.A = y.A := by
  obtain ⟨p,f⟩ := light t a b (by omega)
  have z := terminals pin_free (pin_ne (K:=ℚ)) t
  rw [ends,ends,f,p] at z
  have c : x.E.m = y.E.m := by rw [t.row.last,t.col.last,e]
  exact ⟨⟨⟨p,fun _ => congrArg Site.L f⟩,Ridge.of_ticket x.hs y.hs c (add_left_cancel z)⟩,f⟩

def inside (u : K) (x : Plan) :=
  toll u x.p x.q (x.A.L+x.B.L) + toll u (x.r+x.s) x.q (x.C.L+x.D.L+x.E.L) +
  toll u x.s x.r (x.E.L+x.D.L) + toll u (x.p+x.q) x.r (x.A.L+x.B.L+x.C.L)

theorem inner (t : Contest G H .path .path x y) (h : Margins x y)
    {u : K} (f : Spin.Free u) (z : u ≠ 0) : inside u x = inside u y := by
  have c := flux f z t
  have m := t.arms
  have g := t.span
  have p := h.a.gap
  have s := h.e.gap
  unfold Plan.span at g
  have r : x.q+x.r+x.s = y.q+y.r+y.s := by omega
  have q : x.p+x.q+x.r = y.p+y.q+y.r := by omega
  have ax : x.A.L+(x.B.L+x.C.L+x.D.L+x.E.L) = y.A.L+(y.B.L+y.C.L+y.D.L+y.E.L) := by
    simpa only [Plan.arms,add_assoc] using m
  have ex : x.E.L+(x.A.L+x.B.L+x.C.L+x.D.L) = y.E.L+(y.A.L+y.B.L+y.C.L+y.D.L) := by
    rw [add_comm x.E.L,add_comm y.E.L]
    exact m
  rw [Beacon.expand,Beacon.expand] at c
  dsimp only at c
  rw [h.a.toll_eq u x.hp rfl,(h.a.opp ax).toll_eq u x.hp r,
      h.e.toll_eq u x.hs rfl,(h.e.opp ex).toll_eq u x.hs q] at c
  unfold inside
  linear_combination c

lemma inner_first {u : K} (g : x.p < x.s) :
    coeff x.p (inside u x) = fare u x.p x.q (x.A.L+x.B.L) := by
  have q := x.hq
  have r := x.hr
  simp (disch := omega) only [inside,map_add,Beacon.low,add_zero,first Site.to_good]

theorem adjacent (t : Contest G H .path .path x y) (h : Margins x y)
    (g : x.p < x.s) (c : x.A.m+x.B.m = y.A.m+y.B.m) :
    Ridge x.q (x.A.L+x.B.L) y.q (y.A.L+y.B.L) := by
  have r := congrArg (coeff x.p) (inner t h pin_free (pin_ne (K:=ℚ)))
  rw [inner_first g,h.a.gap,inner_first (by rw [← h.a.gap,← h.e.gap]; exact g)] at r
  exact Ridge.of_fare x.hq y.hq Site.to_good Site.to_good
    (by rw [Multiset.card_add,Multiset.card_add]; exact c) r

theorem adjacent_gap (t : Contest G H .path .path x y) (h : Margins x y)
    (g : x.p < x.s) : x.q = y.q := by
  have r := congrArg (coeff x.p) (inner t h pin_free (pin_ne (K:=ℚ)))
  rw [inner_first g,h.a.gap,inner_first (by rw [← h.a.gap,← h.e.gap]; exact g)] at r
  let L := x.A.L+x.B.L
  let M := y.A.L+y.B.L
  have m : TwigTree.good L := Site.to_good
  have n : TwigTree.good M := Site.to_good
  rcases eq_or_lt_of_le (show 1 ≤ x.q from x.hq) with a|a <;> rcases eq_or_lt_of_le (show 1 ≤ y.q from y.hq) with b|b
  · omega
  · rw [← a,no_fare] at r
    exact (cost_ne pin_free pin_ne b y.p n r.symm).elim
  · rw [← b,no_fare] at r
    exact (cost_ne pin_free pin_ne a y.p m r).elim
  exact Nat.add_left_cancel (fare_injective a b m n r)

lemma align (t : Contest G H .path .path x y) (h : Margins x y)
    (d : x.p ≠ x.s) : Joint x y := by
  have p := h.a.gap
  have s := h.e.gap
  have m := t.span
  unfold Plan.span at m
  rcases lt_or_gt_of_ne d with f|f
  · have q := adjacent_gap t h f
    exact ⟨p,q,by omega,s⟩
  · have r : x.r = y.r := adjacent_gap t.paired_reverse h.reverse f
    exact ⟨p,by omega,r,s⟩

end Avenue


end Atlas
end LeafSplit
end
