import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part08

/- RootMass -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Prune
open Lens
variable {S : Type} [CommRing S] (ν : ℕ → S) (t : S) (φ : S →+* R)


variable {t φ ν} {p q : S[X]} {d w j : ℕ} {a b : R[X]}

lemma hubValue (ν : ℕ → S) (ht : IsLeftRegular t)
    {F : S[X]} {z : S} (e : sample t p = C (t^d)*F)
    (u : t*p.eval 1 = t^(d+w)*z) (hw : 2 ≤ w) :
    mom (base ν t) p = t^(d+1) *
      ((1-t*ν 0)*t^(w-2)*z + mom ν F) := by
  have r : p.eval 1 = t^(d+1)*(t^(w-2)*z) := by
    apply ht
    dsimp only
    rw [u,show d+w=d+1+(w-2)+1 by omega,pow_succ',pow_add t (d+1) (w-2)]
    ring
  rw [sampled,r,e,mom_mul,pow_succ']
  ring

theorem scales.value (ν : ℕ → S) (ht : IsLeftRegular t) (hz : φ t = 0)
    (r : scales t φ p d w b) (hw : 3 ≤ w) :
    ∃ z : S, mom (base ν t) p = t^(d+1)*z ∧ φ z = mom (φ ∘ ν) b := by
  obtain ⟨F,z,e,i,u⟩ := r
  refine ⟨_,hubValue ν ht e u (by omega),?_⟩
  rw [map_add,map_mul,map_mul,map_pow,hz,zero_pow (by omega : w-2 ≠ 0),
    mul_zero,zero_mul,zero_add,Spray.push_mom,i]

theorem scales.close (ν : ℕ → S) (ht : IsLeftRegular t) (hz : φ t = 0)
    (r : scales t φ p d w b) (hw : 2 ≤ w) :
    wire ν t φ (center (base ν t) p) d b := by
  obtain ⟨F,z,e,i,u⟩ := r
  let y : S := (1-t*ν 0)*t^(w-2)*z + mom ν F
  have h : mom (base ν t) p = t^(d+1)*y := hubValue ν ht e u hw
  refine ⟨⟨F-C (t*y), t^(w-2)*z - y,?_,?_,?_⟩,centered _ _ _⟩
  · rw [sample,center,sub_comp,C_comp,h,pow_succ,mul_assoc,map_mul,← sample,e,mul_sub]
  · rw [Polynomial.map_sub,i,map_C,map_mul,hz,zero_mul,map_zero,sub_zero]
  · rw [center,eval_sub,eval_C,mul_sub,u,h,show d+w=d+2+(w-2) by omega,
      pow_add t (d+2) (w-2),show d+2=d+1+1 by omega,pow_succ' t (d+1)]
    ring

end Prune
end LeafSplit
end

/- Advance -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Prune
open Lens
variable {S : Type} [CommRing S] (ν : ℕ → S) (t : S) (φ : S →+* R)


variable {t φ ν} {p q : S[X]} {d w j : ℕ} {a b : R[X]}

def slope (φ : S →+* R) (ν : ℕ → S) (b : R[X]) :=
  X*b + C (mom (φ ∘ ν) b)

lemma high {z : S} (ht : IsLeftRegular t)
    (e : t*p.eval 1 = t^(d+2)*z) :
    p.eval 1 = t^(d+1)*z := by
  apply ht
  dsimp only
  rw [e,pow_succ' t (d+1),mul_assoc]

lemma projection (ht : IsLeftRegular t) {z : S} {F : S[X]}
    (e : sample t p = C (t^d)*F) (u : t*p.eval 1 = t^(d+2)*z)
    (j : mom (base ν t) p = 0) :
    (1-t*ν 0)*z + mom ν F = 0 := by
  have g := high ht u
  rw [sampled,e,mom_mul,g] at j
  apply ht.pow (d+1)
  dsimp only
  rw [mul_zero,← j,pow_succ']
  ring

lemma shift (ht : IsLeftRegular t) {z : S} {F : S[X]}
    (e : sample t p = C (t^d)*F) (u : t*p.eval 1 = t^(d+2)*z)
    (j : mom (base ν t) p = 0) :
    mom (base ν t) (X*p) = t^(d+1)*(t*mom ν (X*F)-mom ν F) := by
  have g := projection ht e u j
  have e' : sample t (X*p) = C (t^(d+1))*(X*F) := by
    rw [sample,mul_comp,X_comp,← sample,e,pow_succ,map_mul]; ring
  rw [sampled,e',mom_mul,eval_mul,eval_X,high ht u]
  linear_combination (t^(d+1))*g

theorem wire.advance (ht : IsLeftRegular t) (hz : φ t = 0)
    (r : wire ν t φ p d b) :
    wire ν t φ (center (base ν t) (X*p)) (d+1) (slope φ ν b) := by
  obtain ⟨⟨F,z,e,i,u⟩,j⟩ := r
  have h := shift ht e u j
  let y := t*mom ν (X*F)-mom ν F
  refine ⟨⟨X*F-C y,ν 0*z-mom ν (X*F),?_,?_,?_⟩,centered _ _ _⟩
  · rw [sample,center,sub_comp,mul_comp,X_comp,← sample,e,C_comp,h,
      pow_succ,map_mul]
    unfold y
    rw [map_mul C (t^d) t]
    ring
  · rw [Polynomial.map_sub,Polynomial.map_mul,map_X,i,map_C]
    simp only [y,slope,map_sub,map_mul,hz,zero_mul,zero_sub,map_neg,sub_neg_eq_add,
      Spray.push_mom,i]
  · have g := projection ht e u j
    rw [center,eval_sub,eval_mul,eval_C,eval_X,high ht u,h,pow_succ' t (d+1+1),
      pow_succ' t (d+1)]
    linear_combination t^2 * t^d * g

end Prune
end LeafSplit
end

/- Runner -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Prune
open Lens
variable {S : Type} [CommRing S] (ν : ℕ → S) (t : S) (φ : S →+* R)


def down (m : ℕ → S) (q : S[X]) : ℕ → S[X]
  | 0 => q
  | i+1 => center m (X * down m q i)

def transfer (m : ℕ → R) (f : R[X]) : ℕ → R[X]
  | 0 => f
  | i+1 =>
    let y := transfer m f i
    X*y + C (mom m y)

def arm (m : ℕ → R) (i : ℕ) := transfer m (-1) (i-1)

def view (m : ℕ → R) : Shape → R[X]
  | .fan L => X * (L.map (arm m)).prod
  | .link a b k => view m a * transfer m (view m b) k

def vol : Shape → ℕ
  | .fan L => 1 + (L.map (fun i => i-1)).sum
  | .link a b k => vol a + (vol b+k)

variable {t φ ν} {p q : S[X]} {d j : ℕ} {a b : R[X]}

lemma wire.tip (ν : ℕ → S) (hz : φ t = 0) :
    wire ν t φ (center (base ν t) X) 0 (-1) := by
  refine ⟨⟨C t * X-C (base ν t 1),ν 0-t*ν 1,?_,?_,?_⟩,centered _ _ _⟩
  · simp [sample,center,mom_X]
  · simp [base,hz]
  · rw [center,eval_sub,eval_C,eval_X,mom_X,base]
    ring

lemma wire.downward (ht : IsLeftRegular t) (hz : φ t = 0)
    (r : wire ν t φ p d b) (k : ℕ) :
    wire ν t φ (down (base ν t) p k) (d+k) (transfer (φ ∘ ν) b k) := by
  induction k with
  | zero => exact r
  | succ k ih => exact wire.advance ht hz ih

def read (m : ℕ → S) (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (v : Fin n) :=
  root X (costs m X) G A v

variable (m : ℕ → S)
lemma tip (G : SimpleGraph (Fin n)) (v : Fin n) :
    read m G {v} v = X := root_tip _ _ _ _

lemma join (ht : G.IsTree) (h : Join G A B v w) :
    read m G (A ∪ B) v = read m G A v * center m (read m G B w) :=
  join_law _ _ ht h

lemma move (s : S[X]) (k : ℕ) :
    down m (center m (X * s)) k = down m s (k+1) := by
  induction k with
  | zero => rfl
  | succ k h => rw [down,h]; rfl

lemma across {k : ℕ} (ht : G.IsTree) (h : Span G A v B w D k) :
    read m G D v = read m G A v * down m (center m (read m G B w)) k := by
  induction h with
  | direct h => exact join _ ht h
  | step h _ ih => rw [ih,join _ ht h,tip,move]

end Prune
end LeafSplit
end

/- Deploy -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Prune
open Lens
variable {S : Type} [CommRing S] (ν : ℕ → S) (t : S) (φ : S →+* R)


variable {t φ} {k : ℕ}

lemma from_leaf (hz : φ t = 0) (h : G.IsTree) (ht : IsLeftRegular t)
    (s : Stick G B w k) :
    wire ν t φ (center (base ν t) (read (base ν t) G B w)) (k-1) (arm (φ ∘ ν) k) := by
  have r : center (base ν t) (read (base ν t) G B w) =
      down (base ν t) (center (base ν t) X) (k-1) := by
    induction s with
    | one => rw [tip]; rfl
    | @step B x y k s j ih =>
      have := s.pos
      rw [join _ h j,tip,ih,show k+1-1=k-1+1 by omega,down]
  rw [r]
  simpa only [Nat.zero_add,arm] using (wire.tip ν hz).downward ht hz (k-1)

lemma from_spider {L : Multiset ℕ} (hz : φ t = 0) (h : G.IsTree) (ht : IsLeftRegular t)
    (s : Spider G v A L) :
    scales t φ (read (base ν t) G A v) (1+(L.map (fun i => i-1)).sum) L.card
      (X * (L.map (arm (φ ∘ ν))).prod) := by
  induction s with
  | one => simpa [tip] using (scales.root (t:=t) (φ:=φ))
  | add _ t' j ih =>
    rw [join _ h j,Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,
      Multiset.map_cons,Multiset.prod_cons,add_comm (_ - 1),← add_assoc,
      mul_comm (arm _ _),← mul_assoc]
    exact ih.attach ht (from_leaf ν hz h ht t').1

theorem from_tree {a : Shape} (hz : φ t = 0) (h : G.IsTree) (ht : IsLeftRegular t)
    (s : Draw G A v a) :
    scales t φ (read (base ν t) G A v) (vol a) a.width (view (φ ∘ ν) a) := by
  induction s with
  | fan t' => exact from_spider ν hz h ht t'
  | link _ _ hb j ih ig =>
    rw [across _ h j]
    exact ih.attach ht (((ig.close ν ht hz hb).downward ht hz _).1)

theorem top_layer {a : Shape} (hz : φ t = 0) (h : G.IsTree) (ht : IsLeftRegular t)
    (s : Draw G A v a) (hw : 3 ≤ a.width) :
    ∃ z : S, mom (base ν t) (read (base ν t) G A v) = t^(vol a+1)*z ∧
      φ z = mom (φ ∘ ν) (view (φ ∘ ν) a) :=
  (from_tree ν hz h ht s).value ν ht hz hw

end Prune
end LeafSplit
end

/- High -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Prune
open Lens
variable {S : Type} [CommRing S] (ν : ℕ → S) (t : S) (φ : S →+* R)


lemma vol_eq (a : Shape) :
    vol a = 1 + (Spin.tips a |>.map (fun i => i-1)).sum + (Spin.gaps a).sum := by
  induction a with
  | fan L => simp [vol,Spin.tips,Spin.gaps]
  | link a b k i j =>
    rw [vol,i,j,Spin.tips,Spin.gaps,Multiset.map_add,Multiset.sum_add,Multiset.sum_cons,
      Multiset.sum_add]
    omega

def height (m : ℕ → R) (a : Shape) := mom m (view m a)

theorem invariant {a b : Shape} (m : ℕ → R) (h : G.IsTree) (h' : H.IsTree)
    (e : ∀ μ, countS G μ = countS H μ)
    (f : Draw G univ v a) (g : Draw H univ w b)
    (ha : 3 ≤ a.width) (hb : 3 ≤ b.width)
    (hd : vol a = vol b) :
    height m a = height m b := by
  let μ := fun i => C (m i)
  let φ : R[X] →+* R := evalRingHom 0
  have hz : φ X = 0 := by simp [φ]
  obtain ⟨x,hx,ix⟩ := top_layer μ hz h isRegular_X.1 f ha
  obtain ⟨y,hy,iy⟩ := top_layer μ hz h' isRegular_X.1 g hb
  have q : mom (base μ X) (read (base μ X) G univ v) =
      mom (base μ X) (read (base μ X) H univ w) := recover _ _ h h' e v w
  rw [hx,hy,hd] at q
  have hxy := (isRegular_X_pow (vol b+1)).1 q
  rw [hxy,iy] at ix
  have z : φ ∘ μ = m := by ext; simp [φ,μ]
  rw [z] at ix
  exact ix.symm

theorem readout {d e : Five} (m : ℕ → R)
    (p : Five.Pairing G H d e) : height m d.tree = height m e.tree := by
  obtain ⟨_,f⟩ := p.left.1
  obtain ⟨_,g⟩ := p.right.1
  apply invariant m p.tree p.tree' p.same f g p.left.2 p.right.2
  rw [vol_eq,vol_eq,p.read.2.1,p.read.2.2.1]

end Prune
end LeafSplit
end

/- Bend -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Layers
open Lens Prune

variable (x y u v r : R)


def test (i : ℕ) : R[X] := 0^i + X * (C u * C x^i + C v * C y^i)

abbrev Both (K : Type) [CommRing K] := (Polynomial K)[X]
def probeAt (p : Both R) : R[X] := p.eval (C r)
def steady (p : Both R) := (probeAt r p).coeff 0
def pulse (p : Both R) := (probeAt r p).coeff 1

variable (p q : Both R)

lemma triplet :
    mom (test x y u v) p =
      probeAt 0 p + X * (C u * probeAt x p + C v * probeAt y p) := by
  induction p using Polynomial.induction_on' with
  | add p q i j =>
    rw [map_add,i,j]
    simp only [probeAt,eval_add]
    ring
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial,mom_mul,mom_pow,test]
    simp only [probeAt,map_zero,eval_mul,eval_C,eval_pow,eval_X]
    ring

lemma steady_mul : steady r (p*q) = steady r p * steady r q := by
  simp [steady,probeAt]

lemma pulse_mul :
    pulse r (p*q) = pulse r p * steady r q + steady r p * pulse r q := by
  unfold pulse steady probeAt
  rw [eval_mul,coeff_mul]
  have e : Finset.HasAntidiagonal.antidiagonal (1:ℕ) = {(1,0),(0,1)} := by decide
  rw [e]
  simp

def clip : Both R := X * p + C (mom (test x y u v) p)

lemma observe :
    probeAt r (clip x y u v p) =
      C r * probeAt r p + probeAt 0 p + X * (C u * probeAt x p + C v * probeAt y p) := by
  rw [clip,triplet]
  simp only [probeAt,eval_add,eval_C,eval_mul,eval_X,add_assoc]

lemma steady_clip :
    steady r (clip x y u v p) = r * steady r p + steady 0 p := by
  rw [steady,observe]
  simp only [coeff_add,coeff_C_mul,coeff_X_mul_zero,add_zero]
  rfl

lemma pulse_clip :
    pulse r (clip x y u v p) =
      r*pulse r p + pulse 0 p + (u*steady x p + v*steady y p) := by
  rw [pulse,observe]
  simp only [coeff_add,coeff_C_mul,coeff_X_mul]
  rfl

end Layers
end LeafSplit
end

/- Beam -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Layers
open Lens Prune

variable (x y u v r : R)


def Beam (p : Both R) (A : R → R) (D : R → R → R) : Prop :=
  (∀ z, steady z p = A z) ∧
  (∀ z, pulse z p = u * D z x + v * D z y)

def across (A : R → R) (z : R) := z*A z + A 0
def thru (A : R → R) (D : R → R → R) (z b : R) := z*D z b + D 0 b + A b
def times (A B : R → R) (D E : R → R → R) (z b : R) :=
  D z b * B z + A z * E z b

lemma xray : Beam x y u v X id (fun _ _ => 0) := by
  constructor <;> intro r <;> simp [steady,pulse,probeAt,coeff_C]

lemma minus : Beam x y u v (-1) (fun _ => -1) (fun _ _ => 0) := by
  constructor <;> intro r <;> simp only [steady,pulse,probeAt,eval_neg,eval_one,coeff_neg,coeff_one] <;> simp

lemma unit : Beam x y u v 1 (fun _ => 1) (fun _ _ => 0) := by
  constructor <;> intro r <;> simp only [steady,pulse,probeAt,eval_neg,eval_one,coeff_neg,coeff_one] <;> simp

variable {x y u v} {p q : Both R} {A B : R → R} {D E : R → R → R}
lemma Beam.mul (f : Beam x y u v p A D) (g : Beam x y u v q B E) :
    Beam x y u v (p*q) (A*B) (times A B D E) := by
  constructor
  · intro z; rw [steady_mul,f.1,g.1]; rfl
  intro z
  rw [pulse_mul,f.2,g.2,f.1,g.1]
  unfold times
  ring

lemma Beam.step (f : Beam x y u v p A D) :
    Beam x y u v (clip x y u v p) (across A) (thru A D) := by
  constructor
  · intro z; rw [steady_clip,f.1,f.1]; rfl
  intro z
  rw [pulse_clip,f.2,f.2,f.1,f.1]
  unfold thru
  ring

def ray (A : R → R) : ℕ → R → R
  | 0 => A
  | i+1 => across (ray A i)

def bounce (A : R → R) (D : R → R → R) : ℕ → R → R → R
  | 0 => D
  | i+1 => thru (ray A i) (bounce A D i)

lemma Beam.iter (f : Beam x y u v p A D) (k : ℕ) :
    Beam x y u v (transfer (test x y u v) p k) (ray A k) (bounce A D k) := by
  induction k with
  | zero => exact f
  | succ k ih => exact ih.step

end Layers
end LeafSplit
end

/- Sprig -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Layers
open Lens Prune

variable (x y u v r : R)


def sign (r : R) (j : ℕ) : R := ray (fun _ => -1) (j-1) r
def group (L : Multiset ℕ) (r : R) := (L.map (sign r)).prod

def packet (L : Multiset ℕ) := (L.map (Prune.arm (test x y u v))).prod

lemma hasArm (L : Multiset ℕ) :
    ∃ D : R → R → R, ∀ x y u v, Beam x y u v (packet x y u v L) (group L) D := by
  induction L using Multiset.induction_on with
  | empty =>
    have h : (group 0 : R → R) = fun _ => 1 := by ext r; simp [group]
    exact ⟨fun _ _ => 0,fun x y u v => by simpa [h,packet] using unit x y u v⟩
  | cons i l h =>
    obtain ⟨D,h⟩ := h
    let A : R → R := fun _ => -1
    refine ⟨times (ray A (i-1)) (group l) (bounce A (fun _ _ => 0) (i-1)) D,?_⟩
    intro x y u v
    have f := ((minus x y u v).iter (i-1)).mul (h x y u v)
    have e : (group (i ::ₘ l) : R → R) = ray A (i-1)*group l := by
      ext z
      simp [group,sign,A]
    rw [e,packet,Multiset.map_cons,Multiset.prod_cons]
    exact f

def fluct (L : Multiset ℕ) : R → R → R := (hasArm (R:=R) L).choose

theorem arms (L : Multiset ℕ) :
    Beam x y u v (packet x y u v L) (group L) (fluct L) := (hasArm L).choose_spec _ _ _ _

lemma group_plus (L M : Multiset ℕ) :
    group (L+M) r = group L r * group M r := by
  simp [group]

lemma fluct_plus (L M : Multiset ℕ) :
    fluct (L+M) r y = fluct L r y * group M r + group L r * fluct M r y := by
  have g := (arms y y 1 0 (L+M)).2 r
  have h := ((arms y y 1 0 L).mul (arms y y 1 0 M)).2 r
  simp only [packet,Multiset.map_add,Multiset.prod_add,one_mul,zero_mul,add_zero] at g h
  exact g.symm.trans h

end Layers
end LeafSplit
end

/- Wave -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Layers
open Lens Prune

variable (x y u v r : R)


def kernel (x y : R) : ℕ → R
  | 0 => 0
  | k+1 => x * kernel x y k + kernel (0:R) y k + y^k

def shaft (a : Shape) := (Spin.gaps a).sum + 1
def face (a : Shape) (x : R) := x^shaft a * group (Spin.tips a) x
def skew : Shape → R → R → R
  | .fan _, _, _ => 0
  | .link a b k, x, y =>
     x^k * (skew a x y * face b x + face a x * skew b x y) +
       kernel x y k * face a x * face b y

def drift (a : Shape) (x y : R) :=
  x^shaft a * fluct (Spin.tips a) x y + skew a x y

lemma shaft_link (a b : Shape) (k : ℕ) :
    shaft (.link a b k) = shaft a + (shaft b + k) := by
  simp only [shaft,Spin.gaps,Multiset.sum_cons,Multiset.sum_add]
  omega

lemma face_zero (a : Shape) : face a (0:R) = 0 := by
  simp [face,shaft]

lemma skew_zero (a : Shape) : skew a (0:R) y = 0 := by
  induction a with
  | fan L => rfl
  | link a b k i j => simp [skew,face_zero,i]

lemma drift_zero (a : Shape) : drift a (0:R) y = 0 := by
  simp [drift,shaft,skew_zero]

lemma ray_face (a : Shape) (k : ℕ) :
    ray (face a) k x = x^k * face a x := by
  induction k generalizing x with
  | zero => simp [ray]
  | succ k h => rw [ray,across,h,h,face_zero,mul_zero,add_zero,pow_succ',mul_assoc]

lemma bounce_edge (a : Shape) (k : ℕ) :
    bounce (face a) (drift a) k x y =
      x^k * drift a x y + kernel x y k * face a y := by
  induction k generalizing x with
  | zero => simp [bounce,kernel]
  | succ k h =>
    rw [bounce,thru,h,h,ray_face,drift_zero,kernel,pow_succ]
    ring

end Layers
end LeafSplit
end

/- Contrast -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Layers
open Lens Prune

variable (x y u v r : R)


lemma package (a : Shape) :
    Beam x y u v (view (test x y u v) a) (face a) (drift a) := by
  induction a with
  | fan L =>
    have g : (face (.fan L) : R → R) = id * group L := by
      ext z
      simp [face,shaft,Spin.gaps,Spin.tips]
    have f : (drift (.fan L) : R → R → R) =
        times id (group L) (fun _ _ => 0) (fluct L) := by
      ext z b
      simp [drift,shaft,Spin.gaps,Spin.tips,skew,times]
    rw [g,f]
    exact (xray _ _ _ _).mul (arms _ _ _ _ _)
  | link a b k h j =>
    have g : (face (.link a b k) : R → R) = face a * ray (face b) k := by
      ext z
      rw [Pi.mul_apply,ray_face]
      unfold face
      rw [shaft_link,Spin.tips,group_plus,pow_add,pow_add]
      ring
    have f : (drift (.link a b k) : R → R → R) =
        times (face a) (ray (face b) k) (drift a) (bounce (face b) (drift b) k) := by
      ext z q
      rw [times,ray_face,bounce_edge,drift,shaft_link,Spin.tips,fluct_plus,skew,
        pow_add,pow_add]
      unfold face drift
      ring
    rw [g,f]
    exact h.mul (j.iter k)

lemma zero_at (a : Shape) : ∀ m : ℕ → R, (view m a).eval 0 = 0 := by
  induction a with
  | fan L => simp [view]
  | link a b k i j => intro m; rw [view,eval_mul,i,zero_mul]

lemma coeff2 (a : Shape) :
    (height (test x y u v) a).coeff 2 =
      u*(u*drift a x x + v*drift a x y) + v*(u*drift a y x + v*drift a y y) := by
  have z : probeAt 0 (view (test x y u v) a) = 0 := by simp [probeAt,zero_at]
  rw [height,triplet,z,zero_add,coeff_X_mul,coeff_add,coeff_C_mul,coeff_C_mul]
  exact congrArg₂ (·+·)
    (congrArg (u*·) ((package x y u v a).2 x)) (congrArg (v*·) ((package x y u v a).2 y))

end Layers
end LeafSplit
end

/- Twoside -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Layers
open Lens Prune

variable (x y u v r : R)


theorem equality {d e : Five} (p : Five.Pairing G H d e) :
    skew d.tree x y + skew d.tree y x = skew e.tree x y + skew e.tree y x := by
  have h (u v : R) :
      u*(u*drift d.tree x x + v*drift d.tree x y) +
        v*(u*drift d.tree y x + v*drift d.tree y y) =
      u*(u*drift e.tree x x + v*drift e.tree x y) +
        v*(u*drift e.tree y x + v*drift e.tree y y) := by
    rw [← coeff2,← coeff2,readout _ p]
  have a := h 1 1
  have b := h 1 0
  have c := h 0 1
  simp only [drift,shaft,p.read.2.1,p.read.2.2.1] at a b c
  linear_combination a-b-c

lemma sign_eq (k : ℕ) :
    ray (fun _ => -1) k x = -∑ i ∈ Finset.range (k+1), x^i := by
  induction k generalizing x with
  | zero => simp [ray]
  | succ k h =>
    rw [ray,across,h,h]
    have r : ∑ i ∈ Finset.range (k+1), (0:R)^i = 1 := by
      rw [Finset.sum_range_succ']
      simp
    rw [r,Finset.sum_range_succ' (fun i => x^i) (k+1)]
    simp only [pow_succ',← Finset.mul_sum,pow_zero]
    ring

lemma kernel_zero (k : ℕ) :
    kernel 0 y k = ∑ i ∈ Finset.range k, y^i := by
  induction k with
  | zero => simp [kernel]
  | succ k h => rw [kernel,zero_mul,zero_add,h,Finset.sum_range_succ]

end Layers
end LeafSplit
end

/- Divided -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Layers
open Lens Prune

variable (x y u v r : R)


def geo (x : R) (m : ℕ) := ∑ i ∈ Finset.range m, x^i

lemma geo_step (m : ℕ) : geo x (m+1) = geo x m + x^m :=
  Finset.sum_range_succ _ _

lemma geo_zero (m : ℕ) : geo (0:R) (m+1) = 1 := by
  rw [geo,Finset.sum_range_succ']
  simp

lemma geo_shift (m : ℕ) : geo x (m+1) = x * geo x m + 1 := by
  rw [geo,Finset.sum_range_succ',geo,Finset.mul_sum]
  simp [pow_succ']

lemma kernel_step (m : ℕ) :
    kernel x y (m+1) = x*kernel x y m + geo y (m+1) := by
  rw [kernel,kernel_zero,geo_step,geo,add_assoc]

theorem difference (m : ℕ) :
    (x-y)*kernel x y m = geo x (m+1) - geo y (m+1) := by
  induction m with
  | zero => simp [kernel,geo]
  | succ m h =>
    rw [kernel_step,geo_shift x (m+1),geo_shift y (m+1)]
    linear_combination x * h

theorem swap (m : ℕ) : kernel x y m = kernel y x m := by
  induction m with
  | zero => simp [kernel]
  | succ m h =>
    rw [kernel_step,kernel_step y x m,← h]
    linear_combination difference x y m

lemma geo_ray (m : ℕ) : sign x (m+1) = -geo x (m+1) := by
  rw [sign,sign_eq,Nat.add_sub_cancel,geo]

end Layers
end LeafSplit
end

/- CutList -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Layers
open Lens Prune

variable (x y u v r : R)


/-- Gap length equals k+1. The two subtrees exclude the interior of the gap. -/
structure Line where
  a : Shape
  b : Shape
  k : ℕ

namespace Line

def extend (c : Shape) (j : ℕ) (e : Line) : Line :=
  ⟨e.a.link c j,e.b,e.k⟩

def stack : Shape → Multiset Line
  | .fan _ => 0
  | .link a b k =>
    ⟨a,b,k⟩ ::ₘ ((stack a).map (extend b k) + (stack b).map (extend a k))

def send (e : Line) : R := kernel x y e.k * face e.a x * face e.b y

lemma face_join (a b : Shape) (j : ℕ) :
    face (a.link b j) x = x^j * face a x * face b x := by
  unfold face
  rw [shaft_link,Spin.tips,group_plus,pow_add,pow_add]
  ring

lemma edge (c : Shape) (j : ℕ) (e : Line) :
    send x y (extend c j e) = (x^j * face c x) * send x y e := by
  simp only [send,extend,face_join]
  ring

lemma attached (c : Shape) (j : ℕ) (L : Multiset Line) :
    ((L.map (extend c j)).map (send x y)).sum =
      (x^j * face c x) * (L.map (send x y)).sum := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons e l ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons,edge,ih,mul_add]

theorem open_edges (a : Shape) :
    ((stack a).map (send x y)).sum = skew a x y := by
  induction a with
  | fan L => simp [stack,skew]
  | link a b k i j =>
    rw [stack,Multiset.map_cons,Multiset.sum_cons,Multiset.map_add,Multiset.sum_add,
      attached,attached,i,j,skew]
    simp only [send]
    ring

def weigh (e : Line) : R :=
  (geo x (e.k+1) - geo y (e.k+1)) *
    (face e.a x * face e.b y + face e.a y * face e.b x)

lemma calc_edge (e : Line) :
    weigh x y e = (x-y) * (send x y e + send y x e) := by
  rw [weigh,← difference,send,send,swap y x]
  ring

lemma cumulate (L : Multiset Line) :
    (L.map (weigh x y)).sum =
      (x-y)*((L.map (send x y)).sum + (L.map (send y x)).sum) := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons e l ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons,ih]
    rw [calc_edge]
    ring

theorem table {d e : Five} (p : Five.Pairing G H d e) :
    ((stack d.tree).map (weigh x y)).sum =
      ((stack e.tree).map (weigh x y)).sum := by
  simp only [cumulate,open_edges,equality x y p]

end Line

end Layers
end LeafSplit
end

/- Atlas -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough


/-- A branching vertex with its degree minus two and lengths of the arms to leaves. -/
structure Site where
  w : ℕ
  L : Block
  pos : 0 < w
  good : TwigTree.good L

def Site.m (x : Site) := x.L.card
def Site.size (x : Site) := x.L.sum

lemma Site.eq {x y : Site} (h : x.w = y.w) (g : x.L = y.L) : x = y := by
  cases x; cases y
  simp only [Site.mk.injEq]
  exact ⟨h,g⟩

lemma Site.bound (x : Site) : x.m ≤ x.size := by
  have h := x.good
  unfold Site.m Site.size
  generalize x.L = t at *
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have q := h a (by simp)
    have y := ih (fun i z => h i (Multiset.mem_cons_of_mem z))
    rw [Multiset.card_cons,Multiset.sum_cons]; omega

/-- The four gaps count edges. On the fork, A and B are short ends,
C is the center, D is the elbow and E is the long end. -/
structure Plan where
  A : Site
  B : Site
  C : Site
  D : Site
  E : Site
  p : ℕ
  q : ℕ
  r : ℕ
  s : ℕ
  hp : 0 < p
  hq : 0 < q
  hr : 0 < r
  hs : 0 < s

namespace Plan

def pack (x : Plan) (k : Lens.Topology) : Five :=
  match k with
  | .path => ⟨.path,x.A.L,x.B.L,x.C.L,x.D.L,x.E.L,x.p-1,x.q-1,x.r-1,x.s-1⟩
  | .fork => ⟨.fork,x.E.L,x.D.L,x.C.L,x.A.L,x.B.L,x.s-1,x.r-1,x.p-1,x.q-1⟩
  | .star => ⟨.star,x.A.L,x.B.L,x.C.L,x.D.L,x.E.L,x.p-1,x.q-1,x.r-1,x.s-1⟩

structure Fits (x : Plan) (k : Lens.Topology) : Prop where
  fst : x.A.m = x.A.w+1
  last : x.E.m = x.E.w+1
  mid : match k with
    | .path => x.B.m = x.B.w ∧ x.C.m = x.C.w ∧ x.D.m = x.D.w
    | .fork => x.B.m = x.B.w+1 ∧ x.C.m + 1 = x.C.w ∧ x.D.m = x.D.w
    | .star => x.B.m = x.B.w+1 ∧ x.C.m + 2 = x.C.w ∧ x.D.m = x.D.w+1

def arms (x : Plan) := x.A.L+x.B.L+x.C.L+x.D.L+x.E.L
def gaps (x : Plan) : Block := Counts.quad x.p x.q x.r x.s
def body (x : Plan) := x.A.size+x.B.size+x.C.size+x.D.size+x.E.size
def span (x : Plan) := x.p+x.q+x.r+x.s
def total (x : Plan) := x.A.w+x.B.w+x.C.w+x.D.w+x.E.w

lemma arm_size (x : Plan) : x.arms.sum = x.body := by
  simp only [arms,body,Site.size,Multiset.sum_add]

lemma gap_size (x : Plan) : x.gaps.sum = x.span := by
  simp [gaps,span,Counts.quad,Nat.add_assoc]

lemma arm_card {x : Plan} {k : Lens.Topology} (f : x.Fits k) : x.arms.card = x.total+2 := by
  have a := f.fst
  have b := f.last
  have c := f.mid
  unfold Site.m at a b
  cases k <;> simp only [arms,Site.m,total,Multiset.card_add] at c ⊢ <;> omega

lemma pack_arms (x : Plan) (k : Lens.Topology) : Spin.tips (x.pack k).tree = x.arms := by
  cases k <;> simp only [pack,arms,Five.tree,Spin.tips] <;> ac_rfl

lemma pack_gaps (x : Plan) (k : Lens.Topology) : Spin.gaps (x.pack k).tree = x.gaps := by
  have a := Nat.sub_add_cancel x.hp
  have b := Nat.sub_add_cancel x.hq
  have c := Nat.sub_add_cancel x.hr
  have d := Nat.sub_add_cancel x.hs
  cases k <;>
    simp only [pack,gaps,Counts.quad,Five.tree,Spin.gaps,a,b,c,d,Multiset.cons_add,
      Multiset.zero_add,Multiset.cons_swap]

end Plan

structure Contest (G H : SimpleGraph (Fin n)) (k l : Lens.Topology) (x y : Plan) : Prop where
  row : x.Fits k
  col : y.Fits l
  seen : Five.Pairing G H (x.pack k) (y.pack l)

variable {x y : Plan} {k l : Lens.Topology}

namespace Contest
variable (t : Contest G H k l x y)
include t

lemma turn : Contest H G l k y x := ⟨t.col,t.row,t.seen.turn⟩

lemma arms : x.arms = y.arms := by
  simpa only [Plan.pack_arms] using t.seen.read.2.1

lemma gaps : x.gaps = y.gaps := by
  simpa only [Plan.pack_gaps] using t.seen.read.2.2.1

lemma total : x.total = y.total := by
  have h := congrArg Multiset.card t.arms
  rw [Plan.arm_card t.row,Plan.arm_card t.col] at h
  exact Nat.add_right_cancel h

lemma span : x.span = y.span := by rw [← Plan.gap_size,← Plan.gap_size,t.gaps]

lemma body : x.body = y.body := by rw [← Plan.arm_size,← Plan.arm_size,t.arms]

lemma iso (a : k = l) (b : x = y) : Nonempty (G ≃g H) := by
  subst y l
  exact Five.Seen.iso t.seen.tree t.seen.tree' t.seen.left t.seen.right

end Contest

end Atlas
end LeafSplit
end

/- Realize -/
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


lemma good_plus (u v : Block) : TwigTree.good (u+v) ↔ TwigTree.good u ∧ TwigTree.good v := by
  simp [TwigTree.good,or_imp,forall_and]

lemma allGood {d : Five} (s : Five.Seen G d) :
    TwigTree.good d.A ∧ TwigTree.good d.B ∧ TwigTree.good d.C ∧
    TwigTree.good d.D ∧ TwigTree.good d.E := by
  obtain ⟨_,f⟩ := s.1
  have v := (Spin.valid f).1
  unfold Five.tree at v
  cases hk : d.kind <;> simp only [hk,Spin.tips,good_plus] at v <;> tauto

lemma newPlan {d : Five} (s : Five.Seen G d) :
    ∃ x : Plan, x.pack d.kind = d ∧ x.Fits d.kind := by
  have z := Bough.valid s
  obtain ⟨ha,hb,hc,hd,he⟩ := allGood s
  rcases d with ⟨k,a,b,c,d,e,i,j,r,p⟩
  cases k <;> simp only [Counts.Valid,load] at z
  · refine ⟨⟨⟨a.card-1,a,by omega,ha⟩,⟨b.card,b,by omega,hb⟩,
        ⟨c.card,c,by omega,hc⟩,⟨d.card,d,by omega,hd⟩,⟨e.card-1,e,by omega,he⟩,
        i+1,j+1,r+1,p+1,by omega,by omega,by omega,by omega⟩,rfl,?_⟩
    refine ⟨?_,?_,?_,?_,?_⟩ <;> simp only [Site.m] <;> omega
  · refine ⟨⟨⟨d.card-1,d,by omega,hd⟩,⟨e.card-1,e,by omega,he⟩,
        ⟨c.card+1,c,by omega,hc⟩,⟨b.card,b,by omega,hb⟩,⟨a.card-1,a,by omega,ha⟩,
        r+1,p+1,j+1,i+1,by omega,by omega,by omega,by omega⟩,rfl,?_⟩
    refine ⟨?_,?_,?_,?_,?_⟩ <;> simp only [Site.m] <;> omega
  · refine ⟨⟨⟨a.card-1,a,by omega,ha⟩,⟨b.card-1,b,by omega,hb⟩,
        ⟨c.card+2,c,by omega,hc⟩,⟨d.card-1,d,by omega,hd⟩,⟨e.card-1,e,by omega,he⟩,
        i+1,j+1,r+1,p+1,by omega,by omega,by omega,by omega⟩,rfl,?_⟩
    refine ⟨?_,?_,?_,?_,?_⟩ <;> simp only [Site.m] <;> omega

def Plan.reverse (x : Plan) : Plan :=
  ⟨x.E,x.D,x.C,x.B,x.A,x.s,x.r,x.q,x.p,x.hs,x.hr,x.hq,x.hp⟩

lemma Plan.Fits.reverse (h : x.Fits .path) : x.reverse.Fits .path :=
  ⟨h.last,h.fst,h.mid.2.2,h.mid.2.1,h.mid.1⟩

def Plan.swap (x : Plan) : Plan :=
  ⟨x.B,x.A,x.C,x.D,x.E,x.q,x.p,x.r,x.s,x.hq,x.hp,x.hr,x.hs⟩

lemma Plan.Fits.swap (h : x.Fits .fork) : x.swap.Fits .fork :=
  ⟨h.mid.1,h.last,h.fst,h.mid.2⟩

lemma reversed (ht : G.IsTree) (h : Five.Seen G (x.pack .path)) :
    Five.Seen G (x.reverse.pack .path) := by
  obtain ⟨⟨p,k⟩,j⟩ := h
  refine ⟨⟨p,Draw.swap ht k⟩,j⟩

lemma switched (ht : G.IsTree) (h : Five.Seen G (x.pack .fork)) :
    Five.Seen G (x.swap.pack .fork) := by
  obtain ⟨⟨p,k⟩,j⟩ := h
  refine ⟨⟨p,Draw.swap ht k⟩,j⟩

lemma Contest.reverse (t : Contest G H .path k x y) :
    Contest G H .path k x.reverse y := by
  have p := t.seen
  exact ⟨t.row.reverse,t.col,p.tree,p.tree',p.same,reversed p.tree p.left,p.right⟩

lemma Contest.swap (t : Contest G H .fork k x y) :
    Contest G H .fork k x.swap y := by
  have p := t.seen
  exact ⟨t.row.swap,t.col,p.tree,p.tree',p.same,switched p.tree p.left,p.right⟩

end Atlas
end LeafSplit
end

/- CasesEnd -/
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


open Bough.Counts

structure Weights (x y : Plan) : Prop where
  a : x.A.w = y.A.w
  b : x.B.w = y.B.w
  c : x.C.w = y.C.w
  d : x.D.w = y.D.w
  e : x.E.w = y.E.w

lemma Weights.turn (h : Weights x y) : Weights y x :=
  ⟨h.a.symm,h.b.symm,h.c.symm,h.d.symm,h.e.symm⟩

lemma packKind (x : Plan) (k : Lens.Topology) : (load (x.pack k)).kind = k := by
  cases k <;> rfl

lemma weights {k : Lens.Topology} (f : x.Fits k) (g : y.Fits k)
    (e : load (x.pack k) = load (y.pack k)) : Weights x y := by
  obtain ⟨a,b,c⟩ := f
  obtain ⟨i,j,u⟩ := g
  cases k <;>
    simp only [Plan.pack,load,Counts.mk.injEq,Site.m] at a b c i j u e <;>
    constructor <;> omega

def Done (a b : Counts) : Prop :=
  ∀ {n : ℕ} {G H : SimpleGraph (Fin n)} {k l : Lens.Topology} {x y : Plan},
    Contest G H k l x y → load (x.pack k) = a → load (y.pack l) = b → Nonempty (G ≃g H)

lemma Done.turn {a b : Counts} (h : Done a b) : Done b a := by
  intro n G H k l x y t f g
  obtain ⟨u⟩ := h t.turn g f
  exact ⟨u.symm⟩

lemma Done.orient {a b c : Counts} (e : Forward a b) (h : Done b c) : Done a c := by
  cases e with
  | idem => exact h
  | rev a b c d e =>
    intro n G H k l x y t f g
    have h1 : k = .path := (packKind x k).symm.trans (congrArg Counts.kind f)
    subst k
    refine h t.reverse ?_ g
    simp only [Plan.pack,load,Plan.reverse,Counts.mk.injEq] at f ⊢
    tauto

def Fixed (k : Lens.Topology) :=
  ∀ {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan},
    Contest G H k k x y → Weights x y → Nonempty (G ≃g H)

def StarCase :=
  ∀ {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan},
    Contest G H .star .star x y → x.C.w = y.C.w → Nonempty (G ≃g H)

def Slanted := ∀ {a b : ℕ}, a ≠ b →
  Done (rowP a b a (a+b) b) (rowP a (a+b) b a b)

def Curved := ∀ {x y : Counts} {b : ℕ} {t u : Block},
  Bent x b t u → Bent y b t u → Done x y

lemma doneForkSwap (q : Fixed .fork) (a b c d e : ℕ) :
    Done (rowF a b c d e) (rowF a b c e d) := by
  intro n G H k l x y t f g
  have h1 : k = .fork := (packKind x k).symm.trans (congrArg Counts.kind f)
  have h2 : l = .fork := (packKind y l).symm.trans (congrArg Counts.kind g)
  subst k l
  apply q t.swap
  apply weights t.swap.row t.col
  simp only [Plan.pack,Plan.swap,load,rowF,Counts.mk.injEq] at f g ⊢
  simp [f,g]

lemma doneStar (q : StarCase) {a b c d e i j u v : ℕ} :
    Done (rowS a b c d e) (rowS i j c u v) := by
  intro n G H k l x y t f g
  have h1 : k = .star := (packKind x k).symm.trans (congrArg Counts.kind f)
  have h2 : l = .star := (packKind y l).symm.trans (congrArg Counts.kind g)
  subst k l
  apply q t
  have z : x.C.L.card = y.C.L.card := (congrArg Counts.c f).trans (congrArg Counts.c g).symm
  rw [← t.row.mid.2.1,← t.col.mid.2.1, Site.m, Site.m, z]

lemma complete (p : Fixed .path) (f : Fixed .fork) (s : StarCase) (d : Slanted) (b : Curved)
    {i j : Counts} (h : Agreement i j) : Done i j := by
  induction h with
  | same =>
    intro n G H k l x y t q r
    have l1 := q.trans r.symm
    have u : k = l := by rw [← packKind x k,← packKind y l]; exact congrArg Counts.kind l1
    subst l
    have w := weights t.row t.col l1
    cases k with
    | path => exact p t w
    | fork => exact f t w
    | star => exact s t w.c
  | flip _ _ _ ih => exact ih.turn
  | orient v _ ih => exact ih.orient v
  | fork => exact doneForkSwap f _ _ _ _ _
  | star => exact doneStar s
  | diagonal u => exact d u
  | elbow a g => exact b a g

theorem assemble (p : Fixed .path) (f : Fixed .fork) (s : StarCase) (d : Slanted) (b : Curved)
    {x y : Five} (t : Five.Pairing G H x y) : Nonempty (G ≃g H) := by
  obtain ⟨u,h,z⟩ := newPlan t.left
  obtain ⟨v,g,w⟩ := newPlan t.right
  have q : Contest G H x.kind y.kind u v := ⟨z,w,by rw [h,g]; exact t⟩
  exact complete p f s d b (Counts.classify t) q (congrArg load h) (congrArg load g)

end Atlas
end LeafSplit
end

/- Drawing -/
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


def volume : Shape → ℕ
  | .fan T => T.sum
  | .link a b j => volume a + volume b + (j+1)

def cutList : Shape → Multiset Cut
  | .fan _ => 0
  | .link a b j =>
      ⟨volume b + 1,(Spin.tips b).card,j⟩ ::ₘ (cutList a + cutList b)

lemma volume_sum (a : Shape) :
    volume a = (Spin.tips a).sum + (Spin.gaps a).sum := by
  induction a with
  | fan T => simp [volume,Spin.tips,Spin.gaps]
  | link a b j h g =>
    rw [volume,h,g,Spin.tips,Spin.gaps,Multiset.sum_cons,Multiset.sum_add,Multiset.sum_add]
    omega

lemma volume_card {a : Shape} (p : Draw G A v a) :
    A.card = volume a + 1 := by
  induction p with
  | fan s =>
    induction s with
    | one => simp [volume]
    | add _ g j ih =>
      have hs := g.size
      simp only [volume,Multiset.sum_cons,card_union_of_disjoint j.dj] at ih ⊢
      omega
  | link _ _ _ j ih ig => rw [span_order j,volume,ih,ig]; omega

lemma framed {a : Shape} (p : Draw G A v a) :
    Frame G A v a.width (Spin.tips a) (cutList a) := by
  induction p with
  | fan s => exact .bud s
  | link f g h j ih ig =>
    simp only [Shape.width,Spin.tips,cutList,← volume_card g]
    exact .grow ih ig h j

lemma order {k : Lens.Topology} (h : Five.Seen G (x.pack k)) :
    n = x.body+x.span+1 := by
  obtain ⟨w,z⟩ := h.1
  have q := volume_card z
  rw [volume_sum,Plan.pack_arms,Plan.pack_gaps,Plan.arm_size,Plan.gap_size,
    card_univ,Fintype.card_fin] at q
  exact q

abbrev Point := ℕ × ℕ

namespace Plot

def up (e : Cut) : Point := (e.a,e.l)
def dn (e : Cut) : Point := (e.a+(e.k+1),e.l+1)

def both (f : Cut → Point) (n m : ℕ) (T : Multiset Cut) : Multiset Point :=
  (T.map f) + (T.map fun e => f (Grid.rev n m e))

lemma score (n m d r : ℕ) (T : Multiset Cut) :
    Grid.tally n m d r T = ((both up n m T).count (d,r) : ℤ) - (both dn n m T).count (d,r) := by
  induction T using Multiset.induction_on with
  | empty => simp [Grid.tally,both]
  | cons e T ih =>
    simp only [Grid.tally,both,Multiset.map_cons,Multiset.sum_cons,
      Multiset.count_add,Multiset.count_cons,Nat.cast_add] at ih ⊢
    rw [ih]
    simp only [Grid.stepAt,up,dn,Prod.mk.injEq,eq_comm,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    ring

lemma ledger {n m : ℕ} {T U : Multiset Cut}
    (h : ∀ d r, Grid.tally n m d r T = Grid.tally n m d r U) :
    both up n m T + both dn n m U = both up n m U + both dn n m T := by
  apply Multiset.ext.mpr
  rintro ⟨d,r⟩
  have q := h d r
  rw [score,score] at q
  rw [Multiset.count_add,Multiset.count_add]
  omega

end Plot

end Atlas
end LeafSplit
end

/- Prongs -/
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


/-- One orientation is selected, from the center of the skeleton toward an end. -/
structure Prong where
  L : Block
  w : ℕ
  u : ℕ
  g : ℕ

def twig (t : Site) (g : ℕ) : Prong := ⟨t.L,t.w,0,g⟩

def joint (t z : Site) (u g : ℕ) : Prong := ⟨t.L + z.L,t.w+z.w,u,g⟩

def Plan.limbs (x : Plan) (k : Lens.Topology) : Multiset Prong :=
  match k with
  | .path =>
    twig x.A x.p ::ₘ twig x.E x.s ::ₘ joint x.A x.B x.p x.q ::ₘ joint x.E x.D x.s x.r ::ₘ 0
  | .fork =>
    twig x.A x.p ::ₘ twig x.B x.q ::ₘ twig x.E x.s ::ₘ joint x.E x.D x.s x.r ::ₘ 0
  | .star =>
    twig x.A x.p ::ₘ twig x.B x.q ::ₘ twig x.D x.r ::ₘ twig x.E x.s ::ₘ 0

def Prong.base (u : Prong) := u.L.sum + u.u

def Prong.cut (u : Prong) : Cut := ⟨u.base+1,u.L.card,u.g-1⟩

structure Prong.Sound (x : Plan) (u : Prong) : Prop where
  live : 0 < u.g
  within : u.u+u.g ≤ x.span
  inc : u.L ≤ x.arms
  leaves : u.L.card = u.w + 1
  few : u.w < x.total

set_option maxHeartbeats 900000 in
lemma Plan.Fits.limbs_sound (h : x.Fits k) :
    ∀ u ∈ x.limbs k, Prong.Sound x u := by
  have a := h.fst
  have b := h.last
  have c := h.mid
  have A := x.A.pos
  have B := x.B.pos
  have C := x.C.pos
  have D := x.D.pos
  have E := x.E.pos
  have p := x.hp
  have q := x.hq
  have r := x.hr
  have s := x.hs
  cases k <;> simp only [Site.m] at a b c <;>
    intro u g <;> simp only [Plan.limbs,Multiset.mem_cons,Multiset.notMem_zero,or_false] at g <;>
    rcases g with rfl|rfl|rfl|rfl <;> constructor <;>
    simp only [twig,joint,Plan.span,Plan.arms,Plan.total,Multiset.card_add]
  all_goals first | omega | (apply Multiset.le_iff_count.mpr; intro i; simp only [Multiset.count_add]; omega)

lemma Plan.cutList (x : Plan) (k : Lens.Topology) :
    LeafSplit.Atlas.cutList (x.pack k).tree = (x.limbs k).map Prong.cut := by
  have p := Nat.sub_add_cancel x.hp
  have q := Nat.sub_add_cancel x.hq
  have r := Nat.sub_add_cancel x.hr
  have s := Nat.sub_add_cancel x.hs
  cases k <;>
    simp only [pack,limbs,Five.tree,LeafSplit.Atlas.cutList,volume,Spin.tips,twig,joint,
      Prong.cut,Prong.base,p,q,r,s,Multiset.sum_add,Multiset.map_cons,Multiset.map_zero,
      Multiset.cons_add,Multiset.zero_add,Nat.add_zero,Multiset.cons_swap,add_comm]

end Atlas
end LeafSplit
end
