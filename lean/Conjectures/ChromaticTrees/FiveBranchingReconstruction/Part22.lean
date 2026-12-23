import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part13
import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part11
import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part10

/- Echo -/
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

open Coin

namespace Chime

variable {a b c d e f t u : K} {p q : Tube K} {i j w : ℕ}


/-- The two logarithmic derivatives at the origin. -/
def Sound (p : Tube K) (a b c : K) : Prop :=
  ∃ F : K⟦X⟧, Jet.lift F = p ∧ constantCoeff F = a ∧ coeff 1 F = a*b ∧
    2 * coeff 2 F = a*(b^2+c)

namespace Sound

lemma expand (F G : K⟦X⟧) : coeff 2 (F*G) =
    constantCoeff F * coeff 2 G + coeff 1 F * coeff 1 G + coeff 2 F * constantCoeff G := by
  have e : antidiagonal (2:ℕ) = {((0:ℕ),(2:ℕ)),(1,1),(2,0)} := by decide
  rw [coeff_mul,e]
  simp [add_assoc]

lemma base (h : Sound p a b c) : Tip p 0 a := by
  obtain ⟨F,rfl,rfl,_⟩ := h
  exact Tip.start _

lemma fixed (a : K) : Sound (dot a) a 0 0 := by
  refine ⟨C a,rfl,constantCoeff_C _,?_,?_⟩ <;> simp

lemma one : Sound (1:Tube K) 1 0 0 := by simpa using fixed (1:K)

lemma line (a : K) : Sound (1 + dot a * pin K) 1 a (-(a^2)) := by
  refine ⟨1 + C a * X,by rw [map_add,map_one,map_mul]; rfl,?_,?_,?_⟩ <;> simp

lemma times (h : Sound p a b c) (g : Sound q d e f) :
    Sound (p*q) (a*d) (b+e) (c+f) := by
  obtain ⟨F,rfl,hF,bF,cF⟩ := h
  obtain ⟨G,rfl,hG,bG,cG⟩ := g
  refine ⟨F*G,map_mul _ _ _,by rw [map_mul,hF,hG],?_,?_⟩
  · rw [coeff_one_mul,hF,hG,bF,bG]
    ring
  rw [expand,hF,hG,bF,bG]
  linear_combination d*cF + a*cG

lemma inv (h : Sound p 1 b c) : Sound p⁻¹ 1 (-b) (-c) := by
  obtain ⟨F,rfl,hF,bF,cF⟩ := h
  have e := PowerSeries.mul_inv_cancel F (by rw [hF]; exact one_ne_zero)
  have v : constantCoeff F⁻¹ = 1 := by rw [constantCoeff_inv,hF,inv_one]
  have l : coeff 1 F⁻¹ = 1*(-b) := by
    have r := congrArg (coeff 1) e
    rw [coeff_one_mul,v,hF,bF,Spin.Rate.one.2] at r
    linear_combination r
  refine ⟨F⁻¹,?_,v,l,?_⟩
  · exact (inv_eq_of_mul_eq_one_right (by rw [← map_mul,e,map_one])).symm
  have r := congrArg (coeff 2) e
  rw [expand,hF,v,bF,l] at r
  simp at r
  linear_combination 2*r - cF

lemma unique (h : Sound p a b c) (g : Sound p d e f) (u : a ≠ 0) : c = f := by
  obtain ⟨F,rfl,rfl,hF,kF⟩ := h
  obtain ⟨G,Gv,rfl,hG,kG⟩ := g
  have z := embed Gv
  subst G
  have i := mul_left_cancel₀ u (hF.symm.trans hG)
  subst e
  exact add_left_cancel (mul_left_cancel₀ u (kF.symm.trans kG))

end Sound

end Chime

end Atlas
end LeafSplit
end

/- Notes -/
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

open Coin

namespace Chime

variable {a b c d e f t u : K} {p q : Tube K} {i j w : ℕ}


def ratio (a : K) := a/(1-a)

def boost (t : K) (i : ℕ) := ratio (t^i)

def spanQ (t : K) (i : ℕ) := (1-t)^2*boost t i*(1+boost t i)
def barB (t : K) (i : ℕ) := 1 + (1-t)*boost t i

lemma ratio_eq (h : 1-a ≠ 0) : (1-a)*ratio a = a := by
  rw [ratio,mul_div_cancel₀ _ h]

namespace Sound

lemma offset (h : Sound p (-a) b c) (s : 1-a ≠ 0) :
    Sound (1+p) (1-a) (-ratio a*b) (-ratio a*c-ratio a*(1+ratio a)*b^2) := by
  obtain ⟨F,rfl,v,r,z⟩ := h
  have g := ratio_eq s
  refine ⟨1+F,by rw [map_add,map_one],by rw [map_add,map_one,v,sub_eq_add_neg],?_,?_⟩
  · rw [map_add,Spin.Rate.one.2,r]
    linear_combination b*g
  rw [map_add,show coeff 2 (1:K⟦X⟧) = 0 by simp,zero_add,z]
  linear_combination (c+b^2)*g

lemma correct (h : Sound p a b c) (v : Tip (q-p) 2 (a*d)) :
    Sound q a b (c+2*d) := by
  obtain ⟨F,rfl,hF,lF,kF⟩ := h
  obtain ⟨G,hG,y⟩ := v
  rw [show (2:ℤ) = ((2:ℕ):ℤ) by decide,zpow_natCast] at y
  refine ⟨F+X^2*G,?_,?_,?_,?_⟩
  · rw [map_add,map_mul,map_pow]
    change Jet.lift F + pin K ^ 2 * Jet.lift G = q
    rw [← y]; ring
  · rw [map_add,map_mul,map_pow,constantCoeff_X,hF]
    ring
  · rw [map_add,coeff_X_pow_mul',ite_eq_right (by decide),add_zero,lF]
  rw [map_add,coeff_X_pow_mul',ite_eq_left (by decide),tsub_self,coeff_zero_eq_constantCoeff,hG]
  linear_combination kF

end Sound

end Chime

end Atlas
end LeafSplit
end

/- Belts -/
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

open Coin

namespace Chime

namespace Band


abbrev F := Tube ℚ
abbrev T := pin ℚ
def B (i : ℕ) := barB T i
def Q (i : ℕ) := spanQ T i
def U (i : ℕ) := 1-T^i

variable {p q : F} {a b c : ℚ} {i j d e : ℕ} {W : Block}

lemma nz (h : 0 < i) : U i ≠ 0 := pin_free _ h
lemma solid (h : 0 < i) : Tip (U i) 0 1 := Tip.small h
lemma dry : Tip (1-T) 0 1 := by simpa only [U,pow_one] using solid (i:=1) (by decide)
lemma clear : 1-T ≠ 0 := dry.atOne

lemma core (h : 0 < i) : B i = U (i+1)/U i := by
  have x : 1-T^i ≠ 0 := nz h
  unfold B U barB boost ratio
  field_simp
  ring

lemma depth (h : 0 < i) : Q i = T^i*((1-T)^2/(U i)^2) := by
  have x : 1-T^i ≠ 0 := nz h
  unfold U Q spanQ boost ratio
  field_simp
  ring

lemma face (h : 0 < i) : Tip (B i) 0 1 := by
  rw [core h]
  simpa only [sub_zero,div_one] using (solid (Nat.succ_pos i)).div (solid h) one_ne_zero

lemma Qone : Q 1 = T := by
  rw [depth (by decide),pow_one,U,pow_one,div_self (pow_ne_zero _ clear),mul_one]

lemma Bfirst : B 1 = 1+T := by
  rw [core (by decide),U,U,pow_one,div_eq_iff clear]
  ring

lemma gap (h : 0 < i) (k : i < j) :
    B i-B j = T^i * ((1-T)*U (j-i)/(U i*U j)) := by
  have m := lt_trans h k
  have x := nz h
  have y := nz m
  rw [core h,core m]
  field_simp
  unfold U
  rw [show T^j = T^i*T^(j-i) by rw [← pow_add,Nat.add_sub_of_le k.le],
    pow_succ,pow_succ,show T^j = T^i*T^(j-i) by rw [← pow_add,Nat.add_sub_of_le k.le]]
  ring

lemma gap_tip (h : 0 < i) (k : i < j) :
    Tip (B i-B j) (i:ℤ) 1 := by
  rw [gap h k]
  have z := (dry.mul (solid (Nat.sub_pos_of_lt k))).div
    ((solid h).mul (solid (lt_trans h k))) (by simp)
  rw [sub_zero,one_mul,div_one] at z
  simpa only [one_mul] using (Tip.degree i).mul z

lemma Qtip (h : 0 < i) : Tip (Q i) (i:ℤ) 1 := by
  rw [depth h]
  have z := (dry.pow 2).div ((solid h).pow 2) (by simp)
  rw [sub_zero,one_pow,div_one] at z
  simpa only [one_mul] using (Tip.degree i).mul z

lemma term (h : 0 < i) (a : ℚ) : Tip ((a:F)*Q i) (i:ℤ) a := by
  have d := (Tip.along a).twist (Qtip h)
  rw [show dot a = (a:F) by simpa using (map_ratCast (dot (K:=ℚ)) a),mul_one] at d
  exact d

lemma flip {r : ℤ} (h : Tip p r a) : Tip (-p) r (-a) :=
  by simpa only [zero_sub] using (Tip.empty _).minus h

end Band

end Chime

end Atlas
end LeafSplit
end

/- Dissonance -/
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

open Coin

namespace Chime

namespace Band

variable {p q : F} {a b c : ℚ} {i j d e : ℕ} {W : Block}


lemma pulses (h : 1 < i) : U (i-1)*U (i+1) = (U i)^2 - T^(i-1)*(1-T)^2 := by
  have f : T^i = T^(i-1)*T := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ i)]
  unfold U
  rw [pow_succ,f]
  ring

lemma separated (h : 1 < i) (k : 1 < j)
    (e : U (i-1)*U (i+1)*(U j)^2 = U (j-1)*U (j+1)*(U i)^2) : i = j := by
  rw [pulses h,pulses k] at e
  have t : T^(i-1)*(U j)^2 = T^(j-1)*(U i)^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 clear)
    linear_combination -e
  have x := (Tip.degree (K:=ℚ) (i-1)).mul ((solid (show 0 < j by omega)).pow 2)
  have y := (Tip.degree (K:=ℚ) (j-1)).mul ((solid (show 0 < i by omega)).pow 2)
  change Tip (T^(i-1)*(U j)^2) _ _ at x
  rw [t] at x
  have l := x.index y (by simp) (by simp)
  omega

def dissonance (i j : ℕ) :=
  (B (i-1)-B (i+j))*(B j-B (i+j)) - (B (j-1)-B (i+j))*(B i-B (i+j))

lemma dissonance_faint (h : 1 < i) (k : 1 < j) :
    Tip (dissonance i j) ((i+j-1:ℕ):ℤ) 0 := by
  have m := (gap_tip (by omega : 0 < i-1) (by omega : i-1 < i+j)).times
    (gap_tip (by omega : 0 < j) (by omega : j < i+j))
  have n := (gap_tip (by omega : 0 < j-1) (by omega : j-1 < i+j)).times
    (gap_tip (by omega : 0 < i) (by omega : i < i+j))
  rw [show ((i-1:ℕ):ℤ)+j=((i+j-1:ℕ):ℤ) by omega] at m
  rw [show ((j-1:ℕ):ℤ)+i=((i+j-1:ℕ):ℤ) by omega] at n
  simpa only [dissonance,sub_self] using m.minus n

lemma dissonance_ne (h : 1 < i) (k : 1 < j) (v : i ≠ j) : dissonance i j ≠ 0 := by
  have a : 0 < i := by omega
  have b : 0 < j := by omega
  have l : 0 < i-1 := by omega
  have r : 0 < j-1 := by omega
  intro z
  have y := sub_eq_zero.mp z
  rw [gap l (by omega : i-1 < i+j),gap b (by omega : j < i+j),
    gap r (by omega : j-1 < i+j),gap a (by omega : i < i+j),
    show i+j-(i-1) = j+1 by omega, show i+j-(j-1) = i+1 by omega,
    Nat.add_sub_cancel,Nat.add_sub_cancel_left,mul_mul_mul_comm (T^(i-1)),
    mul_mul_mul_comm (T^(j-1)),← pow_add,← pow_add,
    show i-1+j = j-1+i by omega] at y
  replace y := mul_left_cancel₀ (pow_ne_zero _ (pin_ne (K:=ℚ))) y
  have ai := nz a
  have bj := nz b
  have il := nz l
  have jr := nz r
  have c := nz (Nat.add_pos_left a j)
  have g := clear
  field_simp at y
  apply v
  apply separated h k
  linear_combination -y

end Band

end Chime

end Atlas
end LeafSplit
end

/- Tuning -/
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

open Coin

namespace Chime

variable {a b c d e f t u : K} {p q : Tube K} {i j w : ℕ}


def roll (K : Type) [Field K] := 1+pin K
def adjust (t : K) := (1-dot t)/(roll K-dot t)
def tuned (t u : K) := Paint.bath (roll K) (dot t) (adjust t) (dot u)

lemma turns : Sound (roll K) 1 1 (-1) := by
  simpa only [roll,map_one,one_mul,one_pow] using Sound.line (1:K)

lemma adjust_tip (h : 1-t ≠ 0) : Tip (adjust t) 0 1 := by
  have l := Tip.one.minus (Tip.along t)
  simpa only [adjust,sub_zero,div_self h] using l.div (turns.base.minus (Tip.along t)) h

lemma law (h : Spin.Free t) (g : t ≠ 0) (s : Spin.Free u) :
    (tuned t u).Law (adjust t) (dot u) := by
  have a := turns.base (K:=K)
  have v := adjust_tip h.one
  have b := a.mul v
  rw [one_mul] at b
  have z := (sub_ne_zero.mp s.one).symm
  have l : roll K-dot t ≠ 0 := (a.minus (Tip.along t)).ne h.one
  apply lamp
  · refine ⟨a.atOne,(Tip.along t).ne g,sub_ne_zero.mp l,?_,?_,Tip_equal (Tip.along _) Tip.one z,
      Tip_equal (Tip.along _) b z,Tip_equal (Tip.along _) v z⟩
    · intro r
      exact pin_ne (K:=K) (by simpa [roll] using r)
    rw [adjust,div_mul_cancel₀ _ l]
  · intro d hd
    apply (Tip.one.minus (b.mul ((Tip.along u).pow d))).ne
    rw [one_mul]; exact s _ hd
  intro d hd
  apply (Tip.one.minus (a.mul ((Tip.along u).pow d))).ne
  rw [one_mul]
  exact s _ hd

def amp (u : K) (i : ℕ) := ratio (u^i)
def tone (u : K) (i : ℕ) := u^i/(1-u^i)^2
def mark (t u : K) (i : ℕ) := amp u i ^ 2 - 2*tone u i/(1-t)

lemma gap_sound (t : K) (s : Spin.Free u) (v : 0 < i) :
    Sound ((tuned t u).boundary i) 1 (amp u i) (amp u i ^ 2) := by
  have z : 1-dot u^i ≠ 0 := dot_free s i v
  have e : (tuned t u).boundary i = (1+dot (-amp u i)*pin K)⁻¹ := by
    simp only [tuned,Paint.bath,roll,amp,ratio,map_neg,map_div₀,map_sub,map_pow,map_one]
    rw [mul_comm,← div_eq_mul_inv,← inv_div]
    congr 1
    field_simp
    ring
  rw [e]
  simpa only [neg_neg,neg_sq] using (Sound.line (-amp u i)).inv

lemma tune_tie (t : K) (s : Spin.Free u) (v : 0 < i) :
    Tip (tie (tuned t u) i - 1) 2 (-tone u i) := by
  have z : 1-dot u^i ≠ 0 := dot_free s i v
  have y : 1-roll K*dot u^i ≠ 0 := (Tip.one.minus (turns.base.mul ((Tip.along u).pow i))).ne
    (by rw [one_mul]; exact s i v)
  have h := turns.base (K:=K)
  have e : tie (tuned t u) i - 1 = pin K^2 * dot (-tone u i) * (roll K)⁻¹ := by
    have q := h.atOne
    simp only [tie,tuned,Paint.bath,tone,map_neg,map_div₀,map_pow,map_sub,map_one]
    field_simp
    unfold roll
    ring
  rw [e]
  simpa only [Nat.cast_ofNat,one_mul,mul_one] using
    ((Tip.degree 2).mul (Tip.along (-tone u i))).mul h.unit_inv

end Chime

end Atlas
end LeafSplit
end

/- Octave -/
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

open Coin

namespace Chime

variable {a b c d e f t u : K} {p q : Tube K} {i j w : ℕ}


def scale (i : ℕ) : ℚ⟦X⟧ := X^i*((1-X^i)^2)⁻¹
def finger (i : ℕ) : ℚ⟦X⟧ := X^i*(1-X^i)⁻¹

lemma scale_high (h : j < i) : coeff j (scale i) = 0 := by
  rw [scale,coeff_X_pow_mul',ite_eq_right (by omega)]

lemma scale_key (h : 0 < i) : coeff i (scale i) = 1 := by
  rw [scale,coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self,coeff_zero_eq_constantCoeff,
    constantCoeff_inv,map_pow,map_sub,map_one,map_pow,constantCoeff_X,zero_pow h.ne']
  simp

section
variable [CharZero K]

def transcribe : ℚ⟦X⟧ →+* K⟦X⟧ := PowerSeries.map (algebraMap ℚ K)
def voice : ℚ⟦X⟧ →+* Tube K := Jet.lift.comp transcribe

lemma voice_X : voice X = pin K := by rw [voice,RingHom.comp_apply,transcribe,map_X]; rfl

lemma voice_inv {F : ℚ⟦X⟧} (h : constantCoeff F ≠ 0) :
    voice F⁻¹ = (voice F : Tube K)⁻¹ :=
  (inv_eq_of_mul_eq_one_right (by rw [← map_mul,PowerSeries.mul_inv_cancel _ h,map_one])).symm

lemma voice_scale (h : 0 < i) : voice (scale i) = tone (pin K) i := by
  unfold scale tone
  have g : constantCoeff ((1-X^i)^2 : ℚ⟦X⟧) ≠ 0 := by
    simp [zero_pow h.ne']
  rw [map_mul,voice_inv g,map_pow,map_pow,map_sub,map_pow,map_one,voice_X,div_eq_mul_inv]

lemma voice_finger (h : 0 < i) : voice (finger i) = amp (pin K) i := by
  unfold finger amp ratio
  have g : constantCoeff (1-X^i : ℚ⟦X⟧) ≠ 0 := by
    simp [zero_pow h.ne']
  rw [map_mul,voice_inv g,map_pow,map_sub,map_pow,map_one,voice_X,div_eq_mul_inv]

lemma written (d : ℕ) (F : ℚ⟦X⟧) :
    coeff d (transcribe F : K⟦X⟧) = ((coeff d F:ℚ):K) :=
  by rw [transcribe,coeff_map]; simp

def Device (K : Type) [Field K] := K⟦X⟧ →ₗ[K] K

end

end Chime

end Atlas
end LeafSplit
end

/- Diagonal -/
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

open Coin

namespace Chime

variable {a b c d e f t u : K} {p q : Tube K} {i j w : ℕ}

variable [CharZero K]

abbrev Sensor (K : Type) [Field K] := K⟦X⟧ →ₗ[K] K


def Rational (H : Sensor K) := ∀ F : ℚ⟦X⟧, ∃ q : ℚ, H (transcribe F) = (q:K)

lemma programme (N : ℕ) (f : ℕ → ℚ) :
    ∃ H : Sensor K, Rational H ∧ ∀ i : ℕ, 0 < i →
      H (transcribe (scale i)) = if i ≤ N then (f i:K) else 0 := by
  induction N generalizing f with
  | zero =>
    refine ⟨0,fun _ => ⟨0,by simp⟩,fun i h => ?_⟩
    simp [h.ne']
  | succ N ih =>
    let a := f (N+1)
    let g (i : ℕ) := f i - a * coeff (N+1) (scale i)
    obtain ⟨H,h,k⟩ := ih g
    refine ⟨H + (a:K) • coeff (N+1),?_,?_⟩
    · intro F
      obtain ⟨q,e⟩ := h F
      refine ⟨q + a * coeff (N+1) F,?_⟩
      simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,e,written,Rat.cast_add,
        Rat.cast_mul]
    intro i r
    simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,k i r,written]
    rcases lt_trichotomy i (N+1) with l|l|l
    · rw [ite_eq_left (by omega),ite_eq_left (by omega)]
      simp [g]
    · subst i
      rw [ite_eq_right (by omega),ite_eq_left le_rfl,scale_key r,Rat.cast_one,zero_add,mul_one]
    rw [ite_eq_right (by omega),ite_eq_right (by omega),scale_high l,Rat.cast_zero,mul_zero,add_zero]

structure Channel (K : Type) [Field K] [CharZero K] (N : ℕ) where
  read : Sensor K
  rational : Rational read
  clear : ∀ i : ℕ, 0 < i → i ≤ N → read (transcribe (scale i)) = 1

lemma channel (N : ℕ) : Nonempty (Channel K N) := by
  obtain ⟨H,h,k⟩ := programme (K:=K) N (fun _ => 1)
  exact ⟨H,h,fun i v r => by rw [k i v,ite_eq_left r,Rat.cast_one]⟩

namespace Channel
variable {N : ℕ} (h : Channel K N)

def extract (F : ℚ⟦X⟧) : ℚ := Classical.choose (h.rational F)

lemma computed (F : ℚ⟦X⟧) : h.read (transcribe F) = (h.extract F:K) :=
  Classical.choose_spec (h.rational F)

def Reads (p : Tube K) (a : K) := ∃ F, Jet.lift F = p ∧ h.read F = a

lemma Reads.unique {h : Channel K N} (l : h.Reads p a) (r : h.Reads p b) : a = b := by
  obtain ⟨F,rfl,rfl⟩ := l
  obtain ⟨G,v,rfl⟩ := r
  rw [embed v]

lemma reads_voice (F : ℚ⟦X⟧) : h.Reads (voice F) (h.extract F:K) :=
  ⟨_,rfl,h.computed _⟩

lemma reads_tone (g : 0 < i) (v : i ≤ N) : h.Reads (tone (pin K) i) 1 :=
  ⟨_,voice_scale g,h.clear i g v⟩

end Channel

end Chime

end Atlas
end LeafSplit
end

/- Chords -/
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

open Coin

namespace Chime

variable {a b c d e f t u : K} {p q : Tube K} {i j w : ℕ}


structure Chord (K : Type) [Field K] where
  mute : Tube K
  sound : Tube K

namespace Chord

def total (F : Chord K) := F.mute+F.sound
def unit (p : Tube K) : Chord K := ⟨1,p⟩
def join (F G : Chord K) (p : Tube K) : Chord K :=
  ⟨F.mute*G.total,F.sound*(G.mute+p*G.sound)⟩

def Mark (F : Chord K) (t h E : K) :=
  ∃ a b c, a ≠ 0 ∧ Sound F.total a b c ∧ Tip F.sound 0 (a*(-h)) ∧ E = -((1-t)^2)*c

variable {F G : Chord K}

lemma total_join (F G : Chord K) (p : Tube K) :
    (F.join G p).total - F.total*G.total = (p-1)*F.sound*G.sound :=
  by unfold total join; simp only [total]; ring

lemma Mark.unit_of (s : Sound p (-(t^w)) a b) (v : 1-t^w ≠ 0) :
    Mark (unit p) t (boost t w) ((1-t)^2*boost t w*b + spanQ t w*a^2) := by
  refine ⟨_,_,_,v,s.offset v,?_,?_⟩
  · rw [boost,mul_neg,ratio_eq v]
    exact s.base
  unfold spanQ boost
  ring

lemma Mark.bind (h : Mark F t a b) (g : Mark G t c d)
    (r : Tip (p-1) 2 (-e)) :
    Mark (F.join G p) t a (b+d+2*e*(1-t)^2*a*c) := by
  obtain ⟨v,l,m,z,s,o,rfl⟩ := h
  obtain ⟨y,i,j,u,f,k,rfl⟩ := g
  have d : Tip ((F.join G p).total - F.total*G.total) 2 ((v*y)*(-(e*a*c))) := by
    rw [total_join]
    convert (r.mul o).mul k using 1
    ring
  refine ⟨_,_,_,mul_ne_zero z u,(s.times f).correct d,?_,?_⟩
  · have w : Tip (G.mute+p*G.sound) 0 y := by
      rw [show G.mute+p*G.sound=G.total+(p-1)*G.sound by unfold total; ring]
      exact f.base.plus_right (r.mul k) (by decide)
    rw [mul_right_comm v y (-a)]
    exact o.mul w
  ring

end Chord

end Chime

end Atlas
end LeafSplit
end

/- Orchestra -/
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

open Coin

namespace Chime

variable {a b c d e f t u : K} {p q : Tube K} {i j w : ℕ}


def weave (k : Lens.Topology) (h : FiveAt (Tube K)) (g : FourAt (Tube K)) : Chord K :=
  let A := Chord.unit h.a
  let B := Chord.unit h.b
  let C := Chord.unit h.c
  let D := Chord.unit h.d
  let E := Chord.unit h.e
  match k with
  | .path => (C.join (B.join A g.p) g.q).join (D.join E g.s) g.r
  | .fork => ((C.join A g.p).join B g.q).join (D.join E g.s) g.r
  | .star => (((C.join A g.p).join B g.q).join D g.r).join E g.s

lemma weave_eq (k : Lens.Topology) (h : FiveAt (Tube K)) (g : FourAt (Tube K)) :
    (weave k h g).total = mix k h g := by
  cases k <;> simp only [weave,Chord.total,Chord.join,Chord.unit,mix,wing,one_mul,mul_one] <;> ring

def route (k : Lens.Topology) (g : FourAt K) (s : FiveAt K) :=
  match k with
  | .path => g.p*(s.a*s.b) + g.q*(s.b*s.c) + g.r*(s.c*s.d) + g.s*(s.d*s.e)
  | .fork => g.p*(s.a*s.c) + g.q*(s.b*s.c) + g.r*(s.c*s.d) + g.s*(s.d*s.e)
  | .star => g.p*(s.a*s.c) + g.q*(s.b*s.c) + g.r*(s.d*s.c) + g.s*(s.e*s.c)

def sumFive (u : FiveAt K) := u.a+u.b+u.c+u.d+u.e

structure Players (t : K) (h : FiveAt (Tube K)) (s v : FiveAt K) : Prop where
  playA : (Chord.unit h.a).Mark t s.a v.a
  playB : (Chord.unit h.b).Mark t s.b v.b
  playC : (Chord.unit h.c).Mark t s.c v.c
  playD : (Chord.unit h.d).Mark t s.d v.d
  playE : (Chord.unit h.e).Mark t s.e v.e

structure Chorus (g : FourAt (Tube K)) (r : FourAt K) : Prop where
  atP : Tip (g.p-1) 2 (-r.p)
  atQ : Tip (g.q-1) 2 (-r.q)
  atR : Tip (g.r-1) 2 (-r.r)
  atS : Tip (g.s-1) 2 (-r.s)

lemma play (k : Lens.Topology) {h : FiveAt (Tube K)} {g : FourAt (Tube K)}
    {s v : FiveAt K} {r : FourAt K} (w : Players t h s v) (f : Chorus g r) :
    (weave k h g).Mark t s.c (sumFive v + 2*(1-t)^2*route k r s) := by
  obtain ⟨A,B,C,D,E⟩ := w
  obtain ⟨p,q,u,z⟩ := f
  cases k with
  | path =>
    convert (C.bind (B.bind A p) q).bind (D.bind E z) u using 1
    all_goals first | rfl | (unfold sumFive route; ring)
  | fork =>
    convert ((C.bind A p).bind B q).bind (D.bind E z) u using 1
    all_goals first | rfl | (unfold sumFive route; ring)
  | star =>
    convert (((C.bind A p).bind B q).bind D u).bind E z using 1
    all_goals first | rfl | (unfold sumFive route; ring)

lemma same {F G : Chord K} (a : F.Mark t b c) (d : G.Mark t e f) (h : F.total = G.total) :
    c = f := by
  obtain ⟨_,_,_,z,u,_,rfl⟩ := a
  obtain ⟨_,_,_,_,v,_,rfl⟩ := d
  rw [h] at u
  rw [u.unique v z]

end Chime

end Atlas
end LeafSplit
end

/- Timbre -/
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

open Coin

namespace Chime

variable {a b c d e f t u : K} {p q : Tube K} {i j w : ℕ}


def high (t a : K) := 1/((1-t)*(1-a))
def low (t a : K) := (1-(1-t)*a)/((1-t)*(1-a))

lemma relation (v : 1-t ≠ 0) (w : 1-a ≠ 0) :
    high t a + -low t a = ratio a ∧
    -(high t a ^ 2) + -(-(low t a ^ 2)) = ratio a ^ 2 - 2*(a/(1-a)^2)/(1-t) := by
  unfold ratio high low
  constructor <;> field_simp <;> ring

lemma quotient (v : 1-t ≠ 0) (w : 1-a ≠ 0) (z : 1+e-t ≠ 0)
    (r : 1-(1+e)*((1-t)/(1+e-t))*a ≠ 0)
    (s : 1+low t a*e ≠ 0) :
    (1-(1+e)*((1-t)/(1+e-t))*a)⁻¹ * (1-((1-t)/(1+e-t))*a) =
    (1+high t a*e)*(1+low t a*e)⁻¹ := by
  rw [mul_comm,← div_eq_mul_inv,← div_eq_mul_inv,div_eq_div_iff r s]
  unfold high low
  field_simp
  ring

lemma ray_sound (h : Spin.Free t) (s : Spin.Free u) (v : 0 < i) :
    Sound ((tuned t u).ray i) 1 (amp u i) (mark t u i) := by
  have g := s _ v
  have a : 1-roll K*adjust t*dot u^i ≠ 0 := by
    apply (Tip.one.minus ((turns.base.mul (adjust_tip h.one)).mul ((Tip.along u).pow i))).ne
    rw [one_mul,one_mul]
    exact g
  have e := (Sound.line (high t (u^i))).times (Sound.line (low t (u^i))).inv
  have k : 1+low (dot t) (dot u^i)*pin K ≠ 0 := by
    simpa only [low,map_div₀,map_mul,map_sub,map_one,map_pow] using
      (Sound.line (low t (u^i))).base.atOne
  have d : 1-dot t ≠ 0 := dot_free h |>.one
  have b : 1-dot u^i ≠ 0 := dot_free s _ v
  have y : 1+pin K-dot t ≠ 0 := (turns.base.minus (Tip.along t)).ne h.one
  have m : (tuned t u).ray i =
      (1+dot (high t (u^i))*pin K)*(1+dot (low t (u^i))*pin K)⁻¹ := by
    simp only [high,low,map_div₀,map_mul,map_sub,map_one,map_pow]
    exact quotient d b y a k
  rw [m]
  rw [one_mul,(relation h.one g).1,(relation h.one g).2] at e
  exact e

end Chime

end Atlas
end LeafSplit
end

/- Pipe -/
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

open Coin

namespace Chime

variable {a b c d e f t u : K} {p q : Tube K} {i j w : ℕ}


def agg (f : ℕ → R) (L : Block) := (L.map f).sum

lemma agg_plus (f : ℕ → R) (L M : Block) : agg f (L+M) = agg f L + agg f M :=
  by rw [agg,Multiset.map_add,Multiset.sum_add]; rfl

lemma agg_mul (f : ℕ → R) (a : R) (L : Block) :
    agg (fun i => a*f i) L = a*agg f L := by
  induction L using Multiset.induction_on with
  | empty => simp [agg]
  | cons i L ih =>
    simp only [agg,Multiset.map_cons,Multiset.sum_cons,mul_add] at ih ⊢
    rw [ih]

lemma path_sound {L : Block} {F : ℕ → Tube K} {b c : ℕ → K}
    (h : TwigTree.good L) (v : ∀ i, 0 < i → Sound (F i) 1 (b i) (c i)) :
    Sound (road F L) 1 (agg b L) (agg c L) := by
  induction L using Multiset.induction_on with
  | empty => simp only [agg,road,Multiset.map_zero,Multiset.sum_zero,Multiset.prod_zero]; exact .one
  | cons i L ih =>
    have m := (v i (h i (by simp))).times (ih (fun j q => h _ (Multiset.mem_cons_of_mem q)))
    rw [one_mul] at m
    simp only [road,agg,Multiset.map_cons,Multiset.sum_cons,Multiset.prod_cons] at m ⊢
    exact m

lemma gap_square (t u : K) (I : Block) :
    agg (fun i => amp u i ^ 2) I = agg (mark t u) I + 2*agg (tone u) I/(1-t) := by
  induction I using Multiset.induction_on with
  | empty => simp [agg]
  | cons i L ih =>
    simp only [agg,Multiset.map_cons,Multiset.sum_cons,mark] at ih ⊢
    rw [ih]
    ring

lemma log_activity (h : Spin.Free t) (s : Spin.Free u) (a : Site) {I : Block}
    (r : TwigTree.good I) :
    Sound (activity (tuned t u) a I) (-(t^a.w)) (1+agg (amp u) (a.L+I))
      (-1+agg (mark t u) (a.L+I)+2*agg (tone u) I/(1-t)) := by
  have e := (turns (K:=K)).times (Sound.fixed (-(t^a.w)))
  have y : Sound (-(tuned t u).r*(tuned t u).t^a.w) (-(t^a.w)) 1 (-1) := by
    rw [map_neg,map_pow,one_mul,add_zero,add_zero,mul_neg,← neg_mul] at e
    exact e
  have m := (y.times (path_sound a.good (fun _ => ray_sound h s))).times
    (path_sound r (fun _ => gap_sound t s))
  rw [mul_one,mul_one,gap_square t u,add_assoc,add_assoc (-1),← add_assoc (agg (mark t u) a.L)] at m
  rw [agg_plus,agg_plus,add_assoc (-1) _ (2*agg (tone u) I/(1-t))]
  exact m

def sheet (t u : K) (w : ℕ) (L : Block) :=
  (1-t)^2*boost t w*(-1 + agg (mark t u) L)

def bill (t u : K) (w : ℕ) (L : Block) := spanQ t w*(1+agg (amp u) L)^2

def pay (t u : K) (a : Site) (I : Block) :=
  sheet t u a.w (a.L+I) + bill t u a.w (a.L+I) + 2*(1-t)*boost t a.w*agg (tone u) I

lemma mark_activity (h : Spin.Free t) (s : Spin.Free u) (a : Site) {I : Block}
    (r : TwigTree.good I) :
    (Chord.unit (activity (tuned t u) a I)).Mark t (boost t a.w) (pay t u a I) := by
  have b := Chord.Mark.unit_of (log_activity h s a r) (h _ a.pos)
  convert b using 1
  unfold pay sheet bill
  have d := h.one
  field_simp
  ring

end Chime

end Atlas
end LeafSplit
end

/- Stage -/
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

open Coin

namespace Chime

variable {a b c d e f t u : K} {p q : Tube K} {i j w : ℕ}


def arrange (x : Plan) (f : ℕ → R) : FiveAt R :=
  ⟨f x.A.w,f x.B.w,f x.C.w,f x.D.w,f x.E.w⟩

lemma stage (h : Spin.Free t) (s : Spin.Free u) (x : Plan) (k : Lens.Topology) :
    Players t (seats k x (activity (tuned t u))) (arrange x (boost t)) (seats k x (pay t u)) := by
  cases k <;> constructor <;>
    (apply mark_activity h s
     simp only [TwigTree.good,Multiset.mem_cons,Multiset.notMem_zero,or_false]
     intro m v
     have a := x.hp
     have b := x.hq
     have c := x.hr
     have d := x.hs
     omega)

lemma all_ties (s : Spin.Free u) (t : K) (x : Plan) :
    Chorus (links x (tie (tuned t u))) (links x (tone u)) :=
  ⟨tune_tie t s x.hp,tune_tie t s x.hq,tune_tie t s x.hr,tune_tie t s x.hs⟩

def price (t u : K) (x : Plan) (k : Lens.Topology) :=
  sumFive (seats k x (pay t u)) + 2*(1-t)^2 * route k (links x (tone u)) (arrange x (boost t))

lemma account (m : Contest G H k l x y) (h : Spin.Free t) (z : t ≠ 0) (s : Spin.Free u) :
    price t u x k = price t u y l := by
  apply same (play k (stage h s x k) (all_ties s t x))
    (play l (stage h s y l) (all_ties s t y))
  rw [weave_eq,weave_eq]
  exact register m (law h z s) (dot_free s)

def service (t u : K) (a : Knot) := sheet t u a.site.w a.all
def fee (t u : K) (a : Knot) := bill t u a.site.w a.all
def vertex (x : Plan) (k : Lens.Topology) (f : Knot → R) := ((x.contacts k).map f).sum
def weightsBag (x : Plan) := Counts.pent x.A.w x.B.w x.C.w x.D.w x.E.w

lemma weight_contacts (x : Plan) (k : Lens.Topology) :
    (x.contacts k).map (fun a => a.site.w) = weightsBag x :=
  by cases k <;> rfl

lemma bag_contacts (h : x.Fits k) : (x.pack k).tree.weights = weightsBag x := by
  rw [← Bough.degrees]
  obtain ⟨a,b,c⟩ := h
  cases k <;> simp only [Site.m] at a b c <;>
    simp only [Plan.pack,load,Counts.degrees,weightsBag,Counts.pent,a,b,c.1,c.2.1,c.2.2,
      Nat.add_sub_cancel,Multiset.cons_swap]

lemma bags (m : Contest G H k l x y) : weightsBag x = weightsBag y := by
  rw [← bag_contacts m.row,← bag_contacts m.col]
  exact m.seen.read.1.1

lemma costs (t u : K) (a : Knot) :
    service t u a = -((1-t)^2*boost t a.site.w) +
      atSite (fun w i => (1-t)^2 * boost t w * mark t u i) a := by
  unfold service sheet atSite
  rw [← agg,agg_mul]
  ring

lemma service_eq (m : Contest G H k l x y) (t u : K) :
    vertex x k (service t u) = vertex y l (service t u) := by
  let f (w : ℕ) := -((1-t)^2*boost t w)
  let g (w i : ℕ) := (1-t)^2 * boost t w * mark t u i
  have p (a : Multiset Knot) : (a.map (service t u)).sum =
      ((a.map (fun v => v.site.w)).map f).sum + (a.map (atSite g)).sum := by
    induction a using Multiset.induction_on with
    | empty => simp
    | cons v a ih =>
      rw [Multiset.map_cons,Multiset.sum_cons,ih,Multiset.map_cons,Multiset.map_cons,
        Multiset.sum_cons,Multiset.map_cons,Multiset.sum_cons,costs]
      unfold f g
      abel
  rw [vertex,vertex,p,p,weight_contacts,weight_contacts,bags m,m.across]

end Chime

end Atlas
end LeafSplit
end

/- Cadence -/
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

open Coin

namespace Chime

variable {a b c d e f t u : K} {p q : Tube K} {i j w : ℕ}


def payment (x : Plan) (k : Lens.Topology) (t u : K) :=
  route k (links x (tone u)) (arrange x (barB t)) * 2 + vertex x k (fee t u)

set_option maxHeartbeats 1250000 in
lemma total_bill (x : Plan) (k : Lens.Topology) (t u : K) :
    price t u x k + 2 * agg (tone u) x.gaps = vertex x k (service t u) + payment x k t u := by
  cases k <;>
    simp only [price,vertex,service,fee,payment,sumFive,route,pay,links,arrange,seats,
      Plan.contacts,Knot.all,Plan.gaps,Counts.quad,agg,Multiset.map_cons,Multiset.sum_cons,
      Multiset.map_zero,Multiset.sum_zero,barB,add_zero] <;> ring

theorem melody (m : Contest G H k l x y) (h : Spin.Free t) (z : t ≠ 0) (s : Spin.Free u) :
    payment x k t u = payment y l t u := by
  have w := total_bill x k t u
  rw [account m h z s,m.gaps,total_bill,service_eq m] at w
  exact (add_left_cancel w).symm

end Chime

end Atlas
end LeafSplit
end

/- Listening -/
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

open Coin

namespace Chime

variable {a b c d e f t u : K} {p q : Tube K} {i j w : ℕ}

variable [CharZero K] {N : ℕ}

namespace Channel


variable {h : Channel K N}

lemma zero (h : Channel K N) : h.Reads 0 0 :=
  ⟨0,map_zero _,map_zero _⟩

lemma Reads.plus (v : h.Reads p a) (w : h.Reads q b) : h.Reads (p+q) (a+b) := by
  obtain ⟨F,rfl,rfl⟩ := v
  obtain ⟨G,rfl,rfl⟩ := w
  exact ⟨F+G,map_add _ _ _,map_add _ _ _⟩

lemma Reads.times (v : h.Reads p a) (b : K) : h.Reads (dot b*p) (b*a) := by
  obtain ⟨F,rfl,rfl⟩ := v
  refine ⟨b • F,?_,?_⟩
  · rw [PowerSeries.smul_eq_C_mul,map_mul]; rfl
  rw [map_smul,smul_eq_mul]

lemma Reads.atRight (v : h.Reads p a) (b : K) : h.Reads (p*dot b) (a*b) :=
  by rw [mul_comm,mul_comm a]; exact v.times b

lemma Reads.scaled (v : h.Reads p a) : h.Reads (p*2) (a*2) := by
  simpa only [map_ofNat] using v.atRight 2

lemma dot_boost (t : K) (i : ℕ) : boost (dot t) i = dot (boost t i) :=
  by rw [boost,boost,ratio,ratio,map_div₀,map_sub,map_one,map_pow]

lemma dot_bar (t : K) (i : ℕ) : barB (dot t) i = dot (barB t i) :=
  by rw [barB,barB,dot_boost,map_add,map_mul,map_sub,map_one]

lemma dot_span (t : K) (i : ℕ) : spanQ (dot t) i = dot (spanQ t i) :=
  by rw [spanQ,spanQ,dot_boost,map_mul,map_mul,map_pow,map_add,map_sub,map_one]

lemma written_amp (L : Block) (v : TwigTree.good L) :
    voice (agg finger L) = agg (amp (pin K)) L := by
  induction L using Multiset.induction_on with
  | empty => simp [agg]
  | cons i L ih =>
    simp only [agg,Multiset.map_cons,Multiset.sum_cons,map_add,voice_finger (v i (by simp))]
    exact congrArg (_ + ·) (ih (fun j r => v j (Multiset.mem_cons_of_mem r)))

def outlay (h : Channel K N) (L : Block) : ℚ := h.extract ((1+agg finger L)^2)
def dues (h : Channel K N) (t : K) (a : Knot) :=
  spanQ t a.site.w*(h.outlay a.all:K)

lemma charge (h : Channel K N) (t : K) (a : Knot) (r : TwigTree.good a.all) :
    h.Reads (fee (dot t) (pin K) a) (h.dues t a) := by
  have m := (h.reads_voice ((1+agg finger a.all)^2)).times (spanQ t a.site.w)
  rw [map_pow,map_add,map_one,written_amp _ r] at m
  rw [fee,bill,dot_span]
  exact m

lemma paid (h : Channel K N) (t : K) (L : Multiset Knot)
    (v : ∀ a ∈ L, TwigTree.good a.all) :
    h.Reads (L.map (fee (dot t) (pin K))).sum (L.map (h.dues t)).sum := by
  induction L using Multiset.induction_on with
  | empty => simp only [Multiset.map_zero,Multiset.sum_zero]; exact zero h
  | cons a L ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons]
    exact (h.charge t a (v _ (by simp))).plus
      (ih (fun b e => v _ (Multiset.mem_cons_of_mem e)))

end Channel

end Chime

end Atlas
end LeafSplit
end

/- Vocal -/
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

open Coin

namespace Chime

variable {a b c d e f t u : K} {p q : Tube K} {i j w : ℕ}

variable [CharZero K] {N : ℕ}

namespace Channel


def edge (x : Plan) (k : Lens.Topology) (t : K) :=
  route k (links x (fun _ => 1)) (arrange x (barB t))

lemma valid_sites (x : Plan) (k : Lens.Topology) : ∀ a ∈ x.contacts k, TwigTree.good a.all := by
  intro a v
  refine (good_plus _ _).mpr ⟨a.site.good,?_⟩
  have p := x.hp
  have q := x.hq
  have r := x.hr
  have s := x.hs
  cases k <;>
    simp only [Plan.contacts,Multiset.mem_cons,Multiset.notMem_zero,or_false] at v <;>
    rcases v with rfl|rfl|rfl|rfl|rfl <;>
    simp only [TwigTree.good,Multiset.mem_cons,Multiset.notMem_zero,or_false] <;>
    intro i v <;> omega

lemma track (h : Channel K N) (x : Plan) (k : Lens.Topology) (t : K) (m : x.span ≤ N) :
    h.Reads (route k (links x (tone (pin K))) (arrange x (barB (dot t)))) (edge x k t) := by
  unfold Plan.span at m
  have a := h.reads_tone x.hp (by omega)
  have b := h.reads_tone x.hq (by omega)
  have c := h.reads_tone x.hr (by omega)
  have d := h.reads_tone x.hs (by omega)
  cases k <;>
    simp only [edge,route,links,arrange,dot_bar,← map_mul Jet.dot] <;>
    exact (((a.atRight _).plus (b.atRight _)).plus (c.atRight _)).plus (d.atRight _)

def cost (h : Channel K N) (x : Plan) (k : Lens.Topology) (t : K) :=
  edge x k t * 2 + vertex x k (h.dues t)

lemma pick (h : Channel K N) (x : Plan) (k : Lens.Topology) (t : K) (m : x.span ≤ N) :
    h.Reads (payment x k (dot t) (pin K)) (h.cost x k t) :=
  (h.track x k t m).scaled.plus (h.paid t _ (valid_sites x k))

theorem distinct (h : Channel K N) (m : Contest G H k l x y) (g : x.span ≤ N)
    (v : Spin.Free t) (z : t ≠ 0) : h.cost x k t = h.cost y l t := by
  have b := h.pick x k t g
  rw [melody m (dot_free v) ((Tip.along t).ne z) pin_free] at b
  exact b.unique (h.pick _ _ _ (by rw [← m.span]; exact g))

end Channel

end Chime

end Atlas
end LeafSplit
end

/- GroupKeys -/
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

open Coin

namespace Chime

variable {a b c d e f t u : K} {p q : Tube K} {i j w : ℕ}

variable [CharZero K] {N : ℕ}

namespace Channel


def chosen (i : ℕ) (V : Multiset Knot) :=
  (V.filter (fun a => a.site.w=i)).map Knot.all

lemma count_chosen (i : ℕ) (V : Multiset Knot) :
    (chosen i V).card = (V.map (fun a => a.site.w)).count i := by
  induction V using Multiset.induction_on with
  | empty => simp [chosen]
  | cons a V ih =>
    by_cases h : a.site.w=i
    · rw [Multiset.map_cons,h,Multiset.count_cons_self,chosen,
        Multiset.filter_cons_of_pos (p:=fun x : Knot => x.site.w = i) (a:=a) V h,Multiset.map_cons,Multiset.card_cons,← chosen,ih]
    rw [Multiset.map_cons,Multiset.count_cons_of_ne (Ne.symm h),chosen,
      Multiset.filter_cons_of_neg (p:=fun x : Knot => x.site.w = i) (a:=a) V h,← chosen,ih]

lemma row_chosen (i : ℕ) (V : Multiset Knot) :
    (chosen i V).sum = rowBag i V := by
  induction V using Multiset.induction_on with
  | empty => simp [chosen,rowBag]
  | cons a V ih =>
    rw [rowBag,Multiset.map_cons,Multiset.sum_cons,← rowBag,← ih,selectAt]
    by_cases h : a.site.w=i
    · rw [chosen,Multiset.filter_cons_of_pos (p:=fun x : Knot => x.site.w = i) (a:=a) V h,Multiset.map_cons,Multiset.sum_cons,h,assign_eq]
      rfl
    rw [chosen,Multiset.filter_cons_of_neg (p:=fun x : Knot => x.site.w = i) (a:=a) V h,assign_ne h,zero_add]; rfl

lemma no_repeat (m : Contest G H k l x y) (v : (weightsBag x).count i < 2) :
    chosen i (x.contacts k) = chosen i (y.contacts l) := by
  have a := count_chosen i (x.contacts k)
  have b := count_chosen i (y.contacts l)
  rw [weight_contacts] at a
  rw [weight_contacts,← bags m] at b
  rcases Nat.eq_zero_or_pos ((weightsBag x).count i) with z|z
  · rw [Multiset.card_eq_zero.mp (a.trans z),Multiset.card_eq_zero.mp (b.trans z)]
  obtain ⟨A,r⟩ := Multiset.card_eq_one.mp (a.trans (by omega))
  obtain ⟨B,s⟩ := Multiset.card_eq_one.mp (b.trans (by omega))
  have f := m.rows i
  rw [← row_chosen,← row_chosen,r,s,Multiset.sum_singleton,Multiset.sum_singleton] at f
  rw [r,s,f]

def result (h : Channel K N) (i : ℕ) (V : Multiset Knot) :=
  ((chosen i V).map h.outlay).sum

lemma result_cons (h : Channel K N) (i : ℕ) (a : Knot) (V : Multiset Knot) :
    h.result i (a ::ₘ V) = (if i = a.site.w then h.outlay a.all else 0) + h.result i V := by
  by_cases m : a.site.w = i
  · rw [result,chosen,Multiset.filter_cons_of_pos (p:=fun x : Knot => x.site.w = i) (a:=a) V m,Multiset.map_cons,Multiset.map_cons,
      Multiset.sum_cons,ite_eq_left m.symm]
    rfl
  rw [result,chosen,Multiset.filter_cons_of_neg (p:=fun x : Knot => x.site.w = i) (a:=a) V m,ite_eq_right (Ne.symm m),zero_add]
  rfl

end Channel

end Chime

end Atlas
end LeafSplit
end
