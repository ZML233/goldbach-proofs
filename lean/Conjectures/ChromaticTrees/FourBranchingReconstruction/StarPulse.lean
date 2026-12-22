import Conjectures.ChromaticTrees.FourBranchingReconstruction.MarkedRecover

/- Compare terminal factors without dividing power series. A comparison
   at index j records the difference of coefficients there and equality
   at all lower indices. -/
noncomputable section
namespace FourHub.Marked
open Polynomial FourBoughs

variable {R : Type} [CommRing R]
variable {P Q U V : R[X]} {a b : R} {j g h k l : ℕ}
variable {A B : Multiset ℕ}

def Focus (j : ℕ) (P Q : R[X]) (a : R) := ∃ b, Around j P Q a b

lemma Focus.base (h : Focus j P Q a) : Q.coeff 0 = 1 := by
  obtain ⟨_,p⟩ := h
  exact p.base

lemma Focus.refl (j : ℕ) (h : Q.coeff 0 = 1) : Focus j Q Q 0 := ⟨0,Around.refl _ h⟩

lemma Focus.make (c : Q.coeff 0 = 1) (W : R[X]) (e : P = Q + X^j * W)
    (r : W.coeff 0 = a) : Focus j P Q a :=
  ⟨W.coeff 1 - a*Q.coeff 1,c,W,e,r,by ring⟩

lemma Focus.mul (q : Focus j P Q a) (r : Focus j U V b) (hj : 2 ≤ j) :
    Focus j (P*U) (Q*V) (a+b) := by
  obtain ⟨_,x⟩ := q
  obtain ⟨_,y⟩ := r
  exact ⟨_,x.mul y hj⟩

lemma Focus.flip (p : Focus j P Q a) (hj : 0 < j) : Focus j Q P (-a) := by
  obtain ⟨_,b,W,e,t,_⟩ := p
  refine Focus.make ?_ (-W) ?_ (by rw [coeff_neg,t])
  · rw [e,coeff_add,coeff_X_pow_mul',ite_eq_right (by omega),b,add_zero]
  · rw [e]; ring

lemma Focus.read (h : Focus j P Q a) (e : P.coeff j = Q.coeff j) : a = 0 := by
  obtain ⟨_,u⟩ := h
  rw [u.first] at e
  exact add_left_cancel (e.trans (add_zero _).symm)

variable (s : Spin R)
def through (f : Bool → R) : ℕ → Bool → R
  | 0 => f
  | j+1 => through (advance s f) j

def contact (f q : Bool → R) := f false * s.bridge false q + f true * s.bridge true q

lemma contact_shift (f q : Bool → R) :
    contact s (advance s f) q = contact s f (advance s q) := by
  simp only [contact,advance,Spin.bridge,Spin.edge]
  ring

lemma through_line (f : Bool → R) (l : ℕ) :
    sumEnds (through s f (l+1)) = contact s f (line s l) := by
  induction l generalizing f with
  | zero =>
    simp only [through,advance,sumEnds,contact,line,Spin.bridge,Spin.edge]
    ring
  | succ l ih =>
    rw [through,ih,contact_shift,line]

lemma extend_spider (A : Multiset ℕ) (h : 0 < g) :
    s.cross * sumEnds (through s (spokes s A) g) = blockWeight s (g ::ₘ A) := by
  cases g with
  | zero => omega
  | succ g =>
    rw [through_line]
    simp only [blockWeight,sumEnds,contact,spokes,Multiset.map_cons,Multiset.prod_cons,
      Nat.add_sub_cancel]
    ring

lemma split_omitted (l g h : ℕ) (f : Bool → R) :
    omitted s l f (g+h) = omitted s l f g + omitted s (l+g) (through s f g) h := by
  induction g generalizing l f with
  | zero => simp [omitted,through]
  | succ g ih =>
    rw [show g+1+h=g+h+1 by omega,omitted,ih]
    conv_rhs => rw [omitted,through]
    rw [show l+1+g=l+(g+1) by omega,add_assoc]

lemma direction_base (A : Multiset ℕ) (g : ℕ) : (direction s A g).coeff 0 = 1 := by
  rw [direction,coeff_add,small_omitted s _ _ (by omega),baseline_zero,add_zero]

lemma later (A : Multiset ℕ) (p : 0 < g) (q : g<h) (r : j ≤ 1+A.sum+g) :
    Focus j (direction s A h) (direction s A g)
      (if 1+A.sum+g=j then blockWeight s (g ::ₘ A) else 0) := by
  have e : direction s A h = direction s A g +
      omitted s (1+A.sum+g) (through s (spokes s A) g) (h-g) := by
    unfold direction
    nth_rw 1 [show h=g+(h-g) by omega]
    rw [split_omitted,add_assoc (baseline s A)]
  have dv := (pow_dvd_pow (X:R[X]) r).trans
    (omitted_dvd s _ (h-g) (through s (spokes s A) g))
  obtain ⟨W,w⟩ := dv
  refine Focus.make (direction_base s A g) W (by rw [e,w]) ?_
  have z := first_omitted s (through s (spokes s A) g)
    (show 0 < h-g by omega) (1+A.sum+g) r
  rw [w,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,extend_spider s A p] at z
  exact z

def Slot (j : ℕ) (A : Multiset ℕ) (g : ℕ) (B : Multiset ℕ) (h : ℕ) (a : R) :=
  Focus j (direction s A g * baseline s B) (direction s B h * baseline s A) a

lemma Slot.flip {s : Spin R} (e : Slot s j A g B h a) (p : 0 < j) :
    Slot s j B h A g (-a) := Focus.flip e p

lemma newly (ga : TwigTree.good A) (gb : TwigTree.good B)
    (pg : 0<g) (ph : 0<h) (pj : 2 ≤ j) (ma : j ≤ 1+A.sum) (mb : j ≤ 1+B.sum) :
    Slot s j A g B h (hit s j A - hit s j B) := by
  have w := terminal_expand s ga pg ma
  have z : Focus j (direction s B h) (baseline s B) (hit s j B) :=
    ⟨_,terminal_expand s gb ph mb⟩
  have r := Focus.mul ⟨_,w⟩ (z.flip (by omega)) pj
  unfold Slot
  rw [mul_comm (direction s B h),sub_eq_add_neg]
  exact r

lemma existing (A : Multiset ℕ) (p : 0<g) (q : g<h) (pj : 2 ≤ j) (r : j ≤ 1+A.sum+g) :
    Slot s j A h A g (if 1+A.sum+g=j then blockWeight s (g ::ₘ A) else 0) := by
  have u := (later s A p q r).mul (Focus.refl j (baseline_zero s A)) pj
  rw [add_zero] at u
  exact u

lemma slot_before (A : Multiset ℕ) (p : 0<g) (q : g<h) (pj : 2 ≤ j)
    (r : j < 1+A.sum+g) : Slot s j A h A g 0 := by
  have u := existing s A p q pj r.le
  rw [ite_eq_right r.ne'] at u
  exact u

lemma Visible.mono {d : Data} (h : Visible d k) (p : j ≤ k) : Visible d j :=
  ⟨p.trans h.1,p.trans h.2.1,fun v => p.trans (h.2.2 v)⟩

open SimpleGraph ForestSignature
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {d e : Data}

lemma both_coeff [IsDomain R] (ht : G.IsTree) (hu : H.IsTree)
    (hs : ∀ μ, countS G μ = countS H μ) (a : Realizes G d) (b : Realizes H e)
    (u : Visible d j) (v : Visible e j) :
    (series s d * baseline s (arms e)).coeff j =
      (series s e * baseline s (arms d)).coeff j := by
  rw [coeff_mul,coeff_mul,(same_of_csf ht hu a b hs).lengths.1]
  refine Finset.sum_congr rfl fun q hq => ?_
  have t : q.1 + q.2 = j := by simpa using hq
  have m : q.1 ≤ j := by omega
  rw [truncated s ht hu hs a b (u.mono m) (v.mono m)]

end FourHub.Marked
