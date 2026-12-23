import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part02
import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part03
import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part01

/- Cluster -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Lens
variable {K : Type} [Field K]

namespace Percolation

variable (z y : K)

/-- Conditional cluster weight at this root, its linear terms, and
nonlinear contributions already recorded below the root. -/
structure Pack (K : Type) where
  val : K
  base : K
  tail : K

def rise (s : Pack K) (i : ℕ) := keep z i * (s.val-1)
def gift (s : Pack K) (i : ℕ) := keep z i * (s.val-1-s.base)

def roll : Shape → Pack K
  | .fan L => ⟨y^L.card,L.card*(y-1),0⟩
  | .link a b _ =>
    let u := roll a
    let v := roll b
    let j := b.width-1
    ⟨u.val*(1+rise z v j),u.base + rise z v j,u.tail + (v.tail + gift z v j)⟩

def score (a : Shape) := (roll z y a).tail + gift z (roll z y a) (a.width-2)

variable (r : K)
def biasV (i : ℕ) :=
  r^2 * keep z i - 1/(focus z r).base i -
    (1-r*(1-keep z i))*((i:K)+2)*(r-1)

def shifts (L : Multiset ℕ) := (L.map (biasV z r)).sum

def predict (a : Shape) (s : Pack K) :=
  r^2*s.tail + (r^2-r)*((Spin.leaves a:K)*(color z r-1)) + shifts z r a.inner -
    (a.inner.card:K)*(r-1)^2 + (r-r^2)*s.base

def Model (a : Shape) :=
  let u := (focus z r).process a
  let s := roll z (color z r) a
  u.z = r^a.width*s.val ∧ u.l = a.width*(r-1)+r*s.base ∧ u.r = predict z r a s

end Percolation
end Lens
end LeafSplit
end

/- Carrier -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Lens
variable {K : Type} [Field K]

namespace Percolation

variable {z r : K} {a b : Shape}

lemma start (z r : K) (L : Multiset ℕ) :
    (focus z r).armZ L = r^L.card * color z r ^ L.card ∧
    (focus z r).armL L = L.card*(r-1)+r*(L.card*(color z r-1)) := by
  induction L using Multiset.induction_on with
  | empty => simp [armZ,armL]
  | cons j L ih =>
    unfold armZ armL at *
    simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons,ih.1,ih.2]
    simp only [Multiset.card_cons,Nat.cast_add,Nat.cast_one,pow_succ,focus,center,one_pow,div_one]
    constructor <;> ring

lemma fan_model (z r : K) (L : Multiset ℕ) : Model z r (.fan L) := by
  refine ⟨(start z r L).1,(start z r L).2,?_⟩
  simp [process,predict,shifts,Shape.inner,roll,Spin.leaves]
  ring

lemma wire (h : Safe z) (g : r ≠ 0) (hb : 2 ≤ b.width)
    (m : Model z r b) (j : ℕ) :
    (focus z r).ratio (b.width-1) ((focus z r).process b).z / (focus z r).q^j =
      r-1 + r*rise z (roll z (color z r) b) (b.width-1) := by
  have e : (focus z r).q = 1 := rfl
  have t := scaled h g (b.width-1) 1 (roll z (color z r) b).val
  rw [show b.width-1+1=b.width by omega,pow_one] at t
  rw [e,one_pow,div_one,ratio,m.1,sub_div,t,ratio_fix h g,rise]
  ring

lemma done (h : Safe z) (g : r ≠ 0) (hb : 2 ≤ b.width)
    (m : Model z r b) :
    let s := roll z (color z r) b
    let j := b.width-1
    (focus z r).trace j ((focus z r).process b).z ((focus z r).process b).l =
      biasV z r j-(r-1)^2 + r*rise z s j - r*(1-r*(1-keep z j))*s.base := by
  have t := scaled h g (b.width-1) 1 (roll z (color z r) b).val
  rw [show b.width-1+1=b.width by omega,pow_one] at t
  dsimp only
  rw [trace,m.1,m.2.1,sub_div,sub_div,t,mul_div_right_comm,ratio_fix h g,biasV,rise,
    Nat.cast_sub (by omega : 1 ≤ b.width),Nat.cast_one]
  ring

end Percolation
end Lens
end LeafSplit
end

/- Assemble -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Lens
variable {K : Type} [Field K]

namespace Percolation

variable {z r : K} {a b : Shape}

lemma join_model (h : Safe z) (g : r ≠ 0) (hb : 2 ≤ b.width)
    (ma : Model z r a) (mb : Model z r b) (j : ℕ) :
    Model z r (.link a b j) := by
  unfold Model
  dsimp only [process,fuse]
  rw [wire h g hb mb,done h g hb mb,ma.1,ma.2.1,ma.2.2,mb.2.2]
  refine ⟨?_,?_,?_⟩
  · rw [Shape.width,pow_succ,roll]
    ring
  · rw [Shape.width,Nat.cast_add,Nat.cast_one,roll]
    ring
  · simp only [predict,roll,Shape.inner,shifts,Multiset.map_cons,Multiset.map_add,
      Multiset.sum_cons,Multiset.sum_add,Multiset.card_cons,Multiset.card_add,
      Nat.cast_add,Nat.cast_one,Spin.leaves]
    unfold rise gift
    ring

theorem model_of_draw (h : Safe z) (g : r ≠ 0) (f : Draw G A v a) : Model z r a := by
  induction f with
  | fan _ => exact fan_model _ _ _
  | link _ _ hb _ ma mb => exact join_model h g hb ma mb _

lemma final_trace (h : Safe z) (g : r ≠ 0) (ha : 3 ≤ a.width) (m : Model z r a) :
    let s := roll z (color z r) a
    let j := a.width-2
    (focus z r).trace j ((focus z r).process a).z ((focus z r).process a).l =
      biasV z r j + r^2*rise z s j - r*(1-r*(1-keep z j))*s.base := by
  have t := scaled h g (a.width-2) 2 (roll z (color z r) a).val
  rw [show a.width-2+2=a.width by omega] at t
  dsimp only
  rw [trace,m.1,m.2.1,sub_div,sub_div,t,mul_div_right_comm,ratio_fix h g,biasV,rise,
    Nat.cast_sub (by omega : 2 ≤ a.width),Nat.cast_ofNat]
  ring

theorem center_value (h : Safe z) (g : r ≠ 0) (f : Draw G A v a) (ha : 3 ≤ a.width) :
    (focus z r).total a = r^2*score z (color z r) a +
      (r^2-r)*((Spin.leaves a:K)*(color z r-1)) +
      shifts z r a.weights - (a.inner.card:K)*(r-1)^2 := by
  have m := model_of_draw h g f
  dsimp only [total]
  rw [final_trace h g ha m,m.2.2]
  simp only [predict,Shape.weights,score,shifts,Multiset.map_cons,Multiset.sum_cons,rise,gift]
  ring

end Percolation
end Lens
end LeafSplit
end

/- Flow -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Lens
variable {K : Type} [Field K]

namespace Center

variable {x h : K} {z l : SeriesField K} {z' l' : K}

theorem line (s : Stable x h) (j : ℕ) (fz : Spec z z') (fl : Spec l l') :
    Spec ((reach x h).trace j z l) ((center x h).trace j z' l') :=
  ((fz.sub Spec.one).sub ((pair j).2.mul fl)).div (pair j).1 (s j)

lemma arms (L : Multiset ℕ) :
    Spec ((reach x h).armZ L) ((center x h).armZ L) ∧
    Spec ((reach x h).armL L) ((center x h).armL L) := by
  induction L using Multiset.induction_on with
  | empty =>
    simp only [armZ,armL,Multiset.map_zero,Multiset.sum_zero,Multiset.prod_zero]
    exact ⟨Spec.one,Spec.zero⟩
  | cons i L ih =>
    have g := (Spec.scalar x).div ((q (h := h) (x := x)).pow (i-1)) (by simp)
    simp only [armZ,armL,Multiset.map_cons,Multiset.sum_cons,Multiset.prod_cons]
    exact ⟨(Spec.one.add g).mul ih.1,g.add ih.2⟩

theorem follow (s : Stable x h) (a : Shape) :
    let v := (reach x h).process a
    let w := (center x h).process a
    Spec v.z w.z ∧ Spec v.l w.l ∧ Spec v.r w.r := by
  induction a with
  | fan L => exact ⟨(arms (x := x) (h := h) L).1,(arms (x := x) (h := h) L).2,Spec.zero⟩
  | link a b i ia ib =>
    have d := (ib.1.sub (pair (x := x) (h := h) (b.width-1)).2).div (pair (x := x) (h := h) (b.width-1)).1 (s _)
    have j := d.div ((q (h := h) (x := x)).pow i) (by simp)
    have r := line s (b.width-1) ib.1 ib.2.1
    exact ⟨ia.1.mul (Spec.one.add j),ia.2.1.add j,ia.2.2.add (ib.2.2.add r)⟩

theorem whole (s : Stable x h) (a : Shape) :
    Spec ((reach x h).total a) ((center x h).total a) := by
  have u := follow s a
  exact u.2.2.add (line s _ u.1 u.2.1)

theorem same {a b : Shape} (s : Stable x h) (hh : h ≠ 0)
    (ht : G.IsTree) (hu : H.IsTree) (hs : ∀ j, countS G j = countS H j)
    (f : Draw G univ v a) (g : Draw H univ w b)
    (ha : 3 ≤ a.width) (hb : 3 ≤ b.width) (e : a.weights = b.weights) :
    (center x h).total a = (center x h).total b := by
  have t := whole s a
  rw [invariant (s.good hh) ht hu hs f g (by omega) (by omega) e] at t
  exact t.unique (whole s b)

end Center
end Lens
end LeafSplit
end

/- Steiner -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Lens.Percolation

variable {K : Type} [Field K] {a b : Shape}

theorem invariant {z : K} (hz : Safe z) (y : K) (hy : 1+z ≠ y)
    (ht : G.IsTree) (hu : H.IsTree) (hs : ∀ j, countS G j = countS H j)
    (f : Draw G univ v a) (g : Draw H univ w b)
    (ha : 3 ≤ a.width) (hb : 3 ≤ b.width) :
    score z y a = score z y b := by
  let r := (1+z-y)/z
  have hr : r ≠ 0 := div_ne_zero (sub_ne_zero.mpr hy) hz.1
  have hy' : color z r = y := by
    rw [color,show r*z = 1+z-y from div_mul_cancel₀ _ hz.1]
    ring
  have e := degree_lists ht hu hs f g ha hb
  have hi : a.inner.card = b.inner.card := by
    simpa [Shape.weights] using congrArg Multiset.card e
  have hl : Spin.leaves a = Spin.leaves b := by
    rw [← total_leaves f (by omega),← total_leaves g (by omega),e]
  have h : (focus z r).total a = (focus z r).total b :=
    Center.same (stable hz hr) (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hr) hz.1))
      ht hu hs f g ha hb e
  rw [center_value hz hr f ha,center_value hz hr g hb,hy',hl,e,hi] at h
  apply mul_left_cancel₀ (pow_ne_zero 2 hr)
  linear_combination h

/-- Subdivision lengths disappear from this statistic. Each branching
vertex of degree d uses the reciprocal of 1 + z + ... + z^(d-2). -/
theorem recover {m : ℕ} {J : SimpleGraph (Fin m)} {x : Fin m}
    (ht : G.IsTree) (hu : J.IsTree) (hc : UniformPendant.same G J)
    (hv : v ∈ hubs G) (hx : x ∈ hubs J) :
    ∃ a b, Draw G univ v a ∧ Draw J univ x b ∧
      3 ≤ a.width ∧ 3 ≤ b.width ∧ a.weights.card = (hubs G).card ∧
      indist a b ∧ Spin.tips a = Spin.tips b ∧ Spin.gaps a = Spin.gaps b ∧
      Spin.pins a 0 = Spin.pins b 0 ∧
      ∀ (K : Type) [Field K] (z y : K), Safe z → 1+z ≠ y → score z y a = score z y b := by
  have hn := same_order hc
  subst m
  obtain ⟨a,b,f,g,ha,hb,hn,h,he,hg⟩ := separateLengths ht hu hc hv hx
  refine ⟨a,b,f,g,ha,hb,hn,h,he,hg,Spin.incidence h f g ha hb,?_⟩
  intro K inst z y hz hy
  exact invariant hz y hy ht hu (ForestSignature.recover ht hu hc) f g ha hb

end Lens.Percolation
end LeafSplit
end

/- Neighborhood -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Spin
open Lens

variable {K : Type} [Field K]

def fringe : Shape → Multiset ℕ
  | .fan L => L
  | .link a _ _ => fringe a

def exits : Shape → Multiset ℕ
  | .fan _ => 0
  | .link a _ i => (i+1) ::ₘ exits a

def distant : Shape → Multiset ℕ
  | .fan _ => 0
  | .link a b _ => distant a + gaps b

def rest : Shape → Multiset ℕ
  | .fan _ => 0
  | .link a b _ => rest a + tips b

lemma near_counts (a : Shape) :
    fringe a + rest a = tips a ∧ exits a + distant a = gaps a ∧
    (fringe a).card + (exits a).card = a.width := by
  induction a with
  | fan L => simp [fringe,rest,tips,gaps,exits,distant,Shape.width]
  | link a b i ia _ =>
    simp [fringe,rest,tips,gaps,exits,distant,Shape.width,← add_assoc,ia.1,ia.2.1,ia.2.2]

variable {a b : Shape} {m : ℕ} {L M : Multiset ℕ}

def Low (a : Shape) (m : ℕ) := ∀ i ∈ a.inner, m < i

lemma splitLow {j : ℕ} (h : Low (.link a b j) m) :
    Low a m ∧ Low b m ∧ m < deg b 1 := by
  have f := h (b.width-1) (by simp [Shape.inner])
  refine ⟨fun i e => h i (by simp [Shape.inner,e]),fun i e => h i (by simp [Shape.inner,e]),?_⟩
  unfold deg
  omega

lemma low_weight (a : Shape) (h : Low a m) (e : deg a 0 = m) :
    a.weights.count m = 1 := by
  simp only [deg,Nat.add_zero] at e
  have j : m ∉ a.inner := fun g => (lt_irrefl m) (h m g)
  rw [Shape.weights,e,Multiset.count_cons_self,Multiset.count_eq_zero_of_notMem j]

variable (r c u : R)

def cold (a : Shape) := cuts (r*c) u (tips a) * cuts r u (gaps a)
def single (a : Shape) :=
  cuts c u (fringe a) * cuts 1 u (exits a) * cuts (r*c) u (rest a) * cuts r u (distant a)

lemma cold_link (j : ℕ) :
    cold r c u (.link a b j) = cold r c u a * ((1-r*u^(j+1))*cold r c u b) := by
  simp [cold,cuts,tips,gaps]
  ring

lemma single_link (j : ℕ) :
    single r c u (.link a b j) = single r c u a * ((1-u^(j+1))*cold r c u b) := by
  simp [single,cold,fringe,exits,rest,distant,cuts]
  ring

end Spin
end LeafSplit
end

/- Samples -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Spin
open Lens

variable {K : Type} [Field K]

namespace Test

abbrev F := SeriesField ℚ
abbrev liftQ : ℚ →+* F := up.comp C

lemma inject : Function.Injective liftQ :=
  Spec.inject.comp (show Function.Injective (C : ℚ →+* ℚ⟦X⟧) from
    fun _ _ h => by simpa using congrArg constantCoeff h)

def Fresh (r : F) := ∀ x, r ≠ liftQ x

def point (x : ℚ) : F := up (C x + X)

lemma point_value (x : ℚ) : Spec (point x) x :=
  ⟨_,rfl,by simp⟩

lemma fresh_point (x : ℚ) : Fresh (point x) := by
  intro y h
  have z := Spec.inject (show up (C x + X) = up (C y) from h)
  have e := congrArg (coeff 1) z
  simp at e

variable {r : F} {L M : Multiset ℕ}

lemma Fresh.nz (h : Fresh r) : r ≠ 0 := by rw [← map_zero liftQ]; exact h _

lemma Fresh.inv (h : Fresh r) : Fresh r⁻¹ := by
  intro y e
  have q := congrArg (fun x : F => x⁻¹) e
  simp only [inv_inv,← map_inv₀] at q
  exact h _ q

lemma Fresh.factor (h : Fresh r) (j : ℕ) : 1-r⁻¹*(liftQ 2)^j ≠ 0 := by
  intro e
  have m := sub_eq_zero.mp e
  have hr := h.nz
  apply h (2^j)
  rw [map_pow]
  field_simp at m
  exact m

lemma vanish (j : ℕ) (L : Multiset ℕ) :
    cuts ((2:ℚ)^j)⁻¹ 2 L = 0 ↔ j ∈ L := by
  induction L using Multiset.induction_on with
  | empty => simp [cuts]
  | cons i L ih =>
    have h : 1-((2:ℚ)^j)⁻¹ * 2^i = 0 ↔ j=i := by
      rw [sub_eq_zero]
      constructor
      · intro e
        field_simp at e
        exact (pow_right_strictMono₀ (show (1:ℚ)<2 by norm_num)).injective e
      · rintro rfl
        field_simp
    unfold cuts at *
    rw [Multiset.map_cons,Multiset.prod_cons,mul_eq_zero,h,ih,Multiset.mem_cons]

lemma nonzero (j : ℕ) (hp : 0 < j) (L : Multiset ℕ) :
    cuts ((2:ℚ)^j) 2 L ≠ 0 := by
  induction L using Multiset.induction_on with
  | empty => simp [cuts]
  | cons i L ih =>
    unfold cuts at *
    rw [Multiset.map_cons,Multiset.prod_cons,← pow_add]
    exact mul_ne_zero (sub_ne_zero.mpr (one_lt_pow₀ (by norm_num) (by omega)).ne) ih

end Test
end Spin
end LeafSplit
end

/- CancelSample -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Spin
open Lens

variable {K : Type} [Field K]

namespace Test

variable {r : F} {L M A₀ B₀ : Multiset ℕ} {x y : ℚ}

lemma cuts_at (hr : Spec r x) (L : Multiset ℕ) :
    Spec (cuts r (liftQ 2) L) (cuts x 2 L) := by
  induction L using Multiset.induction_on with
  | empty => simp only [cuts,Multiset.map_zero,Multiset.prod_zero]; exact Spec.one
  | cons i L ih =>
    unfold cuts at *
    rw [Multiset.map_cons,Multiset.prod_cons,Multiset.map_cons,Multiset.prod_cons]
    exact (Spec.one.sub (hr.mul ((Spec.scalar 2).pow i))).mul ih

def Tests (x y : ℚ) (L M A₀ B₀ : Multiset ℕ) :=
  ∀ r : F, Fresh r →
    cuts r⁻¹ (liftQ 2) L * cuts r (liftQ 2) A₀ * liftQ x =
      cuts r⁻¹ (liftQ 2) M * cuts r (liftQ 2) B₀ * liftQ y

lemma Tests.contains (h : Tests x y L M A₀ B₀) (hy : y ≠ 0)
    {j : ℕ} (hp : 0 < j) (hj : j ∈ L) : j ∈ M := by
  have v := point_value ((2:ℚ)^j)
  have t := v.inv (by positivity)
  have p := ((cuts_at t L).mul (cuts_at v A₀)).mul (Spec.scalar x)
  change Spec (_ * liftQ x) _ at p
  rw [h _ (fresh_point _)] at p
  have s := p.unique (((cuts_at t M).mul (cuts_at v B₀)).mul (Spec.scalar y))
  rw [(vanish j L).mpr hj,zero_mul,zero_mul] at s
  exact (vanish _ _).mp
    ((mul_eq_zero.mp ((mul_eq_zero.mp s.symm).resolve_right hy)).resolve_right (nonzero j hp B₀))

lemma Tests.le (h : Tests x y L M A₀ B₀) (hy : y ≠ 0)
    (hl : TwigTree.good L) : L ≤ M := by
  induction L using Multiset.induction_on generalizing M with
  | empty => simp
  | cons i L ih =>
    have m := h.contains hy (hl i (by simp)) (by simp)
    obtain ⟨M,rfl⟩ := Multiset.exists_cons_of_mem m
    apply Multiset.cons_le_cons
    apply ih _ (fun j e => hl j (Multiset.mem_cons_of_mem e))
    intro r hr
    have e := h r hr
    unfold cuts at *
    simp only [Multiset.map_cons,Multiset.prod_cons,mul_assoc] at e ⊢
    exact mul_left_cancel₀ (hr.factor i) e

lemma Tests.swap (h : Tests x y L M A₀ B₀) : Tests x y A₀ B₀ L M := by
  intro r hr
  have q := h _ hr.inv
  rw [inv_inv,mul_comm (cuts r _ _),mul_comm (cuts r _ M)] at q
  exact q

lemma Tests.eq (h : Tests x y L M A₀ B₀) (hx : x ≠ 0) (hy : y ≠ 0)
    (hl : TwigTree.good L) (hm : TwigTree.good M) : L = M :=
  le_antisymm (h.le hy hl) (Tests.le (A₀ := B₀) (B₀ := A₀) (x := y)
    (fun r hr => (h r hr).symm) hx hm)

end Test
end Spin
end LeafSplit
end

/- Isolate -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Spin
open Lens

variable {K : Type} [Field K]

variable {a b : Shape} {m : ℕ} (r i t c u : R)

lemma rays_both (L : Multiset ℕ) :
    (L.map (ray r c u)).prod = (cuts c u L,cuts (r*c) u L) := by
  induction L using Multiset.induction_on with
  | empty => simp [cuts]; rfl
  | cons j L ih =>
    unfold cuts at *
    rw [Multiset.map_cons,Multiset.prod_cons,ih]
    ext <;> simp [ray]

/-- With t nilpotent, the only branching vertex allowed to be active
is the root. No restriction on the degree of the root is needed. -/
lemma first (ht : t^(m+1) = 0) (h : Low a m) (k : ℕ) :
    norm r i t c u a k = (-r*t^(deg a k)*single r c u a,cold r c u a) := by
  induction a generalizing k with
  | fan L =>
    rw [norm,rays_both]
    ext <;> simp [deg,Shape.width,cold,single,fringe,rest,exits,distant,tips,gaps,cuts]
  | link a b j ha hb =>
    obtain ⟨p,q,e⟩ := splitLow h
    have z : t^(deg b 1) = 0 := pow_eq_zero_of_le (Nat.succ_le_of_lt e) ht
    have f : deg (.link a b j) k = deg a (k+1) := by simp only [deg,Shape.width]; omega
    rw [norm,ha p (k+1),hb q 1,z,f,cold_link,single_link]
    ext <;> simp [gate,mul_assoc]

def modStep (t : R) (m : ℕ) := Ideal.span ({t^(m+1)} : Set R)

lemma step_lead (h : Low a m) (e : deg a 0 = m) :
    t^(m+1) ∣ sum r i t c u a -
      (-r*t^m * single r c u a + cold r c u a) := by
  let I := modStep t m
  let f := Ideal.Quotient.mk I
  have ne : (f t)^(m+1) = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have g (s : R) (L : Multiset ℕ) : f (cuts s u L) = cuts (f s) (f u) L := by
    induction L using Multiset.induction_on with
    | empty => simp [cuts]
    | cons j L ih =>
      unfold cuts at *
      rw [Multiset.map_cons,Multiset.prod_cons,Multiset.map_cons,Multiset.prod_cons,map_mul,ih]
      simp
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
  change f _ = 0
  rw [map_sub,mapSum,map_add,map_mul,map_mul,map_neg,map_pow,sum,first _ _ _ _ _ ne h,e]
  simp only [single,cold,map_mul,map_one,g,sub_self]

end Spin
end LeafSplit
end

/- Dominant -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Spin
open Lens

variable {K : Type} [Field K]

variable {a b : Shape} {m : ℕ}

lemma bond (r i t c u : R) (h : Low a m) (g : Low b m)
    (e : deg a 0 = m) (d : deg b 0 = m) (hl : tips a = tips b) (hg : gaps a = gaps b)
    (hs : sum r i t c u a = sum r i t c u b) :
    t^(m+1) ∣ t^m * (r * (single r c u a - single r c u b)) := by
  have q := step_lead r i t c u h e
  have p := step_lead r i t c u g d
  have y : cold r c u a = cold r c u b := by rw [cold,cold,hl,hg]
  rw [y,hs] at q
  convert dvd_sub q p using 1
  ring

variable {r u : K}

lemma map_cuts {S : Type} [CommRing S] (f : R →+* S) (x y : R) (L : Multiset ℕ) :
    f (cuts x y L) = cuts (f x) (f y) L := by
  induction L using Multiset.induction_on with
  | empty => simp [cuts]
  | cons j L ih =>
    unfold cuts at *
    rw [Multiset.map_cons,Multiset.prod_cons,Multiset.map_cons,Multiset.prod_cons,map_mul,ih]
    simp

theorem dominant (h : indist a b) (g : Low a m) (p : Low b m)
    (e : deg a 0 = m) (d : deg b 0 = m) (hl : tips a = tips b) (hg : gaps a = gaps b)
    (hr : r ≠ 0) (hr1 : r ≠ 1) (hu : u ≠ 1) (hu' : u ≠ r⁻¹) :
    single r r⁻¹ u a = single r r⁻¹ u b := by
  have eqn := formal h r u hr hr1 hu hu'
  obtain ⟨P,hP⟩ := bond _ _ _ _ _ g p e d hl hg eqn
  rw [pow_succ,mul_assoc] at hP
  have f := congrArg constantCoeff (mul_left_cancel₀ (pow_ne_zero m PowerSeries.X_ne_zero) hP)
  simp only [map_mul,map_sub,constantCoeff_C,constantCoeff_X,zero_mul,single,map_cuts,
    at_zero,map_one] at f
  unfold single
  exact sub_eq_zero.mp ((mul_eq_zero.mp f).resolve_left hr)

end Spin
end LeafSplit
end

/- Smallest -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Spin
open Lens

variable {a b : Shape} {m : ℕ}

lemma near_valid (f : Draw G A v a) :
    TwigTree.good (fringe a) ∧ TwigTree.good (rest a) ∧
    TwigTree.good (exits a) ∧ TwigTree.good (distant a) := by
  obtain ⟨hl,hg⟩ := valid f
  rw [← (near_counts a).1] at hl
  rw [← (near_counts a).2.1] at hg
  exact ⟨fun j e => hl j (Multiset.mem_add.mpr (Or.inl e)),
    fun j e => hl j (Multiset.mem_add.mpr (Or.inr e)),
    fun j e => hg j (Multiset.mem_add.mpr (Or.inl e)),
    fun j e => hg j (Multiset.mem_add.mpr (Or.inr e))⟩

namespace Test

def middle (a : Shape) : ℚ := cuts 1 2 (exits a) * cuts 1 2 (rest a)

lemma levelQ {L : Multiset ℕ} (g : TwigTree.good L) : cuts (1:ℚ) 2 L ≠ 0 := by
  have t : Free (2:ℚ) := fun i h => sub_ne_zero.mpr (one_lt_pow₀ (by norm_num) h.ne').ne
  simpa [cuts,level] using level_ne t g

lemma middle_ne (f : Draw G A v a) : middle a ≠ 0 := by
  obtain ⟨_,q,s,_⟩ := near_valid f
  exact mul_ne_zero (levelQ s) (levelQ q)

lemma measure (r : F) (hr : Fresh r) (a : Shape) :
    single r r⁻¹ (liftQ 2) a =
      cuts r⁻¹ (liftQ 2) (fringe a) * cuts r (liftQ 2) (distant a) * liftQ (middle a) := by
  rw [single,mul_inv_cancel₀ hr.nz,middle,map_mul,map_cuts,map_cuts,map_one]
  ring

lemma equation (h : indist a b) (g : Low a m) (p : Low b m)
    (e : deg a 0 = m) (d : deg b 0 = m) (hl : tips a = tips b) (hg : gaps a = gaps b) :
    Tests (middle a) (middle b) (fringe a) (fringe b) (distant a) (distant b) := by
  intro r hr
  rw [← measure r hr,← measure r hr]
  exact dominant h g p e d hl hg hr.nz (by rw [← map_one liftQ]; exact hr 1)
    (by rw [← map_one liftQ]; exact inject.ne (by norm_num)) (hr.inv _).symm

end Test

theorem smallest (h : indist a b) (f : Draw G A v a) (g : Draw H B w b)
    (ha : 3 ≤ a.width) (hb : 3 ≤ b.width) (l : Low a m)
    (e : deg a 0 = m) (d : deg b 0 = m) : fringe a = fringe b ∧ exits a = exits b := by
  obtain ⟨hl,hg⟩ := identify h f g ha hb
  have q : a.inner = b.inner := by
    have eqn := h.1
    simp only [deg,Nat.add_zero] at e d
    simpa only [Shape.weights,e,d,Multiset.cons_inj_right] using eqn
  have p : Low b m := by unfold Low; rw [← q]; exact l
  have t := Test.equation h l p e d hl hg
  have x := Test.middle_ne f
  have y := Test.middle_ne g
  obtain ⟨u,_,_,r⟩ := near_valid f
  obtain ⟨v,_,_,s⟩ := near_valid g
  refine ⟨t.eq x y u v,?_⟩
  rw [← (near_counts a).2.1,← (near_counts b).2.1,t.swap.eq x y r s] at hg
  exact add_right_cancel hg

end Spin
end LeafSplit
end

/- Pivot -/
noncomputable section
namespace LeafSplit.Lens
open Finset SimpleGraph ForestSignature TwigTree
open Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)}
variable {P Q R L M : Finset (Fin n)} {x y z : Fin n}
variable {g k h : ℕ} {A B C D : Multiset ℕ}

theorem commute_join_span (ht : G.IsTree) (e : Join G Q P y x)
    (s : Span G (Q ∪ P) y R z M k) :
    ∃ U, Span G Q y R z U k ∧ Span G U y P x M 0 := by
  induction k generalizing R z with
  | zero =>
    cases s with
    | direct f =>
      obtain ⟨h1,h2⟩ := Finset.disjoint_union_left.mp f.dj
      have a : Join G Q R y z := ⟨e.left,f.right,h1,e.fst,f.snd,f.edge⟩
      have b : Join G (Q ∪ R) P y x :=
        ⟨(a.edges ht).2,e.right,Finset.disjoint_union_left.mpr ⟨e.dj,h2.symm⟩,
          mem_union_left _ e.fst,e.snd,e.edge⟩
      rw [union_right_comm Q P R]
      exact ⟨Q ∪ R,.direct a,.direct b⟩
  | succ k ih =>
    cases s with
    | step f s =>
      obtain ⟨U,a,b⟩ := ih s
      exact ⟨U,.step f a,b⟩

/-- Two disjoint paths from the same root may be attached in either order. -/
theorem commute_spans (ht : G.IsTree) (a : Span G Q y P x L g)
    (b : Span G L y R z M k) :
    ∃ U, Span G Q y R z U k ∧ Span G U y P x M g := by
  induction g generalizing P x with
  | zero =>
    cases a with
    | direct e => exact commute_join_span ht e b
  | succ g ih =>
    cases a with
    | step e s =>
      obtain ⟨U,c,d⟩ := ih s
      exact ⟨U,c,.step e d⟩


namespace Shape

def fuel : Shape → ℕ
  | .fan _ => 0
  | .link a b _ => fuel a + fuel b + b.inner.card + 1

def big (m : ℕ) : Shape → Prop
  | .fan _ => False
  | .link a b _ => big m a ∨ m ≤ b.inner.card

end Shape

variable {a b c : Shape}

theorem Draw.swap (ht : G.IsTree) (f : Draw G P x ((a.link b g).link c k)) :
    Draw G P x ((a.link c k).link b g) := by
  cases f with
  | link fa fc hc t =>
    cases fa with
    | link fa fb hb s =>
      obtain ⟨U,u,v⟩ := commute_spans ht s t
      exact .link (.link fa fc hc u) fb hb v

lemma Draw.expose (ht : G.IsTree) (f : Draw G P x a) {d : ℕ} (e : a.big d) :
    ∃ b c i, Draw G P x (.link b c i) ∧ d ≤ c.inner.card ∧
      (b.link c i).width = a.width ∧ (b.link c i).inner.card = a.inner.card ∧
      (b.link c i).fuel = a.fuel := by
  induction f with
  | fan _ => exact e.elim
  | @link P Q R x y a b k p q hb s ih _ =>
    rcases e with e|e
    · obtain ⟨a',c,i,g,h,u,v,w⟩ := ih e
      have t := Draw.swap ht (Draw.link g q hb s)
      refine ⟨_,_,_,t,h,?_⟩
      simp only [Shape.width,Shape.inner,Shape.fuel,Multiset.card_cons,Multiset.card_add] at *
      omega
    exact ⟨a,b,k,.link p q hb s,e,rfl,rfl,rfl⟩

theorem Draw.turn (ht : G.IsTree) (f : Draw G P x (.link a b k)) (h : 2 ≤ a.width) :
    ∃ y, Draw G P y (.link b a k) ∧ 3 ≤ (b.link a k).width := by
  cases f with
  | link fa fb hb s => exact ⟨_,.link fb fa h (s.flip ht),by simp only [Shape.width]; omega⟩

end LeafSplit.Lens
end

/- Recenter -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Lens

variable {a b : Shape}

/-- Shift to a hub minimizing the sum of the numbers of edges in the
paths to all other hubs, ignoring degree-two vertices. -/
lemma recenter (ht : G.IsTree) (f : Draw G A v a)
    (ha : 3 ≤ a.width) (hc : a.inner.card = 4) :
    ∃ x b, Draw G A x b ∧ 3 ≤ b.width ∧ b.inner.card = 4 ∧ ¬b.big 2 := by
  suffices ∀ k, ∀ {v : Fin n} {a : Shape}, Draw G A v a → 3 ≤ a.width →
      a.inner.card = 4 → a.fuel ≤ k →
      ∃ x b, Draw G A x b ∧ 3 ≤ b.width ∧ b.inner.card = 4 ∧ ¬b.big 2 from
    this _ f ha hc le_rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro v a f ha hc hk
    by_cases e : a.big 2
    · obtain ⟨b,c,i,q,h,u,w,y⟩ := f.expose ht e
      obtain ⟨x,g,t⟩ := q.turn ht (by simp only [Shape.width] at u; omega)
      simp only [Shape.inner,Multiset.card_cons,Multiset.card_add] at w
      simp only [Shape.fuel] at y
      exact ih (c.link b i).fuel (by simp only [Shape.fuel]; omega) g t
        (by simp only [Shape.inner,Multiset.card_cons,Multiset.card_add]; omega) le_rfl
    exact ⟨v,a,f,ha,hc,e⟩

lemma single_shape (h : a.inner.card = 0) : ∃ L, a = .fan L := by
  cases a with
  | fan L => exact ⟨L,rfl⟩
  | link _ _ _ => simp [Shape.inner] at h

lemma double_shape (h : a.inner.card = 1) :
    ∃ L M i, a = .link (.fan L) (.fan M) i := by
  cases a with
  | fan L => simp [Shape.inner] at h
  | link a b i =>
    simp only [Shape.inner,Multiset.card_cons,Multiset.card_add] at h
    obtain ⟨L,rfl⟩ := single_shape (a := a) (by omega)
    obtain ⟨M,rfl⟩ := single_shape (a := b) (by omega)
    exact ⟨L,M,i,rfl⟩

end Lens
end LeafSplit
end

/- Five -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Lens

/-- The three unlabelled trees on five vertices. -/
inductive Topology
  | path
  | fork
  | star
  deriving DecidableEq

/-- The center C is a centroid with respect to the number of hubs.
The four indices count internal degree-two vertices on the four
connections. Arm bags record edge lengths. -/
structure Five where
  kind : Topology
  A : Multiset ℕ
  B : Multiset ℕ
  C : Multiset ℕ
  D : Multiset ℕ
  E : Multiset ℕ
  i : ℕ
  j : ℕ
  k : ℕ
  l : ℕ

namespace Five
open Shape

def tree (d : Five) : Shape :=
  let a := fan d.A
  let b := fan d.B
  let c := fan d.C
  let q := fan d.D
  let e := fan d.E
  match d.kind with
  | .path => (c.link (b.link a d.i) d.j).link (q.link e d.l) d.k
  | .fork => ((c.link (b.link a d.i) d.j).link q d.k).link e d.l
  | .star => (((c.link a d.i).link b d.j).link q d.k).link e d.l

lemma weight_card (d : Five) : d.tree.weights.card = 5 := by
  unfold tree
  cases d.kind <;> simp [Shape.weights,Shape.inner]

def Seen (G : SimpleGraph (Fin n)) (d : Five) :=
  (∃ v, Draw G univ v d.tree) ∧ 3 ≤ d.tree.width

lemma Seen.iso {m : ℕ} {J : SimpleGraph (Fin m)} (ht : G.IsTree) (hu : J.IsTree)
    {d : Five} (f : Seen G d) (g : Seen J d) : Nonempty (G ≃g J) := by
  obtain ⟨_,p⟩ := f.1
  obtain ⟨_,q⟩ := g.1
  exact (matchDrawing ht hu p q).iso

end Five
end Lens
end LeafSplit
end

/- Classify -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Lens
open Shape

variable {a : Shape}

lemma peel {k : ℕ} (n : a.inner.card = k+1) (h : ¬a.big 2) :
    (∃ b L i, a = .link b (.fan L) i ∧ b.inner.card = k ∧ ¬b.big 2) ∨
    (∃ b L M i j, a = .link b (.link (.fan L) (.fan M) i) j ∧
      b.inner.card + 1 = k ∧ ¬b.big 2) := by
  cases a with
  | fan _ => simp [Shape.inner] at n
  | link a b i =>
    simp only [Shape.inner,Multiset.card_cons,Multiset.card_add] at n
    simp only [big,not_or] at h
    rcases Nat.eq_zero_or_pos b.inner.card with hb|hb
    · obtain ⟨L,rfl⟩ := single_shape hb
      exact Or.inl ⟨a,L,i,rfl,by omega,h.1⟩
    obtain ⟨L,M,j,e⟩ := double_shape (a := b) (by have := h.2; omega)
    exact Or.inr ⟨a,L,M,j,i,by rw [e],by have := h.2; omega,h.1⟩

theorem classify (ht : G.IsTree) (f : Draw G A v a)
    (n : a.inner.card = 4) (h : ¬a.big 2) :
    ∃ d : Five, Draw G A v d.tree ∧ d.tree.width = a.width := by
  obtain ⟨b,E,l,rfl,n,h⟩|⟨b,D,E,l,k,rfl,n,h⟩ := peel n h
  · obtain ⟨a,D,k,rfl,n,h⟩|⟨a,B,L,i,j,rfl,n,h⟩ := peel n h
    · obtain ⟨b,B,j,rfl,n,h⟩|⟨b,B,L,i,j,rfl,n,h⟩ := peel n h
      · obtain ⟨C,L,i,rfl⟩ := double_shape n
        exact ⟨⟨.star,L,B,C,D,E,i,j,k,l⟩,f,rfl⟩
      obtain ⟨C,rfl⟩ := single_shape (a := b) (by omega)
      exact ⟨⟨.fork,L,B,C,D,E,i,j,k,l⟩,f,rfl⟩
    obtain ⟨C,D,k,rfl⟩ := double_shape (a := a) (by omega)
    cases f with
    | link p q e s => exact ⟨⟨.fork,L,B,C,D,E,i,j,k,l⟩,.link (p.swap ht) q e s,rfl⟩
  obtain ⟨b,M,j,rfl,n,h⟩|⟨b,B,L,i,j,rfl,n,h⟩ :=
    peel (a := b) (k := 1) (by omega) h
  · obtain ⟨C,L,i,rfl⟩ := double_shape n
    have g := f.swap ht
    cases g with
    | link p q e s => exact ⟨⟨.fork,E,D,C,L,M,l,k,i,j⟩,.link (p.swap ht) q e s,rfl⟩
  obtain ⟨C,rfl⟩ := single_shape (a := b) (by omega)
  exact ⟨⟨.path,L,B,C,D,E,i,j,k,l⟩,f,rfl⟩

end Lens
end LeafSplit
end

/- Pairing -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Lens.Five
variable {d e : Five}

theorem layout (ht : G.IsTree) (hb : (hubs G).card = 5) :
    ∃ d : Five, Seen G d := by
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (hubs G).card by omega)
  obtain ⟨p,f,h⟩ := exists_draw ht (full_all ht) (mem_univ v)
  have a : 3 ≤ p.width := by simpa [h,near_all] using (mem_filter.mp hv).2
  have q := (drawHubs ht f a).trans hb
  simp only [Shape.weights,Multiset.card_cons] at q
  obtain ⟨w,b,r,j,x,t⟩ := recenter ht f a (by omega)
  obtain ⟨d,g,y⟩ := classify ht r x t
  exact ⟨d,⟨_,g⟩,y.symm ▸ j⟩

structure Pairing (G H : SimpleGraph (Fin n)) (d e : Five) : Prop where
  tree : G.IsTree
  tree' : H.IsTree
  same : ∀ μ, countS G μ = countS H μ
  left : Seen G d
  right : Seen H e

namespace Pairing
variable (p : Pairing G H d e)
include p

lemma turn : Pairing H G e d :=
  ⟨p.tree',p.tree,fun i => (p.same i).symm,p.right,p.left⟩

theorem read : indist d.tree e.tree ∧ Spin.tips d.tree = Spin.tips e.tree ∧
    Spin.gaps d.tree = Spin.gaps e.tree ∧ Spin.pins d.tree 0 = Spin.pins e.tree 0 := by
  obtain ⟨_,f⟩ := p.left.1
  obtain ⟨_,g⟩ := p.right.1
  have a := p.left.2
  have b := p.right.2
  have r := sameDrawings p.tree p.tree' p.same f g a b
  obtain ⟨u,v⟩ := Spin.identify r f g a b
  exact ⟨r,u,v,Spin.incidence r f g a b⟩

theorem steiner {K : Type} [Field K] {z y : K}
    (hz : Percolation.Safe z) (hy : 1+z ≠ y) :
    Percolation.score z y d.tree = Percolation.score z y e.tree := by
  obtain ⟨_,f⟩ := p.left.1
  obtain ⟨_,g⟩ := p.right.1
  exact Percolation.invariant hz _ hy p.tree p.tree' p.same f g p.left.2 p.right.2

end Pairing

theorem suffice {m : ℕ} {J : SimpleGraph (Fin m)}
    (ht : G.IsTree) (hu : J.IsTree) (hb : (hubs G).card = 5)
    (hc : UniformPendant.same G J)
    (h : ∀ {n : ℕ} (G H : SimpleGraph (Fin n)) (d e : Five),
      Pairing G H d e → Nonempty (G ≃g H)) : Nonempty (G ≃g J) := by
  have hn := same_order hc
  subst m
  have hs := ForestSignature.recover ht hu hc
  have hJ : (hubs J).card = 5 := ((stats ht hu hs).degrees (3 ≤ ·)).symm.trans hb
  obtain ⟨d,f⟩ := layout ht hb
  obtain ⟨e,g⟩ := layout hu hJ
  exact h G J d e ⟨ht,hu,hs,f,g⟩

end Lens.Five
end LeafSplit
end

/- Coil -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Spray
open Lens

variable (μ : ℕ → R) (t : R)


def V : R[X] := 1 + C t * X

def coil (s : R[X]) : ℕ → R[X]
  | 0 => s
  | k+1 => center μ (V t * coil s k)

def probe : Shape → R[X]
  | .fan L => V t * (L.map (fun i => coil μ t X (i-1))).prod
  | .link a b k => probe a * coil μ t (center μ (probe b)) k

lemma coil_const (c : R) (s : R[X]) (k : ℕ) :
    coil μ t (C c * s) k = C c * coil μ t s k := by
  induction k with
  | zero => rfl
  | succ k h =>
    rw [coil,h,mul_left_comm (V t),center_mul,coil]

lemma coil_shift (s : R[X]) (k : ℕ) :
    coil μ t (center μ (V t * s)) k = coil μ t s (k+1) := by
  induction k with
  | zero => rfl
  | succ k h => rw [coil,h]; rfl

def read (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (v : Fin n) :=
  root (V t) (costs μ (V t)) G A v

lemma one (G : SimpleGraph (Fin n)) (v : Fin n) : read μ t G {v} v = V t :=
  root_tip _ _ _ _

lemma join (ht : G.IsTree) (h : Join G A B v w) :
    read μ t G (A ∪ B) v = read μ t G A v * center μ (read μ t G B w) :=
  join_law _ _ ht h

lemma across {k : ℕ} (ht : G.IsTree) (h : Span G A v B w D k) :
    read μ t G D v = read μ t G A v * coil μ t (center μ (read μ t G B w)) k := by
  induction h with
  | direct h => exact join _ _ ht h
  | step h _ ih => rw [ih,join _ _ ht h,one,coil_shift]

variable {μ}

lemma plain (h0 : μ 0 = 1) (h1 : μ 1 = 0) :
    center μ (V t) = C t * X := by
  simp [center,V,map_add,mom_mul,mom_one,mom_X,h0,h1]

lemma stick {k : ℕ} (h0 : μ 0 = 1) (h1 : μ 1 = 0) (ht : G.IsTree)
    (h : Stick G B w k) :
    center μ (read μ t G B w) = C t * coil μ t X (k-1) := by
  induction h with
  | one => rw [one,plain _ h0 h1]; rfl
  | @step B x y k h j ih =>
    have := h.pos
    rw [join _ _ ht j,one,ih,mul_left_comm (V t),center_mul,
      show k+1-1=k-1+1 by omega,coil]

end Spray
end LeafSplit
end

/- Branch -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Spray
open Lens

variable (μ : ℕ → R) (t : R)


variable {μ} {a b : Shape}

lemma bunch {L : Multiset ℕ} (h0 : μ 0 = 1) (h1 : μ 1 = 0) (ht : G.IsTree)
    (s : Spider G v A L) :
    read μ t G A v = C (t^L.card) * probe μ t (.fan L) := by
  induction s with
  | one => simp [one,probe]
  | add _ q j ih =>
    rw [join _ _ ht j,ih,stick _ h0 h1 ht q,probe,probe,
      Multiset.card_cons,pow_succ,map_mul,Multiset.map_cons,Multiset.prod_cons]
    ac_rfl

theorem decode (h0 : μ 0 = 1) (h1 : μ 1 = 0) (ht : G.IsTree) (d : Draw G A v a) :
    read μ t G A v = C (t^(Spin.tips a).card) * probe μ t a := by
  induction d with
  | fan h => exact bunch t h0 h1 ht h
  | link _ _ _ j ih ig =>
    rw [across _ _ ht j,ih,ig,center_mul,coil_const,Spin.tips,Multiset.card_add,
      pow_add,map_mul,probe]
    ac_rfl

theorem matching {d e : Five} (p : Five.Pairing G H d e)
    (h0 : μ 0 = 1) (h1 : μ 1 = 0) :
    t^(Spin.tips d.tree).card * mom μ (probe μ t d.tree) =
    t^(Spin.tips d.tree).card * mom μ (probe μ t e.tree) := by
  obtain ⟨i,hi⟩ := p.left.1
  obtain ⟨j,hj⟩ := p.right.1
  have r : mom μ (read μ t G univ i) = mom μ (read μ t H univ j) :=
    recover _ _ p.tree p.tree' p.same i j
  rw [decode t h0 h1 p.tree hi,decode t h0 h1 p.tree' hj,mom_mul,mom_mul,
    ← p.read.2.1] at r
  exact r

end Spray
end LeafSplit
end

/- Push -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Spray
open Lens

variable (μ : ℕ → R) (t : R)


variable {S : Type} [CommRing S] (φ : R →+* S)

lemma push_mom (p : R[X]) :
    φ (mom μ p) = mom (φ ∘ μ) (p.map φ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,map_add,hp,hq,Polynomial.map_add,map_add]
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial,mom_mul,mom_pow,map_mul,Polynomial.map_mul,
      map_C,Polynomial.map_pow,map_X,mom_mul,mom_pow]
    rfl

lemma push_center (p : R[X]) :
    (center μ p).map φ = center (φ ∘ μ) (p.map φ) := by
  rw [center,Polynomial.map_sub,map_C,push_mom,center]

lemma push_v : (V t).map φ = V (φ t) := by simp [V]

lemma push_coil (s : R[X]) (k : ℕ) :
    (coil μ t s k).map φ = coil (φ ∘ μ) (φ t) (s.map φ) k := by
  induction k with
  | zero => rfl
  | succ k h => rw [coil,push_center,Polynomial.map_mul,push_v,h,coil]

lemma push_probe (a : Shape) :
    (probe μ t a).map φ = probe (φ ∘ μ) (φ t) a := by
  induction a with
  | fan L =>
    rw [probe,Polynomial.map_mul,push_v,probe]
    congr 1
    induction L using Multiset.induction_on with
    | empty => simp
    | cons i l ih =>
      rw [Multiset.map_cons,Multiset.prod_cons,Polynomial.map_mul,push_coil,
        map_X,ih,Multiset.map_cons,Multiset.prod_cons]
  | link a b k i j =>
    rw [probe,Polynomial.map_mul,i,push_coil,push_center,j,probe]

end Spray
end LeafSplit
end

/- Sound -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Spray
open Lens

variable (μ : ℕ → R) (t : R)


variable {μ} {d e : Five}

lemma event (h0 : μ 0 = 1) (h1 : μ 1 = 0)
    (p : Five.Pairing G H d e) :
    mom (fun n => C (μ n)) (probe (fun n => C (μ n)) X d.tree) =
    mom (fun n => C (μ n)) (probe (fun n => C (μ n)) X e.tree) := by
  apply (isRegular_X_pow (Spin.tips d.tree).card).1
  exact matching X p (by simp [h0]) (by simp [h1])

theorem measure (h0 : μ 0 = 1) (h1 : μ 1 = 0)
    (p : Five.Pairing G H d e) :
    mom μ (probe μ t d.tree) = mom μ (probe μ t e.tree) := by
  have h := congrArg (evalRingHom t) (event h0 h1 p)
  rw [push_mom,push_mom,push_probe,push_probe] at h
  have a : (evalRingHom t) ∘ (fun n => C (μ n)) = μ := by ext; simp
  rw [a] at h
  simpa using h

def plainShape (μ : ℕ → R) : Shape → R[X]
  | .fan L => X^L.card
  | .link a b _ => plainShape μ a * center μ (plainShape μ b)

end Spray
end LeafSplit
end
