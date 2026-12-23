import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part14

/- Duplex -/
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


namespace Meter
variable (s : Meter)

lemma below (h : 0 < j) (m : TwigTree.good L) (n : TwigTree.good M)
    (b : ∀ i < d, L.count i = M.count i)
    (r : Tip (s.rate L - s.rate M) d (inc L M d)) :
    Tip (s.rate (j ::ₘ L) - s.rate (j ::ₘ M)) d (inc (j ::ₘ L) (j ::ₘ M) d) := by
  have p := (s.at_one j h).times (base_delta m n b)
  have c := p.down (show (d:ℤ) < j+(d:ℤ) by omega)
  have a : TwigTree.good (j ::ₘ 0) := by simpa [TwigTree.good] using h
  have g := c.plus ((s.level a).twist r)
  simp only [one_mul,zero_add,inc] at g
  rw [s.single h m,s.single h n,inc,Multiset.count_cons,Multiset.count_cons,
    Nat.cast_add,Nat.cast_add,add_sub_add_right_eq_sub]
  rw [add_sub_add_comm,← mul_sub,← mul_sub]
  exact g

lemma delta (s : Meter) {L M : Block} {d : ℕ} (m : TwigTree.good L) (n : TwigTree.good M) (b : ∀ i < d, L.count i = M.count i) :
    Tip (s.rate L - s.rate M) d (inc L M d) := by
  by_cases h : ∀ i ∈ L, d ≤ i
  · have k : ∀ i ∈ M, d ≤ i := by
      intro i e
      by_contra! r
      exact r.not_ge (h i (Multiset.count_pos.mp (by rw [b _ r]; exact Multiset.count_pos.mpr e)))
    exact (s.starts m h).minus (s.starts n k)
  push Not at h
  obtain ⟨j,u,r⟩ := h
  have e : j ∈ M := Multiset.count_pos.mp (by rw [← b _ r]; exact Multiset.count_pos.mpr u)
  obtain ⟨L,rfl⟩ := Multiset.exists_cons_of_mem u
  obtain ⟨M,rfl⟩ := Multiset.exists_cons_of_mem e
  have k : ∀ i < d, L.count i = M.count i := by
    intro i q
    have v := b i q
    simp only [Multiset.count_cons] at v
    omega
  have l : TwigTree.good L := fun i q => m i (Multiset.mem_cons_of_mem q)
  have y : TwigTree.good M := fun i q => n i (Multiset.mem_cons_of_mem q)
  exact s.below (m j (by simp)) l y k (delta s l y k)
termination_by L.card
decreasing_by
  simp_all only [Multiset.card_cons]
  omega

lemma product (m : TwigTree.good A₁) (n : TwigTree.good A₂)
    (k : TwigTree.good B₁) (l : TwigTree.good B₂)
    (r : base A₁ + base A₂ = base B₁ + base B₂)
    (e : s.rate A₁+s.rate A₂ = s.rate B₁+s.rate B₂)
    :
    s.rate (A₁+A₂) - s.rate (B₁+B₂) =
      (s.rate A₁-s.rate B₁)*(base A₂-base B₁) +
      (s.front A₁-s.front B₁)*(s.rate A₂-s.rate B₁) := by
  have w := s.times k m
  rw [add_comm,s.times m k] at w
  rw [s.times m n,s.times k l]
  linear_combination s.rate B₁ * r + s.front B₁ * e + w

end Meter

end Dial


end Atlas
end LeafSplit
end

/- Duet -/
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


lemma distinct {s : Meter} {p q : FieldU} {i : ℤ} {v : ℚ} (a : Tip p i v) (b : Tip q i (v+v))
    (g : v ≠ 0) (m : TwigTree.good L) (n : TwigTree.good M)
    (x : p = base L-base M) (y : q = s.rate L-s.rate M) : False := by
  subst p q
  have z : L ≠ M := by
    rintro rfl
    exact a.ne g (sub_self _)
  obtain ⟨d,h⟩ := first_of_ne z
  have r := base_delta m n h.prev
  have k := s.delta m n h.prev
  have w : i = d := a.index r g h.coef
  subst i
  have j := a.unique r
  have e := b.unique k
  exact g (by linarith)

theorem Meter.identify (s : Meter)
    (m : TwigTree.good A₁) (n : TwigTree.good A₂)
    (k : TwigTree.good B₁) (l : TwigTree.good B₂)
    (r : base A₁ + base A₂ = base B₁ + base B₂)
    (e : s.rate A₁+s.rate A₂ = s.rate B₁+s.rate B₂) :
    (A₁ = B₁ ∧ A₂ = B₂) ∨ (A₁ = B₂ ∧ A₂ = B₁) := by
  by_cases a : A₁ = B₁
  · rw [a] at r
    exact Or.inl ⟨a,base_unique n l (add_left_cancel r)⟩
  by_cases b : A₂ = B₁
  · rw [b,add_comm] at r
    exact Or.inr ⟨base_unique m l (add_left_cancel r),b⟩
  obtain ⟨i,p⟩ := first_of_ne a
  obtain ⟨j,q⟩ := first_of_ne b
  have d := (base_delta m k p.prev).times (base_delta n k q.prev)
  have h := ((s.delta m k p.prev).times (base_delta n k q.prev)).plus
    ((s.first m k p.prev).times (s.delta n k q.prev))
  exfalso
  refine distinct (s:=s) d h (mul_ne_zero p.coef q.coef) ((good_plus _ _).mpr ⟨m,n⟩)
    ((good_plus _ _).mpr ⟨k,l⟩) ?_ (s.product m n k l r e).symm
  rw [base_add,base_add]
  linear_combination -base B₁*r

def derivative (L : Block) :=
  base L * (L.map (fun j => U^j*(1-U^j)⁻¹)).sum

lemma derivative_add (L M : Block) :
    derivative (L+M) = derivative L * base M + base L * derivative M := by
  simp only [derivative,base_add,Multiset.map_add,Multiset.sum_add]
  ring

def velocity : Meter where
  front := base
  rate := derivative
  at_one := by
    intro j h
    rw [derivative,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,
      Multiset.sum_zero,add_zero,base_single]
    have e := (Tip.small (K:=ℚ) h).unit_inv
    simpa only [one_mul,U] using e.twist ((Tip.degree j).mul e)
  unit := by simp [derivative]
  times := fun _ _ => derivative_add _ _
  level := base_tip
  first := base_delta

end Dial


end Atlas
end LeafSplit
end

/- Secant -/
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


def changeAt (p : FieldU) (L : Block) := Jet.ratio p 1 U L
def slope (p : FieldU) (L : Block) := (base L - changeAt p L) / p

lemma changeAt_mul (p : FieldU) (L M : Block) :
    changeAt p (L+M) = changeAt p L * changeAt p M := by
  simp only [changeAt,Jet.ratio,Patch.cuts_add,mul_div_mul_comm]

lemma changeAt_single (p : FieldU) (j : ℕ) :
    changeAt p (j ::ₘ 0) = (1-p*U^j)/(1-U^j) := by simp [changeAt,Jet.ratio,Spin.cuts]

def secant (d : ℕ) (h : 0 < d) : Meter where
  front := changeAt (U^d)
  rate := slope (U^d)
  at_one := by
    intro j g
    have z := pow_ne_zero d (pin_ne (K:=ℚ))
    have a := pin_free (K:=ℚ) j g
    have y : slope (U^d) (j ::ₘ 0) = U^j * (1-U^j)⁻¹ := by
      rw [slope,base_single,changeAt_single]
      unfold U
      field_simp
      <;> ring
    rw [y]
    simpa only [mul_one,U] using (Tip.degree (K:=ℚ) j).mul (Tip.small g).unit_inv
  unit := by simp [slope,base_empty,changeAt,Jet.ratio,Spin.cuts]
  times := by
    intro l m _ _
    rw [slope,slope,slope,changeAt_mul,base_add]
    ring
  level := fun m => (Tip.raised (K:=ℚ) h).ratio Tip.one m
  first := by
    intro l m j a b e
    have g := Tip.raised (K:=ℚ) h
    have f := Tip.one (K:=ℚ)
    have k := Tip.cuts a f
    have v := Tip.cuts b f
    have r := ((g.delta a b e).mul k).minus ((f.delta a b e).mul (Tip.cuts a g))
    have u := r.div (v.mul k) (by simp)
    simp only [mul_zero,zero_mul,mul_one,sub_zero,zero_sub,div_one] at u
    have eq : changeAt (U^d) m - changeAt (U^d) l =
        ((Spin.cuts (U^d) U m - Spin.cuts (U^d) U l)*Spin.cuts 1 U l -
          (Spin.cuts 1 U m-Spin.cuts 1 U l)*Spin.cuts (U^d) U l) /
          (Spin.cuts 1 U m * Spin.cuts 1 U l) := by
      unfold changeAt Jet.ratio U
      field_simp [v.atOne,k.atOne]
      <;> ring
    unfold U at eq
    rw [← eq] at u
    have y := (Tip.empty (j:ℤ)).minus u
    simp only [zero_sub,neg_neg,neg_sub] at y
    exact y

theorem two_values (h : 0 < d)
    (m : TwigTree.good A₁) (n : TwigTree.good A₂)
    (k : TwigTree.good B₁) (l : TwigTree.good B₂)
    (r : base A₁ + base A₂ = base B₁ + base B₂)
    (e : changeAt (U^d) A₁+changeAt (U^d) A₂ = changeAt (U^d) B₁+changeAt (U^d) B₂) :
    (A₁ = B₁ ∧ A₂ = B₂) ∨ (A₁ = B₂ ∧ A₂ = B₁) := by
  apply (secant d h).identify m n k l r
  simp only [secant,slope,← add_div]
  congr 1
  linear_combination r-e

end Dial


end Atlas
end LeafSplit
end

/- Tempo -/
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


open Patch

def speed (L : Block) := (L.map (fun j => U^j*(1-U^j)⁻¹)).sum

lemma rate_disc (m : TwigTree.good L) : Spin.Rate (disc U L) (Spin.level U L) (speed L) := by
  induction L using Multiset.induction_on with
  | empty => simpa [disc,Spin.level,speed,Spin.cuts] using (Spin.Rate.one (K:=FieldU))
  | cons j L ih =>
    have e := m j (by simp)
    have a := ih (fun i h => m i (Multiset.mem_cons_of_mem h))
    have z : Spin.Rate (1-X : FieldU⟦X⟧) 1 (-1) :=
      by simpa [sub_eq_add_neg] using Spin.Rate.linear (K:=FieldU) (-1)
    have g := z.diff (U^j) (pin_free _ e)
    simpa only [disc,Spin.cuts,Spin.level,speed,Multiset.map_cons,Multiset.prod_cons,
      Multiset.sum_cons,map_pow,neg_neg,one_mul,div_eq_mul_inv] using g.times a

lemma base_at (L : Block) : constantCoeff (disc U L)⁻¹ = base L := by
  rw [constantCoeff_inv,disc_at,base]

lemma second (m : TwigTree.good L) : coeff 1 (disc U L)⁻¹ = -derivative L := by
  have a := Spin.level_ne (pin_free (K:=ℚ)) m
  have b := congrArg (coeff 1) (PowerSeries.mul_inv_cancel (disc U L) (by rw [disc_at]; exact a))
  rw [coeff_one_mul,disc_at,base_at,(rate_disc m).2,Spin.Rate.one.2,mul_zero] at b
  apply mul_left_cancel₀ a
  change Spin.level U L * _ = Spin.level U L * -(base L * speed L)
  linear_combination b

lemma derivative_tip (m : TwigTree.good L) : Tip (derivative L) 0 0 := by
  have e : ∀ i < 0, L.count i = (0:Block).count i := by omega
  have k := velocity.delta m (show TwigTree.good (0:Block) by simp [TwigTree.good]) e
  have r : 0 ∉ L := fun g => lt_irrefl _ (m 0 g)
  simpa only [velocity,inc,Multiset.count_zero,Multiset.count_eq_zero.mpr r,
    Nat.cast_zero,sub_zero,derivative,Multiset.map_zero,Multiset.sum_zero,mul_zero] using k

lemma disk_add (u : K) (L M : Block) : disc u (L+M) = disc u L * disc u M :=
  Patch.cuts_add _ _ _ _

lemma power_inv (m : TwigTree.good L) (n : TwigTree.good M) :
    (disc U (L+M))⁻¹ = (disc U L)⁻¹ * (disc U M)⁻¹ := by
  have a : constantCoeff (disc U L) ≠ 0 := by rw [disc_at]; exact Spin.level_ne pin_free m
  have b : constantCoeff (disc U M) ≠ 0 := by rw [disc_at]; exact Spin.level_ne pin_free n
  have c : constantCoeff (disc U (L+M)) ≠ 0 := by rw [disk_add,map_mul]; exact mul_ne_zero a b
  apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (PowerSeries.mul_inv_cancel _ c))
  rw [PowerSeries.mul_inv_cancel _ c,disk_add,mul_mul_mul_comm,
    PowerSeries.mul_inv_cancel _ a,PowerSeries.mul_inv_cancel _ b,one_mul]

end Dial


end Atlas
end LeafSplit
end

/- Tiny -/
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


lemma match_first (m : TwigTree.good A₁) (n : TwigTree.good A₂)
    (k : TwigTree.good B₁) (l : TwigTree.good B₂)
    (r : base A₁ + base A₂ = base B₁ + base B₂)
    (g : ∀ i < d, i ∉ A₁ ∧ i ∉ A₂ ∧ i ∉ B₁ ∧ i ∉ B₂) :
    A₁.count d + A₂.count d = B₁.count d + B₂.count d := by
  have a := base_delta (d:=d) m k (fun i q => by simp [(g i q).1,(g i q).2.2.1])
  have b := base_delta (d:=d) n l (fun i q => by simp [(g i q).2.1,(g i q).2.2.2])
  have v : base A₁-base B₁+(base A₂-base B₂) = 0 := by linear_combination r
  have t := a.plus b
  rw [v] at t
  have w := t.unique (Tip.empty d)
  unfold inc at w
  have h : (A₁.count d:ℚ)+A₂.count d = (B₁.count d:ℚ)+B₂.count d := by linear_combination w
  exact_mod_cast h

lemma twin (m : L.card = 2) (n : M.card = 2) (a : L.sum = M.sum)
    (p : d ∈ L) (q : d ∈ M) : L = M := by
  obtain ⟨L,rfl⟩ := Multiset.exists_cons_of_mem p
  obtain ⟨M,rfl⟩ := Multiset.exists_cons_of_mem q
  rw [Multiset.card_cons] at m n
  obtain ⟨i,rfl⟩ := Multiset.card_eq_one.mp (show L.card = 1 by omega)
  obtain ⟨j,rfl⟩ := Multiset.card_eq_one.mp (show M.card = 1 by omega)
  simp only [Multiset.sum_cons,Multiset.sum_singleton] at a
  rw [show i = j by omega]

theorem tiny (m : TwigTree.good A₁) (n : TwigTree.good A₂)
    (k : TwigTree.good B₁) (l : TwigTree.good B₂)
    (r : base A₁ + base A₂ = base B₁ + base B₂)
    (a : A₁.card = 2) (b : A₂.card = 2) (c : B₁.card = 2) (e : B₂.card = 2)
    (i : A₁.sum = A₂.sum) (j : A₁.sum = B₁.sum) (h : A₁.sum = B₂.sum) :
    (A₁ = B₁ ∧ A₂ = B₂) ∨ (A₁ = B₂ ∧ A₂ = B₁) := by
  have v : ∃ d, d ∈ A₁ ∨ d ∈ A₂ ∨ d ∈ B₁ ∨ d ∈ B₂ := by
    obtain ⟨d,p⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < A₁.card by omega)
    exact ⟨d,.inl p⟩
  let d := Nat.find v
  have g : ∀ j < d, j ∉ A₁ ∧ j ∉ A₂ ∧ j ∉ B₁ ∧ j ∉ B₂ := by
    intro j x
    simpa only [not_or] using Nat.find_min v x
  have z := match_first m n k l r g
  have u : d ∈ A₁ ∨ d ∈ A₂ ∨ d ∈ B₁ ∨ d ∈ B₂ := Nat.find_spec v
  have pa : d ∈ A₁ ∨ d ∈ A₂ := by
    simp only [← Multiset.count_pos] at u ⊢
    omega
  have pb : d ∈ B₁ ∨ d ∈ B₂ := by
    simp only [← Multiset.count_pos] at u ⊢
    omega
  rcases pa with p|p <;> rcases pb with q|q
  · have y := twin a c j p q
    rw [y] at r
    exact Or.inl ⟨y,base_unique n l (add_left_cancel r)⟩
  · have y := twin a e h p q
    rw [y,add_comm] at r
    exact Or.inr ⟨y,base_unique n k (add_right_cancel r)⟩
  · have y := twin b c (i.symm.trans j) p q
    rw [y,add_comm] at r
    exact Or.inr ⟨base_unique m l (add_left_cancel r),y⟩
  · have y := twin b e (i.symm.trans h) p q
    rw [y] at r
    exact Or.inl ⟨base_unique m k (add_right_cancel r),y⟩

end Dial


end Atlas
end LeafSplit
end

/- Stairs -/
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


variable {p i j d : ℕ}

lemma strike_tail (s : Site) (h : j = s.w+1) :
    coeff j (strike U s p) = -derivative s.L * ((U^p)⁻¹-1) := by
  rw [strike,h,coeff_X_pow_mul',ite_eq_left (by omega),Nat.add_sub_cancel_left,
    coeff_one_mul,second s.good,map_sub,Patch.dist,constantCoeff_C,map_one,map_sub,
    (Spin.Rate.scalar _).2,Spin.Rate.one.2,mul_zero,mul_zero,sub_zero,zero_mul,add_zero]

lemma shift_spot (h : 0 < i) : Tip ((U^i)⁻¹-1) (-(i:ℤ)) 1 := by
  have a := (Tip.degree (K:=ℚ) i).inv one_ne_zero
  simpa only [U,inv_one,sub_zero] using a.minus (Tip.one.down (by omega))

lemma strike_tip (s : Site) (h : j = s.w+1) (g : 0 < p) :
    Tip (coeff j (strike U s p)) (-(p:ℤ)) 0 := by
  rw [strike_tail s h]
  have a := (Tip.empty 0).minus (derivative_tip s.good)
  rw [zero_sub,zero_sub] at a
  simpa only [neg_zero,zero_mul] using a.twist (shift_spot g)

lemma chase_fact (s t : Site) (p q : ℕ) :
    chase U s t p q = base (s.L+t.L) * ((U^p)⁻¹*((U^q)⁻¹-1)) := by
  rw [chase,base_add,Dial.base,Dial.base]
  ring

lemma chase_inj {s t a b : Site} (p : ℕ) (h : 0 < d)
    (r : chase U s t p d = chase U a b p d) : s.L+t.L = a.L+b.L := by
  rw [chase_fact,chase_fact] at r
  exact base_unique Site.to_good Site.to_good
    (mul_right_cancel₀ (mul_ne_zero (inv_ne_zero (pow_ne_zero p pin_ne)) (inc_nonzero h)) r)

lemma second_step (s t : Site) (p q : ℕ) :
    coeff (s.w+t.w+1) (follow U s t p q) =
    -derivative (s.L+t.L) * ((U^p)⁻¹*((U^q)⁻¹-1)) := by
  rw [follow,coeff_X_pow_mul',ite_eq_left (by omega),Nat.add_sub_cancel_left,
    ← power_inv s.good t.good,Patch.dist,Patch.dist,← map_one (PowerSeries.C : FieldU →+* FieldU⟦X⟧),
    ← map_sub,mul_assoc,← map_mul,coeff_one_mul,second Site.to_good,constantCoeff_C,
    (Spin.Rate.scalar _).2,mul_zero,zero_mul,add_zero]

lemma first_actual (u : K) (x : Plan)
    (a : x.A.w+x.B.w < x.E.w+x.D.w) (b : x.B.w < x.E.w) :
    coeff (x.A.w+x.B.w) (drop u x .path) =
      coeff (x.A.w+x.B.w) (1 : K⟦X⟧) + coeff (x.A.w+x.B.w) (strike u x.A x.p) +
      coeff (x.A.w+x.B.w) (strike u x.E x.s) + chase u x.A x.B x.p x.q := by
  have c := x.C.pos
  rw [path_band _ (by omega) (by omega) (by omega),follow_at _ le_rfl,assign_eq,
    follow_at _ a.le,assign_ne a.ne.symm,add_zero]

end Avenue


end Atlas
end LeafSplit
end

/- Bracket -/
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


def EndsSame (x y : Plan) :=
  (x.A = y.A ∧ x.E = y.E) ∨ (x.A = y.E ∧ x.E = y.A)

lemma EndsSame.left (h : EndsSame x y) : EndsSame x.reverse y := by
  rcases h with h|h
  · exact Or.inr ⟨h.2,h.1⟩
  · exact Or.inl ⟨h.2,h.1⟩

lemma EndsSame.turn (h : EndsSame x y) : EndsSame y x := by
  rcases h with h|h
  · exact Or.inl ⟨h.1.symm,h.2.symm⟩
  · exact Or.inr ⟨h.2.symm,h.1.symm⟩

structure EqualEnds (x y : Plan) : Prop where
  w : Weights x y
  a : x.A.w = x.E.w
  pp : x.p = y.p
  ps : x.p = x.s
  py : x.p = y.s

namespace EqualEnds
variable (h : EqualEnds x y)

lemma turn (h : EqualEnds x y) : EqualEnds y x :=
  ⟨h.w.turn,h.w.a.symm.trans (h.a.trans h.w.e),h.pp.symm,
    h.pp.symm.trans h.py,h.pp.symm.trans h.ps⟩

lemma reflect (h : EqualEnds x y) : EqualEnds x.reverse y.reverse :=
  ⟨h.w.reverse,h.a.symm,h.ps.symm.trans h.py,h.ps.symm,h.ps.symm.trans h.pp⟩

include h

lemma packet (u : EndsSame x y) : rind U x = rind U y := by
  rcases u with ⟨a,e⟩|⟨a,e⟩
  · exact rind_eq _ a e h.pp (h.ps.symm.trans h.py)
  exact (rind_eq (y:=y.reverse) _ a e h.py (h.ps.symm.trans h.pp)).trans (rind_turn _ _)

lemma from_lists (r : (x.A.L = y.A.L ∧ x.E.L = y.E.L) ∨
    (x.A.L = y.E.L ∧ x.E.L = y.A.L)) : EndsSame x y := by
  rcases r with ⟨a,e⟩|⟨a,e⟩
  · exact Or.inl ⟨Site.eq h.w.a a,Site.eq h.w.e e⟩
  exact Or.inr ⟨Site.eq (h.a.trans h.w.e) a,Site.eq (h.a.symm.trans h.w.a) e⟩

variable (t : Contest G H .path .path x y)
include t

lemma bases : base x.A.L + base x.E.L = base y.A.L + base y.E.L := by
  have q := congrArg (coeff x.A.w) (series t (pin_free (K:=ℚ)) pin_ne)
  rw [path_light _ le_rfl h.a.le,path_light _ h.w.a.le (h.a.trans h.w.e).le,
    ← h.w.a,← h.w.e,← h.a,assign_eq,assign_eq,assign_eq,assign_eq,add_assoc,add_assoc] at q
  have z := add_left_cancel q
  rw [lead,lead,lead,lead,← h.ps,← h.pp,← h.py,← add_mul,← add_mul] at z
  exact mul_right_cancel₀ (inc_nonzero x.hp) z

lemma doubles (j : x.A.w = 1) : EndsSame x y := by
  have p := readings t h.a h.w.a (h.a.trans h.w.e)
  have b : x.A.m = 2 := by rw [t.row.fst,j]
  have c : x.E.m = 2 := by rw [t.row.last,← h.a,j]
  have d : y.A.m = 2 := by rw [t.col.fst,← h.w.a,j]
  have e : y.E.m = 2 := by rw [t.col.last,← h.w.e,← h.a,j]
  have r := minimum_sizes t h.a h.w.a (h.a.trans h.w.e)
  have u := minimum_sizes t.reverse h.a.symm (h.a.symm.trans h.w.a) h.w.e
  apply h.from_lists
  by_cases a : x.A.size = y.A.size
  · by_cases v : x.E.size = y.A.size
    · have w := Plot.invariant (pay x.A.w (fun d => (d:ℤ))) t
      rw [row_eq _ rfl h.a.symm,t.total,row_eq _ h.w.a.symm (h.a.trans h.w.e).symm] at w
      exact Dial.tiny x.A.good x.E.good y.A.good y.E.good (h.bases t)
        b c d e (a.trans v.symm) a (show x.A.size = y.E.size by omega)
    have l := (u v).1
    exact Or.inl (packet_sums (b.trans c.symm) (b.trans d.symm) (b.trans e.symm) a l
      (by omega) (fun _ f z => (p _ f z).low))
  obtain ⟨v,w⟩ := r a
  exact Or.inr (packet_sums (b.trans c.symm) (b.trans e.symm) (b.trans d.symm) v w
      (by omega) (fun _ f z => (p _ f z).low.trans (add_comm _ _)))

end EqualEnds

end Avenue


end Atlas
end LeafSplit
end

/- Lighter -/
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


lemma remove_first {j : ℕ} (x : Plan)
    (f : j ≤ x.E.w) (g : j ≤ x.A.w+x.B.w) :
    coeff j (drop U x .path) =
      coeff j (1 : FieldU⟦X⟧) + coeff j (strike U x.A x.p) +
      assign j x.E.w (lead U x.E x.s) + assign j (x.A.w+x.B.w) (chase U x.A x.B x.p x.q) := by
  have a := x.A.pos
  have d := x.D.pos
  have c := x.C.pos
  rw [path_band _ (by omega) (by omega) (by omega),strike_at _ f,follow_at _ g]
  rw [follow,above (show j < x.E.w + x.D.w by omega),add_zero]

lemma compare_next (t : Contest G H .path .path x y) (w : Weights x y)
    (a : x.A = y.A) (p : x.p = y.p) {j : ℕ} (f : j ≤ x.E.w) (g : j ≤ x.A.w+x.B.w) :
    assign j x.E.w (lead U x.E x.s) + assign j (x.A.w+x.B.w) (chase U x.A x.B x.p x.q) =
    assign j y.E.w (lead U y.E y.s) + assign j (y.A.w+y.B.w) (chase U y.A y.B y.p y.q) := by
  have r := congrArg (coeff j) (series (u:=U) t pin_free pin_ne)
  rw [remove_first x f g,remove_first y (by rw [← w.e]; exact f)
    (by rw [← w.a,← w.b]; exact g),a,p] at r
  simp only [add_assoc] at r
  rw [a,p]
  exact add_left_cancel (add_left_cancel r)

lemma near_equal (t : Contest G H .path .path x y) (w : Weights x y)
    (a : x.A = y.A) (p : x.p = y.p) (b : x.E.w < x.A.w+x.B.w) :
    x.E = y.E ∧ x.s = y.s := by
  have e := compare_next t w a p le_rfl b.le
  rw [assign_eq,assign_ne b.ne.symm,← w.a,← w.b,assign_ne b.ne.symm,
    ← w.e,assign_eq,add_zero,add_zero] at e
  have l := lead_injective x.hs y.hs e
  exact ⟨Site.eq w.e l.2,l.1⟩

lemma chain_tip (x : Plan) (p : x.p = x.s) :
    Tip (assign (x.A.w+x.B.w) x.E.w (lead U x.E x.s) + chase U x.A x.B x.p x.q)
      (-((x.p+x.q:ℕ):ℤ)) 1 := by
  by_cases e : x.E.w = x.A.w+x.B.w
  · rw [e,assign_eq]
    have q := x.hq
    exact (Tip.lead x.E x.hs).plus_left (chase_tip _ _ _ x.hq) (by omega)
  rw [assign_ne e,zero_add]
  exact chase_tip _ _ _ x.hq

lemma near_reflect (t : Contest G H .path .path x y) (w : Weights x y)
    (a : x.A = y.A) (p : x.p = y.p) (f : x.p = x.s) (g : y.p = y.s)
    (q : x.q ≠ y.q) : x.E = y.E := by
  rcases lt_or_ge x.E.w (x.A.w+x.B.w) with r|r
  · exact (near_equal t w a p r).1
  have e := compare_next t w a p r le_rfl
  have m := chain_tip x f
  rw [assign_eq,w.a,w.b,assign_eq] at e
  rw [w.a,w.b,e] at m
  have b := m.index (chain_tip y g) one_ne_zero one_ne_zero
  omega

end Avenue


end Atlas
end LeafSplit
end

/- Hills -/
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


lemma lagged (x : Plan) (h : x.A.w = x.E.w) (p : x.p = x.s)
    (a : 1 < x.A.w) (b : 1 < x.B.w) (d : 1 < x.D.w) :
    coeff (x.A.w+1) (drop U x .path) =
     coeff (x.A.w+1) (1 : FieldU⟦X⟧) +
       -(derivative x.A.L + derivative x.E.L) * ((U^x.p)⁻¹-1) := by
  have g := x.C.pos
  rw [path_band _ (by omega) (by omega) (by omega),strike_tail x.A rfl,
    strike_tail x.E (by omega),← p,follow,follow,above (show x.A.w+1 < x.A.w+x.B.w by omega),
    above (show x.A.w+1 < x.E.w+x.D.w by omega),add_zero,add_zero]
  ring

lemma fast (x : Plan) (h : x.A.w = x.E.w) (p : x.p = x.s)
    (a : 1 < x.A.w) (b : x.B.w = 1) (d : 1 < x.D.w) :
    Tip (coeff (x.A.w+x.B.w) (drop U x .path) - coeff (x.A.w+x.B.w) (1 : FieldU⟦X⟧))
      (-((x.p+x.q:ℕ):ℤ)) 1 := by
  rw [first_actual _ x (by omega) (by omega),add_assoc,add_assoc,add_sub_cancel_left,← add_assoc]
  have e := x.hq
  rw [← p]
  exact ((strike_tip x.A (by omega) x.hp).plus (strike_tip x.E (by omega) x.hp)).plus_left
    (chase_tip _ _ _ e) (by omega)

namespace EqualEnds
variable (h : EqualEnds x y) (t : Contest G H .path .path x y)
include h t

lemma slow (b : 1 < x.B.w) (d : 1 < x.D.w) : EndsSame x y := by
  have p := x.A.pos
  by_cases a : x.A.w = 1
  · exact h.doubles t a
  have g := congrArg (coeff (x.A.w+1)) (series (u:=U) t pin_free pin_ne)
  rw [lagged _ h.a h.ps (by omega) b d,h.w.a,
    lagged _ h.turn.a h.turn.ps (by rw [← h.w.a]; omega)
      (by rw [← h.w.b]; exact b) (by rw [← h.w.d]; exact d),h.pp] at g
  exact h.from_lists (velocity.identify x.A.good x.E.good y.A.good y.E.good
    (h.bases t) (neg_injective (mul_right_cancel₀ (inc_nonzero y.hp) (add_left_cancel g))))

lemma forced (b : x.B.w < x.D.w) : x.q = y.q := by
  have pos := x.B.pos
  by_cases f : EndsSame x y
  · have v := pair_first t h.w (by rw [h.a]; omega) (h.packet f)
    rw [h.pp] at v
    exact Nat.add_left_cancel v
  have a : 1 < x.A.w := lt_of_le_of_ne x.A.pos (fun e => f (h.doubles t e.symm))
  have c : x.B.w = 1 := by
    by_contra e
    exact f (h.slow t (by omega) (by omega))
  have v := fast x h.a h.ps a c (by omega)
  rw [series t pin_free pin_ne,h.w.a,h.w.b] at v
  have z := v.index (fast y h.turn.a h.turn.ps (by rw [← h.w.a]; exact a)
    (h.w.b.symm.trans c) (by rw [← h.w.d]; omega)) one_ne_zero one_ne_zero
  have r := h.pp
  omega

end EqualEnds
end Avenue


end Atlas
end LeafSplit
end

/- CenterCut -/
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


open Gleam TrivSqZeroExt DualNumber

def bend (p : ℤ) : Flux := ⟨0,-p,0,p,0,0,p,-p,0⟩

variable (a b c k l : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
  (hk : 0 < k) (hl : 0 < l) (p : ℤ)
include ha hb hc hk hl

set_option maxHeartbeats 3200000 in
lemma bend_four (f : ℕ → ℤ) (e : f 2 = 0) :
    Gleam.grade f 4 .path (a+1) b c k (l+1) (bend p) =
    p * f (a+1) * f (l+1) * (f (b+c+1)*f k - f (c+k+1)*f b) := by
  simp only [Gleam.grade,Gleam.test,Gleam.diagram,Gleam.delta,Form.read,Form.run,seed,Cell.mix,zero_add,add_zero]
  simp (disch := omega) only [jet_open,sub_mul,mul_sub,line_mul,TrivSqZeroExt.snd_sub,
    Polynomial.coeff_sub,line_pick,Nat.reduceAdd,ite_true,show (1:ℕ)≠4 by decide,
    show (2:ℕ)≠4 by decide,show (3:ℕ)≠4 by decide,show (5:ℕ)≠4 by decide,
    show (6:ℕ)≠4 by decide,ite_false,sub_zero,zero_sub,add_zero,zero_add]
  simp only [Gleam.Band.combine,Gleam.face,e,zero_mul,mul_zero,ite_self,bend,Int.cast_id]
  ring

set_option maxHeartbeats 3200000 in
lemma bend_three (f : ℕ → ℤ) (e : f 2 = 0) :
    Gleam.grade f 3 .path (a+1) b c k (l+1) (bend p) =
    p * (f (a+1) * f b * f (c+(k+(l+1))+1) -
      f (a+1) * f (b+c+1) * f (k+(l+1)) +
      f (a+1+b) * f (c+k+1) * f (l+1) -
      f (a+1+b+c+1) * f k * f (l+1)) := by
  simp only [Gleam.grade,Gleam.test,Gleam.diagram,Gleam.delta,Form.read,Form.run,seed,Cell.mix,zero_add,add_zero]
  simp (disch := omega) only [jet_open,sub_mul,mul_sub,line_mul,TrivSqZeroExt.snd_sub,
    Polynomial.coeff_sub,line_pick,Nat.reduceAdd,ite_true,show (1:ℕ)≠3 by decide,
    show (2:ℕ)≠3 by decide,show (4:ℕ)≠3 by decide,show (5:ℕ)≠3 by decide,
    show (6:ℕ)≠3 by decide,ite_false,sub_zero,zero_sub,add_zero,zero_add]
  simp only [Gleam.Band.combine,Gleam.face,e,zero_mul,mul_zero,ite_self,bend,Int.cast_id]
  simp only [add_assoc]
  ring

omit hb hk hl
set_option maxHeartbeats 3400000 in
lemma bend_two :
    Gleam.grade flash 3 .path (a+1) 2 c 1 (a+1+1) (bend p) =
    p * ((a:ℤ)+1) * ((c:ℤ)-a) := by
  simp only [Gleam.grade,Gleam.test,Gleam.diagram,Gleam.delta,Form.read,Form.run,seed,Cell.mix,zero_add,add_zero]
  simp (disch := omega) only [jet_open,sub_mul,mul_sub,line_mul,TrivSqZeroExt.snd_sub,
    Polynomial.coeff_sub,line_pick,Nat.reduceAdd,ite_true,show (1:ℕ)≠3 by decide,
    show (2:ℕ)≠3 by decide,show (4:ℕ)≠3 by decide,show (5:ℕ)≠3 by decide,
    show (6:ℕ)≠3 by decide,ite_false,sub_zero,zero_sub,add_zero,zero_add]
  simp (disch := omega) only [Gleam.Band.combine,face_base,face_high,face_plain]
  simp (disch := omega) only [Gleam.face,ite_true,if_neg,ite_self,flash,bend,Nat.cast_add,Nat.cast_sub,
      Nat.cast_one,Nat.cast_ofNat,Int.cast_id]
  ring_nf
  simp only [ite_self]
  ring
end Avenue


end Atlas
end LeafSplit
end

/- GuardCut -/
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


open Gleam

def slide (i : ℕ) : ℤ := if i = 1 then 0 else (i:ℤ)-2

lemma slide_at {i : ℕ} (h : 2 ≤ i) : slide i = (i:ℤ)-2 := if_neg (by omega)

lemma slide_one : slide 1 = 0 := rfl
lemma slide_two : slide 2 = 0 := by decide

set_option maxHeartbeats 1200000 in
lemma block_cut (a b c k l : ℕ) (ha : 0 < a) (hc : 0 < c) (hk : 0 < k)
    (hl : a < l) (hb : k < b) (s : a+b = l+k)
    (p : ℤ) (hp : p ≠ 0)
    (g : ∀ f : ℕ → ℤ, f 1 = 0 → ∀ d,
      grade f d .path (a+1) b c k (l+1) (bend p) = 0) : False := by
  have b' : 0 < b := by omega
  have l' : 0 < l := by omega
  have u := g slide slide_one 4
  have v := g slide slide_one 3
  rw [bend_four _ _ _ _ _ ha b' hc hk l' _ _ slide_two] at u
  rw [bend_three _ _ _ _ _ ha b' hc hk l' _ _ slide_two] at v
  have L : (l:ℤ)-1 ≠ 0 := by omega
  rcases eq_or_lt_of_le (show 1 ≤ k from hk) with z|z
  · subst k
    simp (disch := omega) only [slide_one,slide_at,Nat.cast_add,Nat.cast_one] at u v
    have r : p * ((a:ℤ)-1) * (l-1) * c * (b-2) = 0 := by linear_combination -u
    by_cases j : a = 1
    · subst a
      have m : p * b * c * (l-1) = 0 := by push_cast at v; linear_combination v
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hp (by omega)) (by omega)) L m
    have t : b = 2 := by
      have w := (mul_eq_zero.mp r).resolve_left (mul_ne_zero
        (mul_ne_zero (mul_ne_zero hp (by omega)) L) (by omega))
      omega
    subst b
    have r : l = a+1 := by omega
    subst l
    have y := g flash (by simp [flash]) 3
    rw [bend_two a c ha hc] at y
    have f := (mul_eq_zero.mp y).resolve_left (mul_ne_zero hp (by omega))
    have e : c = a := by omega
    subst c
    have q : p * ((a:ℤ)+1) = 0 := by push_cast at v; linear_combination v
    exact mul_ne_zero hp (by omega) q
  simp (disch := omega) only [slide_at,Nat.cast_add,Nat.cast_one] at u v
  have r : p * ((a:ℤ)-1) * (l-1) * (c+1) * (b-k) = 0 := by linear_combination -u
  have j : a = 1 := by
    by_contra j
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hp (by omega)) L)
      (by omega)) (by omega) r
  subst a
  have z : p * (l-1) * ((b:ℤ)+2-k) * (c+1) = 0 := by
    push_cast at v
    linear_combination v
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hp L) (by omega)) (by omega) z
end Avenue


end Atlas
end LeafSplit
end

/- TwinRow -/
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


open Plot Gleam

lemma both_strip (f : ℕ → ℤ) (h : x.A.w+x.B.w = x.E.w+x.D.w) :
    sectionRead (pay (x.A.w+x.B.w) f) x = f (strip x) + f (strip x.reverse) := by
  have c := x.C.pos
  rw [sectionRead,bar,bar,strip_bud,strip_last]
  simp only [axis,Plan.total,pay,joint]
  split_ifs <;> omega

lemma same_center (t : Contest G H .path .path x y) (w : Weights x y)
    (h : x.A.w+x.B.w = x.E.w+x.D.w) (z : Reads x y)
    (s : x.p+x.s = y.p+y.s) : x.C.size = y.C.size := by
  have v := z (pay (x.A.w+x.B.w) (fun i => (i:ℤ)))
  rw [both_strip _ h,w.a,w.b,both_strip _ (by rw [← w.a,← w.b,← w.e,← w.d]; exact h)] at v
  have f := t.body
  simp only [Plan.body,strip,Plan.reverse] at f v
  omega

lemma bent_change (t : Contest G H .path .path x y) (w : Weights x y)
    (h : x.A.w+x.B.w = x.E.w+x.D.w) (lt : x.A.w < x.E.w)
    (a : x.A = y.A) (e : x.E = y.E)
    (p : x.p = y.p) (q : x.q = y.r) (r : x.r = y.q) (s : x.s = y.s) :
    change x y = bend ((x.q:ℤ)-y.q) := by
  have d : x.D.w ≠ x.B.w := by omega
  have u := same_center t w h (middle_reads t a e p s) (by omega)
  have g := t.moment_eq (fun j => if j = x.B.w then 1 else 0)
  simp only [Plan.contacts,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,
    Multiset.sum_zero,moment,Knot.all,Multiset.sum_add,Multiset.sum_zero,
    Nat.cast_add,Nat.cast_zero,← w.a,← w.b,← w.c,← w.d,← w.e,ite_true,
    ite_eq_right d,one_mul,zero_mul] at g
  have z := t.body
  simp only [change,Flux.mk.injEq,bend,a,e,p,s,sub_self]
  simp only [Plan.body,Site.size,a,e] at z u g ⊢
  simp only [and_true,true_and]
  split_ifs at g <;> simp only [one_mul,zero_mul] at g <;> omega

lemma unbent (t : Contest G H .path .path x y) (w : Weights x y)
    (j : Joint x y.reverse) (p : x.p = x.s) (lt : x.A.w < x.E.w) :
    x.q = y.q := by
  by_contra v
  have pp : x.p = y.p := p.trans j.s
  have ps : x.s = y.s := p.symm.trans j.p
  have pr : x.q = y.r := j.q
  have pq : x.r = y.q := j.r
  have a := (unequal t w.a w.e lt).2
  have e := near_reflect t w a pp p (pp.symm.trans j.p) v
  have z := rind_eq U a e pp ps
  rcases lt_trichotomy (x.A.w+x.B.w) (x.E.w+x.D.w) with h|h|h
  · have m := pair_first t w h z
    omega
  · have b := bent_change t w h lt a e pp pr pq ps
    refine block_cut _ _ _ _ _ x.A.pos x.C.pos x.D.pos lt (by omega) h
      ((x.q:ℤ)-y.q) (by omega) ?_
    intro f f1 d
    have g := graded t w f1 d
    rw [t.row.fst,t.row.last,t.row.mid.1,t.row.mid.2.1,t.row.mid.2.2,b] at g
    exact g
  have m : x.s+x.r = y.s+y.r := pair_first t.paired_reverse w.reverse h
    (rind_eq _ e a ps pp)
  omega
end Avenue


end Atlas
end LeafSplit
end

/- Compass -/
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


theorem pointing (t : Contest G H .path .path x y) (w : Weights x y)
    (j : Joint x y.reverse) (p : x.p = x.s) (v : x.q ≠ y.q) :
    Weights x y.reverse := by
  have r : x.r = y.q := j.r
  have q : x.q = y.r := j.q
  have d : x.r ≠ y.r := by omega
  have a : x.A.w = x.E.w := by
    rcases lt_trichotomy x.A.w x.E.w with h|h|h
    · exact (v (unbent t w j p h)).elim
    · exact h
    · exact (d (unbent t.paired_reverse w.reverse j.reverse p.symm h)).elim
  have m : EqualEnds x y := ⟨w,a,p.trans j.s,p,j.p⟩
  have b : x.B.w = x.D.w := by
    rcases lt_trichotomy x.B.w x.D.w with h|h|h
    · exact (v (m.forced t h)).elim
    · exact h
    · exact (d (m.reflect.forced t.paired_reverse h)).elim
  exact ⟨a.trans w.e,b.trans w.d,w.c,b.symm.trans w.b,a.symm.trans w.a⟩

theorem orient (t : Contest G H .path .path x y) (w : Weights x y) :
    Joint x y ∨ (Weights x y.reverse ∧ Joint x y.reverse) := by
  rcases route t w.a w.e w.c with e|j
  · exact Or.inl e
  by_cases p : x.p = x.s
  · by_cases v : x.q = y.q
    · have a : x.r = y.q := j.r
      have b : x.q = y.r := j.q
      exact Or.inl ⟨p.trans j.s,v,by omega,p.symm.trans j.p⟩
    exact Or.inr ⟨pointing t w j p v,j⟩
  exact Or.inr ⟨orient_sides t w j p,j⟩

def SetPath := ∀ {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan},
  Contest G H .path .path x y → Weights x y → Joint x y → Nonempty (G ≃g H)

theorem fix_path (m : SetPath) : Fixed .path := by
  intro n G H x y t w
  rcases orient t w with j|⟨w,j⟩
  · exact m t w j
  exact m t.turn.reverse.turn w j
end Avenue


end Atlas
end LeafSplit
end

/- Gauge -/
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

namespace Coin

namespace Gauge


abbrev Base := Tube ℚ
abbrev FieldR := Tube Base
abbrev U := pin Base
abbrev c := dot (pin ℚ)
abbrev b := pin ℚ

lemma valid : OpenAt U c := by
  have p : Tip U 0 0 := by simpa only [U,pow_one] using Tip.raised (K:=Base) (Nat.zero_lt_one)
  refine ⟨pin_free,(Tip.along b).ne pin_ne,Tip_equal (Tip.along b) Tip.one pin_one,
    Tip_equal p (Tip.along b) pin_ne.symm,?_⟩
  have f : Tip c⁻¹ 0 b⁻¹ := by simpa only [neg_zero] using (Tip.along b).inv pin_ne
  exact fun _ h => (f.difference _ h).atOne

def stamp (s : Site) (I : Block) := intens U c s I

variable {L M I J : Block} {s t : Site} {d : ℕ}

lemma stamp_eq (s : Site) (I : Block) :
    stamp s I = Jet.ratio c 1 U s.L * Jet.ratio 1 c⁻¹ U I := by
  have v (u x y : FieldR) (m : Block) :
      road (fun i => (1-x*u^i)/(1-y*u^i)) m = Jet.ratio x y u m := by
    induction m using Multiset.induction_on with
    | empty => simp [road,Jet.ratio,Spin.cuts]
    | cons j l ih =>
      simp only [road,Multiset.map_cons,Multiset.prod_cons] at ih ⊢
      rw [ih,Jet.ratio,Jet.ratio,cuts_cons,cuts_cons,div_mul_div_comm]
  rw [← v,← v]
  simp only [stamp,intens,arm,inv_div,one_mul]
  rfl

lemma invtip : Tip c⁻¹ 0 b⁻¹ :=
  by simpa only [neg_zero] using (Tip.along b).inv pin_ne

lemma arm_tip (m : TwigTree.good L) : Tip (Jet.ratio c 1 U L) 0 1 :=
  (Tip.along b).ratio Tip.one m

lemma edge_tip (m : TwigTree.good I) : Tip (Jet.ratio 1 c⁻¹ U I) 0 1 :=
  Tip.one.ratio invtip m

lemma neutral (s : Site) (h : TwigTree.good I) : Tip (stamp s I) 0 1 := by
  rw [stamp_eq]
  simpa only [one_mul] using (arm_tip s.good).mul (edge_tip h)

lemma first_arm (m : TwigTree.good L) (n : TwigTree.good M) (e : First L M d) :
    Tip (Jet.ratio c 1 U M - Jet.ratio c 1 U L) d
      (((L.count d:Base) - M.count d)*(b-1)) := e.change m n (Tip.along b) Tip.one

lemma first_edge (m : TwigTree.good I) (n : TwigTree.good J) (e : First I J d) :
    Tip (Jet.ratio 1 c⁻¹ U J - Jet.ratio 1 c⁻¹ U I) d
      (((I.count d:Base) - J.count d)*(1-b⁻¹)) := e.change m n Tip.one invtip

lemma separate (a w i j : ℕ)
    (r : ((a:Base)-w)*(b-1) = ((i:Base)-j)*(1-b⁻¹)) : i = j := by
  have e : ((a:Base)-w)*b = (i:Base)-j := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (pin_one (K:=ℚ)))
    rw [mul_right_comm,r,mul_assoc,
      sub_mul 1,one_mul,inv_mul_cancel₀ pin_ne]
  have z : Tip b 0 0 := by simpa only [b,pow_one] using Tip.raised (K:=ℚ) Nat.zero_lt_one
  have f := (Tip.along ((a:ℚ)-w)).mul z
  rw [map_sub,map_natCast,map_natCast,e,mul_zero] at f
  have m := Tip.along ((i:ℚ)-j)
  rw [map_sub,map_natCast,map_natCast] at m
  exact_mod_cast sub_eq_zero.mp (m.unique f)

lemma unique (m : TwigTree.good I) (n : TwigTree.good J)
    (e : stamp s I = stamp t J) : s.L = t.L ∧ I = J := by
  letI : CharZero Base := ⟨by
    intro a w r
    apply Nat.cast_injective (R:=ℚ)
    apply dot_injective
    rw [map_natCast,map_natCast]
    exact r⟩
  rw [stamp_eq,stamp_eq] at e
  have v : (Jet.ratio c 1 U t.L - Jet.ratio c 1 U s.L) * Jet.ratio 1 c⁻¹ U J =
      (Jet.ratio 1 c⁻¹ U I - Jet.ratio 1 c⁻¹ U J) * Jet.ratio c 1 U s.L := by
    linear_combination -e
  by_cases f : I = J
  · subst J
    exact ⟨(ratio_injective s.good t.good (Tip.along b) Tip.one pin_one
      (mul_right_cancel₀ (edge_tip m).atOne e.symm)).symm,rfl⟩
  have ne : s.L ≠ t.L := by
    intro h
    rw [h] at e
    exact f (ratio_injective n m Tip.one invtip (by
      intro z
      exact pin_one (K:=ℚ) (by simpa using congrArg Inv.inv z.symm))
      (mul_left_cancel₀ (arm_tip t.good).atOne e))
  obtain ⟨i,a⟩ := first_of_ne ne
  obtain ⟨j,g⟩ := first_of_ne (Ne.symm f)
  have p := (first_arm s.good t.good a).mul (edge_tip n)
  have q := (first_edge n m g).mul (arm_tip s.good)
  rw [mul_one,v] at p
  rw [mul_one] at q
  have z : 1-b⁻¹ ≠ 0 := sub_ne_zero.mpr (by
    intro z
    exact pin_one (K:=ℚ) (by simpa using congrArg Inv.inv z.symm))
  have y := p.index q (mul_ne_zero a.coef (sub_ne_zero.mpr pin_one)) (mul_ne_zero g.coef z)
  have z : i = j := by omega
  subst j
  exact (g.diff (separate _ _ _ _ (p.unique q))).elim

end Gauge
end Coin


end Atlas
end LeafSplit
end
