import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.JointFreeWindows

/-!
Fourier substitution for the three independently shifted labels of
a free-to-free joint. The center list can depend on the low residues
but must be fixed before varying any of the three endpoint indices.
-/

namespace GN06.JointFree

open GN06.Segments GN06.EdgeFourier GN06.ColumnGraph GN06.ColumnGraph.Concrete
open Finset

noncomputable section
open scoped Classical

variable {S : Segment} {s j M N X : ℕ} {r : ℤ}


def orient (up : Bool) (x : ℕ) : ℤ := if up then x else -(x:ℤ)

theorem orient_abs (up : Bool) (x : ℕ) : (orient up x).natAbs = x := by
  cases up <;> simp [orient]

theorem orient_injective (up : Bool) : Function.Injective (orient up) :=
  Function.LeftInverse.injective (f := orient up) (g := Int.natAbs) (orient_abs up)

/-- The center index comes first. Incoming labels use x-y, outgoing y-x. -/
def step (M : ℕ) (r : ℤ) (up : Bool) (x y : ℕ) : ℤ :=
  r + (M:ℤ) * (orient up x + orient (!up) y)

theorem difference_mem (up : Bool) {x y : ℕ} (hx : x < N) (hy : y < N) :
    orient up x + orient (!up) y ∈ Icc (1-(N:ℤ)) ((N:ℤ)-1) := by
  rw [mem_Icc]
  cases up <;> simp only [orient, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ite_true, ite_false] <;> omega

theorem ClassBand.step (h : ClassBand M N X r) (up : Bool) {x y : ℕ}
    (hx : x < N) (hy : y < N) : inBand X (step M r up x y) :=
  h.band _ (difference_mem up hx hy)

/-- The sign of the difference can be chosen separately for each label. -/
theorem bad_axis (st : Stage S s j) (hd : Distribution S s j)
    (hr : ClassBand (baseModulus S (2^s) j) (SizeBudget.length S s j) (scale (advance j)) r) (up : Bool) (a : ℕ → ℝ)
    (ha : ∀ x < (SizeBudget.length S s j), |a x| ≤ ((advance j):ℝ)^4) :
    ((range (SizeBudget.length S s j)).filter fun y => ((SizeBudget.length S s j):ℝ) <
      |∑ x ∈ range (SizeBudget.length S s j), a x * ((PrimeWeights.F (baseModulus S (2^s) j)) (step (baseModulus S (2^s) j) r up x y) - (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j))) (step (baseModulus S (2^s) j) r up x y))| *
        ((advance j):ℝ)^6).card * (advance j)^244 ≤ (SizeBudget.length S s j) := by
  let I := (range (SizeBudget.length S s j)).image (orient up)
  let H := (range (SizeBudget.length S s j)).image (orient (!up))
  have hj (t) (ht : t ∈ H) (z) (hz : z ∈ I) :
      z+t ∈ Icc (1-((SizeBudget.length S s j):ℤ)) (((SizeBudget.length S s j):ℤ)-1) := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    exact difference_mem up (mem_range.mp hx) (mem_range.mp hy)
  have hA (z) (hz : z ∈ I) : |a z.natAbs| ≤ ((advance j):ℝ)^4 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [orient_abs]
    exact ha x (mem_range.mp hx)
  have he := st.bad_shifts hd hr.unit hj hr.band hA
  have hc : I.card = (SizeBudget.length S s j) := by
    unfold I
    rw [card_image_of_injOn (orient_injective up).injOn, card_range]
  rw [hc] at he
  apply le_trans _ he
  apply Nat.mul_le_mul_right
  rw [← card_image_of_injOn (orient_injective (!up)).injOn]
  apply card_le_card
  intro t ht
  obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
  obtain ⟨hy₀,hy₁⟩ := mem_filter.mp hy
  apply mem_filter.mpr
  refine ⟨mem_image_of_mem _ hy₀,?_⟩
  unfold I
  rw [sum_image (orient_injective up).injOn]
  simp only [orient_abs, progression]
  exact hy₁

abbrev Vector := ℕ → ℝ

def factor (M : ℕ) (r : ℤ) (up : Bool) (F : ℤ → ℝ) (y : ℕ) : Vector :=
  fun x => F (step M r up x y)

def Limited (N k : ℕ) (b : Vector) : Prop :=
  ∀ x < N, 0 ≤ b x ∧ b x ≤ (k:ℝ)^2

theorem ClassBand.actual (h : ClassBand (baseModulus S (2^s) j) (SizeBudget.length S s j) (scale (advance j)) r) (st : Stage S s j)
    (hd : Distribution S s j) (up : Bool) {y : ℕ} (hy : y < (SizeBudget.length S s j)) :
    Limited (SizeBudget.length S s j) (advance j) (factor (baseModulus S (2^s) j) r up (PrimeWeights.F (baseModulus S (2^s) j)) y) := by
  intro x hx
  have he := (st.pair_estimate hd).prime _ (h.step up hx hy)
  exact ⟨he.1,he.2.1⟩

theorem ClassBand.model (h : ClassBand (baseModulus S (2^s) j) (SizeBudget.length S s j) (scale (advance j)) r) (st : Stage S s j)
    (hd : Distribution S s j) (up : Bool) {y : ℕ} (hy : y < (SizeBudget.length S s j)) :
    Limited (SizeBudget.length S s j) (advance j) (factor (baseModulus S (2^s) j) r up (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j))) y) := by
  intro x hx
  have hest := st.pair_estimate hd
  have he := hest.model _ (h.step up hx hy)
  exact ⟨he.1,he.2.1.trans hest.large⟩

/-- W is the fixed set of center indices. -/
def mass (W : Finset ℕ) (a b c : Vector) := ∑ x ∈ W, a x * b x * c x

theorem mass_left (W : Finset ℕ) (a b c : Vector) : mass W a b c = mass W b a c :=
  sum_congr rfl fun _ _ => by ring

theorem mass_right (W : Finset ℕ) (a b c : Vector) : mass W a b c = mass W c a b :=
  sum_congr rfl fun _ _ => by ring

/-- Vary one endpoint while the other two weights stay fixed. The
nonnegative weights need not have full support on the window. -/
theorem change_head (st : Stage S s j) (hd : Distribution S s j)
    (hr : ClassBand (baseModulus S (2^s) j) (SizeBudget.length S s j) (scale (advance j)) r) (up : Bool) {W : Finset ℕ} (hw : W ⊆ range (SizeBudget.length S s j))
    {b c : Vector} (hb : Limited (SizeBudget.length S s j) (advance j) b) (hc : Limited (SizeBudget.length S s j) (advance j) c) :
    ((range (SizeBudget.length S s j)).filter fun y => ((SizeBudget.length S s j):ℝ) <
      (mass W (factor (baseModulus S (2^s) j) r up (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j))) y) b c - mass W (factor (baseModulus S (2^s) j) r up (PrimeWeights.F (baseModulus S (2^s) j)) y) b c) *
        ((advance j):ℝ)^6).card * (advance j)^244 ≤ (SizeBudget.length S s j) := by
  let a := fun x => if x ∈ W then b x * c x else 0
  have ha (x) (hx : x < (SizeBudget.length S s j)) : |a x| ≤ ((advance j):ℝ)^4 := by
    unfold a
    split
    · obtain ⟨hb₁,hb₂⟩ := hb x hx
      obtain ⟨hc₁,hc₂⟩ := hc x hx
      rw [abs_of_nonneg (mul_nonneg hb₁ hc₁)]
      exact (mul_le_mul hb₂ hc₂ hc₁ (sq_nonneg _)).trans_eq (by ring)
    · rw [abs_zero]
      positivity
  apply le_trans _ (bad_axis st hd hr up a ha)
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro y hy
  obtain ⟨hy₀,hy₁⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨hy₀,?_⟩
  have he : ∑ x ∈ range (SizeBudget.length S s j), a x * ((PrimeWeights.F (baseModulus S (2^s) j)) (step (baseModulus S (2^s) j) r up x y) - (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j))) (step (baseModulus S (2^s) j) r up x y)) =
      mass W (factor (baseModulus S (2^s) j) r up (PrimeWeights.F (baseModulus S (2^s) j)) y) b c - mass W (factor (baseModulus S (2^s) j) r up (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j))) y) b c := by
    simp only [a,ite_mul,zero_mul]
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hw,mass,mass,← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    unfold factor
    ring
  rw [he]
  apply lt_of_lt_of_le hy₁
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← abs_sub_comm]
  exact le_abs_self _

abbrev Triple := ℕ × ℕ × ℕ

/-- Each fiber has its own exceptional set. Embedding it back into the
three-dimensional index set can only decrease the number of exceptions. -/
private theorem lift_axis {k : ℕ} (f : ℕ → ℕ → ℕ → ℝ)
    (put : ℕ → ℕ → ℕ → Triple)
    (h : ∀ y < N, ∀ z < N,
      ((range N).filter fun x => (N:ℝ) < f x y z * (k:ℝ)^6).card * k^244 ≤ N) :
    ∃ E : Finset Triple, E.card * k^244 ≤ N^3 ∧ ∀ x y z, x < N → y < N → z < N →
      put x y z ∉ E → f x y z * (k:ℝ)^6 ≤ N := by
  let D := range N ×ˢ range N
  let A := fun yz : ℕ × ℕ => (range N).filter fun x => (N:ℝ) < f x yz.1 yz.2 * (k:ℝ)^6
  let B := fun yz : ℕ × ℕ => (A yz).image fun x => put x yz.1 yz.2
  refine ⟨D.biUnion B,?_,?_⟩
  · calc
      _ ≤ (∑ yz ∈ D, (B yz).card) * k^244 := Nat.mul_le_mul_right _ card_biUnion_le
      _ ≤ ∑ _yz ∈ D, N := by
        rw [sum_mul]
        refine sum_le_sum fun yz hyz => ?_
        obtain ⟨hy,hz⟩ := mem_product.mp hyz
        exact (Nat.mul_le_mul_right _ card_image_le).trans
          (h _ (mem_range.mp hy) _ (mem_range.mp hz))
      _ = N^3 := by
        unfold D
        rw [sum_const,card_product,card_range,nsmul_eq_mul,Nat.cast_id]
        ring
  · intro x y z hx hy hz hn
    by_contra! he
    exact hn (mem_biUnion.mpr ⟨(y,z),mem_product.mpr ⟨mem_range.mpr hy,mem_range.mpr hz⟩,
      mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_range.mpr hx,he⟩,rfl⟩⟩)

def score (M : ℕ) (W : Finset ℕ) (a b c : ℤ) (F : ℤ → ℝ) (x y z : ℕ) : ℝ :=
  mass W (factor M a true F x) (factor M b false F y) (factor M c false F z)

/-- Successive substitution at the incoming, positive outgoing, and
negative outgoing label. The list W stays fixed for all three steps. -/
theorem triple_error (st : Stage S s j) (hd : Distribution S s j)
    {a b c : ℤ} (ha : ClassBand (baseModulus S (2^s) j) (SizeBudget.length S s j) (scale (advance j)) a) (hb : ClassBand (baseModulus S (2^s) j) (SizeBudget.length S s j) (scale (advance j)) b)
    (hc : ClassBand (baseModulus S (2^s) j) (SizeBudget.length S s j) (scale (advance j)) c) {W : Finset ℕ} (hw : W ⊆ range (SizeBudget.length S s j)) :
    ∃ E : Finset Triple, E.card * (advance j)^244 ≤ 3*(SizeBudget.length S s j)^3 ∧ ∀ x y z, x < (SizeBudget.length S s j) → y < (SizeBudget.length S s j) → z < (SizeBudget.length S s j) →
      (x,y,z) ∉ E → (score (baseModulus S (2^s) j) W a b c (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j))) x y z - score (baseModulus S (2^s) j) W a b c (PrimeWeights.F (baseModulus S (2^s) j)) x y z) *
        ((advance j):ℝ)^6 ≤ 3*(SizeBudget.length S s j) := by
  let u := factor (baseModulus S (2^s) j) a true
  let v := factor (baseModulus S (2^s) j) b false
  let w := factor (baseModulus S (2^s) j) c false
  let A := fun x y z => mass W (u (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j))) x) (v (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j))) y) (w (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j))) z) -
    mass W (u (PrimeWeights.F (baseModulus S (2^s) j)) x) (v (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j))) y) (w (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j))) z)
  let B := fun y x z => mass W (v (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j))) y) (u (PrimeWeights.F (baseModulus S (2^s) j)) x) (w (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j))) z) -
    mass W (v (PrimeWeights.F (baseModulus S (2^s) j)) y) (u (PrimeWeights.F (baseModulus S (2^s) j)) x) (w (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j))) z)
  let C := fun z x y => mass W (w (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j))) z) (u (PrimeWeights.F (baseModulus S (2^s) j)) x) (v (PrimeWeights.F (baseModulus S (2^s) j)) y) -
    mass W (w (PrimeWeights.F (baseModulus S (2^s) j)) z) (u (PrimeWeights.F (baseModulus S (2^s) j)) x) (v (PrimeWeights.F (baseModulus S (2^s) j)) y)
  obtain ⟨E₁,h₁,hE₁⟩ := lift_axis (k := (advance j)) (N := (SizeBudget.length S s j)) A (fun x y z => (x,y,z))
    (fun _ hy _ hz => change_head st hd ha true hw
      (hb.model st hd false hy) (hc.model st hd false hz))
  obtain ⟨E₂,h₂,hE₂⟩ := lift_axis (k := (advance j)) (N := (SizeBudget.length S s j)) B (fun y x z => (x,y,z))
    (fun _ hx _ hz => change_head st hd hb false hw
      (ha.actual st hd true hx) (hc.model st hd false hz))
  obtain ⟨E₃,h₃,hE₃⟩ := lift_axis (k := (advance j)) (N := (SizeBudget.length S s j)) C (fun z x y => (x,y,z))
    (fun _ hx _ hy => change_head st hd hc false hw
      (ha.actual st hd true hx) (hb.actual st hd false hy))
  refine ⟨E₁ ∪ E₂ ∪ E₃,?_,?_⟩
  · have hsum := (card_union_le (E₁ ∪ E₂) E₃).trans
      (Nat.add_le_add_right (card_union_le E₁ E₂) _)
    apply (Nat.mul_le_mul_right _ hsum).trans
    rw [Nat.add_mul,Nat.add_mul]
    omega
  · intro x y z hx hy hz hn
    simp only [mem_union,not_or] at hn
    have hsum := add_le_add (add_le_add (hE₁ x y z hx hy hz hn.1.1)
      (hE₂ y x z hy hx hz hn.1.2)) (hE₃ z x y hz hx hy hn.2)
    have he : score (baseModulus S (2^s) j) W a b c (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j))) x y z - score (baseModulus S (2^s) j) W a b c (PrimeWeights.F (baseModulus S (2^s) j)) x y z =
        A x y z + B y x z + C z x y := by
      change mass W (u (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j))) x) (v (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j))) y) (w (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j))) z) - mass W (u (PrimeWeights.F (baseModulus S (2^s) j)) x) (v (PrimeWeights.F (baseModulus S (2^s) j)) y) (w (PrimeWeights.F (baseModulus S (2^s) j)) z) = _
      unfold A B C
      rw [mass_left W (v (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j))) y),mass_left W (v (PrimeWeights.F (baseModulus S (2^s) j)) y),
        ← mass_right W (u (PrimeWeights.F (baseModulus S (2^s) j)) x) (v (PrimeWeights.F (baseModulus S (2^s) j)) y) (w (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j))) z),
        ← mass_right W (u (PrimeWeights.F (baseModulus S (2^s) j)) x) (v (PrimeWeights.F (baseModulus S (2^s) j)) y) (w (PrimeWeights.F (baseModulus S (2^s) j)) z)]
      ring
    rw [he,add_mul,add_mul]
    exact hsum.trans_eq (by ring)

end
end GN06.JointFree
