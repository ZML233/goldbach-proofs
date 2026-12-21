import Conjectures.Oeis.A160324Goal1.Supply

-- SPDX-License-Identifier: Apache-2.0

section
/-! A quantitative criterion excluding a confined set of points. -/

noncomputable section
namespace Polygonal456.Caps
open Polygonal345 Plane Grid Polygonal456.Frame Finset Sieve Ideals
open scoped RealInnerProductSpace Classical

variable {n k m : ℕ} {a C δ X B : ℝ}

def spacing (n k : ℕ) := (12:ℝ)*3^k/(6*n+1)
def distCode (n k : ℕ) (i : V × V) :=
  ((6*(n:ℤ)+1-innerQ i.1 i.2)/(12*3^k)).toNat

lemma distCode_spec {i : V × V} (h : Match n k i.1 i.2) (h' : i.1 ≠ i.2) :
    0 < distCode n k i ∧ 6*(n:ℤ)+1-innerQ i.1 i.2 = 12*3^k*distCode n k i := by
  obtain ⟨j,he⟩ := h.multiple
  have hj : 0 < j := pos_of_mul_pos_right
    (he ▸ (inner_small h.left h.right h').2 : 0 < 12*3^k*j) (by positivity)
  rw [distCode,he,Int.mul_ediv_cancel_left _ (by positivity),Int.toNat_of_nonneg hj.le]
  omega

def Restricted (n k : ℕ) (a C : ℝ) :=
  ∃ (L : Type) (_ : DecidableEq L) (l : V → L) (u : V → E),
    (∀ i ∈ points n, ‖u i‖ = 1) ∧
    (∀ i ∈ off (points n) l, Match n k i.1 i.2 ∧
      ⟪u i.1,u i.2⟫ = (innerQ i.1 i.2:ℝ)/(6*n+1)) ∧ Capacity (points n) u l a C

theorem spread (hs : Squarefree (6*n+1)) (h : Restricted n k a C)
    (ha : 0 < a) (hu : a < 1) (hz : 1 < 2*a^2)
    (hδ : δ = spacing n k) (h₁ : δ*m < 1) (h₂ : 2*(1-a^2) < δ*(m+1))
    (ht : (1-a)/δ < m) (hx : 1 ≤ X) (hX : X = (1-a)/δ)
    (hb : Budget (6*n+1) (6*3^k) m X B) :
    ((points n).card:ℝ)^2*((1-a)/2) ≤ C * ((points n).card + 2*B*((1-a)/δ)) := by
  obtain ⟨L,d,l,u,hn,he,hc⟩ := h
  have hd : 0 < δ := by rw [hδ,spacing];positivity
  have hi (i) (h : i ∈ off (points n) l) :=
    distCode_spec (he i h).1 (mem_off.mp h).2.2.2
  have hm : 6*3^k*m < 6*n+1 := by
    rw [hδ,spacing,div_mul_eq_mul_div,div_lt_one (by positivity)] at h₁
    have : 12*3^k*m < 6*n+1 := by exact_mod_cast h₁
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 6 ≤ 12))) this
  apply packing hc ha hu hz hd hn (distCode n k) _ (joint hs (fun i h => (he i h).1)
    (fun i h => (hi i h).2) (fun i h => (hi i h).1) ha hu hd h₁ h₂ hm ht hx hX hb)
  intro i h
  refine ⟨(hi i h).1,?_⟩
  have hv : 6*(n:ℝ)+1-(innerQ i.1 i.2:ℝ) = 12*3^k*distCode n k i := by
    exact_mod_cast (hi i h).2
  rw [(he _ h).2,hδ,spacing]
  field_simp
  linarith only [hv]

end Polygonal456.Caps
end
end

section
/-! Realize the ternary form as the squared norm on the space used
for moving spherical caps. -/

noncomputable section
namespace Polygonal456.Sky
open Polygonal345 Plane Grid Route Move State Caps Real WithLp
open scoped RealInnerProductSpace

def xyz (x y z : ℝ) : E := toLp 2 (x,toLp 2 ![y,z])
def coord (x b y : ℝ) := xyz x (√3*b) (√6*y)
def vec (v : V) := coord v.x v.b v.y
def dir (n : ℕ) (v : V) := (√(6*(n:ℝ)+1))⁻¹ • vec v

variable {n : ℕ} {v w : V} {a : Move}

lemma xyz_inner (x y z u v w : ℝ) :
    ⟪xyz x y z,xyz u v w⟫ = x*u+y*v+z*w := by
  rw [prod_inner_apply,PiLp.inner_apply,Fin.sum_univ_two]
  change ⟪x,u⟫ + (⟪y,v⟫ + ⟪z,w⟫) = _
  simp only [Real.inner_apply,add_assoc]

lemma xyz_norm (x y z : ℝ) : ‖xyz x y z‖^2 = x^2+y^2+z^2 := by
  rw [← real_inner_self_eq_norm_sq,xyz_inner];ring

lemma xyz_exists (u : E) : ∃ x y z, u = xyz x y z := by
  refine ⟨u.ofLp.1,u.ofLp.2 0,u.ofLp.2 1,?_⟩
  apply (WithLp.equiv 2 _).injective
  exact Prod.ext rfl (PiLp.ext (fun i => by fin_cases i <;> rfl))

lemma coord_exists (u : E) : ∃ x b y, u = coord x b y := by
  obtain ⟨x,y,z,rfl⟩ := xyz_exists u
  exact ⟨x,y/√3,z/√6,by rw [coord,mul_div_cancel₀ _ (by positivity : √(3:ℝ) ≠ 0),
    mul_div_cancel₀ _ (by positivity : √(6:ℝ) ≠ 0)]⟩

lemma coord_inner (x b y u c w : ℝ) :
    ⟪coord x b y,coord u c w⟫ = x*u+3*b*c+6*y*w := by
  rw [coord,coord,xyz_inner]
  linear_combination b*c * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3) +
    y*w * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)

lemma coord_norm (x b y : ℝ) : ‖coord x b y‖^2 = x^2+3*b^2+6*y^2 := by
  rw [← real_inner_self_eq_norm_sq,coord_inner];ring

lemma vec_inner (v w : V) : ⟪vec v,vec w⟫ = (innerQ v w:ℝ) := by
  rw [vec,vec,coord_inner,innerQ];push_cast;ring

lemma vec_norm (v : V) : ‖vec v‖^2 = (Q v.x v.b v.y:ℝ) := by
  rw [vec,coord_norm,Q];push_cast;ring

lemma dir_inner (n : ℕ) (v w : V) : ⟪dir n v,dir n w⟫ = (innerQ v w:ℝ)/(6*n+1) := by
  rw [dir,dir,real_inner_smul_left,real_inner_smul_right,vec_inner,← mul_assoc,← mul_inv,
    ← sq,Real.sq_sqrt (by positivity),div_eq_inv_mul]

lemma dir_norm (h : Point n v) : ‖dir n v‖ = 1 := by
  have ht := dir_inner n v v
  rw [real_inner_self_eq_norm_sq,
    show innerQ v v = 6*n+1 by rw [← h.1];unfold innerQ Q;ring] at ht
  push_cast at ht
  rw [div_self (by positivity)] at ht
  nlinarith [norm_nonneg (dir n v)]

def mirror (u : E) : E := xyz u.ofLp.1 (-u.ofLp.2 0) (u.ofLp.2 1)
def reflect (u : E) : E := xyz u.ofLp.1 (-u.ofLp.2 0) (-u.ofLp.2 1)

lemma mirror_coord (x b y : ℝ) : mirror (coord x b y) = coord x (-b) y := by
  change xyz x (-(√3*b)) (√6*y) = xyz x (√3*(-b)) (√6*y)
  rw [mul_neg]

lemma reflect_coord (x b y : ℝ) : reflect (coord x b y) = coord x (-b) (-y) := by
  change xyz x (-(√3*b)) (-(√6*y)) = xyz x (√3*(-b)) (√6*(-y))
  rw [mul_neg,mul_neg]

lemma mirror_norm (u : E) : ‖mirror u‖ = ‖u‖ := by
  obtain ⟨x,b,y,rfl⟩ := coord_exists u
  rw [mirror_coord]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [coord_norm,coord_norm,neg_sq])

lemma reflect_norm (u : E) : ‖reflect u‖ = ‖u‖ := by
  obtain ⟨x,b,y,rfl⟩ := coord_exists u
  rw [reflect_coord]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [coord_norm,coord_norm,neg_sq,neg_sq])

lemma mirror_inner (v : V) (u : E) : ⟪vec (K v),mirror u⟫ = ⟪vec v,u⟫ := by
  obtain ⟨x,b,y,rfl⟩ := coord_exists u
  rw [mirror_coord,vec,vec,coord_inner,coord_inner,K];push_cast;ring

lemma reflect_inner (v : V) (u : E) : ⟪vec (J v),reflect u⟫ = ⟪vec v,u⟫ := by
  obtain ⟨x,b,y,rfl⟩ := coord_exists u
  rw [reflect_coord,vec,vec,coord_inner,coord_inner,J];push_cast;ring

lemma mirror_mirror (u : E) : mirror (mirror u) = u := by
  obtain ⟨x,b,y,rfl⟩ := coord_exists u
  rw [mirror_coord,mirror_coord,neg_neg]

lemma reflect_reflect (u : E) : reflect (reflect u) = u := by
  obtain ⟨x,b,y,rfl⟩ := coord_exists u
  rw [reflect_coord,reflect_coord,neg_neg,neg_neg]

lemma reflect_mirror (u : E) : reflect (mirror u) = mirror (reflect u) := by
  obtain ⟨x,b,y,rfl⟩ := coord_exists u
  rw [mirror_coord,reflect_coord,reflect_coord,mirror_coord]

lemma mirror_vec (v : V) : mirror (vec v) = vec (K v) := by
  rw [vec,vec,mirror_coord,K];simp only [Int.cast_neg]

end Polygonal456.Sky
end
end

section
/-! Each letter moves an entire cap by an isometry. For the discrete
grid we also use its action on integer centers without the denominator. -/

noncomputable section
namespace Polygonal456.Sky
open Polygonal345 Plane Grid Route Move Caps Real
open scoped RealInnerProductSpace

def swing : Move → ℝ → ℝ → ℝ → E
  | Z,x,b,y => coord x ((b+4*y)/3) ((y-2*b)/3)
  | U,x,b,y => coord (2*y-b) ((x-2*b-2*y)/3) ((x+b+y)/3)
  | W,x,b,y => coord (b-2*y) ((-x-2*b-2*y)/3) ((-x+b+y)/3)

def motion (a : Move) (u : E) := swing a u.ofLp.1 (u.ofLp.2 0/√3) (u.ofLp.2 1/√6)

variable {n : ℕ} {v w : V} {a : Move} {u : E} {d : ℝ}

lemma motion_coord (a : Move) (x b y : ℝ) : motion a (coord x b y) = swing a x b y := by
  change swing a x (√3*b/√3) (√6*y/√6) = _
  rw [mul_div_cancel_left₀ _ (by positivity : √(3:ℝ) ≠ 0),
    mul_div_cancel_left₀ _ (by positivity : √(6:ℝ) ≠ 0)]

lemma motion_norm (a : Move) (u : E) : ‖motion a u‖ = ‖u‖ := by
  obtain ⟨x,b,y,rfl⟩ := coord_exists u
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [motion_coord]
  cases a <;> rw [swing,coord_norm,coord_norm] <;> ring

lemma motion_inner (a : Move) (v : V) (u : E) :
    ⟪vec ((turn a).act v),motion a u⟫ = 3*⟪vec v,u⟫ := by
  obtain ⟨x,b,y,rfl⟩ := coord_exists u
  rw [motion_coord,vec,vec]
  cases a <;> simp only [turn,mat,M.act,V.dot,swing,coord_inner] <;> push_cast <;> ring

lemma scale_inner (w : V) (u : E) :
    ⟪vec (V.scale 3 w),u⟫ = 3*⟪vec w,u⟫ := by
  obtain ⟨x,b,y,rfl⟩ := coord_exists u
  rw [vec,vec,V.scale,coord_inner,coord_inner];push_cast;ring

lemma at_next (he : (turn a).act v = V.scale 3 w) (n : ℕ) (u : E) :
    ⟪dir n w,motion a u⟫ = ⟪dir n v,u⟫ := by
  have h := motion_inner a v u
  rw [he,scale_inner] at h
  rw [dir,dir,real_inner_smul_left,real_inner_smul_left,mul_left_cancel₀ (by norm_num : (3:ℝ) ≠ 0) h]

lemma move_cap (he : (turn a).act v = V.scale 3 w) (hu : u ∈ cap d (dir n v)) :
    motion a u ∈ cap d (dir n w) := by
  change ‖motion a u‖ ≤ 1 ∧ _ ≤ _
  rw [motion_norm,at_next he]
  exact hu

lemma move_center (a : Move) (q : V) : vec ((turn a).act q) = (3:ℝ) • motion a (vec q) := by
  apply ext_inner_left ℝ
  intro u
  obtain ⟨x,b,y,rfl⟩ := coord_exists u
  rw [real_inner_smul_right,vec,vec,motion_coord]
  cases a <;> simp only [turn,mat,M.act,V.dot,swing,coord_inner] <;> push_cast <;> ring

lemma move_length (a : Move) (q : V) : ‖vec ((turn a).act q)‖ = 3*‖vec q‖ := by
  rw [move_center,norm_smul,motion_norm]
  norm_num

lemma move_distance (hv : Point n v) (hw : Point n w) (he : (turn a).act v = V.scale 3 w)
    (q : V) (t : ℝ) :
    ‖(3*t) • dir n w - vec ((turn a).act q)‖ = 3*‖t • dir n v - vec q‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_sub_sq_real,mul_pow,norm_sub_sq_real,move_center,norm_smul,norm_smul,norm_smul,
    dir_norm hv,dir_norm hw,motion_norm,real_inner_smul_left,real_inner_smul_right,
    real_inner_smul_left,at_next he]
  simp only [Real.norm_eq_abs,mul_pow, sq_abs]
  ring

end Polygonal456.Sky
end
end

section
/-! A fan records the possible forward words of a specified length
from a specified set of points in one residue state. -/

noncomputable section
namespace Polygonal456.Sky
open Polygonal345 Plane Grid Route Move State Caps Real Finset
open scoped RealInnerProductSpace Classical

def heads (t : Finset (List Move)) :=
  t.image (List.cons Z) ∪ t.image (List.cons U) ∪ t.image (List.cons W)

def words : ℕ → Finset (List Move)
  | 0 => {[]}
  | k+1 => heads (words k)

lemma words_mem {l : List Move} {k : ℕ} : l ∈ words k ↔ l.length = k := by
  induction k generalizing l with
  | zero => simp [words]
  | succ k ih =>
    cases l with
    | nil => simp [words,heads]
    | cons a l => cases a <;> simp [words,heads,ih]

def fan (n k : ℕ) (s : State) (H : V → Prop) :=
  (words k).filter fun l => ∃ v, residue v s ∧ H v ∧ Walk n v l

def front (n k : ℕ) (s : State) (a : ℝ) (u : E) :=
  fan n k s (fun v => u ∈ cap a (dir n v))

variable {n k j : ℕ} {s : State} {a : ℝ} {u : E} {l : List Move} {H : V → Prop}

lemma fan_mem : l ∈ fan n k s H ↔ l.length = k ∧ ∃ v, residue v s ∧ H v ∧ Walk n v l :=
  mem_filter.trans (and_congr_left' words_mem)

lemma fan_empty (h : ∀ v, Point n v → residue v s → H v → False) :
    fan n k s H = ∅ := by
  apply eq_empty_of_forall_notMem
  intro l hl
  obtain ⟨_,v,hv,hh,hw⟩ := fan_mem.mp hl
  exact h v hw.source hv hh

lemma fan_zero : (fan n 0 s H).card ≤ 1 :=
  (card_filter_le _ _).trans (by simp [words])

lemma sum_three {F : Move → Finset (List Move)}
    (h : ∀ (v w : V) (m : Move) (l : List Move), Point n v → residue v s → H v →
      (turn m).act v = V.scale 3 w → Walk n w l → l.length = k → l ∈ F m) :
    (fan n (k+1) s H).card ≤ (F Z).card+(F U).card+(F W).card := by
  let f (m : Move) := (F m).image (List.cons m)
  have ht : fan n (k+1) s H ⊆ f Z ∪ f U ∪ f W := by
    intro l hl
    obtain ⟨he,v,hs,hv,hw⟩ := fan_mem.mp hl
    cases l with
    | nil => simp at he
    | cons m l =>
      obtain ⟨hp,w,he',hw⟩ := hw
      have hm := mem_image_of_mem (List.cons m)
        (h v w m l hp hs hv he' hw (Nat.succ.inj he))
      simp only [mem_union]
      cases m
      · exact .inl (.inl hm)
      · exact .inl (.inr hm)
      · exact .inr hm
  apply (card_le_card ht).trans
  exact (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) card_image_le)

lemma front_mem : l ∈ front n k s a u ↔
    l.length = k ∧ ∃ v, residue v s ∧ u ∈ cap a (dir n v) ∧ Walk n v l := fan_mem

lemma front_reflect_le (n k : ℕ) (s : State) (a : ℝ) (u : E) :
    (front n k s a u).card ≤ (front n k (swap s) a (reflect u)).card := by
  apply card_le_card_of_injOn (List.map conjugate)
  · intro l hl
    obtain ⟨he,v,hv,⟨hu,hh⟩,hw⟩ := front_mem.mp hl
    apply front_mem.mpr
    refine ⟨by simpa only [List.length_map],J v,stateJ hv,⟨?_,?_⟩,walkJ hw⟩
    · rwa [reflect_norm]
    · rw [reflect_norm,dir,real_inner_smul_left,reflect_inner]
      rwa [dir,real_inner_smul_left] at hh
  · exact (List.map_injective_iff.mpr conjugate_inj).injOn

lemma front_reflect (n k : ℕ) (s : State) (a : ℝ) (u : E) :
    (front n k (swap s) a (reflect u)).card = (front n k s a u).card := by
  apply le_antisymm _ (front_reflect_le ..)
  simpa only [reflect_reflect,swap_swap] using front_reflect_le n k (swap s) a (reflect u)

end Polygonal456.Sky
end
end

section
/-! The number of histories across a cap is at most the sum of
the products of forward and backward fan sizes. Extending one end by
a fixed block gives a uniform multiplier. -/

noncomputable section
namespace Polygonal456.Sky
open Polygonal345 Plane Grid Route Move State Caps Real Finset
open scoped Classical

def states : Finset State := {A,C,B,D}

def flux (n i j : ℕ) (a : ℝ) (u : E) :=
  ∑ s ∈ states,(front n i (swap s) a (mirror u)).card * (front n j s a u).card

def Uniform (n h M : ℕ) (a : ℝ) := ∀ (s : State) (u : E), u ≠ 0 → (front n h s a u).card ≤ M

def route : List Move → State → E → State × E
  | [],s,u => (s,u)
  | m::l,s,u => route l (advance s m) (motion m u)

variable {n i j h M : ℕ} {s : State} {u : E} {a : ℝ} {l r : List Move} {v : V}

lemma state_sum (f : State → ℕ) : ∑ s ∈ states,f s = f A+f C+f B+f D := by
  simp [states,add_assoc]

lemma state_mem (s : State) : s ∈ states := by cases s <;> simp [states]

lemma flux_reflect (n i j : ℕ) (a : ℝ) (u : E) :
    flux n i j a (reflect u) = flux n i j a u := by
  have hh (t : State) (v : E) (k : ℕ) :
      (front n k t a (reflect v)).card = (front n k (swap t) a v).card := by
    simpa only [swap_swap] using front_reflect n k (swap t) a v
  simp only [flux,← reflect_mirror,hh,state_sum,swap]
  omega

lemma flux_mirror (n i j : ℕ) (a : ℝ) (u : E) :
    flux n i j a (mirror u) = flux n j i a u := by
  simp only [flux,mirror_mirror,state_sum,swap]
  ring

lemma route_norm (l : List Move) (s : State) (u : E) : ‖(route l s u).2‖ = ‖u‖ := by
  induction l generalizing s u with
  | nil => rfl
  | cons m l ih => rw [route,ih,motion_norm]

lemma to_end (hv : residue v s) (hu : u ∈ cap a (dir n v)) (hw : Walk n v (l++r)) :
    ∃ w, residue w (route l s u).1 ∧ (route l s u).2 ∈ cap a (dir n w) ∧ Walk n w r := by
  induction l generalizing v s u with
  | nil => exact ⟨v,hv,hu,hw⟩
  | cons m l ih =>
    obtain ⟨_,z,he,hz⟩ := hw
    exact ih (advance_ok hv he) (move_cap he hu) hz

lemma Uniform.extend (hz : Uniform n h M a) (hu : u ≠ 0) :
    (front n (j+h) s a u).card ≤ M*(front n j s a u).card := by
  apply card_le_mul_card_image_of_maps_to (f:=List.take j)
  · intro w hw
    obtain ⟨he,v,hv,hc,hw⟩ := front_mem.mp hw
    exact front_mem.mpr ⟨by simp [he],v,hv,hc,hw.take j⟩
  intro p _
  have hv : (route p s u).2 ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [route_norm]
    exact norm_ne_zero_iff.mpr hu
  apply le_trans _ (hz (route p s u).1 _ hv)
  apply card_le_card_of_injOn (List.drop j)
  · intro w hw
    obtain ⟨hm,he⟩ := mem_filter.mp hw
    obtain ⟨hl,v,hv',hc,hw⟩ := front_mem.mp hm
    rw [← List.take_append_drop j w,he] at hw
    exact front_mem.mpr ⟨by rw [List.length_drop,hl];omega,to_end hv' hc hw⟩
  · intro x hx y hy he
    rw [← List.take_append_drop j x,← List.take_append_drop j y,
      (mem_filter.mp hx).2,(mem_filter.mp hy).2,he]

lemma Uniform.bound (hz : Uniform n h M a) (hu : u ≠ 0) :
    flux n i (j+h) a u ≤ M*flux n i j a u := by
  unfold flux
  rw [mul_sum]
  apply sum_le_sum
  intro t _
  rw [mul_left_comm M]
  exact Nat.mul_le_mul_left _ (hz.extend hu)

end Polygonal456.Sky
end
end

section
/-! Apply a bound for the integrated fan products to the cap packing
estimate. Equal labels force equal letters in the two directions. -/

noncomputable section
namespace Polygonal456.Sky
open Polygonal345 Plane Grid Route Move State Caps Real Finset MeasureTheory Ideals
open scoped RealInnerProductSpace Classical

def Quota (n i j : ℕ) (a C : ℝ) :=
  ∃ g : E → ℝ, Integrable g volume ∧ (∫ x,g x) ≤ volume₁*C ∧
    ∀ u : E, u ≠ 0 → (flux n i j a u:ℝ) ≤ g u

variable {n i j h M : ℕ} {a C : ℝ}

lemma Quota.grow (hq : Quota n i j a C) (hz : Uniform n h M a) :
    Quota n i (j+h) a (C*M) := by
  obtain ⟨g,hg,hg',hb⟩ := hq
  refine ⟨fun x => M*g x,hg.const_mul _,?_,?_⟩
  · rw [integral_const_mul,← mul_assoc,mul_comm _ (M:ℝ)]
    exact mul_le_mul_of_nonneg_left hg' (by positivity)
  · intro u hu
    exact le_trans (by exact_mod_cast hz.bound (i:=i) (j:=j) hu)
      (mul_le_mul_of_nonneg_left (hb u hu) (by positivity))

lemma Quota.extend (hq : Quota n i j a C) (hz : Uniform n h M a) (k : ℕ) :
    Quota n i (j+h*k) a (C*M^k) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,pow_succ,← mul_assoc];exact ih.grow hz

abbrev Label := State × List Move × List Move

def choices (n i j : ℕ) (a : ℝ) (u : E) : Finset Label :=
  states.biUnion fun s => ((front n i (swap s) a (mirror u)) ×ˢ
    (front n j s a u)).image (fun t => (s,t))

lemma choices_le (n i j : ℕ) (a : ℝ) (u : E) : (choices n i j a u).card ≤ flux n i j a u := by
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro s _
  exact card_image_le.trans (card_product ..).le

def Witness (n i j : ℕ) (v w : V) (l : Label) :=
  residue w l.1 ∧ l.2.1.length = i ∧ l.2.2.length = j ∧
    Line n v l.2.1.reverse w ∧ Walk n w l.2.2

lemma witnessed (n i j : ℕ) (v) (hv : Point n v) : ∃ w l, Witness n i j v w l := by
  obtain ⟨p,hp,h⟩ := Walk.exists hv i
  obtain ⟨w,hw⟩ := line_of h
  obtain ⟨s,hs⟩ := initial hw.finish
  obtain ⟨r,hr,ht⟩ := Walk.exists hw.finish j
  refine ⟨w,(s,p.reverse,r),hs,by simpa,hr,?_,ht⟩
  simpa only [List.reverse_reverse]

lemma Witness.same {v w x y : V} {l : Label} (h : Witness n i j v w l)
    (g : Witness n i j x y l) : Match n (i+j) v x ∧ innerQ v x = innerQ w y := by
  obtain ⟨he,hi⟩ := h.2.2.2.1.agree g.2.2.2.1 ⟨_,h.1,g.1⟩
  exact ⟨⟨he,l.2.1.reverse++l.2.2,by rw [List.length_append,List.length_reverse,h.2.1,h.2.2.1],
    h.2.2.2.1.chain h.2.2.2.2,g.2.2.2.1.chain g.2.2.2.2⟩,hi⟩

lemma Witness.choice {v w : V} {u : E} {l : Label} (h : Witness n i j v w l)
    (hu : u ∈ cap a (dir n w)) : l ∈ choices n i j a u := by
  refine mem_biUnion.mpr ⟨l.1,state_mem _,mem_image.mpr ⟨l.2,mem_product.mpr ⟨?_,?_⟩,rfl⟩⟩
  · have hb := h.2.2.2.1.back
    rw [List.reverse_reverse] at hb
    refine front_mem.mpr ⟨h.2.1,K w,stateK h.1,⟨?_,?_⟩,hb⟩
    · rw [mirror_norm];exact hu.1
    · rw [mirror_norm,dir,real_inner_smul_left,mirror_inner]
      have := hu.2
      rwa [dir,real_inner_smul_left] at this
  · exact front_mem.mpr ⟨h.2.2.1,w,h.1,hu,h.2.2.2.2⟩

lemma Quota.restricted (hq : Quota n i j a C) (hc : 0 < C) : Restricted n (i+j) a C := by
  let : Nonempty V := ⟨⟨0,0,0⟩⟩
  let : Nonempty State := ⟨A⟩
  choose! w l h using witnessed n i j
  obtain ⟨g,hg,hg',hb⟩ := hq
  refine ⟨Label,inferInstance,l,fun v => dir n (w v),?_,?_,⟨hc,g,hg,hg',?_⟩⟩
  · exact fun v hv => dir_norm (h v (points_mem.mp hv)).2.2.2.1.finish
  · intro t ht
    obtain ⟨hv,hx,hl,_⟩ := mem_off.mp ht
    have hx' := h _ (points_mem.mp hx)
    rw [← hl] at hx'
    obtain ⟨hm,hi⟩ := (h _ (points_mem.mp hv)).same hx'
    exact ⟨hm,by rw [dir_inner,hi]⟩
  · intro u hu
    apply le_trans _ (hb u hu)
    apply Nat.cast_le.mpr
    apply le_trans _ (choices_le ..)
    apply card_le_card
    intro t ht
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
    obtain ⟨hv,hh⟩ := mem_filter.mp hv
    exact (h v (points_mem.mp hv)).choice hh

end Polygonal456.Sky
end
end

section
/-! Enlarge the four allowed sectors at an integer center. A normal to
a wall has dual length at most 1.155 or 2 according to its slope. -/

noncomputable section
namespace Polygonal456.Sky
open Polygonal345 Plane Grid Route Move State Caps Real Finset
open scoped RealInnerProductSpace Classical

def Fog (q : V) (f g : ℤ) : State → Prop
  | A => -f ≤ q.x+q.b ∨ -f ≤ q.x-q.b
  | C => (-g ≤ q.x+3*q.b ∧ -g ≤ q.x-3*q.b) ∨ (q.x+q.b ≤ f ∧ q.x-q.b ≤ f)
  | B => (-g ≤ q.x+3*q.b ∧ -f ≤ q.x+q.b) ∨ (-g ≤ q.x-3*q.b ∧ q.x-q.b ≤ f)
  | D => (-g ≤ q.x-3*q.b ∧ -f ≤ q.x-q.b) ∨ (-g ≤ q.x+3*q.b ∧ q.x+q.b ≤ f)

def Near (n : ℕ) (q : V) (f g : ℤ) (v : V) :=
  ∃ t : ℝ, 0 ≤ t ∧ 1155*‖t • dir n v - vec q‖ ≤ 1000*f ∧ 2*‖t • dir n v - vec q‖ ≤ g

variable {n k : ℕ} {s : State} {v w q : V} {f g : ℤ} {a : Move}

lemma Near.move (h : Near n q f g v) (hv : Point n v) (hw : Point n w)
    (he : (turn a).act v = V.scale 3 w) :
    Near n ((turn a).act q) (3*f) (3*g) w := by
  obtain ⟨t,ht,hf,hg⟩ := h
  refine ⟨3*t,by positivity,?_⟩
  rw [move_distance hv hw he]
  push_cast
  constructor <;> linarith only [hf,hg]

lemma dist_est (q v : V) (c : ℝ) :
    (c*v.x-q.x)^2+3*(c*v.b-q.b)^2 ≤ ‖c • vec v-vec q‖^2 := by
  rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    real_inner_smul_left,vec_inner,vec_norm,vec_norm,innerQ,Q,Q]
  push_cast
  linarith only [sq_nonneg (c*v.y-q.y)]

lemma wall_est {x b t f g : ℝ} (ht : 0 ≤ t) (h : x^2+3*b^2 ≤ t^2)
    (hf : 1155*t ≤ 1000*f) (hg : 2*t ≤ g) :
    |x+b| ≤ f ∧ |x-b| ≤ f ∧ |x+3*b| ≤ g ∧ |x-3*b| ≤ g := by
  have hp : 0 ≤ f := by linarith
  have hq : 0 ≤ g := by linarith
  have h₁ : 4*t^2 ≤ 3*f^2 := by nlinarith [sq_le_sq₀ (by positivity) (by positivity) |>.mpr hf]
  have h₂ : 4*t^2 ≤ g^2 := by nlinarith
  rw [← sq_le_sq₀ (abs_nonneg _) hp,← sq_le_sq₀ (abs_nonneg _) hp,← sq_le_sq₀ (abs_nonneg _) hq,
    ← sq_le_sq₀ (abs_nonneg _) hq,sq_abs,sq_abs,sq_abs,sq_abs]
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [h,h₁,sq_nonneg (x-3*b)]
  · linarith only [h,h₁,sq_nonneg (x+3*b)]
  · linarith only [h,h₂,sq_nonneg (x-b)]
  · linarith only [h,h₂,sq_nonneg (x+b)]

lemma Near.fog (h : Near n q f g v) (hs : sector v s) : Fog q f g s := by
  obtain ⟨t,ht,hf,hg⟩ := h
  rw [dir,smul_smul] at hf hg
  let c := t * (√(6*(n:ℝ)+1))⁻¹
  have hc : 0 ≤ c := by unfold c;positivity
  obtain ⟨h₁,h₂,h₃,h₄⟩ := wall_est (norm_nonneg _) (dist_est q v c) hf hg
  rw [abs_le] at h₁ h₂ h₃ h₄
  have hA : 0 < v.x+v.b → -f ≤ q.x+q.b := by
    intro hx
    have hx' : 0 < (v.x:ℝ)+v.b := by exact_mod_cast hx
    exact_mod_cast (show -(f:ℝ) ≤ q.x+(q.b:ℝ) by linarith only [h₁,mul_nonneg hc hx'.le])
  have hB : 0 < v.x-v.b → -f ≤ q.x-q.b := by
    intro hx
    have hx' : 0 < (v.x:ℝ)-v.b := by exact_mod_cast hx
    exact_mod_cast (show -(f:ℝ) ≤ (q.x:ℝ)-q.b by linarith only [h₂,mul_nonneg hc hx'.le])
  have hC : v.x+v.b < 0 → q.x+q.b ≤ f := by
    intro hx
    have hx' : (v.x:ℝ)+v.b < 0 := by exact_mod_cast hx
    exact_mod_cast (show (q.x:ℝ)+q.b ≤ f by linarith only [h₁,mul_nonpos_of_nonneg_of_nonpos hc hx'.le])
  have hD : v.x-v.b < 0 → q.x-q.b ≤ f := by
    intro hx
    have hx' : (v.x:ℝ)-v.b < 0 := by exact_mod_cast hx
    exact_mod_cast (show (q.x:ℝ)-q.b ≤ f by linarith only [h₂,mul_nonpos_of_nonneg_of_nonpos hc hx'.le])
  have hE : 0 < v.x+3*v.b → -g ≤ q.x+3*q.b := by
    intro hx
    have hx' : 0 < (v.x:ℝ)+3*v.b := by exact_mod_cast hx
    exact_mod_cast (show -(g:ℝ) ≤ (q.x:ℝ)+3*q.b by linarith only [h₃,mul_nonneg hc hx'.le])
  have hF : 0 < v.x-3*v.b → -g ≤ q.x-3*q.b := by
    intro hx
    have hx' : 0 < (v.x:ℝ)-3*v.b := by exact_mod_cast hx
    exact_mod_cast (show -(g:ℝ) ≤ (q.x:ℝ)-3*q.b by linarith only [h₄,mul_nonneg hc hx'.le])
  cases s
  · exact Or.imp hA hB hs
  · exact Or.imp (And.imp hE hF) (And.imp hC hD) hs
  · exact Or.imp (And.imp hE hA) (And.imp hF hD) hs
  · exact Or.imp (And.imp hF hB) (And.imp hE hC) hs

end Polygonal456.Sky
end
end

section
/-! The upper count at a grid point is computed with integer actions
on centers, so there is no loss from repeated rounding. -/

noncomputable section
namespace Polygonal456.Sky
open Polygonal345 Plane Grid Route Move State Caps Real Finset
open scoped RealInnerProductSpace Classical

def branches : ℕ → State → V → ℤ → ℤ → ℕ
  | 0,s,q,f,g => if Fog q f g s then 1 else 0
  | k+1,s,q,f,g =>
    let z (m : Move) := branches k (advance s m) ((turn m).act q) (3*f) (3*g)
    if Fog q f g s then z Z + z U + z W else 0

def pairs (i j : ℕ) (q : V) (f g : ℤ) :=
  ∑ s ∈ states,branches i (swap s) (K q) f g * branches j s q f g

variable {n i j k : ℕ} {s : State} {v q : V} {f g : ℤ} {a : ℝ} {u : E}

lemma branches_le (k : ℕ) (s : State) (q : V) (f g : ℤ) : branches k s q f g ≤ 3^k := by
  induction k generalizing s q f g with
  | zero => rw [branches];split <;> decide
  | succ k ih =>
    rw [branches]
    dsimp only
    split
    · rw [pow_succ,show 3^k * 3 = 3^k+3^k+3^k by ring]
      exact Nat.add_le_add (Nat.add_le_add (ih ..) (ih ..)) (ih ..)
    · exact Nat.zero_le _

lemma fan_bound (hn : ¬Has n) (k : ℕ) :
    (fan n k s (Near n q f g)).card ≤ branches k s q f g := by
  induction k generalizing s q f g with
  | zero =>
    rw [branches]
    split
    · exact fan_zero
    · rename_i h
      rw [fan_empty (fun _ hv hs hh => h (hh.fog (confined hn hv hs))),card_empty]
  | succ k ih =>
    rw [branches]
    dsimp only
    split
    · let F (m : Move) := fan n k (advance s m) (Near n ((turn m).act q) (3*f) (3*g))
      apply le_trans (sum_three (F:=F) ?_) (Nat.add_le_add (Nat.add_le_add ih ih) ih)
      intro v w m l hv hs hh he hw hl
      exact fan_mem.mpr ⟨hl,w,advance_ok hs he,hh.move hv hw.source he,hw⟩
    · rename_i h
      rw [fan_empty (fun _ hv hs hh => h (hh.fog (confined hn hv hs))),card_empty]

def Covers (n : ℕ) (u : E) (a : ℝ) (q : V) (f g : ℤ) :=
  ∀ v, Point n v → u ∈ cap a (dir n v) → Near n q f g v

lemma Covers.front_le (h : Covers n u a q f g) (hn : ¬Has n) (k : ℕ) (s : State) :
    (front n k s a u).card ≤ branches k s q f g := by
  apply le_trans _ (fan_bound hn _)
  apply card_le_card
  intro l hl
  obtain ⟨he,v,hv,hu,hw⟩ := front_mem.mp hl
  exact fan_mem.mpr ⟨he,v,hv,h v hw.source hu,hw⟩

lemma flux_le (hn : ¬Has n) (h : Covers n u a q f g)
    (hk : Covers n (mirror u) a (K q) f g) (i j : ℕ) :
    flux n i j a u ≤ pairs i j q f g :=
  sum_le_sum fun _ _ => Nat.mul_le_mul (hk.front_le hn _ _) (h.front_le hn _ _)

end Polygonal456.Sky
end
end

section
/-! Compute ordinary volume for the solid angle covered by a cell,
truncated by a coordinate plane. -/

noncomputable section
namespace Polygonal456.Sky
open Caps MeasureTheory Measure Set Real

abbrev Triple := ℝ × ℝ × ℝ

def pyramid (h a b c d : ℝ) : Set Triple :=
  {p | p.1 ∈ Icc 0 h ∧ p.2.1 ∈ Icc (a*p.1) (b*p.1) ∧ p.2.2 ∈ Icc (c*p.1) (d*p.1)}

lemma pyramid_meas (h a b c d : ℝ) : MeasurableSet (pyramid h a b c d) := by
  change MeasurableSet ((Prod.fst ⁻¹' Icc 0 h) ∩
    (({p : Triple | a*p.1 ≤ p.2.1} ∩ {p | p.2.1 ≤ b*p.1}) ∩
    ({p | c*p.1 ≤ p.2.2} ∩ {p | p.2.2 ≤ d*p.1})))
  exact (measurableSet_Icc.preimage measurable_fst).inter
    (((isClosed_le (by fun_prop) (by fun_prop)).measurableSet.inter
      (isClosed_le (by fun_prop) (by fun_prop)).measurableSet).inter
    ((isClosed_le (by fun_prop) (by fun_prop)).measurableSet.inter
      (isClosed_le (by fun_prop) (by fun_prop)).measurableSet))

variable {h a b c d : ℝ}

theorem pyramid_volume (hh : 0 ≤ h) (hb : a ≤ b) (hd : c ≤ d) :
    volume (pyramid h a b c d) = ENNReal.ofReal ((b-a)*(d-c)*h^3/3) := by
  let f (x : ℝ) := (b-a)*(d-c)*x^2
  have he (x : ℝ) : volume (Prod.mk x ⁻¹' pyramid h a b c d) =
      (Icc 0 h).indicator (fun x => ENNReal.ofReal (f x)) x := by
    by_cases hx : x ∈ Icc 0 h
    · have hs : Prod.mk x ⁻¹' pyramid h a b c d = Icc (a*x) (b*x) ×ˢ Icc (c*x) (d*x) := by
        ext z; exact and_iff_right hx
      rw [indicator_of_mem hx,hs]
      change (volume.prod volume) _ = _
      rw [prod_prod,Real.volume_Icc,Real.volume_Icc,
        ← ENNReal.ofReal_mul (sub_nonneg.mpr (mul_le_mul_of_nonneg_right hb hx.1))]
      congr 1;unfold f;ring
    · have hs : Prod.mk x ⁻¹' pyramid h a b c d = ∅ := by
        exact Set.eq_empty_of_forall_notMem (fun _ h => hx h.1)
      rw [indicator_of_notMem hx,hs,measure_empty]
  change (volume.prod volume) _ = _
  rw [Measure.prod_apply (pyramid_meas ..)]
  simp_rw [he]
  have hi : IntegrableOn f (Icc 0 h) volume := (by unfold f;fun_prop : Continuous f).integrableOn_Icc
  have hf : 0 ≤ᵐ[volume.restrict (Icc 0 h)] f := Filter.Eventually.of_forall
    (fun x => mul_nonneg (mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hd)) (sq_nonneg x))
  rw [lintegral_indicator measurableSet_Icc,← ofReal_integral_eq_lintegral_ofReal hi hf,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hh]
  unfold f
  rw [intervalIntegral.integral_const_mul,integral_pow]
  norm_num
  ring_nf

def rect (u : E) : Triple := (u.ofLp.1,u.ofLp.2 0,u.ofLp.2 1)
def cycle (t : Triple) : Triple := (t.2.1,t.2.2,t.1)
def polarity (b : Bool) (x : ℝ) : ℝ := if b then -x else x
def signs (i j k : Bool) (t : Triple) : Triple :=
  (polarity i t.1,polarity j t.2.1,polarity k t.2.2)

lemma rect_mp : MeasurePreserving rect := by
  exact ((MeasurePreserving.id (volume : Measure ℝ)).prod
    ((volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2)))).comp
      (WithLp.volume_preserving_ofLp ℝ P)

lemma cycle_mp : MeasurePreserving cycle := by
  exact (volume_preserving_prodAssoc (α₁:=ℝ) (β₁:=ℝ) (γ₁:=ℝ)).comp measurePreserving_swap

lemma polarity_mp (b : Bool) : MeasurePreserving (polarity b) := by
  cases b
  · exact MeasurePreserving.id _
  · exact measurePreserving_neg _

lemma signs_mp (i j k : Bool) : MeasurePreserving (signs i j k) :=
  (polarity_mp i).prod ((polarity_mp j).prod (polarity_mp k))

end Polygonal456.Sky
end
end

section
/-! Three charts in each octant. Mesh coordinates are scaled by
12, 7 and 5 in the original ternary form. -/

noncomputable section
namespace Polygonal456.Sky
open Polygonal345 Plane Caps Real MeasureTheory

inductive Face where
 | X | B | Y
 deriving DecidableEq

def Face.roll : Face → Triple → Triple
 | X => id
 | B => cycle
 | Y => cycle ∘ cycle

def dim : Triple := (12,√3*7,√6*5)

abbrev Oct := Bool × Bool × Bool

def chart (f : Face) (s : Oct) (u : E) := f.roll (signs s.1 s.2.1 s.2.2 (rect u))

def sg (s : Bool) (x : ℤ) := if s then -x else x
def tint (s : Oct) (q : V) : V := ⟨sg s.1 q.x,sg s.2.1 q.b,sg s.2.2 q.y⟩

def Face.atGrid : Face → ℕ → ℕ → ℕ → V
  | X,r,i,j => ⟨12*r,7*i,5*j⟩
  | B,r,i,j => ⟨12*j,7*r,5*i⟩
  | Y,r,i,j => ⟨12*i,7*j,5*r⟩

def Face.sqLen : Face → ℕ → ℕ → ℕ → ℕ
  | X,r,i,j => 144*r^2+147*i^2+150*j^2
  | B,r,i,j => 147*r^2+150*i^2+144*j^2
  | Y,r,i,j => 150*r^2+144*i^2+147*j^2

lemma chart_mp (f : Face) (s : Oct) : MeasurePreserving (chart f s) := by
  have h := (signs_mp s.1 s.2.1 s.2.2).comp rect_mp
  cases f
  · exact h
  · exact cycle_mp.comp h
  · exact cycle_mp.comp (cycle_mp.comp h)

lemma factors (f : Face) :
    0 < (f.roll dim).1 ∧ 0 < (f.roll dim).2.1 ∧ 0 < (f.roll dim).2.2 ∧
      (f.roll dim).1*(f.roll dim).2.1*(f.roll dim).2.2 = 420*√18 := by
  have he : √(18:ℝ) = √3*√6 := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)];norm_num
  cases f <;> simp only [Face.roll,dim,id_eq,Function.comp_apply,cycle,he] <;>
    refine ⟨by positivity,by positivity,by positivity,?_⟩ <;> ring

lemma tint_cast (s : Bool) (a : ℝ) (x : ℤ) : polarity s (a*(sg s x:ℝ)) = a*x := by
  cases s <;> simp [sg,polarity]

lemma chart_tint (f : Face) (s : Oct) (q : V) :
    chart f s (vec (tint s q)) = f.roll (q.x,√3*q.b,√6*q.y) := by
  have h : polarity s.1 (sg s.1 q.x:ℝ) = q.x := by simpa using tint_cast s.1 1 q.x
  unfold chart
  change f.roll (polarity s.1 (sg s.1 q.x:ℝ),polarity s.2.1 (√3*(sg s.2.1 q.b:ℝ)),
    polarity s.2.2 (√6*(sg s.2.2 q.y:ℝ))) = _
  rw [h,tint_cast,tint_cast]

lemma chart_grid (f : Face) (s : Oct) (r i j : ℕ) :
    chart f s (vec (tint s (f.atGrid r i j))) =
      ((f.roll dim).1*r,(f.roll dim).2.1*i,(f.roll dim).2.2*j) := by
  rw [chart_tint]
  cases f <;> simp [Face.atGrid,Face.roll,cycle,dim,mul_assoc]

lemma grid_norm (f : Face) (s : Oct) (r i j : ℕ) :
    ‖vec (tint s (f.atGrid r i j))‖^2 = f.sqLen r i j := by
  rw [vec_norm]
  have h (s : Bool) (z : ℤ) : (sg s z)^2 = z^2 := by cases s <;> simp [sg]
  cases f <;> simp only [tint,Face.atGrid,Q,h,Face.sqLen] <;> push_cast <;> ring

lemma chart_smul (f : Face) (s : Oct) (u : E) (t : ℝ) :
    chart f s (t • u) = (t*(chart f s u).1,t*(chart f s u).2.1,t*(chart f s u).2.2) := by
  have h (s : Bool) (x : ℝ) : polarity s (t*x) = t*polarity s x := by cases s <;> simp [polarity]
  have h' : rect (t • u) = (t*(rect u).1,t*(rect u).2.1,t*(rect u).2.2) := rfl
  cases f <;> simp [chart,h',Face.roll,signs,cycle,h]

lemma chart_dist (f : Face) (s : Oct) (u v : E) :
    ‖u-v‖^2 = ((chart f s u).1-(chart f s v).1)^2+
      ((chart f s u).2.1-(chart f s v).2.1)^2+((chart f s u).2.2-(chart f s v).2.2)^2 := by
  have h (s : Bool) (x y : ℝ) : (polarity s x-polarity s y)^2 = (x-y)^2 := by
    cases s <;> simp [polarity];ring
  obtain ⟨x,b,y,rfl⟩ := xyz_exists u
  obtain ⟨z,c,w,rfl⟩ := xyz_exists v
  rw [norm_sub_sq_real,xyz_norm,xyz_norm,xyz_inner]
  have hr (x y z : ℝ) : rect (xyz x y z) = (x,y,z) := rfl
  cases f <;> simp only [chart,hr,Face.roll,signs,id_eq,Function.comp_apply,cycle,h] <;> ring

lemma chart_norm (f : Face) (s : Oct) (u : E) :
    ‖u‖^2 = (chart f s u).1^2+(chart f s u).2.1^2+(chart f s u).2.2^2 := by
  have h := chart_smul f s u 0
  have h' := chart_dist f s u ((0:ℝ) • u)
  rw [h] at h'
  simp only [zero_smul,sub_zero,zero_mul] at h'
  exact h'

lemma grid_sqLen (f : Face) (r i j : ℕ) :
    (f.sqLen r i j:ℝ) =
      ((f.roll dim).1*r)^2+((f.roll dim).2.1*i)^2+((f.roll dim).2.2*j)^2 := by
  rw [← grid_norm f (false,false,false),chart_norm f (false,false,false),chart_grid]

end Polygonal456.Sky
end
end

section
/-! Normalize each nonzero direction by its largest scaled coordinate
and locate a mesh square containing the resulting point. -/

noncomputable section
namespace Polygonal456.Sky
open Polygonal345 Plane Caps Real Set

structure Tile where
  f : Face
  i : ℕ
  j : ℕ
  deriving DecidableEq

namespace Tile

def q (d : Tile) (m : ℕ) (s : Oct) := tint s (d.f.atGrid (2*m) (2*d.i+1) (2*d.j+1))
def low (d : Tile) (m : ℕ) := d.f.sqLen (2*m) (2*d.i) (2*d.j)
def high (d : Tile) (m : ℕ) := d.f.sqLen (2*m) (2*d.i+2) (2*d.j+2)

def A (d : Tile) (m : ℕ) : ℝ := (d.f.roll dim).1*(2*(m:ℝ))
def B (d : Tile) : ℝ := (d.f.roll dim).2.1
def C (d : Tile) : ℝ := (d.f.roll dim).2.2

def In (d : Tile) (m : ℕ) (s : Oct) (z : E) :=
  (chart d.f s z).1 = d.A m ∧
  (chart d.f s z).2.1 ∈ Icc (d.B*(2*d.i)) (d.B*(2*d.i+2)) ∧
  (chart d.f s z).2.2 ∈ Icc (d.C*(2*d.j)) (d.C*(2*d.j+2))

def Hits (d : Tile) (m : ℕ) (s : Oct) (u : E) :=
  ∃ (t : ℝ) (z : E), 0 < t ∧ u = t • z ∧ d.In m s z

variable {d : Tile} {m : ℕ} {s : Oct} {u z : E}

lemma a_pos (d : Tile) (hm : 0 < m) : 0 < d.A m := by
  have := (factors d.f).1;unfold A;positivity
lemma b_pos (d : Tile) : 0 < d.B := (factors d.f).2.1
lemma c_pos (d : Tile) : 0 < d.C := (factors d.f).2.2.1

lemma low_spec (d : Tile) (m : ℕ) :
    (d.low m:ℝ) = (d.A m)^2+(d.B*(2*d.i))^2+(d.C*(2*d.j))^2 := by
  rw [low,grid_sqLen];push_cast;rfl

lemma high_spec (d : Tile) (m : ℕ) :
    (d.high m:ℝ) = (d.A m)^2+(d.B*(2*d.i+2))^2+(d.C*(2*d.j+2))^2 := by
  rw [high,grid_sqLen];push_cast;rfl

lemma low_pos (d : Tile) (hm : 0 < m) : 0 < (d.low m:ℝ) := by
  rw [low_spec]
  have := d.a_pos hm;positivity

lemma In.length (h : d.In m s z) : √(d.low m) ≤ ‖z‖ ∧ ‖z‖ ≤ √(d.high m) := by
  have hb := d.b_pos
  have hc := d.c_pos
  rw [Real.sqrt_le_iff,Real.le_sqrt (norm_nonneg _) (by positivity),chart_norm d.f s,
    h.1,low_spec,high_spec]
  exact ⟨⟨norm_nonneg _,add_le_add (add_le_add le_rfl
    (pow_le_pow_left₀ (by positivity) h.2.1.1 _)) (pow_le_pow_left₀ (by positivity) h.2.2.1 _)⟩,
    (add_le_add) (add_le_add le_rfl (pow_le_pow_left₀ (le_trans (by positivity) h.2.1.1) h.2.1.2 _))
      (pow_le_pow_left₀ (le_trans (by positivity) h.2.2.1) h.2.2.2 _)⟩

lemma In.dist (h : d.In m s z) : ‖z-vec (d.q m s)‖ ≤ 69/4 := by
  have hw {u b x : ℝ} (hu : u ∈ Icc (b*x) (b*(x+2))) :
      (u-b*(x+1))^2 ≤ b^2 := by
    apply sq_le_sq.mpr
    exact (abs_le.mpr ⟨by linarith only [hu.1],by linarith only [hu.2]⟩).trans (le_abs_self _)
  have hh : d.B^2 + d.C^2 ≤ (69/4:ℝ)^2 := by
    have h3 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    have h6 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)
    unfold B C
    cases d.f <;> simp only [Face.roll,id_eq,Function.comp_apply,dim,cycle,mul_pow] <;>
      linarith only [h3,h6]
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [chart_dist d.f s,h.1,q,chart_grid]
  push_cast
  change (d.A m-d.A m)^2 + (_-d.B*(2*d.i+1))^2 + (_-d.C*(2*d.j+1))^2 ≤ _
  rw [sub_self,zero_pow (by decide : 2 ≠ 0),zero_add]
  exact (add_le_add (hw h.2.1) (hw h.2.2)).trans hh

end Tile
end Polygonal456.Sky
end
end

section
/-! The finite atlas covers every ray. Shared boundaries may be
covered more than once, which is harmless for our upper bound. -/

noncomputable section
namespace Polygonal456.Sky
open Caps Real Set

lemma choose_axis (x y z : ℝ) : (y ≤ x ∧ z ≤ x) ∨ (z ≤ y ∧ x ≤ y) ∨ (x ≤ z ∧ y ≤ z) := by
  rcases le_total x y with h|h
  · rcases le_total y z with t|t
    · exact .inr (.inr ⟨h.trans t,t⟩)
    · exact .inr (.inl ⟨t,h⟩)
  · rcases le_total x z with t|t
    · exact .inr (.inr ⟨t,h.trans t⟩)
    · exact .inl ⟨h,t⟩

lemma dominant (u : E) :
    ∃ (s : Oct) (f : Face), 0 ≤ (chart f s u).1 ∧ 0 ≤ (chart f s u).2.1 ∧
      0 ≤ (chart f s u).2.2 ∧
      (chart f s u).2.1/(f.roll dim).2.1 ≤ (chart f s u).1/(f.roll dim).1 ∧
      (chart f s u).2.2/(f.roll dim).2.2 ≤ (chart f s u).1/(f.roll dim).1 := by
  have h (x : ℝ) : ∃ s, 0 ≤ polarity s x := by
    rcases le_total 0 x with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,neg_nonneg.mpr h⟩
  obtain ⟨i,hi⟩ := h (rect u).1
  obtain ⟨j,hj⟩ := h (rect u).2.1
  obtain ⟨k,hk⟩ := h (rect u).2.2
  refine ⟨(i,j,k),?_⟩
  rcases choose_axis (polarity i (rect u).1/dim.1)
    (polarity j (rect u).2.1/dim.2.1) (polarity k (rect u).2.2/dim.2.2) with t|t|t
  · exact ⟨.X,hi,hj,hk,t⟩
  · exact ⟨.B,hj,hk,hi,t⟩
  · exact ⟨.Y,hk,hi,hj,t⟩

variable {m : ℕ} {u : E}

lemma locate (hm : 0 < m) {x : ℝ} (hx : 0 ≤ x) (hh : x ≤ 2*m) :
    ∃ i : ℕ, i < m ∧ x ∈ Icc (2*(i:ℝ)) (2*(i:ℝ)+2) := by
  induction m with
  | zero => omega
  | succ m ih =>
    push_cast at hh
    by_cases h : 2*(m:ℝ) ≤ x
    · exact ⟨m,by omega,h,by linarith⟩
    · have : 0 < m := Nat.pos_of_ne_zero (by rintro rfl;norm_num at h;linarith)
      obtain ⟨i,hi,ht⟩ := ih this (by linarith)
      exact ⟨i,by omega,ht⟩

lemma cover (hm : 0 < m) (hu : u ≠ 0) :
    ∃ (s : Oct) (f : Face) (i j : ℕ), i < m ∧ j < m ∧ (Tile.mk f i j).Hits m s u := by
  obtain ⟨s,f,hx,hy,hz,h₁,h₂⟩ := dominant u
  obtain ⟨ha,hb,hc,_⟩ := factors f
  let A := (f.roll dim).1 * (2*(m:ℝ))
  have hA : 0 < A := by unfold A;positivity
  let t := (chart f s u).1 / A
  have ht : 0 < t := by
    apply div_pos _ hA
    by_contra! h
    have he := le_antisymm h hx
    rw [he,zero_div,div_le_iff₀ hb,zero_mul] at h₁
    rw [he,zero_div,div_le_iff₀ hc,zero_mul] at h₂
    have hv := chart_norm f s u
    rw [he,le_antisymm h₁ hy,le_antisymm h₂ hz] at hv
    nlinarith only [hv,norm_pos_iff.mpr hu]
  have he : (chart f s u).1/(f.roll dim).1 = t*(2*m) := by unfold t A; field_simp
  rw [he] at h₁ h₂
  have choose_cell (x b : ℝ) (hx : 0 ≤ x) (hb : 0 < b) (hh : x/b ≤ t*(2*m)) :
      ∃ i : ℕ, i < m ∧ t⁻¹*x ∈ Icc (b*(2*i)) (b*(2*i+2)) := by
    obtain ⟨i,hi,hl,hu⟩ := locate hm (show 0 ≤ x/b/t by positivity)
      (by rw [div_le_iff₀ ht,mul_comm];exact hh)
    refine ⟨i,hi,?_,?_⟩
    · rw [le_div_iff₀ ht,le_div_iff₀ hb] at hl
      rw [le_inv_mul_iff₀ ht];linarith only [hl]
    · rw [div_le_iff₀ ht,div_le_iff₀ hb] at hu
      rw [inv_mul_le_iff₀ ht];linarith only [hu]
  obtain ⟨i,hi,hy'⟩ := choose_cell _ _ hy hb h₁
  obtain ⟨j,hj,hz'⟩ := choose_cell _ _ hz hc h₂
  refine ⟨s,f,i,j,hi,hj,t,t⁻¹ • u,ht,(smul_inv_smul₀ ht.ne' _).symm,?_⟩
  unfold Tile.In
  rw [chart_smul]
  refine ⟨?_,hy',hz'⟩
  change t⁻¹*(chart f s u).1 = A
  apply mul_left_cancel₀ ht.ne'
  rw [mul_inv_cancel_left₀ ht.ne']
  exact (div_mul_cancel₀ _ hA.ne').symm

end Polygonal456.Sky
end
end

section
/-! Bound the volume contributed by a tile by taking the largest
possible radial extent in the unit ball. -/

noncomputable section
namespace Polygonal456.Sky.Tile
open Caps Real MeasureTheory Set

def solid (d : Tile) (m : ℕ) (s : Oct) : Set E :=
  chart d.f s ⁻¹' pyramid (d.A m / √(d.low m)) (d.B*(2*d.i)/d.A m)
    (d.B*(2*d.i+2)/d.A m) (d.C*(2*d.j)/d.A m) (d.C*(2*d.j+2)/d.A m)

lemma solid_meas (d : Tile) (m : ℕ) (s : Oct) : MeasurableSet (d.solid m s) :=
  (pyramid_meas ..).preimage (chart_mp ..).measurable

variable {d : Tile} {m : ℕ} {s : Oct} {u : E}

lemma Hits.inside (h : d.Hits m s u) (hm : 0 < m) (hu : ‖u‖ ≤ 1) : u ∈ d.solid m s := by
  obtain ⟨t,z,ht,rfl,hz⟩ := h
  have ha := d.a_pos hm
  have hw := d.low_pos hm
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht] at hu
  have hh := (mul_le_mul_of_nonneg_left hz.length.1 ht.le).trans hu
  have hq (x : ℝ) : x/d.A m*(t*d.A m) = t*x := by field_simp
  rw [solid,mem_preimage,chart_smul,hz.1]
  unfold pyramid
  simp only [mem_ofPred_eq,hq]
  refine ⟨⟨by positivity,(le_div_iff₀ (by positivity)).mpr ?_⟩,
    ⟨mul_le_mul_of_nonneg_left hz.2.1.1 ht.le,mul_le_mul_of_nonneg_left hz.2.1.2 ht.le⟩,
    mul_le_mul_of_nonneg_left hz.2.2.1 ht.le,mul_le_mul_of_nonneg_left hz.2.2.2 ht.le⟩
  linarith only [mul_le_mul_of_nonneg_left hh ha.le]

def extent (d : Tile) (m : ℕ) := 4*((420*√18)*(2*m))/(3*(√(d.low m))^3)

lemma extent_nonneg (d : Tile) (m : ℕ) : 0 ≤ d.extent m := by unfold extent;positivity

lemma solid_volume (d : Tile) (s : Oct) (hm : 0 < m) :
    volume (d.solid m s) = ENNReal.ofReal (d.extent m) := by
  have ha := d.a_pos hm
  have hb := d.b_pos
  have hc := d.c_pos
  have he := (factors d.f).2.2.2
  have hv : d.A m*d.B*d.C = (420*√18)*(2*m) := by
    unfold A B C
    rw [← he];ring
  have hl := d.low_pos hm
  unfold solid
  rw [(chart_mp ..).measure_preimage (pyramid_meas ..).nullMeasurableSet,
    pyramid_volume (by positivity) (div_le_div_of_nonneg_right (by linarith) ha.le)
      (div_le_div_of_nonneg_right (by linarith) ha.le)]
  unfold extent
  rw [← hv]
  congr 1
  field_simp
  ring

lemma solid_finite (d : Tile) (s : Oct) (hm : 0 < m) : volume (d.solid m s) < ⊤ := by
  rw [solid_volume d s hm];exact ENNReal.ofReal_lt_top

lemma solid_real (d : Tile) (s : Oct) (hm : 0 < m) :
    volume.real (d.solid m s) = d.extent m := by
  rw [measureReal_def,solid_volume d s hm,ENNReal.toReal_ofReal (extent_nonneg ..)]

end Polygonal456.Sky.Tile
end
end

section
/-! Integer upper bounds for the radial extent and the angular allowance.
The arithmetic mean of p and n/p bounds √n from above. -/

noncomputable section
namespace Polygonal456.Sky
open Polygonal345 Plane Caps Real

def ceilQ (a b : ℕ) := a/b+1
def pivot (m n : ℕ) :=
  let p := (n+(32*m)^2)/(64*m)+1
  (n+p^2)/(2*p)+1
def massUnit : ℕ := 1024

def massAt (m n : ℕ) :=
  let p := pivot m n
  ceilQ ((24*m)^3*massUnit*(n+p^2)) (2*p*n^2)

def blur (m r n : ℕ) :=
  let p := pivot m n
  ceilQ (r*(n+p^2)+17250*(2*p)) (1000*(2*p))

def spacing (m : ℕ) := 3*m^2+1
def baseLen (m : ℕ) := 576*m^2
def bin (m n : ℕ) := (n-baseLen m)/spacing m
def line (m j : ℕ) := baseLen m + j*spacing m
def weightRow (m j : ℕ) := massAt m (line m j)
def radiusRow (m r j : ℕ) := blur m r (line m (j+1))

def Tile.wt (d : Tile) (m : ℕ) := weightRow m (bin m (d.low m))
def Tile.pad (d : Tile) (m r : ℕ) := radiusRow m r (bin m (d.high m))
def slack (t : ℕ) := ceilQ (1155*t) 1000
def radius (r : ℕ) := (r:ℝ)/1000
def cut (r : ℕ) := 1-(radius r)^2/2
def coeff (m : ℕ) := (3283:ℝ)/(10000*(2*(m:ℝ))^2*massUnit)

variable {m n r a b : ℕ}

lemma ceilQ_le (a : ℕ) (hb : 0 < b) : (a:ℝ) ≤ ceilQ a b*(b:ℝ) := by
  exact le_of_lt (by
    exact_mod_cast (show a < ceilQ a b*b by
      unfold ceilQ
      rw [Nat.add_mul,one_mul,mul_comm (a/b)]
      have := Nat.mod_add_div a b
      have := Nat.mod_lt a hb
      omega))

lemma root_pad (m n : ℕ) :
    (2*(pivot m n:ℝ))*√n ≤ (n:ℝ)+(pivot m n:ℝ)^2 := by
  nlinarith only [sq_nonneg ((pivot m n:ℝ)-√n),Real.sq_sqrt (Nat.cast_nonneg n)]

lemma blur_upper (m r n : ℕ) :
    radius r*√n+69/4 ≤ (blur m r n:ℝ) := by
  have hp : 0 < pivot m n := Nat.succ_pos _
  have hh := ceilQ_le (r*(n+(pivot m n)^2)+17250*(2*pivot m n))
    (by positivity : 0 < 1000*(2*pivot m n))
  change _ ≤ (blur m r n:ℝ)*_ at hh
  push_cast at hh
  apply le_of_mul_le_mul_left _ (show 0 < (pivot m n:ℝ) by positivity)
  unfold radius
  linarith only [hh,mul_le_mul_of_nonneg_left (root_pad m n) (Nat.cast_nonneg r)]

lemma mass_upper (m n : ℕ) (hn : 0 < (n:ℝ)) :
    (24*(m:ℝ))^3*massUnit ≤ (massAt m n:ℝ)*(√n)^3 := by
  have hp : 0 < pivot m n := Nat.succ_pos _
  have hn' : 0 < n := by exact_mod_cast hn
  have hh := ceilQ_le ((24*m)^3*massUnit*(n+(pivot m n)^2))
    (by positivity : 0 < 2*pivot m n*n^2)
  change _ ≤ (massAt m n:ℝ)*_ at hh
  push_cast at hh
  apply le_of_mul_le_mul_right _ (show 0 < 2*(pivot m n:ℝ)*√n by positivity)
  rw [show (massAt m n:ℝ)*(√n)^3*(2*(pivot m n:ℝ)*√n) =
      (massAt m n:ℝ)*(2*(pivot m n:ℝ)*n^2) by
    rw [show (n:ℝ)^2 = (√n)^4 by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_sqrt hn.le]]
    ring]
  exact (mul_le_mul_of_nonneg_left (root_pad m n) (by positivity)).trans hh

lemma coeff_nonneg (m : ℕ) : 0 ≤ coeff m := by unfold coeff;positivity

lemma Face.lower_len (f : Face) (m i j : ℕ) : baseLen m ≤ f.sqLen (2*m) i j := by
  cases f <;> simp only [Face.sqLen,baseLen] <;> nlinarith

lemma Face.upper_len (f : Face) (m : ℕ) {i j : ℕ} (hi : i ≤ 2*m) (hj : j ≤ 2*m) :
    f.sqLen (2*m) i j ≤ 1764*m^2 := by
  have hi' := Nat.pow_le_pow_left hi 2
  have hj' := Nat.pow_le_pow_left hj 2
  cases f <;> simp only [Face.sqLen] <;> nlinarith

lemma line_le (m : ℕ) (hn : baseLen m ≤ n) : line m (bin m n) ≤ n := by
  unfold line bin
  have h := Nat.div_mul_le_self (n-baseLen m) (spacing m)
  omega

lemma below_line (m n : ℕ) : n < line m (bin m n+1) := by
  unfold line bin
  rw [Nat.add_mul,Nat.one_mul]
  have h := Nat.lt_div_mul_add (a:=n-baseLen m) (show 0 < spacing m by unfold spacing;omega)
  omega

lemma Tile.pad_bound (d : Tile) (m r : ℕ) :
    radius r*√(d.high m)+69/4 ≤ (d.pad m r:ℝ) := by
  apply le_trans _ (blur_upper ..)
  have h : 0 ≤ radius r := by unfold radius;positivity
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (Nat.cast_le.mpr (below_line m (d.high m)).le)) h) _

lemma Tile.rounded_mass (d : Tile) (hm : 0 < m) :
    (24*(m:ℝ))^3*massUnit ≤ (d.wt m:ℝ)*(√(d.low m))^3 := by
  let k := line m (bin m (d.low m))
  have hk : 0 < k := by unfold k line baseLen;positivity
  have ht : k ≤ d.low m := line_le m (d.f.lower_len ..)
  apply (mass_upper m k (by exact_mod_cast hk)).trans
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt (Nat.cast_le.mpr ht)) 3) (by positivity)

lemma Tile.wt_bound (d : Tile) (hm : 0 < m) :
    d.extent m ≤ volume₁*coeff m*(d.wt m:ℝ) := by
  have h₁ : 420*√(18:ℝ)*10000 ≤ 3283*π*12^3 := by
    have hr : √(18:ℝ) ≤ 4.243 := Real.sqrt_le_iff.mpr (by norm_num)
    linarith only [hr,Real.pi_gt_d4]
  have h₂ := d.rounded_mass hm
  have hu : 0 < (massUnit:ℝ) := by exact_mod_cast (by decide : 0 < massUnit)
  have ht := d.low_pos hm
  unfold Tile.extent volume₁ coeff
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h₁
      (show 0 ≤ (2*(m:ℝ))^3*massUnit by positivity),
    mul_le_mul_of_nonneg_left h₂ pi_pos.le]

end Polygonal456.Sky
end
end

section
/-! From membership of a moving cap to the integer test on a tile. -/

noncomputable section
namespace Polygonal456.Sky
open Polygonal345 Plane Grid Route Caps Real Finset
open scoped RealInnerProductSpace Classical

variable {n m r : ℕ} {s : Oct} {d : Tile} {v q : V} {u z : E}

lemma chord (hv : Point n v) (hh : cut r*‖z‖ ≤ ⟪dir n v,z⟫) :
    ‖‖z‖ • dir n v-z‖ ≤ radius r*‖z‖ := by
  have hr : 0 ≤ radius r := by unfold radius;positivity
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    dir_norm hv,real_inner_smul_left]
  unfold cut at hh
  linarith only [mul_le_mul_of_nonneg_left hh (norm_nonneg z)]

lemma Tile.Hits.close (h : d.Hits m s u) (r n : ℕ) :
    Covers n u (cut r) (d.q m s) (slack (d.pad m r)) (2*(d.pad m r:ℤ)) := by
  intro v hv hu
  obtain ⟨t,z,ht,rfl,hz⟩ := h
  have hh := hu.2
  rw [real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht,mul_left_comm] at hh
  have h₁ := (chord hv (le_of_mul_le_mul_left hh ht)).trans
    (mul_le_mul_of_nonneg_left hz.length.2 (show 0 ≤ radius r by unfold radius;positivity))
  have h₂ : ‖‖z‖ • dir n v-vec (d.q m s)‖ ≤ d.pad m r :=
    (norm_sub_le_norm_sub_add_norm_sub _ z _).trans ((add_le_add h₁ hz.dist).trans (d.pad_bound m r))
  have h₃ := ceilQ_le (1155*d.pad m r) (by decide : 0<1000)
  change _ ≤ (slack (d.pad m r):ℝ)*_ at h₃
  refine ⟨‖z‖,norm_nonneg _,?_⟩
  push_cast at h₃ ⊢
  constructor <;> linarith only [h₂,h₃]

lemma mirror_zero : mirror 0 = 0 := by
  have := mirror_norm 0
  exact norm_eq_zero.mp (this.trans norm_zero)

lemma Covers.reverse {a : ℝ} {f g : ℤ} (h : Covers n u a q f g) :
    Covers n (mirror u) a (K q) f g := by
  intro v hv hu
  have hh : u ∈ cap a (dir n (K v)) := by
    have h₁ := hu.1
    have h₂ := hu.2
    rw [mirror_norm] at h₁
    refine ⟨h₁,?_⟩
    rw [dir,real_inner_smul_left,← mirror_inner,K_K]
    rw [mirror_norm,dir,real_inner_smul_left] at h₂
    exact h₂
  obtain ⟨t,ht,h₁,h₂⟩ := h _ (pointK hv) hh
  have he : ‖t • dir n v-vec (K q)‖ = ‖t • dir n (K v)-vec q‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have he := mirror_inner (K v) (vec q)
    rw [K_K,mirror_vec] at he
    rw [norm_sub_sq_real,norm_sub_sq_real,norm_smul,norm_smul,dir_norm hv,dir_norm (pointK hv),
      real_inner_smul_left,real_inner_smul_left,dir,dir,real_inner_smul_left,real_inner_smul_left,
      he,← mirror_vec q,mirror_norm]
  exact ⟨t,ht,by rw [he];exact h₁,by rw [he];exact h₂⟩

def Tile.price (d : Tile) (m r i j : ℕ) (s : Oct) :=
  pairs i j (d.q m s) (slack (d.pad m r)) (2*(d.pad m r:ℤ))

lemma Tile.Hits.bound (h : d.Hits m s u) (hn : ¬Has n) (r i j : ℕ) :
    flux n i j (cut r) u ≤ d.price m r i j s :=
  flux_le hn (h.close r n) (h.close r n).reverse i j

end Polygonal456.Sky
end
end

section
/-! Reflection identities halve the grid work. The two senses of
traversal may be interchanged at each reflected center. -/

noncomputable section
namespace Polygonal456.Sky
open Polygonal345 Plane Grid Route Move State Caps Real Finset
open scoped Classical

lemma JK (v : V) : K (J v) = J (K v) := rfl

lemma switch (s : State) (a : Move) :
    advance (swap s) (conjugate a) = swap (advance s a) := by
  cases a <;> cases s <;> rfl

lemma j_turn (q : V) (a : Move) :
    (turn (conjugate a)).act (J q) = J ((turn a).act q) := by
  cases a <;> simp only [turn,conjugate,mat,M.act,V.dot,J,V.mk.injEq] <;> omega

lemma fogJ (q : V) (f g : ℤ) (s : State) : Fog (J q) f g (swap s) ↔ Fog q f g s := by
  cases s <;> simp only [Fog,J,swap] <;> omega

lemma branchesJ (k : ℕ) (s : State) (q : V) (f g : ℤ) :
    branches k (swap s) (J q) f g = branches k s q f g := by
  induction k generalizing s q f g with
  | zero => simp only [branches,fogJ]
  | succ k ih =>
    have he (a : Move) : branches k (advance (swap s) (conjugate a)) ((turn (conjugate a)).act (J q))
        (3*f) (3*g) = branches k (advance s a) ((turn a).act q) (3*f) (3*g) := by
      rw [switch,j_turn,ih]
    have hz := he Z
    have hu := he U
    have hw := he W
    simp only [conjugate] at hz hu hw
    rw [branches,branches,fogJ]
    simp only [hz,hu,hw,add_right_comm]

lemma pairsJ (i j : ℕ) (q : V) (f g : ℤ) : pairs i j (J q) f g = pairs i j q f g := by
  have h (s k v) : branches k s (J v) f g = branches k (swap s) v f g := by
    simpa only [swap_swap] using branchesJ k (swap s) v f g
  simp only [pairs,JK,state_sum,h,swap]
  omega

lemma pairsK (i j : ℕ) (q : V) (f g : ℤ) : pairs i j (K q) f g = pairs j i q f g := by
  simp only [pairs,K_K,state_sum,swap]
  ring

namespace Tile

def base (d : Tile) (m : ℕ) (x : Bool) := d.q m (x,false,false)

def entry (d : Tile) (m r i j : ℕ) (x : Bool) :=
  d.wt m * (d.price m r i j (x,false,false) + d.price m r j i (x,false,false))

def ceiling (d : Tile) (m r h M : ℕ) (x : Bool) :=
  ∀ s : State, branches h s (d.base m x) (slack (d.pad m r)) (2*(d.pad m r:ℤ)) ≤ M ∧
    branches h s (K (d.base m x)) (slack (d.pad m r)) (2*(d.pad m r:ℤ)) ≤ M

lemma q_K (d : Tile) (m : ℕ) (x : Bool) : d.q m (x,true,false) = K (d.base m x) := rfl
lemma q_J (d : Tile) (m : ℕ) (x : Bool) : d.q m (x,true,true) = J (d.base m x) := rfl
lemma q_JK (d : Tile) (m : ℕ) (x : Bool) : d.q m (x,false,true) = J (K (d.base m x)) := by
  simp [q,J,K,base,tint,sg]

lemma pair_sum (d : Tile) (m r i j : ℕ) (x : Bool) :
    (∑ b : Bool,∑ y : Bool,d.wt m*d.price m r i j (x,b,y)) = 2*d.entry m r i j x := by
  simp only [Fintype.sum_bool,entry,price,q_K,q_J,q_JK,pairsJ,pairsK,base]
  ring

lemma ceiling.bound {d : Tile} {m r h M : ℕ} {x : Bool} (hh : d.ceiling m r h M x)
    (s : State) (b y : Bool) :
    branches h s (d.q m (x,b,y)) (slack (d.pad m r)) (2*(d.pad m r:ℤ)) ≤ M := by
  have hj (v : V) (f g : ℤ) : branches h s (J v) f g = branches h (swap s) v f g := by
    simpa only [swap_swap] using branchesJ h (swap s) v f g
  cases b <;> cases y
  · exact (hh s).1
  · rw [q_JK,hj]; exact (hh (swap s)).2
  · rw [q_K];exact (hh s).2
  · rw [q_J,hj];exact (hh (swap s)).1

end Tile
end Polygonal456.Sky
end
end

section
/-! Sum the angular bounds over a finite cover. Overlaps can only
increase the integral on the right. -/

noncomputable section
namespace Polygonal456.Sky
open Polygonal345 Plane Caps Finset MeasureTheory
open scoped Classical

def Covering (F : E → ℕ) (m : ℕ) (P : E → Prop) (D : ℕ) :=
  ∃ g : E → ℝ, Integrable g volume ∧ (∀ u, 0 ≤ g u) ∧ (∫ u,g u) ≤ volume₁*coeff m*D ∧
    ∀ u, P u → ‖u‖ ≤ 1 → (F u:ℝ) ≤ g u

variable {F : E → ℕ} {m n r i j : ℕ} {ι : Type*}

lemma covering_sum {s : Finset ι} {P : ι → E → Prop} {D : ι → ℕ}
    (h : ∀ t ∈ s, Covering F m (P t) (D t)) :
    Covering F m (fun u => ∃ t ∈ s, P t u) (∑ t ∈ s,D t) := by
  unfold Covering at *
  choose! g hg using h
  have hi := fun t ht => (hg t ht).1
  refine ⟨fun u => ∑ t ∈ s,g t u,integrable_finsetSum _ hi,
    fun u => sum_nonneg (fun t ht => (hg t ht).2.1 u),?_,?_⟩
  · rw [integral_finsetSum _ hi,Nat.cast_sum,mul_sum]
    exact sum_le_sum fun t ht => (hg t ht).2.2.1
  · rintro u ⟨t,ht,hh⟩ hu
    exact ((hg t ht).2.2.2 _ hh hu).trans
      (single_le_sum (f:=fun x => g x u) (fun v hv => (hg v hv).2.1 u) ht)

lemma tile_covering (hn : ¬Has n) (hm : 0 < m) (d : Tile) (s : Oct) :
    Covering (flux n i j (cut r)) m (d.Hits m s) (d.wt m*d.price m r i j s) := by
  let A : ℝ := d.price m r i j s
  have ha : 0 ≤ A := by unfold A;positivity
  refine ⟨(d.solid m s).indicator (fun _ => A),
    (integrableOn_const (d.solid_finite _ hm).ne).integrable_indicator (d.solid_meas ..),
    fun _ => Set.indicator_nonneg (fun _ _ => ha) _,?_,?_⟩
  · rw [integral_indicator_const _ (d.solid_meas ..),smul_eq_mul,d.solid_real s hm,
      Nat.cast_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (d.wt_bound hm) ha
  · intro u h hu
    rw [Set.indicator_of_mem (h.inside hm hu)]
    unfold A;exact_mod_cast h.bound hn r i j

def board (m : ℕ) (f : Face) (k : ℕ) : Tile := ⟨f,k/m,k % m⟩

def faces : Finset Face := {.X,.B,.Y}

def value (m r i j : ℕ) :=
  ∑ f ∈ faces,∑ x : Bool,∑ k ∈ range (m*m),(board m f k).entry m r i j x

lemma board_cover (hm : 0 < m) {u : E} (hu : u ≠ 0) :
    ∃ f ∈ faces,∃ x ∈ (univ : Finset Bool),∃ k ∈ range (m*m),
      ∃ b ∈ (univ : Finset Bool), ∃ y ∈ (univ : Finset Bool),(board m f k).Hits m (x,b,y) u := by
  obtain ⟨⟨x,b,y⟩,f,i,j,hi,hj,h⟩ := cover hm hu
  refine ⟨f,by cases f <;> simp [faces],x,mem_univ _,j+i*m,mem_range.mpr ?_,
    b,mem_univ _,y,mem_univ _,?_⟩
  · exact lt_of_lt_of_le (by rw [Nat.succ_mul];omega : j+i*m < (i+1)*m) (Nat.mul_le_mul_right _ hi)
  · simpa [board,Nat.add_mul_div_right _ _ hm,Nat.div_eq_of_lt hj,Nat.mod_eq_of_lt hj] using h

lemma flux_out (n i j : ℕ) (a : ℝ) {u : E} (h : ¬‖u‖ ≤ 1) :
    flux n i j a u = 0 := by
  apply sum_eq_zero
  intro s _
  have he : front n j s a u = ∅ := by
    apply eq_empty_of_forall_notMem
    intro l hl
    obtain ⟨_,_,_,hu,_⟩ := front_mem.mp hl
    exact h hu.1
  rw [he,card_empty,mul_zero]

lemma integrated (hn : ¬Has n) (hm : 0 < m) {D : ℝ} (h : coeff m*(2*value m r i j) ≤ D) :
    Quota n i j (cut r) D := by
  have h₀ (f : Face) (x : Bool) (k : ℕ) (b y : Bool) :=
    tile_covering (i:=i) (j:=j) (r:=r) hn hm (board m f k) (x,b,y)
  have h₁ (f : Face) (x : Bool) (k : ℕ) :=
    covering_sum (s:=univ) (fun b _ => covering_sum (s:=univ) (fun y _ => h₀ f x k b y))
  simp_rw [Tile.pair_sum] at h₁
  have h₂ := covering_sum (s:=faces) (fun f _ => covering_sum (s:=univ)
    (fun x _ => covering_sum (s:=range (m*m)) (fun k _ => h₁ f x k)))
  simp_rw [← mul_sum] at h₂
  obtain ⟨g,hg,hp,hg',hh⟩ := h₂
  refine ⟨g,hg,hg'.trans ?_,?_⟩
  · rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
    exact mul_le_mul_of_nonneg_left h vol_pos.le
  · intro u hu
    by_cases ht : ‖u‖ ≤ 1
    · exact hh u (board_cover hm hu) ht
    · rw [flux_out _ _ _ _ ht,Nat.cast_zero];exact hp u

end Polygonal456.Sky
end
end

section
/-! Packing independent natural-number computations into the digits
of a single natural. The digit width includes room for the coefficient
of the scalar product used below. -/

namespace Polygonal456.Digits
open Finset

def base : ℕ := 2^48
def half : ℕ := 2^47
def bias : ℕ := 2^32

def pack (n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n,f i * base^i
def slot (x i : ℕ) := x/base^i % base
def Fits (n : ℕ) (f : ℕ → ℕ) := ∀ i, i < n → f i < base

variable {n x y i j : ℕ} {f g : ℕ → ℕ}

lemma base_pos : 0 < base := by decide

lemma Fits.mono (h : Fits n f) {m} (hm : m ≤ n) : Fits m f :=
  fun i hi => h i (hi.trans_le hm)

lemma pack_zero (f : ℕ → ℕ) : pack 0 f = 0 := by simp [pack]
lemma pack_succ (n : ℕ) (f : ℕ → ℕ) : pack (n+1) f = pack n f+f n*base^n := sum_range_succ .. 

lemma pack_congr (h : ∀ i, i < n → f i = g i) : pack n f = pack n g :=
  sum_congr rfl fun i hi => congrArg (· * base^i) (h _ (mem_range.mp hi))

lemma pack_le (h : ∀ i, i < n → f i ≤ g i) : pack n f ≤ pack n g :=
  sum_le_sum fun _ hi => Nat.mul_le_mul_right _ (h _ (mem_range.mp hi))

lemma pack_add (n : ℕ) (f g : ℕ → ℕ) : pack n f + pack n g = pack n (fun i => f i+g i) := by
  simp only [pack,add_mul,sum_add_distrib]

lemma mul_pack (a n : ℕ) (f : ℕ → ℕ) : a * pack n f = pack n (fun i => a*f i) := by
  simp only [pack,mul_sum,mul_assoc]

lemma pack_sub (h : ∀ i, i < n → g i ≤ f i) :
    pack n f - pack n g = pack n (fun i => f i-g i) := by
  apply (Nat.sub_eq_iff_eq_add (pack_le h)).mpr
  rw [pack_add]
  exact pack_congr fun _ hi => (Nat.sub_add_cancel (h _ hi)).symm

lemma pack_lt (h : Fits n f) : pack n f < base^n := by
  induction n with
  | zero => rw [pack_zero,pow_zero];decide
  | succ k ih =>
    rw [pack_succ,pow_succ']
    have hl := Nat.add_lt_add_right (ih (h.mono (by omega))) (f k*base^k)
    have ht := Nat.mul_le_mul_right (base^k) (show f k+1 ≤ base from h k (by omega))
    rw [add_mul,one_mul,add_comm] at ht
    exact hl.trans_le ht

lemma slot_mod (x i : ℕ) : slot x i = x % base^(i+1)/base^i := by
  rw [pow_succ,Nat.mod_mul_right_div_self,slot]

lemma slot_pack (h : Fits n f) (hi : i < n) : slot (pack n f) i = f i := by
  induction n with
  | zero => omega
  | succ k ih =>
    have hk := h.mono (show k ≤ k+1 by omega)
    rw [pack_succ]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hl|rfl
    · rw [slot_mod,← show slot (pack k f) i = f i from ih hk hl,slot_mod]
      obtain ⟨c,hc⟩ := pow_dvd_pow base (show i+1 ≤ k from hl)
      rw [hc,← mul_assoc,mul_right_comm (f k),Nat.add_mul_mod_self_right]
    · rw [slot,Nat.add_mul_div_right _ _ (pow_pos base_pos _),
        Nat.div_eq_of_lt (pack_lt hk),zero_add,Nat.mod_eq_of_lt (h _ hi)]

lemma slot_out (h : Fits n f) (hi : n ≤ i) : slot (pack n f) i = 0 := by
  rw [slot,Nat.div_eq_of_lt ((pack_lt h).trans_le (Nat.pow_le_pow_right base_pos hi)),Nat.zero_mod]

lemma slot_bits (x i : ℕ) : slot x i = (x >>> (48*i)) % 2^48 := by
  rw [Nat.shiftRight_eq_div_pow,pow_mul,slot,base]

lemma slot_and (x y i : ℕ) : slot (x &&& y) i = slot x i &&& slot y i := by
  rw [slot_bits,slot_bits,slot_bits,Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]

lemma slot_or (x y i : ℕ) : slot (x ||| y) i = slot x i ||| slot y i := by
  rw [slot_bits,slot_bits,slot_bits,Nat.shiftRight_or_distrib,Nat.or_mod_two_pow]

lemma test_slot (x i j : ℕ) (hj : j < 48) : (slot x i).testBit j = x.testBit (48*i+j) := by
  rw [slot_bits,Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and,Nat.testBit_shiftRight]

lemma slot_ext (h : ∀ i, slot x i = slot y i) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro t
  have hl := Nat.mod_lt t (by decide : 0<48)
  have he := congrArg (fun a : ℕ => a.testBit (t % 48)) (h (t/48))
  rw [test_slot _ _ _ hl,test_slot _ _ _ hl,Nat.div_add_mod] at he
  exact he

lemma pack_and (hf : Fits n f) (hg : Fits n g) :
    pack n f &&& pack n g = pack n (fun i => f i &&& g i) := by
  have hw : Fits n (fun i => f i &&& g i) := fun i hi => Nat.and_le_left.trans_lt (hf i hi)
  apply slot_ext
  intro i
  rw [slot_and]
  rcases lt_or_ge i n with h|h
  · rw [slot_pack hf h,slot_pack hg h,slot_pack hw h]
  · rw [slot_out hf h,slot_out hg h,slot_out hw h];decide

lemma pack_or (hf : Fits n f) (hg : Fits n g) :
    pack n f ||| pack n g = pack n (fun i => f i ||| g i) := by
  have hw : Fits n (fun i => f i ||| g i) := fun i hi => Nat.or_lt_two_pow (hf i hi) (hg i hi)
  apply slot_ext
  intro i
  rw [slot_or]
  rcases lt_or_ge i n with h|h
  · rw [slot_pack hf h,slot_pack hg h,slot_pack hw h]
  · rw [slot_out hf h,slot_out hg h,slot_out hw h];decide

end Polygonal456.Digits
end

section
/-! The top bit serves as a sign test in each digit. Expand a selected
bit to the full digit mask to perform a conditional operation. -/

namespace Polygonal456.Digits
open Finset
open scoped Classical

def permit (z u : ℕ) := (z >>> 47) &&& u
def mask (z : ℕ) := z*(base-1)

noncomputable def flag (n : ℕ) (P : ℕ → Prop) := pack n (fun i => if P i then 1 else 0)

variable {n x y i : ℕ} {f g : ℕ → ℕ} {P Q : ℕ → Prop}

lemma bools (n : ℕ) (P : ℕ → Prop) : Fits n (fun i => if P i then 1 else 0) := by
  intro i _
  dsimp only;split <;> decide

lemma flag_and (n : ℕ) (P Q : ℕ → Prop) :
    flag n P &&& flag n Q = flag n (fun i => P i ∧ Q i) := by
  unfold flag
  rw [pack_and (bools n P) (bools n Q)]
  apply pack_congr
  intro i _
  by_cases p : P i <;> by_cases q : Q i <;> simp [p,q]

lemma flag_or (n : ℕ) (P Q : ℕ → Prop) :
    flag n P ||| flag n Q = flag n (fun i => P i ∨ Q i) := by
  unfold flag
  rw [pack_or (bools n P) (bools n Q)]
  apply pack_congr
  intro i _
  by_cases p : P i <;> by_cases q : Q i <;> simp [p,q]

lemma flag_congr (h : ∀ i, i < n → (P i ↔ Q i)) : flag n P = flag n Q := by
  apply pack_congr
  intro i hi
  simp only [h i hi]

lemma mask_pack (h : Fits n f) (P : ℕ → Prop) :
    pack n f &&& mask (flag n P) = pack n (fun i => if P i then f i else 0) := by
  have hu : Fits n (fun i => (base-1)*(if P i then 1 else 0)) := by
    intro i _
    dsimp only;split <;> decide
  unfold mask flag
  rw [mul_comm, mul_pack,pack_and h hu]
  apply pack_congr
  intro i hi
  by_cases hp : P i
  · rw [ite_eq_left hp,ite_eq_left hp,mul_one]
    exact (Nat.and_two_pow_sub_one_eq_mod (f i) 48).trans (Nat.mod_eq_of_lt (h i hi))
  · simp [hp]

lemma high_slot (x i : ℕ) : slot (x >>> 47) i &&& 1 = slot x i/half := by
  have he (q : ℕ) : q &&& 1 = q % 2 := Nat.and_two_pow_sub_one_eq_mod q 1
  rw [he,slot,slot,Nat.shiftRight_eq_div_pow,
    Nat.mod_mod_of_dvd _ (by decide : 2 ∣ base),Nat.div_div_eq_div_mul,
    mul_comm (2^47) (base^i)]
  rw [show base = half*2 by decide] at *
  rw [Nat.mod_mul_right_div_self,Nat.div_div_eq_div_mul]
  rfl

lemma high_value (hx : x < base) : x / half = if half ≤ x then 1 else 0 := by
  unfold base at hx
  unfold half
  split <;> omega

lemma permit_pack (h : Fits n f) :
    permit (pack n f) (pack n (fun _ => 1)) = flag n (fun i => half ≤ f i) := by
  have ho : Fits n (fun _ => 1) := fun _ _ => by exact (by decide : 1 < base)
  apply slot_ext
  intro i
  rw [permit,slot_and,flag]
  rcases lt_or_ge i n with hi|hi
  · rw [slot_pack ho hi,high_slot,slot_pack h hi,slot_pack (bools n (fun i => half ≤ f i)) hi,high_value (h i hi)];split <;> simp_all
  · rw [slot_out ho hi,Nat.and_zero,slot_out (bools n (fun i => half ≤ f i)) hi]

lemma mask_value {p : Prop} [Decidable p] (h : x < base) :
    x &&& ((if p then 1 else 0)*(base-1)) = if p then x else 0 := by
  split
  · rw [one_mul];exact (Nat.and_two_pow_sub_one_eq_mod x 48).trans (Nat.mod_eq_of_lt h)
  · simp

end Polygonal456.Digits
end

section
/-! The middle digit of a product is a scalar product when the second
array is packed in reverse order. The estimates below also exclude
a carry from all the lower digits combined. -/

namespace Polygonal456.Digits
open Finset

def dot (n x y : ℕ) := slot (x*y) (n-1)

variable {n i j x y L R : ℕ} {f g : ℕ → ℕ}

lemma part (x y i j : ℕ) :
    x * base^i*y = x*base^i*(y % base^j) +
      x*slot y j*base^(i+j) + (x*(y/base^j/base))*base^(i+j+1) := by
  have h : y = y % base^j + (y/base^j % base+base*(y/base^j/base))*base^j := by
    rw [add_comm (y/base^j % base),Nat.div_add_mod,mul_comm,add_comm,Nat.div_add_mod]
  unfold slot
  rw [pow_succ,pow_add]
  linear_combination (norm:=ring) (x * base^i) * h

lemma slot_split {a b c : ℕ} (hl : a < base^j) (hb : b < base) :
    slot (a+b*base^j+c*base^(j+1)) j = b := by
  rw [slot_mod,Nat.add_mul_mod_self_right,← slot_mod,slot,
    Nat.add_mul_div_right _ _ (pow_pos base_pos _),Nat.div_eq_of_lt hl,zero_add,Nat.mod_eq_of_lt hb]

theorem dot_pack (hf : ∀ i, i < n → f i ≤ L) (hg : ∀ i, i < n → g i ≤ R)
    (hr : R < base) (hh : n*L*(R+1) < base) :
    dot n (pack n f) (pack n g) = ∑ i ∈ range n,f i * g (n-1-i) := by
  let y := pack n g
  let u i := f i*base^i*(y % base^(n-1-i))
  let v i := f i*g (n-1-i)
  let w i := f i*(y/base^(n-1-i)/base)
  have hj (i) (hi : i ∈ range n) : i+(n-1-i) = n-1 := by rw [mem_range] at hi;omega
  have hw : pack n f*y = (∑ i ∈ range n,u i) + (∑ i ∈ range n,v i)*base^(n-1) +
      (∑ i ∈ range n,w i)*base^(n-1+1) := by
    unfold pack
    rw [sum_mul,sum_mul,sum_mul,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have ht := part (f i) y i (n-1-i)
    have h₀ : slot y (n-1-i) = g (n-1-i) :=
      slot_pack (fun i hi => (hg i hi).trans_lt hr) (by rw [mem_range] at hi;omega)
    rw [hj i hi,h₀] at ht
    exact ht
  have hu : (∑ i ∈ range n,u i) < base^(n-1) := by
    have low (k : ℕ) (hk : k < n) : (y % base^k)*base ≤ (R+1)*base^k := by
      cases k with
      | zero => simp [Nat.mod_one]
      | succ k =>
        have h₁ : slot y k ≤ R := (slot_pack (f:=g)
          (fun i hi => (hg i hi).trans_lt hr) (by omega : k < n)).le.trans (hg k (by omega))
        rw [slot_mod] at h₁
        have h₂ := (Nat.div_lt_iff_lt_mul (pow_pos base_pos k)).mp (Nat.lt_succ_of_le h₁)
        rw [pow_succ,← mul_assoc]
        exact Nat.mul_le_mul_right _ h₂.le
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le base)
    rw [sum_mul]
    calc
      _ ≤ ∑ _i ∈ range n,L*(R+1)*base^(n-1) := by
        apply sum_le_sum
        intro i hi
        have ha := hj i hi
        rw [mem_range] at hi
        have ht := Nat.mul_le_mul (Nat.mul_le_mul_right (base^i) (hf i hi))
          (low (n-1-i) (by omega))
        unfold u
        rw [mul_assoc (f i * _)]
        apply ht.trans
        rw [show base^(n-1) = base^i*base^(n-1-i) by rw [← pow_add,ha]]
        ring_nf
        exact le_rfl
      _ = n*L*(R+1)*base^(n-1) := by simp;ring
      _ < _ := by rw [mul_comm (base^(n-1))];exact Nat.mul_lt_mul_of_pos_right hh (pow_pos base_pos _)
  have hv : (∑ i ∈ range n,v i) < base := by
    apply lt_of_le_of_lt _ ((Nat.mul_le_mul_left (n*L) (Nat.le_succ R)).trans_lt hh)
    calc
      _ ≤ ∑ _i ∈ range n,L*R := by
        apply sum_le_sum
        intro i hi
        rw [mem_range] at hi
        exact Nat.mul_le_mul (hf _ hi) (hg _ (by omega))
      _ = _ := by simp;ring
  exact (congrArg (fun a => slot a (n-1)) hw).trans (slot_split hu hv)

end Polygonal456.Digits
end

section
/-! Each digit carries one independent integral center and two tolerances.
A norm bound propagates through all levels of the count. -/

namespace Polygonal456.Sky
open Polygonal345 Plane Grid Route Move State Caps Digits Finset

structure Ray where
  q : V
  f : ℕ
  g : ℕ
  w : ℕ

namespace Ray
open scoped Classical

def next (z : Ray) (m : Move) : Ray := ⟨(turn m).act z.q,3*z.f,3*z.g,z.w⟩
def pass (z : Ray) (s : State) := Fog z.q z.f z.g s
noncomputable def val (z : Ray) (k : ℕ) (s : State) := z.w*branches k s z.q z.f z.g

def Safe (z : Ray) (k : ℕ) :=
  9^k*Q z.q.x z.q.b z.q.y ≤ 100000000^2 ∧
  3^k*z.f ≤ 100000000 ∧ 3^k*z.g ≤ 100000000 ∧ z.w ≤ 1100 ∧ k ≤ 7

variable {z : Ray} {k : ℕ}

lemma Safe.move (h : z.Safe (k+1)) (m : Move) : (z.next m).Safe k := by
  have ht : Q (z.next m).q.x (z.next m).q.b (z.next m).q.y = 9*Q z.q.x z.q.b z.q.y := by
    cases m <;> simp only [next,turn,mat,M.act,V.dot,Q] <;> ring
  obtain ⟨ha,hb,hc,hd,he⟩ := h
  rw [pow_succ,mul_assoc] at ha hb hc
  rw [Safe,ht]
  exact ⟨ha,hb,hc,hd,by omega⟩

lemma Safe.limits (h : z.Safe k) :
    (-100000000 ≤ z.q.x ∧ z.q.x ≤ 100000000) ∧
    (-100000000 ≤ z.q.b ∧ z.q.b ≤ 100000000) ∧
    (-100000000 ≤ z.q.y ∧ z.q.y ≤ 100000000) ∧ z.f ≤ 100000000 ∧ z.g ≤ 100000000 := by
  have hp : 1 ≤ (9:ℤ)^k := one_le_pow₀ (by decide)
  have hh : Q z.q.x z.q.b z.q.y ≤ 100000000^2 :=
    (le_mul_of_one_le_left (by unfold Q;positivity) hp).trans h.1
  unfold Q at hh
  have hu (a : ℤ) (ha : a^2 ≤ 100000000^2) :
      -100000000 ≤ a ∧ a ≤ 100000000 :=
    abs_le.mp (by simpa using sq_le_sq.mp ha)
  have hv := sq_nonneg z.q.x
  have hb := sq_nonneg z.q.b
  have hy := sq_nonneg z.q.y
  exact ⟨hu _ (by linarith),hu _ (by linarith),hu _ (by linarith),
    (Nat.le_mul_of_pos_left _ (by positivity)).trans h.2.1,
    (Nat.le_mul_of_pos_left _ (by positivity)).trans h.2.2.1⟩

lemma Safe.val_le (h : z.Safe k) (s : State) : z.val k s ≤ 1100*3^7 :=
  Nat.mul_le_mul h.2.2.2.1 ((branches_le ..).trans (Nat.pow_le_pow_right (by decide) h.2.2.2.2))

lemma val_step (z : Ray) (k : ℕ) (s : State) :
    z.val (k+1) s = if z.pass s then
      (z.next Z).val k (advance s Z) + (z.next U).val k (advance s U) +
        (z.next W).val k (advance s W) else 0 := by
  classical
  simp only [val,branches,next,pass,Nat.cast_mul,Nat.cast_ofNat,mul_ite,mul_zero,mul_add]

end Ray
end Polygonal456.Sky
end

section
/-! The coordinate update in parallel. The constant bias makes every
digit of every component nonnegative. -/

namespace Polygonal456.Sky
open Polygonal345 Plane Grid Route Move State Digits

structure Code where
  x : ℕ
  b : ℕ
  y : ℕ
  f : ℕ
  g : ℕ
  w : ℕ

def enc (v : ℤ) := (bias+v).toNat
def unit (n : ℕ) := pack n (fun _ => 1)

def encode (n : ℕ) (z : ℕ → Ray) : Code :=
  ⟨pack n (fun i => enc (z i).q.x),pack n (fun i => enc (z i).q.b),pack n (fun i => enc (z i).q.y),
   pack n (fun i => (z i).f),pack n (fun i => (z i).g),pack n (fun i => (z i).w)⟩

def Code.flow (u : ℕ) (c : Code) (m : Move) : Code :=
  let p := bias*u
  match m with
  | Z => ⟨3*c.x-2*p,c.b+4*c.y-4*p,c.y+2*p-2*c.b,3*c.f,3*c.g,c.w⟩
  | U => ⟨6*c.y-(3*c.b+2*p),c.x+4*p-(2*c.b+2*c.y),c.x+c.b+c.y-2*p,3*c.f,3*c.g,c.w⟩
  | W => ⟨3*c.b+4*p-6*c.y,6*p-(c.x+2*c.b+2*c.y),c.b+c.y-c.x,3*c.f,3*c.g,c.w⟩

variable {n k : ℕ} {z : ℕ → Ray}

lemma flow_eq (hs : ∀ i, i < n → (z i).Safe (k+1)) (m : Move) :
    Code.flow (unit n) (encode n z) m = encode n (fun i => (z i).next m) := by
  cases m <;>
    simp only [Code.flow,unit,encode,Ray.next,turn,mat,M.act,V.dot,Code.mk.injEq,
      mul_pack,pack_add,and_true]
  all_goals
    refine ⟨?_,?_,?_⟩
    all_goals
      rw [pack_sub]
      · apply pack_congr
        intro i hi
        have := (hs i hi).limits
        simp only [enc,bias] 
        omega
      · intro i hi
        have := (hs i hi).limits
        simp only [enc,bias]
        omega

end Polygonal456.Sky
end

section
/-! All six tests and the four Boolean combinations defining the
admissible sectors, with one test in each digit. -/

namespace Polygonal456.Sky
open Polygonal345 Plane Grid Route Move State Digits
open scoped Classical

structure Quad where
  a : ℕ
  c : ℕ
  b : ℕ
  d : ℕ

def Quad.get (v : Quad) : State → ℕ
  | A => v.a
  | C => v.c
  | B => v.b
  | D => v.d

def gates (u : ℕ) (z : Code) : Quad :=
  let p := permit (z.x+z.b+z.f+half*u-2*(bias*u)) u
  let t := permit (z.x+z.f+half*u-z.b) u
  let v := permit (z.x+3*z.b+z.g+half*u-4*(bias*u)) u
  let w := permit (z.x+z.g+(half+2*bias)*u-3*z.b) u
  let r := permit ((half+2*bias)*u+z.f-(z.x+z.b)) u
  let s := permit (z.b+half*u+z.f-z.x) u
  ⟨p ||| t,(v &&& w) ||| (r &&& s),(v &&& p) ||| (w &&& s),(w &&& t) ||| (v &&& r)⟩

variable {n k : ℕ} {z : ℕ → Ray}

lemma separated {u v : ℕ → ℕ} {P : ℕ → Prop}
    (h : ∀ i, i < n → v i ≤ u i ∧ u i-v i < base ∧ (half ≤ u i-v i ↔ P i)) :
    permit (pack n u-pack n v) (unit n) = flag n P := by
  rw [pack_sub (fun i hi => (h i hi).1),unit,permit_pack (fun i hi => (h i hi).2.1)]
  exact flag_congr fun i hi => (h i hi).2.2

lemma gate_eq (hs : ∀ i, i < n → (z i).Safe k) (s : State) :
    (gates (unit n) (encode n z)).get s = flag n (fun i => (z i).pass s) := by
  let t := encode n z
  let u := unit n
  have h₁ : permit (t.x+t.b+t.f+half*u-2*(bias*u)) u =
      flag n (fun i => -((z i).f:ℤ) ≤ (z i).q.x+(z i).q.b) := by
    simp only [t,u,unit,encode,mul_pack,pack_add]
    apply separated
    intro i hi
    have := (hs i hi).limits
    simp only [enc,bias,base,half];omega
  have h₂ : permit (t.x+t.f+half*u-t.b) u =
      flag n (fun i => -((z i).f:ℤ) ≤ (z i).q.x-(z i).q.b) := by
    simp only [t,u,unit,encode,mul_pack,pack_add]
    apply separated
    intro i hi
    have := (hs i hi).limits
    simp only [enc,bias,base,half];omega
  have h₃ : permit (t.x+3*t.b+t.g+half*u-4*(bias*u)) u =
      flag n (fun i => -((z i).g:ℤ) ≤ (z i).q.x+3*(z i).q.b) := by
    simp only [t,u,unit,encode,mul_pack,pack_add]
    apply separated
    intro i hi
    have := (hs i hi).limits
    simp only [enc,bias,base,half];omega
  have h₄ : permit (t.x+t.g+(half+2*bias)*u-3*t.b) u =
      flag n (fun i => -((z i).g:ℤ) ≤ (z i).q.x-3*(z i).q.b) := by
    simp only [t,u,unit,encode,mul_pack,pack_add]
    apply separated
    intro i hi
    have := (hs i hi).limits
    simp only [enc,bias,base,half];omega
  have h₅ : permit ((half+2*bias)*u+t.f-(t.x+t.b)) u =
      flag n (fun i => (z i).q.x+(z i).q.b ≤ (z i).f) := by
    simp only [t,u,unit,encode,mul_pack,pack_add]
    apply separated
    intro i hi
    have := (hs i hi).limits
    simp only [enc,bias,base,half];omega
  have h₆ : permit (t.b+half*u+t.f-t.x) u =
      flag n (fun i => (z i).q.x-(z i).q.b ≤ (z i).f) := by
    simp only [t,u,unit,encode,mul_pack,pack_add]
    apply separated
    intro i hi
    have := (hs i hi).limits
    simp only [enc,bias,base,half];omega
  change (gates u t).get s = _
  simp only [gates,h₁,h₂,h₃,h₄,h₅,h₆,flag_and,flag_or]
  cases s <;> rfl

end Polygonal456.Sky
end

section
/-! Parallel evaluation of the six or seven levels of word counts. -/

namespace Polygonal456.Sky
open Polygonal345 Plane Grid Route Move State Digits Caps
open scoped Classical

def Quad.join (u v w : Quad) : Quad :=
  ⟨u.a+v.d+w.b,u.c+v.b+w.d,u.d+v.a+w.c,u.b+v.c+w.a⟩

def Quad.trim (v t : Quad) : Quad :=
  ⟨v.a &&& mask t.a,v.c &&& mask t.c,v.b &&& mask t.b,v.d &&& mask t.d⟩

def tally (u : ℕ) (t : Code) : ℕ → Quad
  | 0 => Quad.trim ⟨t.w,t.w,t.w,t.w⟩ (gates u t)
  | k+1 => Quad.trim (Quad.join (tally u (Code.flow u t Z) k)
      (tally u (Code.flow u t U) k) (tally u (Code.flow u t W) k)) (gates u t)

lemma Quad.get_join (u v w : Quad) (s : State) :
    (u.join v w).get s = u.get (advance s Z) + v.get (advance s U) + w.get (advance s W) := by
  cases s <;> rfl

lemma Quad.get_trim (v t : Quad) (s : State) :
    (v.trim t).get s = v.get s &&& mask (t.get s) := by cases s <;> rfl

lemma tally_eq {n k : ℕ} {z : ℕ → Ray} (hs : ∀ i, i < n → (z i).Safe k) (s : State) :
    (tally (unit n) (encode n z) k).get s = pack n (fun i => (z i).val k s) := by
  induction k generalizing z s with
  | zero =>
    rw [tally,Quad.get_trim,gate_eq hs]
    have hu : Fits n (fun i => (z i).w) :=
      fun i hi => (hs i hi).2.2.2.1.trans_lt (by decide)
    have he (x : ℕ) : (Quad.mk x x x x).get s = x := by cases s <;> rfl
    rw [he]
    change pack n (fun i => (z i).w) &&& _ = _
    rw [mask_pack hu]
    apply pack_congr
    intro i _
    simp only [Ray.val,Ray.pass,branches,mul_ite,mul_one,mul_zero]
    split <;> (rename_i heq; simp [heq])
  | succ k ih =>
    let l := fun m i => ((z i).next m).val k (advance s m)
    have h (m : Move) (i : ℕ) (hi : i < n) := ((hs i hi).move m).val_le (advance s m)
    have ht : Fits n (fun i => l Z i + l U i + l W i) :=
      fun i hi => (Nat.add_le_add (Nat.add_le_add (h Z i hi) (h U i hi)) (h W i hi)).trans_lt
        (by decide)
    have he (m : Move) :
        (tally (unit n) (Code.flow (unit n) (encode n z) m) k).get (advance s m) =
          pack n (l m) := by
      rw [flow_eq hs]
      exact ih (fun i hi => (hs i hi).move m) _
    simp only [tally,Quad.get_trim,Quad.get_join,he,pack_add,gate_eq hs,mask_pack ht]
    exact pack_congr (fun i _ => ((z i).val_step k s).symm)

end Polygonal456.Sky
end

section
/-! Generate the input digits in order. -/

namespace Polygonal456.Sky
open Digits

def load (fLen : ℕ) (f : ℕ → ℕ) : ℕ :=
  match fLen with
  | 0 => 0
  | k+1 => load k f + (f k <<< (48*k))

def start (n : ℕ) (z : ℕ → Ray) : Code :=
  ⟨load n (fun i => enc (z i).q.x),load n (fun i => enc (z i).q.b),load n (fun i => enc (z i).q.y),
   load n (fun i => (z i).f),load n (fun i => (z i).g),load n (fun i => (z i).w)⟩

def run (n k : ℕ) (z : ℕ → Ray) := tally (load n (fun _ => 1)) (start n z) k

variable {n k : ℕ} {z : ℕ → Ray}

lemma load_eq (n : ℕ) (f : ℕ → ℕ) : load n f = pack n f := by
  induction n with
  | zero => rw [load,pack_zero]
  | succ n ih => rw [load,ih,pack_succ,Nat.shiftLeft_eq,pow_mul];rfl

lemma run_eq (hs : ∀ i, i < n → (z i).Safe k) (_hn : n ≤ 50000) (s : Route.State) :
    (run n k z).get s = pack n (fun i => (z i).val k s) := by
  simp only [run,start,load_eq]
  exact tally_eq hs s

end Polygonal456.Sky
end

section
/-! Assemble two arrays for the reflected centers. One array carries
the volume weights and the other is in reverse order. -/

namespace Polygonal456.Sky
open Polygonal345 Plane Grid Route Move State Digits Finset

abbrev Tile.OK (d : Tile) (m r : ℕ) :=
  d.f.sqLen (2*m) (2*d.i+1) (2*d.j+1) ≤ 100000000 ∧ d.pad m r ≤ 10000 ∧ d.wt m ≤ 1100

def Tile.ray (d : Tile) (m r : ℕ) (x b : Bool) (w : ℕ) : Ray :=
  ⟨d.q m (x,b,false),slack (d.pad m r),2*d.pad m r,w⟩

def lower (n m r : ℕ) (d : ℕ → Tile) (x : Bool) (a : ℕ) : Ray :=
  (d (n-1-a)).ray m r x true 1

def upper (m r : ℕ) (d : ℕ → Tile) (x : Bool) (a : ℕ) : Ray :=
  (d a).ray m r x false ((d a).wt m)

def totalDot (n : ℕ) (p q : Quad) :=
  dot n p.a q.a+dot n p.c q.c+dot n p.b q.d+dot n p.d q.b

def orient (n m r i j : ℕ) (d : ℕ → Tile) (x : Bool) :=
  totalDot n (run n j (upper m r d x)) (run n i (lower n m r d x))

def area (n m r i j : ℕ) (d : ℕ → Tile) (x : Bool) :=
  orient n m r i j d x + orient n m r j i d x

variable {n m r i j k w : ℕ} {d : ℕ → Tile} {t : Tile}

lemma Tile.OK.safe (h : t.OK m r) (hk : k ≤ 7) (x b : Bool) (hw : w ≤ 1100) :
    (t.ray m r x b w).Safe k := by
  have hn : Q (t.q m (x,b,false)).x (t.q m (x,b,false)).b (t.q m (x,b,false)).y ≤ 100000000 := by
    have hh := grid_norm t.f (x,b,false) (2*m) (2*t.i+1) (2*t.j+1)
    rw [vec_norm] at hh
    exact_mod_cast (hh.trans_le (show (t.f.sqLen (2*m) (2*t.i+1) (2*t.j+1):ℝ) ≤ 100000000
      by exact_mod_cast h.1))
  have hf : slack (t.pad m r) ≤ 12000 := by
    have := h.2.1
    unfold slack ceilQ;omega
  refine ⟨?_,?_,?_,hw,hk⟩
  · exact (mul_le_mul_of_nonneg_left hn (show 0 ≤ (9:ℤ)^k by positivity)).trans
      ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 9) hk)
        (by decide)).trans (by decide))
  · exact (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hk) hf).trans (by decide)
  · exact (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hk)
      (Nat.mul_le_mul_left 2 h.2.1)).trans (by decide)

lemma lower_safe (hd : ∀ a, a < n → (d a).OK m r) (hi : i ≤ 7) (x : Bool)
    (a : ℕ) (ha : a < n) : (lower n m r d x a).Safe i :=
  (hd _ (show n-1-a < n by omega)).safe hi _ _ (by decide : 1 ≤ 1100)

lemma upper_safe (hd : ∀ a, a < n → (d a).OK m r) (hi : i ≤ 7) (x : Bool)
    (a : ℕ) (ha : a < n) : (upper m r d x a).Safe i :=
  (hd a ha).safe hi _ _ (hd a ha).2.2

lemma orient_eq (hd : ∀ a, a < n → (d a).OK m r) (hn : n ≤ 50000)
    (hi : i ≤ 7) (hj : j ≤ 7) (x : Bool) :
    orient n m r i j d x = ∑ a ∈ range n,(d a).wt m*(d a).price m r i j (x,false,false) := by
  let U := upper m r d x
  let L := lower n m r d x
  let u := run n j U
  let v := run n i L
  have eq (s : State) : dot n (u.get s) (v.get (swap s)) =
      ∑ a ∈ range n,(U a).val j s * (L (n-1-a)).val i (swap s) := by
    unfold u v U L
    rw [run_eq (upper_safe hd hj x) hn,run_eq (lower_safe hd hi x) hn]
    apply dot_pack (L:=1100*3^7) (R:=3^7)
    · exact fun a ha => (upper_safe hd hj x a ha).val_le s
    · intro a _
      change 1*branches i (swap s) _ _ _ ≤ _
      rw [one_mul]
      exact (branches_le ..).trans (Nat.pow_le_pow_right (by decide) hi)
    · decide
    · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn)) (by decide)
  have he : orient n m r i j d x = ∑ s ∈ states,dot n (u.get s) (v.get (swap s)) := by
    rw [state_sum];rfl
  rw [he]
  simp_rw [eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  have hrev : n-1-(n-1-a) = a := by rw [mem_range] at ha;omega
  simp only [U,L,upper,lower,hrev,Tile.ray,Ray.val,one_mul,Tile.price,pairs,mul_sum,
    Tile.q_K,Tile.base,Nat.cast_mul,Nat.cast_ofNat]
  apply sum_congr rfl
  intro s _
  ring

lemma area_eq (hd : ∀ a, a < n → (d a).OK m r) (hn : n ≤ 50000)
    (hi : i ≤ 7) (hj : j ≤ 7) (x : Bool) :
    area n m r i j d x = ∑ a ∈ range n,(d a).entry m r i j x := by
  rw [area,orient_eq hd hn hi hj,orient_eq hd hn hj hi]
  simp only [Tile.entry,mul_add,sum_add_distrib]

end Polygonal456.Sky
end

section
/-! Verify the pointwise ceiling on a block of fan sizes, including
the reflected direction. -/

namespace Polygonal456.Sky
open Polygonal345 Plane Grid Route Move State Digits Finset

def below (u A B : ℕ) := permit (half*u+B-A) u == u

def within (n h M : ℕ) (z : ℕ → Ray) :=
  let v := run n h z
  let c (a : ℕ) := below (load n (fun _ => 1)) a (M*(start n z).w)
  c v.a && c v.c && c v.b && c v.d

def uniformTest (n m r h M : ℕ) (d : ℕ → Tile) (x : Bool) :=
  within n h M (upper m r d x) && within n h M (lower n m r d x)

variable {n m r h M : ℕ} {d : ℕ → Tile} {z : ℕ → Ray}

lemma below_iff {f g : ℕ → ℕ} (hf : ∀ i, i < n → f i < half)
    (hg : ∀ i, i < n → g i < half)
    (ht : below (unit n) (pack n f) (pack n g) = true) {a} (ha : a < n) : f a ≤ g a := by
  rw [below,beq_iff_eq] at ht
  have ht' : permit (half*unit n+pack n g-pack n f) (unit n) = flag n (fun i => f i ≤ g i) := by
    unfold unit
    rw [mul_pack,pack_add]
    apply separated
    intro i hi
    have := hf i hi
    have := hg i hi
    unfold base half at *
    omega
  rw [ht',flag,unit] at ht
  have he := congrArg (fun k => slot k a) ht
  rw [slot_pack (bools n (fun i => f i ≤ g i)) ha,
    slot_pack (n:=n) (f:=fun _ => 1) (fun _ _ => show 1 < base by decide) ha] at he
  split at he
  · assumption
  · contradiction

lemma within_bound (hs : ∀ i, i < n → (z i).Safe h)
    (hn : n ≤ 50000) (hm : M ≤ 1100) (ht : within n h M z = true)
    (s : State) {a} (ha : a < n) : (z a).val h s ≤ M*(z a).w := by
  have hb : below (load n (fun _ => 1)) ((run n h z).get s) (M*(start n z).w) = true := by
    simp only [within,Bool.and_eq_true] at ht
    cases s
    · exact ht.1.1.1
    · exact ht.1.1.2
    · exact ht.1.2
    · exact ht.2
  rw [run_eq hs hn] at hb
  simp only [start,load_eq,mul_pack] at hb
  exact below_iff (f:=fun i => (z i).val h s) (g:=fun i => M*(z i).w)
    (fun i hi => ((hs i hi).val_le s).trans_lt (by decide))
    (fun i hi => (Nat.mul_le_mul hm (hs i hi).2.2.2.1).trans_lt (by decide)) hb ha

lemma uniform_ok (hd : ∀ a, a < n → (d a).OK m r) (hn : n ≤ 50000)
    (hh : h ≤ 7) (hm : M ≤ 1100) {x : Bool} (ht : uniformTest n m r h M d x = true)
    {a} (ha : a < n) : (d a).ceiling m r h M x := by
  rw [uniformTest,Bool.and_eq_true] at ht
  intro s
  have h₁ := within_bound (upper_safe hd hh x) hn hm ht.1 s ha
  have h₂ := within_bound (lower_safe hd hh x) hn hm ht.2 s (show n-1-a < n by omega)
  simp only [upper,lower,show n-1-(n-1-a)=a by omega,Ray.val,Tile.ray,Tile.q_K,
    one_mul,mul_one,Nat.cast_mul,Nat.cast_ofNat] at h₁ h₂
  exact ⟨Nat.le_of_mul_le_mul_left (h₁.trans_eq (mul_comm ..)) (Nat.succ_pos _),h₂⟩

end Polygonal456.Sky
end

section
/-! Face-by-face certificates for the angular means and the uniform
bound on the number of continuations. -/

noncomputable section
namespace Polygonal456.Sky
open Polygonal345 Plane Grid Route Caps Digits Finset Face
open scoped Classical

def rowsOK (m r : ℕ) (f : Face) : ℕ → Bool
  | 0 => true
  | n+1 => rowsOK m r f n && decide ((board m f n).OK m r)

def recorded (m r i j : ℕ) (f : Face) (x : Bool) (D : ℕ) :=
  (∑ k ∈ range (m*m),(board m f k).entry m r i j x) ≤ D

def checkedMax (m r h M : ℕ) (f : Face) (x : Bool) :=
  ∀ a, a < m*m → (board m f a).ceiling m r h M x

def Mean (m r i j D : ℕ) :=
  0 < m ∧ value m r i j*2*3283 ≤ D*(10000*(2*m)^2*massUnit)

def Width (r h M : ℕ) := ∀ n, ¬Has n → Uniform n h M (cut r)

variable {m n i j r h M D a b c d e g : ℕ} {f : Face} {x : Bool}

lemma board_ok (hh : rowsOK m r f n = true) : ∀ a, a < n → (board m f a).OK m r := by
  induction n with
  | zero => intros;omega
  | succ n ih =>
    rw [rowsOK,Bool.and_eq_true,decide_eq_true_eq] at hh
    intro a ha
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ha) with hl|rfl
    · exact ih hh.1 a hl
    · exact hh.2

lemma record (ho : rowsOK m r f (m*m) = true) (hm : m*m ≤ 50000) (hi : i ≤ 7) (hj : j ≤ 7)
    (ht : area (m*m) m r i j (board m f) x = D) : recorded m r i j f x D :=
  (area_eq (board_ok ho) hm hi hj x).symm.le.trans ht.le

lemma checkMax (ho : rowsOK m r f (m*m) = true) (hm : m*m ≤ 50000) (hi : h ≤ 7)
    (hj : M ≤ 1100) (ht : uniformTest (m*m) m r h M (board m f) x = true) :
    checkedMax m r h M f x := fun _ h' => uniform_ok (board_ok ho) hm hi hj ht h'

lemma mean_sum (hm : 0 < m)
    (ha : recorded m r i j X false a) (hb : recorded m r i j X true b)
    (hc : recorded m r i j B false c) (hd : recorded m r i j B true d)
    (he : recorded m r i j Y false e) (hg : recorded m r i j Y true g)
    (hh : (a+b+c+d+e+g)*2*3283 ≤ D*(10000*(2*m)^2*massUnit)) : Mean m r i j D := by
  refine ⟨hm,le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)) hh⟩
  unfold recorded at *
  simp only [value,faces,Fintype.sum_bool,sum_insert (by decide : X ∉ ({B,Y} : Finset Face)),
    sum_insert (by decide : B ∉ ({Y} : Finset Face)),sum_singleton]
  omega

lemma Mean.quota (ht : Mean m r i j D) (hn : ¬Has n) : Quota n i j (cut r) D := by
  apply integrated hn ht.1
  have hu : 0 < (massUnit:ℝ) := by exact_mod_cast (by decide : 0 < massUnit)
  have hm := ht.1
  rw [coeff,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  rw [mul_comm 3283,mul_comm 2]
  exact_mod_cast ht.2

lemma width_all (hm : 0 < m)
    (ha : checkedMax m r h M X false) (hb : checkedMax m r h M X true)
    (hc : checkedMax m r h M B false) (hd : checkedMax m r h M B true)
    (he : checkedMax m r h M Y false) (hg : checkedMax m r h M Y true) :
    Width r h M := by
  intro n hn s u hu
  obtain ⟨f,_,x,_,k,hk,b,_,y,_,ht⟩ := board_cover hm hu
  have hh : checkedMax m r h M f x := by cases f <;> cases x <;> assumption
  exact ((ht.close r n).front_le hn h s).trans ((hh k (mem_range.mp hk)).bound s b y)

end Polygonal456.Sky
end
end

section
namespace Polygonal456.PlaneTest.Packet
open Wire

def list89 : List Packet := [
  ⟨⟨⟨89,0,34,0x580a0838313756080b094b5805050a25380e0d81a567cdb289e505905041c1422540704061e590a0a0525380df381a568364e766505522144a3c000f202321e155222424a5384a08891ed741d0a41e754240a253b59032625271e54242222a537adfb759c67761e9a5c0571934510701241b181ae1572b192b653849f8891ed8c2305c1e7562b2932535843292a284b56192b196537ae05759c688de265dc04c290f214f513a2b282a1e51263d431db80ddf639f6855eea66084e3d3b3d4c0b3c3f3c3e4b5043292620b83ddd699c67cd6a9be084d260e480208532427254b5329433d1db71dfd819f68cd3a8fe084f433318214e164142401e523d262920b74de7879c68952e766085047442c5846174546444b4e2a4a2520b74e19879c676ed289e08524a2c1f320e50484b491e4f25472a20b83e23699c68369664608512a10363c1336282b291e4c47254a1db71e03819f6736c67060853252b2c274b322724264b4d4a2a471db80e21639f67ae1259e083f234c4928174c2122204b45414e0b5db7360f90a0e8ad5e95e203d4e4935131f3b4c4f4d4b470b234160b7c623969c67ce969be083e41463528422d434042e146230b4e60b7120a9e211831c4892533c0b273e303a1d090a08e1444e41235db8621e981e18726ca11f3434f250d012b424d4e4c1e4a1a3e06a0b8b619789c6896d276608413e4025511d4f3c3f3de149064f1aa0b8f1f6622118323c89253421a461c212e20181b191e4b4f063e9db885e566a0e8765aa062040065402553c1c040705e1483e1a4f9db8c2128c1e18b2b4951f34750173a4254275251534b3d49210960b8b5e7789c676d2e89e0845210e582d47492320224b3f0950495db8861b66a0e78da65fe20464947351805134b484ae13e50092160b8f20a622117d1c47725344093c3c44120a0b080ae13c2149505db8c1ee8c1e17514c6b1f34b1b1915003312191a181e425246079db735f190a0e756a26a6204946472833071a444745e141071b52a0b711f69e2117d23c772534a52204d1e26295053511e431b0746a0b7c5dd969c68356a646084807181d2a5244050604e14046521b9db861e2981e1791945f1f337354b24564a02373436b4353237025b77b9ee891ab811947d24d3537531e385348353634b4370235325b784a12771ab8126c7d24d363254201f0f093033311e363502376238262184a567d53a88620340249222e061b0003011e343732356238b61596a0e775829a5d83b3a2a2f0c2559383b39b43a3b2d0d9b77ba12891ab7f26c8324d392d2b3e2b4d282f2c2e4b390d3a3ba23825df84a5682ec677e203a3b1924553407393a38b43b3a0d2d9b7849ee771ab7f1948324d380d360c240c350f0c0e4b382d3b3aa238b5eb96a0e88e7e65dd82f15173c22293f171416b42e1639289e77721c622177e1e8621c92d391631434c2c3b383a4b2d281516a237de217ba5682d3a77e202e165535213023141715b42f1528399e7712046e2178a158861c92c283710430d312a292b4b2c3916159c383e1987a567ed6a83dc0331d1d240c10041f1c1eb431361e275e7771e462217822189e1c9311e33364e27451c1f1db433271d365e7711fc6e217762a87a1c9323620252f490c3437351e321d271e6237dddf7ba567d6c68862030274b222f320e2526241e301e361d5c383de787a56816967c5c024543d2c301c475554551e24534d30253856058a9c6775e29a5c0264d2d440c23064f4c4e4b253054531db8e6037e9f68cec68fe0825532e19053d335152504b2654304d1db7f5df9c9f67adee59e08273039511c36213231331e274d53541c37c61978a568156a7c5c0282c224943432e2e2d2f4b284c51561c37c5e778a567ee9683dc02a51272c4b043d5350521e29562c4c1db8e5fd7e9f67353a70608294c22200716374e4d4f1e2a2c56511db7f6219c9f685612a66082b560e0e5555055657574b2b514c2c253855fb8a9c688e1e65dc01b4b501941312a494a481e1a4257179db8ce0f6fa0e7555e6a62019575504341458575656e119174b42a537ba08771ed8c1d05c1e71a423d0a2e28194043411e1b4b17579db77e1b99a0e875a6a0620181731432f450b151614e11857424b9c3789ec7124d7e278861b71410435738114a121113e1142f2e182238da0c9b1ed7a1b8921b7162e244b1915002c2f2db41518102f1e78f1fc922178a2a8861c9152f02331348462d2e2cb41610182e1e7891e49e2177e218621c9171838350d442b1a191be1172e2f101c387a148f24d7e188861b7233f56463338183d3e3c4b2155451c5db8cdf16fa0e8aea295e2021452d013c3e104744464b231c3f555db77de599a0e78e5a5fe20225521573c2108545554e1223f1c456537b9f8771ed74230a41e7201c3f3d001b111e1d1fe12045553f5c378a147124d821887a1b71c2023292d4f4b222123e11c3331131c3879ec8f24d822787a1b71e31054c0c5025333032b41d1320331e78f20492217761587a1c91d331e380c0a1e313230b41e2013311e78921c9e217821e89e1c91f130e54170922111210e11f3133202238d9f49b1ed862486e1b71014422357414d161517e11012111f223729f4651ed7a248921b712113f41013f40131012b4111f14121b7892006e1b7802008025911124d1849181f101311b412141f111b777200921b78020080259131f4d43281a2f1d1e1ce11311121422372a0c651ed861b86e1b7030e4e3f1357390c0f0db401340f045e7861e074247862c0921f9010f42530a2c4e0d0e0cb403040e345e77a1e08c2477a2c06e1f902342a2d2a02303635371e020e040f62374deb69a0e7767e9a5d800044956432d340605071e000f340e5c374dfb69a3e7f61e825a8074826252020524a494be1064059009db7a21e681e17926c5f1f30559080f5640155858591e05004840a537f60d7ea56835b27665006400e3d0b3914424143e1074800599db741ee741e18b14c951f304001c3a2c19510201031e045940489c38b60596a3e7f5e2825a80b3c061939353e3e3d3fe10958440c5db7a1e2681e187194a11f30944483a4f2a38464547e10b0c3c585db74212741e1752b46b1f30a580a4d5324415959584b0a3c0c446537f5f37ea567ce4e89e50080c2a02422f260e0d0f4b0844583c5c38b5fb96a3e80e1e7dda80f014147485601030002b40e0338089e786220742477a1406e1f90d384c083c3b0d3a393b4b0d080103a2374e1569a0e88d8265dd80e032a0f140355010200b40f0108389e77a2208c24786140921f90c08541e311e570a090b4b0c3803019c374e0569a3e80de27dda8⟩, [⟨1,0x14541045545504501404451⟩,⟨2,0x3102113023210333220201⟩,⟨4,0xf0a070e0800030f0e0d0f⟩,⟨8,0x300ee0074005d00df00be⟩,⟨16,0x3ff0000ea36000095dd⟩,⟨32,0x37eb7ad⟩,⟨64,0x2a35fdf⟩,⟨32,0x3d7fbbd4⟩,⟨16,0x1ce0000c0a2000091dc⟩,⟨8,0x3000f008b009f00dc008d⟩,⟨4,0x9070a05000902010d0e0f⟩,⟨2,0x3201223011120333010102⟩,⟨1,0x1014510010051054151104⟩], [⟨1,0x15555454544555455555454⟩,⟨2,0x3333333333333333333333⟩,⟨4,0xf0f000f000f0000000f0f⟩,⟨8,0x300ff00f000ff00f000ff⟩,⟨16,0x3ff0000fcff0000f3ff⟩,⟨32,0x3ffffff⟩,⟨64,0x3000c00⟩,⟨32,0xffffcff⟩,⟨16,0x3ff0000fcf00000f3ff⟩,⟨8,0x3000f0000000f00000000⟩,⟨4,0xf0f000f000f0000000000⟩,⟨2,0x31212122100201001212⟩,⟨1,0x5500101011000100000101⟩],
    (fun | .Z => [⟨1,0x5555555555555555555555⟩,⟨2,0x333333333333333333333⟩] | .U => [⟨1,0x14555555555555555555555⟩] | .W => [⟨1,0x11000000000000000000000⟩,⟨2,0x333333333333333333333⟩])⟩,[⟨1,0x15444444444444444444444⟩,⟨2,0x3333333333333333333333⟩,⟨4,0xf000f0f000f0000000f0f⟩,⟨8,0x300ff00ff00f000ff00ff⟩,⟨16,0x3ff0000fff00000ffff⟩,⟨32,0x3ffffff⟩,⟨64,0xf0000⟩,⟨32,0x3fffff0⟩,⟨16,0x30f0000f0f00000ffff⟩,⟨8,0x300ff000f0000000f0000⟩,⟨4,0xf00000f000f0000000000⟩,⟨2,0x221111111122121221111⟩,⟨1,0x5444444444444444444444⟩],4,51,0⟩,
  ⟨⟨⟨97,0,22,0x5e45272a3d015f4744461b603245321f5825d9609da80da6a66105f3244151260603033311b614532451f5705f1849da8cd1682610603a4e34026115383b394e5e3a35351f57060f849da736ea7de106135271a6000123734364e5f353a3a1f582627609da7f65a59e105c281d26524b222a292bb15c2323281f58da189b22b7a170921bf5d23163634165a212220b15d2828231f58d9e89b22b862906e1bf540a334d543a3d080b09e45a5717552317ea229b1dd79254a71f556171b2b4e5c0e151614e45b550a572318da0e7d1dd8d2cc6b1f5555718485f2706555654e4580a55171d1789e28f23d772b4651f557550b534a0538575456e45917570a1d187a1e7123d7714c651f5585923360240025b585ae45558131d1d1879e27123d892b49b1f55a131730532f08111210e4541d59582318d9f27d1dd73134951f559580b351021055a595be457591d131d178a1e8f23d8914c9b1f55b1d605f2e32501f1c1ee4561358592317e9de9b1dd871ac591f5500e1f042b0f0f0c0f0de45052511b231741ec68201762789e1d152513e0d000d51535052e4511b0e521d18f200621d180200802615152365b1b523e505351e4520e1b511d1712009e1d18020080261531b5b2326541d191a18e45351520e23174214682018a188621d13f42484a111b4c404341e449092a385a1831fc7a1d18c218a42313d2a1a14331226282b29b14b3842095c572a04951cb782787424f3e09531b38462b0b080a1b4a42382a6557c61190a2274e06a66283c382250204f473a393b4e482a09425c58261f90a528356a95dc8432138290a385d232022b14e3f16379c58aa14651cb7c2186824f41162e340c1a311417151b4d37213fa558860178a228ce665e628423f590d2e29213d3e3ce44f2137169a17d204861d18c1e8a4231403752061a471a3536344e4c163f219c5885e784a52876ba89dc834272960164c482526244e3061024025586df5819c27558e9bdc836023d04123c4d0003014e314027611c58cdf575a0a8d6ae9be10356101044815366061604e322740021f57ddd99f9da7f5a659e10374006123125014241434e330261271c577e197ba528754689dc84b29452b523e2c2b282ab13d114f445c58a9ec651cb841e89824f494f312f0424194d4e4ce43f4429115a17d1fc861d1742185c2314a11025c1123111310124e3e29444f655885ff78a227359aa1e2848442f3c0e3d574645471b3c4f11295c58861984a5278d46765c84f49524a13062a4b484ae442221e339a1832047a1d1741e85c2314d1e2c173b51431c1f1d4e41334922a557c5ef90a228b5fa59e284e22391b0c5b40202321b14349331e9c5729fc951cb881888c24f4c3319032b10463132301b401e22499c5825e190a527ce966a5c830261d0f0e36302427251b34035f4c25580e138d9c276e42a05c8325f201929095b5f5e5e1b354c26031f58fe0f7b9da8ceea8261031035348152b1c0102001b36264c5f1c57ade399a0a76e4258610334c12052a584b4e4d4f1b375f03261c57de1f6fa527cd6a6a5c84448153b2b2d2f4a494b1b385e052f1c577de77ba5278eba765c846050e2214453b0704061b392f485e1c58ce0b75a0a72d5264610455e1d0d30340b5e5f5f1b3a482f051f57de279f9da80e5aa6610472f3356061c352d2e2c1b3b055e4825586e0b819c28ae72645c8383c2d475817273e3d3f4e4407602d1c57dde16fa528369695dc83a6012085026546160614e452d3c071f58fdf17b9da735167de10390758471c4a160506044e463c2d601c57ae1d99a0a895bea7e103b2d1e20083b142f2c2e4e4760073c25580ded8d9c2895be5fdc827344f2c4537563635374e26302520a557960b7e9c2756729bdc82525004e581e25272426e425203430a61802008020172200aa20126304c3d512a373231331b27342025a557f5ed729c276dbea05c824200136304309222123b124253034a5587a088f1cb761d09e1bf20244a47064d39262527b120434e5d255789f8711cb762309e1bf224e2927503f2d4c4f4db1215d24431c58da046b1cb882788c24f214336421f1449414240b122245d4e1c5759ec9b1cb7c1e86824f235d5b405e221e5c5c5db1234e43241f572a186522b861706e1bf2f4746543a33594546441b2d2e3b2b655795f57e9c28ad8e645c82d3b0a22364e32393a384e2f2b472e6557f613729c2896425fdc82e2e5c21322e442c2f2de42e472b3b66180200802018e200562012c2b010c0c1342292a28b12c3b2e47655879f88f1cb8a230621bf285c403f3b18415d5d5cb1284b3d2c1f5729e86522b7a290921bf2a3d4e4e075d283f3c3eb1292c5c4b1c58d9fc6b1cb781887424f294b1f4c3f4955494a48b12a5c2c3d1c575a149b1cb842189824f2b2c04601104132e2d2fb12b3d4b5c25578a08711cb8a1d0621bf0b12015f33111b101311b112543e0ca3d7d21e861a77b2b48f1cb093e000f5f282e3c3f3d1b110c1254a5583def6fa2274dfaa66280a545753315003565557e413120c3ea31819de651dd791aca71f5080c0a5c0239340e0d0f4e103e5412a3d89e15999c27d63695db00e50324f121f4f525153e40e060810a318c21498201761889e1d10c08355453484a0a090b4e0d105006a3d765eb669c27d5ca95db00f0626323d4218040705b10f501008a5584a108922b741a0a421f0d1033331d19231211131b0c080650a3d736096c9c278e7e885b0135a3d25390233585b59e40a0b4a0da3172a0e831dd732cc951f5114a1d441a315c484b494e090d5a0ba5577e0187a2273666a1e28120b5c160c5f45090a08b10b5a0d4aa3d831e27a1a77b14c8f1cb100d125c3730290f0c0e1b084a0b5aa3d8cdf7939c278d82885b017563c58332024545755e41d411f18631729f2831dd8d1346b1f5151f0729115e4e1d1e1cb11f18564163d8321e7a1a7852b4711cb1641572732411f4340421b1e56181f65577dff87a228cd9a5e6281418191711033c1a191b4e1c1f415663d8ce09939c28767e77db019011932535353030002b11914531c655849f08922b8c2605c21f1b5328162b5a0d515250e41b1c01146318c1ec982018a278621d11814104e000e521615174e1a011c5363d735f76c9c28758277db01a1c3b054207071e1d1f1b1853140163d76615669c282e366a5b01f15081253350a171416b1154d5b1a63d7d1e2861a78514c711cb1d5b0800020b00595a58e4171a154d63181a22651dd87254591f51e4d27373d2c3a4f4c4e4e16151a5b65583e116fa228b60659e281c1a6000495604181b191b145b4d1563d89deb999c282dca6a5b003312d4f4e0c0c3330321b023619049c58561d66a0a76dbe586100119061919593f1b181ab101043136a557ba107722b8c1a05c21f023608440a55583437354e033104199c57360b8aa0a8d5529be1000045c484d0820060507e4001936319a1801f88026180230801a107391c04601d103b383a4e050f46005c5855e366a0a89642a7e1005462c560757174447451b0700390f5c5735f58aa0a72eae64610060f38214f44610d0e0cb1063900466557b9f07722b74260a421f04000f42240a5e020103e404460f395a18020880261801d0801a1⟩, [⟨1,0x1001104150454111501554401⟩,⟨2,0x302111003332031132021110⟩,⟨4,0xe070f030e05030304010e0d⟩,⟨8,0xfd00bc001100ef002d00b5⟩,⟨16,0xfffe00003ed7000045ff⟩,⟨32,0x3000000007d1ff32f⟩,⟨64,0xd7f4aede⟩,⟨32,0x200000000ed37533f⟩,⟨16,0x7d6e0000a7520000a67a⟩,⟨8,0xde00a00064008800160084⟩,⟨4,0xc0508010800000106030c0d⟩,⟨2,0x202010003322031032021110⟩,⟨1,0x1001104150454111501554401⟩], [⟨1,0x1555554554555455544455545⟩,⟨2,0x333333333333333333333333⟩,⟨4,0xf0f0f0f0f0f0f0f0f0f0f0f⟩,⟨8,0xff00ff00f000ff00ff00f0⟩,⟨16,0xffff000000ff0000ffff⟩,⟨32,0x300000000ffffffff⟩,⟨64,0xff000000⟩,⟨32,0x300000000ffffffff⟩,⟨16,0xffff000000ff0000f00f⟩,⟨8,0xff00ff000f0000000000f0⟩,⟨4,0xf0f000000000f0f00000000⟩,⟨2,0x330012012000201022211121⟩,⟨1,0x5001001000100011100010⟩],
    (fun | .Z => [⟨1,0x1455555555555555555555555⟩,⟨2,0x33333333333333333333333⟩] | .U => [⟨1,0x555555555555555555555555⟩] | .W => [⟨1,0x1100000000000000000000000⟩,⟨2,0x33333333333333333333333⟩])⟩,[⟨1,0x1544444444444444444444444⟩,⟨2,0x333333333333333333333333⟩,⟨4,0xf000f0f0f0f0f0f0f0f0f0f⟩,⟨8,0xff00ff00ff00ff00ff00ff⟩,⟨16,0xffff0000f0f00000ffff⟩,⟨32,0x300000000ffffffff⟩,⟨64,0xf0f0000⟩,⟨32,0xffffffff⟩,⟨16,0xffff0000f0f00000ff00⟩,⟨8,0xf000f000f000000ff00ff⟩,⟨4,0xf000f0f0f0f0f0f00000000⟩,⟨2,0x322211211222121212111111⟩,⟨1,0x44444444444444441441444⟩],4,22,0⟩]

set_option maxRecDepth 65535 in
theorem good89 : Good list89 := by
  unfold Good
  decide +kernel

end Polygonal456.PlaneTest.Packet
end

section
namespace Polygonal456.PlaneTest.Packet
open Wire

def list109 : List Packet := [
  ⟨⟨⟨109,0,33,0x6a1666101e6c6a1417151b6c19161926186df36fa5e7be2a916646b1933085e016d1b181a1b6d16191626177e078da5e85db2736646c2616433900572427254e6a26292926177df98da5e7a64e8ce646d290b581a6d5e2b282a4e6b29262626186e0d6fa5e845d66ee64680e022d5821670c0f0db16809090e26181a14832677b1888f25b69095d025f4c020b080ab1690e0e09261819ec83267852787125b6113060567693a111210b166641d65219711e692243762e47a237631d6060151b091f1c1eb16765136421989226622437e16462237606436050e0412666567b16413651d24974212982137426ca4237626508485f5223676466b1651d64132498c212682138c26c5c2376622264f642658202321b1612f6062219891da622438229c9e237646003221b4259626163b16062222f2498c1ee6821374194a4237672f47624347202d2e2cb1632262602197121a922438a11c862376562512c252b25606361b162602f22249741ee982138c1945c237553615612c243c3437354e5e503d532197ddd593a5e806de68e1c573d5e3d1a6a4a3f3c3e4e5f53365021989e257ba5e784fe80e1c54502d190649165251534e5c36533d24980e2199a2e765a6aae1c5653326a3d03185152504e5d3d50362498cdf181a2e8e6c662e1c505431644b0b395655574e58454f562497f5df66a2e7665aaae1c524f161a370a504d4e4c4e59565445219915ef5aa167e5fa92e64514537032362434744464e5a54564f2196d5ffa2a168659a7ae645356632b22631c5457554e5b4f45542497360f7ea2e8e53a62e1c5e321541166b033033311b5539585b21989ddb7ba5e87f027f61c5c5829414336515a595b1b545b32392498ce0f81a2e71d3a9d61c5f39564b5e02323b383a1b57325b582197de2b93a5e7fd229761c5d5b310e57372c595a581b5658393224980ddf99a2e89e5a5561c585c3a683d171d5e5d5f1b504a435d249735f17ea2e71ec69d61c5a436a650913644142401b515d5c4a219916115aa1681e066d664594a42035b560f484b491b525c5d432196d601a2a1679e66856645b5d32405c5a495f5c5e1b53434a5c2497f62166a2e89da65561c435a484c143e47585b591b451f0a446196edefa5a1681dfa6d664410a09425c330a080b094e47445a1f5d18fe118d9e68e6de98dec421f3c5b632f1b1d1e1ce4465a440a5dd6fa127d2318e1048c1e940443d302c3a68464547b1440a1f5a6497a21e8c1b3762b49e1d7470b1928481d15090a081b412d51405d186ddb9f9e677d9a555ec45512d205d5e0c5350524e43400b2d61992e015da16866667ae64462d3b455d505d2f2c2ee4420b40515dd7ea2a5f2317c194561e94440004b2a0f07424143b140512d0b649861e2741b37614c9e1d74b0f0927284f610d0e0c4e4e59124c9d186e259f9e688666aadec49124b3662453d101311e44d4c0f599dd7e9d65f2318426caa1e94a5959120f1e465b585a1b4f0f4c12a1992dff5da1679d9a85664484c585b3928134e4d4fb14c12590fa498621e741b38a2b4621d74f524e342859245053514e4a0d2348a196ee11a5a167e60692e644d234c150a3162212220e44948520d9dd6f9ee7d231722fc741e94e0d2a5924142a0f0c0e1b4b5248239d18fdef8d9e671d22675ec4c484b084b3c354a494bb148230d52a497a1e28c1b38a14c621d73335323e082736373436e4355e2a2e5dd711e89e1c58517071255312a3f333b0e4f282b29b1372e355e5d18aa207d1a7892f08922b325e0f445d462d5c5f5d1b36352e2a6197662584a5e87cfe7f61c302e3a44485f402c2f2d4e342a5e356498861b9c9ce78612a4dbc371b1d67501233191a18b13155331e5d17e9d8951a77d1406522b35336c4a05674c313230e4331e1b555dd8f218621c5852907125536556721585b295754564e321b1e336198262b6ca5e8052268e1c341e6b6c3606041c1f1d1b3033551b6498e5fd909ce73d5e975bc3b270419632d54252624b13e3f5f219d17ea28951a7832c09b22b395f0d10113f565d5e5c1b3d21273fa19825d56ca5e7fede9761c3a3f5a100340063d3e3ce43f27215f9dd8f1e8621c57b1708f2553821556a582e2b2320224e3c5f3f27a498e603909ce8c6a268dbc3f3a170d053b4e383b39e43a1557119dd712189e1c57b2908f2553d576b194055315556544e39113a15a19765db84a5e7870280e1c3e15423c303242171416b13b3a11579d18a9e07d1a7771107722b3c115f6147182f1310121b3857153aa49885e59c9ce87dee5b5bc136160083b304d636062b122493c14a198f21a6e2437611c7a237113c28482619343e3d3f1b21146149a4977e1b639ce87e125b5bc12495967213d374b484ae42361143c9dd81a2aa123184194aa1e9101464602454281615174e203c49619d171de95da2e8261e98da417021d44573460000301e4256a3e105ad771ec7a1c58d158a1225153e5d256841263c3f3db12710026a5d175a20831a7772f07722b166a05223939116a6b6b1b2602103e6617960d90a5e7bdd69166414104d1e332c441211134e243e6a025d18e617a2a2e825e298da41b376264620d3f353634b12a056b1c9d181a286b1a77d2c06522b196b2709152a636b6a6a1b291c3705a61885f972a5e85e4e736641a050b404b6005070406e42b371c6b9ad7d1e46e1c58b188a7225181c30503c435f1e1d1f4e286b05379d1915fb9ca2e8868a86da41f425d5d3a640e404341e42d3463185dd909ee832318e2fc8c1e91d63525c0a0c17616260b12f184234619771da9e2437e29c622371e343a332309693635371b2e42186364971e036f9ce73ea2975bc1c1820236361191a191b4e2c6334425d16ee0563a2e8857686da4234d444b5c1a084f4c4ee4126638249dd90a128323172104741e92138385c4415453a393b4e11244d66a4971dfd6f9ce8c55e68dbc226653155c534b646765b1134d2438a19772269e243821649e2372024113414580d2625271b1038664d9d16edfb63a2e77e8a795a4273b42206b4d66393a38b1156c01205d1819d86b1a7831409b22b2501260f0c111f030002e417203b6c5ad7d21c6e1c57527859225266c320d54202e6d6c6d4e163b20016618860772a5e7a5b28ce642420554c615c302221231b14016c3b5d1916059ca2e77d76795a42b060d5d5c2253040705e41a316d2c9ad772147a1c5732a85f225296d5e65175d016c6d6c4e192c0631a61795f390a5e8462a6ee642a315f2f2e4b1e333032b11b062c6d9d1759e0831a7891108922b282c1f1b6b10412e2d2f1b186d31069d18e5e9a2a2e7de1e675a42f67220e5b4452656664b11d3046286198f1e66e2438a2e4862372d465f534b653b444745e41f2867305dd819d6a12317c26c561e92e3037073d291a3231334e1e67284664977de5639ce785eea4dbc2c2862514108142a292b1b1c4630675d171e175da2e7dde2675a40b471b241a51484546441b0a4169049d179625609e677e66555ec09690f552c233e686869b109044741a617ea147d267851887125b0a413647091c274340424e0b4704699d1705ef729e68e52298dec08041f12434a22060507e4086941479ad8c208982557f1d0831950f4b4c461c075b494a484e0d684e035d1795db609e68859aaadec0d4e2a4b034e5a4c4f4d1b0f034b685d170611729e671ede675ec0e6864265f6621696968b10e4b034e6617e9ec7d2677b2788f25b0c03336c0e1f10010200e40c4e684b5ad8c1f898255812307d19500004d3a15480b020103e40025170c26d80200801957d200891950217233f673538151614e4010c00251ad89214861c58d2a8a12250125005f222500272426e402000c171ad831e4921c57518859225030c3b612938650e0d0fe4031725001ad7420868255811d07d1950408610242575c0a090be4041a2b071ad741f8682557f23083195062b2f2a176855292a28e40507081a1ad891ec861c5731585f225051a3d6b0f166c181b19e40608072b1ad8321c921c58b278a722507070d694f056b050604e4072b1a0826d80200801958320077195⟩, [⟨1,0x1055115054545550454044054540⟩,⟨2,0x102232103020020311220103002⟩,⟨4,0x30e0d0802000707090e0f0a0e08⟩,⟨8,0x3f00fb00f600fe0089006b0002⟩,⟨16,0xf7e70000b0960000a63d⟩,⟨32,0x3fff000000007f7fbef9⟩,⟨64,0x1c38c3804d7f⟩,⟨32,0x3fc7000000002e19c1d8⟩,⟨16,0xa0970000562400007f93⟩,⟨8,0x320044001900c3009600f600bc⟩,⟨4,0xe0702040205040b0d0c09080f⟩,⟨2,0x300012131030300230102113⟩,⟨1,0x1045115054545550454044054540⟩], [⟨1,0x1555555555445544454545454555⟩,⟨2,0x333333333333333333333333333⟩,⟨4,0x30f0f0f0f0f0f0f0f0f0f0f0f0f⟩,⟨8,0x3f00ff00ff00ff00ff00ff00ff⟩,⟨16,0xffff0000ffff0000ffff⟩,⟨32,0x3fff00000000ffffffff⟩,⟨32,0x3fff00000000ffffffff⟩,⟨16,0xffff0000ffff0000ffff⟩,⟨8,0x3f00ff000000000000000000ff⟩,⟨4,0x30f0f0f0f0f0f0f000000000000⟩,⟨2,0x330300011221122212121212100⟩,⟨1,0x5005000110011101010101000⟩],
    (fun | .Z => [⟨1,0x1455555555555555555555555555⟩,⟨2,0x33333333333333333333333333⟩] | .U => [⟨1,0x555555555555555555555555555⟩] | .W => [⟨1,0x1100000000000000000000000000⟩,⟨2,0x33333333333333333333333333⟩])⟩,[⟨1,0x1544444444444444444444444444⟩,⟨2,0x333333333333333333333333333⟩,⟨4,0x30f0f0f0f0f0f0f0f0f0f0f0f0f⟩,⟨8,0x3f00ff00ff00ff00ff00ff00ff⟩,⟨16,0xffff0000ffff00000000⟩,⟨32,0x3fff00000000ffffffff⟩,⟨32,0x3fff000000000000ffff⟩,⟨16,0xffff0000ffff00000000⟩,⟨8,0x3f0000000000000000000000ff⟩,⟨4,0xf0f00000000000000000000⟩,⟨2,0x312122211111111111111111122⟩,⟨1,0x11141444444444444444444444⟩],5,1,22⟩]

set_option maxRecDepth 65535 in
theorem good109 : Good list109 := by
  unfold Good
  decide +kernel

end Polygonal456.PlaneTest.Packet
end

