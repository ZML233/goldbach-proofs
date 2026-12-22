import Conjectures.Goldbach.ZwsAll.Batch05
import Mathlib.Data.Nat.Prime.Factorial

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- Wide57Base -/
section
noncomputable section
namespace ChenLoghat.Dyn
open Real Finset
open SpectralChen.Resolvent (g)
structure Jet where
  a : ℝ
  b : ℝ
  c : ℝ
namespace Jet
lemma ext {x y : Jet} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x
  cases y
  simp_all
instance : Zero Jet := ⟨⟨0,0,0⟩⟩
instance : One Jet := ⟨⟨1,0,0⟩⟩
instance : Add Jet := ⟨fun x y => ⟨x.a+y.a,x.b+y.b,x.c+y.c⟩⟩
instance : Mul Jet := ⟨fun x y =>
  ⟨x.a*y.a,x.b*y.a+x.a*y.b,x.c*y.a+2*x.b*y.b+x.a*y.c⟩⟩
instance : LE Jet := ⟨fun x y => x.a≤y.a ∧ x.b≤y.b ∧ x.c≤y.c⟩
instance : PartialOrder Jet where
  le_refl x := ⟨le_rfl,le_rfl,le_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1,h.2.1.trans k.2.1,h.2.2.trans k.2.2⟩
  le_antisymm _ _ h k := Jet.ext (le_antisymm h.1 k.1)
    (le_antisymm h.2.1 k.2.1) (le_antisymm h.2.2 k.2.2)
@[simp] lemma zero_a : (0:Jet).a = 0 := rfl
@[simp] lemma zero_b : (0:Jet).b = 0 := rfl
@[simp] lemma zero_c : (0:Jet).c = 0 := rfl
@[simp] lemma one_a : (1:Jet).a = 1 := rfl
@[simp] lemma one_b : (1:Jet).b = 0 := rfl
@[simp] lemma one_c : (1:Jet).c = 0 := rfl
@[simp] lemma add_a (x y : Jet) : (x+y).a = x.a+y.a := rfl
@[simp] lemma add_b (x y : Jet) : (x+y).b = x.b+y.b := rfl
@[simp] lemma add_c (x y : Jet) : (x+y).c = x.c+y.c := rfl
@[simp] lemma mul_a (x y : Jet) : (x*y).a = x.a*y.a := rfl
@[simp] lemma mul_b (x y : Jet) : (x*y).b = x.b*y.a+x.a*y.b := rfl
set_option maxHeartbeats 500000 in
@[simp] lemma mul_c (x y : Jet) : (x*y).c = x.c*y.a+2*x.b*y.b+x.a*y.c := rfl
instance : CommSemiring Jet :=
  { add_assoc := by intros;apply Jet.ext <;> simp <;> ring, add_comm := by intros;apply Jet.ext <;> simp <;> ring, zero_add := by intros;apply Jet.ext <;> simp, add_zero := by intros;apply Jet.ext <;> simp,
    nsmul := nsmulRec,
    mul_assoc := by intros;apply Jet.ext <;> simp <;> ring,
    mul_comm := by intros;apply Jet.ext <;> simp <;> ring,
    one_mul := by intros;apply Jet.ext <;> simp,
    mul_one := by intros;apply Jet.ext <;> simp,
    mul_zero := by intros;apply Jet.ext <;> simp,
    zero_mul := by intros;apply Jet.ext <;> simp,
    left_distrib := by intros;apply Jet.ext <;> simp <;> ring,
    right_distrib := by intros;apply Jet.ext <;> simp <;> ring }
def pt (b x : ℝ) : Jet := ⟨b,b*x,b*x^2⟩
def dot (x y : Jet) : ℝ := x.a*y.a+x.b*y.b+x.c*y.c
lemma pt_mul (a x b y : ℝ) : pt a x * pt b y = pt (a*b) (x+y) := by
  apply Jet.ext <;> simp [pt] <;> ring
@[simp] lemma pt_one : pt 1 0 = 1 := by apply Jet.ext <;> simp [pt]
lemma le_iff (x y : Jet) : x≤y ↔ x.a≤y.a ∧ x.b≤y.b ∧ x.c≤y.c := Iff.rfl
lemma pt_nonneg {a x : ℝ} (h : 0≤a) (h' : 0≤x) : 0≤pt a x :=
  ⟨h,mul_nonneg h h',mul_nonneg h (sq_nonneg _)⟩
end Jet
abbrev Load := Bool → Jet
def dot (x y : Load) : ℝ := (x false).dot (y false) + (x true).dot (y true)
structure Row where
  m : ℝ
  e : Load
structure Env where
  E : Finset ℕ
  mass : Finset ℕ → Finset ℕ → ℝ
  main : ℝ
  w : ℕ → Load
  rate : Load
  main_pos : 0 ≤ main
  rate_pos : 0 ≤ rate
  weight_pos : ∀ p ∈ E, 0 ≤ w p
  mass_pos : ∀ P T, P ∪ T ⊆ E → 0 ≤ mass P T
  split : ∀ P T p, P ∪ T ⊆ E → p ∈ E → p ∉ P → p ∉ T →
    mass (insert p P) T + mass P (insert p T) = mass P T
def sign (up : Bool) : ℝ := if up then 1 else -1
def Valid (v : Env) (P : Finset ℕ) (up : Bool) (r : Row) : Prop :=
  ∀ T ⊆ v.E, Disjoint P T →
    sign up * (v.mass P T - r.m * v.main * ∏ p ∈ T,g p) ≤
      dot v.rate ((∏ p ∈ T,v.w p) * r.e)
def apWeight (p : ℕ) : Load := fun s => if s then 0 else Jet.pt 1 (log p)
def pureWeight (p : ℕ) : Load :=
  fun s => Jet.pt (if s then √(1/(p:ℝ)) else 1) (log p)
def specWeight (p : ℕ) : Load := fun s => Jet.pt (g p) 0 + pureWeight p s
end ChenLoghat.Dyn
end
end

/- Wide57Step -/
section
noncomputable section
namespace ChenLoghat.Dyn
open Finset
open SpectralChen.Resolvent (g)
variable {v : Env} {P T : Finset ℕ} {p j k : ℕ} {up : Bool} {x y : Row}
set_option maxHeartbeats 800000 in
lemma dot_add (u x y : Load) : dot u (x+y) = dot u x + dot u y := by
  simp [dot,Jet.dot]
  ring
set_option maxHeartbeats 800000 in
set_option maxHeartbeats 800000 in
@[simp] lemma dot_zero (u : Load) : dot u 0 = 0 := by simp [dot,Jet.dot]
@[simp] lemma sign_flip (u : Bool) : sign (!u) = -sign u := by
  cases u <;> simp [sign]
set_option maxHeartbeats 800000 in
def Row.link (v : Env) (p : ℕ) (x y : Row) : Row :=
  ⟨x.m-g p*y.m,x.e+v.w p*y.e⟩
set_option maxHeartbeats 800000 in
theorem Valid.link (hx : Valid v P up x) (hy : Valid v P (!up) y)
    (hP : P ⊆ v.E) (hp : p ∈ v.E) (hn : p ∉ P) :
    Valid v (insert p P) up (Row.link v p x y) := by
  intro T hT hd
  obtain ⟨ht,hd⟩ := Finset.disjoint_insert_left.mp hd
  have a := hx T hT hd
  have b := hy (insert p T) (insert_subset hp hT) (Finset.disjoint_insert_right.mpr ⟨hn,hd⟩)
  rw [prod_insert ht,prod_insert ht,sign_flip] at b
  have h := v.split P T p (union_subset hP hT) hp hn ht
  dsimp only [Row.link]
  rw [mul_add,dot_add,show (∏ p ∈ T,v.w p)*(v.w p*y.e) =
    (v.w p * ∏ p ∈ T,v.w p)*y.e by ac_rfl]
  rw [eq_sub_of_add_eq h]
  apply le_trans _ (add_le_add a b)
  exact le_of_eq (by ring)
set_option maxHeartbeats 800000 in
theorem valid_zero (v : Env) (hP : P ⊆ v.E) :
    Valid v P false ⟨0,0⟩ := by
  intro T hT _
  have h := v.mass_pos P T (union_subset hP hT)
  simp [sign,h]
set_option maxHeartbeats 800000 in
theorem Valid.weaken (hx : Valid v P true x) (hP : P ⊆ v.E)
    (hp : p ∈ v.E) (hn : p ∉ P) : Valid v (insert p P) true x := by
  have h := hx.link (valid_zero v hP) hP hp hn
  simpa only [Row.link,mul_zero,sub_zero,add_zero] using h
set_option maxHeartbeats 800000 in
def flipAt (up : Bool) : ℕ → Bool
  | 0 => up
  | i+1 => flipAt (!up) i
set_option maxHeartbeats 800000 in
def lifted (v : Env) : List ℕ → (ℕ → Row) → ℕ → Row
  | [], r, _ => r 0
  | _::_, r, 0 => r 0
  | p::A, r, k+1 =>
      Row.link v p (lifted v A r (k+1)) (lifted v A (fun j => r (j+1)) k)
set_option maxHeartbeats 800000 in
def Site (v : Env) (P : Finset ℕ) (A : List ℕ) : Prop :=
  A.Nodup ∧ P ⊆ v.E ∧ ∀ p ∈ A, p ∈ v.E ∧ p ∉ P
set_option maxHeartbeats 800000 in
private lemma Site.cons {A : List ℕ} (h : Site v P (p::A)) :
    Site v P A ∧ P ∪ A.toFinset ⊆ v.E ∧ p ∈ v.E ∧ p ∉ P ∪ A.toFinset := by
  have h₁ := h.2.2 p List.mem_cons_self
  have h₂ : ∀ a ∈ A, a ∈ v.E ∧ a ∉ P := fun a ha => h.2.2 a (List.mem_cons_of_mem _ ha)
  obtain ⟨h₃,h₄⟩ := List.nodup_cons.mp h.1
  refine ⟨⟨h₄,h.2.1,h₂⟩,union_subset h.2.1 ?_,h₁.1,?_⟩
  · exact fun a ha => (h₂ a (List.mem_toFinset.mp ha)).1
  simp [h₁.2,h₃]
set_option maxHeartbeats 800000 in
theorem valid_lifted {A : List ℕ} {r : ℕ → Row}
    (h : Site v P A) (hk : flipAt up k = true)
    (hr : ∀ j≤k, Valid v P (flipAt up j) (r j)) :
    Valid v (P ∪ A.toFinset) up (lifted v A r k) := by
  induction A generalizing up k r with
  | nil => simpa [lifted,flipAt] using hr 0 (Nat.zero_le k)
  | cons p A ih =>
    obtain ⟨hA,hB,hp,hn⟩ := h.cons
    rw [List.toFinset_cons,Finset.union_insert]
    cases k with
    | zero =>
      have ht : up = true := hk
      subst up
      have h₀ := ih hA (k:=0) (up:=true) rfl hr
      have hs : lifted v A r 0 = r 0 := by cases A <;> rfl
      rw [hs] at h₀
      exact h₀.weaken hB hp hn
    | succ k =>
      rw [lifted]
      have hu := ih hA hk hr
      have hl := ih (r:=fun i => r (i+1)) (up:= !up) (k:=k) hA hk
        (fun i hi => hr (i+1) (Nat.succ_le_succ hi))
      exact hu.link hl hB hp hn
end ChenLoghat.Dyn
end
end

/- Wide57Atom -/
section
namespace ChenLoghat.Dyn
open Real
def unit57 : ℕ := 10^12
structure Atom where
  p : ℕ
  l : ℕ
  r : ℕ
  deriving DecidableEq, Repr
def Atom.Sound (a : Atom) : Prop :=
  3 ≤ a.p ∧ a.p.Prime ∧
  log a.p * unit57 ≤ (a.l:ℝ) ∧ √(1/(a.p:ℝ)) * unit57 ≤ (a.r:ℝ)
def SoundAtoms (A : List Atom) : Prop :=
  (A.map Atom.p).Nodup ∧ ∀ a ∈ A, a.Sound
end ChenLoghat.Dyn
end

/- Wide57Plain -/
section
noncomputable section
namespace ChenLoghat.Dyn
open Real Finset
open SpectralChen.Resolvent (g)
def apRow (I : Finset ℕ) : Row :=
  let vI := ∏ p ∈ I, (1-g p)
  let b := vI*2^I.card
  ⟨vI,fun s => if s then 0 else ⟨b,b*log (((∏ p∈I,p) : ℕ):ℝ)/2,0⟩⟩
end ChenLoghat.Dyn
end
end

/- Wide57Units -/
section
noncomputable section
namespace ChenLoghat.Dyn
open Finset
open SpectralChen.Resolvent (g g_pos)
set_option maxHeartbeats 800000 in
def read57 (n : ℕ) : ℝ := n / (unit57:ℝ)
set_option maxHeartbeats 800000 in
def mulUp (x y : ℕ) := (x*y+unit57-1)/unit57
set_option maxHeartbeats 800000 in
def mulLo (x y : ℕ) := x*y/unit57
set_option maxHeartbeats 800000 in
lemma unit57_pos : (0:ℝ) < unit57 := by norm_num [unit57]
set_option maxHeartbeats 800000 in
lemma read_nn (x : ℕ) : 0 ≤ read57 x := div_nonneg (Nat.cast_nonneg _) unit57_pos.le
set_option maxHeartbeats 800000 in
set_option maxHeartbeats 800000 in
@[simp] lemma read_zero : read57 0 = 0 := by simp [read57]
set_option maxHeartbeats 800000 in
@[simp] lemma read_one : read57 unit57 = 1 := div_self unit57_pos.ne'
@[simp] lemma read_add (x y : ℕ) : read57 (x+y) = read57 x + read57 y := by
  simp only [read57,Nat.cast_add,add_div]
set_option maxHeartbeats 800000 in
lemma read_sub_le (x y : ℕ) : read57 x - read57 y ≤ read57 (x-y) := by
  by_cases h : y≤x
  · exact le_of_eq (by rw [read57,read57,←sub_div,read57,Nat.cast_sub h])
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),read_zero]
  exact sub_nonpos.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_of_not_ge h)) unit57_pos.le)
set_option maxHeartbeats 800000 in
lemma read_sub_eq {x y : ℕ} (h : y≤x) : read57 (x-y) = read57 x - read57 y := by
  rw [read57,read57,read57,Nat.cast_sub h,sub_div]
set_option maxHeartbeats 800000 in
lemma mul_up (x y : ℕ) : read57 x * read57 y ≤ read57 (mulUp x y) := by
  have h : x*y ≤ mulUp x y * unit57 := by unfold mulUp unit57; omega
  have hu := unit57_pos
  unfold read57
  field_simp
  rw [Nat.mul_comm (mulUp x y)] at h
  exact_mod_cast h
set_option maxHeartbeats 800000 in
lemma mul_lo (x y : ℕ) : read57 (mulLo x y) ≤ read57 x * read57 y := by
  have h : mulLo x y * unit57 ≤ x*y := Nat.div_mul_le_self _ _
  have hu := unit57_pos
  unfold read57
  field_simp
  exact_mod_cast h
namespace Jet
variable {x y z t : Jet}
set_option maxHeartbeats 800000 in
lemma plus (h : x≤y) (g : z≤t) : x+z ≤ y+t :=
  ⟨add_le_add h.1 g.1,add_le_add h.2.1 g.2.1,add_le_add h.2.2 g.2.2⟩
set_option maxHeartbeats 800000 in
lemma plus_nn (h : 0≤x) (g : 0≤y) : 0≤x+y := by simpa using plus h g
set_option maxHeartbeats 800000 in
lemma times (h : x≤y) (g : z≤t) (hx : 0≤x) (hz : 0≤z) : x*z≤y*t := by
  simp only [Jet.le_iff,Jet.zero_a,Jet.zero_b,Jet.zero_c,Jet.mul_a,Jet.mul_b,Jet.mul_c] at *
  have h₀ := mul_le_mul h.1 g.1 hz.1 (hx.1.trans h.1)
  have h₁ := mul_le_mul h.2.1 g.1 hz.1 (hx.2.1.trans h.2.1)
  have h₂ := mul_le_mul h.1 g.2.1 hz.2.1 (hx.1.trans h.1)
  have h₃ := mul_le_mul h.2.2 g.1 hz.1 (hx.2.2.trans h.2.2)
  have h₄ := mul_le_mul h.2.1 g.2.1 hz.2.1 (hx.2.1.trans h.2.1)
  have h₅ := mul_le_mul h.1 g.2.2 hz.2.2 (hx.1.trans h.1)
  exact ⟨h₀,add_le_add h₁ h₂,add_le_add (add_le_add h₃ (by
    rw [mul_assoc,mul_assoc]; exact mul_le_mul_of_nonneg_left h₄ (by norm_num))) h₅⟩
set_option maxHeartbeats 800000 in
lemma times_nn (h : 0≤x) (g : 0≤y) : 0≤x*y := by
  simpa using times h g le_rfl le_rfl
set_option maxHeartbeats 800000 in
lemma dot_le (h : x≤y) (g : 0≤z) : Jet.dot z x ≤ Jet.dot z y := add_le_add (add_le_add (mul_le_mul_of_nonneg_left h.1 g.1)
    (mul_le_mul_of_nonneg_left h.2.1 g.2.1)) (mul_le_mul_of_nonneg_left h.2.2 g.2.2)
end Jet
set_option maxHeartbeats 800000 in
lemma load_plus {x y z t : Load} (h : x≤y) (g : z≤t) : x+z≤y+t :=
  fun i => Jet.plus (h i) (g i)
set_option maxHeartbeats 800000 in
lemma load_times {x y z t : Load} (h : x≤y) (g : z≤t) (hx : 0≤x) (hz : 0≤z) : x*z≤y*t :=
  fun i => Jet.times (h i) (g i) (hx i) (hz i)
set_option maxHeartbeats 800000 in
lemma times_left {x y z : Load} (h : x≤y) (hz : 0≤z) : z*x≤z*y := by
  intro i
  have hi := h i
  have gz := hz i
  simp only [Pi.mul_apply,Pi.zero_apply,Jet.le_iff,Jet.mul_a,Jet.mul_b,Jet.mul_c,
    Jet.zero_a,Jet.zero_b,Jet.zero_c] at *
  exact ⟨mul_le_mul_of_nonneg_left hi.1 gz.1,add_le_add (mul_le_mul_of_nonneg_left hi.1 gz.2.1)
    (mul_le_mul_of_nonneg_left hi.2.1 gz.1),add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left hi.1 gz.2.2)
      (mul_le_mul_of_nonneg_left hi.2.1 (mul_nonneg (by norm_num) gz.2.1)))
    (mul_le_mul_of_nonneg_left hi.2.2 gz.1)⟩
set_option maxHeartbeats 800000 in
lemma Env.nonneg (v : Env) {T : Finset ℕ} (hT : T⊆v.E) :
    0 ≤ ∏ p ∈ T,v.w p := by
  induction T using Finset.induction_on with
  | empty =>
    rw [prod_empty]
    exact fun _ => ⟨zero_le_one,le_rfl,le_rfl⟩
  | @insert p T hp ih =>
    rw [prod_insert hp]
    exact fun s => Jet.times_nn (v.weight_pos p (hT (mem_insert_self _ _)) s)
      (ih (fun _ hh => hT (mem_insert_of_mem hh)) s)
set_option maxHeartbeats 800000 in
lemma dot_le {x y z : Load} (h : x≤y) (g : 0≤z) : dot z x ≤ dot z y := add_le_add (Jet.dot_le (h false) (g false)) (Jet.dot_le (h true) (g true))
set_option maxHeartbeats 800000 in
theorem Valid.relax {v : Env} {P : Finset ℕ} {up : Bool} {x y : Row}
    (hx : Valid v P up x) (he : ∀ p∈v.E,3≤p)
    (hm : sign up*x.m ≤ sign up*y.m) (hc : x.e≤y.e) : Valid v P up y := by
  intro T hT hd
  have ht : 0 ≤ ∏ p∈T,g p :=
    prod_nonneg fun p hp => (g_pos (he p (hT hp))).1.le
  apply le_trans _ ((hx T hT hd).trans
    (dot_le (times_left hc (v.nonneg hT)) v.rate_pos))
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm v.main_pos) ht
  linarith only [h]
end ChenLoghat.Dyn
end
end

/- Wide57Expansion -/
section
noncomputable section
namespace ChenLoghat.Dyn
open Finset
open SpectralChen.Resolvent (g)
set_option maxHeartbeats 800000 in
def coeff (v : Env) : List ℕ → ℕ → Row
  | _, 0 => ⟨1,1⟩
  | [], _+1 => ⟨0,0⟩
  | p::A, j+1 => ⟨(coeff v A (j+1)).m + g p * (coeff v A j).m,
                    (coeff v A (j+1)).e + v.w p * (coeff v A j).e⟩
set_option maxHeartbeats 800000 in
def blend (v : Env) (A : List ℕ) (r : ℕ → Row) (k : ℕ) : Row :=
  ⟨∑ j ∈ range (k+1), (-1:ℝ)^j * (coeff v A j).m * (r j).m,
   ∑ j ∈ range (k+1), (coeff v A j).e * (r j).e⟩
set_option maxHeartbeats 800000 in
private theorem shift_sum {R : Type*} [CommSemiring R] (x : R) (f g h : ℕ → R) (k : ℕ)
    (hz : f 0 = g 0) (hs : ∀ i, f (i+1)=g (i+1)+x*h i) :
    (∑ i ∈ range (k+1), f i) = (∑ i ∈ range (k+1), g i) + x*(∑ i ∈ range k,h i) := by
  rw [sum_range_succ' f,sum_range_succ' g,hz,mul_sum]
  simp_rw [hs]
  rw [sum_add_distrib]
  exact add_right_comm _ _ _
variable {v : Env} {A : List ℕ} {r : ℕ → Row} {k : ℕ} {p : ℕ}
set_option maxHeartbeats 800000 in
lemma blend_cons :
    blend v (p::A) r (k+1) =
      Row.link v p (blend v A r (k+1)) (blend v A (fun j => r (j+1)) k) := by
  rw [blend,Row.link,blend,blend]
  congr 1
  · dsimp only
    rw [sub_eq_add_neg,←neg_mul]
    apply shift_sum
    · simp [coeff]
    · intros; simp [coeff,pow_succ]; ring
  · dsimp only
    apply shift_sum
    · simp [coeff]
    · intros; simp only [coeff,add_mul,mul_assoc]
set_option maxHeartbeats 800000 in
theorem blend_eq (v : Env) (A : List ℕ) (r : ℕ → Row) (k : ℕ) :
    blend v A r k = lifted v A r k := by
  induction A generalizing k r with
  | nil =>
    simp [blend,lifted,sum_range_succ',coeff]
  | cons p A ih =>
    cases k with
    | zero => simp [blend,lifted,coeff]
    | succ k => rw [blend_cons,ih,ih,lifted]
set_option maxHeartbeats 800000 in
theorem valid_blend {P : Finset ℕ} {up : Bool}
    (h : Site v P A) (hk : flipAt up k = true)
    (hr : ∀ j ≤ k, Valid v P (flipAt up j) (r j)) :
    Valid v (P ∪ A.toFinset) up (blend v A r k) := by
  rw [blend_eq]
  exact valid_lifted h hk hr
end ChenLoghat.Dyn
end
end

/- Wide57Integer -/
section
namespace ChenLoghat.Dyn
set_option maxHeartbeats 500000 in
structure NatJet where
  a : ℕ
  b : ℕ
  c : ℕ
namespace NatJet
set_option maxHeartbeats 500000 in
def nil : NatJet := ⟨0,0,0⟩
set_option maxHeartbeats 500000 in
def unit : NatJet := ⟨unit57,0,0⟩
set_option maxHeartbeats 500000 in
def plus (x y : NatJet) : NatJet := ⟨x.a+y.a,x.b+y.b,x.c+y.c⟩
set_option maxHeartbeats 500000 in
def times (x y : NatJet) : NatJet :=
  ⟨mulUp x.a y.a, mulUp x.b y.a+mulUp x.a y.b,
    mulUp x.c y.a+(mulUp x.b y.b+mulUp x.b y.b)+mulUp x.a y.c⟩
set_option maxHeartbeats 500000 in
def atPoint (a x : ℕ) : NatJet := ⟨a,mulUp a x,mulUp (mulUp a x) x⟩
set_option maxHeartbeats 500000 in
noncomputable def val (x : NatJet) : Jet := ⟨read57 x.a,read57 x.b,read57 x.c⟩
set_option maxHeartbeats 500000 in
lemma nonneg (x : NatJet) : 0 ≤ x.val := ⟨read_nn _,read_nn _,read_nn _⟩
set_option maxHeartbeats 500000 in
set_option maxHeartbeats 500000 in
@[simp] lemma val_nil : nil.val = 0 := by apply Jet.ext <;> simp [nil,val]
set_option maxHeartbeats 500000 in
@[simp] lemma val_unit : unit.val = 1 := by apply Jet.ext <;> simp [unit,val]
@[simp] lemma val_plus (x y : NatJet) : (x.plus y).val = x.val + y.val := by
  apply Jet.ext <;> simp [val,plus]
set_option maxHeartbeats 500000 in
lemma val_times (x y : NatJet) : x.val*y.val ≤ (x.times y).val := by
  rw [Jet.le_iff]
  simp only [times,val,Jet.mul_a,Jet.mul_b,Jet.mul_c,read_add]
  rw [mul_assoc (2:ℝ),two_mul]
  exact ⟨mul_up _ _,add_le_add (mul_up _ _) (mul_up _ _), add_le_add (add_le_add (mul_up _ _) (add_le_add (mul_up _ _) (mul_up _ _))) (mul_up _ _)⟩
set_option maxHeartbeats 500000 in
lemma atPoint_bound {b x : ℝ} {n k : ℕ} (hx : 0≤x)
    (hn : b≤read57 n) (hk : x≤read57 k) :
    Jet.pt b x ≤ (atPoint n k).val := by
  have hm := (mul_le_mul hn hk hx (read_nn n)).trans (mul_up n k)
  refine ⟨hn,hm,?_⟩
  change b*x^2 ≤ read57 (mulUp (mulUp n k) k)
  rw [sq,←mul_assoc]
  exact (mul_le_mul hm hk hx (read_nn _)).trans (mul_up _ _)
end NatJet
set_option maxHeartbeats 500000 in
structure NatLoad where
  left : NatJet
  right : NatJet
namespace NatLoad
set_option maxHeartbeats 500000 in
def nil : NatLoad := ⟨NatJet.nil,NatJet.nil⟩
set_option maxHeartbeats 500000 in
def unit : NatLoad := ⟨NatJet.unit,NatJet.unit⟩
set_option maxHeartbeats 500000 in
def plus (x y : NatLoad) : NatLoad := ⟨x.left.plus y.left,x.right.plus y.right⟩
set_option maxHeartbeats 500000 in
def times (x y : NatLoad) : NatLoad := ⟨x.left.times y.left,x.right.times y.right⟩
set_option maxHeartbeats 500000 in
noncomputable def val (x : NatLoad) : Load := fun s => if s then x.right.val else x.left.val
set_option maxHeartbeats 500000 in
lemma nonneg (x : NatLoad) : 0 ≤ x.val := by
  intro i; cases i
  · exact NatJet.nonneg _
  · exact NatJet.nonneg _
set_option maxHeartbeats 500000 in
set_option maxHeartbeats 500000 in
@[simp] lemma val_nil : nil.val = 0 := by funext i; cases i <;> simp [nil,val]
set_option maxHeartbeats 500000 in
@[simp] lemma val_unit : unit.val = 1 := by funext i; cases i <;> simp [unit,val]
@[simp] lemma val_plus (x y : NatLoad) : (x.plus y).val = x.val + y.val := by
  funext i; cases i <;> simp [val,plus]
set_option maxHeartbeats 500000 in
lemma val_times (x y : NatLoad) : x.val*y.val ≤ (x.times y).val := by
  intro i; cases i
  · exact NatJet.val_times _ _
  · exact NatJet.val_times _ _
end NatLoad
end ChenLoghat.Dyn
end

/- Wide57Bounds -/
section
namespace ChenLoghat.Dyn
open SpectralChen.Resolvent (g g_pos)
open Real
set_option maxHeartbeats 700000 in
def lowG (p : ℕ) := unit57 / (p-1)
set_option maxHeartbeats 700000 in
def highG (p : ℕ) := (unit57 + (p-1) - 1)/(p-1)
set_option maxHeartbeats 700000 in
lemma g_range {p : ℕ} (h : 3≤p) : read57 (lowG p)≤g p ∧ g p≤read57 (highG p) := by
  let d := p-1
  have hd : 0 < d := by unfold d; omega
  have h₀ : lowG p*d ≤ unit57 := Nat.div_mul_le_self _ _
  have h₁ : unit57 ≤ highG p*d := by
    have hx := Nat.mod_add_div (unit57+d-1) d
    have hm := Nat.mod_lt (unit57+d-1) hd
    rw [Nat.mul_comm d] at hx
    change unit57 ≤ (unit57+d-1)/d*d
    omega
  have he : g p = 1 / (d:ℝ) := by simp [g,d,Nat.cast_sub (by omega : 1≤p)]
  have hp : (0:ℝ)<d := by exact_mod_cast hd
  rw [he,read57,read57,div_le_div_iff₀ unit57_pos hp,div_le_div_iff₀ hp unit57_pos]
  simp only [one_mul]
  exact ⟨by exact_mod_cast h₀,by exact_mod_cast h₁⟩
set_option maxHeartbeats 700000 in
def Atom.load (a : Atom) (spec : Bool) : NatLoad :=
  if spec then
    let c : NatJet := ⟨highG a.p,0,0⟩
    ⟨c.plus (NatJet.atPoint unit57 a.l),c.plus (NatJet.atPoint a.r a.l)⟩
  else ⟨NatJet.atPoint unit57 a.l,NatJet.nil⟩
set_option maxHeartbeats 700000 in
def Model (v : Env) (spec : Bool) : Prop := v.w = if spec then specWeight else apWeight
set_option maxHeartbeats 700000 in
lemma Atom.load_bound {v : Env} {spec : Bool} {a : Atom} (hs : a.Sound)
    (hm : Model v spec) : v.w a.p ≤ (a.load spec).val := by
  have hg := g_range hs.1
  have hl : log a.p ≤ read57 a.l := (le_div_iff₀ unit57_pos).mpr hs.2.2.1
  have hr : √(1/(a.p:ℝ)) ≤ read57 a.r := (le_div_iff₀ unit57_pos).mpr hs.2.2.2
  have hl' := log_natCast_nonneg a.p
  have hc : Jet.pt (g a.p) 0 ≤ (NatJet.mk (highG a.p) 0 0).val := by
    simp [Jet.le_iff,NatJet.val,Jet.pt,hg.2]
  have h₀ := NatJet.atPoint_bound (b:=1) hl' read_one.ge hl
  have h₁ := NatJet.atPoint_bound hl' hr hl
  unfold Model at hm
  rw [hm]
  intro i
  cases spec <;> cases i <;>
    simp only [load,NatLoad.val,NatJet.val_plus,NatJet.val_nil,Bool.false_eq_true,
      ite_true,ite_false,apWeight,specWeight,pureWeight]
  · exact h₀
  · exact le_rfl
  · exact Jet.plus hc h₀
  · exact Jet.plus hc h₁
end ChenLoghat.Dyn
end

/- Wide57Series -/
section
namespace ChenLoghat.Dyn
open SpectralChen.Resolvent (g g_pos)
set_option maxHeartbeats 800000 in
structure Parcel where
  lo : ℕ
  hi : ℕ
  e : NatLoad
namespace Parcel
set_option maxHeartbeats 800000 in
def nil : Parcel := ⟨0,0,NatLoad.nil⟩
set_option maxHeartbeats 800000 in
def unit : Parcel := ⟨unit57,unit57,NatLoad.unit⟩
set_option maxHeartbeats 800000 in
def single (spec : Bool) (a : Atom) : Parcel := ⟨lowG a.p,highG a.p,a.load spec⟩
set_option maxHeartbeats 800000 in
def plus (a b : Parcel) : Parcel := ⟨a.lo+b.lo,a.hi+b.hi,a.e.plus b.e⟩
set_option maxHeartbeats 800000 in
def times (a b : Parcel) : Parcel :=
  ⟨mulLo a.lo b.lo,mulUp a.hi b.hi,a.e.times b.e⟩
set_option maxHeartbeats 800000 in
structure Covers (a : Parcel) (r : Row) : Prop where
  low : read57 a.lo ≤ r.m
  high : r.m ≤ read57 a.hi
  pos : 0 ≤ r.e
  fee : r.e ≤ a.e.val
set_option maxHeartbeats 800000 in
theorem covers_unit : unit.Covers ⟨1,1⟩ := by
  refine ⟨read_one.le,read_one.ge,fun _ => ⟨zero_le_one,le_rfl,le_rfl⟩,?_⟩
  simp [unit]
set_option maxHeartbeats 800000 in
theorem covers_nil : nil.Covers ⟨0,0⟩ := by
  refine ⟨read_zero.le,read_zero.ge,le_rfl,?_⟩
  simp [nil]
variable {a b : Parcel} {x y : Row}
set_option maxHeartbeats 800000 in
theorem Covers.plus (ha : a.Covers x) (hb : b.Covers y) :
    (a.plus b).Covers ⟨x.m+y.m,x.e+y.e⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [Parcel.plus,read_add] using add_le_add ha.low hb.low
  · simpa only [Parcel.plus,read_add] using add_le_add ha.high hb.high
  · exact fun i => Jet.plus_nn (ha.pos i) (hb.pos i)
  · simpa only [Parcel.plus,NatLoad.val_plus] using load_plus ha.fee hb.fee
set_option maxHeartbeats 800000 in
theorem Covers.times (ha : a.Covers x) (hb : b.Covers y) :
    (a.times b).Covers ⟨x.m*y.m,x.e*y.e⟩ := by
  have hx := (read_nn _).trans ha.low
  have hy := (read_nn _).trans hb.low
  exact ⟨(mul_lo _ _).trans (mul_le_mul ha.low hb.low (read_nn _) hx),
    (mul_le_mul ha.high hb.high hy (read_nn _)).trans (mul_up _ _),
    fun i => Jet.times_nn (ha.pos i) (hb.pos i),
    (load_times ha.fee hb.fee ha.pos hb.pos).trans (NatLoad.val_times _ _)⟩
set_option maxHeartbeats 800000 in
lemma covers_single {v : Env} {spec : Bool} {a : Atom} (hm : Model v spec)
    (hs : a.Sound) (hp : a.p ∈ v.E) :
    (single spec a).Covers ⟨g a.p,v.w a.p⟩ :=
  ⟨(g_range hs.1).1,(g_range hs.1).2,v.weight_pos _ hp,Atom.load_bound hs hm⟩
end Parcel
set_option maxHeartbeats 800000 in
def series (spec : Bool) : List Atom → ℕ → Parcel
  | _, 0 => Parcel.unit
  | [], _+1 => Parcel.nil
  | a::A, j+1 =>
    (series spec A (j+1)).plus ((Parcel.single spec a).times (series spec A j))
set_option maxHeartbeats 800000 in
theorem series_sound {v : Env} {spec : Bool} (hm : Model v spec)
    {A : List Atom} (hs : ∀ a ∈ A, a.Sound ∧ a.p ∈ v.E) (j : ℕ) :
    (series spec A j).Covers (coeff v (A.map Atom.p) j) := by
  induction A generalizing j with
  | nil =>
    cases j with
    | zero => exact Parcel.covers_unit
    | succ => exact Parcel.covers_nil
  | cons a A ih =>
    obtain ⟨h₀,h₁⟩ := hs a List.mem_cons_self
    have hT : ∀ b ∈ A, b.Sound ∧ b.p ∈ v.E := fun b hb => hs b (List.mem_cons_of_mem _ hb)
    cases j with
    | zero => exact Parcel.covers_unit
    | succ j =>
      exact (ih hT (j+1)).plus ((Parcel.covers_single hm h₀ h₁).times (ih hT j))
end ChenLoghat.Dyn
end

/- Wide57Ticket -/
section
namespace ChenLoghat.Dyn
open Finset
open SpectralChen.Resolvent (g)
set_option maxHeartbeats 950000 in
structure Ticket where
  m : ℕ
  e : NatLoad
namespace Ticket
set_option maxHeartbeats 950000 in
def nil : Ticket := ⟨0,NatLoad.nil⟩
set_option maxHeartbeats 950000 in
def unit : Ticket := ⟨unit57,NatLoad.unit⟩
set_option maxHeartbeats 950000 in
noncomputable def val (x : Ticket) : Row := ⟨read57 x.m,x.e.val⟩
set_option maxHeartbeats 950000 in
set_option maxHeartbeats 950000 in
@[simp] lemma val_nil : nil.val = ⟨0,0⟩ := by simp [val,nil]
@[simp] lemma val_unit : unit.val = ⟨1,1⟩ := by simp [val,unit]
end Ticket
set_option maxHeartbeats 950000 in
structure Tally where
  pos : ℕ
  neg : ℕ
  e : NatLoad
namespace Tally
set_option maxHeartbeats 950000 in
def nil : Tally := ⟨0,0,NatLoad.nil⟩
set_option maxHeartbeats 950000 in
def plus (x y : Tally) : Tally := ⟨x.pos+y.pos,x.neg+y.neg,x.e.plus y.e⟩
set_option maxHeartbeats 950000 in
def term (forward : Bool) (a : Parcel) (b : Ticket) : Tally :=
  if forward then ⟨mulUp a.hi b.m,0,a.e.times b.e⟩
  else ⟨0,mulLo a.lo b.m,a.e.times b.e⟩
set_option maxHeartbeats 950000 in
def out (up : Bool) (x : Tally) : Ticket :=
  if up then ⟨x.pos-x.neg,x.e⟩ else
  if x.pos ≤ x.neg then ⟨x.neg-x.pos,x.e⟩ else Ticket.nil
set_option maxHeartbeats 950000 in
noncomputable def net (x : Tally) : ℝ := read57 x.pos - read57 x.neg
set_option maxHeartbeats 950000 in
lemma net_plus (x y : Tally) : (x.plus y).net = x.net+y.net := by
  simp [plus,net];ring
set_option maxHeartbeats 950000 in
lemma lead {r : Row} {a : Parcel} (ha : a.Covers r) (f : Bool) (b : Ticket) :
    sign f * (r.m * b.val.m) ≤ (term f a b).net := by
  cases f with
  | true =>
    simp only [term,ite_true,sign,one_mul,net,read_zero,sub_zero,Ticket.val]
    exact (mul_le_mul_of_nonneg_right ha.high (read_nn _)).trans (mul_up _ _)
  | false =>
    simp only [term,Bool.false_eq_true,ite_false,sign,neg_one_mul,net,read_zero,
      zero_sub,neg_le_neg_iff,Ticket.val]
    exact (mul_lo _ _).trans (mul_le_mul_of_nonneg_right ha.low (read_nn _))
set_option maxHeartbeats 950000 in
lemma fee {r : Row} {a : Parcel} (ha : a.Covers r) (f : Bool) (b : Ticket) :
    r.e*b.val.e ≤ (term f a b).e.val := by
  have h : r.e*b.e.val ≤ (a.e.times b.e).val :=
    (load_times ha.fee le_rfl ha.pos b.e.nonneg).trans (NatLoad.val_times _ _)
  cases f <;> exact h
set_option maxHeartbeats 950000 in
lemma flip_sign (up : Bool) (j : ℕ) : sign (flipAt up j) = sign up * (-1)^j := by
  induction j generalizing up with
  | zero => simp [flipAt]
  | succ j ih => rw [flipAt,ih,sign_flip,pow_succ]; ring
set_option maxHeartbeats 950000 in
def collect (up : Bool) (s : ℕ → Parcel) (r : ℕ → Ticket) : ℕ → Tally
  | 0 => nil
  | n+1 => (collect up s r n).plus (term (flipAt up n) (s n) (r n))
set_option maxHeartbeats 950000 in
theorem bounds {up : Bool} {s : ℕ → Parcel} {c : ℕ → Row}
    (h : ∀ i, (s i).Covers (c i)) (r : ℕ → Ticket) (n : ℕ) :
    sign up * (∑ i ∈ range n, (-1:ℝ)^i*(c i).m*(r i).val.m) ≤ (collect up s r n).net ∧
    (∑ i ∈ range n, (c i).e*(r i).val.e) ≤ (collect up s r n).e.val := by
  induction n with
  | zero => simp [collect,nil,net]
  | succ n ih =>
    rw [collect,sum_range_succ,sum_range_succ,mul_add,net_plus]
    constructor
    · apply add_le_add ih.1
      have hv := lead (h n) (flipAt up n) (r n)
      rw [flip_sign] at hv
      apply le_trans _ hv
      exact le_of_eq (by ring)
    · dsimp only [plus]
      rw [NatLoad.val_plus]
      exact load_plus ih.2 (fee (h n) (flipAt up n) (r n))
set_option maxHeartbeats 950000 in
theorem sound {v : Env} {P : Finset ℕ} {up : Bool} {r : Row} {x : Tally}
    (hp : P ⊆ v.E) (he : ∀ p∈v.E,3≤p)
    (hr : Valid v P up r) (hm : sign up*r.m ≤ x.net) (hc : r.e≤x.e.val) :
    Valid v P up (x.out up).val := by
  cases up with
  | true =>
    rw [out,ite_eq_left rfl]
    refine hr.relax he ?_ hc
    simp only [sign,ite_true,one_mul,Ticket.val]
    simp only [sign,ite_true,one_mul,net] at hm
    exact hm.trans (read_sub_le _ _)
  | false =>
    by_cases h : x.pos≤x.neg
    · simp only [out,Bool.false_eq_true,ite_false,h,ite_true]
      refine hr.relax he ?_ hc
      simp only [sign,Bool.false_eq_true,ite_false,neg_one_mul,Ticket.val,read_sub_eq h]
      simp only [sign,Bool.false_eq_true,ite_false,neg_one_mul,net] at hm
      linarith only [hm]
    · simp only [out,Bool.false_eq_true,ite_false,h,Ticket.val_nil]
      exact valid_zero v hp
end Tally
set_option maxHeartbeats 950000 in
def nextTicket (up : Bool) (s : ℕ → Parcel) (r : ℕ → Ticket) (k : ℕ) : Ticket :=
  (Tally.collect up s r (k+1)).out up
set_option maxHeartbeats 950000 in
theorem valid_next {v : Env} {A : List ℕ} {P : Finset ℕ} {up : Bool}
    {k : ℕ} {s : ℕ → Parcel} {r : ℕ → Ticket}
    (he : ∀ p∈v.E,3≤p) (h : Site v P A)
    (hs : ∀ i, (s i).Covers (coeff v A i)) (hk : flipAt up k = true)
    (hr : ∀ j≤k, Valid v P (flipAt up j) (r j).val) :
    Valid v (P ∪ A.toFinset) up (nextTicket up s r k).val := by
  have hh : P ∪ A.toFinset ⊆ v.E :=
    union_subset h.2.1 (fun p hp => (h.2.2 p (List.mem_toFinset.mp hp)).1)
  obtain ⟨hm,hc⟩ := Tally.bounds (up:=up) hs r (k+1)
  exact Tally.sound hh he (valid_blend (r:=fun i => (r i).val) h hk hr) hm hc
end ChenLoghat.Dyn
end

/- CutKernelApprox -/
section
namespace ChenLoghat.Dyn.Approx
open Real
def ceilQ (u v : ℕ) : ℕ := (u + v - 1) / v
lemma ceilQ_le {u v : ℕ} (hv : 0 < v) :
    (u : ℝ) ≤ (v:ℝ) * ceilQ u v := by
  have h : u ≤ v * ceilQ u v := by
    unfold ceilQ
    have a := Nat.mod_add_div (u+v-1) v
    have b := Nat.mod_lt (u+v-1) hv
    omega
  exact_mod_cast h
def scale : ℕ := 2^44 * unit57 * 10^12
def squares (x : ℕ) : ℕ → ℕ
  | 0 => x
  | n + 1 => squares (x*x/scale) n
lemma squares_le {x : ℕ} {t : ℝ} (hx : (x:ℝ) ≤ (scale:ℝ) * exp t) (n : ℕ) :
    (squares x n:ℝ) ≤ (scale:ℝ) * exp (2^n*t) := by
  induction n generalizing x t with
  | zero => simpa [squares] using hx
  | succ n ih =>
    have hs : 0 < (scale:ℝ) := by exact_mod_cast (by decide : 0 < scale)
    have hy : ((↑(x*x/scale : ℕ)):ℝ) * (scale:ℝ) ≤ (x:ℝ) * x := by
      exact_mod_cast Nat.div_mul_le_self (x*x) scale
    rw [squares,pow_succ,mul_assoc, two_mul]
    apply ih
    rw [exp_add]
    apply (mul_le_mul_iff_left₀ hs).mp
    refine hy.trans ?_
    have h := mul_self_le_mul_self (Nat.cast_nonneg x) hx
    exact h.trans_eq (by ring)
def test (m l r : ℕ) : Bool :=
  decide (m * scale ≤ squares (scale+l*10^12) 44 ∧ unit57^2 ≤ m*r^2)
lemma test_ok {m l r : ℕ} (hm : 0 < m) (h : test m l r = true) :
    log m * unit57 ≤ (l:ℝ) ∧ (unit57:ℝ)^2 ≤ (m:ℝ)*r^2 := by
  obtain ⟨h₁,h₂⟩ := of_decide_eq_true h
  refine ⟨?_,by exact_mod_cast h₂⟩
  have hu : 0 < (unit57:ℝ) := by exact_mod_cast (by decide : 0 < unit57)
  have hs : 0 < (scale:ℝ) := by exact_mod_cast (by decide : 0 < scale)
  let t := (l:ℝ) / unit57 / 2^44
  have h0 : ((↑(scale + l*10^12 : ℕ)):ℝ) ≤ (scale:ℝ) * exp t := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp t) hs.le)
    unfold scale t
    push_cast
    field_simp
    apply le_of_eq
    ring
  have hh : (m:ℝ)*scale ≤ (↑(squares (scale+l*10^12) 44):ℝ) := by exact_mod_cast h₁
  have hk := hh.trans (squares_le h0 44)
  rw [show (2:ℝ)^44*t = (l:ℝ)/unit57 by unfold t; field_simp, mul_comm (scale:ℝ)] at hk
  exact (le_div_iff₀ hu).mp ((log_le_iff_le_exp (Nat.cast_pos.mpr hm)).mpr
    ((mul_le_mul_iff_left₀ hs).mp hk))
end ChenLoghat.Dyn.Approx
end

/- CutKernelPrimeCore -/
section
namespace ChenLoghat.Dyn.PrimeBand
set_option maxHeartbeats 500000 in
def block (a : ℕ) : ℕ → ℕ
  | 0 => a+1
  | k+1 => block a k * block (a+2^k) k
set_option maxHeartbeats 500000 in
lemma fact_block (a k : ℕ) : a.factorial * block a k = (a+2^k).factorial := by
  induction k generalizing a with
  | zero => simp [block,Nat.factorial_succ,mul_comm]
  | succ k ih => rw [block,← mul_assoc,ih,ih,pow_succ,mul_two,add_assoc]
set_option maxHeartbeats 500000 in
lemma fact (k : ℕ) : block 0 k = (2^k : ℕ).factorial := by
  simpa using fact_block 0 k
set_option maxHeartbeats 500000 in
def decode (p w : ℕ) : ℕ → List ℕ
  | 0 => [p]
  | n+1 => p :: decode (p+2*(w % 64+1)) (w/64) n
set_option maxHeartbeats 500000 in
def top (p w : ℕ) : ℕ → ℕ
  | 0 => p
  | n+1 => top (p+2*(w % 64+1)) (w/64) n
set_option maxHeartbeats 500000 in
lemma top_ge (p w n : ℕ) : p ≤ top p w n := by
  induction n generalizing p w with
  | zero => exact le_rfl
  | succ n ih =>
    rw [top]
    exact le_trans (Nat.le_add_right _ _) (ih _ _)
set_option maxHeartbeats 500000 in
lemma bounds {p w n x : ℕ} (hx : x ∈ decode p w n) : p ≤ x ∧ x ≤ top p w n := by
  induction n generalizing p w with
  | zero =>
    simp only [decode,List.mem_singleton] at hx
    subst x
    exact ⟨le_rfl,le_rfl⟩
  | succ n ih =>
    rw [decode,List.mem_cons] at hx
    rcases hx with rfl|h
    · exact ⟨le_rfl,top_ge _ _ _⟩
    obtain ⟨h₁,h₂⟩ := ih h
    exact ⟨le_trans (Nat.le_add_right _ _) h₁,h₂⟩
set_option maxHeartbeats 500000 in
lemma ordered (p w n : ℕ) : (decode p w n).Pairwise (· < ·) := by
  induction n generalizing p w with
  | zero => simp [decode]
  | succ n ih =>
    rw [decode,List.pairwise_cons]
    exact ⟨fun q h => lt_of_lt_of_le (by omega) (bounds h).1,ih _ _⟩
set_option maxHeartbeats 500000 in
inductive Part where
  | leaf (p w n : ℕ)
  | cat (a b : Part)
namespace Part
set_option maxHeartbeats 500000 in
def first : Part → ℕ
  | leaf p _ _ => p
  | cat a _ => a.first
set_option maxHeartbeats 500000 in
def last : Part → ℕ
  | leaf p w n => top p w n
  | cat _ b => b.last
set_option maxHeartbeats 500000 in
def items : Part → List ℕ
  | leaf p w n => decode p w n
  | cat a b => a.items ++ b.items
set_option maxHeartbeats 500000 in
def product : Part → ℕ
  | leaf p w n => (decode p w n).prod
  | cat a b => a.product * b.product
set_option maxHeartbeats 500000 in
def valid : Part → Bool
  | leaf _ _ _ => true
  | cat a b => a.valid && b.valid && decide (a.last < b.first)
set_option maxHeartbeats 500000 in
lemma product_eq (a : Part) : a.product = a.items.prod := by
  induction a with
  | leaf p w n => rfl
  | cat a b ha hb => rw [product,items,List.prod_append,ha,hb]
set_option maxHeartbeats 500000 in
lemma valid_bounds {a : Part} (ha : a.valid = true) :
    a.first ≤ a.last ∧ ∀ p ∈ a.items, a.first ≤ p ∧ p ≤ a.last := by
  induction a with
  | leaf p w n => exact ⟨top_ge p w n,fun _ h => bounds h⟩
  | cat a b ia ib =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ha
    obtain ⟨⟨h₁,h₂⟩,h⟩ := ha
    obtain ⟨al,aa⟩ := ia h₁
    obtain ⟨bl,bb⟩ := ib h₂
    rw [first,last,items]
    refine ⟨al.trans (h.le.trans bl),fun p hp => ?_⟩
    rcases List.mem_append.mp hp with hp|hp
    · exact ⟨(aa p hp).1,(aa p hp).2.trans (h.le.trans bl)⟩
    · exact ⟨al.trans (h.le.trans (bb p hp).1),(bb p hp).2⟩
set_option maxHeartbeats 500000 in
lemma mono {a : Part} (ha : a.valid = true) : a.items.Pairwise (· < ·) := by
  induction a with
  | leaf p w n => exact ordered p w n
  | cat a b ia ib =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ha
    obtain ⟨⟨h₁,h₂⟩,h⟩ := ha
    rw [items,List.pairwise_append]
    exact ⟨ia h₁,ib h₂,fun p hp q hq =>
      lt_of_le_of_lt ((valid_bounds h₁).2 p hp).2
        (lt_of_lt_of_le h ((valid_bounds h₂).2 q hq).1)⟩
end Part
set_option maxHeartbeats 500000 in
lemma divides_product {p : ℕ} {l : List ℕ} (h : p ∈ l) : p ∣ l.prod := by
  induction l with
  | nil => simp at h
  | cons q l ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp h with rfl|h
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih h) _
set_option maxHeartbeats 500000 in
lemma of_product {p : ℕ} {l : List ℕ} (h : p ∣ l.prod) (hp : p.Prime)
    (hl : ∀ q ∈ l, q.Prime) : p ∈ l := by
  induction l with
  | nil =>
    exfalso
    exact hp.not_dvd_one h
  | cons q l ih =>
    rw [List.prod_cons] at h
    rw [List.mem_cons]
    rcases hp.dvd_mul.mp h with hq|hl'
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (hl q (by simp))).mp hq)
    · exact Or.inr (ih hl' (fun q hq => hl q (by simp [hq])))
set_option maxHeartbeats 500000 in
structure Certified (a b : ℕ) (l : List ℕ) : Prop where
  mono : l.Pairwise (· < ·)
  mem : ∀ p : ℕ, p ∈ l ↔ a < p ∧ p.Prime ∧ p ≤ b
set_option maxHeartbeats 500000 in
theorem Certified.append {a b c : ℕ} {l r : List ℕ}
    (hl : Certified a b l) (hr : Certified b c r) (hab : a ≤ b) (hbc : b ≤ c) :
    Certified a c (l++r) := by
  constructor
  · rw [List.pairwise_append]
    exact ⟨hl.mono,hr.mono,fun p hp q hq =>
      lt_of_le_of_lt ((hl.mem p).mp hp).2.2 ((hr.mem q).mp hq).1⟩
  intro p
  rw [List.mem_append,hl.mem,hr.mem]
  constructor
  · rintro (⟨hp,hp',h⟩|⟨hp,hp',h⟩)
    · exact ⟨hp,hp',h.trans hbc⟩
    · exact ⟨lt_of_le_of_lt hab hp,hp',h⟩
  · rintro ⟨hp,hp',h⟩
    rcases le_or_gt p b with hq|hq
    · exact .inl ⟨hp,hp',hq⟩
    · exact .inr ⟨hq,hp',h⟩
set_option maxHeartbeats 500000 in
def clean (a b u inv : ℕ) (d : Part) : Bool :=
  d.valid && decide (1 ≤ a ∧ a < d.first ∧ d.last ≤ b ∧ b ≤ u^2 ∧
    (d.product * inv) % u.factorial = 1)
set_option maxHeartbeats 500000 in
theorem clean_of {a b u inv : ℕ} {d : Part} (h : clean a b u inv d = true) :
    d.items.Pairwise (· < ·) ∧ ∀ p ∈ d.items, a < p ∧ p.Prime ∧ p ≤ b := by
  obtain ⟨h₀,h⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨ha,h₁,h₂,h₃,h₄⟩ := of_decide_eq_true h
  refine ⟨Part.mono h₀,fun p hp => ?_⟩
  have ht := (Part.valid_bounds h₀).2 p hp
  have hl := h₁.trans_le ht.1
  have hu := ht.2.trans h₂
  refine ⟨hl,?_,hu⟩
  by_contra hn
  have hq := Nat.minFac_prime (n:=p) (by omega)
  have hs : p.minFac ≤ u := by
    have ho := (Nat.minFac_sq_le_self (by omega) hn).trans (hu.trans h₃)
    nlinarith only [ho]
  have hd := hq.dvd_factorial.mpr hs
  have hh := (Nat.minFac_dvd p).trans (divides_product hp)
  rw [← d.product_eq] at hh
  have hk := (Nat.dvd_mod_iff hd).mpr (dvd_mul_of_dvd_left hh inv)
  rw [h₄] at hk
  exact hq.not_dvd_one hk
set_option maxHeartbeats 500000 in
def full (k : ℕ) (d : Part) : Bool :=
  decide ((block 0 k ^ 4 * d.product) % block 0 (k+1) = 0)
set_option maxHeartbeats 500000 in
theorem combined {d : Part} {k u inv : ℕ}
    (h : clean (2^k) (2^(k+1)) u inv d = true)
    (f : full k d = true) :
    Certified (2^k) (2^(k+1)) d.items := by
  obtain ⟨ho,hp⟩ := clean_of h
  refine ⟨ho,fun p => ⟨hp p,?_⟩⟩
  rintro ⟨ha,hp',hb⟩
  have hdiv := Nat.dvd_of_mod_eq_zero (of_decide_eq_true f)
  rw [fact,fact,d.product_eq] at hdiv
  have hd := (hp'.dvd_factorial.mpr hb).trans hdiv
  rcases hp'.dvd_mul.mp hd with hk|hm
  · exact absurd (hp'.dvd_factorial.mp (hp'.dvd_of_dvd_pow hk)) (not_le.mpr ha)
  · exact of_product hm hp' (fun q hq => (hp q hq).2.1)
end ChenLoghat.Dyn.PrimeBand
end

/- CutKernelApproxChecked -/
section
namespace ChenLoghat.Dyn.Approx
open Real
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
def logHi (m : ℕ) : ℕ :=
  5703782474665570044357339956970934865145693732138811569035945433356869753563485683579767347568017260902656767538022775673323267180566988092298956664266881215662960480144565948221576856559918108285652489180277564897423817056454468976525641907070947563835466934256347896031785631211781830562762111369956240175061965620400865726561677109767556131281063975609471795193560580206630456021188208885598421959007559471137961055909869805195587248658409558349630879055797298259955575949103155557215403218655683445037705564520407331556068163102455568280617085552959584930554907608490455451774444885541263545167553733426702755333894887365529429087520552545293914055214609178715517452896473551342874617355093883366365505331535941550125821055354971682253025493061443349548893772616554847969334995480638923350547646355194054722706736805468060141144546383180503454595855141535455321115366545103845357454467373716755442417710530543807930893254337220035635429345628963542495001749054205349992815416100402213541164605186454071717714695402677381881539816270152653936275463615389071729825538449506279853798973535495375278407693537063802813653659760150305361292165718535658627468153518581334855347107530726534233425197353375380797105332718793274532787616879853230099791475318119993853531320597905053082676974105303304908068529831736655752933048247335288267030703528320372874652781146592395272999558572526785815907252626901889135257495372036525227342805552470240721695241747015068523644196283852311086168635225746673722522035582508752149357576175209486152850520400668708551984970312745192956850899518738580584951817835503015176149732582517048399504751647859739325159055299223515329159450651474944768225141663556511513579843705951298987149325123963979412511799381242551119877883655105945473909509986642783350937502008155087596335241508140436499350751738152425068904202229506259503303550562458053575049856007258504342511692850369526024225030437921401502388052085550172798368235010635294105500394630595449972122737734990432586787498360662171749767337424294969813299585496284463026849558270576104948759890387494164242261849344739331394927253685166491998092583749126548857454905274778447489783979995948903491282304882801922595487519732321048675344504644859812404370485203026392848441870864674836281906960482831373731148202815656144812184355381480402104474247957905456054787491742791477912349312047706846244744762173934806475359019111547449321283724736198448403472738781872147184988713044709530201321470048036580146913478822384682131227133467282883447046634390941214653960350166464439089915046347289882384624972813293461512051685046051701859974595119850143458496747867945747109785124564348191476455387689160945432947822794532599493162452178857705845108595065254499809670339448863636974144773368144874465908118663445434729626244426512564994430816798852441884060780544067192472734394449154681438202663468243694478524764356708826698434380542186243307333402954317488113545430406509321342904594411574276666119025426267987705042484952420584234106504606421950770518542046926193994189654742035417438726990441588830833684143134726400412713438505441108738641824094344562231407753744391440604430105554043051267843402535169074440073331852413988984046573397029191356139512437185903931825632733391202300543738918202981193871201010916385014760171938286413964983806662489779378418963392737612001157023737669618292371357206671336888794541223663561646138363758615973536109179126533583518938465355534806149835263605246253496507561475346573590280834339872044943401197381671336729582999533322045101843295836866013325809653803032188758248773178053830356313549421593830910424533673044522437732299573227356229444389791752890371757905283321334406527725887222482708050201111263905732962425649493574702484906649797239789527280723025850930032197224577345207944154168819459101490641791759469237160943791244313862943611281098612288677069314718056800000000000080000000000000 / (10^13)^m % (10^13)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
def rootHi (m : ℕ) : ℕ :=
  57735026919005783149319700579284446370058025885319005812381937200582222509740058321184352005842062378400585205735990058621038177005872202195200588235294120058925565099005902813361100591312395990059234887776005933908291000594438298280059549133418005965499862800597614304670059868434009005997601439100600841768130060192926543006030226891600604122093340060522753267006063390626000607456739240060858061946006097107608500610847221790061199006137006131393394900614295116840061545745490006166264159800617802063220061898446060006201736729500621369766010062257280637006237828615600625000000000062622429109006274558051400628694613470062994078835006311944031000632455532040063372425053006350006350100636284762980063757671307006388765650000640184399670064150029910006428243465400644156626410064549722437006468462273600648203723560064956980247006509445549100652328073060065372045047006551217820900656532164300065795169496006593804734000660818600460066226617854006637233116000665190105240066666666667006681531047900669649530190067115605522006726727940000674199862470067573737840006772854614800678844233310068041381744006819943394800683585927030068518870983006868028197500688428390830069006555935006917144638700693375245290069504804686006967330143000698430295770070014004202007018624063500703597544740070534561586007071067811900708881205010071066905452007124704998800714285714290071611487404007179581586200719815750750072168783649007235746053000725476250120072739296746007293249574900731272424130073323557511007352146221000737209780780073922127096007412493166700743294146250074535599250007474350927600749531689000075164602801007537783614500755928946020075809804358007602859212700762492851670076471911291007669649888500769230769240077151674982007738232325400776150525710077849894417007808688094500783260449990078567420132007881104062400790569415050079305158572007955572841800798086884470080064076903008032193289100805822964030080845208346008111071056600813788458780081649658093008192319205200821994936530082478609885008276058886100830454798540083333333334008362420100100839181358300084215192107008451542547300848188929680085125653076008543576577200857492925720086066296583008638684255900867109969530087038827978008737040566700877058019310088045090633008838834764900887356509420089087080638008944271910000898026510140090166963467009053574604300909090909100091287092918009166984970300920574617900092450032705009284766908900932504808250093658581159009407208683900944911182530094915799576009534625892500957826285230096225044865009667364890500971285862360097590007295009805806757000985329278170099014754298009950371902101000000000000100503781526010101525445601015346165140102062072616010259783520901031421246260103695169474010425720702901048284836730105409255339010599978800101066003581780107211253484010783277320401084652289100109108945118010976425999001104315260750111111111112011180339887501125087900930113227703415011396057646001147078669360115470053838011624763874401170411471970117851130198011867816582001195228609340120385853086012126781251901221694443570123091490980012403473459001250000000000125988157670012700012700101280368799330129099444874013018891098101313064328600132453235707013363062095701348399724930136082763488013736056394901386750490570140028008403014142135623801428571428580144337567298014586499149801474419561550149071198500015075567228901524985703330154303349963015617376188901581138830090160128153806016222142113101643989873060166666666667016903085094601714985851430174077655956017677669529701796053020270182574185836018569533817801889822365050192450089730019611613513902000000000000204124145232020851441405802132007163560218217890236022360679775002294157338710235702260396024253562503702500000000000258198889748026726124191302773500981130288675134595030151134457803162277660170333333333334035355339059403779644730100408248290464044721359550005000000000000577350269190070710678118710000000000000000000000000 / (10^13)^m % (10^13)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
def band (a b : ℕ) : Bool :=
  (List.range (b-a)).all fun i => test (a+i+1) (logHi (a+i+1)) (rootHi (a+i+1))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
lemma band_ok {a b m : ℕ} (h : band a b = true) (ha : a < m) (hb : m ≤ b) :
    test m (logHi m) (rootHi m) = true := by
  have ht := List.all_eq_true.mp h (m-a-1) (List.mem_range.mpr (by omega))
  simpa only [show a+(m-a-1)+1=m by omega] using ht
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem checked (m : ℕ) (hm : 0 < m) (h : m ≤ 300) :
    log m * unit57 ≤ (logHi m:ℝ) ∧ (unit57:ℝ)^2 ≤ (m:ℝ)*(rootHi m:ℝ)^2 := by
  apply test_ok hm
  by_cases h50 : m ≤ 50
  · exact band_ok (a:=0) (b:=50) (by decide +kernel) (by omega) (by omega)
  by_cases h100 : m ≤ 100
  · exact band_ok (a:=50) (b:=100) (by decide +kernel) (by omega) (by omega)
  by_cases h150 : m ≤ 150
  · exact band_ok (a:=100) (b:=150) (by decide +kernel) (by omega) (by omega)
  by_cases h200 : m ≤ 200
  · exact band_ok (a:=150) (b:=200) (by decide +kernel) (by omega) (by omega)
  by_cases h250 : m ≤ 250
  · exact band_ok (a:=200) (b:=250) (by decide +kernel) (by omega) (by omega)
  exact band_ok (a:=250) (b:=300) (by decide +kernel) (by omega) (by omega)
end ChenLoghat.Dyn.Approx
end

/- CutKernelPrimeBounds -/
section
namespace ChenLoghat.Dyn
open Approx Real
set_option maxHeartbeats 750000 in
set_option maxRecDepth 12000 in
def Cut (t : ℝ) (n : ℕ) : Prop := (n:ℝ) < exp t ∧ exp t < (n:ℝ)+1
set_option maxHeartbeats 750000 in
set_option maxRecDepth 12000 in
def expCheck (a b n : ℕ) : Bool :=
  let d := 2^44 * b
  decide (0 < b ∧ a ≤ d ∧
    n * scale < squares (scale * (d+a) / d) 44 ∧
    scale < (n+1) * squares (scale * (d-a) / d) 44)
set_option maxHeartbeats 750000 in
set_option maxRecDepth 12000 in
private theorem lower_exp {c d : ℕ} {t : ℝ} (hd : 0 < d)
    (h : (c:ℝ) / d ≤ t+1) :
    ((squares (scale*c/d) 44:ℕ):ℝ) ≤ (scale:ℝ)*exp (2^44*t) := by
  have he : (↑(scale*c/d:ℕ):ℝ)*(d:ℝ) ≤ (scale:ℝ)*c := by
    exact_mod_cast Nat.div_mul_le_self (scale*c) d
  apply squares_le
  refine le_trans ((le_div_iff₀ (Nat.cast_pos.mpr hd)).mpr he) ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (h.trans (add_one_le_exp _)) (Nat.cast_nonneg _)
set_option maxHeartbeats 750000 in
set_option maxRecDepth 12000 in
theorem exp_cut {a b n : ℕ} (h : expCheck a b n = true) :
    Cut ((a:ℝ)/b) n := by
  let d := 2^44*b
  obtain ⟨hb,ha,hl,hr⟩ := of_decide_eq_true h
  have hd : 0 < d := by unfold d;positivity
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hs : 0 < (scale:ℝ) := Nat.cast_pos.mpr (by decide)
  have hb' : 0 < (b:ℝ) := Nat.cast_pos.mpr hb
  let t := (a:ℝ) / d
  have ht : 2^44*t = (a:ℝ)/b := by
    unfold t d
    push_cast
    field_simp
    ring
  have hp := lower_exp (t:=t) (c:=d+a) hd (by
    rw [Nat.cast_add,add_div,div_self hd'.ne',add_comm])
  have hm := lower_exp (t:=-t) (c:=d-a) hd (by
    rw [Nat.cast_sub ha,sub_div,div_self hd'.ne',sub_eq_add_neg,add_comm])
  rw [ht,mul_comm (scale:ℝ)] at hp
  rw [mul_neg,ht,exp_neg] at hm
  constructor
  · have hs₁ : (n:ℝ)*scale < ((squares (scale*(d+a)/d) 44:ℕ):ℝ) := by
      exact_mod_cast hl
    exact (mul_lt_mul_iff_left₀ hs).mp (hs₁.trans_le hp)
  · have hs₂ : (scale:ℝ) < ((n:ℝ)+1)*((squares (scale*(d-a)/d) 44:ℕ):ℝ) := by
      exact_mod_cast hr
    have hx := hs₂.trans_le (mul_le_mul_of_nonneg_left hm (by positivity))
    have hx' : (1:ℝ) < ((n:ℝ)+1) / exp ((a:ℝ)/b) := by
      apply (mul_lt_mul_iff_left₀ hs).mp
      rw [one_mul,div_eq_mul_inv]
      exact hx.trans_eq (by ring)
    simpa only [one_mul] using (lt_div_iff₀ (exp_pos _)).mp hx'
set_option maxHeartbeats 750000 in
set_option maxRecDepth 12000 in
theorem Cut.le {n p : ℕ} {t : ℝ} (h : Cut t n) :
    (p:ℝ) ≤ exp t ↔ p ≤ n := by
  constructor
  · intro hp
    have hq : (p:ℝ) < ((n+1:ℕ):ℝ) := by push_cast; exact hp.trans_lt h.2
    exact Nat.le_of_lt_succ (Nat.cast_lt.mp hq)
  · intro hp
    exact (Nat.cast_le.mpr hp).trans h.1.le
set_option maxHeartbeats 750000 in
set_option maxRecDepth 12000 in
theorem Cut.lt {n p : ℕ} {t : ℝ} (h : Cut t n) :
    (p:ℝ) < exp t ↔ p ≤ n :=
  ⟨fun hp => h.le.mp hp.le,fun hp => (Nat.cast_le.mpr hp).trans_lt h.1⟩
set_option maxHeartbeats 750000 in
set_option maxRecDepth 12000 in
def apIndex : ℕ → ℕ
  | 76 => 115
  | 84 => 190
  | 92 => 314
  | 100 => 518
  | 108 => 854
  | 116 => 1408
  | 124 => 2321
  | 132 => 3827
  | 140 => 6310
  | 148 => 10404
  | _ => 0
set_option maxHeartbeats 750000 in
set_option maxRecDepth 12000 in
def groupIndex : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 6
  | 6 => 8
  | 7 => 12
  | 8 => 17
  | 9 => 23
  | 10 => 33
  | 11 => 46
  | 12 => 64
  | 13 => 90
  | 14 => 125
  | 15 => 175
  | 16 => 244
  | 17 => 341
  | 18 => 476
  | 19 => 665
  | 20 => 928
  | 21 => 1295
  | 22 => 1808
  | 23 => 2523
  | 24 => 3521
  | 25 => 4914
  | 26 => 6859
  | 27 => 9572
  | 28 => 13359
  | 29 => 18645
  | 30 => 26021
  | 31 => 36315
  | 32 => 50682
  | 33 => 70732
  | 34 => 98715
  | 35 => 137768
  | 36 => 192272
  | 37 => 268337
  | 38 => 374494
  | 39 => 522649
  | _ => 0
set_option maxHeartbeats 750000 in
set_option maxRecDepth 12000 in
theorem ap_cut (z : ℕ) (hz : z ∈ [76,84,92,100,108,116,124,132,140,148]) :
    Cut ((z:ℝ)/16) (apIndex z) := by
  have hh : ([76,84,92,100,108,116,124,132,140,148] : List ℕ).all
      (fun j => expCheck j 16 (apIndex j)) = true := by decide +kernel
  have h := List.all_eq_true.mp hh z hz
  simpa only [Nat.cast_ofNat] using (exp_cut (a:=z) (b:=16) (n:=apIndex z) h)
set_option maxHeartbeats 750000 in
set_option maxRecDepth 12000 in
theorem group_cut (j : ℕ) (hj : j < 40) :
    Cut (((j:ℝ)+0.5)/3) (groupIndex j) := by
  have hh : (List.range 40).all
      (fun i => expCheck (2*i+1) 6 (groupIndex i)) = true := by decide +kernel
  have h := List.all_eq_true.mp hh j (List.mem_range.mpr hj)
  rw [show ((j:ℝ)+0.5)/3=((↑(2*j+1:ℕ):ℝ)/(6:ℕ)) by push_cast;ring]
  exact exp_cut h
end ChenLoghat.Dyn
end

/- CutKernelApproxAtom -/
section
namespace ChenLoghat.Dyn.Approx
open Real
set_option maxHeartbeats 1000000 in
def atomAt (p m k : ℕ) : Atom :=
  let s := m * 4^k
  ⟨p, logHi m + k*logHi 4 + ceilQ ((p-s)*unit57) s,
    ceilQ (rootHi m*(p+s)) (2*p*2^k)⟩
set_option maxHeartbeats 1000000 in
lemma log_bound {m p : ℕ} (k : ℕ) (hp : 0 < p) (hm : 0 < m) (hm' : m ≤ 300) :
    log p * unit57 ≤ ((atomAt p m k).l : ℝ) := by
  let s := m*4^k
  have hs : 0 < s := by unfold s; positivity
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr hp
  have u := checked m hm hm'
  have v := checked 4 (by decide) (by decide)
  have hlog : log s * unit57 ≤ (logHi m:ℝ)+(k:ℝ)*logHi 4 := by
    dsimp only [s]
    rw [Nat.cast_mul,Nat.cast_pow,log_mul (by positivity) (by positivity),log_pow]
    push_cast
    rw [add_mul,mul_assoc]
    exact add_le_add u.1 (mul_le_mul_of_nonneg_left v.1 (Nat.cast_nonneg _))
  have hdelta : (p:ℝ)/(s:ℝ)-1 ≤ (↑(p-s:ℕ):ℝ)/(s:ℝ) := by
    rw [div_sub_one hs'.ne',div_le_div_iff_of_pos_right hs']
    by_cases h : s ≤ p
    · rw [Nat.cast_sub h]
    exact le_trans (sub_nonpos.mpr (Nat.cast_le.mpr (le_of_not_ge h))) (Nat.cast_nonneg _)
  have hq := ceilQ_le (u:=(p-s)*unit57) hs
  rw [Nat.cast_mul] at hq
  have ha := mul_le_mul_of_nonneg_right
    ((log_le_sub_one_of_pos (div_pos hp' hs')).trans hdelta) (Nat.cast_nonneg unit57 (α:=ℝ))
  rw [log_div hp'.ne' hs'.ne',sub_mul,div_mul_eq_mul_div] at ha
  rw [mul_comm (s:ℝ)] at hq
  have hb := ha.trans ((div_le_iff₀ hs').mpr hq)
  change log p * unit57 ≤ ((↑(logHi m + k*logHi 4 + ceilQ ((p-s)*unit57) s : ℕ)):ℝ)
  push_cast
  exact le_trans (sub_le_iff_le_add'.mp hb) (add_le_add hlog le_rfl)
set_option maxHeartbeats 1000000 in
lemma root_bound {m p : ℕ} (k : ℕ) (hp : 0 < p) (hm : 0 < m) (hm' : m ≤ 300) :
    √(1/(p:ℝ)) * unit57 ≤ ((atomAt p m k).r : ℝ) := by
  let s := m*4^k
  have hu := (checked m hm hm').2
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr hp
  have hd : 0 < 2*p*2^k := by positivity
  have hq := ceilQ_le (u:=rootHi m*(p+s)) hd
  change _ ≤ (↑(ceilQ (rootHi m*(p+s)) (2*p*2^k)):ℝ)
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos (α:=ℝ) |>.mpr hd)).mp
  refine le_trans ?_ hq
  push_cast
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  calc
    _ = 4*(p:ℝ)*4^k*(unit57:ℝ)^2 := by
      have hk : ((2:ℝ)^k)^2=(4:ℝ)^k := by rw [←pow_mul, mul_comm k 2, pow_mul]; norm_num
      simp only [mul_pow,hk,sq_sqrt (show 0 ≤ 1/(p:ℝ) by positivity)]
      field_simp
      ring
    _ ≤ 4*(p:ℝ)*4^k*((m:ℝ)*(rootHi m:ℝ)^2) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = (rootHi m:ℝ)^2 * (4*(p:ℝ)*s) := by unfold s;push_cast;ring
    _ ≤ _ := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      nlinarith only [sq_nonneg ((p:ℝ)-s)]
set_option maxHeartbeats 1000000 in
def atom (p : ℕ) : Atom :=
  let k := if p ≤ 300 then 0 else p.log2 / 2 - 2
  let m := max 1 (min 300 (p/4^k))
  atomAt p m k
set_option maxHeartbeats 1000000 in
theorem atom_p (p : ℕ) : (atom p).p = p := rfl
set_option maxHeartbeats 1000000 in
theorem atom_sound {p : ℕ} (hp : 3 ≤ p) (h : p.Prime) : (atom p).Sound := by
  let k := if p ≤ 300 then 0 else p.log2 / 2 - 2
  let m := max 1 (min 300 (p/4^k))
  have hm : 0 < m := by unfold m;omega
  have hm' : m ≤ 300 := by unfold m;omega
  exact ⟨hp,h,log_bound k h.pos hm hm',root_bound k h.pos hm hm'⟩
end ChenLoghat.Dyn.Approx
end

/- CutKernelPrimeTo19 -/
section
namespace ChenLoghat.Dyn.PrimeBand
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
def part18 : Part := (.cat
  (.cat
  (.cat
  (.cat
  (.cat
  (.cat
  (.cat
  (.cat
  (.leaf 262147 215106652059068038720643235726588109380176008150903519453354105846795046718916141793946800726827260314436084710072906152609457911346808553473 78)
  (.leaf 263171 2346916177424374043534648954110670063727130517525822669163671167140112232999774713461778763680286308552038196736921978182611270042722916647109 79))
  (.cat
  (.leaf 264101 131009232605689698292377392497914803260035231764799744373838588912899031185498179966547365206494851828140480748293004485007553263100743655813 78)
  (.leaf 265123 7645276743774016834848133929409892063306834735062383553942261577413637001417776836470419605256147865472030824228285929791115072718146699280706 79)))
  (.cat
  (.cat
  (.leaf 266083 108671294499396639687393700330953304797515083160486902318071957285385536962080337502679727597659671037961106852656693335256945489785000304706 78)
  (.leaf 267049 8397007969588014258677584940637226461819107635409405108369877395987928334818188779775447189217124533920909137522214837416835575562881552876567 79))
  (.cat
  (.leaf 267863 1560217748549767000929025188612168794481034134401405903578550235750682189038105378418036670849799310802803356268667573609284662076662014812422 79)
  (.leaf 268937 9169760161273943662216682883868422678212783393978725544582101321937690235747479879021021351258442566839930030133950320117304514440999535648847 79))))
  (.cat
  (.cat
  (.cat
  (.leaf 269939 36685005656447333758356578785800333095557726573840719071834677676187052103324362992129422278342254685116823247878914073286124458855893618819 78)
  (.leaf 270859 3835106521568027510795337946944904579922590426339275895832505454593535992518637561043337221874837986314970306753955064393253328025733200363923 79))
  (.cat
  (.leaf 271897 87828294049107091297968866161314603077944255684475867363339104165748056442497495512009547778494100913505087787332654864705763154638906077634 78)
  (.leaf 272887 8384544141228854764562796940632694712639721047421481644391366750507307877962569049444766348821934909334613969264624995693330488936668859474119 79)))
  (.cat
  (.cat
  (.leaf 273971 36685418629303291659304046062342885030072316030556773370764509512977602822028107707413942928859181911142333933802297047515128493162846503427 78)
  (.leaf 274957 1524483447523954587479631735078806960486721139332423628754031303428373345587151015551867605421737831811469274490153242410476690923572719292737 79))
  (.cat
  (.leaf 275939 7657560000224571415229652770746005464555340969904953915873522609268265325884121191468227532564235997302037204945854394873042931572280302772864 79)
  (.leaf 276883 1548114653702096439701111236785732025975810962058793214906798719785708963243308251451175252390663520096815822683493732368360885239037799973000 79)))))
  (.cat
  (.cat
  (.cat
  (.cat
  (.leaf 277919 47649004327051921214518292450823735225185930100352172221735929417637010013496513536910535080367046734115426472207555497876650939701318919124 78)
  (.leaf 278903 3120801407718899786555080837969442178163260821643359101708547756029021906403148685145295305632032178564040439440043930978571212439654973841410 79))
  (.cat
  (.leaf 280009 24197963852412525308186471064980102097601310668756905903513610324018224881045005704000056841206221652327411077550499214551140110695293264385 78)
  (.leaf 280939 2334074482352687763202143222588934568718728227399783614681308435025494065774852590354638471569103341667191684878464216479999524463749665923268 79)))
  (.cat
  (.cat
  (.leaf 281867 95471816704306955988377156467501488595000231759425078537329045546059551072861174917983943360815215827205106384800767564648819600792060219529 78)
  (.leaf 282881 2348448126351345873694318314128596132869750439490700040491086052104226953979068729201176250248705654307777538124306759766711759305680472773123 79))
  (.cat
  (.leaf 283961 1548320669136826839514046809507971717728656241867883441707555089899807321948299966158917868072364841076227422865278297453896874826502808572616 79)
  (.leaf 284831 3826366964414262777964968706045878101541831542298761386222798412035770338348088268055353162222898520667243037644925036612738181373957803638912 79))))
  (.cat
  (.cat
  (.cat
  (.leaf 285841 24440410783042028850524954694406324558315603078768416819992038087960611141098991502855718030001889311173337067488251147910413882514854926350 78)
  (.leaf 286999 6920164678881009241739642110702312412711217632767303624899443986753183256692065678560738273388266279051664371571437246063906035952195702113601 79))
  (.cat
  (.leaf 288137 178831582855672583208245840437814570359331536566094950209155486795886867755064574398145350312693799373027772525509235912073151108508715597844 78)
  (.leaf 289103 1536211670165448661476013420221706805502841987375203877948572933214312639307699160680523232213778386862947506511719850304504898731992061865986 79)))
  (.cat
  (.cat
  (.leaf 290039 24209681411545195701224882395997646853791313353716530666299843496662321643702718194915809947877893331290337596650337768135259200152717508736 78)
  (.leaf 291007 3074463889776328471809359031405089596534190194520923462202914527254071680953284494907314740664676920028136982261360801571901298990005230768834 79))
  (.cat
  (.leaf 292057 1548922989860595143433092171412609040403279758424108786354619412402637238749245189641730818593866370333124341351916907020229036958379676795141 79)
  (.leaf 293099 47645874028757010002567698119804089139697974798018460333743142589622892455084104021913005359153360138917481543268868810230375375638162842051 79))))))
  (.cat
  (.cat
  (.cat
  (.cat
  (.cat
  (.leaf 294199 24788109395674945031889977133296768200357096512738552903291807532444822827297950926364164655665212818830944344614858424296706682537010270533 78)
  (.leaf 295153 2347500557866965309879241522432443587880663734958738227555347921913846539861316900015679970704334495008158157098223414617648528409503454986576 79))
  (.cat
  (.leaf 296237 36493532551571329889690643190592890934494071650001479577078804706602801901881297838198164927136547405032580869122366062386624774720022642818 78)
  (.leaf 297191 4620519862590806297733836177496597671791165740441831154739952478688033674695551790735036187334144517787396343698168536710391790101140372722068 79)))
  (.cat
  (.cat
  (.leaf 298247 12845195158563618886877962066516091238564208476826802017676358109789545156031300235689357997417348334241514037248875727349239947545970774662 78)
  (.leaf 299357 3846640176630231761011752310616603276272407955394098679154083277408249196266870345514878819506582446470233152690264293388439195532536248807488 79))
  (.cat
  (.leaf 300347 13063838769623360309824125978238921462740662216609039249441064769741960664930950272379259374114804458090772016948841418381564591348120863404937 79)
  (.leaf 301319 6097918236835956311420663258365110613290751723862689124438135981565966263294774036983347170197040698561386630258621255193090475333761589604357 79))))
  (.cat
  (.cat
  (.cat
  (.leaf 302329 48015058413389408941569857388210041897139202704908646117746011082446072548524846421718446686256922026388016021459982842023436276235414806882 78)
  (.leaf 303337 1691388970944718428871954303255178542735807303270140712930426644423772834477401324806422660546549251508376067369364740375871528769318887367233 79))
  (.cat
  (.leaf 304279 60478799445608203052391213639176527563769316293620490343108572905430058444667034105029677531972682529355457725074394145679653336845828280330 78)
  (.leaf 305147 48204038754975226058623348008604859576448291851094176103334832323573269332006313792530028091853981146096623657410696454164011938794382577950 79)))
  (.cat
  (.cat
  (.leaf 306191 37225775710767288825227738764704148738690495716802885295287261329125282188038635465712787255644569565599780626057878195148923063877885551040 78)
  (.leaf 307147 10699255136725863946800911754319405516005369342088160309722553707821852962264229950875594026207120706261544750697702809532285926568907111137415 79))
  (.cat
  (.leaf 308263 3146482023915013085542843462002165325962468401177287183381863513362202293389351150333221660327263660386318268620046067601268189829272892358669 79)
  (.leaf 309259 3215679885637133353782116500122291047530366022164742715088150289601206424082805645410088189011132292607850947332397981537039288339351387512836 79)))))
  (.cat
  (.cat
  (.cat
  (.cat
  (.leaf 310291 12280908596674403438763849650994185111597256523223384164256123284601137225263602739448961808965690171917544210095365611725526760443909288522 78)
  (.leaf 311323 3906025580566304210006034135329186099764205840113779494573249531351985233591254335713222362652037302282381462442803337100217856284964806730050 79))
  (.cat
  (.leaf 312349 71826344009353010743364028133722087102015539826907039745905109328690754782747509263122050884516592201772724979161806366712213080135551177217 78)
  (.leaf 313331 786343655717419666885487302442413582078226339109844980328661037698103648646618177329232854751138483179015642868490766842870627058725270597888 79)))
  (.cat
  (.cat
  (.leaf 314257 205250762246122826028872957783713302480776611823435837883863450516309070412181689027553157334710670825008848121364265064770185595424452907009 78)
  (.leaf 315361 1632418726004970707306130634186483024791332725873735421271095631034665909263092912155377808304200581597975607929209121268085210186365888647237 79))
  (.cat
  (.leaf 316301 12321737056612034036540550862665815142112928889480446734233132736568416934595201730539830739227210414352505249850164628904500213456700707337 79)
  (.leaf 317279 857419892124334141493506344185847000687984568837244941034052471536480688945884341252759129303112676616082275741573085822824485917625120460820 79))))
  (.cat
  (.cat
  (.cat
  (.leaf 318247 60661962868944430862523699015983557550600427741441241517022177339104117377370616723372100783502815125520456133368706880522539584341980758341 78)
  (.leaf 319169 95643481246378398254050896990394269508207161317838650630723907702430483694902390503382622326100831323381178237603381126432183842485143093766 79))
  (.cat
  (.leaf 320101 12290718221889248705871252226134731160941396814908689449796453120802441526505669757748795884856278737354424571979610348208308952776706376605826 79)
  (.leaf 321163 4597074769571855065340660823334325790047722538842722015787000502893176306378032890481219229996223249520890742372729936388913339808734155121154 79)))
  (.cat
  (.cat
  (.leaf 322097 36100724555472536612430216584214555035085212420927652683685013057315726001257580297792227685383285484360175259983953518800814841431603073029 78)
  (.leaf 323123 49332181790808310625285537170020840922630017222769142529759559430825310693925870861358894322654931805275592581286598992498009854322227302531 79))
  (.cat
  (.leaf 324217 3812045383876452307198612241217672022215667101485428084149566993040888320128177165613864364469333762438668747599586709594878542678968979444162 79)
  (.leaf 325133 3824317922293510210468234975615598457761113379977331799563476506660389427008908997232147534043032955514958286135916666486167764007627587617033 79)))))))
  (.cat
  (.cat
  (.cat
  (.cat
  (.cat
  (.cat
  (.leaf 326101 85971531328165739133664172778930237452871876679092063894524387497239231577333540769780784120503611836061862804567411602273506050882339381381 78)
  (.leaf 327193 48198773289185502442857201924060488605090900666421189979291377086766138856427993312531331763528957190636551904943950314366693580931986620548 79))
  (.cat
  (.leaf 328067 132683140723621256070400741939918642349644280649572279559162565187825181046357140261011932294984860496453136535460357239246646678743860650252 78)
  (.leaf 329177 9934321341910506052798021130873098256463545541366798307420228140462705245655419554268030795912882632359925917668010643114249611691203561005318 79)))
  (.cat
  (.cat
  (.leaf 330133 24971640410375086185551566304985974276309987618995892144086096551006417255541411832143120273699890195817263047109551288963083962677806792962 78)
  (.leaf 331153 4669093045116854172416795695175243046780168597955082899761239109535697764657581654062287811626847407031677678947799357553109144589230997786946 79))
  (.cat
  (.leaf 332117 3193354806184792748022040767150647759234575537642165174950659553926089623243990562334766301475355156556799163771150934353077132292042224828750 79)
  (.leaf 333209 1548498422473706716118075344831288383571820336526756823369019505316682590866491785724723815289304180969046554725581683791122851515054746800264 79))))
  (.cat
  (.cat
  (.cat
  (.leaf 334199 61040007654564909047813839983913495307629919743733714873612833443563623803810452892144316090983865025756227245710627464526181468703579988431 78)
  (.leaf 335171 762904830915481075211371590138247553658068199287837711006927535459973849441166368163088359252624601217826768515904875859370339760157097731072 79))
  (.cat
  (.leaf 336239 12854199035994800282022238119975223569025226042186505285483737125523890181450759379212212107917808372303984212550178778353678171690952032323 78)
  (.leaf 337219 787093701387100023809337468326711369964716184669797548133734551557016337991182170807942135424134230730892294042305008198134410892464625841281 79)))
  (.cat
  (.cat
  (.leaf 338213 61607080303075062415895865945669244673257022310127040201754426261360731082912139764547249538819805939662154847660903542791183743862086852744 78)
  (.leaf 339239 10671373743792936743847670215652892070362006261506355495616723362877177173023728161631589525489520007073668585548999849116015355019895640170755 79))
  (.cat
  (.leaf 340381 3085058336206304948989146258270120956791850828964407176329456880170256421904938514751285792082467084337325482843572403806077600232048493334658 79)
  (.leaf 341323 859108843228399883021554907644631093416676216281397551142473690967366677010616845937323002500146767979095430015791907200683607014105303494788 79)))))
  (.cat
  (.cat
  (.cat
  (.cat
  (.leaf 342343 202637094898335851174481071755719560085073620251234815061862197386294559479557837542411797315748404842398513641223099015802035263394996572481 78)
  (.leaf 343379 9909384913529762645823088122491944852169436369966388412909563175038304341666105780658559631064757877983451676072760125961117076721423607660800 79))
  (.cat
  (.leaf 344327 770824091536612618842526714274141693696499823954944299387690295194602585124514386101861001808936873127715077125601870544003747663049408649 78)
  (.leaf 345473 95463228757991715879463630625676097164119331509120540876599443704395092914989582635827792440506616115171282283079527268700098498151364210882 79)))
  (.cat
  (.cat
  (.leaf 346397 61031385671636099154019673235336167042118333013487718908619558053072087591449564514313974726293888497143134688863924534862142021826528416256 78)
  (.leaf 347341 1585712704945577757463161599162958102738372011596449363203754027814766923397756429031025908762953562532516529674523698792429858912506827785480 79))
  (.cat
  (.leaf 348419 48006335683418872886795374426345503935864004530673273682236534404619634553432860322123378649228173502397466526828559584294884139523014656256 79)
  (.leaf 349403 786334929470881180105725010413104403252928787047155271180231440430088803918416718073997702402683057693239590271888884399597346688775357222914 79))))
  (.cat
  (.cat
  (.cat
  (.leaf 350453 24404340567095263025529931635283026036261923844532672966886175142210837093819719908291860966261106826665235478059440017971426748537402328386 78)
  (.leaf 351401 858344292604097267957649513742547135629295756601086524231863531591655997600268067343894188168558738025441816213751844311955115943481733038469 79))
  (.cat
  (.leaf 352409 3121534154911660303119872554280156561951718967699946724084912673726800195589772602302447626945684019497865791224337081858765447457997569655040 79)
  (.leaf 353459 763654697082855818286517831325594653324923842183961344520192803074111579484361321818100869602465584301026928384635915097636527279911430549509 79)))
  (.cat
  (.cat
  (.leaf 354383 1491612251013449053201720618344930440676995487811264786083329627297544458187854822916726317804475747631613699808034548411803357037283283203 78)
  (.leaf 355379 786021079875503419873549311520480901012453320656458656813805394164197639945123851694078126923815305536076137392241149849972344421649187889426 79))
  (.cat
  (.leaf 356467 3811103407289461108253356851784242058246734853924896267155726485768604508658727278862564835666664847322527145976046589038767130624200163472005 79)
  (.leaf 357587 167507480304403827577291747834892122617921771990246450914131489705274125600713029684552118801415125508987556934103540517312644344339266798082 79))))))
  (.cat
  (.cat
  (.cat
  (.cat
  (.cat
  (.leaf 358591 2428095659112981701391786731086281042688662530412828698916484188892728440029829134213022105458389742238302970064271696824345763153405550658 78)
  (.leaf 359483 3164507766227006379250557376901976165075568206143498181122636748001283304014010515776222991916250024705544041866080611772645052424103060889800 79))
  (.cat
  (.leaf 360781 25145770034308212368997909286945207550625108604702642624223701686222898843874493184013615688836434895527518390293803339641910390713395188106 78)
  (.leaf 361787 785986046087460370997686895678330543024567003648061381214107505686318109919038835362341712314446998627590357250246683094977360467335584686144 79)))
  (.cat
  (.cat
  (.leaf 362759 25506817222474524252745043186605900600715960650049796749278567704645192248117495366906607124254415817800695200800174036741175441207652013588 78)
  (.leaf 363761 799755322198614854070723486406929300975057651623169907279704783574992726460494921240538374982568712224750582150000928086323301253843015221378 79))
  (.cat
  (.leaf 364753 274646469510087349565271839514331944182107491739493673721162153500079955168695710814934434820117596890381346246245178285477346183535183844610 79)
  (.leaf 365759 19839984792872814764334792855568796883060904029179490851196914514680365517859707762511263187904642074673981198024922902615686258483209567752326 79))))
  (.cat
  (.cat
  (.cat
  (.leaf 366791 48579268436223790255618739468672692456523350700575248605514713735270775773999225750120399882374962222890115891587050541946840808345645896201 78)
  (.leaf 367733 1574536331645490140792756444529243097539173775234038021282412228119197231091532416173597459813255282069996364219578729567160979019206591287618 79))
  (.cat
  (.leaf 368791 35934910233659481164831592612516325092649633339854521282752814377955207216460197200816487552983126495113277073097857580514274301471546466308 78)
  (.leaf 369997 11491927871980355590491516790515178920274994171609135675788825897686659007276451893852106944558133032384521520679565350365006709261201470410882 79)))
  (.cat
  (.cat
  (.leaf 371141 59926685213703603808747763131949730769014730614225176140406336908520021476668597209907775092094735105876010091898639624230864326056438968576 78)
  (.leaf 372167 4598787473528088383300295291875584253596552964462413783975727488351321399695187929243295406253037574567496829039355419961203863965227915759746 79))
  (.cat
  (.leaf 373181 834355889756009227157950835357562361199445830189291581141228152913194981221959130536803282372079950027671696651500501322977491658901325094976 79)
  (.leaf 374189 7645279469418542647586100082048972894356067951308985797957244159440288653579373043960628724156328366016908589925365980754352417737048084746694 79)))))
  (.cat
  (.cat
  (.cat
  (.cat
  (.leaf 375157 1326029326447870185634470262393258664895839444248782212946725059126706670492231743880185591519515670192840438408884486858784844737543733378 78)
  (.leaf 376127 3084712862116437690018912336132356023462791442367064472640430133668410521856878142012743222395857208704924564093324996762220781462599340401026 79))
  (.cat
  (.leaf 377171 26439713337348889846341804822899384465755296192895858354464879832424000593052419317727460161007116390785632132373144468081036288962415059200 78)
  (.leaf 378239 24425130595165338349369351664972189564492012948578198172933025280514576601476869335356723526702873672229678960216183646663572166999043610538304 79)))
  (.cat
  (.cat
  (.leaf 379277 109226416876055969071071755045006875602043854322696295280462628548690918282665674455409555386730350060417366988892502344588925094570585522306 78)
  (.leaf 380267 6872722419067371713797125969755514697976359694148473300136134030501911721377659806483890028047964184467674108988722143394073999166083779269120 79))
  (.cat
  (.leaf 381347 9911079992291250498641881653019465643312643049853820743245334929128423079889023574295732726369515011036015531576713692069216441530539301146635 79)
  (.leaf 382463 10717696449889452094878211939737797488880666960314749019079378276600804050579268198300242002879162351099554917434053389757035644111097514693006 79))))
  (.cat
  (.cat
  (.cat
  (.leaf 383483 37042886278840354229512682749917803190698247991406276931433783288771978591840695082943198535912135346325292810654401834514645099019881677698 78)
  (.leaf 384383 1536214943723495355374750049426743354230955643851888501327324780301245912667052777812203187762244418575574295040506750521830039794372977680457 79))
  (.cat
  (.leaf 385417 47640418479633988747813115789920071098379913680515595336691446482184530842053356813550175075445822387202188938264399966824027446513818158215 79)
  (.leaf 386401 1574548049089229983131112697598883386930780377273113992321831328934370681471675180983296273159924425964795448445527106828797467192456311238660 79)))
  (.cat
  (.cat
  (.leaf 387529 171005349066469711708829560277938673635316997363304883379073901075335786599331437130888581608643177155597698425695126754490470224089131795210 78)
  (.leaf 388657 2454098269423228881598367878505965104493971798059140889924871218768937662894749623955279024348837007085037317514827992888487758020056860328455 79))
  (.cat
  (.leaf 389651 8395882778558110453704172112558970368564752655859731563118066574074324142964797098974734424431578258392214374318584440011772634122398515638339 79)
  (.leaf 390539 1717081269164920762395958081036913532301614063296306681066559727055844835056638184271545032748220071182534438806955765114636543842768990634822 79))))))))
  (.cat
  (.cat
  (.cat
  (.cat
  (.cat
  (.cat
  (.cat
  (.leaf 391627 72384513561093816879816244406264296525315815354379658468554531125818764057801343483381883779913185557321171479540501638986679114848427614401 78)
  (.leaf 392519 1646737448884512020630296176258390360172481184132342941215102359243286001479279160941623519416930733532968830967225638512243719332979011756357 79))
  (.cat
  (.leaf 393487 38202648439601458161392246223411565470400859751936688668157500312583585886259178628667633928151698256610949565929962856263008365088679690318 78)
  (.leaf 394501 786893509160534816380181278731459029651457404168551477189147938972622612003191225909729634417617997310036143889446134481858978095090677064130 79)))
  (.cat
  (.cat
  (.leaf 395459 83740634737197591934088827762361942466471283092877445040400505246563149369162200685796791114525284101270151321136610382478291120814511362575 78)
  (.leaf 396577 3251400106248211243556715608319105118483979869135821864611951562893898862055368124755961795402994755772370615334022642110215761806842896089665 79))
  (.cat
  (.leaf 397673 6145744268028349878617627433082113946009953360338104053863897948298154357291528669175001193850332949187508332422673761278567825443356539924742 79)
  (.leaf 398611 9158604076229491654026586339292804230557287214706627790751212484490093057311767146530934087409792447251774594970599371325420758062694445432964 79))))
  (.cat
  (.cat
  (.cat
  (.leaf 399647 119114423244684308141880239582465584688955239303003970187369590056660030412270641016267322030350968749190944536665768491442764924261477929225 78)
  (.leaf 400711 6885003348192216157163630912079957613369410009550272029584004737519267984012149866624868739968380488032086353893370021336149423250757805174788 79))
  (.cat
  (.leaf 401903 12470146342171125373972073868316041862745302255812817039143867162384016412363048593287972348266344193534392179792198327989290935861672190146 78)
  (.leaf 402869 3108521282244747519190596291489376559612801545723259339840478010132208150994533626919306526740269820764161538798403201853879012191790057166085 79)))
  (.cat
  (.cat
  (.leaf 403981 119097028014618395929126156932743202366055926167158043397168236081073682459542782083156865424825676545017042633929118213973256926390796157381 78)
  (.leaf 405073 10718809959704377334812858459335252142075144649826683362821447659061331849142459642309644574115459385596608179580360767913486417018650950733831 79))
  (.cat
  (.leaf 406073 5394576709269634765732631137355152809260689859523176817800728582514470279094986326484003782388247515913361708756261189877800820405911133102793 79)
  (.leaf 407257 24221229745299633249496719578151574057975059298441092431334792692469458198983086831561820373502708672250313511159075298854094476196735901954 79)))))
  (.cat
  (.cat
  (.cat
  (.cat
  (.leaf 408217 109793625909047546732810383592217428636104217577098271961449495725409085787271547528869832827976968360351119638841837544219056080317601304706 78)
  (.leaf 409259 10074641871909651932949614629173899980524490053308398519641421086096710209760179055533164069116913793690326630945381534399241297514207029235840 79))
  (.cat
  (.leaf 410233 71672298972003187586293228215940729465401340871822062544040328486582824399991844116845919939202926413238864410874696377452185180441215000642 78)
  (.leaf 411233 4621630244359689236353878740616356637060598178212177564360273731951873346167617515927060360536302945382747295311446295229164854128055635411203 79)))
  (.cat
  (.cat
  (.leaf 412187 36504839721432074028410135097438029084000850777328872718575459401928955195226202700171068926832346235902070607663508770279382365731508203584 78)
  (.leaf 413263 1608040867571829507398536154689746352316702967707487954192836316093269754896733669264806437783983206841646555230977024510021421307182033937153 79))
  (.cat
  (.leaf 414397 16768722133953967543047970170165401198939111527038656223234794950700665007124642624027366791727603734042811104705734229340428915082761133359623 79)
  (.leaf 415343 764600361176911618365358114750780975562422473360247145236273042726175740170946646882458875385184179250627442178225271592090337556103182696465 79))))
  (.cat
  (.cat
  (.cat
  (.leaf 416399 24957507413751959250346365936325316171446339347223125070385087761187988904964391754423490993893361469359814339442668279550053862033049526400 78)
  (.leaf 417479 2370168839104826521952419564965829138712944245652202268737444641741800805080664046694441919379190344868485479972269844322405777323215550443525 79))
  (.cat
  (.leaf 418391 24209918407041426673582939866307694915289201577479353172705946316524862634941789465775009626625597980203273937813502575465222239456454807631 78)
  (.leaf 419443 120222125349262936829159710760199429930233202422331221259533288563982008837988293433481471482019617933676171235088818817378245738361631813890 79)))
  (.cat
  (.cat
  (.leaf 420439 750509272184323071368428471669937687494288743129399445030290145043671691807726716142512657289948530984588386763963018338277938169989058824 78)
  (.leaf 421483 1548124150806127752176768395811422200705607163332590589849383692654789515602908406473723765981153385006556592086405947287857757514141042503876 79))
  (.cat
  (.leaf 422567 1549425458287448387950893295181141788488962914251533746044346837477147597349639749081185351622033100229692150689517836894659102448954034958530 79)
  (.leaf 423541 49157786679080838674717924680975477841749094794405724676033214938708636346684888652667893226651278291082577286558334595426046078270111744258 79))))))
  (.cat
  (.cat
  (.cat
  (.cat
  (.cat
  (.leaf 424559 59566119241452143385917362887962397359047659086435839828850710366156742188398360086012187492743504328431980122584940407712574740622859341894 78)
  (.leaf 425549 25677941738035085480270435191138804981168683103472921369110527482034041050207411178538223254595974496881836667618924564793765217879405908806 79))
  (.cat
  (.leaf 426743 24009037854678056966161128163954432825668923933530394171672801693426042667057104311530652199483823116122345577750797384915080827373316210758 78)
  (.leaf 427751 6956080000456047290344438848828518821871695740564386702273339219702146455823067089302158809098767560398218861733918099663406446035418504495246 79)))
  (.cat
  (.cat
  (.leaf 428801 98803596472792685290822825166706093764006812996961206411075360239722970589511318126467048873091233194035650242651900187532281552008230514690 78)
  (.leaf 429797 2346729929892064470012265285001952264606072872205653755897693210674589076395614900855776153768485114431332809537175155203506786162245060268169 79))
  (.cat
  (.leaf 430823 13607011587250994510839680960479926812690273173682818014424271569774257454567172994196260037402433988111133862919205753584221957872413859976 79)
  (.leaf 431807 2584179238176699776599440846680569365057769173923544825466346578678712725715898635164410346345641608443316077081713151821645064334538128797707 79))))
  (.cat
  (.cat
  (.cat
  (.leaf 432727 24561519452648334588072252309146272034023755686778659909253644408166617411250273559853013722716529163909136540015656094297019733683237298308 78)
  (.leaf 433681 96018806274571395809808079228101392608552127103650138738052475599304341963812414835332079797727438365300625324614642371963200369898840662602 79))
  (.cat
  (.leaf 434743 71672296076815978160506970309635485256461804510178044760911631624419126377714459520402183309253110742573805286157672400789887748074536997512 78)
  (.leaf 435641 4691988278332388449150082767001630690990400867255422060780506905380414927092681534992105873060545124977580299014811398311586910269614041337858 79)))
  (.cat
  (.cat
  (.leaf 436693 48762702906578216813909265281953534748872628703264356078685812731486953264872837095225615300679606554793949091423684384192999203534179139851 78)
  (.leaf 437771 3858940972219723306949712492129810753473567143886436087917492877229984682837079016999153929628672245251363115671990517512498891266378446438674 79))
  (.cat
  (.leaf 438913 3978764743100993569280931449714205415323554826867889929743376081399097317578091513489135486434649827700934705899831242493061910747834898731083 79)
  (.leaf 439969 1583871847519745729993660181488174469967058331689228471537524742563317491188806797780129915138248133047537542546638813272854016217082866188481 79)))))
  (.cat
  (.cat
  (.cat
  (.cat
  (.leaf 440983 47637697158751060217889706335254514913971052934187372009555456517352196784875038087687050055343252870495135141993343260044240342844897796097 78)
  (.leaf 442027 798255004265627838221217526160891615862388243838954746841399591356714411334822840128279116400107561097889363781140043852432993423606565097473 79))
  (.cat
  (.leaf 442997 375053820733451879541849732918257972911157589592199505836459034541291358765892878089655906796798539050039746849336047668569316461402693766 78)
  (.leaf 443893 857992504091047299971579367751477497516602560174417392636379806572016642468658309570819305809769126568285301328828834534790704708765367152898 79)))
  (.cat
  (.cat
  (.leaf 444869 131372603657030290697528586086920698108636677711291347860624869876843104782589405159300061084704025161550569041164968740475721676244394709123 78)
  (.leaf 445969 834533422289583305528011753446789357164481380146860027720628788144278933250567660866713508786022597709868843604574206389881476081514548883600 79))
  (.cat
  (.leaf 447173 1572495233499286832594573577616107229912826548477115257145070234369126358495466080637009529717358115252812927442243763468742508646613984481666 79)
  (.leaf 448199 2299299155476765740255750185046165147451891985992087422244029156186279611827728079452689577750921897966705212062126401429597576138998906631171 79))))
  (.cat
  (.cat
  (.cat
  (.leaf 449321 24584598744634371723575518564218635604667659199925990955416430527967158265578564652122849144046950352064050410928333496604122298754947621253 78)
  (.leaf 450299 1619562777436927416656827609578742826322627625603121842154138463176117104568948882735011853638296759372448679555977831303702185331735338217728 79))
  (.cat
  (.leaf 451249 10694245857288629913448106735837406726061154411235911499721033771387395589122061861904592616713086641347719228555795881509141584879734895976461 79)
  (.leaf 452279 9527606421480402621121833060924139460474833619459509908799186975512321075677584799774129935775566688409104119687555009517945818986340878970950 79)))
  (.cat
  (.cat
  (.leaf 453559 166906021937124785664083624797086435323094676464735951998886179273736599025733922879388777367941702217033645359907759891452238554080376573956 78)
  (.leaf 454579 5442571554543656192183979296768539584753615342357866208627059744227051949459190879327822323283468554188315967386085766773991871025445373771915 79))
  (.cat
  (.leaf 455579 3048794899324966142479583495935438523986276158737811691918916952968462872852943058934034751080143734296364555854478244974051760931228806287368 79)
  (.leaf 456641 2406453312494389189239435776241305835347228511149748491181852021945966717085882408783588000056133837986026096574636441466906892010271370383362 79)))))))
  (.cat
  (.cat
  (.cat
  (.cat
  (.cat
  (.cat
  (.leaf 457661 23875564764366108867081486423985707972338110559441918381669016794060874773960444856808154119103606625859773596312509082418615193961488982083 78)
  (.leaf 458807 3871402395244413405169298840981980867011196997154549531848743821016579016742082205222941461281697063615447537360160589958320972466253574464389 79))
  (.cat
  (.leaf 459847 95283106906697306887074912016670830791896868554842803183613474599619294999627146425570686917348725540547157427039814155949194316558652425105 78)
  (.leaf 460973 6121389818855502643352180150039102920333012089791794317308234246726181312911810591696147314790919129497985275801047168923660054672847654887426 79)))
  (.cat
  (.cat
  (.leaf 462103 24212595962963267981730694278892078216830644637308442952958623730673028610602780795672422285222092586745746837973841364373925347176378040386 78)
  (.leaf 463231 12280858766793661307370849418420899464521855228490129516245293738596135723198549321348156990838153102811263071226057009520615324796994191618 79))
  (.cat
  (.leaf 464171 1536598573307744868008862116059883294849718186141098759673846660630257402062177557105600383184815585913695657265130691669522991487126359773888 79)
  (.leaf 465079 6170145607544189330734301141602056234478540651912221933679489048422016834373956643495397963378336336821371753333707228557125498663825917366788 79))))
  (.cat
  (.cat
  (.cat
  (.leaf 466181 12865101605440753840315778778084684377833343631078601839926217452263864804441574930713369445054392121217467580813192202251510643080911208960 78)
  (.leaf 467353 14516696612470475759486744053192149534024770477526818170910003584879596284777455675602297057374133436361856068527246899786733720921050103448392 79))
  (.cat
  (.leaf 468241 12478598737853274875601574529105433080354538784420655140194552922382704421317651637510030186325978144485649972079931383691476753577474793989 78)
  (.leaf 469253 5395140824800731664976585861455174506402318984516872890176888662611220146124334479555755530478253833699519748253654517639522282463639256699206 79)))
  (.cat
  (.cat
  (.leaf 470297 37034024439364485418920765653546765447103936627550127911261332700199281284709426488489334323883213179368246295623019957228894834547524132928 78)
  (.leaf 471241 19829931117770348949118683846472716337100032869044607729332809823456284464503177537464418337104219816802518112035592788500670724895131354562693 79))
  (.cat
  (.leaf 472249 8408186749945059961979391687544507889593716012737072871041108892767454893664633309308947602933421921376781710867140647751351033720589866782913 79)
  (.leaf 473353 1620120981149320948248295128200361100995028864395250334681045885999951450950525485403952323460333712113795538019831515808266467767951346106443 79)))))
  (.cat
  (.cat
  (.cat
  (.cat
  (.leaf 474347 221006551891537038510536458786195061945999312356387288606916993831254204351862366555604072950596686346081999480306509939471022571376362053 78)
  (.leaf 475351 836780850987057289537789076106434006446730857959624569683237708276536950509092567537922814961163360667915356433179928295888598443379625312263 79))
  (.cat
  (.leaf 476243 1503330429799506927777403581849549270235522530921985377312816463386104149673298279338234244844461685564653439978063130878446605742442058626 78)
  (.leaf 477383 1548300358103550068139713540560337457388105461532203658591646856970710851855296757026155847102398757646374086888606781435441783852841183257484 79)))
  (.cat
  (.cat
  (.leaf 478441 179378264993024849227804373400391214331426851064346145171429284957958874437008192614882319195670280302720212018382563505141786986845911392260 78)
  (.leaf 479429 119655463708655479280355498957044788591952267666604130751018354603406035984448601414833699387898010886016982526038941176423909396444020510976 79))
  (.cat
  (.leaf 480461 6979532955270228245080557688980336470097931221879702232424205196129733906638905401371347384775350510386590752640081730788813851680340605146176 79)
  (.leaf 481501 1536206002330206498171572664711162246931041469823107031123716683733879574879111500314781822083843980596679040219675043968000218356175751119365 79))))
  (.cat
  (.cat
  (.cat
  (.leaf 482527 49148882139131958780716898355753659895214175087419312213219806971718035416485140681593265221452792805725612191829061155790807110339300471685 78)
  (.leaf 483557 49355496659258064543268922570546208182890172428849727720181674095542947098997013818610818125150228978279278114464189333468581515070054138242 79))
  (.cat
  (.leaf 484613 6169367706259403698828159572676074217382912598875046071795144126932123639315432026685293938502804883197750920076150469579469034485734224695811 79)
  (.leaf 485959 4598046369160889199431851936210094400712377464982857956478770008958761410588820118407868547412305633591263443553766909352325888567939457147336 79)))
  (.cat
  (.cat
  (.leaf 486947 202817405612100566641168214551886807756669198029319337618816892575385990420086220306397382562427508080049073160197741888761307657390056284800 78)
  (.leaf 487943 4670566890942816428342270652897886370996706992652806891606262019638635393928187142812103168827930897715611913954376724508370511090550020014222 79))
  (.cat
  (.leaf 488897 9908655393234792595383549205333464485677141064417980990348796359119513877095296941548378895575118952183333007657609546224274554473044300316997 79)
  (.leaf 489943 3072414339924475021634331136262224878554276964880557471533768859891996153738709177688889549756336682915637404177784540680454487219343965057031 79))))))
  (.cat
  (.cat
  (.cat
  (.cat
  (.cat
  (.leaf 490969 24399120794901929290152289903380331331598847175313511119698714801336643613086000190034391135735274774790962883616443956618161933125928894474 78)
  (.leaf 492007 762890251619343226359700954331446235500578746529084852905717010137661875676187695099865427541460672913341105160316147523420173923018067693634 79))
  (.cat
  (.leaf 493133 24386985951249294421245048963702823523848158675753619165183488481256751071588033127891537058736465978315377276365366891418342898792836124866 78)
  (.leaf 494129 4596929360656685539973432938336393858101748363848620879579626880825921033314963763431135308503287480281545270543253115021475103830068089884805 79)))
  (.cat
  (.cat
  (.leaf 495139 61601128568299166501132249478113079759019586860991405942269582378821413509899797465459018468579060825427144848337258837600199776668941041668 78)
  (.leaf 496039 6156920048055786374930661546834468158200505399187119935124419578338289304172750004562928000524493721092044965794607238245081715144937209086277 79))
  (.cat
  (.leaf 497177 9979557243702656110109711754833679254752404692390125551629568999799990228337047969358678244300224965803908999216989113759417001242009847235849 79)
  (.leaf 498227 6216622989648431205600434173823323275003772120881734942884659771823851525643363655062059952981402008860341125143970184997699303437432421634062 79))))
  (.cat
  (.cat
  (.cat
  (.leaf 499253 1875607339499000424413228514818525449754443378163993642964048033683534396034680143593296467620559060322092656486853377170102876392221843718 78)
  (.leaf 500237 1548312174187063741910796404706654156282954880260617369008312317918282651957586215031441442865889693554347136486092911768380795607236054888704 79))
  (.cat
  (.leaf 501209 311136903702896577588083568424731040264617013396790235890718604902431870596936782479292770999138723750394919165635549554490597627658458374275 78)
  (.leaf 502409 15340800759256863414838230198307429049193253627034671043231470973915216368347788090326510010434484076206939783118987334145687067885729045565637 79)))
  (.cat
  (.cat
  (.leaf 503549 107363711666862279961055349055799459573300675584323357765437874313969011208436436934803818706562048367230195639443313580125553802119031087424 78)
  (.leaf 504563 2346921770686219824836104524074145120712896220424176991422751199617058185440094340053023574304061634939716700538335952918492280915095144378510 79))
  (.cat
  (.leaf 505511 3109244536428398775094703987310365046716001327938391515310629778673651308370193230201441701529712805659144643530291023248368076998830639833344 79)
  (.leaf 506591 9195437400206081224227861680074962124619865770029008909712964119447156418500226581342596316384097466201354266149351706852796587442919367262336 79)))))
  (.cat
  (.cat
  (.cat
  (.cat
  (.leaf 507673 86174094978900453670017755420515329609334202274595471540287657509154194667443294191773708107921647246713447367153449740398167913387082150024 78)
  (.leaf 508727 9158037596286599966867323901739973578309681217603132387887368655078795836140885579247014692707684749062362358196089065133972614919190851371541 79))
  (.cat
  (.leaf 509783 72221699046205969748379360209253427245655383251111872462468027177623976587334073181148893742143723541430989389292875513136334275153058132038 78)
  (.leaf 510823 3918658047653469094477505823156407907182512717619942085479298619460893636501687039072960025354688862581251535568722978512767555457701313069633 79)))
  (.cat
  (.cat
  (.leaf 511859 166725223631729208902721374530715286371143216832027503377307702069695930124306801525078014158223894709733793218973374182838476130269291643011 78)
  (.leaf 512977 4763799945722636341819141582208103056073290568880835154381226796694353405403853108212151706651050576433714257265301637116677633478067999736069 79))
  (.cat
  (.leaf 514001 3075022373548111045129362972436209204220614088721372764210033595406927979951793527058554663237527109301803926466644395663921844286547058503747 79)
  (.leaf 514967 3072402626192866313206704957869048169663753437547210838889252029237950059512304668130417032512870174058170812552989502108291801124682060006820 79))))
  (.cat
  (.cat
  (.cat
  (.leaf 516193 378052881504681275887117425138674725793600531783583702351167440276276435581751427775464498304571566424945914340872919400271236284660605186 78)
  (.leaf 517087 50262490651916493264378446318820824377969855253662436840595919666299379782634605076572275528693297768126296291614498199722510430217063933057 79))
  (.cat
  (.leaf 518083 1524684414750145303102072913397833335749219718962646029099730074091808347514123959133844655720951784417516443568491092299228252279649090949127 79)
  (.leaf 519107 3849064644380997174337504883145814146959875353333045671371904460546895981169002069954969177835548208413640012191219358160624142738570499866629 79)))
  (.cat
  (.cat
  (.leaf 520129 12286623136026799269769904182245999980212821333222066229535705645032133069415418806338400511231802494928220014658872685412633312285265532170 78)
  (.leaf 521179 1538822880826833586144885976627440854187375811390321332172611620251962183267345268374642014614042577522430181419320023258932510768461039555466 79))
  (.cat
  (.leaf 522191 15267142888922136535969228023764829276274126924876029075380999762651946281080909140376236237500973444211029594530050197559248651667306904056131 79)
  (.leaf 523297 6133094459132830963253887945936142832082590387207245302337492629862468486726692975292374813461013981036161766236267920832704593330439335211780 79)))))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem test18 : clean (2^18) (2^(18+1)) 725 20310832322915067933289816022002990978534218841050741325798181581490451489352517568323220631439916392514307775417739828721494345807559139835341944597814084897306011470043473525653296935541311349644915167341222659380191145654372178081278675414274944047351436051854428307227260863947922000090362694950948402026260533008212019321825144064300321615940245066931830875201606843412015614749860689162010867771429396815425335268362738639981053253571622270121382698487850222023575322143751964187779309317172421026005569585325371516662035644115475950307119431504711692659612478759422219098841992987138327436005488885902980029193464019563341587271312387529172302075022134839461335157320828641315625169481888142401056552799008920938070284774841382830484215925965088304311035414557922385028512007827445437773163982953384998076383129203993009319949173727342989934598018284236571642605034953143422628851958013908759916109428366591487962918987552005875908022581425850445047466445808945272685800372092758898651431240762375417373045443996702635057830635778893441666596886048744248334721604766231247167131964152908571354905481327824997810429522679554712531094040910289012236467726051986594739504293813679615263863919059634934273682583446479961529682187368962797095121464932082819458343749567736966810335809113010746780628197671266129747586828906255526521790992412126391093499981996929622038666620920112257046835011287930682626426458799784739931358706688103580398601586419148598170690815840812361267934878445387741580083574419993874985748891472205166520789286607170749234383388642756232217893083792720031613302402694619807522930376880849384819560972846521429142571920607407222445338724710759388216280081990076226254396421714345908834071952613724566699625506288400807856988657006217 part18 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem full18 : full 18 part18 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem cert18 : Certified 262144 524288 part18.items := combined test18 full18
end ChenLoghat.Dyn.PrimeBand
end

/- CutKernelPrimeClip -/
section
namespace ChenLoghat.Dyn.PrimeBand
set_option maxHeartbeats 800000 in
def keep (a b p : ℕ) : Bool := decide (a < p ∧ p ≤ b)
set_option maxHeartbeats 800000 in
def Part.clip (a b : ℕ) (d : Part) : List ℕ :=
  if b < d.first ∨ d.last ≤ a then []
  else if a < d.first ∧ d.last ≤ b then d.items
  else match d with
    | .leaf p w n => (decode p w n).filter (keep a b)
    | .cat x y => x.clip a b ++ y.clip a b
set_option maxHeartbeats 800000 in
theorem Part.clip_eq {d : Part} (h : d.valid = true) (a b : ℕ) :
    d.clip a b = d.items.filter (keep a b) := by
  induction d with
  | leaf p w n =>
    have hb := (valid_bounds h).2
    rw [clip]
    split
    · symm
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      have ht := hb x hx
      simp only [keep,decide_eq_true_eq]
      omega
    · split
      · symm
        apply List.filter_eq_self.mpr
        intro x hx
        have ht := hb x hx
        simp only [keep,decide_eq_true_eq]
        omega
      · rfl
  | cat x y ix iy =>
    have hb := (valid_bounds h).2
    rw [clip]
    split
    · symm
      apply List.filter_eq_nil_iff.mpr
      intro p hp
      have ht := hb p hp
      simp only [keep,decide_eq_true_eq]
      omega
    · split
      · symm
        apply List.filter_eq_self.mpr
        intro p hp
        have ht := hb p hp
        simp only [keep,decide_eq_true_eq]
        omega
      · simp only [valid,Bool.and_eq_true] at h
        rw [ix h.1.1,iy h.1.2,items,List.filter_append]
set_option maxHeartbeats 800000 in
lemma separated {l : List ℕ} {a i j : ℕ} (h : l.Pairwise (· < ·))
    (ha : a ≤ i) (hb : i ≤ j) :
    l.filter (keep a j) = l.filter (keep a i) ++ l.filter (keep i j) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨hp,hl⟩ := List.pairwise_cons.mp h
    rw [List.filter_cons,List.filter_cons,List.filter_cons,ih hl]
    by_cases hi : p ≤ i
    · by_cases hx : a < p
      · simp [keep,hx,hi,hi.trans hb,not_lt.mpr hi]
      · simp [keep,hx,not_lt.mpr hi]
    have hnil : l.filter (keep a i) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro q hq
      have := hp q hq
      simp only [keep,decide_eq_true_eq]
      omega
    rw [hnil]
    have hip := lt_of_not_ge hi
    by_cases hx : p ≤ j <;> simp [keep,hx,hi,hip,lt_of_le_of_lt ha hip]
set_option maxHeartbeats 800000 in
def read (d : Part) (a b : ℕ) : List Atom := (d.clip a b).map Approx.atom
set_option maxHeartbeats 800000 in
lemma read_p (d : Part) (a b : ℕ) :
    (read d a b).map Atom.p = d.clip a b := by
  unfold read
  rw [List.map_map]
  exact List.map_id _
set_option maxHeartbeats 800000 in
theorem read_split {d : Part} (hv : d.valid = true)
    {a i j : ℕ} (ha : a ≤ i) (hb : i ≤ j) :
    read d a j = read d a i ++ read d i j := by
  simp only [read,Part.clip_eq hv,separated (Part.mono hv) ha hb,List.map_append]
set_option maxHeartbeats 800000 in
theorem read_mem {d : Part} {B a b p : ℕ} (hv : d.valid = true)
    (hc : Certified 2 B d.items) (hb : b ≤ B) :
    p ∈ (read d a b).map Atom.p ↔ a < p ∧ 3 ≤ p ∧ p.Prime ∧ p ≤ b := by
  rw [read_p,Part.clip_eq hv,List.mem_filter,hc.mem,keep,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hl,hp,_⟩,h₁,h₂⟩
    exact ⟨h₁,hl,hp,h₂⟩
  · rintro ⟨h₁,hl,hp,h₂⟩
    exact ⟨⟨hl,hp,h₂.trans hb⟩,h₁,h₂⟩
set_option maxHeartbeats 800000 in
theorem read_ordered {d : Part} (hv : d.valid = true) (a b : ℕ) :
    ((read d a b).map Atom.p).Pairwise (· < ·) := by
  rw [read_p,Part.clip_eq hv]
  exact List.Pairwise.filter _ (Part.mono hv)
set_option maxHeartbeats 800000 in
theorem read_sound {d : Part} {B : ℕ} (hv : d.valid = true)
    (hc : Certified 2 B d.items) (a b : ℕ) : SoundAtoms (read d a b) := by
  refine ⟨(read_ordered hv a b).imp (fun h => ne_of_lt h),?_⟩
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  rw [Part.clip_eq hv] at hp
  obtain ⟨hl,h,_⟩ := (hc.mem p).mp (List.mem_filter.mp hp).1
  exact Approx.atom_sound hl h
end ChenLoghat.Dyn.PrimeBand
end
