import Conjectures.ArxivProblems.KendallPerfect.Core
open Equiv Function Finset
namespace Kendall
noncomputable section
variable {n : ℕ}
abbrev Bin := List Bool

def zeros : Bin → ℕ
  | [] => 0
  | a::w => if a then zeros w else zeros w + 1

def area : Bin → ℕ
  | [] => 0
  | a::w => if a then area w + zeros w else area w

def moves (s : Bool) : Bin → List Bin
  | [] => []
  | a::l => (match l with
    | [] => []
    | b::w => if a = s ∧ b ≠ s then [b::a::w] else []) ++ (moves s l).map (List.cons a)

def jump (s : Bool) (F : Bin → ℕ) (w : Bin) := ((moves s w).map F).sum

def front (s : Bool) (F : Bin → ℕ) (a : Bool) : Bin → ℕ
  | [] => 0
  | b::v => if a = s ∧ b ≠ s then F (b::a::v) else 0

lemma jump_cons (s : Bool) (F : Bin → ℕ) (a : Bool) (w : Bin) :
    jump s F (a::w) = front s F a w + jump s (fun v => F (a::v)) w := by
  cases w with
  | nil => rfl
  | cons b w =>
    unfold jump
    rw [moves]
    simp only [front,List.map_append,List.sum_append,List.map_map,Function.comp_def]
    split <;> simp

lemma jump_add (s : Bool) (F H : Bin → ℕ) (w : Bin) :
    jump s (fun v => F v+H v) w = jump s F w + jump s H w := List.sum_map_add

lemma jump_mul (s : Bool) (F : Bin → ℕ) (a : ℕ) (w : Bin) :
    jump s (fun v => a*F v) w = a*jump s F w := List.sum_map_mul_left _ F a

lemma jump_zero (s : Bool) (w : Bin) : jump s (fun _ => 0) w = 0 := by
  simp [jump]

lemma jump_mono (s : Bool) (F H : Bin → ℕ) (w : Bin)
    (h : ∀ v ∈ moves s w, F v ≤ H v) : jump s F w ≤ jump s H w := by
  unfold jump
  generalize moves s w = l at h ⊢
  induction l with
  | nil => exact le_rfl
  | cons v l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    exact Nat.add_le_add (h _ List.mem_cons_self) (ih fun x hx => h _ (List.mem_cons_of_mem _ hx))

lemma jump_front (s : Bool) (F : Bin → ℕ) (a b : Bool) (w : Bin) :
    jump s (front (!s) F a) (b::w) =
    if a ≠ s ∧ b=s then jump s (fun v => F (b::a::v)) w else 0 := by
  rw [jump_cons]
  have e : front s (front (!s) F a) b w = 0 := by
    cases w with
    | nil => rfl
    | cons c w => cases s <;> cases a <;> cases b <;> cases c <;> rfl
  rw [e,zero_add]
  cases s <;> cases a <;> cases b <;> simp [front,jump_zero]

lemma jump_cross (s : Bool) (F : Bin → ℕ) (a b : Bool) (w : Bin) :
    jump s (jump (!s) F) (a::b::w) =
    jump s (jump (!s) (fun v => F (a::v))) (b::w) +
      (if a=s ∧ b≠s then F (a::b::w)+jump (!s) (fun v => F (b::a::v)) w else 0) +
      (if a≠s ∧ b=s then jump s (fun v => F (b::a::v)) w else 0) := by
  rw [jump_cons,show (fun t => jump (!s) F (a::t)) =
    (fun t => front (!s) F a t + jump (!s) (fun v => F (a::v)) t) by
      funext t; rw [jump_cons],jump_add,jump_front]
  have e : front s (jump (!s) F) a (b::w) =
      if a=s ∧ b≠s then F (a::b::w)+jump (!s) (fun v => F (b::a::v)) w else 0 := by
    rw [front]
    split
    · rename_i h
      rw [jump_cons,jump_cons]
      have t : front (!s) (fun v => F (b::v)) a w = 0 := by
        cases w <;> simp [front,h.1]
      rw [t,zero_add]
      rcases h with ⟨rfl,h⟩
      cases a <;> cases b <;> simp_all [front]
    rfl
  rw [e]
  omega

abbrev U := jump false
abbrev D := jump true

lemma jump_id (F : Bin → ℕ) (w : Bin) :
    U (D F) w + D (fun _ => 1) w * F w =
      D (U F) w + U (fun _ => 1) w * F w := by
  unfold U D
  induction w generalizing F with
  | nil => rfl
  | cons a w ih =>
    cases w with
    | nil => rfl
    | cons b w =>
      have h := ih (fun v => F (a::v))
      have h0 := jump_cross false F a b w
      have h1 := jump_cross true F a b w
      simp only [Bool.not_false,Bool.not_true] at h0 h1
      rw [h0,h1,jump_cons true (fun _ => 1),
        jump_cons false (fun _ => 1)]
      cases a <;> cases b <;> simp [front,add_mul] <;> omega
lemma one_step (a : Bool) (w : Bin) :
    U (fun _ => 1) (a::w) + (if a then 1 else 0) ≤
      D (fun _ => 1) (a::w) + 1 := by
  unfold U D
  induction w generalizing a with
  | nil => cases a <;> decide
  | cons b w ih =>
    rw [jump_cons false,jump_cons true]
    have h := ih b
    cases a <;> cases b <;> simp [front] at h ⊢ <;> omega

lemma one_jump (w : Bin) :
    U (fun _ => 1) w ≤ D (fun _ => 1) w + 1 := by
  cases w with
  | nil => decide
  | cons a w => exact (Nat.le_add_right _ _).trans (one_step a w)

lemma dj (F : Bin → ℕ) (w : Bin) :
    U (D F) w ≤ D (U F) w + F w := by
  have g := Nat.mul_le_mul_right (F w) (one_jump w)
  rw [add_mul,one_mul] at g
  have := jump_id F w
  omega

lemma up_area {w v : Bin} (h : v ∈ moves false w) :
    area v = area w + 1 ∧ zeros v = zeros w := by
  induction w generalizing v with
  | nil => simp [moves] at h
  | cons a w ih =>
    rw [moves.eq_def] at h
    rcases List.mem_append.mp h with h|h
    · cases w with
      | nil => simp at h
      | cons b t =>
        cases a <;> cases b <;> simp at h
        subst v
        simp [area,zeros,add_assoc]
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    obtain ⟨e,f⟩ := ih hu
    cases a <;> simp [area,zeros,e,f]; omega

lemma d_bound (w : Bin) :
    D (fun _ => 1) w * (D (fun _ => 1) w + 1) ≤ 2*area w ∧
    D (fun _ => 1) w ≤ zeros w ∧
    (w.head? = some false → D (fun _ => 1) w < zeros w) := by
  unfold D
  induction w with
  | nil => simp [jump,moves,area,zeros]
  | cons a w ih =>
    rw [jump_cons]
    cases w with
    | nil => cases a <;> simp [front,area,zeros,jump,moves]
    | cons b w =>
      cases a <;> cases b <;>
        simp only [front,area,zeros,List.head?_cons,Bool.false_eq_true,Bool.true_eq_false,
         Option.some.injEq] at ih ⊢ <;> simp at ih ⊢ <;>
        rcases ih with ⟨h1,h2⟩ <;> refine ⟨?_,by omega⟩ <;> nlinarith
def mark (a : Fin 3) (v : Bin) :=
  if a.val = 0 then false::v else if a.val = 1 then true::v else true::false::v

def expand : W → Bin
  | [] => []
  | a::w => mark a (expand w)

def level (a : Fin 3) := if a.val = 1 then 2 else if a.val = 2 then 1 else 0

def back (s : Bool) (a b : Fin 3) :=
  if s then decide (level b < level a) else decide (level a < level b)

def top3 (s : Bool) (f : W → ℕ) (a : Fin 3) : W → ℕ
  | [] => 0
  | b::w => if back s a b then f (b::a::w) else 0

def tri (s : Bool) (f : W → ℕ) : W → ℕ
  | [] => 0
  | a::w => top3 s f a w + tri s (fun v => f (a::v)) w

def bonus (F : Bin → ℕ) : W → ℕ
  | [] => 0
  | a::w => if a.val=2 then F (false::true::expand w) else 0

lemma expand_moves (w : W) (F : Bin → ℕ) :
    tri false (F ∘ expand) w ≤ U F (expand w) ∧
    tri true (F ∘ expand) w + bonus F w ≤ 2*D F (expand w) := by
  unfold U D
  induction w generalizing F with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons a w ih =>
    rw [tri,tri,expand]
    have g := ih (fun v => F (mark a v))
    simp only [Function.comp_def,expand] at g ⊢
    cases w with
    | nil =>
      fin_cases a <;> simp [mark,bonus,top3,tri,expand,jump,moves]; omega
    | cons b w =>
      fin_cases a <;> fin_cases b <;>
        simp [mark,bonus,top3,back,level,jump_cons,front,expand] at g ⊢ <;> omega

def bottoms (w : W) := tri true (fun _ => 1) w

lemma tri_bound (w : W) :
    bottoms w * (bottoms w + 1) ≤ 2*area (expand w) ∧
    bottoms w + (if (w.head?.map level).getD 2 < 2 then 1 else 0) ≤ zeros (expand w) := by
  unfold bottoms
  induction w with
  | nil => simp [tri,zeros,expand,area]
  | cons a w ih =>
    rw [tri]
    cases w with
    | nil => fin_cases a <;> simp [top3,tri,expand,mark,area,zeros,level]
    | cons b w =>
      fin_cases a <;> fin_cases b <;>
        simp [top3,back,expand,mark,area,zeros,level] at ih ⊢ <;>
        rcases ih with ⟨h1,h2⟩ <;> constructor <;> nlinarith
def both (f : W → ℕ) (w : W) := tri false f w + tri true f w
def countD (w : W) := both (fun _ => 1) w

lemma sizeD {w : W} {d : ℕ} (h : 2*area (expand w) < (d+1)*(d+2)) :
    countD w ≤ 2*d+1 := by
  have l (x : ℕ) (e : x*(x+1) ≤ 2*area (expand w)) : x ≤ d := by
    by_contra! hh
    exact h.not_ge ((Nat.mul_le_mul hh (Nat.add_le_add_right hh 1)).trans e)
  have b := l _ (tri_bound w).1
  have c := l _ (d_bound (expand w)).1
  have a : tri false (fun _ => 1) w ≤ U (fun _ => 1) (expand w) :=
    (expand_moves w (fun _ => 1)).1
  have := one_jump (expand w)
  unfold countD both
  unfold bottoms at b
  omega

lemma tri_est (w : W) (s : Bool) (x y z : W → ℕ) (m r : ℕ)
    (h : ∀ u, u.Perm w → m*x u ≤ r*y u + z u) :
    m*tri s x w ≤ r*tri s y w + tri s z w := by
  induction w generalizing x y z with
  | nil => simp [tri]
  | cons a w ih =>
    have e : m*top3 s x a w ≤ r*top3 s y a w + top3 s z a w := by
      cases w with
      | nil => simp [top3]
      | cons b w =>
        simp only [top3]
        split
        · exact h _ (List.Perm.swap _ _ _)
        simp
    have t := ih (fun v => x (a::v)) (fun v => y (a::v)) (fun v => z (a::v))
      (fun v hv => h _ (hv.cons _))
    rw [tri,tri,tri,mul_add,mul_add]
    omega

lemma both_est (w : W) (x y z : W → ℕ) (m r : ℕ)
    (h : ∀ u, u.Perm w → m*x u ≤ r*y u + z u) :
    m*both x w ≤ r*both y w + both z w := by
  have a := tri_est w false _ _ _ _ _ h
  have b := tri_est w true _ _ _ _ _ h
  rw [both,both,both,mul_add,mul_add]
  omega

def around (f : W → ℕ) (w : W) :=
  ((List.range (w.length-1)).map (fun i => f (exch i w))).sum

lemma around_cons (f : W → ℕ) (a b : Fin 3) (w : W) :
    around f (a::b::w) = f (b::a::w) + around (fun t => f (a::t)) (b::w) := by
  simp only [around,List.length_cons,Nat.add_sub_cancel,List.range_succ_eq_map,List.map_cons,
    List.map_map,Function.comp_def,exch,List.sum_cons]

lemma tally_row (w : W) (f : W → ℕ) :
    around f w + countD w * f w = (w.length-1) * f w + both f w := by
  unfold countD both
  induction w generalizing f with
  | nil => simp [around,tri]
  | cons a w ih =>
    cases w with
    | nil => simp [around,tri,top3]
    | cons b w =>
      have h := ih (fun v => f (a::v))
      rw [around_cons]
      simp only [List.length_cons,Nat.add_sub_cancel] at h ⊢
      rw [add_mul _ 1]
      fin_cases a <;> fin_cases b <;>
        simp only [tri,top3,add_mul] at h ⊢ <;>
        simp [back,level] at h ⊢ <;> omega
def t23 := tag (n:=45) 23
def list23 := List.ofFn t23
def mass := vol t23
def num23 (C : Finset (G 45)) (w : W) := (atWord C t23 w).toNat

lemma num_eq (C : Finset (G 45)) (w : W) : (num23 C w : ℤ) = atWord C t23 w := by
  classical
  rw [num23,Int.toNat_of_nonneg]
  unfold atWord
  split
  · apply sum_nonneg
    intro g _
    unfold flag
    split <;> simp
  exact le_rfl

lemma num_row {C : Finset (G 45)} (hc : Cover C) {w : W} (hw : w ∈ orbit list23) :
    46*num23 C w + both (num23 C) w = mass + countD w * num23 C w := by
  have hl : w.length = 46 := ((orbit_iff _ _).mp hw).length_eq.trans (List.length_ofFn)
  have h : num23 C w + around (num23 C) w = mass := by
    apply Nat.cast_injective (R:=ℤ)
    have g := row_value hc t23 w hw
    rw [Fin.sum_univ_eq_sum_range (fun i => atWord C t23 (exch i w)),←List.toFinset_range,
        List.sum_toFinset _ List.nodup_range] at g
    rw [around,hl,Nat.cast_add,num_eq,Nat.cast_list_sum,List.map_map]
    simp only [Function.comp_def,num_eq]
    exact g
  have h' := tally_row w (num23 C)
  rw [hl] at h'
  omega

def dev23 (C : Finset (G 45)) (w : W) :=
  max (mass-46*num23 C w) (46*num23 C w-mass)

def scale23 (C : Finset (G 45)) (v : Bin) : ℕ :=
  (((orbit list23).toFinset).filter (fun w => expand w = v)).sup (dev23 C)

lemma scale_ge (C : Finset (G 45)) {w : W} (hw : w ∈ orbit list23) :
    dev23 C w ≤ scale23 C (expand w) := by
  exact le_sup (f:=dev23 C) (mem_filter.mpr ⟨List.mem_toFinset.mpr hw,rfl⟩)

lemma scale_eq (C : Finset (G 45)) (v : Bin) (h : scale23 C v ≠ 0) :
    ∃ w ∈ orbit list23, expand w = v ∧ scale23 C v = dev23 C w := by
  let T := (orbit list23).toFinset.filter (fun w => expand w = v)
  have ht : T.Nonempty := by
    by_contra! hx
    exact h (show T.sup (dev23 C) = 0 by simp [hx])
  obtain ⟨w,hw,e⟩ := exists_mem_eq_sup T ht (dev23 C)
  exact ⟨w,List.mem_toFinset.mp (mem_filter.mp hw).1,(mem_filter.mp hw).2,e⟩

lemma squeeze23 (m d x y b z : ℕ)
    (e : 46*x + y = m + d*x) (h₁ : 46*y ≤ m*d+b) (h₂ : m*d ≤ 46*y+b)
    (g : m + z = 46*x ∨ 46*x + z = m) :
    46*z ≤ d*z + b := by
  rcases g with g | g
  · linarith only [e,h₂,g,congrArg (fun t => d*t) g]
  linarith only [e,h₁,g,congrArg (fun t => d*t) g]

lemma diff_ineq (m x : ℕ) :
    46*x ≤ m * 1 + max (m-46*x) (46*x-m) ∧ m * 1 ≤ 46*x + max (m-46*x) (46*x-m) ∧
    (m + max (m-46*x) (46*x-m) = 46*x ∨ 46*x + max (m-46*x) (46*x-m) = m) := by omega

theorem push23 (m x z : ℕ) (h : max (m-46*x) (46*x-m) ≤ z) :
    46*x ≤ m*1+z ∧ m*1 ≤ 46*x+z := by omega

lemma dev_est' {C : Finset (G 45)} (hc : Cover C) {w : W} (hw : w ∈ orbit list23)
    (z : W → ℕ) (h : ∀ u, u.Perm w → dev23 C u ≤ z u) :
    46*dev23 C w ≤ countD w*dev23 C w + both z w := by
  have e := num_row hc hw
  have h₁ := both_est w (num23 C) (fun _ => 1) z 46 mass (by
    intro u hu
    exact (push23 mass (num23 C u) (z u) (h u hu)).1)
  have h₂ := both_est w (fun _ => 1) (num23 C) z mass 46 (by
    intro u hu
    exact (push23 mass (num23 C u) (z u) (h u hu)).2)
  apply squeeze23 _ _ _ _ _ _ e h₁ h₂
  exact (diff_ineq mass (num23 C w)).2.2

lemma dev_est {C : Finset (G 45)} (hc : Cover C) {w : W} (hw : w ∈ orbit list23) :
    46*dev23 C w ≤ countD w*dev23 C w + both (fun w => scale23 C (expand w)) w := by
  have h (u : W) (hu : u.Perm w) :
      dev23 C u ≤ scale23 C (expand u) :=
    scale_ge _ ((orbit_iff _ _).mpr (hu.trans ((orbit_iff _ _).mp hw)))
  exact dev_est' hc hw (fun w => scale23 C (expand w)) h

lemma scale_est {C : Finset (G 45)} (hc : Cover C) (v : Bin) {d : ℕ}
    (h : 2*area v < (d+1)*(d+2)) :
    46*scale23 C v ≤ (2*d+1)*scale23 C v + U (scale23 C) v + 2*D (scale23 C) v := by
  by_cases h0 : scale23 C v = 0
  · simp [h0]
  obtain ⟨w,hw,rfl,he⟩ := scale_eq _ _ h0
  have g := dev_est hc hw
  have t := Nat.mul_le_mul_right (dev23 C w) (sizeD h)
  have a := expand_moves w (scale23 C)
  rw [he]
  unfold both at g
  simp only [Function.comp_def] at a
  omega

lemma scale_limit {C : Finset (G 45)} (hc : Cover C) (v : Bin) (h : area v ≤ 73) :
    scale23 C v ≤ (22).factorial^2 * 2 := by
  by_cases h0 : scale23 C v = 0
  · simp [h0]
  obtain ⟨w,hw,rfl,he⟩ := scale_eq _ _ h0
  have g := num_row hc hw
  have b := Nat.mul_le_mul_right (num23 C w) (sizeD (w:=w) (d:=11) (by omega))
  have hvol : mass ≤ (22).factorial^2 * 2 :=
    (tag_vol (n:=45) (p:=23) rfl (by decide) (by decide)).2
  rw [he,dev23]
  omega
def route (f : Bin → ℕ) : ℕ → Bin → ℕ
  | 0 => f
  | k+1 => U (route f k)

lemma route_raise (f : Bin → ℕ) (k : ℕ) :
    route (U f) k = route f (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [route,ih,←route]

lemma route_add (f g : Bin → ℕ) (k : ℕ) :
    route (fun σ => f σ + g σ) k = fun σ => route f k σ + route g k σ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext σ
    simp only [route,ih,U,jump_add]

lemma route_mul (f : Bin → ℕ) (a k : ℕ) :
    route (fun σ => a * f σ) k = fun σ => a * route f k σ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext σ
    simp only [route,ih,U,jump_mul]

lemma route_mono (f g : Bin → ℕ) (k : ℕ) (σ : Bin)
    (h : ∀ τ, area τ = area σ + k → f τ ≤ g τ) :
    route f k σ ≤ route g k σ := by
  induction k generalizing σ with
  | zero => exact h _ rfl
  | succ k ih =>
    rw [route,route]
    apply jump_mono
    intro v hi
    apply ih
    intro τ ht
    rw [(up_area hi).1] at ht
    exact h τ (by omega)

lemma route_lower (f : Bin → ℕ) (k : ℕ) (σ : Bin) :
    route (D f) (k+1) σ ≤ D (route f (k+1)) σ + (k+1)*route f k σ := by
  induction k generalizing σ with
  | zero => simpa only [zero_add,one_mul,route] using dj f σ
  | succ k ih =>
    calc
      _ ≤ U (fun τ => D (route f (k+1)) τ + (k+1)*route f k τ) σ :=
        jump_mono _ _ _ _ fun v _ => ih v
      _ = U (D (route f (k+1))) σ + (k+1)*route f (k+1) σ := by
        simp only [route,U,jump_add,jump_mul]
      _ ≤ (D (route f (k+2)) σ + route f (k+1) σ) + (k+1)*route f (k+1) σ :=
        Nat.add_le_add_right (dj (route f (k+1)) σ) _
      _ = _ := by ring


def mid4 (a b c d : Bool) : Bin :=
  List.replicate 22 false ++ [a,b,c,d] ++ List.replicate 22 true

def startB := mid4 false false true true
def startT : W := List.replicate 22 0 ++ [2,2] ++ List.replicate 22 1

lemma area0 : area startB = 0 := by decide +kernel

lemma from_zero (f : Bin → ℕ) (k : ℕ) :
    route (D f) k startB ≤ k * route f (k-1) startB := by
  have emp : moves true startB = [] := by decide +kernel
  cases k with
  | zero => simp [route,D,jump,emp]
  | succ k => simpa [D,jump,emp] using route_lower f k startB

lemma route_bound {C : Finset (G 45)} (hc : Cover C) (d k : ℕ)
    (hd : 2*k < (d+1)*(d+2)) :
    46*route (scale23 C) k startB ≤ (2*d+1)*route (scale23 C) k startB +
      route (scale23 C) (k+1) startB + (2*k)*route (scale23 C) (k-1) startB := by
  have l := route_mono (fun σ => 46*scale23 C σ)
    (fun σ => (2*d+1)*scale23 C σ + U (scale23 C) σ + 2*D (scale23 C) σ)
    k startB (fun τ h => scale_est hc τ (by rw [h,area0,zero_add];exact hd))
  rw [route_mul,route_add,route_add,route_mul,route_raise,route_mul] at l
  rw [mul_assoc 2 k]
  exact l.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (from_zero _ k)) _)

lemma involutions (k : ℕ) :
    route (fun _ => 1) (k+1) startB ≤ route (fun _ => 1) k startB +
      k*route (fun _ => 1) (k-1) startB := by
  let O := fun _ : Bin => 1
  have e (w : Bin) (_ : area w = area startB + k) : U O w ≤ O w + D O w := by
    rw [add_comm]
    exact one_jump w
  have l := route_mono _ _ k startB e
  rw [route_raise,route_add] at l
  exact l.trans (Nat.add_le_add_left (from_zero O k) _)

lemma reach (f : Bin → ℕ) (k : ℕ) {v w : Bin} (h : v ∈ moves false w) :
    route f k v ≤ route f (k+1) w := by
  rw [route]
  unfold U jump
  exact List.single_le_sum (fun a _ => Nat.zero_le a) _ (List.mem_map.mpr ⟨v,h,rfl⟩)

lemma init3 (C : Finset (G 45)) : 1 ≤ route (scale23 C) 3 startB := by
  have h : startT ∈ orbit list23 := by
    rw [orbit,rows_mem]
    decide +kernel
  have hp : ¬23 ∣ mass := (tag_vol (p:=23) (n:=45) rfl (by decide) (by decide)).1
  have h0 : 1 ≤ dev23 C startT := by
    have : mass ≠ 46*num23 C startT := fun e => hp ⟨2*num23 C startT, by omega⟩
    unfold dev23
    omega
  apply le_trans (b:=route (scale23 C) 2 (mid4 false true false true)) _ (reach _ _ (by decide +kernel))
  apply le_trans (b:=route (scale23 C) 1 (mid4 true false false true)) _ (reach _ _ (by decide +kernel))
  exact (h0.trans (scale_ge C h)).trans
    (reach (scale23 C) 0 (v:=expand startT) (w:=mid4 true false false true) (by decide +kernel))

lemma twos (w : W) :
    w.count 2 * (w.count 2 + 1) ≤ 2 * area (expand w) ∧ w.count 2 ≤ zeros (expand w) := by
  induction w with
  | nil => simp [expand,zeros,area]
  | cons a w ih =>
    fin_cases a <;> simp [expand,area,zeros,mark] <;>
      rcases ih with ⟨h1,h2⟩ <;> constructor <;> nlinarith

lemma init2 (C : Finset (G 45)) : route (scale23 C) 2 startB ≤ 0 := by
  have e : route (fun _ => 0) 2 startB = 0 := by
    have g := route_mul (fun _ => 1) 0 2
    simpa using congrFun g startB
  rw [←e]
  apply route_mono
  intro w hw
  rw [area0] at hw
  by_cases h : scale23 C w = 0
  · exact le_of_eq h
  obtain ⟨v,hv,rfl,_⟩ := scale_eq _ _ h
  have g := (twos v).1
  have h2 : v.count 2 = 2 := (((orbit_iff _ _).mp hv).count_eq _).trans (by decide +kernel)
  rw [h2] at g
  omega
def checkRoute : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, a, _, u, _ => decide ((22).factorial^2*2*u < a)
  | r+1,k,d,a,b,u,v =>
    let j := if 2*k < (d+1)*(d+2) then d else d+1
    let w := 46*a - ((2*j+1)*a+(2*k)*b)
    decide (2*k < (j+1)*(j+2) ∧ 0 < w) &&
      checkRoute r (k+1) j w a (u+k*v) u

lemma iterate_route {S I : ℕ → ℕ}
    (hs : ∀ d k : ℕ, 2*k < (d+1)*(d+2) →
      46*S k ≤ (2*d+1)*S k + S (k+1) + (2*k)*S (k-1))
    (hi : ∀ k : ℕ, I (k+1) ≤ I k + k*I (k-1))
    (hc : ∀ k, k ≤ 73 → S k ≤ (22).factorial^2*2 * I k)
    {r k d a b u v : ℕ} (ht : checkRoute r k d a b u v = true)
    (hk : k+r ≤ 73) (ha : 0 < a) (hl : a ≤ S k) (hx : a*S (k-1) ≤ b*S k)
    (hu : I k ≤ u) (hv : I (k-1) ≤ v) : False := by
  induction r generalizing k d a b u v with
  | zero =>
    simp only [checkRoute,decide_eq_true_eq] at ht
    exact ht.not_ge (hl.trans ((hc k (by omega)).trans (Nat.mul_le_mul_left _ hu)))
  | succ r ih =>
    let j := if 2*k < (d+1)*(d+2) then d else d+1
    let w := 46*a - ((2*j+1)*a+(2*k)*b)
    change (decide (2*k < (j+1)*(j+2) ∧ 0 < w) &&
      checkRoute r (k+1) j w a (u+k*v) u) = true at ht
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ht
    obtain ⟨⟨hj,hw⟩,he⟩ := ht
    have eq : w + ((2*j+1)*a+(2*k)*b) = 46*a := by dsimp [w] at *;omega
    have h₁ := Nat.mul_le_mul_left a (hs j k hj)
    have h₂ := Nat.mul_le_mul_left (2*k) hx
    have h₃ := congrArg (fun i => i*S k) eq
    have hn : w*S k ≤ a*S (k+1) := by
      nlinarith only [h₁,h₂,h₃]
    have h' : w ≤ S (k+1) := by
      apply Nat.le_of_mul_le_mul_left _ ha
      rw [mul_comm a w]
      exact (Nat.mul_le_mul_left _ hl).trans hn
    exact ih he (by omega) hw h' hn ((hi k).trans (Nat.add_le_add hu (Nat.mul_le_mul_left _ hv))) hu


lemma route_limit {C : Finset (G 45)} (hc : Cover C) (k : ℕ) (hk : k ≤ 73) :
    route (scale23 C) k startB ≤ (Nat.factorial 22)^2*2 * route (fun _ => 1) k startB := by
  rw [←show route (fun _ => (Nat.factorial 22)^2*2*1) k startB =
    (Nat.factorial 22)^2*2 * route (fun _ => 1) k startB from
    congrFun (route_mul (fun _ => 1) ((Nat.factorial 22)^2*2) k) startB]
  apply route_mono
  intro v hv
  rw [mul_one]
  exact scale_limit hc v (by rw [hv,area0];omega)

theorem forty_six {C : Finset (G 45)} (hc : Cover C) : False := by
  have h : checkRoute 69 3 2 1 0 4 2 = true := by decide +kernel
  refine iterate_route (S:=fun k => route (scale23 C) k startB)
    (I:=fun k => route (fun _ => 1) k startB) (route_bound hc)
    involutions (route_limit hc) h (by decide) (by decide) (init3 C) ?_ ?_ ?_
  · rw [one_mul,zero_mul]; exact init2 C
  · decide +kernel
  · decide +kernel

end
end Kendall
