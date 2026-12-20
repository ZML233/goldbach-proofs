import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.PairBounds

/- Rates on discretized prime lists and their comparison on the continuous domain. -/

noncomputable section
open scoped BigOperators Classical
open Finset Filter
open Conjectures.QuadraticPrimes.LpfBaselineAux
open Conjectures.QuadraticPrimes.LpfBaselineRootPhases
open Conjectures.QuadraticPrimes.LpfBaselineDensity
open Conjectures.QuadraticPrimes.RedAForcedClass
open Conjectures.QuadraticPrimes.RedAForcedSieve
open Conjectures.QuadraticPrimes.RedASquarefreeMod
open Conjectures.QuadraticPrimes.RedASquarefreeSieve
open Conjectures.QuadraticPrimes.RedASquarefreeChebyshev

namespace Conjectures.QuadraticPrimes.MarkedCofactor

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk

def cell : UnitLen := ⟨999998/29000000,by norm_num⟩
def face : ℝ := 29 * cell.val
def edge : ℝ := (231998 / 10000) * cell.val
def line : ℝ := (521997 / 10000) * cell.val
def fine : ℝ := (144985 / 100000) * cell.val
def floorR : ℝ := face - edge
def pivot : ℝ := (line-edge) / 4
def rim : ℝ := (line-face) / 3
def qcap : ℝ := 200004/1000000
def slack : ℝ := 1/10000000
def center : ℝ := (261/5)*cell.val
def threshold : ℝ := 1323001 / 1000000

inductive Role | basic | thin | block | wide
  deriving DecidableEq

def pays (r : Role) (x y : ℝ) :=
  match r with
  | .basic => x+y ≤ face
  | .thin => x ≤ fine ∧ y ≤ face
  | .block => x ≤ pivot ∧ y ≤ edge
  | .wide => x+y ≤ face ∨ y ≤ edge ∧ 4*x+y ≤ line

variable {A B : Parts} {X k : ℕ} {r : Role} {x y : ℝ}

set_option maxHeartbeats 600000 in
lemma covers_thin (hd : Disjoint A B) (hk : (A ∪ B).card ≤ k)
    (hl : face < size X A + size X B) (h : size X A ≤ fine) (h' : size X B ≤ face) :
    passages k slack qcap X (A ∪ B) := by
  let d : ℝ × ℝ := (face+slack,fine+qcap+slack)
  refine ⟨B,A,d,union_comm _ _,hd.symm,by rw [union_comm]; exact hk,
    ⟨?_,?_,?_⟩,?_,Or.inl ⟨?_,?_,?_⟩⟩
  all_goals norm_num [d,qcap,face,slack,fine,cell,level,loss] at *
  all_goals linarith

set_option maxHeartbeats 600000 in
lemma covers_wide (hd : Disjoint A B) (hk : (A ∪ B).card ≤ k)
    (hl : face < size X A + size X B) (h : size X B ≤ edge)
    (h' : 4 * size X A + size X B ≤ line) :
    passages k slack qcap X (A ∪ B) := by
  let d : ℝ × ℝ := (size X B+qcap+slack,size X A+slack)
  refine ⟨B,A,d,union_comm _ _,hd.symm,by rw [union_comm]; exact hk,
    ⟨?_,?_,?_⟩,?_,Or.inr ⟨?_,?_,?_,?_⟩⟩
  all_goals norm_num [d,qcap,face,slack,edge,line,cell,level,loss] at *
  all_goals linarith

lemma covers (hd : Disjoint A B) (hk : (A ∪ B).card ≤ k)
    (hl : level < size X (A ∪ B)) (hp : pays r (size X A) (size X B)) :
    passages k slack qcap X (A ∪ B) := by
  have h : face < size X A + size X B := by
    rw [size_join hd] at hl
    exact lt_trans (by norm_num [face,cell,level]) hl
  cases r with
  | basic => exact False.elim (not_le.mpr h hp)
  | thin => exact covers_thin hd hk h hp.1 hp.2
  | block =>
    have hm : size X A ≤ pivot ∧ size X B ≤ edge := hp
    unfold pivot at hm
    exact covers_wide hd hk h hm.2 (by linarith)
  | wide =>
    have he := Or.resolve_left hp (not_le.mpr h)
    exact covers_wide hd hk h he.1 he.2

end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
variable {X p r : ℕ} {T : Parts}
def h : ℝ := grain cell 3

def layer (X r : ℕ) (T : Parts) := mon (score X) T * diff cell 3 X r T

def carry (X r p : ℕ) (T : Parts) :=
  ∑ m ∈ range (r+1), ((r.choose m:ℝ) * (score X p / h)^(r-m)) * layer X m T

lemma sum_eq_of_powerset {f g : MeasureFn} (U : Parts)
    (he : ∀ T ⊆ U, ∑ S ∈ T.powerset, f S = ∑ S ∈ T.powerset, g S) :
    f U = g U := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    have hu := he U Subset.rfl
    have hu' := mem_powerset.mpr (Subset.rfl (s := U))
    rw [← sum_erase_add _ f hu', ← sum_erase_add _ g hu'] at hu
    have hr : ∑ S ∈ U.powerset.erase U, f S = ∑ S ∈ U.powerset.erase U, g S := by
      refine sum_congr rfl fun S hS => ?_
      have hs := mem_powerset.mp (mem_erase.mp hS).2
      exact ih S (Finset.ssubset_iff_subset_ne.mpr ⟨hs,(mem_erase.mp hS).1⟩)
        fun T ht => he T (ht.trans hs)
    rw [hr] at hu
    exact add_left_cancel hu

lemma carry_sum (r : ℕ) (hp : p ∉ T) (hp' : score X p < h)
    (ht : ∀ q ∈ T, score X q < h) :
    ∑ S ∈ T.powerset, (layer X r S + layer X r (insert p S)) =
      ∑ S ∈ T.powerset, carry X r p S := by
  rw [sum_add_distrib,← sum_powerset_insert hp]
  have hi : ∀ q ∈ insert p T, score X q < h := by
    simpa only [forall_mem_insert] using And.intro hp' ht
  unfold carry layer
  rw [powder_sum _ _ _ _ _ hi,size,sum_insert hp,add_comm]
  change ((size X T+score X p)/h)^r = _
  rw [add_div,add_pow,sum_comm (s := T.powerset)]
  refine sum_congr rfl fun m _ => ?_
  rw [← mul_sum,powder_sum _ _ _ _ _ ht]
  unfold h
  ring

lemma carry_eq (r : ℕ) (hp : p ∉ T) (hp' : score X p < h)
    (ht : ∀ q ∈ T, score X q < h) :
    layer X r T + layer X r (insert p T) = carry X r p T := by
  refine sum_eq_of_powerset (f := fun S => layer X r S + layer X r (insert p S))
    (g := carry X r p) T ?_
  intro S hs
  exact carry_sum r (fun h => hp (hs h)) hp' fun _ h => ht _ (hs h)

def solo (X r p : ℕ) (T : Parts) :=
  (score X p / h) * carry X r p T

lemma single_sum (r : ℕ) (w : ℕ → ℝ) (ht : ∀ q ∈ T, score X q < h) :
    mon (score X) T * ((1/h) * accent X w (diff cell 3 X r) T) =
      ∑ p ∈ T, w p * solo X r p (T.erase p) := by
  simp only [accent,noteMass,sum_mul,mul_add,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  have he := carry_eq r (notMem_erase p T) (ht p hp) (fun q hq => ht q (mem_erase.mp hq).2)
  rw [insert_erase hp] at he
  have hv : mon (score X) (T.erase p) * score X p = mon (score X) T := prod_erase_mul _ _ hp
  rw [solo,← he,layer,layer,← hv]
  ring

lemma both_sum (r : ℕ) (ht : ∀ q ∈ T, score X q < h) :
    layer X (r+1) T = ∑ p ∈ T, solo X r p (T.erase p) := by
  have he := single_sum r (fun _ => 1) ht
  simp only [one_mul,accent,noteMass,mul_one] at he
  rw [← he,layer,diff_step]
  have ht' (p) (hp : p ∈ T) : score X p < grain cell 3 := ht p hp
  rw [sum_congr rfl (fun p hp => ite_eq_left (ht' p hp))]
  rfl

lemma tuned_sum (r : ℕ) (ht : ∀ q ∈ T, score X q < h) :
    mon (score X) T * tuned cell 3 X fine r T =
      ∑ p ∈ T, if score X p < fine then solo X r p (T.erase p) else 0 := by
  unfold tuned
  have he := single_sum r (sound fine X) ht
  unfold h at he
  simpa only [sound,ite_mul,one_mul,zero_mul] using he

lemma blend_sum (r : ℕ) (a b : ℝ) (ht : ∀ q ∈ T, score X q < h) :
    mon (score X) T * blend cell 3 X fine r a b T =
      ∑ p ∈ T, (if score X p < fine then b else a) * solo X r p (T.erase p) := by
  have he := both_sum r ht
  unfold layer at he
  rw [blend,mul_add,mul_left_comm,mul_sub,mul_left_comm (mon _ _) b,he,tuned_sum r ht,
    ← sum_sub_distrib,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  split <;> ring
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
variable {T : Parts} {X p : ℕ}

def seq (n : ℕ) (f : ℕ → Program) := (List.range n).flatMap f
lemma seq_eval (n : ℕ) (f : ℕ → Program) (X : ℕ) (T : Parts) :
    realized X (seq n f) T = ∑ i ∈ range n, realized X (f i) T := by
  induction n with
  | zero => simp [realized,seq,eval]
  | succ n ih =>
    rw [seq,List.range_succ,List.flatMap_append,List.flatMap_singleton,realized_join,sum_range_succ]
    rw [seq] at ih
    rw [ih]

def shine (x : ℝ) (hx : 0 ≤ x) (l : ℕ) (R : Program) : Program :=
  seq (l+1) fun i =>
    front (((l.factorial:ℝ) / h^(l+1)) * (x^(l-i) / ((l-i).factorial:ℝ))) ⟨x,i,hx⟩ R

lemma shine_scalar (x a : ℝ) (l : ℕ) :
    (∑ i ∈ range (l+1), (((l.factorial:ℝ) / h^(l+1)) * (x^(l-i) / ((l-i).factorial:ℝ))) *
        cap x i a) * a = if x ≤ a then (a/h)^(l+1) else 0 := by
  by_cases ha : x ≤ a
  · have he := cap_expand (a-x) x l
    rw [sub_add_cancel] at he
    simp only [cap,ha,ite_true,mul_assoc]
    rw [← mul_sum,show (∑ i ∈ range (l+1), (x^(l-i) / ((l-i).factorial:ℝ)) *
      ((a-x)^i/(i.factorial:ℝ))) = a^l/(l.factorial:ℝ) from
      (sum_congr rfl (fun _ _ => mul_comm _ _)).trans he.symm,div_pow,pow_succ a]
    have hf : (l.factorial:ℝ) ≠ 0 := by positivity
    field_simp
  simp [cap,ha]

lemma shine_eval (x : ℝ) (hx : 0 ≤ x) (l : ℕ) (R : Program) (X : ℕ) (T : Parts) :
    realized X (shine x hx l R) T = ∑ p ∈ T,
      (if x ≤ score X p then (score X p/h)^(l+1) else 0) * realized X R (T.erase p) := by
  rw [shine,seq_eval]
  simp only [realized,front_eval,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  have he : mon (score X) (T.erase p) * score X p = mon (score X) T := prod_erase_mul _ _ hp
  rw [← he,← shine_scalar,sum_mul,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

def accept (b : Bool) (x : ℝ) := x < h ∧ (x < fine ↔ b = true)
def flag (b : Bool) (l : ℕ) (x : ℝ) := if accept b x then (x/h)^(l+1) else 0

def spot (b : Bool) (l : ℕ) (R : Program) :=
  let C := shine fine (by norm_num [fine,cell]) l R
  if b then shine 0 le_rfl l R ++ mult (-1) C
  else C ++ mult (-1) (shine h (by norm_num [h,grain,cell]) l R)

lemma spot_eval (b : Bool) (l : ℕ) (R : Program) (X : ℕ) (T : Parts) :
    realized X (spot b l R) T =
      ∑ p ∈ T, flag b l (score X p) * realized X R (T.erase p) := by
  have hh : fine ≤ h := by norm_num [h,grain,fine,cell]
  cases b <;> simp only [spot, Bool.false_eq_true,ite_false,ite_true]
  all_goals
    rw [realized_join,realized_mult,shine_eval,shine_eval,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
  · by_cases h₁ : score X p < fine
    · simp [flag,accept,h₁,not_le.mpr h₁,not_le.mpr (h₁.trans_le hh)]
    by_cases h₂ : score X p < h
    · simp [flag,accept,h₁,h₂,le_of_not_gt h₁,not_le.mpr h₂]
    simp [flag,accept,h₁,h₂,le_of_not_gt h₁,le_of_not_gt h₂]
  by_cases h₁ : score X p < fine
  · simp [flag,accept,h₁,h₁.trans_le hh,score_nn,not_le.mpr h₁]
  simp [flag,accept,h₁,le_of_not_gt h₁,score_nn]

inductive Tint
  | clear (r : ℕ)
  | mark (b : Bool) (l r : ℕ)
  deriving DecidableEq

def Tint.program : Tint → Program
  | .clear r => powder cell 3 r
  | .mark b l r => spot b l (powder cell 3 r)

def Tint.mass (d : Tint) (X : ℕ) (T : Parts) := realized X d.program T
def Tint.limit : Tint → ℕ
  | .clear r => r
  | .mark _ _ r => r+1

lemma Tint.mark_mass (b : Bool) (l r X : ℕ) (T : Parts) :
    (mark b l r).mass X T = ∑ p ∈ T, flag b l (score X p) * layer X r (T.erase p) :=
  spot_eval b l (powder cell 3 r) X T

lemma Tint.clear_mass (r X : ℕ) (T : Parts) :
    (clear r).mass X T = layer X r T := rfl

lemma Tint.blank (X : ℕ) (T : Parts) : (clear 0).mass X T = if T = ∅ then 1 else 0 := by
  rw [clear_mass,layer,diff_zero]
  split
  next h => simp [h,mon]
  simp
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
variable {T : Parts} {X p : ℕ}
lemma hpos : 0 < h := grain_pos _ (by decide)
lemma layer_nn (X r : ℕ) (T : Parts) : 0 ≤ layer X r T :=
  mul_nonneg (mon_nn (score_nn X) T) (diff_nn cell 3 X r T)

lemma layer_large (X r : ℕ) (T : Parts) (ht : r < T.card) : layer X r T = 0 := by
  rw [layer,diff_large _ _ _ _ _ ht,mul_zero]

lemma layer_outside (r : ℕ) (hp : p ∈ T) (hs : h ≤ score X p) : layer X r T = 0 := by
  rw [layer,diff_outside cell 3 X r hp hs,mul_zero]

lemma Tint.mass_nn (d : Tint) (X : ℕ) (T : Parts) : 0 ≤ d.mass X T := by
  cases d with
  | clear r => exact layer_nn X r T
  | mark b l r =>
    rw [mark_mass]
    exact sum_nonneg fun p _ => mul_nonneg
      (ite_nonneg (pow_nonneg (div_nonneg (score_nn X p) hpos.le) _) le_rfl) (layer_nn _ _ _)

lemma Tint.large (d : Tint) (X : ℕ) (ht : d.limit < T.card) : d.mass X T = 0 := by
  cases d with
  | clear r => exact layer_large X r _ ht
  | mark b l r =>
    rw [mark_mass]
    apply sum_eq_zero
    intro p hp
    change r+1 < T.card at ht
    rw [layer_large _ _ _ (by rw [card_erase_of_mem hp]; omega),mul_zero]

lemma Tint.outside (d : Tint) (hp : p ∈ T) (hs : h ≤ score X p) : d.mass X T = 0 := by
  cases d with
  | clear r => exact layer_outside _ hp hs
  | mark b l r =>
    rw [mark_mass]
    apply sum_eq_zero
    intro q hq
    by_cases eq : p = q
    · subst q
      have he : ¬accept b (score X p) := fun hh => (not_lt.mpr hs) hh.1
      rw [flag,ite_eq_right he,zero_mul]
    rw [layer_outside _ (mem_erase.mpr ⟨eq,hp⟩) hs,mul_zero]

lemma Tint.size_bound {d : Tint} (ht : ∀ q ∈ T, score X q < h) (hv : d.mass X T ≠ 0) :
    size X T ≤ d.limit * h := by
  have H : T.card ≤ d.limit := le_of_not_gt (fun he => hv (d.large X he))
  calc
    _ ≤ ∑ _ ∈ T, h := sum_le_sum fun p hp => (ht _ hp).le
    _ = T.card * h := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast H) hpos.le

lemma Tint.mark_single (b : Bool) (l X : ℕ) (T : Parts) :
    (mark b l 0).mass X T = ∑ p ∈ T, if T = {p} then flag b l (score X p) else 0 := by
  rw [mark_mass]
  refine sum_congr rfl fun p hp => ?_
  change _ * (clear 0).mass X (T.erase p) = _
  rw [blank,mul_ite,mul_one,mul_zero]
  congr 1
  apply propext
  exact ⟨fun he => by rw [←insert_erase hp,he]; rfl,fun he => by simp [he]⟩

lemma Tint.mark_small (l X : ℕ) (T : Parts) (hv : (mark true l 0).mass X T ≠ 0) :
    size X T ≤ fine := by
  rw [mark_single] at hv
  obtain ⟨p,_,hp⟩ := exists_ne_zero_of_sum_ne_zero hv
  split at hp
  next he =>
    rw [he,size,sum_singleton]
    unfold flag at hp
    split at hp
    next hh => exact hh.2.mpr rfl |>.le
    exact False.elim (hp rfl)
  exact False.elim (hp rfl)
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
variable {p : ℕ}
def cloth (d : Tint) (m : ℕ) : List ℕ → ℝ → (ℕ → ℝ) → Program
  | [], c, _ => mult c (d.program)
  | k::L, c, b =>
    transform cell (cloth d m L c b) (tiltInverse k m 1 0) ++
    transform cell (cloth d m L 1 (fun _ => 0)) (tiltInverse k m 0 (b k))

def ink (d : Tint) (m X : ℕ) (T : Parts) :=
  mon (retained cell X m) (tall X h T) *
  (d.mass X (low X h T))

lemma ink_erase (d : Tint) (m X : ℕ) (T : Parts)
    (hp : p ∈ tall X h T) :
    retained cell X m p * ink d m X (T.erase p) = ink d m X T := by
  rw [ink,ink,low_erase (tall_iff.mp hp).2,tall_erase,← mul_assoc,mul_comm (retained _ _ _ _)]
  exact congrArg (· * _) (prod_erase_mul _ _ hp)

lemma cloth_base (d : Tint) (m X : ℕ) (T : Parts) (c : ℝ) (b : ℕ → ℝ) :
    realized X (cloth d m [] c b) T =
      if Grid.Fits cell (score X) [] (tall X h T) then
        Grid.multiplicity [] * affine cell (score X) c b (tall X h T) * ink d m X T
      else 0 := by
  rw [cloth,realized_mult]
  simp only [fits_nil,Grid.multiplicity,Nat.cast_one,one_mul]
  split
  next ht =>
    have h₀ := split_eq X h T
    rw [ht,empty_union] at h₀
    simp only [ink,ht,affine,sum_empty,add_zero,h₀,mon,prod_empty,one_mul,Tint.mass]
  next ht =>
    obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr ht
    obtain ⟨hp,hs⟩ := tall_iff.mp hp
    exact mul_eq_zero_of_right _ (d.outside hp hs)

theorem cloth_eval (d : Tint) (m X : ℕ) (L : List ℕ) (T : Parts)
    (hl : ∀ k ∈ L, 3 ≤ k) (c : ℝ) (b : ℕ → ℝ) :
    realized X (cloth d m L c b) T =
      if Grid.Fits cell (score X) L (tall X h T) then
        Grid.multiplicity L * affine cell (score X) c b (tall X h T) * ink d m X T
      else 0 := by
  induction L generalizing c b T with
  | nil => exact cloth_base d m X T c b
  | cons k L ih =>
    have hk := hl k (List.mem_cons_self ..)
    have hl' : ∀ i ∈ L, 3 ≤ i := fun i hi => hl i (List.mem_cons_of_mem _ hi)
    rw [cloth,realized_join,realized_step cell 3 _ _ _ hk,realized_step cell 3 _ _ _ hk,
      ← sum_add_distrib]
    let A := tall X h T
    refine Eq.trans (b := ∑ _p ∈ slot cell (score X) k A, if Grid.Fits cell (score X) (k::L) A then
      Grid.multiplicity L * affine cell (score X) c b A * ink d m X T else 0) ?_ ?_
    · apply sum_congr rfl
      intro p hp
      obtain ⟨hp,hk'⟩ := mem_filter.mp hp
      rw [ih _ hl',ih _ hl',tall_erase,affine_one]
      change p ∈ tall X h T at hp
      simp only [fits_erase hp hk']
      change _ = if Grid.Fits cell (score X) (k::L) (tall X h T) then
        Grid.multiplicity L * affine cell (score X) c b (tall X h T) * ink d m X T else 0
      split
      · rw [← ink_erase d m X T hp,← affine_step hp hk' c b]
        ring
      ring
    rw [sum_const,nsmul_eq_mul,Grid.multiplicity]
    unfold A
    split
    · rename_i hf
      rw [hf k,List.count_cons_self,Nat.cast_mul]
      ring
    exact mul_zero _


end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
def cone (d : Tint) (m : ℕ) : List ℕ → Program
  | [] => d.program
  | k::L => transform cell (cone d m L) (tiltInverse k m 0 1)

theorem cone_eval (d : Tint) (m X : ℕ) (L : List ℕ) (T : Parts)
    (hl : ∀ k ∈ L, 3 ≤ k) :
    realized X (cone d m L) T =
      if Grid.Fits cell (score X) L (tall X h T) then
        Grid.multiplicity L * mon (fraction cell X) (tall X h T) * ink d m X T
      else 0 := by
  induction L generalizing T with
  | nil =>
    have he := cloth_base d m X T 1 (fun _ => 0)
    rw [cloth,realized_mult,one_mul,affine_one] at he
    rw [cone,he]
    split
    next ha => rw [fits_nil.mp ha]; simp [mon]
    rfl
  | cons k L ih =>
    have hk := hl k (List.mem_cons_self ..)
    have hl' : ∀ i ∈ L, 3 ≤ i := fun i hi => hl i (List.mem_cons_of_mem _ hi)
    rw [cone,realized_step cell 3 _ _ _ hk]
    let A := tall X h T
    refine Eq.trans (b := ∑ _p ∈ slot cell (score X) k A, if Grid.Fits cell (score X) (k::L) A then
      Grid.multiplicity L * mon (fraction cell X) A * ink d m X T else 0) ?_ ?_
    · apply sum_congr rfl
      intro p hp
      obtain ⟨hp,hk'⟩ := mem_filter.mp hp
      change p ∈ tall X h T at hp
      rw [ih _ hl',tall_erase]
      simp only [fits_erase hp hk']
      change _ = if Grid.Fits cell (score X) (k::L) (tall X h T) then
        Grid.multiplicity L * mon (fraction cell X) (tall X h T) * ink d m X T else 0
      split
      · have he : mon (fraction cell X) ((tall X h T).erase p) * fraction cell X p =
            mon (fraction cell X) (tall X h T) := prod_erase_mul _ _ hp
        rw [← ink_erase d m X T hp,← he,show fraction cell X p = score X p / cell.val-k by rw [fraction,hk']]
        ring
      ring
    rw [sum_const,nsmul_eq_mul,Grid.multiplicity]
    unfold A
    split
    · rename_i hf
      rw [hf k,List.count_cons_self,Nat.cast_mul]
      ring
    exact mul_zero _
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
def receivable (r : Role) (X : ℕ) (f g : MeasureFn) (T : Parts) :=
  ∑ A ∈ T.powerset,
    if pays r (size X A) (size X (T \ A)) then f A * g (T \ A) else 0

def costed (r : Role) (R S : Program) : ℝ :=
  match r with
  | .basic => dualGain (face-1) face face 1 R S
  | .thin => dualGain (face-1) fine face 0 R S
  | .block => dualGain (face-1) pivot edge 0 R S
  | .wide => dualGain (face-1) floorR face 1 R S + dualGain floorR pivot edge 0 R S +
    dualGain pivot rim line 4 R S + dualGain rim face face 1 R S

variable {x y : ℝ}
lemma basic_eq (hx : 0 ≤ x) (hy : 0 ≤ y) (z : ℝ) :
    (if (face-1 < x ∧ x ≤ face) ∧ y ≤ face-1*x then z else 0) =
      if pays .basic x y then z else 0 := by
  have hl : face-1 < x := lt_of_lt_of_le (by norm_num [face,cell]) hx
  simp only [pays, hl, true_and, one_mul]
  congr 1
  exact propext (by grind)

lemma thin_eq (hx : 0 ≤ x) (y z : ℝ) :
    (if (face-1 < x ∧ x ≤ fine) ∧ y ≤ face-0*x then z else 0) =
      if pays .thin x y then z else 0 := by
  have hl : face-1 < x := lt_of_lt_of_le (by norm_num [face,cell]) hx
  simp only [pays,hl,true_and,zero_mul,sub_zero]
  congr 1

lemma block_eq (hx : 0 ≤ x) (y z : ℝ) :
    (if (face-1 < x ∧ x ≤ pivot) ∧ y ≤ edge-0*x then z else 0) =
      if pays .block x y then z else 0 := by
  have hl : face-1 < x := lt_of_lt_of_le (by norm_num [face,cell]) hx
  simp only [pays,hl,true_and,zero_mul,sub_zero]
  congr 1

set_option maxHeartbeats 1500000 in
lemma wide_eq (hx : 0 ≤ x) (hy : 0 ≤ y) (z : ℝ) :
    (if (face-1 < x ∧ x ≤ floorR) ∧ y ≤ face-1*x then z else 0) +
      (if (floorR < x ∧ x ≤ pivot) ∧ y ≤ edge-0*x then z else 0) +
      (if (pivot < x ∧ x ≤ rim) ∧ y ≤ line-4*x then z else 0) +
      (if (rim < x ∧ x ≤ face) ∧ y ≤ face-1*x then z else 0) =
      if pays .wide x y then z else 0 := by
  have hl : face-1 < x := lt_of_lt_of_le (by norm_num [face,cell]) hx
  have h : floorR ≤ pivot ∧ pivot ≤ rim ∧ rim ≤ face := by
    norm_num [floorR,face,pivot,rim,edge,line,cell]
  have hc : floorR = face-edge := rfl
  have hd : 4*pivot = line-edge := by unfold pivot; ring
  have he : 3*rim = line-face := by unfold rim; ring
  simp only [pays, hl, true_and, one_mul, zero_mul, sub_zero]
  by_cases h1 : x ≤ floorR
  · simp only [not_lt.mpr h1, false_and, ite_false, add_zero, h1, true_and,
      not_lt.mpr (h1.trans h.1),not_lt.mpr (h1.trans (h.1.trans h.2.1))]
    congr 1
    exact propext (by grind)
  by_cases h2 : x ≤ pivot
  · simp only [h1,false_and,ite_false,zero_add,h2,not_lt.mpr h2,
      not_lt.mpr (h2.trans h.2.1),add_zero,lt_of_not_ge h1,and_true]
    congr 1
    exact propext (by grind)
  by_cases h3 : x ≤ rim
  · simp only [h1,h2,false_and,and_false,ite_false,zero_add,h3,
      not_lt.mpr h3,add_zero,lt_of_not_ge h2,and_true]
    congr 1
    exact propext (by grind)
  simp only [h1,h2,h3,false_and,and_false,ite_false,zero_add,lt_of_not_ge h3,true_and]
  congr 1
  exact propext (by grind)

set_option maxHeartbeats 900000 in
lemma received (r : Role) (R S : Program) :
    Returns (fun X => receivable r X (realized X R) (realized X S)) (costed r R S) := by
  cases r with
  | basic =>
    have ha : JoinBand (face-1) face face 1 := by constructor <;> norm_num [face,cell]
    refine (Returns.weave ha R S).equal ?_ rfl
    intro X T
    exact sum_congr rfl fun A _ => basic_eq (size_nn _ _) (size_nn _ _) _
  | thin =>
    have ha : JoinBand (face-1) fine face 0 := by constructor <;> norm_num [face,fine,cell]
    refine (Returns.weave ha R S).equal ?_ rfl
    intro X T
    exact sum_congr rfl fun A _ => thin_eq (size_nn _ _) _ _
  | block =>
    have ha : JoinBand (face-1) pivot edge 0 := by
      constructor <;> norm_num [face,pivot,line,edge,cell]
    refine (Returns.weave ha R S).equal ?_ rfl
    intro X T
    exact sum_congr rfl fun A _ => block_eq (size_nn _ _) _ _
  | wide =>
    have ha : JoinBand (face-1) floorR face 1 := by
      constructor <;> norm_num [face,floorR,edge,cell]
    have hb : JoinBand floorR pivot edge 0 := by
      constructor <;> norm_num [face,floorR,edge,cell,line,pivot]
    have hc : JoinBand pivot rim line 4 := by
      constructor <;> norm_num [face,edge,cell,line,pivot,rim]
    have hd : JoinBand rim face face 1 := by
      constructor <;> norm_num [face,cell,line,rim]
    refine ((((Returns.weave ha R S).add (Returns.weave hb R S)).add
        (Returns.weave hc R S)).add (Returns.weave hd R S)).equal ?_ rfl
    intro X T
    simp only [weave,receivable,← sum_add_distrib]
    exact sum_congr rfl fun A _ => wide_eq (size_nn _ _) (size_nn _ _) _
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk

structure Panel where
  tags : List ℕ
  dust : Tint

def Panel.matches (e : Panel) (X : ℕ) (S : Parts) :=
  Grid.Fits cell (score X) e.tags (tall X h S)

def Panel.ok (e : Panel) := ∀ i ∈ e.tags, 3 ≤ i
def Panel.mat (e : Panel) (X : ℕ) (S : Parts) :=
  if e.matches X S then e.dust.mass X (low X h S) else 0

def Panel.film (e : Panel) (m X : ℕ) (S : Parts) :=
  mon (retained cell X m) (tall X h S) * e.mat X S

def Panel.multiple (e : Panel) : ℝ := Grid.multiplicity e.tags

def Panel.flat (e : Panel) (m : ℕ) (c : ℝ) (b : ℕ → ℝ) : Program :=
  cloth e.dust m e.tags c b
def Panel.one (e : Panel) (m : ℕ) : Program := e.flat m 1 (fun _ => 0)
def Panel.bevel (e : Panel) (m : ℕ) : Program := cone e.dust m e.tags

variable {e f : Panel} {A B T : Parts} {m X : ℕ}
lemma Panel.positive (e : Panel) : 0 < e.multiple := by
  unfold multiple
  exact_mod_cast multiplicity_pos e.tags

lemma Panel.mat_nn (e : Panel) (X : ℕ) (S : Parts) : 0 ≤ e.mat X S :=
  ite_nonneg (Tint.mass_nn ..) le_rfl

lemma Panel.nonzero (he : e.mat X A ≠ 0) :
    e.matches X A ∧ e.dust.mass X (low X h A) ≠ 0 := by
  unfold mat at he
  split at he
  next h => exact ⟨h,he⟩
  exact False.elim (he rfl)

lemma Panel.eval_flat (he : e.ok) (m X : ℕ) (A : Parts) (c : ℝ) (b : ℕ → ℝ) :
    realized X (e.flat m c b) A =
      e.multiple * affine cell (score X) c b (tall X h A) * e.film m X A := by
  rw [flat,cloth_eval _ _ _ _ _ he,film,mat,Panel.matches,multiple,ink]
  split <;> simp

lemma Panel.eval_one (he : e.ok) (m X : ℕ) (A : Parts) :
    realized X (e.one m) A = e.multiple * e.film m X A := by
  rw [one,Panel.eval_flat he,affine_one,mul_one]

lemma Panel.eval_bevel (he : e.ok) (m X : ℕ) (A : Parts) :
    realized X (e.bevel m) A =
      e.multiple * mon (fraction cell X) (tall X h A) * e.film m X A := by
  rw [bevel,cone_eval _ _ _ _ _ he,film,mat,Panel.matches,multiple,ink]
  split <;> simp

structure Patch where
  rate : Role
  west : Panel
  east : Panel

structure Mark where
  price : Plane
  angle : ℤ

def Mark.slope (g : Mark) (i : ℕ) : ℝ := g.price.slope i
def Mark.amount (g : Mark) (X : ℕ) (A : Parts) :=
  g.price.atParts cell (score X) A - g.angle * mon (fraction cell X) A

def Mark.shrink (g : Mark) (m : ℕ) (L : List ℕ) :=
  2 * reduction 3 m L.length * (debt g.price L + max 0 (g.angle : ℝ))

lemma Mark.split (g : Mark) (X : ℕ) (hd : Disjoint A B) (c : ℝ) :
    affine cell (score X) (g.price.base-c) g.slope B +
      affine cell (score X) 0 g.slope A -
      (g.angle:ℝ) * mon (fraction cell X) A * mon (fraction cell X) B =
      g.amount X (A ∪ B) - c := by
  unfold slope
  simp only [amount,Plane.atParts,affine,mon,sum_union hd,prod_union hd]
  ring

lemma Mark.lower (g : Mark) (m X : ℕ) (A : Parts) (hm : Even m)
    (ha : ∀ q ∈ A, h ≤ score X q)
    (hc : reduction 3 m (profileKey cell X A).length ≤ 1/2) :
    mon (retained cell X m) A *
      (g.amount X A - g.shrink m (profileKey cell X A)) ≤ g.amount X A := by
  have hb : (0:ℝ) ≤ (1/(2*(3:ℕ)+1:ℝ))^m := by positivity
  have hb' : (1/(2*(3:ℕ)+1:ℝ))^m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨hl,hu,_⟩ := mon_bound hb hb' A (fun q hq => retained_bd cell 3 X m q hm (ha q hq))
  have hu' := mon_bound (e := 1) zero_le_one le_rfl A
    (v := fraction cell X) fun p _ => by simpa only [sub_self] using fraction_range cell X p
  have hw : (g.angle:ℝ) * mon (fraction cell X) A ≤ max 0 (g.angle : ℝ) :=
    (mul_le_mul_of_nonneg_right (le_max_right ..) hu'.2.2).trans
      (mul_le_of_le_one_right (le_max_left ..) hu'.2.1)
  unfold shrink
  apply debit_le _ (add_nonneg (debt_nonneg ..) (le_max_left ..))
    (by unfold reduction; positivity) hc _ hu
  · unfold amount
    linarith only [hw,debt_bound cell X g.price A]
  simpa only [reduction,profileKey,key_length] using hl
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Patch

variable {e : Patch} {m X : ℕ} {T A B : Parts}
def mass (e : Patch) (X : ℕ) (A B : Parts) :=
  e.west.mat X A * e.east.mat X B
lemma mass_nn (e : Patch) (X : ℕ) (A B : Parts) : 0 ≤ e.mass X A B :=
  mul_nonneg (Panel.mat_nn ..) (Panel.mat_nn ..)

def multiple (e : Patch) := e.west.multiple * e.east.multiple
lemma positive (e : Patch) : 0 < e.multiple :=
  mul_pos (Panel.positive _) (Panel.positive _)

def ok (e : Patch) := e.west.ok ∧ e.east.ok

def paidSum (e : Patch) (X : ℕ) (T : Parts) (f : Parts → Parts → ℝ) :=
  ∑ A ∈ T.powerset,
    if pays e.rate (size X A) (size X (T \ A)) then f A (T \ A) else 0

def collect (e : Patch) (m X : ℕ) (g : Mark) (c : ℝ) (T : Parts) :=
  e.paidSum X T fun A B =>
    e.multiple * (mon (retained cell X m) (tall X h T) *
      (g.amount X (tall X h T) - c)) * e.mass X A B

def value (e : Patch) (m : ℕ) (g : Mark) (c : ℝ) :=
  costed e.rate (e.west.one m) (e.east.flat m (g.price.base - c) g.slope) +
    costed e.rate (e.west.flat m 0 g.slope) (e.east.one m) -
      (g.angle : ℝ) * costed e.rate (e.west.bevel m) (e.east.bevel m)

lemma link (X : ℕ) (hd : Disjoint A B) :
    Disjoint (tall X h A) (tall X h B) :=
  hd.mono (filter_subset _ _) (filter_subset _ _)

lemma split_high (X : ℕ) (A B : Parts) :
    tall X h (A ∪ B) = tall X h A ∪ tall X h B := filter_union ..

lemma sum_link (e : Patch) (m X : ℕ) (g : Mark) (c : ℝ) (hd : Disjoint A B) :
    (e.west.multiple * e.west.film m X A) *
      (e.east.multiple * affine cell (score X) (g.price.base-c) g.slope (tall X h B) * e.east.film m X B) +
    (e.west.multiple * affine cell (score X) 0 g.slope (tall X h A) * e.west.film m X A) *
      (e.east.multiple * e.east.film m X B) -
    (g.angle:ℝ) *
      (e.west.multiple * mon (fraction cell X) (tall X h A) * e.west.film m X A *
        (e.east.multiple * mon (fraction cell X) (tall X h B) * e.east.film m X B)) =
    e.multiple * (mon (retained cell X m) (tall X h (A ∪ B)) *
      (g.amount X (tall X h (A ∪ B)) - c)) * e.mass X A B := by
  rw [split_high,← g.split X (link X hd)]
  simp only [multiple,mass,Panel.film,mon,prod_union (link X hd)]
  ring

set_option maxHeartbeats 800000 in
lemma returns (he : e.ok) (m : ℕ) (g : Mark) (c : ℝ) :
    Returns (fun X => e.collect m X g c) (e.value m g c) := by
  refine (((received e.rate (e.west.one m)
    (e.east.flat m (g.price.base - c) g.slope)).add
    (received e.rate (e.west.flat m 0 g.slope) (e.east.one m))).sub
    ((received e.rate (e.west.bevel m) (e.east.bevel m)).scale (g.angle:ℝ))).equal ?_ rfl
  intro X T
  simp only [collect,paidSum,receivable,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun A hA => ?_
  split
  · rw [Panel.eval_one he.1,Panel.eval_flat he.2,Panel.eval_flat he.1,Panel.eval_one he.2,
      Panel.eval_bevel he.1,Panel.eval_bevel he.2]
    have ha := mem_powerset.mp hA
    have hu := e.sum_link m X g c (show Disjoint A (T \ A) from
      disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha)
    rw [union_sdiff_of_subset ha] at hu
    exact hu
  ring
end Patch
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk

variable {X : ℕ} {T : Parts}
lemma one_part (T : Parts) (f : ℕ → ℝ) (g : MeasureFn) :
    (∑ A ∈ T.powerset, (∑ p ∈ A, if A = {p} then f p else 0) * g (T \ A)) =
      ∑ p ∈ T, f p * g (T.erase p) := by
  have h (A : Parts) (ha : A ∈ T.powerset) :
      (∑ p ∈ A, if A = {p} then f p else 0) * g (T \ A) =
        ∑ p ∈ T, if A = {p} then f p * g (T \ A) else 0 := by
    simp only [sum_mul,ite_mul,zero_mul]
    apply sum_subset (mem_powerset.mp ha)
    intro p _ hp
    rw [ite_eq_right (show A ≠ {p} from fun he => hp (by rw [he]; simp))]
  rw [sum_congr rfl h,sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_ite_eq',ite_eq_left (mem_powerset.mpr (singleton_subset_iff.mpr hp)),sdiff_singleton_eq_erase]

def number (X : ℕ) (L R : List ℕ) (T : Parts) : ℝ :=
  ∑ A ∈ T.powerset, (if Grid.Fits cell (score X) L A then 1 else 0) *
    (if Grid.Fits cell (score X) R (T \ A) then 1 else 0)

lemma number_nil (X : ℕ) (R : List ℕ) (T : Parts) :
    number X [] R T = if Grid.Fits cell (score X) R T then 1 else 0 := by
  simp only [number,fits_nil,ite_mul,one_mul,zero_mul,sum_ite_eq',
    mem_powerset,empty_subset,ite_true,sdiff_empty]

lemma fits_one_count (X k : ℕ) (T : Parts) :
    (if Grid.Fits cell (score X) [k] T then (1:ℝ) else 0) =
      ∑ p ∈ T, if T = {p} then (if label cell (score X p) = k then 1 else 0) else 0 := by
  by_cases h : ∃ p, T = {p}
  · obtain ⟨p,rfl⟩ := h
    have he := fits_iff_key cell (score X) (L := [k]) {p} (by simp [sorted])
    simp [he,key]
  rw [sum_eq_zero fun p _ => ite_eq_right (show T ≠ {p} from fun hh => h ⟨p,hh⟩)]
  apply ite_eq_right
  intro hf
  have hm := hf k
  rw [List.count_singleton_self] at hm
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (slot cell (score X) k T).card by omega)
  obtain ⟨hp,hk⟩ := mem_filter.mp hp
  have he := fits_nil.mp ((fits_erase hp hk).mpr hf)
  exact h ⟨p,by rw [← insert_erase hp,he];rfl⟩

lemma number_single (X k : ℕ) (R : List ℕ) (T : Parts) :
    number X [k] R T =
      if Grid.Fits cell (score X) (k::R) T then ((k::R).count k:ℝ) else 0 := by
  simp only [number,fits_one_count]
  rw [one_part (g := fun A => if Grid.Fits cell (score X) R A then 1 else 0)]
  simp only [ite_mul,one_mul,zero_mul]
  rw [← sum_filter]
  have he (p : ℕ) (hp : p ∈ slot cell (score X) k T) :
      Grid.Fits cell (score X) R (T.erase p) ↔ Grid.Fits cell (score X) (k::R) T :=
    fits_erase (mem_filter.mp hp).1 (mem_filter.mp hp).2
  change (∑ p ∈ slot cell (score X) k T, if Grid.Fits cell (score X) R (T.erase p) then 1 else 0) = _
  rw [sum_congr rfl fun p hp => if_congr (he p hp) rfl rfl,sum_const,nsmul_eq_mul]
  split
  next h => rw [h k,mul_one]
  rw [mul_zero]
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk

def openGate (X : ℕ) (T : Parts) :=
  level < size X T ∧ ¬passages 10 slack qcap X T

def Credit (g : Side) (w : ℝ) :=
  ∃ f : Side, Returns f w ∧ (∀ X T, f X T ≤ g X T) ∧
    (∀ X T, openGate X T → 0 ≤ g X T ∧ f X T ≤ 0)

namespace Credit
variable {f g : Side} {w v : ℝ}
lemma zero : Credit (fun _ _ => 0) 0 :=
  ⟨_,Returns.zero,fun _ _ => le_rfl,fun _ _ _ => ⟨le_rfl,le_rfl⟩⟩

lemma equal (hf : Credit f w) (he : ∀ X T, f X T = g X T) (hv : w = v) :
    Credit g v := (show f = g from funext fun X => funext (he X)) ▸ hv ▸ hf

lemma add (hf : Credit f w) (hg : Credit g v) :
    Credit (fun X T => f X T + g X T) (w+v) := by
  obtain ⟨_,hf,ha,hc⟩ := hf
  obtain ⟨_,hg,hb,hd⟩ := hg
  exact ⟨_,hf.add hg,fun X T => add_le_add (ha X T) (hb X T),fun X T h =>
    ⟨add_nonneg (hc X T h).1 (hd X T h).1,add_nonpos (hc X T h).2 (hd X T h).2⟩⟩

lemma scale (hf : Credit f w) {c : ℝ} (hc : 0 ≤ c) :
    Credit (fun X T => c*f X T) (c*w) := by
  obtain ⟨_,hf,ha,hb⟩ := hf
  exact ⟨_,hf.scale c,fun X T => mul_le_mul_of_nonneg_left (ha X T) hc,fun X T h =>
    ⟨mul_nonneg hc (hb X T h).1,mul_nonpos_of_nonneg_of_nonpos hc (hb X T h).2⟩⟩

lemma sum {α : Type} (D : Finset α) (G : α → Side) (v : α → ℝ)
    (h : ∀ i ∈ D, Credit (G i) (v i)) :
    Credit (fun X T => ∑ i ∈ D, G i X T) (∑ i ∈ D, v i) := by
  induction D using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero
  | @insert i D hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma earns (hf : Credit f w) (hv : v ≤ w) : Earns 10 slack qcap f v := by
  obtain ⟨_,hf,ha,hb⟩ := hf
  exact hf.earns hv ha fun X T hl hn => hb X T ⟨hl,hn⟩
end Credit
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Patch

variable {e : Patch} {m X : ℕ} {A B T : Parts} {L : List ℕ} {g : Mark}

structure Valid (e : Patch) (g : Mark) (m : ℕ) (L : List ℕ) : Prop where
  ready : e.ok
  even : Even m
  small : reduction 3 m L.length ≤ 1/2
  capable : ∀ X A B, Disjoint A B → e.mass X A B ≠ 0 →
    (A ∪ B).card ≤ 10 ∧ profileKey cell X (tall X h (A ∪ B)) = L ∧
      (¬pays e.rate (size X A) (size X B) → 0 ≤ g.amount X (tall X h (A ∪ B)))

def worth (e : Patch) (g : Mark) (m : ℕ) (L : List ℕ) :=
  e.value m g (g.shrink m L) / e.multiple

def gross (e : Patch) (g : Mark) (X : ℕ) (T : Parts) :=
  ∑ A ∈ T.powerset, g.amount X (tall X h T) * e.mass X A (T \ A)

lemma Valid.point (hv : e.Valid g m L) (X : ℕ) (ha : A ⊆ T) (he : e.mass X A (T \ A) ≠ 0) :
    T.card ≤ 10 ∧ profileKey cell X (tall X h T) = L ∧
      (¬pays e.rate (size X A) (size X (T \ A)) → 0 ≤ g.amount X (tall X h T)) := by
  have hc := hv.capable X A (T \ A)
    (disjoint_left.mpr fun _ hA hB => (mem_sdiff.mp hB).2 hA) he
  rw [union_sdiff_of_subset ha] at hc
  exact hc

lemma Valid.recover (hv : e.Valid g m L) (X : ℕ) (T : Parts) :
    e.collect m X g (g.shrink m L) T ≤ e.multiple * e.gross g X T := by
  rw [gross,mul_sum]
  apply sum_le_sum
  intro A hA
  by_cases he : e.mass X A (T \ A) = 0
  · simp only [he,mul_zero,ite_self,le_refl]
  have hs := hv.point X (mem_powerset.mp hA) he
  split
  · rw [← mul_assoc e.multiple (g.amount X (tall X h T))]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ e.positive.le)
      (e.mass_nn ..)
    rw [← hs.2.1]
    exact g.lower _ _ _ hv.even (fun _ hp => (tall_iff.mp hp).2) (hs.2.1.symm ▸ hv.small)
  next hp => exact mul_nonneg e.positive.le (mul_nonneg (hs.2.2 hp) (e.mass_nn ..))

lemma Valid.out (hv : e.Valid g m L) (ho : openGate X T)
    (ha : A ⊆ T) (he : e.mass X A (T \ A) ≠ 0) :
    ¬pays e.rate (size X A) (size X (T \ A)) := by
  intro hp
  have hd : Disjoint A (T \ A) := disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha
  have hu := union_sdiff_of_subset ha
  have hp' := covers hd (show (A ∪ (T \ A)).card ≤ 10 by rw [hu]; exact (hv.point X ha he).1)
    (by rw [hu]; exact ho.1) hp
  rw [hu] at hp'
  exact ho.2 hp'

lemma Valid.credit (hv : e.Valid g m L) :
    Credit (e.gross g) (e.worth g m L) := by
  have hr := (returns hv.ready m g (g.shrink m L)).scale (1/e.multiple)
  have hw : 1/e.multiple * e.value m g (g.shrink m L) = e.worth g m L := by unfold worth; ring
  rw [hw] at hr
  refine ⟨_,hr,?_,?_⟩
  · intro X T
    rw [one_div,inv_mul_le_iff₀ e.positive]
    exact hv.recover X T
  intro X T ho
  constructor
  · apply sum_nonneg
    intro A hA
    by_cases he : e.mass X A (T \ A) = 0
    · rw [he,mul_zero]
    have ha := mem_powerset.mp hA
    exact mul_nonneg ((hv.point X ha he).2.2 (hv.out ho ha he)) (e.mass_nn ..)
  apply mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_one e.positive.le)
  apply sum_nonpos
  intro A hA
  by_cases he : e.mass X A (T \ A) = 0
  · simp only [he,mul_zero,ite_self,le_refl]
  rw [ite_eq_right (hv.out ho (mem_powerset.mp hA) he)]
end Patch
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
def tintPair (l r : Tint) (X : ℕ) (T : Parts) :=
  ∑ A ∈ T.powerset, l.mass X A * r.mass X (T \ A)

lemma tintPair_clear (r : Tint) (X : ℕ) (T : Parts) :
    tintPair (.clear 0) r X T = r.mass X T := by
  simp only [tintPair,Tint.blank,ite_mul,one_mul,zero_mul,sum_ite_eq',
    mem_powerset,empty_subset,ite_true,sdiff_empty]

lemma tintPair_mark (b : Bool) (l r X : ℕ) (T : Parts) :
    tintPair (.mark b l 0) (.clear r) X T = (.mark b l r : Tint).mass X T := by
  rw [Tint.mark_mass]
  simp only [tintPair,Tint.mark_single,Tint.clear_mass]
  exact one_part T (fun p => flag b l (score X p)) (layer X r)

lemma tall_diff (X : ℕ) (T A : Parts) :
    tall X h (T \ A) = tall X h T \ tall X h A := by
  ext p
  have hi (R S : Parts) : p ∈ R \ S ↔ p ∈ R ∧ p ∉ S := Finset.mem_sdiff
  simp only [tall_iff,hi]
  tauto

lemma low_diff (X : ℕ) (T A : Parts) :
    low X h (T \ A) = low X h T \ low X h A := by
  ext p
  have hi (R S : Parts) : p ∈ R \ S ↔ p ∈ R ∧ p ∉ S := Finset.mem_sdiff
  simp only [low_iff,hi]
  tauto

lemma Patch.pair (e : Patch) (X : ℕ) (T : Parts) :
    (∑ A ∈ T.powerset, e.mass X A (T \ A)) =
      number X e.west.tags e.east.tags (tall X h T) *
        tintPair e.west.dust e.east.dust X (low X h T) := by
  let f := fun A B =>
    (if Grid.Fits cell (score X) e.west.tags A then e.west.dust.mass X B else 0) *
    (if Grid.Fits cell (score X) e.east.tags (tall X h T \ A) then
      e.east.dust.mass X (low X h T \ B) else 0)
  simp only [mass,Panel.mat,Panel.matches,tall_diff,low_diff]
  change (∑ A ∈ T.powerset, f (tall X h A) (low X h A)) = _
  rw [split_sum X h T f,number,tintPair,sum_mul]
  apply sum_congr rfl
  intro A _
  rw [mul_sum]
  apply sum_congr rfl
  intro B _
  unfold f
  split <;> split <;> simp

lemma Patch.gross_eq (e : Patch) (g : Mark) (X : ℕ) (T : Parts) :
    e.gross g X T = g.amount X (tall X h T) *
      (number X e.west.tags e.east.tags (tall X h T) *
        tintPair e.west.dust e.east.dust X (low X h T)) := by
  rw [gross,← mul_sum,e.pair]
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk

inductive Guide
  | basic
  | thin
  | single (i : ℕ)
  | linked (i : ℕ)
  deriving DecidableEq

def Guide.mode : Guide → Role
  | .basic => .basic
  | .thin => .thin
  | .single i => if i=6 then .block else .wide
  | _ => .wide

def Guide.west : Guide → List ℕ
  | .single i | .linked i => [i]
  | _ => []

def Guide.east (d : Guide) (L : List ℕ) : List ℕ :=
  match d with
  | .single i | .linked i => L.erase i
  | _ => L

def Guide.divisor (d : Guide) (L : List ℕ) : ℕ :=
  match d with
  | .single i | .linked i => L.count i
  | _ => 1

def Guide.uses (d : Guide) (L : List ℕ) : Prop :=
  match d with
  | .single i | .linked i => i ∈ L
  | _ => True

def Guide.carrying : Guide → Bool
  | .thin | .linked _ => true
  | _ => false

def Guide.wrap (d : Guide) (L : List ℕ) (w e : Tint) : Patch :=
  ⟨d.mode, ⟨d.west,w⟩,⟨d.east L,e⟩⟩

def Guide.base (d : Guide) (L : List ℕ) : Patch := d.wrap L (.clear 0) (.clear 0)

def Guide.chip (d : Guide) (L : List ℕ) (b : Bool) (r i : ℕ) : Patch :=
  if d.carrying then d.wrap L (.mark b (r-i) 0) (.clear i)
  else d.wrap L (.clear 0) (.mark b (r-i) i)

variable {d : Guide} {L : List ℕ} {i : ℕ}

lemma Guide.divisor_pos (h : d.uses L) : 0 < (d.divisor L : ℝ) := by
  cases d <;> simp only [uses,divisor,Nat.cast_one,zero_lt_one,Nat.cast_pos,List.count_pos_iff] at * <;>
    assumption

lemma roll_iff (X : ℕ) (T : Parts) (hi : i ∈ L) :
    Grid.Fits cell (score X) (i::L.erase i) T ↔ Grid.Fits cell (score X) L T := by
  have he := List.perm_cons_erase hi
  have hc (k : ℕ) := he.count_eq k
  unfold Grid.Fits
  simp only [hc]

lemma Guide.factor (hd : d.uses L) (hs : sorted L) (X : ℕ) (T : Parts) :
    number X d.west (d.east L) T =
      if profileKey cell X T = L then (d.divisor L : ℝ) else 0 := by
  have hh := fits_iff_key cell (score X) T hs
  cases d with
  | basic | thin =>
    simp only [west,east,divisor,Nat.cast_one,number_nil,hh,profileKey]
  | single i | linked i =>
    change i ∈ L at hd
    simp only [west,east,divisor,number_single,roll_iff X T hd,hh,profileKey,
      (List.perm_cons_erase hd).count_eq i]

lemma Guide.tagged (hd : d.uses L) (hs : sorted L) {X : ℕ} {A B : Parts}
    (hab : Disjoint A B) (ha : Grid.Fits cell (score X) d.west A)
    (hb : Grid.Fits cell (score X) (d.east L) B) :
    profileKey cell X (A ∪ B) = L := by
  apply (fits_iff_key _ _ _ hs).mp
  have h0 : Grid.Fits cell (score X) (d.west ++ d.east L) (A ∪ B) := by
    intro k
    have hf : slot cell (score X) k (A ∪ B) =
        slot cell (score X) k A ∪ slot cell (score X) k B := filter_union ..
    rw [hf,card_union_of_disjoint
      (show Disjoint (slot cell (score X) k A) (slot cell (score X) k B) from
        hab.mono (filter_subset _ _) (filter_subset _ _)),ha k,hb k,List.count_append]
  cases d with
  | basic | thin => exact h0
  | single i | linked i => exact (roll_iff X (A ∪ B) hd).mp h0
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
variable {d : Guide} {L : List ℕ} {g : Mark} {m r : ℕ} {b : Bool}

def posted (L : List ℕ) (g : Mark) (X : ℕ) (A : Parts) :=
  if profileKey cell X A = L then g.amount X A else 0

def price (L : List ℕ) (g : Mark) (d : Tint) (X : ℕ) (T : Parts) :=
  posted L g X (tall X h T) * d.mass X (low X h T)

def Guide.basePay (d : Guide) (g : Mark) (m : ℕ) (L : List ℕ) :=
  (d.base L).worth g m L / (d.divisor L : ℝ)
def Guide.chipPay (d : Guide) (g : Mark) (m : ℕ) (L : List ℕ) (b : Bool) (r i : ℕ) :=
  (d.chip L b r i).worth g m L / (d.divisor L : ℝ)

lemma Guide.norm (hd : d.uses L) (hs : sorted L) (w e : Tint)
    (hc : (d.wrap L w e).Valid g m L) :
    Credit (fun X T => posted L g X (tall X h T) * tintPair w e X (low X h T))
      ((d.wrap L w e).worth g m L / (d.divisor L : ℝ)) := by
  have hp := Guide.divisor_pos hd
  refine (hc.credit.scale (div_nonneg zero_le_one hp.le)).equal ?_ (by ring)
  intro X T
  rw [Patch.gross_eq]
  simp only [wrap,Guide.factor hd hs,posted]
  split
  · field_simp
  ring

lemma Guide.base_credit (hd : d.uses L) (hs : sorted L)
    (hc : (d.base L).Valid g m L) :
    Credit (price L g (.clear 0)) (d.basePay g m L) := by
  refine (Guide.norm hd hs (.clear 0) (.clear 0) hc).equal ?_ rfl
  intro X T
  rw [price,tintPair_clear]

lemma Guide.chip_credit (hd : d.uses L) (hs : sorted L) {i : ℕ}
    (hc : (d.chip L b r i).Valid g m L) :
    Credit (price L g (.mark b (r-i) i)) (d.chipPay g m L b r i) := by
  rw [chipPay]
  rw [chip] at hc ⊢
  split at hc
  next hh =>
    rw [ite_eq_left hh]
    refine (Guide.norm hd hs _ _ hc).equal ?_ rfl
    intro X T
    rw [price,tintPair_mark]
  next hh =>
    rw [ite_eq_right hh]
    refine (Guide.norm hd hs _ _ hc).equal ?_ rfl
    intro X T
    rw [price,tintPair_clear]

def portion (b : Bool) (r X : ℕ) (T : Parts) :=
  ∑ p ∈ T, if accept b (score X p) then solo X r p (T.erase p) else 0

lemma portion_eq (b : Bool) (r X : ℕ) (T : Parts) :
    ∑ i ∈ range (r+1), (r.choose i:ℝ) * (Tint.mark b (r-i) i).mass X T =
      portion b r X T := by
  simp only [Tint.mark_mass,mul_sum,portion]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  by_cases he : accept b (score X p)
  · simp only [flag,ite_eq_left he,solo,carry,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [pow_succ]
    ring
  simp [flag,he]

def portionPrice (L : List ℕ) (g : Mark) (b : Bool) (r X : ℕ) (T : Parts) :=
  posted L g X (tall X h T) * portion b r X (low X h T)

def Guide.portionPay (d : Guide) (g : Mark) (m : ℕ) (L : List ℕ) (b : Bool) (r : ℕ) :=
  ∑ i ∈ range (r+1), (r.choose i:ℝ) * d.chipPay g m L b r i

lemma Guide.portion_credit (hd : d.uses L) (hs : sorted L)
    (hc : ∀ i ≤ r, (d.chip L b r i).Valid g m L) :
    Credit (portionPrice L g b r) (d.portionPay g m L b r) := by
  refine (Credit.sum (range (r+1))
    (fun i X T => (r.choose i:ℝ) * price L g (.mark b (r-i) i) X T)
    (fun i => (r.choose i:ℝ) * d.chipPay g m L b r i)
    (fun i hi => (Guide.chip_credit hd hs (hc i (Nat.le_of_lt_succ (mem_range.mp hi)))).scale
      (Nat.cast_nonneg _))).equal ?_ rfl
  intro X T
  rw [portionPrice,← portion_eq,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
def Gain (g : Side) (v : ℝ) := ∃ w, v ≤ w ∧ Credit g w
namespace Gain
variable {f g : Side} {v w : ℝ}
lemma zero : Gain (fun _ _ => 0) 0 := ⟨0,le_rfl,Credit.zero⟩
lemma equal (hf : Gain f v) (hf' : ∀ X T, f X T = g X T) (hv : w ≤ v) : Gain g w := by
  obtain ⟨_,hx,hy⟩ := hf
  exact ⟨_,hv.trans hx,hy.equal hf' rfl⟩
lemma add (hf : Gain f v) (hg : Gain g w) : Gain (fun X T => f X T + g X T) (v+w) := by
  obtain ⟨_,he,hf⟩ := hf
  obtain ⟨_,hk,hg⟩ := hg
  exact ⟨_,add_le_add he hk,hf.add hg⟩
lemma sum {α : Type} (D : Finset α) (G : α → Side) (v : α → ℝ)
    (h : ∀ i ∈ D, Gain (G i) (v i)) :
    Gain (fun X T => ∑ i ∈ D, G i X T) (∑ i ∈ D, v i) := by
  induction D using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero
  | @insert i D hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma earns (hf : Gain g v) (hv : w ≤ v) : Earns 10 slack qcap g w := by
  obtain ⟨_,ha,hb⟩ := hf
  exact hb.earns (hv.trans ha)
end Gain

structure Rates where
  sheets : Bool → ℕ → Bank
  angle : Angle

def Rates.mark (a : Rates) (L : List ℕ) (b : Bool) (r : ℕ) : Mark :=
  ⟨a.sheets b r L, if r = 0 then a.angle L else 0⟩

def Rates.menu (a : Rates) (D : Support) (b : Bool) (X : ℕ) : Menu :=
  figure cell X D (a.sheets b) a.angle

def Rates.listed (a : Rates) (D : Support) (X : ℕ) : MeasureFn :=
  together cell 3 X fine 5 (a.menu D false X) (a.menu D true X)

def Rates.row (a : Rates) (L : List ℕ) (b : Bool) : ℕ → Side
  | 0 => price L (a.mark L b 0) (.clear 0)
  | r+1 => portionPrice L (a.mark L b (r+1)) b r

def Rates.all (a : Rates) (L : List ℕ) (X : ℕ) (T : Parts) :=
  a.row L false 0 X T + ∑ r ∈ range 5,
    (a.row L false (r+1) X T + a.row L true (r+1) X T)

lemma amount_eq (a : Rates) (L : List ℕ) (b : Bool) (r X : ℕ) (A : Parts) :
    (a.mark L b r).amount X A =
      (a.sheets b r L).atParts cell (score X) A +
        (if r=0 then -(a.angle L:ℝ)*mon (fraction cell X) A else 0) := by
  unfold Mark.amount Rates.mark
  simp only
  split <;> simp [sub_eq_add_neg]

lemma blend_split (r X : ℕ) (B : Parts) (f g : ℝ) (hb : ∀ p ∈ B, score X p < h) :
    f * portion false r X B + g * portion true r X B =
      mon (score X) B * blend cell 3 X fine r f g B := by
  rw [blend_sum r f g hb]
  simp only [portion,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  by_cases hh : score X p < fine <;> simp [accept,hb p hp,hh]

lemma Rates.all_eq (a : Rates) (L : List ℕ) (X : ℕ) (T : Parts) :
    a.all L X T =
      if profileKey cell X (tall X h T) = L then
        duet cell 3 X fine 5 (fun i A => (a.mark L false i).amount X A)
          (fun i A => (a.mark L true i).amount X A) (tall X h T) (low X h T) else 0 := by
  let A := tall X h T
  let B := low X h T
  have hb : ∀ p ∈ B, score X p < h := fun _ hp => (low_iff.mp hp).2
  by_cases he : profileKey cell X (tall X h T) = L
  · simp only [all,row,price,portionPrice,posted,he,ite_true,duet,mul_add,mul_sum,
      Tint.clear_mass,layer]
    rw [mul_left_comm]
    exact congrArg (_ + ·) (sum_congr rfl fun i _ => blend_split i X B _ _ hb)
  simp [all,row,price,portionPrice,posted,he]

lemma Rates.listed_eq (a : Rates) (D : Support) (X : ℕ) (T : Parts) :
    ∑ L ∈ D.toFinset, a.all L X T = a.listed D X T := by
  have eq : h = grain cell 3 := rfl
  simp only [all_eq,eq,sum_ite_eq,List.mem_toFinset,listed,together,menu]
  unfold figure
  by_cases hh : profileKey cell X (tall X (grain cell 3) T) ∈ D
  · simp only [hh,ite_true,duet,amount_eq]
  simp [hh,duet,blend]

abbrev Bids := List ℕ → Bool → ℕ → ℝ

def combinedBid (v : Bids) (L : List ℕ) := v L false 0 +
  ∑ r ∈ range 5, (v L false (r+1) + v L true (r+1))

lemma Rates.gain (a : Rates) (D : Support) (v : Bids)
    (hv : ∀ L ∈ D, ∀ b r, r ≤ 5 → (r = 0 → b = false) →
      Gain (a.row L b r) (v L b r)) :
    Gain (a.listed D) (∑ L ∈ D.toFinset, combinedBid v L) := by
  refine (Gain.sum D.toFinset a.all (combinedBid v) ?_).equal (a.listed_eq D) le_rfl
  intro L hL
  have hb := hv L (List.mem_toFinset.mp hL)
  refine (hb false 0 (by decide) (fun _ => rfl)).add
    (Gain.sum (range 5) (fun r X T => a.row L false (r+1) X T + a.row L true (r+1) X T)
      (fun r => v L false (r+1) + v L true (r+1)) ?_)
  intro r hr
  have hh : r+1 ≤ 5 := mem_range.mp hr
  exact (hb false _ hh (by simp)).add (hb true _ hh (by simp))
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk

def corner (a b c w z : ℤ) := decide (
  0 ≤ a+b ∧ 0 ≤ a+c ∧ 0 ≤ a+b+c-w ∧
  (0 ≤ a ∨ (1 ≤ z ∧ 0 < w ∧
   (0 ≤ b-c-w ∨ b-c-w+2*w ≤ 0 ∨ (b-c-w)^2 ≤ 4*w*(a+c)))))

variable {a b c w z x y : ℝ}

lemma chord_pos (hx : 0 ≤ x) (hx' : x ≤ 1) (hc : 0 ≤ a+c) (hb : 0 ≤ a+b)
    (hw : 0 < w) (hh : 0 ≤ b-c-w ∨ b-c-w+2*w ≤ 0 ∨ (b-c-w)^2 ≤ 4*w*(a+c)) :
    0 ≤ a+b*x+c*(1-x)-w*(x*(1-x)) := by
  rcases hh with ha|ha|ha
  · linarith only [hc,mul_nonneg ha hx,mul_nonneg hw.le (sq_nonneg x)]
  · linarith only [hb,mul_nonpos_of_nonpos_of_nonneg ha (sub_nonneg.mpr hx'),
      mul_nonneg hw.le (sq_nonneg (1-x))]
  apply nonneg_of_mul_nonneg_right _ (show 0 < 4*w by positivity)
  linarith only [ha,sq_nonneg (2*w*x+(b-c-w))]

lemma bilinear_pos (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hs : z ≤ x+y) (hb : 0 ≤ a+b) (hc : 0 ≤ a+c) (hd : 0 ≤ a+b+c-w)
    (he : 0 ≤ a ∨ (1 ≤ z ∧ 0 < w ∧
      (0 ≤ b-c-w ∨ b-c-w+2*w ≤ 0 ∨ (b-c-w)^2 ≤ 4*w*(a+c)))) :
    0 ≤ a+b*x+c*y-w*(x*y) := by
  have hl : 0 ≤ a+b*x+c-w*x := by
    linarith only [mul_nonneg (sub_nonneg.mpr hx') hc,mul_nonneg hx hd]
  rcases le_total (c-w*x) 0 with hn|hn
  · linarith only [hl,mul_nonpos_of_nonpos_of_nonneg hn (sub_nonneg.mpr hy')]
  rcases he with ha|⟨hz,hw,hh⟩
  · linarith only [mul_nonneg (sub_nonneg.mpr hx') ha,mul_nonneg hx hb,mul_nonneg hn hy]
  have hxy : 0 ≤ y-(1-x) := by linarith
  linarith only [chord_pos hx hx' hc hb hw hh,mul_nonneg hn hxy]

lemma corner_pos {a b c w z : ℤ} (h : corner a b c w z)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) (hs : (z:ℝ) ≤ x+y) :
    0 ≤ (a:ℝ)+b*x+c*y-w*(x*y) := by
  obtain ⟨hb,hc,hd,he⟩ := of_decide_eq_true h
  apply bilinear_pos hx hx' hy hy' hs <;> exact_mod_cast ‹_›
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
variable {A B T : Parts} {U V : List ℕ} {X i j : ℕ} {g : Mark} {z : ℤ}

lemma pick_label {L : List ℕ} (h : Grid.Fits cell (score X) (i::L) T) :
    ∃ p ∈ T, label cell (score X p) = i ∧ Grid.Fits cell (score X) L (T.erase p) := by
  have hc := h i
  rw [List.count_cons_self] at hc
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (slot cell (score X) i T).card by omega)
  have he := mem_filter.mp hp
  exact ⟨p,he.1,he.2,(fits_erase he.1 he.2).mpr h⟩

lemma pair_pos (ha : Grid.Fits cell (score X) [i,j] T)
    (hz : (z:ℝ) ≤ ∑ p ∈ T, fraction cell X p)
    (hb : corner g.price.base (g.price.slope i) (g.price.slope j) g.angle z) :
    0 ≤ g.amount X T := by
  obtain ⟨p,hp,hk,ht⟩ := pick_label ha
  obtain ⟨q,hq,hl,hf⟩ := pick_label ht
  have hh := fits_nil.mp hf
  have hm : T.erase p = {q} := by rw [← insert_erase hq,hh]; rfl
  rw [←sum_erase_add T _ hp,hm,sum_singleton,add_comm] at hz
  have he := corner_pos hb (fraction_range cell X p).1 (fraction_range cell X p).2
    (fraction_range cell X q).1 (fraction_range cell X q).2 hz
  unfold Mark.amount Plane.atParts affine mon
  rw [←sum_erase_add T _ hp,←prod_erase_mul T _ hp,hm,sum_singleton,prod_singleton]
  change 0 ≤ (g.price.base:ℝ) + ((g.price.slope (label cell (score X q)):ℝ) * fraction cell X q +
    (g.price.slope (label cell (score X p)):ℝ) * fraction cell X p) -
      g.angle * (fraction cell X q * fraction cell X p)
  rw [hk,hl]
  linarith only [he]

def cornerTest (g : Mark) (z : ℤ) : List ℕ → Bool
  | [i,j] => corner g.price.base (g.price.slope i) (g.price.slope j) g.angle z
  | _ => false

lemma cornerTest_ok (h : cornerTest g z U) (ht : Grid.Fits cell (score X) U T)
    (hz : (z:ℝ) ≤ ∑ p ∈ T, fraction cell X p) : 0 ≤ g.amount X T := by
  match U with
  | [] => cases h
  | [_] => cases h
  | [_,_] => exact pair_pos ht hz h
  | _::_::_::_ => cases h

def rebate (p : Plane) (U : List ℕ) (t : ℤ) :=
  (U.map fun i => min 0 (p.slope i-t)).sum

lemma rebate_lower (p : Plane) (X : ℕ) (A : Parts) (t : ℤ) :
    (rebate p (profileKey cell X A) t:ℝ) ≤
      (∑ q ∈ A, (p.slope (label cell (score X q)):ℝ) * fraction cell X q) -
        t * ∑ q ∈ A, fraction cell X q := by
  rw [rebate,int_map,profileKey,key_map,mul_sum,←sum_sub_distrib]
  refine sum_le_sum fun q _ => ?_
  simp only [Int.cast_min,Int.cast_zero,Int.cast_sub]
  have hh := fraction_range cell X q
  simpa only [one_mul] using slope_lower (b := (p.slope (label cell (score X q)):ℝ))
    (t := t) hh.1 hh.2

def dualTest (g : Mark) (z : ℤ) (U V : List ℕ) :=
  decide (g.angle = 0) && (0::V.map g.price.slope).any fun t =>
    decide (0 ≤ t ∧ 0 ≤ g.price.base + rebate g.price U 0 + rebate g.price V t + t*z)

lemma dualTest_ok (hd : Disjoint A B)
    (h : dualTest g z (profileKey cell X A) (profileKey cell X B))
    (hz : (z:ℝ) ≤ ∑ p ∈ B, fraction cell X p) : 0 ≤ g.amount X (A ∪ B) := by
  rw [dualTest,Bool.and_eq_true] at h
  obtain ⟨t,_,ht⟩ := List.any_eq_true.mp h.2
  obtain ⟨ht,ht'⟩ := of_decide_eq_true ht
  have hx : 0 ≤ (g.price.base:ℝ) + rebate g.price (profileKey cell X A) 0 +
      rebate g.price (profileKey cell X B) t + t*z := by exact_mod_cast ht'
  have hu := rebate_lower g.price X A 0
  have hv := rebate_lower g.price X B t
  simp only [Int.cast_zero,zero_mul,sub_zero] at hu
  rw [Mark.amount,of_decide_eq_true h.1,Int.cast_zero,zero_mul,sub_zero,
    Plane.atParts,affine,sum_union hd]
  change 0 ≤ (g.price.base:ℝ) +
    ((∑ q ∈ A, (g.price.slope (label cell (score X q)):ℝ) * fraction cell X q) +
      ∑ q ∈ B, (g.price.slope (label cell (score X q)):ℝ) * fraction cell X q)
  linarith only [hx,hu,hv,mul_le_mul_of_nonneg_left hz (by exact_mod_cast ht : 0 ≤ (t:ℝ))]
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
variable {A B T : Parts} {U V L : List ℕ} {X d r : ℕ} {g : Mark}

lemma fits_key (X : ℕ) (T : Parts) : Grid.Fits cell (score X) (profileKey cell X T) T :=
  fun _ => (key_count _ _ _).symm

lemma join_fits (hd : Disjoint A B) (ha : Grid.Fits cell (score X) U A)
    (hb : Grid.Fits cell (score X) V B) :
    Grid.Fits cell (score X) (U++V) (A ∪ B) := by
  intro k
  have hf : slot cell (score X) k (A ∪ B) =
      slot cell (score X) k A ∪ slot cell (score X) k B := filter_union ..
  rw [hf,card_union_of_disjoint
    (show Disjoint (slot cell (score X) k A) (slot cell (score X) k B) from
      hd.mono (filter_subset _ _) (filter_subset _ _)),ha k,hb k,List.count_append]

def signTest (g : Mark) (d r : ℕ) (U V : List ℕ) : Bool :=
  decide (V.length+V.sum+r*3 ≤ d) ||
    dualTest g (rhs d 3 r V) U V ||
      cornerTest g (rhs d 3 r V) (U++V)

lemma signTest_ok (hd : Disjoint A B)
    (ht : signTest g d r (profileKey cell X A) (profileKey cell X B))
    (hs : cell.val*d < size X B + r*h) : 0 ≤ g.amount X (A ∪ B) := by
  have hu : ((rhs d 3 r (profileKey cell X B)):ℝ) <
      ∑ p ∈ B, fraction cell X p := by
    rw [fraction_sum,rhs]
    simp only [Int.cast_sub,Int.cast_natCast,Int.cast_mul,Int.cast_ofNat,Nat.cast_ofNat]
    have hh : h = cell.val*3 := by simp [h,grain]
    have hm := cell.pos
    rw [hh] at hs
    field_simp
    linarith only [hs]
  simp only [signTest,Bool.or_eq_true] at ht
  rcases ht with (ht|ht)|ht
  · have hh : ((profileKey cell X B).length:ℝ)+(profileKey cell X B).sum+
        r*3 ≤ d := by exact_mod_cast of_decide_eq_true ht
    have ha : (∑ p ∈ B, fraction cell X p) ≤ ((profileKey cell X B).length:ℝ) := by
      simpa only [sum_const,nsmul_eq_mul,mul_one,profileKey,key_length] using
        sum_le_sum (s := B) (fun p _ => (fraction_range cell X p).2)
    simp only [rhs,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Nat.cast_ofNat] at hu
    linarith only [hh,hu,ha]
  · exact dualTest_ok hd ht hu.le
  refine cornerTest_ok ht (join_fits hd (fits_key X A) (fits_key X B)) ?_
  rw [sum_union hd]
  exact hu.le.trans (le_add_of_nonneg_left (sum_nonneg fun _ _ => (fraction_range ..).1))

lemma regular_sign (ht : signTest g 29 r [] L) (hk : profileKey cell X T = L)
    (hs : face < size X T+r*h) : 0 ≤ g.amount X T := by
  have he : profileKey cell X ∅ = [] := by simp [profileKey,key]
  have hd : Disjoint (∅ : Parts) T := disjoint_empty_left _
  rw [← he,← hk] at ht
  have hf : face = cell.val*29 := by rw [face,mul_comm]
  have hy : cell.val*(29:ℕ) < size X T+r*h := by simpa only [Nat.cast_ofNat,←hf] using hs
  simpa only [empty_union] using signTest_ok hd ht hy

lemma Panel.card_bound {e : Panel} (he : e.mat X T ≠ 0) (hs : sorted e.tags) :
    T.card ≤ e.tags.length + e.dust.limit := by
  obtain ⟨h₁,h₂⟩ := Panel.nonzero he
  have hk := (fits_iff_key _ _ _ hs).mp h₁
  have hc : (low X h T).card ≤ e.dust.limit := le_of_not_gt fun hl => h₂ (e.dust.large X hl)
  have heq : T.card = (tall X h T).card + (low X h T).card := by
    rw [← card_union_of_disjoint (split_disjoint X h T),split_eq]
  rw [heq,←hk,key_length]
  omega

lemma Panel.size_bound {e : Panel} (he : e.mat X T ≠ 0) :
    size X (low X h T) ≤ e.dust.limit * h :=
  Tint.size_bound (fun _ hp => (low_iff.mp hp).2) (Panel.nonzero he).2

lemma Panel.key {e : Panel} (he : e.mat X T ≠ 0) (hs : sorted e.tags) :
    profileKey cell X (tall X h T) = e.tags :=
  (fits_iff_key _ _ _ hs).mp (Panel.nonzero he).1
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Guide
variable {d : Guide} {L : List ℕ} {A B : Parts} {X r : ℕ} {w e : Tint} {g : Mark}

def admits (d : Guide) (g : Mark) (L : List ℕ) (r : ℕ) :=
  if d = .thin then signTest g 29 (r-1) [] L
  else if d = .single 6 then signTest g 23 r [6] (L.erase 6)
  else signTest g 29 r [] L

structure Suitable (d : Guide) (r : ℕ) (w e : Tint) : Prop where
  many : w.limit + e.limit ≤ r
  marked : d = .thin → (∃ l, w = .mark true l 0) ∧ e.limit ≤ r-1
  six : d = .single 6 → w = .clear 0

lemma high_east (hd : d.uses L) (hh : ∀ i ∈ L, 3 ≤ i) :
    (∀ i ∈ d.west, 3 ≤ i) ∧ ∀ i ∈ d.east L, 3 ≤ i := by
  cases d with
  | basic | thin => exact ⟨by simp [west],hh⟩
  | single i | linked i =>
    exact ⟨by simpa [west] using hh i hd,fun j hj => hh j (List.mem_of_mem_erase hj)⟩

lemma sorted_west (d : Guide) : sorted d.west := by cases d <;> simp [sorted,west]
lemma sorted_east (d : Guide) (hs : sorted L) : sorted (d.east L) := by
  cases d with
  | basic | thin => exact hs
  | single i | linked i => exact hs.sublist List.erase_sublist

lemma total_tags (hd : d.uses L) : d.west.length + (d.east L).length = L.length := by
  cases d with
  | basic | thin => simp [west,east]
  | single i | linked i =>
    have he := (List.perm_cons_erase (show i ∈ L from hd)).length_eq
    simpa only [west,east,List.length_cons,List.length_nil,zero_add,add_comm] using he.symm

lemma thin_small {l : ℕ} (ha : (Panel.mk [] (.mark true l 0)).mat X A ≠ 0) :
    size X A ≤ fine := by
  have hv := Panel.nonzero ha
  have hh := Tint.mark_small l X _ hv.2
  have he : tall X h A = ∅ := fits_nil.mp hv.1
  rw [←split_size X h A,he,size,sum_empty,zero_add]
  exact hh

lemma six_small (ha : (Panel.mk [6] (.clear 0)).mat X A ≠ 0) :
    size X A ≤ 7*cell.val := by
  have hs := Panel.size_bound ha
  change size X (low X h A) ≤ ((0:ℕ):ℝ) * h at hs
  obtain ⟨p,hp,hk,ht⟩ := pick_label (Panel.nonzero ha).1
  have he : tall X h A = {p} := by rw [←insert_erase hp,fits_nil.mp ht];rfl
  have hh := (fraction_range cell X p).2
  rw [fraction,hk] at hh
  have hu : score X p / cell.val ≤ 7 := by norm_num at hh; linarith
  rw [div_le_iff₀ cell.pos] at hu
  rw [←split_size X h A,he,size,sum_singleton]
  rw [Nat.cast_zero,zero_mul] at hs
  exact (add_le_of_nonpos_right hs).trans hu

lemma six_miss (hx : size X A ≤ 7*cell.val)
    (hp : ¬pays .block (size X A) (size X B)) : cell.val*23 < size X B := by
  by_contra! h'
  apply hp
  change size X A ≤ pivot ∧ size X B ≤ edge
  have hc := cell.pos
  unfold pivot edge line
  constructor <;> linarith

lemma missed {x y : ℝ} (h₁ : d ≠ .thin) (h₂ : d ≠ .single 6)
    (hp : ¬pays d.mode x y) : face < x+y := by
  cases d with
  | basic => exact lt_of_not_ge hp
  | thin => contradiction
  | linked i => exact lt_of_not_ge (fun hh => hp (Or.inl hh))
  | single i =>
    have hn : i ≠ 6 := fun eq => h₂ (by rw [eq])
    rw [mode,ite_eq_right hn] at hp
    exact lt_of_not_ge (fun hh => hp (Or.inl hh))

lemma add_height (A B : Parts) (hd : Disjoint A B)
    (ha : (Panel.mk d.west w).mat X A ≠ 0) (hb : (Panel.mk (d.east L) e).mat X B ≠ 0)
    (hd₁ : d ≠ .thin) (hd₂ : d ≠ .single 6)
    (hu : w.limit + e.limit ≤ r) (hp : ¬pays d.mode (size X A) (size X B)) :
    face < size X (tall X h (A ∪ B)) + r*h := by
  have h₁ := Panel.size_bound ha
  have h₂ := Panel.size_bound hb
  have h₃ := mul_le_mul_of_nonneg_right
    (show (w.limit:ℝ) + e.limit ≤ r by exact_mod_cast hu) hpos.le
  simp only at h₁ h₂
  rw [Patch.split_high,size_join (Patch.link X hd)]
  linarith only [missed hd₁ hd₂ hp,h₁,h₂,h₃,split_size X h A,split_size X h B]
end Guide
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Guide
variable {d : Guide} {L : List ℕ} {A B : Parts} {X r m : ℕ} {w e : Tint} {g : Mark}

lemma funded (hd : d.uses L) (hs : sorted L) (ht : d.Suitable r w e) (hq : d.admits g L r)
    (hab : Disjoint A B)
    (ha : (Panel.mk d.west w).mat X A ≠ 0) (hb : (Panel.mk (d.east L) e).mat X B ≠ 0)
    (hp : ¬pays d.mode (size X A) (size X B)) :
    0 ≤ g.amount X (tall X h (A ∪ B)) := by
  have hk : profileKey cell X (tall X h (A ∪ B)) = L := by
    rw [Patch.split_high]
    exact tagged hd hs (Patch.link X hab) (Panel.nonzero ha).1 (Panel.nonzero hb).1
  unfold admits at hq
  split at hq
  next eq =>
    subst d
    obtain ⟨⟨l,rfl⟩,he⟩ := ht.marked rfl
    have hx := thin_small ha
    have hy : face < size X B := lt_of_not_ge (fun h => hp ⟨hx,h⟩)
    have hu := Panel.size_bound hb
    have hl := mul_le_mul_of_nonneg_right (show (e.limit:ℝ) ≤ ↑(r-1) by exact_mod_cast he) hpos.le
    have hn : tall X h A = ∅ := fits_nil.mp (Panel.nonzero ha).1
    refine regular_sign hq hk ?_
    rw [Patch.split_high,hn,empty_union]
    simp only at hu
    linarith only [hy,hu,hl,split_size X h B]
  split at hq
  next eq =>
    subst d
    have hw := ht.six rfl
    subst w
    have hx := six_small ha
    have hy := six_miss hx hp
    have hu := Panel.size_bound hb
    have he : e.limit ≤ r := by simpa [Tint.limit] using ht.many
    have hz := mul_le_mul_of_nonneg_right (show (e.limit:ℝ) ≤ r by exact_mod_cast he) hpos.le
    have hk₁ := Panel.key ha (sorted_west (.single 6))
    have hk₂ := Panel.key hb (sorted_east (.single 6) hs)
    rw [Patch.split_high]
    apply signTest_ok (d := 23) (r := r) (Patch.link X hab)
    · rw [hk₁,hk₂]
      exact hq
    simp only at hu
    rw [Nat.cast_ofNat]
    linarith only [hy,hu,hz,split_size X h B]
  exact regular_sign hq hk (add_height A B hab ha hb (by assumption) (by assumption) ht.many hp)

lemma valid (hd : d.uses L) (hs : sorted L) (hh : ∀ i ∈ L, 3 ≤ i) (hm : Even m)
    (hl : L.length+r ≤ 10) (hc : reduction 3 m L.length ≤ 1/2)
    (ht : d.Suitable r w e) (hq : d.admits g L r) :
    (d.wrap L w e).Valid g m L := by
  refine ⟨high_east hd hh,hm,hc,?_⟩
  intro X A B hab hne
  change (Panel.mk d.west w).mat X A * (Panel.mk (d.east L) e).mat X B ≠ 0 at hne
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hne
  refine ⟨?_,?_,funded hd hs ht hq hab ha hb⟩
  · have hn := total_tags hd
    have h₁ := Panel.card_bound ha (sorted_west d)
    have h₂ := Panel.card_bound hb (sorted_east d hs)
    simp only at h₁ h₂
    have h₃ := ht.many
    rw [card_union_of_disjoint hab]
    omega
  rw [Patch.split_high]
  exact tagged hd hs (Patch.link X hab) (Panel.nonzero ha).1 (Panel.nonzero hb).1
end Guide
end Desk
end Scope
end Rosser

end Lift
end Profile

end Conjectures.QuadraticPrimes.MarkedCofactor

end
