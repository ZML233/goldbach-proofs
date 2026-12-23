import Conjectures.SierksmaTverberg.SignedWeightTransportEngine
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Caratheodory

/-!
# Mixed reductions for labeled Tverberg partitions

For a normalized collection of rows, weight each injective row coloring by
its orientation at the coordinate frame. The strict oscillation inequality
excludes positive kernel vectors and keeps all rainbow determinants nonzero
along the straight homotopy. At the center the active cones are the row
permutations. Signed transport then bounds the multiplicity over any target.

Work in homogeneous coordinates and count ordered colorings. Remove a
coincident group or a collinear pair of groups by a quotient. On a line use
the median to split the rows, passing to weak inequalities by compactness.
If the origin enters the convex hull, a small support alone gives the bound.

Conversely, take a generic minimizing configuration in the remaining
dimension. Lift it to positive heights distinguishing all color masses
simultaneously. Each added group of coincident labels must use every color
except the unique maximum, leaving at most one permutation per group.
The last step returns to the prescribed labeling and unordered count.
-/

open Finset
open scoped Classical
noncomputable section
namespace MixTV

open SignedTV


open Matrix
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ}

abbrev Data (I : Type) (k : ℕ) := I → Col k → I → ℝ
abbrev Choice (I : Type) (k : ℕ) := I → Col k

def selection (V : Data I k) (f : Choice I k) : (I → ℝ) →ₗ[ℝ] (I → ℝ) :=
  Tver.lin fun i => V i (f i)

def orient (V : Data I k) (f : Choice I k) : ℝ := cofs (pick V 0 f) none

def covers (V : Data I k) (f : Choice I k) (z : I → ℝ) :=
  ∃ w, 0 ≤ w ∧ selection V f w = z

def deep (V : Data I k) (f : Choice I k) (z : I → ℝ) :=
  ∃ w, (∀ i, 0 < w i) ∧ selection V f w = z

lemma orient_free (V : Data I k) (f : Choice I k) (x : I → ℝ) :
    cofs (pick V x f) none = orient V f := by
  rw [orient,cofs,cofs,cramer_apply,cramer_apply]
  congr 1
  ext a b
  cases b with
  | none => simp
  | some b => rw [updateCol_ne (by simp),updateCol_ne (by simp)]; cases a <;> rfl

lemma lin_pick (V : Data I k) (f : Choice I k) (x : I → ℝ) (t : Coeff I) :
    Tver.lin (pick V x f) t = t none • x + selection V f (fun i => t (some i)) := by
  rw [selection,Tver.lin_apply,Tver.lin_apply,Fintype.sum_option]
  rfl

lemma orient_nz {V : Data I k} {f : Choice I k}
    (hi : Function.Injective (selection V f)) : orient V f ≠ 0 := by
  apply cofs_ne
  intro u hu hn
  rw [lin_pick,hn,zero_smul,zero_add] at hu
  have he := hi (hu.trans (map_zero (selection V f)).symm)
  funext i
  cases i with
  | none => exact hn
  | some i => exact congrFun he i

lemma convert_weights {V : Data I k} {f : Choice I k} {z : I → ℝ}
    {t : Coeff I} (ht : solves (pick V (-z) f) t) (hi : Function.Injective (selection V f)) :
    0 < t none ∧ selection V f (fun i => t (some i)) = t none • z := by
  obtain ⟨hn,hs,h⟩ := (solves_iff _ _).mp ht
  rw [lin_pick,smul_neg,neg_add_eq_zero] at h
  have he : selection V f (fun i => t (some i)) = t none • z := by first | exact h | exact h.symm
  refine ⟨(ht.1 none).lt_of_ne ?_,he⟩
  intro e
  rw [← e,zero_smul] at he
  have hw := hi (he.trans (map_zero _).symm)
  rw [Fintype.sum_option,← e] at hs
  simp only [show ∀ i, t (some i) = 0 from fun i => congrFun hw i,sum_const_zero,zero_add] at hs
  exact zero_ne_one hs

lemma feasible_covers {V : Data I k} {f : Choice I k} {z : I → ℝ}
    (hi : Function.Injective (selection V f)) (hf : feasible (pick V (-z) f)) :
    covers V f z := by
  obtain ⟨t,ht⟩ := hf
  obtain ⟨hp,he⟩ := convert_weights ht hi
  refine ⟨(t none)⁻¹ • fun i => t (some i),
    fun i => mul_nonneg (inv_nonneg.mpr hp.le) (ht.1 (some i)),?_⟩
  rw [map_smul,he,inv_smul_smul₀ hp.ne']

lemma deep_feasible {V : Data I k} {f : Choice I k} {z : I → ℝ}
    (hd : deep V f z) : feasible (pick V (-z) f) := by
  obtain ⟨w,hw,he⟩ := hd
  let t : Coeff I := Option.elim' 1 w
  have hp (i) : 0 < t i := by cases i with
    | none => exact one_pos
    | some i => exact hw i
  have hs : 0 < ∑ i, t i := sum_pos (fun i _ => hp i) univ_nonempty
  have h₀ : Tver.lin (pick V (-z) f) t = 0 := by
    rw [lin_pick]
    change (1:ℝ) • (-z) + selection V f w = 0
    rw [one_smul,he,neg_add_cancel]
  refine ⟨(∑ i, t i)⁻¹ • t,(solves_iff _ _).mpr
    ⟨fun i => mul_nonneg (inv_nonneg.mpr hs.le) (hp i).le,?_,by simp [h₀]⟩⟩
  simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,inv_mul_cancel₀ hs.ne']

lemma deep_calibrated {V : Data I k} {f : Choice I k} {z : I → ℝ}
    (hi : Function.Injective (selection V f)) (hd : deep V f z) :
    calibrated (pick V (-z) f) := by
  obtain ⟨w,hw,he⟩ := hd
  apply calibrate
  intro t ht i
  obtain ⟨hp,h⟩ := convert_weights ht hi
  have hh := hi (h.trans (show selection V f (t none • w) = t none • z by rw [map_smul,he]).symm)
  cases i with
  | none => exact hp
  | some i =>
    change 0 < (fun j => t (some j)) i
    rw [hh]
    exact mul_pos hp (hw i)

end MixTV
end

open Finset
open scoped Classical
noncomputable section
namespace MixTV

open SignedTV


abbrev Cell (J : Type) (k : ℕ) := J × Fin k
abbrev Frame (J : Type) (k : ℕ) := J → Fin k → J → ℝ
abbrev Paints (J : Type) (k : ℕ) := Cell J k → Col k

variable {J : Type} [Fintype J] [DecidableEq J] {k : ℕ}


structure Boxed (v : Frame J k) where
  w : J → ℝ
  low : J → J → ℝ
  high : J → J → ℝ
  pos : ∀ j, 0 < w j
  norm : ∀ j u, v j u j = 1
  lo : ∀ j l, low j l ≤ 0
  hi : ∀ j l, 0 ≤ high j l
  bounded : ∀ j u l, v j u l ∈ Set.Icc (low j l) (high j l)
  bound : ∀ l, ∑ j ∈ univ.erase l, (high j l - low j l) * w j < w l

def rainbow (f : Paints J k) := ∀ j, Function.Injective (fun u => f (j,u))

def columns (v : Frame J k) : Data (Cell J k) k :=
  fun i c p => v i.1 i.2 p.1 * vec c p.2

def value (v : Frame J k) (f : Paints J k) (x : Cell J k → ℝ) (l j : J) (c : Col k) : ℝ :=
  ∑ u : Fin k, if f (j,u) = c then x (j,u) * v j u l else 0

def output (v : Frame J k) (f : Paints J k) (x : Cell J k → ℝ) (l : J) (c : Col k) : ℝ :=
  ∑ j, value v f x l j c

lemma selected (v : Frame J k) (f : Paints J k) (x : Cell J k → ℝ) (l : J) (b : Fin k) :
    selection (columns v) f x (l,b) =
    output v f x l b.castSucc - output v f x l (Fin.last k) := by
  simp only [selection,Tver.lin_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,columns,
    Fintype.sum_prod_type,vec_indicator,mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib,
    output,value]

lemma output_eq {v : Frame J k} {f : Paints J k} {x : Cell J k → ℝ}
    (h : selection (columns v) f x = 0) (l : J) (a b : Col k) :
    output v f x l a = output v f x l b := by
  have aux (c : Col k) : output v f x l c = output v f x l (Fin.last k) := by
    induction c using Fin.lastCases with
    | last => rfl
    | cast u => apply sub_eq_zero.mp; rw [← selected,h]; rfl
  exact (aux a).trans (aux b).symm

def amp (f : Paints J k) (x : Cell J k → ℝ) (j : J) (c : Col k) :=
  ∑ u : Fin k, if f (j,u) = c then x (j,u) else 0

lemma amp_at {f : Paints J k} (hf : rainbow f) (x : Cell J k → ℝ) (j : J) (u : Fin k) :
    amp f x j (f (j,u)) = x (j,u) := by
  simp [amp,(hf j).eq_iff]

lemma value_at {f : Paints J k} (hf : rainbow f) (v : Frame J k) (x : Cell J k → ℝ)
    (l j : J) (u : Fin k) : value v f x l j (f (j,u)) = x (j,u) * v j u l := by
  simp [value,(hf j).eq_iff]

lemma missing_color (f : Paints J k) (j : J) : ∃ c, ∀ u, f (j,u) ≠ c := by
  by_contra! h
  have hs : Function.Surjective (fun u => f (j,u)) := h
  have := Fintype.card_le_of_surjective _ hs
  simp [Col] at this

lemma amp_missing {f : Paints J k} {j : J} {c : Col k} (h : ∀ u, f (j,u) ≠ c)
    (x : Cell J k → ℝ) : amp f x j c = 0 := by simp [amp,h]

namespace Boxed

variable {v : Frame J k} (B : Boxed v)

include B in
lemma diagonal (f : Paints J k) (x : Cell J k → ℝ) (j : J) (c : Col k) :
    value v f x j j c = amp f x j c := by simp [value,amp,B.norm]

lemma represent {f : Paints J k} (hf : rainbow f) (x : Cell J k → ℝ) (l j : J) (c : Col k) :
    ∃ r ∈ Set.Icc (B.low j l) (B.high j l), value v f x l j c = r * amp f x j c := by
  by_cases h : ∃ u, f (j,u) = c
  · obtain ⟨u,rfl⟩ := h
    exact ⟨v j u l,B.bounded j u l,by rw [value_at hf,amp_at hf,mul_comm]⟩
  push Not at h
  exact ⟨0,⟨B.lo j l,B.hi j l⟩,by simp [value,h]⟩

end Boxed

end MixTV
end

open Finset
open scoped Classical
noncomputable section
namespace MixTV

open SignedTV


variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ}

lemma same_sign {x y : ℝ} (h : 0 < x*y) : sgn x = sgn y := by
  rcases mul_pos_iff.mp h with h|h
  · simp [sgn,h.1,h.2]
  simp [sgn,h.1,h.2,not_lt.mpr h.1.le,not_lt.mpr h.2.le]

lemma sgn_square {x : ℝ} (h : x ≠ 0) : sgn x * sgn x = 1 := by
  rcases h.lt_or_gt with h|h
  · simp [sgn,h,not_lt.mpr h.le]
  simp [sgn,h]

lemma hit_orient {V : Data I k} {f : Choice I k} {z u : I → ℝ}
    (hi : Function.Injective (selection V f))
    (hr : regular (pick V (-z) f) u)
    (hf : feasible (pick V (-z) f))
    {i : Option I} (hh : hit (pick V (-z) f) u i) :
    sgn (cofs (pick V (-z) f) i) = sgn (orient V f) := by
  let v := pick V (-z) f
  obtain ⟨t,ht⟩ := hf
  obtain ⟨hp,_⟩ := convert_weights ht hi
  let a := cofs v none / t none
  have he : cofs v = a • t := by
    have h : (cofs v - a • t) none = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ hp.ne').symm
    have hl : Tver.lin v (cofs v - a • t) = 0 := by
      have ht' : Tver.lin v t = 0 := ((solves_iff _ _).mp ht).2.2
      simp [(cof_id v).2,ht']
    rw [lin_pick,h,zero_smul,zero_add] at hl
    have e := hi (hl.trans (map_zero _).symm)
    apply sub_eq_zero.mp
    funext j
    cases j with
    | none => exact h
    | some j => exact congrFun e j
  have hh' : cofs v i ≠ 0 := cofs_hit hr hh
  rw [he,Pi.smul_apply,smul_eq_mul] at hh'
  obtain ⟨ha,ht'⟩ := mul_ne_zero_iff.mp hh'
  apply same_sign
  rw [← orient_free V f (-z)]
  change 0 < cofs v i * cofs v none
  rw [he,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_mul_mul_comm,← sq]
  exact mul_pos (sq_pos_of_ne_zero ha) (mul_pos ((ht.1 i).lt_of_ne ht'.symm) hp)

lemma weighted_flux {V : Data I k} {f : Choice I k} {z u : I → ℝ}
    (hi : Function.Injective (selection V f)) (hr : regular (pick V (-z) f) u) :
    (if deep V f z then (1:ℝ) else 0) ≤ flux (pick V (-z) f) u * sgn (orient V f) ∧
    flux (pick V (-z) f) u * sgn (orient V f) ≤ if covers V f z then 1 else 0 := by
  let v := pick V (-z) f
  have h₀ : orient V f ≠ 0 := orient_nz hi
  have h (hf : feasible v) :
      flux v u * sgn (orient V f) = ((univ.filter (hit v u)).card : ℝ) := by
    rw [flux,Finset.sum_mul]
    calc
      _ = ∑ _i ∈ univ.filter (hit v u), (1:ℝ) := by
        apply sum_congr rfl
        intro i hi'
        rw [hit_orient hi hr hf (mem_filter.mp hi').2,sgn_square h₀]
      _ = _ := by simp
  constructor
  · split_ifs with hd
    · have hf := deep_feasible hd
      rw [h hf]
      obtain ⟨t,ht⟩ := hf
      obtain ⟨i,hh⟩ := facet_exists ht (deep_calibrated hi hd) u
      exact_mod_cast card_pos.mpr (show (univ.filter (hit v u)).Nonempty from
        ⟨i,mem_filter.mpr ⟨mem_univ _,hh⟩⟩)
    by_cases hf : feasible v
    · rw [h hf]; positivity
    have hz : flux v u = 0 := not_not.mp (mt (flux_bound hr).2 hf)
    change 0 ≤ flux v u * _
    rw [hz,zero_mul]
  · split_ifs with hc
    · have hs : |sgn (orient V f)| ≤ 1 := by unfold sgn; split_ifs <;> norm_num
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_one₀ (flux_bound hr).1 (abs_nonneg _) hs
    have hz := not_not.mp (mt (flux_bound hr).2 (mt (feasible_covers hi) hc))
    rw [hz,zero_mul]

def degree (V : Data I k) (A : Choice I k → Prop) (f : Choice I k) :=
  if A f then sgn (orient V f) else 0

lemma cone_count (V : Data I k) (A : Choice I k → Prop)
    (hi : ∀ f, A f → Function.Injective (selection V f))
    (hw : zeros (degree V A)) (x y : I → ℝ) :
    (univ.filter (fun f => A f ∧ deep V f x)).card ≤
    (univ.filter (fun f => A f ∧ covers V f y)).card := by
  obtain ⟨z,hz⟩ := common_ray
    (fun w : Bool × Choice I k => pick V (if w.1 then -x else -y) w.2)
  let W := degree V A
  have h : ((univ.filter (fun f => A f ∧ deep V f x)).card : ℝ) ≤
      ((univ.filter (fun f => A f ∧ covers V f y)).card : ℝ) := by
    simp only [← sum_boole]
    calc
      _ ≤ ∑ f, flux (pick V (-x) f) z * W f := by
        apply sum_le_sum
        intro f _
        by_cases ha : A f
        · simpa [W,degree,ha] using (weighted_flux (hi f ha) (z := x) (hz (true,f))).1
        simp [W,degree,ha]
      _ = ∑ f, flux (pick V (-y) f) z * W f := transported _ _ _ _ hw
      _ ≤ _ := by
        apply sum_le_sum
        intro f _
        by_cases ha : A f
        · simpa [W,degree,ha] using (weighted_flux (hi f ha) (z := y) (hz (false,f))).2
        simp [W,degree,ha]
  exact_mod_cast h

end MixTV
end

open Finset
open scoped Classical
noncomputable section
namespace MixTV

open SignedTV


variable {J : Type} [Fintype J] [DecidableEq J] {k : ℕ}


lemma two_positive {x y r s h C : ℝ} (hx : x ≤ C) (hy : -y ≤ C) (hd : x-y ≤ C)
    (hr : r ∈ Set.Icc 0 h) (hs : s ∈ Set.Icc 0 h) (hc : 0 ≤ C) :
    r*x - s*y ≤ h*C := by
  rcases le_total s r with h'|h'
  · linarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr h'),
      mul_le_mul_of_nonneg_left hd hs.1,mul_le_mul_of_nonneg_right hr.2 hc]
  linarith [mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr h'),
    mul_le_mul_of_nonneg_left hd hr.1,mul_le_mul_of_nonneg_right hs.2 hc]

lemma oscillation {x y r s l h C : ℝ}
    (hx : x ≤ C) (hy : -y ≤ C) (hx' : -x ≤ C) (hy' : y ≤ C)
    (hd : x-y ≤ C) (hd' : y-x ≤ C) (hl : l ≤ 0) (hh : 0 ≤ h)
    (hr : r ∈ Set.Icc l h) (hs : s ∈ Set.Icc l h) (hc : 0 ≤ C) :
    r*x - s*y ≤ (h-l)*C := by
  have hp := two_positive hx hy hd
    (show max r 0 ∈ Set.Icc 0 h from ⟨le_max_right _ _,max_le hr.2 hh⟩)
    (show max s 0 ∈ Set.Icc 0 h from ⟨le_max_right _ _,max_le hs.2 hh⟩) hc
  have hm := two_positive hy' hx' hd'
    (show max (-s) 0 ∈ Set.Icc 0 (-l) from ⟨le_max_right _ _,max_le (neg_le_neg hs.1)
      (neg_nonneg.mpr hl)⟩)
    (show max (-r) 0 ∈ Set.Icc 0 (-l) from ⟨le_max_right _ _,max_le (neg_le_neg hr.1)
      (neg_nonneg.mpr hl)⟩) hc
  have hr' : max r 0 - max (-r) 0 = r := by simp only [max_def]; split_ifs <;> linarith
  have hs' : max s 0 - max (-s) 0 = s := by simp only [max_def]; split_ifs <;> linarith
  linarith [congrArg (fun t => t*x) hr',congrArg (fun t => t*y) hs']

namespace Boxed

variable {v : Frame J k} (B : Boxed v) {f : Paints J k}

lemma offbound (hf : rainbow f) (x : Cell J k → ℝ) (l j : J) (a b : Col k) {m : ℝ}
    (hm : 0 < m) (h : ∀ c e, amp f x j c - amp f x j e ≤ B.w j * m) :
    value v f x l j a - value v f x l j b ≤ (B.high j l - B.low j l) * B.w j * m := by
  obtain ⟨c,hc⟩ := missing_color f j
  have h₀ := amp_missing hc x
  obtain ⟨r,hr,he⟩ := B.represent hf x l j a
  obtain ⟨s,hs,hs'⟩ := B.represent hf x l j b
  rw [he,hs',mul_assoc]
  exact oscillation (by simpa only [h₀,sub_zero] using h a c)
    (by simpa only [h₀,zero_sub] using h c b) (by simpa only [h₀,zero_sub] using h c a)
    (by simpa only [h₀,sub_zero] using h b c) (h a b) (h b a)
    (B.lo _ _) (B.hi _ _) hr hs (mul_pos (B.pos _) hm).le

include B in
lemma injective (hf : rainbow f) : Function.Injective (selection (columns v) f) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra hn
  obtain ⟨⟨j,u⟩,hj⟩ := Function.ne_iff.mp hn
  let R (p : J × Col k × Col k) := (amp f x p.1 p.2.1 - amp f x p.1 p.2.2) / B.w p.1
  obtain ⟨c,hc⟩ := missing_color f j
  have hp : ∃ p, 0 < R p := by
    change x (j,u) ≠ 0 at hj
    rcases hj.lt_or_gt with hj|hj
    · refine ⟨(j,c,f (j,u)),div_pos ?_ (B.pos _)⟩
      simpa only [amp_missing hc,amp_at hf,zero_sub,neg_pos] using hj
    refine ⟨(j,f (j,u),c),div_pos ?_ (B.pos _)⟩
    simpa only [amp_missing hc,amp_at hf,sub_zero] using hj
  obtain ⟨p,hp⟩ := hp
  obtain ⟨⟨l,a,b⟩,_,hle⟩ := exists_max_image univ R ⟨p,mem_univ _⟩
  let m := R (l,a,b)
  have hm : 0 < m := hp.trans_le (hle p (mem_univ _))
  have he (i : J) (c e : Col k) : amp f x i c - amp f x i e ≤ B.w i*m :=
    (div_le_iff₀ (B.pos i)).mp (hle (i,c,e) (mem_univ _)) |>.trans_eq (mul_comm _ _)
  have ht : ∑ i ∈ univ.erase l, (value v f x l i b - value v f x l i a) < B.w l*m := by
    refine lt_of_le_of_lt (sum_le_sum (fun i _ => B.offbound hf x l i b a hm (he i))) ?_
    rw [← Finset.sum_mul]
    exact mul_lt_mul_of_pos_right (B.bound l) hm
  have eq := output_eq hx l a b
  unfold output at eq
  rw [← add_sum_erase _ _ (mem_univ l),← add_sum_erase univ
    (fun j => value v f x l j b) (mem_univ l),B.diagonal,B.diagonal] at eq
  have hid : B.w l*m = amp f x l a - amp f x l b := mul_div_cancel₀ _ (B.pos _).ne'
  rw [sum_sub_distrib,hid] at ht
  linarith

end Boxed

end MixTV
end

open Finset
open scoped Classical
noncomputable section
namespace MixTV

open SignedTV


open Matrix

variable {J : Type} [Fintype J] [DecidableEq J] {k : ℕ}


def plain : Frame J k := fun j _ l => if j = l then 1 else 0

def minorMat (v : Frame J k) (f : Paints J k) : Sq (Cell J k) :=
  (aug (pick (columns v) 0 f)).updateCol none (unitCol (Cell J k))

lemma orient_formula (v : Frame J k) (f : Paints J k) :
    orient (columns v) f = (minorMat v f).det := by rw [orient,cofs,cramer_apply]; rfl

lemma orient_repeated (f : Paints J k) (hf : ¬rainbow f) :
    orient (columns plain) f = 0 := by
  unfold rainbow Function.Injective at hf
  push Not at hf
  obtain ⟨j,u,w,he,hn⟩ := hf
  rw [orient_formula]
  apply Matrix.det_zero_of_column_eq
    (show (some (j,u) : Option (Cell J k)) ≠ some (j,w) by simp [hn])
  intro i
  cases i <;> simp [minorMat,aug,pick,columns,plain,he]

def column (v : Frame J k) (i : Cell J k) (c : Col k) : Coeff (Cell J k) :=
  Option.elim' 1 (columns v i c)

lemma replace (v : Frame J k) (f : Paints J k) (i : Cell J k) (c : Col k) :
    minorMat v (Function.update f i c) =
      (minorMat v f).updateCol (some i) (column v i c) := by
  ext a b
  cases b with
  | none => simp [minorMat]
  | some j =>
    by_cases e : j = i
    · subst j; cases a <;> simp [minorMat,aug,pick,column]
    cases a <;> simp [minorMat,aug,pick,e]

lemma orient_fiber (v : Frame J k) (f : Paints J k) (i : Cell J k) :
    ∑ c, orient (columns v) (Function.update f i c) = 0 := by
  let A := minorMat v f
  let F : Coeff (Cell J k) →ₗ[ℝ] ℝ :=
    { toFun := fun col => (A.updateCol (some i) col).det
      map_add' := fun x y => det_updateCol_add _ _ _ _
      map_smul' := fun r x => det_updateCol_smul _ _ _ _ }
  have hs : ∑ c, column v i c = ((k+1:ℕ):ℝ) • (fun a => A a none) := by
    funext a
    cases a with
    | none => simp [column,A,minorMat,unitCol,sum_apply,Col]
    | some a =>
      simp only [sum_apply,column,Option.elim',columns,← Finset.mul_sum,vec_sum,mul_zero]
      simp [A,minorMat,unitCol,columns,← Finset.mul_sum,vec_sum]
  simp only [orient_formula,replace]
  change ∑ c, F (column v i c) = 0
  rw [← map_sum,hs,map_smul]
  have he : F (fun a => A a none) = 0 := det_updateCol_eq_zero (by simp)
  rw [he,smul_zero]

lemma rainbow_bound (f : Paints J k) (i : Cell J k) :
    (univ.filter (fun c => rainbow (Function.update f i c))).card ≤ 2 := by
  let S := univ.filter (fun c => rainbow (Function.update f i c))
  by_cases h : S.Nonempty
  · obtain ⟨c,hc⟩ := h
    obtain ⟨j,u⟩ := i
    let g := fun b => Function.update f (j,u) c (j,b)
    let B := (univ.erase u).image g
    have hb : B.card = k-1 := by
      rw [show B = _ from rfl,card_image_of_injective _ ((mem_filter.mp hc).2 j)]
      simp [card_erase_of_mem]
    have hd : Disjoint S B := by
      apply disjoint_left.mpr
      intro l hl hy
      obtain ⟨b,hb',rfl⟩ := mem_image.mp hy
      have hn := (mem_erase.mp hb').1
      have he := (mem_filter.mp hl).2 j (a₁ := b) (a₂ := u) (by simp [g,hn])
      exact hn he
    have he := card_le_univ (S ∪ B)
    rw [card_union_of_disjoint hd,hb,Fintype.card_fin] at he
    change S.card ≤ 2
    omega
  exact le_trans (not_nonempty_iff_eq_empty.mp h ▸ le_rfl : S.card ≤ 0) (by decide)

lemma sign_sum {A : Type} (B : Finset A) (u : A → ℝ) (hb : B.card ≤ 2)
    (hs : ∑ c ∈ B, u c = 0) : ∑ c ∈ B, sgn (u c) = 0 := by
  by_cases h : B.card = 2
  · obtain ⟨a,b,hne,rfl⟩ := card_eq_two.mp h
    rw [sum_pair hne] at hs ⊢
    unfold sgn
    split_ifs <;> linarith
  by_cases h' : B.card = 1
  · obtain ⟨a,rfl⟩ := card_eq_one.mp h'
    simp only [sum_singleton] at hs ⊢
    simp [hs,sgn]
  rw [card_eq_zero.mp (show B.card = 0 by omega),sum_empty]

lemma plain_zero : zeros (degree (columns (plain : Frame J k)) rainbow) := by
  intro f i
  let u : Col k → ℝ := fun c => orient (columns plain) (Function.update f i c)
  have hs : ∑ c ∈ univ.filter (fun c => rainbow (Function.update f i c)), u c = 0 := by
    refine Eq.trans (sum_subset (filter_subset _ _) ?_) (orient_fiber plain f i)
    intro c hc hn
    exact orient_repeated _ (fun h => hn (mem_filter.mpr ⟨hc,h⟩))
  have hz := sign_sum _ u (rainbow_bound f i) hs
  rw [sum_filter] at hz
  exact hz

end MixTV
end

open Finset
open scoped Classical
noncomputable section
namespace MixTV

open SignedTV


variable {J : Type} [Fintype J] [DecidableEq J] {k : ℕ}


def path (v : Frame J k) (t : ℝ) : Frame J k := fun j u l =>
  if j = l then 1 else t * v j u l

lemma path_one {v : Frame J k} (B : Boxed v) : path v 1 = v := by
  funext j u l
  by_cases h : j = l
  · subst l; simp [path,B.norm]
  simp [path,h]

lemma path_zero (v : Frame J k) : path v 0 = plain := by
  funext j u l
  simp [path,plain]

def Boxed.along {v : Frame J k} (B : Boxed v) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Boxed (path v t) where
  w := B.w
  low := B.low
  high := B.high
  pos := B.pos
  norm := fun j u => by simp [path]
  lo := B.lo
  hi := B.hi
  bounded := by
    intro j u l
    unfold path
    by_cases h : j = l
    · subst l; rw [if_pos rfl,← B.norm j u]; exact B.bounded j u j
    rw [if_neg h]
    have he := B.bounded j u l
    exact ⟨(show B.low j l ≤ t * B.low j l by simpa using mul_le_mul_of_nonpos_right ht.2 (B.lo j l)).trans
      (mul_le_mul_of_nonneg_left he.1 ht.1),
      (mul_le_mul_of_nonneg_left he.2 ht.1).trans (mul_le_of_le_one_left (B.hi j l) ht.2)⟩
  bound := B.bound

lemma continuous_orient (v : Frame J k) (f : Paints J k) :
    Continuous (fun t => orient (columns (path v t)) f) := by
  simp_rw [orient_formula]
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  cases j with
  | none => simp [minorMat]; exact continuous_const
  | some j =>
    cases i with
    | none => simp [minorMat,aug]; exact continuous_const
    | some i =>
      simp [minorMat,aug,pick,columns,path]
      split_ifs <;> fun_prop

lemma same_sign_path {g : ℝ → ℝ} (h : Continuous g) (hn : ∀ t ∈ Set.Icc (0:ℝ) 1, g t ≠ 0) :
    sgn (g 1) = sgn (g 0) := by
  apply same_sign
  by_contra! hb
  rcases mul_nonpos_iff.mp hb with hp|hp
  · obtain ⟨t,ht,he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
      h.continuousOn (show (0:ℝ) ∈ Set.Icc (g 0) (g 1) from ⟨hp.2,hp.1⟩)
    exact hn t ht he
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1 by norm_num)
    h.continuousOn (show (0:ℝ) ∈ Set.Icc (g 1) (g 0) from ⟨hp.1,hp.2⟩)
  exact hn t ht he

lemma Boxed.zeros {v : Frame J k} (B : Boxed v) : SignedTV.zeros (degree (columns v) rainbow) := by
  have he : degree (columns v) rainbow = degree (columns plain) rainbow := by
    funext f
    unfold degree
    split_ifs with hf
    · have hs := same_sign_path (continuous_orient v f) (fun t ht =>
        orient_nz ((B.along ht).injective hf))
      rwa [path_one B,path_zero] at hs
    rfl
  rw [he]
  exact plain_zero

end MixTV
end

open Finset
open scoped Classical
noncomputable section
namespace MixTV

open SignedTV


variable {J : Type} [Fintype J] [DecidableEq J] {k : ℕ}


lemma side_bound {x l h r w m : ℝ}
    (hl : l ≤ 0) (hh : 0 ≤ h) (hr : r ∈ Set.Icc l h) (hw : 0 < w)
    (hm : 1/2 ≤ m) (hx : |x - w/2| ≤ w*m) :
    r * x - (l+h)*w/2 ≤ (h-l)*w*m := by
  have h₁ : 0 ≤ w/2+w*m := by nlinarith
  have h₂ : w/2-w*m ≤ 0 := by nlinarith
  obtain ⟨ha,hb⟩ := abs_le.mp hx
  rcases le_total 0 r with e|e
  · have ht := (mul_le_mul_of_nonneg_left (show x ≤ w/2+w*m by linarith) e).trans
      (mul_le_mul_of_nonneg_right hr.2 h₁)
    linarith [mul_nonneg_of_nonpos_of_nonpos hl h₂]
  have ht := (mul_le_mul_of_nonpos_left (show w/2-w*m ≤ x by linarith) e).trans
    (mul_le_mul_of_nonpos_right hr.1 h₂)
  linarith [mul_nonneg hh h₁]

lemma interval_bound {x l h r w m : ℝ}
    (hl : l ≤ 0) (hh : 0 ≤ h) (hr : r ∈ Set.Icc l h) (hw : 0 < w)
    (hm : 1/2 ≤ m) (hx : |x - w/2| ≤ w*m) :
    |r * x - (l+h)*w/2| ≤ (h-l)*w*m := by
  refine abs_le.mpr ⟨?_,side_bound hl hh hr hw hm hx⟩
  have := side_bound (neg_nonpos.mpr hh) (neg_nonneg.mpr hl)
    (show -r ∈ Set.Icc (-h) (-l) from ⟨neg_le_neg hr.2,neg_le_neg hr.1⟩) hw hm hx
  linarith

abbrev Perms (J : Type) (k : ℕ) := J → Equiv.Perm (Fin k)

def regularPaint (e : Perms J k) : Paints J k := fun i => (e i.1 i.2).castSucc

lemma regular_inj : Function.Injective (regularPaint (J := J) (k := k)) := by
  intro e g h
  funext j
  exact Equiv.ext fun u => Fin.castSucc_injective k (congrFun h (j,u))

lemma regular_rainbow (e : Perms J k) : rainbow (regularPaint e) :=
  fun j _ _ he => (e j).injective (Fin.castSucc_injective k he)

lemma regular_eq (v : Frame J k) (e : Perms J k) (x : Cell J k → ℝ) (l : J) (c : Fin k) :
    selection (columns v) (regularPaint e) x (l,c) =
      ∑ j, v j ((e j).symm c) l * x (j,(e j).symm c) := by
  rw [selected]
  unfold output
  have he (j : J) : value v (regularPaint e) x l j c.castSucc =
      v j ((e j).symm c) l * x (j,(e j).symm c) := by
    have h := value_at (regular_rainbow e) v x l j ((e j).symm c)
    rw [show regularPaint e (j,(e j).symm c) = c.castSucc by simp [regularPaint]] at h
    exact h.trans (mul_comm _ _)
  simp only [he]
  simp [value,regularPaint]

namespace Boxed
variable {v : Frame J k} (B : Boxed v)

def center (B : Boxed v) (i : Cell J k) : ℝ :=
  B.w i.1 / 2 + ∑ j ∈ univ.erase i.1, (B.low j i.1 + B.high j i.1) * B.w j / 2

lemma interior (e : Perms J k) : deep (columns v) (regularPaint e) B.center := by
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective
    (B.injective (regular_rainbow e)) B.center
  refine ⟨x,?_,hx⟩
  intro a
  let r (i : Cell J k) := |x i - B.w i.1/2| / B.w i.1
  obtain ⟨⟨l,u⟩,_,hmax⟩ := exists_max_image univ r ⟨a,mem_univ _⟩
  let m := r (l,u)
  have hle (j : J) (b : Fin k) : |x (j,b) - B.w j/2| ≤ B.w j*m :=
    ((div_le_iff₀ (B.pos j)).mp (hmax (j,b) (mem_univ _))).trans_eq (mul_comm _ _)
  have hm : m < 1/2 := by
    by_contra! hn
    let c := e l u
    let b (j : J) := (e j).symm c
    have he := congrFun hx (l,c)
    rw [regular_eq,← add_sum_erase _ _ (mem_univ l),Equiv.symm_apply_apply,B.norm,one_mul] at he
    let D (j : J) := v j (b j) l * x (j,b j) - (B.low j l+B.high j l)*B.w j/2
    have hsmall : |∑ j ∈ univ.erase l, D j| < B.w l*m := by
      apply lt_of_le_of_lt (abs_sum_le_sum_abs _ _)
      refine lt_of_le_of_lt (sum_le_sum (fun j _ =>
        interval_bound (B.lo j l) (B.hi j l) (B.bounded j (b j) l) (B.pos j) hn (hle j (b j)))) ?_
      rw [← Finset.sum_mul]
      exact mul_lt_mul_of_pos_right (B.bound l) (by linarith)
    have hD : ∑ j ∈ univ.erase l, D j = -(x (l,u) - B.w l/2) := by
      unfold D
      rw [sum_sub_distrib]
      change x (l,u) + ∑ j ∈ univ.erase l, v j (b j) l * x (j,b j) =
        B.w l / 2 + ∑ j ∈ univ.erase l, (B.low j l + B.high j l) * B.w j / 2 at he
      linarith
    have hid : B.w l*m = |x (l,u) - B.w l/2| := mul_div_cancel₀ _ (B.pos _).ne'
    rw [hD,abs_neg,hid] at hsmall
    exact lt_irrefl _ hsmall
  have ht := (div_lt_iff₀ (B.pos a.1)).mp ((hmax a (mem_univ _)).trans_lt hm)
  linarith [(abs_lt.mp ht).1]

include B in
lemma many (y : Cell J k → ℝ) :
    k.factorial ^ Fintype.card J ≤
      (univ.filter (fun f => rainbow f ∧ covers (columns v) f y)).card := by
  have h := cone_count (columns v) rainbow (fun _ hf => B.injective hf) B.zeros B.center y
  apply le_trans _ h
  have he : (univ.image (regularPaint (J := J) (k := k))).card =
      k.factorial ^ Fintype.card J := by
    rw [card_image_of_injective _ regular_inj,card_univ,Fintype.card_fun,Fintype.card_perm,
      Fintype.card_fin]
  rw [← he]
  apply card_le_card
  intro f hf
  obtain ⟨e,_,rfl⟩ := mem_image.mp hf
  exact mem_filter.mpr ⟨mem_univ _,regular_rainbow e,B.interior e⟩

end Boxed

end MixTV
end

open Finset
open scoped Classical
noncomputable section
namespace MixTV

open SignedTV

variable {I K E F : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
  [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] {k d : ℕ}


def total (v : I → E) (f : Choice I k) (x : I → ℝ) (c : Col k) : E :=
  ∑ i, if f i = c then x i • v i else 0

def balanced (v : I → E) (f : Choice I k) :=
  ∃ x, 0 ≤ x ∧ x ≠ 0 ∧ ∀ c e, total v f x c = total v f x e

def solutions (k : ℕ) (v : I → E) := univ.filter fun f : Choice I k => balanced v f

def mult (k : ℕ) (v : I → E) := (solutions k v).card

@[simp] lemma mem_solutions (v : I → E) (f : Choice I k) :
    f ∈ solutions k v ↔ balanced v f := by simp [solutions]

lemma map_total (L : E →ₗ[ℝ] F) (v : I → E) (f : Choice I k) (x : I → ℝ) (c : Col k) :
    L (total v f x c) = total (L ∘ v) f x c := by
  simp [total,map_sum,apply_ite L]

lemma balanced_map {v : I → E} {f : Choice I k} (L : E →ₗ[ℝ] F) (h : balanced v f) :
    balanced (L ∘ v) f := by
  obtain ⟨x,hx,hn,he⟩ := h
  exact ⟨x,hx,hn,fun a b => by rw [← map_total,← map_total,he a b]⟩

lemma mult_map (k : ℕ) (L : E →ₗ[ℝ] F) (v : I → E) : mult k v ≤ mult k (L ∘ v) := by
  apply card_le_card
  intro f hf
  exact (mem_solutions _ _).mpr (balanced_map L ((mem_solutions _ _).mp hf))

lemma total_reindex (v : I → E) (e : K ≃ I) (f : Choice I k) (x : I → ℝ) (c : Col k) :
    total (v ∘ e) (f ∘ e) (x ∘ e) c = total v f x c :=
  Equiv.sum_comp e (fun i => if f i = c then x i • v i else 0)

lemma reindex_le (k : ℕ) (v : I → E) (e : K ≃ I) : mult k v ≤ mult k (v ∘ e) := by
  apply card_le_card_of_injOn (fun f => f ∘ e)
  · intro f hf
    obtain ⟨x,hx,hn,he⟩ := (mem_solutions _ _).mp hf
    apply (mem_solutions _ _).mpr
    refine ⟨x ∘ e,fun i => hx _,?_,fun a b => by rw [total_reindex,total_reindex,he a b]⟩
    intro h
    exact hn (e.surjective.injective_comp_right h)
  exact fun _ _ _ _ h => e.surjective.injective_comp_right h

lemma mult_reindex (k : ℕ) (v : I → E) (e : K ≃ I) : mult k (v ∘ e) = mult k v := by
  refine le_antisymm ?_ (reindex_le k v e)
  simpa [Function.comp_assoc] using reindex_le k (v ∘ e) e.symm

lemma positive_coordinate {x : I → ℝ} (hx : 0 ≤ x) (hn : x ≠ 0) : ∃ i, 0 < x i := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  exact ⟨i,lt_of_le_of_ne (hx i) (Ne.symm hi)⟩

lemma mult_scale (k : ℕ) (v : I → E) (w : I → ℝ) (hw : ∀ i, 0 < w i) :
    mult k (fun i => w i • v i) = mult k v := by
  have aux (v : I → E) (w : I → ℝ) (hw : ∀ i, 0 < w i) :
      mult k (fun i => w i • v i) ≤ mult k v := by
    apply card_le_card
    intro f hf
    obtain ⟨x,hx,hn,he⟩ := (mem_solutions _ _).mp hf
    obtain ⟨i,hi⟩ := positive_coordinate hx hn
    exact (mem_solutions _ _).mpr ⟨fun j => x j*w j,fun j => mul_nonneg (hx j) (hw j).le,
      fun e => (mul_pos hi (hw i)).ne' (congrFun e i),fun a b => by
        simpa only [total,smul_smul] using he a b⟩
  refine le_antisymm (aux _ _ hw) ?_
  simpa [inv_smul_smul₀,(hw _).ne'] using aux (fun i => w i • v i) (fun i => (w i)⁻¹)
    (fun i => inv_pos.mpr (hw i))

lemma total_sum (v : I → E) (u : K → E) (f : Choice I k) (g : Choice K k)
    (x : I → ℝ) (y : K → ℝ) (c : Col k) :
    total (Sum.elim v u) (Sum.elim f g) (Sum.elim x y) c =
      total v f x c + total u g y c := by
  simp [total,Fintype.sum_sum_type]
  rfl

abbrev Hom (d : ℕ) := ℝ × Tver.Pt d
def liftPt (x : Tver.Pt d) : Hom d := (1,x)
def piece (f : Choice I k) (c : Col k) := univ.filter fun i => f i = c

@[simp] lemma mem_piece (f : Choice I k) (c : Col k) (i : I) :
    i ∈ piece f c ↔ f i = c := by simp [piece]

lemma lift_coordinates (P : I → Tver.Pt d) (f : Choice I k) (x : I → ℝ) (c : Col k) :
    total (liftPt ∘ P) f x c = (∑ i ∈ piece f c, x i, ∑ i ∈ piece f c, x i • P i) := by
  apply Prod.ext <;> simp [total,liftPt,piece,Prod.fst_sum,Prod.snd_sum,sum_filter,
    apply_ite Prod.fst,apply_ite Prod.snd]

end MixTV
end

open Finset
open scoped Classical
noncomputable section
namespace MixTV

open SignedTV

variable {I K E F : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
  [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] {k d : ℕ}


lemma balance_order {P : I → Tver.Pt d} {f : Choice I k} :
    balanced (liftPt ∘ P) f ↔ Tver.ordered P (piece f) := by
  constructor
  · rintro ⟨x,hx,hn,he⟩
    obtain ⟨i,hi⟩ := positive_coordinate hx hn
    let s := ∑ l ∈ piece f (f i), x l
    let y := ∑ l ∈ piece f (f i), x l • P l
    have hs : 0 < s := sum_pos' (fun j _ => hx j) ⟨i,by simp,hi⟩
    have hh (c : Col k) :
        (∑ j ∈ piece f c, x j) = s ∧ (∑ j ∈ piece f c, x j • P j) = y := by
      have := he c (f i)
      rwa [lift_coordinates,lift_coordinates,Prod.mk.injEq] at this
    refine ⟨?_,?_,fun i => ⟨f i,by simp⟩,s⁻¹ • y,?_⟩
    · intro c
      by_contra h
      have := (hh c).1
      rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at this
      exact hs.ne this
    · intro a b hab
      exact disjoint_left.mpr fun j hj hl => hab (((mem_piece _ _ _).mp hj).symm.trans
        ((mem_piece _ _ _).mp hl))
    intro c
    have hsum : ∑ j ∈ piece f c, s⁻¹ * x j = 1 := by rw [← Finset.mul_sum,(hh c).1,inv_mul_cancel₀ hs.ne']
    have h := (convex_convexHull ℝ (P '' (piece f c : Set I))).sum_mem
      (fun j _ => mul_nonneg (inv_nonneg.mpr hs.le) (hx j)) hsum
      (fun j hj => subset_convexHull ℝ _ (Set.mem_image_of_mem P hj))
    simpa only [← smul_smul,← Finset.smul_sum,(hh c).2] using h
  intro ho
  obtain ⟨y,hy⟩ := ho.2.2.2
  have hw (c) := (Tver.in_block _ _ _).mp (hy c)
  choose a ha using hw
  let x : I → ℝ := fun i => (a (f i)).val ⟨i,by simp⟩
  have he (c : Col k) (i : ↥(piece f c)) : x i.val = (a c).val i := by
    obtain ⟨i,hi⟩ := i
    obtain rfl := (mem_piece _ _ _).mp hi
    rfl
  have h (c : Col k) : total (liftPt ∘ P) f x c = (1,y) := by
    rw [lift_coordinates]
    apply Prod.ext
    · change ∑ i ∈ piece f c, x i = 1
      rw [← sum_attach,attach_eq_univ]
      exact (sum_congr rfl (fun i _ => he c i)).trans (a c).property.2
    · change (∑ i ∈ piece f c, x i • P i) = y
      rw [← sum_attach,attach_eq_univ]
      exact (sum_congr rfl (fun i _ => congrArg (fun t : ℝ => t • P i.val) (he c i))).trans (ha c)
  refine ⟨x,fun i => (a (f i)).property.1 _,?_,fun c b => (h c).trans (h b).symm⟩
  intro hz
  have := h (Fin.last k)
  simp [lift_coordinates,hz] at this

lemma mult_lift (k : ℕ) (P : I → Tver.Pt d) :
    mult k (liftPt ∘ P) = (k+1).factorial * Tver.countT (k+1) P := by
  rw [← Tver.count_ordered]
  have he : {Q : Col k → Finset I | Tver.ordered P Q} =
      ((solutions k (liftPt ∘ P)).image piece : Set (Col k → Finset I)) := by
    ext Q
    rw [Set.mem_setOf_eq,Finset.mem_coe,mem_image]
    constructor
    · intro h
      choose f hf using h.2.2.1
      have he : piece f = Q := by
        ext c i
        rw [mem_piece]
        exact ⟨fun e => e ▸ hf i,fun h' => by
          by_contra hn
          exact disjoint_left.mp (h.2.1 _ _ hn) (hf i) h'⟩
      exact ⟨f,(mem_solutions _ _).mpr (balance_order.mpr (he.symm ▸ h)),he⟩
    rintro ⟨f,hf,rfl⟩
    exact balance_order.mp ((mem_solutions _ _).mp hf)
  have hin : Function.Injective (piece (I := I) (k := k)) := by
    intro f g h
    funext i
    apply (mem_piece _ _ _).mp
    rw [h]
    simp
  rw [he,Set.ncard_coe_finset,card_image_of_injective _ hin]
  rfl

lemma mult_split (k : ℕ) (v : I → E) (u : K → E) :
    mult k (Sum.elim v u) =
    ∑ g : Choice K k, (univ.filter (fun f : Choice I k =>
      balanced (Sum.elim v u) (Sum.elim f g))).card := by
  unfold mult solutions
  simp only [card_filter]
  let e := Equiv.sumArrowEquivProdArrow I K (Col k)
  refine Eq.trans (Equiv.sum_comp e.symm (fun i => if balanced (Sum.elim v u) i then (1:ℕ) else 0)).symm ?_
  rw [Fintype.sum_prod_type,sum_comm]
  rfl

lemma mult_append (v : I → E) (u : K → E) (p : K → F) (m : ℕ)
    (h : ∀ g : Choice K k, balanced p g → m ≤ (univ.filter
      (fun f : Choice I k => balanced (Sum.elim v u) (Sum.elim f g))).card) :
    m * mult k p ≤ mult k (Sum.elim v u) := by
  rw [mult_split,mult,solutions,card_filter,Finset.mul_sum]
  apply sum_le_sum
  intro g _
  split_ifs with hg
  · rw [mul_one]; exact h _ hg
  simp

end MixTV
end

open Finset
open scoped Classical
noncomputable section
namespace MixTV

open SignedTV


variable {I K E F : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
  [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] {k d : ℕ}
variable {J : Type} [Fintype J] [DecidableEq J] 


lemma total_value (v : Frame J k) (f : Paints J k) (x : Cell J k → ℝ) (l : J) (c : Col k) :
    total (fun i : Cell J k => v i.1 i.2) f x c l = output v f x l c := by
  simp [total,output,value,Fintype.sum_prod_type,Finset.sum_apply,ite_apply,mul_comm]

lemma total_difference (v : Frame J k) (f : Paints J k) (x : Cell J k → ℝ) (b : Fin k) :
    total (fun i : Cell J k => v i.1 i.2) f x b.castSucc -
      total (fun i : Cell J k => v i.1 i.2) f x (Fin.last k) =
    fun l => selection (columns v) f x (l,b) := by
  funext l
  rw [Pi.sub_apply,total_value,total_value,selected]

def lead (L : (J → ℝ) →ₗ[ℝ] E) (v : Frame J k) (i : Cell J k) := L (v i.1 i.2)

lemma balanced_join {L : (J → ℝ) →ₗ[ℝ] E} {v : Frame J k} {f : Paints J k}
    {u : I → E} {g : Choice I k} {y : I → ℝ} (hy : 0 ≤ y) (hy' : y ≠ 0)
    {z : Cell J k → ℝ}
    (he : ∀ b : Fin k, L (fun l => z (l,b)) =
      total u g y (Fin.last k) - total u g y b.castSucc)
    (hf : covers (columns v) f z) : balanced (Sum.elim (lead L v) u) (Sum.elim f g) := by
  obtain ⟨x,hx,hz⟩ := hf
  let t := Sum.elim x y
  refine ⟨t,?_,?_,?_⟩
  · rintro (i|i)
    · exact hx i
    exact hy i
  · intro h
    exact hy' (funext fun i => congrFun h (.inr i))
  let R := total (Sum.elim (lead L v) u) (Sum.elim f g) t
  have hr (c : Col k) : R c = R (Fin.last k) := by
    induction c using Fin.lastCases with
    | last => rfl
    | cast b =>
      have h := he b
      rw [← hz,← total_difference,map_sub,map_total,map_total] at h
      unfold R t
      rw [total_sum,total_sum]
      exact (sub_eq_sub_iff_add_eq_add.mp h).trans (add_comm _ _)
  exact fun a b => (hr a).trans (hr b).symm

lemma join_lower (v : Frame J k) (B : Boxed v) (L : (J → ℝ) →ₗ[ℝ] E)
    (π : E →ₗ[ℝ] F) (hπ : LinearMap.ker π ≤ LinearMap.range L) (u : I → E) :
    k.factorial ^ Fintype.card J * mult k (π ∘ u) ≤ mult k (Sum.elim (lead L v) u) := by
  apply mult_append
  intro g hg
  obtain ⟨y,hy,hy',he⟩ := hg
  have hs (b : Fin k) : ∃ w, L w = total u g y (Fin.last k) - total u g y b.castSucc := by
    apply hπ
    rw [LinearMap.mem_ker,map_sub,map_total,map_total,he _ b.castSucc,sub_self]
  choose w hw using hs
  let z := fun p : Cell J k => w p.2 p.1
  refine (B.many z).trans (card_le_card ?_)
  intro f hf
  exact mem_filter.mpr ⟨mem_univ _,balanced_join hy hy' hw (mem_filter.mp hf).2.2⟩

lemma join_scaled (v : Frame J k) (B : Boxed v) (L : (J → ℝ) →ₗ[ℝ] E)
    (π : E →ₗ[ℝ] F) (hπ : LinearMap.ker π ≤ LinearMap.range L) (u : I → E)
    (P : Cell J k → E) (s : Cell J k → ℝ) (hs : ∀ i, 0 < s i)
    (he : ∀ i, P i = s i • lead L v i) :
    k.factorial ^ Fintype.card J * mult k (π ∘ u) ≤ mult k (Sum.elim P u) := by
  have hh := mult_scale k (Sum.elim (lead L v) u) (Sum.elim s (fun _ => 1)) (by
    rintro (i|i); exact hs i; exact one_pos)
  have e : (fun i => (Sum.elim s (fun _ => 1) i) • Sum.elim (lead L v) u i) = Sum.elim P u := by
    funext i; cases i with
    | inl i => exact (he i).symm
    | inr i => exact one_smul _ _
  rw [e] at hh
  rw [hh]
  exact join_lower v B L π hπ u

end MixTV
end

open Finset
open scoped Classical
noncomputable section
namespace MixTV

open SignedTV


variable {d k : ℕ}

lemma singleton_mult (k : ℕ) (E : Type) [AddCommGroup E] [Module ℝ E] :
    mult k (fun _ : Unit => (0 : E)) = k+1 := by
  have he : solutions k (fun _ : Unit => (0 : E)) = univ := by
    refine eq_univ_iff_forall.mpr fun f => (mem_solutions _ _).mpr ?_
    exact ⟨fun _ => 1,fun _ => zero_le_one,fun h => one_ne_zero (congrFun h ()),
      fun _ _ => by simp [total]⟩
  rw [mult,he,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_unit,pow_one]

def asSum (d k : ℕ) : Free d k ≃ Index d k ⊕ Unit where
  toFun := Option.elim' (.inr ()) Sum.inl
  invFun := Sum.elim some (fun _ => none)
  left_inv := by rintro (_|i) <;> rfl
  right_inv := by rintro (i|⟨⟩) <;> rfl

lemma assembly_mult (hk : 0 < k) (B : Base d k) (x : Tver.Pt d) :
    mult k (Sum.elim (liftPt ∘ B) (fun _ : Unit => liftPt x)) =
      (k+1).factorial * Tver.countT (k+1) (assembly hk B x) := by
  rw [← mult_lift,← mult_reindex k _ (asSum d k),← mult_reindex k (liftPt ∘ assembly hk B x)
    (positions d hk)]
  congr 1
  funext i
  simp only [Function.comp_apply,assembly_eq,Equiv.symm_apply_apply]
  cases i <;> rfl

def ratios (p : Tver.Pt d → Fin (d+1) → ℝ)
    (B : Fin (d+1) → Fin k → Tver.Pt d) : Frame (Fin (d+1)) k :=
  fun j u l => p (B j u) l / p (B j u) j

def striped {J : Type} (v : Frame J k) (j l : J) :=
  Option.elim' (0 : ℝ) (fun u => v j u l)

def bottom {J : Type} (v : Frame J k) (j l : J) :=
  univ.inf' ⟨none,mem_univ none⟩ (striped v j l)

def topVal {J : Type} (v : Frame J k) (j l : J) :=
  univ.sup' ⟨none,mem_univ none⟩ (striped v j l)

lemma contract (hk : 0 < k) (b : Fin (d+1) → Tver.Pt d) (p : Tver.Pt d → Fin (d+1) → ℝ)
    (B : Fin (d+1) → Fin k → Tver.Pt d) (w : Fin (d+1) → ℝ)
    (_hb : AffineIndependent ℝ b)
    (hp : ∀ y, (∑ l, p y l = 1) ∧ ∑ l, p y l • b l = y)
    (hd : ∀ j u, 0 < p (B j u) j) (hw : ∀ j, 0 < w j)
    (hc : ∀ l, ∑ j ∈ univ.erase l, (topVal (ratios p B) j l - bottom (ratios p B) j l)*w j < w l)
    (x : Tver.Pt d) :
    k.factorial ^ d ≤ Tver.countT (k+1) (assembly hk (fun i => B i.1 i.2) x) := by
  let v := ratios p B
  let A : Boxed v := {
    w := w, low := bottom v, high := topVal v, pos := hw
    norm := fun j u => div_self (hd j u).ne'
    lo := fun j l => inf'_le (striped v j l) (mem_univ none)
    hi := fun j l => le_sup' (striped v j l) (mem_univ none)
    bounded := fun j u l => ⟨inf'_le (striped v j l) (mem_univ (some u)),
      le_sup' (striped v j l) (mem_univ (some u))⟩
    bound := hc }
  let L := Tver.lin (liftPt ∘ b)
  have he (y) : L (p y) = liftPt y := by
    apply Prod.ext
    · simpa [L,Tver.lin_apply,liftPt,Prod.fst_sum] using (hp y).1
    simpa [L,Tver.lin_apply,liftPt,Prod.snd_sum] using (hp y).2
  let C : Base d k := fun i => B i.1 i.2
  have e (i : Index d k) : p (C i) = p (C i) i.1 • lead LinearMap.id v i := by
    funext l
    exact (mul_div_cancel₀ _ (hd i.1 i.2).ne').symm
  let π : (Fin (d+1) → ℝ) →ₗ[ℝ] (Fin (d+1) → ℝ) := 0
  have ha := join_scaled v A LinearMap.id π (by simp)
    (fun _ : Unit => p x) (p ∘ C) (fun i => p (C i) i.1) (fun _ => hd _ _) e
  have hem : L ∘ Sum.elim (p ∘ C) (fun _ : Unit => p x) =
      Sum.elim (liftPt ∘ C) (fun _ : Unit => liftPt x) := by
    funext i; cases i <;> exact he _
  have ha' := ha.trans (mult_map k L _)
  rw [hem,assembly_mult hk,Fintype.card_fin] at ha'
  have h0 : π ∘ (fun _ : Unit => p x) = fun _ => 0 := rfl
  rw [h0,singleton_mult,pow_succ] at ha'
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos (k+1))
  refine le_trans ?_ ha'
  rw [Nat.factorial_succ]
  exact le_of_eq (by ring)

end MixTV
end

open Finset
open scoped Classical
noncomputable section
namespace MixTV

open SignedTV

variable {I E : Type} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℝ E]
  [FiniteDimensional ℝ E] {k d : ℕ}


lemma small_witness {v : I → E} (h : (0:E) ∈ convexHull ℝ (Set.range v)) :
    ∃ S : Finset I, S.Nonempty ∧ S.card ≤ Module.finrank ℝ E + 1 ∧
      (0:E) ∈ convexHull ℝ (v '' (S : Set I)) := by
  rw [convexHull_eq_union] at h
  obtain ⟨t,ht⟩ := Set.mem_iUnion.mp h
  obtain ⟨ha,ht⟩ := Set.mem_iUnion.mp ht
  obtain ⟨hi,ht⟩ := Set.mem_iUnion.mp ht
  have hrep (x : ↥t) : ∃ i, v i = x.val := ha x.property
  choose rep hr using hrep
  let S := univ.image rep
  have hz : (0:E) ∈ convexHull ℝ (v '' (S : Set I)) := by
    refine convexHull_mono ?_ ht
    intro x hx
    exact ⟨rep ⟨x,hx⟩,mem_image_of_mem _ (mem_univ _),hr _⟩
  refine ⟨S,Set.image_nonempty.mp (convexHull_nonempty_iff.mp ⟨0,hz⟩),?_,hz⟩
  refine card_image_le.trans ?_
  rw [card_univ]
  exact hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) _)

lemma mono_witness {v : I → E} {S : Finset I} (h : (0:E) ∈ convexHull ℝ (v '' (S : Set I)))
    {f : Choice I k} {c : Col k} (hc : ∀ i ∈ S, f i = c) : balanced v f := by
  obtain ⟨a,ha⟩ := (Tver.in_block _ _ _).mp h
  let x := fun i => if hi : i ∈ S then a.val ⟨i,hi⟩ else 0
  have hn : 0 ≤ x := by
    intro i
    change 0 ≤ (if hi : i ∈ S then a.val ⟨i,hi⟩ else 0)
    split_ifs; exact a.property.1 _; exact le_rfl
  have hsum : ∑ i ∈ S, x i = 1 := by
    rw [← sum_attach,attach_eq_univ]
    simpa [x] using a.property.2
  have hs (b : Col k) : total v f x b = 0 := by
    rw [total,← sum_subset (subset_univ S) (by
      intro i _ hi; simp [x,hi])]
    rw [← sum_attach,attach_eq_univ]
    by_cases hb : c = b
    · subst b
      simpa [x,hc,Tver.mix] using ha
    simp [x,hc,hb]
  refine ⟨x,hn,?_,fun b j => (hs b).trans (hs j).symm⟩
  intro he
  simp [he] at hsum

lemma factorial_power (hk : 0 < k) : k.factorial ≤ (k+1)^(k-1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · simp [h]
    calc
      _ = (k+1)*k.factorial := Nat.factorial_succ _
      _ ≤ (k+1) * (k+1)^(k-1) := Nat.mul_le_mul_left _ (ih (by omega))
      _ = (k+1)^k := by rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ k)]
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _

lemma zero_lower (k : ℕ) (hk : 0 < k) (v : I → E)
    (hr : Module.finrank ℝ E = d+1) (hc : Fintype.card I = k*(d+1)+1)
    (h : (0:E) ∈ convexHull ℝ (Set.range v)) :
    (k+1).factorial * k.factorial ^ d ≤ mult k v := by
  obtain ⟨S,⟨i,hi⟩,hs,hz⟩ := small_witness h
  let A := {j : I // j ∉ S}
  let g (p : Col k × (A → Col k)) (j : I) := if hj : j ∈ S then p.1 else p.2 ⟨j,hj⟩
  have hin : Function.Injective g := by
    intro p q e
    refine Prod.ext ?_ (funext fun a => ?_)
    · simpa [g,hi] using congrFun e i
    · simpa [g,a.property] using congrFun e a.val
  have he : (univ.image g).card ≤ mult k v := by
    apply card_le_card
    intro f hf
    obtain ⟨p,_,rfl⟩ := mem_image.mp hf
    exact (mem_solutions _ _).mpr (mono_witness hz (c := p.1) fun j hj => by simp [g,hj])
  rw [card_image_of_injective _ hin,card_univ,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin] at he
  have ha : (k-1)*(d+1) ≤ Fintype.card A := by
    rw [show Fintype.card A = Fintype.card I - Fintype.card (↥S) from
      Fintype.card_subtype_compl (fun j => j ∈ S),Fintype.card_coe,hc,Nat.sub_mul,one_mul]
    omega
  refine le_trans ?_ he
  rw [Nat.factorial_succ,mul_assoc,← pow_succ']
  apply Nat.mul_le_mul_left
  exact (Nat.pow_le_pow_left (factorial_power hk) _).trans
    (by rw [← pow_mul]; exact Nat.pow_le_pow_right (Nat.succ_pos k) ha)

end MixTV
end

open Finset
open scoped Classical
noncomputable section
namespace MixTV

open SignedTV

variable {I E : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {k d : ℕ}


lemma separate {v : I → E} (h : (0:E) ∉ convexHull ℝ (Set.range v)) :
    ∃ φ : E →ₗ[ℝ] ℝ, ∀ i, 0 < φ (v i) := by
  obtain ⟨f,u,hu,hf⟩ := geometric_hahn_banach_point_closed (convex_convexHull _ _)
    ((Set.finite_range v).isCompact_convexHull ℝ).isClosed h
  rw [map_zero] at hu
  exact ⟨f.toLinearMap,fun i => hu.trans (hf _ (subset_convexHull _ _ (Set.mem_range_self i)))⟩

lemma affine_chart {v : I → E} (hr : Module.finrank ℝ E = d+1) (hI : Nonempty I)
    {φ : E →ₗ[ℝ] ℝ} (hp : ∀ i, 0 < φ (v i)) :
    ∃ (P : I → Tver.Pt d) (L : Hom d →ₗ[ℝ] E), ∀ i, L (liftPt (P i)) = (φ (v i))⁻¹ • v i := by
  obtain ⟨i⟩ := hI
  have hs : Function.Surjective φ :=
    LinearMap.surjective_iff_ne_zero.mpr (fun h => (hp i).ne' (by rw [h]; rfl))
  obtain ⟨o,ho⟩ := hs 1
  have he := φ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_self,hr] at he
  let e := LinearEquiv.ofFinrankEq (R := ℝ) (Tver.Pt d) (LinearMap.ker φ) (by
    rw [Module.finrank_pi,Fintype.card_fin]; omega)
  let z (i : I) : LinearMap.ker φ := ⟨(φ (v i))⁻¹ • v i - o,by
    rw [LinearMap.mem_ker,map_sub,map_smul,smul_eq_mul,inv_mul_cancel₀ (hp i).ne',ho,sub_self]⟩
  let L := (LinearMap.toSpanSingleton ℝ E o).coprod ((LinearMap.ker φ).subtype.comp
    e.toLinearMap)
  refine ⟨fun i => e.symm (z i),L,fun i => ?_⟩
  change (1:ℝ) • o + (e (e.symm (z i))).val = _
  rw [one_smul,LinearEquiv.apply_symm_apply]
  exact add_sub_cancel _ _

lemma chart_lower (k : ℕ) (v : I → E) (hr : Module.finrank ℝ E = d+1)
    (hc : Fintype.card I = k*(d+1)+1) {φ : E →ₗ[ℝ] ℝ} (hp : ∀ i, 0 < φ (v i)) :
    (k+1).factorial * Tver.minimum d (k+1) ≤ mult k v := by
  let e := Fintype.equivOfCardEq (α := Tver.Labels d (k+1)) (β := I) (by
    simp [hc])
  have hI : Nonempty I := Fintype.card_pos_iff.mp (by rw [hc]; omega)
  obtain ⟨P,L,hL⟩ := affine_chart hr hI hp
  have ht : Tver.minimum d (k+1) ≤ Tver.countT (k+1) (P ∘ e) :=
    Nat.sInf_le (s := {m | ∃ p : Tver.Labels d (k+1) → Tver.Pt d, Tver.countT (k+1) p = m})
      ⟨P ∘ e,rfl⟩
  have he : L ∘ liftPt ∘ P = fun i => (φ (v i))⁻¹ • v i := funext hL
  apply le_trans (Nat.mul_le_mul_left _ ht)
  rw [← mult_lift,← Function.comp_assoc,mult_reindex]
  apply le_trans (mult_map k L _)
  rw [he,mult_scale _ _ _ (fun i => inv_pos.mpr (hp i))]

lemma naive (d k : ℕ) (hk : 0 < k) : Tver.minimum d (k+1) ≤ k.factorial ^ d := by
  cases d with
  | zero => rw [(Tver.no_dimension _ (by omega : 1 ≤ k+1)).2,pow_zero]
  | succ d => exact (Tver.extremal (d+1) (k+1) (by omega) (by omega)).2

lemma crude {m : ℕ} (hm : m ≤ d) (hk : 0 < k) :
    k.factorial ^ m * Tver.minimum (d-m) (k+1) ≤ k.factorial ^ d := by
  refine (Nat.mul_le_mul_left _ (naive _ _ hk)).trans ?_
  rw [← pow_add,Nat.add_sub_of_le hm]

lemma bound_zero {v : I → E} {m : ℕ} (hm : m ≤ d) (hk : 0 < k)
    (hr : Module.finrank ℝ E = d+1) (hc : Fintype.card I = k*(d+1)+1)
    (h : (0:E) ∈ convexHull ℝ (Set.range v)) :
    (k+1).factorial * (k.factorial ^ m * Tver.minimum (d-m) (k+1)) ≤ mult k v :=
  (Nat.mul_le_mul_left _ (crude hm hk)).trans (zero_lower k hk v hr hc h)

end MixTV
end

open Finset
open scoped Classical
noncomputable section
namespace MixTV

open SignedTV

variable {I E : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {k d : ℕ}


lemma compact_balance (v : I → E) (f : Choice I k) : balanced v f ↔
    ∃ x : stdSimplex ℝ I, ∀ c b, total v f x.val c = total v f x.val b := by
  constructor
  · rintro ⟨x,hx,hn,he⟩
    obtain ⟨i,hi⟩ := positive_coordinate hx hn
    have hp : 0 < ∑ j, x j := sum_pos' (fun j _ => hx j) ⟨i,mem_univ _,hi⟩
    let t := (∑ j, x j)⁻¹
    have ht : ∑ j, t * x j = 1 := by rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hp.ne'
    refine ⟨⟨fun j => t * x j,fun j => mul_nonneg (inv_nonneg.mpr hp.le) (hx j),ht⟩,?_⟩
    have h (c : Col k) : total v f (fun j => t * x j) c = t • total v f x c := by
      simp [total,Finset.smul_sum,smul_ite,smul_smul]
    exact fun c b => (h c).trans ((congrArg (t • ·) (he c b)).trans (h b).symm)
  rintro ⟨x,hx⟩
  refine ⟨x.val,x.property.1,?_,hx⟩
  intro h
  have := x.property.2
  simp [h] at this

lemma closed_balance (f : Choice I k) : IsClosed {v : I → E | balanced v f} := by
  let K := stdSimplex ℝ I
  let val (c : Col k) (p : (I → E) × ↥K) := total p.1 f p.2.val c
  have hc (c : Col k) : Continuous (val c) := by
    unfold val total
    refine continuous_finsetSum _ (fun i _ => ?_)
    by_cases e : f i = c
    · simp only [if_pos e]
      exact ((continuous_apply i).comp (continuous_snd.subtype_val)).smul
        ((continuous_apply i).comp continuous_fst)
    simp only [if_neg e]
    exact continuous_const
  let A := {p : (I → E) × ↥K | ∀ c b, val c p = val b p}
  have ha : IsClosed A := by
    unfold A
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun c => isClosed_iInter fun b => isClosed_eq (hc c) (hc b)
  have he : {v : I → E | balanced v f} = Prod.fst '' A := by
    ext v
    rw [Set.mem_setOf_eq,compact_balance]
    exact ⟨fun ⟨x,hx⟩ => ⟨(v,x),hx,rfl⟩,fun ⟨⟨_,x⟩,hx,hv⟩ => hv ▸ ⟨x,hx⟩⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ ha

lemma closed_mult (k m : ℕ) : IsClosed {v : I → E | m ≤ mult k v} := by
  let A := {s : Finset (Choice I k) // s.card = m}
  have he : {v : I → E | m ≤ mult k v} =
      ⋃ s : A, ⋂ f ∈ s.val, {v | balanced v f} := by
    ext v
    simp only [Set.mem_setOf_eq,Set.mem_iUnion,Set.mem_iInter]
    constructor
    · intro h
      obtain ⟨B,hb,hc⟩ := exists_subset_card_eq h
      exact ⟨⟨B,hc⟩,fun f hf => (mem_solutions _ _).mp (hb hf)⟩
    rintro ⟨s,hs⟩
    rw [← s.property]
    exact card_le_card (fun f hf => (mem_solutions _ _).mpr (hs f hf))
  rw [he]
  exact isClosed_iUnion_of_finite fun s =>
    isClosed_iInter fun f => isClosed_iInter fun _ => closed_balance _

lemma two_limit {F : Type} [AddCommGroup F] [Module ℝ F]
    (v : Frame (Fin 2) k) (hv : ∀ j u, v j u j = 1)
    (hs : ∀ j u l, v j u l ∈ Set.Icc (0:ℝ) 1)
    (L : (Fin 2 → ℝ) →ₗ[ℝ] E) (π : E →ₗ[ℝ] F) (hπ : LinearMap.ker π ≤ LinearMap.range L)
    (u : I → E) :
    k.factorial ^ 2 * mult k (π ∘ u) ≤ mult k (Sum.elim (lead L v) u) := by
  let P (t : ℝ) := Sum.elim (lead L (path v t)) u
  have hc : Continuous P := by
    apply continuous_pi
    rintro (⟨j,b⟩|i)
    · apply L.continuous_of_finiteDimensional.comp
      apply continuous_pi
      intro l
      change Continuous (fun t : ℝ => if j = l then 1 else t * v j b l)
      split_ifs <;> fun_prop
    exact continuous_const
  have hh : Set.Ico (0:ℝ) 1 ⊆ P ⁻¹' {v | k.factorial ^ 2 * mult k (π ∘ u) ≤ mult k v} := by
    intro t ht
    let A : Boxed (path v t) := {
      w := fun _ => 1
      pos := fun _ => one_pos
      norm := fun _ _ => by simp [path]
      low := fun _ _ => 0
      high := fun j l => if j = l then 1 else t
      lo := fun _ _ => le_rfl
      hi := fun j l => by split_ifs; exact zero_le_one; exact ht.1
      bounded := by
        intro j b l
        unfold path
        split_ifs
        · exact ⟨zero_le_one,le_rfl⟩
        exact ⟨mul_nonneg ht.1 (hs j b l).1,mul_le_of_le_one_right ht.1 (hs j b l).2⟩
      bound := by
        intro l
        fin_cases l <;> norm_num [sum_erase_eq_sub,Fin.sum_univ_two] <;> linarith [ht.2] }
    simpa [P] using join_lower _ A L π hπ u
  have h := closure_minimal hh ((closed_mult _ _).preimage hc)
  rw [closure_Ico zero_ne_one] at h
  have he : path v 1 = v := by funext j b l; by_cases e : j = l <;> simp [path,e,hv]
  have ht := h (Set.right_mem_Icc.mpr zero_le_one)
  change _ ≤ mult k (Sum.elim (lead L (path v 1)) u) at ht
  rwa [he] at ht

end MixTV
end

open Finset
open scoped Classical
noncomputable section
namespace MixTV

open SignedTV

variable {I E : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {k d : ℕ}


lemma projection {n s : ℕ} (L : (Fin s → ℝ) →ₗ[ℝ] E) (hi : Function.Injective L)
    (hr : Module.finrank ℝ E = n+s) :
    ∃ π : E →ₗ[ℝ] Tver.Pt n, LinearMap.ker π ≤ LinearMap.range L := by
  let A := LinearMap.range L
  have h := A.finrank_quotient_add_finrank
  have he : Module.finrank ℝ A = s := by
    rw [show A = LinearMap.range L from rfl,LinearMap.finrank_range_of_inj hi,
      Module.finrank_pi,Fintype.card_fin]
  rw [hr,he] at h
  let e := LinearEquiv.ofFinrankEq (R := ℝ) (E ⧸ A) (Tver.Pt n) (by
    rw [Module.finrank_pi,Fintype.card_fin]; omega)
  refine ⟨e.toLinearMap.comp A.mkQ,?_⟩
  rw [LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr e.injective),
    Submodule.ker_mkQ]

lemma one_lower (k d : ℕ) (hd : 1 ≤ d) (hr : Module.finrank ℝ E = d+1)
    (v : Fin k → E) (u : I → E) (y : E) (hy : y ≠ 0) (hv : ∀ i, v i = y) :
    ∃ π : E →ₗ[ℝ] Tver.Pt (d-1+1),
      k.factorial * mult k (π ∘ u) ≤ mult k (Sum.elim v u) := by
  let L := (LinearMap.toSpanSingleton ℝ E y).comp (LinearMap.proj (0 : Fin 1) : (Fin 1 → ℝ) →ₗ[ℝ] ℝ)
  have hin : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    change x 0 • y = 0 at hx
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
    exact (smul_eq_zero.mp hx).resolve_right hy
  obtain ⟨π,hπ⟩ := projection (n := d-1+1) L hin (by omega)
  let v' : Frame (Fin 1) k := fun _ _ _ => 1
  let B : Boxed v' := {
    w := fun _ => 1
    pos := fun _ => one_pos
    norm := fun _ _ => rfl
    low := fun _ _ => 0
    high := fun _ _ => 1
    lo := fun _ _ => le_rfl
    hi := fun _ _ => zero_le_one
    bounded := fun _ _ _ => ⟨zero_le_one,le_rfl⟩
    bound := fun l => by fin_cases l; simp }
  let e : Cell (Fin 1) k ≃ Fin k :=
    ⟨Prod.snd,fun i => (0,i),fun i => Prod.ext (Subsingleton.elim _ _) rfl,fun _ => rfl⟩
  have he : Sum.elim v u ∘ Equiv.sumCongr e (Equiv.refl I) = Sum.elim (lead L v') u := by
    funext i
    cases i with
    | inl i => exact (hv (e i)).trans (one_smul ℝ y).symm
    | inr => rfl
  refine ⟨π,?_⟩
  rw [← mult_reindex _ _ (Equiv.sumCongr e (Equiv.refl I)),he]
  simpa using join_lower v' B L π hπ u

def lineMap (o r : E) (m : ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] E where
  toFun x := (x 0+x 1) • o + ((x 1-x 0)*m) • r
  map_add' x y := by
    simp only [Pi.add_apply,add_add_add_comm (x 0),add_sub_add_comm,add_mul,add_smul]
    abel
  map_smul' c x := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,smul_add,
    smul_smul,← mul_add,← mul_sub,mul_assoc]

lemma line_inj {o r : E} {φ : E →ₗ[ℝ] ℝ} (ho : φ o = 1) (hr : φ r = 0)
    (hn : r ≠ 0) {m : ℝ} (hm : 0 < m) : Function.Injective (lineMap o r m) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have he := congrArg φ hx
  simp [lineMap,ho,hr] at he
  change (x 0+x 1) • o + ((x 1-x 0)*m) • r = 0 at hx
  rw [he,zero_smul,zero_add] at hx
  have hh := (mul_eq_zero.mp ((smul_eq_zero.mp hx).resolve_right hn)).resolve_right hm.ne'
  funext i
  fin_cases i <;> simp <;> linarith

end MixTV
end

open Finset
open scoped Classical
noncomputable section
namespace MixTV

open SignedTV

variable {I E : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {k d : ℕ}

lemma line_chart {v : I → E} (hI : Nonempty I) (hr : 2 ≤ Module.finrank ℝ E)
    {φ : E →ₗ[ℝ] ℝ} (hp : ∀ i, 0 < φ (v i))
    (hc : ∃ p r, ∀ i, ∃ t : ℝ, v i = p + t • r) :
    ∃ (o r : E) (z : I → ℝ), φ o = 1 ∧ φ r = 0 ∧ r ≠ 0 ∧
      ∀ i, v i = φ (v i) • (o + z i • r) := by
  obtain ⟨i₀⟩ := hI
  obtain ⟨p,r,h⟩ := hc
  choose t ht using h
  let o := (φ (v i₀))⁻¹ • v i₀
  have ho : φ o = 1 := by
    rw [show o = _ from rfl,map_smul,smul_eq_mul,inv_mul_cancel₀ (hp i₀).ne']
  let y := r - (φ r) • o
  have hy : φ y = 0 := by simp [y,ho]
  let z := fun i => (t i - t i₀) / φ (v i)
  have he (i : I) : v i = φ (v i) • (o + z i • y) := by
    have hi : v i = v i₀ + (t i - t i₀) • r := by rw [ht i,ht i₀,sub_smul]; abel
    have hm : φ (v i) - (t i - t i₀) * φ r = φ (v i₀) := by
      rw [hi,map_add,map_smul,smul_eq_mul,add_sub_cancel_right]
    rw [smul_add,smul_smul _ (z i),show φ (v i) * z i = t i - t i₀ from mul_div_cancel₀ _ (hp i).ne']
    unfold y
    rw [smul_sub,smul_smul _ (φ r),← add_sub_assoc,add_sub_right_comm,← sub_smul,hm]
    unfold o
    rw [smul_inv_smul₀ (hp i₀).ne']
    exact hi
  by_cases h0 : y = 0
  · have hh := φ.finrank_range_add_finrank_ker
    have hl := φ.range.finrank_le
    rw [Module.finrank_self] at hl
    haveI : Nontrivial ↥φ.ker := Module.finrank_pos_iff (R := ℝ) |>.mp (by omega)
    obtain ⟨u,hu⟩ := exists_ne (0 : φ.ker)
    refine ⟨o,u,0,ho,u.property,fun e => hu (Subtype.ext e),fun i => ?_⟩
    simpa [h0] using he i
  exact ⟨o,y,z,ho,hy,h0,he⟩

lemma median {z : Fin (2*k) → ℝ} (hk : 0 < k) :
    ∃ (e : Cell (Fin 2) k ≃ Fin (2*k)) (c : ℝ), ∀ u : Fin k,
      z (e (0,u)) ≤ c ∧ c ≤ z (e (1,u)) := by
  let j : Fin (2*k) := ⟨k,by omega⟩
  refine ⟨finProdFinEquiv.trans (Tuple.sort z),z (Tuple.sort z j),fun u =>
    ⟨Tuple.monotone_sort z (show finProdFinEquiv ((0 : Fin 2),u) ≤ j from ?_),
     Tuple.monotone_sort z (show j ≤ finProdFinEquiv ((1 : Fin 2),u) from ?_)⟩⟩
  · rw [Fin.le_def,finProdFinEquiv_apply_val]; simpa [j] using u.isLt.le
  · rw [Fin.le_def,finProdFinEquiv_apply_val]; simp [j]

end MixTV
end

open Finset
open scoped Classical
noncomputable section
namespace MixTV

open SignedTV

variable {I E : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {k d : ℕ}

def lineFrame (q : Cell (Fin 2) k → ℝ) (m : ℝ) : Frame (Fin 2) k := fun j u l =>
  if j = l then 1 else (m - |q (j,u)|) / (m + |q (j,u)|)

lemma line_eval (o r : E) {q : Cell (Fin 2) k → ℝ} {m : ℝ} (hm : 0 < m)
    (hs : ∀ u, q (0,u) ≤ 0 ∧ 0 ≤ q (1,u)) (i : Cell (Fin 2) k) :
    o + q i • r = ((m + |q i|)/(2*m)) • lead (lineMap o r m) (lineFrame q m) i := by
  have hh : m + |q i| ≠ 0 := by positivity
  rw [lead,lineMap,LinearMap.coe_mk,AddHom.coe_mk,smul_add,smul_smul,smul_smul]
  congr 1
  · suffices (m + |q i|)/(2*m) * (lineFrame q m i.1 i.2 0 + lineFrame q m i.1 i.2 1) = 1 by
      rw [this,one_smul]
    rcases i with ⟨j,u⟩
    fin_cases j <;> simp [lineFrame] <;> field_simp <;> ring
  · congr 1
    rcases i with ⟨j,u⟩
    fin_cases j
    · simp [lineFrame]
      field_simp
      rw [abs_of_nonpos (hs u).1]
      ring
    · simp [lineFrame]
      field_simp
      rw [abs_of_nonneg (hs u).2]
      ring

lemma line_bounds {q : Cell (Fin 2) k → ℝ} {m : ℝ} (hm : 0 < m)
    (hq : ∀ i, |q i| < m) (j : Fin 2) (u : Fin k) (l : Fin 2) :
    lineFrame q m j u l ∈ Set.Icc 0 1 := by
  unfold lineFrame
  split
  · exact ⟨zero_le_one,le_rfl⟩
  exact ⟨div_nonneg (sub_nonneg.mpr (hq _).le) (by positivity),
    (div_le_one (by positivity)).mpr (sub_le_self _ (abs_nonneg _)
      |>.trans (le_add_of_nonneg_right (abs_nonneg _)))⟩

end MixTV
end

open Finset
open scoped Classical
noncomputable section
namespace MixTV

open SignedTV

variable {I E : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {k d : ℕ}

lemma two_lower (k d : ℕ) (hk : 0 < k) (hd : 2 ≤ d) (hr : Module.finrank ℝ E = d+1)
    (v : Fin (2*k) → E) (u : I → E) (φ : E →ₗ[ℝ] ℝ) (hp : ∀ i, 0 < φ (v i))
    (hc : ∃ p r, ∀ i, ∃ t : ℝ, v i = p + t • r) :
    ∃ π : E →ₗ[ℝ] Tver.Pt (d-2+1),
      k.factorial ^ 2 * mult k (π ∘ u) ≤ mult k (Sum.elim v u) := by
  obtain ⟨o,r,z,ho,hy,hn,he⟩ := line_chart ⟨⟨0,by omega⟩⟩ (by omega) hp hc
  obtain ⟨e,c,hm⟩ := median (z := z) hk
  let q (i : Cell (Fin 2) k) := z (e i) - c
  have hs (u : Fin k) : q (0,u) ≤ 0 ∧ 0 ≤ q (1,u) :=
    ⟨sub_nonpos.mpr (hm u).1,sub_nonneg.mpr (hm u).2⟩
  let m := (∑ i, |q i|) + 1
  have hq (i) : |q i| < m := by
    have h := single_le_sum (f := fun j => |q j|) (fun _ _ => abs_nonneg _) (mem_univ i)
    exact lt_add_of_le_of_pos h one_pos
  have hm' : 0 < m := by unfold m; positivity
  let x := o + c • r
  have hx : φ x = 1 := by simp [x,ho,hy]
  let L := lineMap x r m
  obtain ⟨π,hπ⟩ := projection (n := d-2+1) L (line_inj hx hy hn hm') (by omega)
  let w := lineFrame q m
  let t (i : Cell (Fin 2) k) := φ (v (e i)) * ((m + |q i|)/(2*m))
  have ht (i) : 0 < t i := mul_pos (hp _) (by positivity)
  have h (i) : v (e i) = t i • lead L w i := by
    unfold t
    rw [mul_smul,← line_eval x r hm' hs i]
    have hh : x + q i • r = o + z (e i) • r := by
      unfold x q
      rw [sub_smul]
      abel
    rw [hh]
    exact he _
  let e' := Equiv.sumCongr e (Equiv.refl I)
  let t' := Sum.elim t (fun _ : I => (1:ℝ))
  have eq : Sum.elim v u ∘ e' = fun i => t' i • Sum.elim (lead L w) u i := by
    funext i; cases i with
    | inl i => exact h i
    | inr i => exact (one_smul ℝ (u i)).symm
  refine ⟨π,?_⟩
  rw [← mult_reindex _ _ e',eq,mult_scale _ _ _ (by rintro (i|i); exact ht i; exact one_pos)]
  exact two_limit w (fun j a => if_pos rfl) (line_bounds hm' hq) L π hπ u

end MixTV
end

open Finset
open scoped Classical
noncomputable section
namespace MixTV

open SignedTV

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {n a b k d : ℕ}

def Mixed (k a b : ℕ) (P : Fin n → E) : Prop :=
  (∀ t : Fin a, ∃ c : E, ∀ (u : Fin k) (h : t.val*k + u.val < n), P ⟨t.val*k + u.val,h⟩ = c) ∧
  (∀ s : Fin b, ∃ p r : E, ∀ (v : Fin (2*k)) (h : (a+2*s.val)*k + v.val < n),
    ∃ τ : ℝ, P ⟨(a+2*s.val)*k + v.val,h⟩ = p + τ • r)

lemma Mixed.lift {P : Fin n → Tver.Pt d} (H : Mixed k a b P) :
    Mixed k a b (liftPt ∘ P) := by
  constructor
  · intro t
    obtain ⟨c,h⟩ := H.1 t
    exact ⟨liftPt c,fun i hi => congrArg liftPt (h i hi)⟩
  intro s
  obtain ⟨p,r,h⟩ := H.2 s
  refine ⟨liftPt p,(0,r),fun i hi => ?_⟩
  obtain ⟨τ,hτ⟩ := h i hi
  exact ⟨τ,by rw [Function.comp_apply,hτ]; ext <;> simp [liftPt]⟩

lemma Mixed.map {P : Fin n → E} (H : Mixed k a b P) (π : E →ₗ[ℝ] F) :
    Mixed k a b (π ∘ P) := by
  constructor
  · intro t
    obtain ⟨c,h⟩ := H.1 t
    exact ⟨π c,fun i hi => congrArg π (h i hi)⟩
  intro s
  obtain ⟨p,r,h⟩ := H.2 s
  refine ⟨π p,π r,fun i hi => ?_⟩
  obtain ⟨τ,hτ⟩ := h i hi
  exact ⟨τ,by rw [Function.comp_apply,hτ,map_add,map_smul]⟩

lemma Mixed.restA {P : Fin (k+n) → E} (H : Mixed k (a+1) b P) :
    Mixed k a b (P ∘ Fin.natAdd k) := by
  constructor
  · intro t
    obtain ⟨c,h⟩ := H.1 t.succ
    refine ⟨c,fun u hu => ?_⟩
    have he : t.succ.val*k + u.val = k + (t.val*k + u.val) := by rw [Fin.val_succ]; ring
    exact (congrArg P (Fin.ext he.symm)).trans (h u (by omega))
  intro s
  obtain ⟨p,r,h⟩ := H.2 s
  refine ⟨p,r,fun v hv => ?_⟩
  have he : (a+1+2*s.val)*k + v.val = k + ((a+2*s.val)*k + v.val) := by ring
  obtain ⟨τ,hτ⟩ := h v (by omega)
  exact ⟨τ,(congrArg P (Fin.ext he.symm)).trans hτ⟩

lemma Mixed.restB {P : Fin (2*k+n) → E} (H : Mixed k 0 (b+1) P) :
    Mixed k 0 b (P ∘ Fin.natAdd (2*k)) := by
  refine ⟨fun t => Fin.elim0 t,fun s => ?_⟩
  obtain ⟨p,r,h⟩ := H.2 s.succ
  refine ⟨p,r,fun v hv => ?_⟩
  have he : (0+2*s.succ.val)*k + v.val = 2*k + ((0+2*s.val)*k + v.val) := by
    rw [Fin.val_succ]; ring
  obtain ⟨τ,hτ⟩ := h v (by omega)
  exact ⟨τ,(congrArg P (Fin.ext he.symm)).trans hτ⟩

lemma mult_front (k : ℕ) {m : ℕ} (P : Fin (m+n) → E) :
    mult k P = mult k (Sum.elim (P ∘ Fin.castAdd n) (P ∘ Fin.natAdd m)) := by
  rw [← mult_reindex _ _ finSumFinEquiv]
  congr 1; funext i; cases i <;> rfl

end MixTV
end

open Finset
open scoped Classical
noncomputable section
namespace MixTV

open SignedTV

variable {I E : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {k d : ℕ}

lemma lower {n a b : ℕ} (hk : 0 < k) (hab : a + 2*b ≤ d) (hn : n = k*(d+1)+1)
    (hr : Module.finrank ℝ E = d+1) (P : Fin n → E) (H : Mixed k a b P) :
    (k+1).factorial * (k.factorial ^ (a+2*b) * Tver.minimum (d-(a+2*b)) (k+1)) ≤ mult k P := by
  induction d using Nat.strong_induction_on generalizing E n a b with
  | ind d ih =>
    have hc : Fintype.card (Fin n) = k*(d+1)+1 := by rw [Fintype.card_fin,hn]
    by_cases h : (0:E) ∈ convexHull ℝ (Set.range P)
    · exact bound_zero hab hk hr hc h
    obtain ⟨φ,hp⟩ := separate h
    cases a with
    | succ a =>
      let m := k*(d-1+1)+1
      have hm : n = k+m := by
        unfold m
        rw [show d-1+1 = d by omega,hn]
        ring
      subst hm
      obtain ⟨y,hy⟩ := H.1 0
      have he (i : Fin k) : (P ∘ Fin.castAdd m) i = y := by
        simpa [Fin.castAdd,Fin.castLE] using hy i (by simp; omega)
      have hy' : y ≠ 0 := by
        have ht := hp ((⟨0,hk⟩ : Fin k).castAdd m)
        rw [← Function.comp_apply (f := P) (g := Fin.castAdd m),he] at ht
        exact fun h0 => ht.ne' (by rw [h0,map_zero])
      obtain ⟨π,hπ⟩ := one_lower k d (by omega) hr _ (P ∘ Fin.natAdd k) y hy' he
      have hu := ih (d-1) (by omega) (show a+2*b ≤ d-1 by omega) (show m = _ from rfl)
        (by rw [Module.finrank_pi,Fintype.card_fin]) _ (H.restA.map π)
      rw [mult_front k P]
      apply le_trans _ hπ
      apply le_trans _ (Nat.mul_le_mul_left _ hu)
      rw [show a.succ+2*b = (a+2*b)+1 by omega,pow_succ,
        show d-(a+2*b+1) = d-1-(a+2*b) by omega]
      exact le_of_eq (by ring)
    | zero =>
      cases b with
      | zero => simpa using chart_lower k P hr hc hp
      | succ b =>
        let m := k*(d-2+1)+1
        have hm : n = 2*k+m := by
          unfold m
          rw [hn,show d+1 = (d-2+1)+2 by omega]
          ring
        subst hm
        obtain ⟨p,r,hp'⟩ := H.2 0
        have he (i : Fin (2*k)) : ∃ t : ℝ, (P ∘ Fin.castAdd m) i = p + t • r := by
          simpa [Fin.castAdd,Fin.castLE] using hp' i (by simp; omega)
        obtain ⟨π,hπ⟩ := two_lower k d hk (by omega) hr (P ∘ Fin.castAdd m)
          (P ∘ Fin.natAdd (2*k)) φ (fun i => hp _) ⟨p,r,he⟩
        have hu := ih (d-2) (by omega) (show 0+2*b ≤ d-2 by omega) (show m = _ from rfl)
          (by rw [Module.finrank_pi,Fintype.card_fin]) _ (H.restB.map π)
        rw [mult_front k P]
        apply le_trans _ hπ
        apply le_trans _ (Nat.mul_le_mul_left _ hu)
        rw [show 0+2*b.succ = (0+2*b)+2 by omega,pow_add,
          show d-(0+2*b+2) = d-2-(0+2*b) by omega]
        exact le_of_eq (by ring)

end MixTV
end

open Finset
open scoped Classical
noncomputable section
namespace MixTV

open SignedTV

variable {d k : ℕ}

lemma minimizing (d k : ℕ) :
    ∃ P : Tver.Labels d (k+1) → Tver.Pt d, Tver.countT (k+1) P = Tver.minimum d (k+1) := by
  let S := {n | ∃ P : Tver.Labels d (k+1) → Tver.Pt d, Tver.countT (k+1) P = n}
  exact Nat.sInf_mem (s := S) ⟨_,0,rfl⟩

lemma generic_core (d : ℕ) (hk : 0 < k) :
    ∃ P : Config d k, (∀ g, calibrated (cloud P g)) ∧
      mult k (liftPt ∘ P) ≤ (k+1).factorial * Tver.minimum d (k+1) := by
  obtain ⟨Q,hQ⟩ := minimizing d k
  let m := Tver.minimum d (k+1)
  let e := positions d hk
  have ht : Tver.countT (k+1) (Q ∘ e) = m := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (k+1))
    rw [← mult_lift,← Function.comp_assoc,mult_reindex,mult_lift,hQ]
  have hu := (Tver.closed_count (ι := Free d k) d (k+1) (m+1)).isOpen_compl
  obtain ⟨P,hP,h⟩ := dense_general.exists_mem_open hu ⟨Q ∘ e,by
    simp only [Set.mem_compl_iff,Set.mem_setOf_eq,ht]; omega⟩
  refine ⟨P,hP,?_⟩
  rw [mult_lift]
  exact Nat.mul_le_mul_left _ (Nat.le_of_not_lt h)

lemma cloud_zero {P : Config d k} {g : Painting d k} {y : Free d k → ℝ}
    (he : ∀ a b, total (liftPt ∘ P) g y a = total (liftPt ∘ P) g y b) :
    Tver.lin (cloud P g) y = 0 := by
  funext i
  obtain ⟨j,u⟩ := i
  rw [coordinate,Pi.zero_apply,sub_eq_zero]
  have h := he u.castSucc (Fin.last k)
  rw [lift_coordinates,lift_coordinates,Prod.mk.injEq] at h
  induction j using Fin.lastCases with
  | last => simpa [mass,lift,part,piece] using h.1
  | cast j => simpa [mass,lift,j.isLt,part,piece,Finset.sum_apply] using congrFun h.2 j

lemma one_ray {P : Config d k} {g : Painting d k} (hc : calibrated (cloud P g))
    (hb : balanced (liftPt ∘ P) g) :
    ∃ x : Free d k → ℝ, (∀ i, 0 < x i) ∧ ∀ y : Free d k → ℝ, 0 ≤ y → y ≠ 0 →
      (∀ a b, total (liftPt ∘ P) g y a = total (liftPt ∘ P) g y b) →
      ∃ t : ℝ, 0 < t ∧ y = t • x := by
  obtain ⟨x,hx⟩ := (compact_balance _ _).mp hb
  have hs := (solves_iff _ _).mpr ⟨x.property.1,x.property.2,cloud_zero hx⟩
  obtain ⟨hd,hp⟩ := hc _ hs
  refine ⟨x.val,hp,fun y hy hn he => ?_⟩
  obtain ⟨i,hi⟩ := positive_coordinate hy hn
  refine ⟨∑ i, y i,sum_pos' (fun j _ => hy j) ⟨i,mem_univ _,hi⟩,?_⟩
  apply Matrix.mulVec_injective_of_det_ne_zero hd
  rw [Matrix.mulVec_smul,hs.2]
  exact (aug_iff _ _ _).mpr ⟨rfl,cloud_zero he⟩

end MixTV
end

open Finset
open scoped Classical
noncomputable section
namespace MixTV

open SignedTV

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {k : ℕ}

def charge (g : Choice I k) (x : I → ℝ) (c : Col k) : (I → ℝ) →ₗ[ℝ] ℝ where
  toFun h := ∑ i ∈ piece g c, x i * h i
  map_add' h z := by simp [mul_add,sum_add_distrib]
  map_smul' a h := by simp [mul_left_comm,Finset.mul_sum]

lemma separate_charge (g : Choice I k) {x : I → ℝ} (hx : ∀ i, 0 < x i)
    {c b : Col k} (h : c ≠ b) (hc : (piece g c).Nonempty) : charge g x c - charge g x b ≠ 0 := by
  obtain ⟨i,hi⟩ := hc
  intro he
  have := DFunLike.congr_fun he (Pi.single i (1:ℝ))
  have hb : i ∉ piece g b := by simp [((mem_piece _ _ _).mp hi),h]
  simp [charge,Pi.single_apply,mul_ite,hi,hb,ite_and,← ite_zero_mul] at this
  exact (hx i).ne' this

lemma generic_positive (L : A → (I → ℝ) →ₗ[ℝ] ℝ) (hL : ∀ a, L a ≠ 0) :
    ∃ h : I → ℝ, (∀ i, 0 < h i) ∧ ∀ a, L a h ≠ 0 := by
  let U (a) := LinearMap.ker (L a)
  have le (a) : Module.finrank ℝ (U a) < Module.finrank ℝ (I → ℝ) := by
    have hs := LinearMap.surjective_iff_ne_zero.mpr (hL a)
    have hr := (L a).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_self] at hr
    unfold U
    omega
  have hd : Dense (⋂ a, (↑(U a) : Set (I → ℝ))ᶜ) :=
    dense_iInter_of_isOpen (fun a => (U a).closed_of_finiteDimensional.isOpen_compl)
      (fun a => Tver.dense_outside (U a) (le a))
  have ho : IsOpen {h : I → ℝ | ∀ i, 0 < h i} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (continuous_apply i))
  obtain ⟨h,hh,hp⟩ := hd.exists_mem_open ho ⟨fun _ => (1 : ℝ),fun _ => one_pos⟩
  exact ⟨h,hp,fun a => Set.mem_iInter.mp hh a⟩

end MixTV
end

open Finset
open scoped Classical
noncomputable section
namespace MixTV

open SignedTV

variable {k d : ℕ}

def Wins (P : Config d k) (h : Free d k → ℝ) (g : Painting d k) (c : Col k) :=
  ∀ y : Free d k → ℝ, 0 ≤ y → y ≠ 0 →
    (∀ a b, total (liftPt ∘ P) g y a = total (liftPt ∘ P) g y b) →
    ∀ b, b ≠ c → charge g y b h < charge g y c h

lemma winner (P : Config d k) (hP : ∀ g, calibrated (cloud P g)) :
    ∃ h : Free d k → ℝ, (∀ i, 0 < h i) ∧
      ∀ g, balanced (liftPt ∘ P) g → ∃ c, Wins P h g c := by
  let A := ↥(solutions k (liftPt ∘ P))
  have hb (a : A) := (mem_solutions _ _).mp a.property
  choose x hx hx' using fun a : A => one_ray (hP a.val) (hb a)
  let B := {p : Col k × Col k // p.1 ≠ p.2}
  let L (z : A × B) := charge z.1.val (x z.1) z.2.val.1 - charge z.1.val (x z.1) z.2.val.2
  obtain ⟨h,hp,hh⟩ := generic_positive L (fun z => separate_charge _ (hx z.1) z.2.property
    ((balance_order.mp (hb z.1)).1 _))
  refine ⟨h,hp,fun g hg => ?_⟩
  let a : A := ⟨g,(mem_solutions _ _).mpr hg⟩
  let r (b) := charge g (x a) b h
  obtain ⟨c,_,hc⟩ := exists_max_image univ r univ_nonempty
  refine ⟨c,fun y hy hn he b hbc => ?_⟩
  have hne : r b - r c ≠ 0 := hh (a,⟨(b,c),hbc⟩)
  have hlt := lt_of_le_of_ne (hc b (mem_univ _)) (sub_ne_zero.mp hne)
  obtain ⟨t,ht,rfl⟩ := hx' a y hy hn he
  simpa [r,charge,Finset.mul_sum,mul_assoc] using mul_lt_mul_of_pos_left hlt ht

end MixTV
end

open Finset
open scoped Classical
noncomputable section
namespace MixTV

open SignedTV

variable {s d k : ℕ}

abbrev Full (s d : ℕ) := (Fin s → ℝ) × Hom d
def apex (i : Cell (Fin s) k) : Full s d := (Pi.single i.1 1,0)
def bed (P : Config d k) (h : Free d k → ℝ) (i : Free d k) : Full s d :=
  (fun _ => h i,liftPt (P i))

lemma apex_total (f : Paints (Fin s) k) (x : Cell (Fin s) k → ℝ) (c : Col k) :
    total (apex (d := d)) f x c = (fun j => amp f x j c,0) := by
  apply Prod.ext
  · funext j
    simp only [total,Fintype.sum_prod_type,Prod.fst_sum,apply_ite Prod.fst,Prod.fst_smul,
      apex,Prod.fst_zero,Finset.sum_apply,ite_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    rw [sum_eq_single j]
    · simp [amp]
    · intro l _ hl
      simp [Pi.single_eq_of_ne hl.symm]
    simp
  · simp [total,Prod.snd_sum,apply_ite Prod.snd,apex]

lemma bed_total (P : Config d k) (h : Free d k → ℝ) (g : Painting d k) (y : Free d k → ℝ)
    (c : Col k) : total (bed (s := s) P h) g y c =
      (fun _ => charge g y c h,total (liftPt ∘ P) g y c) := by
  apply Prod.ext
  · funext j
    simp [total,bed,Prod.fst_sum,apply_ite Prod.fst,Finset.sum_apply,ite_apply,charge,piece,
      sum_filter]
  · simp [total,bed,Prod.snd_sum,apply_ite Prod.snd]

lemma vanish {f : Paints (Fin s) k} {x : Cell (Fin s) k → ℝ} (hx : 0 ≤ x)
    (he : ∀ j c b, amp f x j c = amp f x j b) : x = 0 := by
  funext i
  obtain ⟨j,u⟩ := i
  obtain ⟨c,hc⟩ := missing_color f j
  apply le_antisymm _ (hx _)
  have h := single_le_sum (f := fun v => if f (j,v) = f (j,u) then x (j,v) else 0)
    (fun v _ => ite_nonneg (hx _) le_rfl) (mem_univ u)
  rw [if_pos rfl] at h
  exact h.trans_eq ((he j _ c).trans (amp_missing hc x))

end MixTV
end

open Finset
open scoped Classical
noncomputable section
namespace MixTV

open SignedTV

variable {s d k : ℕ}

def plays (f : Paints (Fin s) k) (c : Col k) := ∀ j b, b ≠ c → ∃ u, f (j,u) = b

def extendsOver (P : Config d k) (h : Free d k → ℝ) (g : Painting d k)
    (f : Paints (Fin s) k) :=
  balanced (Sum.elim apex (bed P h)) (Sum.elim f g)

lemma forced {P : Config d k} {h : Free d k → ℝ} {f : Paints (Fin s) k} {g : Painting d k}
    (hb : extendsOver P h g f) :
    balanced (liftPt ∘ P) g ∧ ∀ c, Wins P h g c → plays f c := by
  obtain ⟨w,hw,hn,he⟩ := hb
  let x := w ∘ Sum.inl
  let y := w ∘ Sum.inr
  have hxy : w = Sum.elim x y := by funext i; cases i <;> rfl
  have hx : 0 ≤ x := fun i => hw _
  have hy : 0 ≤ y := fun i => hw _
  have h1 (a b) :
      (fun j => amp f x j a + charge g y a h) = (fun j => amp f x j b + charge g y b h) ∧
      total (liftPt ∘ P) g y a = total (liftPt ∘ P) g y b := by
    have hh := he a b
    rw [hxy,total_sum,total_sum,apex_total,apex_total,bed_total,bed_total] at hh
    exact ⟨congrArg Prod.fst hh,by simpa only [Prod.snd_add,zero_add] using congrArg Prod.snd hh⟩
  have h2 (j a b) : amp f x j a + charge g y a h = amp f x j b + charge g y b h :=
    congrFun (h1 a b).1 j
  have hn' : y ≠ 0 := by
    intro h0
    have hx0 := vanish (f := f) hx (fun j a b => by simpa [h0,charge] using h2 j a b)
    apply hn
    rw [hxy,hx0,h0]
    funext i; cases i <;> rfl
  have ht := fun a b => (h1 a b).2
  refine ⟨⟨y,hy,hn',ht⟩,fun c hc j b hbc => ?_⟩
  by_contra! h0
  have hp : 0 ≤ amp f x j c := sum_nonneg fun u _ => ite_nonneg (hx _) le_rfl
  have hl := hc _ hy hn' ht b hbc
  have hh := h2 j b c
  rw [amp_missing h0] at hh
  linarith

lemma play_repr {f : Paints (Fin s) k} {c : Col k} (hc : plays f c) :
    ∃ e : Perms (Fin s) k, (fun i : Cell (Fin s) k =>
      Equiv.swap c (Fin.last k) (e i.1 i.2).castSucc) = f := by
  let τ := Equiv.swap c (Fin.last k)
  have he (u : Fin k) : τ u.castSucc ≠ c := by
    have h : τ (Fin.last k) = c := Equiv.swap_apply_right c _
    exact fun h' => u.castSucc_ne_last (τ.injective (h'.trans h.symm))
  choose q hq using fun j (u : Fin k) => hc j _ (he u)
  have hi (j) : Function.Injective (q j) := by
    intro u v huv
    exact Fin.castSucc_injective _ (τ.injective (by rw [← hq,← hq,huv]))
  let b (j) := Equiv.ofBijective (q j) (Finite.injective_iff_bijective.mp (hi j))
  refine ⟨fun j => (b j).symm,?_⟩
  funext i
  obtain ⟨j,u⟩ := i
  change τ ((b j).symm u).castSucc = f (j,u)
  rw [← hq]
  exact congrArg (fun v => f (j,v)) ((b j).apply_symm_apply u)

end MixTV
end

open Finset
open scoped Classical
noncomputable section
namespace MixTV

open SignedTV

variable {s d k : ℕ}

lemma cap (s : ℕ) (P : Config d k) (h : Free d k → ℝ)
    (hh : ∀ g, balanced (liftPt ∘ P) g → ∃ c, Wins P h g c) :
    mult k (Sum.elim (apex (s := s) (k := k)) (bed P h)) ≤ k.factorial ^ s * mult k (liftPt ∘ P) := by
  rw [mult_split,mult,solutions,card_filter,Finset.mul_sum]
  apply sum_le_sum
  intro g _
  split_ifs with hg
  · obtain ⟨c,hc⟩ := hh g hg
    let r (e : Perms (Fin s) k) (i : Cell (Fin s) k) :=
      Equiv.swap c (Fin.last k) (e i.1 i.2).castSucc
    apply le_trans (b := (univ.image r).card)
    · apply card_le_card
      intro f hf
      obtain ⟨e,he⟩ := play_repr ((forced (mem_filter.mp hf).2).2 c hc)
      exact mem_image.mpr ⟨e,mem_univ _,he⟩
    apply card_image_le.trans
    simp [Perms,Fintype.card_fun,Fintype.card_perm]
  rw [mul_zero,nonpos_iff_eq_zero,card_eq_zero,filter_eq_empty_iff]
  exact fun f _ hf => hg (forced hf).1

def positiveChart (s d : ℕ) : Full s d →ₗ[ℝ] ℝ where
  toFun x := (∑ j, x.1 j) + x.2.1
  map_add' x y := by simp [sum_add_distrib]; ring
  map_smul' a x := by simp [Finset.mul_sum,mul_add]

lemma realize (s : ℕ) (hk : 0 < k) (P : Config d k) {h : Free d k → ℝ}
    (hp : ∀ i, 0 < h i) :
    ∃ (b : Fin s → Tver.Pt (s+d)) (Q : Free d k → Tver.Pt (s+d)),
      mult k (liftPt ∘ Sum.elim (fun i : Cell (Fin s) k => b i.1) Q) ≤
        mult k (Sum.elim (apex (s := s) (k := k)) (bed P h)) := by
  let v := Sum.elim (apex (s := s) (k := k)) (bed P h)
  have hr : Module.finrank ℝ (Full s d) = s+d+1 := by
    simp [Full,Hom,Tver.Pt,Module.finrank_prod,Module.finrank_pi_fintype]; omega
  have hφ (i) : 0 < positiveChart s d (v i) := by
    cases i with
    | inl i => simp [v,apex,positiveChart,Pi.single_apply]
    | inr i =>
      change 0 < (∑ _ : Fin s, h i) + 1
      exact add_pos_of_nonneg_of_pos (sum_nonneg (fun _ _ => (hp i).le)) one_pos
  obtain ⟨R,L,hL⟩ := affine_chart hr ⟨Sum.inr none⟩ hφ
  let b (j) := R (Sum.inl (j,⟨0,hk⟩))
  let Q := R ∘ Sum.inr
  let W := Sum.elim (fun i : Cell (Fin s) k => b i.1) Q
  have he : L ∘ liftPt ∘ W = fun i => (positiveChart s d (v i))⁻¹ • v i := by
    funext i
    cases i with
    | inl i => exact hL (Sum.inl (i.1,⟨0,hk⟩))
    | inr i => exact hL _
  refine ⟨b,Q,(mult_map k L (liftPt ∘ W)).trans ?_⟩
  rw [he,mult_scale _ _ _ (fun i => inv_pos.mpr (hφ i))]

end MixTV
end

open Finset
open scoped Classical
noncomputable section
namespace MixTV

open SignedTV

variable {k n d a b s : ℕ}

lemma grouped (P : Fin n → Tver.Pt d) (B : Fin (a+2*b) → Tver.Pt d)
    (h : ∀ (j : Fin (a+2*b)) (u : Fin k) (i : Fin n),
      i.val = j.val*k + u.val → P i = B j) : Mixed k a b P := by
  constructor
  · intro t
    let j : Fin (a+2*b) := ⟨t.val,by omega⟩
    exact ⟨B j,fun u _ => h j u _ rfl⟩
  intro t
  let j : Fin (a+2*b) := ⟨a+2*t.val,by omega⟩
  let l : Fin (a+2*b) := ⟨a+2*t.val+1,by omega⟩
  refine ⟨B j,B l - B j,fun v hv => ?_⟩
  by_cases hl : v.val < k
  · refine ⟨0,?_⟩
    rw [zero_smul,add_zero]
    exact h j ⟨v.val,hl⟩ _ rfl
  refine ⟨1,?_⟩
  rw [one_smul,add_sub_cancel]
  exact h l ⟨v.val-k,by omega⟩ _ (by dsimp [l]; rw [Nat.succ_mul (a+2*t.val) k]; omega)

def reassemble (s d : ℕ) (hk : 0 < k) :
    Cell (Fin s) k ⊕ Free d k ≃ Tver.Labels (s+d) (k+1) :=
  ((Equiv.sumCongr finProdFinEquiv (positions d hk)).trans finSumFinEquiv).trans
    (finCongr (by change s*k+(k*(d+1)+1) = k*(s+d+1)+1; ring))

lemma reassemble_head (hk : 0 < k) (j : Fin s) (u : Fin k) :
    (reassemble s d hk (.inl (j,u))).val = j.val*k + u.val := by
  unfold reassemble
  simp [finProdFinEquiv_apply_val,add_comm,mul_comm]

lemma upper_raw (d a b : ℕ) (hk : 0 < k) :
    ∃ P : Tver.Labels (a+2*b+d) (k+1) → Tver.Pt (a+2*b+d), Mixed k a b P ∧
      Tver.countT (k+1) P ≤ k.factorial ^ (a+2*b) * Tver.minimum d (k+1) := by
  let s := a+2*b
  obtain ⟨P,hP,hm⟩ := generic_core d hk
  obtain ⟨h,hp,hh⟩ := winner P hP
  obtain ⟨B,Q,hQ⟩ := realize s hk P hp
  let e := reassemble s d hk
  let V := Sum.elim (fun i : Cell (Fin s) k => B i.1) Q
  refine ⟨V ∘ e.symm,grouped _ B ?_,?_⟩
  · intro j u i hi
    have he : i = e (.inl (j,u)) := Fin.ext (hi.trans (reassemble_head hk j u).symm)
    rw [he,Function.comp_apply,Equiv.symm_apply_apply]
    rfl
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos (k+1))
  rw [← mult_lift,← Function.comp_assoc,mult_reindex]
  refine hQ.trans ((cap s P h hh).trans ((Nat.mul_le_mul_left _ hm).trans ?_))
  exact le_of_eq (mul_left_comm _ _ _)

end MixTV
end

open Finset
open scoped Classical
noncomputable section
namespace MixTV

open SignedTV

variable {k d a b : ℕ}

lemma upper (hk : 0 < k) (hab : a+2*b ≤ d) :
    ∃ P : Tver.Labels d (k+1) → Tver.Pt d, Mixed k a b P ∧
      Tver.countT (k+1) P ≤ k.factorial ^ (a+2*b) * Tver.minimum (d-(a+2*b)) (k+1) := by
  have h := upper_raw (d-(a+2*b)) a b hk
  rw [Nat.add_sub_of_le hab] at h
  exact h

lemma lower_affine (hk : 0 < k) (hab : a+2*b ≤ d)
    {P : Tver.Labels d (k+1) → Tver.Pt d} (h : Mixed k a b P) :
    k.factorial ^ (a+2*b) * Tver.minimum (d-(a+2*b)) (k+1) ≤ Tver.countT (k+1) P := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos (k+1))
  rw [← mult_lift]
  exact lower hk hab rfl (by
    simp [Hom,Tver.Pt,Module.finrank_prod,Module.finrank_pi_fintype,add_comm]) _ h.lift

def mixedMin (d r a b : ℕ) :=
  sInf {m : ℕ | ∃ P : Tver.Labels d r → Tver.Pt d,
    Mixed (r-1) a b P ∧ Tver.countT r P = m}

lemma formula (hk : 0 < k) (hab : a+2*b ≤ d) :
    mixedMin d (k+1) a b = k.factorial ^ (a+2*b) * Tver.minimum (d-a-2*b) (k+1) := by
  have he : d-a-2*b = d-(a+2*b) := by omega
  rw [he]
  obtain ⟨P,hP,hm⟩ := upper hk hab
  let S := {m | ∃ Q : Tver.Labels d (k+1) → Tver.Pt d, Mixed k a b Q ∧ Tver.countT (k+1) Q = m}
  have hi : Tver.countT (k+1) P ∈ S := ⟨P,hP,rfl⟩
  obtain ⟨Q,hQ,h⟩ := Nat.sInf_mem (s := S) ⟨_,hi⟩
  exact le_antisymm ((Nat.sInf_le hi).trans hm) ((lower_affine hk hab hQ).trans_eq h)

lemma simple (hk : 0 < k) (ha : a ≤ d) :
    mixedMin d (k+1) a 0 = k.factorial ^ a * Tver.minimum (d-a) (k+1) := by
  simpa using formula hk (show a+2*0 ≤ d by omega)

lemma dim_three (hk : 0 < k)
    {P : Tver.Labels 3 (k+1) → Tver.Pt 3} (h : Mixed k 0 1 P) :
    k.factorial ^ 3 ≤ Tver.countT (k+1) P := by
  obtain ⟨Q,hQ⟩ := minimizing 1 k
  have h1 : k.factorial ≤ Tver.minimum 1 (k+1) := by
    rw [← hQ]
    exact Tver.on_line (k+1) Q (by omega)
  rw [pow_succ]
  exact (Nat.mul_le_mul_left _ h1).trans (lower_affine hk (by decide) h)

end MixTV
end

theorem Conjectures.SierksmaTverberg.CoincidentAndCollinearReductions : (by
  let TverbergValid :
      (∀ (d r : ℕ), (Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) →
        Finset (Finset (Fin ((r - 1) * (d + 1) + 1))) → Prop) :=
    fun d r P F =>
      F.card = r ∧ (∀ B ∈ F, B.Nonempty) ∧
      (∀ i : Fin ((r - 1) * (d + 1) + 1), ∃! B, B ∈ F ∧ i ∈ B) ∧
      ∃ y : Fin d → ℝ, ∀ B ∈ F, y ∈ convexHull ℝ (P '' (B : Set (Fin ((r - 1) * (d + 1) + 1))))
  let TverbergCount :
      (∀ (d r : ℕ), (Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) → ℕ) :=
    fun d r P =>
      Nat.card {F : Finset (Finset (Fin ((r - 1) * (d + 1) + 1))) // TverbergValid d r P F}
  let TverbergMin : (ℕ → ℕ → ℕ) :=
    fun d r =>
      sInf {m : ℕ | ∃ P : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ), TverbergCount d r P = m}
  let MixedConfig :
      (∀ (d r a b : ℕ), (Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) → Prop) :=
    fun d r a b P =>
      (∀ (t : Fin a), ∃ c : Fin d → ℝ,
        ∀ (u : Fin (r - 1)) (h : t.1 * (r - 1) + u.1 < (r - 1) * (d + 1) + 1),
          P ⟨t.1 * (r - 1) + u.1, h⟩ = c) ∧
      (∀ (s : Fin b), ∃ p0 v0 : Fin d → ℝ,
        ∀ (v : Fin (2 * (r - 1)))
          (h : (a + 2 * s.1) * (r - 1) + v.1 < (r - 1) * (d + 1) + 1),
          ∃ τ : ℝ, P ⟨(a + 2 * s.1) * (r - 1) + v.1, h⟩ = p0 + τ • v0)
  let MixedMin : (ℕ → ℕ → ℕ → ℕ → ℕ) :=
    fun d r a b =>
      sInf {m : ℕ | ∃ P : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ),
        MixedConfig d r a b P ∧ TverbergCount d r P = m}
  exact
    (∀ (d r : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r),
      ∀ (b : Fin (d + 1) → (Fin d → ℝ))
        (p : (Fin d → ℝ) → Fin (d + 1) → ℝ)
        (B : Fin (d + 1) → Fin (r - 1) → (Fin d → ℝ))
        (w : Fin (d + 1) → ℝ),
      AffineIndependent ℝ b →
      (∀ y : Fin d → ℝ, (∑ l : Fin (d + 1), p y l = 1) ∧ ∑ l : Fin (d + 1), p y l • b l = y) →
      (∀ (j : Fin (d + 1)) (u : Fin (r - 1)), 0 < p (B j u) j) →
      (∀ l : Fin (d + 1), 0 < w l) →
      (∀ l : Fin (d + 1),
        ∑ j ∈ Finset.univ.erase l,
          (let g : Option (Fin (r - 1)) → ℝ :=
            Option.elim' 0 (fun u => p (B j u) l / p (B j u) j)
           (Finset.univ.sup' ⟨none, Finset.mem_univ none⟩ g -
            Finset.univ.inf' ⟨none, Finset.mem_univ none⟩ g)) * w j < w l) →
      ∀ x : Fin d → ℝ,
        let P : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ) := fun idx =>
          if h : idx.1 < (r - 1) * (d + 1) then
            B ⟨idx.1 / (r - 1), Nat.div_lt_of_lt_mul h⟩
              ⟨idx.1 % (r - 1), Nat.mod_lt _ (Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le Nat.one_lt_two hr))⟩
          else x
        (r - 1).factorial ^ d ≤ TverbergCount d r P) ∧
    (∀ (d r a b : ℕ), 1 ≤ d → 2 ≤ r → a + 2 * b ≤ d →
      MixedMin d r a b = (r - 1).factorial ^ (a + 2 * b) * TverbergMin (d - a - 2 * b) r) ∧
    (∀ (d r q : ℕ), 1 ≤ d → 2 ≤ r → q ≤ d →
      MixedMin d r q 0 = (r - 1).factorial ^ q * TverbergMin (d - q) r) ∧
    (∀ (r : ℕ), 2 ≤ r →
      ∀ P : Fin ((r - 1) * (3 + 1) + 1) → (Fin 3 → ℝ),
        MixedConfig 3 r 0 1 P → (r - 1).factorial ^ 3 ≤ TverbergCount 3 r P)) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro d (_|k) hd hr b p B w hb hp hd' hw hc x
    · omega
    exact MixTV.contract (k := k) (by omega) b p B w hb hp hd' hw hc x
  · rintro d (_|k) a b hd hr hab
    · omega
    exact MixTV.formula (k := k) (by omega) hab
  · rintro d (_|k) q hd hr hq
    · omega
    exact MixTV.simple (k := k) (by omega) hq
  · rintro (_|k) hr P h
    · omega
    exact MixTV.dim_three (k := k) (by omega) h
