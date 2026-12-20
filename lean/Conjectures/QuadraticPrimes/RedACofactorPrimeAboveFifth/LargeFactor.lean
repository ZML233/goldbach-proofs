import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Coefficients3
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Corners

/- Isolate a factor with label at least 26 and bound the remaining factors by a finite sum. -/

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
namespace Engine
namespace Breeze

open Aero Packed

def sector := cells 26 17 52 3
def residue := cells 27 8 26 3

def chunk (X : ℕ) (U : Parts) := tall X cut U
def powder (X : ℕ) (U : Parts) := low X cut U
def heightD (X : ℕ) (U : Parts) := size X (powder X U) / cut
def listAt (X : ℕ) (U : Parts) := profileKey cell X (chunk X U)

lemma grain_eq : grain cell 3 = cut := by simp [grain,cut,mul_comm]

lemma heightD_nn (X : ℕ) (U : Parts) : 0 ≤ heightD X U := div_nonneg (size_nn ..) cut_pos.le

lemma heightD_eq (X : ℕ) (U : Parts) :
    ((listAt X U).sum:ℝ) + (∑ p ∈ chunk X U, fraction cell X p) + 3 * heightD X U =
      mass X U := by
  have hv := ratio_eq cell (show 0 < 3 by decide) X U
  simpa only [Lift.ratio,grain_eq,Nat.cast_ofNat,listAt,chunk,heightD,powder,mass] using hv

lemma heightD_mass (X : ℕ) (U : Parts) :
    mass X (chunk X U) + 3 * heightD X U = mass X U := by
  rw [←heightD_eq X U,listAt,fraction_sum,mass]
  ring

lemma mass_index (X p : ℕ) : (indexP X p:ℝ) ≤ score X p / cell.val ∧
    score X p / cell.val < indexP X p + 1 :=
  ⟨Nat.floor_le (div_nonneg (score_nn X p) cell.pos.le),Nat.lt_floor_add_one _⟩

lemma list_cells {X : ℕ} {U : Parts} {k m h : ℕ} (hC : h < (m+1)*3)
    (hh : mass X U < (h:ℝ)+1) (hk : ∀ p ∈ U, indexP X p < k) :
    listAt X U ∈ cells k m h 3 := by
  let A := chunk X U
  have h₁ {p : ℕ} (hp : p ∈ A) : 3 ≤ indexP X p := (high_label cell X 3 p).mp
    (by rw [grain_eq];exact (tall_iff.mp hp).2)
  have h₂ : (profileKey cell X A).sum ≤ h := by
    have hh' := (profile_size cell X A).trans
      (div_le_div_of_nonneg_right (Profile.size_le (X := X)
        (show A ⊆ U from filter_subset _ _)) cell.pos.le)
    have hs := hh'.trans_lt hh
    exact Nat.le_of_lt_succ (by exact_mod_cast hs)
  apply mem_cells.mpr
  refine ⟨key_sorted _ _,?_,h₂,?_⟩
  · have hc : A.card*3 ≤ (profileKey cell X A).sum := by
      rw [profileKey,key_sum]
      simpa only [indexP,sum_const,smul_eq_mul] using
        (sum_le_sum (s := A) (fun p hp => h₁ hp))
    change (profileKey cell X A).length ≤ m
    rw [profileKey,key_length]
    omega
  intro j hj
  obtain ⟨p,hp,rfl⟩ := (key_mem _ _ _).mp hj
  exact ⟨h₁ hp,hk p (tall_iff.mp hp).1⟩

lemma sector_mem {X : ℕ} {U : Parts} (hmax : size X U ≤ center)
    (hk : ∀ p ∈ U, indexP X p < 26) : listAt X U ∈ sector := by
  have hv : mass X U ≤ 261/5 := (div_le_iff₀ cell.pos).mpr hmax
  exact list_cells (by decide) (hv.trans_lt (by norm_num)) hk

lemma residue_mem {X b : ℕ} {T : Parts} (hb : Breeze.zone b)
    (ht : inBand (bottom b) (top b) (mass X T)) : listAt X T ∈ residue := by
  have hv := ht.2.trans (zone_bounds hb).2
  refine list_cells (by decide) (hv.trans_lt (by norm_num)) (fun p hp => ?_)
  have hc : score X p ≤ size X T := single_le_sum (fun q _ => score_nn X q) hp
  have hh := (mass_index X p).1.trans ((div_le_div_of_nonneg_right hc cell.pos.le).trans hv)
  exact_mod_cast (hh.trans_lt (show (131:ℝ)/5 < 27 by norm_num))

def coherent (a : Rates) := a.sheets false 0 = a.sheets true 0

def quote (a : Rates) (X : ℕ) (A : Parts) (z : ℝ) (d : Bool) :=
  quoteAt A 5 (a.menu allKeys d X) z

def side (a : Rates) (X : ℕ) (U : Parts) (d : Bool) :=
  mix X d (powder X U) * quote a X (chunk X U) (heightD X U) d

theorem listed_sum {a : Rates} (hc : coherent a) (X : ℕ) (U : Parts) :
    (∑ T ∈ U.powerset, a.listed allKeys X T) =
      side a X U false + side a X U true := by
  have he : a.menu allKeys false X 0 = a.menu allKeys true X 0 := by
    funext T
    simp only [Rates.menu,figure,show a.sheets false 0 = a.sheets true 0 from hc]
  unfold Rates.listed
  rw [together_eval,grain_eq,request_price _ _ _ _ (div_nonneg (size_nn ..) cut_pos.le)
    (div_le_div_of_nonneg_right (small_le X _) cut_pos.le) he]
  rfl

end Breeze
end Engine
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
namespace Engine
namespace Breeze

open Aero Packed

def zeroAt (p : Plane) (L : List ℕ) :=
  decide (p.base = 0) && L.all (fun k => decide (p.slope k = 0))

def vanish (a : Rates) (L : List ℕ) :=
  decide (a.angle L = 0) && (List.range 6).all (fun j =>
    zeroAt (a.sheets false j L) L && zeroAt (a.sheets true j L) L)

def trim (a : Rates) :=
  allKeys.all (fun L => if L.any (fun k => decide (29 ≤ k ∨ 26 ≤ k ∧ 2 ≤ L.length))
    then vanish a L else true)

def shortTop (a : Rates) :=
  [26,27,28,29].all (fun k => decide ((a.sheets false 5 [k]).slope k = 0) &&
    decide ((a.sheets true 5 [k]).slope k = 0))

variable {a : Rates} {X p r k : ℕ} {A : Parts} {L : List ℕ}

lemma shortTop_at (h : shortTop a) (d : Bool) (hk : Breeze.zone k) :
    (a.sheets d 5 [k]).slope k = 0 := by
  have he : k ∈ [26,27,28,29] := by
    obtain ⟨hl,hu⟩ := hk
    interval_cases k <;> simp
  have hv := List.all_eq_true.mp h k he
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hv
  cases d <;> tauto

lemma trim_at (ht : trim a) (hl : L ∈ allKeys)
    (hk : k ∈ L) (h : 29 ≤ k ∨ 26 ≤ k ∧ 2 ≤ L.length) : vanish a L := by
  have hv := List.all_eq_true.mp ht L hl
  have he : L.any (fun k => decide (29 ≤ k ∨ 26 ≤ k ∧ 2 ≤ L.length)) :=
    List.any_eq_true.mpr ⟨k,hk,decide_eq_true h⟩
  simpa only [he,ite_true] using hv

lemma zeroAt_parts {f : Plane} (h : zeroAt f (profileKey cell X A)) :
    f.atParts cell (score X) A = 0 := by
  have hv := h
  rw [zeroAt,Bool.and_eq_true] at hv
  rw [Plane.atParts,affine,of_decide_eq_true hv.1,Int.cast_zero,zero_add]
  apply sum_eq_zero
  intro q hq
  have hz := of_decide_eq_true (List.all_eq_true.mp hv.2 _
    ((key_mem _ _ _).mpr ⟨q,hq,rfl⟩))
  rw [delta,hz,Int.cast_zero,zero_mul]

lemma vanish_at (hv : vanish a (profileKey cell X A)) (hr : r < 6) (d : Bool) :
    a.menu allKeys d X r A = 0 := by
  rw [vanish,Bool.and_eq_true] at hv
  obtain ⟨h₁,h₂⟩ := hv
  have hh := List.all_eq_true.mp h₂ r (List.mem_range.mpr hr)
  rw [Bool.and_eq_true] at hh
  have he : zeroAt (a.sheets d r (profileKey cell X A)) (profileKey cell X A) := by
    cases d
    · exact hh.1
    · exact hh.2
  simp [Rates.menu,figure,zeroAt_parts he,of_decide_eq_true h₁]

lemma menu_vanish (ht : trim a) (hp : p ∈ A)
    (hk : 29 ≤ indexP X p ∨ 26 ≤ indexP X p ∧ 2 ≤ A.card)
    (hr : r < 6) (d : Bool) : a.menu allKeys d X r A = 0 := by
  by_cases h : profileKey cell X A ∈ allKeys
  · have hx : indexP X p ∈ profileKey cell X A := (key_mem _ _ _).mpr ⟨p,hp,rfl⟩
    have he : (profileKey cell X A).length = A.card := key_length _ _
    exact vanish_at (trim_at ht h hx (by rwa [he])) hr d
  simp [Rates.menu,figure,h]

def termAt (a : Rates) (d : Bool) (X : ℕ) (A : Parts) (z : ℝ) :=
  ∑ r ∈ range 6, a.menu allKeys d X r A * z^r

lemma quote_high (ht : trim a) (hp : p ∉ A) (hk : 26 ≤ indexP X p)
    (z : ℝ) (d : Bool) :
    quote a X (insert p A) z d = quote a X A z d + termAt a d X {p} z := by
  change (∑ T ∈ (insert p A).powerset, termAt a d X T z) = _
  rw [sum_powerset_insert hp]
  have hh : (∑ T ∈ A.powerset, termAt a d X (insert p T) z) = termAt a d X {p} z := by
    rw [sum_eq_single_of_mem ∅ (empty_mem_powerset _),insert_empty_eq]
    intro T hT hne
    have hn : p ∉ T := fun h => hp ((mem_powerset.mp hT) h)
    have hc : 2 ≤ (insert p T).card := by
      rw [card_insert_of_notMem hn]
      have := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
      omega
    refine sum_eq_zero fun j hj => ?_
    rw [menu_vanish ht (mem_insert_self ..) (Or.inr ⟨hk,hc⟩) (mem_range.mp hj),zero_mul]
  rw [hh]
  rfl

end Breeze
end Engine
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
namespace Engine
namespace Packed
namespace Island
open Aero Screen

open Breeze

lemma consistent : coherent ledger.rates := by
  funext L
  simp [Register.rates,Register.block]

set_option maxHeartbeats 8000000 in
theorem limited : Breeze.trim ledger.rates := by decide +kernel

theorem no_fifth : shortTop ledger.rates := by decide +kernel

end Island
end Packed
end Engine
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
namespace Engine
namespace Breeze

open Aero Packed

def singleR (a : Rates) (d : Bool) (b : ℕ) (r : ℕ) := a.sheets d r [b]

def soloBase (a : Rates) (d : Bool) (b : ℕ) (z : ℝ) :=
  intercept 5 (singleR a d b) z

def soloSlope (a : Rates) (d : Bool) (b : ℕ) (z : ℝ) :=
  Lift.rate 5 (singleR a d b) b z

variable {X p b : ℕ} {a : Rates}

lemma single_key (X p : ℕ) : profileKey cell X {p} = [indexP X p] := by
  simp [profileKey,key,indexP]

lemma single_member (hb : Breeze.zone b) : [b] ∈ allKeys := by
  unfold allKeys support
  apply mem_cells.mpr
  obtain ⟨hl,hh⟩ := hb
  simp [sorted]
  omega

lemma single_formula (ha : good allKeys a.angle) (hb : Breeze.zone b) (hk : indexP X p = b)
    (d : Bool) (z : ℝ) :
    termAt a d X {p} z =
      soloBase a d b z + soloSlope a d b z * (score X p / cell.val - b) := by
  have hw : a.angle [b] = 0 := by
    by_contra h
    have he := (ha _ (single_member hb)).2 h
    simp at he
  rw [termAt,soloBase,soloSlope,intercept,Lift.rate,sum_mul,←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [Rates.menu,figure,single_key,hk,ite_eq_left (single_member hb),hw,
    Int.cast_zero,neg_zero,zero_mul,ite_self,add_zero,Plane.atParts,affine,
    sum_singleton,delta,←show indexP X p = label cell (score X p) from rfl,singleR]
  ring

lemma single_skip (ht : trim a) (d : Bool) (z : ℝ) :
    soloBase a d 29 z = 0 ∧ soloSlope a d 29 z = 0 := by
  have hv := trim_at ht (single_member (show Breeze.zone 29 from ⟨by decide,le_rfl⟩))
    (List.mem_cons_self) (Or.inl (by decide))
  simp only [vanish,zeroAt,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.mem_range,
    List.mem_singleton] at hv
  have h (j : ℕ) (hj : j ∈ range 6) :
      (a.sheets d j [29]).base = 0 ∧ (a.sheets d j [29]).slope 29 = 0 := by
    have h' := hv.2 j (mem_range.mp hj)
    cases d
    · exact ⟨h'.1.1,h'.1.2 29 rfl⟩
    exact ⟨h'.2.1,h'.2.2 29 rfl⟩
  unfold soloBase soloSlope intercept Lift.rate
  constructor
  · apply sum_eq_zero
    intro j hj
    simp [singleR,(h j hj).1]
  · apply sum_eq_zero
    intro j hj
    simp [singleR,(h j hj).2]

lemma clipped_formula (ht : trim a) (ha : good allKeys a.angle)
    (hk : 26 ≤ indexP X p) (hb : b = min 29 (indexP X p)) (d : Bool) (z : ℝ) :
    termAt a d X {p} z =
      soloBase a d b z + soloSlope a d b z * (score X p / cell.val - b) := by
  by_cases h : 29 ≤ indexP X p
  · rw [hb,min_eq_left h,(single_skip ht d z).1,(single_skip ht d z).2,zero_mul,add_zero]
    refine sum_eq_zero fun j hj => ?_
    rw [menu_vanish ht (mem_singleton_self p) (Or.inl h) (mem_range.mp hj),zero_mul]
  exact single_formula ha ⟨by omega,by omega⟩ (by omega) d z

end Breeze
end Engine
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
namespace Engine
namespace Breeze

open Aero Packed

def bandOf (X p : ℕ) := min 29 (indexP X p)

lemma bandOf_zone {X p : ℕ} (hk : 26 ≤ indexP X p) :
    Breeze.zone (bandOf X p) := ⟨le_min (by decide) hk,min_le_left ..⟩

lemma band_bounds {X b p : ℕ} (hb : b = bandOf X p) :
    (b:ℝ) ≤ score X p / cell.val ∧
      (b ≠ 29 → score X p / cell.val < b + 1) := by
  rw [hb,bandOf]
  obtain ⟨hl,hu⟩ := mass_index X p
  refine ⟨(Nat.cast_le.mpr (min_le_right ..)).trans hl,?_⟩
  intro h
  rw [min_eq_right (show indexP X p ≤ 29 by omega)]
  exact hu

lemma big_score {X p : ℕ} (hk : 26 ≤ indexP X p) :
    cut ≤ score X p ∧ 4/5 < score X p := by
  have hh := (high_label cell X 26 p).mpr hk
  exact ⟨le_trans (by norm_num [grain,cut,cell]) hh,
    lt_of_lt_of_le (by norm_num [grain,cell]) hh⟩

lemma mass_erase {X p : ℕ} {U : Parts} (hp : p ∈ U) :
    score X p / cell.val + mass X (U.erase p) = mass X U := by
  rw [mass,mass,←add_div,size,add_sum_erase _ _ hp]
  rfl

lemma band_cond {X b p : ℕ} {U : Parts} (hp : p ∈ U) (hk : 26 ≤ indexP X p)
    (hb : b = bandOf X p) (hmin : center - slack ≤ size X U)
    (hmax : size X U ≤ center) (hs : score X p ≤ threshold) :
    inBand (bottom b) (top b) (mass X (U.erase p)) := by
  have hh : Breeze.zone b := hb.symm ▸ bandOf_zone hk
  obtain ⟨hl,hu⟩ := band_bounds hb
  have hc : 261/5 - slack/cell.val ≤ mass X U := by
    rw [mass,le_div_iff₀ cell.pos,sub_mul,div_mul_cancel₀ _ cell.pos.ne']
    exact hmin
  have hd : mass X U ≤ 261/5 := (div_le_iff₀ cell.pos).mpr hmax
  constructor
  · by_cases h : b = 29
    · rw [h,show bottom 29 = 138328/10000 by norm_num [bottom,bottomN]]
      have hs' := div_le_div_of_nonneg_right hs cell.pos.le
      have h' : (138328:ℝ)/10000 + threshold/cell.val < 261/5 - slack/cell.val :=
        by norm_num [threshold,cell,slack]
      linarith only [hs',h',hc,mass_erase (X:=X) hp]
    rw [bottom_eq hh h]
    have h' : slack/cell.val ≤ 1/10000 := by norm_num [cell,slack]
    linarith only [hu h,h',hc,mass_erase (X:=X) hp]
  rw [top_eq hh]
  linarith only [hl,hd,mass_erase (X:=X) hp]

lemma band_short {X b : ℕ} {T : Parts} (hb : Breeze.zone b)
    (ht : inBand (bottom b) (top b) (mass X T)) :
    1/4 ≤ size X T ∧ size X T ≤ level ∧ heightD X T ≤ 9 := by
  have hu := ht.2.trans (zone_bounds hb).2
  have hh : 13 ≤ bottom b := by
    obtain ⟨h₁,h₂⟩ := hb
    interval_cases b <;> norm_num [bottom,bottomN]
  have hz := (le_div_iff₀ cell.pos).mp (hh.trans ht.1.le)
  have hy := (div_le_iff₀ cell.pos).mp hu
  exact ⟨le_trans (by norm_num [cell]) hz,hy.trans (by norm_num [cell,level]),
    by linarith only [hu,mass_nn X (chunk X T),heightD_mass X T]⟩

lemma quote_remainder {a : Rates} (ht : trim a) {X p : ℕ} {U : Parts}
    (hp : p ∈ U) (hk : 26 ≤ indexP X p) (d : Bool) (z : ℝ) :
    quote a X (chunk X U) z d = quote a X (chunk X (U.erase p)) z d + termAt a d X {p} z := by
  have hp' : p ∈ tall X cut U := tall_iff.mpr ⟨hp,(big_score hk).1⟩
  have h := quote_high ht (notMem_erase p (tall X cut U)) hk z d
  rw [insert_erase hp'] at h
  rw [chunk,chunk,tall_erase]
  exact h

end Breeze
end Engine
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
namespace Engine
namespace Breeze

open Aero Packed

def plates (a : Rates) (d : Bool) (L : List ℕ) := combined allKeys (a.sheets d) L

def slopeBound (a : Rates) (d : Bool) (V : Support) := envelopeAt allKeys (a.sheets d) 5 53 V

lemma slopeBound_pos (a : Rates) (d : Bool) (V : Support) : 0 < slopeBound a d V :=
  envelopeAt_pos _ _ _ (by norm_num) _

def tolerance (a : Rates) (d : Bool) (V : Support) := cut / slopeBound a d V

lemma tolerance_pos (a : Rates) (d : Bool) (V : Support) : 0 < tolerance a d V :=
  div_pos cut_pos (slopeBound_pos a d V)

lemma coarse_min {X : ℕ} {U : Parts} (h : mix X false (powder X U) ≠ 0) :
    fine ≤ size X (powder X U) :=
  le_of_not_gt fun hh => h (mix_zero hh)

lemma horizon {X : ℕ} {U : Parts} {d : Bool} {y : ℝ}
    (hm : mix X d (powder X U) ≠ 0) (hy : heightD X U ≤ y) (hd : d = false) :
    (86991:ℝ) ≤ (Aero.den:ℝ)*3*y := by
  subst d
  have h' := (div_le_iff₀ cut_pos).mp hy
  have hu := (coarse_min hm).trans h'
  norm_num [fine,cut,cell,Aero.den] at hu ⊢
  linarith only [hu]

variable {V : Support} {a : Rates} {X : ℕ} {U : Parts} {d : Bool}

lemma price_variation (a : Rates) (hl : listAt X U ∈ V)
    (hmin : center - tolerance a d V ≤ size X U) (hmax : size X U ≤ center)
    {y : ℝ} (hy : y = heightD X U + (center-size X U)/cut) (ht : y ≤ 53) :
    priceAt 5 (plates a d (listAt X U)) cell X (chunk X U) (heightD X U) -
      priceAt 5 (plates a d (listAt X U)) cell X (chunk X U) y ≤ 1 := by
  have hxy : heightD X U ≤ y := (le_add_of_nonneg_right
    (div_nonneg (sub_nonneg.mpr hmax) cut_pos.le)).trans hy.ge
  have hv : Lift.modulus 5 53 (plates a d (listAt X U)) (listAt X U) ≤ slopeBound a d V :=
    (single_le_sum (f := fun L => Lift.modulus 5 53 (plates a d L) L)
      (fun _ _ => modulus_nn _ (by norm_num) _ _) (List.mem_toFinset.mpr hl)).trans
        (le_add_of_nonneg_left zero_le_one)
  refine (priceAt_error _ _ _ _ _ (heightD_nn ..) hxy ht).trans
    ((mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hxy)).trans ?_)
  rw [hy,add_sub_cancel_left,←le_div_iff₀ (slopeBound_pos a d V),div_le_iff₀ cut_pos,
    one_div,inv_mul_eq_div]
  exact sub_le_comm.mp hmin

theorem visible_side (ha : good allKeys a.angle) (hv : panorama a V)
    (hl : listAt X U ∈ V) (d : Bool)
    (hmin : center - tolerance a d V ≤ size X U) (hmax : size X U ≤ center) :
    side a X U d ≤ 0 := by
  unfold side
  by_cases hm : mix X d (powder X U) = 0
  · rw [hm,zero_mul]
  refine mul_nonpos_of_nonneg_of_nonpos (mix_bounds ..).1 ?_
  let y := heightD X U + (center-size X U)/cut
  have hxy : heightD X U ≤ y := le_add_of_nonneg_right
    (div_nonneg (sub_nonneg.mpr hmax) cut_pos.le)
  have hy := (heightD_nn ..).trans hxy
  have he : (↑(listAt X U).sum : ℝ) + (∑ q ∈ chunk X U, fraction cell X q) + 3*y =
      Aero.target/(Aero.den:ℝ) := by
    unfold y
    rw [mul_add,← add_assoc,heightD_eq,mass,center,cut]
    norm_num [Aero.target,Aero.den]
    have := cell.pos
    field_simp
    ring
  have ht : y ≤ 53 := by
    have hv : (Aero.target:ℝ)/(Aero.den:ℝ) ≤ 53 := by norm_num [Aero.target,Aero.den]
    linarith only [he,hv,Nat.cast_nonneg (α := ℝ) (listAt X U).sum,hy,
      sum_nonneg (s := chunk X U) (fun p _ => (fraction_range cell X p).1)]
  have hx := bounds (show profileKey cell X (chunk X U) = listAt X U from rfl)
    hy he (horizon hm hxy)
  have h₁ := hv _ hl d cell X (chunk X U) rfl (ha.blade _) y hy he hx.1 hx.2
  have h₂ := price_variation a hl hmin hmax (y := y) rfl ht
  rw [quote,Rates.menu,quoteAt_eq ha]
  unfold plates listAt at h₂
  unfold listAt at h₁
  unfold due
  linarith only [h₁,h₂]

end Breeze
end Engine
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
namespace Engine
namespace Breeze

open Aero Packed

def maximum (a : Rates) : ℝ :=
  1 + ∑ b ∈ range 30, ∑ r ∈ range 6,
    (|((a.sheets false r [b]).slope b:ℝ)| + |((a.sheets true r [b]).slope b:ℝ)|) * 9^r

lemma maximum_pos (a : Rates) : 0 < maximum a := by
  unfold maximum
  positivity

lemma soloBound (a : Rates) (d : Bool) {b : ℕ} (hb : Breeze.zone b)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 9) :
    |soloSlope a d b z| ≤ maximum a := by
  unfold soloSlope Lift.rate
  apply le_trans (abs_sum_le_sum_abs ..)
  rw [maximum]
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun r _ => by positivity)
    (mem_range.mpr (show b < 30 from Nat.lt_succ_of_le hb.2)))
  refine sum_le_sum fun r _ => ?_
  rw [abs_mul,abs_pow,abs_of_nonneg hz]
  refine mul_le_mul ?_ (pow_le_pow_left₀ hz hz' r) (pow_nonneg hz r) (by positivity)
  cases d
  · exact le_add_of_nonneg_right (abs_nonneg _)
  exact le_add_of_nonneg_left (abs_nonneg _)

def room (a : Rates) := cell.val / maximum a

lemma room_pos (a : Rates) : 0 < room a := div_pos cell.pos (maximum_pos a)

lemma term_bound {a : Rates} (ht : trim a) (ha : good allKeys a.angle) {X p b : ℕ}
    {U : Parts} (hp : p ∈ U) (hk : 26 ≤ indexP X p) (hb : b = bandOf X p)
    (hmin : center - room a ≤ size X U) (hmax : size X U ≤ center)
    (d : Bool) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 9) :
    termAt a d X {p} z ≤ 1 + soloBase a d b z + soloSlope a d b z *
      (261/5 - b - mass X (U.erase p)) := by
  have hb' : Breeze.zone b := hb.symm ▸ bandOf_zone hk
  have hc : 0 ≤ 261/5 - mass X U :=
    sub_nonneg.mpr ((div_le_iff₀ cell.pos).mpr hmax)
  have he : (261/5 - mass X U) * maximum a ≤ 1 := by
    rw [←le_div_iff₀ (maximum_pos a),mass,←mul_div_cancel_right₀ (261/5) cell.pos.ne',
      ←sub_div,div_le_iff₀ cell.pos,one_div,inv_mul_eq_div]
    exact sub_le_comm.mp hmin
  have hs := (mul_le_mul_of_nonneg_left
    ((neg_le_abs _).trans (soloBound a d hb' hz hz')) hc).trans he
  rw [clipped_formula ht ha hk hb d z]
  linarith only [hs,congrArg (fun x => x * soloSlope a d b z) (mass_erase (X:=X) hp)]

def interceptB (a : Rates) (d : Bool) (L : List ℕ) (b : ℕ) (z : ℝ) :=
  1 + intercept 5 (plates a d L) z + soloBase a d b z +
    soloSlope a d b z * (261/5 - b - L.sum - 3*z)

def slopeB (a : Rates) (d : Bool) (L : List ℕ) (b : ℕ) (z : ℝ) :=
  fun k => Lift.rate 5 (plates a d L) k z - soloSlope a d b z

def fieldB (a : Rates) := Aero.adjust allKeys a.angle

def fixedPay (a : Rates) (d : Bool) (X : ℕ) (T : Parts) (b : ℕ) :=
  let z := heightD X T
  let L := listAt X T
  pay X (fieldB a) (chunk X T) (interceptB a d L b z) (slopeB a d L b z)

lemma pay_eq {a : Rates} (ha : good allKeys a.angle) (d : Bool) (X : ℕ) (T : Parts) (b : ℕ) :
    fixedPay a d X T b =
    quote a X (chunk X T) (heightD X T) d +
      (1 + soloBase a d b (heightD X T) + soloSlope a d b (heightD X T) *
        (261/5 - b - mass X T)) := by
  rw [quote,Rates.menu,quoteAt_eq ha,←heightD_eq X T]
  simp only [fixedPay,pay,due,fieldB,interceptB,slopeB,listAt,plates,indexP,priceAt,dot,
    sub_mul,sum_sub_distrib,←mul_sum]
  rw [show indexP X = fun p => label cell (score X p) from rfl]
  ring

theorem side_remainder {a : Rates} (ht : trim a) (ha : good allKeys a.angle) {X p b : ℕ}
    {U : Parts} (hp : p ∈ U) (hk : 26 ≤ indexP X p) (hb : b = bandOf X p)
    (hmin : center - room a ≤ size X U) (hmax : size X U ≤ center)
    (hz : heightD X (U.erase p) ≤ 9) (d : Bool) :
    side a X U d ≤ mix X d (powder X (U.erase p)) * fixedPay a d X (U.erase p) b := by
  have he : powder X (U.erase p) = powder X U := low_erase (big_score hk).1 U
  have he' : heightD X (U.erase p) = heightD X U := by rw [heightD,heightD,he]
  rw [side,←he,←he',quote_remainder ht hp hk,pay_eq ha]
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (term_bound ht ha hp hk hb hmin hmax d (heightD_nn ..) hz)) (mix_bounds ..).1

end Breeze
end Engine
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
namespace Engine
namespace Breeze

open Aero Packed

def levelPay (a : Rates) (X : ℕ) (T : Parts) (b : ℕ) (d : Bool) :=
  mix X d (powder X T) * fixedPay a d X T b

def Charged (a : Rates) (H : Plan) :=
  ∀ (X : ℕ) (T : Parts) (b : ℕ), Breeze.zone b → inBand (bottom b) (top b) (mass X T) →
    levelPay a X T b false + levelPay a X T b true ≤ ask (size X T) * H X T

variable {a : Rates} {H : Plan} {X : ℕ} {U : Parts} {V : Support}

def safeguards (a : Rates) (V : Support) (δ : ℝ) :=
  δ ≤ slack ∧ δ ≤ room a ∧ δ ≤ tolerance a false V ∧ δ ≤ tolerance a true V

lemma safeguards_pos (a : Rates) (V : Support) : ∃ δ > 0, safeguards a V δ := by
  let δ := min (min slack (room a)) (min (tolerance a false V) (tolerance a true V))
  have hs : 0 < slack := by norm_num [slack]
  refine ⟨δ,lt_min (lt_min hs (room_pos a)) (lt_min (tolerance_pos ..) (tolerance_pos ..)),?_⟩
  have h₁ : δ ≤ min slack (room a) := min_le_left _ _
  have h₂ : δ ≤ min (tolerance a false V) (tolerance a true V) := min_le_right _ _
  exact ⟨(le_min_iff.mp h₁).1,(le_min_iff.mp h₁).2,le_min_iff.mp h₂⟩

theorem solve_visible (hc : coherent a) (ha : good allKeys a.angle)
    (hv : panorama a V) (hl : listAt X U ∈ V)
    {δ : ℝ} (hδ : safeguards a V δ)
    (hmin : center - δ ≤ size X U) (hmax : size X U ≤ center) :
    (∑ S ∈ U.powerset, a.listed allKeys X S) ≤ 0 := by
  rw [listed_sum hc]
  exact add_nonpos (visible_side ha hv hl false ((sub_le_sub_left hδ.2.2.1 _).trans hmin) hmax)
    (visible_side ha hv hl true ((sub_le_sub_left hδ.2.2.2 _).trans hmin) hmax)

theorem solve_high (hc : coherent a) (ha : good allKeys a.angle) (ht : trim a)
    (hH : Charged a H) {δ : ℝ} (hδ : safeguards a V δ)
    (hmin : center - δ ≤ size X U) (hmax : size X U ≤ center)
    {p : ℕ} (hp : p ∈ U) (hs : score X p ≤ threshold) (hk : 26 ≤ indexP X p) :
    Scope.possible X (wrap H X) U (∑ S ∈ U.powerset, a.listed allKeys X S) := by
  have hb := bandOf_zone hk
  have ht' := band_cond hp hk rfl ((sub_le_sub_left hδ.1 center).trans hmin) hmax hs
  obtain ⟨h₁,h₂,h₃⟩ := band_short hb ht'
  have hd (d : Bool) := side_remainder ht ha hp hk rfl
    ((sub_le_sub_left hδ.2.1 center).trans hmin) hmax h₃ d
  refine .inr ⟨p,hp,(big_score hk).2,h₁,h₂,?_⟩
  rw [wrap,ite_eq_left h₂,listed_sum hc]
  exact (add_le_add (hd false) (hd true)).trans (hH X (U.erase p) _ hb ht')

theorem solve_all (hc : coherent a) (ha : good allKeys a.angle) (ht : trim a)
    (hv : panorama a V) (hv' : ∀ L ∈ sector, L ∈ V)
    (hH : Charged a H) {δ κ : ℝ} (hδ : safeguards a V δ) (hk : 2*κ ≤ δ)
    (X : ℕ) (P : Parts) :
    covered P X center threshold κ (wrap H X) (a.listed allKeys X) := by
  intro U _ hmin hmax hs
  have hmin' := (sub_le_sub_left hk center).trans hmin
  by_cases hl : ∀ p ∈ U, indexP X p < 26
  · exact .inl (solve_visible hc ha hv (hv' _ (sector_mem hmax hl)) hδ hmin' hmax)
  push Not at hl
  obtain ⟨p,hp,h⟩ := hl
  exact solve_high hc ha ht hH hδ hmin' hmax hp (hs _ hp) h

end Breeze
end Engine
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
namespace Engine
namespace Breeze

open Aero Packed

theorem resolve {a : Rates} {V : Support} {v : ℝ}
    (hc : coherent a) (ha : good allKeys a.angle) (ht : trim a)
    (hv : panorama a V) (hv' : ∀ L ∈ sector, L ∈ V)
    (he : Earns 10 slack qcap (a.listed allKeys) v)
    {e : Item} (hp : e.ok) (hpay : Charged a e.use) (hs : e.price < v) :
    Shared.Common 1323 1000 := by
  obtain ⟨δ,hδ,hsafe⟩ := safeguards_pos a V
  let κ := min slack (δ/2)
  have hk : 0 < κ := lt_min (by norm_num [slack]) (half_pos hδ)
  have hk' : 2 * κ ≤ δ := by
    have : κ ≤ δ/2 := min_le_right ..
    linarith only [this]
  have hk'' : κ ≤ slack := min_le_left ..
  have hk₁ : κ ≤ center - 7/4 := hk''.trans (by norm_num [slack,center,cell])
  have hk₂ : 2-center+κ/2 ≤ qcap := by
    norm_num [cell,center,qcap,slack] at hk'' ⊢
    linarith only [hk'']
  obtain ⟨w,hw,hw'⟩ := exists_between hs
  obtain ⟨Z,hZ⟩ := Priced.majorant hp hw
  obtain ⟨C,hC,hb⟩ := rates_bound a allKeys
  have hi := he.density (K := threshold) (show (0:ℝ) < 1 from zero_lt_one) hZ hw'
    (show 7/4 < center by norm_num [center,cell])
    (by norm_num [center,cell]) hk hk₁ hk₂ (by norm_num [qcap]) (by norm_num [slack])
    (by norm_num [slack]) (rates_sep a allKeys) hC hb
    (fun τ _ _ z => Eventually.of_forall fun X => solve_all hc ha ht hv hv' hpay hsafe hk' X _)
  obtain ⟨A,hA,η,hη,hh⟩ := hi
  exact Shared.common_of_density A hA (by norm_num [threshold]) (by decide)
    (by norm_num [threshold]) hη hh

end Breeze
end Engine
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
namespace Engine
namespace Breeze

open Aero Packed

def targetRows : List (ℕ × List ℕ) :=
  [26,27,28,29].flatMap fun b => (cells 27 8 (52-b) 3).map (Prod.mk b)

def rowOK (b : ℕ) (L : List ℕ) :=
  Breeze.zone b ∧ sorted L ∧ L.length ≤ 8 ∧ L.sum ≤ 52-b ∧ ∀ k ∈ L, 3 ≤ k ∧ k < 27

lemma mem_targetRows (b : ℕ) (L : List ℕ) : (b,L) ∈ targetRows ↔ rowOK b L := by
  have he : b ∈ [26,27,28,29] ↔ Breeze.zone b := by
    simp [Breeze.zone];omega
  simp only [targetRows,List.mem_flatMap,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨x,hx,S,hS,rfl,rfl⟩
    exact ⟨he.mp hx,mem_cells.mp hS⟩
  rintro ⟨hb,h⟩
  exact ⟨b,he.mpr hb,L,mem_cells.mpr h,rfl,rfl⟩

lemma targetRow {X b : ℕ} {T : Parts} (hb : Breeze.zone b)
    (ht : inBand (bottom b) (top b) (mass X T)) : (b,listAt X T) ∈ targetRows := by
  obtain ⟨hs,hl,_,hm⟩ := mem_cells.mp (residue_mem hb ht)
  refine (mem_targetRows ..).mpr ⟨hb,hs,hl,?_,hm⟩
  have hv : ((listAt X T).sum:ℝ) ≤ mass X T := (profile_size cell X _).trans
    (div_le_div_of_nonneg_right (Profile.size_le (show chunk X T ⊆ T from filter_subset _ _))
      cell.pos.le)
  have hh := hv.trans (ht.2.trans_eq (top_eq hb))
  have hu : ((listAt X T).sum:ℝ) + b < 53 := by linarith only [hh]
  have ha : (listAt X T).sum + b < 53 := by exact_mod_cast hu
  omega

def samples (a : Rates) (b r : ℕ) (L : List ℕ) (K : Corner) (d : Bool) (z : ℝ) :=
  atCorner r (fieldB a) K (interceptB a d L b z) (slopeB a d L b z)

def countD : ℕ := 3 * grid

def Indexed (a : Rates) (b r : ℕ) (L : List ℕ) (g : Penalty) :=
  Legal r L g ∧ ∀ d K, K ∈ corners r L → ∀ i < lengthD, ∀ z : ℝ,
    (i:ℝ) ≤ z*countD → z*countD ≤ (i:ℝ)+1 → samples a b r L K d z ≤ g d K i

lemma height_interval {X i : ℕ} {T : Parts} (hi : inside i (size X (low X cut T))) :
    (i:ℝ) ≤ heightD X T * countD ∧ heightD X T * countD ≤ (i:ℝ)+1 := by
  have h : heightD X T * countD = mass X (low X cut T) * grid := by
    simp only [heightD,powder,cut,countD,Nat.cast_mul,Nat.cast_ofNat,mass]
    ring
  rw [h]
  have hs := inside_mass hi
  exact ⟨(div_le_iff₀ grid_pos).mp hs.1, (le_div_iff₀ grid_pos).mp hs.2.le⟩

theorem pair_lower {a : Rates} (ha : good allKeys a.angle) {b r X : ℕ} {L : List ℕ}
    {g : Penalty} {T : Parts} (hr : 0 < r) (hg : Indexed a b r L g)
    (hb : Breeze.zone b) (ht : inBand (bottom b) (top b) (mass X T))
    (hl : listAt X T = L) :
    levelPay a X T b false + levelPay a X T b true ≤
      ask (size X T) * (pair b r L g).use X T := by
  obtain ⟨i,hi,hi'⟩ := inside_exists hb ht
  obtain ⟨h₁,h₂⟩ := height_interval hi'
  obtain ⟨hs,_,_,hm⟩ := mem_cells.mp (residue_mem hb ht)
  have hf : Grid.Fits cell (score X) L (tall X cut T) :=
    (fits_iff_key cell _ _ (hl ▸ hs)).mpr hl
  have hh : ∀ k ∈ L, 0 < k := by
    rw [←hl]
    exact fun k hk => (show 0 < 3 by decide).trans_le (hm k hk).1
  have hd (d : Bool) : levelPay a X T b d ≤ ask (size X T) * (invoice b r L g d).use X T := by
    simp only [levelPay,fixedPay,hl]
    exact invoice_lower hb hr hh ht (band_short hb ht).2.1 hi hi' hg.1 hf
      (fieldB a) (ha.blade _) _ _ (fun K hK => hg.2 d K hK i hi _ h₁ h₂)
  simp only [pair,collect,walk_cons,walk_nil,add_zero,mul_add]
  exact add_le_add (hd false) (hd true)

end Breeze
end Engine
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
namespace Engine
namespace Breeze

def derivative (n : ℕ) (x : ℝ) := (n:ℝ) * x^(n-1)
def remainder (n : ℕ) (x t : ℝ) := (x+t)^n - x^n - derivative n x * t

lemma derivative_step (n : ℕ) (x : ℝ) :
    derivative (n+1) x = x^n + x * derivative n x := by
  cases n
  · simp [derivative]
  simp only [derivative,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]
  ring

lemma remainder_step (n : ℕ) (x t : ℝ) :
    remainder (n+1) x t = (x+t) * remainder n x t + derivative n x * t^2 := by
  rw [remainder,remainder,pow_succ,pow_succ,derivative_step]
  ring

lemma remainder_bounds (n : ℕ) {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ remainder n x t ∧ remainder n x t ≤ remainder n x 1 := by
  induction n with
  | zero => simp [remainder,derivative]
  | succ n ih =>
    have hd : 0 ≤ derivative n x := by unfold derivative; positivity
    rw [remainder_step,remainder_step]
    exact ⟨add_nonneg (mul_nonneg (add_nonneg hx ht) ih.1) (mul_nonneg hd (sq_nonneg t)), add_le_add (mul_le_mul (add_le_add le_rfl ht') ih.2 ih.1 (by positivity))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht ht' 2) hd)⟩

def velocity (n i : ℕ) : ℤ := (n:ℤ)*i^(n-1)

def bend (n i : ℕ) : ℤ := ((i:ℤ)+1)^n - (i:ℤ)^n - velocity n i

lemma cast_vel (n i : ℕ) : (velocity n i:ℝ) = derivative n i := by
  unfold velocity derivative
  push_cast
  rfl

lemma cast_bend (n i : ℕ) : (bend n i:ℝ) = remainder n i 1 := by
  simp [bend,cast_vel,remainder]

def clipped (y : ℤ) : ℤ := max y 0

lemma cast_clipped (y : ℤ) : (clipped y:ℝ) = max (y:ℝ) 0 := by simp [clipped]

def initial (y : ℤ) (n i : ℕ) : ℤ := y*(i:ℤ)^n + clipped y * bend n i

lemma initial_le (y : ℤ) (n i : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (y:ℝ)*(i+t)^n ≤ (initial y n i:ℝ) + ((y * velocity n i:ℤ):ℝ)*t := by
  have hh := remainder_bounds n (Nat.cast_nonneg i) ht ht'
  have he := mul_le_mul (le_max_left (y:ℝ) 0) hh.2 hh.1 (le_max_right ..)
  simp only [initial,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast,
    cast_vel,cast_bend,cast_clipped]
  unfold remainder at he ⊢
  linarith only [he]

abbrev Coeffs := ℕ → ℤ

def term0 (Y : Coeffs) (i : ℕ) := ∑ j ∈ range 6, initial (Y j) j i
def term1 (Y : Coeffs) (i : ℕ) := ∑ j ∈ range 6, Y j * velocity j i
def penalty (Y : Coeffs) (i : ℕ) := clipped (term0 Y i + clipped (term1 Y i))

def seriesR (Y : Coeffs) (x : ℝ) := ∑ j ∈ range 6, (Y j:ℝ)*x^j

lemma penalty_nn (Y : Coeffs) (i : ℕ) : 0 ≤ penalty Y i := le_max_right ..

theorem seriesR_le (Y : Coeffs) {i : ℕ} {x : ℝ} (hi : (i:ℝ) ≤ x)
    (hi' : x ≤ (i:ℝ)+1) : seriesR Y x ≤ (penalty Y i:ℝ) := by
  let t := x - i
  have ht : 0 ≤ t := sub_nonneg.mpr hi
  have ht' : t ≤ 1 := by unfold t; linarith only [hi']
  have he := sum_le_sum (s := range 6) (fun j _ => initial_le (Y j) j i ht ht')
  rw [sum_add_distrib,←sum_mul,←Int.cast_sum,←Int.cast_sum,
    show (i:ℝ)+t = x by unfold t;ring] at he
  simp only [penalty,cast_clipped,Int.cast_add,cast_clipped]
  refine le_trans (he.trans ?_) (le_max_left ..)
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right (le_max_left (term1 Y i:ℝ) 0) ht).trans
    (mul_le_of_le_one_right (le_max_right ..) ht'))

end Breeze
end Engine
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
namespace Engine
namespace Breeze

open Packed

def tallyK (f : ℕ → ℤ) (K : Corner) := (K.map fun p => f p.k * (coord p:ℤ)).sum

def pairsK (M : Table) : Corner → ℤ
  | [] => 0
  | p::K => coord p * tallyK (M p.k) K + pairsK M K

lemma tallyK_cast (f : ℕ → ℤ) (K : Corner) :
    (tallyK f K:ℝ) = walk K (fun p => (f p.k:ℝ) * coord p) := by
  induction K with
  | nil => simp [tallyK,walk]
  | cons p K ih =>
    rw [show tallyK f (p::K) = f p.k * (coord p:ℤ) + tallyK f K by simp [tallyK],walk_cons]
    push_cast
    rw [ih]

lemma corner_cast {r : ℕ} (hr : 0 < r) (M : Table) (K : Corner) (c : ℝ) (f : ℕ → ℝ) :
    (r:ℝ)^2 * atCorner r M K c f =
      (r:ℝ)^2 * c + r * walk K (fun p => f p.k * coord p) - pairsK M K := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  induction K generalizing c f with
  | nil => simp [atCorner,walk,pairsK]
  | cons p K ih =>
    have hd (t : ℝ) : walk K (fun q => diminish M f p.k t q.k * coord q) =
        walk K (fun q => f q.k * coord q) + (-t) * (tallyK (M p.k) K:ℝ) := by
      rw [tallyK_cast,←mul_walk,←walk_add]
      refine walk_congr _ fun q _ => ?_
      rw [diminish]
      ring
    rw [atCorner,ih,hd,walk_cons,pairsK,point]
    push_cast
    field_simp
    ring

def bigBase (R S : ℕ → Plane) (b m j : ℕ) : ℤ :=
  5*((R j).base+(S j).base+(if j=0 then 1 else 0)) +
    (261-5*((b:ℤ)+m)) * (S j).slope b -
    (if j=0 then 0 else 15 * (S (j-1)).slope b)

def bigSlope (R S : ℕ → Plane) (b j k : ℕ) := (R j).slope k - (S j).slope b

lemma prev_shift (S : ℕ → Plane) (b : ℕ) (hs : (S 5).slope b = 0) (z : ℝ) :
    (∑ j ∈ range 6, ((if j = 0 then 0 else 15 * (S (j-1)).slope b : ℤ):ℝ) * z^j) =
      15 * z * Lift.rate 5 S b z := by
  unfold Lift.rate
  norm_num [sum_range_succ,hs]
  ring

lemma bigBase_series (R S : ℕ → Plane) (b m : ℕ) (hs : (S 5).slope b = 0) (z : ℝ) :
    seriesR (bigBase R S b m) z =
      5 * (1 + intercept 5 R z + intercept 5 S z +
        Lift.rate 5 S b z * (261/5 - b - m - 3*z)) := by
  have he : (∑ j ∈ range 6, ((if j=0 then 1 else 0:ℤ):ℝ) * z^j) = 1 := by
    norm_num [sum_range_succ]
  have hv := prev_shift S b hs z
  simp only [seriesR,bigBase,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_ofNat,
    Int.cast_natCast,add_mul,sub_mul,mul_assoc,sum_add_distrib,sum_sub_distrib,←mul_sum]
  simp only [mul_assoc] at hv
  unfold intercept Lift.rate at *
  norm_num only [Nat.reduceAdd]
  rw [he,hv]
  ring

lemma bigSlope_series (R S : ℕ → Plane) (b k : ℕ) (z : ℝ) :
    (∑ j ∈ range 6, (bigSlope R S b j k:ℝ)*z^j) =
    Lift.rate 5 R k z - Lift.rate 5 S b z := by
  simp only [bigSlope,Int.cast_sub,sub_mul,sum_sub_distrib]
  rfl

end Breeze
end Engine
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
namespace Engine
namespace Breeze

open Packed

def entry (M : Table) (R S : ℕ → Plane) (b m r : ℕ) (K : Corner) (j : ℕ) : ℤ :=
  (r:ℤ)^2 * bigBase R S b m j + 5*r*tallyK (bigSlope R S b j) K -
    (if j = 0 then 5*pairsK M K else 0)

def scaled (Y : Coeffs) : Coeffs := fun j => Y j * (countD:ℤ)^(5-j)

def keySeries (a : Rates) (b r : ℕ) (L : List ℕ) (K : Corner) (d : Bool) :=
  scaled (entry (fieldB a) (plates a d L) (singleR a d b) b L.sum r K)

def commonScale (r : ℕ) : ℕ := 5*r^2*countD^5

lemma scale_pos {r : ℕ} (hr : 0 < r) : 0 < commonScale r := by
  unfold commonScale countD grid
  positivity

lemma tallyK_series (R S : ℕ → Plane) (b : ℕ) (K : Corner) (z : ℝ) :
    (∑ j ∈ range 6, (tallyK (bigSlope R S b j) K:ℝ)*z^j) =
    walk K (fun p => (Lift.rate 5 R p.k z - Lift.rate 5 S b z) * coord p) := by
  simp only [tallyK_cast,←walk_mul]
  rw [←walk_sum K (range 6) (fun p j => (bigSlope R S b j p.k:ℝ) * coord p * z^j)]
  refine walk_congr _ fun p _ => ?_
  rw [← bigSlope_series, sum_mul]
  exact sum_congr rfl fun _ _ => by ring

lemma entry_series {a : Rates} (ht : shortTop a) {b r : ℕ} (hb : Breeze.zone b) (hr : 0 < r)
    (L : List ℕ) (K : Corner) (d : Bool) (z : ℝ) :
    seriesR (entry (fieldB a) (plates a d L) (singleR a d b) b L.sum r K) z =
      5*(r:ℝ)^2 * samples a b r L K d z := by
  let S := singleR a d b
  let R := plates a d L
  have he : (∑ j ∈ range 6, ((if j = 0 then 5*pairsK (fieldB a) K else 0:ℤ):ℝ)*z^j) =
      5 * (pairsK (fieldB a) K:ℝ) := by
    norm_num [sum_range_succ]
  have hs : (S 5).slope b = 0 := shortTop_at ht d hb
  have hu := bigBase_series R S b L.sum hs z
  have hv := tallyK_series R S b K z
  have hh := corner_cast hr (fieldB a) K (interceptB a d L b z) (slopeB a d L b z)
  unfold seriesR at hu
  simp only [seriesR,entry,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_natCast,
    Int.cast_ofNat,sub_mul,add_mul,mul_assoc,sum_add_distrib,sum_sub_distrib,←mul_sum]
  rw [he,hu,hv,samples,hh]
  unfold R S interceptB slopeB soloBase soloSlope
  ring

lemma seriesR_scaled (Y : Coeffs) (z : ℝ) :
    seriesR (scaled Y) (z*countD) = seriesR Y z * (countD:ℝ)^5 := by
  rw [seriesR,seriesR,sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [scaled,Int.cast_mul,Int.cast_pow,Int.cast_natCast,mul_pow]
  have h := Nat.sub_add_cancel (show j ≤ 5 from Nat.le_of_lt_succ (mem_range.mp hj))
  calc
    _ = (Y j:ℝ)*z^j * ((countD:ℝ)^(5-j) * (countD:ℝ)^j) := by ring
    _ = _ := by rw [←pow_add,h]

lemma sample_eq {a : Rates} (ht : shortTop a) {b r : ℕ} (hb : Breeze.zone b) (hr : 0 < r)
    (L : List ℕ) (K : Corner) (d : Bool) (z : ℝ) :
    seriesR (keySeries a b r L K d) (z*countD) =
      samples a b r L K d z * commonScale r := by
  rw [keySeries,seriesR_scaled,entry_series ht hb hr,commonScale]
  push_cast
  ring

def fees (a : Rates) (b r : ℕ) (L : List ℕ) : Penalty :=
  fun d K i => (penalty (keySeries a b r L K d) i:ℝ) / commonScale r

theorem fees_ok {a : Rates} (ht : shortTop a) {b r : ℕ} (hb : Breeze.zone b) (hr : 0 < r)
    (L : List ℕ) : Indexed a b r L (fees a b r L) := by
  constructor
  · intro d K _ i _
    exact div_nonneg (by exact_mod_cast penalty_nn _ _) (Nat.cast_nonneg _)
  intro d K _ i _ z hz hz'
  rw [fees,le_div_iff₀ (by exact_mod_cast scale_pos hr : (0:ℝ)<commonScale r),
    ←sample_eq ht hb hr]
  exact seriesR_le _ hz hz'

end Breeze
end Engine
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
namespace Engine
namespace Breeze

open Aero Packed

structure Order where
  b : ℕ
  L : List ℕ
  r : ℕ
  deriving DecidableEq

def Order.tag (e : Order) := (e.b,e.L)

def Order.item (a : Rates) (e : Order) := pair e.b e.r e.L (fees a e.b e.r e.L)

def valid (e : Order) := 0 < e.r ∧ e.r ∣ grid ∧ rowOK e.b e.L

def complete (s : List Order) :=
  s.map Order.tag = targetRows ∧ s.all (fun e => decide (0 < e.r) &&
    decide (Nat.mod grid e.r = 0)) = true

def portfolio (a : Rates) (s : List Order) := collect s (Order.item a)

variable {a : Rates} {s : List Order} {e : Order}

lemma complete.valid (hs : complete s) (he : e ∈ s) : Breeze.valid e := by
  have hh := List.all_eq_true.mp hs.2 e he
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
  have hk : (e.b,e.L) ∈ targetRows := by
    rw [←hs.1]
    exact List.mem_map_of_mem he
  exact ⟨hh.1,Nat.dvd_of_mod_eq_zero hh.2,(mem_targetRows ..).mp hk⟩

lemma valid.item (ht : shortTop a) (h : valid e) : (Order.item a e).ok :=
  pair_ok h.2.2.1 h.1 (fees_ok ht h.2.2.1 h.1 e.L).1

theorem priced_portfolio (ht : shortTop a) (hs : complete s) : (portfolio a s).ok :=
  collect_ok _ fun _ he => valid.item ht (hs.valid he)

theorem charged_portfolio (ha : good allKeys a.angle) (ht : shortTop a)
    (hs : complete s) : Charged a (portfolio a s).use := by
  intro X T b hb hT
  have hr := targetRow hb hT
  rw [←hs.1] at hr
  obtain ⟨e,he,h⟩ := List.mem_map.mp hr
  obtain ⟨rfl,hl⟩ := Prod.mk.inj h
  have hv := hs.valid he
  have hi := pair_lower ha hv.1 (fees_ok ht hb hv.1 e.L) hb hT hl.symm
  exact hi.trans (mul_le_mul_of_nonneg_left
    (collect_at (v := Order.item a) (fun _ h => valid.item ht (hs.valid h)) he X T)
    (ask_nn (band_short hb hT).2.1))

end Breeze
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

end Conjectures.QuadraticPrimes.MarkedCofactor

end
