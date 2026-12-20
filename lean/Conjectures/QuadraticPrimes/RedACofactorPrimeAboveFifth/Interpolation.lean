import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.SmallFactors

/- Discretization and interpolation bounds for the small factor moments. -/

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

open Columns.Grid

variable {A T : Parts} {p : ℕ}

lemma top_point (A : Parts) (f : ℕ → ℝ) (l : ℕ) (hl : l < A.card) :
    ∃ T ⊆ A, T.card = l ∧ ∃ p ∈ A \ T,
      (∀ q ∈ T, f p ≤ f q) ∧ (∀ q ∈ A \ T, f q ≤ f p) := by
  have h₀ : (A.powersetCard l).Nonempty := powersetCard_nonempty.mpr hl.le
  obtain ⟨T,hT,hmax⟩ := exists_max_image _ (fun T => ∑ q ∈ T, f q) h₀
  obtain ⟨ht,he⟩ := mem_powersetCard.mp hT
  have h₁ : (A \ T).Nonempty := card_pos.mp (by rw [card_sdiff_of_subset ht,he]; omega)
  obtain ⟨p,hp,hpeak⟩ := exists_max_image _ f h₁
  obtain ⟨hp₁,hp₂⟩ := mem_sdiff.mp hp
  refine ⟨T,ht,he,p,hp,?_,hpeak⟩
  intro q hq
  have hout : p ∉ T.erase q := fun h => hp₂ (mem_erase.mp h).2
  have hi : insert p (T.erase q) ∈ A.powersetCard l :=
    mem_powersetCard.mpr ⟨insert_subset hp₁ ((erase_subset _ _).trans ht),by
      rw [card_insert_of_notMem hout,card_erase_of_mem hq]
      have := card_pos.mpr (show T.Nonempty from ⟨q,hq⟩)
      omega⟩
  have hm := hmax _ hi
  rw [sum_insert hout] at hm
  linarith only [hm,sum_erase_add T f hq]

lemma vertex (A : Parts) (ha : A.Nonempty) (f y : ℕ → ℝ)
    (hy : ∀ q ∈ A, 0 ≤ y q ∧ y q ≤ 1) :
    ∃ T ⊆ A, ∃ p ∈ A \ T, ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧
      (∑ q ∈ A, y q) = T.card + a ∧
      (∑ q ∈ A, f q * y q) ≤ (∑ q ∈ T, f q) + f p * a := by
  let s := ∑ q ∈ A, y q
  let l := min ⌊s⌋₊ (A.card-1)
  have hA := card_pos.mpr ha
  have hl : l < A.card := lt_of_le_of_lt (min_le_right ..) (by omega)
  have hs : 0 ≤ s := sum_nonneg fun q hq => (hy q hq).1
  have hu : s ≤ A.card := by
    have hb := sum_le_sum (s := A) (fun q hq => (hy q hq).2)
    simpa only [sum_const,nsmul_eq_mul,mul_one] using hb
  have h₁ : (l:ℝ) ≤ s :=
    (Nat.cast_le.mpr (min_le_left ..)).trans (Nat.floor_le hs)
  have h₂ : s ≤ (l:ℝ)+1 := by
    rw [show l = min ⌊s⌋₊ (A.card-1) from rfl,Nat.cast_min,Nat.cast_sub (by omega),Nat.cast_one,
      ← min_add_add_right,le_min_iff,sub_add_cancel]
    exact ⟨(Nat.lt_floor_add_one s).le,hu⟩
  obtain ⟨T,ht,he,p,hp,hmin,hmax⟩ := top_point A f l hl
  refine ⟨T,ht,p,hp,s-l,sub_nonneg.mpr h₁,by linarith only [h₂],by rw [he,add_sub_cancel],?_⟩
  have h₃ : (∑ q ∈ A, (f q-f p)*y q) ≤ ∑ q ∈ T, (f q-f p) := by
    rw [← sum_sdiff ht]
    have hx : (∑ q ∈ A \ T, (f q-f p)*y q) ≤ 0 :=
      sum_nonpos fun q hq => mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax q hq))
        (hy q (mem_sdiff.mp hq).1).1
    refine (add_le_of_nonpos_left hx).trans (sum_le_sum ?_)
    exact fun q hq => mul_le_of_le_one_right (sub_nonneg.mpr (hmin q hq)) (hy q (ht hq)).2
  simp only [sub_mul,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,he] at h₃
  unfold s
  linarith only [h₃]

lemma max_bound (f : ℕ → ℝ) (ht : T ⊆ A) (hp : p ∈ A \ T) (t : ℝ) :
    (∑ q ∈ T, f q) ≤ T.card * t + (∑ q ∈ A, max 0 (f q-t)) - max 0 (f p-t) := by
  have hi : insert p T ⊆ A := insert_subset (mem_sdiff.mp hp).1 ht
  have hg := sum_le_sum_of_subset_of_nonneg (f := fun q => max 0 (f q-t)) hi
    (fun _ _ _ => le_max_left ..)
  rw [sum_insert (mem_sdiff.mp hp).2] at hg
  have h := sum_le_sum (s := T) (fun q _ => le_max_right (0:ℝ) (f q-t))
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at h
  linarith only [h,hg]

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift

open Columns.Grid

def blank : Plane := ⟨0,fun _ => 0⟩

def limited (D : Support) (P : Bank) (L : List ℕ) := if L ∈ D then P L else blank

def combined (D : Support) (P : ℕ → Bank) (L : List ℕ) : ℕ → Plane :=
  fun r => combine (limited D (P r)) L

def rate (n : ℕ) (R : ℕ → Plane) (k : ℕ) (z : ℝ) :=
  ∑ r ∈ range (n+1), ((R r).slope k:ℝ)*z^r

def intercept (n : ℕ) (R : ℕ → Plane) (z : ℝ) :=
  ∑ r ∈ range (n+1), ((R r).base:ℝ)*z^r

def priceAt (n : ℕ) (R : ℕ → Plane) (u : UnitLen) (X : ℕ) (A : Parts) (z : ℝ) :=
  intercept n R z + ∑ p ∈ A, rate n R (label u (score X p)) z * fraction u X p

def ratio (u : UnitLen) (j X : ℕ) (U : Parts) :=
  size X (low X (grain u j) U) / grain u j

def invoice (u : UnitLen) (j X n : ℕ) (D : Support) (P : ℕ → Bank) (U : Parts) (z : ℝ) :=
  let A := tall X (grain u j) U
  priceAt n (combined D P (profileKey u X A)) u X A z

lemma column_sum (u : UnitLen) (X : ℕ) (A : Parts) (D : Support) (P : ℕ → Bank) (r : ℕ) :
    (∑ T ∈ A.powerset, menu u X D P r T) =
      (combined D P (profileKey u X A) r).atParts u (score X) A := by
  rw [combined,combine_eval]
  apply sum_congr rfl
  intro T hT
  unfold menu limited
  split
  · rfl
  simp [blank,Plane.atParts,affine,delta]

lemma invoice_sum (u : UnitLen) (j X n : ℕ) (D : Support) (P : ℕ → Bank) (U : Parts) (z : ℝ) :
    invoice u j X n D P U z = ∑ r ∈ range (n+1),
      (∑ T ∈ (tall X (grain u j) U).powerset, menu u X D P r T) * z^r := by
  simp only [invoice,priceAt,intercept,rate,sum_mul]
  rw [sum_comm (s := tall X (grain u j) U),← sum_add_distrib]
  apply sum_congr rfl
  intro r hr
  rw [← sum_mul,column_sum]
  simp only [Plane.atParts,affine,add_mul,sum_mul,delta,fraction]
  congr 1
  exact sum_congr rfl fun p _ => by ring

lemma quote_invoice (u : UnitLen) (j X n : ℕ) (D : Support) (P : ℕ → Bank) (U : Parts) :
    quote u j X n (menu u X D P) U = invoice u j X n D P U (ratio u j X U) := by
  rw [invoice_sum,quote,sum_comm]
  exact sum_congr rfl fun _ _ => (sum_mul ..).symm

lemma ratio_eq (u : UnitLen) {j : ℕ} (hj : 0 < j) (X : ℕ) (U : Parts) :
    ((profileKey u X (tall X (grain u j) U)).sum:ℝ) +
      (∑ p ∈ tall X (grain u j) U, fraction u X p) + j * ratio u j X U =
        size X U / u.val := by
  rw [fraction_sum,ratio,← split_size X (grain u j) U]
  have hu := u.pos
  unfold grain
  field_simp
  ring

lemma ratio_nn (u : UnitLen) (j X : ℕ) (U : Parts) : 0 ≤ ratio u j X U :=
  div_nonneg (size_nn _ _) (mul_nonneg u.pos.le (Nat.cast_nonneg _))

lemma profile_size (u : UnitLen) (X : ℕ) (A : Parts) :
    ((profileKey u X A).sum:ℝ) ≤ size X A / u.val := by
  rw [le_div_iff₀ u.pos,mul_comm]
  exact floor_sum u (fun p _ => score_nn X p)

lemma profile_cells (u : UnitLen) {d j l h X : ℕ} (hu : u.val*d = level)
    (hl : h < (l+1)*j) (A : Parts)
    (ha : ∀ p ∈ A, grain u j ≤ score X p ∧ score X p ≤ level)
    (hs : size X A / u.val ≤ h) :
    profileKey u X A ∈ cells (d+1) l h j := by
  have h₁ {p : ℕ} (hp : p ∈ A) := (high_label u X j p).mp (ha p hp).1
  have h₂ : (profileKey u X A).sum ≤ h := by exact_mod_cast (profile_size u X A).trans hs
  apply mem_cells.mpr
  refine ⟨key_sorted _ _,?_,h₂,?_⟩
  · have hc : A.card*j ≤ (profileKey u X A).sum := by
      rw [profileKey,key_sum]
      simpa only [sum_const,smul_eq_mul] using
        (sum_le_sum (s := A) (fun p hp => h₁ hp))
    rw [profileKey,key_length]
    by_contra! ht
    exact (not_lt.mpr ((Nat.mul_le_mul_right j ht).trans (hc.trans h₂))) hl
  intro k hk
  obtain ⟨p,hp,rfl⟩ := (key_mem _ _ _).mp hk
  refine ⟨h₁ hp,Nat.lt_succ_of_le (Nat.floor_le_of_le ?_)⟩
  exact (div_le_iff₀ u.pos).mpr (by rw [mul_comm,hu]; exact (ha p hp).2)

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift

open Columns.Grid

variable {u : UnitLen} {X i R k : ℕ} {A P : Parts} {L : List ℕ} {w : ℝ}

def tray (u : UnitLen) (X : ℕ) (P : Parts) (L : List ℕ) :=
  P.powerset.filter (fun A => profileKey u X A = L)

def width (R : ℕ) (L : List ℕ) := max 1 (L.length*R)

def lowerEdge (u : UnitLen) (w : ℝ) (L : List ℕ) (i : ℕ) :=
  u.val * (L.sum:ℝ) + (i:ℝ)*w

def Fits (u : UnitLen) (w : ℝ) (L : List ℕ) (i : ℕ) (x : ℝ) :=
  lowerEdge u w L i ≤ x ∧ x < lowerEdge u w L i + w

def sliceAt (u : UnitLen) (X : ℕ) (P : Parts) (w : ℝ) (L : List ℕ) (i : ℕ) :=
  (tray u X P L).filter (fun A => Fits u w L i (size X A))

lemma mem_tray : A ∈ tray u X P L ↔ A ⊆ P ∧ profileKey u X A = L := by
  simp only [tray,mem_filter,mem_powerset]

lemma mem_slice : A ∈ sliceAt u X P w L i ↔ A ∈ tray u X P L ∧ Fits u w L i (size X A) :=
  mem_filter

lemma attain (hw : 0 < w) (hu : u.val = R*w) (hA : profileKey u X A = L) :
    ∃ i ∈ range (width R L), Fits u w L i (size X A) := by
  have h0 : u.val*(L.sum:ℝ) ≤ size X A := by
    rw [←hA]
    exact floor_sum u (fun p _ => score_nn X p)
  have hc : L.length = A.card := by rw [←hA,profileKey,key_length]
  by_cases hn : A.Nonempty
  · have hsum : size X A < u.val*((L.sum:ℝ)+L.length) := by
      have h := sum_lt_sum_of_nonempty hn (fun p _ => (in_label u (score_nn X p)).2)
      rw [hc,← hA,profileKey,key_sum,Nat.cast_sum]
      simp only [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at h
      exact h
    let x := (size X A-u.val*L.sum)/w
    have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr h0) hw.le
    have ht : x < (L.length:ℝ)*R := by
      rw [div_lt_iff₀ hw]
      rw [hu] at hsum ⊢
      linarith only [hsum]
    refine ⟨⌊x⌋₊,mem_range.mpr ((Nat.floor_lt hx).mpr ?_ |>.trans_le (le_max_right _ _)),?_⟩
    · simpa only [Nat.cast_mul] using ht
    have h₁ := (le_div_iff₀ hw).mp (Nat.floor_le hx)
    have h₂ := (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one x)
    unfold Fits lowerEdge
    constructor <;> linarith only [h₁,h₂]
  rw [not_nonempty_iff_eq_empty.mp hn] at hc ⊢
  rw [card_empty] at hc
  rw [List.length_eq_zero_iff.mp hc]
  refine ⟨0,mem_range.mpr (by simp [width]),?_⟩
  simp [Fits,lowerEdge,size,hw]

lemma tray_sum_le (hw : 0 < w) (hu : u.val = R*w) {f : Parts → ℝ} {g : ℕ → ℝ}
    (h : ∀ i ∈ range (width R L), ∀ A ∈ tray u X P L,
      Fits u w L i (size X A) → f A ≤ g i) (hg : ∀ i, 0 ≤ g i) :
    (∑ A ∈ tray u X P L, f A * mon dens A) ≤
      ∑ i ∈ range (width R L), g i * totalD (sliceAt u X P w L i) := by
  simp only [sliceAt,totalD,mul_sum,sum_filter,mul_ite,mul_zero]
  rw [sum_comm (s:=range (width R L))]
  refine sum_le_sum fun A hA => ?_
  obtain ⟨i,hi,hf⟩ := attain hw hu (mem_tray.mp hA).2
  refine le_trans (b:=if Fits u w L i (size X A) then g i * mon dens A else 0)
    (by rw [ite_eq_left hf]; exact mul_le_mul_of_nonneg_right (h i hi A hA hf) (mon_nn dens_nn A)) ?_
  exact single_le_sum (f := fun j => if Fits u w L j (size X A) then g j * mon dens A else 0)
    (fun j _ => ite_nonneg (mul_nonneg (hg j) (mon_nn dens_nn _)) le_rfl) hi

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift

open Columns.Grid

variable {u : UnitLen} {X i R k : ℕ} {A P : Parts} {L : List ℕ} {w : ℝ}

def sources (u : UnitLen) (X : ℕ) (P : Parts) (w : ℝ)
    (k : ℕ) (L : List ℕ) (i : ℕ) (T : Parts) :=
  P.filter fun p => label u (score X p) = k ∧ Fits u w (k::L) i (score X p + size X T)

def heads (u : UnitLen) (X : ℕ) (A : Parts) (k : ℕ) :=
  A.filter fun p => label u (score X p) = k

lemma head_count (hA : profileKey u X A = k :: L) :
    (heads u X A k).card = L.count k + 1 := by
  rw [heads,← key_count (fun p => label u (score X p)) A k]
  change List.count k (profileKey u X A) = _
  rw [hA,List.count_cons_self]

lemma remove_into {p : ℕ} (hA : A ∈ sliceAt u X P w (k::L) i) (hp : p ∈ heads u X A k) :
    A.erase p ∈ tray u X P L ∧ p ∈ sources u X P w k L i (A.erase p) := by
  obtain ⟨ha,hh⟩ := mem_slice.mp hA
  obtain ⟨hs,hl⟩ := mem_tray.mp ha
  obtain ⟨hp,hk⟩ := mem_filter.mp hp
  refine ⟨mem_tray.mpr ⟨(erase_subset _ _).trans hs,?_⟩,mem_filter.mpr ⟨hs hp,hk,?_⟩⟩
  · unfold profileKey at *
    rw [key_erase _ hp,hl,hk,List.erase_cons_head]
  · rw [add_comm,show size X (A.erase p)+score X p=size X A from sum_erase_add _ _ hp]
    exact hh

lemma remove_weight (u : UnitLen) (X : ℕ) (P : Parts) (w : ℝ)
    (k : ℕ) (L : List ℕ) (i p : ℕ) :
    (∑ A ∈ sliceAt u X P w (k::L) i, if p ∈ heads u X A k then mon dens A else 0) ≤
    ∑ T ∈ tray u X P L, if p ∈ sources u X P w k L i T then dens p * mon dens T else 0 := by
  let S := (sliceAt u X P w (k::L) i).filter fun A => p ∈ heads u X A k
  have hh {A : Parts} (hA : A ∈ S) := remove_into (mem_filter.mp hA).1 (mem_filter.mp hA).2
  have hp {A : Parts} (hA : A ∈ S) : p ∈ A := (mem_filter.mp (mem_filter.mp hA).2).1
  have hs : S.image (fun A => A.erase p) ⊆
      (tray u X P L).filter (fun T => p ∈ sources u X P w k L i T) := by
    intro T hT
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hT
    exact mem_filter.mpr (hh hA)
  rw [← sum_filter,← sum_filter]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun T _ _ =>
    mul_nonneg (dens_nn p) (mon_nn dens_nn T)))
  have hi : Set.InjOn (fun A : Parts => A.erase p) S := by
    intro A ha B hb he
    change A.erase p = B.erase p at he
    rw [←insert_erase (hp ha),he,insert_erase (hp hb)]
  rw [sum_image hi]
  exact le_of_eq (sum_congr rfl fun A ha => (mul_prod_erase A dens (hp ha)).symm)

theorem peel (u : UnitLen) (X : ℕ) (P : Parts) (w : ℝ) (k : ℕ) (L : List ℕ) (i : ℕ) :
    ((L.count k:ℝ)+1) * totalD (sliceAt u X P w (k::L) i) ≤
    ∑ T ∈ tray u X P L, (∑ p ∈ sources u X P w k L i T, dens p) * mon dens T := by
  have hp (A : Parts) (ha : A ∈ sliceAt u X P w (k::L) i) :
      ((L.count k:ℝ)+1) * mon dens A =
      ∑ p ∈ P, if p ∈ heads u X A k then mon dens A else 0 := by
    have ht := mem_tray.mp (mem_slice.mp ha).1
    have hc := head_count ht.2
    have hs : heads u X A k ⊆ P := (filter_subset _ _).trans ht.1
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,sum_const,nsmul_eq_mul,hc,
      Nat.cast_succ]
  rw [totalD,mul_sum,sum_congr rfl hp,sum_comm]
  refine (sum_le_sum (s:=P) fun p _ => remove_weight u X P w k L i p).trans ?_
  rw [sum_comm]
  refine le_of_eq (sum_congr rfl fun T _ => ?_)
  have hs : sources u X P w k L i T ⊆ P := filter_subset _ _
  rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,sum_mul]

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift

open Columns.Grid
variable {u : UnitLen} {X k i l R : ℕ} {P T : Parts} {L : List ℕ} {w ε : ℝ}

def mesh (R k i l : ℕ) : ℕ := R*k + (i-l-1)

def toll (R k : ℕ) (w ε : ℝ) (i l : ℕ) :=
  if l ≤ i ∧ i ≤ l+R then (w+3*ε)/((mesh R k i l:ℝ)*w) else 0

lemma toll_nn (R k : ℕ) (hw : 0 ≤ w) (he : 0 ≤ ε) (i l : ℕ) :
    0 ≤ toll R k w ε i l := by
  unfold toll
  split <;> positivity

lemma source_pos (hw : 0 < w) (hu : u.val = R*w) (ht : Fits u w L l (size X T))
    {p : ℕ} (hp : p ∈ sources u X P w k L i T) :
    (l ≤ i ∧ i ≤ l+R) ∧ (mesh R k i l:ℝ)*w ≤ score X p := by
  obtain ⟨_,hk,hx⟩ := mem_filter.mp hp
  obtain ⟨hl,hh⟩ := (is_active u (score_nn X p) k).mpr hk
  simp only [Fits,lowerEdge,List.sum_cons,Nat.cast_add] at hx ht
  rw [hu] at hl hh
  rw [hu] at hx ht
  constructor
  · have h₁ : l < i+1 := by
      have h : (l:ℝ) < i+1 := lt_of_mul_lt_mul_right (by linarith) hw.le
      exact_mod_cast h
    have h₂ : i < l+R+1 := by
      have h : (i:ℝ) < l+R+1 := lt_of_mul_lt_mul_right (by linarith) hw.le
      exact_mod_cast h
    omega
  rw [mesh,Nat.cast_add,Nat.cast_mul]
  by_cases h : l+1 ≤ i
  · rw [Nat.sub_sub,Nat.cast_sub h,Nat.cast_add,Nat.cast_one]
    linarith
  rw [show i-l-1=0 by omega,Nat.cast_zero]
  linarith only [hl]

lemma source_interval (hn : Narrow X P ε) (hw : 0 < w) (he : 0 ≤ ε)
    (hu : u.val*(k+1) ≤ 1) (T : Parts) (L : List ℕ) (i : ℕ) :
    ∑ p ∈ sources u X P w k L i T, wt X p ≤ w+3*ε := by
  let a := lowerEdge u w (k::L) i - size X T
  let b := min (a+w) (u.val*(k+1))
  have hsub : sources u X P w k L i T ⊆ Sift.gate X P a b := by
    intro p hp
    obtain ⟨hp,hk,hx⟩ := mem_filter.mp hp
    obtain ⟨hl,hh⟩ := hx
    exact gate_mem.mpr ⟨hp,by unfold a; linarith only [hl],
      lt_min (by unfold a; linarith only [hh]) ((is_active u (score_nn X p) k).mpr hk).2⟩
  rcases (sources u X P w k L i T).eq_empty_or_nonempty with hem|⟨p,hp⟩
  · rw [hem,sum_empty]; positivity
  have ht := gate_mem.mp (hsub hp)
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => wt_nn X p)).trans
    ((hn a b (ht.2.1.trans ht.2.2.le) ((min_le_right ..).trans hu)).trans ?_)
  linarith only [show b ≤ a+w from min_le_left ..]

theorem source_bound (hn : Narrow X P ε) (hw : 0 < w) (he : 0 ≤ ε) (hk : 0 < k)
    (hu : u.val = R*w) (hr : 0 < R) (hv : u.val*(k+1) ≤ 1)
    (ht : Fits u w L l (size X T)) (i : ℕ) :
    ∑ p ∈ sources u X P w k L i T, dens p ≤ toll R k w ε i l := by
  rcases (sources u X P w k L i T).eq_empty_or_nonempty with hem|⟨p,hp⟩
  · rw [hem,sum_empty]
    exact toll_nn _ _ hw.le he _ _
  have hm : 0 < mesh R k i l := by unfold mesh; positivity
  rw [toll,ite_eq_left (source_pos hw hu ht hp).1,le_div_iff₀ (by positivity),
    mul_comm,mul_sum]
  refine le_trans (sum_le_sum ?_) (source_interval hn hw he hv T L i)
  exact fun q hq => mul_le_mul_of_nonneg_right (source_pos hw hu ht hq).2 (dens_nn q)

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift

open Columns.Grid

variable {u : UnitLen} {X R : ℕ} {P : Parts} {w ε : ℝ} {L : List ℕ}

def MacroBound (u : UnitLen) (R : ℕ) (w ε : ℝ) (B : List ℕ → ℕ → ℝ) : List ℕ → Prop
  | [] => 1 ≤ B [] 0
  | k :: L =>
    0 < k ∧ u.val*(k+1) ≤ 1 ∧ MacroBound u R w ε B L ∧
    ∀ i ∈ range (width R (k::L)),
      (∑ l ∈ range (width R L), toll R k w ε i l * B L l) ≤
        ((L.count k:ℝ)+1) * B (k::L) i

lemma slice_nil (u : UnitLen) (X : ℕ) (P : Parts) (w : ℝ) (i : ℕ) :
    totalD (sliceAt u X P w [] i) ≤ 1 := by
  have hs : sliceAt u X P w [] i ⊆ ({∅} : Finset Parts) := by
    intro A hA
    have h := (mem_tray.mp (mem_slice.mp hA).1).2
    have hh : A.card=0 := by
      rw [← key_length (fun p => label u (score X p)) A]
      change (profileKey u X A).length = 0
      rw [h,List.length_nil]
    exact mem_singleton.mpr (card_eq_zero.mp hh)
  exact (totalD_mono hs).trans (by simp [totalD,mon])

theorem wide_mass (hn : Narrow X P ε) (hw : 0 < w) (he : 0 ≤ ε)
    (hu : u.val = R*w) (hr : 0 < R)
    {B : List ℕ → ℕ → ℝ} (hb : MacroBound u R w ε B L) :
    ∀ i ∈ range (width R L), totalD (sliceAt u X P w L i) ≤ B L i := by
  induction L with
  | nil =>
    intro i hi
    rw [show i=0 by simpa [width] using hi]
    exact (slice_nil ..).trans hb
  | cons k L ih =>
    obtain ⟨hk,hv,hb',ht⟩ := hb
    intro i hi
    apply le_of_mul_le_mul_left _ (show 0 < (L.count k:ℝ)+1 by positivity)
    refine (peel u X P w k L i).trans ?_
    refine (tray_sum_le hw hu (g:=toll R k w ε i)
      (fun _ _ _ _ h => source_bound hn hw he hk hu hr hv h i)
      (toll_nn R k hw.le he i)).trans ?_
    exact (sum_le_sum fun l hl => mul_le_mul_of_nonneg_left (ih hb' l hl)
      (toll_nn R k hw.le he i l)).trans (ht i hi)

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift

open Columns.Grid

def amplitude (p : Plane) (L : List ℕ) : ℝ :=
  |(p.base:ℝ)| + (L.map fun k => |(p.slope k:ℝ)|).sum

lemma amplitude_nn (p : Plane) (L : List ℕ) : 0 ≤ amplitude p L := by
  refine add_nonneg (abs_nonneg _) (List.sum_nonneg ?_)
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact abs_nonneg _

lemma amplitude_bound (p : Plane) (u : UnitLen) (X : ℕ) (A : Parts) :
    |p.atParts u (score X) A| ≤ amplitude p (profileKey u X A) := by
  rw [amplitude,profileKey,key_map,Plane.atParts,affine]
  refine (abs_add_le ..).trans (add_le_add le_rfl ((abs_sum_le_sum_abs ..).trans ?_))
  apply sum_le_sum
  intro q hq
  change |(p.slope (label u (score X q)):ℝ)*fraction u X q| ≤ _
  rw [abs_mul,abs_of_nonneg (fraction_range u X q).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (fraction_range u X q).2

def modulusP (t : ℝ) : ℕ → ℝ
  | 0 => 0
  | r+1 => t^r + t * modulusP t r

lemma modulusP_nn {t : ℝ} (ht : 0 ≤ t) (r : ℕ) : 0 ≤ modulusP t r := by
  induction r with
  | zero => exact le_rfl
  | succ r ih => rw [modulusP]; positivity

lemma pow_error {x y t : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (ht : y ≤ t) (r : ℕ) :
    |x^r-y^r| ≤ (y-x)*modulusP t r := by
  have hy := hx.trans hxy
  have h := hy.trans ht
  induction r with
  | zero => simp [modulusP]
  | succ r ih =>
    rw [show x^(r+1)-y^(r+1) = (x-y)*y^r + x*(x^r-y^r) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonpos (sub_nonpos.mpr hxy),abs_of_nonneg hx,
      abs_of_nonneg (pow_nonneg hy _),neg_sub,modulusP,mul_add,mul_left_comm (y-x) t]
    exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy ht r)
      (sub_nonneg.mpr hxy)) (mul_le_mul (hxy.trans ht) ih (abs_nonneg _) h)

def modulus (n : ℕ) (t : ℝ) (R : ℕ → Plane) (L : List ℕ) :=
  ∑ r ∈ range (n+1), amplitude (R r) L * modulusP t r

lemma modulus_nn (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (R : ℕ → Plane) (L : List ℕ) :
    0 ≤ modulus n t R L :=
  sum_nonneg fun _ _ => mul_nonneg (amplitude_nn ..) (modulusP_nn ht _)

lemma priceAt_sum (n : ℕ) (R : ℕ → Plane) (u : UnitLen) (X : ℕ) (A : Parts) (z : ℝ) :
    priceAt n R u X A z = ∑ r ∈ range (n+1), (R r).atParts u (score X) A * z^r := by
  simp only [priceAt,intercept,rate,sum_mul]
  rw [sum_comm (s := A),← sum_add_distrib]
  apply sum_congr rfl
  intro r hr
  simp only [Plane.atParts,affine,add_mul,sum_mul,delta,fraction]
  congr 1
  exact sum_congr rfl fun p _ => by ring

lemma priceAt_error (n : ℕ) (R : ℕ → Plane) (u : UnitLen) (X : ℕ) (A : Parts)
    {x y t : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (ht : y ≤ t) :
    priceAt n R u X A x - priceAt n R u X A y ≤ (y-x)*modulus n t R (profileKey u X A) := by
  rw [priceAt_sum,priceAt_sum,← sum_sub_distrib,modulus,mul_sum]
  apply sum_le_sum
  intro r hr
  rw [← mul_sub,mul_left_comm]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul (amplitude_bound _ _ _ _) (pow_error hx hxy ht r) (abs_nonneg _) (amplitude_nn ..)

def envelopeAt (D : Support) (P : ℕ → Bank) (n : ℕ) (t : ℝ) (Ls : Support) :=
  1 + ∑ L ∈ Ls.toFinset, modulus n t (combined D P L) L

lemma envelopeAt_pos (D : Support) (P : ℕ → Bank) (n : ℕ) {t : ℝ}
    (ht : 0 ≤ t) (Ls : Support) : 0 < envelopeAt D P n t Ls := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => modulus_nn _ ht _ _)

def Strict (n j : ℕ) (t : ℝ) (L : List ℕ) (R : ℕ → Plane) :=
  ∀ (u : UnitLen) (X : ℕ) (A : Parts), profileKey u X A = L →
    ∀ z : ℝ, 0 ≤ z → L.sum + (∑ q ∈ A, fraction u X q) + j*z = t →
      priceAt n R u X A z ≤ -1

theorem near (D : Support) (P : ℕ → Bank) (n : ℕ) {u : UnitLen} {j d h l : ℕ} {t : ℝ}
    (hu : u.val*d = level) (hj : 0 < j) (ht : 0 ≤ t) (ht' : t ≤ h) (hl : h < (l+1)*j)
    (hs : ∀ L ∈ cells (d+1) l h j, Strict n j t L (combined D P L)) :
    ∃ η : ℝ, 0 < η ∧ ∀ X U, u.val*t-η ≤ size X U → size X U ≤ u.val*t →
      (∀ q ∈ U, score X q ≤ level) → quote u j X n (menu u X D P) U ≤ 0 := by
  let Ls := cells (d+1) l h j
  let B := envelopeAt D P n t Ls
  have hB : 0 < B := envelopeAt_pos _ _ _ ht _
  have he := grain_pos u hj
  refine ⟨grain u j / B, div_pos he hB,?_⟩
  intro X U hmin hmax hall
  let A := tall X (grain u j) U
  let L := profileKey u X A
  let R := combined D P L
  have ha : A ⊆ U := filter_subset _ _
  have hk : size X U/u.val ≤ t := (div_le_iff₀ u.pos).mpr (by rw [mul_comm]; exact hmax)
  have hL : L ∈ Ls := profile_cells u hu hl A
    (fun p hp => ⟨(tall_iff.mp hp).2,hall p (ha hp)⟩)
    ((div_le_div_of_nonneg_right (size_le ha) u.pos.le).trans (hk.trans ht'))
  let x := ratio u j X U
  let y := x + (u.val*t - size X U)/grain u j
  have hx : 0 ≤ x := ratio_nn ..
  have hxy : x ≤ y := le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hmax) he.le)
  have hy := hx.trans hxy
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hz : (L.sum:ℝ) + (∑ p ∈ A, fraction u X p) + j*y = t := by
    change _ + _ + (j:ℝ)*(ratio u j X U + _) = _
    rw [mul_add,← add_assoc,ratio_eq u hj X U]
    have := u.pos
    unfold grain
    field_simp
    ring
  have ht'' : y ≤ t := by
    linarith only [hz,Nat.cast_nonneg (α := ℝ) L.sum,
      sum_nonneg (s := A) (fun p _ => (fraction_range u X p).1),mul_le_mul_of_nonneg_right hj' hy]
  have hm : modulus n t R L ≤ B := by
    exact (single_le_sum (f := fun L => modulus n t (combined D P L) L)
      (fun _ _ => modulus_nn _ ht _ _) (List.mem_toFinset.mpr hL)).trans
        (le_add_of_nonneg_left zero_le_one)
  have hy' : (y-x)*B ≤ 1 := by
    have hcost : u.val*t - size X U ≤ grain u j / B := by linarith only [hmin]
    rw [show y-x = (u.val*t - size X U)/grain u j by unfold y; ring, ← le_div_iff₀ hB,
      div_le_iff₀ he,one_div,inv_mul_eq_div]
    exact hcost
  have hinc := (priceAt_error n R u X A hx hxy ht'').trans
    ((mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hxy)).trans hy')
  have hs' : priceAt n R u X A y ≤ -1 := hs L hL u X A rfl y hy hz
  rw [quote_invoice]
  change priceAt n R u X A x ≤ 0
  linarith only [hinc,hs']

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift

open Columns.Grid

def comb (l b : ℤ) (v : ℕ → ℤ) : ℕ → ℤ
  | 0 => l * v 0
  | k+1 => l * v (k+1) + b * v k

def homogeneous (n : ℕ) (v : ℕ → ℤ) (x y : ℝ) :=
  ∑ k ∈ range (n+1), (v k:ℝ) * x^(n-k) * y^k

lemma homogeneous_comb (l b : ℤ) (n : ℕ) (v : ℕ → ℤ) (x y : ℝ)
    (hv : v (n+1) = 0) :
    homogeneous (n+1) (comb l b v) x y =
    (l*x+b*y)*homogeneous n v x y := by
  unfold homogeneous
  rw [add_mul,mul_sum,mul_sum]
  have hp : (∑ k ∈ range (n+1), l*x*((v k:ℝ)*x^(n-k)*y^k)) =
      ∑ k ∈ range (n+2), (l:ℝ) * v k * x^(n+1-k) * y^k := by
    rw [sum_range_succ _ (n+1),hv,Int.cast_zero,mul_zero,zero_mul,zero_mul,add_zero]
    refine sum_congr rfl fun k hk => ?_
    rw [show n+1-k=n-k+1 by have := mem_range.mp hk; omega,pow_succ]
    ring
  rw [hp, sum_range_succ' _ (n+1),sum_range_succ' (fun k => (l:ℝ) * v k * x^(n+1-k) * y^k) (n+1)]
  simp only [comb,Int.cast_mul,Int.cast_add,add_mul,Nat.add_sub_add_right,
    sum_add_distrib,pow_succ]
  have hb : (∑ k ∈ range (n+1), (b:ℝ) * v k * x^(n-k) * (y^k*y)) =
      ∑ k ∈ range (n+1), (b:ℝ)*y*((v k:ℝ)*x^(n-k)*y^k) := by
    exact sum_congr rfl fun k _ => by ring
  rw [hb,add_right_comm]

def runComb (l b : ℤ) : ℕ → (ℕ → ℤ) → (ℕ → ℤ)
  | 0, v => v
  | n+1, v => comb l b (runComb l b n v)

lemma runComb_zero (l b : ℤ) {n : ℕ} {v : ℕ → ℤ} (hv : ∀ k > n, v k = 0)
    (r : ℕ) : ∀ k > n+r, runComb l b r v k = 0 := by
  induction r with
  | zero => exact hv
  | succ r ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ k =>
      rw [runComb,comb,ih _ (by omega),ih _ (by omega)]
      ring

lemma homogeneous_run (l b : ℤ) {n : ℕ} {v : ℕ → ℤ} (hv : ∀ k > n, v k = 0)
    (r : ℕ) (x y : ℝ) :
    homogeneous (n+r) (runComb l b r v) x y =
    (l*x+b*y)^r * homogeneous n v x y := by
  induction r with
  | zero => simp [runComb]
  | succ r ih =>
    rw [runComb,←Nat.add_assoc,homogeneous_comb _ _ _ _ _ _
      (runComb_zero l b hv r _ (by omega)),ih,pow_succ]
    ring

def initCoeff (k : ℕ) : ℤ := if k = 0 then 1 else 0

lemma init_zero : ∀ k > 0, initCoeff k = 0 := by intro k hk; simp [initCoeff,hk.ne']

def coeff (n r : ℕ) (P l b c e : ℤ) :=
  comb c e (runComb P P (n-r) (runComb l b r initCoeff))

theorem homogeneous_coeff {n r : ℕ} (hr : r ≤ n) (P l b c e : ℤ) (x y z a : ℝ)
    (hz : (l:ℝ)*x+b*y=P*z) (ha : (c:ℝ)*x+e*y=P*a) (hxy : x+y=1) :
    homogeneous (n+1) (coeff n r P l b c e) x y = (P:ℝ)^(n+1)*a*z^r := by
  have h₁ := runComb_zero l b init_zero r
  have h₂ := runComb_zero P P h₁ (n-r)
  have h₃ := homogeneous_run P P h₁ (n-r) x y
  rw [show 0+r+(n-r)=n by omega] at h₂ h₃
  have h₄ : homogeneous 0 initCoeff x y = 1 := by simp [homogeneous,initCoeff]
  rw [coeff,homogeneous_comb _ _ _ _ _ _ (h₂ _ (by omega)),h₃,
    homogeneous_run l b init_zero,h₄,hz,ha,←mul_add,hxy,mul_one,mul_pow,
    mul_one,pow_succ]
  conv => rhs; rw [←Nat.sub_add_cancel hr,pow_add]
  ring

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift

open Columns.Grid

def project (n : ℕ) (P l b c e : ℤ) (f : ℕ → ℤ) (k : ℕ) : ℤ :=
  ((List.range (n+1)).map fun r => f r * coeff n r P l b c e k).sum

lemma map_sum_eq (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ k ∈ range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,ih,sum_range_succ]

lemma homogeneous_project (n : ℕ) (P l b c e : ℤ) (x y z a : ℝ) (f : ℕ → ℤ)
    (hz : (l:ℝ)*x+b*y=P*z) (ha : (c:ℝ)*x+e*y=P*a) (hxy : x+y=1) :
    homogeneous (n+1) (project n P l b c e f) x y =
      (P:ℝ)^(n+1)*a*(∑ r ∈ range (n+1), (f r:ℝ)*z^r) := by
  unfold homogeneous project
  simp only [map_sum_eq,
    Int.cast_sum,Int.cast_mul,sum_mul]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun r hr => ?_
  have h := homogeneous_coeff (Nat.lt_succ_iff.mp (mem_range.mp hr)) P l b c e x y z a hz ha hxy
  unfold homogeneous at h
  rw [show (P:ℝ)^(n+1)*a*((f r:ℝ)*z^r) =
    (f r:ℝ)*((P:ℝ)^(n+1)*a*z^r) by ring,← h,mul_sum]
  exact sum_congr rfl fun k _ => by ring

lemma homogeneous_add (n : ℕ) (f g : ℕ → ℤ) (x y : ℝ) :
    homogeneous n (fun k => f k + g k) x y =
    homogeneous n f x y + homogeneous n g x y := by
  simp only [homogeneous,Int.cast_add,add_mul,sum_add_distrib]

lemma homogeneous_sum (n : ℕ) (A : Parts) (f : ℕ → ℕ → ℤ) (x y : ℝ) :
    homogeneous n (fun k => ∑ p ∈ A, f p k) x y =
    ∑ p ∈ A, homogeneous n (f p) x y := by
  simp only [homogeneous,Int.cast_sum,sum_mul]
  rw [sum_comm]

lemma homogeneous_nonpos {n : ℕ} {f : ℕ → ℤ} {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hf : ∀ k ≤ n, f k ≤ 0) :
    homogeneous n f x y ≤ 0 := by
  refine sum_nonpos fun k hk => mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg ?_ (by positivity)) (by positivity)
  exact Int.cast_nonpos.mpr (hf k (Nat.lt_succ_iff.mp (mem_range.mp hk)))

def gate (n : ℕ) (P l b : ℤ) (R : ℕ → Plane) (k : ℕ) : ℤ :=
  project n P l b P P (fun r => (R r).base) k + coeff n 0 P l b P P k

def along (n : ℕ) (P l b c e : ℤ) (R : ℕ → Plane) (i : ℕ) :=
  project n P l b c e (fun r => (R r).slope i)

def atVertex (n : ℕ) (P l b c e : ℤ) (R : ℕ → Plane)
    (f : ℕ → ℕ) (T : Parts) (p k : ℕ) :=
  gate n P l b R k + (∑ q ∈ T, along n P l b P P R (f q) k) +
    along n P l b c e R (f p) k

lemma vertex_nonpos {n : ℕ} {P l b c e : ℤ} {x y z a : ℝ} {R : ℕ → Plane}
    (f : ℕ → ℕ) (T : Parts) (p : ℕ) (hP : 0 < P) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : (l:ℝ)*x+b*y=P*z) (ha : (c:ℝ)*x+e*y=P*a) (hxy : x+y=1)
    (hf : ∀ k ≤ n+1, atVertex n P l b c e R f T p k ≤ 0) :
    intercept n R z + (∑ q ∈ T, rate n R (f q) z) + rate n R (f p) z * a ≤ -1 := by
  have h0 : (P:ℝ)*x+P*y=P*(1:ℝ) := by rw [←mul_add,hxy]
  have h := homogeneous_nonpos hx hy hf
  unfold atVertex gate along at h
  rw [homogeneous_add,homogeneous_add,homogeneous_add,homogeneous_sum,
    homogeneous_project _ _ _ _ _ _ _ _ _ _ _ hz h0 hxy,
    homogeneous_coeff (Nat.zero_le n) _ _ _ _ _ _ _ _ _ hz h0 hxy,
    homogeneous_project _ _ _ _ _ _ _ _ _ _ _ hz ha hxy] at h
  simp only [homogeneous_project _ _ _ _ _ _ _ _ _ _ _ hz h0 hxy,←mul_sum,
    mul_one,pow_zero] at h
  have hr : (0:ℝ) < P := by exact_mod_cast hP
  apply le_of_mul_le_mul_left _ (pow_pos hr (n+1))
  unfold intercept rate
  linarith only [h]

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift

open Columns.Grid

def pivot (L : List ℕ) (m : ℕ) (b : ℕ → ℤ) :=
  ((L.map b).insertionSort (fun a d => d ≤ a))[m]?.getD 0

def corner (L : List ℕ) (m : ℕ) (c : ℤ) (b e : ℕ → ℤ) :=
  let t := pivot L m b
  let f := fun i => max 0 (b i - t)
  let a := c + m * t + (L.map f).sum
  L.all fun i => decide (a + e i ≤ f i)

theorem corner_sound {A T : Parts} {p : ℕ} (f : ℕ → ℕ)
    (ht : T ⊆ A) (hp : p ∈ A \ T) {c : ℤ} {b e : ℕ → ℤ}
    (h : corner (key f A) T.card c b e) :
    c + (∑ q ∈ T, b (f q)) + e (f p) ≤ 0 := by
  let t := pivot (key f A) T.card b
  have hi := (key_mem f A (f p)).mpr ⟨p,(mem_sdiff.mp hp).1,rfl⟩
  have hm := of_decide_eq_true (List.all_eq_true.mp h (f p) hi)
  change c + (T.card:ℤ) * t + ((key f A).map (fun i => max 0 (b i - t))).sum +
    e (f p) ≤ max 0 (b (f p) - t) at hm
  have hh := Int.cast_le (R := ℝ) |>.mpr hm
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_max,Int.cast_zero,
    Int.cast_sub,Int.cast_sum,key_map] at hh
  have hx := max_bound (fun q => (b (f q):ℝ)) ht hp (t:ℝ)
  rw [←Int.cast_nonpos (R := ℝ),Int.cast_add,Int.cast_add,Int.cast_sum]
  linarith only [hh,hx]

def edge (n : ℕ) (P l b c e : ℤ) (L : List ℕ) (m : ℕ) (R : ℕ → Plane) : Bool :=
  (List.range (n+2)).all fun k =>
    corner L m (gate n P l b R k) (fun i => along n P l b P P R i k)
      (fun i => along n P l b c e R i k)

set_option maxHeartbeats 1000000 in
theorem edge_sound {n : ℕ} {P l b c e : ℤ} {x y z a : ℝ} {R : ℕ → Plane}
    (f : ℕ → ℕ) {A T : Parts} {p : ℕ} (ht : T ⊆ A) (hp : p ∈ A \ T)
    (hP : 0 < P) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : (l:ℝ)*x+b*y=P*z) (ha : (c:ℝ)*x+e*y=P*a) (hxy : x+y=1)
    (hf : edge n P l b c e (key f A) T.card R) :
    intercept n R z + (∑ q ∈ T, rate n R (f q) z) + rate n R (f p) z * a ≤ -1 := by
  refine vertex_nonpos f T p hP hx hy hz ha hxy fun k hk => ?_
  unfold edge at hf
  have h := List.all_eq_true.mp hf k (List.mem_range.mpr (show k < n+2 by omega))
  unfold atVertex
  exact corner_sound (b := fun i => along n P l b P P R i k)
    (e := fun i => along n P l b c e R i k) f ht hp h

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift

open Columns.Grid

lemma tile_point {s : ℕ} (hs : 0 < s) {l b w : ℝ} (hl : l ≤ w) (hb : w ≤ b) :
    ∃ i : ℕ, i < s ∧ ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x+y=1 ∧
      (s*l+i*(b-l))*x + (s*l+(i+1)*(b-l))*y = s*w := by
  have hr : (0:ℝ) < s := by exact_mod_cast hs
  by_cases he : l=b
  · refine ⟨0,hs,1,0,zero_le_one,le_rfl,by ring,?_⟩
    rw [show w=l by linarith only [hl,hb,he]]
    ring
  have hp : 0 < b-l := sub_pos.mpr (lt_of_le_of_ne (hl.trans hb) he)
  let t := (s:ℝ)*(w-l)/(b-l)
  have ht : 0 ≤ t := div_nonneg (mul_nonneg hr.le (sub_nonneg.mpr hl)) hp.le
  have ht' : t ≤ s := (div_le_iff₀ hp).mpr (mul_le_mul_of_nonneg_left
    (sub_le_sub_right hb l) hr.le)
  let i := min ⌊t⌋₊ (s-1)
  have hi : i < s := by unfold i; omega
  have hil : (i:ℝ) ≤ t := (Nat.cast_le.mpr (min_le_left ..)).trans (Nat.floor_le ht)
  have hib : t ≤ (i:ℝ)+1 := by
    unfold i
    rw [Nat.cast_min,Nat.cast_sub hs,Nat.cast_one,← min_add_add_right]
    exact le_min (Nat.lt_floor_add_one _).le (by linarith only [ht'])
  refine ⟨i,hi,1-(t-i),t-i,by linarith only [hib],sub_nonneg.mpr hil,by ring,?_⟩
  have hz : t*(b-l)=s*(w-l) := div_mul_cancel₀ _ hp.ne'
  linarith only [hz]

def edgeAt (n j J s : ℕ) (L : List ℕ) (m : ℕ) (r : ℤ) (R : ℕ → Plane) (i : ℕ) :=
  let l : ℤ := max 0 (r-J)
  let v := r-l
  let a := (s:ℤ)*l + i*v
  let b := (s:ℤ)*l + (i+1)*v
  edge n ((s:ℤ)*J*j) a b ((s*r-a)*j) ((s*r-b)*j) L m R

def bandTest (n j J s Q : ℕ) (L : List ℕ) (R : ℕ → Plane) (m : ℕ) :=
  let r : ℤ := (Q:ℤ) - J*(L.sum + m)
  decide (r < 0) || (List.range s).all (edgeAt n j J s L m r R)

set_option maxHeartbeats 850000 in
theorem bandTest_sound {n j J s Q : ℕ} (hj : 0 < j) (hJ : 0 < J) (hs : 0 < s)
    {A T : Parts} {p : ℕ} (f : ℕ → ℕ) (ht : T ⊆ A) (hp : p ∈ A \ T)
    {R : ℕ → Plane} {z a : ℝ} (hz : 0 ≤ z) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (he : ((key f A).sum:ℝ)+(T.card+a)+j*z = Q/(J:ℝ))
    (h : bandTest n j J s Q (key f A) R T.card) :
    intercept n R z + (∑ q ∈ T, rate n R (f q) z) + rate n R (f p) z * a ≤ -1 := by
  let r : ℤ := (Q:ℤ) - J*((key f A).sum + T.card)
  let l := max 0 (r-J)
  let w := (J:ℝ)*j*z
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  have he' : (r:ℝ) = w + J*a := by
    rw [eq_div_iff hJ'.ne'] at he
    simp only [r,Int.cast_sub,Int.cast_natCast,Int.cast_mul,Int.cast_add,w]
    linarith only [he]
  have h₁ : (l:ℝ) ≤ w := by
    rw [show l=max 0 (r-J) from rfl,Int.cast_max,Int.cast_zero,Int.cast_sub,Int.cast_natCast]
    exact max_le (by unfold w; positivity) (by linarith only [he',mul_le_mul_of_nonneg_left ha' hJ'.le])
  have h₂ : w ≤ (r:ℝ) := by rw [he']; exact le_add_of_nonneg_right (by positivity)
  have hr : 0 ≤ r := by
    have hn : (0:ℝ) ≤ r := le_trans (by unfold w; positivity) h₂
    exact_mod_cast hn
  obtain ⟨i,hi,x,y,hx,hy,hxy,hw⟩ := tile_point hs h₁ h₂
  unfold bandTest at h
  rw [Bool.or_eq_true] at h
  rcases h with h|h
  · exact (hr.not_gt (of_decide_eq_true h)).elim
  have hh := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  let b₀ := (s:ℤ)*l + i*(r-l)
  let b₁ := (s:ℤ)*l + (i+1)*(r-l)
  have h₀ : (b₀:ℝ)*x+b₁*y=s*w := by
    simpa only [b₀,b₁,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_one,Int.cast_natCast] using hw
  have H := edge_sound (n:=n) (R:=R) (z:=z) (a:=a) (P:=(s:ℤ)*J*j)
    (l:=b₀) (b:=b₁) (c:=((s:ℤ)*r-b₀)*j) (e:=((s:ℤ)*r-b₁)*j)
    f ht hp (by positivity) hx hy
  refine H ?_ ?_ hxy hh
  · rw [h₀]
    simp only [Int.cast_natCast,Int.cast_mul,w]
    ring
  simp only [Int.cast_mul,Int.cast_natCast,Int.cast_sub]
  linear_combination - (j:ℝ) * h₀ + (s:ℝ)*j*he' + (s:ℝ)*r*j*hxy

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift

open Columns.Grid

def steps (J s Q : ℕ) (L : List ℕ) (m : ℕ) :=
  min s (max 1 (((Q-J*(L.sum+m))*s + J - 1)/J))

def faces (n j J s Q : ℕ) (L : List ℕ) (R : ℕ → Plane) : Bool :=
  if L.isEmpty then decide (gate n ((J:ℤ)*j) Q Q R 0 ≤ 0)
  else (List.range L.length).all (fun m => bandTest n j J (steps J s Q L m) Q L R m)

lemma homogeneous_left (n : ℕ) (v : ℕ → ℤ) :
    homogeneous n v 1 0 = (v 0:ℝ) := by
  rw [homogeneous,sum_eq_single 0]
  · simp
  · exact fun k _ hk => by rw [zero_pow hk,mul_zero]
  · simp

lemma left_gate {n : ℕ} {R : ℕ → Plane} {P Q : ℤ} {z : ℝ}
    (hP : 0 < P) (he : (Q:ℝ)=P*z) (h : gate n P Q Q R 0 ≤ 0) :
    intercept n R z ≤ -1 := by
  have h₀ : (P:ℝ)*1+P*0=P*(1:ℝ) := by ring
  have h₁ : (Q:ℝ)*1+Q*0=P*z := by simpa using he
  have hp : (0:ℝ) < P := by exact_mod_cast hP
  have hh : (gate n P Q Q R 0:ℝ) ≤ 0 := by exact_mod_cast h
  unfold gate at hh
  rw [Int.cast_add,←homogeneous_left (n+1),←homogeneous_left (n+1),
    homogeneous_project _ _ _ _ _ _ _ _ _ _ _ h₁ h₀ (by ring),
    homogeneous_coeff (Nat.zero_le n) _ _ _ _ _ _ _ _ _ h₁ h₀ (by ring)] at hh
  apply le_of_mul_le_mul_left _ (pow_pos hp (n+1))
  unfold intercept
  linarith only [hh]

set_option maxHeartbeats 800000 in
theorem faces_sound {n j J s Q : ℕ} (hj : 0 < j) (hJ : 0 < J) (hs : 0 < s)
    {L : List ℕ} {R : ℕ → Plane} (h : faces n j J s Q L R) :
    Strict n j (Q/(J:ℝ)) L R := by
  intro u X A hl z hz he
  let f := fun q => label u (score X q)
  subst L
  rw [faces] at h
  have hc : (profileKey u X A).length = A.card := key_length f A
  by_cases hA : A.Nonempty
  · rw [ite_eq_right (by simp [←List.length_eq_zero_iff,hc,hA.card_pos.ne'])] at h
    obtain ⟨T,ht,p,hp,a,ha,ha',hsum,hmax⟩ := vertex A hA
      (fun q => rate n R (f q) z) (fraction u X) (fun q _ => fraction_range ..)
    have hm : T.card < A.card := card_lt_card ⟨ht,fun hsub =>
      (mem_sdiff.mp hp).2 (hsub (mem_sdiff.mp hp).1)⟩
    have hv := List.all_eq_true.mp h T.card (List.mem_range.mpr (hc.symm ▸ hm))
    rw [hsum] at he
    have hsteps : 0 < steps J s Q (profileKey u X A) T.card :=
      lt_min hs (lt_max_of_lt_left Nat.one_pos)
    have hb := bandTest_sound hj hJ hsteps f ht hp hz ha ha' he (R:=R) hv
    unfold priceAt
    exact (add_le_add_right hmax _).trans ((add_assoc ..).symm.le.trans hb)
  rw [not_nonempty_iff_eq_empty.mp hA] at h he ⊢
  have hE : profileKey u X ∅ = [] := List.length_eq_zero_iff.mp (key_length f ∅)
  simp only [hE,List.isEmpty_nil,ite_true,decide_eq_true_eq] at h
  simp only [hE,List.sum_nil,Nat.cast_zero,sum_empty,zero_add] at he
  rw [priceAt,sum_empty,add_zero]
  refine left_gate (by positivity) ?_ h
  rw [eq_div_iff (by positivity)] at he
  simp only [Int.cast_natCast,Int.cast_mul]
  linarith only [he]

def visibility (n j J s Q : ℕ) (D : Support) (P : ℕ → Bank) (Ls : Support) :=
  Ls.all (fun L => faces n j J s Q L (combined D P L))

lemma visibility_sound {n j J s Q : ℕ} (hj : 0 < j) (hJ : 0 < J) (hs : 0 < s)
    {D Ls : Support} {P : ℕ → Bank} (h : visibility n j J s Q D P Ls) :
    ∀ L ∈ Ls, Strict n j (Q/(J:ℝ)) L (combined D P L) :=
  fun L hL => faces_sound hj hJ hs (List.all_eq_true.mp h L hL)

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift

open Columns.Grid

def den (k : ℕ) : ℕ := 2*k+1

def wRec (k h : ℕ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | m+1, 0 => 2*(den k:ℤ)^m + ((den k:ℤ)-2*h) * wRec k h m 0
  | m+1, i+1 => ((den k:ℤ)-2*h) * wRec k h m (i+1) - 2*(i+1)*wRec k h m i

lemma wRec_zero (k h m : ℕ) : wRec k h m m = 0 := by
  suffices ∀ i ≥ m, wRec k h m i=0 from this m le_rfl
  induction m with
  | zero => exact fun _ _ => rfl
  | succ m ih =>
    intro i hi
    cases i with
    | zero => omega
    | succ i =>
      rw [wRec,ih _ (by omega),ih _ (by omega)]
      ring

def evalPath (F : ℕ → ℕ → ℝ) : Path → ℝ
  | [] => 0
  | (k,i,w)::L => w*F k i + evalPath F L

lemma eval_join (F : ℕ → ℕ → ℝ) (L H : Path) :
    evalPath F (L++H) = evalPath F L + evalPath F H := by
  induction L with
  | nil => simp [evalPath]
  | cons t L ih =>
    rcases t with ⟨k,i,w⟩
    rw [List.cons_append,evalPath,evalPath,ih,add_assoc]

def twist (F : ℕ → ℕ → ℝ) (b c : ℝ) (h i : ℕ) :=
  (b+c*h) * F h i + c*(i+1)*F h (i+1)

lemma eval_twist (F : ℕ → ℕ → ℝ) (L : Path) (b c : ℝ) :
    evalPath F (affineTimes b c L) = evalPath (twist F b c) L := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    rcases t with ⟨k,i,w⟩
    rw [affineTimes,evalPath,evalPath,ih,evalPath,twist]
    ring

lemma eval_scale (F : ℕ → ℕ → ℝ) (L : Path) (b : ℝ) :
    evalPath (fun k i => b*F k i) L = b*evalPath F L := by
  induction L with
  | nil => simp [evalPath]
  | cons t L ih =>
    rcases t with ⟨k,i,w⟩
    rw [evalPath,evalPath,ih]
    ring

lemma shift_eval (F : Volume) (a : ℝ) (n : ℕ) (L : Path) :
    shift F a n L = evalPath (fun h i => F (a-h) (n+(i+1))) L := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    rcases t with ⟨k,i,w⟩
    rw [shift,evalPath,ih]

def endpoint (F : ℕ → ℕ → ℝ) (k h m : ℕ) :=
  ∑ i ∈ range m, (wRec k h m i:ℝ) * F h i

lemma endpoint_step (F : ℕ → ℕ → ℝ) (k h m : ℕ) :
    endpoint F k h (m+1) = 2 * (den k:ℝ)^m * F h 0 +
      (den k:ℝ) * endpoint (twist F 1 (-step k)) k h m := by
  have hd : (0:ℝ) < den k := by unfold den; positivity
  let g := fun i => ((den k:ℝ)-2*h) * (wRec k h m i:ℝ) * F h i
  have hstep : (den k:ℝ) * step k = 2 := by
    change (den k:ℝ) * (2/(2*k+1:ℝ)) = 2
    have he : (den k:ℝ)=2*k+1 := by simp [den]
    rw [←he,mul_div_cancel₀ _ hd.ne']
  have he (i : ℕ) : (den k:ℝ) * ((wRec k h m i:ℝ)*twist F 1 (-step k) h i) =
      g i - 2*((i:ℝ)+1)*(wRec k h m i:ℝ)*F h (i+1) := by
    unfold twist g
    linear_combination - (wRec k h m i:ℝ)*(h*F h i + ((i:ℝ)+1)*F h (i+1))*hstep
  have hg : ∑ i ∈ range m, g i = (∑ i ∈ range m, g (i+1)) + g 0 := by
    rw [← sum_range_succ',sum_range_succ]
    simp [g,wRec_zero]
  rw [endpoint,endpoint,mul_sum]
  simp_rw [he]
  rw [sum_sub_distrib,hg,sum_range_succ']
  simp only [wRec,Int.cast_sub,Int.cast_mul,Int.cast_add,Int.cast_ofNat,
    Int.cast_pow,Int.cast_natCast,Int.cast_one,sub_mul,sum_sub_distrib,g]
  ring

theorem eval_inverse (F : ℕ → ℕ → ℝ) (k m : ℕ) :
    (den k:ℝ)^m * evalPath F (reciprocal k m) =
      endpoint F k k m - endpoint F k (k+1) m := by
  induction m generalizing F with
  | zero => simp [reciprocal,evalPath,endpoint]
  | succ m ih =>
    rw [reciprocal,eval_join,eval_twist,endpoint_step,endpoint_step,
      sub_add_eq_sub_sub,add_sub_right_comm]
    have hd : (0:ℝ) < den k := by unfold den; positivity
    have hstep : (den k:ℝ) * step k = 2 := by
      have he : (den k:ℝ)=2*k+1 := by simp [den]
      unfold step
      rw [←he,mul_div_cancel₀ _ hd.ne']
    simp only [cell,evalPath,pow_succ]
    linear_combination (den k:ℝ) * ih (twist F 1 (-step k)) +
      (den k:ℝ)^m * (F k 0-F (k+1) 0) * hstep

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift

open Columns.Grid

def intMoment (j H : ℕ) : ℕ → ℤ → ℕ → ℤ
  | 0, a, n =>
    if 0 ≤ a then a^n * (H.factorial / n.factorial : ℕ) else 0
  | r+1, a, n =>
    a * intMoment j H r a n - n * intMoment j H r a (n+1) - intMoment j H r (a-j) (n+1)

theorem intMoment_cast {j : ℕ} (hj : 0 < j) (H r : ℕ) (a : ℤ) (n : ℕ) (hn : n+r ≤ H) :
    (intMoment j H r a n:ℝ) = (H.factorial:ℝ) * (j:ℝ)^r * moment j r a n := by
  induction r generalizing a n with
  | zero =>
    rw [intMoment,moment,cap]
    have hd : n.factorial ∣ H.factorial := Nat.factorial_dvd_factorial hn
    have h : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    split
    next h0 =>
      rw [ite_eq_left (by exact_mod_cast h0),Int.cast_mul,Int.cast_pow,
        Int.cast_natCast,Nat.cast_div hd h.ne',pow_zero,mul_one,sub_zero]
      ring
    next h0 =>
      rw [ite_eq_right (by exact_mod_cast h0),Int.cast_zero,mul_zero]
  | succ r ih =>
    rw [intMoment,moment,Int.cast_sub,Int.cast_sub,Int.cast_mul,Int.cast_mul,
      Int.cast_natCast,ih a n (by omega),ih a (n+1) (by omega),ih (a-j) (n+1) (by omega),
      Int.cast_sub,Int.cast_natCast,pow_succ]
    have h : (0:ℝ) < j := by exact_mod_cast hj
    field_simp

def productDen (m : ℕ) : List ℕ → ℕ
  | [] => 1
  | k::L => den k ^ m * productDen m L

lemma den_pos (k : ℕ) : 0 < den k := Nat.succ_pos _

lemma productDen_pos (m : ℕ) (L : List ℕ) : 0 < productDen m L := by
  induction L with
  | nil => exact zero_lt_one
  | cons k L ih => exact mul_pos (pow_pos (den_pos k) m) ih

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift

open Columns.Grid

abbrev IVolume := ℤ → ℕ → ℤ

def iEndpoint (k h m : ℕ) (b c : ℤ) (F : IVolume) (a : ℤ) (n : ℕ) :=
  ((List.range m).map fun i => wRec k h m i *
    ((b+c*((h:ℤ)-k))*F (a-h) (n+(i+1)) + c*(i+1) * F (a-h) (n+(i+1+1)))).sum

def iShift (k m : ℕ) (b c : ℤ) (F : IVolume) (a : ℤ) (n : ℕ) :=
  iEndpoint k k m b c F a n - iEndpoint k (k+1) m b c F a n

lemma iEndpoint_cast (k h m : ℕ) (b c : ℤ) (F : IVolume) (a : ℤ) (n : ℕ)
    (V : Volume) (D : ℝ)
    (hF : ∀ s t, t ≤ n+(m+1) → (F s t:ℝ) = D*V s t) :
    (iEndpoint k h m b c F a n:ℝ) =
      D * endpoint (twist (fun l i => V ((a:ℝ)-l) (n+(i+1))) (b-c*(k:ℝ)) c) k h m := by
  rw [iEndpoint,map_sum_eq,Int.cast_sum,endpoint,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hit := mem_range.mp hi
  simp only [Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_one,twist]
  rw [hF _ _ (by omega),hF _ _ (by omega)]
  simp only [Int.cast_sub,Int.cast_natCast]
  ring

theorem iShift_cast (k m : ℕ) (b c : ℤ) (F : IVolume) (a : ℤ) (n : ℕ)
    (V : Volume) (D : ℝ)
    (hF : ∀ s t, t ≤ n+(m+1) → (F s t:ℝ) = D*V s t) :
    (iShift k m b c F a n:ℝ) =
      (D*(den k:ℝ)^m) * shift V a n (tiltInverse k m b c) := by
  rw [iShift,Int.cast_sub,iEndpoint_cast _ _ _ _ _ _ _ _ _ _ hF,
    iEndpoint_cast _ _ _ _ _ _ _ _ _ _ hF,←mul_sub,←eval_inverse,shift_eval,
    tiltInverse,eval_twist,mul_assoc]

def iPaint (j H m r : ℕ) : List ℕ → ℤ → (ℕ → ℤ) → IVolume
  | [], c, _ => fun a n => c * intMoment j H r a n
  | k::L, c, b => fun a n =>
      iShift k m 1 0 (iPaint j H m r L c b) a n +
      iShift k m 0 (b k) (iPaint j H m r L 1 (fun _ => 0)) a n

def widen (j H m r : ℕ) (L : List ℕ) :=
  (H.factorial:ℝ) * (j:ℝ)^r * productDen m L

set_option maxHeartbeats 600000 in
theorem iPaint_cast {j : ℕ} (hj : 0 < j) (H m r : ℕ) (L : List ℕ) (c : ℤ) (b : ℕ → ℤ)
    (a : ℤ) (n : ℕ) (hn : n + L.length*(m+1) + r ≤ H) :
    (iPaint j H m r L c b a n:ℝ) =
    widen j H m r L * paintVol j m r L c (fun k => b k) a n := by
  induction L generalizing c b a n with
  | nil =>
    rw [iPaint,paintVol,Int.cast_mul,intMoment_cast hj _ _ _ _ (by simpa using hn),
      widen,productDen,Nat.cast_one]
    ring
  | cons k L ih =>
    rw [List.length_cons,Nat.add_mul,one_mul] at hn
    have hi (c : ℤ) (b : ℕ → ℤ) (s : ℤ) (t : ℕ) (ht : t ≤ n+(m+1)) :=
      ih c b s t (by omega)
    have hw : widen j H m r (k::L) = widen j H m r L * (den k:ℝ)^m := by
      simp only [widen,productDen,Nat.cast_mul,Nat.cast_pow]
      ring
    rw [iPaint,Int.cast_add,iShift_cast _ _ _ _ _ _ _ _ _ (hi c b),
      iShift_cast _ _ _ _ _ _ _ _ _ (hi 1 (fun _ => 0)),hw,paintVol,mul_add]
    simp only [Int.cast_zero,Int.cast_one]

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift

open Columns.Grid

lemma shift_scaled (F : Volume) (a : ℝ) (n : ℕ) (P : Path) (t : ℝ) :
    shift (fun x i => t*F x i) a n P = t*shift F a n P := by
  rw [shift_eval,shift_eval,eval_scale]

lemma shift_slope (k m : ℕ) (F : Volume) (a : ℝ) (n : ℕ) (b t : ℝ) :
    shift F a n (tiltInverse k m 0 (t*b)) =
    t * shift F a n (tiltInverse k m 0 b) := by
  rw [shift_eval,shift_eval,tiltInverse,tiltInverse,eval_twist,eval_twist,← eval_scale]
  congr 1
  funext h i
  simp only [twist]
  ring

lemma paintVol_scaled (j m r : ℕ) (L : List ℕ) (c t : ℝ) (b : ℕ → ℝ) :
    paintVol j m r L (t*c) (fun k => t*b k) = fun a n => t*paintVol j m r L c b a n := by
  induction L with
  | nil =>
    funext a n
    simp only [paintVol,mul_assoc]
  | cons k L ih =>
    funext a n
    simp only [paintVol,ih,shift_scaled,shift_slope,mul_add]

def intDebt (p : Plane) (L : List ℕ) :=
  max 0 (-p.base) + (L.map (fun k => max 0 (-p.slope k))).sum

def reserve (j m : ℕ) (p : Plane) (L : List ℕ) : ℤ :=
  (den j:ℤ)^m*p.base - 2*L.length*intDebt p L

lemma reserve_cast (j m : ℕ) (p : Plane) (L : List ℕ) :
    (reserve j m p L:ℝ) = (den j:ℝ)^m * ((p.base:ℝ)-haircut j m p L) := by
  have hd : (intDebt p L:ℝ)=debt p L := by
    simp only [intDebt,debt,Int.cast_add,Int.cast_max,Int.cast_zero,Int.cast_neg,int_map]
  have hp : (0:ℝ) < den j := by exact_mod_cast den_pos j
  have hq : (den j:ℝ)=2*j+1 := by simp [den]
  simp only [reserve,Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_natCast,Int.cast_ofNat,
    hd,haircut,reduction,← hq]
  rw [div_pow, one_pow]
  field_simp

def valueTop (m r : ℕ) (L : List ℕ) := L.length*(m+1)+r

def revenue (d j m r : ℕ) (L : List ℕ) (p : Plane) : ℤ :=
  iPaint j (valueTop m r L) m r L (reserve j m p L)
    (fun k => (den j:ℤ)^m * p.slope k) d 0

def divisor (j m r : ℕ) (L : List ℕ) :=
  (valueTop m r L).factorial * j^r * productDen m L * den j ^ m * multiplicity L

lemma divisor_pos {j : ℕ} (hj : 0 < j) (m r : ℕ) (L : List ℕ) : 0 < divisor j m r L := by
  unfold divisor
  have := productDen_pos m L
  have := den_pos j
  have := multiplicity_pos L
  positivity

theorem revenue_cast (d : ℕ) {j : ℕ} (hj : 0 < j) (m r : ℕ) (L : List ℕ) (p : Plane) :
    (revenue d j m r L p:ℝ) = (divisor j m r L:ℝ) * entryVol d j m r L p := by
  have hm : (0:ℝ) < multiplicity L := by exact_mod_cast multiplicity_pos L
  rw [revenue,iPaint_cast hj _ _ _ _ _ _ _ _ (by simp [valueTop]),reserve_cast]
  simp only [Int.cast_natCast,Int.cast_mul,Int.cast_pow,paintVol_scaled,
    divisor,Nat.cast_mul,Nat.cast_pow,widen,entryVol]
  field_simp

def floorEntry (d j m r : ℕ) (L : List ℕ) (p : Plane) :=
  revenue d j m r L p / (divisor j m r L:ℤ)

lemma floorEntry_le (d : ℕ) {j : ℕ} (hj : 0 < j) (m r : ℕ) (L : List ℕ) (p : Plane) :
    (floorEntry d j m r L p:ℝ) ≤ entryVol d j m r L p := by
  have hd : (0:ℝ) < divisor j m r L := by exact_mod_cast divisor_pos hj m r L
  have hi := Int.ediv_mul_le (revenue d j m r L p) (show (divisor j m r L:ℤ) ≠ 0 by
    exact_mod_cast (divisor_pos hj m r L).ne')
  have hx := Int.cast_le (R:=ℝ) |>.mpr hi
  rw [Int.cast_mul,Int.cast_natCast,revenue_cast _ hj,mul_comm _ (entryVol _ _ _ _ _ _)] at hx
  exact le_of_mul_le_mul_right hx hd

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift

open Columns.Grid

def tally (d j m n : ℕ) (P : ℕ → Bank) (L : List ℕ) :=
  ((List.range (n+1)).map fun r => floorEntry d j m r L (P r L)).sum

def budget (d j m n : ℕ) (D : Support) (P : ℕ → Bank) :=
  (D.map (tally d j m n P)).sum

lemma tally_le (d : ℕ) {j : ℕ} (hj : 0 < j) (m n : ℕ) (P : ℕ → Bank) (L : List ℕ) :
    (tally d j m n P L:ℝ) ≤ ∑ r ∈ range (n+1), entryVol d j m r L (P r L) := by
  rw [tally,map_sum_eq,Int.cast_sum]
  exact sum_le_sum fun r _ => floorEntry_le _ hj _ _ _ _

theorem budget_le (d : ℕ) {j : ℕ} (hj : 0 < j) (m n : ℕ) (D : Support) (P : ℕ → Bank) :
    (budget d j m n D P:ℝ) ≤ income d j m n D P := by
  induction D with
  | nil => simp [budget,income,sectionVol]
  | cons L D ih =>
    simp only [budget,List.map_cons,List.sum_cons,Int.cast_add,income,sectionVol,
      sum_add_distrib]
    exact add_le_add (tally_le d hj m n P L) ih

lemma budget_append (d j m n : ℕ) (D E : Support) (P : ℕ → Bank) :
    budget d j m n (D++E) P = budget d j m n D P + budget d j m n E P := by
  simp only [budget,List.map_append,List.sum_append]


end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift

open Columns.Grid

def natAt {α : Type} (f : ℕ → α) : ℕ → α
  | 0 => f 0
  | k+1 => f (k+1)

def intAt {α : Type} (f : ℤ → α) : ℤ → α
  | .ofNat n => natAt (fun m => f (.ofNat m)) n
  | .negSucc n => natAt (fun m => f (.negSucc m)) n

lemma natAt_eq {α : Type} (f : ℕ → α) (n : ℕ) : natAt f n = f n := by cases n <;> rfl

lemma intAt_eq {α : Type} (f : ℤ → α) (a : ℤ) : intAt f a = f a := by
  cases a <;> rw [intAt,natAt_eq]

def direct (F : IVolume) (a : ℤ) (n : ℕ) :=
  intAt (fun a' => natAt (F a') n) a

lemma direct_eq (F : IVolume) : direct F = F := by
  funext a n
  rw [direct,intAt_eq,natAt_eq]

def sMoment (j H : ℕ) : ℕ → IVolume
  | 0 => fun a n => if 0 ≤ a then a^n * (H.factorial / n.factorial : ℕ) else 0
  | r+1 => fun a n =>
    let g := direct (sMoment j H r)
    a * g a n - n * g a (n+1) - g (a-j) (n+1)

lemma sMoment_eq (j H r : ℕ) : sMoment j H r = intMoment j H r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    funext a n
    rw [sMoment,direct_eq,ih,intMoment]

def iAxis (k h m : ℕ) (F : IVolume) (a : ℤ) (n : ℕ) :=
  ((List.range m).map fun i => wRec k h m i * F (a-h) (n+(i+1))).sum

def iSlope (k h m : ℕ) (F : IVolume) (a : ℤ) (n : ℕ) :=
  ((List.range m).map fun i => wRec k h m i *
    (((h:ℤ)-k)*F (a-h) (n+(i+1)) + (i+1)*F (a-h) (n+(i+1+1)))).sum

lemma iAxis_eq (k h m : ℕ) (F : IVolume) (a : ℤ) (n : ℕ) :
    iAxis k h m F a n = iEndpoint k h m 1 0 F a n := by
  simp only [iAxis,iEndpoint,zero_mul,add_zero,one_mul]

lemma iSlope_eq (k h m : ℕ) (b : ℤ) (F : IVolume) (a : ℤ) (n : ℕ) :
    b * iSlope k h m F a n = iEndpoint k h m 0 b F a n := by
  rw [iSlope,iEndpoint,map_sum_eq,map_sum_eq,mul_sum]
  exact sum_congr rfl fun i _ => by ring

def sBasis (j H m r : ℕ) : List ℕ → IVolume
  | [] => sMoment j H r
  | k::L => fun a n =>
    let g := direct (sBasis j H m r L)
    iAxis k k m g a n - iAxis k (k+1) m g a n

lemma sBasis_eq (j H m r : ℕ) (L : List ℕ) :
    sBasis j H m r L = iPaint j H m r L 1 (fun _ => 0) := by
  induction L with
  | nil =>
    funext a n
    simp only [sBasis,sMoment_eq,iPaint,one_mul]
  | cons k L ih =>
    funext a n
    simp only [sBasis,direct_eq,ih,iPaint,iShift,iAxis_eq,← iSlope_eq,zero_mul,
      sub_zero,add_zero]

def sPaint (j H m r : ℕ) : List ℕ → ℤ → (ℕ → ℤ) → IVolume
  | [], c, _ => fun a n => c * sMoment j H r a n
  | k::L, c, b => fun a n =>
    let g := direct (sPaint j H m r L c b)
    let h := direct (sBasis j H m r L)
    iAxis k k m g a n - iAxis k (k+1) m g a n +
      b k * (iSlope k k m h a n - iSlope k (k+1) m h a n)

lemma sPaint_eq (j H m r : ℕ) (L : List ℕ) (c : ℤ) (b : ℕ → ℤ) :
    sPaint j H m r L c b = iPaint j H m r L c b := by
  induction L with
  | nil => rw [sPaint,sMoment_eq,iPaint]
  | cons k L ih =>
    funext a n
    simp only [sPaint,direct_eq,ih,sBasis_eq,iPaint,iShift,iAxis_eq,mul_sub,iSlope_eq]

def sEntry (d j m r : ℕ) (L : List ℕ) (p : Plane) :=
  sPaint j (valueTop m r L) m r L (reserve j m p L)
    (fun k => (den j:ℤ)^m * p.slope k) d 0 / (divisor j m r L:ℤ)

lemma sEntry_eq (d j m r : ℕ) (L : List ℕ) (p : Plane) :
    sEntry d j m r L p = floorEntry d j m r L p := by
  rw [sEntry,sPaint_eq,floorEntry,revenue]

end Lift
end Profile

end Conjectures.QuadraticPrimes.MarkedCofactor

end
