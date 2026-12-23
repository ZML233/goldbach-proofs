import Mathlib
import Conjectures.TriangleLogSaving.Je01
import Conjectures.TriangleLogSaving.Jz02
open Finset
namespace JZBridge
noncomputable section
def good (D : Finset ℕ) (w : ℕ → ℝ) :=
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
def sq (D U : Finset ℕ) (w : ℕ → ℝ) :=
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
def robust (D : Finset ℕ) (H : Finset (Finset ℕ)) :=
  ∀ E ∈ H, ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ U ∈ H.erase E, sq D U w = sq D U v) → ∀ i ∈ D, w i = v i
def test3 (D : Finset ℕ) (H : Finset (Finset ℕ)) :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → y ≠ z →
    2 ≤ (H.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (x ∈ U ↔ z ∉ U)).card
def noFour (D : Finset ℕ) (H : Finset (Finset ℕ)) :=
  ¬ ∃ W ∈ H.powerset, W.card = 4 ∧ ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧
    ∀ U ∈ W, 2 * (∑ x ∈ U, m x) = ∑ x ∈ D, m x
theorem getTest (D : Finset ℕ) (K : Finset (Finset ℕ)) (hd : D.card = 171)
    (hk : K.card = 175) (hs : K ⊆ D.powerset) (hr : robust D K) : test3 D K := by
  classical
  intro x hx y hy z hz xy xz yz
  let P := fun U : Finset ℕ => (x ∈ U ↔ y ∉ U) ∧ (x ∈ U ↔ z ∉ U)
  change 2 ≤ (K.filter P).card
  by_contra hn
  obtain ⟨E,hE,he⟩ : ∃ E ∈ K, ∀ U ∈ K.erase E, ¬ P U := by
    by_cases h : (K.filter P).Nonempty
    · have hh := card_pos.mpr h
      obtain ⟨E,eq⟩ := card_eq_one.mp (show (K.filter P).card = 1 by omega)
      refine ⟨E,(mem_filter.mp (show E ∈ K.filter P by rw [eq];simp)).1,?_⟩
      intro U hu hp
      have hU := mem_filter.mpr ⟨(mem_erase.mp hu).2,hp⟩
      rw [eq,mem_singleton] at hU
      exact (mem_erase.mp hu).1 hU
    · obtain ⟨E,hE⟩ := card_pos.mp (show 0 < K.card by omega)
      exact ⟨E,hE,fun U hu hp => h ⟨U,mem_filter.mpr ⟨(mem_erase.mp hu).2,hp⟩⟩⟩
  let F (a b : ℝ) := fun i : ℕ => if i = x then a else if i = y then b else if i = z then 1 else 0
  have ok (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : good D (F a b) := by
    constructor
    · intro i _; dsimp [F]; split_ifs <;> linarith
    have ct : ({x,y,z} : Finset ℕ).card = 3 := by simp [xy,xz,yz]
    rw [← ct]
    apply card_le_card
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> simp [F,hx,hy,hz,ha,hb,xy.symm,xz.symm,yz.symm]
  have sub : ({x,y,z} : Finset ℕ) ⊆ D := by
    intro i hi; simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> assumption
  have calcF (a b : ℝ) (U : Finset ℕ) :
      sq D U (F a b) = ((if x ∈ U then -a else a) + ((if y ∈ U then -b else b) +
          (if z ∈ U then (-1:ℝ) else 1)))^2 := by
    unfold sq
    rw [← sum_subset sub (f := fun i => if i ∈ U then -F a b i else F a b i)
      (by intro i _ hi; simp only [mem_insert,mem_singleton,not_or] at hi; simp [F,hi.1,hi.2.1,hi.2.2])]
    simp [F,xy,xz,yz,xy.symm,xz.symm,yz.symm]
  have eq := hr E hE _ _ (ok 4 3 (by norm_num) (by norm_num)) (ok 2 5 (by norm_num) (by norm_num))
  have same : ∀ U ∈ K.erase E, sq D U (F 4 3) = sq D U (F 2 5) := by
    intro U hu
    rw [calcF,calcF]
    have bad := he U hu
    by_cases h1 : x ∈ U <;> by_cases h2 : y ∈ U <;> by_cases h3 : z ∈ U <;>
      norm_num [P,h1,h2,h3] at bad <;> norm_num [h1,h2,h3]
  have h0 := eq same x hx
  norm_num [F] at h0
private theorem thin (D : Finset ℕ) (K : Finset (Finset ℕ)) (hK : K.card < D.card) :
    ¬ (∀ d : ℕ → ℝ, (∀ U ∈ K,
      (∑ x ∈ D, if x ∈ U then -d x else d x) = 0) → ∀ x ∈ D, d x = 0) := by
  intro full
  let L : (↥D → ℝ) →ₗ[ℝ] (↥K → ℝ) :=
    { toFun := fun d U => ∑ x : ↥D, (if x.val ∈ U.val then (-1 : ℝ) else 1) * d x
      map_add' := by
        intro a b
        ext U
        simp [mul_add, sum_add_distrib]
      map_smul' := by
        intro c d
        funext U
        change (∑ x : ↥D, (if x.val ∈ U.val then (-1 : ℝ) else 1) * (c * d x)) =
          c * ∑ x : ↥D, (if x.val ∈ U.val then (-1 : ℝ) else 1) * d x
        rw [mul_sum]
        apply sum_congr rfl
        intro x _
        ring }
  have inj : Function.Injective L := by
    intro a b h
    let d (x : ℕ) : ℝ := if hx : x ∈ D then a ⟨x,hx⟩ - b ⟨x,hx⟩ else 0
    have hz := full d (by
      intro U hU
      have he := congrFun h (⟨U,hU⟩ : ↥K)
      change (∑ x : ↥D, (if x.val ∈ U then (-1 : ℝ) else 1) * a x) =
        ∑ x : ↥D, (if x.val ∈ U then (-1 : ℝ) else 1) * b x at he
      rw [← Finset.sum_coe_sort]
      have hh : (∑ x : ↥D, (if x.val ∈ U then (-1 : ℝ) else 1) * (a x - b x)) = 0 := by
        simp_rw [mul_sub]
        rw [sum_sub_distrib, he, sub_self]
      convert hh using 1
      apply sum_congr rfl
      intro x _
      simp [d, x.property])
    funext x
    exact sub_eq_zero.mp (by simpa [d,x.property] using hz x.val x.property)
  have le := LinearMap.finrank_le_finrank_of_injective inj
  exact (not_le.mpr hK) (by simpa [Module.finrank_fintype_fun_eq_card] using le)

set_option maxHeartbeats 2000000 in
theorem getFour (D : Finset ℕ) (K : Finset (Finset ℕ)) (hd : D.card = 171)
    (hk : K.card = 175) (hs : K ⊆ D.powerset) (hr : robust D K) : noFour D K := by
  classical
  rintro ⟨W,hW,cW,m,hm,hbal⟩
  have hw := mem_powerset.mp hW
  have hdiff : (K \ W).card = 171 := by rw [card_sdiff_of_subset hw,hk,cW]
  obtain ⟨E,he⟩ := card_pos.mp (show 0 < (K \ W).card by omega)
  apply thin D ((K \ W).erase E) (by rw [card_erase_of_mem he];omega)
  intro d hz x hx
  let L := (∑ a ∈ D, |d a| / m a) + 1
  have hnn (a) (ha : a ∈ D) : 0 ≤ |d a| / m a :=
    div_nonneg (abs_nonneg _) (hm a ha).le
  have hl : 0 < L := by
    unfold L
    exact add_pos_of_nonneg_of_pos (sum_nonneg (f := fun a => |d a| / m a) hnn) zero_lt_one
  have lt (a) (ha : a ∈ D) : |d a| < L * m a := by
    apply (div_lt_iff₀ (hm a ha)).mp
    exact lt_of_le_of_lt (single_le_sum (f := fun b => |d b| / m b) hnn ha)
      (lt_add_one _)
  let w := fun a => L * m a + d a
  let v := fun a => L * m a - d a
  have goodP (u : ℕ → ℝ) (hu : ∀ a ∈ D, 0 < u a) : good D u := by
    refine ⟨fun a ha => (hu a ha).le,?_⟩
    rw [filter_true_of_mem hu,hd];decide
  have gw : good D w := goodP w (by
    intro a ha
    unfold w
    linarith only [(abs_lt.mp (lt a ha)).1])
  have gv : good D v := goodP v fun a ha => sub_pos.mpr (abs_lt.mp (lt a ha)).2
  have eq := hr E (mem_sdiff.mp he).1 w v gw gv
  have res : w x = v x := by
    apply eq _ x hx
    intro U hU
    obtain ⟨ne,hkU⟩ := mem_erase.mp hU
    let r (q : ℕ → ℝ) := ∑ a ∈ D, if a ∈ U then -q a else q a
    have ew : r w = L * r m + r d := by
      unfold r w
      rw [mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      split <;> ring
    have ev : r v = L * r m - r d := by
      unfold r v
      rw [mul_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intro i hi
      split <;> ring
    change (r w)^2 = (r v)^2
    rw [ew,ev]
    by_cases u : U ∈ W
    · have z : r m = 0 := by
        have t (a : ℕ) : (if a ∈ U then -m a else m a) =
            m a - 2*(if a ∈ U then m a else 0) := by split <;> ring
        unfold r
        simp_rw [t]
        rw [sum_sub_distrib,← mul_sum,sum_ite_mem,inter_eq_right.mpr (mem_powerset.mp (hs hkU)),
          hbal U u,sub_self]
      rw [z];ring
    · have z : r d = 0 := hz U (mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨hkU,u⟩⟩)
      rw [z];ring
  unfold w v at res
  linarith only [res]
end
end JZBridge
open JZBridge

theorem Conjectures.Cuts.Refute7781e36a50d3e2069768a27a : ¬ (open scoped Classical in
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let robust := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ E ∈ H, ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ U ∈ H.erase E, sq D U w = sq D U v) → ∀ i ∈ D, w i = v i
let seeds : ℕ → Finset (ℕ × ℕ) := fun i =>
  if i = 0 then {(0,0),(29,1),(34,2)} else
  if i = 1 then {(29,1),(21,3),(2,4)} else
  if i = 2 then {(34,2),(21,4),(12,3)} else
  if i = 3 then {(0,4),(15,4),(2,3)} else {(0,4),(8,3),(23,3)}
let D := Finset.range 175 \ {105,109,115,129}
let row := fun r : ℕ => D.filter fun x =>
  ∃ e ∈ seeds (x / 35), (e.1 + x % 35) % 35 = r % 35 ∧ (r / 35 = 0 ∨ e.2 = r / 35)
let H := (Finset.range 175).image row
let bad := fun S : Finset ℕ => H.filter fun U => Odd (U ∩ S).card
∃ S ∈ D.powersetCard 80, (bad S).card = 7 ∧
  ∃ K : Finset (Finset ℕ), K ⊆ D.powerset ∧ K.card = 175 ∧ H \ bad S ⊆ K ∧
    (∀ U ∈ K, Even (U ∩ S).card) ∧ robust D K) := by
  classical
  let seeds : ℕ → Finset (ℕ × ℕ) := fun i =>
    if i = 0 then {(0,0),(29,1),(34,2)} else
    if i = 1 then {(29,1),(21,3),(2,4)} else
    if i = 2 then {(34,2),(21,4),(12,3)} else
    if i = 3 then {(0,4),(15,4),(2,3)} else {(0,4),(8,3),(23,3)}
  let D := Finset.range 175 \ {105,109,115,129}
  let row := fun r : ℕ => D.filter fun x =>
    ∃ e ∈ seeds (x / 35), (e.1 + x % 35) % 35 = r % 35 ∧ (r / 35 = 0 ∨ e.2 = r / 35)
  let H := (Finset.range 175).image row
  let bad := fun S : Finset ℕ => H.filter fun U => Odd (U ∩ S).card
  rintro ⟨S,hS,hb,K,hs,hk,hf,hpar,hr⟩
  have hd : D.card = 171 := by
    have he : ({105,109,115,129} : Finset ℕ) ⊆ range 175 := by decide
    rw [show D = range 175 \ {105,109,115,129} from rfl, card_sdiff_of_subset he, card_range]
    decide
  have hH : H.card = 175 := by
    have ps (n : ℕ) : seeds n = Puncture.pattern n := by
      match n with
      | 0 | 1 | 2 | 3 | _ + 4 => rfl
    have eq (i : ℕ) : row i = Puncture.R i ∩ Puncture.keep := by
      ext x
      have iffilt (T : Finset ℕ) (p : ℕ → Prop) (d : DecidablePred p) :
          x ∈ @Finset.filter ℕ p d T ↔ x ∈ T ∧ p x := by
        letI := d
        exact Finset.mem_filter
      unfold row Puncture.R
      rw [iffilt, Finset.mem_inter, iffilt]
      unfold Puncture.hit
      rw [ps]
      have sub : D ⊆ Puncture.I := sdiff_subset
      exact ⟨fun h => ⟨⟨sub h.1,h.2⟩,h.1⟩, fun h => ⟨h.2,h.1.2⟩⟩
    have inj : Set.InjOn row (↑(range 175) : Set ℕ) := by
      intro i hi j hj hij
      apply Puncture.distinct hi hj
      unfold Puncture.codeRow
      rw [← eq,← eq,hij]
    exact (card_image_of_injOn inj).trans (card_range 175)
  have h4 : noFour D K := getFour D K hd hk hs hr
  have h3 : test3 D K := getTest D K hd hk hs hr
  have hu (U) (hU : U ∈ K \ (H \ bad S)) : noFour D (insert U (H \ bad S)) := by
    rintro ⟨W,hw,hwc,m,hm,hbal⟩
    exact h4 ⟨W,mem_powerset.mpr ((mem_powerset.mp hw).trans
      (insert_subset (mem_sdiff.mp hU).1 hf)),hwc,m,hm,hbal⟩
  have hl : 11 ≤ (K \ (H \ bad S)).card :=
    Conjectures.TriangleLogSaving.Jz02.1 S K ⟨hS,hb,hs,hf,hpar⟩ h3 hu
  have sub : bad S ⊆ H := filter_subset _ _
  have hb' : (bad S).card = 7 := hb
  have hf' : H \ bad S ⊆ K := hf
  rw [card_sdiff_of_subset hf',card_sdiff_of_subset sub,hH,hb',hk] at hl
  omega
