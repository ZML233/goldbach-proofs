import Mathlib
import Conjectures.LonelyRunner.RationalPhaseTransfer

namespace SpeedProjection

noncomputable def dist (x : ℝ) := min (Int.fract x) (1 - Int.fract x)

def Base : Prop :=
  ∀ M : ℕ, 2 ≤ M → ∀ w : Fin (M-1) → ℕ, StrictMono w → (∀ i, 0 < w i) →
    Finset.univ.gcd w = 1 → ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(M:ℝ) ≤ dist (w i * t)

theorem scale (h : Base) {k : ℕ} (hk : 0 < k) (u : Fin k → ℕ)
    (hu : StrictMono u) (hp : ∀ i, 0 < u i) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/((k:ℝ)+1) ≤ dist (u i * t) := by
  let g := Finset.univ.gcd u
  let w := fun i => u i / g
  have hg : 0 < g := Nat.pos_of_ne_zero (Finset.gcd_ne_zero_iff.mpr
    ⟨⟨0,hk⟩, Finset.mem_univ _, (hp _).ne'⟩)
  have he : ∀ i, g * w i = u i := fun i =>
    Nat.mul_div_cancel' (Finset.gcd_dvd (Finset.mem_univ _))
  have hw : StrictMono w := by
    intro i j hij
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le g)
    rw [he,he]
    exact hu hij
  have hwp : ∀ i, 0 < w i := by
    intro i
    by_contra! hi
    have hs := he i
    rw [Nat.eq_zero_of_le_zero hi, mul_zero] at hs
    exact (hp i).ne hs
  have hprim : Finset.univ.gcd w = 1 := by
    apply Nat.eq_of_mul_eq_mul_left hg
    have hs := Finset.gcd_mul_left (s:=Finset.univ) (f:=w) (a:=g)
    simp only [he, normalize_eq] at hs
    rw [mul_one]
    exact hs.symm
  obtain ⟨t,ht,hgood⟩ := h (k+1) (by omega) w hw hwp hprim
  have hg' : 0 < (g : ℝ) := by exact_mod_cast hg
  refine ⟨t/g, div_pos ht hg', fun i => ?_⟩
  rw [← he i, Nat.cast_mul, mul_assoc, mul_left_comm, mul_div_cancel₀ _ hg'.ne']
  simpa only [Nat.cast_add,Nat.cast_one] using hgood i

theorem flip (x : ℝ) : dist (-x) = dist x := by
  unfold dist
  by_cases h : Int.fract x = 0
  · rw [Int.fract_neg_eq_zero.mpr h, h]
  · rw [Int.fract_neg h, sub_sub_cancel, min_comm]

theorem ints (h : Base) {k : ℕ} (hk : 0 < k) (u : Fin k → ℤ) (hu : ∀ i, u i ≠ 0) :
    let S := Finset.univ.image (fun i => (u i).natAbs)
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / ((S.card:ℝ)+1) ≤ dist ((u i:ℝ) * t) := by
  intro S
  have hs : 0 < S.card := Finset.card_pos.mpr
    ⟨_,Finset.mem_image_of_mem (fun i => (u i).natAbs) (Finset.mem_univ (⟨0,hk⟩ : Fin k))⟩
  let v := S.orderEmbOfFin rfl
  have hv (i : Fin S.card) : 0 < v i := by
    have hm : v i ∈ S := S.orderEmbOfFin_mem rfl i
    obtain ⟨a,_,e⟩ := Finset.mem_image.mp hm
    rw [← e]
    exact Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (hu a))
  obtain ⟨t,ht,hg⟩ := scale h hs v v.strictMono hv
  refine ⟨t,ht,fun i => ?_⟩
  have hm : (u i).natAbs ∈ Set.range v := by
    unfold v
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_image_of_mem (fun i => (u i).natAbs) (Finset.mem_univ i)
  obtain ⟨j,hj⟩ := hm
  rcases Int.natAbs_eq_iff.mp hj.symm with e|e
  · rw [e,Int.cast_natCast]
    exact hg j
  · rw [e,Int.cast_neg,Int.cast_natCast,neg_mul,flip]
    exact hg j

def dot {r : ℕ} (a z : Fin r → ℤ) := ∑ j, a j * z j

theorem perturb {r : ℕ} (a z : Fin r → ℤ) (c t : ℤ) (b : Fin r) :
    dot a (fun j => c * z j + if j = b then t else 0) = c * dot a z + a b * t := by
  simp only [dot, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_ite, mul_zero]
  congr 1
  · exact Finset.sum_congr rfl (fun i _ => mul_left_comm _ _ _)
  · simp

theorem avoid {k r : ℕ} (C : Fin k → Fin r → ℤ)
    (hn : ∀ i, ∃ j, C i j ≠ 0) (s : Finset (Fin k)) :
    ∃ z : Fin r → ℤ, ∀ i ∈ s, dot (C i) z ≠ 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨b,hb⟩ := hn a
    obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset
      ((insert a s).image (fun i => -dot (C i) z / C i b))
    refine ⟨fun j => 1*z j + if j = b then t else 0,fun i hi he => ?_⟩
    rw [perturb, one_mul] at he
    by_cases he' : C i b = 0
    · rw [he',zero_mul,add_zero] at he
      rcases Finset.mem_insert.mp hi with rfl|hi'
      · exact hb he'
      · exact hz i hi' he
    apply ht
    refine Finset.mem_image.mpr ⟨i,hi,?_⟩
    rw [show -dot (C i) z = C i b*t by linarith]
    exact Int.mul_ediv_cancel_left _ he'

theorem collide {k r : ℕ} (C : Fin k → Fin r → ℤ)
    (hn : ∀ i, ∃ j, C i j ≠ 0) (b : Fin r) (u v : Fin k)
    (hu : C u b ≠ 0) (hv : C v b = 0) :
    ∃ z : Fin r → ℤ, (∀ i, dot (C i) z ≠ 0) ∧
      (Finset.univ.image (fun i => (dot (C i) z).natAbs)).card < k := by
  obtain ⟨z,hz⟩ := avoid C hn Finset.univ
  let c := fun i => C i b
  let d := fun i => dot (C i) z
  have hd : ∀ i, d i ≠ 0 := fun i => hz i (Finset.mem_univ _)
  let S := Finset.univ.filter fun i => c i ≠ 0
  have hS : S.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩⟩
  obtain ⟨p,hp,hmax⟩ := S.exists_max_image (fun i => -(d i : ℚ) / c i) hS
  have hc : c p ≠ 0 := (Finset.mem_filter.mp hp).2
  have hc' : (c p : ℚ) ≠ 0 := by exact_mod_cast hc
  let e : ℤ := if 0 < c p then |d v| else -|d v|
  have ha : e.natAbs = (d v).natAbs := by
    unfold e
    rcases le_total 0 (d v) with h|h
    · rw [abs_of_nonneg h]
      split <;> simp
    · rw [abs_of_nonpos h]
      split <;> simp
  have hq : (0:ℚ) < (e:ℚ) / c p := by
    have h1 : (0:ℚ) < (|d v| : ℤ) := by exact_mod_cast abs_pos.mpr (hd v)
    unfold e
    split
    · exact div_pos h1 (by exact_mod_cast (by assumption : 0 < c p))
    · exact div_pos_of_neg_of_neg (by rw [Int.cast_neg]; exact neg_lt_zero.mpr h1)
        (by exact_mod_cast (by omega : c p < 0))
  let w := fun j => c p * z j + if j = b then e - d p else 0
  have hw : ∀ i, dot (C i) w = c p * d i + c i * (e - d p) :=
    fun i => perturb (C i) z (c p) (e - d p) b
  refine ⟨w,?_,?_⟩
  · intro i hi
    rw [hw] at hi
    by_cases hci : c i = 0
    · rw [hci,zero_mul,add_zero] at hi
      exact mul_ne_zero hc (hd i) hi
    have hci' : (c i : ℚ) ≠ 0 := by exact_mod_cast hci
    have hle := hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hci⟩)
    have he : -(d i : ℚ) / c i = -(d p : ℚ) / c p + (e:ℚ) / c p := by
      rw [← add_div, div_eq_div_iff hci' hc']
      have hi' : (c p : ℚ) * d i + c i * ((e:ℚ) - d p) = 0 := by exact_mod_cast hi
      linarith
    linarith
  · have hle := Finset.card_image_le (s:=Finset.univ)
      (f:=fun i => (dot (C i) w).natAbs)
    rw [Finset.card_univ,Fintype.card_fin] at hle
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hinj := Finset.card_image_iff.mp
      (show (Finset.univ.image (fun i => (dot (C i) w).natAbs)).card =
        (Finset.univ : Finset (Fin k)).card by simpa using heq)
    have epv : p = v := by
      apply hinj (Finset.mem_univ p) (Finset.mem_univ v)
      change (dot (C p) w).natAbs = (dot (C v) w).natAbs
      rw [hw,hw,show c v = 0 from hv,zero_mul,add_zero,
        show c p * d p + c p * (e - d p) = c p * e by ring,
        Int.natAbs_mul,Int.natAbs_mul,ha]
    exact hc (epv ▸ (show c v = 0 from hv))

theorem rank_one (base : Base) {k : ℕ} (hk : 0 < k) (x : Fin k → ℝ)
    (hn : ∀ i, x i ≠ 0) (C : Fin k → Fin 1 → ℤ) (α : Fin 1 → ℝ)
    (he : ∀ i, x i = ∑ j, (C i j:ℝ) * α j) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/((k:ℝ)+1) ≤ dist (x i * t) := by
  simp only [Fin.sum_univ_one] at he
  have ha : α 0 ≠ 0 := by
    intro h
    exact hn ⟨0,hk⟩ (by rw [he,h,mul_zero])
  have hu : ∀ i, C i 0 ≠ 0 := by
    intro i h
    exact hn i (by rw [he,h,Int.cast_zero,zero_mul])
  obtain ⟨t,ht,hg⟩ := ints base hk (fun i => C i 0) hu
  have hle : (Finset.univ.image (fun i => (C i 0).natAbs)).card ≤ k :=
    Finset.card_image_le.trans (by simp)
  have ok (i : Fin k) : 1/((k:ℝ)+1) ≤ dist ((C i 0:ℝ)*t) := by
    refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) (hg i)
    exact_mod_cast Nat.add_le_add_right hle 1
  rcases ha.lt_or_gt with h|h
  · refine ⟨-(t/α 0),neg_pos.mpr (div_neg_of_pos_of_neg ht h),fun i => ?_⟩
    rw [he,mul_neg,mul_assoc,mul_div_cancel₀ _ ha,flip]
    exact ok i
  · refine ⟨t/α 0,div_pos ht h,fun i => ?_⟩
    rw [he,mul_assoc,mul_div_cancel₀ _ ha]
    exact ok i

theorem higher (base : Base) {k r : ℕ} (hk : 0 < k) (hr : 2 ≤ r)
    (C : Fin k → Fin r → ℤ) (hn : ∀ i, ∃ j, C i j ≠ 0)
    (b : Fin r ↪ Fin k) (D : ℕ) (hd : 0 < D)
    (hb : ∀ i j, C (b i) j = if i = j then (D:ℤ) else 0) :
    ∃ θ : Fin r → ℝ, ∀ i, 1/((k:ℝ)+1) < dist (∑ j, (C i j:ℝ) * θ j) := by
  let p : Fin r := ⟨0,by omega⟩
  let q : Fin r := ⟨1,by omega⟩
  have hqp : q ≠ p := by simp [q,p]
  obtain ⟨z,hz,hlt⟩ := collide C hn p (b p) (b q)
    (by simp [hb,hd.ne']) (by simp [hb,hqp])
  obtain ⟨t,_,ht⟩ := ints base hk (fun i => dot (C i) z) hz
  refine ⟨fun j => (z j : ℝ)*t,fun i => ?_⟩
  have he : ∑ j, (C i j:ℝ)*((z j:ℝ)*t) = (dot (C i) z:ℝ)*t := by
    simp only [dot,Int.cast_sum,Int.cast_mul,Finset.sum_mul,mul_assoc]
  rw [he]
  refine lt_of_lt_of_le (one_div_lt_one_div_of_lt (by positivity) ?_) (ht i)
  exact_mod_cast Nat.add_lt_add_right hlt 1

theorem phases (base : Base) {k : ℕ} (hk : 0 < k) (x : Fin k → ℝ) (hn : ∀ i, x i ≠ 0) :
    (∃ t : ℝ, 0 < t ∧ ∀ i, 1/((k:ℝ)+1) ≤ dist (x i*t)) ∧
    (2 ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range x)) →
      ∃ t : ℝ, 0 < t ∧ ∀ i, 1/((k:ℝ)+1) < dist (x i*t)) := by
  suffices ∀ r, Module.finrank ℚ (Submodule.span ℚ (Set.range x)) = r →
      (∃ t : ℝ, 0 < t ∧ ∀ i, 1/((k:ℝ)+1) ≤ dist (x i*t)) ∧
      (2 ≤ r → ∃ t : ℝ, 0 < t ∧ ∀ i, 1/((k:ℝ)+1) < dist (x i*t)) from this _ rfl
  intro r h
  obtain ⟨b,D,C,α,hd,_,hnc,hb,he,ht⟩ :=
    Conjectures.LonelyRunner.RationalPhaseTransfer k r x hk hn h
  by_cases hr : 2 ≤ r
  · obtain ⟨t,htp,hg⟩ := (ht (1/((k:ℝ)+1))).mpr (higher base hk hr C hnc b D hd hb)
    have good (i) : 1/((k:ℝ)+1) < dist (x i*t) := by
      rw [mul_comm]
      exact hg i
    exact ⟨⟨t,htp,fun i => (good i).le⟩,fun _ => ⟨t,htp,good⟩⟩
  obtain ⟨j,_⟩ := hnc ⟨0,hk⟩
  have hr1 : r = 1 := by have hj := j.isLt; omega
  clear h
  subst r
  exact ⟨rank_one base hk x hn C α he, fun hh => by omega⟩

theorem solve (base : Base) (N : ℕ) (hN : 2 ≤ N) (v : Fin N → ℝ)
    (hv : Function.Injective v) (i : Fin N) :
    (∃ t : ℝ, 0 < t ∧ ∀ j, j ≠ i → 1/(N:ℝ) ≤ dist ((v j-v i)*t)) ∧
    (2 ≤ Module.finrank ℚ (Submodule.span ℚ {x : ℝ | ∃ j, j ≠ i ∧ x = v j-v i}) →
      ∃ t : ℝ, 0 < t ∧ ∀ j, j ≠ i → 1/(N:ℝ) < dist ((v j-v i)*t)) := by
  cases N with
  | zero => omega
  | succ k =>
    let x := fun j : Fin k => v (i.succAbove j) - v i
    have hn : ∀ j, x j ≠ 0 := fun j => sub_ne_zero.mpr (hv.ne (i.succAbove_ne j))
    have he : {w : ℝ | ∃ j, j ≠ i ∧ w = v j-v i} = Set.range x := by
      ext y
      constructor
      · rintro ⟨j,hj,rfl⟩
        obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
        exact ⟨l,rfl⟩
      · rintro ⟨j,rfl⟩
        exact ⟨i.succAbove j,i.succAbove_ne j,rfl⟩
    rw [he, Nat.cast_succ]
    obtain ⟨⟨t,ht,hg⟩,hs⟩ := phases base (by omega : 0 < k) x hn
    constructor
    · refine ⟨t,ht,fun j hj => ?_⟩
      obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
      exact hg l
    · intro hr
      obtain ⟨s,hsp,hsg⟩ := hs hr
      refine ⟨s,hsp,fun j hj => ?_⟩
      obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
      exact hsg l

end SpeedProjection

theorem Conjectures.LonelyRunner.GeneralRealToPrimitiveIntegerReduction : (by
  classical
  let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
  let PrimIntLRC : ℕ → Prop := fun M =>
    ∀ w : Fin (M - 1) → ℕ, StrictMono w → (∀ k : Fin (M - 1), 0 < w k) →
      Finset.univ.gcd w = 1 →
      ∃ t : ℝ, 0 < t ∧ ∀ k : Fin (M - 1), 1 / (M : ℝ) ≤ ρ ((w k : ℝ) * t)
  exact
    (∀ M : ℕ, 2 ≤ M → PrimIntLRC M) →
    (∀ (N : ℕ), 2 ≤ N → ∀ v : Fin N → ℝ, Function.Injective v →
      ∀ i : Fin N, ∃ t : ℝ, 0 < t ∧
        ∀ j : Fin N, j ≠ i → 1 / (N : ℝ) ≤ ρ ((v j - v i) * t)) ∧
    (∀ (N : ℕ), 2 ≤ N → ∀ v : Fin N → ℝ, Function.Injective v →
      ∀ i : Fin N,
        2 ≤ Module.finrank ℚ (Submodule.span ℚ {x : ℝ | ∃ j : Fin N, j ≠ i ∧ x = v j - v i}) →
        ∃ t : ℝ, 0 < t ∧ ∀ j : Fin N, j ≠ i → 1 / (N : ℝ) < ρ ((v j - v i) * t))) := by
  classical
  intro ρ PrimIntLRC base
  exact ⟨fun N hN v hv i => (SpeedProjection.solve base N hN v hv i).1,
    fun N hN v hv i => (SpeedProjection.solve base N hN v hv i).2⟩
