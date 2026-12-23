import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Data.Int.GCD
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Choose
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Pi
import Conjectures.LonelyRunner.RationalAttainmentAndZonotopeDuality

namespace Velocity

open Finset
open scoped Classical

variable {n : ℕ}

private abbrev Word (n : ℕ) := (Σ _ : Finset (Fin n), ℕ)

private noncomputable def words (w : Fin n → ℕ) : Finset (Word n) :=
  (univ.filter (fun T : Finset (Fin n) => T.Nonempty)).sigma
    (fun T => range (T.gcd w))

private theorem total (w : Fin n → ℕ) :
    (words w).card = ∑ T ∈ (univ : Finset (Finset (Fin n))).filter Finset.Nonempty, T.gcd w := by
  simp only [words, card_sigma, card_range]

private theorem valid {w : Fin n → ℕ} {a : Word n} :
    a ∈ words w ↔ a.1.Nonempty ∧ a.2 < a.1.gcd w := by
  simp [words]

private theorem int_at_gcd (w : Fin n → ℕ) (s : Finset (Fin n)) (t : ℝ)
    (h : ∀ i ∈ s, ∃ z : ℤ, (w i:ℝ)*t = z) : ∃ z : ℤ, ((s.gcd w : ℕ):ℝ)*t = z := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨x,hx⟩ := h i (mem_insert_self _ _)
    obtain ⟨y,hy⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    let a := w i
    let b := s.gcd w
    have e : (Nat.gcd a b : ℝ) = (a:ℝ)*Nat.gcdA a b + (b:ℝ)*Nat.gcdB a b := by
      exact_mod_cast Nat.gcd_eq_gcd_ab a b
    refine ⟨x * Nat.gcdA a b + y * Nat.gcdB a b, ?_⟩
    rw [gcd_insert]
    change (Nat.gcd a b:ℝ)*t = _
    rw [e]
    push_cast
    change (a:ℝ)*t = x at hx
    change (b:ℝ)*t = y at hy
    rw [← hx, ← hy]
    ring

private noncomputable def phase (w : Fin n → ℕ) (a : Word n) : ℝ :=
  (a.2:ℝ) / a.1.gcd w

private noncomputable def rep (w : Fin n → ℕ) (a : Word n) (i : Fin n) : ℤ :=
  if i ∈ a.1 then -⌊(w i:ℝ)*phase w a⌋ else 1 + ⌊-((w i:ℝ)*phase w a)⌋

private noncomputable def coord (w : Fin n → ℕ) (a : Word n) (i : Fin n) : ℝ :=
  (rep w a i:ℝ) + (w i:ℝ)*phase w a

private theorem phase_bounds {w : Fin n → ℕ} {a : Word n} (ha : a ∈ words w) :
    0 ≤ phase w a ∧ phase w a < 1 := by
  have h := (valid.mp ha).2
  have hp : (0:ℝ) < a.1.gcd w := by exact_mod_cast Nat.zero_lt_of_lt h
  unfold phase
  exact ⟨by positivity, (div_lt_one hp).mpr (by exact_mod_cast h)⟩

private theorem at_zero {w : Fin n → ℕ} {a : Word n} (ha : a ∈ words w)
    {i : Fin n} (hi : i ∈ a.1) : coord w a i = 0 := by
  have hp : (0:ℝ) < a.1.gcd w := by exact_mod_cast Nat.zero_lt_of_lt (valid.mp ha).2
  obtain ⟨k,hk⟩ := (gcd_dvd hi : a.1.gcd w ∣ w i)
  have he : (w i:ℝ)*phase w a = ((↑(k*a.2) : ℤ):ℝ) := by
    unfold phase
    rw [hk]
    push_cast
    field_simp
  unfold coord rep
  rw [ite_eq_left hi, he, Int.floor_intCast]
  simp

private theorem outside {w : Fin n → ℕ} {a : Word n} {i : Fin n} (hi : i ∉ a.1) :
    0 < coord w a i ∧ coord w a i ≤ 1 := by
  unfold coord rep
  rw [ite_eq_right hi]
  push_cast
  constructor <;> linarith [Int.floor_le (-((w i:ℝ)*phase w a)),
    Int.lt_floor_add_one (-((w i:ℝ)*phase w a))]

private theorem box {w : Fin n → ℕ} {a : Word n} (ha : a ∈ words w) (i : Fin n) :
    0 ≤ coord w a i ∧ coord w a i ≤ 1 := by
  by_cases hi : i ∈ a.1
  · rw [at_zero ha hi]; simp
  · exact ⟨(outside hi).1.le,(outside hi).2⟩


private theorem integral_scalar {w : Fin n → ℕ} (prim : univ.gcd w = 1)
    {t : ℝ} (h : ∀ i, ∃ z : ℤ, (w i:ℝ)*t = z) : ∃ z : ℤ, t = z := by
  obtain ⟨z,hz⟩ := int_at_gcd w univ t (fun i _ => h i)
  exact ⟨z,by simpa [prim] using hz⟩

-- The zero coordinates put every representative on a lower face.
-- Hence the only translation between two representatives is zero.
private theorem rigid {w : Fin n → ℕ} (hp : ∀ i, 0 < w i)
    {a b : Word n} (ha : a ∈ words w) (hb : b ∈ words w) (c : ℤ)
    (h : ∀ i, rep w a i - rep w b i = c * (w i:ℤ)) : a = b ∧ c = 0 := by
  let r := (c:ℝ) + phase w a - phase w b
  have eq (i : Fin n) : coord w a i - coord w b i = (w i:ℝ)*r := by
    have hc : (rep w a i:ℝ) - rep w b i = (c:ℝ) * w i := by exact_mod_cast h i
    unfold r coord
    linarith
  obtain ⟨i,hi⟩ := (valid.mp ha).1
  obtain ⟨j,hj⟩ := (valid.mp hb).1
  have le : r ≤ 0 := by
    by_contra! hpos
    have p : 0 < (w i:ℝ)*r := mul_pos (by exact_mod_cast hp i) hpos
    linarith only [p,eq i,at_zero ha hi,(box hb i).1]
  have ge : 0 ≤ r := by
    by_contra! hneg
    have q : (w j:ℝ)*r < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hp j) hneg
    linarith only [q,eq j,at_zero hb hj,(box ha j).1]
  have hz : r = 0 := le_antisymm le ge
  have cc : c = 0 := by
    obtain ⟨l₁,u₁⟩ := phase_bounds ha
    obtain ⟨l₂,u₂⟩ := phase_bounds hb
    unfold r at hz
    have l : (-1:ℤ) < c := by exact_mod_cast (show (-1:ℝ) < c by linarith)
    have u : c < (1:ℤ) := by exact_mod_cast (show (c:ℝ) < 1 by linarith)
    omega
  have ph : phase w a = phase w b := by
    unfold r at hz
    simpa [cc,sub_eq_zero] using hz
  have sets : a.1 = b.1 := by
    ext x
    have e := eq x
    rw [hz,mul_zero] at e
    constructor
    · intro u
      by_contra v
      linarith only [e,at_zero ha u,(outside (w := w) v).1]
    · intro v
      by_contra u
      linarith only [e,at_zero hb v,(outside (w := w) u).1]
  refine ⟨?_,cc⟩
  have den : (0:ℝ) < a.1.gcd w := by exact_mod_cast Nat.zero_lt_of_lt (valid.mp ha).2
  unfold phase at ph
  rw [← sets] at ph
  have hv : a.2 = b.2 := by
    exact_mod_cast (div_left_inj₀ den.ne').mp ph
  exact Sigma.ext sets (heq_of_eq hv)

private theorem encode {w : Fin n → ℕ} (hp : ∀ i, 0 < w i)
    (z : Fin n → ℤ) (t : ℝ) (tl : 0 ≤ t) (tu : t < 1)
    (b : ∀ i, 0 ≤ (z i:ℝ)+(w i:ℝ)*t ∧ (z i:ℝ)+(w i:ℝ)*t ≤ 1)
    (e : ∃ i, (z i:ℝ)+(w i:ℝ)*t = 0) :
    ∃ a ∈ words w, rep w a = z := by
  let T := univ.filter (fun i => (z i:ℝ)+(w i:ℝ)*t = 0)
  obtain ⟨u,hu⟩ := e
  have hu' : u ∈ T := mem_filter.mpr ⟨mem_univ _,hu⟩
  have pos : 0 < T.gcd w := Nat.pos_of_ne_zero (gcd_ne_zero_iff.mpr ⟨u,hu',(hp u).ne'⟩)
  have pr : (0:ℝ) < T.gcd w := by exact_mod_cast pos
  obtain ⟨k,hk⟩ := int_at_gcd w T t (fun i hi =>
    ⟨-z i,by push_cast; linarith only [(mem_filter.mp hi).2]⟩)
  have kp : 0 ≤ k := by exact_mod_cast (show (0:ℝ) ≤ k by rw [← hk]; positivity)
  have ku : k < ((T.gcd w:ℕ):ℤ) := by
    have lt : (k:ℝ) < T.gcd w := by rw [← hk]; exact (mul_lt_of_lt_one_right pr tu)
    exact_mod_cast lt
  let a : Word n := ⟨T,k.toNat⟩
  have ha : a ∈ words w := valid.mpr ⟨⟨u,hu'⟩,by change k.toNat < T.gcd w; omega⟩
  have ph : phase w a = t := by
    change (k.toNat:ℝ)/T.gcd w = t
    rw [div_eq_iff pr.ne', mul_comm, hk]
    exact_mod_cast Int.toNat_of_nonneg kp
  refine ⟨a,ha,?_⟩
  funext i
  have c := box ha i
  by_cases hi : i ∈ a.1
  · have eq := at_zero ha hi
    unfold coord at eq
    rw [ph] at eq
    have eq' : (z i:ℝ)+(w i:ℝ)*t = 0 := (mem_filter.mp hi).2
    exact_mod_cast (show (rep w a i:ℝ) = z i by linarith)
  · have p : 0 < (z i:ℝ)+(w i:ℝ)*t := (b i).1.lt_of_ne (fun h =>
      hi (mem_filter.mpr ⟨mem_univ i,h.symm⟩))
    have q := (outside (w := w) hi).1
    unfold coord at q c
    rw [ph] at q c
    have l : rep w a i < z i + 1 := by
      exact_mod_cast (show (rep w a i:ℝ) < z i + 1 by linarith only [c.2,p])
    have u' : z i < rep w a i + 1 := by
      exact_mod_cast (show (z i:ℝ) < rep w a i + 1 by linarith only [(b i).2,q])
    omega


-- Move along the kernel until some coordinate first hits zero.
private theorem normalize {w : Fin n → ℕ} (hn : 2 ≤ n) (hp : ∀ i, 0 < w i)
    (x : Fin n → ℝ) (b : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (t : ℝ) (z : Fin n → ℤ)
    (hx : ∀ i, x i = z i + w i * t) :
    ∃ a ∈ words w, ∃ s : ℝ, ∀ i, x i = (rep w a i:ℝ) + w i * s := by
  let f := fun i => x i/(w i:ℝ)
  obtain ⟨j,_,hj⟩ := exists_min_image univ f
    (show (univ : Finset (Fin n)).Nonempty from ⟨⟨0,by omega⟩,mem_univ _⟩)
  let r := f j
  let u := t-r
  let Z := fun i => z i + (w i:ℤ)*⌊u⌋
  have wp (i) : (0:ℝ) < w i := by exact_mod_cast hp i
  have rp : 0 ≤ r := div_nonneg (b j).1 (wp j).le
  have he (i) : (Z i:ℝ) + w i * Int.fract u = x i - w i*r := by
    unfold Z Int.fract
    rw [hx i]
    push_cast
    unfold u
    ring
  have hb (i) : 0 ≤ (Z i:ℝ) + w i * Int.fract u ∧ (Z i:ℝ) + w i * Int.fract u ≤ 1 := by
    rw [he]
    have hi : r ≤ x i/(w i:ℝ) := hj i (mem_univ i)
    constructor
    · linarith only [(le_div_iff₀ (wp i)).mp hi]
    · linarith only [mul_nonneg (wp i).le rp,(b i).2]
  have zero : (Z j:ℝ) + w j * Int.fract u = 0 := by
    rw [he]
    unfold r f
    rw [mul_div_cancel₀ _ (wp j).ne',sub_self]
  obtain ⟨a,ha,ea⟩ := encode hp Z (Int.fract u) (Int.fract_nonneg _) (Int.fract_lt_one _)
    hb ⟨j,zero⟩
  refine ⟨a,ha,Int.fract u + r,?_⟩
  intro i
  rw [ea]
  linarith only [he i]


private theorem count_points {m : ℕ} {w : Fin n → ℕ} (hn : 2 ≤ n) (hp : ∀ i, 0 < w i)
    (U : (Fin n → ℤ) →ₗ[ℤ] (Fin m → ℤ)) (sur : Function.Surjective U)
    (ker : ∀ x, U x = 0 ↔ ∃ c : ℤ, ∀ j, x j = c * (w j:ℤ)) :
    ∃ P : Finset (Fin m → ℤ),
      (∀ y, y ∈ P ↔ ∃ x : Fin n → ℝ, (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
        ∀ r, (∑ j, x j * (U (Pi.single j 1) r:ℝ)) = (y r:ℝ)) ∧
      P.card = (words w).card := by
  let F := fun a => U (rep w a)
  have project (a : Word n) (x : Fin n → ℝ) (s : ℝ)
      (hx : ∀ i, x i = (rep w a i:ℝ) + w i * s) (r : Fin m) :
      ∑ i, x i * (U (Pi.single i 1) r:ℝ) = (F a r:ℝ) := by
    let W := fun i => (w i:ℤ)
    have hw : U W = 0 := (ker W).mpr ⟨1,by simp [W]⟩
    have e : (∑ i, (w i:ℝ) * (U (Pi.single i 1) r:ℝ)) = 0 := by
      simpa only [W,hw,Pi.zero_apply,Int.cast_zero,Int.cast_natCast] using RacePolytope.mat U W r
    calc
      _ = ∑ i, ((rep w a i:ℝ) * (U (Pi.single i 1) r:ℝ) +
            (w i:ℝ) * (U (Pi.single i 1) r:ℝ) * s) := by
          apply sum_congr rfl
          intro i _
          rw [hx]
          ring
      _ = _ := by
          rw [sum_add_distrib,← sum_mul,e,zero_mul,add_zero]
          exact RacePolytope.mat U _ r
  refine ⟨(words w).image F, ?_,card_image_iff.mpr ?_⟩
  · intro y
    constructor
    · intro hy
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
      exact ⟨coord w a,box ha,project a (coord w a) (phase w a) (fun _ => rfl)⟩
    · rintro ⟨x,b,hx⟩
      obtain ⟨t,z,hz⟩ := RacePolytope.lift w U sur ker x y hx
      obtain ⟨a,ha,s,hs⟩ := normalize hn hp x b t z hz
      refine mem_image.mpr ⟨a,ha,?_⟩
      funext r
      exact_mod_cast (project a x s hs r).symm.trans (hx r)
  · intro a ha b hb eq
    have hu : U (rep w a - rep w b) = 0 := by rw [map_sub,sub_eq_zero]; exact eq
    obtain ⟨c,hc⟩ := (ker _).mp hu
    exact (rigid hp ha hb c hc).1

private noncomputable def gap (x : ℝ) : ℝ :=
  min (Int.fract x) (1 - Int.fract x)

private theorem from_band {d x : ℝ} (hd : 0 < d) (z : ℤ)
    (lo : (z : ℝ) + d ≤ x) (hi : x ≤ (z : ℝ) + 1 - d) : d ≤ gap x := by
  have hf : ⌊x⌋ = z := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  unfold gap Int.fract
  rw [hf]
  exact le_min (by linarith) (by linarith)

private theorem gap_move {d e x y : ℝ} (hd : 0 < d) (hx : e ≤ gap x)
    (ha : x - (e - d) ≤ y) (hb : y ≤ x + (e - d)) : d ≤ gap y := by
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp hx
  unfold Int.fract at h₁ h₂
  exact from_band hd ⌊x⌋ (by linarith) (by linarith)

private theorem gap_period (x : ℝ) (z : ℤ) : gap (x + z) = gap x := by
  unfold gap
  rw [Int.fract_add_intCast]


private noncomputable def margin (m : ℕ) : ℝ := 1 / ((m+1 : ℕ) : ℝ)

private def Below (n : ℕ) : Prop :=
  ∀ M : ℕ, 2 ≤ M → M ≤ n →
    ∀ v : Fin (M-1) → ℕ, StrictMono v → (∀ j, 0 < v j) →
      Finset.univ.gcd v = 1 →
      ∃ t : ℝ, 0 < t ∧ ∀ j, 1 / (M:ℝ) ≤ gap ((v j : ℝ) * t)

private theorem margin_pos (m : ℕ) : 0 < margin m := by
  unfold margin
  positivity

private theorem margin_le {m n : ℕ} (h : m ≤ n) : margin n ≤ margin m := by
  unfold margin
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (by exact_mod_cast Nat.add_le_add_right h 1)

-- Remove a common divisor before invoking the smaller primitive case.
private theorem small_block {n k : ℕ} (ih : Below n) (hk : 0 < k) (hkn : k < n)
    (v : Fin k → ℕ) (hs : StrictMono v) (hp : ∀ i, 0 < v i) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, margin k ≤ gap ((v i : ℝ) * t) := by
  let g := Finset.univ.gcd v
  let w := fun i => v i / g
  let i₀ : Fin k := ⟨0,hk⟩
  have hg : 0 < g := Nat.pos_of_ne_zero (Finset.gcd_ne_zero_iff.mpr
    ⟨i₀, Finset.mem_univ _, (hp i₀).ne'⟩)
  have he (i) : w i * g = v i :=
    Nat.div_mul_cancel (Finset.gcd_dvd (Finset.mem_univ i))
  have hw : StrictMono w := by
    intro i j hij
    by_contra! h
    have nm := Nat.mul_le_mul_right g h
    rw [he, he] at nm
    exact (not_le_of_gt (hs hij)) nm
  have hpos (i) : 0 < w i := by
    by_contra! hz
    have ha := he i
    rw [Nat.eq_zero_of_le_zero hz, zero_mul] at ha
    exact (hp i).ne ha
  have prim : Finset.univ.gcd w = 1 :=
    Finset.gcd_div_eq_one (Finset.mem_univ i₀) (hp i₀).ne'
  obtain ⟨t, ht, ht'⟩ := ih (k+1) (by omega) hkn w hw hpos prim
  refine ⟨t / (g:ℝ), div_pos ht (by exact_mod_cast hg), ?_⟩
  intro i
  have hr : (v i : ℝ) = (w i : ℝ) * (g:ℝ) := by exact_mod_cast (he i).symm
  have hn : (g:ℝ) ≠ 0 := by positivity
  rw [hr, mul_assoc, mul_div_cancel₀ _ hn]
  exact ht' i



-- Move within the span of w and v to the first equality of two
-- positive speeds. We arrange that the slowest speed stays positive.
set_option maxHeartbeats 850000 in
private theorem collision_aux {w : Fin n → ℕ} (hs : StrictMono w) (hp : ∀ i, 0 < w i)
    (v : Fin n → ℤ) (o : Fin n) (ho : o.val = 0)
    (neg : ∃ i, (w o:ℤ)*v i < (w i:ℤ)*v o) :
    ∃ a b : ℤ, ∃ f : Fin n → ℕ,
      (∀ i, (f i:ℤ) = a * (w i:ℤ) + b * v i) ∧ (∀ i, 0 < f i) ∧
        ¬Function.Injective f := by
  obtain ⟨k,hk⟩ := neg
  have ko : k ≠ o := by intro e; rw [e] at hk; exact (lt_irrefl _) hk
  let S := (univ : Finset (Fin n)).erase o
  have mem (i : Fin n) : i ∈ S ↔ i ≠ o := by simp [S]
  let R := fun i => ((v i:ℝ) - v o)/((w i:ℝ) - w o)
  have pd (i : Fin n) (h : i ≠ o) : (0:ℝ) < (w i:ℝ) - w o := by
    apply sub_pos.mpr
    exact_mod_cast hs (lt_of_le_of_ne (show o ≤ i from Fin.le_def.mpr (by omega)) h.symm)
  obtain ⟨j,hj,hmin⟩ := exists_min_image S R ⟨k,(mem k).mpr ko⟩
  have jo := (mem j).mp hj
  let a := v o - v j
  let b := (w j:ℤ) - w o
  let g := fun i => a * (w i:ℤ) + b * v i
  have gpos : 0 < g o := by
    have low : R k < (v o:ℝ)/w o := by
      have neg' : (w o:ℝ)*v k < (w k:ℝ)*v o := by exact_mod_cast hk
      unfold R
      rw [div_lt_div_iff₀ (pd k ko) (by exact_mod_cast hp o)]
      linarith
    have lt := lt_of_le_of_lt (hmin k ((mem k).mpr ko)) low
    have lm := (div_lt_div_iff₀ (pd j jo) (by exact_mod_cast hp o : (0:ℝ) < w o)).mp lt
    have gg : 0 < ((v o:ℝ)-v j) * w o + ((w j:ℝ)-w o) * v o := by linarith only [lm]
    unfold g a b
    exact_mod_cast gg
  have ge (i : Fin n) : g o ≤ g i := by
    by_cases h : i = o
    · exact h ▸ le_rfl
    have le := (div_le_div_iff₀ (pd j jo) (pd i h)).mp (hmin i ((mem i).mpr h))
    have eq : ((v o:ℝ)-v j)*w o + ((w j:ℝ)-w o)*v o ≤
        ((v o:ℝ)-v j)*w i + ((w j:ℝ)-w o)*v i := by linarith only [le]
    unfold g a b
    exact_mod_cast eq
  have positive (i : Fin n) : 0 < g i := lt_of_lt_of_le gpos (ge i)
  have same : g o = g j := by unfold g a b; ring
  refine ⟨a,b,fun i => (g i).toNat, fun i => Int.toNat_of_nonneg (positive i).le,
    fun i => by change 0 < (g i).toNat; have h := positive i; omega, ?_⟩
  intro inj
  exact jo (inj (congrArg Int.toNat same.symm))

private theorem collision {w : Fin n → ℕ} (hn : 2 ≤ n) (hs : StrictMono w)
    (hp : ∀ i, 0 < w i) (v : Fin n → ℤ)
    (notline : ¬∃ r : ℝ, ∀ i, (v i:ℝ) = (w i:ℝ)*r) :
    ∃ a b : ℤ, ∃ f : Fin n → ℕ,
      (∀ i, (f i:ℤ) = a * (w i:ℤ) + b * v i) ∧ (∀ i, 0 < f i) ∧
        ¬Function.Injective f := by
  let o : Fin n := ⟨0,by omega⟩
  have ex : ∃ i, (w o:ℤ)*v i ≠ (w i:ℤ)*v o := by
    by_contra! h
    apply notline
    refine ⟨(v o:ℝ)/w o,?_⟩
    intro i
    rw [← mul_div_assoc, eq_div_iff (by exact_mod_cast (hp o).ne' : (w o:ℝ) ≠ 0),mul_comm]
    exact_mod_cast (show (w o:ℤ) * v i = (w i:ℤ) * v o from h i)
  obtain ⟨i,hi⟩ := ex
  rcases hi.lt_or_gt with h|h
  · exact collision_aux hs hp v o rfl ⟨i,h⟩
  · obtain ⟨a,b,f,e,p,q⟩ := collision_aux hs hp (fun j => -v j) o rfl
      ⟨i,by simp only [mul_neg, neg_lt_neg_iff]; exact h⟩
    exact ⟨a,-b,f,fun j => by simpa only [neg_mul,mul_neg] using e j,p,q⟩


private theorem repeats (hn : 2 ≤ n) (ih : Below n)
    (f : Fin n → ℕ) (hp : ∀ i, 0 < f i) (rep' : ¬Function.Injective f) :
    ∃ t : ℝ, ∀ i, 1/(n:ℝ) ≤ gap ((f i:ℝ)*t) := by
  let S := univ.image f
  have hpS (x) (hx : x ∈ S) : 0 < x := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact hp i
  have lt : S.card < n := by
    have le : S.card ≤ n := by simpa using (card_image_le (s := univ) (f := f))
    refine lt_of_le_of_ne le ?_
    intro e
    have inj : Set.InjOn f (↑(univ : Finset (Fin n)) : Set (Fin n)) :=
      card_image_iff.mp (by simpa [S] using e)
    exact rep' (fun i j eq => inj (mem_univ i) (mem_univ j) eq)
  have ne : 0 < S.card := card_pos.mpr
    ⟨_,mem_image_of_mem f (mem_univ (⟨0,by omega⟩ : Fin n))⟩
  let g := S.orderEmbOfFin rfl
  obtain ⟨t,_,good⟩ := small_block ih ne lt g g.strictMono
    (fun j => hpS _ (orderEmbOfFin_mem _ _ j))
  refine ⟨t,?_⟩
  intro i
  have mem : f i ∈ Set.range g := by
    rw [show Set.range g = (↑S : Set ℕ) from range_orderEmbOfFin _ _]
    exact mem_image_of_mem f (mem_univ _)
  obtain ⟨j,hj⟩ := mem
  rw [← hj]
  refine le_trans ?_ (good j)
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (by exact_mod_cast (show S.card+1 ≤ n from lt))

private theorem two_choose (n : ℕ) : 2 * Nat.choose (n+1) 2 = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.choose_succ_succ _ 1, Nat.choose_one_right, mul_add]
    change 2*(n+1)+2*Nat.choose (n+1) 2 = _
    rw [ih]
    ring

private theorem scale_gap {B : ℕ} (hn : 2 ≤ n) (e : 2*B = n*(n+1)) :
    1/(n:ℝ) - margin n = (1/2:ℝ)*(1/(B:ℝ)) := by
  have pos : 0 < n := by omega
  have eq : 2*(B:ℝ) = (n:ℝ)*((n:ℝ)+1) := by exact_mod_cast e
  unfold margin
  push_cast
  rw [one_div_mul_one_div,eq]
  field_simp
  ring

private theorem positive_time {w : Fin n → ℕ} (t : ℝ)
    (ok : ∀ i, margin n ≤ gap ((w i:ℝ)*t)) :
    ∃ u : ℝ, 0 < u ∧ ∀ i, margin n ≤ gap ((w i:ℝ)*u) := by
  let k := 1 - ⌊t⌋
  refine ⟨t+(k:ℝ), ?_, ?_⟩
  · unfold k
    push_cast
    linarith [Int.floor_le t]
  · intro i
    rw [mul_add, show (w i:ℝ) * (k:ℝ) = (((w i:ℤ)*k:ℤ):ℝ) by push_cast; rfl,
      gap_period]
    exact ok i


-- Rounding the second coefficient costs at most half a step. The
-- choice B = (n+1 choose 2) gives exactly the available slack.
private theorem transfer {w : Fin n → ℕ} (hn : 2 ≤ n) (B : ℕ)
    (e : 2*B = n*(n+1)) (v : Fin n → ℤ) (t : ℝ)
    (small : ∀ i, |(v i:ℝ) + (w i:ℝ)*t| ≤ 1/(B:ℝ))
    (a b : ℤ) (f : Fin n → ℕ) (rel : ∀ i, (f i:ℤ) = a * (w i:ℤ) + b * v i)
    (s : ℝ) (good : ∀ i, 1/(n:ℝ) ≤ gap ((f i:ℝ)*s)) :
    ∃ u : ℝ, 0 < u ∧ ∀ i, margin n ≤ gap ((w i:ℝ)*u) := by
  let k := ⌊(b:ℝ)*s+1/2⌋
  let r := (b:ℝ)*s - k
  have hr : |r| ≤ 1/2 := by
    unfold r k
    exact abs_le.mpr ⟨by linarith [Int.floor_le ((b:ℝ)*s+1/2)],
      by linarith [Int.lt_floor_add_one ((b:ℝ)*s+1/2)]⟩
  let u := (a:ℝ)*s - r*t
  apply positive_time u
  intro i
  have cost : |r*((v i:ℝ)+(w i:ℝ)*t)| ≤ 1/(n:ℝ) - margin n := by
    rw [abs_mul,scale_gap hn e]
    exact mul_le_mul hr (small i) (abs_nonneg _) (by norm_num)
  have he : (f i:ℝ)*s - r*((v i:ℝ)+(w i:ℝ)*t) =
      (w i:ℝ)*u + ((k * v i:ℤ):ℝ) := by
    have rr : (f i:ℝ) = (a:ℝ) * w i + b * (v i:ℝ) := by exact_mod_cast rel i
    rw [rr]
    push_cast
    unfold u r
    ring
  rw [← gap_period _ (k * v i), ← he]
  exact gap_move (margin_pos n) (good i)
    (by linarith only [(abs_le.mp cost).2]) (by linarith only [(abs_le.mp cost).1])

private def Bad (w : Fin n → ℕ) : Prop :=
  ¬∃ t : ℝ, 0 < t ∧ ∀ i, margin n ≤ gap ((w i:ℝ)*t)

private theorem short_direction {w : Fin n → ℕ} (hn : 2 ≤ n) (ih : Below n)
    (hs : StrictMono w) (hp : ∀ i, 0 < w i) (prim : univ.gcd w = 1) (bad : Bad w)
    (B : ℕ) (e : 2*B = n*(n+1)) (v : Fin n → ℤ) (t : ℝ)
    (small : ∀ i, |(v i:ℝ) + (w i:ℝ)*t| ≤ 1/(B:ℝ)) :
    ∃ c : ℤ, ∀ i, v i = c * (w i:ℤ) := by
  by_cases onLine : ∃ r : ℝ, ∀ i, (v i:ℝ) = (w i:ℝ)*r
  · obtain ⟨r,h⟩ := onLine
    obtain ⟨c,hc⟩ := integral_scalar prim (t := r) (fun i => ⟨v i,(h i).symm⟩)
    refine ⟨c,?_⟩
    intro i
    have hi := h i
    rw [hc,mul_comm] at hi
    exact_mod_cast hi
  obtain ⟨a,b,f,q,p,j⟩ := collision hn hs hp v onLine
  obtain ⟨s,h⟩ := repeats hn ih f p j
  exact False.elim (bad (transfer hn B e v t small a b f q s h))


private def residue (B : ℕ) (hB : 0 < B) (x : ℤ) : Fin B :=
  ⟨(x % (B:ℤ)).toNat, by
    have := Int.emod_lt_of_pos x (by exact_mod_cast hB : (0:ℤ) < B)
    omega⟩

private theorem residue_eq {B : ℕ} (hB : 0 < B) {x y : ℤ}
    (h : residue B hB x = residue B hB y) : ∃ v : ℤ, x-y = (B:ℤ)*v := by
  have he := congrArg Fin.val h
  change (x % (B:ℤ)).toNat = (y % (B:ℤ)).toNat at he
  have nz : (B:ℤ) ≠ 0 := by positivity
  have eq : x % (B:ℤ) = y % (B:ℤ) := by
    rw [← Int.toNat_of_nonneg (Int.emod_nonneg x nz), he,
      Int.toNat_of_nonneg (Int.emod_nonneg y nz)]
  refine ⟨(x-y)/(B:ℤ), ?_⟩
  have a := Int.emod_add_mul_ediv (x-y) (B:ℤ)
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eq,zero_add] at a
  exact a.symm

private theorem small_vector {w : Fin n → ℕ} {a b : Word n}
    (ha : a ∈ words w) (hb : b ∈ words w) {B : ℕ} (hB : 0 < B)
    (d : ℤ) (v : Fin n → ℤ)
    (hv : ∀ i, rep w a i - rep w b i + d*w i = (B:ℤ)*v i) :
    ∃ t : ℝ, ∀ i, |(v i:ℝ)+(w i:ℝ)*t| ≤ 1/(B:ℝ) := by
  have bp : (0:ℝ) < B := by exact_mod_cast hB
  let t := (phase w a - phase w b - (d:ℝ)) / B
  refine ⟨t,?_⟩
  intro i
  have he : (rep w a i:ℝ) - rep w b i + (d:ℝ)*w i = (B:ℝ)*v i := by
    exact_mod_cast hv i
  have eq : (v i:ℝ) + (w i:ℝ)*t = (coord w a i - coord w b i) / B := by
    unfold coord t
    rw [← mul_div_assoc,eq_div_iff bp.ne',add_mul,div_mul_cancel₀ _ bp.ne']
    linarith only [he]
  rw [eq,abs_div,abs_of_pos bp]
  exact div_le_div_of_nonneg_right
    (abs_le.mpr ⟨by linarith only [(box ha i).1,(box hb i).2],
      by linarith only [(box ha i).2,(box hb i).1]⟩) bp.le

private theorem fin_diff {B : ℕ} {a b : Fin B} {c : ℤ}
    (eq : (B:ℤ)*c - ((a.val:ℤ)-b.val) = 0) : a = b := by
  have ha : (a.val:ℤ) < B := by exact_mod_cast a.isLt
  have hb : (b.val:ℤ) < B := by exact_mod_cast b.isLt
  have h : (a.val:ℤ) % B = (b.val:ℤ) % B :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (by rw [← sub_eq_zero.mp eq]; simp)
  rw [Int.emod_eq_of_lt (by omega) ha,Int.emod_eq_of_lt (by omega) hb] at h
  exact Fin.ext (by exact_mod_cast h)


-- Count in the full n-dimensional residue box with one extra phase
-- index. This avoids having to choose coordinates on the quotient.
set_option maxHeartbeats 850000 in
private theorem ceiling {w : Fin n → ℕ} (hn : 2 ≤ n) (ih : Below n)
    (hs : StrictMono w) (hp : ∀ i, 0 < w i) (prim : univ.gcd w = 1) (bad : Bad w) :
    (words w).card ≤ (Nat.choose (n+1) 2)^(n-1) := by
  let B := Nat.choose (n+1) 2
  have bc : 2*B = n*(n+1) := two_choose n
  have bn : 0 < n*(n+1) := by positivity
  have bp : 0 < B := by omega
  let D := words w ×ˢ (univ : Finset (Fin B))
  let F := fun (x : Word n × Fin B) (i : Fin n) =>
    residue B bp (rep w x.1 i + (x.2.val:ℤ)*w i)
  have inj : Set.InjOn F (↑D : Set (Word n × Fin B)) := by
    rintro ⟨a,r⟩ ha ⟨b,s⟩ hb eq
    have av : a ∈ words w := (mem_product.mp ha).1
    have bv : b ∈ words w := (mem_product.mp hb).1
    let d := (r.val:ℤ)-s.val
    have aux (i : Fin n) : ∃ v : ℤ, rep w a i - rep w b i + d*w i = (B:ℤ)*v := by
      have ei : residue B bp (rep w a i + (r.val:ℤ)*w i) =
          residue B bp (rep w b i + (s.val:ℤ)*w i) := congrFun eq i
      obtain ⟨v,hv⟩ := residue_eq bp ei
      exact ⟨v,by unfold d; linarith only [hv]⟩
    choose v hv using aux
    obtain ⟨t,small⟩ := small_vector av bv bp d v hv
    obtain ⟨c,hc⟩ := short_direction hn ih hs hp prim bad B bc v t small
    have same (i : Fin n) : rep w a i - rep w b i = ((B:ℤ)*c - d)*w i := by
      have h := hv i
      rw [hc i] at h
      linarith only [h]
    obtain ⟨e,z⟩ := rigid hp av bv _ same
    exact Prod.ext e (fin_diff z)
  have bound : D.card ≤ (univ : Finset (Fin n → Fin B)).card :=
    card_le_card_of_injOn F (fun _ _ => mem_univ _) inj
  rw [card_univ,Fintype.card_pi_const,Fintype.card_fin] at bound
  have dc : D.card = (words w).card * B := by simp [D]
  apply Nat.le_of_mul_le_mul_right _ bp
  rw [← dc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  exact bound

end Velocity

set_option maxHeartbeats 1800000 in
theorem Conjectures.LonelyRunner.MssZonotopeBinomialVelocityCeiling : (by
  classical
  let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
  let PrimIntLRC : ℕ → Prop := fun M =>
    ∀ w : Fin (M - 1) → ℕ, StrictMono w → (∀ k : Fin (M - 1), 0 < w k) →
      Finset.univ.gcd w = 1 →
      ∃ t : ℝ, 0 < t ∧ ∀ k : Fin (M - 1), 1 / (M : ℝ) ≤ ρ ((w k : ℝ) * t)
  exact
    (∀ (n : ℕ), 2 ≤ n → ∀ w : Fin n → ℕ, (∀ j : Fin n, 0 < w j) → Finset.univ.gcd w = 1 →
      ∀ (U : ((Fin n → ℤ) →ₗ[ℤ] (Fin (n - 1) → ℤ))),
        Function.Surjective U →
        (∀ x : Fin n → ℤ, (U x = 0 ↔ ∃ c : ℤ, ∀ j : Fin n, x j = c * (w j : ℤ))) →
        ∃ P : Finset (Fin (n - 1) → ℤ),
          (∀ y : (Fin (n - 1) → ℤ),
            (y ∈ P ↔
              ∃ lam : (Fin n → ℝ),
                (∀ j : Fin n, 0 ≤ lam j ∧ lam j ≤ 1) ∧
                ∀ r : Fin (n - 1),
                  (∑ j : Fin n, lam j * (U (Pi.single j 1) r : ℝ)) = (y r : ℝ))) ∧
          P.card =
            ∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter Finset.Nonempty, T.gcd w) ∧
    (∀ (n : ℕ), 2 ≤ n →
      let N : ℕ := n + 1
      (∀ M : ℕ, 2 ≤ M → M ≤ n → PrimIntLRC M) →
      ∀ w : Fin n → ℕ, StrictMono w → (∀ j : Fin n, 0 < w j) →
        Finset.univ.gcd w = 1 →
        (¬ ∃ t : ℝ, 0 < t ∧ ∀ j : Fin n, 1 / (N : ℝ) ≤ ρ ((w j : ℝ) * t)) →
        (∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter Finset.Nonempty, T.gcd w) ≤
          (Nat.choose N 2) ^ (n - 1))) := by
  classical
  intro ρ PrimIntLRC
  constructor
  · intro n hn w hp _ U sur ker
    rw [← Velocity.total w]
    exact Velocity.count_points hn hp U sur ker
  · intro n hn N ih w hs hp prim bad
    rw [← Velocity.total w]
    exact Velocity.ceiling hn ih hs hp prim bad
