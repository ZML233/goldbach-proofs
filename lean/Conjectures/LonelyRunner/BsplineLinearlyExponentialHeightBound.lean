import Mathlib
import Conjectures.LonelyRunner.GeneralTentFourierHeightBound

open Finset FiniteSpeed
namespace EnergySieve
variable {n l m H : ℕ}
theorem energy {ι : Type} [Fintype ι] (d : ι → ℝ) :
    (Fintype.card ι)^2 ≤ (univ.image d).card *
    (univ.filter (fun i : ι × ι => d i.1 - d i.2 = 0)).card := by
  let A := univ.image d
  let S (a : ℝ) := univ.filter (fun i => d i = a)
  let P := univ.filter (fun i : ι × ι => d i.1 - d i.2 = 0)
  have card : Fintype.card ι = ∑ a ∈ A, (S a).card := by
    rw [← card_univ]
    exact card_eq_sum_card_fiberwise (f:=d) (fun i hi => mem_image_of_mem d hi)
  have pairs : P.card = ∑ a ∈ A, (S a).card^2 := by
    rw [card_eq_sum_card_fiberwise (f:=fun i : ι × ι => d i.1) (t:=A) (s:=P)
      (fun i _ => mem_image_of_mem d (mem_univ _))]
    apply sum_congr rfl
    intro a _
    rw [sq,←card_product]
    congr 1
    ext i
    simp [P,S,sub_eq_zero]
    exact ⟨fun ⟨h,e⟩ => ⟨e,h.symm.trans e⟩,fun ⟨h,e⟩ => ⟨h.trans e.symm,h⟩⟩
  change _ ≤ A.card * P.card
  rw [card,pairs]
  exact sq_sum_le_card_mul_sum_sq

theorem inv (x : ℝ) : (starRingEnd ℂ) (wave x) = wave (-x) := by
  unfold wave
  rw [← Complex.exp_conj]
  simp [show (starRingEnd ℂ) 2 = 2 by rw [show (2 : ℂ) = 1+1 from one_add_one_eq_two.symm,map_add,map_one]]

theorem pairs {ι : Type} [Fintype ι] (d p : ι → ℝ) (u : ι)
    (hc : ∀ i j, d i = d j → p i = p j)
    (B : ℝ) (h : ∀ t : ℝ, ‖∑ i, wave (d i * t - p i)‖ ≤ B) :
    (Fintype.card ι:ℝ)^2 ≤ ((univ.image d).card:ℝ) * B^2 := by
  let D := fun i : ι × ι => d i.1 - d i.2
  let P := fun i : ι × ι => p i.1 - p i.2
  have hep : (Fintype.card ι:ℝ)^2 ≤ ((univ.image d).card:ℝ) *
      ((univ.filter (fun i => D i = 0)).card:ℝ) := by exact_mod_cast energy d
  apply hep.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have z : D (u,u) = 0 := sub_self _
  rw [← z]
  apply fiber D P
  · intro i hi
    rw [z] at hi
    exact (sub_eq_zero.mpr (hc _ _ (sub_eq_zero.mp hi))).trans (sub_self _).symm
  · intro t
    let f (i : ι) := wave (d i * t - p i)
    have eq : (∑ i, wave (D i*t - P i)) = (∑ i, f i) * (starRingEnd ℂ) (∑ i, f i) := by
      rw [Fintype.sum_prod_type,map_sum,sum_mul_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      unfold f
      rw [inv,←wave_sum]
      congr 1
      simp only [D,P]
      ring
    rw [eq,norm_mul,starRingEnd_apply,norm_star,←sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (h t) 2
end EnergySieve

open Finset FiniteSpeed
namespace EnergySieve
variable {n l m H : ℕ}
theorem bound_sq (hn : 1 ≤ n) (hm : 0 < m) (hl : (l*m+1)^n < (2^l)^2)
    (w x : Fin n → ℝ)
    (hc : ∀ a b : Words n l m, phase a w = phase b w → phase a x = phase b x) :
    ∃ t : ℝ, ∀ i, gap (w i*t - x i) < 1/(m:ℝ) := by
  by_contra! avoid
  have mr : 0 < (m : ℝ) := by exact_mod_cast hm
  let B : ℝ := ((m:ℝ)/2 * (m:ℝ)^(n-1)) ^ l
  let u : Words n l m := fun _ _ => ⟨0,hm⟩
  have h (t : ℝ) :
      ‖∑ a : Words n l m, wave (phase a w * t - phase a x)‖ ≤ B := by
    let y := fun i => w i*t - x i
    have e (a : Words n l m) : phase a w * t - phase a x = phase a y := by
      simp only [phase, sum_mul,← sum_sub_distrib,y,mul_sub, mul_assoc]
    simp_rw [e]
    rw [← expand, norm_pow]
    obtain ⟨i,hi⟩ := avoid t
    exact pow_le_pow_left₀ (norm_nonneg _) (far m y _ mr i hi) _
  have k := pairs (fun a : Words n l m => phase a w) (fun a => phase a x) u hc B h
  have c : Fintype.card (Words n l m) = (m^l)^n := by simp [Words,Fintype.card_fun]
  have eb : B * 2^l = ((m:ℝ)^l)^n := by
    unfold B
    rw [← mul_pow,show (m:ℝ)/2 * (m:ℝ)^(n-1) * 2 = (m:ℝ)^(n-1)*m by ring,
      ← pow_succ, Nat.sub_add_cancel hn, ← pow_mul,Nat.mul_comm,pow_mul]
  rw [c, Nat.cast_pow, Nat.cast_pow, ← eb, mul_pow] at k
  have hb : 0 < B^2 := by unfold B; positivity
  have a := (image_bound (l:=l) (m:=m) w).trans_lt hl
  have b : (((univ.image (fun a : Words n l m => phase a w)).card):ℝ) < ((2 : ℝ)^l)^2 :=
    by exact_mod_cast a
  rw [mul_comm] at k
  exact (mul_lt_mul_of_pos_right b hb).not_ge k
end EnergySieve

open Finset FiniteSpeed
namespace EnergySieve
variable {n l m H : ℕ}
theorem growth (h : 3 ≤ n) : 2*n^4+1 ≤ 16^(n-1) := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have u : n+1 ≤ 2*n := by omega
    have h4 := Nat.pow_le_pow_left u 4
    rw [mul_pow] at h4
    calc
      _ ≤ 16*(2*n^4+1) := by omega
      _ ≤ 16*16^(n-1) := Nat.mul_le_mul_left 16 ih
      _ = _ := by rw [←pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ n)]; rfl

theorem sizes (hn : 2 ≤ n) :
    let q := n*(n+1)
    let k := 2*(n-1)*n+1
    k*q ≤ 2*n^4 ∧ (k*q+1)^n < (2^k)^2 := by
  dsimp only
  have hk : (2*(n-1)*n+1)*(n*(n+1)) ≤ 2*n^4 := by
    cases n with
    | zero => simp
    | succ a =>
      rw [Nat.succ_sub_one]
      nlinarith [Nat.zero_le (a^2)]
  refine ⟨hk,?_⟩
  rcases eq_or_lt_of_le hn with hn|hn
  · subst n
    norm_num
  have g := growth hn
  calc
    _ ≤ (16^(n-1))^n := Nat.pow_le_pow_left (by omega) n
    _ = 2^(4*(n-1)*n) := by rw [show 16 = (2:ℕ)^4 by rfl,←pow_mul,←pow_mul,mul_assoc]
    _ < (2^(2*(n-1)*n+1))^2 := by
      rw [←pow_mul]
      exact Nat.pow_lt_pow_right (by decide) (by nlinarith)
end EnergySieve

open Finset FiniteSpeed
namespace EnergySieve
variable {n l m H : ℕ}
theorem align (w : Fin n → ℕ) (u : Fin n → ℤ) (hu : perps w H u)
    (s : ℝ) (hl : l*m ≤ H)
    (a b : Words n l m)
    (he : phase a (fun i => w i) = phase b (fun i => w i)) :
    phase a (fun i => (u i:ℝ)*s) = phase b (fun i => (u i:ℝ)*s) := by
  let z (i : Fin n) : ℤ := digits a i - (digits b i : ℤ)
  have g : rel w H z := by
    constructor
    · intro i
      have x := (digits_le a i).trans hl
      have y := (digits_le b i).trans hl
      unfold z
      omega
    · simp only [z,sub_mul,sum_sub_distrib,sub_eq_zero]
      simp only [phase] at he
      exact_mod_cast he
  have hz := hu z g
  simp only [z,sub_mul,sum_sub_distrib,sub_eq_zero] at hz
  simp only [phase,←mul_assoc,←sum_mul]
  exact congrArg (fun x : ℝ => x*s) (by exact_mod_cast hz :
    (∑ i, (digits a i : ℝ)*(u i : ℝ)) = ∑ i, (digits b i : ℝ)*(u i : ℝ))

theorem positive (w : ℕ) (t : ℝ) : gap (w * (Int.fract t + 1)) = gap (w*t) := by
  have e : (w : ℝ)*(Int.fract t+1) = w*t + (((w:ℤ)*(1-⌊t⌋)) : ℤ) := by
    unfold Int.fract
    push_cast
    ring
  rw [e]
  simp only [gap,Int.fract_add_intCast]

theorem shadow (hn : 2 ≤ n) (w : Fin n → ℕ) (u : Fin n → ℤ)
    (hu : perps w (2*n^4) u) (s : ℝ) (hs : ∀ j, 1/(n:ℝ) ≤ gap ((u j:ℝ)*s)) :
    ∃ t : ℝ, 0 < t ∧ ∀ j, 1/((n:ℝ)+1) ≤ gap ((w j:ℝ) * t) := by
  obtain ⟨h1,h2⟩ := sizes hn
  have hq : 0 < n*(n+1) := by positivity
  obtain ⟨t,g⟩ := bound_sq (by omega : 1 ≤ n) hq h2 _ _ (align w u hu s h1)
  refine ⟨Int.fract t + 1,by linarith [Int.fract_nonneg t],fun j => ?_⟩
  rw [positive]
  refine lift_gap _ _ _ _ (by positivity) ?_ (g j)
  apply le_trans _ (hs j)
  push_cast
  have np : 0 < (n:ℝ) := by positivity
  apply le_of_eq
  field_simp
  <;> ring
end EnergySieve

open Finset FiniteSpeed
namespace EnergySieve
variable {n l m H : ℕ}
theorem clear (a : Fin n → ℚ) :
    ∃ d : ℚ, d ≠ 0 ∧ ∃ b : Fin n → ℤ, ∀ i, (b i : ℚ) = a i * d := by
  let w (i : Fin n) := (a i).den
  refine ⟨((∏ i, w i : ℕ) : ℚ),?_,
    fun i => (a i).num * ((∏ j ∈ univ.erase i, w j : ℕ) : ℤ),?_⟩
  · exact_mod_cast (prod_ne_zero_iff.mpr (fun i _ => (a i).den_nz) :
      (∏ i, w i) ≠ 0)
  · intro i
    rw [← prod_erase_mul _ w (mem_univ i)]
    push_cast
    rw [←Rat.den_mul_eq_num]
    unfold w
    ring

theorem separate (w : Fin n → ℕ) (v : Fin n)
    (hn : space w H ⊔ Submodule.span ℚ {unitRow v} ≠ ⊤) :
    ∃ c : Fin n → ℤ, perps w H c ∧ c v = 0 ∧ ∃ j, c j ≠ 0 := by
  obtain ⟨f,hf,h⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hn)
  obtain ⟨d,hd,c,hc⟩ := clear (fun i => f (unitRow i))
  refine ⟨c,?_,?_,?_⟩
  · intro z hz
    have he : f (fun i => (z i : ℚ)) = 0 :=
      h (Submodule.mem_sup_left (Submodule.subset_span ⟨z,hz,fun _ => rfl⟩))
    have he' := congrArg (fun a : ℚ => a*d) he
    rw [write_dual] at he'
    have g : (∑ j, (z j : ℚ)*(c j : ℚ)) = 0 := by
      simp only [hc,←mul_assoc,←sum_mul]
      simpa only [zero_mul] using he'
    exact_mod_cast g
  · have he : f (unitRow v) = 0 := h
      (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
    have : (c v : ℚ) = 0 := by rw [hc,he,zero_mul]
    exact_mod_cast this
  · by_contra! he
    have hz (i) : f (unitRow i) = 0 :=
      (mul_eq_zero.mp ((hc i).symm.trans (by rw [he,Int.cast_zero]))).resolve_right hd
    apply hf
    apply LinearMap.ext
    intro x
    rw [write_dual]
    simp [hz]
end EnergySieve

open Finset FiniteSpeed
namespace EnergySieve
variable {n l m H : ℕ}
theorem span_all (hn : 2 ≤ n) (base : Base n) (w : Fin n → ℕ)
    (hw : ∀ i, 0 < w i)
    (bad : ¬ ∃ t : ℝ, 0 < t ∧ ∀ j, 1/((n:ℝ)+1) ≤ gap ((w j:ℝ) * t))
    (v : Fin n) : space w (2*n^4) ⊔ Submodule.span ℚ {unitRow v} = ⊤ := by
  by_contra h
  obtain ⟨c,hc,hv,u,hu⟩ := separate w v h
  let C (i : Fin n) : Fin 2 → ℤ := ![c i,(w i : ℤ)]
  have nz (i) : ∃ j, C i j ≠ 0 := ⟨1,by
    change (w i : ℤ) ≠ 0
    exact_mod_cast (hw i).ne'⟩
  obtain ⟨a,ha,hsmall⟩ := collide C nz 0 u v hu hv
  let x := fun i => dot (C i) a
  have gx : perps w (2*n^4) x := by
    intro z hz
    have e (i) : x i = c i * a 0 + w i * a 1 := by
      simp [x,dot,C,Fin.sum_univ_two]
    simp_rw [e,mul_add,←mul_assoc]
    rw [sum_add_distrib,← sum_mul,← sum_mul,hc z hz,hz.2]
    ring
  obtain ⟨s,_,hs⟩ := ints base (by omega : 0 < n) x ha hsmall
  apply bad
  apply shadow hn w x gx s
  intro j
  apply le_trans _ (hs j)
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast hsmall
end EnergySieve

open Finset FiniteSpeed EnergySieve
theorem Conjectures.LonelyRunner.BsplineLinearlyExponentialHeightBound : (by
  classical
  let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
  let PrimIntLRC : ℕ → Prop := fun M =>
    ∀ w : Fin (M - 1) → ℕ, StrictMono w → (∀ k : Fin (M - 1), 0 < w k) →
      Finset.univ.gcd w = 1 →
      ∃ t : ℝ, 0 < t ∧ ∀ k : Fin (M - 1), 1 / (M : ℝ) ≤ ρ ((w k : ℝ) * t)
  exact
    ∀ (n : ℕ), 2 ≤ n →
    let N : ℕ := n + 1
    let H : ℕ := 2 * n ^ 4
    (∀ M : ℕ, 2 ≤ M → M ≤ n → PrimIntLRC M) →
    ∀ w : Fin n → ℕ, StrictMono w → (∀ j : Fin n, 0 < w j) →
      Finset.univ.gcd w = 1 →
      (¬ ∃ t : ℝ, 0 < t ∧ ∀ j : Fin n, 1 / (N : ℝ) ≤ ρ ((w j : ℝ) * t)) →
      let V : Submodule ℚ (Fin n → ℚ) :=
        Submodule.span ℚ {y : Fin n → ℚ | ∃ z : Fin n → ℤ,
          (∀ j : Fin n, (z j).natAbs ≤ H) ∧
          (∑ j : Fin n, z j * (w j : ℤ)) = 0 ∧
          ∀ j : Fin n, y j = (z j : ℚ)}
      Module.finrank ℚ V = n - 1 ∧ ∀ j : Fin n, w j ≤ (2 * n ^ 5) ^ (n - 1)) := by
  classical
  dsimp only
  intro n hn base w _ hw hg h
  have bad : ¬ ∃ t : ℝ, 0 < t ∧ ∀ j, 1/((n:ℝ)+1) ≤ gap ((w j:ℝ) * t) := by
    simpa only [gap,Nat.cast_add,Nat.cast_one] using h
  have hf := span_all hn base w hw bad
  have hd := dimension w hw ⟨0,by omega⟩ (hf _)
  constructor
  · have e : space w (2*n^4) = Submodule.span ℚ {y : Fin n → ℚ | ∃ z : Fin n → ℤ,
        (∀ j, (z j).natAbs ≤ 2*n^4) ∧ (∑ j, z j * (w j : ℤ)) = 0 ∧
        ∀ j, y j = (z j : ℚ)} := by
      unfold space
      congr 1
      ext y
      simp only [Set.mem_setOf_eq,rel,and_assoc]
    rw [e] at hd
    exact hd
  · intro j
    rw [show 2*n^5 = n*(2*n^4) by ring]
    exact FiniteSpeed.bound hn w hg hd hf j
