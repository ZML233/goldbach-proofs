import Mathlib

open Finset
open scoped BigOperators
noncomputable section
namespace FiniteSpeed

def gap (x : ℝ) := min (Int.fract x) (1 - Int.fract x)

def wave (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * (2 * Real.pi * Complex.I))

theorem wave_norm (x : ℝ) : ‖wave x‖ = 1 := by
  unfold wave
  rw [← mul_assoc]
  simpa using Complex.norm_exp_ofReal_mul_I (x * (2 * Real.pi))

theorem wave_sum (x y : ℝ) : wave (x+y) = wave x * wave y := by
  simp [wave,add_mul,Complex.exp_add]

theorem wave_zero : wave 0 = 1 := by simp [wave]

theorem wave_int (m : ℤ) : wave m = 1 := by
  unfold wave
  rw [Complex.ofReal_intCast, Complex.exp_int_mul_two_pi_mul_I]

theorem wave_half : wave (1/2) = -1 := by
  unfold wave
  convert Complex.exp_pi_mul_I using 2
  push_cast
  ring

theorem wave_prod {α : Type} (s : Finset α) (f : α → ℝ) :
    (∏ i ∈ s, wave (f i)) = wave (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wave_zero]
  | @insert a s ha ih => rw [prod_insert ha,sum_insert ha,wave_sum,ih]

theorem wave_nat (a : ℕ) (x : ℝ) : wave (a*x) = wave x ^ a := by
  simp only [wave,Complex.ofReal_mul, Complex.ofReal_natCast,mul_assoc,Complex.exp_nat_mul]

theorem wave_fract (x : ℝ) : wave (Int.fract x) = wave x := by
  calc
    wave (Int.fract x) = wave (Int.fract x) * wave (⌊x⌋ : ℝ) := by rw [wave_int,mul_one]
    _ = wave x := by rw [← wave_sum,Int.fract_add_floor]

theorem constant_bound {ι : Type} (s : Finset ι) (d : ι → ℝ) (c : ℂ) (B : ℝ)
    (hd : ∀ i ∈ s, d i ≠ 0) (a : ι → ℂ)
    (h : ∀ t : ℝ, ‖c + ∑ i ∈ s, a i * wave (d i * t)‖ ≤ B) :
    ‖c‖ ≤ B := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty => simpa using h 0
  | @insert j s hj ih =>
    let y : ℝ := (1/2) / d j
    have hy : wave (d j * y) = -1 := by
      unfold y
      rw [mul_div_cancel₀ _ (hd j (mem_insert_self _ _)),wave_half]
    let a' := fun i => (a i + a i * wave (d i * y)) / 2
    refine ih (fun i hi => hd i (mem_insert_of_mem hi)) a' (fun t => ?_)
    let f := fun (r : ℝ) => c + ∑ i ∈ insert j s, a i * wave (d i * r)
    have hsum : c + ∑ i ∈ s, a' i * wave (d i * t) = (f t + f (t+y))/2 := by
      have hpart : ∑ i ∈ s, a' i * wave (d i*t) =
          ((∑ i ∈ s, a i * wave (d i*t)) + ∑ i ∈ s, a i * wave (d i*(t+y)))/2 := by
        rw [← sum_add_distrib,Finset.sum_div]
        refine sum_congr rfl (fun i _ => ?_)
        unfold a'
        rw [mul_add,wave_sum]
        ring
      unfold f
      rw [hpart,sum_insert hj,sum_insert hj,mul_add (d j),wave_sum,hy]
      ring
    rw [hsum,norm_div,Complex.norm_ofNat]
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      ((norm_add_le _ _).trans (by rw [mul_two]; exact add_le_add (h t) (h (t+y))))

theorem extract {ι : Type} [Fintype ι] (d : ι → ℝ) (a : ι → ℂ) (B : ℝ)
    (h : ∀ t : ℝ, ‖∑ i, a i * wave (d i * t)‖ ≤ B) :
    ‖∑ i ∈ univ.filter (fun i => d i = 0), a i‖ ≤ B := by
  classical
  apply constant_bound (univ.filter fun i => d i ≠ 0) d _ B
    (fun i hi => (mem_filter.mp hi).2) a
  intro t
  have h0 : (∑ i ∈ univ.filter (fun i => d i = 0), a i) =
      ∑ i ∈ univ.filter (fun i => d i = 0), a i * wave (d i*t) := by
    exact sum_congr rfl (fun i hi => by rw [(mem_filter.mp hi).2,zero_mul,wave_zero,mul_one])
  rw [h0, sum_filter_add_sum_filter_not]
  exact h t

theorem chord (x : ℝ) : 4 * gap x ≤ ‖wave x - 1‖ := by
  rw [← wave_fract]
  have he : wave (Int.fract x) =
      Complex.exp (Complex.I * ((2 * Real.pi * Int.fract x : ℝ) : ℂ)) := by
    unfold wave
    congr 1
    push_cast
    ring
  rw [he,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  unfold gap
  rcases le_total (Int.fract x) (1-Int.fract x) with h|h
  · rw [min_eq_left h,show 2 * Real.pi * Int.fract x / 2 = Real.pi / 2 * (2 * Int.fract x) by ring]
    linarith [Real.le_sin_mul (x:=2*Int.fract x) (by linarith) (by linarith)]
  · rw [min_eq_right h,show 2 * Real.pi * Int.fract x / 2 =
        Real.pi - Real.pi / 2 * (2 * (1-Int.fract x)) by ring,Real.sin_pi_sub]
    linarith [Real.le_sin_mul (x:=2*(1-Int.fract x)) (by linarith) (by linarith)]

def block (m : ℕ) (x : ℝ) : ℂ := ∑ k : Fin m, wave ((k.val:ℝ) * x)

theorem block_le (m : ℕ) (x : ℝ) : ‖block m x‖ ≤ m := by
  unfold block
  exact (norm_sum_le _ _).trans (by simp [wave_norm])

theorem block_far (m : ℕ) (x Q : ℝ) (hQ : 0 < Q) (h : 1/Q ≤ gap x) :
    ‖block m x‖ ≤ Q/2 := by
  have hel : block m x = ∑ k ∈ range m, wave x ^ k := by
    unfold block
    simp only [wave_nat, Fin.sum_univ_eq_sum_range]
  have hb : ‖block m x‖ * ‖wave x - 1‖ ≤ 2 := by
    rw [← norm_mul,hel,geom_sum_mul]
    exact (norm_sub_le _ _).trans (by rw [norm_pow,wave_norm,one_pow,norm_one]; norm_num)
  have he : ‖block m x‖ * (4/Q) ≤ 2 := by
    apply le_trans _ hb
    exact mul_le_mul_of_nonneg_left (by rw [show 4 / Q = 4 * (1/Q) by ring]; linarith [chord x]) (norm_nonneg _)
  rw [← mul_div_assoc,div_le_iff₀ hQ] at he
  linarith

theorem fiber {ι : Type} [Fintype ι] (d p : ι → ℝ) (j : ι)
    (hc : ∀ i, d i = d j → p i = p j)
    (B : ℝ) (h : ∀ t : ℝ, ‖∑ i, wave (d i * t - p i)‖ ≤ B) :
    ((univ.filter (fun i => d i = d j)).card:ℝ) ≤ B := by
  classical
  have hh := extract (fun i => d i - d j) (fun i => wave (p j - p i)) B (by
    intro t
    have he : (∑ i, wave (p j - p i) * wave ((d i - d j) * t)) =
        wave (p j - d j * t) * ∑ i, wave (d i * t - p i) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [← wave_sum, ← wave_sum]
      congr 1
      ring
    rw [he,norm_mul,wave_norm,one_mul]
    exact h t)
  simp only [sub_eq_zero] at hh
  have h1 : (∑ i ∈ univ.filter (fun i => d i = d j), wave (p j - p i)) =
      ∑ _i ∈ univ.filter (fun i => d i = d j), (1:ℂ) := by
    exact sum_congr rfl (fun i hi => by rw [hc i (mem_filter.mp hi).2,sub_self,wave_zero])
  rw [h1] at hh
  simpa using hh

abbrev Words (n l m : ℕ) := Fin n → Fin l → Fin m

def digits {n l m : ℕ} (a : Words n l m) (i : Fin n) := ∑ j, (a i j).val

theorem digits_le {n l m : ℕ} (a : Words n l m) (i : Fin n) :
    digits a i ≤ l*m := by
  unfold digits
  exact (sum_le_sum (g:=fun _ => m) (fun j _ => (a i j).isLt.le)).trans (by simp)

def phase {n l m : ℕ} (a : Words n l m) (x : Fin n → ℝ) : ℝ :=
  ∑ i, (digits a i : ℝ) * x i

theorem expand_block (m l : ℕ) (x : ℝ) :
    block m x ^ l = ∑ f : Fin l → Fin m, wave (((∑ j, (f j).val:ℕ):ℝ) * x) := by
  have h := Fintype.prod_sum (fun (_ : Fin l) (k : Fin m) => wave ((k.val:ℝ)*x))
  rw [prod_const,card_univ,Fintype.card_fin] at h
  unfold block
  rw [h]
  refine sum_congr rfl (fun f _ => ?_)
  rw [wave_prod,Nat.cast_sum,sum_mul]

theorem expand {n : ℕ} (m l : ℕ) (x : Fin n → ℝ) :
    (∏ i, block m (x i)) ^ l = ∑ a : Words n l m, wave (phase a x) := by
  rw [← prod_pow]
  simp_rw [expand_block]
  rw [Fintype.prod_sum]
  exact sum_congr rfl (fun a _ => wave_prod _ _)

theorem far {n : ℕ} (m : ℕ) (x : Fin n → ℝ) (Q : ℝ) (hQ : 0 < Q)
    (i : Fin n) (hi : 1/Q ≤ gap (x i)) :
    ‖∏ j, block m (x j)‖ ≤ Q/2 * (m:ℝ)^(n-1) := by
  rw [norm_prod, ← mul_prod_erase _ _ (mem_univ i)]
  apply mul_le_mul (block_far m (x i) Q hQ hi) _ (prod_nonneg (fun _ _ => norm_nonneg _))
    (by positivity)
  have h := prod_le_prod₀ (s:=univ.erase i) (fun j _ => norm_nonneg (block m (x j)))
    (fun j _ => block_le m (x j))
  simpa using h

theorem image_bound {n l m : ℕ} (w : Fin n → ℝ) :
    (univ.image (fun a : Words n l m => phase a w)).card ≤ (l*m+1)^n := by
  let f : (Fin n → Fin (l*m+1)) → ℝ := fun b => ∑ i, ((b i).val:ℝ) * w i
  have hs : (univ.image (fun a : Words n l m => phase a w)) ⊆ univ.image f := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨fun i => ⟨digits a i,Nat.lt_succ_of_le (digits_le a i)⟩,mem_univ _,rfl⟩
  exact (card_le_card hs).trans (card_image_le.trans (by simp))

theorem total {ι : Type} [Fintype ι] (d p : ι → ℝ)
    (hc : ∀ i j, d i = d j → p i = p j)
    (B : ℝ) (h : ∀ t : ℝ, ‖∑ i, wave (d i * t - p i)‖ ≤ B) :
    (Fintype.card ι:ℝ) ≤ ((univ.image d).card:ℝ) * B := by
  classical
  let s := univ.image d
  have hcard : (univ : Finset ι).card = ∑ y ∈ s, (univ.filter (fun i => d i = y)).card :=
    card_eq_sum_card_fiberwise (f:=d) (fun i hi => mem_image_of_mem d hi)
  rw [card_univ] at hcard
  rw [hcard, Nat.cast_sum]
  calc
    _ ≤ ∑ _y ∈ s, B := by
      apply sum_le_sum
      intro y hy
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      exact fiber d p j (fun i => hc i j) B h
    _ = _ := by simp [s]

theorem lim_count {n l m : ℕ} (w x : Fin n → ℝ) (Q : ℝ) (hQ : 0 < Q)
    (hc : ∀ a b : Words n l m, phase a w = phase b w → phase a x = phase b x)
    (avoid : ∀ t : ℝ, ∃ i, 1/Q ≤ gap (w i*t - x i)) :
    ((m:ℝ)^l)^n ≤ ((l:ℝ)*m+1)^n * (Q/2 * (m:ℝ)^(n-1)) ^ l := by
  let B := (Q/2 * (m:ℝ)^(n-1)) ^ l
  have h1 := total (fun a : Words n l m => phase a w) (fun a => phase a x) hc B (by
    intro t
    have hp (a : Words n l m) :
        phase a w * t - phase a x = phase a (fun i => w i*t - x i) := by
      simp only [phase,sum_mul,← sum_sub_distrib,mul_sub,mul_assoc]
    simp_rw [hp]
    rw [← expand, norm_pow]
    obtain ⟨i,hi⟩ := avoid t
    exact pow_le_pow_left₀ (norm_nonneg _) (far m (fun i => w i*t-x i) Q hQ i hi) l)
  have hm : ((univ.image (fun a : Words n l m => phase a w)).card:ℝ) ≤
      ((l:ℝ)*m+1)^n := by exact_mod_cast image_bound (l:=l) (m:=m) w
  have hc' : Fintype.card (Words n l m) = (m^l)^n := by simp [Words]
  rw [hc', Nat.cast_pow, Nat.cast_pow] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right hm (by unfold B; positivity))

theorem constants {n q m : ℕ} (hn : 2 ≤ n) (hq : q = n*(n+1))
    (hm : 2*m = q^(n+1)) :
    ((↑(2*n:ℕ):ℝ)*m+1)^n * ((q:ℝ)/2 * (m:ℝ)^(n-1)) ^ (2*n) < ((m:ℝ)^(2*n))^n := by
  have hq0 : n+2 ≤ q := by nlinarith
  have hq1 : 1 < q := by omega
  have hm0 : 0 < m := by
    have : 0 < q^(n+1) := by positivity
    omega
  have hsmall : 2*n*m+1 < (q^n)^2 := by
    have he : q^(n+1)*q ≤ (q^n)^2 := by
      rw [← pow_succ, ← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    rw [← hm] at he
    nlinarith
  have hsmall' : (↑(2*n:ℕ):ℝ)*m + 1 < ((q:ℝ)^n)^2 := by exact_mod_cast hsmall
  have hm' : (q:ℝ)^n * ((q:ℝ)/2) = m := by
    have hmc : 2*(m:ℝ) = (q:ℝ)^(n+1) := by exact_mod_cast hm
    rw [pow_succ] at hmc
    linarith
  have h1 : ((↑(2*n:ℕ):ℝ)*m + 1) * ((q:ℝ)/2 * (m:ℝ)^(n-1))^2 < ((m:ℝ)^n)^2 := by
    have hv := mul_lt_mul_of_pos_right hsmall' (show 0 < ((q:ℝ)/2 * (m:ℝ)^(n-1))^2 by positivity)
    rw [← mul_pow, ← mul_assoc, hm', ← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ n)] at hv
    exact hv
  rw [pow_mul,← mul_pow]
  have h2 : (m:ℝ)^(2*n) = ((m:ℝ)^n)^2 := by rw [mul_comm, pow_mul]
  rw [h2]
  exact pow_lt_pow_left₀ h1 (by positivity) (by omega)

def rel {n : ℕ} (w : Fin n → ℕ) (H : ℕ) (z : Fin n → ℤ) :=
  (∀ j, (z j).natAbs ≤ H) ∧ (∑ j, z j * (w j : ℤ)) = 0

def perps {n : ℕ} (w : Fin n → ℕ) (H : ℕ) (u : Fin n → ℤ) :=
  ∀ z, rel w H z → (∑ j, z j * u j) = 0

theorem lift_gap (x y r d : ℝ) (hr : 0 < r) (hx : r+d ≤ gap x)
    (hy : gap (y-x) < d) : r ≤ gap y := by
  obtain ⟨h1,h2⟩ := le_min_iff.mp hx
  unfold Int.fract at h1 h2
  have h3 : ∃ z : ℤ, -d ≤ (y-x) - z ∧ (y-x) - z ≤ d := by
    have h0 : 0 < d := lt_of_le_of_lt
      (le_min (Int.fract_nonneg _) (sub_nonneg.mpr (Int.fract_lt_one _).le)) hy
    rcases min_lt_iff.mp hy with h|h
    · exact ⟨⌊y-x⌋,le_trans (neg_nonpos.mpr h0.le) (Int.fract_nonneg _),h.le⟩
    · have h' := Int.fract_lt_one (y-x)
      unfold Int.fract at h h'
      refine ⟨⌊y-x⌋+1,?_⟩
      push_cast
      constructor <;> linarith
  obtain ⟨z,hz,hz'⟩ := h3
  have he : ⌊y⌋ = ⌊x⌋+z := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith
  unfold gap Int.fract
  rw [he,Int.cast_add]
  exact le_min (by linarith) (by linarith)

theorem transference {n H : ℕ} (hn : 2 ≤ n) (hH : H = n * (n*(n+1))^(n+1))
    (w : Fin n → ℕ) (u : Fin n → ℤ) (hu : perps w H u)
    (s : ℝ) (hs : ∀ j, 1/(n:ℝ) ≤ gap ((u j:ℝ)*s)) :
    ∃ t : ℝ, 0 < t ∧ ∀ j, 1/((n:ℝ)+1) ≤ gap ((w j:ℝ) * t) := by
  let q := n*(n+1)
  have hq : 0 < q := by unfold q; positivity
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  let m := q^(n+1)/2
  have hm : 2*m = q^(n+1) := Nat.two_mul_div_two_of_even
    (Nat.even_pow.mpr ⟨Nat.even_mul.mpr (by rw [Nat.even_add_one];exact em _),by omega⟩)
  have he : 2*n*m = H := by rw [hH, mul_comm 2 n, mul_assoc,hm]
  let v : Fin n → ℝ := fun j => w j
  let x : Fin n → ℝ := fun j => u j * s
  have hc (a b : Words n (2*n) m) (hab : phase a v = phase b v) : phase a x = phase b x := by
    let z : Fin n → ℤ := fun j => (digits a j:ℤ) - digits b j
    have hz : rel w H z := by
      constructor
      · intro j
        have ha := digits_le a j
        have hb := digits_le b j
        unfold z
        omega
      · have h : (∑ j, (z j:ℝ) * (w j:ℝ)) = 0 := by
          simp only [z,Int.cast_sub,Int.cast_natCast,sub_mul,sum_sub_distrib]
          exact sub_eq_zero.mpr hab
        exact_mod_cast h
    have h : (∑ j, (z j:ℝ) * (u j:ℝ)) = 0 := by exact_mod_cast hu z hz
    have hh := congrArg (fun a : ℝ => a*s) h
    simp only [z,Int.cast_sub,Int.cast_natCast,sub_mul,sum_sub_distrib,sum_mul,mul_assoc,zero_mul] at hh
    exact sub_eq_zero.mp hh
  by_contra bad
  apply not_le_of_gt (constants hn (show q = n*(n+1) from rfl) hm)
  apply lim_count v x _ hq' hc
  intro t
  by_contra! h
  apply bad
  obtain ⟨a,ha⟩ := exists_nat_gt (-t)
  refine ⟨t+a,by linarith,fun j => ?_⟩
  have hg : 1/((n:ℝ)+1) + 1/q = 1/(n:ℝ) := by
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
    unfold q
    push_cast
    field_simp
  unfold gap
  rw [mul_add,← Nat.cast_mul, Int.fract_add_natCast]
  exact lift_gap (x j) (v j*t) _ (1/q) (by positivity) (by rw [hg];exact hs j) (h j)
def Base (n : ℕ) : Prop :=
  ∀ M : ℕ, 2 ≤ M → M ≤ n → ∀ w : Fin (M-1) → ℕ, StrictMono w → (∀ i, 0 < w i) →
    Finset.univ.gcd w = 1 → ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(M:ℝ) ≤ gap (w i * t)

theorem scale {n : ℕ} (h : Base n) {k : ℕ} (hkn : k+1 ≤ n) (hk : 0 < k) (u : Fin k → ℕ)
    (hu : StrictMono u) (hp : ∀ i, 0 < u i) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/((k:ℝ)+1) ≤ gap (u i * t) := by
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
  obtain ⟨t,ht,hgood⟩ := h (k+1) (by omega) hkn w hw hwp hprim
  have hg' : 0 < (g : ℝ) := by exact_mod_cast hg
  refine ⟨t/g, div_pos ht hg', fun i => ?_⟩
  rw [← he i, Nat.cast_mul, mul_assoc, mul_left_comm, mul_div_cancel₀ _ hg'.ne']
  simpa only [Nat.cast_add,Nat.cast_one] using hgood i

theorem flip (x : ℝ) : gap (-x) = gap x := by
  unfold gap
  by_cases h : Int.fract x = 0
  · rw [Int.fract_neg_eq_zero.mpr h, h]
  · rw [Int.fract_neg h, sub_sub_cancel, min_comm]

theorem ints {n : ℕ} (h : Base n) {k : ℕ} (hk : 0 < k) (u : Fin k → ℤ) (hu : ∀ i, u i ≠ 0) :
    let S := Finset.univ.image (fun i => (u i).natAbs)
    S.card < n → ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / ((S.card:ℝ)+1) ≤ gap ((u i:ℝ) * t) := by
  intro S hsn
  have hs : 0 < S.card := Finset.card_pos.mpr
    ⟨_,Finset.mem_image_of_mem (fun i => (u i).natAbs) (Finset.mem_univ (⟨0,hk⟩ : Fin k))⟩
  let v := S.orderEmbOfFin rfl
  have hv (i : Fin S.card) : 0 < v i := by
    have hm : v i ∈ S := S.orderEmbOfFin_mem rfl i
    obtain ⟨a,_,e⟩ := Finset.mem_image.mp hm
    rw [← e]
    exact Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (hu a))
  obtain ⟨t,ht,hg⟩ := scale h hsn hs v v.strictMono hv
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


theorem exclude {n H : ℕ} (hn : 2 ≤ n) (hH : H = n * (n*(n+1))^(n+1))
    (base : Base n) (w : Fin n → ℕ) (hw : ∀ i, 0 < w i)
    (avoid : ¬ ∃ t : ℝ, 0 < t ∧ ∀ j, 1/((n:ℝ)+1) ≤ gap ((w j:ℝ) * t))
    (c : Fin n → ℤ) (hc : perps w H c) (v : Fin n) (hv : c v = 0) :
    c = 0 := by
  by_contra h
  obtain ⟨u,hu⟩ : ∃ i, c i ≠ 0 := by
    by_contra! he
    exact h (funext he)
  let C : Fin n → Fin 2 → ℤ := fun i => ![c i, (w i:ℤ)]
  have hnz : ∀ i, ∃ j, C i j ≠ 0 := fun i =>
    ⟨1,by change (w i:ℤ) ≠ 0; exact_mod_cast (hw i).ne'⟩
  obtain ⟨z,hz,hlt⟩ := collide C hnz 0 u v hu hv
  let y := fun i => dot (C i) z
  have hyp : perps w H y := by
    intro a ha
    have he : ∀ i, y i = c i * z 0 + (w i:ℤ) * z 1 := by
      intro i
      simp [y,dot,C,Fin.sum_univ_two]
    simp_rw [he,mul_add,← mul_assoc]
    rw [sum_add_distrib,← sum_mul,← sum_mul,hc a ha,ha.2,zero_mul,zero_mul,add_zero]
  obtain ⟨s,_,hs⟩ := ints base (by omega : 0 < n) y hz hlt
  apply avoid
  apply transference hn hH w y hyp s
  intro i
  refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) (hs i)
  change ↑((univ.image fun i => (dot (C i) z).natAbs).card) + (1:ℝ) ≤ n
  exact_mod_cast (Nat.succ_le_iff.mpr hlt)

def space {n : ℕ} (w : Fin n → ℕ) (H : ℕ) : Submodule ℚ (Fin n → ℚ) :=
  Submodule.span ℚ {y | ∃ z, rel w H z ∧ ∀ j, y j = (z j : ℚ)}

def unitRow {n : ℕ} (i : Fin n) : Fin n → ℚ := Pi.single i 1

theorem write_dual {n : ℕ} (f : Module.Dual ℚ (Fin n → ℚ)) (x : Fin n → ℚ) :
    f x = ∑ i, x i * f (unitRow i) := by
  have h : (∑ i, x i • unitRow i) = x := by
    simp only [unitRow,← Pi.single_smul,smul_eq_mul,mul_one,univ_sum_single]
  calc
    f x = f (∑ i, x i • unitRow i) := congrArg f h.symm
    _ = _ := by rw [map_sum]; simp only [map_smul,smul_eq_mul]

theorem full {n H : ℕ} (hn : 2 ≤ n) (hH : H = n * (n*(n+1))^(n+1))
    (base : Base n) (w : Fin n → ℕ) (hw : ∀ i, 0 < w i)
    (avoid : ¬ ∃ t : ℝ, 0 < t ∧ ∀ j, 1/((n:ℝ)+1) ≤ gap ((w j:ℝ) * t))
    (v : Fin n) :
    space w H ⊔ Submodule.span ℚ {unitRow v} = ⊤ := by
  by_contra h
  let U := space w H ⊔ Submodule.span ℚ {unitRow v}
  obtain ⟨f,hf,hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
    (show U < ⊤ from lt_top_iff_ne_top.mpr h) (by infer_instance)
  have h0 (y) (hy : y ∈ U) : f y = 0 := by
    have hy' : f y ∈ U.map f := ⟨y,hy,rfl⟩
    rw [hmap] at hy'
    exact hy'
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors ℤ) (fun i => f (unitRow i))
  have hb0 : (b.val:ℚ) ≠ 0 := by exact_mod_cast (nonZeroDivisors.ne_zero b.property)
  have he : ∀ i, ∃ a : ℤ, (a:ℚ) = (b.val:ℚ) * f (unitRow i) := by
    intro i
    obtain ⟨a,ha⟩ := hb i
    change (a:ℚ) = b.val • f (unitRow i) at ha
    rw [zsmul_eq_mul] at ha
    exact ⟨a,ha⟩
  choose c hc using he
  have hcv : c v = 0 := by
    have h1 : unitRow v ∈ U := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    have h2 := hc v
    rw [h0 _ h1,mul_zero] at h2
    exact_mod_cast h2
  have hc' : perps w H c := by
    intro z hz
    have hmem : (fun i => (z i:ℚ)) ∈ U :=
      Submodule.mem_sup_left (Submodule.subset_span ⟨z,hz,fun i => rfl⟩)
    have hz0 := h0 _ hmem
    rw [write_dual] at hz0
    have h3 : (∑ i, (z i:ℚ) * (c i:ℚ)) = 0 := by
      simp_rw [hc,mul_left_comm _ (b.val:ℚ)]
      rw [← mul_sum,hz0,mul_zero]
    exact_mod_cast h3
  have hcz := exclude hn hH base w hw avoid c hc' v hcv
  have hf' (i) : f (unitRow i) = 0 := by
    have h1 := hc i
    rw [hcz,Pi.zero_apply,Int.cast_zero] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hb0
  apply hf
  apply LinearMap.ext
  intro x
  rw [write_dual]
  simp [hf']

theorem ortho {n H : ℕ} {w : Fin n → ℕ} {x : Fin n → ℚ}
    (hx : x ∈ space w H) : ∑ i, x i * (w i:ℚ) = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z,hz,he⟩ := hy
    simp_rw [he]
    exact_mod_cast hz.2
  | zero => simp
  | add a b _ _ ha hb => simp only [Pi.add_apply,add_mul,sum_add_distrib,ha,hb,add_zero]
  | smul r a _ h => simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum,h,mul_zero]

theorem dimension {n H : ℕ} (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) (v : Fin n)
    (hf : space w H ⊔ Submodule.span ℚ {unitRow v} = ⊤) :
    Module.finrank ℚ (space w H) = n-1 := by
  have hne : space w H ≠ ⊤ := by
    intro h
    have he := ortho (w:=w) (H:=H) (show unitRow v ∈ space w H by rw [h]; trivial)
    simp [unitRow, Pi.single_apply,ite_mul,(hw v).ne'] at he
  have hunit : unitRow v ≠ 0 := by
    intro h
    simpa [unitRow] using congrFun h v
  have hl := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
  have he := Submodule.finrank_sup_add_finrank_inf_eq (space w H) (Submodule.span ℚ {unitRow v})
  rw [hf,finrank_span_singleton hunit] at he
  simp only [finrank_top, Module.finrank_pi, Fintype.card_fin] at he hl
  omega

theorem vanish {n : ℕ} {S : Set (Fin n → ℚ)} (x : Fin n → ℚ)
    (h : ∀ a ∈ S, ∑ i, a i * x i = 0) (v : Fin n → ℚ)
    (hv : v ∈ Submodule.span ℚ S) : ∑ i, v i * x i = 0 := by
  induction hv using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => simp
  | add a b _ _ ha hb => simp only [Pi.add_apply,add_mul,sum_add_distrib,ha,hb,add_zero]
  | smul r a _ ha => simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum,ha,mul_zero]

theorem select_rows {k H : ℕ} (w : Fin (k+1) → ℕ)
    (hd : Module.finrank ℚ (space w H) = k) :
    ∃ A : Fin k → Fin (k+1) → ℤ, (∀ i, rel w H (A i)) ∧
      ∀ x : Fin (k+1) → ℚ, (∀ i, ∑ j, (A i j:ℚ) * x j = 0) →
      ∀ a ∈ space w H, ∑ j, a j * x j = 0 := by
  classical
  let S : Set (Fin (k+1) → ℚ) := {y | ∃ z, rel w H z ∧ ∀ j, y j = (z j : ℚ)}
  obtain ⟨s,hs,hsp,hli⟩ := exists_linearIndependent ℚ S
  let : Finite s := hli.finite
  let : Fintype s := Fintype.ofFinite s
  have hspan : Submodule.span ℚ (Set.range (Subtype.val : s → Fin (k+1) → ℚ)) = space w H := by
    rw [Subtype.range_coe_subtype]
    exact hsp
  have hcard : Fintype.card s = k := by
    have hc := Module.finrank_eq_card_basis (Module.Basis.span hli)
    rw [hspan,hd] at hc
    exact hc.symm
  let e := Fintype.equivFinOfCardEq hcard
  have hex (i : Fin k) : ∃ z, rel w H z ∧ ∀ j, (e.symm i).val j = (z j:ℚ) :=
    hs (e.symm i).property
  choose A hA using hex
  refine ⟨A, fun i => (hA i).1, ?_⟩
  intro x hx a ha
  have hc : ∀ v ∈ s, ∑ i, v i * x i = 0 := by
    intro v hv
    let j := e ⟨v,hv⟩
    have he : ∀ i, v i = (A j i:ℚ) := by
      intro i
      simpa only [j,Equiv.symm_apply_apply] using (hA j).2 i
    simp_rw [he]
    exact hx j
  apply vanish x hc a
  rw [hsp]
  exact ha

def rows {k : ℕ} (A : Fin k → Fin (k+1) → ℤ) (v : Fin (k+1)) :
    Matrix (Fin (k+1)) (Fin (k+1)) ℤ :=
  Matrix.of (Fin.cons (α:=fun _ => Fin (k+1) → ℤ) (Pi.single v 1) A)

theorem minor_bound {k H : ℕ} {w : Fin (k+1) → ℕ}
    (A : Fin k → Fin (k+1) → ℤ) (ha : ∀ i, rel w H (A i)) (v : Fin (k+1)) :
    (rows A v).det.natAbs ≤ ((k+1)*H)^k := by
  let M := (rows A v).submatrix Fin.succ v.succAbove
  have he : (rows A v).det = (-1)^v.val * M.det := by
    rw [Matrix.det_succ_row_zero, sum_eq_single v]
    · simp [M,rows]
    · intro j _ hj
      simp [rows, hj]
    · simp
  have hb (i j : Fin k) : (AbsoluteValue.abs : AbsoluteValue ℤ ℤ) (M i j) ≤ (H:ℤ) := by
    change |A i (v.succAbove j)| ≤ (H:ℤ)
    rw [← Int.natCast_natAbs]
    exact_mod_cast (ha i).1 _
  have h := Matrix.det_le (A:=M) hb
  change |M.det| ≤ _ at h
  rw [Fintype.card_fin, nsmul_eq_mul, ← Int.natCast_natAbs] at h
  have h' : M.det.natAbs ≤ k.factorial * H ^ k := by exact_mod_cast h
  rw [he, Int.natAbs_mul, Int.natAbs_pow]
  simp only [Int.natAbs_neg,Int.natAbs_one,one_pow,one_mul,mul_pow]
  exact h'.trans (Nat.mul_le_mul_right _ ((Nat.factorial_le_pow k).trans
    (Nat.pow_le_pow_left (by omega) k)))

theorem det_dvd {k H : ℕ} (w : Fin (k+1) → ℕ) (hg : univ.gcd w = 1)
    (A : Fin k → Fin (k+1) → ℤ) (ha : ∀ i, rel w H (A i)) (v : Fin (k+1)) :
    w v ∣ (rows A v).det.natAbs := by
  let M := rows A v
  let W : Fin (k+1) → ℤ := fun i => w i
  let u : Fin (k+1) → ℤ := Pi.single 0 1
  have he : M.mulVec W = (w v:ℤ) • u := by
    funext i
    cases i using Fin.cases with
    | zero => simp [Matrix.mulVec,dotProduct,M,W,u,rows,Pi.single_apply,ite_mul]
    | succ i =>
      change (∑ j, A i j * (w j : ℤ)) = _
      rw [(ha i).2]
      simp [u]
  have h := congrArg M.adjugate.mulVec he
  rw [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec,
    Matrix.mulVec_smul] at h
  have ha' (i : Fin (k+1)) : w v ∣ M.det.natAbs * w i := by
    have hh : (w v:ℤ) ∣ M.det * (w i:ℤ) := ⟨_,congrFun h i⟩
    simpa only [Int.natAbs_natCast,Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hh
  have hg' := Finset.dvd_gcd (s:=univ) (f:=fun i => M.det.natAbs*w i)
    (a:=w v) (fun i _ => ha' i)
  rw [Finset.gcd_mul_left,hg,normalize_eq,mul_one] at hg'
  exact hg'

theorem nonsing {k H : ℕ} (w : Fin (k+1) → ℕ) (A : Fin k → Fin (k+1) → ℤ)
    (hs : ∀ x : Fin (k+1) → ℚ, (∀ i, ∑ j, (A i j:ℚ) * x j = 0) →
      ∀ a ∈ space w H, ∑ j, a j * x j = 0) (v : Fin (k+1))
    (hf : space w H ⊔ Submodule.span ℚ {unitRow v} = ⊤) : (rows A v).det ≠ 0 := by
  let φ := Int.castRingHom ℚ
  let T := φ.mapMatrix (rows A v)
  have ker (x : Fin (k+1) → ℚ) (hx : T.mulVec x = 0) : x = 0 := by
    have hzero : ∑ j, unitRow v j * x j = 0 := by
      have h := congrFun hx 0
      change (∑ j, (((Pi.single v (1:ℤ) : Fin (k+1) → ℤ) j : ℤ):ℚ) * x j) = 0 at h
      simpa [unitRow,Pi.single_apply,ite_mul] using h
    have hs' (i : Fin k) : ∑ j, (A i j:ℚ)*x j = 0 := congrFun hx i.succ
    funext i
    have hi : unitRow i ∈ space w H ⊔ Submodule.span ℚ {unitRow v} := by
      rw [hf]
      trivial
    obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp hi
    have ha' := hs x hs' a ha
    have hb' := vanish x (S:={unitRow v}) (by simpa using hzero) b hb
    have h : ∑ j, unitRow i j * x j = 0 := by
      rw [← hab]
      simp only [Pi.add_apply,add_mul,sum_add_distrib,ha',hb',add_zero]
    simpa [unitRow,Pi.single_apply,ite_mul] using h
  have hinj : Function.Injective T.mulVec := by
    intro x y h
    exact sub_eq_zero.mp (ker (x-y) (by rw [Matrix.mulVec_sub,h,sub_self]))
  have hu := (Matrix.isUnit_iff_isUnit_det T).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)
  intro h
  exact hu.ne_zero (by unfold T; rw [← RingHom.map_det,h,map_zero])

theorem bound {n H : ℕ} (hn : 2 ≤ n) (w : Fin n → ℕ) (hg : univ.gcd w = 1)
    (hd : Module.finrank ℚ (space w H) = n-1)
    (hf : ∀ v, space w H ⊔ Submodule.span ℚ {unitRow v} = ⊤) (v : Fin n) :
    w v ≤ (n*H)^(n-1) := by
  cases n with
  | zero => omega
  | succ k =>
    obtain ⟨A,ha,hs⟩ := select_rows (H:=H) w hd
    have h := nonsing w A hs v (hf v)
    have hpos := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr h)
    exact (Nat.le_of_dvd hpos (det_dvd w hg A ha v)).trans (minor_bound A ha v)

end FiniteSpeed
end

open FiniteSpeed

theorem Conjectures.LonelyRunner.GeneralTentFourierHeightBound : (by
  classical
  let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
  let PrimIntLRC : ℕ → Prop := fun M =>
    ∀ w : Fin (M - 1) → ℕ, StrictMono w → (∀ k : Fin (M - 1), 0 < w k) →
      Finset.univ.gcd w = 1 →
      ∃ t : ℝ, 0 < t ∧ ∀ k : Fin (M - 1), 1 / (M : ℝ) ≤ ρ ((w k : ℝ) * t)
  exact
    ∀ (n : ℕ), 2 ≤ n →
    let N : ℕ := n + 1
    let H : ℕ := n * (n * N) ^ N
    (∀ M : ℕ, 2 ≤ M → M ≤ n → PrimIntLRC M) →
    ∀ w : Fin n → ℕ, StrictMono w → (∀ j : Fin n, 0 < w j) →
      Finset.univ.gcd w = 1 →
      (¬ ∃ t : ℝ, 0 < t ∧ ∀ j : Fin n, 1 / (N : ℝ) ≤ ρ ((w j : ℝ) * t)) →
      let V : Submodule ℚ (Fin n → ℚ) :=
        Submodule.span ℚ {y : Fin n → ℚ | ∃ z : Fin n → ℤ,
          (∀ j : Fin n, (z j).natAbs ≤ H) ∧
          (∑ j : Fin n, z j * (w j : ℤ)) = 0 ∧
          ∀ j : Fin n, y j = (z j : ℚ)}
      Module.finrank ℚ V = n - 1 ∧ ∀ j : Fin n, w j ≤ (n * H) ^ (n - 1)) := by
  classical
  intro ρ PrimIntLRC n hn N H base w _ hw hg bad V
  have hbad : ¬ ∃ t : ℝ, 0 < t ∧ ∀ j, 1 / ((n:ℝ)+1) ≤ gap ((w j:ℝ)*t) := by
    intro h
    apply bad
    simpa only [N,Nat.cast_add,Nat.cast_one,gap,ρ] using h
  have hf := full (H:=H) hn rfl base w hw hbad
  have hd := dimension w hw ⟨0,by omega⟩ (hf _)
  have he : V = space w H := by
    unfold V space
    congr 1
    ext y
    simp only [Set.mem_ofPred_eq,rel,and_assoc]
  rw [he]
  exact ⟨hd,bound hn w hg hd hf⟩
