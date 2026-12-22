import Mathlib
import Conjectures.BenGreen.UltraflatLittlewood.Rounding
open Finset Real
open scoped Classical ComplexConjugate
noncomputable section
namespace RoundSet
open OAI.AsymptoticallyMinimalLittlewood
open OMA.R_Green84_green_84_variants_littlewood_R2


def E (k : ℕ) (t : ℝ) := additiveChar ((k:ℝ)*t)
def D (n : ℕ) (t : ℝ) := ∑ k ∈ range n, E k t
lemma enorm (k : ℕ) (t : ℝ) : ‖E k t‖ = 1 := norm_additiveChar _
lemma epow (k : ℕ) (t : ℝ) : E k t = additiveChar t ^ k := by
  unfold E additiveChar
  rw [← Complex.exp_nat_mul]
  congr 1; push_cast; ring
lemma eadd (k : ℕ) (t s : ℝ) : E k (t+s) = E k t * E k s := by
  simp only [E, mul_add, additiveChar_add]
lemma eindex (k j : ℕ) (t : ℝ) : E (k+j) t = E k t * E j t := by
  simp only [epow,pow_add]
lemma dbnd (n : ℕ) (t : ℝ) : ‖D n t‖ ≤ (n:ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  simp [enorm]
lemma sinid (x : ℝ) : ‖additiveChar x - 1‖ = 2 * |sin (π*x)| := by
  unfold additiveChar
  rw [mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
      abs_mul, show 2 * π * x / 2 = π*x by ring, abs_of_pos (by norm_num : (0:ℝ) < 2)]
lemma lips (x : ℝ) : ‖additiveChar x - 1‖ ≤ 8*|x| := by
  rw [sinid]
  have h := Real.abs_sin_le_abs (x:=π*x)
  rw [abs_mul,abs_of_pos Real.pi_pos] at h
  linarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (abs_nonneg x)]
lemma small {x : ℝ} (h : |x| ≤ 1/2) : 4*|x| ≤ ‖additiveChar x - 1‖ := by
  rw [sinid]
  have ha : |π*x| = π*|x| := by rw [abs_mul,abs_of_pos pi_pos]
  have he := Real.mul_abs_le_abs_sin
    (show |π*x| ≤ π/2 by rw [ha]; nlinarith [pi_pos])
  rw [ha,← mul_assoc,div_mul_cancel₀ _ pi_pos.ne'] at he
  linarith
lemma cancel (n : ℕ) (x : ℝ) : ‖D n x‖ * ‖additiveChar x - 1‖ ≤ 2 := by
  unfold D
  simp_rw [epow]
  rw [←norm_mul, geom_sum_mul]
  exact (norm_sub_le _ _).trans (by simp [norm_pow,norm_additiveChar]; norm_num)
lemma tail (n : ℕ) {x : ℝ} (h : |x| ≤ 1/2) : ‖D n x‖ * |x| ≤ 1 := by
  nlinarith [cancel n x, mul_le_mul_of_nonneg_left (small h) (norm_nonneg (D n x))]
lemma dgrid (n : ℕ) {H t : ℝ} (hp : 0 < H) (h : 1/2 ≤ H*t) (h' : 1/2 ≤ H*(1-t)) :
    ‖D n t‖ ≤ H := by
  have h0 : 0 < t := pos_of_mul_pos_right (by linarith : 0 < H*t) hp.le
  have h1 : 0 < 1-t := pos_of_mul_pos_right (by linarith : 0 < H*(1-t)) hp.le
  have h2 : 2 ≤ H * ‖additiveChar t - 1‖ := by
    rcases le_total t (1/2) with u|u
    · have hv := small (x:=t) (by rw [abs_of_pos h0];exact u)
      rw [abs_of_pos h0] at hv
      linarith [mul_le_mul_of_nonneg_left hv hp.le]
    · have hv := small (x:=1-t) (by rw [abs_of_pos h1];linarith)
      rw [abs_of_pos h1, sinid, mul_sub π, mul_one, Real.sin_pi_sub] at hv
      rw [sinid];linarith [mul_le_mul_of_nonneg_left hv hp.le]
  exact le_of_mul_le_mul_right ((cancel n t).trans h2)
    (pos_of_mul_pos_right (by linarith : 0 < H * ‖additiveChar t-1‖) hp.le)


def pairs (n k : ℕ) := (range n ×ˢ range (3*n)).filter fun p => p.1+p.2=k
def wt (n k : ℕ) : ℝ := ((pairs n k).card:ℝ) / n
lemma wt01 (n k : ℕ) : 0 ≤ wt n k ∧ wt n k ≤ 1 := by
  have sub : (pairs n k).image Prod.fst ⊆ range n := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact (mem_product.mp (mem_filter.mp hp).1).1
  have inj : Set.InjOn (@Prod.fst ℕ ℕ) (↑(pairs n k)) := by
    rintro ⟨u,v⟩ h ⟨x,y⟩ h' e
    have p : u + v = k := (mem_filter.mp h).2
    have q : x + y = k := (mem_filter.mp h').2
    change u = x at e
    exact Prod.ext e (show v = y by omega)
  have hh := card_le_card sub
  rw [card_image_of_injOn inj, card_range] at hh
  unfold wt
  refine ⟨by positivity, ?_⟩
  by_cases hn : n = 0
  · simp [hn]
  exact (div_le_one (by positivity : 0 < (n:ℝ))).mpr (by exact_mod_cast hh)
lemma wt1 {n k : ℕ} (hn : 0 < n) (lo : n ≤ k) (hi : k < 3*n) : wt n k = 1 := by
  have sub : range n ⊆ (pairs n k).image Prod.fst := by
    intro i h
    have := mem_range.mp h
    exact mem_image.mpr ⟨(i,k-i),mem_filter.mpr ⟨mem_product.mpr ⟨h, mem_range.mpr (by omega : k-i < 3*n)⟩,
      Nat.add_sub_of_le (by omega : i ≤ k)⟩,rfl⟩
  apply le_antisymm (wt01 _ _).2
  have le := (card_le_card sub).trans card_image_le
  rw [card_range] at le
  exact (one_le_div (by positivity : 0 < (n:ℝ))).mpr (by exact_mod_cast le)
def tf (n : ℕ) (f : ℕ → ℝ) (t : ℝ) := ∑ k ∈ range n, (f k:ℂ) * E k t
lemma box (n : ℕ) (t : ℝ) : tf (4*n) (wt n) t = D n t * D (3*n) t / n := by
  have h (p : ℕ × ℕ) (hp : p ∈ range n ×ˢ range (3*n)) : p.1+p.2 ∈ range (4*n) := by
    simp only [mem_product,mem_range] at hp ⊢; omega
  have eq := sum_fiberwise_of_maps_to (g:=fun p : ℕ × ℕ => p.1+p.2) h
    (fun p => E (p.1+p.2) t)
  calc
    _ = (∑ k ∈ range (4*n), ∑ z ∈ pairs n k, E (z.1+z.2) t) / n := by
      rw [tf,sum_div]
      refine sum_congr rfl fun k _ => ?_
      have e : (∑ z ∈ pairs n k,E (z.1+z.2) t) = ∑ _z ∈ pairs n k,E k t :=
        sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]
      rw [e,sum_const,nsmul_eq_mul,wt]
      push_cast;ring
    _ = _ := by
      rw [show (∑ k ∈ range (4*n), ∑ z ∈ pairs n k, E (z.1+z.2) t) = _ from eq,sum_product]
      simp only [eindex,D,sum_mul_sum]


def Q (n : ℕ) : ℝ := 65536 * n
def ph (n k : ℕ) : ℝ := ((k:ℝ) - 2*n) / Q n
def wave (n b k : ℕ) := ‖D b (ph n k)‖ / (b:ℝ)
def weight (n b l k : ℕ) := wt n k * (wave n b k ^ 2)^l
lemma wave01 (n b k : ℕ) : 0 ≤ wave n b k ∧ wave n b k ≤ 1 := by
  unfold wave
  refine ⟨by positivity,?_⟩
  by_cases h : b = 0
  · simp [h]
  exact (div_le_one (by positivity : (0:ℝ) < b)).mpr (dbnd _ _)
lemma weight01 (n b l k : ℕ) : 0 ≤ weight n b l k ∧ weight n b l k ≤ 1 := by
  have h := wt01 n k
  have e := wave01 n b k
  exact ⟨mul_nonneg h.1 (pow_nonneg (sq_nonneg _) _),mul_le_one₀ h.2
    (by positivity) (pow_le_one₀ (sq_nonneg _) (pow_le_one₀ e.1 e.2))⟩
lemma ramp (b : ℕ) (x : ℝ) : ((‖D b x‖:ℝ):ℂ)^2 =
    ∑ i ∈ range b, ∑ j ∈ range b, additiveChar (((i:ℝ)-j)*x) := by
  rw [← Complex.ofReal_pow,Complex.sq_norm,← Complex.mul_conj,D,map_sum,sum_mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [E,E,additiveChar_mul_conj,sub_mul]
def shift (n i j : ℕ) := ((i:ℝ)-j) / Q n
lemma rec_tf (n b l : ℕ) (t : ℝ) :
    tf (4*n) (weight n b (l+1)) t =
      (∑ i ∈ range b, ∑ j ∈ range b, additiveChar (-(2*n)*shift n i j) *
        tf (4*n) (weight n b l) (t + shift n i j)) / (b:ℂ)^2 := by
  have aux (k : ℕ) :
      (weight n b (l+1) k:ℂ) * E k t =
      (∑ i ∈ range b, ∑ j ∈ range b, additiveChar (-(2*n)*shift n i j) *
        ((weight n b l k:ℂ) * E k (t + shift n i j))) / (b:ℂ)^2 := by
    have eq : weight n b (l+1) k = weight n b l k * (‖D b (ph n k)‖ ^ 2 / (b:ℝ)^2) := by
      unfold weight wave; rw [pow_succ _ l,div_pow, mul_assoc]
    rw [eq]
    push_cast
    rw [ramp]
    simp only [sum_div,mul_sum,sum_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have h1 : ((i:ℝ)-j)*ph n k = -(2*n)*shift n i j + (k:ℝ)*shift n i j := by
      unfold ph shift;ring
    rw [h1,additiveChar_add,eadd,E,E]
    ring
  unfold tf
  simp_rw [aux]
  rw [← sum_div,sum_comm]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [mul_sum]


variable {H n b k l : ℕ}
lemma shift_bd (hb : 0 < b) (hH : 0 < H) {i j : ℕ} (hi : i ∈ range b) (hj : j ∈ range b) :
    |(H:ℝ)*shift (b*H) i j| ≤ 1/16 := by
  have he : (H:ℝ)*shift (b*H) i j = ((i:ℝ)-j) / (65536*b) := by
    unfold shift Q; push_cast;field_simp
  rw [he, abs_div,abs_of_pos (by positivity : (0:ℝ) < 65536*b),div_le_iff₀ (by positivity)]
  have h1 : (i:ℝ) < b := by exact_mod_cast mem_range.mp hi
  have h2 : (j:ℝ) < b := by exact_mod_cast mem_range.mp hj
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) i],by linarith [Nat.cast_nonneg (α:=ℝ) j]⟩

lemma fourier (hb : 0 < b) (hH : 0 < H) (l : ℕ) (t : ℝ)
    (hl : 1/2 + l/16 ≤ (H:ℝ)*t) (hr : 1/2 + l/16 ≤ (H:ℝ)*(1-t)) :
    ‖tf (4*(b*H)) (weight (b*H) b l) t‖ ≤ (H:ℝ)^2 / (b*H:ℕ) := by
  induction l generalizing t with
  | zero =>
    have hw : weight (b*H) b 0 = wt (b*H) := by funext i; simp [weight]
    rw [hw, box,norm_div,norm_mul,Complex.norm_natCast,sq]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hd (m : ℕ) := dgrid m (H:=(H:ℝ)) (t:=t) (by positivity) (by simpa using hl) (by simpa using hr)
    exact mul_le_mul (hd _) (hd _) (norm_nonneg _) (by positivity)
  | succ l ih =>
    rw [rec_tf,norm_div,norm_pow,Complex.norm_natCast,div_le_iff₀ (by positivity)]
    let C : ℝ := H^2 / (b*H:ℕ)
    calc
      _ ≤ ∑ i ∈ range b, ∑ j ∈ range b, C := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
        refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
        rw [norm_mul,norm_additiveChar,one_mul]
        have e := abs_le.mp (shift_bd hb hH hi hj)
        push_cast at hl hr
        apply ih <;> linarith
      _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul]; unfold C; ring

lemma centre (hb : 0 < b) (hH : 0 < H) (hk : |(k:ℝ) - 2*(b*H:ℕ)| ≤ 256*H) :
    1/2 ≤ wave (b*H) b k := by
  have h0 : 0 < (b:ℝ) := by positivity
  have h1 : 0 < (H:ℝ) := by positivity
  have hv (i : ℕ) (hi : i ∈ range b) : ‖E i (ph (b*H) k) - 1‖ ≤ 1/2 := by
    have il : (i:ℝ) ≤ b := by exact_mod_cast (mem_range.mp hi).le
    apply (lips _).trans
    unfold ph
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg i),abs_div,
      abs_of_pos (show 0 < Q (b*H) by unfold Q;positivity)]
    calc
      _ ≤ 8 * ((b:ℝ) * (256 * H / Q (b*H))) := by
        gcongr <;> unfold Q <;> positivity
      _ ≤ _ := by
        unfold Q;push_cast; field_simp;norm_num
  have hsmall : ‖D b (ph (b*H) k) - (b:ℂ)‖ ≤ (b:ℝ) * (1/2) := by
    have e : D b (ph (b*H) k) - (b:ℂ) = ∑ i ∈ range b, (E i (ph (b*H) k)-1) := by
      simp [D,sum_sub_distrib]
    rw [e]
    exact (norm_sum_le _ _).trans ((sum_le_sum hv).trans_eq (by simp))
  unfold wave
  rw [le_div_iff₀ h0]
  have hle := norm_sub_norm_le (b:ℂ) (D b (ph (b*H) k))
  rw [Complex.norm_natCast,norm_sub_rev] at hle
  linarith


def width (b j : ℕ) : ℝ := (Nat.dist j (2*b) : ℝ) + 1
lemma wp (b j : ℕ) : 0 < width b j := by unfold width; positivity
lemma decay (hb : 0 < b) (hH : 0 < H) {i j : ℕ} (hi : i < H) (hj : j < 4*b) :
    wave (b*H) b (j*H+i) * width b j ≤ 65538 := by
  let k := j*H+i
  let n := b*H
  have hp : 0 < Q n := by unfold Q n; positivity
  have hn : (k:ℝ) ≤ 4*n := by
    have a := Nat.mul_le_mul_right H hj
    rw [Nat.succ_mul,mul_assoc] at a
    exact_mod_cast (show k ≤ 4*n by unfold k n; omega)
  have sm : |ph n k| ≤ 1/2 := by
    rw [ph,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    unfold Q
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) n],
      by linarith [Nat.cast_nonneg (α:=ℝ) n]⟩
  have u := tail b sm
  rw [ph,abs_div,abs_of_pos hp, ← mul_div_assoc,div_le_iff₀ hp] at u
  have w : wave n b k * |(k:ℝ)-2*n| ≤ 65536*H := by
    rw [wave,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    refine u.trans_eq ?_
    unfold Q n; push_cast;ring
  have e : width b j * H ≤ |(k:ℝ)-2*n| + 2*H := by
    unfold width
    have h1 : (i:ℝ) ≤ H := by exact_mod_cast hi.le
    have h2 := Nat.cast_nonneg (α:=ℝ) i
    rcases le_total j (2*b) with h|h
    · rw [Nat.dist_eq_sub_of_le h,Nat.cast_sub h]
      apply le_trans _ (add_le_add_left (neg_le_abs _) _)
      unfold k n;push_cast;linarith
    · rw [Nat.dist_eq_sub_of_le_right h,Nat.cast_sub h]
      apply le_trans _ (add_le_add_left (le_abs_self _) _)
      unfold k n;push_cast;linarith
  have we := mul_le_mul_of_nonneg_left e (wave01 n b k).1
  have ww := mul_le_mul_of_nonneg_right (wave01 n b k).2 (Nat.cast_nonneg (α:=ℝ) H)
  change wave n b k * width b j ≤ _
  apply le_of_mul_le_mul_right _ (show 0 < (H:ℝ) by positivity)
  linarith

def mass (b H : ℕ) := ∑ k ∈ range (4*(b*H)), weight (b*H) b 4 k
lemma mass_lb (hb : 256 ≤ b) (hH : 0 < H) : (H:ℝ) ≤ mass b H := by
  let n := b*H
  have h : 256*H ≤ n := Nat.mul_le_mul_right H hb
  let T := Ico (2*n) (2*n+256*H)
  have ht : T ⊆ range (4*n) := by
    intro k hk;have := mem_Ico.mp hk; exact mem_range.mpr (by omega)
  have hc : T.card = 256*H := by unfold T;rw [Nat.card_Ico];omega
  calc
    _ = ∑ _k ∈ T, (1/256:ℝ) := by rw [sum_const,nsmul_eq_mul,hc];push_cast;ring
    _ ≤ ∑ k ∈ T, weight n b 4 k := by
      refine sum_le_sum fun k hk => ?_
      obtain ⟨lo,hi⟩ := mem_Ico.mp hk
      have e : |(k:ℝ) - 2*n| ≤ 256*H := by
        have l : 2*(n:ℝ) ≤ k := by exact_mod_cast lo
        have r : (k:ℝ) ≤ 2*n+256*H := by exact_mod_cast hi.le
        rw [abs_of_nonneg (by linarith)];linarith
      have hw := centre (b:=b) (H:=H) (k:=k) (by omega) hH e
      rw [weight,wt1 (by omega : 0 < n) (by omega) (by omega),one_mul]
      exact le_trans (by norm_num : (1/256:ℝ) ≤ ((1/2:ℝ)^2)^4)
        (pow_le_pow_left₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hw _) _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg ht (fun k _ _ => (weight01 _ _ _ _).1)


def f (b H k : ℕ) : ℝ := ((H:ℝ) / mass b H) * weight (b*H) b 4 k
lemma f01 (hb : 256 ≤ b) (hH : 0 < H) (k : ℕ) :
    0 ≤ f b H k ∧ f b H k ≤ weight (b*H) b 4 k := by
  have hm := mass_lb hb hH
  have hp : 0 < mass b H := lt_of_lt_of_le (by positivity) hm
  have u := (weight01 (b*H) b 4 k).1
  exact ⟨mul_nonneg (by positivity) u,mul_le_of_le_one_left u ((div_le_one hp).mpr hm)⟩
lemma fmass (hb : 256 ≤ b) (hH : 0 < H) : tf (4*b*H) (f b H) 0 = (H:ℂ) := by
  have hp : 0 < mass b H := lt_of_lt_of_le (by positivity) (mass_lb hb hH)
  have he : (∑ k ∈ range (4*b*H), f b H k) = (H:ℝ) := by
    rw [mul_assoc]
    unfold f
    rw [←mul_sum]; exact div_mul_cancel₀ _ hp.ne'
  simp only [tf,E,mul_zero,additiveChar,Complex.ofReal_zero,zero_mul,Complex.exp_zero,
    mul_one,← Complex.ofReal_sum,he,Complex.ofReal_natCast]
lemma fbound (hb : 256 ≤ b) (hH : 0 < H) {t : ℝ}
    (hl : 1 ≤ (H:ℝ)*t) (hr : 1 ≤ (H:ℝ)*(1-t)) :
    ‖tf (4*b*H) (f b H) t‖ ≤ (H:ℝ)/b := by
  have hm := mass_lb hb hH
  have hp : 0 < mass b H := lt_of_lt_of_le (by positivity) hm
  have h0 : 0 < b := by omega
  have e : tf (4*b*H) (f b H) t =
      ((H:ℝ) / mass b H : ℝ) * tf (4*(b*H)) (weight (b*H) b 4) t := by
    rw [mul_assoc]
    simp only [tf,f,mul_sum,Complex.ofReal_mul,mul_assoc]
  rw [e,norm_mul,Complex.norm_of_nonneg (by positivity : (0:ℝ) ≤ H / mass b H)]
  apply le_trans (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hp).mpr hm))
  refine (fourier h0 hH 4 t (by norm_num;linarith) (by norm_num;linarith)).trans_eq ?_
  push_cast; field_simp
def K : ℝ := 65538
lemma K1 : 1 ≤ K := by unfold K; norm_num
lemma pdecay (hb : 256 ≤ b) (hH : 0 < H) {i j : ℕ} (hi : i < H) (hj : j < 4*b) :
    f b H (j*H+i) * (width b j)^8 ≤ K ^ 8 := by
  have hw := wp b j
  have hv := (wave01 (b*H) b (j*H+i)).1
  refine (mul_le_mul_of_nonneg_right (f01 hb hH _).2 (by positivity)).trans ?_
  rw [weight,←pow_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity)
    (wt01 _ _).2) (by positivity)).trans ?_
  rw [show 2*4 = 8 by rfl, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (decay (by omega) hH hi hj) _

lemma log_err {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d)
    (he : a*d^8 ≤ (H:ℝ)*K^8) :
    √(a*log (80*H/a)) ≤ (10*K^2) * √(H:ℝ) / d^2 := by
  have hk := K1
  have hh := Nat.cast_nonneg (α:=ℝ) H
  rcases ha.eq_or_lt with heq|hp
  · rw [← heq];simp;positivity
  by_cases h0 : H = 0
  · subst H; simp
  have hu : 0 < (80:ℝ)*H/a := by positivity
  have hl := log_le_sub_one_of_pos (sqrt_pos_of_pos hu)
  rw [Real.log_sqrt hu.le] at hl
  have r1 : a*log (80*H/a) ≤ 2*a*√(80*H/a) := by
    nlinarith [mul_le_mul_of_nonneg_left hl hp.le]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,r1.trans ?_⟩
  rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt hh,le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow,sq_sqrt hu.le]
  have hq : (2*a)^2*(80*H/a)*(d^2)^(2*2) = 320*(H:ℝ)*(a*d^8) := by field_simp;ring
  rw [←pow_mul,hq]
  have hi := mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ 320*H by positivity)
  nlinarith only [hi,show (0:ℝ) ≤ (H:ℝ)^2*K^8 by positivity]


def err (H : ℕ) (d : ℝ) := 196608 * (1 + 10*K^2 * √(H:ℝ) / d^2)
lemma one_round (hH : 0 < H) (p : ℕ → ℝ) {d : ℝ} (hd : 0 < d)
    (hp : ∀ i < H, 0 ≤ p i ∧ p i ≤ 1) (hm : ∀ i < H, p i * d^8 ≤ K^8) :
    ∃ r : ℕ → ℝ, (∀ i < H, r i = 0 ∨ r i = 1) ∧
      ∀ t, ‖tf H r t - tf H p t‖ ≤ err H d := by
  let X := fun i : Fin H => 2*p i - 1
  have hh (i : Fin H) : |X i| ≤ 1 := by
    obtain ⟨h1,h2⟩ := hp i i.isLt
    unfold X; exact abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨ε,hε,he⟩ := defect_rounding hH X hh
  let r : ℕ → ℝ := fun k => if h : k < H then (ε ⟨k,h⟩ + 1)/2 else 0
  have hr (i : Fin H) : 2*r i - 1 = ε i := by simp [r,i.isLt];ring
  have hr' (k : ℕ) (h : k < H) : r k = 0 ∨ r k = 1 := by
    have hb := hr ⟨k,h⟩
    change 2*r k - 1 = _ at hb
    rcases hε ⟨k,h⟩ with v|v
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hx : 0 ≤ defectMass X := div_nonneg
    (sum_nonneg fun i _ => sub_nonneg.mpr (hh i)) (by norm_num)
  have hμ : defectMass X * d^8 ≤ (H:ℝ)*K^8 := by
    unfold defectMass
    rw [div_mul_eq_mul_div, sum_mul, div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    calc
      _ ≤ ∑ _i : Fin H, K^8*2 := by
        refine sum_le_sum fun i _ => ?_
        have hw : 1 - |X i| ≤ 2*p i := by
          have h := neg_le_abs (X i);unfold X at h;linarith
        linarith [mul_le_mul_of_nonneg_right hw (show 0 ≤ d^8 by positivity), hm i i.isLt]
      _ = _ := by rw [sum_const, card_univ,Fintype.card_fin,nsmul_eq_mul];ring
  have hdef := log_err hx hd hμ
  refine ⟨r,hr',fun t => ?_⟩
  have ident : littlewoodValue ε (additiveChar t) - littlewoodValue X (additiveChar t) =
      (2:ℂ)*(tf H r t - tf H p t) := by
    rw [tf,tf,← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range]
    unfold littlewoodValue
    rw [← sum_sub_distrib,←sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [←hr i,epow];unfold X;push_cast;ring
  have ht := he _ (norm_additiveChar t)
  rw [ident,norm_mul,Complex.norm_ofNat] at ht
  unfold err
  linarith [norm_nonneg (tf H r t - tf H p t)]

lemma rsum (n : ℕ) :
    (∑ j ∈ range n, (1:ℝ) / ((j:ℝ)+1)^2) ≤ 2 - 2/((n:ℝ)+1) := by
  induction n with
  | zero => norm_num
  | succ n h =>
    rw [sum_range_succ]
    push_cast
    have hh : (1:ℝ)/((n:ℝ)+1)^2 ≤ 2/((n:ℝ)+1)-2/((n:ℝ)+1+1) := by
      field_simp; nlinarith [Nat.cast_nonneg (α:=ℝ) n]
    linarith
lemma wi (b : ℕ) : (∑ j ∈ range (4*b), (1:ℝ) / (width b j)^2) ≤ 4 := by
  have r : (∑ j ∈ range (2*b), (1:ℝ) / ((j:ℝ)+1)^2) ≤ 2 :=
    (rsum (2*b)).trans (sub_le_self _ (by positivity))
  rw [show 4*b = 2*b+2*b by omega,sum_range_add]
  refine le_trans (add_le_add ?_ ?_) (show (2:ℝ)+2 ≤ 4 by norm_num)
  · refine le_trans ?_ r
    rw [← sum_range_reflect]
    refine sum_le_sum fun i hi => ?_
    have h := mem_range.mp hi
    rw [width,Nat.dist_eq_sub_of_le (by omega : 2*b-1-i ≤ 2*b),show 2*b-(2*b-1-i) = i+1 by omega]
    push_cast
    gcongr;linarith
  · refine le_trans ?_ r
    exact sum_le_sum fun i _ => le_of_eq (by simp [width,Nat.dist_eq_sub_of_le_right])


lemma transform (hH : 0 < H) (r : ℕ → ℝ) (t : ℝ) :
    tf (4*b*H) r t = ∑ j ∈ range (4*b), E (j*H) t * tf H (fun i => r (j*H+i)) t := by
  unfold tf
  simp only [mul_sum]
  rw [← sum_product']
  refine sum_bij' (fun i _ => (i/H, i % H)) (fun z _ => z.1*H+z.2) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hH).mpr (mem_range.mp hi)),
      mem_range.mpr (Nat.mod_lt i hH)⟩
  · intro z hz
    obtain ⟨a,b'⟩ := mem_product.mp hz
    have ha := Nat.mul_le_mul_right H (mem_range.mp a)
    rw [Nat.succ_mul] at ha
    have := mem_range.mp b'
    exact mem_range.mpr (by omega)
  · intro i _; exact Nat.div_add_mod' _ _
  · rintro ⟨u,v⟩ hz
    have hh := mem_range.mp (mem_product.mp hz).2
    simp [mul_comm u H, Nat.mul_add_div hH,Nat.div_eq_of_lt hh,Nat.mod_eq_of_lt hh]
  · intro i _
    simp only [Nat.div_add_mod']
    rw [← mul_assoc, mul_comm (E _ _) _, mul_assoc,← eindex, Nat.div_add_mod']
def C : ℝ := 196608 * (4 + 40*K^2)
lemma Cpos : 0 < C := by unfold C; positivity
lemma errsum (h : b*b ≤ H) :
    (∑ j ∈ range (4*b), err H (width b j)) ≤ C * √(H:ℝ) := by
  have hb : (b:ℝ) ≤ √(H:ℝ) := Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast h)
  have eq : (∑ j ∈ range (4*b), err H (width b j)) =
      196608 * (4*b + 10*K^2 * √(H:ℝ) * ∑ j ∈ range (4*b), 1 / width b j ^ 2) := by
    unfold err
    rw [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
    push_cast
    simp only [mul_sum, mul_div_assoc',mul_one]
  rw [eq,C]
  have hx := mul_le_mul_of_nonneg_left (wi b)
    (by positivity : 0 ≤ 10*K^2*√(H:ℝ))
  linarith
lemma getset (hb : 256 ≤ b) (hH : 0 < H) (h : b*b ≤ H) :
    ∃ S : Finset ℕ, S ⊆ range (4*b*H) ∧
      ∀ t, ‖(∑ k ∈ S, E k t) - tf (4*b*H) (f b H) t‖ ≤ C * √(H:ℝ) := by
  have hbnd (j : ℕ) (hj : j < 4*b) :=
    one_round hH (fun i => f b H (j*H+i)) (wp b j)
      (fun i _ => ⟨(f01 hb hH _).1, (f01 hb hH _).2.trans (weight01 _ _ _ _).2⟩)
      (fun i hi => pdecay hb hH hi hj)
  choose! a ha he using hbnd
  let r := fun k : ℕ => a (k/H) (k % H)
  let S := (range (4*b*H)).filter fun k => r k = 1
  refine ⟨S,filter_subset _ _,fun t => ?_⟩
  have eq : (∑ k ∈ S,E k t) = tf (4*b*H) r t := by
    unfold S tf; rw [sum_filter]
    refine sum_congr rfl fun k hk => ?_
    have hv := ha (k/H) ((Nat.div_lt_iff_lt_mul hH).mpr (mem_range.mp hk)) (k % H) (Nat.mod_lt _ hH)
    change r k = 0 ∨ r k = 1 at hv
    rcases hv with e|e <;> simp [e]
  rw [eq, transform hH, transform hH, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans (errsum h))
  intro j hj
  have hm : tf H (fun i => r (j*H+i)) t = tf H (a j) t := by
    refine sum_congr rfl fun i hi => ?_
    simp [r,mul_comm j H,Nat.mul_add_div hH,Nat.div_eq_of_lt (mem_range.mp hi),Nat.mod_eq_of_lt (mem_range.mp hi)]
  rw [hm,←mul_sub,norm_mul,enorm,one_mul]
  exact he j (mem_range.mp hj) t



lemma chg {S T : Finset ℕ} (hs : S ⊆ T) (t : ℝ) :
    ‖(∑ k ∈ T, E k t) - ∑ k ∈ S, E k t‖ ≤ (T.card:ℝ)-S.card := by
  rw [← sum_sdiff hs (f:=fun k => E k t),add_sub_cancel_right]
  refine (norm_sum_le _ _).trans ?_
  simp [enorm,card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)]
lemma trim {S V : Finset ℕ} (hs : S ⊆ V) (hv : H ≤ V.card) :
    ∃ T : Finset ℕ, T ⊆ V ∧ T.card = H ∧
      ∀ t, ‖(∑ k ∈ T,E k t) - ∑ k ∈ S,E k t‖ ≤ |(S.card:ℝ) - H| := by
  rcases le_total S.card H with h|h
  · obtain ⟨T,a,b,c⟩ := exists_subsuperset_card_eq hs h hv
    refine ⟨T,b,c,fun t => ?_⟩
    rw [abs_sub_comm]
    exact (chg a t).trans (by rw [c]; exact le_abs_self _)
  · obtain ⟨T,a,b⟩ := exists_subset_card_eq h
    refine ⟨T,a.trans hs,b,fun t => ?_⟩
    rw [norm_sub_rev]
    exact (chg a t).trans (by rw [b]; exact le_abs_self _)
lemma build (hH : 65536 ≤ H) :
    ∃ T : Finset ℕ, T ⊆ range (H^2+1) ∧ T.card = H ∧
    ∀ t : ℝ, 1 ≤ (H:ℝ)*t → 1 ≤ (H:ℝ)*(1-t) →
      ‖∑ k ∈ T,E k t‖ ≤ (2*C+4)*√(H:ℝ) := by
  let b := Nat.sqrt H
  have h : b*b ≤ H := Nat.sqrt_le _
  have sb : H < (b+1)*(b+1) := Nat.lt_succ_sqrt _
  have hb : 256 ≤ b := by
    by_contra! bad
    have := Nat.mul_le_mul (show b+1 ≤ 256 by omega) (show b+1 ≤ 256 by omega)
    omega
  have hp : 0 < H := by omega
  obtain ⟨S,hs,hf⟩ := getset hb hp h
  have hcard : |(S.card:ℝ) - H| ≤ C * √(H:ℝ) := by
    have h0 := hf 0
    rw [fmass hb hp] at h0
    have he : (∑ k ∈ S, E k 0) = (S.card:ℂ) := by simp [E,additiveChar]
    rw [he] at h0
    simpa only [Complex.ofReal_sub, Complex.ofReal_natCast,Complex.norm_real,Real.norm_eq_abs] using
      (show ‖((S.card:ℝ) - H : ℝ)‖ ≤ _ by
        rw [← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_natCast,Complex.ofReal_natCast]; exact h0)
  have hsub : S ⊆ range (H^2+1) := by
    apply hs.trans
    apply range_mono
    have hl := (Nat.mul_le_mul_right b (show 4 ≤ b by omega)).trans h
    rw [sq]; exact (Nat.mul_le_mul_right H hl).trans (by omega)
  have hc : H ≤ (range (H^2+1)).card := by rw [card_range]; nlinarith
  obtain ⟨T,ht,he,hg⟩ := trim hsub hc
  refine ⟨T,ht,he,fun t hl hr => ?_⟩
  have hb' : (256:ℝ) ≤ b := by exact_mod_cast hb
  have sb' : (H:ℝ) ≤ ((b:ℝ)+1)*(b+1) := by exact_mod_cast sb.le
  have hs' : (b:ℝ) ≤ √(H:ℝ) := le_sqrt_of_sq_le (by rw [sq];exact_mod_cast h)
  have hd : (H:ℝ)/b ≤ 4*√(H:ℝ) := by
    rw [div_le_iff₀ (by linarith : (0:ℝ) < b)]
    nlinarith
  have upper := (fbound hb hp hl hr).trans hd
  have hh := norm_le_norm_sub_add (∑ k ∈ T, E k t) (∑ k ∈ S, E k t)
  have hi := norm_le_norm_sub_add (∑ k ∈ S, E k t) (tf (4*b*H) (f b H) t)
  linarith [hg t, hf t]
end RoundSet
open RoundSet

theorem Conjectures.TriangleLogSaving.Pv12 : (open scoped Classical in
let grid := fun H : ℕ => (Finset.Icc 2 H).biUnion fun d =>
 ((Finset.Ico 1 d).image fun a : ℕ => (a:ℝ)/(d:ℝ))
∃ C : ℝ, 0 < C ∧ ∃ h : ℕ, 2 ≤ h ∧ ∀ H : ℕ, h ≤ H →
 ∃ S : Finset ℕ, S ⊆ Finset.range (H^2+1) ∧ S.card = H ∧ ∀ t ∈ grid H,
 Complex.normSq (∑ k ∈ S, Complex.exp (Complex.I*((2*Real.pi*k*t:ℝ):ℂ))) ≤ C*H) := by
  classical
  intro grid
  have cp := Cpos
  refine ⟨(2*C+4)^2, by positivity, 65536, by norm_num, fun H hH => ?_⟩
  obtain ⟨T,ht,he,hg⟩ := build hH
  refine ⟨T,ht,he,fun t h => ?_⟩
  obtain ⟨d,hd,hw⟩ := mem_biUnion.mp h
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
  obtain ⟨hd1,hd2⟩ := mem_Icc.mp hd
  obtain ⟨ha1,ha2⟩ := mem_Ico.mp ha
  have h1 : (1:ℝ) ≤ a := by exact_mod_cast ha1
  have h2 : (a:ℝ)+1 ≤ d := by exact_mod_cast ha2
  have h3 : (d:ℝ) ≤ H := by exact_mod_cast hd2
  have hp : (0:ℝ) < d := by linarith
  have hl : 1 ≤ (H:ℝ) * (a/d:ℝ) := by
    rw [← mul_div_assoc,le_div_iff₀ hp];nlinarith
  have hr : 1 ≤ (H:ℝ) * (1-(a/d:ℝ)) := by
    field_simp; nlinarith
  have hsum := hg _ hl hr
  have eq (k : ℕ) : Complex.exp (Complex.I * ((2*Real.pi*k*((a:ℝ)/d):ℝ):ℂ)) =
      E k ((a:ℝ)/d) := by
    rw [E,additiveChar,mul_comm Complex.I, mul_assoc (2*Real.pi)]
  simp_rw [eq,← Complex.sq_norm]
  exact (pow_le_pow_left₀ (norm_nonneg _) hsum 2).trans_eq (by
    rw [mul_pow, Real.sq_sqrt (by positivity)])


