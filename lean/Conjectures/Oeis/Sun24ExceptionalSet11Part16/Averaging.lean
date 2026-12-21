import Conjectures.Oeis.Sun24ExceptionalSet11Part16.Setup
import Conjectures.Oeis.Sun24TargetFourierDropAndRadical
import Conjectures.Goldbach.MontgomeryVaughan1973AdditiveLargeSieveSharp

/-!
# Averaging the hyperbolic split and controlling its error

We apply the sharp additive large sieve to the reduced frequencies.
To retain an exact divisor pairing and a summable bound, average the
threshold on a common rational grid. Four independent shifts give four
geometric factors. The two summations by parts cost at most two powers
of the frequency.

We use the verified Sun24TargetFourierDropAndRadical by roadtoagi
and MontgomeryVaughan1973AdditiveLargeSieveSharp by stardustlc666.
Proof by allezgavin with Codex (GPT-6.3-Astra).
-/

section XWavePart

open Finset
open scoped Classical
noncomputable section
namespace S24

def wav (d k n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) * (n : ℂ) / (d : ℂ)))

def back (d k n : ℕ) : ℂ := SunFourier.e d k n

lemma wav_norm (d k n : ℕ) : ‖wav d k n‖ = 1 := by
  simp [wav,Complex.norm_exp, Complex.mul_re,Complex.div_re,Complex.div_im]

lemma back_norm (d k n : ℕ) : ‖back d k n‖ = 1 := by
  simp [back,SunFourier.e,Complex.norm_exp, Complex.mul_re,Complex.div_re,Complex.div_im]

lemma wav_compat (d k n : ℕ) :
    wav d k n = Complex.exp (2 * Real.pi * Complex.I * (((k*n:ℕ):ℝ) / (d:ℝ))) := by
  simp [wav]

lemma wav_add (d k m n : ℕ) : wav d k (m+n) = wav d k m * wav d k n := by
  unfold wav
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma back_add (d k m n : ℕ) : back d k (m+n) = back d k m * back d k n := by
  unfold back SunFourier.e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma wav_cancel (d k n : ℕ) : wav d k n * back d k n = 1 := by
  unfold wav back SunFourier.e
  rw [← Complex.exp_add]
  push_cast
  rw [show (2:ℂ) * Real.pi * Complex.I * ((k : ℂ)*n / d) +
    -2 * Real.pi * Complex.I * ((k : ℂ)*n / d) = 0 by ring, Complex.exp_zero]

lemma wav_sub {x y : ℕ} (h : y ≤ x) (d k : ℕ) :
    wav d k (x-y) = wav d k x * back d k y := by
  conv_rhs => lhs; rw [← Nat.sub_add_cancel h, wav_add]
  rw [mul_assoc,wav_cancel,mul_one]

lemma wav_drop (q m k n : ℕ) (hm : 1 ≤ m) :
    wav (m*q) (m*k) n = wav q k n := by
  have hp : (m:ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  unfold wav
  push_cast
  rw [mul_assoc (m:ℂ),mul_div_mul_left _ _ hp]

lemma wav_product {d : ℕ} [NeZero d] (k n t : ℕ) :
    wav d k n * back d k t = ZMod.stdAddChar ((k:ZMod d) * ((n:ZMod d)-(t:ZMod d))) := by
  rw [show (k:ZMod d) * ((n:ZMod d)-(t:ZMod d)) = (((k:ℤ)*((n:ℤ)-(t:ℤ)) : ℤ) : ZMod d) by push_cast; rfl,
    ZMod.stdAddChar_coe]
  unfold wav back SunFourier.e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma wav_orthogonal {d : ℕ} (hd : 1 ≤ d) (n t : ℕ) :
    (∑ k ∈ Icc 1 d, wav d k n * back d k t) =
      if n % d = t % d then (d:ℂ) else 0 := by
  have : NeZero d := ⟨by omega⟩
  let f (k : ZMod d) := ZMod.stdAddChar (k*((n:ZMod d)-(t:ZMod d)))
  have h0 : ∑ k ∈ range d, f (k:ZMod d) = ∑ k, f k := by
    apply sum_bij' (fun k : ℕ => fun _ => (k : ZMod d)) (fun x _ => x.val)
    · simp
    · exact fun x _ => mem_range.mpr x.val_lt
    · intro k hk
      exact (ZMod.val_natCast d k).trans (Nat.mod_eq_of_lt (mem_range.mp hk))
    · exact fun x _ => ZMod.natCast_zmod_val x
    · exact fun _ _ => rfl
  have h1 : ∑ k ∈ Icc 1 d, f (k:ZMod d) = ∑ k ∈ range d, f (k:ZMod d) := by
    have he : Icc 1 d = Ico 1 (d+1) := by ext; simp
    rw [he,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
    have h := (sum_range_succ (fun k : ℕ => f (k:ZMod d)) d).symm.trans
      (sum_range_succ' (fun k : ℕ => f (k:ZMod d)) d)
    simp only [ZMod.natCast_self, Nat.cast_zero,add_left_inj] at h
    simpa only [add_comm 1] using h.symm
  simp_rw [wav_product]
  rw [h1,h0]
  unfold f
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar d),ZMod.card]
  simp only [sub_eq_zero,ZMod.natCast_eq_natCast_iff, Nat.ModEq]
  change ((if n % d = t % d then d else 0 : ℕ) : ℂ) = _
  split <;> simp
def freq (d : ℕ) (f : ℕ → ℂ) (k : ℕ) : ℂ :=
  (d:ℂ)⁻¹ * ∑ t ∈ range d, f t * back d k t

lemma wav_inv {d : ℕ} (hd : 1 ≤ d) (f : ℕ → ℂ) (n : ℕ) :
    (∑ k ∈ Icc 1 d, freq d f k * wav d k n) = f (n % d) := by
  have hn : (d:ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  simp only [freq,mul_assoc,sum_mul]
  rw [← mul_sum,sum_comm]
  simp_rw [show ∀ t k, back d k t * wav d k n = wav d k n * back d k t from fun _ _ => mul_comm ..,
    ← mul_sum,wav_orthogonal hd]
  simp_rw [mul_ite,mul_zero]
  rw [sum_congr (s₂:=range d) (g:=fun t => if n % d=t then f t * d else (0:ℂ)) rfl
      (fun t ht => by rw [Nat.mod_eq_of_lt (mem_range.mp ht)]),
    sum_ite_eq,ite_eq_left (mem_range.mpr (Nat.mod_lt n hd))]
  field_simp

lemma V_inv {d : ℕ} (hd : 1 ≤ d) (B : Finset (ℕ × ℕ)) (n : ℕ) :
    V d B (fun _ => 1) n =
      ∑ k ∈ Icc 1 d, beta d B (fun _ => 1) k * wav d k n := by
  have h := wav_inv hd (V d B (fun _ => 1)) n
  change _ = ∑ k ∈ Icc 1 d, freq d (V d B (fun _ => 1)) k * wav d k n
  rw [h]
  simp only [V, rho, Nat.mod_mod]

lemma beta_drop {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) (B : Finset (ℕ × ℕ)) (k : ℕ) :
    beta (m*q) B (fun _ => 1) ((m*k:ℕ):ℤ) = (m:ℂ)⁻¹ * beta q B (fun _ => 1) k := by
  rw [mul_comm m q,Nat.cast_mul]
  exact SunFourier.drop q m B (fun _ => 1) k hq hm
end S24
end

end XWavePart

section XReducePart

open Finset
open scoped Classical
noncomputable section
namespace S24

abbrev Arc := Σ _q : ℕ, ℕ

def arcs (Q : ℕ) : Finset Arc := (Icc 1 Q).sigma (fun q => Icc 1 q)

def red (Q : ℕ) : Finset Arc := (Icc 1 Q).sigma fun q =>
  (Icc 1 q).filter (fun k => k.Coprime q)

def chop (p : Arc) : ℕ × Arc :=
  let g := p.2.gcd p.1
  (g, ⟨p.1/g,p.2/g⟩)

def joinArc (p : ℕ × Arc) : Arc := ⟨p.1*p.2.1,p.1*p.2.2⟩

lemma joinArc_chop (p : Arc) : joinArc (chop p) = p := by
  rcases p with ⟨q,k⟩
  simp only [chop, joinArc,Nat.mul_div_cancel' (Nat.gcd_dvd_left k q),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right k q)]

lemma chop_mem {p : Arc} {Q : ℕ} (hp : p ∈ arcs Q) : chop p ∈ Icc 1 Q ×ˢ red Q := by
  rcases p with ⟨q,k⟩
  obtain ⟨h₁,h₂⟩ := mem_sigma.mp hp
  obtain ⟨hq,hQ⟩ := mem_Icc.mp h₁
  obtain ⟨hk,hkq⟩ := mem_Icc.mp h₂
  have hg := Nat.gcd_pos_of_pos_left q (show 0 < k from hk)
  have hl := Nat.gcd_le_left q (show 0 < k from hk)
  have hr := Nat.gcd_le_right k (show 0 < q from hq)
  refine mem_product.mpr ⟨mem_Icc.mpr ⟨hg,hr.trans hQ⟩,mem_sigma.mpr ⟨?_,mem_filter.mpr ⟨?_,?_⟩⟩⟩
  · exact mem_Icc.mpr ⟨Nat.div_pos hr hg,(Nat.div_le_self _ _).trans hQ⟩
  · exact mem_Icc.mpr ⟨Nat.div_pos hl hg,Nat.div_le_div_right hkq⟩
  · exact Nat.coprime_div_gcd_div_gcd hg

lemma arc_sum {Q : ℕ} {f : ℕ → ℕ → ℝ} {g : ℕ → ℕ → ℝ}
    (hg : ∀ q k, 0 ≤ g q k)
    (h : ∀ m q k : ℕ, 1 ≤ m → 1 ≤ q → m*q ≤ Q → 1 ≤ k → k ≤ q →
        f (m*q) (m*k) ≤ (m:ℝ)⁻¹ * g q k) :
    ∑ q ∈ Icc 1 Q, ∑ k ∈ Icc 1 q, f q k ≤
      (1 + Real.log Q) * ∑ p ∈ red Q, g p.1 p.2 := by
  let F (p : ℕ × Arc) := (p.1:ℝ)⁻¹ * g p.2.1 p.2.2
  have hs : (arcs Q).image chop ⊆ Icc 1 Q ×ˢ red Q := by
    intro w hw
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
    exact chop_mem hp
  have h0 (p : Arc) (hp : p ∈ arcs Q) : f p.1 p.2 ≤ F (chop p) := by
    generalize he : chop p = t
    rcases t with ⟨m,⟨q,k⟩⟩
    have ht := chop_mem hp
    rw [he] at ht
    obtain ⟨hm,hqk⟩ := mem_product.mp ht
    obtain ⟨hq,hk⟩ := mem_sigma.mp hqk
    have he' := joinArc_chop p
    rw [he] at he'
    rw [← he'] at hp ⊢
    exact h m q k (mem_Icc.mp hm).1 (mem_Icc.mp hq).1
      (mem_Icc.mp (mem_sigma.mp hp).1).2 (mem_Icc.mp (mem_filter.mp hk).1).1
      (mem_Icc.mp (mem_filter.mp hk).1).2
  have hu : ∑ m ∈ Icc 1 Q, (m:ℝ)⁻¹ ≤ 1 + Real.log Q := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_le_one_add_log Q
  calc
    _ = ∑ p ∈ arcs Q, f p.1 p.2 := by rw [arcs,sum_sigma]
    _ ≤ ∑ p ∈ arcs Q, F (chop p) := sum_le_sum h0
    _ = ∑ x ∈ (arcs Q).image chop, F x :=
      (sum_image (Function.LeftInverse.injective joinArc_chop).injOn).symm
    _ ≤ ∑ x ∈ Icc 1 Q ×ˢ red Q, F x :=
      sum_le_sum_of_subset_of_nonneg hs fun _ _ _ =>
        mul_nonneg (by positivity) (hg _ _)
    _ = (∑ m ∈ Icc 1 Q, (m:ℝ)⁻¹) * ∑ p ∈ red Q, g p.1 p.2 := by
      rw [sum_product,sum_mul]
      simp only [F,mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right hu (sum_nonneg fun _ _ => hg _ _)
end S24
end

end XReducePart

section XSievePart

open Finset
open scoped Classical
noncomputable section
namespace S24

def err (B : Finset (ℕ × ℕ)) (L q k : ℕ) : ℝ :=
  if q.Coprime L then ‖beta q B (fun _ => 1) k‖ else 0

def den (Q L : ℕ) (B : Finset (ℕ × ℕ)) : ℝ :=
  ∑ d ∈ Icc 1 Q, (if d.Coprime L then
    ∑ k ∈ Icc 1 d, ‖beta d B (fun _ => 1) (k : ℤ)‖ ^ 2 else 0)

def unitOn {α : Type} (s : Finset α) (f : α → ℂ) := ∀ x ∈ s, ‖f x‖ ≤ 1

def localOn (Q L : ℕ) (b : ℕ → ℂ) : Prop :=
  unitOn (Icc 1 Q) b ∧ ∀ d ∈ Icc 1 Q, ¬ d.Coprime L → b d = 0

def signal (E : Finset ℕ) (a : ℕ → ℂ) (q k : ℕ) : ℂ :=
  ∑ n ∈ E, a n * wav q k n

lemma den_red (Q L : ℕ) (B : Finset (ℕ × ℕ)) :
    ∑ p ∈ red Q, err B L p.1 p.2 ^ 2 ≤ den Q L B := by
  rw [red,sum_sigma]
  unfold den
  apply sum_le_sum
  intro q _
  by_cases h : q.Coprime L
  · simp [err]
    rw [ite_eq_left h,ite_eq_left h]
    apply sum_le_sum_of_subset_of_nonneg (filter_subset ..)
    exact fun _ _ _ => sq_nonneg _
  simp [err,h]

lemma signal_bound {Q N : ℕ} (hQ : 1 ≤ Q) (hN : 1 ≤ N)
    {E : Finset ℕ} (hE : E ⊆ Icc 1 N) {a : ℕ → ℂ} (ha : unitOn E a) :
    ∑ p ∈ red Q, ‖signal E a p.1 p.2‖ ^ 2 ≤ ((N:ℝ) + (Q:ℝ)^2) * E.card := by
  let A (n : ℕ) : ℂ := if n ∈ E then a n else 0
  have hin : ∑ n ∈ Icc 1 N, ‖A n‖^2 ≤ (E.card:ℝ) := by
    rw [← sum_subset hE (show ∀ x ∈ Icc 1 N, x ∉ E → ‖A x‖^2 = 0 from
      fun x _ hx => by simp [A,hx])]
    calc
      _ ≤ ∑ _n ∈ E, (1:ℝ) := by
        apply sum_le_sum
        intro n hn
        simp only [A, hn, ite_true]
        exact pow_le_one₀ (norm_nonneg _) (ha _ hn)
      _ = _ := by simp
  have he (q k : ℕ) : signal E a q k =
      ∑ n ∈ Icc 1 N, A n * Complex.exp (2 * Real.pi * Complex.I *
        (((k*n:ℕ):ℝ) / (q:ℝ))) := by
    simp_rw [← wav_compat]
    rw [← sum_subset hE (show ∀ x ∈ Icc 1 N, x ∉ E → A x * wav q k x = 0 from
      fun x _ hx => by simp [A,hx])]
    exact sum_congr rfl fun n hn => by simp [A, hn]
  rw [red,sum_sigma]
  simp_rw [he]
  refine le_trans (le_of_eq ?_) ((Conjectures.Goldbach.MontgomeryVaughan1973AdditiveLargeSieveSharp N Q hN hQ A).trans ?_)
  · apply sum_congr rfl
    intro q _
    apply sum_congr (by ext; simp)
    exact fun _ _ => rfl
  apply mul_le_mul _ hin (by positivity) (by positivity)
  rw [Nat.cast_add, Nat.cast_pow]
  exact add_le_add_left (Nat.cast_le.mpr (Nat.sub_le _ _)) _

lemma signal_drop {m : ℕ} (hm : 1 ≤ m) (E : Finset ℕ) (a : ℕ → ℂ) (q k : ℕ) :
    signal E a (m*q) (m*k) = signal E a q k :=
  sum_congr rfl fun _ _ => by rw [wav_drop _ _ _ _ hm]

lemma term_reduced {Q L m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) (hd : m * q ≤ Q)
    {b : ℕ → ℂ} (hb : localOn Q L b) (B : Finset (ℕ × ℕ)) (k : ℕ) :
    ‖b (m*q) * beta (m*q) B (fun _ => 1) ((m*k:ℕ):ℤ)‖ ≤ (m:ℝ)⁻¹ * err B L q k := by
  have hx : m*q ∈ Icc 1 Q := mem_Icc.mpr ⟨Nat.mul_pos hm hq,hd⟩
  by_cases hqL : q.Coprime L
  · rw [err,ite_eq_left hqL,norm_mul,beta_drop hm hq,norm_mul,norm_inv,Complex.norm_natCast]
    exact mul_le_of_le_one_left (by positivity) (hb.1 _ hx)
  have hn : ¬ (m*q).Coprime L := fun h => hqL (h.of_dvd_left (dvd_mul_left _ _))
  simp [hb.2 _ hx hn,err,hqL]
end S24
end

end XSievePart

section XDualPart

open Finset
open scoped Classical
noncomputable section
namespace S24

def pairSum (Q : ℕ) (E : Finset ℕ) (a b : ℕ → ℂ) (B : Finset (ℕ × ℕ))
    (W : ℕ × ℕ → ℂ) : ℂ :=
  ∑ n ∈ E, a n * ∑ d ∈ Icc 1 Q, b d * V d B W n

def bound (N Q : ℕ) (E : Finset ℕ) (D : ℝ) : ℝ :=
  (1 + Real.log (Q:ℝ)) * (Real.sqrt D * Real.sqrt (((N:ℝ) + (Q:ℝ)^2) * E.card))

lemma bound_nonneg (N Q : ℕ) (E : Finset ℕ) (D : ℝ) : 0 ≤ bound N Q E D := by
  unfold bound
  have h : 0 ≤ Real.log (Q:ℝ) := Real.log_natCast_nonneg _
  positivity

lemma dual_identity (Q : ℕ) (E : Finset ℕ) (a b : ℕ → ℂ) (B : Finset (ℕ × ℕ)) :
    pairSum Q E a b B (fun _ => 1) =
      ∑ d ∈ Icc 1 Q, ∑ k ∈ Icc 1 d, (b d * beta d B (fun _ => 1) k) * signal E a d k := by
  unfold pairSum
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  simp_rw [V_inv (mem_Icc.mp hd).1]
  simp only [mul_sum,signal]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro n _
  ring

lemma dual_sum {Q L : ℕ} {b : ℕ → ℂ} (hb : localOn Q L b) (B : Finset (ℕ × ℕ))
    (E : Finset ℕ) (a : ℕ → ℂ) :
    ‖pairSum Q E a b B (fun _ => 1)‖ ≤
      (1 + Real.log (Q:ℝ)) * ∑ p ∈ red Q, err B L p.1 p.2 * ‖signal E a p.1 p.2‖ := by
  rw [dual_identity]
  have h0 (q k : ℕ) : 0 ≤ err B L q k * ‖signal E a q k‖ := by
    unfold err
    split <;> positivity
  refine (norm_sum_le ..).trans ((sum_le_sum fun d _ => norm_sum_le ..).trans ?_)
  refine arc_sum (g:=fun q k => err B L q k * ‖signal E a q k‖) h0 ?_
  intro m q k hm hq hmq _ _
  rw [norm_mul,signal_drop hm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (term_reduced hm hq hmq hb B k) (norm_nonneg _)

lemma dual {N Q L : ℕ} {D : ℝ} {B : Finset (ℕ × ℕ)}
    (hN : 1 ≤ N) (hQ : 1 ≤ Q) (hD : den Q L B ≤ D)
    {E : Finset ℕ} (hE : E ⊆ Icc 1 N)
    {a b : ℕ → ℂ} (ha : unitOn E a) (hb : localOn Q L b) :
    ‖pairSum Q E a b B (fun _ => 1)‖ ≤ bound N Q E D := by
  have h0 : 0 ≤ Real.log (Q:ℝ) := Real.log_natCast_nonneg _
  refine (dual_sum hb B E a).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (Real.sum_mul_le_sqrt_mul_sqrt (red Q) (fun p => err B L p.1 p.2)
    (fun p => ‖signal E a p.1 p.2‖)).trans ?_
  exact mul_le_mul (Real.sqrt_le_sqrt ((den_red Q L B).trans hD))
    (Real.sqrt_le_sqrt (signal_bound hQ hN hE ha)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
end S24
end

end XDualPart

section XAbelPart

open Finset
open scoped Classical
noncomputable section
namespace S24

abbrev Grid := ℕ → ℕ → ℂ

def rowSum (f : Grid) (u v : ℕ) := ∑ i ∈ range (u+1), ∑ j ∈ range (v+1), f i j

def var2 (P : ℕ) (w : Grid) : ℝ :=
  ‖w P P‖ + (∑ j ∈ range P, ‖w P j - w P (j+1)‖) +
  ∑ i ∈ range P, (‖w i P - w (i+1) P‖ +
    ∑ j ∈ range P, ‖w i j - w (i+1) j - (w i (j+1) - w (i+1) (j+1))‖)

lemma abel_one (P : ℕ) (w f : ℕ → ℂ) :
    ∑ i ∈ range (P+1), w i * f i =
     w P * (∑ i ∈ range (P+1), f i) +
       ∑ i ∈ range P, (w i - w (i+1)) * ∑ j ∈ range (i+1), f j := by
  induction P with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ _ (n+1),ih,sum_range_succ f (n+1),sum_range_succ (fun i => (w i - w (i+1)) * ∑ j ∈ range (i+1), f j) n]
    ring

lemma abel_iter (P : ℕ) (w f : Grid) :
    rowSum (fun i j => w i j * f i j) P P =
    ∑ j ∈ range (P+1), w P j * (∑ i ∈ range (P+1), f i j) +
    ∑ i ∈ range P, ∑ j ∈ range (P+1),
      (w i j - w (i+1) j) * ∑ k ∈ range (i+1), f k j := by
  rw [rowSum,sum_comm]
  simp_rw [show ∀ j, ∑ i ∈ range (P+1), w i j * f i j =
    w P j * (∑ i ∈ range (P+1), f i j) +
    ∑ i ∈ range P, (w i j - w (i+1) j) * ∑ k ∈ range (i+1), f k j from
      fun j => abel_one P (fun i => w i j) (fun i => f i j)]
  rw [sum_add_distrib]
  congr 1
  exact sum_comm

lemma abel_row {P : ℕ} {f : Grid} {D : ℝ}
    (hh : ∀ u v, u ≤ P → v ≤ P → ‖rowSum f u v‖ ≤ D)
    {u : ℕ} (hu : u ≤ P) (w : ℕ → ℂ) :
    ‖∑ j ∈ range (P+1), w j * (∑ i ∈ range (u+1), f i j)‖ ≤
      (‖w P‖ + ∑ j ∈ range P, ‖w j - w (j+1)‖) * D := by
  have h (v : ℕ) (hv : v ≤ P) : ‖∑ j ∈ range (v+1), ∑ i ∈ range (u+1), f i j‖ ≤ D := by
    rw [sum_comm]
    exact hh u v hu hv
  rw [abel_one,add_mul,sum_mul]
  refine (norm_add_le ..).trans (add_le_add ?_ ((norm_sum_le ..).trans ?_))
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h P le_rfl) (norm_nonneg _)
  apply sum_le_sum
  intro j hj
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h j (mem_range.mp hj).le) (norm_nonneg _)

lemma abel_two {P : ℕ} {f : Grid} {D : ℝ}
    (hh : ∀ u v, u ≤ P → v ≤ P → ‖rowSum f u v‖ ≤ D)
    (w : Grid) :
    ‖rowSum (fun i j => w i j * f i j) P P‖ ≤ var2 P w * D := by
  rw [abel_iter,var2,add_mul,sum_mul]
  refine (norm_add_le ..).trans
    (add_le_add (abel_row hh le_rfl (w P)) ((norm_sum_le ..).trans ?_))
  exact sum_le_sum fun i hi =>
    abel_row hh (mem_range.mp hi).le (fun j => w i j - w (i+1) j)

def discrepancy (d n i j : ℕ) : ℂ :=
  (if F0 i j % d = n % d then (1 : ℂ) else 0) - ((rho d n : ℂ) / (d:ℂ)^2)

def fieldGrid (Q L x y : ℕ) (E : Finset ℕ) (a b : ℕ → ℂ) : Grid :=
  fun i j => if i % L=x % L ∧ j % L=y % L then
    ∑ n ∈ E, a n * ∑ d ∈ Icc 1 Q, b d * discrepancy d n i j else 0

lemma pairSum_order (Q : ℕ) (E : Finset ℕ) (a b : ℕ → ℂ) (B : Finset (ℕ × ℕ))
    (W : ℕ × ℕ → ℂ) :
    pairSum Q E a b B W =
      ∑ x ∈ B, W x * ∑ n ∈ E, a n * ∑ d ∈ Icc 1 Q, b d * discrepancy d n x.1 x.2 := by
  unfold pairSum V discrepancy
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro n _
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro d _
  ring

lemma pairSum_rect (Q L x y u v : ℕ) (E : Finset ℕ) (a b : ℕ → ℂ) (W : ℕ × ℕ → ℂ) :
    pairSum Q E a b (rect L x y u v) W =
      rowSum (fun i j => W (i,j) * fieldGrid Q L x y E a b i j) u v := by
  rw [pairSum_order,rect,sum_product,rowSum]
  unfold seg
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : i % L=x % L
  · simp only [hi,ite_true,sum_filter,fieldGrid,true_and,mul_ite,mul_zero]
  simp [fieldGrid,hi]

def RectBound (P L x y : ℕ) (D : ℝ) : Prop :=
  ∀ u v : ℕ, u ≤ P → v ≤ P → den (Qmax P) L (rect L x y u v) ≤ D

lemma pairSum_bound {N P L x y : ℕ} {D : ℝ} (hN : 1 ≤ N) (hP : 1 ≤ P)
    (hr : RectBound P L x y D)
    {E : Finset ℕ} (hE : E ⊆ Icc 1 N)
    {a b : ℕ → ℂ} (ha : unitOn E a) (hb : localOn (Qmax P) L b) (w : Grid) :
    ‖pairSum (Qmax P) E a b (rect L x y P P) (fun z => w z.1 z.2)‖ ≤
      var2 P w * bound N (Qmax P) E D := by
  have hQ : 1 ≤ Qmax P := by unfold Qmax; exact Nat.mul_pos (by decide) (pow_pos hP _)
  rw [pairSum_rect]
  apply abel_two
  intro u v hu hv
  have h := dual hN hQ (hr u v hu hv) hE ha hb
  rw [pairSum_rect] at h
  simp only [one_mul] at h
  exact h
end S24
end

end XAbelPart

section XChordPart

open Finset
open scoped Classical
noncomputable section
namespace S24

def edge (T k : ℕ) : ℝ := (min k (T-k) : ℕ)

lemma edge_nonneg (T k : ℕ) : 0 ≤ edge T k := Nat.cast_nonneg _

lemma back_mirror {T k : ℕ} (hT : 1 ≤ T) (hk : k ≤ T) (n : ℕ) :
    back T k n * back T (T-k) n = 1 := by
  have hn : (T:ℂ) ≠ 0 := by exact_mod_cast (by omega : T ≠ 0)
  unfold back SunFourier.e
  rw [← Complex.exp_add]
  push_cast [Nat.cast_sub hk]
  rw [show (-2:ℂ) * Real.pi * Complex.I * ((k:ℂ)*n/T) +
        -2 * Real.pi * Complex.I * (((T:ℂ)-k)*n/T) =
        ((-(n:ℤ):ℤ):ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp; ring,
      Complex.exp_int_mul_two_pi_mul_I]

lemma back_chord {T k : ℕ} (hT : 1 ≤ T) (hk : k ≤ T) (n : ℕ) :
    ‖back T k n - 1‖ =
      ‖Complex.exp (Complex.I * ((-(2 * Real.pi * edge T k * n / T) : ℝ) : ℂ)) - 1‖ := by
  have h1 : ‖back T k n - 1‖ = ‖back T (min k (T-k)) n - 1‖ := by
    rcases min_choice k (T-k) with h|h
    · rw [h]
    rw [h, ← one_mul ‖back T (T-k) n - 1‖,← back_norm T k n,← norm_mul,
      mul_sub,back_mirror hT hk,mul_one,norm_sub_rev]
  rw [h1]
  congr 2
  unfold back SunFourier.e edge
  generalize min k (T-k) = m
  congr 1
  push_cast
  ring

def rate (T k : ℕ) : ℝ := 2 * Real.pi * edge T k / T

lemma rate_nonneg (T k : ℕ) : 0 ≤ rate T k := by
  have h := edge_nonneg T k
  unfold rate
  positivity

lemma back_cost {T k : ℕ} (hT : 1 ≤ T) (hk : k ≤ T) (n : ℕ) :
    ‖back T k n - 1‖ ≤ rate T k * n := by
  have h := edge_nonneg T k
  rw [back_chord hT hk]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs,abs_neg,abs_of_nonneg (by positivity),rate]
  exact le_of_eq (by ring)

lemma back_one_lower {T k : ℕ} (hT : 1 ≤ T) (hk : k ≤ T) :
    4 * edge T k / T ≤ ‖back T k 1 - 1‖ := by
  have h : 0 ≤ edge T k := edge_nonneg ..
  have ht : (0:ℝ) < T := by exact_mod_cast hT
  have hle : 2 * edge T k ≤ T := by
    unfold edge
    exact_mod_cast (by omega : 2 * min k (T-k) ≤ T)
  rw [back_chord hT hk,Complex.norm_exp_I_mul_ofReal_sub_one,
    Nat.cast_one,mul_one,neg_div,Real.sin_neg,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos
      (by norm_num : (0:ℝ)<2)]
  have hh : 2 * Real.pi * edge T k / T / 2 = Real.pi * edge T k / T := by ring
  rw [hh]
  have hu : Real.pi * edge T k / T ≤ Real.pi / 2 := by
    rw [div_le_iff₀ ht]
    nlinarith [mul_le_mul_of_nonneg_left hle Real.pi_pos.le]
  have hs := Real.mul_le_sin (by positivity) hu
  have hi : 4 * edge T k / T = 2 * (2 / Real.pi * (Real.pi * edge T k / T)) := by
    field_simp
    ring
  rw [hi]
  exact mul_le_mul_of_nonneg_left (hs.trans (le_abs_self _)) (by norm_num)
end S24
end

end XChordPart

section XVarPart

open Finset
open scoped Classical
noncomputable section
namespace S24

def width (i j : ℕ) := F0 (i+1) j - F0 i j
def rise (i j : ℕ) := F0 i (j+1) - F0 i j

lemma Fmono {i j u v : ℕ} (hi : i ≤ u) (hj : j ≤ v) : F0 i j ≤ F0 u v := by
  unfold F0
  gcongr

lemma width_eq (i j : ℕ) : F0 i j + width i j = F0 (i+1) j :=
  Nat.add_sub_of_le (Fmono (by omega) le_rfl)

lemma rise_eq (i j : ℕ) : F0 i j + rise i j = F0 i (j+1) :=
  Nat.add_sub_of_le (Fmono le_rfl (by omega))

lemma width_mono (i : ℕ) : Monotone (width i) := by
  have e (j : ℕ) : width i j =
      4*i^3 + 6*i^2 + 4*i + 1 + j^2*(2*i+1+12*j) := by
    apply Nat.add_left_cancel (n:=F0 i j)
    rw [width_eq]
    unfold F0
    ring
  intro j k h
  rw [e,e]
  gcongr

lemma sum_delta {f : ℕ → ℕ} (hf : Monotone f) (P : ℕ) :
    ∑ i ∈ range P, ((f (i+1) - f i : ℕ):ℝ) ≤ f P := by
  simp_rw [Nat.cast_sub (hf (Nat.le_succ _))]
  rw [sum_range_sub (fun i => (f i:ℝ)) P]
  exact sub_le_self _ (by positivity)

lemma sum_width (P : ℕ) : ∑ i ∈ range P, (width i P : ℝ) ≤ F0 P P :=
  sum_delta (f:=fun i => F0 i P) (fun _ _ h => Fmono h le_rfl) P

lemma sum_rise {i P : ℕ} (hi : i ≤ P) :
    ∑ j ∈ range P, (rise i j : ℝ) ≤ F0 P P :=
  (sum_delta (f:=F0 i) (fun _ _ h => Fmono le_rfl h) P).trans
    (Nat.cast_le.mpr (Fmono hi le_rfl))

def weight (T k : ℕ) : Grid := fun i j => back T k (F0 i j)

section
variable {T k : ℕ} (hT : 1 ≤ T) (hk : k ≤ T)
include hT hk

lemma back_delta {x y : ℕ} (h : x ≤ y) :
    ‖back T k x - back T k y‖ ≤ rate T k * ((y-x:ℕ):ℝ) := by
  have he : back T k x - back T k y = back T k x * (1-back T k (y-x)) := by
    rw [mul_sub, mul_one,← back_add, Nat.add_sub_of_le h]
  rw [he,norm_mul,back_norm,one_mul,norm_sub_rev]
  exact back_cost hT hk _

lemma mixed_cost {j P : ℕ} (hj : j ≤ P) (i : ℕ) :
    ‖weight T k i j - weight T k (i+1) j -
      (weight T k i (j+1) - weight T k (i+1) (j+1))‖ ≤
      rate T k * rise i j * (rate T k * width i P) +
        rate T k * ((width i (j+1) - width i j : ℕ):ℝ) := by
  have step (y : ℕ) :
      weight T k i y - weight T k (i+1) y = weight T k i y * (1-back T k (width i y)) := by
    unfold weight
    rw [mul_sub,mul_one,← back_add,width_eq]
  rw [step,step,show weight T k i j * (1-back T k (width i j)) -
      weight T k i (j+1) * (1-back T k (width i (j+1))) =
      (weight T k i j - weight T k i (j+1)) * (1-back T k (width i j)) +
      weight T k i (j+1) * (back T k (width i (j+1)) - back T k (width i j)) by ring]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · rw [norm_mul,norm_sub_rev (1:ℂ)]
    exact mul_le_mul (back_delta hT hk (Fmono le_rfl (Nat.le_succ j)))
      ((back_cost hT hk _).trans (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (width_mono i hj)) (rate_nonneg _ _)))
      (norm_nonneg _) (mul_nonneg (rate_nonneg _ _) (by positivity))
  · rw [norm_mul,weight,back_norm,one_mul,norm_sub_rev]
    exact back_delta hT hk (width_mono i (Nat.le_succ _))

end

def period (P : ℕ) := 32768 * P ^ 4

lemma period_pos {P : ℕ} (hP : 1 ≤ P) : 1 ≤ period P :=
  Nat.mul_pos (by decide) (pow_pos hP _)

lemma Fmax (P : ℕ) : F0 P P = 50 * P^4 := by unfold F0; ring

lemma FM_bound {P : ℕ} (hP : 1 ≤ P) (k : ℕ) :
    rate (period P) k * F0 P P ≤ edge (period P) k := by
  have h : (0:ℝ) < P := by exact_mod_cast hP
  rw [rate,Fmax]
  have ht : (period P:ℝ) = 32768 * (P:ℝ)^4 := by simp [period]
  rw [ht]
  push_cast
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have he := edge_nonneg (period P) k
  have hb : 2 * Real.pi * 50 ≤ (32768:ℝ) := by linarith [Real.pi_lt_four]
  convert mul_le_mul_of_nonneg_right hb (mul_nonneg he (show (0:ℝ) ≤ (P:ℝ)^4 by positivity)) using 1 <;> ring

lemma var2_bound {T k : ℕ} (hT : 1 ≤ T) (hk : k ≤ T) (P : ℕ) :
    var2 P (weight T k) ≤
      1 + rate T k * F0 P P + (2 + rate T k * F0 P P) * (rate T k * F0 P P) := by
  have hr := rate_nonneg T k
  have hw : ‖weight T k P P‖ = 1 := back_norm ..
  have h0 : 0 ≤ 2 + rate T k * F0 P P := by positivity
  rw [var2,hw]
  apply add_le_add
  · apply add_le_add le_rfl
    refine le_trans (sum_le_sum (fun j _ =>
      back_delta hT hk (Fmono (le_refl P) (Nat.le_succ j)))) ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_rise le_rfl) hr
  have hstep (i : ℕ) (hi : i ∈ range P) :
      ‖weight T k i P - weight T k (i+1) P‖ +
        ∑ j ∈ range P, ‖weight T k i j - weight T k (i+1) j -
          (weight T k i (j+1) - weight T k (i+1) (j+1))‖ ≤
      (2 + rate T k * F0 P P) * (rate T k * width i P) := by
    have hi' := (mem_range.mp hi).le
    have hz := sum_le_sum (s:=range P) (fun j hj => mixed_cost hT hk (mem_range.mp hj).le i)
    rw [sum_add_distrib,← sum_mul,← mul_sum,← mul_sum] at hz
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sum_rise hi') hr)
      (mul_nonneg hr (Nat.cast_nonneg (α:=ℝ) (width i P)))
    have hc := mul_le_mul_of_nonneg_left (sum_delta (width_mono i) P) hr
    have h1 : ‖weight T k i P - weight T k (i+1) P‖ ≤ rate T k * width i P :=
      back_delta hT hk (Fmono (Nat.le_succ i) le_rfl)
    exact (add_le_add h1 (hz.trans (add_le_add hm hc))).trans (le_of_eq (by ring))
  refine (sum_le_sum hstep).trans ?_
  rw [← mul_sum,← mul_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_width P) hr) h0

lemma weighted_bound {P k : ℕ} (hP : 1 ≤ P) (hk : k ≤ period P) :
    var2 P (weight (period P) k) ≤ 3 * (1 + edge (period P) k)^2 := by
  have h0 := rate_nonneg (period P) k
  have he := edge_nonneg (period P) k
  have h := FM_bound hP k
  refine (var2_bound (period_pos hP) hk P).trans ?_
  refine (add_le_add (add_le_add le_rfl h) (mul_le_mul (add_le_add le_rfl h) h
      (by positivity) (by positivity))).trans ?_
  nlinarith [sq_nonneg (edge (period P) k)]
end S24
end

end XVarPart

section XMeanPart

open Finset
open scoped Classical BigOperators
noncomputable section
namespace S24

abbrev Four (J : ℕ) := Fin 4 → Fin J

def total {J : ℕ} (s : Four J) := ∑ i, (s i).val

lemma total_lt {J : ℕ} (s : Four J) : total s < 4 * J := by
  rw [total,Fin.sum_univ_four]
  omega

lemma avg_norm {ι : Type} [Fintype ι] [Nonempty ι] {f : ι → ℂ} {B : ℝ}
    (h : ∀ i, ‖f i‖ ≤ B) : ‖𝔼 i, f i‖ ≤ B := by
  rw [expect_eq_sum_div_card,norm_div,Complex.norm_natCast,div_le_iff₀]
  · refine (norm_sum_le ..).trans ((sum_le_sum (fun i _ => h i)).trans ?_)
    rw [sum_const,nsmul_eq_mul,mul_comm]
  · exact_mod_cast card_pos.mpr univ_nonempty

lemma four_split {J M b : ℕ} (he : J = M*b) (f : ℕ → ℂ) :
    (𝔼 s : Four J, f (total s)) =
      𝔼 u : Four b, 𝔼 w : Four M, f (total u + b * total w) := by
  subst J
  let eqv : (Four M × Four b) ≃ Four (M*b) :=
    (Equiv.arrowProdEquivProdArrow (Fin 4) (fun _ => Fin M) (fun _ => Fin b)).symm.trans
      (Equiv.arrowCongr (Equiv.refl _) finProdFinEquiv)
  have h : (𝔼 x : Four M × Four b, f (total x.2 + b * total x.1)) =
      𝔼 s : Four (M*b), f (total s) := by
    apply Fintype.expect_equiv eqv
    intro x
    congr 1
    change _ = ∑ i, ((x.2 i).val + b * (x.1 i).val)
    rw [sum_add_distrib,← mul_sum]
    rfl
  rw [← h,← univ_product_univ,expect_product,expect_comm]

lemma four_fact {J : ℕ} (T k : ℕ) :
    (𝔼 w : Four J, back T k (total w)) =
      (𝔼 i : Fin J, back T k i.val)^4 := by
  have he (w : Four J) : back T k (total w) = ∏ i, back T k (w i).val := by
    rw [total,Fin.sum_univ_four,Fin.prod_univ_four]
    simp only [back_add]
  simp_rw [he,expect_eq_sum_div_card]
  rw [← Fintype.prod_sum (κ:=fun _ : Fin 4 => Fin J) (fun _ j => back T k j.val)]
  simp [Four, div_pow]

lemma back_pow (T k n : ℕ) : back T k n = back T k 1 ^ n := by
  induction n with
  | zero => simp [back,SunFourier.e]
  | succ i h => rw [back_add,h,pow_succ]

lemma back_geom (M T k : ℕ) :
    ‖∑ i : Fin M, back T k i.val‖ * ‖back T k 1 - 1‖ ≤ 2 := by
  rw [← norm_mul,Fin.sum_univ_eq_sum_range (fun n => back T k n)]
  have he : ∑ n ∈ range M, back T k n = ∑ n ∈ range M, back T k 1 ^ n :=
    sum_congr rfl fun i _ => back_pow T k i
  rw [he,geom_sum_mul,← back_pow]
  refine (norm_sub_le ..).trans ?_
  rw [back_norm,norm_one]
  norm_num

def widthK (T k : ℕ) : ℝ := 1 + edge T k

lemma widthK_ge (T k : ℕ) : 1 ≤ widthK T k := le_add_of_nonneg_right (edge_nonneg T k)

lemma widthK_pos (T k : ℕ) : 0 < widthK T k := lt_of_lt_of_le one_pos (widthK_ge T k)

lemma geom_avg {M T k : ℕ} (hM : 1 ≤ M) (hT : 1 ≤ T) (hk : k ≤ T)
    (ht : T ≤ 32768 * M) :
    ‖𝔼 i : Fin M, back T k i.val‖ ≤ 32769 / widthK T k := by
  have hm : (0:ℝ) < M := by exact_mod_cast hM
  have hn : (0:ℝ) < T := by exact_mod_cast hT
  have hi : (T:ℝ) ≤ 32768 * M := by exact_mod_cast ht
  have : NeZero M := ⟨by omega⟩
  have h1 : ‖𝔼 i : Fin M, back T k i.val‖ ≤ 1 :=
    avg_norm fun _ => (back_norm ..).le
  rw [le_div_iff₀ (widthK_pos _ _),widthK,mul_add,mul_one]
  suffices ‖𝔼 i : Fin M, back T k i.val‖ * edge T k ≤ 32768 by linarith
  rw [expect_eq_sum_div_card,norm_div,Complex.norm_natCast,card_univ,Fintype.card_fin,
    div_mul_eq_mul_div,div_le_iff₀ hm]
  have h := (mul_le_mul_of_nonneg_left (back_one_lower hT hk)
    (norm_nonneg _)).trans (back_geom M T k)
  rw [← mul_div_assoc, div_le_iff₀ hn] at h
  nlinarith

def fade (T k : ℕ) : ℝ := (32769 / widthK T k) ^ 4

lemma fade_pos (T k : ℕ) : 0 < fade T k := by
  have h := widthK_pos T k
  unfold fade
  positivity

lemma four_bound {J M b T k y : ℕ} (he : J = M*b) (hb : 1 ≤ b)
    (hM : 1 ≤ M) (hT : 1 ≤ T) (hk : k ≤ T) (ht : T ≤ 32768 * M) :
    ‖𝔼 s : Four J, back T k (y + total s / b)‖ ≤ fade T k := by
  have : NeZero b := ⟨by omega⟩
  rw [four_split he (fun z => back T k (y + z / b))]
  apply avg_norm
  intro u
  simp only [Nat.add_mul_div_left _ _ hb,← add_assoc,back_add,← mul_expect,four_fact]
  rw [norm_mul,norm_mul,back_norm,back_norm,one_mul,one_mul,norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (geom_avg hM hT hk ht) _
end S24
end

end XMeanPart

section XWindowPart

open Finset
open scoped Classical BigOperators
noncomputable section
namespace S24

def gate (T N k : ℕ) : ℂ := (T:ℂ)⁻¹ * ∑ t ∈ Icc 1 N, back T k t

lemma gate_le {T N : ℕ} (hT : 1 ≤ T) (hN : N ≤ T) (k : ℕ) :
    ‖gate T N k‖ ≤ 1 := by
  have h : (0:ℝ) < T := by exact_mod_cast hT
  rw [gate,norm_mul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ h,mul_one]
  refine (norm_sum_le ..).trans ?_
  simp only [back_norm,sum_const, Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,mul_one]
  exact_mod_cast hN

def flag (p : Prop) : ℂ := by classical exact if p then 1 else 0

lemma flag_of {p : Prop} (h : p) : flag p = 1 := by simp [flag,h]
lemma flag_not {p : Prop} (h : ¬p) : flag p = 0 := by simp [flag,h]

lemma gate_id {T N n a : ℕ} (hn : n ≤ N) (hs : a+N < T) :
    flag (a<n) = ∑ k ∈ Icc 1 T, gate T N k * back T k a * wav T k n := by
  have ht : 1 ≤ T := by omega
  have hT : (T:ℂ) ≠ 0 := by exact_mod_cast (by omega : T ≠ 0)
  have ex (k : ℕ) : gate T N k * back T k a * wav T k n =
      (T:ℂ)⁻¹ * ∑ t ∈ Icc 1 N, wav T k n * back T k (a+t) := by
    simp only [gate,back_add,mul_sum,sum_mul]
    apply sum_congr rfl
    intro t _
    ring
  simp_rw [ex]
  rw [← mul_sum,sum_comm]
  have ev (t : ℕ) (h : t ∈ Icc 1 N) : ∑ k ∈ Icc 1 T, wav T k n * back T k (a+t) =
      if n=a+t then (T:ℂ) else 0 := by
    rw [wav_orthogonal ht, Nat.mod_eq_of_lt (show n < T by omega),
        Nat.mod_eq_of_lt (show a+t < T by have := (mem_Icc.mp h).2; omega)]
  rw [sum_congr rfl ev]
  by_cases he : a < n
  · rw [flag_of he,sum_eq_single_of_mem (n-a) (mem_Icc.mpr (by omega))]
    · rw [Nat.add_sub_of_le he.le,ite_eq_left rfl,inv_mul_cancel₀ hT]
    intro t _ ht'
    exact ite_eq_right (by omega)
  rw [flag_not he,sum_eq_zero,mul_zero]
  intro t ht'
  have := (mem_Icc.mp ht').1
  exact ite_eq_right (by omega)

def top (P : ℕ) : ℕ := 1024 * P ^ 4
def scale (P : ℕ) : ℕ := Nat.factorial (4 * Qmax P)
def slots (P : ℕ) : ℕ := scale P * P^2
def cut (P s : ℕ) := slots P + s
def shift (P c s : ℕ) := c * P^2 + s / (scale P / c)

lemma scale_pos (P : ℕ) : 1 ≤ scale P := Nat.factorial_pos _

lemma slots_pos {P : ℕ} (hP : 1 ≤ P) : 1 ≤ slots P :=
  Nat.mul_pos (scale_pos P) (pow_pos hP _)

lemma cut_pos {P : ℕ} (hP : 1 ≤ P) (s : ℕ) : 1 ≤ cut P s :=
  (slots_pos hP).trans (Nat.le_add_right _ _)

lemma cut_hi {P s : ℕ} (hs : s < 4 * slots P) :
    cut P s < 5 * (scale P * P ^ 2) := by unfold cut slots at *; omega

lemma scale_dvd {c P : ℕ} (hc : 1 ≤ c) (hc' : c ≤ 4 * Qmax P) : c ∣ scale P :=
  Nat.dvd_factorial hc hc'

lemma scale_quot {c P : ℕ} (hc : 1 ≤ c) (hc' : c ≤ 4 * Qmax P) :
    1 ≤ scale P / c := Nat.div_pos (Nat.le_of_dvd (scale_pos P) (scale_dvd hc hc')) hc

lemma shift_div {P c : ℕ} (hc : 1 ≤ c) (hc' : c ≤ 4 * Qmax P) (s : ℕ) :
    shift P c s = cut P s / (scale P / c) := by
  have hb := scale_quot hc hc'
  have he : slots P = (scale P / c) * (c * P^2) := by
    rw [← mul_assoc,Nat.div_mul_cancel (scale_dvd hc hc')]
    rfl
  rw [shift,cut,he, Nat.mul_add_div hb]

lemma shift_iff {P c : ℕ} (hc : 1 ≤ c) (hc' : c ≤ 4 * Qmax P) (s y : ℕ) :
    c * cut P s < scale P * y ↔ shift P c s < y := by
  rw [shift_div hc hc',Nat.div_lt_iff_lt_mul (scale_quot hc hc')]
  conv_rhs => rw [← Nat.mul_lt_mul_left hc]
  rw [mul_left_comm c y,Nat.mul_div_cancel' (scale_dvd hc hc'),mul_comm y]


lemma shift_hi {P c s : ℕ} (hc : 1 ≤ c) (hc' : c ≤ 4 * Qmax P) (hs : s < 4 * slots P) :
    shift P c s < 5 * c * P ^ 2 := by
  rw [← shift_iff hc hc']
  exact (Nat.mul_lt_mul_of_pos_left (cut_hi hs) hc).trans_eq (by ring)

lemma shift_safe {P c s h : ℕ} (hc : 1 ≤ c) (hc' : c ≤ 4 * Qmax P) (hs : s < 4 * slots P)
    (hh : h ≤ 50 * P ^ 4) :
    (shift P c s + h) + top P < period P := by
  have he := shift_hi hc hc' hs
  have hu : 5 * c * P ^ 2 ≤ 20480 * P ^ 4 :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5 hc')).trans_eq (by unfold Qmax; ring)
  unfold top period
  omega

def coeff (P c k : ℕ) : ℂ :=
  gate (period P) (top P) k *
    (𝔼 s : Four (slots P), back (period P) k (shift P c (total s)))

lemma coeff_bound {P c k : ℕ} (hP : 1 ≤ P) (hc : P^2 ≤ c)
    (hc' : c ≤ 4 * Qmax P) (hk : k ≤ period P) :
    ‖coeff P c k‖ ≤ fade (period P) k := by
  have hc1 := (show 1 ≤ P^2 from Nat.one_le_pow _ _ hP).trans hc
  have ht : top P ≤ period P := Nat.mul_le_mul_right _ (by decide : 1024 ≤ 32768)
  rw [coeff,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (gate_le (period_pos hP) ht k)).trans ?_
  have he : slots P = c * P^2 * (scale P / c) := by
    rw [mul_right_comm,Nat.mul_div_cancel' (scale_dvd hc1 hc')]
    rfl
  have hu : period P ≤ 32768 * (c * P^2) := by
    have ha := Nat.mul_le_mul_right (P^2) hc
    rw [← pow_add] at ha
    exact Nat.mul_le_mul_left _ ha
  exact four_bound he (scale_quot hc1 hc') (Nat.mul_pos hc1 (pow_pos hP _)) (period_pos hP) hk hu

lemma cutoff_wave {P c n h : ℕ} (hc : 1 ≤ c) (hc' : c ≤ 4 * Qmax P)
    (hn : n ≤ top P) (hh : h ≤ 50 * P^4) :
    (𝔼 s : Four (slots P), flag (c * cut P (total s) < scale P * (n-h))) =
      ∑ k ∈ Icc 1 (period P), coeff P c k * back (period P) k h * wav (period P) k n := by
  have hs (s : Four (slots P)) :
      flag (c * cut P (total s) < scale P * (n-h)) =
        ∑ k ∈ Icc 1 (period P),
          gate (period P) (top P) k * back (period P) k (shift P c (total s)) *
          back (period P) k h * wav (period P) k n := by
    rw [shift_iff hc hc',Nat.lt_sub_iff_add_lt,gate_id hn (shift_safe hc hc' (total_lt s) hh)]
    exact sum_congr rfl fun _ _ => by rw [back_add,← mul_assoc]
  simp_rw [hs]
  rw [expect_sum_comm]
  apply sum_congr rfl
  intro k _
  rw [coeff,mul_expect,expect_mul,expect_mul]
end S24
end

end XWindowPart

section XDecayPart

open Finset
open scoped Classical BigOperators
noncomputable section
namespace S24

def smoothCost : ℝ := 12 * (32769 : ℝ)^4

lemma smoothCost_pos : 0 < smoothCost := by unfold smoothCost; positivity

private def invSquare (k : ℕ) : ℝ := 1 / (1 + (k:ℝ)) ^ 2

lemma invSquare_sum (M : ℕ) : ∑ i ∈ range M, invSquare i ≤ 2 := by
  let f (i : ℕ) : ℝ := -2 / (1 + (i:ℝ))
  have h (i : ℕ) : invSquare i ≤ f (i+1) - f i := by
    dsimp [invSquare,f]
    push_cast
    field_simp
    nlinarith [Nat.cast_nonneg (α:=ℝ) i]
  refine (sum_le_sum (fun i _ => h i)).trans ?_
  rw [sum_range_sub]
  have h1 : f M ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  have h2 : f 0 = -2 := by norm_num [f]
  linarith

lemma edges_sum (T : ℕ) : ∑ k ∈ Icc 1 T, 1 / widthK T k ^ 2 ≤ 4 := by
  have hs : Icc 1 T ⊆ range (T+1) := fun i hi =>
    mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hi).2)
  have h (k : ℕ) : 1 / widthK T k ^ 2 ≤ invSquare k + invSquare (T-k) := by
    unfold widthK edge invSquare
    rcases min_choice k (T-k) with h|h <;> rw [h] <;>
      first | exact le_add_of_nonneg_right (by positivity) | exact le_add_of_nonneg_left (by positivity)
  refine (sum_le_sum (fun k _ => h k)).trans
    ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by unfold invSquare; positivity)).trans ?_)
  rw [sum_add_distrib]
  have he : ∑ k ∈ range (T+1), invSquare (T-k) = ∑ k ∈ range (T+1), invSquare k := by
    simpa using sum_range_reflect invSquare (T+1)
  rw [he]
  linarith [invSquare_sum (T+1)]

lemma spectrum_cost {P : ℕ} (hP : 1 ≤ P) :
    ∑ k ∈ Icc 1 (period P), fade (period P) k * var2 P (weight (period P) k) ≤
      smoothCost := by
  let T := period P
  have h (k : ℕ) (hk : k ∈ Icc 1 T) :
      fade T k * var2 P (weight T k) ≤ (3 * 32769^4) * (1 / widthK T k ^ 2) := by
    have hp := widthK_pos T k
    have hc : var2 P (weight T k) ≤ 3 * widthK T k ^ 2 :=
      weighted_bound hP (mem_Icc.mp hk).2
    refine (mul_le_mul_of_nonneg_left hc (fade_pos T k).le).trans_eq ?_
    unfold fade
    field_simp
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (edges_sum T) (by positivity : (0:ℝ) ≤ 3*32769^4)).trans
    (le_of_eq (by unfold smoothCost; ring))
end S24
end

end XDecayPart

section XChargePart

open Finset
open scoped Classical BigOperators
noncomputable section
namespace S24

def fee (L d : ℕ) : ℂ := if d.Coprime L then (chi d:ℂ) else 0

lemma fee_le (L d : ℕ) : ‖fee L d‖ ≤ 1 := by
  unfold fee chi
  split_ifs <;> simp

lemma flag_norm (p : Prop) : ‖flag p‖ ≤ 1 := by
  by_cases h : p
  · rw [flag_of h,norm_one]
  rw [flag_not h,norm_zero]; exact zero_le_one

def firstCut (P s d : ℕ) : ℂ := flag (scale P * d ≤ cut P s)
def secondCut (P r s d y : ℕ) : ℂ := flag (r * d * cut P s < scale P * y)

def frontFee (P L d : ℕ) : ℂ :=
  fee L d * (𝔼 s : Four (slots P), firstCut P (total s) d)

def midFee (P L d : ℕ) : ℂ :=
  fee L d * flag (d ≤ P^2)

def tailFee (P L r k d : ℕ) : ℂ :=
  if d ≤ P^2 then 0 else fee L d * coeff P (r*d) k / (fade (period P) k : ℂ)

lemma frontFee_local {P : ℕ} (hP : 1 ≤ P) (L : ℕ) : localOn (Qmax P) L (frontFee P L) := by
  have : NeZero (slots P) := ⟨(show 0 < slots P from slots_pos hP).ne'⟩
  constructor
  · intro d _
    rw [frontFee,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (fee_le L d)).trans (avg_norm (fun _ => flag_norm _))
  exact fun d _ h => by simp [frontFee,fee,h]

lemma midFee_local (P L : ℕ) : localOn (Qmax P) L (midFee P L) := by
  constructor
  · intro d _
    rw [midFee,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (fee_le L d)).trans (flag_norm _)
  exact fun d _ h => by simp [midFee,fee,h]

lemma tailFee_local {P r k : ℕ} (hP : 1 ≤ P) (hr : 1 ≤ r) (hr' : r ≤ 4)
    (hk : k ≤ period P) (L : ℕ) : localOn (Qmax P) L (tailFee P L r k) := by
  constructor
  · intro d hd
    unfold tailFee
    split
    · simp
    next h =>
      have hp := fade_pos (period P) k
      rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
        div_le_iff₀ hp,one_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (fee_le L d)).trans
        (coeff_bound hP ((le_of_not_ge h).trans (Nat.le_mul_of_pos_left d hr))
          (Nat.mul_le_mul hr' (mem_Icc.mp hd).2) hk)
  exact fun d _ h => by simp [tailFee,fee,h]

lemma small_second {P d r y : ℕ} (hr : r ≤ 4) (hd : d ≤ P^2)
    (hy : 78 * P^4 ≤ y) {s : ℕ} (hs : s < 4 * slots P) :
    secondCut P r s d y = 1 := by
  apply flag_of
  calc
    _ ≤ (4*P^2) * (5*(scale P * P^2)) :=
      Nat.mul_le_mul (Nat.mul_le_mul hr hd) (cut_hi hs).le
    _ = scale P * (20 * P^4) := by ring
    _ < scale P * y := by
      have h0 : 0 < P := by by_contra! h; simp [show P=0 by omega,slots] at hs
      apply Nat.mul_lt_mul_of_pos_left _ (scale_pos P)
      have hp : 0 < P^4 := pow_pos h0 _
      omega

def toll (P L r d y : ℕ) : ℂ :=
  𝔼 s : Four (slots P), fee L d * (firstCut P (total s) d + secondCut P r (total s) d y)

lemma toll_formula {P r d h n : ℕ} (hP : 1 ≤ P) (hr : 1 ≤ r) (hr' : r ≤ 4)
    (hd : d ∈ Icc 1 (Qmax P)) (hn : 128*P^4 ≤ n) (hN : n ≤ top P) (hh : h ≤ 50*P^4) (L : ℕ) :
    toll P L r d (n-h) = frontFee P L d + midFee P L d +
     ∑ k ∈ Icc 1 (period P), (fade (period P) k:ℂ) *
      (wav (period P) k n * (tailFee P L r k d * back (period P) k h)) := by
  have : NeZero (slots P) := ⟨(show 0 < slots P from slots_pos hP).ne'⟩
  rw [toll,← mul_expect,expect_add_distrib,mul_add,frontFee,midFee,add_assoc]
  congr 1
  by_cases hsmall : d ≤ P^2
  · simp only [show ∀ s : Four (slots P), secondCut P r (total s) d (n-h) = 1 from
      fun s => small_second hr' hsmall (by omega) (total_lt s),
      tailFee,flag_of hsmall,ite_eq_left hsmall,Fintype.expect_const,mul_zero,zero_mul,sum_const_zero,add_zero]
  have hc : 1 ≤ r*d := Nat.mul_pos hr (mem_Icc.mp hd).1
  have hc' := Nat.mul_le_mul hr' (mem_Icc.mp hd).2
  unfold secondCut
  rw [cutoff_wave hc hc' hN hh,flag_not hsmall,mul_zero,zero_add,mul_sum]
  apply sum_congr rfl
  intro k _
  have hz : (fade (period P) k:ℂ) ≠ 0 := by exact_mod_cast (fade_pos (period P) k).ne'
  rw [tailFee,ite_eq_right hsmall]
  field_simp
end S24
end

end XChargePart

section XErrorPart

open Finset
open scoped Classical BigOperators
noncomputable section
namespace S24

def slab (P n : ℕ) : Prop := 128*P^4 ≤ n ∧ n ≤ top P

def headError (P L r n : ℕ) (z : ℕ × ℕ) : ℂ :=
  ∑ d ∈ Icc 1 (Qmax P), toll P L r d (n - F0 z.1 z.2) * discrepancy d n z.1 z.2

def tailSum (P L r k : ℕ) (E : Finset ℕ) (B : Finset (ℕ × ℕ)) : ℂ :=
  (fade (period P) k : ℂ) *
    pairSum (Qmax P) E (wav (period P) k) (tailFee P L r k) B
      (fun z => weight (period P) k z.1 z.2)

lemma pair_flat (Q : ℕ) (E : Finset ℕ) (a b : ℕ → ℂ) (B : Finset (ℕ × ℕ))
    (W : ℕ × ℕ → ℂ) :
    pairSum Q E a b B W =
      ∑ n ∈ E, ∑ z ∈ B, ∑ d ∈ Icc 1 Q,
        a n * (b d * W z) * discrepancy d n z.1 z.2 := by
  rw [pairSum_order,sum_comm]
  simp only [mul_sum]
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro d _
  ring

lemma tail_flat (P L r : ℕ) (E : Finset ℕ) (B : Finset (ℕ × ℕ)) :
    ∑ k ∈ Icc 1 (period P), tailSum P L r k E B =
      ∑ n ∈ E, ∑ z ∈ B, ∑ d ∈ Icc 1 (Qmax P), ∑ k ∈ Icc 1 (period P),
        ((fade (period P) k : ℂ) * (wav (period P) k n *
          (tailFee P L r k d * back (period P) k (F0 z.1 z.2)))) *
            discrepancy d n z.1 z.2 := by
  simp only [tailSum,pair_flat,mul_sum,weight,mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [sum_comm]

lemma rect_le {L x y P : ℕ} {z : ℕ × ℕ} (hz : z ∈ rect L x y P P) :
    F0 z.1 z.2 ≤ 50 * P^4 := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp hz
  exact (Fmono (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp h₁).1))
    (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp h₂).1))).trans_eq (Fmax P)

lemma agg_identity {P r : ℕ} (hP : 1 ≤ P) (hr : 1 ≤ r) (hr' : r ≤ 4)
    {E : Finset ℕ} (he : ∀ n ∈ E, slab P n) (L x y : ℕ) :
    let B := rect L x y P P
    (∑ n ∈ E, ∑ z ∈ B, headError P L r n z) =
      pairSum (Qmax P) E (fun _ => 1) (frontFee P L) B (fun _ => 1) +
      pairSum (Qmax P) E (fun _ => 1) (midFee P L) B (fun _ => 1) +
      ∑ k ∈ Icc 1 (period P), tailSum P L r k E B := by
  intro B
  rw [pair_flat,pair_flat,tail_flat]
  simp only [← sum_add_distrib,one_mul,mul_one]
  apply sum_congr rfl
  intro n hn
  apply sum_congr rfl
  intro z hz
  apply sum_congr rfl
  intro d hd
  rw [toll_formula hP hr hr' hd (he n hn).1 (he n hn).2 (rect_le hz)]
  rw [add_mul,add_mul,sum_mul]

def fullCost := 2 + smoothCost

lemma fullCost_pos : 0 < fullCost := add_pos (by norm_num) smoothCost_pos

lemma top_pos {P : ℕ} (hP : 1 ≤ P) : 1 ≤ top P :=
  Nat.mul_pos (by decide) (pow_pos hP _)

lemma top_subset {P : ℕ} {E : Finset ℕ} (hP : 1 ≤ P)
    (he : ∀ n ∈ E, slab P n) : E ⊆ Icc 1 (top P) :=
  fun n hn => mem_Icc.mpr ⟨(show 1 ≤ 128 * P^4 from
    Nat.mul_pos (by decide) (pow_pos hP _)).trans (he n hn).1,(he n hn).2⟩

lemma tail_bound {P L x y r k : ℕ} {D : ℝ} (hP : 1 ≤ P) (hr : 1 ≤ r) (hr' : r ≤ 4)
    {E : Finset ℕ} (hE : E ⊆ Icc 1 (top P)) (hD : RectBound P L x y D)
    (hk : k ∈ Icc 1 (period P)) :
    ‖tailSum P L r k E (rect L x y P P)‖ ≤
      fade (period P) k * var2 P (weight (period P) k) * bound (top P) (Qmax P) E D := by
  have hw : unitOn E (wav (period P) k) := fun _ _ => (wav_norm ..).le
  have hp := (fade_pos (period P) k).le
  rw [tailSum,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp,mul_assoc]
  exact mul_le_mul_of_nonneg_left (pairSum_bound (top_pos hP) hP hD hE hw
    (tailFee_local hP hr hr' (mem_Icc.mp hk).2 L) _) hp

lemma error_bound {P L x y r : ℕ} {D : ℝ} (hP : 1 ≤ P) (hr : 1 ≤ r) (hr' : r ≤ 4)
    {E : Finset ℕ} (he : ∀ n ∈ E, slab P n) (hD : RectBound P L x y D) :
    ‖∑ n ∈ E, ∑ z ∈ rect L x y P P, headError P L r n z‖ ≤
      fullCost * bound (top P) (Qmax P) E D := by
  have hQ : 1 ≤ Qmax P := Nat.mul_pos (by decide) (pow_pos hP _)
  have hE := top_subset hP he
  have ha : unitOn E (fun _ => 1) := fun _ _ => norm_one.le
  have hh {b : ℕ → ℂ} (hb : localOn (Qmax P) L b) :=
    dual (top_pos hP) hQ (hD P P le_rfl le_rfl) hE ha hb
  rw [agg_identity hP hr hr' he,fullCost,add_mul,two_mul]
  refine (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans
    (add_le_add (hh (frontFee_local hP L)) (hh (midFee_local P L)))) ?_)
  refine (norm_sum_le ..).trans ((sum_le_sum fun k hk =>
    tail_bound hP hr hr' hE hD hk).trans ?_)
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (spectrum_cost hP) (bound_nonneg ..)
end S24
end

end XErrorPart

section XChartPart

open Finset
open scoped Classical BigOperators
noncomputable section
namespace S24

def Represented (n : ℕ) : Prop :=
  ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ z ≤ w ∧ IsSquare x ∧ IsSquare (x + 24 * y)

def lowerAt (P n L : ℕ) (u : ℝ) : Prop :=
  ∀ D : ℕ, P ^ 2 ≤ D → u ≤ ∑ d ∈ Icc 1 D,
    if d.Coprime L then chi d * (rho d n : ℝ) / (d:ℝ)^2 else 0

def Across (P L n x y r : ℕ) (u : ℝ) : Prop :=
  ∀ z ∈ rect L x y P P, 2 * u ≤ -(headError P L r n z).re

def Charts : Prop :=
  ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime ∧ p ≠ 2) →
    let L := 16 * ∏ p ∈ S, p
    ∀ (P n : ℕ) (u : ℝ), 1 ≤ P → slab P n → ¬ 16 ∣ n → ¬ Represented n → lowerAt P n L u →
      ∃ x y r : ℕ, x < L ∧ y < L ∧ 1 ≤ r ∧ r ≤ 4 ∧ Across P L n x y r u
end S24
end

end XChartPart
