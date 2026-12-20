import Conjectures.Goldbach.SieveParity2cReflectedChowlaWindow.Ramare

/- A truncated convolution identity. On the rough part, inversion uses only
the ordinary Möbius function. The sign on the smooth part may be either
Möbius or Liouville. The exceptional prime squares are estimated separately. -/
open scoped BigOperators Classical
open Finset
noncomputable section
namespace ReflectedWindow

variable {H n m d v U W : ℕ} {z : ℝ}

def conv (f g : ℕ → ℝ) (n : ℕ) :=
  ∑ d ∈ n.divisors, f d * g (n/d)

lemma conv_comm (f g : ℕ → ℝ) : conv f g = conv g f := by
  ext n
  unfold conv
  rw [sum_divisors_comm n (fun a b => f a * g b)]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma conv_assoc (f g h : ℕ → ℝ) : conv (conv f g) h = conv f (conv g h) :=
  funext (dirichlet_conv_assoc f g h)

lemma conv_sub (f g h : ℕ → ℝ) : conv (f-g) h = conv f h - conv g h := by
  ext n
  simp only [conv, Pi.sub_apply, sub_mul, sum_sub_distrib]

lemma conv_tau {i j : ℕ} {f g : ℕ → ℝ}
    (hf : ∀ n, 0 < n → |f n| ≤ (tauK i n : ℝ))
    (hg : ∀ n, 0 < n → |g n| ≤ (tauK j n : ℝ)) (n : ℕ) :
    |conv f g n| ≤ (tauK (i+j) n : ℝ) := by
  rw [conv, ← tauK_add, Nat.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
  have hn := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2
  have hd0 := Nat.pos_of_mem_divisors hd
  rw [abs_mul,Nat.cast_mul]
  exact mul_le_mul (hf _ hd0)
    (hg _ (Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd)) hd0))
    (abs_nonneg _) (Nat.cast_nonneg _)

abbrev Rough (z : ℝ) (n : ℕ) : Prop := n = 1 ∨ z < (n.minFac : ℝ)

def roughOne (z : ℝ) (n : ℕ) : ℝ := if Rough z n then 1 else 0

def roughMu (z : ℝ) (n : ℕ) : ℝ :=
  if Rough z n then (ArithmeticFunction.moebius n : ℝ) else 0

lemma roughOne_abs (z : ℝ) (n : ℕ) : |roughOne z n| ≤ 1 := by
  unfold roughOne
  split <;> simp

lemma roughMu_abs (z : ℝ) (n : ℕ) : |roughMu z n| ≤ 1 := by
  unfold roughMu
  split
  · exact abs_moebius_real_le_one _
  · simp

lemma rough_inverse (z : ℝ) (n : ℕ) :
    conv (roughMu z) (roughOne z) n = if n = 1 then 1 else 0 := by
  unfold conv
  by_cases hr : Rough z n
  · rw [← sum_moebius_divisors_real]
    refine sum_congr rfl fun d hd => ?_
    have h := Nat.dvd_of_mem_divisors hd
    rw [roughMu,roughOne,ite_eq_left (isRough_of_dvd h hr),
      ite_eq_left (isRough_of_dvd (Nat.div_dvd_of_dvd h) hr),mul_one]
  · rw [ite_eq_right (show n ≠ 1 from fun h => hr (Or.inl h))]
    refine sum_eq_zero fun d hd => ?_
    have hn := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2
    have hd0 := Nat.pos_of_mem_divisors hd
    have hdv := Nat.dvd_of_mem_divisors hd
    have hq := Nat.div_pos (Nat.le_of_dvd hn hdv) hd0
    unfold roughMu roughOne
    split_ifs with ha hb
    · have hh := isRough_mul hd0.ne' hq.ne' ha hb
      rw [Nat.mul_div_cancel' hdv] at hh
      exact (hr hh).elim
    all_goals simp

lemma rough_cancel (z : ℝ) (f : ℕ → ℝ) (hn : 0 < n) :
    conv (roughMu z) (conv (roughOne z) f) n = f n := by
  rw [← conv_assoc,conv,sum_eq_single_of_mem 1 (Nat.one_mem_divisors.mpr hn.ne')]
  · simp [rough_inverse]
  · intro d _ hne
    simp [rough_inverse,hne]

lemma smooth_coprime {n d : ℕ} (hn : n ≠ 0) (hd : Rough z d) :
    (smoothPart z n).Coprime d := by
  apply Nat.coprime_of_dvd
  intro p hp hps hpd
  have hle := smoothPart_prime_le hp hps hn
  rcases hd with h1|hlt
  · exact hp.not_dvd_one (h1 ▸ hpd)
  · exact (not_lt_of_ge hle) (hlt.trans_le (by exact_mod_cast Nat.minFac_le_of_dvd hp.two_le hpd))

lemma roughPart_pos (z : ℝ) (hn : n ≠ 0) : 0 < roughPart z n := by
  apply Nat.pos_of_ne_zero
  intro he
  apply hn
  rw [← smoothPart_mul_roughPart z n,he,mul_zero]

lemma roughPart_dvd (z : ℝ) (n : ℕ) : roughPart z n ∣ n :=
  ⟨smoothPart z n, by rw [mul_comm,smoothPart_mul_roughPart]⟩

lemma rough_divisors (z : ℝ) (hn : n ≠ 0) :
    n.divisors.filter (Rough z) = (roughPart z n).divisors := by
  ext d
  rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd,_⟩,hr⟩
    rw [← smoothPart_mul_roughPart z n] at hd
    exact ⟨(smooth_coprime hn hr).symm.dvd_of_dvd_mul_left hd,(roughPart_pos z hn).ne'⟩
  · rintro ⟨hd,_⟩
    exact ⟨⟨hd.trans (roughPart_dvd z n),hn⟩,isRough_of_dvd hd (isRough_roughPart _ hn)⟩

lemma rough_conv_parity (z : ℝ) (b : Bool) (hn : n ≠ 0)
    (hsq : b = true → Squarefree (roughPart z n)) :
    conv (roughOne z) (parity b) n = if roughPart z n = 1 then parity b n else 0 := by
  let s := smoothPart z n
  let r := roughPart z n
  have hsr : s * r = n := smoothPart_mul_roughPart z n
  have hc : s.Coprime r := smooth_coprime hn (isRough_roughPart _ hn)
  have hterm (d) (hd : d ∈ r.divisors) :
      parity b (n / d) = parity b s * (ArithmeticFunction.moebius (r/d) : ℝ) := by
    have hdv := Nat.dvd_of_mem_divisors hd
    have he : n / d = s * (r/d) := by rw [← hsr,Nat.mul_div_assoc _ hdv]
    rw [he,parity_mul b (hc.coprime_dvd_right (Nat.div_dvd_of_dvd hdv))]
    by_cases hb : b = true
    · rw [parity_sqfree _ (Squarefree.squarefree_of_dvd (Nat.div_dvd_of_dvd hdv) (hsq hb))]
    · cases b
      · rfl
      · exact (hb rfl).elim
  simp only [conv,roughOne,ite_mul,one_mul,zero_mul]
  rw [← sum_filter,rough_divisors z hn,sum_congr rfl hterm,← mul_sum,
    ← sum_divisors_comm r (fun d _ => (ArithmeticFunction.moebius d : ℝ)),sum_moebius_divisors_real]
  change _ = if r = 1 then _ else _
  by_cases hr : r = 1
  · have hs : s = n := by simpa only [hr,mul_one] using hsr
    rw [ite_eq_left hr, ite_eq_left hr,hs,mul_one]
  · simp [hr]

def cut (U : ℕ) (f : ℕ → ℝ) (n : ℕ) := if n ≤ U then f n else 0

def far (U : ℕ) (f : ℕ → ℝ) (n : ℕ) := if U < n then f n else 0

lemma far_eq (U : ℕ) (f : ℕ → ℝ) : far U f = f - cut U f := by
  ext n
  simp only [far,cut,Pi.sub_apply]
  split_ifs <;> first | omega | simp

def smallCoeff (z : ℝ) (U : ℕ) (b : Bool) :=
  conv (cut U (roughMu z)) (cut U (parity b))

def bigCoeff (z : ℝ) (U : ℕ) (b : Bool) :=
  conv (roughOne z) (far U (parity b))

lemma vaughan (z : ℝ) (U : ℕ) (b : Bool) (hn : 0 < n) :
    conv (far U (roughMu z)) (bigCoeff z U b) n =
      parity b n - cut U (parity b) n -
        conv (cut U (roughMu z)) (conv (roughOne z) (parity b)) n +
        conv (smallCoeff z U b) (roughOne z) n := by
  have hh : conv (roughOne z) (far U (parity b)) =
      conv (roughOne z) (parity b) - conv (roughOne z) (cut U (parity b)) := by
    rw [far_eq,conv_comm,conv_sub,conv_comm (parity b),conv_comm (cut _ _)]
  rw [bigCoeff,far_eq U (roughMu z), conv_sub,Pi.sub_apply,rough_cancel z _ hn,
    far_eq, Pi.sub_apply, ← far_eq, hh,conv_comm (cut U (roughMu z)),conv_sub,Pi.sub_apply,
    conv_comm _ (cut U (roughMu z)),conv_comm _ (cut U (roughMu z)),
    conv_comm (roughOne z) (cut U (parity b)),smallCoeff, conv_assoc (cut U _) (cut U _)]
  ring

lemma smallCoeff_zero (z : ℝ) (b : Bool) (hn : U^2 < n) : smallCoeff z U b n = 0 := by
  unfold smallCoeff conv
  refine sum_eq_zero fun d hd => ?_
  have h := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  unfold cut
  split_ifs with ha hb
  · have hle := Nat.mul_le_mul ha hb
    rw [h,← sq] at hle
    omega
  all_goals simp

lemma bigCoeff_zero (z : ℝ) (b : Bool) (hn : n ≤ U) : bigCoeff z U b n = 0 := by
  unfold bigCoeff conv
  refine sum_eq_zero fun d _ => ?_
  rw [far,ite_eq_right (not_lt.mpr ((Nat.div_le_self _ _).trans hn)),mul_zero]

lemma abs_conv_one {f g : ℕ → ℝ} (hf : ∀ n, |f n| ≤ 1) (hg : ∀ n, |g n| ≤ 1) (n : ℕ) :
    |conv f g n| ≤ (n.divisors.card : ℝ) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ n.divisors, (1 : ℝ) := by
      refine sum_le_sum fun d _ => ?_
      rw [abs_mul]
      exact (mul_le_mul (hf _) (hg _) (abs_nonneg _) zero_le_one).trans (by simp)
    _ = _ := by simp

lemma smallCoeff_abs (z : ℝ) (U : ℕ) (b : Bool) (n : ℕ) :
    |smallCoeff z U b n| ≤ (n.divisors.card : ℝ) := by
  refine abs_conv_one ?_ ?_ n
  · intro a
    unfold cut
    split
    · exact roughMu_abs _ _
    · simp
  · intro a
    unfold cut
    split
    · exact parity_abs _ _
    · simp

lemma bigCoeff_abs (z : ℝ) (U : ℕ) (b : Bool) (n : ℕ) :
    |bigCoeff z U b n| ≤ (n.divisors.card : ℝ) := by
  refine abs_conv_one (roughOne_abs z) ?_ n
  intro a
  unfold far
  split
  · exact parity_abs _ _
  · simp

def NoSquare (z : ℝ) (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → z < (p : ℝ) → ¬ p^2 ∣ n

lemma small_term_zero (b : Bool) (hn : 0 < n) (hl : U*W < n)
    (hs : smoothPart z n ≤ W) (hsq : NoSquare z n) :
    conv (cut U (roughMu z)) (conv (roughOne z) (parity b)) n = 0 := by
  refine sum_eq_zero fun d hd => ?_
  have hd0 := Nat.pos_of_mem_divisors hd
  have hdv := Nat.dvd_of_mem_divisors hd
  have hq := Nat.div_pos (Nat.le_of_dvd hn hdv) hd0
  have hqn := Nat.div_dvd_of_dvd hdv
  have hqr : Squarefree (roughPart z (n/d)) := by
    refine Nat.squarefree_iff_prime_squarefree.mpr fun p hp hp2 => ?_
    have hpr := (dvd_mul_right p p).trans hp2
    exact hsq p hp (roughPart_prime_gt hp hpr hq.ne')
      (by rw [sq]; exact hp2.trans ((roughPart_dvd z _).trans hqn))
  rw [rough_conv_parity z b hq.ne' (fun _ => hqr),cut]
  split_ifs with ha hb
  · have hsm : n/d ∣ smoothPart z n := by
      have he := smoothPart_mul_roughPart z (n/d)
      rw [hb,mul_one] at he
      exact (dvd_smoothPart_iff hn.ne').mpr ⟨hqn,fun p hp hpd =>
        smoothPart_prime_le hp (by rwa [he]) hq.ne'⟩
    have hle := Nat.mul_le_mul ha ((Nat.le_of_dvd (smoothPart_pos hn.ne') hsm).trans hs)
    rw [Nat.mul_div_cancel' hdv] at hle
    omega
  all_goals simp

end ReflectedWindow

/- Conversion between tuples, additive correlations, and two-variable sums. -/
namespace ReflectedWindow

variable {H k X : ℕ}

abbrev blocks (ρ : ℝ) (H : ℕ) : ℕ :=
  ⌊(1 / 2 - ρ / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊

abbrev patterns (ρ : ℝ) (H K : ℕ) :=
  (range (blocks ρ H)).powersetCard (3 * K)

lemma sum_weighted (B : Fin k → Finset ℕ) (s : Finset ℕ) (w : ℕ → ℝ) :
    ∑ u ∈ s, coeff B u * w u =
      ∑ m ∈ (choices B).filter (fun m => valT m ∈ s), signT m * w (valT m) := by
  rw [← sum_fiberwise_eq_sum_filter (choices B) s valT]
  refine sum_congr rfl fun u _ => ?_
  rw [coeff,sum_mul]
  exact sum_congr rfl fun m hm => by rw [(mem_fibre.mp hm).2]

lemma sum_windows_eq (H : ℕ) (M : Fin k → ℝ) (b : Bool) :
    let prod := fun m : Fin k → Fin H => ∏ i, (m i : ℕ)
    let tuples := (Finset.univ : Finset (Fin k → Fin H)).filter (fun m =>
      (∀ i, 0 < (m i : ℕ) ∧ M i < (m i : ℝ) ∧ (m i : ℝ) ≤ M i * 2) ∧ prod m < H)
    (∑ m ∈ tuples, (∏ i, (ArithmeticFunction.moebius (m i) : ℝ)) * parity b (H - prod m)) =
      ∑ u ∈ Ioo 0 H, coeff (windows H M 2) u * parity b (H - u) := by
  intro prod tuples
  rw [sum_weighted _ _ (fun u => parity b (H-u))]
  refine sum_bij (fun m _ i => (m i : ℕ)) ?_ ?_ ?_ (fun m _ => rfl)
  · intro m hm
    obtain ⟨_, hwin, hlt⟩ := mem_filter.mp hm
    have hw : (fun i => (m i : ℕ)) ∈ choices (windows H M 2) :=
      mem_choices.mpr fun i => mem_window.mpr ⟨⟨(hwin i).1, (m i).isLt.le⟩, (hwin i).2⟩
    exact mem_filter.mpr ⟨hw, mem_Ioo.mpr ⟨valT_pos (windows_pos H M 2) hw,hlt⟩⟩
  · intro m _ r _ he
    exact funext fun i => Fin.ext (congrFun he i)
  · intro m hm
    obtain ⟨hw,hv⟩ := mem_filter.mp hm
    obtain ⟨hp,hlt⟩ := mem_Ioo.mp hv
    have hh : ∀ i, m i < H := fun i => lt_of_le_of_lt (Nat.le_of_dvd hp (dvd_valT m i)) hlt
    refine ⟨fun i => ⟨m i, hh i⟩, mem_filter.mpr ⟨mem_univ _, ?_, hlt⟩, rfl⟩
    intro i
    have hi := mem_window.mp (mem_choices.mp hw i)
    exact ⟨hi.1.1, hi.2⟩

lemma sum_reflect (H : ℕ) (f : ℕ → ℝ) :
    ∑ u ∈ Ioo 0 H, f u = ∑ n ∈ Ioo 0 H, f (H - n) := by
  symm
  refine sum_bij' (fun n _ => H-n) (fun n _ => H-n) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  all_goals intro n hn; rw [mem_Ioo] at hn; try rw [mem_Ioo]
  all_goals omega

lemma sum_patterns (ρ : ℝ) (K H X : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ (Ioo 0 X).filter (fun n => typBlock ρ K H (H-n)), f n =
      ∑ J ∈ patterns ρ H K, ∑ n ∈ (Ioo 0 X).filter (fun n => patBlock ρ H J (H-n)), f n := by
  simp only [sum_filter]
  rw [sum_comm (s := patterns ρ H K)]
  refine sum_congr rfl fun n _ => ?_
  by_cases ht : typBlock ρ K H (H-n)
  · obtain ⟨J,⟨hJ,hp⟩,hu⟩ := (typBlock_iff_exists_unique_patBlock _ _ _ _).mp ht
    rw [ite_eq_left ht, sum_eq_single_of_mem J hJ,ite_eq_left hp]
    exact fun I hi hn => ite_eq_right fun h => hn (hu I ⟨hi,h⟩)
  · rw [ite_eq_right ht]
    symm
    refine sum_eq_zero fun J hj => ite_eq_right fun hp => ht ?_
    unfold typBlock
    rw [← (mem_powersetCard.mp hj).2]
    exact card_le_card fun j h => mem_filter.mpr ⟨(mem_powersetCard.mp hj).1 h,
      hitBlock_of_patBlock hp h⟩

lemma sum_conv_filter (hX : X ≤ H) (f g w : ℕ → ℝ) (P : ℕ → Prop) :
    ∑ n ∈ (Ioo 0 X).filter P, conv f g n * w n =
      ∑ m ∈ Ioo 0 H, ∑ r ∈ (Ioo 0 H).filter (fun r => m*r < X ∧ P (m*r)),
        f m * g r * w (m*r) := by
  simp only [conv,sum_mul]
  rw [sum_sigma',sum_sigma']
  refine sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨n,d⟩ h
    obtain ⟨hn,hd⟩ := mem_sigma.mp h
    obtain ⟨hx,hp⟩ := mem_filter.mp hn
    obtain ⟨h0,hlt⟩ := mem_Ioo.mp hx
    have hdp := Nat.pos_of_mem_divisors hd
    have hdv := Nat.dvd_of_mem_divisors hd
    have hdn := Nat.le_of_dvd h0 hdv
    have hnh := hlt.trans_le hX
    exact mem_sigma.mpr ⟨mem_Ioo.mpr ⟨hdp,hdn.trans_lt hnh⟩,mem_filter.mpr
      ⟨mem_Ioo.mpr ⟨Nat.div_pos hdn hdp,(Nat.div_le_self n d).trans_lt hnh⟩,
        by simpa only [Nat.mul_div_cancel' hdv] using And.intro hlt hp⟩⟩
  · rintro ⟨n,d⟩ h ⟨n',d'⟩ h' he
    have heq : d = d' := congrArg Sigma.fst he
    have ht : n/d = n'/d' := congrArg (fun p : Σ _ : ℕ, ℕ => p.2) he
    subst d'
    have ha := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_sigma.mp h).2)
    have hb := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_sigma.mp h').2)
    rw [ht,hb] at ha
    change n' = n at ha
    subst n
    rfl
  · rintro ⟨m,r⟩ h
    obtain ⟨hm,hr⟩ := mem_sigma.mp h
    obtain ⟨hr,hlt,hp⟩ := mem_filter.mp hr
    have hm0 := (mem_Ioo.mp hm).1
    have hp0 := Nat.mul_pos hm0 (mem_Ioo.mp hr).1
    exact ⟨⟨m*r,m⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Ioo.mpr ⟨hp0,hlt⟩,hp⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,hp0.ne'⟩⟩,by simp [Nat.mul_div_cancel_left _ hm0]⟩
  · rintro ⟨n,d⟩ h
    have hd := Nat.dvd_of_mem_divisors (mem_sigma.mp h).2
    simp only [Nat.mul_div_cancel' hd]


end ReflectedWindow
