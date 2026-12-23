import Conjectures.TriangleLogSaving.Fb13.FBRam

noncomputable section
namespace FB
open Finset Filter
open scoped Classical
open Real (log)

private def startPt (X : ℕ) := X/4-1
private def meshSize (X : ℕ) := ⌈(log X)^4⌉₊
private def mesh (X : ℕ) : Finset ℕ :=
  (range (meshSize X)).image fun j =>
    min X (max (startPt X) ((X / meshSize X + 1)*j))

private theorem mesh_span {X u : ℕ} (hu : u ∈ mesh X) : PF.span X (startPt X) u := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp hu
  exact ⟨le_rfl, le_min (by unfold startPt; omega) (le_max_left _ _), min_le_left _ _⟩

private theorem mesh_card {X : ℕ} (hL : 1 ≤ log X) :
    ((mesh X).card:ℝ) ≤ 2 * (log X)^4 := by
  have hs : (mesh X).card ≤ meshSize X := card_image_le.trans (le_of_eq (card_range _))
  have hm : (meshSize X:ℝ) < (log X)^4 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hc : ((mesh X).card:ℝ) ≤ meshSize X := Nat.cast_le.mpr hs
  linarith [one_le_pow₀ (n := 4) hL]

private theorem mesh_cover {X t : ℕ} (hL : 1 ≤ log X) (ht : startPt X ≤ t) (ht' : t ≤ X) :
    ∃ u ∈ mesh X, u ≤ t ∧ ((t:ℝ)-u) * (log X)^4 ≤ X := by
  have hm : 0 < meshSize X := Nat.ceil_pos.mpr (by positivity)
  let d := X / meshSize X + 1
  have hd : 0 < d := Nat.succ_pos _
  have hj : t / d < meshSize X :=
    (Nat.div_lt_iff_lt_mul hd).mpr (ht'.trans_lt (Nat.lt_mul_div_succ X hm))
  let u := min X (max (startPt X) (d * (t/d)))
  have hu : u ≤ t := (min_le_right _ _).trans (max_le ht (Nat.mul_div_le t d))
  refine ⟨u, mem_image.mpr ⟨t/d,mem_range.mpr hj,rfl⟩,hu,?_⟩
  have hlow : d*(t/d) ≤ u := le_min ((Nat.mul_div_le t d).trans ht') (le_max_right _ _)
  have hdiff : t-u ≤ X / meshSize X := by
    have heq := Nat.div_add_mod t d
    have hmod : t % d ≤ X / meshSize X := Nat.le_of_lt_succ (Nat.mod_lt t hd)
    omega
  rw [← Nat.cast_sub hu]
  calc
    _ ≤ ((t-u:ℕ):ℝ) * meshSize X := mul_le_mul_of_nonneg_left
      (Nat.le_ceil _) (Nat.cast_nonneg _)
    _ ≤ _ := by exact_mod_cast (Nat.le_div_iff_mul_le hm).mp hdiff

private def meshError (X n : ℕ) (S : ℝ) :=
  ∑ u ∈ mesh X, if u ≤ hi n then
    |psum n (startPt X) u - S*((u:ℝ)-startPt X)| else 0

private theorem mesh_nonneg (X n : ℕ) (S : ℝ) : 0 ≤ meshError X n S :=
  sum_nonneg fun _ _ => by split <;> positivity

private theorem mesh_single {X n u : ℕ} {S : ℝ} (hu : u ∈ mesh X) (hu' : u ≤ hi n) :
    |psum n (startPt X) u - S*((u:ℝ)-startPt X)| ≤ meshError X n S := by
  unfold meshError
  rw [← sum_filter]
  have hmem : u ∈ (mesh X).filter (fun v => v ≤ hi n) := mem_filter.mpr ⟨hu,hu'⟩
  exact single_le_sum (f := fun v => |psum n (startPt X) v - S*((v:ℝ)-startPt X)|)
    (fun _ _ => abs_nonneg _) hmem

private theorem mesh_avg (s : ℕ → ℕ → ℝ) (h : FixedGold s) :
    ∀ᶠ X : ℕ in atTop,
      (∑ n ∈ ev X, meshError X n (s X n)) ≤
        ((mesh X).card:ℝ) * ((X:ℝ)^2 / (log X)^20) := by
  filter_upwards [h] with X hX
  unfold meshError
  rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun u hu => ?_
  rw [← sum_filter]
  exact hX _ _ (mesh_span hu)

private theorem mesh_rate {L X C η : ℝ} (hL : 1 ≤ L) (hc : C ≤ 2*L^4)
    (he : 0 < η) (hl : 4/η ≤ L) :
    C*(X^2/L^20)*L ≤ η/2*X*X := by
  have hp : 0 < L := by linarith
  have h4 : 4 ≤ L^15 * η :=
    (div_le_iff₀ he).mp (hl.trans (le_self_pow₀ hL (by decide)))
  calc
    _ ≤ 2*L^4*(X^2/L^20)*L := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (by positivity)) hp.le
    _ = 2*X^2/L^15 := by field_simp
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity : 0 < L^15)]
      linarith only [mul_le_mul_of_nonneg_right h4 (sq_nonneg X)]

private def meshExc (s : ℕ → ℕ → ℝ) (X : ℕ) :=
  (ev X).filter fun n => (X:ℝ) < meshError X n (s X n) * log X

private theorem mesh_markov (s : ℕ → ℕ → ℝ) (h : FixedGold s) (η : ℝ) (he : 0 < η) :
    ∀ᶠ X : ℕ in atTop, ((meshExc s X).card:ℝ) ≤ η/2*X := by
  have ht : Tendsto (fun X : ℕ => log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [mesh_avg s h, eventually_gt_atTop 0, ht.eventually_ge_atTop 1,
    ht.eventually_ge_atTop (4/η)] with X hX hx hL hl
  have hp : 0 < log X := zero_lt_one.trans_le hL
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hx : 0 < (X:ℝ))
  calc
    _ = ∑ _n ∈ meshExc s X, (X:ℝ) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ n ∈ meshExc s X, meshError X n (s X n) * log X :=
      sum_le_sum fun n hn => (mem_filter.mp hn).2.le
    _ ≤ ∑ n ∈ ev X, meshError X n (s X n) * log X :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
        mul_nonneg (mesh_nonneg _ _ _) hp.le
    _ = (∑ n ∈ ev X, meshError X n (s X n)) * log X := (sum_mul _ _ _).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_right hX hp.le).trans
      (mesh_rate hL (mesh_card hL) he hl)

private theorem mesh_theta {X y : ℕ} (hX : 0 < X) (hL : 1 ≤ log X) (hy : y ≤ 2*X) :
    |theta y| ≤ 2*log X := by
  unfold theta
  split
  next hp =>
    have hp' : 1 ≤ (y:ℝ) := by exact_mod_cast hp.one_lt.le
    have hx : 0 < (X:ℝ) := Nat.cast_pos.mpr hX
    have hlog := Real.log_le_log (zero_lt_one.trans_le hp')
      (show (y:ℝ) ≤ 2*X by exact_mod_cast hy)
    rw [Real.log_mul (by norm_num) hx.ne'] at hlog
    rw [abs_of_nonneg (Real.log_nonneg hp')]
    linarith [Real.log_two_lt_d9]
  next => rw [abs_zero]; positivity

private theorem mesh_short {X n u t : ℕ} (hX : 0 < X) (hL : 1 ≤ log X)
    (hn : n ≤ 2*X) (hut : u ≤ t) (ht : t ≤ X) :
    |psum n u t| ≤ ((t:ℝ)-u) * (2*log X)^2 := by
  unfold psum
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _x ∈ Ioc u t, (2*log X)^2 := by
      refine sum_le_sum fun x hx => ?_
      have hxt := (mem_Ioc.mp hx).2
      rw [abs_mul, sq]
      exact mul_le_mul (mesh_theta hX hL (by omega))
        (mesh_theta hX hL (by omega)) (abs_nonneg _) (by positivity)
    _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.cast_sub hut]

private theorem mesh_scale {X L D S E : ℝ}
    (hx : 0 ≤ X) (hL : 1 ≤ L) (hd : 0 ≤ D) (hD : D*L^4 ≤ X)
    (hS : 1/2 ≤ S) (hE : E*L ≤ X) :
    (E + (D*(2*L)^2 + S*D))*L ≤ 11*S*X := by
  have hs : 0 ≤ S := by linarith
  have h₁ : D*L ≤ X :=
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hL (by decide : (4:ℕ) ≠ 0)) hd).trans hD
  have h₃ : D*L^3 ≤ X :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by decide : 3 ≤ 4)) hd).trans hD
  linarith only [hE,h₃,mul_le_mul_of_nonneg_left h₁ hs,mul_le_mul_of_nonneg_right hS hx]

private theorem mesh_add {n a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (S : ℝ) :
    psum n a c - S*((c:ℝ)-a) =
      psum n a b - S*((b:ℝ)-a) + (psum n b c - S*((c:ℝ)-b)) := by
  have he : psum n a b + psum n b c = psum n a c :=
    sum_Ioc_consecutive (fun x => theta x * theta (n-x)) hab hbc
  rw [← he]
  ring

private theorem mesh_endpoint {X n t : ℕ} {S : ℝ}
    (hX : 0 < X) (hL : 1 ≤ log X) (hn : n ≤ 2*X)
    (hS : 1/2 ≤ S) (hE : meshError X n S * log X ≤ X)
    (ht : startPt X ≤ t) (ht' : t ≤ hi n) :
    |psum n (startPt X) t - S*((t:ℝ)-startPt X)| * log X ≤ 11*S*X := by
  have htX : t ≤ X := by unfold hi at ht'; omega
  obtain ⟨u,hu,hut,hD⟩ := mesh_cover hL ht htX
  have hd : 0 ≤ (t:ℝ)-u := sub_nonneg.mpr (Nat.cast_le.mpr hut)
  have hs : 0 ≤ S := by linarith
  rw [mesh_add (mesh_span hu).2.1 hut S]
  refine le_trans ?_ (mesh_scale (Nat.cast_nonneg _) hL hd hD hS hE)
  refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hL)
  refine (abs_add_le _ _).trans (add_le_add (mesh_single hu (hut.trans ht')) ?_)
  refine (abs_sub _ _).trans (add_le_add (mesh_short hX hL hn hut htX) ?_)
  exact le_of_eq (abs_of_nonneg (mul_nonneg hs hd))

private theorem mesh_all {X n : ℕ} {S ε : ℝ}
    (hX : 0 < X) (hL : 1 ≤ log X) (hn : n ∈ ev X)
    (hS : 1/2 ≤ S) (hE : meshError X n S * log X ≤ X)
    (he : 0 < ε) (hε : 22/ε ≤ log X)
    (a b : ℕ) (ha : lo n ≤ a) (hab : a ≤ b) (hb : b ≤ hi n) :
    |psum n a b - S*((b:ℝ)-a)| ≤ ε*S*n := by
  obtain ⟨hxn,hnx⟩ := mem_Ico.mp (mem_filter.mp hn).1
  have ha' : startPt X ≤ a := by unfold lo at ha; unfold startPt; omega
  have h₁ := mesh_endpoint hX hL hnx.le hS hE ha' (hab.trans hb)
  have h₂ := mesh_endpoint hX hL hnx.le hS hE (ha'.trans hab) hb
  have heq : psum n a b - S*((b:ℝ)-a) =
      (psum n (startPt X) b - S*((b:ℝ)-startPt X)) -
      (psum n (startPt X) a - S*((a:ℝ)-startPt X)) := by
    rw [mesh_add ha' hab S, add_sub_cancel_left]
  have hp : 0 < log X := zero_lt_one.trans_le hL
  have hs : 0 ≤ S := by linarith
  apply le_of_mul_le_mul_right _ hp
  rw [heq]
  refine (mul_le_mul_of_nonneg_right (abs_sub _ _) hp.le).trans ?_
  have hsn : S*X ≤ S*n := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hxn) hs
  have he' := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hε)
    (mul_nonneg hs (Nat.cast_nonneg n : 0 ≤ (n:ℝ)))
  linarith only [h₁,h₂,hsn,he']

theorem uniform_of_fixed (s : ℕ → ℕ → ℝ) (h : FixedGold s) (hf : FloorGold s) :
    PrimeWeighted := by
  intro ε he
  rw [typical_iff]
  intro η hη
  have ht : Tendsto (fun X : ℕ => log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [mesh_markov s h η hη, hf (η/2) (half_pos hη), eventually_gt_atTop 0,
    ht.eventually_ge_atTop 1, ht.eventually_ge_atTop (22/ε)] with X hm hs hX hL hl
  let B := (ev X).filter fun n => s X n < 1/2
  refine lt_of_le_of_lt (b := (((meshExc s X).card + B.card : ℕ):ℝ)) ?_ ?_
  · refine Nat.cast_le.mpr ((card_le_card ?_).trans (card_union_le (meshExc s X) B))
    intro n hn
    obtain ⟨hne,hw⟩ := mem_filter.mp hn
    by_cases hbad : s X n < 1/2
    · exact mem_union_right _ (mem_filter.mpr ⟨hne,hbad⟩)
    refine mem_union_left _ (mem_filter.mpr ⟨hne,?_⟩)
    apply lt_of_not_ge
    intro hE
    exact hw ⟨s X n,le_of_not_gt hbad,mesh_all hX hL hne (le_of_not_gt hbad) hE he hl⟩
  · rw [Nat.cast_add]
    unfold B
    linarith only [hm,hs]

end FB
end
