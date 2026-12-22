import Mathlib

noncomputable section
open Finset Real
namespace ReflectedTail

def tau (n : ℕ) := (n.divisors.card : ℝ)
def M (N : ℕ) := 1 + Real.log N
lemma oneM {N : ℕ} (h : 1 ≤ N) : 1 ≤ M N :=
  le_add_of_nonneg_right (Real.log_nonneg (Nat.one_le_cast.mpr h))
lemma tp {i : ℕ} (hi : 1 ≤ i) : 1 ≤ tau i := by
  apply Nat.one_le_cast.mpr
  exact card_pos.mpr ⟨i,Nat.mem_divisors.mpr ⟨dvd_rfl,by omega⟩⟩
lemma tphi {i : ℕ} (hi : 1 ≤ i) : (i:ℝ) ≤ tau i * i.totient := by
  have h : i ≤ i.divisors.card * i.totient := calc
    i = ∑ d ∈ i.divisors, d.totient := (Nat.sum_totient i).symm
    _ ≤ ∑ _d ∈ i.divisors, i.totient := sum_le_sum fun d hd =>
      Nat.le_of_dvd (Nat.totient_pos.mpr hi) (Nat.totient_dvd_of_dvd (Nat.mem_divisors.mp hd).1)
    _ = _ := by simp
  unfold tau
  exact_mod_cast h
lemma wcs {ι : Type*} (S : Finset ι) (w f : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) :
    (∑ i ∈ S, w i * f i)^2 ≤ (∑ i ∈ S, w i) * ∑ i ∈ S, w i * f i ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq S (fun i => √(w i)) (fun i => √(w i) * f i)
  simp only [← mul_assoc, ← sq, mul_pow] at h
  convert h using 3 <;> rename_i i hi <;> rw [Real.sq_sqrt (hw i hi)]
lemma cubeAux {ι : Type*} (S : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ S, 0 ≤ f i) :
    (∑ i ∈ S, f i ^ 2)^3 ≤ (S.card:ℝ)*(∑ i ∈ S, f i ^ 3)^2 := by
  have h := wcs S f f hf
  simp only [← sq, ← pow_succ'] at h
  have b := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) f
  simp at b
  by_cases h0 : (∑ i ∈ S, f i ^ 2) = 0
  · rw [h0,zero_pow (by decide : 3 ≠ 0)]; positivity
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (by positivity) (Ne.symm h0))
  calc
    _ = ((∑ i ∈ S, f i ^ 2)^2)^2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) h 2
    _ = _ := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right b (sq_nonneg _)
    _ = _ := by ring

lemma mult_bound {N d : ℕ} (hd : 1 ≤ d) (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (Z : ℝ) (h : (∑ j ∈ Icc 1 (N / d), w (d*j)) ≤ Z) :
    (∑ n ∈ (Icc 1 N).filter (d ∣ ·), w n) ≤ Z := by
  refine le_trans (sum_le_sum_of_injOn (fun n => n / d) ?_ ?_ ?_ (fun a _ _ => hw (d*a))) h
  · intro a ha b hb he
    exact (Nat.mul_div_cancel' (mem_filter.mp ha).2).symm.trans
      ((congrArg (d*·) he).trans (Nat.mul_div_cancel' (mem_filter.mp hb).2))
  · intro j hj
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
    obtain ⟨ha,had⟩ := mem_filter.mp ha
    obtain ⟨ha,hb⟩ := mem_Icc.mp ha
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd ha had) hd, Nat.div_le_div_right hb⟩
  · intro a ha
    rw [Nat.mul_div_cancel' (mem_filter.mp ha).2]
lemma cover {N : ℕ} (S T : Finset ℕ) (p : ℕ → ℕ) (W : ℝ)
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (hST : ∀ n ∈ S, n ∈ Icc 1 N ∧ ∃ d ∈ T, p d ∣ n)
    (hp : ∀ d ∈ T, 1 ≤ p d)
    (hc : ∀ d ∈ T, (∑ j ∈ Icc 1 (N / p d), w (p d*j)) ≤ W * (p d : ℝ)⁻¹) :
    (∑ n ∈ S, w n) ≤ W * ∑ d ∈ T, (p d : ℝ)⁻¹ := by
  rw [mul_sum]
  calc
    _ ≤ ∑ n ∈ S, ∑ d ∈ T, if p d ∣ n then w n else 0 := by
      apply sum_le_sum
      intro n hn
      obtain ⟨d,hd,h⟩ := (hST n hn).2
      simpa [h] using single_le_sum
        (f:=fun d => if p d ∣ n then w n else 0)
        (fun a _ => by split <;> simp [hw]) hd
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro d hd
      rw [← sum_filter]
      exact le_trans (sum_le_sum_of_subset_of_nonneg
        (filter_subset_filter _ (fun n hn => (hST n hn).1)) (fun n _ _ => hw n))
        (mult_bound (hp d hd) w hw _ (hc d hd))
lemma tail_sq (N B : ℕ) (hb : 1 ≤ B) :
    (∑ h ∈ Ioc B N, ((h^2 : ℕ):ℝ)⁻¹) ≤ 1/(B:ℝ) := by
  by_cases h : B ≤ N
  · calc
      _ ≤ ∑ j ∈ Ioc B N, (1 / ((j:ℝ)-1) - 1 / (j:ℝ)) := by
        apply sum_le_sum
        intro i hi
        have hi1 : (1:ℝ) < i := by exact_mod_cast (lt_of_le_of_lt hb (mem_Ioc.mp hi).1)
        push_cast
        have hh : (0:ℝ) < i-1 := by linarith
        field_simp
        linarith
      _ = 1 / (B:ℝ) - 1 / (N:ℝ) := by
        rw [show Ioc B N = Ico (B+1) (N+1) by ext; simp, ← sum_Ico_add]
        have ht := sum_Ico_sub (fun t : ℕ => 1 / (t:ℝ)) h
        simp [add_comm (1:ℝ)] at ht ⊢
        linarith
      _ ≤ _ := sub_le_self _ (by positivity)
  · rw [Ioc_eq_empty_of_le (by omega),sum_empty]; positivity

def Moment (N : ℕ) : Prop :=
  ∀ r : ℕ, (∑ n ∈ Icc 1 N, tau n ^ r / (n:ℝ)) ≤ M N ^ (2^r:ℕ)
def Light (N : ℕ) (S : Finset ℕ) (z : ℝ) : Prop :=
  (S.card:ℝ) ≤ N * z ∧ (∑ n ∈ S, (n:ℝ)⁻¹) ≤ M N * z
lemma light {N : ℕ} (hN : 1 ≤ N) (hm : Moment N) (S T : Finset ℕ) (p : ℕ → ℕ)
    (hST : ∀ n ∈ S, n ∈ Icc 1 N ∧ ∃ d ∈ T, p d ∣ n)
    (hp : ∀ d ∈ T, 1 ≤ p d) {z : ℝ}
    (hz : (∑ d ∈ T, (p d : ℝ)⁻¹) ≤ z) : Light N S z := by
  have hM := oneM hN
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg N))
    have h := cover S T p (N:ℝ) (fun _ => 1) (by simp) hST hp (fun d _ => by
      simpa [Nat.card_Icc,div_eq_mul_inv] using (Nat.cast_div_le (m:=N) (n:=p d) (α:=ℝ)))
    simpa using h
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (by linarith : 0 ≤ M N))
    apply cover S T p (M N) (fun i => (i:ℝ)⁻¹) (by intros; positivity) hST hp
    intro d hd
    have h0 : (∑ i ∈ Icc 1 N, (i:ℝ)⁻¹) ≤ M N := by simpa using hm 0
    have h1 : (∑ j ∈ Icc 1 (N / p d), (j:ℝ)⁻¹) ≤ M N :=
      le_trans (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (Nat.div_le_self ..))
        (by intros; positivity)) h0
    simpa only [sum_mul,Nat.cast_mul,mul_inv_rev] using
      mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (p d:ℝ)⁻¹)
lemma lightBoth {N : ℕ} {S T : Finset ℕ} {x y : ℝ} (hs : Light N S x) (ht : Light N T y) :
    (∑ n ∈ S ∪ T, (n:ℝ)⁻¹) ≤ M N * (x+y) := by
  rw [mul_add]
  refine le_trans ?_ (add_le_add hs.2 ht.2)
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (by positivity)
lemma badSet {N : ℕ} {S T : Finset ℕ} {x y : ℝ} (hs : Light N S x) (ht : Light N T y) :
    (((Ico 1 N).filter (fun n : ℕ => n ∈ S ∨ N-n ∈ T)).card:ℝ) ≤ N * (x+y) := by
  let V := (Ico 1 N).filter (fun n => N-n ∈ T)
  have h : (Ico 1 N).filter (fun n => n ∈ S ∨ N-n ∈ T) ⊆ S ∪ V := by
    intro i hi
    simp only [V,mem_filter,mem_union] at *
    tauto
  have hV : V.card ≤ T.card := by
    apply card_le_card_of_injOn (fun n => N-n) (fun n hn => (mem_filter.mp hn).2)
    intro i hi j hj he
    have := (mem_Ico.mp (mem_filter.mp hi).1).2
    have := (mem_Ico.mp (mem_filter.mp hj).1).2
    dsimp at he; omega
  rw [mul_add]
  refine le_trans ?_ (add_le_add hs.1 ht.1)
  exact_mod_cast (card_le_card h).trans ((card_union_le S V).trans (Nat.add_le_add_left hV _))

def mass (n : ℕ) := tau n ^ 3
def H (N u q : ℕ) := (((Ico 1 N).filter (fun n : ℕ => u ∣ n ∧ q ∣ N-n)).card : ℝ)
lemma tk (N n : ℕ) (hn : 0 < n) :
    (∑ u ∈ Icc 1 N, if u ∣ n then tau u ^ 2 else 0) ≤ mass n := by
  rw [← sum_filter]
  have h : (Icc 1 N).filter (· ∣ n) ⊆ n.divisors :=
    fun u hu => Nat.mem_divisors.mpr ⟨(mem_filter.mp hu).2,hn.ne'⟩
  calc
    _ ≤ ∑ _u ∈ n.divisors, tau n ^ 2 := by
      apply le_trans (sum_le_sum_of_subset_of_nonneg h (fun i _ _ => sq_nonneg _))
      apply sum_le_sum
      intro i hi
      apply pow_le_pow_left₀ (by unfold tau; positivity)
      exact Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd hn.ne' (Nat.mem_divisors.mp hi).1))
    _ = mass n := by simp [mass,tau,pow_succ']
def EX (N : ℕ) (S T : Finset ℕ) :=
  ∑ u ∈ Icc 1 N, ∑ q ∈ Icc 1 N,
    if u ∈ S ∨ q ∈ T then tau u ^ 2 * tau q ^ 2 * H N u q else 0
lemma hitDom (N : ℕ) (S T : Finset ℕ)
    (hs : ∀ u ∈ S, ∀ n : ℕ, 1 ≤ n → n ≤ N → u ∣ n → n ∈ S)
    (ht : ∀ u ∈ T, ∀ n : ℕ, 1 ≤ n → n ≤ N → u ∣ n → n ∈ T) :
    EX N S T ≤ ∑ n ∈ (Ico 1 N).filter (fun n => n ∈ S ∨ N-n ∈ T), mass n * mass (N-n) := by
  let I := Icc 1 N
  let V := (Ico 1 N).filter (fun n => n ∈ S ∨ N-n ∈ T)
  let f := fun u n : ℕ => if u ∣ n then tau u ^ 2 else 0
  have hf : ∀ i j, 0 ≤ f i j := by intro i j; unfold f; split <;> positivity
  calc
    _ ≤ ∑ u ∈ I, ∑ q ∈ I, ∑ n ∈ V, f u n * f q (N-n) := by
      refine sum_le_sum fun u hu => sum_le_sum fun q hq => ?_
      split
      next h =>
        let R := (Ico 1 N).filter (fun n => u ∣ n ∧ q ∣ N-n)
        have hr : R ⊆ V := by
          intro i hi
          obtain ⟨hi,hu',hq'⟩ := mem_filter.mp hi
          obtain ⟨hl,hg⟩ := mem_Ico.mp hi
          exact mem_filter.mpr ⟨hi,h.imp (fun h => hs u h i hl hg.le hu') (fun h =>
            ht q h (N-i) (by omega) (by omega) hq')⟩
        calc
          _ = ∑ _n ∈ R, tau u ^ 2 * tau q ^ 2 := by simp [H,R,mul_comm]
          _ = ∑ n ∈ R, f u n * f q (N-n) := by
            refine sum_congr rfl fun i hi => ?_
            simp [f,(mem_filter.mp hi).2.1,(mem_filter.mp hi).2.2]
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg hr (fun i _ _ => mul_nonneg (hf ..) (hf ..))
      · exact sum_nonneg fun i _ => mul_nonneg (hf ..) (hf ..)
    _ ≤ _ := by
      simp_rw [show ∀ u, (∑ q ∈ I, ∑ n ∈ V, f u n * f q (N-n)) =
          ∑ n ∈ V, ∑ q ∈ I, f u n * f q (N-n) from fun _ => sum_comm]
      rw [sum_comm]
      refine sum_le_sum fun n hn => ?_
      have hi := mem_Ico.mp (mem_filter.mp hn).1
      simp_rw [← mul_sum, ← sum_mul]
      exact mul_le_mul (tk N n hi.1) (tk N (N-n) (by omega)) (sum_nonneg fun q _ => hf ..)
        (by unfold mass tau; positivity)

lemma hitCube {N : ℕ} (hN : 1 ≤ N) (hm : Moment N) (V : Finset ℕ) (hv : V ⊆ Ico 1 N)
    {z : ℝ} (hz : (V.card:ℝ) ≤ N * z) :
    (∑ n ∈ V, mass n * mass (N-n)) ^ 3 ≤ (N:ℝ)^3 * M N ^ 1024 * z := by
  have hM := oneM hN
  have hmass : (∑ i ∈ Icc 1 N, mass i ^ 3) ≤ (N:ℝ) * M N ^ 512 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hm 9) (Nat.cast_nonneg N))
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have a : (0:ℝ) < i := Nat.cast_pos.mpr (mem_Icc.mp hi).1
    have b : (i:ℝ) ≤ N := Nat.cast_le.mpr (mem_Icc.mp hi).2
    rw [mass,← pow_mul,← mul_div_assoc,le_div_iff₀ a,mul_comm]
    exact mul_le_mul_of_nonneg_right b (by unfold tau; positivity)
  have haux (f : ℕ → ℕ) (hi : Set.InjOn f ↑V) (hf : ∀ i ∈ V, f i ∈ Icc 1 N) :
      (∑ n ∈ V, mass (f n) ^ 2) ^ 3 ≤ (N:ℝ)^3 * M N ^ 1024 * z := by
    have hs : (∑ n ∈ V, mass (f n)^3) ≤ (N:ℝ) * M N ^ 512 := by
      refine le_trans (sum_le_sum_of_injOn f hi (image_subset_iff.mpr hf)
        (fun i _ => le_rfl) ?_) hmass
      intros; unfold mass tau; positivity
    calc
      _ ≤ _ := cubeAux V (fun i => mass (f i)) (by intros; unfold mass tau; positivity)
      _ ≤ (N:ℝ) * z * ((N:ℝ) * M N ^ 512)^2 :=
        mul_le_mul hz (pow_le_pow_left₀ (by unfold mass tau; positivity) hs 2) (sq_nonneg _)
          (le_trans (by positivity) hz)
      _ = _ := by ring
  have hi (n : ℕ) (h : n ∈ V) := mem_Ico.mp (hv h)
  have h1 := haux (fun n => n) (fun i _ j _ h => h) (fun i h =>
    mem_Icc.mpr ⟨(hi i h).1,(hi i h).2.le⟩)
  have h2 := haux (fun n => N-n) (fun i hi' j hj' h => by
    have := hi i hi'
    have := hi j hj'
    dsimp at h; omega) (fun i h => mem_Icc.mpr (by have := hi i h; omega))
  have he : 2 * (∑ n ∈ V, mass n * mass (N-n)) ≤
      (∑ n ∈ V, mass n ^ 2) + ∑ n ∈ V, mass (N-n)^2 := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_le_sum fun i _ => by nlinarith only [sq_nonneg (mass i - mass (N-i))]
  rcases le_total (∑ n ∈ V, mass n ^ 2) (∑ n ∈ V, mass (N-n)^2) with h|h
  · exact le_trans (pow_le_pow_left₀ (by unfold mass tau; positivity) (by linarith only [he,h]) 3) h2
  · exact le_trans (pow_le_pow_left₀ (by unfold mass tau; positivity) (by linarith only [he,h]) 3) h1

def Lw (i : ℕ) := tau i ^ 3 / (i:ℝ)
lemma lp (i : ℕ) : 0 ≤ Lw i := by unfold Lw tau; positivity
lemma cubeW {N : ℕ} (hN : 1 ≤ N) (hm : Moment N)
    (V : Finset ℕ) (hv : V ⊆ Icc 1 N) {z : ℝ} (hz : (∑ i ∈ V, (i:ℝ)⁻¹) ≤ M N * z) :
    (∑ i ∈ V, Lw i)^3 ≤ M N ^ 73 * z := by
  have hM := oneM hN
  have hM0 : 0 < M N := by linarith
  have h (r : ℕ) : (∑ i ∈ V, tau i ^ r / (i:ℝ)) ≤ M N ^ (2^r:ℕ) :=
    le_trans (sum_le_sum_of_subset_of_nonneg hv (by intros; unfold tau; positivity)) (hm r)
  have hs : (∑ i ∈ V, Lw i)^2 ≤ (M N * z)*M N ^ 64 := by
    have hc := wcs V (fun i : ℕ => (i:ℝ)⁻¹) (fun i => tau i ^ 3) (by intros; positivity)
    simp only [inv_mul_eq_div,← pow_mul] at hc
    exact le_trans hc (mul_le_mul hz (h 6) (by unfold tau; positivity) (le_trans (by positivity) hz))
  rw [show 3=2+1 by rfl,pow_succ]
  refine le_trans (mul_le_mul hs (h 3) (sum_nonneg fun i _ => lp i) ((sq_nonneg _).trans hs)) ?_
  change M N * z * M N ^ 64 * M N ^ 8 ≤ _
  exact le_of_eq (by ring)
def EY (N : ℕ) (S T : Finset ℕ) :=
  ∑ u ∈ Icc 1 N, ∑ q ∈ Icc 1 N,
    if u ∈ S ∨ q ∈ T then tau u ^ 2 * tau q ^ 2 * ((N:ℝ) / (u * (q.totient:ℝ))) else 0
lemma basicY {u q : ℕ} (hu : 1 ≤ u) (hq : 1 ≤ q) (N : ℕ) :
    tau u ^ 2 * tau q ^ 2 * ((N:ℝ) / (u * (q.totient:ℝ))) ≤ N * (Lw u * Lw q) := by
  have hu0 : (0:ℝ) < u := Nat.cast_pos.mpr hu
  have hq0 : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have ht : (0:ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  unfold Lw
  field_simp
  have hp := tp hu
  have hq' : 0 ≤ tau q := by unfold tau; positivity
  have ha := mul_le_mul_of_nonneg_left ((tphi hq).trans
    (le_mul_of_one_le_left (by positivity) hp)) (by positivity : 0 ≤ tau u ^ 2 * tau q ^ 2 * (N:ℝ))
  nlinarith only [ha]

lemma eybound {N : ℕ} {S T : Finset ℕ}
    (hST : S ∪ T ⊆ Icc 1 N) :
    EY N S T ≤ 2 * N * (∑ u ∈ S ∪ T, Lw u) * ∑ q ∈ Icc 1 N, Lw q := by
  let I := Icc 1 N
  let f := fun u => if u ∈ S ∪ T then Lw u else 0
  have hf (i : ℕ) : 0 ≤ f i := by unfold f; split; exact lp _; exact le_rfl
  have hs : ∑ u ∈ I, f u = ∑ u ∈ S ∪ T, Lw u := by
    unfold f
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hST]
  calc
    _ ≤ ∑ u ∈ I, ∑ q ∈ I, (N:ℝ) * (f u * Lw q + Lw u * f q) := by
      refine sum_le_sum fun u hu => sum_le_sum fun q hq => ?_
      split
      next h =>
        apply le_trans (basicY (mem_Icc.mp hu).1 (mem_Icc.mp hq).1 N)
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
        rcases h with h|h
        · exact le_add_of_le_of_nonneg (by simp [f,h]) (mul_nonneg (lp _) (hf _))
        · exact le_add_of_nonneg_of_le (mul_nonneg (hf _) (lp _)) (by simp [f,h])
      · exact mul_nonneg (Nat.cast_nonneg N) (add_nonneg
          (mul_nonneg (hf _) (lp _)) (mul_nonneg (lp _) (hf _)))
    _ = _ := by
      simp_rw [← mul_sum,sum_add_distrib,← mul_sum,← sum_mul]
      rw [hs]
      unfold I
      ring
lemma eycube {N : ℕ} (hN : 1 ≤ N) (hm : Moment N) {S T : Finset ℕ} (hST : S ∪ T ⊆ Icc 1 N)
    {z : ℝ} (hz : 0 ≤ z) (hw : (∑ i ∈ S ∪ T, (i:ℝ)⁻¹) ≤ M N * z) :
    EY N S T ^ 3 ≤ 8 * (N:ℝ)^3 * M N ^ 1024 * z := by
  have hM := oneM hN
  have hM0 : 0 < M N := by linarith only [hM]
  have hy : 0 ≤ EY N S T := by
    unfold EY
    apply sum_nonneg; intro u hu; apply sum_nonneg; intro q hq; split <;> positivity
  have hb : (∑ i ∈ Icc 1 N, Lw i)^3 ≤ (M N ^ 8)^3 :=
    pow_le_pow_left₀ (sum_nonneg fun i _ => lp _) (hm 3) 3
  calc
    _ ≤ _ := pow_le_pow_left₀ hy (eybound hST) 3
    _ ≤ (2 * (N:ℝ)) ^ 3 * (M N ^ 73 * z) * (M N ^ 8)^3 := by
      rw [mul_pow,mul_pow]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (cubeW hN hm _ hST hw) (by positivity))
        hb (pow_nonneg (sum_nonneg fun i _ => lp _) _) (by positivity)
    _ = 8 * (N:ℝ)^3 * M N ^ 97 * z := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hM (by decide : 97 ≤ 1024)) (by positivity)) hz

lemma joinCubes (a b z : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : a ^ 3 ≤ z) (hy : b ^ 3 ≤ 8 * z) :
    (a+b)^3 ≤ 36*z := by
  nlinarith only [hx,hy,mul_nonneg (add_nonneg ha hb) (sq_nonneg (a-b))]
lemma endBound (N A B : ℕ) (hN : 1 ≤ N) (hB : 1 ≤ B) (hm : Moment N) :
    let I := Icc 1 N
    let R := ∑ a ∈ N.divisors.filter (fun a : ℕ => A < a), (a : ℝ)⁻¹
    let J := I.filter (fun q : ℕ => ∃ h ∈ I, B < h ∧ h^2 ∣ q)
    let E := ∑ u ∈ I, ∑ q ∈ I,
      if A < Nat.gcd N u ∨ q ∈ J then
        tau u ^ 2 * tau q ^ 2 * (H N u q + (N : ℝ) / ((u : ℝ) * q.totient))
      else 0
    E ^ 3 ≤ 36 * (N : ℝ) ^ 3 * M N ^ 1024 * (R + 1 / (B : ℝ)) := by
  intro I R J E
  let S := I.filter (fun n => A < N.gcd n)
  have hs : Light N S R := by
    apply light hN hm S (N.divisors.filter (fun a => A < a)) (fun i => i) _ _ le_rfl
    · intro n hn
      refine ⟨(mem_filter.mp hn).1,N.gcd n,mem_filter.mpr ⟨?_,(mem_filter.mp hn).2⟩,Nat.gcd_dvd_right ..⟩
      exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,by omega⟩
    · exact fun d hd => Nat.pos_of_mem_divisors (mem_filter.mp hd).1
  have ht : Light N J (1/(B:ℝ)) := by
    apply light hN hm J (Ioc B N) (fun i => i^2) _ _ (tail_sq N B hB)
    · intro n hn
      obtain ⟨hn,h,hi,hh,hd⟩ := mem_filter.mp hn
      exact ⟨hn,h,mem_Ioc.mpr ⟨hh,(mem_Icc.mp hi).2⟩,hd⟩
    · intro d hd
      have hd' := (mem_Ioc.mp hd).1
      exact Nat.one_le_pow _ _ (by omega)
  have hd : EX N S J ≤ ∑ n ∈ (Ico 1 N).filter (fun n => n ∈ S ∨ N-n ∈ J), mass n * mass (N-n) := by
    apply hitDom
    · intro u hu n hn hlt hd
      have hg : N.gcd u ∣ N.gcd n :=
        Nat.dvd_gcd (Nat.gcd_dvd_left ..) (dvd_trans (Nat.gcd_dvd_right ..) hd)
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hn,hlt⟩,lt_of_lt_of_le (mem_filter.mp hu).2
        (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hN) hg)⟩
    · intro u hu n hn hlt hd
      obtain ⟨_,h,hi,hh,h'⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hn,hlt⟩,h,hi,hh,dvd_trans h' hd⟩
  have hx : 0 ≤ EX N S J := by
    unfold EX
    apply sum_nonneg; intro u hu; apply sum_nonneg; intro q hq
    unfold H; split <;> positivity
  have hy : 0 ≤ EY N S J := by
    unfold EY
    apply sum_nonneg; intro u hu; apply sum_nonneg; intro q hq; split <;> positivity
  have hu : S ∪ J ⊆ Icc 1 N := union_subset (filter_subset _ _) (filter_subset _ _)
  have he : E = EX N S J + EY N S J := by
    unfold E EX EY
    rw [← sum_add_distrib]
    refine sum_congr rfl fun u hu => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun q hq => ?_
    have hmem : u ∈ I := hu
    simp [S,hmem,mul_add,ite_add_ite]
  have hz : 0 ≤ R + 1/(B:ℝ) := by unfold R; positivity
  rw [he,show 36 * (N:ℝ)^3 * M N ^ 1024 * (R+1/(B:ℝ)) =
    36 * ((N:ℝ)^3 * M N ^ 1024 * (R+1/(B:ℝ))) by ring]
  exact joinCubes _ _ _ hx hy ((pow_le_pow_left₀ hx hd 3).trans
    (hitCube hN hm _ (filter_subset ..) (badSet hs ht)))
    (by simpa only [mul_assoc] using eycube hN hm hu hz (lightBoth hs ht))

lemma tmul (a b : ℕ) : tau (a*b) ≤ tau a * tau b := by
  have h : (a*b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2) := by
    intro k hk
    obtain ⟨hk,hne⟩ := Nat.mem_divisors.mp hk
    obtain ⟨i,j,hi,hj,rfl⟩ := Nat.dvd_mul.mp hk
    exact mem_image.mpr ⟨(i,j),mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hi,left_ne_zero_of_mul hne⟩,
       Nat.mem_divisors.mpr ⟨hj,right_ne_zero_of_mul hne⟩⟩,rfl⟩
  have ht := (card_le_card h).trans card_image_le
  rw [card_product] at ht
  unfold tau
  exact_mod_cast ht
lemma allMoments (N : ℕ) (hn : 1 ≤ N) : Moment N := by
  intro r
  induction r with
  | zero => simpa [harmonic_eq_sum_Icc,M] using harmonic_le_one_add_log N
  | succ r ih =>
    let w := fun i : ℕ => tau i ^ r / (i:ℝ)
    have hw (n : ℕ) : 0 ≤ w n := by unfold w tau; positivity
    let I := Icc 1 N
    have hc (n : ℕ) (hn : n ∈ I) : I.filter (· ∣ n) = n.divisors := by
      have h := mem_Icc.mp hn
      ext i
      simp only [I,mem_filter,mem_Icc,Nat.mem_divisors]
      exact ⟨fun x => ⟨x.2,by omega⟩,fun x =>
        ⟨⟨Nat.pos_of_dvd_of_pos x.1 h.1,(Nat.le_of_dvd h.1 x.1).trans h.2⟩,x.1⟩⟩
    calc
      _ = ∑ n ∈ I, ∑ d ∈ I, if d ∣ n then w n else 0 := by
        refine sum_congr rfl fun i hi => ?_
        rw [← sum_filter,hc i hi]
        simp [w,tau,pow_succ',mul_div_assoc]
      _ ≤ ∑ d ∈ I, w d * M N ^ (2^r:ℕ) := by
        rw [sum_comm]
        refine sum_le_sum fun d hd => ?_
        rw [← sum_filter]
        apply mult_bound (mem_Icc.mp hd).1 w hw
        have h0 : (∑ i ∈ Icc 1 (N/d), w i) ≤ M N ^ (2^r:ℕ) := le_trans
          (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (Nat.div_le_self ..))
            (fun _ _ _ => hw _)) ih
        apply le_trans _ (mul_le_mul_of_nonneg_left h0 (hw d))
        rw [mul_sum]
        refine sum_le_sum fun j hj => ?_
        unfold w
        rw [div_mul_div_comm,Nat.cast_mul]
        exact div_le_div_of_nonneg_right ((pow_le_pow_left₀ (by unfold tau; positivity)
          (tmul d j) r).trans_eq (mul_pow _ _ _)) (by positivity)
      _ ≤ _ := by
        rw [← sum_mul, pow_succ 2, pow_mul,sq]
        have h : 0 ≤ M N := by have := oneM hn; linarith only [this]
        exact mul_le_mul_of_nonneg_right ih (by positivity)

end ReflectedTail

open ReflectedTail

theorem Conjectures.Goldbach.RoughReflectedGcdAndSquareTail : (by
  classical
  exact
    let τ := fun m : ℕ => (m.divisors.card : ℝ)
    ∀ N A B : ℕ, 2 ≤ N → 1 ≤ A → 1 ≤ B →
    let I := Finset.Icc 1 N
    let R := ∑ a ∈ N.divisors.filter (fun a : ℕ => A < a), (a : ℝ)⁻¹
    let J := I.filter (fun q : ℕ => ∃ h ∈ I, B < h ∧ h^2 ∣ q)
    let hits := fun u q : ℕ =>
      (((Finset.Ico 1 N).filter (fun n : ℕ => u ∣ n ∧ q ∣ N-n)).card : ℝ)
    let E := ∑ u ∈ I, ∑ q ∈ I,
      if A < Nat.gcd N u ∨ q ∈ J then
        τ u ^ 2 * τ q ^ 2 * (hits u q + (N : ℝ) / ((u : ℝ) * q.totient))
      else 0
    E ^ 3 ≤ 36 * (N : ℝ) ^ 3 * (1 + Real.log N) ^ 1024 * (R + 1 / (B : ℝ))) := by
  intro τ N A B hN _ hB
  exact endBound N A B (by omega) hB (allMoments N (by omega))
