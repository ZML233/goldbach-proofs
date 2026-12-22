import Mathlib
import Conjectures.Goldbach.RoughInducedBilinearConductorSieve
namespace Hy
open Finset
noncomputable section
def bins (N : ℕ) := range (Nat.log 2 N + 1)
def Idx (N Y Z : ℕ) := (bins N).filter fun i => 2^i ≤ Z ∧ Y ≤ 2*2^i
def Rdx (N A V : ℕ) := (bins N).filter fun j => 2^j ≤ V ∧ A ≤ 2*2^j
def box (N R c : ℕ) := (Ico R (2*R)).filter fun r => r*c ≤ N
def block (Y Z M : ℕ) (a : ℕ → ℂ) (m : ℕ) :=
  if Y ≤ m ∧ m ≤ Z ∧ M ≤ m ∧ m < 2*M then a m else 0
def cut (A V c : ℕ) {k : ℕ → ℕ} (F : (v r : ℕ) → Fin (k r) → ℕ → ℂ)
    (r : ℕ) (i : Fin (k r)) (j : ℕ) :=
  if A<r ∧ r*c ≤ V then F (r*c) r i j else 0
def part (N X Y Z A V : ℕ) (k : ℕ → ℕ)
    (χ : (r : ℕ) → Fin (k r) → ℕ → ℂ) (a b : ℕ → ℂ)
    (F : (v r : ℕ) → Fin (k r) → ℕ → ℂ)
    (c r M : ℕ) (i : Fin (k r)) :=
  ∑ m ∈ Icc 1 (min (2*M) N), ∑ n ∈ Icc 1 (X/M),
    if (m*n).Coprime c then block Y Z M a m * b n * χ r i (m*n) * cut A V c F r i (m*n) else 0
end
end Hy
namespace Hy
open Finset
theorem split_part (N X Y Z A V : ℕ) (k : ℕ → ℕ)
    (χ : (r : ℕ) → Fin (k r) → ℕ → ℂ) (a b : ℕ → ℂ)
    (F : (v r : ℕ) → Fin (k r) → ℕ → ℂ)
    (c r : ℕ) (i : Fin (k r)) (hy : 1 ≤ Y) (hx : X ≤ N) (hz : Z ≤ N)
    (har : A < r) (hr : r*c ≤ V) (hf : ∀ j, X < j → F (r*c) r i j = 0) :
    (∑ m ∈ Icc Y Z, ∑ n ∈ Icc 1 N, if (m*n).Coprime c then
      a m*b n*χ r i (m*n)*F (r*c) r i (m*n) else 0) =
      ∑ j ∈ Idx N Y Z, part N X Y Z A V k χ a b F c r (2^j) i := by
  let u := fun m n : ℕ => if (m*n).Coprime c then a m*b n*χ r i (m*n)*F (r*c) r i (m*n) else 0
  let L := fun m => ∑ n ∈ Icc 1 N, u m n
  have he (j : ℕ) :
      part N X Y Z A V k χ a b F c r (2^j) i =
      ∑ m ∈ (Icc Y Z).filter (fun m => Nat.log 2 m = j), L m := by
    let M : ℕ := 2^j
    have hm : 0<M := by unfold M;positivity
    have iff1 (m : ℕ) (h : 0 < m) : Nat.log 2 m = j ↔ M ≤ m ∧ m < 2*M := by
      rw [show 2*M = 2^(j+1) by change 2*2^j=_;rw [pow_succ,mul_comm]]
      change _ ↔ 2^j ≤ m ∧ _
      rw [← Nat.le_log_iff_pow_le (by decide) h.ne',← Nat.log_lt_iff_lt_pow (by decide) h.ne'];omega
    let S := (Icc Y Z).filter (fun m => Nat.log 2 m = j)
    let T := Icc 1 (min (2*M) N)
    have hs : S ⊆ T := by
      intro m h
      obtain ⟨h1,h2⟩ := mem_filter.mp h
      obtain ⟨h3,h4⟩ := mem_Icc.mp h1
      exact mem_Icc.mpr ⟨hy.trans h3, le_min ((iff1 m (hy.trans h3)).mp h2).2.le (h4.trans hz)⟩
    unfold part
    rw [← sum_subset hs (f:=fun m => ∑ n ∈ Icc 1 (X/M), if (m*n).Coprime c then
      block Y Z M a m*b n*χ r i (m*n)*cut A V c F r i (m*n) else 0) (by
        intro m hmt hms
        have h3 := (mem_Icc.mp hmt).1
        have hb : ¬(Y ≤ m ∧ m ≤ Z ∧ M ≤ m ∧ m < 2*M) := by
          rintro ⟨h1,h2,h4⟩
          exact hms (mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,h2⟩,(iff1 m h3).mpr h4⟩)
        simp [block,hb])]
    refine sum_congr rfl fun m h => ?_
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    obtain ⟨h3,h4⟩ := mem_Icc.mp h1
    have h5 := (iff1 m (hy.trans h3)).mp h2
    have heq : block Y Z M a m = a m := if_pos ⟨h3,h4,h5⟩
    simp only [heq,cut,har,hr,and_self,if_true]
    apply sum_subset (Icc_subset_Icc le_rfl ((Nat.div_le_self X M).trans hx))
    intro n hn hn'
    have hnm : X < m*n := by
      by_contra! hn0
      apply hn'
      exact mem_Icc.mpr ⟨(mem_Icc.mp hn).1,(Nat.le_div_iff_mul_le hm).mpr (by
        rw [mul_comm];exact (Nat.mul_le_mul_right n h5.1).trans hn0)⟩
    simp [u,hf _ hnm]
  simp_rw [he,sum_filter]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  have h0 := hy.trans (mem_Icc.mp hm).1
  have hj : Nat.log 2 m ∈ Idx N Y Z := by
    have h1 := Nat.pow_log_le_self 2 (show m ≠ 0 by omega)
    have h2 := Nat.lt_pow_succ_log_self (b:=2) (by decide) m
    rw [pow_succ,mul_comm] at h2
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right ((mem_Icc.mp hm).2.trans hz))),
      h1.trans (mem_Icc.mp hm).2,(mem_Icc.mp hm).1.trans h2.le⟩
  simp only [sum_ite_eq,if_pos hj];rfl
end Hy
namespace Hy
open Finset
noncomputable section
def K := 1 + 1 / Real.log 2
theorem kpos : 0 < K := add_pos one_pos (one_div_pos.mpr (Real.log_pos (by norm_num)))
theorem nbin (N : ℕ) (hn : 2 ≤ N) (s : Finset ℕ) (hs : s ⊆ bins N) :
    (s.card:ℝ) ≤ K*(1+Real.log N) := by
  have hl := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast (by omega : 1 ≤ N))
  have h2 := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have h1 := Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
  have h3 := Real.log_le_log (by positivity : (0:ℝ)<2^Nat.log 2 N)
    (show (2:ℝ)^Nat.log 2 N ≤ N by exact_mod_cast h1)
  rw [Real.log_pow] at h3
  have h4 := (le_div_iff₀ h2).mpr h3
  have he : (s.card:ℝ) ≤ (Nat.log 2 N:ℝ)+1 := by
    have := card_le_card hs;rw [bins,card_range] at this;exact_mod_cast this
  unfold K
  linarith [one_div_pos.mpr h2,show Real.log N / Real.log 2 = 1 / Real.log 2 * Real.log N by ring]
theorem charge (N V A Y Z : ℕ) (hn : 2 ≤ N) (hv : V ≤ N) (D : ℝ) (hd : 0 ≤ D) :
    (∑ c ∈ Icc 1 V, ∑ _j ∈ Rdx N A V, ∑ _i ∈ Idx N Y Z, D / (c:ℝ)) ≤
      (K*(1+Real.log N))^2 * D * (1+Real.log N) := by
  have h1 := nbin N hn (Rdx N A V) (filter_subset _ _)
  have h2 := nbin N hn (Idx N Y Z) (filter_subset _ _)
  have hh : (∑ i ∈ Icc 1 V, (1:ℝ)/i) ≤ 1 + Real.log N := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hv) (fun i _ _ => by positivity)) ?_
    simpa [harmonic_eq_sum_Icc,one_div] using harmonic_le_one_add_log N
  have hp := kpos
  have hl := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast (by omega : 1 ≤ N))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun c _ => ?_
  simp only [sum_const,nsmul_eq_mul]
  have he := mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
  exact le_trans (le_of_eq (by ring : _ = (↑(Rdx N A V).card * ↑(Idx N Y Z).card:ℝ) * (D/c)))
    ((mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ D/c)).trans_eq (by ring))
end
end Hy
namespace Hy
theorem scale (X Y Z V A M R P Q : ℕ) (hy : 1 ≤ Y) (hyz : Y ≤ Z) (hz : Z ≤ X)
    (ha : 1 ≤ A) (hm : 1 ≤ M) (hmz : M ≤ Z) (hym : Y ≤ 2*M) (hr : 1 ≤ R) (hrv : R ≤ V)
    (har : A ≤ 2*R) (hp : M ≤ P) (hp' : P ≤ 2*M) (hq : Q = X/M) :
    ((P:ℝ)*Q) * (1/(R:ℝ) + 1/Real.sqrt P + 1/Real.sqrt Q + (R:ℝ)/Real.sqrt ((P:ℝ)*Q)) ≤
    8 * (X:ℝ) * (1/(A:ℝ) + 1/Real.sqrt Y + Real.sqrt ((Z:ℝ)/X) + (V:ℝ)/Real.sqrt X) := by
  have hq1 : 0 < Q := hq.symm ▸ Nat.div_pos (hmz.trans hz) hm
  have hp1 : 0 < P := hm.trans hp
  have hx : 0 < X := hm.trans (hmz.trans hz)
  have hz1 : 0 < Z := hm.trans hmz
  have small : X ≤ 2*M*Q := by
    have lo : X < M*(Q+1) := by
      rw [mul_comm]
      exact (Nat.div_lt_iff_lt_mul hm).mp (by omega)
    nlinarith [Nat.mul_le_mul_left M hq1]
  have big : (P:ℝ)*Q ≤ 2*X := by
    exact_mod_cast (show P*Q ≤ 2*X by
      apply (Nat.mul_le_mul_right Q hp').trans
      rw [mul_assoc,hq];exact Nat.mul_le_mul_left 2 (Nat.mul_div_le X M))
  have root (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (h : s ≤ 2*t) :
      Real.sqrt s ≤ 2*Real.sqrt t := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity,by nlinarith [Real.sq_sqrt ht]⟩
  have a : 1/(R:ℝ) ≤ 2*(1/(A:ℝ)) := by
    field_simp
    rw [mul_comm (R:ℝ)]
    exact_mod_cast har
  have b : 1/Real.sqrt (P:ℝ) ≤ 2*(1/Real.sqrt (Y:ℝ)) := by
    field_simp
    have hh := root (Y:ℝ) (P:ℝ) (by positivity) (by positivity) (by exact_mod_cast (show Y ≤ 2*P by omega))
    linarith only [hh]
  have c : 1/Real.sqrt (Q:ℝ) ≤ 2*Real.sqrt ((Z:ℝ)/X) := by
    rw [Real.sqrt_div (by positivity)]
    field_simp
    have t := root (X:ℝ) ((Z:ℝ)*Q) (by positivity) (by positivity)
      (by rw [← mul_assoc];exact_mod_cast small.trans (Nat.mul_le_mul_right Q (Nat.mul_le_mul_left 2 hmz)))
    rw [Real.sqrt_mul (by positivity)] at t
    nlinarith only [t]
  have d : (R:ℝ)/Real.sqrt ((P:ℝ)*Q) ≤ 2*((V:ℝ)/Real.sqrt X) := by
    have t := root (X:ℝ) ((P:ℝ)*Q) (by positivity) (by positivity)
      (by rw [← mul_assoc];exact_mod_cast small.trans (Nat.mul_le_mul_right Q (Nat.mul_le_mul_left 2 hp)))
    field_simp
    nlinarith only [mul_le_mul (show (R:ℝ) ≤ V by exact_mod_cast hrv) t (by positivity) (by positivity)]
  let T := 1/(A:ℝ) + 1/Real.sqrt Y + Real.sqrt ((Z:ℝ)/X) + (V:ℝ)/Real.sqrt X
  apply (mul_le_mul big (show _ ≤ 2*T from (add_le_add (add_le_add (add_le_add a b) c) d).trans
    (by unfold T;apply le_of_eq;ring)) (by positivity) (by positivity)).trans
  change 2*(X:ℝ)*(2*T) ≤ 8*X*T
  nlinarith only [show 0 ≤ (X:ℝ)*T by unfold T; positivity]
end Hy
namespace Hy
open Finset
theorem reindex (N V A : ℕ) (hv : V ≤ N) (f : ℕ → ℕ → ℝ) (hf : ∀ v r, 0 ≤ f v r) :
    (∑ v ∈ Icc 1 V, ∑ r ∈ v.divisors.filter (fun r => A < r), f v r) ≤
    ∑ c ∈ Icc 1 V, ∑ j ∈ Rdx N A V, ∑ r ∈ box N (2^j) c, if A<r ∧ r*c ≤ V then f (r*c) r else 0 := by
  let s := (Icc 1 V).sigma (α:=fun _ => ℕ) (fun v => v.divisors.filter (fun r => A < r))
  let t := (Icc 1 V).sigma (α:=fun _ => Σ _ : ℕ, ℕ) (fun c =>
    (Rdx N A V).sigma (α:=fun _ => ℕ) (fun j => box N (2^j) c))
  let i : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
    fun z => ⟨z.1/z.2,Nat.log 2 z.2,z.2⟩
  let j : (Σ _ : ℕ, Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) :=
    fun z => ⟨z.2.2*z.1,z.2.2⟩
  let g := fun z : (Σ _ : ℕ, Σ _ : ℕ, ℕ) =>
    if A<z.2.2 ∧ z.2.2*z.1 ≤ V then f (z.2.2*z.1) z.2.2 else 0
  have good (z : Σ _ : ℕ, ℕ) (hz : z ∈ s) : i z ∈ t ∧ j (i z) = z ∧ g (i z) = f z.1 z.2 := by
    obtain ⟨v,r⟩ := z
    simp only [s,mem_sigma,mem_filter,mem_Icc] at hz
    obtain ⟨⟨h1,h2⟩,h3,h4⟩ := hz
    have hr : 0<r := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp h3).1 h1
    have hrv := Nat.divisor_le h3
    have he := Nat.mul_div_cancel' (Nat.mem_divisors.mp h3).1
    have h5 := Nat.pow_log_le_self 2 hr.ne'
    have h6 := Nat.lt_pow_succ_log_self (b:=2) (by decide) r
    rw [pow_succ,mul_comm] at h6
    simp only [t,i,j,g,mem_sigma,mem_filter,mem_Icc,mem_Ico,Rdx,bins,box,mem_range,he,h4,h2,if_true,
      and_self,and_true,true_and]
    exact ⟨⟨(Nat.le_div_iff_mul_le hr).mpr (by simpa using hrv),(Nat.div_le_self _ _).trans h2⟩,
      ⟨Nat.lt_succ_of_le (Nat.log_mono_right (hrv.trans (h2.trans hv))), h5.trans (hrv.trans h2),h4.le.trans h6.le⟩,
      ⟨h5,h6⟩,h2.trans hv⟩
  have hi : Set.InjOn i ↑s := by
    intro a ha b hb h
    exact (good a ha).2.1.symm.trans ((congrArg j h).trans (good b hb).2.1)
  have hh : (∑ z ∈ s, f z.1 z.2) ≤ ∑ z ∈ t, g z := by
    rw [sum_congr rfl (fun z hz => (good z hz).2.2.symm),← sum_image hi]
    apply sum_le_sum_of_subset_of_nonneg
    · intro z hz;obtain ⟨a,ha,rfl⟩ := mem_image.mp hz;exact (good _ ha).1
    · intro z _ _;unfold g;split;exact hf _ _;exact le_rfl
  simpa only [s,t,sum_sigma,g] using hh
end Hy
open Hy Finset in
set_option maxHeartbeats 3400000 in

theorem Conjectures.Goldbach.RoughHyperbolicHighConductorTotal : (by
  classical
  exact
    ∃ C : ℝ, 0 < C ∧
    ∀ N X Y Z V A : ℕ, 2 ≤ N → 1 ≤ Y → Y ≤ Z → Z ≤ X → X ≤ N →
      1 ≤ V → V ≤ N → 1 ≤ A →
    ∀ (k : ℕ → ℕ) (χ : (r : ℕ) → Fin (k r) → ℕ → ℂ),
      (∀ r : ℕ, 1 ≤ r →
        (∀ i j : Fin (k r), i ≠ j → ∃ n : ℕ, χ r i n ≠ χ r j n) ∧
        ∀ i : Fin (k r),
          χ r i 1 = 1 ∧
          (∀ m n : ℕ, χ r i (m*n) = χ r i m * χ r i n) ∧
          (∀ n : ℕ, χ r i (n+r) = χ r i n) ∧
          (∀ n : ℕ, Nat.Coprime n r → ‖χ r i n‖ = 1) ∧
          (∀ n : ℕ, ¬ Nat.Coprime n r → χ r i n = 0) ∧
          (∀ d : ℕ, 1 ≤ d → d ∣ r → d < r →
            ∃ a : ℕ, Nat.Coprime a r ∧ a % d = 1 % d ∧ χ r i a ≠ 1)) →
    ∀ a b : ℕ → ℂ,
      (∀ m ∈ Finset.Icc 1 N, ‖a m‖ ≤ (m.divisors.card : ℝ)) →
      (∀ n ∈ Finset.Icc 1 N, ‖b n‖ ≤ (n.divisors.card : ℝ)) →
    ∀ F : (v r : ℕ) → Fin (k r) → ℕ → ℂ,
      (∀ v ∈ Finset.Icc 1 V, ∀ r ∈ v.divisors, A < r → ∀ i : Fin (k r),
        (∀ j ∈ Finset.Icc 1 (N^2), ‖F v r i j‖ +
          (∑ h ∈ Finset.Ico 1 (N^2), ‖F v r i (h+1) - F v r i h‖) ≤ 1) ∧
        ∀ j : ℕ, X < j → F v r i j = 0) →
    let S := fun (v r : ℕ) (i : Fin (k r)) =>
      ∑ m ∈ Finset.Icc Y Z, ∑ n ∈ Finset.Icc 1 N,
        if (m*n).Coprime (v/r) then
          a m * b n * χ r i (m*n) * F v r i (m*n)
        else 0
    (∑ v ∈ Finset.Icc 1 V,
      (∑ r ∈ v.divisors.filter (fun r : ℕ => A < r),
        ∑ i : Fin (k r), ‖S v r i‖) / (v.totient : ℝ)) ≤
      C * (1 + Real.log N)^9 * (X : ℝ) *
        (1/(A : ℝ) + 1/Real.sqrt Y + Real.sqrt ((Z : ℝ)/X) + (V : ℝ)/Real.sqrt X)) := by
  obtain ⟨C,hC,hB⟩ := Conjectures.Goldbach.RoughInducedBilinearConductorSieve
  have hk0 := Hy.kpos
  refine ⟨8*C*Hy.K^2,by positivity,?_⟩
  intro N X Y Z V A hn hy hyz hz hx hv hvn ha k χ hχ a b ha' hb' F hF S
  let L := 1 + Real.log N
  have hl : 0 < L := add_pos_of_pos_of_nonneg one_pos (Real.log_nonneg (by exact_mod_cast (by omega : 1≤N)))
  let err := 1/(A : ℝ) + 1/Real.sqrt Y + Real.sqrt ((Z : ℝ)/X) + (V : ℝ)/Real.sqrt X
  let D := C * L^6 * (8*X*err)
  let f := fun v r : ℕ => (∑ i : Fin (k r), ‖S v r i‖) / (v.totient:ℝ)
  let B := fun c j m => ∑ r ∈ box N (2^j) c,
    (∑ i : Fin (k r), ‖part N X Y Z A V k χ a b F c r (2^m) i‖) / ((r*c).totient:ℝ)
  have hb (c) (hc : c ∈ Icc 1 V) (j) (hj : j ∈ Rdx N A V) (m) (hm : m ∈ Idx N Y Z) :
      B c j m ≤ D/c := by
    let M : ℕ := 2^m
    let R : ℕ := 2^j
    let P := min (2*M) N
    let Q := X/M
    obtain ⟨hrv,har⟩ := (mem_filter.mp hj).2
    obtain ⟨hmz,hym⟩ := (mem_filter.mp hm).2
    have hr : 1 ≤ R := by change 0 < 2^j; positivity
    have hM : 1 ≤ M := by change 0 < 2^m; positivity
    have hp : M ≤ P := le_min (by omega) (hmz.trans (hz.trans hx))
    have hq : 1 ≤ Q := Nat.div_pos (hmz.trans hz) hM
    have hp' : P ≤ N := min_le_right _ _
    have hq' : Q ≤ N := (Nat.div_le_self _ _).trans hx
    have h1 := hB N P Q R c hn (mem_Icc.mpr ⟨hM.trans hp,hp'⟩) (mem_Icc.mpr ⟨hq,hq'⟩)
      (mem_Icc.mpr ⟨hr,hrv.trans hvn⟩) (Icc_subset_Icc le_rfl hvn hc)
      k χ (fun r hr _ => hχ r hr) (block Y Z M a) b (by
        intro x h
        unfold block
        split
        · exact ha' x (Icc_subset_Icc le_rfl hp' h)
        simp) (fun x h => hb' x (Icc_subset_Icc le_rfl hq' h))
      (cut A V c F) (by
        intro r hr i u hu
        by_cases h : A < r ∧ r*c ≤ V
        · have hr0 : 0<r := lt_of_le_of_lt (Nat.zero_le _) h.1
          have hrc := Nat.mul_pos hr0 (show 0<c from (mem_Icc.mp hc).1)
          have h2 := (hF (r*c) (mem_Icc.mpr ⟨hrc,h.2⟩) r
            (Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,hrc.ne'⟩) h.1 i).1 u hu
          simpa only [cut,if_pos h] using h2
        simp [cut,h])
    refine h1.trans ?_
    have h2 := scale X Y Z V A M R P Q hy hyz hz ha hM hmz hym hr hrv har hp (min_le_left _ _) rfl
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2
      (show 0≤C*L^6 by positivity)) (Nat.cast_nonneg c))
    unfold L;ring
  have hmain (c) (hc : c ∈ Icc 1 V) (j) (_hj : j ∈ Rdx N A V) :
      (∑ r ∈ box N (2^j) c, if A<r ∧ r*c ≤ V then f (r*c) r else 0) ≤
      ∑ m ∈ Idx N Y Z, B c j m := by
    unfold B
    conv_rhs => rw [sum_comm]
    refine sum_le_sum fun r hr => ?_
    split
    next h =>
      have hr0 : 0<r := lt_of_le_of_lt (Nat.zero_le _) h.1
      have hrc := Nat.mul_pos hr0 (show 0<c from (mem_Icc.mp hc).1)
      unfold f
      rw [← sum_div]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      conv_rhs => rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      have h2 := (hF (r*c) (mem_Icc.mpr ⟨hrc,h.2⟩) r
        (Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,hrc.ne'⟩) h.1 i).2
      unfold S
      rw [Nat.mul_div_cancel_left c hr0,split_part N X Y Z A V k χ a b F c r i hy hx (hz.trans hx) h.1 h.2 h2]
      exact norm_sum_le _ _
    exact sum_nonneg fun _ _ => div_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg _)
  have hd : 0 ≤ D := by unfold D err;positivity
  conv_lhs => enter [2,v]; rw [sum_div]
  refine (reindex N V A hvn f (by intro v r;unfold f;positivity)).trans ?_
  refine le_trans (sum_le_sum fun c hc => sum_le_sum fun j hj => (hmain c hc j hj).trans
    (sum_le_sum (hb c hc j hj))) ?_
  refine (charge N V A Y Z hn hvn D hd).trans_eq ?_
  unfold D L err;ring
