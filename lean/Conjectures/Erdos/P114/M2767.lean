import Conjectures.Erdos.P114.M0069
import Conjectures.Erdos.P114.M2765
section
namespace EHP.Certificates
def stripSignedBin (N P Q i start width : ℕ) : ℕ :=
  if (i/P) % 2=(start/N) % 2 ∧ start % N+width≤N then
    1+(2*Q*stripAngleMargin N start width)/N else 0
def stripSignedUpper {K : Type*} [Field K] (Q bin : ℕ) (B b₀ b₁ X : K) : K :=
  if bin=0 then 2*B*b₁ else -(2*B*b₀*X*((bin-1:ℕ):K)/(Q:K))
private theorem signed_sine_on_strip {N start width : ℕ} (hN : 0<N)
    (cover : start % N+width≤N) (t : ℝ)
    (hl : start*(Real.pi/N)≤t) (hr : t≤(start+width:ℕ)*(Real.pi/N)) :
    Real.sin t=(-1:ℝ)^((start/N) % 2)*|Real.sin t| := by
  let k := start/N
  let a := Real.pi/(N:ℝ)
  have ha : 0≤a := by dsimp only [a]; positivity
  have hNa : (N:ℝ)*a=Real.pi := by dsimp [a]; field_simp
  have hk : ((N*k:ℕ):ℝ)*a=(k:ℝ)*Real.pi := by push_cast; rw [←hNa]; ring
  have rem := Nat.mod_add_div start N
  have hlo : N*k≤start := by dsimp only [k]; omega
  have hhi : start+width≤N*k+N := by dsimp only [k]; omega
  have l := mul_le_mul_of_nonneg_right (show ((N*k:ℕ):ℝ)≤(start:ℝ) by exact_mod_cast hlo) ha
  have r := mul_le_mul_of_nonneg_right
    (show ((start+width:ℕ):ℝ)≤((N*k+N:ℕ):ℝ) by exact_mod_cast hhi) ha
  change (start:ℝ)*a≤t at hl
  change t≤((start+width:ℕ):ℝ)*a at hr
  rw [hk] at l
  have rkey : ((N*k+N:ℕ):ℝ)*a=(k:ℝ)*Real.pi+Real.pi := by rw [Nat.cast_add,add_mul,hk,hNa]
  rw [rkey] at r
  have nonneg := Real.sin_nonneg_of_nonneg_of_le_pi (show 0≤t-k*Real.pi by linarith only [hl,l])
    (show t-k*Real.pi≤Real.pi by linarith only [hr,r])
  have eqn := Real.sin_add_nat_mul_pi (t-(k:ℝ)*Real.pi) k
  rw [sub_add_cancel] at eqn
  have mag : |Real.sin t|=Real.sin (t-k*Real.pi) := by
    rw [eqn,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg nonneg]
  rw [mag,eqn,neg_one_pow_eq_pow_mod_two k]
theorem stripSignedBin_le (N P Q i start width : ℕ) (hN : 0<N) :
    stripSignedBin N P Q i start width ≤ Q+1 := by
  unfold stripSignedBin
  split_ifs
  · have h := Nat.mod_lt start hN
    have h₁ := min_le_left (start % N) (N-start % N-width)
    have h₂ := min_le_right (start % N) (N-start % N-width)
    have hmin : 2*stripAngleMargin N start width≤N := by
      unfold stripAngleMargin; omega
    have num : 2*Q*stripAngleMargin N start width≤Q*N := by
      calc _=Q*(2*stripAngleMargin N start width) := by ring
           _≤_ := Nat.mul_le_mul_left Q hmin
    have hb := Nat.div_le_div_right (c:=N) num
    rw [Nat.mul_div_cancel _ hN] at hb
    omega
  · omega
theorem stripSignedUpper_sound {N P Q i start width : ℕ} (hN : 0<N) (hP : 0<P) (hQ : 0<Q)
    (t v X B b₀ b b₁ : ℝ)
    (hl : (i:ℝ)*(Real.pi/P)≤t) (hr : t≤(i+1:ℕ)*(Real.pi/P))
    (vl : (start:ℝ)*(Real.pi/N)≤v) (vr : v≤(start+width:ℕ)*(Real.pi/N))
    (hX : 0≤X) (hx : X≤|Real.sin t|) (hB : 0≤B) (hb₀ : 0≤b₀) (hb : b₀≤b) (hb₁ : b≤b₁) :
    -(2*Real.sin t*(B*(b*Real.sin v))) ≤
      stripSignedUpper Q (stripSignedBin N P Q i start width) B b₀ b₁ X := by
  have bpos := hb₀.trans hb
  have b₁pos := bpos.trans hb₁
  by_cases ok : (i/P) % 2=(start/N) % 2 ∧ start % N+width≤N
  · let M := stripAngleMargin N start width
    let J := 2*Q*M/N
    have nonnegSin := stripSineLower_le (start:=start) (width:=width) hN le_rfl v vl vr
    have l : 2*((M:ℚ)/N) ≤ stripSineLower N M := le_max_left ..
    have lr : ((2*((M:ℚ)/N):ℚ):ℝ) ≤ (stripSineLower N M:ℝ) := Rat.cast_le.mpr l
    push_cast at lr
    have l' : 2*((M:ℝ)/N) ≤ |Real.sin v| := lr.trans nonnegSin
    have jj : J*N≤2*Q*M := Nat.div_mul_le_self _ _
    have jy : (J:ℝ)/Q ≤ 2*((M:ℝ)/N) := by
      have jj' : (J:ℝ)*N≤2*Q*M := by exact_mod_cast jj
      rw [div_le_iff₀ (by exact_mod_cast hQ : (0:ℝ)<Q)]
      field_simp [show (0:ℝ)<N by exact_mod_cast hN] at jj' ⊢
      linarith only [jj']
    have tphase := signed_sine_on_strip (start:=i) (width:=1) hP (by have := Nat.mod_lt i hP; omega) t hl hr
    have vphase := signed_sine_on_strip hN ok.2 v vl vr
    have product : Real.sin t*Real.sin v=|Real.sin t| * |Real.sin v| := by
      conv_lhs => rw [tphase,vphase,ok.1]
      calc _=((-1:ℝ)^((start/N) % 2))^2*(|Real.sin t| * |Real.sin v|) := by ring
           _=_ := by rw [pow_right_comm]; norm_num
    have ordered : 2*B*b₀*X*((J:ℝ)/Q) ≤ 2*B*b*(|Real.sin t| * |Real.sin v|) := by
      rw [←mul_assoc]
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity : 0≤2*B)) hx hX
        (mul_nonneg (by positivity) bpos)) (jy.trans l') (by positivity) (by positivity)
    simp only [stripSignedBin,ite_eq_left ok,stripSignedUpper,Nat.add_eq_zero_iff,
      Nat.one_ne_zero,false_and,ite_false,Nat.add_sub_cancel_left]
    change -(2*Real.sin t*(B*(b*Real.sin v))) ≤ -(2*B*b₀*X*(J:ℝ)/Q)
    calc _ = -(2*B*b*(Real.sin t*Real.sin v)) := by ring
         _ ≤ _ := by rw [product,mul_div_assoc]; linarith only [ordered]
  · simp only [stripSignedBin,ite_eq_right ok,stripSignedUpper]
    have absprod : |2*Real.sin t*(B*(b*Real.sin v))| ≤ 2*B*b₁ := by
      rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg hB,abs_of_nonneg bpos,
        abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      have ht : |Real.sin t|≤1 := abs_le.mpr ⟨Real.neg_one_le_sin t,Real.sin_le_one t⟩
      have hv : |Real.sin v|≤1 := abs_le.mpr ⟨Real.neg_one_le_sin v,Real.sin_le_one v⟩
      calc _ ≤ 2*1*(B*(b₁*1)) := by gcongr
           _ = _ := by ring
    exact (neg_le_abs _).trans absprod
end EHP.Certificates
end
section
open Finset
namespace EHP.Certificates
structure PairedStripGrid where
  sectors : ℕ
  step : ℕ
  levels : ℕ
  den : ℕ
namespace PairedStripGrid
def period (g : PairedStripGrid) := g.step*g.sectors
def count (g : PairedStripGrid) (n : ℕ) := n*g.period
def bins (g : PairedStripGrid) (n d i f k : ℕ) : ℕ × ℕ × ℕ :=
  let N := g.count n
  (stripAngleMargin g.period i 1,
   stripAngleMargin N (d*i+g.step*k) (d+g.step)/g.step,
   stripSignedBin N g.period g.levels i ((n-2)*i+g.step*f) (n-2+g.step))
def cellTest (g : PairedStripGrid) (m d : ℕ) (cap : ℕ→ℚ) (v b₀ : ℚ)
    (x y j h : ℕ) (pair : Bool) : Prop :=
  let n := m+d
  let X := stripSineLower g.period x
  let S := v*stripSineLower (g.count n) (g.step*y)
  let A := stripSignedUpper g.levels j (hasseRatio ℚ n d (n-2)) b₀ (cap (n-2)) X
  hasseGridTest m d cap ((h:ℚ)/g.den) X S A pair
instance (g : PairedStripGrid) (m d : ℕ) (cap : ℕ→ℚ) (v b₀ : ℚ)
    (x y j h : ℕ) (pair : Bool) : Decidable (g.cellTest m d cap v b₀ x y j h pair) := by
  unfold cellTest hasseGridTest signedHasseStripTest
  infer_instance
def validPair (g : PairedStripGrid) (m d : ℕ) (cap : ℕ→ℚ) (v b₀ : ℚ)
    (x y j : ℕ) (height : ℕ×ℕ) : Prop :=
  height.1 ≤ height.2 ∧ (0<height.1 → g.cellTest m d cap v b₀ x y j height.1 false) ∧
    (0<height.2 → g.cellTest m d cap v b₀ x y j height.2 true)
instance (g : PairedStripGrid) (m d : ℕ) (cap : ℕ→ℚ) (v b₀ : ℚ)
    (x y j : ℕ) (height : ℕ×ℕ) : Decidable (g.validPair m d cap v b₀ x y j height) := by
  unfold validPair; infer_instance
def heightAt (g : PairedStripGrid) (n d : ℕ) (height : ℕ→ℕ→ℕ→ℕ×ℕ)
    (f k i : ℕ) : ℕ×ℕ :=
  let b := g.bins n d i f k
  height b.1 b.2.1 b.2.2
def area (g : PairedStripGrid) (n d : ℕ) (height : ℕ→ℕ→ℕ→ℕ×ℕ) (f k : ℕ) : ℕ :=
  ∑ i ∈ range (g.count n), let h := g.heightAt n d height f k i; h.1+h.2
end PairedStripGrid
end EHP.Certificates
end
