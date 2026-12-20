import Conjectures.Erdos.P114.M2820
import Conjectures.Erdos.P114.M2823
import Conjectures.Erdos.P114.M2825
noncomputable section
open Set Complex Polynomial
open EHP.Certificates EHP.Certificates.FineStrip EHP.Certificates.QuinticPaired
namespace EHP.Certificates.SexticCubic
def angleCell (N start width : ℕ) : Set ℝ :=
  Icc ((start:ℝ)*(Real.pi/N)) (((start+width:ℕ):ℝ)*(Real.pi/N))
private theorem add_angles {N i l w k : ℕ} {θ φ : ℝ} (t : θ ∈ angleCell N i 1)
    (p : φ ∈ angleCell N l w) : (k:ℝ)*θ+φ ∈ angleCell N (k*i+l) (k+w) := by
  have a := add_le_add (mul_le_mul_of_nonneg_left t.1 (Nat.cast_nonneg k)) p.1
  have b := add_le_add (mul_le_mul_of_nonneg_left t.2 (Nat.cast_nonneg k)) p.2
  constructor
  · convert a using 1; push_cast; ring
  · convert b using 1; push_cast; ring
private theorem subtract_angle {N i l w : ℕ} (hN : 0<N) (hend : l+w ≤ 2*N)
    {θ φ : ℝ} (t : θ ∈ angleCell N i 1) (p : φ ∈ angleCell N l w) :
    2*θ-φ+2*Real.pi ∈ angleCell N (2*i+2*N-l-w) (2+w) := by
  let a := Real.pi/(N:ℝ)
  have period : 2*(N:ℝ)*a = 2*Real.pi := by
    dsimp only [a]
    field_simp [show (N:ℝ) ≠ 0 by exact_mod_cast hN.ne']
  have hl : l ≤ 2*i+2*N := by omega
  have hw : w ≤ 2*i+2*N-l := by omega
  have scale : ((2*i+2*N-l-w:ℕ):ℝ) = 2*(i:ℝ)+2*(N:ℝ)-l-w := by
    push_cast [Nat.cast_sub hw,Nat.cast_sub hl]
    ring
  change (i:ℝ)*a ≤ θ ∧ θ ≤ ((i+1:ℕ):ℝ)*a at t
  change (l:ℝ)*a ≤ φ ∧ φ ≤ ((l+w:ℕ):ℝ)*a at p
  change ((2*i+2*N-l-w:ℕ):ℝ)*a ≤ _ ∧ _ ≤ ((2*i+2*N-l-w+(2+w):ℕ):ℝ)*a
  rw [Nat.cast_add,scale]
  push_cast at t p ⊢
  constructor <;> linarith only [t.1,t.2,p.1,p.2,period]
private theorem cosine_mem {N l w : ℕ} (hN : 0<N) (heven : 2*(N/2)=N)
    {t : ℝ} (ht : t ∈ angleCell N l w) :
    (sinBox N (l+N/2) w).Contains (65536*Real.cos t) := by
  let a := Real.pi/(N:ℝ)
  have hn : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  have half : ((N/2:ℕ):ℝ)*a = Real.pi/2 := by
    have h : 2*((N/2:ℕ):ℝ)=(N:ℝ) := by exact_mod_cast heven
    rw [show ((N/2:ℕ):ℝ)=(N:ℝ)/2 by linarith]
    dsimp [a]
    field_simp
  have hm : t+Real.pi/2 ∈ angleCell N (l+N/2) w := by
    change (l:ℝ)*a ≤ t ∧ t ≤ ((l+w:ℕ):ℝ)*a at ht
    change ((l+N/2:ℕ):ℝ)*a ≤ _ ∧ _ ≤ ((l+N/2+w:ℕ):ℝ)*a
    simp only [Nat.cast_add,add_mul] at ht ⊢
    constructor <;> linarith only [half,ht.1,ht.2]
  simpa only [Real.sin_add_pi_div_two] using sinBox_mem N (l+N/2) w hN _ hm.1 hm.2
def absoluteSpan (s : IntSpan) : IntSpan := ⟨s.absLo,s.absHi⟩
private theorem absolute_mem {s : IntSpan} {x : ℝ} (h : s.Contains x) :
    (absoluteSpan s).Contains |x| := by
  constructor
  · simp only [absoluteSpan,IntSpan.absLo,Int.cast_max,Int.cast_zero,Int.cast_neg,max_le_iff]
    exact ⟨abs_nonneg _,h.1.trans (le_abs_self _),(neg_le_neg h.2).trans (neg_le_abs _)⟩
  · simp only [absoluteSpan,IntSpan.absHi,Int.cast_max,Int.cast_neg]
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left (-(s.lo:ℝ)) (s.hi:ℝ))).trans
      (by simpa using h.1),h.2.trans (le_max_right _ _)⟩
def column (N i : ℕ) (b : Phase) (fourth third : IntSpan) : CubicHeightColumn :=
  let start := 2*i+2*N-b.topStart-b.topWidth
  ⟨20000*65536,
   IntSpan.scale 20000 (sinBox N (6*i) 6),
   IntSpan.scale 20000 (sinBox N (6*i+N/2) 6),
   IntSpan.scale 4 (fourth.mul (sinBox N (4*i+b.topStart) (4+b.topWidth))),
   IntSpan.scale 4 (fourth.mul (sinBox N start (2+b.topWidth))),
   IntSpan.scale 4 (fourth.mul (sinBox N (start+N/2) (2+b.topWidth))),
   third.mul (absoluteSpan (sinBox N (3*i+b.lowStart) (3+b.lowWidth)))⟩
theorem column_encloses (N i : ℕ) (hN : 0<N) (heven : 2*(N/2)=N)
    (b : Phase) (hend : b.topStart+b.topWidth≤2*N) (fourth third : IntSpan)
    (f g r θ φ β : ℝ) (hf : fourth.Contains (1000*f)) (hg : third.Contains (1000*g))
    (t : θ ∈ angleCell N i 1) (phases : b.Contains (Real.pi/N) φ β)
    (hr : |r| = g * |Real.sin (3*θ+β)|/20) :
    CubicHeightEnclosure (column N i b fourth third)
      (exp (((6*θ:ℝ):ℂ)*I)) (((f/5:ℝ):ℂ)*exp (((4*θ+φ:ℝ):ℂ)*I)) r := by
  have zero : (0:ℝ) ∈ angleCell N 0 0 := by simp [angleCell]
  have lead : 6*θ ∈ angleCell N (6*i) 6 := by
    simpa only [Nat.cast_ofNat,Nat.add_zero,add_zero] using add_angles (k:=6) t zero
  have top := add_angles (k:=4) t phases.1
  have low := add_angles (k:=3) t phases.2
  have diff := subtract_angle hN hend t phases.1
  have sy := sinBox_mem _ _ _ hN _ lead.1 lead.2
  have sx := cosine_mem hN heven lead
  have sj := sinBox_mem _ _ _ hN _ top.1 top.2
  have ss := sinBox_mem _ _ _ hN _ diff.1 diff.2
  have sk := cosine_mem hN heven diff
  have sr := absolute_mem (sinBox_mem _ _ _ hN _ low.1 low.2)
  simp only [Nat.cast_ofNat,Real.sin_add_two_pi,Real.cos_add_two_pi] at sj ss sk sr
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<65536)] at sr
  obtain ⟨y,x,j,s,k⟩ := EHP.polar_cubic_height_coordinates (f/5) θ φ
  constructor
  · rw [y]; convert IntSpan.scale_mem 20000 sy using 1 <;> norm_num [column]; ring
  · rw [x]; convert IntSpan.scale_mem 20000 sx using 1 <;> norm_num [column]; ring
  · rw [j]; convert IntSpan.scale_mem 4 (IntSpan.mul_mem hf sj) using 1 <;> norm_num [column]; ring
  · rw [s]; convert IntSpan.scale_mem 4 (IntSpan.mul_mem hf ss) using 1 <;> norm_num [column]; ring
  · rw [k]; convert IntSpan.scale_mem 4 (IntSpan.mul_mem hf sk) using 1 <;> norm_num [column]; ring
  · rw [hr]; convert IntSpan.mul_mem hg sr using 1 <;> norm_num [column]; ring
theorem polynomial_band (N i : ℕ) (hN : 0<N) (heven : 2*(N/2)=N)
    (b : Phase) (hend : b.topStart+b.topWidth≤2*N) (fourth third : IntSpan)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6) (hc : EHP.IsCentered p)
    (φ β θ h : ℝ) (top : p.coeff 4=(‖p.coeff 4‖:ℂ)*exp ((φ:ℂ)*I))
    (low : ∀ u : ℝ, |(p.coeff 3 * exp ((u:ℂ)*I)).im|=‖p.coeff 3‖ * |Real.sin (u+β)|)
    (hf : fourth.Contains (1000*‖p.coeff 4‖)) (hg : third.Contains (1000*‖p.coeff 3‖))
    (t : θ ∈ angleCell N i 1) (phases : b.Contains (Real.pi/N) φ β)
    (band : Band) (hw : band.lo<band.hi) (anchor : ℤ)
    (height : (20000*65536:ℝ)*h ∈ Icc (band.lo:ℝ) (band.hi:ℝ)) :
    let c := column N i b fourth third
    EHP.HeightPairCertificate p θ h (c.bothPass band anchor) (c.onePass band) := by
  let r := (p.coeff 3 * exp (((3*θ:ℝ):ℂ)*I)).im/20
  have hr : |r|=‖p.coeff 3‖ * |Real.sin (3*θ+β)|/20 := by
    dsimp only [r]
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<20),low]
  have enc := column_encloses N i hN heven b hend fourth third
    _ _ r θ φ β hf hg t phases hr
  exact EHP.cubic_height_band_for_polynomial p hp (by omega) hc θ h _ _ r
    (fun u => EHP.sextic_slice_in_phase_coordinates p hd φ θ u top)
    _ (by change 0 < 20000*65536; decide) enc band hw anchor
    (by simpa only [column,Nat.cast_mul,Nat.cast_ofNat] using height)
end EHP.Certificates.SexticCubic
