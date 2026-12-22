import Conjectures.Goldbach.ZwsAllSpectral.High102P18

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- Central-window estimates adapted from Zhe Wei, Higgsinos/goldbach,
c8c2428650c432de7b09617d66e92834a3c541fa and 703156dfeb188208565562c46b77f446c3f0462a,
Apache-2.0. Grouped proofs and compact interval witnesses. -/
noncomputable section
namespace SignedReflection
namespace Reciprocal.S09.Adjust
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos B B_pos)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open Real Targets SpectralChen.Intervals
open scoped Classical
variable {r : Row} {z : OpeningGroup} {N t : ℕ} {ξ : ℝ} {c : Cell}
open SignedReflection.Packets.HalfLine
open TFinite (tS tDebit tNet_to_count)
open Near (Item Scene tr paid lower claim cost limitCost scene_of_shape scene_win Adequate adjusted reaches reaches_spec)
section
variable {L R : ℕ} {b : Bool}
lemma factors (h : accepts z L R = true) :
    z.K ∣ 32 ∧ 1.4 ≤ val z.W ∧ 0 < z.H := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hk,hw,hm⟩ := h.1.1.1.1.1
  have hw' : (14:ℝ)*S ≤ 10*z.W := by exact_mod_cast hw
  have hS := SpectralChen.Lanes.positive
  refine ⟨hk,?_,hm⟩
  · rw [val,le_div_iff₀ hS]; linarith only [hw']
set_option maxHeartbeats 5000000 in
lemma verified_inputs (G : GRH) (hreg : Adequate N z) (h : accepts z L R = true)
    (hc : rowCheck z L R b (r,t) = true)
    (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128) :
    Entry r z ∧ TSharp.Fact N r z (height z) ∧ ∃ c, Scene N c ((t:ℝ)/z.K) ∧
      c.Z = (r.iz:ℝ)/128 ∧ c.Y = (r.iy:ℝ)/128 ∧
      val (r.minus (zP z)) + units (r.debit (zP z))/2 +
        Cell.tTripleWeight N c.z c.y / B .first N c.z ≤ (limitCost b:ℝ)/10000000 := by
  obtain ⟨hk,hs,hm⟩ := factors h
  simp only [rowCheck,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨he,hf⟩,hp⟩,hq⟩,hi⟩,hb⟩ := hc
  have e := entry_of he
  obtain ⟨c,d,hZ,hY⟩ := scene_of_shape e hf hl hu
  have hn : 4 ≤ N := by have := ChenTent.Late.Near.large_nat d.large; omega
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := of_decide_eq_true hf
  simp only [accepts,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨_,hv⟩,hcert⟩,hval⟩,ha⟩,ha'⟩ := h
  have htab := (Bool.and_eq_true _ _ |>.mp hcert).1
  refine ⟨e,TSharp.verified_fact G (height_upper hm) hv htab hval ha h₁ hp hk e h₃ h₄ hi,c,d,hZ,hY,?_⟩
  have hx := adjusted G e hv hcert hk ha' h₂ hq h₄ hn hl hu d hY hs hreg
  rw [hZ] at hx
  apply (add_le_add le_rfl hx).trans
  exact cost e.hk h₅ hb
end
section
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
theorem claim_book {L R : ℕ} {b : Bool} {xs : List Item}
    (h : validBook z L R b xs = true) (he : Even N) (hreg : Adequate N z)
    (hl : (z.lo:ℝ) ≤ log N) (hu : log N < (z.H:ℝ)) :
    claim b N := by
  simp only [validBook,Bool.and_eq_true] at h
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := h
  obtain ⟨⟨r,t⟩,hi,ha,hb⟩ := reaches_spec (x:=log N) h₂
    (by push_cast; linarith only [hl]) (by push_cast; linarith only [hu])
  obtain ⟨e,hf,c,d,hz,hy,hcost⟩ :=
    verified_inputs ChenTent.lines hreg h₁ (List.all_eq_true.mp h₃ (r,t) hi) ha hb
  have hn : 4 ≤ N := by have := ChenTent.Late.Near.large_nat d.large; omega
  have hZ : 0.089*log N ≤ (r.iz:ℝ)/128 := d.start.trans_eq hz
  obtain ⟨hp,hd⟩ := TSharp.ordinary_book_strong ChenTent.lines he hn (factors h₁).1 e ha hb
    (by linarith only [d.large]) hZ (height_lower z) hf
  have hz' : c.z = exp (r.iz/128) := congrArg exp hz
  have hy' : c.y = exp (r.iy/128) := congrArg exp hy
  rw [←hz'] at hp hd
  rw [←hy'] at hd
  have hB := B_pos hn Rows.Window.first c.z
  have hh := mul_le_mul_of_nonneg_right hcost hB.le
  rw [add_mul,div_mul_cancel₀ _ hB.ne'] at hh
  apply lower hn d
  apply le_trans _ (tNet_to_count hn (scene_win d))
  unfold zP at hh
  linarith only [hh,hp,hd]
end
end Reciprocal.S09.Adjust
namespace Packets.HalfLine
namespace TFinite
open SpectralChen.Intervals.Rows hiding Bounds Fits
open SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.SignedStep
open SpectralChen.Lanes (outerList view shift_time val antiCheck)
open SignedReflection.Packets.FinitePrime (Base)
open SignedReflection.Reciprocal.S09 (Row ordinaryReading)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N : ℕ} {Z Y : ℝ}
set_option maxHeartbeats 5000000 in
private lemma flexScaled {p q a c L : ℝ} (b : ℕ) (j : ℕ)
    (h₁ : 0 < a) (h₂ : a ≤ L) (hq : c*L ≤ q)
    (hb : (b:ℝ) ≤ c*a) (hj : j/a ≤ c)
    (h : p*a^j ≤ 2.718^b) : p*L^j ≤ exp q := by
  have hp' : 0 ≤ L := h₁.le.trans h₂
  have hx : L/a ≤ exp ((L-a)/a) := by
    apply le_trans _ (add_one_le_exp _)
    rw [sub_div,div_self h₁.ne']
    linarith
  have he := mul_le_mul
    (h.trans (pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9] : (2.718:ℝ) ≤ exp 1) b))
    (pow_le_pow_left₀ (by positivity) hx j)
    (by positivity) (by positivity)
  rw [show p*a^j*(L/a)^j = p*L^j by rw [mul_assoc,←mul_pow,mul_div_cancel₀ _ h₁.ne'],
    ←exp_nat_mul,←exp_nat_mul,←exp_add] at he
  apply he.trans
  apply exp_le_exp.mpr
  have ht := mul_le_mul_of_nonneg_right hj (sub_nonneg.mpr h₂)
  rw [div_mul_eq_mul_div] at ht
  rw [mul_div_assoc] at ht
  linarith only [ht,hb,hq]
set_option maxHeartbeats 5000000 in
theorem flexCost {L a b : ℝ} {i j : ℕ} (geo : Corrections.Geometry N Z Y)
    (h₁ : 0 < L) (h₂ : L ≤ log N) (hz : 0.089*log N ≤ Z)
    (hi : (i:ℝ) ≤ 0.089*L) (hj : (j:ℝ) ≤ 0.16*L)
    (hai : 1/L ≤ 0.089) (hbj : 2/L ≤ 0.16)
    (ha : 0 < a) (hb : 0 < b)
    (hz' : (4/(a*7.38))*L^1 ≤ 2.718^i) (hu' : (8/(b*7.38))*L^2 ≤ 2.718^j) :
    (∑ q ∈ band N (exp Z) (exp Y), tS N (exp Z) (sq q)) / 2 +
      ∑ q ∈ outer N (exp Y), tS N (exp Z) (sq q) ≤ (a+b)*B .first N (exp Z) := by
  have hL : 0 < log N := h₁.trans_le h₂
  have hA := flexScaled (p:=4/(a*7.38)) i 1 h₁ h₂
    hz hi
    (by simpa only [Nat.cast_one] using hai) hz'
  have hB := flexScaled (p:=8/(b*7.38)) j 2 h₁ h₂
    (le_refl (0.16*log N)) hj
    (by simpa only [Nat.cast_ofNat] using hbj) hu'
  rw [pow_one,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hA
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hB
  have hAZ : 4 ≤ a*V N (exp Z)*exp Z := by
    apply le_of_mul_le_mul_right _ hL
    linarith only [hA,mul_le_mul_of_nonneg_right geo.unit (by positivity : 0 ≤ a*exp Z)]
  have hBU : 8*log N ≤ b*V N (exp Z)*exp (0.16*log N) := by
    apply le_of_mul_le_mul_right _ hL
    linarith only [hB,mul_le_mul_of_nonneg_right geo.unit
      (by positivity : 0 ≤ b*exp (0.16*log N))]
  apply (square_layers geo).trans
  rw [add_mul]
  apply add_le_add
  · rw [B,←mul_div_assoc,div_le_iff₀ (exp_pos _)]
    linarith only [mul_le_mul_of_nonneg_left hAZ (Nat.cast_nonneg (α:=ℝ) N)]
  · rw [B,←mul_div_assoc _ 2,div_le_iff₀ (exp_pos _)]
    linarith only [mul_le_mul_of_nonneg_left hBU (Nat.cast_nonneg (α:=ℝ) N)]
end TFinite
namespace TFlex
open SpectralChen.Intervals.Rows hiding Bounds Fits
open SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.SignedStep
open SpectralChen.Lanes (outerList view shift_time val antiCheck)
open SignedReflection.Packets.FinitePrime (Base)
open SignedReflection.Reciprocal.S09 (Row ordinaryReading)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open SignedReflection.Targets
open Real Finset
open scoped Classical
open SpectralChen.Intervals.Rows.Quadratic.Local
open TFinite (weight average data observe support lattice prime_reading tS tDebit t_active cost)
open SpectralChen.Lanes
variable {r : Row} {z : OpeningGroup} {N H' : ℕ}
set_option maxHeartbeats 5000000 in
theorem ordinary_book_precise {L c d : ℝ} {i j : ℕ} (G : GRH) (he : Even N) (hn : 4 ≤ N) (hk : z.K ∣ 32)
    (hr : Entry r z) (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128)
    (hl : L ≤ log N) (hz : 0.089*log N ≤ (r.iz:ℝ)/128)
    (hprice : 2.4125*(z.H:ℝ)+2.3 ≤ H') (h : Fact N r z H')
    (h₁ : 0 < L) (hi : (i:ℝ) ≤ 0.089*L) (hj : (j:ℝ) ≤ 0.16*L)
    (hai : 1/L ≤ 0.089) (hbj : 2/L ≤ 0.16)
    (hc : 0 < c) (hd : 0 < d)
    (hz' : (4/(c*7.38))*L^1 ≤ 2.718^i) (hu' : (8/(d*7.38))*L^2 ≤ 2.718^j) :
    let b := B .first N (exp (r.iz/128))
    b*(1 - val (minus r z H')) ≤ TFinite.tS N (exp (r.iz/128)) 1 ∧
    TFinite.tDebit N (exp (r.iz/128)) (exp (r.iy/128))
      ≤ b*(units (debit r z H')/2 + (c+d)) := by
  intro b
  have hh := ordinary_result hr hn he G ha hb hprice h
  have hsum := amount G hn hk hr h hh
  have h₀ : 0 ≤ b := (B_pos hn _ _).le
  have heq : (reading r z H' (r.k z)).2 ≤ val (minus r z H') := by
    rw [minus,fetch_lane,reading,view_at _ _ (show r.k z < z.n from h.fits)]
    exact min_le_right _ _
  constructor
  · apply le_trans _ hh.unmarked
    exact mul_le_mul_of_nonneg_left (by linarith only [heq]) h₀
  · rw [TFinite.tDebit,TFinite.t_active]
    unfold b
    linarith only [hsum,TFinite.flexCost hh.geo h₁ hl hz hi hj hai hbj hc hd hz' hu']
set_option maxHeartbeats 5000000 in
theorem ordinary_book_light (G : GRH) (he : Even N) (hn : 4 ≤ N) (hk : z.K ∣ 32)
    (hr : Entry r z) (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128)
    (hl : 135 ≤ log N) (hz : 0.089*log N ≤ (r.iz:ℝ)/128)
    (hprice : 2.4125*(z.H:ℝ)+2.3 ≤ H') (h : Fact N r z H') :
    let b := B .first N (exp (r.iz/128))
    b*(1 - val (minus r z H')) ≤ TFinite.tS N (exp (r.iz/128)) 1 ∧
    TFinite.tDebit N (exp (r.iz/128)) (exp (r.iy/128))
      ≤ b*(units (debit r z H')/2 + 0.00050) := by
  rw [show (0.00050:ℝ) = 0.00048+0.00002 by norm_num]
  apply ordinary_book_precise (i:=12) (j:=21) G he hn hk hr ha hb hl hz hprice h <;> norm_num
set_option maxHeartbeats 5000000 in
theorem ordinary_book_lean (G : GRH) (he : Even N) (hn : 4 ≤ N) (hk : z.K ∣ 32)
    (hr : Entry r z) (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128)
    (hl : 158 ≤ log N) (hz : 0.089*log N ≤ (r.iz:ℝ)/128)
    (hprice : 2.4125*(z.H:ℝ)+2.3 ≤ H') (h : Fact N r z H') :
    let b := B .first N (exp (r.iz/128))
    b*(1 - val (minus r z H')) ≤ TFinite.tS N (exp (r.iz/128)) 1 ∧
    TFinite.tDebit N (exp (r.iz/128)) (exp (r.iy/128))
      ≤ b*(units (debit r z H')/2 + 0.00008) := by
  rw [show (0.00008:ℝ) = 0.000079+0.000001 by norm_num]
  apply ordinary_book_precise (i:=14) (j:=25) G he hn hk hr ha hb hl hz hprice h <;> norm_num
end TFlex
end Packets.HalfLine
namespace Reciprocal.S09
namespace Finer
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos B B_pos)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open Real Targets SpectralChen.Intervals
open ChenTent.Late.Edge (feeAt feeAt_pos priceCode)
open scoped Classical
variable {r : Row} {z : OpeningGroup} {N t : ℕ} {ξ : ℝ} {c : Cell}
open SignedReflection.Packets.HalfLine
open TFinite (tS tDebit tNet_to_count)
open Near (Item tr reaches reaches_spec)
section
variable {L R : ℕ} {b : Bool}
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
lemma scene_of_shape (e : Entry r (normal z)) (hs : Finer.shape b z r t L R = true)
    (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128) :
    ∃ c, Scene b N c ((t:ℝ)/z.K) ∧ c.Z = (r.iz:ℝ)/128 ∧ c.Y = (r.iy:ℝ)/128 := by
  unfold Finer.shape at hs
  obtain ⟨_,_,_,_,_,ha,hlim,hz,hz₂,hy,hY,hx,hX,htop,hsmall,hhigh⟩ := of_decide_eq_true hs
  have ha' : (111:ℝ)*128 ≤ r.lo := by exact_mod_cast ha
  have hlim' : (r.hi:ℝ) ≤ 150*128 := by exact_mod_cast hlim
  have hz' : (91:ℝ)*r.hi ≤ 1000*r.iz := by exact_mod_cast hz
  have hz₂' : (1000:ℝ)*r.iz ≤ 92*r.lo := by exact_mod_cast hz₂
  have hy' : (r.hi:ℝ)+6 ≤ 3*r.iy := by exact_mod_cast hy
  have hY' : (20:ℝ)*r.iy ≤ 7*r.lo := by exact_mod_cast hY
  have hx' : (63:ℝ)*r.hi*z.K ≤ 500*128*t := by exact_mod_cast hx
  have hX' : (5:ℝ)*128*t ≤ (r.lo:ℝ)*z.K := by exact_mod_cast hX
  unfold Row.left at hl
  have hL : 111 ≤ log N := by linarith only [ha',hl]
  have hk : (0:ℝ) < z.K := Nat.cast_pos.mpr e.hk
  let c : Cell := ⟨(r.iz:ℝ)/128,(r.iy:ℝ)/128,log N,1/64,by norm_num,by linarith only [hL],
    by linarith only [hl,hu,e.zmax,hy',hL]⟩
  refine ⟨c,⟨hL,by linarith only [hlim',hu],rfl,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl,rfl⟩
  · change 0.091 * log N ≤ (r.iz:ℝ)/128; linarith only [hz',hu]
  · change (r.iz:ℝ)/128 ≤ 0.092 * log N; linarith only [hl,hz₂']
  · change log N / 3 ≤ (r.iy:ℝ)/128 - 1/64; linarith only [hy',hu]
  · change (r.iy:ℝ)/128 ≤ 0.35 * log N; linarith only [hY',hl]
  · rw [le_div_iff₀ hk]; linarith only [hx',mul_le_mul_of_nonneg_right hu hk.le]
  · rw [div_le_iff₀ hk]; linarith only [hX',mul_le_mul_of_nonneg_right hl hk.le]
  · rw [le_div_iff₀ hk]
    exact_mod_cast htop
  · intro h
    have hh : (r.hi:ℝ) ≤ 124*128 := by exact_mod_cast hsmall h
    linarith only [hu,hh]
  · intro h
    have hh : (136:ℝ)*128 ≤ r.lo := by exact_mod_cast hhigh h
    linarith only [hl,hh]
lemma scene_win (d : Scene b N c ξ) : 1 ≤ c.z ∧ c.z ≤ c.y ∧ (N:ℝ) ≤ c.z*c.y^3 := by
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr (by have := ChenTent.Late.Core.Chord.large_nat (N:=N) (by linarith only [d.large]); omega)
  unfold Cell.z Cell.y
  have hZ : 0 ≤ c.Z := by linarith only [d.large,d.start]
  refine ⟨one_le_exp_iff.mpr hZ,exp_le_exp.mpr c.zy,?_⟩
  rw [← Real.exp_nat_mul,← exp_add,← log_le_iff_le_exp hp]
  norm_num
  linarith only [hZ,d.floor,d.width]
lemma factors (h : accepts z L R = true) :
    z.K ∣ 32 ∧ 1.301 ≤ val z.W ∧ z.d = 256 ∧ 0 < z.H := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hk,hw,hd,hm⟩ := h.1.1.1.1.1.1
  have hw' : (1301:ℝ)*S ≤ 1000*z.W := by exact_mod_cast hw
  have hS := SpectralChen.Lanes.positive
  refine ⟨hk,?_,hd,hm⟩
  · rw [val,le_div_iff₀ hS]; linarith only [hw']
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
lemma verified_inputs (G : GRH) (hreg : Adequate b N z) (h : accepts z L R = true)
    (hc : rowCheck z L R b (r,t) = true)
    (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128) :
    Entry r (normal z) ∧ TFlex.Fact N r (normal z) (height z) ∧ ∃ c, Scene b N c ((t:ℝ)/z.K) ∧
      c.Z = (r.iz:ℝ)/128 ∧ c.Y = (r.iy:ℝ)/128 ∧
      val (TFlex.minus r z (height z)) + units (TFlex.debit r z (height z))/2 +
        Cell.tTripleWeight N c.z c.y / B .first N c.z ≤ (limitCost b:ℝ)/10000000 := by
  obtain ⟨hk,hs,hd,hm⟩ := factors h
  simp only [rowCheck,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨he,hf⟩,hp⟩,hq⟩,hi⟩,hb⟩ := hc
  have e := entry_of he
  obtain ⟨c,d,hZ,hY⟩ := scene_of_shape e hf hl hu
  have hn : 4 ≤ N := by have := ChenTent.Late.Core.Chord.large_nat (N:=N) (by linarith only [d.large]); omega
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := of_decide_eq_true hf
  simp only [accepts,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨_,hnorm⟩,hv⟩,hcert⟩,hval⟩,ha⟩,ha'⟩ := h
  have htab := (Bool.and_eq_true _ _ |>.mp hcert).1
  refine ⟨e,TFlex.verified_fact (z:=normal z) G (height_upper hm) hnorm htab hval ha h₁ hp hk e h₃ h₄ hi,c,d,hZ,hY,?_⟩
  have hx := adjusted G e hv hcert hk hd ha' h₂ hq h₄ hn hl hu d hY hs hreg
  rw [hZ] at hx
  apply (add_le_add le_rfl hx).trans
  exact cost (H:=z.H) (K:=z.K) e.hk h₅ hb
end
section
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
theorem claim_book {L R : ℕ} {b : Bool} {xs : List Item}
    (h : validBook z L R b xs = true) (he : Even N) (hreg : Adequate b N z)
    (hl : (z.lo:ℝ) ≤ log N) (hu : log N < (z.H:ℝ)) :
    claim b N := by
  simp only [validBook,Bool.and_eq_true] at h
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := h
  obtain ⟨⟨r,t⟩,hi,ha,hb⟩ := reaches_spec (x:=log N) h₂
    (by push_cast; linarith only [hl]) (by push_cast; linarith only [hu])
  obtain ⟨e,hf,c,d,hz,hy,hcost⟩ :=
    verified_inputs ChenTent.lines hreg h₁ (List.all_eq_true.mp h₃ (r,t) hi) ha hb
  have hn : 4 ≤ N := by have := ChenTent.Late.Core.Chord.large_nat (N:=N) (by linarith only [d.large]); omega
  have hZ : 0.089*log N ≤ (r.iz:ℝ)/128 := by linarith only [d.start,d.large,hz]
  cases b
  · obtain ⟨hp,hd⟩ := TFlex.ordinary_book_v2_111 (z:=normal z) ChenTent.lines he hn (factors h₁).1 e ha hb
      (by linarith only [d.large]) hZ (height_lower z) hf
    change B .first N (exp (r.iz/128)) * (1 - val (TFlex.minus r z (height z))) ≤ _ at hp
    have hz' : c.z = exp (r.iz/128) := congrArg exp hz
    have hy' : c.y = exp (r.iy/128) := congrArg exp hy
    change tDebit N (exp (r.iz/128)) (exp (r.iy/128)) ≤ B .first N (exp (r.iz/128)) * (units (TFlex.debit r z (height z))/2 + _) at hd
    rw [←hz'] at hp hd
    rw [←hy'] at hd
    have hB := B_pos hn Rows.Window.first c.z
    have hh := mul_le_mul_of_nonneg_right hcost hB.le
    rw [add_mul,div_mul_cancel₀ _ hB.ne'] at hh
    have hc := tNet_to_count hn (scene_win d)
    change 0 < ChenMiddle.count N
    by_contra! hx
    have hzero : ChenMiddle.count N = 0 := by omega
    rw [hzero,Nat.cast_zero,zero_mul] at hc
    norm_num [limitCost] at hh
    linarith only [hh,hp,hd,hc,hB]
  · obtain ⟨hp,hd⟩ := TFlex.ordinary_book_v2_135 (z:=normal z) ChenTent.lines he hn (factors h₁).1 e ha hb
      (by linarith only [d.high rfl]) hZ (height_lower z) hf
    change B .first N (exp (r.iz/128)) * (1 - val (TFlex.minus r z (height z))) ≤ _ at hp
    have hz' : c.z = exp (r.iz/128) := congrArg exp hz
    have hy' : c.y = exp (r.iy/128) := congrArg exp hy
    change tDebit N (exp (r.iz/128)) (exp (r.iy/128)) ≤ B .first N (exp (r.iz/128)) * (units (TFlex.debit r z (height z))/2 + _) at hd
    rw [←hz'] at hp hd
    rw [←hy'] at hd
    have hB := B_pos hn Rows.Window.first c.z
    have hh := mul_le_mul_of_nonneg_right hcost hB.le
    rw [add_mul,div_mul_cancel₀ _ hB.ne'] at hh
    apply lower hn d
    apply le_trans _ (TFinite.tNet_to_count_cut6931 hn (scene_win d))
    linarith only [hh,hp,hd]
end
end Finer
namespace Inset
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos B B_pos)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open Real Targets SpectralChen.Intervals
open scoped Classical
variable {r : Row} {z : OpeningGroup} {N t : ℕ} {ξ : ℝ} {c : Cell}
open SignedReflection.Packets.HalfLine
open TFinite (tS tDebit tNet_to_count)
open Near (Item tr reaches reaches_spec)
section
variable {L R : ℕ} {b : Bool}
set_option maxHeartbeats 5000000 in
lemma scene_of_shape (e : Entry r z) (hs : Inset.shape b z r t L R = true)
    (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128) :
    ∃ c, Scene b N c ((t:ℝ)/z.K) ∧ c.Z = (r.iz:ℝ)/128 ∧ c.Y = (r.iy:ℝ)/128 := by
  unfold Inset.shape at hs
  obtain ⟨_,_,_,_,_,ha,hlim,hz,hz₂,hy,hY,hx,hX,htop,hsmall,hhigh⟩ := of_decide_eq_true hs
  have ha' : (124:ℝ)*128 ≤ r.lo := by exact_mod_cast ha
  have hlim' : (r.hi:ℝ) ≤ 162*128 := by exact_mod_cast hlim
  have hz' : (89:ℝ)*r.hi ≤ 1000*r.iz := by exact_mod_cast hz
  have hz₂' : (100:ℝ)*r.iz ≤ 9*r.lo := by exact_mod_cast hz₂
  have hy' : (r.hi:ℝ)+6 ≤ 3*r.iy := by exact_mod_cast hy
  have hY' : (20:ℝ)*r.iy ≤ 7*r.lo := by exact_mod_cast hY
  have hx' : (63:ℝ)*r.hi*z.K ≤ 500*128*t := by exact_mod_cast hx
  have hX' : (5:ℝ)*128*t ≤ (r.lo:ℝ)*z.K := by exact_mod_cast hX
  unfold Row.left at hl
  have hL : 124 ≤ log N := by linarith only [ha',hl]
  have hk : (0:ℝ) < z.K := Nat.cast_pos.mpr e.hk
  let c : Cell := ⟨(r.iz:ℝ)/128,(r.iy:ℝ)/128,log N,1/64,by norm_num,by linarith only [hL],
    by linarith only [hl,hu,e.zmax,hy',hL]⟩
  refine ⟨c,⟨hL,by linarith only [hlim',hu],rfl,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl,rfl⟩
  · change 0.089 * log N ≤ (r.iz:ℝ)/128; linarith only [hz',hu]
  · change (r.iz:ℝ)/128 ≤ 0.09 * log N; linarith only [hl,hz₂']
  · change log N / 3 ≤ (r.iy:ℝ)/128 - 1/64; linarith only [hy',hu]
  · change (r.iy:ℝ)/128 ≤ 0.35 * log N; linarith only [hY',hl]
  · rw [le_div_iff₀ hk]; linarith only [hx',mul_le_mul_of_nonneg_right hu hk.le]
  · rw [div_le_iff₀ hk]; linarith only [hX',mul_le_mul_of_nonneg_right hl hk.le]
  · rw [le_div_iff₀ hk]
    exact_mod_cast htop
  · intro h
    have hh : (r.hi:ℝ) ≤ 135*128 := by exact_mod_cast hsmall h
    linarith only [hu,hh]
  · intro h
    have hh : (150:ℝ)*128 ≤ r.lo := by exact_mod_cast hhigh h
    linarith only [hl,hh]
lemma scene_win (d : Scene b N c ξ) : 1 ≤ c.z ∧ c.z ≤ c.y ∧ (N:ℝ) ≤ c.z*c.y^3 := by
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr (by have := ChenTent.Late.Core.Chord.large_nat (N:=N) (by linarith only [d.large]); omega)
  unfold Cell.z Cell.y
  have hZ : 0 ≤ c.Z := by linarith only [d.large,d.start]
  refine ⟨one_le_exp_iff.mpr hZ,exp_le_exp.mpr c.zy,?_⟩
  rw [← Real.exp_nat_mul,← exp_add,← log_le_iff_le_exp hp]
  norm_num
  linarith only [hZ,d.floor,d.width]
lemma factors (h : accepts z L R = true) :
    z.K ∣ 32 ∧ 1.4 ≤ val z.W ∧ 0 < z.H := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hk,hw,hm⟩ := h.1.1.1.1.1
  have hw' : (14:ℝ)*S ≤ 10*z.W := by exact_mod_cast hw
  have hS := SpectralChen.Lanes.positive
  refine ⟨hk,?_,hm⟩
  · rw [val,le_div_iff₀ hS]; linarith only [hw']
set_option maxHeartbeats 5000000 in
lemma verified_inputs (G : GRH) (hreg : Adequate b N z) (h : accepts z L R = true)
    (hc : rowCheck z L R b (r,t) = true)
    (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128) :
    Entry r z ∧ TFlex.Fact N r z (height z) ∧ ∃ c, Scene b N c ((t:ℝ)/z.K) ∧
      c.Z = (r.iz:ℝ)/128 ∧ c.Y = (r.iy:ℝ)/128 ∧
      val (TFlex.minus r z (height z)) + units (TFlex.debit r z (height z))/2 +
        Cell.tTripleWeight N c.z c.y / B .first N c.z ≤ (limitCost b:ℝ)/10000000 := by
  obtain ⟨hk,hs,hm⟩ := factors h
  simp only [rowCheck,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨he,hf⟩,hp⟩,hq⟩,hi⟩,hb⟩ := hc
  have e := entry_of he
  obtain ⟨c,d,hZ,hY⟩ := scene_of_shape e hf hl hu
  have hn : 4 ≤ N := by have := ChenTent.Late.Core.Chord.large_nat (N:=N) (by linarith only [d.large]); omega
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := of_decide_eq_true hf
  simp only [accepts,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨_,hv⟩,hcert⟩,hval⟩,ha⟩,ha'⟩ := h
  have htab := (Bool.and_eq_true _ _ |>.mp hcert).1
  refine ⟨e,TFlex.verified_fact G (height_upper hm) hv htab hval ha h₁ hp hk e h₃ h₄ hi,c,d,hZ,hY,?_⟩
  have hx := adjusted G e hv hcert hk ha' h₂ hq h₄ hn hl hu d hY hs hreg
  rw [hZ] at hx
  apply (add_le_add le_rfl hx).trans
  exact cost e.hk h₅ hb
end
section
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
theorem claim_book {L R : ℕ} {b : Bool} {xs : List Item}
    (h : validBook z L R b xs = true) (he : Even N) (hreg : Adequate b N z)
    (hl : (z.lo:ℝ) ≤ log N) (hu : log N < (z.H:ℝ)) :
    claim b N := by
  simp only [validBook,Bool.and_eq_true] at h
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := h
  obtain ⟨⟨r,t⟩,hi,ha,hb⟩ := reaches_spec (x:=log N) h₂
    (by push_cast; linarith only [hl]) (by push_cast; linarith only [hu])
  obtain ⟨e,hf,c,d,hz,hy,hcost⟩ :=
    verified_inputs ChenTent.lines hreg h₁ (List.all_eq_true.mp h₃ (r,t) hi) ha hb
  have hn : 4 ≤ N := by have := ChenTent.Late.Core.Chord.large_nat (N:=N) (by linarith only [d.large]); omega
  have hZ : 0.089*log N ≤ (r.iz:ℝ)/128 := d.start.trans_eq hz
  cases b
  · obtain ⟨hp,hd⟩ := TFlex.ordinary_book_v2_120 ChenTent.lines he hn (factors h₁).1 e ha hb
      (by linarith only [d.large]) hZ (height_lower z) hf
    have hz' : c.z = exp (r.iz/128) := congrArg exp hz
    have hy' : c.y = exp (r.iy/128) := congrArg exp hy
    rw [←hz'] at hp hd
    rw [←hy'] at hd
    have hB := B_pos hn Rows.Window.first c.z
    have hh := mul_le_mul_of_nonneg_right hcost hB.le
    rw [add_mul,div_mul_cancel₀ _ hB.ne'] at hh
    have hc := tNet_to_count hn (scene_win d)
    change 0 < ChenMiddle.count N
    by_contra! hx
    have hzero : ChenMiddle.count N = 0 := by omega
    rw [hzero,Nat.cast_zero,zero_mul] at hc
    norm_num [limitCost] at hh
    linarith only [hh,hp,hd,hc,hB]
  · obtain ⟨hp,hd⟩ := TFlex.ordinary_book_v2_150 ChenTent.lines he hn (factors h₁).1 e ha hb
      (d.high rfl) hZ (height_lower z) hf
    have hz' : c.z = exp (r.iz/128) := congrArg exp hz
    have hy' : c.y = exp (r.iy/128) := congrArg exp hy
    rw [←hz'] at hp hd
    rw [←hy'] at hd
    have hB := B_pos hn Rows.Window.first c.z
    have hh := mul_le_mul_of_nonneg_right hcost hB.le
    rw [add_mul,div_mul_cancel₀ _ hB.ne'] at hh
    apply lower hn d
    apply le_trans _ (tNet_to_count hn (scene_win d))
    linarith only [hh,hp,hd]
end
end Inset
namespace Deep
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos B B_pos)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open Real Targets SpectralChen.Intervals
open scoped Classical
variable {r : Row} {z : OpeningGroup} {N t : ℕ} {ξ : ℝ} {c : Cell}
open SignedReflection.Packets.HalfLine
open TFinite (tS tDebit tNet_to_count)
open Near (Item tr reaches reaches_spec)
section
variable {L R : ℕ} {b : Bool}
set_option maxHeartbeats 5000000 in
lemma scene_of_shape (e : Entry r z) (hs : Deep.shape z r t L R = true)
    (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128) :
    ∃ c, Scene N c ((t:ℝ)/z.K) ∧ c.Z = (r.iz:ℝ)/128 ∧ c.Y = (r.iy:ℝ)/128 := by
  unfold Deep.shape at hs
  obtain ⟨_,_,_,_,_,ha,hlim,hz,hz₂,hy,hY,hx,hX⟩ := of_decide_eq_true hs
  have ha' : (135:ℝ)*128 ≤ r.lo := by exact_mod_cast ha
  have hlim' : (r.hi:ℝ) ≤ 180*128 := by exact_mod_cast hlim
  have hz' : (89:ℝ)*r.hi ≤ 1000*r.iz := by exact_mod_cast hz
  have hz₂' : (100:ℝ)*r.iz ≤ 9*r.lo := by exact_mod_cast hz₂
  have hy' : (r.hi:ℝ)+6 ≤ 3*r.iy := by exact_mod_cast hy
  have hY' : (20:ℝ)*r.iy ≤ 7*r.lo := by exact_mod_cast hY
  have hx' : (63:ℝ)*r.hi*z.K ≤ 500*128*t := by exact_mod_cast hx
  have hX' : (5:ℝ)*128*t ≤ (r.lo:ℝ)*z.K := by exact_mod_cast hX
  unfold Row.left at hl
  have hL : 135 ≤ log N := by linarith only [ha',hl]
  have hk : (0:ℝ) < z.K := Nat.cast_pos.mpr e.hk
  let c : Cell := ⟨(r.iz:ℝ)/128,(r.iy:ℝ)/128,log N,1/64,by norm_num,by linarith only [hL],
    by linarith only [hl,hu,e.zmax,hy',hL]⟩
  refine ⟨c,⟨hL,by linarith only [hlim',hu],rfl,rfl,?_,?_,?_,?_,?_,?_⟩,rfl,rfl⟩
  · change 0.089 * log N ≤ (r.iz:ℝ)/128; linarith only [hz',hu]
  · change (r.iz:ℝ)/128 ≤ 0.09 * log N; linarith only [hl,hz₂']
  · change log N / 3 ≤ (r.iy:ℝ)/128 - 1/64; linarith only [hy',hu]
  · change (r.iy:ℝ)/128 ≤ 0.35 * log N; linarith only [hY',hl]
  · rw [le_div_iff₀ hk]; linarith only [hx',mul_le_mul_of_nonneg_right hu hk.le]
  · rw [div_le_iff₀ hk]; linarith only [hX',mul_le_mul_of_nonneg_right hl hk.le]
lemma scene_win (d : Scene N c ξ) : 1 ≤ c.z ∧ c.z ≤ c.y ∧ (N:ℝ) ≤ c.z*c.y^3 := by
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr (by have := ChenTent.Late.Core.Chord.large_nat (N:=N) (by linarith only [d.large]); omega)
  unfold Cell.z Cell.y
  have hZ : 0 ≤ c.Z := by linarith only [d.large,d.start]
  refine ⟨one_le_exp_iff.mpr hZ,exp_le_exp.mpr c.zy,?_⟩
  rw [← Real.exp_nat_mul,← exp_add,← log_le_iff_le_exp hp]
  norm_num
  linarith only [hZ,d.floor,d.width]
lemma factors (h : accepts z L R = true) :
    z.K ∣ 32 ∧ 1.4 ≤ val z.W ∧ 0 < z.H := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hk,hw,hm⟩ := h.1.1.1.1.1
  have hw' : (14:ℝ)*S ≤ 10*z.W := by exact_mod_cast hw
  have hS := SpectralChen.Lanes.positive
  refine ⟨hk,?_,hm⟩
  · rw [val,le_div_iff₀ hS]; linarith only [hw']
set_option maxHeartbeats 5000000 in
lemma verified_inputs (G : GRH) (hreg : Adequate N z) (h : accepts z L R = true)
    (hc : rowCheck z L R b (r,t) = true)
    (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128) :
    Entry r z ∧ TFlex.Fact N r z (height z) ∧ ∃ c, Scene N c ((t:ℝ)/z.K) ∧
      c.Z = (r.iz:ℝ)/128 ∧ c.Y = (r.iy:ℝ)/128 ∧
      val (TFlex.minus r z (height z)) + units (TFlex.debit r z (height z))/2 +
        Cell.tTripleWeight N c.z c.y / B .first N c.z ≤ (limitCost b:ℝ)/10000000 := by
  obtain ⟨hk,hs,hm⟩ := factors h
  simp only [rowCheck,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨he,hf⟩,hp⟩,hq⟩,hi⟩,hb⟩ := hc
  have e := entry_of he
  obtain ⟨c,d,hZ,hY⟩ := scene_of_shape e hf hl hu
  have hn : 4 ≤ N := by have := ChenTent.Late.Core.Chord.large_nat (N:=N) (by linarith only [d.large]); omega
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := of_decide_eq_true hf
  simp only [accepts,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨_,hv⟩,hcert⟩,hval⟩,ha⟩,ha'⟩ := h
  have htab := (Bool.and_eq_true _ _ |>.mp hcert).1
  refine ⟨e,TFlex.verified_fact G (height_upper hm) hv htab hval ha h₁ hp hk e h₃ h₄ hi,c,d,hZ,hY,?_⟩
  have hx := adjusted G e hv hcert hk ha' h₂ hq h₄ hn hl hu d hY hs hreg
  rw [hZ] at hx
  apply (add_le_add le_rfl hx).trans
  exact cost e.hk h₅ hb
end
section
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
theorem claim_book {L R : ℕ} {b : Bool} {xs : List Item}
    (h : validBook z L R b xs = true) (he : Even N) (hreg : Adequate N z) (hhigh : b = true → 158 ≤ log N)
    (hl : (z.lo:ℝ) ≤ log N) (hu : log N < (z.H:ℝ)) :
    claim b N := by
  simp only [validBook,Bool.and_eq_true] at h
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := h
  obtain ⟨⟨r,t⟩,hi,ha,hb⟩ := reaches_spec (x:=log N) h₂
    (by push_cast; linarith only [hl]) (by push_cast; linarith only [hu])
  obtain ⟨e,hf,c,d,hz,hy,hcost⟩ :=
    verified_inputs ChenTent.lines hreg h₁ (List.all_eq_true.mp h₃ (r,t) hi) ha hb
  have hn : 4 ≤ N := by have := ChenTent.Late.Core.Chord.large_nat (N:=N) (by linarith only [d.large]); omega
  have hZ : 0.089*log N ≤ (r.iz:ℝ)/128 := d.start.trans_eq hz
  cases b
  · obtain ⟨hp,hd⟩ := TFlex.ordinary_book_light ChenTent.lines he hn (factors h₁).1 e ha hb
      (by linarith only [d.large]) hZ (height_lower z) hf
    have hz' : c.z = exp (r.iz/128) := congrArg exp hz
    have hy' : c.y = exp (r.iy/128) := congrArg exp hy
    rw [←hz'] at hp hd
    rw [←hy'] at hd
    have hB := B_pos hn Rows.Window.first c.z
    have hh := mul_le_mul_of_nonneg_right hcost hB.le
    rw [add_mul,div_mul_cancel₀ _ hB.ne'] at hh
    have hc := tNet_to_count hn (scene_win d)
    change 0 < ChenMiddle.count N
    by_contra! hx
    have hzero : ChenMiddle.count N = 0 := by omega
    rw [hzero,Nat.cast_zero,zero_mul] at hc
    norm_num [limitCost] at hh
    linarith only [hh,hp,hd,hc,hB]
  · obtain ⟨hp,hd⟩ := TFlex.ordinary_book_lean ChenTent.lines he hn (factors h₁).1 e ha hb
      (hhigh rfl) hZ (height_lower z) hf
    have hz' : c.z = exp (r.iz/128) := congrArg exp hz
    have hy' : c.y = exp (r.iy/128) := congrArg exp hy
    rw [←hz'] at hp hd
    rw [←hy'] at hd
    have hB := B_pos hn Rows.Window.first c.z
    have hh := mul_le_mul_of_nonneg_right hcost hB.le
    rw [add_mul,div_mul_cancel₀ _ hB.ne'] at hh
    apply lower hn d
    apply le_trans _ (tNet_to_count hn (scene_win d))
    linarith only [hh,hp,hd]
end
end Deep
namespace Core
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos B B_pos)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open Real Targets SpectralChen.Intervals
open scoped Classical
variable {r : Row} {z : OpeningGroup} {N t : ℕ} {ξ : ℝ} {c : Cell}
open SignedReflection.Packets.HalfLine
open TFinite (tS tDebit tNet_to_count)
open Near (Item tr reaches reaches_spec)
section
variable {L R : ℕ} {b : Bool}
set_option maxHeartbeats 5000000 in
lemma scene_of_shape (e : Entry r z) (hs : Core.shape z r t L R = true)
    (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128) :
    ∃ c, Scene N c ((t:ℝ)/z.K) ∧ c.Z = (r.iz:ℝ)/128 ∧ c.Y = (r.iy:ℝ)/128 := by
  unfold Core.shape at hs
  obtain ⟨_,_,_,_,_,ha,hlim,hz,hz₂,hy,hY,hx,hX⟩ := of_decide_eq_true hs
  have ha' : (150:ℝ)*128 ≤ r.lo := by exact_mod_cast ha
  have hlim' : (r.hi:ℝ) ≤ 190*128 := by exact_mod_cast hlim
  have hz' : (89:ℝ)*r.hi ≤ 1000*r.iz := by exact_mod_cast hz
  have hz₂' : (100:ℝ)*r.iz ≤ 9*r.lo := by exact_mod_cast hz₂
  have hy' : (r.hi:ℝ)+6 ≤ 3*r.iy := by exact_mod_cast hy
  have hY' : (20:ℝ)*r.iy ≤ 7*r.lo := by exact_mod_cast hY
  have hx' : (3:ℝ)*r.hi*z.K ≤ 25*128*t := by exact_mod_cast hx
  have hX' : (5:ℝ)*128*t ≤ (r.lo:ℝ)*z.K := by exact_mod_cast hX
  unfold Row.left at hl
  have hL : 150 ≤ log N := by linarith only [ha',hl]
  have hk : (0:ℝ) < z.K := Nat.cast_pos.mpr e.hk
  let c : Cell := ⟨(r.iz:ℝ)/128,(r.iy:ℝ)/128,log N,1/64,by norm_num,by linarith only [hL],
    by linarith only [hl,hu,e.zmax,hy',hL]⟩
  refine ⟨c,⟨hL,by linarith only [hlim',hu],rfl,rfl,?_,?_,?_,?_,?_,?_⟩,rfl,rfl⟩
  · change 0.089 * log N ≤ (r.iz:ℝ)/128; linarith only [hz',hu]
  · change (r.iz:ℝ)/128 ≤ 0.09 * log N; linarith only [hl,hz₂']
  · change log N / 3 ≤ (r.iy:ℝ)/128 - 1/64; linarith only [hy',hu]
  · change (r.iy:ℝ)/128 ≤ 0.35 * log N; linarith only [hY',hl]
  · rw [le_div_iff₀ hk]; linarith only [hx',mul_le_mul_of_nonneg_right hu hk.le]
  · rw [div_le_iff₀ hk]; linarith only [hX',mul_le_mul_of_nonneg_right hl hk.le]
lemma scene_win (d : Scene N c ξ) : 1 ≤ c.z ∧ c.z ≤ c.y ∧ (N:ℝ) ≤ c.z*c.y^3 := by
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr (by have := ChenTent.Late.Core.large_nat d.large; omega)
  unfold Cell.z Cell.y
  have hZ : 0 ≤ c.Z := by linarith only [d.large,d.start]
  refine ⟨one_le_exp_iff.mpr hZ,exp_le_exp.mpr c.zy,?_⟩
  rw [← Real.exp_nat_mul,← exp_add,← log_le_iff_le_exp hp]
  norm_num
  linarith only [hZ,d.floor,d.width]
lemma factors (h : accepts z L R = true) :
    z.K ∣ 32 ∧ 1.4 ≤ val z.W ∧ 0 < z.H := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hk,hw,hm⟩ := h.1.1.1.1.1
  have hw' : (14:ℝ)*S ≤ 10*z.W := by exact_mod_cast hw
  have hS := SpectralChen.Lanes.positive
  refine ⟨hk,?_,hm⟩
  · rw [val,le_div_iff₀ hS]; linarith only [hw']
set_option maxHeartbeats 5000000 in
lemma verified_inputs (G : GRH) (hreg : Adequate N z) (h : accepts z L R = true)
    (hc : rowCheck z L R b (r,t) = true)
    (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128) :
    Entry r z ∧ TSharp.Fact N r z (height z) ∧ ∃ c, Scene N c ((t:ℝ)/z.K) ∧
      c.Z = (r.iz:ℝ)/128 ∧ c.Y = (r.iy:ℝ)/128 ∧
      val (r.minus (zP z)) + units (r.debit (zP z))/2 +
        Cell.tTripleWeight N c.z c.y / B .first N c.z ≤ (limitCost b:ℝ)/10000000 := by
  obtain ⟨hk,hs,hm⟩ := factors h
  simp only [rowCheck,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨he,hf⟩,hp⟩,hq⟩,hi⟩,hb⟩ := hc
  have e := entry_of he
  obtain ⟨c,d,hZ,hY⟩ := scene_of_shape e hf hl hu
  have hn : 4 ≤ N := by have := ChenTent.Late.Core.large_nat d.large; omega
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := of_decide_eq_true hf
  simp only [accepts,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨_,hv⟩,hcert⟩,hval⟩,ha⟩,ha'⟩ := h
  have htab := (Bool.and_eq_true _ _ |>.mp hcert).1
  refine ⟨e,TSharp.verified_fact G (height_upper hm) hv htab hval ha h₁ hp hk e h₃ h₄ hi,c,d,hZ,hY,?_⟩
  have hx := adjusted G e hv hcert hk ha' h₂ hq h₄ hn hl hu d hY hs hreg
  rw [hZ] at hx
  apply (add_le_add le_rfl hx).trans
  exact cost e.hk h₅ hb
end
section
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
theorem claim_book {L R : ℕ} {b : Bool} {xs : List Item}
    (h : validBook z L R b xs = true) (he : Even N) (hreg : Adequate N z) (hhigh : b = true → 170 ≤ log N)
    (hl : (z.lo:ℝ) ≤ log N) (hu : log N < (z.H:ℝ)) :
    claim b N := by
  simp only [validBook,Bool.and_eq_true] at h
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := h
  obtain ⟨⟨r,t⟩,hi,ha,hb⟩ := reaches_spec (x:=log N) h₂
    (by push_cast; linarith only [hl]) (by push_cast; linarith only [hu])
  obtain ⟨e,hf,c,d,hz,hy,hcost⟩ :=
    verified_inputs ChenTent.lines hreg h₁ (List.all_eq_true.mp h₃ (r,t) hi) ha hb
  have hn : 4 ≤ N := by have := ChenTent.Late.Core.large_nat d.large; omega
  have hZ : 0.089*log N ≤ (r.iz:ℝ)/128 := d.start.trans_eq hz
  cases b
  · obtain ⟨hp,hd⟩ := TSharp.ordinary_book_light ChenTent.lines he hn (factors h₁).1 e ha hb
      (by linarith only [d.large]) hZ (height_lower z) hf
    have hz' : c.z = exp (r.iz/128) := congrArg exp hz
    have hy' : c.y = exp (r.iy/128) := congrArg exp hy
    rw [←hz'] at hp hd
    rw [←hy'] at hd
    have hB := B_pos hn Rows.Window.first c.z
    have hh := mul_le_mul_of_nonneg_right hcost hB.le
    rw [add_mul,div_mul_cancel₀ _ hB.ne'] at hh
    have hc := tNet_to_count hn (scene_win d)
    change 0 < ChenMiddle.count N
    by_contra! hx
    have hzero : ChenMiddle.count N = 0 := by omega
    rw [hzero,Nat.cast_zero,zero_mul] at hc
    unfold zP at hh
    norm_num [limitCost] at hh
    linarith only [hh,hp,hd,hc,hB]
  · obtain ⟨hp,hd⟩ := TSharp.ordinary_book_strong ChenTent.lines he hn (factors h₁).1 e ha hb
      (hhigh rfl) hZ (height_lower z) hf
    have hz' : c.z = exp (r.iz/128) := congrArg exp hz
    have hy' : c.y = exp (r.iy/128) := congrArg exp hy
    rw [←hz'] at hp hd
    rw [←hy'] at hd
    have hB := B_pos hn Rows.Window.first c.z
    have hh := mul_le_mul_of_nonneg_right hcost hB.le
    rw [add_mul,div_mul_cancel₀ _ hB.ne'] at hh
    apply lower hn d
    apply le_trans _ (tNet_to_count hn (scene_win d))
    unfold zP at hh
    linarith only [hh,hp,hd]
end
end Core
namespace Triad
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos B B_pos)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open Real Targets SpectralChen.Intervals
open ChenTent.Late.Edge (feeAt feeAt_pos priceCode)
open scoped Classical
variable {r : Row} {z : OpeningGroup} {N t : ℕ} {ξ : ℝ} {c : Cell}
open SignedReflection.Packets.HalfLine
open TFinite (tS tDebit tNet_to_count)
open Near (Item reaches reaches_spec)
section
variable {L R : ℕ} {b : Bool}
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
lemma scene_of_shape (e : Central3.Entry r (normal z)) (hs : Triad.shape b z r t L R = true)
    (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128) :
    ∃ c, Scene b N c ((t:ℝ)/z.K) ∧ c.Z = (r.iz:ℝ)/128 ∧ c.Y = (r.iy:ℝ)/128 := by
  unfold Triad.shape at hs
  obtain ⟨_,_,_,_,_,ha,hlim,hz,hz₂,hy,hY,hx,hX,htop,hsmall,hhigh⟩ := of_decide_eq_true hs
  have ha' : (111:ℝ)*128 ≤ r.lo := by exact_mod_cast ha
  have hlim' : (r.hi:ℝ) ≤ 136*128 := by exact_mod_cast hlim
  have hz' : (91:ℝ)*r.hi ≤ 1000*r.iz := by exact_mod_cast hz
  have hz₂' : (1000:ℝ)*r.iz ≤ 92*r.lo := by exact_mod_cast hz₂
  have hy' : (r.hi:ℝ)+6 ≤ 3*r.iy := by exact_mod_cast hy
  have hY' : (20:ℝ)*r.iy ≤ 7*r.lo := by exact_mod_cast hY
  have hx' : (63:ℝ)*r.hi*z.K ≤ 500*128*t := by exact_mod_cast hx
  have hX' : (5:ℝ)*128*t ≤ (r.lo:ℝ)*z.K := by exact_mod_cast hX
  unfold Row.left at hl
  have hL : 111 ≤ log N := by linarith only [ha',hl]
  have hk : (0:ℝ) < z.K := Nat.cast_pos.mpr e.hk
  let c : Cell := ⟨(r.iz:ℝ)/128,(r.iy:ℝ)/128,log N,1/64,by norm_num,by linarith only [hL],
    by linarith only [hl,hu,e.zmax,hy',hL]⟩
  refine ⟨c,⟨hL,by linarith only [hlim',hu],rfl,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl,rfl⟩
  · change 0.091 * log N ≤ (r.iz:ℝ)/128; linarith only [hz',hu]
  · change (r.iz:ℝ)/128 ≤ 0.092 * log N; linarith only [hl,hz₂']
  · change log N / 3 ≤ (r.iy:ℝ)/128 - 1/64; linarith only [hy',hu]
  · change (r.iy:ℝ)/128 ≤ 0.35 * log N; linarith only [hY',hl]
  · rw [le_div_iff₀ hk]; linarith only [hx',mul_le_mul_of_nonneg_right hu hk.le]
  · rw [div_le_iff₀ hk]; linarith only [hX',mul_le_mul_of_nonneg_right hl hk.le]
  · rw [le_div_iff₀ hk]
    exact_mod_cast htop
  · intro h
    have hh : (r.hi:ℝ) ≤ 124*128 := by exact_mod_cast hsmall h
    linarith only [hu,hh]
  · intro h
    have hh : (116:ℝ)*128 ≤ r.lo := by exact_mod_cast hhigh h
    linarith only [hl,hh]
lemma scene_win (d : Scene b N c ξ) : 1 ≤ c.z ∧ c.z ≤ c.y ∧ (N:ℝ) ≤ c.z*c.y^3 := by
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr (by have := ChenTent.Late.Core.Chord.large_nat (N:=N) (by linarith only [d.large]); omega)
  unfold Cell.z Cell.y
  have hZ : 0 ≤ c.Z := by linarith only [d.large,d.start]
  refine ⟨one_le_exp_iff.mpr hZ,exp_le_exp.mpr c.zy,?_⟩
  rw [← Real.exp_nat_mul,← exp_add,← log_le_iff_le_exp hp]
  norm_num
  linarith only [hZ,d.floor,d.width]
lemma factors (h : accepts z L R = true) :
    z.K ∣ 32 ∧ 1.301 ≤ val z.W ∧ z.d = 256 ∧ 0 < z.H := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hk,hw,hd,hm⟩ := h.1.1.1.1.1.1
  have hw' : (1301:ℝ)*S ≤ 1000*z.W := by exact_mod_cast hw
  have hS := SpectralChen.Lanes.positive
  refine ⟨hk,?_,hd,hm⟩
  · rw [val,le_div_iff₀ hS]; linarith only [hw']
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
lemma verified_inputs (G : GRH) (hreg : Adequate b N z) (h : accepts z L R = true)
    (hc : rowCheck z L R b (r,t) = true)
    (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128) :
    Central3.Entry r (normal z) ∧ TFlex.Fact N r (normal z) (height z) ∧ ∃ c, Scene b N c ((t:ℝ)/z.K) ∧
      c.Z = (r.iz:ℝ)/128 ∧ c.Y = (r.iy:ℝ)/128 ∧
      val (TFlex.minus r z (height z)) + units (TFlex.debit r z (height z))/2 +
        Cell.tTripleWeight N c.z c.y / B .first N c.z ≤ (limitCost b:ℝ)/10000000 := by
  obtain ⟨hk,hs,hd,hm⟩ := factors h
  simp only [rowCheck,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨he,hf⟩,hp⟩,hq⟩,hi⟩,hb⟩ := hc
  have e := Central3.entry_of he
  obtain ⟨c,d,hZ,hY⟩ := scene_of_shape e hf hl hu
  have hn : 4 ≤ N := by have := ChenTent.Late.Core.Chord.large_nat (N:=N) (by linarith only [d.large]); omega
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := of_decide_eq_true hf
  simp only [accepts,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨_,hnorm⟩,hv⟩,hcert⟩,hval⟩,ha⟩,ha'⟩ := h
  have htab := (Bool.and_eq_true _ _ |>.mp hcert).1
  refine ⟨e,TFlex.verified_fact99 (z:=normal z) G (height_upper hm) hnorm htab hval ha h₁ hp hk e h₃ h₄ hi,c,d,hZ,hY,?_⟩
  have hx := adjusted G e hv hcert hk hd ha' h₂ hq h₄ hn hl hu d hY hs hreg
  rw [hZ] at hx
  apply (add_le_add le_rfl hx).trans
  exact cost (H:=z.H) (K:=z.K) e.hk h₅ hb
end
section
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
theorem claim_book {L R : ℕ} {b : Bool} {xs : List Item}
    (h : validBook z L R b xs = true) (he : Even N) (hreg : Adequate b N z)
    (hl : (z.lo:ℝ) ≤ log N) (hu : log N < (z.H:ℝ)) :
    claim b N := by
  simp only [validBook,Bool.and_eq_true] at h
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := h
  obtain ⟨⟨r,t⟩,hi,ha,hb⟩ := reaches_spec (x:=log N) h₂
    (by push_cast; linarith only [hl]) (by push_cast; linarith only [hu])
  obtain ⟨e,hf,c,d,hz,hy,hcost⟩ :=
    verified_inputs ChenTent.lines hreg h₁ (List.all_eq_true.mp h₃ (r,t) hi) ha hb
  have hn : 4 ≤ N := by have := ChenTent.Late.Core.Chord.large_nat (N:=N) (by linarith only [d.large]); omega
  have hgrp : 106 ≤ ((normal z).H:ℝ) :=
    le_trans (by linarith only [d.large] : 106 ≤ log N) (hb.trans e.hi)
  obtain ⟨hp,hd⟩ := TFlex.ordinary_book_v2_99 (z:=normal z) ChenTent.lines he hn
    (factors h₁).1 e hgrp ha hb (height_lower z) hf
  change B .first N (exp (r.iz/128)) * (1 - val (TFlex.minus r z (height z))) ≤ _ at hp
  have hz' : c.z = exp (r.iz/128) := congrArg exp hz
  have hy' : c.y = exp (r.iy/128) := congrArg exp hy
  change tDebit N (exp (r.iz/128)) (exp (r.iy/128)) ≤ B .first N (exp (r.iz/128)) * (units (TFlex.debit r z (height z))/2 + _) at hd
  rw [←hz'] at hp hd
  rw [←hy'] at hd
  have hB := B_pos hn Rows.Window.first c.z
  have hh := mul_le_mul_of_nonneg_right hcost hB.le
  rw [add_mul,div_mul_cancel₀ _ hB.ne'] at hh
  apply lower hn d
  apply le_trans _ (TFinite.tNet_to_count_cut6931 hn (scene_win d))
  linarith only [hh,hp,hd]
end
end Triad
namespace Slim
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos B B_pos)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open Real Targets SpectralChen.Intervals
open scoped Classical
variable {r : Row} {z : OpeningGroup} {N t : ℕ} {ξ : ℝ} {c : Cell}
section
def ratioFee (b : Bool) : ℝ := if b then 1.00089 else 1.00089
def scaler (b : Bool) (N : ℕ) (c : Cell) := if b then scaleLow N c else scaleLow N c
def normal (z : OpeningGroup) : OpeningGroup := { z with G := z.G-824, b := 6*z.b }
def priceCode (b : Bool) (H : ℕ) :=
  if b then ChenTent.Late.Edge12.priceCode H 13 else ChenTent.Late.Edge12.priceCode H 12
def feeAt (b : Bool) (H : ℕ) : ℝ := priceCode b H / 100000
def allowance (b : Bool) : ℝ := (if b then (1279:ℕ) else 1279)/ (1000:ℝ)
lemma feeAt_pos (b : Bool) (H : ℕ) : 0.20 ≤ feeAt b H := by
  cases b
  · simp only [feeAt,priceCode,Bool.false_eq_true,ite_false]
    exact ChenTent.Late.Edge12.feeAt_pos H (j:=12) (by decide)
  · simp only [feeAt,priceCode,ite_true]
    exact ChenTent.Late.Edge12.feeAt_pos H (j:=13) (by decide)
lemma fee_pos (b : Bool) (H : ℕ) : 0 < feeAt b H := lt_of_lt_of_le (by norm_num) (feeAt_pos b H)
variable {b : Bool}
structure Scene (b : Bool) (N : ℕ) (c : Cell) (ξ : ℝ) : Prop where
  large : 106 ≤ log N
  limited : log N ≤ 107
  top : c.b = log N
  width : c.h = 1/96
  start : 0.093 * log N ≤ c.Z
  stop : c.Z ≤ 0.09368 * log N
  zmin : 9.875 ≤ c.Z
  floor : log N/3 ≤ c.Y-c.h
  ceil : c.Y ≤ 0.35 * log N
  early : 0.126 * log N ≤ ξ
  late : ξ ≤ 0.20 * log N
  above : 17 ≤ ξ
  small : b = false → log N ≤ 107 ∧ 279/3000 * log N ≤ c.Z
  high : b = true → 106 ≤ log N ∧ c.Z ≤ 0.094 * log N
namespace Scene
variable (d : Scene b N c ξ)
include d
set_option maxHeartbeats 5000000 in
lemma short_mass (G : GRH) : Fourier.mass (c.short N) ≤ allowance b := by
  have hu : log N / 3 ≤ c.Y := by linarith only [d.floor,d.width]
  cases b
  · simp only [allowance,Bool.false_eq_true,ite_false]
    apply ChenTent.Late.Edge99.short_mass_at G c d.top (by linarith only [d.large]) d.zmin
      (d.small rfl).2 hu (by norm_num) (by norm_num)
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num :
      (0:ℝ) ≤ ((1279:ℕ):ℝ)/1000 - 0.002) 11)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  · simp only [allowance,ite_true]
    apply ChenTent.Late.Edge99.short_mass_at G c d.top (by linarith only [d.large]) d.zmin
      (show 279/3000*log N ≤ c.Z by linarith only [d.start,d.large]) hu (by norm_num) (by norm_num)
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num :
      (0:ℝ) ≤ ((1279:ℕ):ℝ)/1000 - 0.002) 11)
    norm_num [Finset.sum_range_succ,Nat.factorial]
set_option maxHeartbeats 5000000 in
lemma input (G : GRH) {H : ℕ} (hh : log N ≤ H)
    (h7 : b = true → 280/3000 * log N ≤ c.Z) : MidInput c N (P ξ) (scaler b N c) (feeAt b H) := by
  have hL : 99 ≤ log N := by linarith only [d.large]
  have hn : 0 < N := by have := ChenTent.Late.Core.Chord.large_nat_edge (N:=N) (by linarith only [hL]); omega
  have hz : 9.875 ≤ c.Z := d.zmin
  have hcut : 2 ≤ c.z := cut_big hz
  have hξ : 9.875 ≤ ξ := by linarith [d.early]
  have hm : c.Z ≤ ξ := by linarith [d.early,d.stop]
  have hw : ξ ≤ c.Y-c.h := by linarith [d.floor,d.late]
  have hpr : ∀ p, p ∈ P ξ ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp ξ :=
    fun _ => Grid.mem_P_seven hξ
  refine ⟨hn,by linarith,by linarith [d.top],feeAt_pos b H,hcut,hm.trans hw,
    by linarith [d.top,d.floor,d.width],P_seven_nodup ξ,
    fun p hp => ⟨((hpr p).mp hp).1,((hpr p).mp hp).2.1⟩,?_,?_,?_,?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_left (Grid.v_lower G hξ) (log_natCast_nonneg N))
    rw [←mul_div_assoc,le_div_iff₀ (by linarith)]
    linarith only [d.late,hL]
  · cases b
    · exact S09.scaleLow_pos G c hz N
    · exact S09.scaleLow_pos G c hz N
  · rw [mul_comm]
    cases b
    · simp only [feeAt,priceCode,Bool.false_eq_true,ite_false]
      exact ChenTent.Late.Edge12.edge_price G hL (by linarith only [(d.small rfl).1]) hh c
        d.top hz (j:=12) (by decide) (by
          unfold ChenTent.Medium.edge ChenTent.Medium.num
          norm_num
          linarith only [(d.small rfl).2]) d.floor
    · simp only [feeAt,priceCode,ite_true]
      exact ChenTent.Late.Edge12.edge_price G hL (by linarith only [d.limited]) hh c
        d.top hz (j:=13) (by decide) (by
          unfold ChenTent.Medium.edge ChenTent.Medium.num
          norm_num
          linarith only [h7 rfl]) d.floor
  · cases b
    · exact reflected_survivalLow d.top.ge hz (by linarith [d.top,d.width,d.floor,d.start])
        hm hw hcut (hm.trans hw) (P_seven_nodup ξ) (P_seven_nodup c.Z) hpr
        (fun _ => Grid.mem_P_seven hz)
    · exact reflected_survivalLow d.top.ge hz (by linarith [d.top,d.width,d.floor,d.start])
        hm hw hcut (hm.trans hw) (P_seven_nodup ξ) (P_seven_nodup c.Z) hpr
        (fun _ => Grid.mem_P_seven hz)
end Scene
end
section
variable {b : Bool}
section
def ratioCode (b : Bool) : ℕ := if b then 100089 else 100089
lemma m_repr (b : Bool) (H : ℕ) : (priceCode b H:ℝ) = feeAt b H * 100000 := by
  unfold feeAt; ring
lemma ratio_repr (b : Bool) : (ratioCode b:ℝ) = ratioFee b * 100000 := by
  cases b <;> norm_num [ratioFee,ratioCode]
def discount (b : Bool) : ℝ := if b then 0.997312 else 0.997312
lemma discount_nonneg (b : Bool) : 0 ≤ discount b := by cases b <;> norm_num [discount]
lemma gain (d : Scene b N c ξ) : log N - 0.28768 ≤ discount b * c.b := by
  cases b
  · norm_num [discount]
    linarith only [d.top,(d.small rfl).1]
  · norm_num [discount]
    linarith only [d.top,d.limited]
set_option maxHeartbeats 5000000 in
lemma fee_weight {M A : ℝ} (d : Scene b N c ξ) (G : GRH) (hm : 0 ≤ M) (ha : 0 ≤ A) :
    discount b * (scaler b N c * v (P ξ ++ seven) * M * (1+A) / V N c.z) ≤
      ratioFee b*M*c.Z/ξ*(1+A) := by
  have hz : 9.875 ≤ c.Z := d.zmin
  have hξ := d.above
  have hp : 0 ≤ M*c.Z/ξ*(1+A) := by
    have hx : 0 ≤ ξ := by linarith
    have hy : 0 ≤ c.Z := by linarith
    positivity
  cases b
  · apply (mul_le_mul_of_nonneg_left (S09.scaleLow_ratio G c hz hξ hm ha N)
      (discount_nonneg false)).trans
    norm_num [discount,ratioFee]
    simp only [div_eq_mul_inv] at hp ⊢
    linarith only [hp]
  · apply (mul_le_mul_of_nonneg_left (S09.scaleLow_ratio G c hz hξ hm ha N)
      (discount_nonneg true)).trans
    norm_num [discount,ratioFee]
    simp only [div_eq_mul_inv] at hp ⊢
    linarith only [hp]
def Adequate (b : Bool) (_N : ℕ) (z : OpeningGroup) : Prop :=
  val z.m ≤ feeAt b z.H ∧ allowance b ≤ val z.W ∧ 99 ≤ z.H
theorem adequate_low (hn : 100000*z.m ≤ priceCode b z.H*S ∧
    (if b then 1279 else 1279)*S ≤ 1000*z.W ∧ 99 ≤ z.H) :
    Adequate b N z := by
  have he : (100000:ℝ)*z.m ≤ priceCode b z.H*S := by exact_mod_cast hn.1
  have hw : ((if b then (1279:ℕ) else 1279):ℝ)*S ≤ 1000*z.W := by exact_mod_cast hn.2.1
  rw [m_repr] at he
  refine ⟨?_,?_,hn.2.2⟩
  · rw [val,div_le_iff₀ SpectralChen.Lanes.positive]
    linarith only [he]
  · rw [allowance,val,le_div_iff₀ SpectralChen.Lanes.positive]
    cases b <;> norm_num at hw ⊢ <;> linarith only [hw]
namespace Scene
variable (d : Scene b N c ξ)
include d
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
lemma foundation (G : GRH) (e : Central3.Entry r (normal z)) (hl : r.left ≤ log N)
    (hu : log N ≤ (r.hi:ℝ)/128) (hy : c.Y = (r.iy:ℝ)/128) (hS : allowance b ≤ val z.W)
    (hg : (z.G:ℝ)/z.d ≤ (↑(normal z).G:ℝ)/z.d + 3.21875)
    (hm : 0 < val z.m) (hM : Adequate b N z) :
    Central3.Plan c N (P ξ) ξ r.time z.H (val z.W) (z.G/z.d) (val z.m) (feeAt b z.H) := by
  have hL := d.large
  have hξ : 9.875 ≤ ξ := by linarith [d.early]
  have ht : r.time ≤ log N / 2 := by rw [r.time_eq]; gcongr
  refine Central3.Plan.narrow G G.complete (by linarith only [hL]) (d.top.le.trans (hu.trans e.hi))
    d.top.ge ht (cut_big hξ) (by linarith [d.late,d.floor])
    (fun p hp => ((Grid.mem_P_seven hξ).mp hp).2.2)
    ((d.short_mass G).trans hS) d.width ?_ ?_ ?_ ?_ ?_ ?_ hm hM.1
  · unfold Cell.lo; linarith [d.floor,d.large]
  · unfold Cell.U; linarith [d.top,d.ceil,d.stop]
  · unfold Cell.hi Cell.U Cell.lo; linarith [d.top,d.width,d.floor,d.start]
  · linarith [d.top,d.ceil]
  · linarith [d.start]
  · change (z.G:ℝ)/z.d ≤ (r.lo:ℝ)/256-c.b+2*c.Y+3.21875
    have hh := e.gap
    change ((normal z).G:ℝ)/z.d ≤ _ at hh
    linarith only [hg,hh,d.top,hu,hy]
end Scene
end
section
def tr (z : OpeningGroup) (k t : ℕ) := fetch (Central5.terminal z true (depth z) t).u k
def certificate5 (z : OpeningGroup) := checkTables z.K z.n && Central5.verified z true
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
theorem adjusted {R : ℕ} (G : GRH) (e : Central3.Entry r (normal z))
    (hv : z.valid = true) (hi : (certificate5 z) = true) (hd : z.K ∣ 32) (hz : z.d = 256)
    (ha : Central5.accept z true (depth z) R = true)
    (hle : t ≤ R) (hp : pays (Grid.extra z.K t) = true) (hk : r.k z < z.n)
    (hn : 4 ≤ N) (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128)
    (d : Scene b N c ((t:ℝ)/z.K))
    (h7 : b = true → 280/3000 * log N ≤ c.Z)
    (hy : c.Y = (r.iy:ℝ)/128) (hS : allowance b ≤ val z.W) (hpay : Adequate b N z) :
    Cell.tTripleWeight N c.z c.y / B .first N c.z ≤
      ratioFee b*(feeAt b z.H)*c.Z/((t:ℝ)/z.K)*(1+val (tr z (r.k z) t)) := by
  have hξ : 17 ≤ (t:ℝ)/z.K := d.above
  have hx : 9.875 ≤ (t:ℝ)/z.K := by linarith only [hξ]
  have hN : log N ≤ (z.H:ℝ) := hu.trans (show (r.hi:ℝ)/128 ≤ z.H from e.hi)
  have h := d.input G hN h7
  have hz5 : 5 ≤ c.z := by
    unfold Cell.z
    linarith only [Real.add_one_le_exp c.Z,d.zmin]
  have hg : (z.G:ℝ)/z.d ≤ (↑(normal z).G:ℝ)/z.d + 3.21875 := by
    have hs : (z.G:ℝ) ≤ (↑(normal z).G:ℝ)+824 := by
      exact_mod_cast (show z.G ≤ (normal z).G+824 by unfold normal; simp; omega)
    rw [hz,Nat.cast_ofNat]
    linarith only [hs]
  have p := d.foundation G e hl hu hy hS hg e.hm hpay
  obtain ⟨htab,hcert⟩ := Bool.and_eq_true _ _ |>.mp hi
  have h₀ : Covers (tReflectedSample c N (P ((t:ℝ)/z.K)) 1 (scaler b N c)) ((feeAt b z.H)/0.2814)
      r.time (1/z.K) (outerList ((t:ℝ)/z.K)) opening (view z.n 1.007 (Central5.initial z true)) :=
    Central5.reflected_plan hv htab hcert h hz5 p (SpectralChen.Lanes.split hx)
  have ht : r.time ≤ z.H/2 := by rw [r.time_eq]; linarith only [hN,hl]
  have htrans := Central5.transfer (ref := true) G hv htab hcert hd
    (by linarith only [hx] : 4.875 ≤ (t:ℝ)/z.K) (r:=t) rfl ht
    ha hle hp (div_pos (fee_pos b z.H) (by norm_num) : (0:ℝ) < (feeAt b z.H)/0.2814) h₀ h.finite_product_cap.cap_bound
  have h₁ := h.cut_triple99 hn (by linarith only [d.large]) (discount_nonneg b) (gain d) d.top.ge (by linarith only [d.late] : (t:ℝ)/z.K ≤ 0.2 * log N)
    (fun p hp => ((Grid.mem_P_seven hx).mp hp).2.2) htrans (r.k_fit e.hk)
  rw [Central5.result,view_at _ _ hk] at h₁
  rw [tr,fetch_lane]
  exact h₁.trans (fee_weight d G (fee_pos b z.H).le (val_nonneg _))
end
end
section
def limitCost (_strong : Bool) : ℕ := 9931580
def paid (D X A Z K T H : ℕ) (strong : Bool) : Bool :=
  decide (10000000*(2*D*S+X)*(1000*128*T) + 2*ratioCode strong*priceCode strong H*S*Z*K*(S+A)
      ≤ 2*limitCost strong*S^2*(1000*128*T))
theorem cost {D X A Z K T H : ℕ} {b : Bool} (_hk : 0 < K) (ht : 0 < T)
    (hb : paid D X A Z K T H b = true) :
    val D + units X / 2 +
      ratioFee b*feeAt b H*((Z:ℝ)/128)/((T:ℝ)/K)*(1+val A) ≤
      (limitCost b:ℝ)/10000000 := by
  rw [paid, decide_eq_true_eq] at hb
  have hc : (10000000:ℝ)*(2*D*S+X)*(1000*128*T) + 2*(ratioCode b:ℝ)*priceCode b H*S*Z*K*((S:ℝ)+A)
      ≤ 2*(limitCost b:ℝ)*(S:ℝ)^2*(1000*128*T) := by exact_mod_cast hb
  rw [m_repr,ratio_repr] at hc
  have hs := SpectralChen.Lanes.positive
  unfold units val
  field_simp
  linarith only [hc]
open SignedReflection.Packets.HalfLine.TFinite
def claim (N : ℕ) : Prop := (N:ℝ)/(74*(log N)^2) < (ChenMiddle.count N:ℝ)
set_option maxHeartbeats 5000000 in
theorem lower {b : Bool} (hn : 4 ≤ N) (d : Scene b N c ξ)
    (h : (1-(limitCost b:ℝ)/10000000 - 0.000043)*B .first N c.z ≤
      (ChenMiddle.count N:ℝ)*(2*(log N-0.6931)/3)) : claim N := by
  have hn' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl : 0 < log N := by linarith only [d.large]
  have hz : 9.875 ≤ c.Z := d.zmin
  have hz' : c.Z ≤ Grid.stop := by linarith only [d.stop,d.limited,Grid.stop_bounds.1]
  have hv : 0.740017 ≤ V N c.z * c.Z := by
    rw [mul_comm]
    exact (Ratio.cut_value_lower hz hz').trans
      (mul_le_mul_of_nonneg_left (Grid.v_le_V hz N) (by linarith only [hz]))
  have hv' : 0.740017 ≤ V N c.z * (0.09368*log N) :=
    hv.trans (mul_le_mul_of_nonneg_left d.stop (V_pos _ _).le)
  have h₀ := mul_le_mul_of_nonneg_left
    (show log N-0.6931 ≤ 0.99353 * log N by linarith only [d.limited])
    (Nat.cast_nonneg (α:=ℝ) (ChenMiddle.count N))
  have h₁ : (1-(limitCost b:ℝ)/10000000 - 0.000043)*B .first N c.z ≤
      (ChenMiddle.count N:ℝ)*(2*0.99353*log N/3) := by linarith only [h,h₀]
  rw [Rows.B] at h₁
  norm_num [limitCost] at h₁
  apply (div_lt_iff₀ (by positivity : 0 < 74*(log N)^2)).mpr
  linarith only [mul_le_mul_of_nonneg_left hv' hn'.le,
    mul_le_mul_of_nonneg_right h₁ hl.le,hn']
end
section
open SignedReflection.Packets.HalfLine
open TFinite (tS tDebit tNet_to_count)
open Near (Item reaches reaches_spec)
section
def height (z : OpeningGroup) : ℕ := (193*z.H+263)/80
lemma height_upper (h : 0 < z.H) : height z ≤ 6*z.H := by
  unfold height; omega
lemma height_lower (z : OpeningGroup) : 2.4125 * (z.H:ℝ) + 2.3 ≤ height z := by
  have he : 193*z.H+184 ≤ 80*height z := by unfold height;omega
  have hh : 193*(z.H:ℝ)+184 ≤ 80*height z := by exact_mod_cast he
  linarith only [hh]
def accepts (z : OpeningGroup) (L R : ℕ) :=
  decide (z.K ∣ 32 ∧ 1279*S ≤ 1000*z.W ∧ z.d = 256 ∧ 0 < z.H) &&
  (normal z).valid && z.valid && (certificate5 z) && TFlex.verified z (height z) &&
  TFlex.accept z (height z) (depth z) L && Central5.accept z true (depth z) R
def shape (b : Bool) (z : OpeningGroup) (r : Row) (t L R : ℕ) :=
  decide (r.lower z ≤ L ∧ t ≤ R ∧ r.lower z < r.upper z ∧ r.k z < z.n ∧
      0 < t ∧ 106*128 ≤ r.lo ∧ r.hi ≤ 107*128 ∧ 93*r.hi ≤ 1000*r.iz ∧ 100000*r.iz ≤ 9368*r.lo ∧
      r.hi+4 ≤ 3*r.iy ∧ 20*r.iy ≤ 7*r.lo ∧ 63*r.hi*z.K ≤ 500*128*t ∧ 5*128*t ≤ r.lo*z.K ∧
      17*z.K ≤ t ∧ (b = false → r.hi ≤ 107*128 ∧ 279*r.hi ≤ 3000*r.iz) ∧
      (b = true → 106*128 ≤ r.lo ∧ 1000*r.iz ≤ 94*r.lo) ∧
      (b = true → 280*r.hi ≤ 3000*r.iz))
def receipt (z : OpeningGroup) (r : Row) (t : ℕ) (b : Bool) :=
  paid (TFlex.minus r z (height z)) (TFlex.debit r z (height z)) (tr z (r.k z) t) r.iz z.K t z.H b
def pick (r : Row) (_b : Bool) := decide (280*r.hi ≤ 3000*r.iz)
def rowCheck (z : OpeningGroup) (L R : ℕ) (b : Bool) (it : Item) :=
  Central3.chkAux it.1 (normal z) && Slim.shape (pick it.1 b) z it.1 it.2 L R &&
  pays (Grid.extra z.K (it.1.lower z)) && pays (Grid.extra z.K it.2) &&
  antiCheck z.n (TFlex.one it.1 z (height z)) && receipt z it.1 it.2 (pick it.1 b)
def validBook (z : OpeningGroup) (L R : ℕ) (b : Bool) (xs : List Item) :=
  accepts z L R && reaches (128*z.H) (128*z.lo) xs && xs.all (rowCheck z L R b)
end
section
variable {L R i j : ℕ} {x y : Pair} {b : Bool} {xs ys : List Item}
def prJob (z : OpeningGroup) : Job :=
  ⟨z.n,OpeningGroup.capInt false,depth z,z.K,TFlex.initial z (height z)⟩
def refJob (z : OpeningGroup) : Job :=
  ⟨z.n,OpeningGroup.capInt true,depth z,z.K,Central5.initial z true⟩
def localRead (z : OpeningGroup) (L R : ℕ) (b : Bool) (r : Row) (t : ℕ) (a d : Pair) :=
  Central3.chkAux r (normal z) && Slim.shape (pick r b) z r t L R &&
  pays (Grid.extra z.K (r.lower z)) && pays (Grid.extra z.K t) &&
  antiCheck z.n a && paid (fetch a.d (r.k z))
    (charge z.K a.u (r.k z) (r.lower z) (r.upper z)) (fetch d.u (r.k z)) r.iz z.K t z.H (pick r b)
def resumeCheck (z : OpeningGroup) (L R : ℕ) (b : Bool) (i : ℕ) (x : Pair)
    (j : ℕ) (y : Pair) (xs : List Item) :=
  xs.all fun p =>
    let r := p.1
    let t := p.2
    decide (i ≤ (prJob z).len (r.lower z) ∧ j ≤ (refJob z).len t) &&
      localRead z L R b r t ((prJob z).resume i x (r.lower z))
        ((refJob z).resume j y t)
def RowsOK (z : OpeningGroup) (L R : ℕ) (b : Bool) (xs : List Item) :=
  xs.all (rowCheck z L R b) = true
theorem restart (hp : (prJob z).Point i x) (hq : (refJob z).Point j y)
    (hv : resumeCheck z L R b i x j y xs = true) :
    RowsOK z L R b xs := by
  apply List.all_eq_true.mpr
  rintro ⟨r,t⟩ h
  have ha := List.all_eq_true.mp hv (r,t) h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ha
  obtain ⟨⟨hi,hj⟩,hr⟩ := ha
  rw [hp.finish hi,hq.finish hj] at hr
  exact hr
set_option maxRecDepth 65536 in
theorem RowsOK.entire (f : RowsOK z L R b xs)
    (hp : (prJob z).Point ((prJob z).len L) x)
    (hq : (refJob z).Point ((refJob z).len R) y)
    (hs : decide (z.K ∣ 32 ∧ 1279*S ≤ 1000*z.W ∧ z.d = 256 ∧ 0 < z.H) = true)
    (hn : (normal z).valid = true) (hv : z.valid = true) (hc : (certificate5 z) = true) (hc' : TFlex.verified z (height z) = true)
    (hr : reaches (128*z.H) (128*z.lo) xs = true) : validBook z L R b xs = true := by
  simp only [validBook,accepts,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨hs,hn⟩,hv⟩,hc⟩,hc'⟩,hp.guard⟩,hq.guard⟩,hr⟩,f⟩
end
section
variable {L R : ℕ} {b : Bool}
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
lemma scene_of_shape (e : Central3.Entry r (normal z)) (hs : Slim.shape b z r t L R = true)
    (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128) :
    ∃ c, Scene b N c ((t:ℝ)/z.K) ∧ c.Z = (r.iz:ℝ)/128 ∧ c.Y = (r.iy:ℝ)/128 ∧
      (b = true → 280/3000 * log N ≤ c.Z) := by
  unfold Slim.shape at hs
  obtain ⟨_,_,_,_,_,ha,hlim,hz,hz₂,hy,hY,hx,hX,htop,hsmall,hhigh,h7⟩ := of_decide_eq_true hs
  have ha' : (106:ℝ)*128 ≤ r.lo := by exact_mod_cast ha
  have hlim' : (r.hi:ℝ) ≤ 107*128 := by exact_mod_cast hlim
  have hz' : (93:ℝ)*r.hi ≤ 1000*r.iz := by exact_mod_cast hz
  have hz₂' : (100000:ℝ)*r.iz ≤ 9368*r.lo := by exact_mod_cast hz₂
  have hy' : (r.hi:ℝ)+4 ≤ 3*r.iy := by exact_mod_cast hy
  have hY' : (20:ℝ)*r.iy ≤ 7*r.lo := by exact_mod_cast hY
  have hx' : (63:ℝ)*r.hi*z.K ≤ 500*128*t := by exact_mod_cast hx
  have hX' : (5:ℝ)*128*t ≤ (r.lo:ℝ)*z.K := by exact_mod_cast hX
  unfold Row.left at hl
  have hL : 106 ≤ log N := by linarith only [ha',hl]
  have hk : (0:ℝ) < z.K := Nat.cast_pos.mpr e.hk
  let c : Cell := ⟨(r.iz:ℝ)/128,(r.iy:ℝ)/128,log N,1/96,by norm_num,by linarith only [hL],
    by linarith only [hl,hu,e.zmax,hy',hL]⟩
  refine ⟨c,⟨hL,by linarith only [hlim',hu],rfl,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl,rfl,?_⟩
  · change 0.093 * log N ≤ (r.iz:ℝ)/128; linarith only [hz',hu]
  · change (r.iz:ℝ)/128 ≤ 0.09368 * log N; linarith only [hl,hz₂']
  · exact e.zmin
  · change log N / 3 ≤ (r.iy:ℝ)/128 - 1/96; linarith only [hy',hu]
  · change (r.iy:ℝ)/128 ≤ 0.35 * log N; linarith only [hY',hl]
  · rw [le_div_iff₀ hk]; linarith only [hx',mul_le_mul_of_nonneg_right hu hk.le]
  · rw [div_le_iff₀ hk]; linarith only [hX',mul_le_mul_of_nonneg_right hl hk.le]
  · rw [le_div_iff₀ hk]
    exact_mod_cast htop
  · intro h
    have hh : (r.hi:ℝ) ≤ 107*128 := by exact_mod_cast (hsmall h).1
    have he : (279:ℝ)*r.hi ≤ 3000*r.iz := by exact_mod_cast (hsmall h).2
    refine ⟨by linarith only [hu,hh],?_⟩
    change 279/3000 * log N ≤ (r.iz:ℝ)/128
    linarith only [hu,he]
  · intro h
    have hh : (106:ℝ)*128 ≤ r.lo := by exact_mod_cast (hhigh h).1
    have he : (1000:ℝ)*r.iz ≤ 94*r.lo := by exact_mod_cast (hhigh h).2
    refine ⟨by linarith only [hl,hh],?_⟩
    change (r.iz:ℝ)/128 ≤ 0.094 * log N
    linarith only [hl,he]
  · intro h
    have he : (280:ℝ)*r.hi ≤ 3000*r.iz := by exact_mod_cast h7 h
    change 280/3000 * log N ≤ (r.iz:ℝ)/128
    linarith only [hu,he]
lemma scene_win (d : Scene b N c ξ) : 1 ≤ c.z ∧ c.z ≤ c.y ∧ (N:ℝ) ≤ c.z*c.y^3 := by
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr (by have := ChenTent.Late.Core.Chord.large_nat_edge (N:=N) (by linarith only [d.large]); omega)
  unfold Cell.z Cell.y
  have hZ : 0 ≤ c.Z := by linarith only [d.large,d.start]
  refine ⟨one_le_exp_iff.mpr hZ,exp_le_exp.mpr c.zy,?_⟩
  rw [← Real.exp_nat_mul,← exp_add,← log_le_iff_le_exp hp]
  norm_num
  linarith only [hZ,d.floor,d.width]
lemma factors (h : accepts z L R = true) :
    z.K ∣ 32 ∧ 1.279 ≤ val z.W ∧ z.d = 256 ∧ 0 < z.H := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hk,hw,hd,hm⟩ := h.1.1.1.1.1.1
  have hw' : (1279:ℝ)*S ≤ 1000*z.W := by exact_mod_cast hw
  have hS := SpectralChen.Lanes.positive
  refine ⟨hk,?_,hd,hm⟩
  · rw [val,le_div_iff₀ hS]; linarith only [hw']
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
lemma verified_inputs (G : GRH) (hreg : Adequate (pick r b) N z) (h : accepts z L R = true)
    (hc : rowCheck z L R b (r,t) = true)
    (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128) :
    Central3.Entry r (normal z) ∧ TFlex.Fact N r (normal z) (height z) ∧ ∃ c, Scene (pick r b) N c ((t:ℝ)/z.K) ∧
      c.Z = (r.iz:ℝ)/128 ∧ c.Y = (r.iy:ℝ)/128 ∧
      val (TFlex.minus r z (height z)) + units (TFlex.debit r z (height z))/2 +
        Cell.tTripleWeight N c.z c.y / B .first N c.z ≤ (limitCost (pick r b):ℝ)/10000000 := by
  obtain ⟨hk,_,hd,hm⟩ := factors h
  simp only [rowCheck,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨he,hf⟩,hp⟩,hq⟩,hi⟩,hb⟩ := hc
  have e := Central3.entry_of he
  obtain ⟨c,d,hZ,hY,h7⟩ := scene_of_shape e hf hl hu
  have hn : 4 ≤ N := by have := ChenTent.Late.Core.Chord.large_nat_edge (N:=N) (by linarith only [d.large]); omega
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := of_decide_eq_true hf
  simp only [accepts,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨_,hnorm⟩,hv⟩,hcert⟩,hval⟩,ha⟩,ha'⟩ := h
  have htab := (Bool.and_eq_true _ _ |>.mp hcert).1
  refine ⟨e,TFlex.verified_fact99 (z:=normal z) G (height_upper hm) hnorm htab hval ha h₁ hp hk e h₃ h₄ hi,c,d,hZ,hY,?_⟩
  have hx := adjusted G e hv hcert hk hd ha' h₂ hq h₄ hn hl hu d h7 hY hreg.2.1 hreg
  rw [hZ] at hx
  apply (add_le_add le_rfl hx).trans
  exact cost (H:=z.H) (K:=z.K) e.hk h₅ hb
end
section
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
theorem claim_book {L R : ℕ} {b : Bool} {xs : List Item}
    (h : validBook z L R b xs = true) (he : Even N) (hreg : ∀ b, Adequate b N z)
    (hl : (z.lo:ℝ) ≤ log N) (hu : log N < (z.H:ℝ)) :
    claim N := by
  simp only [validBook,Bool.and_eq_true] at h
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := h
  obtain ⟨⟨r,t⟩,hi,ha,hb⟩ := reaches_spec (x:=log N) h₂
    (by push_cast; linarith only [hl]) (by push_cast; linarith only [hu])
  obtain ⟨e,hf,c,d,hz,hy,hcost⟩ :=
    verified_inputs ChenTent.lines (hreg (pick r b)) h₁ (List.all_eq_true.mp h₃ (r,t) hi) ha hb
  have hn : 4 ≤ N := by have := ChenTent.Late.Core.Chord.large_nat_edge (N:=N) (by linarith only [d.large]); omega
  obtain ⟨hp,hd⟩ := TFlex.ordinary_book_low (z:=normal z) ChenTent.lines he hn
    (factors h₁).1 e ha hb (height_lower z) hf
  change B .first N (exp (r.iz/128)) * (1 - val (TFlex.minus r z (height z))) ≤ _ at hp
  have hz' : c.z = exp (r.iz/128) := congrArg exp hz
  have hy' : c.y = exp (r.iy/128) := congrArg exp hy
  change tDebit N (exp (r.iz/128)) (exp (r.iy/128)) ≤ B .first N (exp (r.iz/128)) * (units (TFlex.debit r z (height z))/2 + _) at hd
  rw [←hz'] at hp hd
  rw [←hy'] at hd
  have hB := B_pos hn Rows.Window.first c.z
  have hh := mul_le_mul_of_nonneg_right hcost hB.le
  rw [add_mul,div_mul_cancel₀ _ hB.ne'] at hh
  apply lower hn d
  apply le_trans _ (TFinite.tNet_to_count_cut6931 hn (scene_win d))
  linarith only [hh,hp,hd]
end
end
end Slim
namespace FiveCell
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos B B_pos)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open Real Targets SpectralChen.Intervals
open scoped Classical
variable {r : Row} {z : OpeningGroup} {N t : ℕ} {ξ : ℝ} {c : Cell}
open SignedReflection.Packets.HalfLine
open TFinite (tS tDebit tNet_to_count)
open Near (Item reaches reaches_spec)
section
variable {L R : ℕ} {b : Bool}
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
lemma scene_of_shape (e : Central3.Entry r (normal z)) (hs : FiveCell.shape b z r t L R = true)
    (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128) :
    ∃ c, Scene b N c ((t:ℝ)/z.K) ∧ c.Z = (r.iz:ℝ)/128 ∧ c.Y = (r.iy:ℝ)/128 ∧
      (b = true → z.H ≤ 114 → 274/3000 * log N ≤ c.Z) := by
  unfold FiveCell.shape at hs
  obtain ⟨_,_,_,_,_,ha,hlim,hz,hz₂,hy,hY,hx,hX,htop,hsmall,hhigh,h7⟩ := of_decide_eq_true hs
  have ha' : (99:ℝ)*128 ≤ r.lo := by exact_mod_cast ha
  have hlim' : (r.hi:ℝ) ≤ 119*128 := by exact_mod_cast hlim
  have hz' : (91:ℝ)*r.hi ≤ 1000*r.iz := by exact_mod_cast hz
  have hz₂' : (1000:ℝ)*r.iz ≤ 100*r.lo := by exact_mod_cast hz₂
  have hy' : (r.hi:ℝ)+6 ≤ 3*r.iy := by exact_mod_cast hy
  have hY' : (20:ℝ)*r.iy ≤ 7*r.lo := by exact_mod_cast hY
  have hx' : (63:ℝ)*r.hi*z.K ≤ 500*128*t := by exact_mod_cast hx
  have hX' : (5:ℝ)*128*t ≤ (r.lo:ℝ)*z.K := by exact_mod_cast hX
  unfold Row.left at hl
  have hL : 99 ≤ log N := by linarith only [ha',hl]
  have hk : (0:ℝ) < z.K := Nat.cast_pos.mpr e.hk
  let c : Cell := ⟨(r.iz:ℝ)/128,(r.iy:ℝ)/128,log N,1/64,by norm_num,by linarith only [hL],
    by linarith only [hl,hu,e.zmax,hy',hL]⟩
  refine ⟨c,⟨hL,by linarith only [hlim',hu],rfl,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl,rfl,?_⟩
  · change 0.091 * log N ≤ (r.iz:ℝ)/128; linarith only [hz',hu]
  · change (r.iz:ℝ)/128 ≤ 0.10 * log N; linarith only [hl,hz₂']
  · exact e.zmin
  · change log N / 3 ≤ (r.iy:ℝ)/128 - 1/64; linarith only [hy',hu]
  · change (r.iy:ℝ)/128 ≤ 0.35 * log N; linarith only [hY',hl]
  · rw [le_div_iff₀ hk]; linarith only [hx',mul_le_mul_of_nonneg_right hu hk.le]
  · rw [div_le_iff₀ hk]; linarith only [hX',mul_le_mul_of_nonneg_right hl hk.le]
  · rw [le_div_iff₀ hk]
    exact_mod_cast htop
  · intro h
    have hh : (r.hi:ℝ) ≤ 106*128 := by exact_mod_cast (hsmall h).1
    have he : (296:ℝ)*r.hi ≤ 3000*r.iz := by exact_mod_cast (hsmall h).2
    refine ⟨by linarith only [hu,hh],?_⟩
    change 296/3000 * log N ≤ (r.iz:ℝ)/128
    linarith only [hu,he]
  · intro h
    have hh : (112:ℝ)*128 ≤ r.lo := by exact_mod_cast (hhigh h).1
    have he : (1000:ℝ)*r.iz ≤ 92*r.lo := by exact_mod_cast (hhigh h).2
    refine ⟨by linarith only [hl,hh],?_⟩
    change (r.iz:ℝ)/128 ≤ 0.092 * log N
    linarith only [hl,he]
  · intro h hc
    have he : (274:ℝ)*r.hi ≤ 3000*r.iz := by exact_mod_cast h7 h hc
    change 274/3000 * log N ≤ (r.iz:ℝ)/128
    linarith only [hu,he]
lemma scene_win (d : Scene b N c ξ) : 1 ≤ c.z ∧ c.z ≤ c.y ∧ (N:ℝ) ≤ c.z*c.y^3 := by
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr (by have := ChenTent.Late.Core.Chord.large_nat_edge (N:=N) (by linarith only [d.large]); omega)
  unfold Cell.z Cell.y
  have hZ : 0 ≤ c.Z := by linarith only [d.large,d.start]
  refine ⟨one_le_exp_iff.mpr hZ,exp_le_exp.mpr c.zy,?_⟩
  rw [← Real.exp_nat_mul,← exp_add,← log_le_iff_le_exp hp]
  norm_num
  linarith only [hZ,d.floor,d.width]
lemma factors (h : accepts z L R = true) :
    z.K ∣ 32 ∧ 1.220 ≤ val z.W ∧ z.d = 256 ∧ 0 < z.H := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hk,hw,hd,hm⟩ := h.1.1.1.1.1.1
  have hw' : (1220:ℝ)*S ≤ 1000*z.W := by exact_mod_cast hw
  have hS := SpectralChen.Lanes.positive
  refine ⟨hk,?_,hd,hm⟩
  · rw [val,le_div_iff₀ hS]; linarith only [hw']
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
lemma verified_inputs (G : GRH) (hreg : Adequate b N z) (h : accepts z L R = true)
    (hc : rowCheck z L R b (r,t) = true)
    (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128) :
    Central3.Entry r (normal z) ∧ TFlex.Fact N r (normal z) (height z) ∧ ∃ c, Scene b N c ((t:ℝ)/z.K) ∧
      c.Z = (r.iz:ℝ)/128 ∧ c.Y = (r.iy:ℝ)/128 ∧
      val (TFlex.minus r z (height z)) + units (TFlex.debit r z (height z))/2 +
        Cell.tTripleWeight N c.z c.y / B .first N c.z ≤ (limitCost b:ℝ)/10000000 := by
  obtain ⟨hk,_,hd,hm⟩ := factors h
  simp only [rowCheck,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨he,hf⟩,hp⟩,hq⟩,hi⟩,hb⟩ := hc
  have e := Central3.entry_of he
  obtain ⟨c,d,hZ,hY,h7⟩ := scene_of_shape e hf hl hu
  have hn : 4 ≤ N := by have := ChenTent.Late.Core.Chord.large_nat_edge (N:=N) (by linarith only [d.large]); omega
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := of_decide_eq_true hf
  simp only [accepts,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨_,hnorm⟩,hv⟩,hcert⟩,hval⟩,ha⟩,ha'⟩ := h
  have htab := (Bool.and_eq_true _ _ |>.mp hcert).1
  refine ⟨e,TFlex.verified_fact99 (z:=normal z) G (height_upper hm) hnorm htab hval ha h₁ hp hk e h₃ h₄ hi,c,d,hZ,hY,?_⟩
  have hx := adjusted G e hv hcert hk hd ha' h₂ hq h₄ hn hl hu d h7 hY hreg.2.1 hreg
  rw [hZ] at hx
  apply (add_le_add le_rfl hx).trans
  exact cost (H:=z.H) (K:=z.K) e.hk h₅ hb
end
section
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
theorem claim_book {L R : ℕ} {b : Bool} {xs : List Item}
    (h : validBook z L R b xs = true) (he : Even N) (hreg : Adequate b N z)
    (hl : (z.lo:ℝ) ≤ log N) (hu : log N < (z.H:ℝ)) :
    claim b N := by
  simp only [validBook,Bool.and_eq_true] at h
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := h
  obtain ⟨⟨r,t⟩,hi,ha,hb⟩ := reaches_spec (x:=log N) h₂
    (by push_cast; linarith only [hl]) (by push_cast; linarith only [hu])
  obtain ⟨e,hf,c,d,hz,hy,hcost⟩ :=
    verified_inputs ChenTent.lines hreg h₁ (List.all_eq_true.mp h₃ (r,t) hi) ha hb
  have hn : 4 ≤ N := by have := ChenTent.Late.Core.Chord.large_nat_edge (N:=N) (by linarith only [d.large]); omega
  obtain ⟨hp,hd⟩ := TFlex.ordinary_book_low (z:=normal z) ChenTent.lines he hn
    (factors h₁).1 e ha hb (height_lower z) hf
  change B .first N (exp (r.iz/128)) * (1 - val (TFlex.minus r z (height z))) ≤ _ at hp
  have hz' : c.z = exp (r.iz/128) := congrArg exp hz
  have hy' : c.y = exp (r.iy/128) := congrArg exp hy
  change tDebit N (exp (r.iz/128)) (exp (r.iy/128)) ≤ B .first N (exp (r.iz/128)) * (units (TFlex.debit r z (height z))/2 + _) at hd
  rw [←hz'] at hp hd
  rw [←hy'] at hd
  have hB := B_pos hn Rows.Window.first c.z
  have hh := mul_le_mul_of_nonneg_right hcost hB.le
  rw [add_mul,div_mul_cancel₀ _ hB.ne'] at hh
  apply lower hn d
  apply le_trans _ (TFinite.tNet_to_count_cut6931 hn (scene_win d))
  linarith only [hh,hp,hd]
end
end FiveCell
namespace RootCell
section
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos B B_pos)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open Real Targets SpectralChen.Intervals
open scoped Classical
variable {r : Row} {z : OpeningGroup} {N t : ℕ} {ξ : ℝ} {c : Cell}
open SignedReflection.Packets.HalfLine
open TFinite (tS tDebit tNet_to_count)
open Near (Item reaches reaches_spec)
variable {L R : ℕ} {b : Bool}
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
lemma scene_of_shape (e : Central3.Entry r (normal z)) (hs : RootCell.shape b z r t L R = true)
    (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128) :
    ∃ c, Scene b N c ((t:ℝ)/z.K) ∧ c.Z = (r.iz:ℝ)/128 ∧ c.Y = (r.iy:ℝ)/128 := by
  unfold RootCell.shape at hs
  obtain ⟨_,_,_,_,_,ha,hlim,hz,hz₂,hy,hY,hx,hX,htop,hsmall,hhigh⟩ := of_decide_eq_true hs
  have ha' : (99:ℝ)*128 ≤ r.lo := by exact_mod_cast ha
  have hlim' : (r.hi:ℝ) ≤ 119*128 := by exact_mod_cast hlim
  have hz' : (91:ℝ)*r.hi ≤ 1000*r.iz := by exact_mod_cast hz
  have hz₂' : (1000:ℝ)*r.iz ≤ 100*r.lo := by exact_mod_cast hz₂
  have hy' : (r.hi:ℝ)+6 ≤ 3*r.iy := by exact_mod_cast hy
  have hY' : (20:ℝ)*r.iy ≤ 7*r.lo := by exact_mod_cast hY
  have hx' : (63:ℝ)*r.hi*z.K ≤ 500*128*t := by exact_mod_cast hx
  have hX' : (5:ℝ)*128*t ≤ (r.lo:ℝ)*z.K := by exact_mod_cast hX
  unfold Row.left at hl
  have hL : 99 ≤ log N := by linarith only [ha',hl]
  have hk : (0:ℝ) < z.K := Nat.cast_pos.mpr e.hk
  let c : Cell := ⟨(r.iz:ℝ)/128,(r.iy:ℝ)/128,log N,1/64,by norm_num,by linarith only [hL],
    by linarith only [hl,hu,e.zmax,hy',hL]⟩
  refine ⟨c,⟨hL,by linarith only [hlim',hu],rfl,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl,rfl⟩
  · change 0.091 * log N ≤ (r.iz:ℝ)/128; linarith only [hz',hu]
  · change (r.iz:ℝ)/128 ≤ 0.10 * log N; linarith only [hl,hz₂']
  · exact e.zmin
  · change log N / 3 ≤ (r.iy:ℝ)/128 - 1/64; linarith only [hy',hu]
  · change (r.iy:ℝ)/128 ≤ 0.35 * log N; linarith only [hY',hl]
  · rw [le_div_iff₀ hk]; linarith only [hx',mul_le_mul_of_nonneg_right hu hk.le]
  · rw [div_le_iff₀ hk]; linarith only [hX',mul_le_mul_of_nonneg_right hl hk.le]
  · rw [le_div_iff₀ hk]
    exact_mod_cast htop
  · intro h
    have hh : (r.hi:ℝ) ≤ 106*128 := by exact_mod_cast (hsmall h).1
    have he : (290:ℝ)*r.hi ≤ 3000*r.iz := by exact_mod_cast (hsmall h).2
    refine ⟨by linarith only [hu,hh],?_⟩
    change 290/3000 * log N ≤ (r.iz:ℝ)/128
    linarith only [hu,he]
  · intro h
    have hh : (116:ℝ)*128 ≤ r.lo := by exact_mod_cast (hhigh h).1
    have he : (1000:ℝ)*r.iz ≤ 92*r.lo := by exact_mod_cast (hhigh h).2
    refine ⟨by linarith only [hl,hh],?_⟩
    change (r.iz:ℝ)/128 ≤ 0.092 * log N
    linarith only [hl,he]
lemma scene_win (d : Scene b N c ξ) : 1 ≤ c.z ∧ c.z ≤ c.y ∧ (N:ℝ) ≤ c.z*c.y^3 := by
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr (by have := ChenTent.Late.Core.Chord.large_nat_edge (N:=N) (by linarith only [d.large]); omega)
  unfold Cell.z Cell.y
  have hZ : 0 ≤ c.Z := by linarith only [d.large,d.start]
  refine ⟨one_le_exp_iff.mpr hZ,exp_le_exp.mpr c.zy,?_⟩
  rw [← Real.exp_nat_mul,← exp_add,← log_le_iff_le_exp hp]
  norm_num
  linarith only [hZ,d.floor,d.width]
lemma factors (h : accepts z L R = true) :
    z.K ∣ 32 ∧ 1.240 ≤ val z.W ∧ z.d = 256 ∧ 0 < z.H := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hk,hw,hd,hm⟩ := h.1.1.1.1.1.1
  have hw' : (1240:ℝ)*S ≤ 1000*z.W := by exact_mod_cast hw
  have hS := SpectralChen.Lanes.positive
  refine ⟨hk,?_,hd,hm⟩
  · rw [val,le_div_iff₀ hS]; linarith only [hw']
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
lemma verified_inputs (G : GRH) (hreg : Adequate b N z) (h : accepts z L R = true)
    (hc : rowCheck z L R b (r,t) = true)
    (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128) :
    Central3.Entry r (normal z) ∧ TFlex.Fact N r (normal z) (height z) ∧ ∃ c, Scene b N c ((t:ℝ)/z.K) ∧
      c.Z = (r.iz:ℝ)/128 ∧ c.Y = (r.iy:ℝ)/128 ∧
      val (TFlex.minus r z (height z)) + units (TFlex.debit r z (height z))/2 +
        Cell.tTripleWeight N c.z c.y / B .first N c.z ≤ (limitCost b:ℝ)/10000000 := by
  obtain ⟨hk,_,hd,hm⟩ := factors h
  simp only [rowCheck,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨he,hf⟩,hp⟩,hq⟩,hi⟩,hb⟩ := hc
  have e := Central3.entry_of he
  obtain ⟨c,d,hZ,hY⟩ := scene_of_shape e hf hl hu
  have hn : 4 ≤ N := by have := ChenTent.Late.Core.Chord.large_nat_edge (N:=N) (by linarith only [d.large]); omega
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := of_decide_eq_true hf
  simp only [accepts,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨_,hnorm⟩,hv⟩,hcert⟩,hval⟩,ha⟩,ha'⟩ := h
  have htab := (Bool.and_eq_true _ _ |>.mp hcert).1
  refine ⟨e,TFlex.verified_fact99 (z:=normal z) G (height_upper hm) hnorm htab hval ha h₁ hp hk e h₃ h₄ hi,c,d,hZ,hY,?_⟩
  have hx := adjusted G e hv hcert hk hd ha' h₂ hq h₄ hn hl hu d hY hreg.2.1 hreg
  rw [hZ] at hx
  apply (add_le_add le_rfl hx).trans
  exact cost (H:=z.H) (K:=z.K) e.hk h₅ hb
end
namespace RootCellExtend118
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Reciprocal.S09.Near (Item)
def setup : OpeningGroup := ⟨118,119,32,1905,1208585996001144,5859183115209017,5808,256,5136868199044128,75472404287⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hn : (normal setup).valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hv : setup.valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc : certificate4 setup = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc' : SignedReflection.Packets.HalfLine.TFlex.verified setup (height setup) = true := by decide +kernel
def p := prJob setup
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p0:CPX p:=⟨0,p.x,p.start (by decide +kernel)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p64:CPX p:=by
 have h:=prep p0 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p128:CPX p:=by
 have h:=prep p64 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p160:CPX p:=by
 have h:=prep p128 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p192:CPX p:=by
 have h:=prep p160 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p194:CPX p:=by
 have h:=prep p192 2
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def q := refJob setup
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q0:CPX q:=⟨0,q.x,q.start (by decide +kernel)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q64:CPX q:=by
 have h:=prep q0 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q128:CPX q:=by
 have h:=prep q64 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q192:CPX q:=by
 have h:=prep q128 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q256:CPX q:=by
 have h:=prep q192 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q320:CPX q:=by
 have h:=prep q256 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q384:CPX q:=by
 have h:=prep q320 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q391:CPX q:=by
 have h:=prep q384 7
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def block0:=openRows 1 15104 0x11c220
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 347 544 true block0 :=
  restart p160.ok q384.ok (by decide +kernel)
def block1:=openRows 6 15120 0x1a0220019c220012022000a0220019c2200120220
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b1 : RowsOK setup 347 544 true block1 :=
  restart p192.ok q384.ok (by decide +kernel)
def table := (block0 ++ block1)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 347 544 true table = true :=
  (b0.join b1).entire p194.ok q391.ok
    (by decide +kernel) hn hv hc hc' (by decide +kernel)
end RootCellExtend118
end RootCell
namespace FiveCell
namespace FiveCellExtend115
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Reciprocal.S09.Near (Item)
def setup : OpeningGroup := ⟨115,116,32,1857,1207910456057038,5859183115209017,5681,256,5136868199044128,96719395695⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hn : (normal setup).valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hv : setup.valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc : certificate5 setup = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc' : SignedReflection.Packets.HalfLine.TFlex.verified setup (height setup) = true := by decide +kernel
def p := prJob setup
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p0:CPX p:=⟨0,p.x,p.start (by decide +kernel)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p64:CPX p:=by
 have h:=prep p0 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p128:CPX p:=by
 have h:=prep p64 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p160:CPX p:=by
 have h:=prep p128 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p185:CPX p:=by
 have h:=prep p160 25
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def q := refJob setup
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q0:CPX q:=⟨0,q.x,q.start (by decide +kernel)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q64:CPX q:=by
 have h:=prep q0 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q128:CPX q:=by
 have h:=prep q64 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q192:CPX q:=by
 have h:=prep q128 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q256:CPX q:=by
 have h:=prep q192 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q320:CPX q:=by
 have h:=prep q256 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q384:CPX q:=by
 have h:=prep q320 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q391:CPX q:=by
 have h:=prep q384 7
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def block0:=openRows 7 14720 0x19c2200120220019c2200120220011ca20011c2200120220
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 338 544 true block0 :=
  restart p160.ok q384.ok (by decide +kernel)
def table := block0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 338 544 true table = true :=
  b0.entire p185.ok q391.ok
    (by decide +kernel) hn hv hc hc' (by decide +kernel)
end FiveCellExtend115
namespace FiveCellExtend114
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Reciprocal.S09.Near (Item)
def setup : OpeningGroup := ⟨114,115,32,1841,1207910456057038,5859183115209017,5639,256,5136868199044128,104987910801⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hn : (normal setup).valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hv : setup.valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc : certificate5 setup = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc' : SignedReflection.Packets.HalfLine.TFlex.verified setup (height setup) = true := by decide +kernel
def p := prJob setup
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p0:CPX p:=⟨0,p.x,p.start (by decide +kernel)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p64:CPX p:=by
 have h:=prep p0 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p128:CPX p:=by
 have h:=prep p64 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p160:CPX p:=by
 have h:=prep p128 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p182:CPX p:=by
 have h:=prep p160 22
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def q := refJob setup
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q0:CPX q:=⟨0,q.x,q.start (by decide +kernel)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q64:CPX q:=by
 have h:=prep q0 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q128:CPX q:=by
 have h:=prep q64 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q192:CPX q:=by
 have h:=prep q128 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q256:CPX q:=by
 have h:=prep q192 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q320:CPX q:=by
 have h:=prep q256 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q384:CPX q:=by
 have h:=prep q320 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q391:CPX q:=by
 have h:=prep q384 7
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def block0:=openRows 8 14592 0x11ca20019c220019c220011c22000a0220011c220009c220011c220
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 335 544 true block0 :=
  restart p160.ok q384.ok (by decide +kernel)
def table := block0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 335 544 true table = true :=
  b0.entire p182.ok q391.ok
    (by decide +kernel) hn hv hc hc' (by decide +kernel)
end FiveCellExtend114
end FiveCell
end Reciprocal.S09
end SignedReflection
end
