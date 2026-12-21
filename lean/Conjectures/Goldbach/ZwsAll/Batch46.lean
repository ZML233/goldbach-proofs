import Conjectures.Goldbach.ZwsAll.Batch36
import Conjectures.Goldbach.ZwsAll.Batch29
import Conjectures.Goldbach.ZwsAll.Batch44
import Conjectures.Goldbach.ZwsAll.Batch33
import Conjectures.Goldbach.ZwsAll.Batch40
import Conjectures.Goldbach.ZwsAll.Batch41
import Conjectures.Goldbach.ZwsAll.Batch42
import Conjectures.Goldbach.ZwsAll.S09Test0
import Conjectures.Goldbach.ZwsAll.S09Test1
import Conjectures.Goldbach.ZwsAll.S09Test2
import Conjectures.Goldbach.ZwsAll.S09Test3
import Conjectures.Goldbach.ZwsAll.S09Test4
import Conjectures.Goldbach.ZwsAll.S09Test5
import Conjectures.Goldbach.ZwsAll.S09Test6
import Conjectures.Goldbach.ZwsAll.S09Test7
import Conjectures.Goldbach.ZwsAll.S09Test8
import Conjectures.Goldbach.ZwsAll.S09Test9

/- Adapted and regrouped from Zhe Wei, Higgsinos/goldbach, c8c2428650c432de7b09617d66e92834a3c541fa,
spectral-chen-grh. Apache-2.0. Sources and additional credits in ZwsAll.lean. -/

/- SpectralChen.Prime.GlobalEarlierSquare -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Middle
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Quadratic
open Real Finset Corrections SignedReflection.Targets
variable {N : ℕ} {t u b Z Y X U V₀ W A D : ℝ}

theorem initial_lower (g : GRH) {i : ℕ} (hi : 156 ≤ i) (he : t = (i:ℝ)/32) :
    Initial t 0.021 := by
  by_cases h : i < 316
  · rw [he]
    exact fun _ hx => SignedReflection.Reciprocal.Small.shifted_low g hi h hx
  have hi' : (316:ℝ) ≤ i := by exact_mod_cast (le_of_not_gt h)
  have ht : 9.875 ≤ t := by linarith
  exact fun _ hv s hs => (initial_high g ht _ hv s hs).trans (by linarith)

theorem early_price (g : GRH) {i : ℕ} (hi : 156 ≤ i) (he : Z = (i:ℝ)/32)
    (hb : Z ≤ b) : SquareTail (b:=b) Z (0.23*exp (-Z)) := by
  have hh : (156:ℝ) ≤ i := by exact_mod_cast hi
  have hz : 4.875 ≤ Z := by linarith
  intro s hs
  apply ((initial_lower g hi he).square (by linarith) hb s hs).trans
  exact mul_le_mul_of_nonneg_right
    (by linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4.875) hz]) (exp_pos _).le

theorem second_price (g : GRH) {i : ℕ} (hi : 232 ≤ i) (he : t = (i:ℝ)/32)
    (hb : t ≤ b) : SquareTail (b:=b) t (0.16*exp (-t)) := by
  have hh : (232:ℝ) ≤ i := by exact_mod_cast hi
  have hz : 7.25 ≤ t := by linarith
  intro s hs
  apply ((initial_lower g (show 156 ≤ i by omega) he).square (by linarith) hb s hs).trans
  exact mul_le_mul_of_nonneg_right
    (by linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<7.25) hz]) (exp_pos _).le

theorem slice (hN : 4 ≤ N) (hb : log N ≤ b) (ht : SquareTail (b:=b) t A)
    (hU : 0 ≤ U) {F : Finset ℕ} (hf : F ⊆ outer N (exp t))
    (hs : ∀ q ∈ F, starred N (exp Z) (q^2) ≤ B .first N (exp Z) * (1+U) / (q^2 : ℕ).totient) :
    (∑ q ∈ F, starred N (exp Z) (q^2)) ≤ B .first N (exp Z) * (1+U) * A := by
  have hpr : (N:ℝ) ≤ exp b :=
    (log_le_iff_le_exp (by exact_mod_cast (show 0 < N by omega))).mp hb
  have hu := ht F (fun q hq => by
    obtain ⟨hh,hp,hl⟩ := mem_filter.mp (hf hq)
    exact ⟨hp,hl,(Nat.cast_le.mpr (mem_range.mp hh).le).trans hpr⟩)
  have hpos := B_pos hN .first (exp Z)
  apply le_trans _ (mul_le_mul_of_nonneg_left hu (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro q hq
  rw [←inverse_totient (mem_filter.mp (hf hq)).2.1,← div_eq_mul_one_div]
  exact hs q hq

theorem two_slices (hN : 4 ≤ N) (hb : log N ≤ b) (htu : t ≤ u)
    (hz : SquareTail (b:=b) Z A) (ht : SquareTail (b:=b) t D)
    (hU : 0 ≤ U) (hW : 0 ≤ W)
    (h1 : ∀ q ∈ activeBand N (exp Z) (exp t),
      starred N (exp Z) (q^2) ≤ B .first N (exp Z) * (1+U) / (q^2 : ℕ).totient)
    (h2 : ∀ q ∈ activeBand N (exp Z) (exp u),
      starred N (exp Z) (q^2) ≤ B .first N (exp Z) * (1+W) / (q^2 : ℕ).totient) :
    ∑ q ∈ band N (exp Z) (exp u), S .first N (exp Z) (q^2) ≤
      B .first N (exp Z) * ((1+U)*A + (1+W)*D) + (exp u+1)*((exp Z+1)*(log N/4)) := by
  apply (marked_squares N (exp_pos _).le (exp_pos _).le).trans
  apply add_le_add _ le_rfl
  let F := activeBand N (exp Z) (exp u)
  have he : F.filter (fun q : ℕ => (q:ℝ) ≤ exp t) = activeBand N (exp Z) (exp t) := by
    ext p
    simp only [F,activeBand,SpectralChen.Intervals.Rows.band,mem_filter]
    exact ⟨fun h => ⟨⟨h.1.1.1,h.2⟩,h.1.2⟩,
      fun h => ⟨⟨⟨h.1.1,h.1.2.trans (exp_le_exp.mpr htu)⟩,h.2⟩,h.1.2⟩⟩
  rw [←sum_filter_add_sum_filter_not F (fun q : ℕ => (q:ℝ) ≤ exp t),he,
    mul_add,←mul_assoc,←mul_assoc]
  apply add_le_add
  · exact slice hN hb hz hU (fun _ h => (mem_filter.mp (mem_filter.mp h).1).1) h1
  refine slice hN hb ht hW ?_ (fun q h => h2 q (mem_filter.mp h).1)
  intro q hq
  obtain ⟨hq,hh⟩ := mem_filter.mp hq
  obtain ⟨h,hp,_⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp hq).1).1
  exact mem_filter.mpr ⟨h,hp,not_le.mp hh⟩

theorem Shape.lower_book (h : Shape N Z Y) (g : GRH) {i j : ℕ}
    (hi : 156 ≤ i) (he : Z = (i:ℝ)/32) (hj : 232 ≤ j) (hp : t = (j:ℝ)/32)
    (hb : log N ≤ b) (hv : 0 < V₀) (hv' : V₀ ≤ V N (exp Z))
    (hz : Z ≤ t) (htu : t ≤ u) (hu : 11 ≤ u) (hy : u ≤ Y) (hU : 0 ≤ U) (hW : 0 ≤ W)
    (h0 : (∑ q ∈ activeBand N (exp Z) (exp Y), starred N (exp Z) q) +
      B .first N (exp Z) * rebate N Z Y ≤ B .first N (exp Z) * X)
    (h1 : ∀ q ∈ activeBand N (exp Z) (exp t),
      starred N (exp Z) (q^2) ≤ B .first N (exp Z) * (1+U) / (q^2 : ℕ).totient)
    (h2 : ∀ q ∈ activeBand N (exp Z) (exp u),
      starred N (exp Z) (q^2) ≤ B .first N (exp Z) * (1+W) / (q^2 : ℕ).totient) :
    SpectralChen.Intervals.Rows.debit .first N (exp Z) (exp Y) +
      B .first N (exp Z) * (rebate N Z Y / 2) ≤
      B .first N (exp Z) * (X/2 + (1+U)*(0.23*exp (-Z)) + (1+W)*(0.16*exp (-t)) +
        1.5*b/V₀*(0.1*exp (-u)) + 0.0000001) := by
  have hub : u ≤ b := by linarith only [h.sum,h.zmin,h.low,hb,hy]
  have htb := htu.trans hub
  have hvu := exp_le_exp.mpr hy
  have hs := split_debit N (exp_le_exp.mpr ((hz.trans htu).trans hy))
    (exp_le_exp.mpr (hz.trans htu))
  have hm := marked_total N (exp_pos Z).le (exp_pos Y).le
  have hsmall := two_slices h.hn hb htu (early_price g hi he (hz.trans htb))
    (second_price g hj hp htb) hU hW h1 h2
  have ht : SquareTail (b:=b) u (0.1*exp (-u)) := outer_charge g hu hub
  have hlarge := outside h.hn hb ht (by positivity) hv hv'
  have hc := h.sizes.2.2.2.2
  have hcard := mul_le_mul_of_nonneg_right hc (log_natCast_nonneg N)
  have hcard' := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (add_le_add hvu (le_refl 1))
      (by positivity : 0 ≤ exp Z + 1)).trans hc) (log_natCast_nonneg N)
  linarith only [hs,hm,hsmall,hlarge,hcard,hcard',h.endpoint,h0,
    B_pos h.hn .first (exp Z)]

end SpectralChen.Resolvent.Finite.Middle

end
end

/- Chen.Intervals.S678.S678Ordinary -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Lower
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows (B B_pos debit)
open SignedReflection.Targets (GRH)
open S09 (Row)
open Real

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32768 in
def cost (h : Bool) (r : Row) (z : OpeningGroup) (t : Quote) : ℝ :=
  units (marked z r (root h z r)) / 2 +
  (1+val (plus z r (root h z r) (if h then r.upper z else r.upper z-160))) *
    ((if h then 0.18 else 0.23)*norm t.e) +
  (1+val (plus z r (root h z r) (r.upper z+96)))*(0.16*norm t.g) +
  1.5*((r.hi:ℝ)/128)/norm t.v*(0.1*norm t.f)

variable {r : Row} {t : Quote} {z : OpeningGroup} {N : ℕ}

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32768 in
theorem earlier_geography (hr : r ∈ S67.rows) :
    r.iy = (r.iy/8)*8 ∧ 2496 ≤ r.iy := by
  have he : S67.rows.all (fun s => decide (s.iy = (s.iy/8)*8 ∧ 2496 ≤ s.iy)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp he r hr)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32768 in
theorem mid_ordinary (G : GRH) (p : Notes true r z t) (hn : 4 ≤ N) (he : Even N)
    (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128) :
    debit .first N (exp (r.iz/128)) (exp (r.iy/128)) ≤
      B .first N (exp (r.iz/128)) * (cost true r z t + 0.0000001) := by
  obtain ⟨hi,hy,_,_,hg,hf,_⟩ := middle_ok p
  have h₀ := B_pos hn .first (exp (r.iz/128))
  have hh := p.reading G hn he ha hb
  have hX := p.total G hn he ha hb
  have hh' := le_trans (le_add_of_nonneg_right (mul_nonneg h₀.le
    (Middle.rebate_nonneg N (r.iz/128) (r.iy/128)))) hX
  have hy' : 11 ≤ (r.iy:ℝ)/128/2 := by
    have he : (2816:ℝ) ≤ r.iy := by exact_mod_cast hy
    linarith
  have hu := (view_valid z.n (by norm_num : (0:ℝ) ≤ 1.0005)
    (root true z r) (r.k z-r.upper z)).1
  change 0 ≤ (profile true z r (r.k z-r.upper z)).1 at hu
  have h := hh.geo.ordinary G (by omega : 200 ≤ r.iz/4) p.toPlace.Z_eq hb
    (norm_pos p.pos) (p.rate G) hy' hu hh' hh.square
  rw [p.level] at h hu
  have he₀ := p.toPlace.costExp
  have hf₀ : exp (-((r.iy:ℝ)/128/2)) ≤ norm t.f := by
    rw [show (r.iy:ℝ)/128/2 = r.iy/256 by ring]
    simpa using norm_exp (by decide : 0 < 256) hf
  have hv := norm_pos p.pos
  have ht := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he₀
    (by norm_num : (0:ℝ) ≤ 0.18)) (add_nonneg zero_le_one hu)
  have ht' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf₀
    (by norm_num : (0:ℝ) ≤ 0.1)) (show 0 ≤ 1.5*((r.hi:ℝ)/128)/norm t.v by positivity)
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ h₀.le
  simp only [cost,ite_true,hg,show norm 0 = 0 by simp [norm],mul_zero,add_zero]
  linarith only [ht,ht']

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32768 in
theorem early_ordinary (G : GRH) (hr : r ∈ S67.rows) (p : Notes false r z t)
    (hn : 4 ≤ N) (he : Even N) (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128) :
    debit .first N (exp (r.iz/128)) (exp (r.iy/128)) +
      B .first N (exp (r.iz/128)) * (Middle.rebate N (r.iz/128) (r.iy/128)/2) ≤
      B .first N (exp (r.iz/128)) * (cost false r z t + 0.0000001) := by
  obtain ⟨_,_,_,hl,hk,hz,hu,h640,hf,hg,_⟩ := earlier_ok p
  have h₀ := B_pos hn .first (exp (r.iz/128))
  have hh := p.reading G hn he ha hb
  have hX := p.total G hn he ha hb
  obtain ⟨hm,hy⟩ := earlier_geography hr
  let a : ℝ := (r.iy:ℝ)/256-2.5
  let b : ℝ := (r.iy:ℝ)/256+1.5
  have haq : a = (↑((r.iy-640)/8:ℕ):ℝ)/32 := by
    have h : ((r.iy-640)/8)*8 + 640 = r.iy := by omega
    have h' : (↑((r.iy-640)/8:ℕ):ℝ)*8 + 640 = r.iy := by exact_mod_cast h
    unfold a
    linarith only [h']
  have hα : (↑(r.upper z - 160:ℕ):ℝ)/z.K/2 = a := by
    rw [Nat.cast_sub hl,sub_div,hh.cutoff,p.grid]
    unfold a
    norm_num
    ring
  have hβ : (↑(r.upper z + 96:ℕ):ℝ)/z.K/2 = b := by
    rw [Nat.cast_add,add_div,hh.cutoff,p.grid]
    unfold b
    norm_num
    ring
  have h1 := fun q => hh.square_at q (show r.upper z-160 ≤ r.k z by omega)
  have h2 := fun q => hh.square_at q hk
  rw [hα,p.level] at h1
  rw [hβ,p.level] at h2
  have hzr : (r.iz:ℝ)/128 ≤ a := by
    have hh' : 2*(r.iz:ℝ)+640 ≤ r.iy := by exact_mod_cast hz
    unfold a
    linarith
  have hy' : (2496:ℝ) ≤ r.iy := by exact_mod_cast hy
  have hv := norm_pos p.pos
  have hA := val_nonneg (plus z r (root false z r) (r.upper z-160))
  have hB := val_nonneg (plus z r (root false z r) (r.upper z+96))
  have h := hh.geo.lower_book G (show 156 ≤ r.iz/4 by have := p.zmin; omega)
    p.toPlace.Z_eq (show 232 ≤ (r.iy-640)/8 by omega) haq hb hv (p.rate G)
    hzr (show a ≤ b by unfold a b;linarith) (by unfold b;linarith)
    (by unfold b;linarith) hA hB hX h1 h2
  have he₀ := p.toPlace.costExp
  have hf₀ : exp (-b) ≤ norm t.f := by
    have h' := norm_exp (by decide : 0 < 256) hf
    rw [show b = (↑(r.iy+384:ℕ):ℝ)/↑(256:ℕ) by unfold b;push_cast;ring]
    exact h'
  have hg₀ : exp (-a) ≤ norm t.g := by
    rw [show a = (↑(r.iy-640:ℕ):ℝ)/↑(256:ℕ) by
      unfold a;rw [Nat.cast_sub h640];push_cast;ring]
    exact norm_exp (by decide : 0 < 256) hg
  have ht := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he₀
    (by norm_num : (0:ℝ) ≤ 0.23)) (add_nonneg zero_le_one hA)
  have ht' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf₀
    (by norm_num : (0:ℝ) ≤ 0.1)) (show 0 ≤ 1.5*((r.hi:ℝ)/128)/norm t.v by positivity)
  have ht'' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg₀
    (by norm_num : (0:ℝ) ≤ 0.16)) (add_nonneg zero_le_one hB)
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ h₀.le
  simp only [cost,Bool.false_eq_true,ite_false]
  linarith only [ht,ht',ht'']

end SignedReflection.Reciprocal.Lower
end
end

/- Chen.Intervals.S03.S03Check -/
section
namespace SignedReflection.Reciprocal.Micro

set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part0_0 : List Row := [
  ⟨8400,8425,40,116,1242005787⟩,
  ⟨8425,8450,40,116,1280737934⟩,
  ⟨8450,8475,40,116,1319902940⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part0_1 : List Row := [
  ⟨8475,8500,40,116,1359464303⟩,
  ⟨8500,8525,40,116,1399416423⟩,
  ⟨8525,8550,40,116,1439742664⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part0_2 : List Row := [
  ⟨8550,8575,40,116,1480461970⟩,
  ⟨8575,8600,40,116,1521537866⟩,
  ⟨8600,8625,40,118,1366326252⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part0_3 : List Row := [
  ⟨8625,8650,40,119,1296308764⟩,
  ⟨8650,8675,40,119,1334919648⟩,
  ⟨8675,8700,40,119,1373921880⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part0_4 : List Row := [
  ⟨8700,8725,40,120,1341727474⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
def sheet0 := part0_0 ++ part0_1 ++ part0_2 ++ part0_3 ++ part0_4

set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part1_0 : List Row := [
  ⟨8725,8750,40,120,1380648089⟩,
  ⟨8750,8775,40,121,1332049309⟩,
  ⟨8775,8800,40,121,1370671192⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part1_1 : List Row := [
  ⟨8800,8825,40,121,1409664615⟩,
  ⟨8825,8850,40,122,1358794207⟩,
  ⟨8850,8875,40,122,1397448957⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part1_2 : List Row := [
  ⟨8875,8900,40,122,1436458510⟩,
  ⟨8900,8925,40,123,1371637817⟩,
  ⟨8925,8950,40,123,1410173780⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part1_3 : List Row := [
  ⟨8950,8975,40,123,1449077141⟩,
  ⟨8975,9000,40,124,1413791104⟩,
  ⟨9000,9025,40,124,1452567787⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part1_4 : List Row := [
  ⟨9025,9050,40,124,1491692364⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
def sheet1 := part1_0 ++ part1_1 ++ part1_2 ++ part1_3 ++ part1_4

set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part2_0 : List Row := [
  ⟨9050,9075,40,125,1427316632⟩,
  ⟨9075,9100,40,125,1465975213⟩,
  ⟨9100,9125,40,125,1504974141⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part2_1 : List Row := [
  ⟨9125,9150,40,126,1466175195⟩,
  ⟨9150,9175,40,126,1504996821⟩,
  ⟨9175,9200,40,126,1544155765⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part2_2 : List Row := [
  ⟨9200,9225,40,127,1476104665⟩,
  ⟨9225,9250,40,127,1514781362⟩,
  ⟨9250,9275,40,127,1553780666⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part2_3 : List Row := [
  ⟨9275,9300,40,128,1501157752⟩,
  ⟨9300,9325,40,128,1539848494⟩,
  ⟨9325,9350,40,128,1578854691⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part2_4 : List Row := [
  ⟨9350,9375,40,129,1532472846⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
def sheet2 := part2_0 ++ part2_1 ++ part2_2 ++ part2_3 ++ part2_4

set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part3_0 : List Row := [
  ⟨9375,9400,40,129,1571238488⟩,
  ⟨9400,9425,40,129,1610308570⟩,
  ⟨9425,9450,40,130,1567440783⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part3_1 : List Row := [
  ⟨9450,9475,40,130,1606305724⟩,
  ⟨9475,9500,40,131,1554734448⟩,
  ⟨9500,9525,40,131,1593417231⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part3_2 : List Row := [
  ⟨9525,9550,40,131,1632413145⟩,
  ⟨9550,9575,40,132,1577409621⟩,
  ⟨9575,9600,40,132,1616114417⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part3_3 : List Row := [
  ⟨9600,9650,45,132,1660449050⟩,
  ⟨9650,9700,45,133,1643164952⟩,
  ⟨9700,9750,45,134,1639420299⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part3_4 : List Row := [
  ⟨9750,9800,45,134,1722212699⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
def sheet3 := part3_0 ++ part3_1 ++ part3_2 ++ part3_3 ++ part3_4

set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part4_0 : List Row := [
  ⟨9800,9850,45,135,1702338242⟩,
  ⟨9850,9900,45,136,1690240757⟩,
  ⟨9900,9950,45,136,1773266451⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part4_1 : List Row := [
  ⟨9950,10000,45,137,1761019717⟩,
  ⟨10000,10050,45,138,1745146640⟩,
  ⟨10050,10100,45,138,1828281310⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part4_2 : List Row := [
  ⟨10100,10150,45,139,1817314370⟩,
  ⟨10150,10200,45,140,1804607552⟩,
  ⟨10200,10250,45,141,1792294864⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part4_3 : List Row := [
  ⟨10250,10300,45,141,1875526397⟩,
  ⟨10300,10350,45,142,1856626794⟩,
  ⟨10350,10400,45,143,1856840112⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part4_4 : List Row := [
  ⟨10400,10450,45,143,1940494942⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
def sheet4 := part4_0 ++ part4_1 ++ part4_2 ++ part4_3 ++ part4_4

set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part5_0 : List Row := [
  ⟨10450,10500,45,144,1914178835⟩,
  ⟨10500,10550,45,145,1909782758⟩,
  ⟨10550,10600,45,145,1992957819⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part5_1 : List Row := [
  ⟨10600,10650,45,146,1973150169⟩,
  ⟨10650,10700,45,147,1956505257⟩,
  ⟨10700,10750,45,147,2039504516⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part5_2 : List Row := [
  ⟨10750,10800,45,148,2026469190⟩,
  ⟨10800,10850,47,149,1946032733⟩,
  ⟨10850,10900,47,149,2030138010⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part5_3 : List Row := [
  ⟨10900,10950,47,150,2028430979⟩,
  ⟨10950,11000,47,151,2006714279⟩,
  ⟨11000,11050,47,152,1991849420⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part5_4 : List Row := [
  ⟨11050,11100,47,152,2075362879⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
def sheet5 := part5_0 ++ part5_1 ++ part5_2 ++ part5_3 ++ part5_4

set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part6_0 : List Row := [
  ⟨11100,11150,47,153,2059497927⟩,
  ⟨11150,11200,47,154,2045416248⟩,
  ⟨11200,11250,47,154,2128728332⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part6_1 : List Row := [
  ⟨11250,11300,47,155,2112164617⟩,
  ⟨11300,11350,47,156,2104672891⟩,
  ⟨11350,11400,47,156,2187826881⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part6_2 : List Row := [
  ⟨11400,11450,47,157,2176000961⟩,
  ⟨11450,11500,47,158,2167948454⟩,
  ⟨11500,11550,47,158,2251293984⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part6_3 : List Row := [
  ⟨11550,11600,47,159,2236984270⟩,
  ⟨11600,11650,50,160,2157499006⟩,
  ⟨11650,11700,47,165,1864081471⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part6_4 : List Row := [
  ⟨11700,11750,47,166,1836842269⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
def sheet6 := part6_0 ++ part6_1 ++ part6_2 ++ part6_3 ++ part6_4

set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part7_0 : List Row := [
  ⟨11750,11800,47,166,1898483722⟩,
  ⟨11800,11850,47,167,1869862999⟩,
  ⟨11850,11900,47,168,1841417188⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part7_1 : List Row := [
  ⟨11900,11950,47,169,1816146940⟩,
  ⟨11950,12000,47,169,1878175946⟩,
  ⟨12000,12050,47,170,1852854385⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part7_2 : List Row := [
  ⟨12050,12100,50,170,1876616925⟩,
  ⟨12100,12150,50,170,1941351582⟩,
  ⟨12150,12200,50,172,1826692026⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part7_3 : List Row := [
  ⟨12200,12250,50,172,1885491079⟩,
  ⟨12250,12300,50,173,1859588153⟩,
  ⟨12300,12350,50,174,1832679836⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part7_4 : List Row := [
  ⟨12350,12400,50,175,1807195963⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
def sheet7 := part7_0 ++ part7_1 ++ part7_2 ++ part7_3 ++ part7_4

set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part8_0 : List Row := [
  ⟨12400,12450,50,175,1865876349⟩,
  ⟨12450,12500,50,176,1840327456⟩,
  ⟨12500,12550,50,177,1815473532⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part8_1 : List Row := [
  ⟨12550,12600,50,178,1790984809⟩,
  ⟨12600,12650,50,178,1846331621⟩,
  ⟨12650,12700,50,179,1822217671⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part8_2 : List Row := [
  ⟨12700,12750,50,180,1797846902⟩,
  ⟨12750,12800,50,181,1774701954⟩,
  ⟨12800,12850,50,182,1752042784⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part8_3 : List Row := [
  ⟨12850,12900,50,182,1807064412⟩,
  ⟨12900,12950,50,183,1786777165⟩,
  ⟨12950,13000,50,184,1764857489⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part8_4 : List Row := [
  ⟨13000,13050,50,184,1820318726⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
def sheet8 := part8_0 ++ part8_1 ++ part8_2 ++ part8_3 ++ part8_4

set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part9_0 : List Row := [
  ⟨13050,13100,50,185,1799210573⟩,
  ⟨13100,13150,54,185,1791957420⟩,
  ⟨13150,13200,54,187,1690604286⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part9_1 : List Row := [
  ⟨13200,13250,54,187,1743624481⟩,
  ⟨13250,13300,54,187,1797204324⟩,
  ⟨13300,13350,54,188,1775872825⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part9_2 : List Row := [
  ⟨13350,13400,54,189,1754740850⟩,
  ⟨13400,13450,54,189,1806436497⟩,
  ⟨13450,13500,54,190,1784294607⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part9_3 : List Row := [
  ⟨13500,13550,54,191,1763560151⟩,
  ⟨13550,13600,54,192,1742422378⟩,
  ⟨13600,13650,54,192,1794057355⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part9_4 : List Row := [
  ⟨13650,13700,54,193,1775339188⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
def sheet9 := part9_0 ++ part9_1 ++ part9_2 ++ part9_3 ++ part9_4

set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part10_0 : List Row := [
  ⟨13700,13750,54,194,1757084136⟩,
  ⟨13750,13800,54,195,1738013388⟩,
  ⟨13800,13850,56,195,1758826394⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part10_1 : List Row := [
  ⟨13850,13900,56,196,1739175980⟩,
  ⟨13900,13950,56,196,1789639533⟩,
  ⟨13950,14000,56,197,1770334324⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part10_2 : List Row := [
  ⟨14000,14050,56,198,1751590013⟩,
  ⟨14050,14100,56,198,1802779844⟩,
  ⟨14100,14150,56,199,1784672706⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part10_3 : List Row := [
  ⟨14150,14200,56,200,1766858180⟩,
  ⟨14200,14250,56,201,1749925728⟩,
  ⟨14250,14300,56,202,1734388823⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part10_4 : List Row := [
  ⟨14300,14350,59,202,1754311724⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
def sheet10 := part10_0 ++ part10_1 ++ part10_2 ++ part10_3 ++ part10_4

set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part11_0 : List Row := [
  ⟨14350,14400,59,202,1803849766⟩,
  ⟨14400,14450,59,203,1786573767⟩,
  ⟨14450,14500,59,204,1768849772⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part11_1 : List Row := [
  ⟨14500,14550,59,205,1752445917⟩,
  ⟨14550,14600,59,206,1737106853⟩,
  ⟨14600,14650,59,206,1786233866⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part11_2 : List Row := [
  ⟨14650,14700,59,207,1770975249⟩,
  ⟨14700,14750,59,208,1755985044⟩,
  ⟨14750,14800,61,207,1812434122⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part11_3 : List Row := [
  ⟨14800,14850,61,208,1794356038⟩,
  ⟨14850,14900,61,209,1780654668⟩,
  ⟨14900,14950,61,210,1781709699⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part11_4 : List Row := [
  ⟨14950,15000,61,211,1765088409⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
def sheet11 := part11_0 ++ part11_1 ++ part11_2 ++ part11_3 ++ part11_4

set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part12_0 : List Row := [
  ⟨15000,15050,61,212,1748054542⟩,
  ⟨15050,15100,61,212,1795649090⟩,
  ⟨15100,15150,61,213,1779832381⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part12_1 : List Row := [
  ⟨15150,15200,61,214,1764514718⟩,
  ⟨15200,15250,61,214,1812426087⟩,
  ⟨15250,15300,61,215,1797119523⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part12_2 : List Row := [
  ⟨15300,15350,65,215,1790937904⟩,
  ⟨15350,15400,65,215,1837752819⟩,
  ⟨15400,15450,65,216,1821133081⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part12_3 : List Row := [
  ⟨15450,15500,65,217,1805067886⟩,
  ⟨15500,15550,65,218,1789427276⟩,
  ⟨15550,15600,65,218,1836122231⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part12_4 : List Row := [
  ⟨15600,15650,65,219,1820901283⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
def sheet12 := part12_0 ++ part12_1 ++ part12_2 ++ part12_3 ++ part12_4

set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part13_0 : List Row := [
  ⟨15650,15700,65,220,1806094750⟩,
  ⟨15700,15750,65,221,1791645372⟩,
  ⟨15750,15800,65,222,1777593664⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part13_1 : List Row := [
  ⟨15800,15850,65,222,1823951623⟩,
  ⟨15850,15900,67,222,1822257039⟩,
  ⟨15900,15950,67,223,1807161763⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part13_2 : List Row := [
  ⟨15950,16000,67,224,1792480406⟩,
  ⟨16000,16050,67,225,1778158061⟩,
  ⟨16050,16100,67,225,1823484464⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part13_3 : List Row := [
  ⟨16100,16150,67,226,1809365502⟩,
  ⟨16150,16200,67,227,1795693244⟩,
  ⟨16200,16250,68,227,1818601552⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part13_4 : List Row := [
  ⟨16250,16300,68,228,1804656832⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
def sheet13 := part13_0 ++ part13_1 ++ part13_2 ++ part13_3 ++ part13_4

set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part14_0 : List Row := [
  ⟨16300,16350,68,229,1791048486⟩,
  ⟨16350,16400,68,230,1777816056⟩,
  ⟨16400,16450,68,230,1822501744⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part14_1 : List Row := [
  ⟨16450,16500,68,231,1809301317⟩,
  ⟨16500,16550,68,232,1796581828⟩,
  ⟨16550,16600,69,232,1797085292⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part14_2 : List Row := [
  ⟨16600,16650,69,233,1783768448⟩,
  ⟨16650,16700,69,234,1770582690⟩,
  ⟨16700,16750,69,234,1814835209⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part14_3 : List Row := [
  ⟨16750,16800,69,235,1801587821⟩,
  ⟨16800,16850,69,236,1788936045⟩,
  ⟨16850,16900,69,237,1776677595⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private def part14_4 : List Row := [
  ⟨16900,16950,69,238,1764678393⟩]
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
def sheet14 := part14_0 ++ part14_1 ++ part14_2 ++ part14_3 ++ part14_4

set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
def testRows := sheet0 ++ sheet1 ++ sheet2 ++ sheet3 ++ sheet4 ++ sheet5 ++ sheet6 ++ sheet7 ++ sheet8 ++ sheet9 ++ sheet10 ++ sheet11 ++ sheet12 ++ sheet13 ++ sheet14

set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check0_0 : part0_0.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check0_1 : part0_1.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check0_2 : part0_2.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check0_3 : part0_3.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check0_4 : part0_4.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
theorem paid0 : sheet0.all Row.paid = true := by
  have hh : sheet0.all Row.rapid = true := by
    simp only [sheet0,List.all_append,Bool.true_and,check0_0,check0_1,check0_2,check0_3,check0_4]
  exact List.all_eq_true.mpr (fun r hr => Row.rapid_paid r (List.all_eq_true.mp hh _ hr))

set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check1_0 : part1_0.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check1_1 : part1_1.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check1_2 : part1_2.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check1_3 : part1_3.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check1_4 : part1_4.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
theorem paid1 : sheet1.all Row.paid = true := by
  have hh : sheet1.all Row.rapid = true := by
    simp only [sheet1,List.all_append,Bool.true_and,check1_0,check1_1,check1_2,check1_3,check1_4]
  exact List.all_eq_true.mpr (fun r hr => Row.rapid_paid r (List.all_eq_true.mp hh _ hr))

set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check2_0 : part2_0.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check2_1 : part2_1.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check2_2 : part2_2.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check2_3 : part2_3.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check2_4 : part2_4.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
theorem paid2 : sheet2.all Row.paid = true := by
  have hh : sheet2.all Row.rapid = true := by
    simp only [sheet2,List.all_append,Bool.true_and,check2_0,check2_1,check2_2,check2_3,check2_4]
  exact List.all_eq_true.mpr (fun r hr => Row.rapid_paid r (List.all_eq_true.mp hh _ hr))

set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check3_0 : part3_0.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check3_1 : part3_1.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check3_2 : part3_2.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check3_3 : part3_3.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check3_4 : part3_4.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
theorem paid3 : sheet3.all Row.paid = true := by
  have hh : sheet3.all Row.rapid = true := by
    simp only [sheet3,List.all_append,Bool.true_and,check3_0,check3_1,check3_2,check3_3,check3_4]
  exact List.all_eq_true.mpr (fun r hr => Row.rapid_paid r (List.all_eq_true.mp hh _ hr))

set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check4_0 : part4_0.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check4_1 : part4_1.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check4_2 : part4_2.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check4_3 : part4_3.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check4_4 : part4_4.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
theorem paid4 : sheet4.all Row.paid = true := by
  have hh : sheet4.all Row.rapid = true := by
    simp only [sheet4,List.all_append,Bool.true_and,check4_0,check4_1,check4_2,check4_3,check4_4]
  exact List.all_eq_true.mpr (fun r hr => Row.rapid_paid r (List.all_eq_true.mp hh _ hr))

set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check5_0 : part5_0.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check5_1 : part5_1.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check5_2 : part5_2.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check5_3 : part5_3.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check5_4 : part5_4.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
theorem paid5 : sheet5.all Row.paid = true := by
  have hh : sheet5.all Row.rapid = true := by
    simp only [sheet5,List.all_append,Bool.true_and,check5_0,check5_1,check5_2,check5_3,check5_4]
  exact List.all_eq_true.mpr (fun r hr => Row.rapid_paid r (List.all_eq_true.mp hh _ hr))

set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check6_0 : part6_0.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check6_1 : part6_1.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check6_2 : part6_2.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check6_3 : part6_3.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check6_4 : part6_4.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
theorem paid6 : sheet6.all Row.paid = true := by
  have hh : sheet6.all Row.rapid = true := by
    simp only [sheet6,List.all_append,Bool.true_and,check6_0,check6_1,check6_2,check6_3,check6_4]
  exact List.all_eq_true.mpr (fun r hr => Row.rapid_paid r (List.all_eq_true.mp hh _ hr))

set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check7_0 : part7_0.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check7_1 : part7_1.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check7_2 : part7_2.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check7_3 : part7_3.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check7_4 : part7_4.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
theorem paid7 : sheet7.all Row.paid = true := by
  have hh : sheet7.all Row.rapid = true := by
    simp only [sheet7,List.all_append,Bool.true_and,check7_0,check7_1,check7_2,check7_3,check7_4]
  exact List.all_eq_true.mpr (fun r hr => Row.rapid_paid r (List.all_eq_true.mp hh _ hr))

set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check8_0 : part8_0.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check8_1 : part8_1.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check8_2 : part8_2.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check8_3 : part8_3.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check8_4 : part8_4.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
theorem paid8 : sheet8.all Row.paid = true := by
  have hh : sheet8.all Row.rapid = true := by
    simp only [sheet8,List.all_append,Bool.true_and,check8_0,check8_1,check8_2,check8_3,check8_4]
  exact List.all_eq_true.mpr (fun r hr => Row.rapid_paid r (List.all_eq_true.mp hh _ hr))

set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check9_0 : part9_0.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check9_1 : part9_1.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check9_2 : part9_2.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check9_3 : part9_3.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check9_4 : part9_4.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
theorem paid9 : sheet9.all Row.paid = true := by
  have hh : sheet9.all Row.rapid = true := by
    simp only [sheet9,List.all_append,Bool.true_and,check9_0,check9_1,check9_2,check9_3,check9_4]
  exact List.all_eq_true.mpr (fun r hr => Row.rapid_paid r (List.all_eq_true.mp hh _ hr))

set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check10_0 : part10_0.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check10_1 : part10_1.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check10_2 : part10_2.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check10_3 : part10_3.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check10_4 : part10_4.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
theorem paid10 : sheet10.all Row.paid = true := by
  have hh : sheet10.all Row.rapid = true := by
    simp only [sheet10,List.all_append,Bool.true_and,check10_0,check10_1,check10_2,check10_3,check10_4]
  exact List.all_eq_true.mpr (fun r hr => Row.rapid_paid r (List.all_eq_true.mp hh _ hr))

set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check11_0 : part11_0.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check11_1 : part11_1.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check11_2 : part11_2.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check11_3 : part11_3.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check11_4 : part11_4.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
theorem paid11 : sheet11.all Row.paid = true := by
  have hh : sheet11.all Row.rapid = true := by
    simp only [sheet11,List.all_append,Bool.true_and,check11_0,check11_1,check11_2,check11_3,check11_4]
  exact List.all_eq_true.mpr (fun r hr => Row.rapid_paid r (List.all_eq_true.mp hh _ hr))

set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check12_0 : part12_0.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check12_1 : part12_1.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check12_2 : part12_2.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check12_3 : part12_3.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check12_4 : part12_4.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
theorem paid12 : sheet12.all Row.paid = true := by
  have hh : sheet12.all Row.rapid = true := by
    simp only [sheet12,List.all_append,Bool.true_and,check12_0,check12_1,check12_2,check12_3,check12_4]
  exact List.all_eq_true.mpr (fun r hr => Row.rapid_paid r (List.all_eq_true.mp hh _ hr))

set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check13_0 : part13_0.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check13_1 : part13_1.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check13_2 : part13_2.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check13_3 : part13_3.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check13_4 : part13_4.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
theorem paid13 : sheet13.all Row.paid = true := by
  have hh : sheet13.all Row.rapid = true := by
    simp only [sheet13,List.all_append,Bool.true_and,check13_0,check13_1,check13_2,check13_3,check13_4]
  exact List.all_eq_true.mpr (fun r hr => Row.rapid_paid r (List.all_eq_true.mp hh _ hr))

set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check14_0 : part14_0.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check14_1 : part14_1.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check14_2 : part14_2.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check14_3 : part14_3.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
private theorem check14_4 : part14_4.all Row.rapid = true := by decide +kernel
set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
theorem paid14 : sheet14.all Row.paid = true := by
  have hh : sheet14.all Row.rapid = true := by
    simp only [sheet14,List.all_append,Bool.true_and,check14_0,check14_1,check14_2,check14_3,check14_4]
  exact List.all_eq_true.mpr (fun r hr => Row.rapid_paid r (List.all_eq_true.mp hh _ hr))

set_option maxHeartbeats 56000000 in
set_option maxRecDepth 100000 in
theorem testRows_paid : testRows.all Row.paid = true := by
  simp only [testRows,List.all_append,Bool.true_and,paid0,paid1,paid2,paid3,paid4,paid5,paid6,paid7,paid8,paid9,paid10,paid11,paid12,paid13,paid14]

end SignedReflection.Reciprocal.Micro
end

/- Chen.Intervals.S03.S03Match -/
section
namespace SignedReflection.Reciprocal.Micro
open SpectralChen.Lanes
open SpectralChen.Intervals.Rows.Ordered.Micro (current)
open SpectralChen.Resolvent.Finite.Micro (coeffCheck)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
def intervalChain (a : ℕ) : List Row → Bool
  | [] => decide (16912 ≤ a)
  | r::rs => decide (a = r.lo ∧ a < r.hi) && intervalChain r.hi rs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
theorem ordered : intervalChain 8400 testRows = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
theorem intervalChain_cover {L : ℝ} (h' : L < 42.28) (rs : List Row) (a : ℕ)
    (h : (a:ℝ)/400 ≤ L) (hc : intervalChain a rs = true) :
    ∃ r ∈ rs, r.lo/400 ≤ L ∧ L ≤ r.hi/400 := by
  induction rs generalizing a with
  | nil =>
    have hb : 16912 ≤ a := of_decide_eq_true hc
    have hh : (16912:ℝ) ≤ a := by exact_mod_cast hb
    linarith
  | cons r rs ih =>
    rw [intervalChain,Bool.and_eq_true] at hc
    obtain ⟨ha,hb⟩ := of_decide_eq_true hc.1
    rcases le_total L ((r.hi:ℝ)/400) with hl|hl
    · exact ⟨r,List.mem_cons_self,ha ▸ h,hl⟩
    obtain ⟨s,hs,hl,hu⟩ := ih r.hi hl hc.2
    exact ⟨s,List.mem_cons_of_mem _ hs,hl,hu⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
theorem span {x : ℝ} (ha : 21 ≤ x) (hb : x < 42.28) :
    ∃ r ∈ testRows, r.lo/400 ≤ x ∧ x ≤ r.hi/400 :=
  intervalChain_cover hb testRows 8400 (by push_cast; linarith) ordered

set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
def packet (p : SpectralChen.Intervals.Rows.Ordered.Lower.Row) := SpectralChen.Resolvent.Finite.Micro.reflected p (highM p)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
def alignedPrice (p : SpectralChen.Intervals.Rows.Ordered.Lower.Row) (k : ℕ) := highM p*(SpectralChen.Lanes.S+fetch (packet p).initial.u k)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
def accepts (r : Row) (p : SpectralChen.Intervals.Rows.Ordered.Lower.Row) : Bool :=
  r.lo == p.lo && r.hi == p.hi && r.iz == p.iz && r.iy == p.iy &&
  coeffCheck p && (packet p).check &&
  decide (SpectralChen.Lanes.S ≤ 8*highM p ∧ r.k < (packet p).n ∧ 100*SpectralChen.Lanes.S^2 + 10^10*alignedPrice p r.k ≤ r.m*SpectralChen.Lanes.S^2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
def booked (r : Row) : Bool :=
  if r.lo < 11650 then rows.contains r else current.any (accepts r)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
theorem booked0 : sheet0.all booked = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
theorem booked1 : sheet1.all booked = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
theorem booked2 : sheet2.all booked = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
theorem booked3 : sheet3.all booked = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
theorem booked4 : sheet4.all booked = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
theorem booked5 : sheet5.all booked = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
theorem booked6 : sheet6.all booked = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
theorem booked7 : sheet7.all booked = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
theorem booked8 : sheet8.all booked = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
theorem booked9 : sheet9.all booked = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
theorem booked10 : sheet10.all booked = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
theorem booked11 : sheet11.all booked = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
theorem booked12 : sheet12.all booked = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
theorem booked13 : sheet13.all booked = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
theorem booked14 : sheet14.all booked = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
theorem testRows_booked : testRows.all booked = true := by
  simp only [testRows,List.all_append,Bool.true_and,booked0,booked1,booked2,booked3,booked4,booked5,booked6,booked7,booked8,booked9,booked10,booked11,booked12,booked13,booked14]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
theorem lookup {r : Row} (hr : r ∈ testRows) :
    r ∈ rows ∨ ∃ p ∈ current, accepts r p = true := by
  have hh := List.all_eq_true.mp testRows_booked r hr
  unfold booked at hh
  split at hh
  · left; simpa using hh
  exact Or.inr (List.any_eq_true.mp hh)

end SignedReflection.Reciprocal.Micro
end

/- Chen.Intervals.S03.S03Upper -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro
open SpectralChen.Lanes
open SpectralChen.Intervals.Rows (B B_pos tripleWeight)
open SpectralChen.Intervals.Rows.Ordered (Cell)
open SpectralChen.Intervals.Rows.Ordered.Micro (Matches current)
open SpectralChen.Resolvent.Finite.Micro (triple_bound)
open SignedReflection.Targets Real

set_option maxHeartbeats 1500000 in
theorem upper_price {r : Row} {p : SpectralChen.Intervals.Rows.Ordered.Lower.Row} {N : ℕ} (g : GRH)
    (h : r.Scene N) (hp : p ∈ current) (hacc : accepts r p = true)
    (mass : ∀ c : Cell, Matches c p → c.L N (fun _ => 1) ≤ (N:ℝ)/6*((highM p:ℝ)/SpectralChen.Lanes.S)) :
    tripleWeight .first N (exp r.Z) (exp r.Y) ≤ B .first N (exp r.Z)*r.refund := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hacc
  obtain ⟨⟨⟨⟨⟨⟨hlo,hhi⟩,hiz⟩,hiy⟩,hcoef⟩,hcheck⟩,hm,hfit,hfee⟩ := hacc
  let c : Cell := ⟨r.Z,r.Y,(r.hi:ℝ)/400,1/16,by norm_num,
    by linarith only [h.hb,h.log_bounds.1],h.lengths.1.trans r.T_le⟩
  have hc : Matches c p := ⟨rfl,by dsimp [c]; rw [hhi],
      by dsimp [c,Row.Y]; rw [hiy],by dsimp [c,Row.Z]; rw [hiz]⟩
  have hk : (r.k:ℝ)*(1/(64:ℝ)) ≤ (p.lo:ℝ)/800 := by
    have ht : (r.k:ℝ)*25 ≤ r.lo*2 := by exact_mod_cast Nat.div_mul_le_self (r.lo*2) 25
    rw [←hlo]
    linarith only [ht]
  have H := triple_bound g hp hc h.hn (by rw [←hlo]; exact h.ha)
    (by rw [←hhi]; exact h.hb) hm (mass _ hc) hcoef hcheck hk
  change tripleWeight .first N (exp r.Z) (exp r.Y) / B .first N (exp r.Z) ≤
    1/10^8 + ((highM p:ℝ)/SpectralChen.Lanes.S)*(1+(view (packet p).n 1.015 (packet p).initial r.k).1) at H
  rw [view_at _ _ hfit] at H
  rw [mul_comm,←div_le_iff₀ (B_pos h.hn _ _)]
  apply H.trans
  unfold alignedPrice at hfee
  have hf' : (100:ℝ)*(SpectralChen.Lanes.S:ℝ)^2 + 10^10*(highM p*(SpectralChen.Lanes.S+(fetch (packet p).initial.u r.k:ℝ))) ≤
      r.m*(SpectralChen.Lanes.S:ℝ)^2 := by exact_mod_cast hfee
  rw [fetch_lane] at hf'
  have hs := SpectralChen.Lanes.positive
  dsimp only [val,Row.refund]
  field_simp
  linarith only [hf']

end SignedReflection.Reciprocal.Micro
end
end

/- Chen.Estimates.Early.ReciprocalHighCore -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro
open Real SpectralChen.Intervals.Rows SignedReflection.Targets
open Ordered (Cell)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 32768 in
def highD (p : Ordered.Lower.Row) := 4*p.hi/25
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 32768 in
def highY (p : Ordered.Lower.Row) := 4*p.iy-4
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 32768 in
def highZ (p : Ordered.Lower.Row) := 4*p.iz
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 32768 in
def highEnough (p : Ordered.Lower.Row) (D : ℕ) := decide
  (6*p.hi * upperPay (highZ p) (highY p) (highD p) D * 2^52 ≤ 64*400*E^4*highM p)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 32768 in
def highOK (p : Ordered.Lower.Row) : Bool :=
  let z := highZ p
  let y := highY p
  let d := highD p
  let b := d-z-2*y
  decide (152 ≤ z ∧ 256 ≤ y ∧ y+4 = 4*p.iy ∧ d*400 = 64*p.hi ∧
    d*400 ≤ 64*p.lo+3200 ∧ d ≤ 2*y+8+834 ∧ b<1024 ∧ 8 ≤ d ∧ p.hi ≤ 43*400 ∧
    vec 1 (upperR y) b * (1024*2^32) < R ∧
    vec 1 (upperQ z (d-2*y-8-z)) (d-2*y-8-z) * vec 1 (upperR y) b *
      vec 1 (upperFn y b) (b+1) < radix) &&
    highEnough p d && highEnough p (d-2) && highEnough p (d-4) && highEnough p (d-6)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 32768 in
theorem high_row (G : GRH) {p : Ordered.Lower.Row} {c : Ordered.Cell}
    (h : highOK p = true) (hm : Ordered.Micro.Matches c p)
    (N : ℕ) (hn : 0 < N) (ha : (p.lo:ℝ)/400 ≤ log N) (hb : log N ≤ (p.hi:ℝ)/400) :
    c.L N (fun _ => 1) ≤ (N:ℝ)/6 * ((highM p:ℝ)/2^52) := by
  simp only [highOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hz,hy,hY,hD,hA,hq,hu,hl,hh,hcap,hsafe⟩,h₁⟩,h₂⟩,h₃⟩,h₄⟩ := h
  have hD' : (highD p:ℝ)*400=64*p.hi := by exact_mod_cast hD
  have hA' : (highD p:ℝ)*400≤64*p.lo+3200 := by exact_mod_cast hA
  obtain ⟨hH,hb',hy',hz'⟩ := hm
  have hg : GridBox c (highZ p) (highY p) (highD p) 4 := by
    refine ⟨hz,hy,?_,?_,?_,?_,by omega,hq⟩
    · simp [hz',highZ];ring
    · rw [hy',hH]
      linarith [show (highY p:ℝ)+4 = 4*p.iy by exact_mod_cast hY]
    · rw [hb']; linarith
    · rw [hH];norm_num
  have hw : ∃ D, D ≤ highD p ∧ highEnough p D = true ∧ Window c N D 5 w43 := by
    have hwin : ∃ C T : ℕ, c.b ≤ C ∧ Prices C 5 T w43 := by
      refine ⟨43,31,?_,prices43⟩
      rw [hb'];push_cast
      linarith [show (p.hi:ℝ) ≤ 43*400 by exact_mod_cast hh]
    rcases le_total (highD p:ℝ) (64*log N+2) with h₀|h₀
    · exact ⟨_,le_rfl,h₁,by push_cast;linarith,by linarith,hwin⟩
    rcases le_total (highD p:ℝ) (64*log N+4) with h₀'|h₀'
    · refine ⟨highD p-2,by omega,h₂,?_,?_,hwin⟩ <;>
        rw [Nat.cast_sub (by omega : 2 ≤ highD p)] <;> push_cast <;> linarith
    rcases le_total (highD p:ℝ) (64*log N+6) with h₀''|h₀''
    · refine ⟨highD p-4,by omega,h₃,?_,?_,hwin⟩ <;>
        rw [Nat.cast_sub (by omega : 4 ≤ highD p)] <;> push_cast <;> linarith
    · refine ⟨highD p-6,by omega,h₄,?_,?_,hwin⟩ <;>
        rw [Nat.cast_sub (by omega : 6 ≤ highD p)] <;> push_cast <;> linarith
  obtain ⟨D,hD,hfit,hw⟩ := hw
  apply (upper_actual G hg hw hn hD hu hcap hsafe).trans
  have hcost : 6*p.hi * upperPay (highZ p) (highY p) (highD p) D * 2^52 ≤
      64*400*E^4*highM p := of_decide_eq_true hfit
  have he : 6*(p.hi:ℝ) * upperPay (highZ p) (highY p) (highD p) D * 2^52 ≤
      64*400*(E:ℝ)^4*highM p := by exact_mod_cast hcost
  rw [hb']
  have hE := E_pos
  field_simp
  linarith
end SignedReflection.Reciprocal.Micro
end
end

/- Chen.Intervals.S09.S09 -/
section
namespace SignedReflection.Reciprocal.S09
open SpectralChen.Resolvent.Finite
open SignedReflection.Packets.Quantitative SignedReflection.Targets Real

theorem all_certificates (i : ℕ) (hi : i < 10) : Verify i = true := by
  interval_cases i
  · exact cert0
  · exact cert1
  · exact cert2
  · exact cert3
  · exact cert4
  · exact cert5
  · exact cert6
  · exact cert7
  · exact cert8
  · exact cert9

theorem range (G : GRH) (N : ℕ) (hn : 4 ≤ N) (he : Even N) (ha : 106 ≤ log N)
    (hb : log N ≤ 4600) : (N:ℝ)/(1000*(log N)^2) < Rstar N := by
  obtain ⟨r,hr,hl,hu⟩ := cover ha hb
  exact complete G hr hn he hl hu (all_certificates _ (row_entry hr).1)

theorem s09 : RangeBound 106 4600 :=
  fun G N hn he ha hb => range G N hn he ha hb.le

theorem above106 (G : GRH) (N : ℕ) (hn : 4 ≤ N) (he : Even N) (h : 106 ≤ log N) :
    (N:ℝ)/(1000*(log N)^2) < Rstar N := by
  rcases le_total (log N) 4600 with h'|h'
  · exact range G N hn he h h'
  · exact SignedReflection.Packets.HalfLine.common_bound G N he h'

end SignedReflection.Reciprocal.S09
end
