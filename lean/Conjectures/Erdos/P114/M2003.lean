import Conjectures.Erdos.P114.M1026
import Conjectures.Erdos.P114.M1720
import Conjectures.Erdos.P114.M0463
import Conjectures.Erdos.P114.M0565
section
noncomputable section
open Set
open scoped ENNReal
namespace EHP.Certificates.QuinticDisk
open QuinticSineGrid (angle)
open QuinticPaired (quarter quarter_valid)
open QuinticQuarter (height)
def Box.Contains (b : Box) (t s k : ℝ) : Prop :=
  t ∈ Icc (angle b.yl) (angle b.yu) ∧
    b.s.Contains (65536*s) ∧ b.k.Contains (65536*k)
theorem angle_mono : Monotone angle := by
  intro i j hij
  unfold angle
  gcongr
theorem angle_last : angle 256 = Real.pi/2 := by unfold angle; norm_num; ring
private theorem endpoint (i : ℕ) (hi : i≤256) :
    |65536*Real.sin (angle i)-(quarter i:ℝ)| ≤ 2 := by
  have h := QuinticSineGrid.sample_correct quarter quarter_valid i
  simpa only [QuinticSineGrid.sample,Nat.mod_eq_of_lt (show i<1024 by omega),ite_eq_left hi] using h
theorem arc_enclosure {l u : ℕ} (hl : l≤256) (hu : u≤256) {r : ℝ} (hr : r∈Icc (0:ℝ) 1)
    (h : r∈Icc (Real.sin (angle l)) (Real.sin (angle u))) : (arc l u).Contains (65536*r) := by
  obtain ⟨a,_⟩ := abs_le.mp (endpoint l hl)
  obtain ⟨_,b⟩ := abs_le.mp (endpoint u hu)
  simp only [arc,IntSpan.Contains,Int.cast_max,Int.cast_min,Int.cast_zero,Int.cast_sub,
    Int.cast_add,Int.cast_ofNat,max_le_iff,le_min_iff]
  exact ⟨⟨by linarith only [hr.1],by linarith only [a,h.1]⟩,
    ⟨by linarith only [hr.2],by linarith only [b,h.2]⟩⟩
private theorem sine_enclosure (l u : ℕ) (hlu : l≤u) (hu : u≤256) (t : ℝ)
    (ht : t∈Icc (angle l) (angle u)) : (arc l u).Contains (65536*Real.sin t) := by
  have hl₀ : 0≤angle l := by unfold angle; positivity
  have ht₀ := hl₀.trans ht.1
  have hu₁ : angle u ≤ Real.pi/2 := angle_last ▸ angle_mono hu
  have ht₁ := ht.2.trans hu₁
  exact arc_enclosure (hlu.trans hu) hu
    ⟨Real.sin_nonneg_of_mem_Icc ⟨ht₀,by linarith only [ht₁,Real.pi_pos]⟩,Real.sin_le_one _⟩
    ⟨Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [hl₀,Real.pi_pos]) ht₁ ht.1,
     Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [ht₀,Real.pi_pos]) hu₁ ht.2⟩
private theorem complement (i : ℕ) (hi : i≤256) : angle (256-i)=Real.pi/2-angle i := by
  simp only [angle,Nat.cast_sub hi,Nat.cast_ofNat]
  ring
private theorem int_half {a : IntSpan} {u : ℝ} (h : a.Contains u) :
    (half a false).Contains u ∨ (half a true).Contains u := by
  by_cases q : u ≤ (((a.lo+a.hi)/2 : ℤ):ℝ)
  · exact Or.inl ⟨h.1,q⟩
  · exact Or.inr ⟨le_of_not_ge q,h.2⟩
private theorem child_contains (a : Axis) {b : Box} {t s k : ℝ} (h : b.Contains t s k) :
    (child b a false).Contains t s k ∨ (child b a true).Contains t s k := by
  obtain ⟨ht,hs,hk⟩ := h
  cases a with
  | angle =>
    by_cases q : t ≤ angle ((b.yl+b.yu)/2)
    · exact Or.inl ⟨⟨ht.1,q⟩,hs,hk⟩
    · exact Or.inr ⟨⟨le_of_not_ge q,ht.2⟩,hs,hk⟩
  | imagPart =>
    exact (int_half hs).imp (fun h' => ⟨ht,h',hk⟩) (fun h' => ⟨ht,h',hk⟩)
  | realPart =>
    exact (int_half hk).imp (fun h' => ⟨ht,hs,h'⟩) (fun h' => ⟨ht,hs,h'⟩)
theorem Tree.width_lower {R : IntSpan} {q : ℕ} (tree : Tree) {b : Box}
    (ok : tree.check R q b = true) {t s k r : ℝ} (point : b.Contains t s k)
    (disk : 81*(s^2+k^2)≤169) (hr : R.Contains (65536*r)) :
    ENNReal.ofReal (height q) ≤ quinticCartesianWidth (Real.sin t) (Real.cos t) s k r +
      quinticCartesianWidth (Real.cos t) (Real.sin t) s (-k) r := by
  induction tree generalizing b with
  | outside =>
    have hn : (169:ℤ)*65536^2 < 81*(b.s.square.lo+b.k.square.lo) := of_decide_eq_true ok
    have hh : (169:ℝ)*65536^2 < 81*((b.s.square.lo:ℝ)+(b.k.square.lo:ℝ)) := by exact_mod_cast hn
    exfalso
    linarith only [hh,(IntSpan.square_mem point.2.1).1,(IntSpan.square_mem point.2.2).1,disk]
  | leaf v =>
    simp only [Tree.check,checkWitness,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at ok
    obtain ⟨hlu,hu,hq,h₁,h₂,h₃,h₄⟩ := ok
    obtain ⟨ht,hs,hk⟩ := point
    have hl' : b.yl≤256 := by omega
    have hu' : b.yu≤256 := by omega
    have hy := sine_enclosure b.yl b.yu hlu hu' t ht
    have ht' : Real.pi/2-t ∈ Icc (QuinticSineGrid.angle (256-b.yu)) (QuinticSineGrid.angle (256-b.yl)) := by
      rw [complement _ hu',complement _ hl']
      exact ⟨sub_le_sub_left ht.2 _,sub_le_sub_left ht.1 _⟩
    have hx := sine_enclosure (256-b.yu) (256-b.yl) (by omega) (by omega) _ ht'
    rw [Real.sin_pi_div_two_sub] at hx
    apply (ENNReal.ofReal_le_ofReal (show height q≤height v.units by unfold height; gcongr)).trans
    exact QuinticHalf.four_channel_lower v hy hx hs hk hr h₁ h₂ h₃ h₄
  | angle l r ih₁ ih₂ =>
    rcases Bool.and_eq_true_iff.mp ok with ⟨h₁,h₂⟩
    exact (child_contains .angle point).elim (ih₁ h₁) (ih₂ h₂)
  | imagPart l r ih₁ ih₂ =>
    rcases Bool.and_eq_true_iff.mp ok with ⟨h₁,h₂⟩
    exact (child_contains .imagPart point).elim (ih₁ h₁) (ih₂ h₂)
  | realPart l r ih₁ ih₂ =>
    rcases Bool.and_eq_true_iff.mp ok with ⟨h₁,h₂⟩
    exact (child_contains .realPart point).elim (ih₁ h₁) (ih₂ h₂)
end EHP.Certificates.QuinticDisk
end
end
section
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace EHP.Certificates.QuinticDisk
open QuinticSineGrid (angle)
open QuinticQuarter (edge height)
private theorem at_edge (i : ℕ) : angle (4*i)=edge i := by
  unfold angle edge
  push_cast
  ring
private theorem radial_enclosure (i : ℕ) (hi : i<64) (r : ℝ) (hr : r∈Icc (0:ℝ) 1)
    (hb : r∈Icc (Real.sin (edge i)) (Real.sin (edge (i+1)))) :
    (radial (i/2)).Contains (65536*r) := by
  have hl : 8*(i/2) ≤ 4*i := by omega
  have hu : 4*(i+1) ≤ 8*(i/2+1) := by omega
  have hm : 8*(i/2+1) ≤ 256 := by omega
  have ha : 0 ≤ angle (8*(i/2)) := by unfold angle; positivity
  have he : 0 ≤ edge (i+1) := (QuinticQuarter.edge_quadrant _ hi).1
  apply arc_enclosure (by omega) hm hr
  constructor
  · apply le_trans _ hb.1
    rw [←at_edge]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [ha,Real.pi_pos])
      (angle_last ▸ angle_mono (by omega)) (angle_mono hl)
  · apply hb.2.trans
    rw [←at_edge] at he ⊢
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [he,Real.pi_pos])
      (angle_last ▸ angle_mono hm) (angle_mono hu)
private theorem root_contains {t s k : ℝ} (ht : t∈Icc (0:ℝ) (Real.pi/4))
    (hd : 81*(s^2+k^2)≤169) : root.Contains t s k := by
  have hs : |s| ≤ 3/2 := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤3/2)).mp
    (by rw [sq_abs]; nlinarith only [hd,sq_nonneg k])
  have hk : |k| ≤ 3/2 := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤3/2)).mp
    (by rw [sq_abs]; nlinarith only [hd,sq_nonneg s])
  have hstart : angle 0=0 := by simp [angle]
  have hend : angle 128=Real.pi/4 := by dsimp [angle]; ring
  obtain ⟨hs₀,hs₁⟩ := abs_le.mp hs
  obtain ⟨hk₀,hk₁⟩ := abs_le.mp hk
  refine ⟨by simpa only [root,hstart,hend] using ht,?_,?_⟩
  · change ((-98304:ℤ):ℝ)≤65536*s ∧ 65536*s≤((98304:ℤ):ℝ)
    push_cast
    constructor <;> linarith
  · change ((-98304:ℤ):ℝ)≤65536*k ∧ 65536*k≤((98304:ℤ):ℝ)
    push_cast
    constructor <;> linarith
theorem paired_width {i q : ℕ} (hi : i<64) (row : Covered (i/2) q root)
    (α f θ r : ℝ) (hf : f∈Icc (0:ℝ) (13/9)) (hr : r∈Icc (0:ℝ) 1)
    (hb : r∈Icc (Real.sin (edge i)) (Real.sin (edge (i+1)))) :
    ENNReal.ofReal (height q) ≤ quinticPairedWidth α f θ r := by
  obtain ⟨tree,ok⟩ := row
  obtain ⟨s,k,H,he⟩ := quintic_paired_width_disk α f θ r
  obtain ⟨t,ht,hdir⟩ := QuinticQuarter.phase_octant (5*θ+α)
  have hsq := pow_le_pow_left₀ hf.1 hf.2 2
  have d : 81*(s^2+k^2)≤169 := by rw [H]; linarith only [hsq]
  have dn : 81*(s^2+(-k)^2)≤169 := by simpa only [neg_sq] using d
  have rad := radial_enclosure i hi r hr hb
  rw [he]
  rcases hdir with ⟨hs,hc⟩ | ⟨hs,hc⟩
  · simpa only [hs,hc] using tree.width_lower ok (root_contains ht d) d rad
  · rw [add_comm]
    simpa only [hs,hc,neg_neg] using tree.width_lower ok (root_contains ht dn) dn rad
theorem area_from_rows (v : ℕ → ℕ) (rows : ∀ i<32, Covered i (v i) root)
    (α β f : ℝ) (hf : f∈Icc (0:ℝ) (13/9)) :
    ENNReal.ofReal (((∑ i ∈ Finset.range 64, v (i/2) : ℕ):ℝ)/512*(Real.pi/128)) ≤
      quinticPhaseArea α β f 1 := by
  let mass (i : ℕ) := ENNReal.ofReal (height (v (i/2)))
  have H := quintic_radial_weights_lower α β f (fun _ => 0) mass 0 measurable_const (by
    intro t _ i hi r hr hb
    simpa only [zero_add,add_zero,mass] using
      paired_width hi (rows (i/2) (by omega)) α f t r hf hr hb)
  simp only [lintegral_zero,zero_add,zero_mul,add_zero] at H
  have he : (∑ i ∈ Finset.range 64, mass i) =
      ENNReal.ofReal (((∑ i ∈ Finset.range 64, v (i/2) : ℕ):ℝ)/512) := by
    simp only [mass,height,Nat.cast_sum]
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity),Finset.sum_div]
  rw [he,←ENNReal.ofReal_mul (by positivity)] at H
  exact H
end EHP.Certificates.QuinticDisk
end
end
