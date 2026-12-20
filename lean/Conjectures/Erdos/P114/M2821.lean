import Conjectures.Erdos.P114.M2767
import Conjectures.Erdos.P114.M2814
import Conjectures.Erdos.P114.M2790
noncomputable section
open Complex Polynomial Set Finset
open EHP.Certificates
namespace EHP
private theorem phase_cell_bounds {a θ β : ℝ} {i s j k : ℕ}
    (hθ : θ∈Set.Icc ((i:ℝ)*a) ((i+1:ℕ)*a))
    (hβ : β∈Set.Icc ((j:ℝ)*(s*a)) ((j+1:ℕ)*(s*a))) :
    (k:ℝ)*θ+β ∈ Set.Icc (((k*i+s*j:ℕ):ℝ)*a)
      (((k*i+s*j+(k+s):ℕ):ℝ)*a) := by
  have lo := add_le_add (mul_le_mul_of_nonneg_left hθ.1 (Nat.cast_nonneg k)) hβ.1
  have hi := add_le_add (mul_le_mul_of_nonneg_left hθ.2 (Nat.cast_nonneg k)) hβ.2
  constructor
  · convert lo using 1; push_cast; ring
  · convert hi using 1; push_cast; ring
theorem coefficient_phase_projection (z : ℂ) (k : ℕ) (θ φ : ℝ)
    (hz : z=(‖z‖:ℂ)*exp ((φ:ℂ)*I)) :
    (z*exp ((θ:ℂ)*I)^k).im=‖z‖*Real.sin ((k:ℝ)*θ+φ) := by
  rw [source_rotation_pow]
  conv_lhs => rw [hz,mul_assoc,←Complex.exp_add,←add_mul,
    ←Complex.ofReal_add,add_comm φ]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    Complex.exp_ofReal_mul_I_im]
private theorem stripSignedUpper_cast (Q j : ℕ) (B lo hi X : ℚ) :
    ((stripSignedUpper Q j B lo hi X:ℚ):ℝ)=stripSignedUpper Q j (B:ℝ) lo hi X := by
  unfold stripSignedUpper
  split_ifs <;> push_cast <;> rfl
set_option maxHeartbeats 1200000 in
private theorem bad_on_paired_strip_cell (g : PairedStripGrid) (hs : 0<g.step)
    (hg : 0<g.sectors) (hQ : 0<g.levels)
    (p : ℂ[X]) (hp : p.Monic) {m d : ℕ} (hm : 3≤m) (hd : p.natDegree=m+d)
    (hc : IsCentered p) (cap : ℕ→ℚ) (v lo : ℚ) (_hv : 0≤v) (hlo : 0≤lo)
    (hcap : ∀ j, d<j → j≤m+d → ‖p.coeff j‖≤(cap j:ℝ))
    (hlin : (v:ℝ)≤‖p.coeff d‖) (hsmall : (lo:ℝ)≤‖p.coeff (m+d-2)‖)
    (φ γ θ : ℝ) (hφ : p.coeff (m+d-2)=(‖p.coeff (m+d-2)‖:ℂ)*exp ((φ:ℂ)*I))
    (hγ : ∀ t : ℝ, |(p.coeff d*exp ((t:ℂ)*I)).im|=‖p.coeff d‖*|Real.sin (t+γ)|)
    (i f k : ℕ) (a : ℝ) (ha : a=Real.pi/(g.count (m+d):ℝ))
    (hθ : θ∈Set.Icc ((i:ℝ)*a) ((i+1:ℕ)*a))
    (hf : φ∈Set.Icc ((f:ℝ)*(g.step*a)) ((f+1:ℕ)*(g.step*a)))
    (hk : γ∈Set.Icc ((k:ℝ)*(g.step*a)) ((k+1:ℕ)*(g.step*a)))
    (t : ℕ) (pair : Bool)
    (test : let b := g.bins (m+d) d i f k
            g.cellTest m d cap v lo b.1 b.2.1 b.2.2 t pair)
    (h : ℝ) (hh : |h|≤(t:ℝ)/g.den) :
    if pair then (¬(realHasseSlice p d (exp ((θ:ℂ)*I)) h).Splits ∨
      ¬(realHasseSlice p d (exp ((θ:ℂ)*I)) (-h)).Splits)
    else ¬(realHasseSlice p d (exp ((θ:ℂ)*I)) h).Splits := by
  let n := m+d
  let N := g.count n
  let P := g.period
  let u := exp ((θ:ℂ)*I)
  let x := stripAngleMargin P i 1
  let y := stripAngleMargin N (d*i+g.step*k) (d+g.step)/g.step
  let j := stripSignedBin N P g.levels i ((n-2)*i+g.step*f) (n-2+g.step)
  let X := stripSineLower P x
  let Y := stripSineLower N (g.step*y)
  let B := hasseRatio ℚ n d (n-2)
  let A := stripSignedUpper g.levels j B lo (cap (n-2)) X
  have hP : 0<P := Nat.mul_pos hs hg
  have hn : 0<n := by dsimp only [n]; omega
  have hN : 0<N := Nat.mul_pos hn hP
  have scale : (n:ℝ)*a=Real.pi/P := by
    rw [ha]
    change (n:ℝ)*(Real.pi/((n*P:ℕ):ℝ))=Real.pi/P
    rw [Nat.cast_mul]
    field_simp [show (n:ℝ)≠0 by exact_mod_cast hn.ne',show (P:ℝ)≠0 by exact_mod_cast hP.ne']
  have tbox : (n:ℝ)*θ ∈ Set.Icc ((i:ℝ)*(Real.pi/P)) ((i+1:ℕ)*(Real.pi/P)) := by
    rw [←scale]
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left hθ.1 (Nat.cast_nonneg n)],
      by linarith only [mul_le_mul_of_nonneg_left hθ.2 (Nat.cast_nonneg n)]⟩
  have topbox := phase_cell_bounds (k:=n-2) hθ hf
  have dbox := phase_cell_bounds (k:=d) hθ hk
  rw [ha] at topbox dbox
  have projection : (u^n).im=Real.sin ((n:ℝ)*θ) := by
    rw [show u^n=_ from source_rotation_pow θ n,exp_ofReal_mul_I_im]
  have hx : (X:ℝ)≤|(u^n).im| := projection ▸ stripSineLower_le (start:=i) (width:=1)
    hP le_rfl _ tbox.1 tbox.2
  have hy : (Y:ℝ)≤|Real.sin ((d:ℝ)*θ+γ)| :=
    stripSineLower_le (N:=N) (start:=d*i+g.step*k) (width:=d+g.step) hN
      (by dsimp only [y]; rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _) _ dbox.1 dbox.2
  have hS : ((v*Y:ℚ):ℝ)≤|(p.coeff d*u^d).im| := by
    rw [show u^d=_ from source_rotation_pow θ d,hγ,Rat.cast_mul]
    exact mul_le_mul hlin hy (by exact_mod_cast stripSineLower_nonneg N _) (norm_nonneg _)
  have hkdeg : m-2+d=n-2 := by dsimp only [n]; omega
  have Bcast : (B:ℝ)=hasseRatio ℝ n d (n-2) := by simp [B,hasseRatio]
  have subcoeff : ((rotatedHasseSlice p d u).coeff (m-2)).im=
      (B:ℝ)*(‖p.coeff (n-2)‖*Real.sin ((n-2:ℕ)*θ+φ)) := by
    rw [rotatedHasseSlice_coeff_im,hkdeg,hd,Bcast]
    rw [show (p.coeff (n-2)*u^(n-2)).im=_ from coefficient_phase_projection _ (n-2) θ φ hφ]
  have htop : ‖p.coeff (n-2)‖≤(cap (n-2):ℝ) := hcap _ (by dsimp [n]; omega) (by dsimp [n]; omega)
  have hA : -(2*(u^n).im*((rotatedHasseSlice p d u).coeff (m-2)).im) ≤ (A:ℝ) := by
    rw [subcoeff,projection,show (A:ℝ)=_ from stripSignedUpper_cast g.levels j B lo (cap (n-2)) X]
    refine stripSignedUpper_sound hN hP hQ _ _ _ _ _ _ _ tbox.1 tbox.2 topbox.1 topbox.2
      (by exact_mod_cast stripSineLower_nonneg P x) (projection ▸ hx) ?_ (by exact_mod_cast hlo) hsmall htop
    dsimp only [B,hasseRatio]
    positivity
  have ok := hasseGridTest_cast m d cap ((t:ℚ)/g.den) X (v*Y) A pair test
  rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast] at ok
  exact nonsplit_hasse_of_grid_test p hp (by omega) hd hc u (norm_exp_ofReal_mul_I _) _
    hcap hh hx hS hA pair ok
theorem affine_deficit_of_paired_hasse_grid
    (g : PairedStripGrid) (gs : 0<g.sectors) (gw : 0<g.step) (gq : 0<g.levels) (gd : 0<g.den)
    (m d : ℕ) (hm : 3≤m) (hd₀ : 0<d) (cap : ℕ→ℚ) (v lo : ℚ) (hv : 0≤v) (hlo : 0≤lo)
    (height : ℕ→ℕ→ℕ→ℕ×ℕ)
    (hvalid : ∀ x y j : ℕ, g.validPair m d cap v lo x y j (height x y j))
    (total : ℕ) (area : ∀ f : Fin (2*g.sectors), ∀ k : Fin ((m+d)*g.sectors),
      total ≤ g.area (m+d) d height f.val k.val)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=m+d) (hc : IsCentered p)
    (hcap : ∀ j, d<j → j≤m+d → ‖p.coeff j‖≤(cap j:ℝ))
    (hlin : (v:ℝ)≤‖p.coeff d‖) (hsmall : (lo:ℝ)≤‖p.coeff (m+d-2)‖)
    (w u : ℂ) (hu : ‖u‖=1) :
    (Real.pi/(g.count (m+d):ℝ))*((total:ℝ)/g.den) ≤ affineLineDeficit p w u := by
  let n := m+d
  have hn : 0<n := by dsimp [n]; omega
  obtain ⟨r,hr,hdr,hcr,normr,_,_,hline⟩ :=
    exists_centered_polynomial_for_target_line p hp (by omega) hc w u hu
  obtain ⟨q,hq,hdq,hcq,hdef,normq,φ,hφ,phase⟩ :=
    exists_line_polynomial_with_short_phase r hr n (by dsimp [n]; omega) (hdr.trans hd) hcr
  have normeq (j : ℕ) (hj : 0<j) (hjn : j≤n) : ‖q.coeff j‖=‖p.coeff j‖ := (normq j hjn).trans (normr j hj)
  obtain ⟨γ,hγ,gamma⟩ := exists_absolute_sine_phase (q.coeff d)
  let N := g.count n
  let a := Real.pi/(N:ℝ)
  have hN : 0<N := Nat.mul_pos hn (Nat.mul_pos gw gs)
  have B (t : ℕ) : ((t*g.sectors:ℕ):ℝ)*(g.step*a)=(t:ℝ)*Real.pi/n := by
    dsimp only [a,N,PairedStripGrid.count,PairedStripGrid.period]
    push_cast
    field_simp [show (n:ℝ)≠0 by exact_mod_cast hn.ne',
      show (g.step:ℝ)≠0 by exact_mod_cast gw.ne',show (g.sectors:ℝ)≠0 by exact_mod_cast gs.ne']
  obtain ⟨f,hf,fl,fr⟩ := exists_closed_strip_cell (2*g.sectors) (by omega) (g.step*a) φ hφ.1
    (by rw [B 2]; exact hφ.2)
  obtain ⟨k,hk,kl,kr⟩ := exists_closed_strip_cell (n*g.sectors) (Nat.mul_pos hn gs) (g.step*a) γ hγ.1
    (by rw [B n]; simpa [hn.ne'] using hγ.2)
  let W := g.heightAt n d height f k
  let A (i : ℕ) : ℝ := ((W i).1:ℝ)/g.den
  let C (i : ℕ) : ℝ := ((W i).2:ℝ)/g.den
  have checked (i : ℕ) := hvalid (g.bins n d i f k).1 (g.bins n d i f k).2.1
    (g.bins n d i f k).2.2
  have pos (i : ℕ) (_ : i<N) : 0≤A i ∧ A i≤C i := by
    have h : (W i).1≤(W i).2 := (checked i).1
    exact ⟨by dsimp [A]; positivity,
      div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)⟩
  let bad (θ h : ℝ) := ¬(realHasseSlice q d (exp ((θ:ℂ)*I)) h).Splits
  have grid := paired_grid_height_sum_le_lineDeficit q hq (by dsimp only [n] at hdq; omega) hcq N hN A C pos bad
    (fun _ _ hh => ⟨d,by dsimp only [n] at hdq; omega,hh⟩) (by
      intro i hi θ hθ
      have useTest (t : ℕ) (pair : Bool)
          (ht : let b := g.bins n d i f k
                g.cellTest m d cap v lo b.1 b.2.1 b.2.2 t pair) (h : ℝ) (hh : |h|≤(t:ℝ)/g.den) :=
        bad_on_paired_strip_cell g gw gs gq q hq hm hdq hcq cap v lo hv hlo
          (fun j hj hjn => (normeq _ (by omega) hjn).le.trans (hcap j hj hjn))
          (hlin.trans_eq (normeq d hd₀ (by dsimp [n]; omega)).symm)
          (hsmall.trans_eq (normeq (n-2) (by dsimp [n]; omega) (Nat.sub_le ..)).symm)
          φ γ θ phase gamma i f k a rfl hθ ⟨fl,fr⟩ ⟨kl,kr⟩ t pair ht h hh
      constructor
      · intro h hh
        have ht : 0<(W i).1 := by
          by_contra! hz
          have he : A i=0 := by simp [A,Nat.eq_zero_of_le_zero hz]
          exact (not_lt_of_ge hh.2) (he ▸ hh.1)
        have hy : |h|≤A i := by rw [abs_of_pos hh.1]; exact hh.2
        have hneg : |-h|≤A i := by rwa [abs_neg]
        exact ⟨useTest (W i).1 false ((checked i).2.1 ht) h hy,
          useTest (W i).1 false ((checked i).2.1 ht) (-h) hneg⟩
      · intro h hh
        have hp' : 0<h := (pos i hi).1.trans_lt hh.1
        have ht : 0<(W i).2 := by
          by_contra! hz
          have he : C i=0 := by simp [C,Nat.eq_zero_of_le_zero hz]
          exact (not_lt_of_ge hh.2) (he ▸ hp')
        have hy : |h|≤C i := by rw [abs_of_pos hp']; exact hh.2
        exact useTest (W i).2 true ((checked i).2.2 ht) h hy)
  have sum : (total:ℝ)≤ ∑ i ∈ range N, (((W i).1:ℝ)+(W i).2) := by
    exact_mod_cast area ⟨f,hf⟩ ⟨k,hk⟩
  rw [←hline,←hdef]
  calc
    _ ≤ a*((∑ i ∈ range N, (((W i).1:ℝ)+(W i).2))/g.den) := by dsimp only [a,N]; gcongr
    _ = a*∑ i ∈ range N, (A i+C i) := by simp only [A,C,←add_div,sum_div]
    _ ≤ _ := grid
end EHP
