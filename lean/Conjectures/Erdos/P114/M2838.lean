import Conjectures.Erdos.P114.M2826
import Conjectures.Erdos.P114.M2829
import Conjectures.Erdos.P114.M2807
import Conjectures.Erdos.P114.M2830
import Conjectures.Erdos.P114.M2822
section
noncomputable section
open Set Polynomial
open EHP.Certificates.QuinticPaired
namespace EHP.Certificates.SexticBands
structure Mark where
  band : Band
  squared : Bool
  anchor : ℤ
def heightSpan (w : Band) : IntSpan := ⟨w.lo,w.hi⟩
def Mark.twoPass (c : CubicHeightColumn) (H scale : ℕ) (m : Mark) : Bool :=
  if m.squared then c.squareBothPass H (heightSpan m.band)
  else c.bothPass (SexticCubic.scaled scale m.band) m.anchor
def Mark.onePass (c : CubicHeightColumn) (H scale : ℕ) (m : Mark) : Bool :=
  if m.squared then c.squareOnePass H (heightSpan m.band)
  else c.onePass (SexticCubic.scaled scale m.band)
private theorem grid_height (H : ℕ) (pos : 0 < H) (w : Band) (h : ℝ)
    (inside : h ∈ Ioo ((w.lo : ℝ)*(1/H)) ((w.hi : ℝ)*(1/H))) :
    (H:ℝ)*h ∈ Ioo (w.lo:ℝ) (w.hi:ℝ) := by
  have hH : (0:ℝ)<H := by exact_mod_cast pos
  have endpoint (i : ℕ) : (H:ℝ)*((i:ℝ)*(1/H))=i := by field_simp
  exact ⟨endpoint w.lo ▸ mul_lt_mul_of_pos_left inside.1 hH,
    endpoint w.hi ▸ mul_lt_mul_of_pos_left inside.2 hH⟩
theorem Mark.sound (c : CubicHeightColumn) (H scale : ℕ) (hH : 0<H)
    (hD : 0<c.den) (prod : H*scale=c.den) (m : Mark)
    (p : ℂ[X]) (hp : p.Monic) (hn : 3≤p.natDegree) (hc : IsCentered p)
    (θ h : ℝ) (E J : ℂ) (r : ℝ) (hE : ‖E‖=1)
    (coord : ∀ t, cubicLineTest p 1 θ t = cubicSliceTest E J r t)
    (enc : CubicHeightEnclosure c E J r)
    (inside : h∈Ioo ((m.band.lo:ℝ)*(1/H)) ((m.band.hi:ℝ)*(1/H))) :
    HeightPairCertificate p θ h (m.twoPass c H scale) (m.onePass c H scale) := by
  have ht := grid_height H hH m.band h inside
  cases test : m.squared with
  | true =>
    have height : (heightSpan m.band).Contains ((H:ℝ)*h) :=
      ⟨by exact_mod_cast ht.1.le,by exact_mod_cast ht.2.le⟩
    simpa only [Mark.twoPass,Mark.onePass,test,ite_true] using
      c.square_height_certificate H _ p hp hn hc θ h E J r hE coord enc height
  | false =>
    have hs : 0<scale := by
      by_contra! hz
      have := Nat.eq_zero_of_le_zero hz
      simp [this] at prod
      omega
    have repr : ((c.den:ℝ)*h)=((H:ℝ)*h)*scale := by rw [←prod,Nat.cast_mul]; ring
    have width : m.band.lo < m.band.hi := by exact_mod_cast ht.1.trans ht.2
    have lower := mul_le_mul_of_nonneg_right ht.1.le (Nat.cast_nonneg scale : (0:ℝ)≤scale)
    have upper := mul_le_mul_of_nonneg_right ht.2.le (Nat.cast_nonneg scale : (0:ℝ)≤scale)
    have height : (c.den:ℝ)*h ∈ Icc
        ((SexticCubic.scaled scale m.band).lo:ℝ) ((SexticCubic.scaled scale m.band).hi:ℝ) := by
      simpa only [repr,SexticCubic.scaled,Nat.cast_mul,Set.mem_Icc] using And.intro lower upper
    have wide : (SexticCubic.scaled scale m.band).lo < (SexticCubic.scaled scale m.band).hi :=
      Nat.mul_lt_mul_of_pos_right width hs
    simpa only [Mark.twoPass,Mark.onePass,test,Bool.false_eq_true,ite_false] using
      cubic_height_band_for_polynomial p hp hn hc θ h E J r coord c hD enc _ wide m.anchor height
structure Piece where
  stop : ℤ
  both : List Mark
  one : List Mark
def withMagnitude (c : CubicHeightColumn) (l u : ℤ) : CubicHeightColumn :=
  {c with r:=⟨l,u⟩}
def Piece.check (c : CubicHeightColumn) (H scale cap mass : ℕ) (start : ℤ)
    (s : Piece) : Bool :=
  let b := s.both.map Mark.band
  let a := s.one.map Mark.band
  let col := withMagnitude c start s.stop
  ((HeightBands.ordered cap 0 b && HeightBands.ordered cap 0 a) &&
    decide (mass ≤ bandUnits b+bandUnits a)) &&
  (s.both.all (Mark.twoPass col H scale) && s.one.all (Mark.onePass col H scale))
def piecesPass (c : CubicHeightColumn) (H scale cap mass : ℕ) (top : ℤ) :
    ℤ → List Piece → Bool
  | _, [] => false
  | l, s :: ss =>
    s.check c H scale cap mass l &&
      (decide (top≤s.stop) || piecesPass c H scale cap mass top s.stop ss)
theorem locate_piece (c : CubicHeightColumn) (H scale cap mass : ℕ) (l u : ℤ)
    (parts : List Piece) (x : ℝ) (hl : (l:ℝ)≤x) (hu : x≤(u:ℝ))
    (ok : piecesPass c H scale cap mass u l parts = true) :
    ∃ a : ℤ, ∃ s : Piece, (⟨a,s.stop⟩:IntSpan).Contains x ∧
      s.check c H scale cap mass a = true := by
  induction parts generalizing l with
  | nil => simp [piecesPass] at ok
  | cons s ss ih =>
    obtain ⟨valid,rest⟩ := Bool.and_eq_true_iff.mp ok
    by_cases hit : x≤(s.stop:ℝ)
    · exact ⟨l,s,⟨hl,hit⟩,valid⟩
    · have cut : ¬ u≤s.stop := fun v => hit (hu.trans (by exact_mod_cast v))
      have tail : piecesPass c H scale cap mass u s.stop ss=true := by
        simpa only [cut,decide_false,Bool.false_or] using rest
      exact ih s.stop (le_of_lt (lt_of_not_ge hit)) tail
def HeightWitness (p : ℂ[X]) (θ : ℝ) (H cap mass : ℕ) : Prop :=
  ∃ two one : List Band,
    HeightBands.ordered cap 0 two = true ∧ HeightBands.ordered cap 0 one = true ∧
    mass ≤ bandUnits two+bandUnits one ∧
    (∀ w∈two, ∀ h∈Ioo ((w.lo:ℝ)*(1/H)) ((w.hi:ℝ)*(1/H)),
      missingSlicePair p θ h=1 ∧ missingSlicePair p θ (-h)=1) ∧
    (∀ w∈one, ∀ h∈Ioo ((w.lo:ℝ)*(1/H)) ((w.hi:ℝ)*(1/H)),
      missingSlicePair p θ h=1 ∨ missingSlicePair p θ (-h)=1)
theorem Piece.witness (base : CubicHeightColumn) (H scale cap mass : ℕ)
    (hH : 0<H) (hD : 0<base.den) (prod : H*scale=base.den) (l : ℤ) (s : Piece)
    (p : ℂ[X]) (hp : p.Monic) (hn : 3≤p.natDegree) (hc : IsCentered p)
    (θ : ℝ) (E J : ℂ) (r : ℝ) (hE : ‖E‖=1)
    (coord : ∀ t, cubicLineTest p 1 θ t = cubicSliceTest E J r t)
    (enc : CubicHeightEnclosure (withMagnitude base l s.stop) E J r)
    (ok : s.check base H scale cap mass l=true) : HeightWitness p θ H cap mass := by
  obtain ⟨bounds,tests⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨orders,width⟩ := Bool.and_eq_true_iff.mp bounds
  obtain ⟨orderedBoth,orderedOne⟩ := Bool.and_eq_true_iff.mp orders
  obtain ⟨both,one⟩ := Bool.and_eq_true_iff.mp tests
  refine ⟨s.both.map Mark.band,s.one.map Mark.band,orderedBoth,orderedOne,
    of_decide_eq_true width,?_,?_⟩
  · intro w hw h hh
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hw
    exact (m.sound (withMagnitude base l s.stop) H scale hH hD prod
      p hp hn hc θ h E J r hE coord enc hh).two
      (List.all_eq_true.mp both m hm)
  · intro w hw h hh
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hw
    exact (m.sound (withMagnitude base l s.stop) H scale hH hD prod
      p hp hn hc θ h E J r hE coord enc hh).someSign
      (List.all_eq_true.mp one m hm)
end EHP.Certificates.SexticBands
end
end
section
noncomputable section
open Set Polynomial Complex Finset
open EHP.Certificates.SexticCubic
namespace EHP.Certificates.SexticBands
structure Grid where
  N : ℕ
  H : ℕ
  scale : ℕ
  cap : ℕ
  fourth : IntSpan
  third : ℕ
def Grid.col (g : Grid) (a w i : ℕ) : CubicHeightColumn :=
  SexticWindows.column g.N i a w g.fourth 0
def RowBound (g : Grid) (a w i mass : ℕ) : Prop :=
  ∃ parts : List Piece, piecesPass (g.col a w i) g.H g.scale g.cap mass
    ((g.third:ℤ)*65536) 0 parts=true
def allRows (P : ℕ→ℕ→Prop) : ℕ → List ℕ → Prop
  | _, [] => True
  | j, m::ms => P j m ∧ allRows P (j+1) ms
def Block (g : Grid) (a w start stop mass : ℕ) : Prop :=
  ∃ ms : List ℕ, start+ms.length=stop ∧ ms.sum=mass ∧ allRows (RowBound g a w) start ms
theorem single (g : Grid) (a w i mass : ℕ) (c : CubicHeightColumn)
    (eqCol : g.col a w i=c) (parts : List Piece)
    (ok : piecesPass c g.H g.scale g.cap mass ((g.third:ℤ)*65536) 0 parts=true) :
    Block g a w i (i+1) mass := by
  refine ⟨[mass],rfl,by simp,⟨⟨parts,?_⟩,trivial⟩⟩
  rwa [eqCol]
private theorem append_rows (P : ℕ→ℕ→Prop) (xs ys : List ℕ) (i : ℕ)
    (hx : allRows P i xs) (hy : allRows P (i+xs.length) ys) :
    allRows P i (xs++ys) := by
  induction xs generalizing i with
  | nil => simpa using hy
  | cons x xs ih =>
    refine ⟨hx.1, ih (i+1) hx.2 ?_⟩
    rwa [show i+1+xs.length=i+(x::xs).length by simp; omega]
theorem join {g : Grid} {a w i j k u v : ℕ} (left : Block g a w i j u)
    (right : Block g a w j k v) : Block g a w i k (u+v) := by
  obtain ⟨xs,l,s,hx⟩ := left
  obtain ⟨ys,r,t,hy⟩ := right
  exact ⟨xs++ys,by rw [List.length_append]; omega,by simp [s,t],
    append_rows _ _ _ _ hx (l.symm ▸ hy)⟩
private theorem rows_at (P : ℕ→ℕ→Prop) (ms : List ℕ) (j i : ℕ)
    (hi : i<ms.length) (proof : allRows P j ms) : P (j+i) (ms[i]?.getD 0) := by
  induction ms generalizing j i with
  | nil => simp at hi
  | cons m ms ih =>
    cases i with
    | zero => simpa using proof.1
    | succ i =>
      have tail := ih (j+1) i (by simpa using hi) proof.2
      rwa [show j+1+i=j+(i+1) by omega] at tail
private theorem mass_sum (ms : List ℕ) : (∑ i∈range ms.length, ms[i]?.getD 0)=ms.sum := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    rw [List.length_cons,sum_range_succ']
    simpa [add_comm] using congrArg (fun t:ℕ => t+m) ih
theorem RowBound.witness {g : Grid} {a w i mass : ℕ}
    (hN : 0<g.N) (hH : 0<g.H) (prod : g.H*g.scale=20000*65536)
    (heven : 2*(g.N/2)=g.N) (hend : a+w≤2*g.N) (row : RowBound g a w i mass)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6) (hc : IsCentered p)
    (φ θ : ℝ) (top : p.coeff 4=(‖p.coeff 4‖:ℂ)*exp ((φ:ℂ)*I))
    (hf : g.fourth.Contains (1000*‖p.coeff 4‖)) (hg : 1000*‖p.coeff 3‖≤g.third)
    (ang : θ∈angleCell g.N i 1) (phase : φ∈angleCell g.N a w) :
    HeightWitness p θ g.H g.cap mass := by
  let v := exp (((3*θ:ℝ):ℂ)*I)
  let r := (p.coeff 3*v).im/20
  have unit : ‖v‖=1 := norm_exp_ofReal_mul_I _
  have proj := abs_im_le_norm (p.coeff 3*v)
  rw [norm_mul,unit,mul_one] at proj
  have scaled : 20000*|r| ≤ (g.third:ℝ) := by
    rw [show |r|=|(p.coeff 3*v).im|/20 by simp [r,abs_div]]
    linarith only [proj,hg]
  have limited : |r|≤(g.third:ℝ) := by linarith only [scaled,abs_nonneg r]
  obtain ⟨parts,ok⟩ := row
  let c := g.col a w i
  have denom : c.den=20000*65536 := rfl
  have hD : 0<c.den := by rw [denom]; decide
  have upper : (c.den:ℝ)*|r|≤(((g.third:ℤ)*65536:ℤ):ℝ) := by
    rw [denom]
    push_cast
    linarith only [scaled]
  obtain ⟨l,s,rangeR,passed⟩ := locate_piece c g.H g.scale g.cap mass 0
    ((g.third:ℤ)*65536) parts ((c.den:ℝ)*|r|) (by simp only [Int.cast_zero]; positivity) upper ok
  have enc := SexticWindows.column_encloses g.N i a w hN heven hend g.fourth
    g.third ‖p.coeff 4‖ r θ φ hf limited ang phase
  refine s.witness c g.H g.scale g.cap mass hH hD (prod.trans denom.symm) l
    p hp (by omega) hc θ (exp (((6*θ:ℝ):ℂ)*I))
    (((‖p.coeff 4‖/5:ℝ):ℂ)*exp (((4*θ+φ:ℝ):ℂ)*I)) r
    (norm_exp_ofReal_mul_I _) (fun h => ?_) ?_ passed
  · exact sextic_slice_in_phase_coordinates p hd φ θ h top
  · exact ⟨enc.y,enc.x,enc.j,enc.s,enc.k,rangeR⟩
theorem Block.area {g : Grid} {a w units : ℕ}
    (hN : 0<g.N) (hH : 0<g.H) (prod : g.H*g.scale=20000*65536)
    (heven : 2*(g.N/2)=g.N) (hend : a+w≤2*g.N) (proof : Block g a w 0 g.N units)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6) (hc : IsCentered p)
    (φ : ℝ) (top : p.coeff 4=(‖p.coeff 4‖:ℂ)*exp ((φ:ℂ)*I))
    (hf : g.fourth.Contains (1000*‖p.coeff 4‖)) (hg : 1000*‖p.coeff 3‖≤g.third)
    (phase : φ∈angleCell g.N a w) :
    (Real.pi/g.N)*((1/(g.H:ℝ))*(units:ℝ)) ≤ lineDeficit p := by
  obtain ⟨ms,extent,total,rows⟩ := proof
  have len : ms.length=g.N := by simpa only [Nat.zero_add] using extent
  have sum : (∑ i∈range g.N, ms[i]?.getD 0)=units := by
    rw [←len]
    exact (mass_sum ms).trans total
  rw [←sum]
  apply lineDeficit_ge_variable_height_bands p hp (by omega) hc g.N g.H g.cap hN
    (fun i => ms[i]?.getD 0)
  intro i hi θ ang
  have hrow : RowBound g a w i (ms[i]?.getD 0) := by
    simpa only [Nat.zero_add] using rows_at _ ms 0 i (len.symm ▸ hi) rows
  exact hrow.witness hN hH prod heven hend p hp hd hc φ θ top hf hg ⟨ang.1.le,ang.2.le⟩ phase
inductive Covered (g : Grid) (target : ℕ) : ℕ → ℕ → Prop
  | leaf (a w mass : ℕ) (endphase : a+w≤2*g.N) (enough : target≤mass)
      (proof : Block g a w 0 g.N mass) : Covered g target a w
  | join (a l r : ℕ) (left : Covered g target a l) (right : Covered g target (a+l) r) :
      Covered g target a (l+r)
theorem Covered.locate {g : Grid} {a w target : ℕ} (tree : Covered g target a w)
    (φ : ℝ) (point : φ∈angleCell g.N a w) :
    ∃ b v u : ℕ, φ∈angleCell g.N b v ∧ b+v≤2*g.N ∧ target≤u ∧ Block g b v 0 g.N u := by
  induction tree with
  | leaf b v u stop enough proof => exact ⟨b,v,u,point,stop,enough,proof⟩
  | join b l r _ _ left right =>
    rcases le_total φ (((b+l:ℕ):ℝ)*(Real.pi/g.N)) with h|h
    · exact left ⟨point.1,h⟩
    · exact right ⟨h,by simpa only [Nat.add_assoc] using point.2⟩
theorem affine_deficit_of_cover {g : Grid} {width target : ℕ}
    (hN : 0<g.N) (hH : 0<g.H) (prod : g.H*g.scale=20000*65536)
    (heven : 2*(g.N/2)=g.N) (broad : g.N≤6*width) (tree : Covered g target 0 width)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6) (hc : IsCentered p)
    (hf : g.fourth.Contains (1000*‖p.coeff 4‖)) (hg : 1000*‖p.coeff 3‖≤g.third)
    (w u : ℂ) (hu : ‖u‖=1) : (Real.pi/g.N)*((1/(g.H:ℝ))*(target:ℝ)) ≤ affineLineDeficit p w u := by
  obtain ⟨r,hr,hdr,hcr,normr,_,_,line⟩ :=
    exists_centered_polynomial_for_target_line p hp (by omega) hc w u hu
  obtain ⟨q,hq,hdq,hcq,hdef,normq,φ,hφ,top⟩ :=
    exists_line_polynomial_with_reflected_phase r hr 6 (by decide) (hdr.trans hd) hcr
  have bound : Real.pi/(6:ℝ)≤(width:ℝ)*(Real.pi/g.N) := by
    have h : (g.N:ℝ)≤6*width := by exact_mod_cast broad
    rw [←mul_div_assoc]
    apply (le_div_iff₀ (by exact_mod_cast hN)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right h Real.pi_pos.le]
  have phase : φ∈angleCell g.N 0 width := by
    simpa only [angleCell,Nat.zero_add,Nat.cast_zero,zero_mul,Set.mem_Icc] using
      And.intro hφ.1 (hφ.2.trans bound)
  obtain ⟨b,v,mass,ph,stop,enough,block⟩ := tree.locate φ phase
  have norm₃ := (normq 3 (by decide)).trans (normr 3 (by decide))
  have norm₄ := (normq 4 (by decide)).trans (normr 4 (by decide))
  have area := block.area hN hH prod heven stop q hq hdq hcq φ top
    (by rwa [norm₄]) (by rwa [norm₃]) ph
  rw [←line,←hdef]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (by exact_mod_cast enough : (target:ℝ)≤mass) (by positivity)) (by positivity)).trans area
end EHP.Certificates.SexticBands
end
end
