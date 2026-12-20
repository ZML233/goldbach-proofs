import Conjectures.Erdos.P114.M2838
import Conjectures.Erdos.P114.M2773
section
noncomputable section
open Complex Polynomial Set
open EHP.Certificates.SexticBands EHP.Certificates.SexticCubic
namespace EHP.Certificates.SexticPhase
structure Table where
  bins : ℕ
  stride : ℕ
  score : ℕ → ℕ → ℕ
def Table.edge (t : Table) (k : ℕ) : ℤ := (k:ℤ)*t.stride
def Table.meets (t : Table) (s : IntSpan) (k : ℕ) : Prop :=
  s.lo ≤ t.edge (k+1) ∧ t.edge k ≤ s.hi
instance (t : Table) (s : IntSpan) (k : ℕ) : Decidable (t.meets s k) := by
  unfold Table.meets
  infer_instance
def Table.lower (t : Table) (i : ℕ) (s : IntSpan) (cap : ℕ) : ℕ → ℕ
  | 0 => cap
  | k+1 => let prev := t.lower i s cap k
           if t.meets s k then min prev (t.score i k) else prev
theorem Table.lower_le (t : Table) (i : ℕ) (s : IntSpan) (cap k n : ℕ)
    (lt : k<n) (touch : t.meets s k) : t.lower i s cap n ≤ t.score i k := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases atEnd : k=n
    · subst k
      simpa only [Table.lower,ite_eq_left touch] using min_le_right (t.lower i s cap n) (t.score i n)
    · have prev := ih (by omega)
      by_cases here : t.meets s n
      · exact (show t.lower i s cap (n+1) ≤ t.lower i s cap n by
          simpa only [Table.lower,ite_eq_left here] using min_le_left (t.lower i s cap n) (t.score i n)).trans prev
      · simpa only [Table.lower,ite_eq_right here] using prev
theorem exists_uniform_cell (m : ℕ) (hm : 0<m) (x d : ℝ) (nonneg : 0≤x)
    (upper : x ≤ (m:ℝ)*d) :
    ∃ k : Fin m, (k.val:ℝ)*d ≤ x ∧ x ≤ ((k.val+1:ℕ):ℝ)*d := by
  induction m with
  | zero => omega
  | succ n ih =>
    by_cases last : (n:ℝ)*d≤x
    · exact ⟨⟨n,Nat.lt_succ_self n⟩,last,upper⟩
    · have hn : 0<n := by
        by_contra! h
        have hn : n=0 := by omega
        simp only [hn,Nat.cast_zero,zero_mul] at last
        exact last nonneg
      obtain ⟨k,lo,hi⟩ := ih hn (le_of_lt (lt_of_not_ge last))
      exact ⟨⟨k.val,k.isLt.trans (Nat.lt_succ_self n)⟩,lo,hi⟩
def projectionRange (g : Grid) (i c h : ℕ) : IntSpan :=
  let s := FineStrip.sineRange g.N (3*i+c) (3+h)
  ⟨(g.third:ℤ)*s.absLo, (g.third:ℤ)*s.absHi⟩
private theorem mem_projectionRange (g : Grid) (hN : 0<g.N) (i c h : ℕ)
    (θ β : ℝ) (theta : θ∈angleCell g.N i 1) (beta : β∈angleCell g.N c h) :
    (projectionRange g i c h).Contains ((g.third:ℝ)*|65536*Real.sin (3*θ+β)|) := by
  have angles : 3*θ+β ∈ angleCell g.N (3*i+c) (3+h) := by
    constructor
    · have l := add_le_add (mul_le_mul_of_nonneg_left theta.1 (by norm_num : (0:ℝ)≤3)) beta.1
      convert l using 1; push_cast; ring
    · have u := add_le_add (mul_le_mul_of_nonneg_left theta.2 (by norm_num : (0:ℝ)≤3)) beta.2
      convert u using 1; push_cast; ring
  let s := FineStrip.sineRange g.N (3*i+c) (3+h)
  have inside : s.Contains (65536*Real.sin (3*θ+β)) :=
    FineStrip.sineRange_mem _ _ _ hN _ angles.1 angles.2
  have lo : (s.absLo:ℝ) ≤ |65536*Real.sin (3*θ+β)| := by
    simp only [IntSpan.absLo,Int.cast_max,Int.cast_zero,Int.cast_neg,max_le_iff]
    exact ⟨abs_nonneg _,inside.1.trans (le_abs_self _),(neg_le_neg inside.2).trans (neg_le_abs _)⟩
  have hi : |65536*Real.sin (3*θ+β)| ≤ (s.absHi:ℝ) := by
    simp only [IntSpan.absHi,Int.cast_max,Int.cast_neg]
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left (-(s.lo:ℝ)) (s.hi:ℝ))).trans
      (by simpa using inside.1),inside.2.trans (le_max_right _ _)⟩
  constructor
  · simpa [projectionRange,s] using mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg g.third : (0:ℝ)≤g.third)
  · simpa [projectionRange,s] using mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg g.third : (0:ℝ)≤g.third)
def GoodRow (g : Grid) (t : Table) (a w i : ℕ) : Prop :=
  ∀ k : Fin t.bins, ∃ s : Piece, s.stop=t.edge (k.val+1) ∧
    s.check (g.col a w i) g.H g.scale g.cap (t.score i k.val) (t.edge k.val)=true
theorem checked_row (g : Grid) (t : Table) (a w i : ℕ) (col : CubicHeightColumn)
    (columnEq : g.col a w i = col) (ps : Array Piece)
    (ok : ∀ k : Fin t.bins, let s := ps[k.val]?.getD ⟨0,[],[]⟩
      s.stop=t.edge (k.val+1) ∧ s.check col g.H g.scale g.cap (t.score i k.val) (t.edge k.val)=true) :
    GoodRow g t a w i := by
  intro k
  exact ⟨_,(ok k).1,columnEq ▸ (ok k).2⟩
def Rows (g : Grid) (t : Table) (a w l u : ℕ) : Prop :=
  ∀ i : ℕ, l ≤ i → i < u → GoodRow g t a w i
theorem rows_single {g : Grid} {t : Table} {a w i : ℕ} (ok : GoodRow g t a w i) :
    Rows g t a w i (i+1) := by
  intro j lo hi
  have e : j=i := by omega
  exact e ▸ ok
theorem rows_join {g : Grid} {t : Table} {a w l m u : ℕ}
    (left : Rows g t a w l m) (right : Rows g t a w m u) : Rows g t a w l u := by
  intro i lo hi
  rcases lt_or_ge i m with h|h
  · exact left i lo h
  · exact right i h hi
theorem GoodRow.witness {g : Grid} {t : Table} {a w i c h : ℕ}
    (hN : 0<g.N) (hH : 0<g.H) (prod : g.H*g.scale=20000*65536)
    (heven : 2*(g.N/2)=g.N) (hend : a+w≤2*g.N) (bins : 0<t.bins)
    (extent : t.bins*t.stride=g.third*65536) (row : GoodRow g t a w i)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6) (hc : IsCentered p)
    (φ β θ : ℝ) (top : p.coeff 4=(‖p.coeff 4‖:ℂ)*exp ((φ:ℂ)*I))
    (low : ∀ v : ℝ, |(p.coeff 3*exp ((v:ℂ)*I)).im|=‖p.coeff 3‖*|Real.sin (v+β)|)
    (hf : g.fourth.Contains (1000*‖p.coeff 4‖)) (hg : 1000*‖p.coeff 3‖=g.third)
    (ang : θ∈angleCell g.N i 1) (ph : φ∈angleCell g.N a w) (lb : β∈angleCell g.N c h) :
    HeightWitness p θ g.H g.cap (t.lower i (projectionRange g i c h) (2*g.cap) t.bins) := by
  let r := (p.coeff 3*exp (((3*θ:ℝ):ℂ)*I)).im/20
  have exactR : |r|=‖p.coeff 3‖*|Real.sin (3*θ+β)|/20 := by
    dsimp only [r]
    rw [abs_div, low (3*θ), abs_of_pos (by norm_num : (0:ℝ)<20)]
  let proj := (20000*65536:ℝ)*|r|
  have value : proj=(g.third:ℝ)*|65536*Real.sin (3*θ+β)| := by
    rw [←hg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<65536)]
    dsimp only [proj]
    rw [exactR]
    ring
  have inside : (projectionRange g i c h).Contains proj := value ▸ mem_projectionRange g hN i c h θ β ang lb
  have e : (t.bins:ℝ)*t.stride=(g.third:ℝ)*65536 := by exact_mod_cast extent
  have factor : |65536*Real.sin (3*θ+β)| ≤ 65536 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<65536)]
    linarith only [abs_le.mpr (And.intro (Real.neg_one_le_sin (3*θ+β)) (Real.sin_le_one (3*θ+β)))]
  have upper : proj ≤ (t.bins:ℝ)*t.stride := by rw [e,value]; gcongr
  obtain ⟨k,lo,hi⟩ := exists_uniform_cell t.bins bins proj t.stride
    (by dsimp only [proj]; positivity) upper
  have lo' : (t.edge k.val : ℝ) ≤ proj := by simpa [Table.edge] using lo
  have hi' : proj ≤ (t.edge (k.val+1) : ℝ) := by simpa [Table.edge] using hi
  have touch : t.meets (projectionRange g i c h) k.val := by
    constructor
    · exact_mod_cast inside.1.trans hi'
    · exact_mod_cast lo'.trans inside.2
  obtain ⟨piece,stop,passed⟩ := row k
  have limited : |r| ≤ (g.third:ℝ) := by
    have hp' : proj ≤ (g.third:ℝ)*65536 := upper.trans_eq e
    dsimp only [proj] at hp'
    linarith only [hp',abs_nonneg r]
  have enc := SexticWindows.column_encloses g.N i a w hN heven hend g.fourth
    g.third ‖p.coeff 4‖ r θ φ hf limited ang ph
  have denom : (g.col a w i).den = 20000*65536 := rfl
  have exactBand : (⟨t.edge k.val,piece.stop⟩:IntSpan).Contains
      (((g.col a w i).den:ℝ)*|r|) := by
    have scaleReal : ((20000*65536:ℕ):ℝ) = (20000*65536:ℝ) := by norm_num
    rw [denom,stop,scaleReal]
    exact ⟨lo',hi'⟩
  have certified := piece.witness (g.col a w i) g.H g.scale g.cap (t.score i k.val)
    hH (by rw [denom]; decide) (prod.trans denom.symm) (t.edge k.val) p hp (by omega) hc θ
    (exp (((6*θ:ℝ):ℂ)*I)) (((‖p.coeff 4‖/5:ℝ):ℂ)*exp (((4*θ+φ:ℝ):ℂ)*I)) r
    (norm_exp_ofReal_mul_I _) (fun h => sextic_slice_in_phase_coordinates p hd φ θ h top)
    ⟨enc.y,enc.x,enc.j,enc.s,enc.k,exactBand⟩ passed
  obtain ⟨two,one,h₂,h₁,mass,both,either⟩ := certified
  exact ⟨two,one,h₂,h₁,(t.lower_le _ _ _ _ _ k.isLt touch).trans mass,both,either⟩
end EHP.Certificates.SexticPhase
end
end
section
noncomputable section
open Complex Polynomial Set Finset
open EHP.Certificates.SexticBands EHP.Certificates.SexticCubic
namespace EHP.Certificates.SexticPhase
def phaseMass (g : Grid) (t : Table) (c h : ℕ) : ℕ :=
  PairedStripGrid.heightSum (fun i => t.lower i (projectionRange g i c h) (2*g.cap) t.bins) g.N
private theorem area_on_phase_rectangle {g : Grid} {t : Table} {a w c h : ℕ}
    (hN : 0<g.N) (hH : 0<g.H) (prod : g.H*g.scale=20000*65536)
    (heven : 2*(g.N/2)=g.N) (hend : a+w≤2*g.N) (bins : 0<t.bins)
    (extent : t.bins*t.stride=g.third*65536) (rows : Rows g t a w 0 g.N)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6) (hc : IsCentered p)
    (φ β : ℝ) (top : p.coeff 4=(‖p.coeff 4‖:ℂ)*exp ((φ:ℂ)*I))
    (low : ∀ v : ℝ, |(p.coeff 3*exp ((v:ℂ)*I)).im|=‖p.coeff 3‖*|Real.sin (v+β)|)
    (hf : g.fourth.Contains (1000*‖p.coeff 4‖)) (hg : 1000*‖p.coeff 3‖=g.third)
    (ph : φ∈angleCell g.N a w) (lb : β∈angleCell g.N c h) :
    (Real.pi/g.N)*((1/(g.H:ℝ))*(phaseMass g t c h:ℝ)) ≤ lineDeficit p := by
  rw [phaseMass,PairedStripGrid.heightSum_eq]
  apply lineDeficit_ge_variable_height_bands p hp (by omega) hc g.N g.H g.cap hN
  intro i hi θ ang
  exact (rows i (Nat.zero_le i) hi).witness hN hH prod heven hend bins extent p hp hd hc
    φ β θ top low hf hg ⟨ang.1.le,ang.2.le⟩ ph lb
inductive Covered (g : Grid) (target : ℕ) : ℕ → ℕ → Prop
  | leaf (a w : ℕ) (endphase : a+w≤2*g.N) (t : Table) (bins : 0<t.bins)
      (stride : t.bins*t.stride=g.third*65536) (rows : Rows g t a w 0 g.N)
      (nLow widthLow : ℕ) (nonempty : 0<nLow) (broad : g.N≤nLow*widthLow)
      (enough : ∀ j : Fin nLow, target≤phaseMass g t (j.val*widthLow) widthLow) :
      Covered g target a w
  | join (a l r : ℕ) (left : Covered g target a l) (right : Covered g target (a+l) r) :
      Covered g target a (l+r)
theorem Covered.locate {g : Grid} {target a w : ℕ} (tree : Covered g target a w)
    (hN : 0<g.N) (φ β : ℝ) (ph : φ∈angleCell g.N a w) (bRange : β∈Icc 0 Real.pi) :
    ∃ a w c h : ℕ, ∃ t : Table, φ∈angleCell g.N a w ∧ β∈angleCell g.N c h ∧
      a+w≤2*g.N ∧ 0<t.bins ∧ t.bins*t.stride=g.third*65536 ∧ Rows g t a w 0 g.N ∧
      target≤phaseMass g t c h := by
  induction tree with
  | leaf a w endphase t bins stride rows nLow width nonempty broad enough =>
    let step := Real.pi/(g.N:ℝ)
    have hpos : 0≤step := by dsimp [step]; positivity
    have full : (g.N:ℝ)*step=Real.pi := by dsimp [step]; field_simp [show (g.N:ℝ)≠0 by exact_mod_cast hN.ne']
    have reach : Real.pi ≤ (nLow:ℝ)*((width:ℝ)*step) := calc
      Real.pi = (g.N:ℝ)*step := full.symm
      _ ≤ ((nLow:ℝ)*width)*step :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast broad) hpos
      _ = _ := by ring
    obtain ⟨j,lower,upper⟩ := exists_uniform_cell nLow nonempty β ((width:ℝ)*step)
      bRange.1 (bRange.2.trans reach)
    refine ⟨a,w,j.val*width,width,t,ph,?_,endphase,bins,stride,rows,enough j⟩
    change ((j.val*width:ℕ):ℝ)*step ≤ β ∧ β ≤ ((j.val*width+width:ℕ):ℝ)*step
    constructor
    · convert lower using 1; push_cast; ring
    · convert upper using 1; push_cast; ring
  | join a l r _ _ left right =>
    rcases le_total φ (((a+l:ℕ):ℝ)*(Real.pi/g.N)) with lo|hi
    · exact left ⟨ph.1,lo⟩
    · exact right ⟨hi,by simpa only [Nat.add_assoc] using ph.2⟩
theorem affine_deficit_of_cover {g : Grid} {width target : ℕ}
    (hN : 0<g.N) (hH : 0<g.H) (prod : g.H*g.scale=20000*65536)
    (heven : 2*(g.N/2)=g.N) (broad : g.N≤6*width) (tree : Covered g target 0 width)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6) (hc : IsCentered p)
    (hf : g.fourth.Contains (1000*‖p.coeff 4‖)) (hg : 1000*‖p.coeff 3‖=g.third)
    (w u : ℂ) (hu : ‖u‖=1) : (Real.pi/g.N)*((1/(g.H:ℝ))*(target:ℝ)) ≤ affineLineDeficit p w u := by
  obtain ⟨r,hr,hdr,hcr,normr,_,_,line⟩ :=
    exists_centered_polynomial_for_target_line p hp (by omega) hc w u hu
  obtain ⟨q,hq,hdq,hcq,hdef,normq,φ,hφ,top⟩ :=
    exists_line_polynomial_with_reflected_phase r hr 6 (by decide) (hdr.trans hd) hcr
  obtain ⟨β,hβ,low⟩ := exists_absolute_sine_phase (q.coeff 3)
  have bound : Real.pi/(6:ℝ)≤(width:ℝ)*(Real.pi/g.N) := by
    have v : (g.N:ℝ)≤6*width := by exact_mod_cast broad
    rw [←mul_div_assoc]
    apply (le_div_iff₀ (by exact_mod_cast hN)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right v Real.pi_pos.le]
  have phase : φ∈angleCell g.N 0 width := by
    simpa only [angleCell,Nat.zero_add,Nat.cast_zero,zero_mul,Set.mem_Icc] using
      And.intro hφ.1 (hφ.2.trans bound)
  obtain ⟨a,b,c,h,t,ph,lb,stop,bins,stride,rows,enough⟩ := tree.locate hN φ β phase hβ
  have n₃ := (normq 3 (by decide)).trans (normr 3 (by decide))
  have n₄ := (normq 4 (by decide)).trans (normr 4 (by decide))
  have area := area_on_phase_rectangle hN hH prod heven stop bins stride rows q hq hdq hcq φ β
    top low (by rwa [n₄]) (by rwa [n₃]) ph lb
  rw [←line,←hdef]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (by exact_mod_cast enough : (target:ℝ)≤phaseMass g t c h) (by positivity)) (by positivity)).trans area
end EHP.Certificates.SexticPhase
end
end

namespace EHP.Certificates.SexticPhase.MassBound
open EHP.Certificates.SexticBands
private def packed : ℕ := 0x10101020202020212121313131313232324242424243434343535353545454546464646465656565757575767676767676868687878787878787879798989898989898989898a9a9a9a9a9a9a9a9a9a9a9aaaaaababababababababababababbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbababababababababababaaaaaaaa9a9a9a9a9a9a9a9a9a9a9989898989898989898989787878787878787878686767676767676757575656565656464646454545454535353434343434242424232323231313131212121202020201010101010101000001010101010101020202020212121313131313232324242424243434343535353545454546464646465656565757575767676767676868687878787878787879798989898989898989898a9a9a9a9a9a9a9a9a9a9a9aaaaaababababababababababababbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbababababababababababaaaaaaaa9a9a9a9a9a9a9a9a9a9a9989898989898989898989787878787878787878686767676767676757575656565656464646454545454535353434343434242424232323231313131212121202020201010101010101000001010101010101020202020212121313131313232324242424243434343535353545454546464646465656565757575767676767676868687878787878787879798989898989898989898a9a9a9a9a9a9a9a9a9a9a9aaaaaababababababababababababbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbababababababababababaaaaaaaa9a9a9a9a9a9a9a9a9a9a9989898989898989898989787878787878787878686767676767676757575656565656464646454545454535353434343434242424232323231313131212121202020201010101010101000001010101010101020202020212121313131313232324242424243434343535353545454546464646465656565757575767676767676868687878787878787879798989898989898989898a9a9a9a9a9a9a9a9a9a9a9aaaaaababababababababababababbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbababababababababababaaaaaaaa9a9a9a9a9a9a9a9a9a9a998989898989898989898978787878787878787868676767676767675757565656565646464645454545453535343434343424242423232323131313121212120202020101010
private def first (d : ℕ) := (packed >>> (8*d)) % 16
private def last (d : ℕ) := (packed >>> (8*d+4)) % 16
private def spanAt (d : ℕ) : IntSpan :=
  let s := FineStrip.sineRange 256 d 11
  ⟨600*s.absLo, 600*s.absHi⟩
private def valid (d : ℕ) : Prop :=
  last d ≤ first d + 2 ∧
  (first d = 0 ∨ (first d : ℤ)*3276800 < (spanAt d).lo) ∧
  (last d = 11 ∨ (spanAt d).hi < ((last d : ℤ)+1)*3276800)
private instance (d : ℕ) : Decidable (valid d) := by
  unfold valid
  infer_instance
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem all_valid : ∀ d : Fin 1014, valid d.val := by
  decide +kernel
private def weight (t : Table) (i d : ℕ) : ℕ :=
  let lo := first d
  let hi := last d
  let a := min 128 (t.score i lo)
  if hi ≤ lo then a else
    let b := min a (t.score i (lo+1))
    if hi ≤ lo+1 then b else min b (t.score i (lo+2))
private theorem weight_cap (t : Table) (i d : ℕ) : weight t i d ≤ 128 := by
  unfold weight
  dsimp only
  split_ifs <;> simp only [min_le_iff] <;> omega
private theorem weight_score (t : Table) (i d k : ℕ) (hd : d < 1014) (hk : k < 12)
    (stride : t.stride = 3276800) (touch : t.meets (spanAt d) k) :
    weight t i d ≤ t.score i k := by
  obtain ⟨size,lo,hi⟩ := all_valid ⟨d,hd⟩
  simp only [Table.meets,Table.edge,stride,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at touch
  change last d ≤ first d + 2 at size
  change first d = 0 ∨ (first d : ℤ)*3276800 < (spanAt d).lo at lo
  change last d = 11 ∨ (spanAt d).hi < ((last d : ℤ)+1)*3276800 at hi
  have h₁ : first d ≤ k := by omega
  have h₂ : k ≤ last d := by omega
  unfold weight
  dsimp only
  have e : k = first d ∨ k = first d+1 ∨ k = first d+2 := by omega
  rcases e with rfl|rfl|rfl <;> split_ifs <;> simp only [min_le_iff] <;> omega
private theorem weight_lower (t : Table) (i d : ℕ) (hd : d < 1014)
    (stride : t.stride = 3276800) (n : ℕ) (hn : n ≤ 12) :
    weight t i d ≤ t.lower i (spanAt d) 128 n := by
  induction n with
  | zero => exact weight_cap t i d
  | succ k ih =>
    rw [Table.lower]
    split
    · exact le_min (ih (by omega)) (weight_score t i d k hd (by omega) stride (by assumption))
    · exact ih (by omega)
private theorem sum_mono (x y : ℕ → ℕ) (n : ℕ) (h : ∀ i, i < n → x i ≤ y i) :
    PairedStripGrid.heightSum x n ≤ PairedStripGrid.heightSum y n := by
  induction n with
  | zero => exact le_rfl
  | succ k ih =>
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h k (by omega))
def lower (t : Table) (c : ℕ) : ℕ :=
  PairedStripGrid.heightSum (fun i => weight t i (3*i+c)) 256
theorem certify (g : Grid) (t : Table) (c : ℕ)
    (N : g.N = 256) (third : g.third = 600) (cap : g.cap = 64)
    (bins : t.bins = 12) (stride : t.stride = 3276800) (hc : c ≤ 248)
    (enough : 7615 ≤ lower t c) : 7615 ≤ phaseMass g t c 8 := by
  refine enough.trans ?_
  unfold lower phaseMass projectionRange
  rw [N,third,cap,bins]
  apply sum_mono
  intro i hi
  exact weight_lower t i (3*i+c) (by omega) stride 12 le_rfl
end EHP.Certificates.SexticPhase.MassBound
namespace EHP.Certificates.SexticPhase.MassBound
open EHP.Certificates.SexticBands
def row (p i : ℕ) := (p >>> (96*i)) % 79228162514264337593543950336
def quick (p : ℕ) : Table := ⟨12,3276800,fun i k => (row p i >>> (8*k)) % 256⟩
def source (s : Array ℕ) : Table := ⟨12,3276800,fun i k => ((s[i]?).getD 0 >>> (8*k)) % 256⟩
theorem applyPacked (g : Grid) (s : Array ℕ) (p : ℕ)
    (eqs : ∀ i : Fin 256, row p i.val = (s[i.val]?).getD 0)
    (c : ℕ) (N : g.N = 256) (third : g.third = 600) (cap : g.cap = 64)
    (hc : c ≤ 248) (enough : 7615 ≤ lower (quick p) c) :
    7615 ≤ phaseMass g (source s) c 8 := by
  apply certify g (source s) c N third cap rfl rfl hc
  refine enough.trans ?_
  unfold lower
  apply sum_mono
  intro i hi
  have same : (quick p).score i = (source s).score i := by
    funext k
    change (row p i >>> (8*k)) % 256 = ((s[i]?).getD 0 >>> (8*k)) % 256
    rw [show row p i = (s[i]?).getD 0 from eqs ⟨i,hi⟩]
  simp only [weight,same,le_refl]
end EHP.Certificates.SexticPhase.MassBound
