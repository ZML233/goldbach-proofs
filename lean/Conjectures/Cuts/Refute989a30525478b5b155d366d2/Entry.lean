import Conjectures.Cuts.Refute989a30525478b5b155d366d2.Part2

section SN15TableSteps
namespace TriangleSN15.Table
open Real TriangleSN15.Move TriangleSN15.Far
noncomputable section

theorem first_hit (T : ℕ → ℝ) (b : ℝ) (h : ∃ n, T n = b) :
    ∃ W, T W = b ∧ ∀ i < W, T i ≠ b := by
  classical
  exact ⟨Nat.find h,Nat.find_spec h,fun _ hi => Nat.find_min h hi⟩

theorem partition {a b L : ℝ} (ha : 1 ≤ a) (hab : a < b) (hl : 1 ≤ L) :
    ∃ (W : ℕ) (T : ℕ → ℝ), 0 < W ∧ T 0 = a ∧ T W = b ∧
      ∀ i < W, T i < T (i+1) ∧ T (i+1) = min b (T i + L*√(T i)) := by
  let T : ℕ → ℝ := Nat.rec a (fun _ t => min b (t + L*√t))
  have h0 : T 0 = a := rfl
  have he (i : ℕ) : T (i+1) = min b (T i + L*√(T i)) := rfl
  have hh (i : ℕ) : 1 ≤ T i ∧ T i ≤ b ∧ min b (a+i) ≤ T i := by
    induction i with
    | zero => simp [h0,ha,hab.le]
    | succ i ih =>
      have hs := one_le_mul_of_one_le_of_one_le hl (Real.one_le_sqrt.mpr ih.1)
      rw [he]
      refine ⟨le_min (ha.trans hab.le) (by linarith [ih.1]),min_le_left _ _,le_min (min_le_left _ _) ?_⟩
      by_cases hc : b ≤ a+i
      · rw [min_eq_left hc] at ih
        exact (min_le_left _ _).trans (by linarith [ih.2.2])
      · rw [min_eq_right (le_of_not_ge hc)] at ih
        push_cast
        exact (min_le_right _ _).trans (by linarith [ih.2.2])
  obtain ⟨k,hk⟩ := exists_nat_gt b
  have hex : ∃ n, T n = b := by
    have hk' := hh k
    rw [min_eq_left (by linarith : b ≤ a+k)] at hk'
    exact ⟨k,le_antisymm hk'.2.1 hk'.2.2⟩
  obtain ⟨W,hw,hmin⟩ := first_hit T b hex
  have hw0 : W ≠ 0 := fun h => hab.ne (h0.symm.trans (h ▸ hw : T 0 = b))
  refine ⟨W,T,Nat.pos_of_ne_zero hw0,h0,hw,?_⟩
  intro i hi
  have hlt := lt_of_le_of_ne (hh i).2.1 (hmin i hi)
  have hs := one_le_mul_of_one_le_of_one_le hl (Real.one_le_sqrt.mpr (hh i).1)
  refine ⟨?_,he i⟩
  rw [he]
  exact lt_min hlt (by linarith)

end
end TriangleSN15.Table
end SN15TableSteps


section SN15TableMass
namespace TriangleSN15.Table
open Finset Real TriangleSN15.Move TriangleSN15.Far TriangleSN15.Moment
noncomputable section

variable {N : ℕ} {G : Finset ℝ}

def capacity (N : ℕ) := ⌊√(left N)/4⌋₊

theorem full_list (Z : ZeroCount) (hn : Ready N) :
    ∃ G : Finset ℝ, ∀ y, y ∈ G ↔ root N < y ∧ y ≤ √N ∧ 0 < znM y := by
  have h0 : 10 ≤ root N := hn.1.2.1
  have h1 : root N + 10 ≤ √N/4 := hn.1.2.2.2.1
  obtain ⟨S,hS,_⟩ := Z (√N) (by linarith)
  refine ⟨(S.image Complex.im).filter (fun y => root N < y ∧ y ≤ √N ∧ 0 < znM y),?_⟩
  intro y
  rw [mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have he : riemannZeta ((1/2:ℂ)+(y:ℂ)*Complex.I) = 0 :=
    apply_eq_zero_of_analyticOrderNatAt_ne_zero h.2.2.ne'
  refine mem_image.mpr ⟨(1/2:ℂ)+(y:ℂ)*Complex.I, (hS _).mpr ?_,by simp⟩
  have hp : 0 < y := by linarith [h.1]
  exact ⟨by norm_num,by norm_num,by simpa using hp,by simpa using h.2.1,he⟩

theorem enough (Z : ZeroCount) (rh : RiemannHypothesis) (hn : Ready N)
    (hg : ∀ y, y ∈ G ↔ root N < y ∧ y ≤ √N ∧ 0 < znM y) :
    capacity N < count G := by
  have h0 : 10 ≤ root N := hn.1.2.1
  have hl : 12 ≤ log (root N) := hn.1.2.2.1
  have h1 : root N + 10 ≤ √N/4 := hn.1.2.2.2.1
  have hh : root N ≤ √N := by linarith
  have hd := znDisc Z rh (by linarith : 3 ≤ root N) hh G (fun y h h' =>
    (hg y).trans ⟨fun hh => hh.2.2,fun hy => ⟨h,h',hy⟩⟩)
  have he : znJ G (root N) (√N) = G :=
    filter_eq_self.mpr fun y hy => ⟨((hg y).mp hy).1,((hg y).mp hy).2.1⟩
  rw [znCnt,he] at hd
  have hlow : √N/4 < (count G:ℝ) := by
    rw [count,Nat.cast_sum]
    linarith [(abs_le.mp hd).1,(ynMain h0 hh hl).1,
      Real.log_le_sub_one_of_pos (by linarith : 0 < root N),
      Real.log_le_sub_one_of_pos (by linarith : 0 < √N)]
  have hx : left N ≤ N := (endpoints hn.1).2.2.1.trans (endpoints hn.1).2.2.2.1
  exact Nat.cast_lt.mp (((Nat.floor_le (by positivity : 0 ≤ √(left N)/4)).trans
    (div_le_div_of_nonneg_right (sqrt_le_sqrt hx) (by norm_num : (0:ℝ) ≤ 4))).trans_lt hlow)

theorem cap_lower (hn : Ready N) : 9*log N ≤ √(left N)/4 := by
  obtain ⟨ha,_,_⟩ := endpoints hn.1
  have h0 : 10 ≤ root N := hn.1.2.1
  have hl := hn.2.1
  obtain ⟨_,_,_,_,_,_,he,hs⟩ := hn.1
  have hr : 2 * √(root N) ≤ root N := by
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ root N)]
  have he' := mul_le_mul_of_nonneg_right he (sqrt_nonneg (root N))
  change log N^2+2 ≤ width N*√(root N) at hs
  change width N*√(root N) ≤ _ at he'
  have hh : 12*log N ≤ root N := by nlinarith
  have hh' : 120*log N ≤ √N := by nlinarith [root_sq N]
  have hm : √N ≤ 2*√(left N) := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg N),Real.sq_sqrt (endpoints hn.1).2.1.le,
      sqrt_nonneg (left N)]
  linarith

theorem fits_one (Z : ZeroCount) (rh : RiemannHypothesis) (hn : Ready N)
    (hg : ∀ y, y ∈ G ↔ root N < y ∧ y ≤ √N ∧ 0 < znM y)
    (y : ℝ) (hy : y ∈ G) : znM y ≤ capacity N := by
  let a := max (root N) (y-1)
  obtain ⟨hy0,hy1,_⟩ := (hg y).mp hy
  have h0 : 10 ≤ root N := hn.1.2.1
  have ha : root N ≤ a := le_max_left _ _
  have hay : a < y := max_lt hy0 (by linarith)
  have hw : y-a ≤ 1 := by linarith [show y-1 ≤ a from le_max_right _ _]
  have hla := (show 12 ≤ log (root N) from hn.1.2.2.1).trans (log_le_log (by linarith) ha)
  have hd := znDisc Z rh (by linarith : 3 ≤ a) hay.le G (fun z h h' =>
    (hg z).trans ⟨fun hh => hh.2.2,fun hz => ⟨ha.trans_lt h,h'.trans hy1,hz⟩⟩)
  have hm : (znM y:ℝ) ≤ znCnt G a y :=
    single_le_sum (f := fun z => (znM z:ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (show y ∈ znJ G a y from mem_filter.mpr ⟨hy,hay,le_rfl⟩)
  have hly := log_le_log (by linarith : 0 < a) hay.le
  have hny := log_le_log (by linarith : 0 < y) (hy1.trans (small_end hn.1.1))
  apply Nat.le_floor
  linarith [(abs_le.mp hd).2,(ynMain (h0.trans ha) hay.le hla).2,
    mul_le_mul_of_nonneg_right hw (by linarith : 0 ≤ log y),cap_lower hn]

theorem exists_admissible (Z : ZeroCount) (rh : RiemannHypothesis) (hn : Ready N) :
    ∃ W T Γ, admissible N W T Γ := by
  obtain ⟨G,hg⟩ := full_list Z hn
  obtain ⟨B,hB,Γ,hΓ,hm,hcap,hnext⟩ :=
    select hg (enough Z rh hn hg) (fits_one Z rh hn hg)
  have h0 : 10 ≤ root N := hn.1.2.1
  obtain ⟨W,T,hw,ht,hb,hs⟩ := partition (by linarith : 1 ≤ root N) hB hn.1.2.2.2.2.2.1
  subst B
  exact ⟨W,T,Γ,hw,ht,hs,hΓ,hm,hcap,hnext⟩

end
end TriangleSN15.Table
end SN15TableMass


section SN15EndWave
namespace TriangleSN15.Endgame
open Real Finset TriangleSN15.Prime TriangleSN15.Move TriangleSN15.Moment TriangleSN15.Far
noncomputable section

abbrev Choice := Bool × Bool
def shift (c : ℝ) (p : Choice) := if p.1 then c+1/2 else c
def weight (p : Choice) : ℂ := if p.1 then 1/2 else -(1/2)
def blend (f : Choice → ℝ → ℂ) (x : ℝ) := ∑ p, weight p * f p x

def waves (N : ℕ) (T : ℕ → ℝ) (Γ : Finset ℝ) (i : ℕ) (c : ℝ) (p : Choice) :=
  signal N T Γ i (shift c p) p.2

def corr (δ y c x : ℝ) := 2*(znM y:ℝ)^2/x * (1-cos ((snap δ c y-y)*log x))
def piece (δ y c x : ℝ) : ℂ :=
  ((-2*(znM y:ℝ)/√x*(cos (snap δ c y*log x)-cos (y*log x)) + corr δ y c x : ℝ) : ℂ)
def remainderAt (δ y c x : ℝ) : ℂ := ((corr δ y c x - corr δ y (c+1/2) x)/2 : ℝ)
def rest (N : ℕ) (T : ℕ → ℝ) (Γ : Finset ℝ) (i : ℕ) (c x : ℝ) :=
  ∑ y ∈ block Γ T i, remainderAt (spacing N) y c x
def packet (N : ℕ) (T : ℕ → ℝ) (Γ : Finset ℝ) (i : ℕ) (c x : ℝ) :=
  ((∑ y ∈ block Γ T i, piece (spacing N) y c x) +
    (-1:ℂ)*(∑ y ∈ block Γ T i, piece (spacing N) y (c+1/2) x))/2

theorem two_phases (u x : ℝ) :
    tone u x + tone (-u) x = 2 * (cos (u * log x):ℂ) / (√x:ℂ) := by
  rw [tone,tone,← add_div,phase_flip (log x) u,phase_flip (log x) (-u)]
  unfold phase
  rw [neg_mul,Complex.ofReal_neg,Complex.ofReal_cos,Complex.cos]
  ring

theorem piece_eq (δ y c x : ℝ) :
    (piece δ y c x + -1 * piece δ y (c+1/2) x)/2 =
    (∑ p : Choice, weight p * (Moment.multiplicity y *
      tone (signedSnap δ (shift c p) p.2 y) x)) + remainderAt δ y c x := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,shift,weight,signedSnap,
    Bool.false_eq_true,↓reduceIte,piece,remainderAt,Moment.multiplicity]
  push_cast
  have h1 := two_phases (snap δ c y) x
  have h2 := two_phases (snap δ (c+1/2) y) x
  push_cast at h1 h2
  linear_combination (norm := ring) ((znM y:ℂ)/2) * h1 - ((znM y:ℂ)/2) * h2

theorem packet_eq (N : ℕ) (T : ℕ → ℝ) (Γ : Finset ℝ) (i : ℕ) (c x : ℝ) :
    packet N T Γ i c x = blend (waves N T Γ i c) x + rest N T Γ i c x := by
  unfold packet blend waves signal rest
  simp_rw [wave_sum]
  rw [Finset.mul_sum,← sum_add_distrib,Finset.sum_div]
  simp_rw [piece_eq,sum_add_distrib,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem form_eq (N : ℕ) (T : ℕ → ℝ) (Γ : Finset ℝ) (i j : ℕ) (c : ℝ) :
    triangleForm N T Γ i j c =
    discrete N (indices N) (packet N T Γ i c) (packet N T Γ j c) := by
  rfl

end
end TriangleSN15.Endgame
end SN15EndWave


section SN15EndLinear
namespace TriangleSN15.Endgame
open Finset Real ArithmeticFunction TriangleSN15.Move
noncomputable section

def size (I : Finset ℕ) (f : ℝ → ℂ) := ∑ n ∈ I, vonMangoldt n * ‖f n‖
theorem size_nn (I : Finset ℕ) (f : ℝ → ℂ) : 0 ≤ size I f :=
  sum_nonneg fun _ _ => mul_nonneg vonMangoldt_nonneg (norm_nonneg _)

theorem size_bound (N : ℕ) (I : Finset ℕ) (f g : ℝ → ℂ) :
    ‖discrete N I f g‖ ≤ size I f * size I g := by
  rw [discrete,size,size,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
  split
  · rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)]
    exact le_of_eq (by ring)
  · rw [norm_zero]
    exact mul_nonneg (mul_nonneg vonMangoldt_nonneg (norm_nonneg _))
      (mul_nonneg vonMangoldt_nonneg (norm_nonneg _))

theorem flip (N : ℕ) (I : Finset ℕ) (f g : ℝ → ℂ) :
    discrete N I f g = discrete N I g f := by
  rw [discrete,discrete,sum_comm]
  refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
  rw [Nat.add_comm m n,mul_comm (vonMangoldt m) (vonMangoldt n)]
  split <;> ring

theorem plus (N : ℕ) (I : Finset ℕ) (f g v : ℝ → ℂ) :
    discrete N I (fun x => f x + g x) v = discrete N I f v + discrete N I g v := by
  simp only [discrete,← sum_add_distrib]
  refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
  split <;> ring

theorem weight_le (p : Choice) : ‖weight p‖ ≤ 1 := by
  unfold weight
  split <;> norm_num [norm_div]

theorem blend_size {I : Finset ℕ} {f : Choice → ℝ → ℂ} {M : ℝ}
    (hf : ∀ p, size I (f p) ≤ M) : size I (blend f) ≤ 4*M := by
  have hu : size I (blend f) ≤ ∑ p, size I (f p) := by
    unfold size blend
    rw [sum_comm (s := (univ : Finset Choice))]
    refine sum_le_sum fun n _ => ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) vonMangoldt_nonneg
    refine sum_le_sum fun p _ => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (weight_le p)
  refine hu.trans ((sum_le_card_nsmul _ _ M (fun p _ => hf p)).trans_eq ?_)
  simp [Choice,nsmul_eq_mul]

theorem blend_discrete (N : ℕ) (I : Finset ℕ) (f : Choice → ℝ → ℂ) (g : ℝ → ℂ) :
    discrete N I (blend f) g = ∑ p, weight p * discrete N I (f p) g := by
  unfold discrete blend
  simp_rw [Finset.mul_sum]
  rw [sum_comm (s := (univ : Finset Choice))]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_comm (s := (univ : Finset Choice))]
  refine sum_congr rfl fun m _ => ?_
  split
  · rw [Finset.sum_mul]
    refine sum_congr rfl fun p _ => ?_
    ring
  · simp

theorem best (N : ℕ) (I : Finset ℕ) (f : Choice → ℝ → ℂ) (g : ℝ → ℂ) :
    ∃ p, ‖discrete N I (blend f) g‖ ≤ 4*‖discrete N I (f p) g‖ := by
  obtain ⟨p,_,hp⟩ := exists_max_image univ (fun p => ‖discrete N I (f p) g‖) univ_nonempty
  refine ⟨p,?_⟩
  rw [blend_discrete]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ ‖discrete N I (f p) g‖ ?_).trans_eq ?_)
  · intro q hq
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (weight_le q)).trans (hp q hq)
  · simp [Choice,nsmul_eq_mul]

end
end TriangleSN15.Endgame
end SN15EndLinear


section SN15EndRest
namespace TriangleSN15.Endgame
open Finset Real TriangleSN15.Move TriangleSN15.Moment TriangleSN15.Far
open ArithmeticFunction (vonMangoldt vonMangoldt_le_log)
noncomputable section

variable {N W : ℕ} {T : ℕ → ℝ} {Γ : Finset ℝ}

/-- The extremal indices argument is adapted from SN12, noCard. -/
theorem short_band (hn : Ready N) : ((indices N).card:ℝ) ≤ 2*N*width N := by
  let I := indices N
  have he : 1 ≤ (N:ℝ)/2*width N := hn.2.2.1
  by_cases hs : I.Nonempty
  · let i := I.min' hs
    let j := I.max' hs
    have hi : i ∈ I := I.min'_mem hs
    have hj : j ∈ I := I.max'_mem hs
    have hu : I ⊆ Icc i j := fun n h => mem_Icc.mpr ⟨I.min'_le _ h,I.le_max' _ h⟩
    have hc := card_le_card hu
    rw [Nat.card_Icc] at hc
    have hij : i ≤ j := I.min'_le _ hj
    have hc' : (I.card:ℝ)+i ≤ (j:ℝ)+1 := by exact_mod_cast (show I.card+i ≤ j+1 by omega)
    change (I.card:ℝ) ≤ _
    have hl := ((indices_cover hn.1 i).mp hi).1
    have hr := ((indices_cover hn.1 j).mp hj).2
    unfold left at hl
    unfold right at hr
    linarith
  change (I.card:ℝ) ≤ _
  rw [not_nonempty_iff_eq_empty.mp hs,card_empty,Nat.cast_zero]
  linarith

theorem corr_bound (δ y c x : ℝ) (hx : 0 < x) :
    |corr δ y c x| ≤ 4*(znM y:ℝ)^2/x := by
  unfold corr
  rw [abs_mul,abs_of_nonneg (show 0 ≤ 2*(znM y:ℝ)^2/x by positivity)]
  have h : |1-cos ((snap δ c y-y)*log x)| ≤ 2 := by
    exact (abs_sub _ _).trans (by linarith [abs_one (α:=ℝ),abs_cos_le_one ((snap δ c y-y)*log x)])
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)

theorem rest_atom (δ y c x : ℝ) (hx : 0 < x) (hx' : (N:ℝ)/4 ≤ x)
    (hm : (znM y:ℝ) ≤ 9*log N) (hN : (0:ℝ) < N) :
    ‖remainderAt δ y c x‖ ≤ (znM y:ℝ) * (144*log N/N) := by
  rw [remainderAt,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h := (abs_sub (corr δ y c x) (corr δ y (c+1/2) x)).trans
    (add_le_add (corr_bound δ y c x hx) (corr_bound δ y (c+1/2) x hx))
  refine (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ)≤2)).trans ?_
  have hh := div_le_div₀ (by have := log_natCast_nonneg N; positivity : 0 ≤ (4:ℝ)*znM y*(9*log N))
    (show 4*(znM y:ℝ)^2 ≤ 4*znM y*(9*log N) by
      linarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (znM y) : (0:ℝ) ≤ _)])
    (by positivity : (0:ℝ)<N/4) hx'
  convert (show (4*(znM y:ℝ)^2/x+4*(znM y:ℝ)^2/x)/2 ≤ 4*znM y*(9*log N)/((N:ℝ)/4) by linarith only [hh]) using 1
  ring

def restLimit (N : ℕ) := 576*root N*width N*log N^5

theorem rest_size (Z : ZeroCount) (rh : RiemannHypothesis)
    (hn : Ready N) (h : admissible N W T Γ) {i : ℕ} (hi : i < W) (c : ℝ) :
    size (indices N) (rest N T Γ i c) ≤ restLimit N := by
  obtain ⟨h0,hB,hM⟩ := window_data Z rh hn.1 h
  have hN := hn.1.1
  have hp : (0:ℝ) < N := by positivity
  have hl := hn.2.1
  have hl' : 0 ≤ log N := by linarith
  have hr : 0 ≤ root N := by unfold root; positivity
  have hw : 0 ≤ width N := by unfold width; positivity
  have hu (y) (hy : y ∈ block Γ T i) : (znM y:ℝ) ≤ 9*log N := by
    have hh := unit_mass Z rh h h0 (hB.trans (small_end hN)) (key y)
    have hm : (znM y:ℝ) ≤ mass (Γ.filter fun z => key z = key y) :=
      single_le_sum (f := fun z => (znM z:ℝ)) (fun _ _ => Nat.cast_nonneg _)
        (show y ∈ Γ.filter (fun z => key z = key y) from mem_filter.mpr ⟨(mem_filter.mp hy).1,rfl⟩)
    linarith
  let C := log N * (root N * (2*log N^3) * (144*log N/N))
  have hc : 0 ≤ C := by unfold C; positivity
  have hv (n) (hn' : n ∈ indices N) :
      vonMangoldt n * ‖rest N T Γ i c n‖ ≤ C := by
    have hx := (indices_cover hn.1 n).mp hn'
    obtain ⟨ha,ha',_,hb,_⟩ := endpoints hn.1
    have hx' := ha'.trans_le hx.1
    refine mul_le_mul (vonMangoldt_le_log.trans (log_le_log hx' (hx.2.trans hb))) ?_
      (norm_nonneg _) hl'
    have hm := (hM i hi).trans (mul_le_mul_of_nonneg_right (height h hB hi.le) (by positivity))
    refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hm
      (by positivity : 0 ≤ 144*log N/N)))
    rw [mass,Finset.sum_mul]
    exact sum_le_sum fun y hy => rest_atom _ _ _ _ hx' (ha.trans hx.1) (hu y hy) hp
  refine (sum_le_card_nsmul _ _ C hv).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (short_band hn) hc).trans_eq ?_
  unfold C restLimit
  field_simp
  ring

end
end TriangleSN15.Endgame
end SN15EndRest


section SN15EndPair
namespace TriangleSN15.Endgame
open Finset Real TriangleSN15.Move TriangleSN15.Moment TriangleSN15.Far
noncomputable section

theorem pair_max {N : ℕ} {I : Finset ℕ} {M B : ℝ}
    {f g : Choice → ℝ → ℂ} {u v : ℝ → ℂ}
    (hf : ∀ p, size I (f p) ≤ M) (hg : ∀ p, size I (g p) ≤ M)
    (hu : size I u ≤ B) (hv : size I v ≤ B) (hb : B ≤ M) :
    ∃ p q, ‖discrete N I (fun x => blend f x + u x) (fun x => blend g x + v x)‖ ≤
      16*‖discrete N I (f p) (g q)‖ + 9*M*B := by
  have hb' := (size_nn _ _).trans hv
  have hm := hb'.trans hb
  obtain ⟨p,hp⟩ := best N I f (blend g)
  obtain ⟨q,hq⟩ := best N I g (f p)
  rw [flip N I (f p) (blend g)] at hp
  rw [flip N I (g q) (f p)] at hq
  have ha := (size_bound N I v (blend f)).trans
    (mul_le_mul hv (blend_size hf) (size_nn _ _) hb')
  have hc := (size_bound N I (blend g) u).trans
    (mul_le_mul (blend_size hg) hu (size_nn _ _) (by positivity))
  have hd := (size_bound N I v u).trans
    (mul_le_mul (hv.trans hb) hu (size_nn _ _) hm)
  refine ⟨p,q,?_⟩
  rw [plus,flip N I (blend f),flip N I u,plus,plus,flip N I (blend g) (blend f)]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
  linarith only [hp,hq,ha,hc,hd]

variable {N W : ℕ} {T : ℕ → ℝ} {Γ : Finset ℝ}

theorem rest_small (hn : Ready N) : restLimit N ≤ firstLimit N := by
  have hl := hn.2.1
  have he : width N * log N^4 ≤ 1 := hn.2.2.2.1
  have hw : 0 ≤ width N := by unfold width; positivity
  have hL : 0 ≤ log N := by linarith
  have h0 : 10 ≤ root N := hn.1.2.1
  have hr : root N ≤ √N := by nlinarith [root_sq N]
  have hh : width N * log N ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith) (by decide : 4 ≠ 0)) hw).trans he
  calc
    _ = 576 * root N * (width N*log N) * log N^4 := by unfold restLimit; ring
    _ ≤ 500000 * √N * 1 * log N^4 := by
      have hr' : 0 ≤ root N := by linarith
      gcongr
      norm_num
    _ = _ := by rw [mul_one,firstLimit]

theorem realized (Z : ZeroCount) (rh : RiemannHypothesis)
    (hn : Ready N) (h : admissible N W T Γ) {i j : ℕ} (hi : i < W) (hj : j < W)
    (c : ℝ) :
    ∃ p q, ‖triangleForm N T Γ i j c‖ ≤
      16*‖discrete N (indices N) (waves N T Γ i c p) (waves N T Γ j c q)‖ +
      9*firstLimit N*restLimit N := by
  rw [form_eq,show packet N T Γ i c = _ from funext (packet_eq N T Γ i c),
    show packet N T Γ j c = _ from funext (packet_eq N T Γ j c)]
  exact pair_max (fun p => (uniform_moment Z rh hn h hi (shift c p) p.2).2)
    (fun q => (uniform_moment Z rh hn h hj (shift c q) q.2).2)
    (rest_size Z rh hn h hi c) (rest_size Z rh hn h hj c) (rest_small hn)

end
end TriangleSN15.Endgame
end SN15EndPair


section SN15EndCoeff
namespace TriangleSN15.Endgame
open Finset Real TriangleSN15.Move TriangleSN15.Moment TriangleSN15.Far TriangleSN15.Near
noncomputable section

/-- Approximate the supremum separately at each pair. No existence of a
    maximizing shift or regularity of the maximizing rule is required. -/
theorem harmonic_witness (f : ℝ → ℂ) :
    ∃ c : ℝ, ‖harmonic f‖^2 ≤ 8 * ‖f c‖^2 := by
  by_contra! h
  have hu := harmonic_sq_le (f := f) (B := ‖harmonic f‖^2/8)
    (fun c _ => by linarith [h c])
  linarith [h 0,sq_nonneg ‖f 0‖]

def loss (N : ℕ) := 9*firstLimit N*restLimit N

theorem pair_square {x y z : ℂ} {r : ℝ} (h : ‖x‖ ≤ 16*‖y‖ + r) :
    8*‖x‖^2 ≤ 8192*(‖y-z‖^2+‖z‖^2+r^2) := by
  have ht : ‖y‖ ≤ ‖y-z‖+‖z‖ := by simpa using norm_add_le (y-z) z
  have hs := pow_le_pow_left₀ (norm_nonneg x) h 2
  have hu := pow_le_pow_left₀ (norm_nonneg y) ht 2
  linarith only [hs,hu,sq_nonneg (16*‖y‖-r),sq_nonneg (‖y-z‖-‖z‖),sq_nonneg r]

variable {N W : ℕ} {T : ℕ → ℝ} {Γ : Finset ℝ}

theorem matrix (Z : ZeroCount) (rh : RiemannHypothesis)
    (hn : Ready N) (h : admissible N W T Γ) :
    ∃ (c d : ℕ → ℕ → ℝ) (σ τ : ℕ → ℕ → Bool), ∀ j < W, ∀ i < j,
      ‖coeff N T Γ i j‖^2 ≤ 8192*(‖difference N T Γ c d σ τ i j‖^2 +
        ‖continuousTerm N T Γ c d σ τ i j‖^2 + loss N^2) := by
  have hs (i j : ℕ) : ∃ (a b : ℝ) (s t : Bool), j < W → i < j →
      ‖coeff N T Γ i j‖^2 ≤ 8192*(
        ‖difference N T Γ (fun _ _ => a) (fun _ _ => b) (fun _ _ => s) (fun _ _ => t) i j‖^2 +
        ‖continuousTerm N T Γ (fun _ _ => a) (fun _ _ => b) (fun _ _ => s) (fun _ _ => t) i j‖^2 +
        loss N^2) := by
    by_cases hh : j < W ∧ i < j
    · obtain ⟨c,hc⟩ := harmonic_witness (triangleForm N T Γ i j)
      obtain ⟨p,q,hpq⟩ := realized Z rh hn h (hh.2.trans hh.1) hh.1 c
      refine ⟨shift c p,shift c q,p.2,q.2,fun _ _ => hc.trans ?_⟩
      exact pair_square (z := triangle (left N) (right N) (waves N T Γ i c p)
        (waves N T Γ j c q)) hpq
    exact ⟨0,0,false,false,fun hj hi => (hh ⟨hj,hi⟩).elim⟩
  choose c d σ τ hp using hs
  exact ⟨c,d,σ,τ,fun j hj i hi => hp i j hj hi⟩

end
end TriangleSN15.Endgame
end SN15EndCoeff


section SN15EndScale
namespace TriangleSN15.Endgame
open Finset Real TriangleSN15.Move TriangleSN15.Moment TriangleSN15.Far TriangleSN15.Near
noncomputable section

def penalty : ℝ := (4*9*500000*576)^2
def mainConstant : ℝ := 14400000002949120

theorem normal (N : ℕ) : rate N * scale N = (N:ℝ)^2 * width N * log N^18 := by
  unfold rate scale width
  rw [neg_div,Real.rpow_neg (Nat.cast_nonneg _),show log N^(12:ℝ) = log N^(12:ℕ) by simp]
  ring

variable {N W : ℕ} {T : ℕ → ℝ} {Γ : Finset ℝ}

theorem loss_bound (hn : Ready N) (hW : (W:ℝ) ≤ 4*root N) :
    (∑ j ∈ range W, ∑ _i ∈ range j, loss N^2) ≤ penalty*(rate N * scale N) := by
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg W) hW 2
  have he : width N ≤ 1/3 := hn.1.2.2.2.2.2.2.1
  have he0 : 0 ≤ width N := by unfold width; positivity
  have hrow (j : ℕ) (hj : j ∈ range W) :
      (∑ _i ∈ range j, loss N^2) ≤ W * loss N^2 := by
    rw [sum_const,card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp hj).le) (sq_nonneg _)
  refine (sum_le_sum hrow).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,← mul_assoc,← sq,normal]
  refine (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)).trans ?_
  have hh : (4*root N)^2 * loss N^2 =
      penalty * ((N:ℝ)^2 * width N^2 * log N^18) := by
    unfold loss firstLimit restLimit penalty
    rw [show (4*root N)^2 * (9*(500000*√N*log N^4)*(576*root N*width N*log N^5))^2 =
      (4*9*500000*576:ℝ)^2 * (((root N^2)^2 * (√N)^2) * width N^2 * log N^18) by ring,
      root_sq,Real.sq_sqrt (Nat.cast_nonneg _),sq (N:ℝ)]
  rw [hh]
  have ht : width N^2 ≤ width N := by nlinarith
  have hp : 0 ≤ penalty := by unfold penalty; positivity
  gcongr

theorem main_scale (hn : Ready N) :
    14400000002949120 * (N:ℝ)^2 * width N * log N^11 ≤ mainConstant*(rate N * scale N) := by
  have ht := pow_le_pow_right₀ (by linarith [hn.2.1] : 1 ≤ log N) (by decide : 11 ≤ 18)
  have he0 : 0 ≤ width N := by unfold width; positivity
  rw [normal,mainConstant]
  exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq (by ring)

end
end TriangleSN15.Endgame
end SN15EndScale


section SN15EndFinal
namespace TriangleSN15.Endgame
open Finset Filter Real TriangleSN15.Move TriangleSN15.Moment TriangleSN15.Prime
open TriangleSN15.Near TriangleSN15.Build
noncomputable section

def constant (K : ℝ) := 8192 * (K + mainConstant + penalty)

theorem total (Z : ZeroCount) (rh : RiemannHypothesis)
    {N W : ℕ} {T : ℕ → ℝ} {Γ : Finset ℝ} {K : ℝ}
    (hn : Ready N) (h : admissible N W T Γ) (hr : Replaced N K) :
    (∑ j ∈ range W, ∑ i ∈ range j, ‖coeff N T Γ i j‖^2) ≤
      (constant K * rate N) * scale N := by
  obtain ⟨c,d,σ,τ,hp⟩ := matrix Z rh hn h
  have h1 := hr W T Γ h c d σ τ
  have h2 := (continuous_total Z rh hn h c d σ τ).trans (main_scale hn)
  have h3 := loss_bound hn (window_number hn.1 h (window_data Z rh hn.1 h).2.1)
  refine (sum_le_sum fun j hj => sum_le_sum fun i hi =>
    hp j (mem_range.mp hj) i (mem_range.mp hi)).trans ?_
  simp only [← Finset.mul_sum,Finset.sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) h3)
    (by norm_num : (0:ℝ) ≤ 8192)).trans_eq ?_
  unfold constant
  ring

/-- The total bound applies to the actual frozen second harmonic, along
    an unbounded sequence of even N with constructed zero tables. -/
theorem witnesses (F : Frontier) (Z : ZeroCount) (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ cut : ℕ, ∃ N : ℕ, cut ≤ N ∧ Even N ∧
    ∃ W T Γ, admissible N W T Γ ∧
      (∑ j ∈ range W, ∑ i ∈ range j, ‖coeff N T Γ i j‖^2) ≤
        (C * rate N) * scale N := by
  obtain ⟨K,hK,h⟩ := unbounded F Z rh
  obtain ⟨M,hM⟩ := eventually_atTop.mp eventually_ready
  refine ⟨constant K,by unfold constant mainConstant penalty; positivity,?_⟩
  intro cut
  obtain ⟨N,hn,he,hr⟩ := h (max M cut)
  have hh := hM N (by omega)
  obtain ⟨W,T,Γ,hw⟩ := Table.exists_admissible Z rh hh
  exact ⟨N,by omega,he,W,T,Γ,hw,total Z rh hh hw hr⟩

theorem refute (F : Frontier) (Z : ZeroCount) (rh : RiemannHypothesis) : ¬ Recorded := by
  intro lower
  obtain ⟨a,ha,N₀,_,hl⟩ := lower rh
  obtain ⟨K,_,hk⟩ := witnesses F Z rh
  have hlim : Tendsto (fun n => K * rate n) atTop (nhds 0) := by
    simpa using rate_tends_zero.const_mul K
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds ha))
  obtain ⟨N,hN,_,W,t,Γ,had,hup⟩ := hk (max 2 (max N₀ M))
  obtain ⟨hw,ht,hrec,hfull,hB,hcap,hnext⟩ := had
  have hlo : a * scale N ≤ ∑ j ∈ range W, ∑ i ∈ range j, ‖coeff N t Γ i j‖^2 := by
    rw [scale,← mul_assoc]
    exact hl N (by omega) W t Γ hw ht hrec hfull hB hcap hnext
  have hn : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hpos : 0 < scale N := by
    unfold scale
    have := Real.log_pos hn
    positivity
  exact (mul_lt_mul_of_pos_right (hM N (by omega)) hpos).not_ge (hlo.trans hup)

end
end TriangleSN15.Endgame
end SN15EndFinal

