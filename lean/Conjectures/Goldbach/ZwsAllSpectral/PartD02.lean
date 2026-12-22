import Conjectures.Goldbach.ZwsAllSpectral.PartD01
import Conjectures.Goldbach.ZwsAllSpectral.PartC12
import Conjectures.Goldbach.ZwsAllSpectral.PartC02
import Conjectures.Goldbach.ZwsAllSpectral.Common01
import Conjectures.Goldbach.ZwsAllSpectral.PartC14

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- LoghatBoundsClose47a -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho hS)
open ChenLoghat.Blend (flow1)
open Second.Early
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {I K J D : List ℕ} {z : ℝ}
open SignedReflection.Reciprocal.Micro.Joint.Beam
open ChenLoghat.Wide
open ChenLoghat.Blend (ramp)
namespace Case47a
set_option maxHeartbeats 2250000 in
def wallet : Band.Budget := ⟨fun _ => 0,109024734,26899281340⟩
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
theorem checked : wallet.check panel = true := by decide +kernel
variable (x : panel.Step N d)
include x in
set_option maxHeartbeats 2250000 in
lemma logs : 46 ≤ log N ∧ log N ≤ 47 :=
  x.logs (by change (46:ℝ)*64+1 ≤ 2945; norm_num)
    (by change (3008:ℝ) ≤ 47*64; norm_num)
set_option maxHeartbeats 2250000 in
theorem ordinary :
    ChenLoghat.Blend.debit N z73 (ramp x.pane) + B .first N z73 * inactiveMark N panel.outside.toFinset/2 ≤
      B .first N z73 * (72958118660/100000000000 + rho N * (2160962792933853163/20000000000)) := by
  have hl := logs x
  have hy : x.pane.Y = 1019/64 := by
    change panel.y = _
    norm_num [Band.y,panel,sheet47a]
  have ht : x.pane.h = 32/64 := by
    change panel.h = _
    norm_num [Band.h,panel,sheet47a]
  have h₃ := ChenLoghat.Rough.price24000_47 (z:=z73) (y:=exp (x.pane.Y-x.pane.h))
    hl.1 hl.2 (exp_le_exp.mpr (by norm_num)) (exp_le_exp.mpr (by rw [hy,ht]; norm_num)) z73_range.2
  have hz := below73 (N:=N) (by linarith only [hl.1])
  have hm := x.marks exact_panel
  have h₁ := Allowance.box47a.full ChenTent.lines Allowance.good73 (le_trans (by decide) x.size)
    (by linarith only [hl.1]) (by linarith only [z73_range.1]) hz x.pane hy ht
    (by linarith only [hy,hl.1]) panel.outside.toFinset
    (exp_le_exp.mpr (by norm_num)) hm.1 hm.2
  exact x.boxed exact_panel Allowance.good73 hz h₁ Allowance.squares47a h₃ (by norm_num) (by norm_num)
set_option maxHeartbeats 2250000 in
theorem reflected :
    ChenLoghat.Blend.charge N z73 (ramp x.pane) ≤ B .first N z73 *
      (wallet.reflected panel N d + inactiveMark N panel.outside.toFinset/2) := by
  exact complete.direct x ChenTent.lines checked
    (by change (3008:ℝ)/64 - _ - 2*((987:ℝ)/64) ≤ 1026/64; norm_num)
include x in
set_option maxHeartbeats 2250000 in
theorem effective (he : Even N) :
    (N:ℝ)/(600 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hl := logs x
  have hg := gross73 he (by linarith only [hl.1])
  refine x.combined_at (a:=600) (by norm_num) (κ:=684014/1000000) (δ:=928/1000000) exact_panel checked
    hg (ordinary x) (reflected x) (density73 N) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
  · change _ ≤ (109024734:ℝ)
    norm_num
  · change (26899281340:ℝ)/100000000000+_+_ ≤ _
    norm_num
  · have h : (d:ℝ) ≤ 3008 := x.ceiling
    linarith only [x.hi,h]
  have h : (2945:ℝ) ≤ d := x.floor
  linarith only [x.lo,h]
set_option maxHeartbeats 2250000 in
theorem full (he : Even N) (hl : (2945:ℝ) ≤ 64*log N + 1)
    (hu : 64*log N ≤ 3008) :
    (N:ℝ)/(600 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  obtain ⟨d,x⟩ := Band.choose regular (by decide) hl hu
  exact effective x he
end Case47a
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsClose48a -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho hS)
open ChenLoghat.Blend (flow1)
open Second.Early
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {I K J D : List ℕ} {z : ℝ}
open SignedReflection.Reciprocal.Micro.Joint.Beam
open ChenLoghat.Wide
open ChenLoghat.Blend (ramp)
namespace Case48a
set_option maxHeartbeats 2250000 in
def wallet : Band.Budget := ⟨fun _ => 0,172413373,25969444970⟩
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
theorem checked : wallet.check panel = true := by decide +kernel
variable (x : panel.Step N d)
include x in
set_option maxHeartbeats 2250000 in
lemma logs : 47 ≤ log N ∧ log N ≤ 48 :=
  x.logs (by change (47:ℝ)*64+1 ≤ 3009; norm_num)
    (by change (3072:ℝ) ≤ 48*64; norm_num)
set_option maxHeartbeats 2250000 in
theorem ordinary :
    ChenLoghat.Blend.debit N z73 (ramp x.pane) + B .first N z73 * inactiveMark N panel.outside.toFinset/2 ≤
      B .first N z73 * (73889855030/100000000000 + rho N * (3428735561847665972/20000000000)) := by
  have hl := logs x
  have hy : x.pane.Y = 1046/64 := by
    change panel.y = _
    norm_num [Band.y,panel,sheet48a]
  have ht : x.pane.h = 32/64 := by
    change panel.h = _
    norm_num [Band.h,panel,sheet48a]
  have h₃ := ChenLoghat.Rough.price24000_48 (z:=z73) (y:=exp (x.pane.Y-x.pane.h))
    hl.1 hl.2 (exp_le_exp.mpr (by norm_num)) (exp_le_exp.mpr (by rw [hy,ht]; norm_num)) z73_range.2
  have hz := below73 (N:=N) (by linarith only [hl.1])
  have hm := x.marks exact_panel
  have h₁ := Allowance.box48a.full ChenTent.lines Allowance.good73 (le_trans (by decide) x.size)
    (by linarith only [hl.1]) (by linarith only [z73_range.1]) hz x.pane hy ht
    (by linarith only [hy,hl.1]) panel.outside.toFinset
    (exp_le_exp.mpr (by norm_num)) hm.1 hm.2
  exact x.boxed exact_panel Allowance.good73 hz h₁ Allowance.squares48a h₃ (by norm_num) (by norm_num)
set_option maxHeartbeats 2250000 in
theorem reflected :
    ChenLoghat.Blend.charge N z73 (ramp x.pane) ≤ B .first N z73 *
      (wallet.reflected panel N d + inactiveMark N panel.outside.toFinset/2) := by
  exact complete.direct x ChenTent.lines checked
    (by change (3072:ℝ)/64 - _ - 2*((1014:ℝ)/64) ≤ 1026/64; norm_num)
include x in
set_option maxHeartbeats 2250000 in
theorem effective (he : Even N) :
    (N:ℝ)/(600 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hl := logs x
  have hg := gross73 he (by linarith only [hl.1])
  refine x.combined_at (a:=600) (by norm_num) (κ:=684273/1000000) (δ:=909/1000000) exact_panel checked
    hg (ordinary x) (reflected x) (density73 N) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
  · change _ ≤ (172413373:ℝ)
    norm_num
  · change (25969444970:ℝ)/100000000000+_+_ ≤ _
    norm_num
  · have h : (d:ℝ) ≤ 3072 := x.ceiling
    linarith only [x.hi,h]
  have h : (3009:ℝ) ≤ d := x.floor
  linarith only [x.lo,h]
set_option maxHeartbeats 2250000 in
theorem full (he : Even N) (hl : (3009:ℝ) ≤ 64*log N + 1)
    (hu : 64*log N ≤ 3072) :
    (N:ℝ)/(600 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  obtain ⟨d,x⟩ := Band.choose regular (by decide) hl hu
  exact effective x he
end Case48a
end Second.Frames.Window.Bounds
end
end

/- LoghatPost47 -/
section
namespace ChenLoghat
open Second.Frames.Window.Bounds Real
theorem weak47 (N : ℕ) (he : Even N) (hl : 46 ≤ log N) (hu : log N ≤ 47) :
    (N:ℝ)/(600 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  exact Case47a.full he (by linarith only [hl]) (by linarith only [hu])
theorem weak47top (N : ℕ) (he : Even N) (hl : 46 ≤ log N) (hu : log N ≤ 47) :
    (N:ℝ)/(600 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  exact weak47 N he hl hu
theorem positive47 (N : ℕ) (he : Even N) (hl : 46 ≤ log N) (hu : log N ≤ 47) :
    0 < ChenMiddle.count N := by
  have hh : (0:ℝ) < ChenMiddle.count N := lt_of_le_of_lt (by positivity) (weak47top N he hl hu)
  exact_mod_cast hh
end ChenLoghat
end

/- LoghatPost48 -/
section
namespace ChenLoghat
open Second.Frames.Window.Bounds Real
theorem weak48 (N : ℕ) (he : Even N) (hl : 47 ≤ log N) (hu : log N ≤ 48) :
    (N:ℝ)/(600 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  exact Case48a.full he (by linarith only [hl]) (by linarith only [hu])
theorem weak48top (N : ℕ) (he : Even N) (hl : 46 ≤ log N) (hu : log N ≤ 48) :
    (N:ℝ)/(600 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  rcases le_total (log N) 47 with h|h
  · exact weak47top N he hl h
  exact weak48 N he h hu
theorem positive48 (N : ℕ) (he : Even N) (hl : 46 ≤ log N) (hu : log N ≤ 48) :
    0 < ChenMiddle.count N := by
  have hh : (0:ℝ) < ChenMiddle.count N := lt_of_le_of_lt (by positivity) (weak48top N he hl hu)
  exact_mod_cast hh
end ChenLoghat
end

section
namespace Second.Frames.Window.Deep.Stage
open SpectralChen.Intervals.Rows.Ordered
open Bounds.Band (vQ)

set_option maxHeartbeats 2400000 in
theorem T5_weaken {c : Cell} {d : ℕ} {a b A B : ℝ}
    (h : c.T5 d a b) (ha : a ≤ A) (hb : b ≤ B) : c.T5 d A B := by
  intro t f hf χ hχ
  have hpos : 0 < f := Nat.pos_of_mem_divisors (Finset.mem_erase.mp hf).2
  have hone : (1:ℝ) ≤ (f:ℝ) := by exact_mod_cast (show 1 ≤ f by omega)
  have hl : 0 ≤ Real.log ((f:ℝ)*(4+|t|)) := Real.log_nonneg
    (one_le_mul_of_one_le_of_one_le hone (by linarith [abs_nonneg t]))
  exact (h t f hf χ hχ).trans (add_le_add (mul_le_mul_of_nonneg_right ha hl) hb)

def quoted (j : Stage) (u e : ℕ) : Prop :=
  j.e.reads j.b.r ∧ j.b.r.tick = j.b.x.k ∧ RatFee.sigma j.outer ≤ 1 ∧
    0 ≤ j.e.fare j.b.r j.outer ∧
    RatFee.principal j.outer ≤ vQ j.inner * ((j.b.coeff:ℚ)/100000) ∧
    j.b.gainQ * ((3*((u:ℚ)/64)/2) * (1/6) * 2.42) * j.e.fare j.b.r j.outer ≤
      vQ j.inner * e

set_option maxHeartbeats 2400000 in
theorem rescale {j : Stage} {u e : ℕ} (h : j.quoted u e)
    (hu : 0 < u) (hd : j.b.x.hi * e ≤ u * j.b.error) (hn : 0 ≤ vQ j.inner) : j.balanced := by
  obtain ⟨hr,hk,hs,hp,hv,hf⟩ := h
  refine ⟨hr,hk,hs,hp,hv,?_⟩
  have hc : (j.b.x.hi:ℚ)*e ≤ (u:ℚ)*j.b.error := by exact_mod_cast hd
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < u by exact_mod_cast hu)
  calc
    _ = (j.b.x.hi:ℚ) * (j.b.gainQ * ((3*((u:ℚ)/64)/2) * (1/6) * 2.42) *
        j.e.fare j.b.r j.outer) := by ring
    _ ≤ (j.b.x.hi:ℚ)*(vQ j.inner * e) := mul_le_mul_of_nonneg_left hf (by positivity)
    _ = vQ j.inner * ((j.b.x.hi:ℚ) * e) := by ring
    _ ≤ vQ j.inner * ((u:ℚ) * j.b.error) := mul_le_mul_of_nonneg_left hc hn
    _ = _ := by ring
end Second.Frames.Window.Deep.Stage
end

/- LoghatBoundsPanel49a -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho hS)
open ChenLoghat.Blend (flow1)
open Second.Early
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {I K J D : List ℕ} {z : ℝ}
open SignedReflection.Reciprocal.Micro.Joint.Beam
open ChenLoghat.WindowWide
open ChenLoghat.Wide
namespace Case49a
set_option maxHeartbeats 2250000 in
def panel : Band where
  x := sheet49a
  r := ⟨1026,9168186,1245294000,157509000,277040000,854430000,
    #[1018048715283, 1363368407649, 1477513961825, 1623971304597, 1676504232433, 1818203811579, 1964563798441, 2017095694495, 2078726661656, 2131327164540, 2278251014377, 2417395417492, 2470026345774, 2616928548176, 2731211083043, 3068854458921],
    #[1080757682610, 1962269577126, 2286641450403, 2735356058260, 2905898429370, 3475329141553, 4024903788234, 4231562905959, 4489039114332, 4708046444124, 5352306706681, 6081413369820, 6336368964210, 7080695385453, 7695619795562, 9725509205098]⟩
  inside := [89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13]
  outside := [397, 389, 383, 379, 373, 367, 359, 353, 349, 347, 337, 331, 317, 313, 311, 307, 293, 283, 281, 277, 271, 269, 263, 257, 251, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149, 139, 137, 131, 127, 113, 109, 107, 103, 101, 97]
  top := 96
  first := 97
  coeff := 84527
  error := 59325597
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem exact_panel : panel.Exact := by
  apply Band.exact_of
  · apply Deep.Clipped.correct
    decide +kernel
  · change (96:ℝ)-1 ≤ z73
    norm_num
    exact z73_range.1
  change exp (73/16) < (96:ℝ)
  exact z73_range.2
set_option maxHeartbeats 2250000 in
theorem regular : panel.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 3073)
  · exact (by decide : 700 ≤ 1046)
  · exact (by decide : 0 < 32)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,panel,sheet49a]
set_option maxHeartbeats 2250000 in
def family : Deep.Family where
  base := [13, 11, 7, 5, 3]
  levels := [3, 15, 21, 33, 39, 105, 165, 195, 231, 273, 429, 1155, 1365, 2145, 3003, 15015]
  three := by decide
  primes := by decide +kernel
set_option maxHeartbeats 2250000 in
def stage : Deep.Stage := ⟨panel,family,[89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17]⟩
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem fit : stage.fit := by decide +kernel
set_option maxHeartbeats 285000000 in
set_option maxRecDepth 65536 in
theorem balance : stage.balanced := by
  apply Deep.fast_checked
  decide +kernel
set_option maxHeartbeats 2250000 in
theorem complete : stage.Verified := by
  refine ⟨exact_panel,fit,balance,certified49a,⟨_,checked56⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1078/64 := by rw [hy]; norm_num [stage,Band.y,panel,sheet49a]
    have h₂ : c.h = 32/64 := by rw [hh]; norm_num [stage,Band.h,panel,sheet49a]
    have h₃ : c.hi ≤ 28.306750 := hv.trans (by
      norm_num [stage,Band.peak,Band.aux,Band.Z,Band.h,panel,sheet49a])
    have h₄ := c.wide_T5_49a g h₁ h₂ h₃ hc d
    norm_num [stage,panel,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short47_mass g N
    norm_num [stage,panel,sheet49a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short47_spacing g N
  norm_num [stage,panel,sheet49a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Case49a
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsClose49a -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho hS)
open ChenLoghat.Blend (flow1)
open Second.Early
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {I K J D : List ℕ} {z : ℝ}
open SignedReflection.Reciprocal.Micro.Joint.Beam
open ChenLoghat.Wide
open ChenLoghat.Blend (ramp)
namespace Case49a
set_option maxHeartbeats 2250000 in
def wallet : Band.Budget := ⟨fun _ => 0,276884151,24612115600⟩
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
theorem checked : wallet.check panel = true := by decide +kernel
variable (x : panel.Step N d)
include x in
set_option maxHeartbeats 2250000 in
lemma logs : 48 ≤ log N ∧ log N ≤ 49 :=
  x.logs (by change (48:ℝ)*64+1 ≤ 3073; norm_num)
    (by change (3136:ℝ) ≤ 49*64; norm_num)
set_option maxHeartbeats 2250000 in
theorem ordinary :
    ChenLoghat.Blend.debit N z73 (ramp x.pane) + B .first N z73 * inactiveMark N panel.outside.toFinset/2 ≤
      B .first N z73 * (75249084400/100000000000 + rho N * (5518151138475155321/20000000000)) := by
  have hl := logs x
  have hy : x.pane.Y = 1078/64 := by
    change panel.y = _
    norm_num [Band.y,panel,sheet49a]
  have ht : x.pane.h = 32/64 := by
    change panel.h = _
    norm_num [Band.h,panel,sheet49a]
  have h₃ := ChenLoghat.Rough.price24000_49 (z:=z73) (y:=exp (x.pane.Y-x.pane.h))
    hl.1 hl.2 (exp_le_exp.mpr (by norm_num)) (exp_le_exp.mpr (by rw [hy,ht]; norm_num)) z73_range.2
  have hz := below73 (N:=N) (by linarith only [hl.1])
  have hm := x.marks exact_panel
  have h₁ := Allowance.box49a.full ChenTent.lines Allowance.good73 (le_trans (by decide) x.size)
    (by linarith only [hl.1]) (by linarith only [z73_range.1]) hz x.pane hy ht
    (by linarith only [hy,hl.1]) panel.outside.toFinset
    (exp_le_exp.mpr (by norm_num)) hm.1 hm.2
  exact x.boxed exact_panel Allowance.good73 hz h₁ Allowance.squares49a h₃ (by norm_num) (by norm_num)
set_option maxHeartbeats 2250000 in
theorem reflected :
    ChenLoghat.Blend.charge N z73 (ramp x.pane) ≤ B .first N z73 *
      (wallet.reflected panel N d + inactiveMark N panel.outside.toFinset/2) := by
  exact complete.direct x ChenTent.lines checked
    (by change (3136:ℝ)/64 - _ - 2*((1046:ℝ)/64) ≤ 1026/64; norm_num)
include x in
set_option maxHeartbeats 2250000 in
theorem effective (he : Even N) :
    (N:ℝ)/(600 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hl := logs x
  have hg := gross73 he (by linarith only [hl.1])
  refine x.combined_at (a:=600) (by norm_num) (κ:=684520/1000000) (δ:=890/1000000) exact_panel checked
    hg (ordinary x) (reflected x) (density73 N) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
  · change _ ≤ (276884151:ℝ)
    norm_num
  · change (24612115600:ℝ)/100000000000+_+_ ≤ _
    norm_num
  · have h : (d:ℝ) ≤ 3136 := x.ceiling
    linarith only [x.hi,h]
  have h : (3073:ℝ) ≤ d := x.floor
  linarith only [x.lo,h]
set_option maxHeartbeats 2250000 in
theorem full (he : Even N) (hl : (3073:ℝ) ≤ 64*log N + 1)
    (hu : 64*log N ≤ 3136) :
    (N:ℝ)/(600 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  obtain ⟨d,x⟩ := Band.choose regular (by decide) hl hu
  exact effective x he
end Case49a
end Second.Frames.Window.Bounds
end
end

/- LoghatPost49 -/
section
namespace ChenLoghat
open Second.Frames.Window.Bounds Real
theorem weak49 (N : ℕ) (he : Even N) (hl : 48 ≤ log N) (hu : log N ≤ 49) :
    (N:ℝ)/(600 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  exact Case49a.full he (by linarith only [hl]) (by linarith only [hu])
theorem weak49top (N : ℕ) (he : Even N) (hl : 46 ≤ log N) (hu : log N ≤ 49) :
    (N:ℝ)/(600 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  rcases le_total (log N) 48 with h|h
  · exact weak48top N he hl h
  exact weak49 N he h hu
theorem positive49 (N : ℕ) (he : Even N) (hl : 46 ≤ log N) (hu : log N ≤ 49) :
    0 < ChenMiddle.count N := by
  have hh : (0:ℝ) < ChenMiddle.count N := lt_of_le_of_lt (by positivity) (weak49top N he hl hu)
  exact_mod_cast hh
end ChenLoghat
end

/- LoghatBoundsPanel50a -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho hS)
open ChenLoghat.Blend (flow1)
open Second.Early
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {I K J D : List ℕ} {z : ℝ}
open SignedReflection.Reciprocal.Micro.Joint.Beam
open ChenLoghat.WindowWide
open ChenLoghat.Wide
namespace Case50a
set_option maxHeartbeats 2250000 in
def panel : Band where
  x := sheet50a
  r := Case49a.panel.r
  inside := [89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13]
  outside := [397, 389, 383, 379, 373, 367, 359, 353, 349, 347, 337, 331, 317, 313, 311, 307, 293, 283, 281, 277, 271, 269, 263, 257, 251, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149, 139, 137, 131, 127, 113, 109, 107, 103, 101, 97]
  top := 96
  first := 97
  coeff := 84527
  error := 60536324
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem exact_panel : panel.Exact := by
  apply Band.exact_of
  · apply Deep.Clipped.correct
    decide +kernel
  · change (96:ℝ)-1 ≤ z73
    norm_num
    exact z73_range.1
  change exp (73/16) < (96:ℝ)
  exact z73_range.2
set_option maxHeartbeats 2250000 in
theorem regular : panel.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 3137)
  · exact (by decide : 700 ≤ 1078)
  · exact (by decide : 0 < 32)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,panel,sheet50a]
set_option maxHeartbeats 2250000 in
def family : Deep.Family where
  base := [13, 11, 7, 5, 3]
  levels := [3, 15, 21, 33, 39, 105, 165, 195, 231, 273, 429, 1155, 1365, 2145, 3003, 15015]
  three := by decide
  primes := by decide +kernel
set_option maxHeartbeats 2250000 in
def stage : Deep.Stage := ⟨panel,family,[89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17]⟩
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem fit : stage.fit := Case49a.fit
set_option maxHeartbeats 285000000 in
set_option maxRecDepth 65536 in
theorem balance : stage.balanced := by
  exact Deep.Stage.rescale (u:=3136) (e:=59325597)
    Case49a.balance (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 2250000 in
theorem complete : stage.Verified := by
  refine ⟨exact_panel,fit,balance,certified50a,⟨_,checked56⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1110/64 := by rw [hy]; norm_num [stage,Band.y,panel,sheet50a]
    have h₂ : c.h = 32/64 := by rw [hh]; norm_num [stage,Band.h,panel,sheet50a]
    have h₃ : c.hi ≤ 28.806750 := hv.trans (by
      norm_num [stage,Band.peak,Band.aux,Band.Z,Band.h,panel,sheet50a])
    have h₄ := c.wide_T5_50a g h₁ h₂ h₃ hc d
    norm_num [stage,panel,ShortBesselRow.H,ShortBesselRow.C,Case49a.panel] at h₄ ⊢
    exact Deep.Stage.T5_weaken h₄ (by norm_num) (by norm_num)
  · intro g N
    have hN := short47_mass g N
    norm_num [stage,panel,sheet50a,Band.Z,Band.stop,ShortBesselRow.S,Case49a.panel] at hN ⊢
    exact hN
  intro g N
  have hN := short47_spacing g N
  norm_num [stage,panel,sheet50a,Band.Z,Band.stop,ShortBesselRow.T,Case49a.panel] at hN ⊢
  exact hN
end Case50a
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsClose50a -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho hS)
open ChenLoghat.Blend (flow1)
open Second.Early
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {I K J D : List ℕ} {z : ℝ}
open SignedReflection.Reciprocal.Micro.Joint.Beam
open ChenLoghat.Wide
open ChenLoghat.Blend (ramp)
namespace Case50a
set_option maxHeartbeats 2250000 in
def wallet : Band.Budget := ⟨fun _ => 0,443854278,23428632535⟩
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
theorem checked : wallet.check panel = true := by decide +kernel
variable (x : panel.Step N d)
include x in
set_option maxHeartbeats 2250000 in
lemma logs : 49 ≤ log N ∧ log N ≤ 50 :=
  x.logs (by change (49:ℝ)*64+1 ≤ 3137; norm_num)
    (by change (3200:ℝ) ≤ 50*64; norm_num)
set_option maxHeartbeats 2250000 in
theorem ordinary :
    ChenLoghat.Blend.debit N z73 (ramp x.pane) + B .first N z73 * inactiveMark N panel.outside.toFinset/2 ≤
      B .first N z73 * (76434367465/100000000000 + rho N * (8857553660411467727/20000000000)) := by
  have hl := logs x
  have hy : x.pane.Y = 1110/64 := by
    change panel.y = _
    norm_num [Band.y,panel,sheet50a]
  have ht : x.pane.h = 32/64 := by
    change panel.h = _
    norm_num [Band.h,panel,sheet50a]
  have h₃ := ChenLoghat.Rough.price24000_50 (z:=z73) (y:=exp (x.pane.Y-x.pane.h))
    hl.1 hl.2 (exp_le_exp.mpr (by norm_num)) (exp_le_exp.mpr (by rw [hy,ht]; norm_num)) z73_range.2
  have hz := below73 (N:=N) (by linarith only [hl.1])
  have hm := x.marks exact_panel
  have h₁ := Allowance.box50a.full ChenTent.lines Allowance.good73 (le_trans (by decide) x.size)
    (by linarith only [hl.1]) (by linarith only [z73_range.1]) hz x.pane hy ht
    (by linarith only [hy,hl.1]) panel.outside.toFinset
    (exp_le_exp.mpr (by norm_num)) hm.1 hm.2
  exact x.boxed exact_panel Allowance.good73 hz h₁ Allowance.squares50a h₃ (by norm_num) (by norm_num)
set_option maxHeartbeats 2250000 in
theorem reflected :
    ChenLoghat.Blend.charge N z73 (ramp x.pane) ≤ B .first N z73 *
      (wallet.reflected panel N d + inactiveMark N panel.outside.toFinset/2) := by
  exact complete.direct x ChenTent.lines checked
    (by change (3200:ℝ)/64 - _ - 2*((1078:ℝ)/64) ≤ 1026/64; norm_num)
include x in
set_option maxHeartbeats 2250000 in
theorem effective (he : Even N) :
    (N:ℝ)/(600 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hl := logs x
  have hg := gross73 he (by linarith only [hl.1])
  refine x.combined_at (a:=600) (by norm_num) (κ:=684758/1000000) (δ:=872/1000000) exact_panel checked
    hg (ordinary x) (reflected x) (density73 N) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
  · change _ ≤ (443854278:ℝ)
    norm_num
  · change (23428632535:ℝ)/100000000000+_+_ ≤ _
    norm_num
  · have h : (d:ℝ) ≤ 3200 := x.ceiling
    linarith only [x.hi,h]
  have h : (3137:ℝ) ≤ d := x.floor
  linarith only [x.lo,h]
set_option maxHeartbeats 2250000 in
theorem full (he : Even N) (hl : (3137:ℝ) ≤ 64*log N + 1)
    (hu : 64*log N ≤ 3200) :
    (N:ℝ)/(600 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  obtain ⟨d,x⟩ := Band.choose regular (by decide) hl hu
  exact effective x he
end Case50a
end Second.Frames.Window.Bounds
end
end

/- LoghatPost50 -/
section
namespace ChenLoghat
open Second.Frames.Window.Bounds Real
theorem weak50 (N : ℕ) (he : Even N) (hl : 49 ≤ log N) (hu : log N ≤ 50) :
    (N:ℝ)/(600 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  exact Case50a.full he (by linarith only [hl]) (by linarith only [hu])
theorem weak50top (N : ℕ) (he : Even N) (hl : 46 ≤ log N) (hu : log N ≤ 50) :
    (N:ℝ)/(600 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  rcases le_total (log N) 49 with h|h
  · exact weak49top N he hl h
  exact weak50 N he h hu
theorem positive50 (N : ℕ) (he : Even N) (hl : 46 ≤ log N) (hu : log N ≤ 50) :
    0 < ChenMiddle.count N := by
  have hh : (0:ℝ) < ChenMiddle.count N := lt_of_le_of_lt (by positivity) (weak50top N he hl hu)
  exact_mod_cast hh
end ChenLoghat
end

/- LoghatBoundsPanel51b -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho hS)
open ChenLoghat.Blend (flow1)
open Second.Early
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {I K J D : List ℕ} {z : ℝ}
open SignedReflection.Reciprocal.Micro.Joint.Beam
open ChenLoghat.WindowWide
open ChenLoghat.Wide
namespace Case51b
set_option maxHeartbeats 2250000 in
def panel : Band where
  x := sheet51b
  r := ⟨1026,9168186,1245294000,157509000,267350000,831410000,
    #[989229236443, 1322435369058, 1432600272864, 1573953159052, 1624655132955, 1761368923736, 1902625419583, 1953325502268, 2012802330428, 2063567929311, 2205362955641, 2339624933320, 2390419152081, 2532192112279, 2642481698645, 2968315320837],
    #[1019886089062, 1845318789245, 2148930678386, 2568773625580, 2728299803187, 3260369021483, 3774134400728, 3967294224962, 4207893720351, 4412553305383, 5014498701272, 5695256231128, 5933393387844, 6628526013648, 7202708079028, 9097511084164]⟩
  inside := [89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13]
  outside := [677, 673, 661, 659, 653, 647, 643, 641, 631, 619, 617, 613, 607, 601, 599, 593, 587, 577, 571, 569, 563, 557, 547, 541, 523, 521, 509, 503, 499, 491, 487, 479, 467, 463, 461, 457, 449, 443, 439, 433, 431, 421, 419, 409, 401, 397, 389, 383, 379, 373, 367, 359, 353, 349, 347, 337, 331, 317, 313, 311, 307, 293, 283, 281, 277, 271, 269, 263, 257, 251, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149, 139, 137, 131, 127, 113, 109, 107, 103, 101, 97]
  top := 96
  first := 97
  coeff := 81424
  error := 144151935
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem exact_panel : panel.Exact := by
  apply Band.exact_of
  · apply Deep.Clipped.correct
    decide +kernel
  · change (96:ℝ)-1 ≤ z73
    norm_num
    exact z73_range.1
  change exp (73/16) < (96:ℝ)
  exact z73_range.2
set_option maxHeartbeats 2250000 in
theorem regular : panel.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 3233)
  · exact (by decide : 700 ≤ 1110)
  · exact (by decide : 0 < 32)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,panel,sheet51b]
set_option maxHeartbeats 2250000 in
def family : Deep.Family where
  base := [13, 11, 7, 5, 3]
  levels := [3, 15, 21, 33, 39, 105, 165, 195, 231, 273, 429, 1155, 1365, 2145, 3003, 15015]
  three := by decide
  primes := by decide +kernel
set_option maxHeartbeats 2250000 in
def stage : Deep.Stage := ⟨panel,family,[89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17]⟩
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem fit : stage.fit := by decide +kernel
set_option maxHeartbeats 285000000 in
set_option maxRecDepth 65536 in
theorem balance : stage.balanced := by
  apply Deep.fast_checked
  decide +kernel
set_option maxHeartbeats 2250000 in
theorem complete : stage.Verified := by
  refine ⟨exact_panel,fit,balance,certified51b,⟨_,checked56⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1142/64 := by rw [hy]; norm_num [stage,Band.y,panel,sheet51b]
    have h₂ : c.h = 32/64 := by rw [hh]; norm_num [stage,Band.h,panel,sheet51b]
    have h₃ : c.hi ≤ 29.306750 := hv.trans (by
      norm_num [stage,Band.peak,Band.aux,Band.Z,Band.h,panel,sheet51b])
    have h₄ := c.wide_T5_51b g h₁ h₂ h₃ hc d
    norm_num [stage,panel,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact Deep.Stage.T5_weaken h₄ (by norm_num) (by norm_num)
  · intro g N
    have hN := short47_mass g N
    norm_num [stage,panel,sheet51b,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short47_spacing g N
  norm_num [stage,panel,sheet51b,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Case51b
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsClose51b -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho hS)
open ChenLoghat.Blend (flow1)
open Second.Early
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {I K J D : List ℕ} {z : ℝ}
open SignedReflection.Reciprocal.Micro.Joint.Beam
open ChenLoghat.Wide
open ChenLoghat.Blend (ramp)
namespace Case51b
set_option maxHeartbeats 2250000 in
def wallet : Band.Budget := ⟨fun _ => 0,778990594,22678337880⟩
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
theorem checked : wallet.check panel = true := by decide +kernel
variable (x : panel.Step N d)
include x in
set_option maxHeartbeats 2250000 in
lemma logs : 50 ≤ log N ∧ log N ≤ 51 :=
  x.logs (by change (50:ℝ)*64+1 ≤ 3233; norm_num)
    (by change (3264:ℝ) ≤ 51*64; norm_num)
set_option maxHeartbeats 2250000 in
theorem ordinary :
    ChenLoghat.Blend.debit N z73 (ramp x.pane) + B .first N z73 * inactiveMark N panel.outside.toFinset/2 ≤
      B .first N z73 * (77187162120/100000000000 + rho N * (15560279998611052017/20000000000)) := by
  have hl := logs x
  have hy : x.pane.Y = 1142/64 := by
    change panel.y = _
    norm_num [Band.y,panel,sheet51b]
  have ht : x.pane.h = 32/64 := by
    change panel.h = _
    norm_num [Band.h,panel,sheet51b]
  have h₃ := ChenLoghat.Rough.price24000_51 (z:=z73) (y:=exp (x.pane.Y-x.pane.h))
    hl.1 hl.2 (exp_le_exp.mpr (by norm_num)) (exp_le_exp.mpr (by rw [hy,ht]; norm_num)) z73_range.2
  have hz := below73 (N:=N) (by linarith only [hl.1])
  have hm := x.marks exact_panel
  have h₁ := Allowance.box51b.full ChenTent.lines Allowance.good73 (le_trans (by decide) x.size)
    (by linarith only [hl.1]) (by linarith only [z73_range.1]) hz x.pane hy ht
    (by linarith only [hy,hl.1]) panel.outside.toFinset
    (exp_le_exp.mpr (by norm_num)) hm.1 hm.2
  exact x.boxed exact_panel Allowance.good73 hz h₁ Allowance.squares51b h₃ (by norm_num) (by norm_num)
set_option maxHeartbeats 2250000 in
theorem reflected :
    ChenLoghat.Blend.charge N z73 (ramp x.pane) ≤ B .first N z73 *
      (wallet.reflected panel N d + inactiveMark N panel.outside.toFinset/2) := by
  exact complete.direct x ChenTent.lines checked
    (by change (3264:ℝ)/64 - _ - 2*((1110:ℝ)/64) ≤ 1026/64; norm_num)
include x in
set_option maxHeartbeats 2250000 in
theorem effective (he : Even N) :
    (N:ℝ)/(600 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hl := logs x
  have hg := gross73 he (by linarith only [hl.1])
  refine x.combined_at (a:=600) (by norm_num) (κ:=684986/1000000) (δ:=847/1000000) exact_panel checked
    hg (ordinary x) (reflected x) (density73 N) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
  · change _ ≤ (778990594:ℝ)
    norm_num
  · change (22678337880:ℝ)/100000000000+_+_ ≤ _
    norm_num
  · have h : (d:ℝ) ≤ 3264 := x.ceiling
    linarith only [x.hi,h]
  have h : (3233:ℝ) ≤ d := x.floor
  linarith only [x.lo,h]
set_option maxHeartbeats 2250000 in
theorem full (he : Even N) (hl : (3233:ℝ) ≤ 64*log N + 1)
    (hu : 64*log N ≤ 3264) :
    (N:ℝ)/(600 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  obtain ⟨d,x⟩ := Band.choose regular (by decide) hl hu
  exact effective x he
end Case51b
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsPanel51a -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho hS)
open ChenLoghat.Blend (flow1)
open Second.Early
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {I K J D : List ℕ} {z : ℝ}
open SignedReflection.Reciprocal.Micro.Joint.Beam
open ChenLoghat.WindowWide
open ChenLoghat.Wide
namespace Case51a
set_option maxHeartbeats 2250000 in
def panel : Band where
  x := sheet51a
  r := Case51b.panel.r
  inside := [89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13]
  outside := [677, 673, 661, 659, 653, 647, 643, 641, 631, 619, 617, 613, 607, 601, 599, 593, 587, 577, 571, 569, 563, 557, 547, 541, 523, 521, 509, 503, 499, 491, 487, 479, 467, 463, 461, 457, 449, 443, 439, 433, 431, 421, 419, 409, 401, 397, 389, 383, 379, 373, 367, 359, 353, 349, 347, 337, 331, 317, 313, 311, 307, 293, 283, 281, 277, 271, 269, 263, 257, 251, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149, 139, 137, 131, 127, 113, 109, 107, 103, 101, 97]
  top := 96
  first := 97
  coeff := 81424
  error := 142738681
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem exact_panel : panel.Exact := by
  apply Band.exact_of
  · apply Deep.Clipped.correct
    decide +kernel
  · change (96:ℝ)-1 ≤ z73
    norm_num
    exact z73_range.1
  change exp (73/16) < (96:ℝ)
  exact z73_range.2
set_option maxHeartbeats 2250000 in
theorem regular : panel.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 3201)
  · exact (by decide : 700 ≤ 1094)
  · exact (by decide : 0 < 32)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,panel,sheet51a]
set_option maxHeartbeats 2250000 in
def family : Deep.Family where
  base := [13, 11, 7, 5, 3]
  levels := [3, 15, 21, 33, 39, 105, 165, 195, 231, 273, 429, 1155, 1365, 2145, 3003, 15015]
  three := by decide
  primes := by decide +kernel
set_option maxHeartbeats 2250000 in
def stage : Deep.Stage := ⟨panel,family,[89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17]⟩
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem fit : stage.fit := Case51b.fit
set_option maxHeartbeats 285000000 in
set_option maxRecDepth 65536 in
theorem balance : stage.balanced := by
  exact Deep.Stage.rescale (u:=3264) (e:=144151935)
    Case51b.balance (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 2250000 in
theorem complete : stage.Verified := by
  refine ⟨exact_panel,fit,balance,certified51a,⟨_,checked56⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1126/64 := by rw [hy]; norm_num [stage,Band.y,panel,sheet51a]
    have h₂ : c.h = 32/64 := by rw [hh]; norm_num [stage,Band.h,panel,sheet51a]
    have h₃ : c.hi ≤ 29.056750 := hv.trans (by
      norm_num [stage,Band.peak,Band.aux,Band.Z,Band.h,panel,sheet51a])
    have h₄ := c.wide_T5_51a g h₁ h₂ h₃ hc d
    norm_num [stage,panel,ShortBesselRow.H,ShortBesselRow.C,Case51b.panel] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short47_mass g N
    norm_num [stage,panel,sheet51a,Band.Z,Band.stop,ShortBesselRow.S,Case51b.panel] at hN ⊢
    exact hN
  intro g N
  have hN := short47_spacing g N
  norm_num [stage,panel,sheet51a,Band.Z,Band.stop,ShortBesselRow.T,Case51b.panel] at hN ⊢
  exact hN
end Case51a
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsClose51a -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho hS)
open ChenLoghat.Blend (flow1)
open Second.Early
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {I K J D : List ℕ} {z : ℝ}
open SignedReflection.Reciprocal.Micro.Joint.Beam
open ChenLoghat.Wide
open ChenLoghat.Blend (ramp)
namespace Case51a
set_option maxHeartbeats 2250000 in
def wallet : Band.Budget := ⟨fun _ => 0,615275208,23263400870⟩
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
theorem checked : wallet.check panel = true := by decide +kernel
variable (x : panel.Step N d)
include x in
set_option maxHeartbeats 2250000 in
lemma logs : 50 ≤ log N ∧ log N ≤ 51 :=
  x.logs (by change (50:ℝ)*64+1 ≤ 3201; norm_num)
    (by change (3232:ℝ) ≤ 51*64; norm_num)
set_option maxHeartbeats 2250000 in
theorem ordinary :
    ChenLoghat.Blend.debit N z73 (ramp x.pane) + B .first N z73 * inactiveMark N panel.outside.toFinset/2 ≤
      B .first N z73 * (76601299130/100000000000 + rho N * (12285972274460651229/20000000000)) := by
  have hl := logs x
  have hy : x.pane.Y = 1126/64 := by
    change panel.y = _
    norm_num [Band.y,panel,sheet51a]
  have ht : x.pane.h = 32/64 := by
    change panel.h = _
    norm_num [Band.h,panel,sheet51a]
  have h₃ := ChenLoghat.Rough.price24000_51 (z:=z73) (y:=exp (x.pane.Y-x.pane.h))
    hl.1 hl.2 (exp_le_exp.mpr (by norm_num)) (exp_le_exp.mpr (by rw [hy,ht]; norm_num)) z73_range.2
  have hz := below73 (N:=N) (by linarith only [hl.1])
  have hm := x.marks exact_panel
  have h₁ := Allowance.box51a.full ChenTent.lines Allowance.good73 (le_trans (by decide) x.size)
    (by linarith only [hl.1]) (by linarith only [z73_range.1]) hz x.pane hy ht
    (by linarith only [hy,hl.1]) panel.outside.toFinset
    (exp_le_exp.mpr (by norm_num)) hm.1 hm.2
  exact x.boxed exact_panel Allowance.good73 hz h₁ Allowance.squares51a h₃ (by norm_num) (by norm_num)
set_option maxHeartbeats 2250000 in
theorem reflected :
    ChenLoghat.Blend.charge N z73 (ramp x.pane) ≤ B .first N z73 *
      (wallet.reflected panel N d + inactiveMark N panel.outside.toFinset/2) := by
  exact complete.direct x ChenTent.lines checked
    (by change (3232:ℝ)/64 - _ - 2*((1094:ℝ)/64) ≤ 1026/64; norm_num)
include x in
set_option maxHeartbeats 2250000 in
theorem effective (he : Even N) :
    (N:ℝ)/(600 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hl := logs x
  have hg := gross73 he (by linarith only [hl.1])
  refine x.combined_at (a:=600) (by norm_num) (κ:=684873/1000000) (δ:=855/1000000) exact_panel checked
    hg (ordinary x) (reflected x) (density73 N) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
  · change _ ≤ (615275208:ℝ)
    norm_num
  · change (23263400870:ℝ)/100000000000+_+_ ≤ _
    norm_num
  · have h : (d:ℝ) ≤ 3232 := x.ceiling
    linarith only [x.hi,h]
  have h : (3201:ℝ) ≤ d := x.floor
  linarith only [x.lo,h]
set_option maxHeartbeats 2250000 in
theorem full (he : Even N) (hl : (3201:ℝ) ≤ 64*log N + 1)
    (hu : 64*log N ≤ 3232) :
    (N:ℝ)/(600 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  obtain ⟨d,x⟩ := Band.choose regular (by decide) hl hu
  exact effective x he
end Case51a
end Second.Frames.Window.Bounds
end
end

/- LoghatPost51 -/
section
namespace ChenLoghat
open Second.Frames.Window.Bounds Real
theorem weak51 (N : ℕ) (he : Even N) (hl : 50 ≤ log N) (hu : log N ≤ 51) :
    (N:ℝ)/(600 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  rcases le_total (64*log N) 3232 with h0|h0
  · exact Case51a.full he (by linarith only [hl]) h0
  exact Case51b.full he (by linarith only [h0]) (by linarith only [hu])
theorem weak51top (N : ℕ) (he : Even N) (hl : 46 ≤ log N) (hu : log N ≤ 51) :
    (N:ℝ)/(600 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  rcases le_total (log N) 50 with h|h
  · exact weak50top N he hl h
  exact weak51 N he h hu
theorem positive51 (N : ℕ) (he : Even N) (hl : 46 ≤ log N) (hu : log N ≤ 51) :
    0 < ChenMiddle.count N := by
  have hh : (0:ℝ) < ChenMiddle.count N := lt_of_le_of_lt (by positivity) (weak51top N he hl hu)
  exact_mod_cast hh
end ChenLoghat
end

/- LoghatBoundsPanel52b -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho hS)
open ChenLoghat.Blend (flow1)
open Second.Early
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {I K J D : List ℕ} {z : ℝ}
open SignedReflection.Reciprocal.Micro.Joint.Beam
open ChenLoghat.WindowWide
open ChenLoghat.Wide
namespace Case52b
set_option maxHeartbeats 2250000 in
def panel : Band where
  x := sheet52b
  r := ⟨1026,9168186,1245294000,157509000,259690000,812200000,
    #[965446611499, 1289082174620, 1396098497184, 1533413465146, 1582667059893, 1715444019985, 1852663760082, 1901914928136, 1959688657259, 2009003005628, 2146742121768, 2277146850927, 2326488508070, 2464205413033, 2571337895291, 2887835824480],
    #[971080951349, 1752831783040, 2040295977489, 2437709754215, 2588685698805, 3091860854781, 3577888552425, 3760597925130, 3988142624001, 4181702381448, 4750930876138, 5394387663802, 5619534129266, 6276685550786, 6819429309567, 8610099028196]⟩
  inside := [89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13]
  outside := [677, 673, 661, 659, 653, 647, 643, 641, 631, 619, 617, 613, 607, 601, 599, 593, 587, 577, 571, 569, 563, 557, 547, 541, 523, 521, 509, 503, 499, 491, 487, 479, 467, 463, 461, 457, 449, 443, 439, 433, 431, 421, 419, 409, 401, 397, 389, 383, 379, 373, 367, 359, 353, 349, 347, 337, 331, 317, 313, 311, 307, 293, 283, 281, 277, 271, 269, 263, 257, 251, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149, 139, 137, 131, 127, 113, 109, 107, 103, 101, 97]
  top := 96
  first := 97
  coeff := 81424
  error := 138909212
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem exact_panel : panel.Exact := by
  apply Band.exact_of
  · apply Deep.Clipped.correct
    decide +kernel
  · change (96:ℝ)-1 ≤ z73
    norm_num
    exact z73_range.1
  change exp (73/16) < (96:ℝ)
  exact z73_range.2
set_option maxHeartbeats 2250000 in
theorem regular : panel.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 3297)
  · exact (by decide : 700 ≤ 1142)
  · exact (by decide : 0 < 30)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,panel,sheet52b]
set_option maxHeartbeats 2250000 in
def family : Deep.Family where
  base := [13, 11, 7, 5, 3]
  levels := [3, 15, 21, 33, 39, 105, 165, 195, 231, 273, 429, 1155, 1365, 2145, 3003, 15015]
  three := by decide
  primes := by decide +kernel
set_option maxHeartbeats 2250000 in
def stage : Deep.Stage := ⟨panel,family,[89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17]⟩
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem fit : stage.fit := by decide +kernel
set_option maxHeartbeats 285000000 in
set_option maxRecDepth 65536 in
theorem balance : stage.balanced := by
  apply Deep.fast_checked
  decide +kernel
set_option maxHeartbeats 2250000 in
theorem complete : stage.Verified := by
  refine ⟨exact_panel,fit,balance,certified52b,⟨_,checked56⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1172/64 := by rw [hy]; norm_num [stage,Band.y,panel,sheet52b]
    have h₂ : c.h = 30/64 := by rw [hh]; norm_num [stage,Band.h,panel,sheet52b]
    have h₃ : c.hi ≤ 29.775500 := hv.trans (by
      norm_num [stage,Band.peak,Band.aux,Band.Z,Band.h,panel,sheet52b])
    have h₄ := c.wide_T5_52b g h₁ h₂ h₃ hc d
    norm_num [stage,panel,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short47_mass g N
    norm_num [stage,panel,sheet52b,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short47_spacing g N
  norm_num [stage,panel,sheet52b,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Case52b
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsClose52b -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho hS)
open ChenLoghat.Blend (flow1)
open Second.Early
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {I K J D : List ℕ} {z : ℝ}
open SignedReflection.Reciprocal.Micro.Joint.Beam
open ChenLoghat.Wide
open ChenLoghat.Blend (ramp)
namespace Case52b
set_option maxHeartbeats 2250000 in
def wallet : Band.Budget := ⟨fun _ => 0,1244754004,21614034665⟩
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
theorem checked : wallet.check panel = true := by decide +kernel
variable (x : panel.Step N d)
include x in
set_option maxHeartbeats 2250000 in
lemma logs : 51 ≤ log N ∧ log N ≤ 52 :=
  x.logs (by change (51:ℝ)*64+1 ≤ 3297; norm_num)
    (by change (3328:ℝ) ≤ 52*64; norm_num)
set_option maxHeartbeats 2250000 in
theorem ordinary :
    ChenLoghat.Blend.debit N z73 (ramp x.pane) + B .first N z73 * inactiveMark N panel.outside.toFinset/2 ≤
      B .first N z73 * (78253065335/100000000000 + rho N * (24875548183239523379/20000000000)) := by
  have hl := logs x
  have hy : x.pane.Y = 1172/64 := by
    change panel.y = _
    norm_num [Band.y,panel,sheet52b]
  have ht : x.pane.h = 30/64 := by
    change panel.h = _
    norm_num [Band.h,panel,sheet52b]
  have h₃ := ChenLoghat.Rough.price24000_52 (z:=z73) (y:=exp (x.pane.Y-x.pane.h))
    hl.1 hl.2 (exp_le_exp.mpr (by norm_num)) (exp_le_exp.mpr (by rw [hy,ht]; norm_num)) z73_range.2
  have hz := below73 (N:=N) (by linarith only [hl.1])
  have hm := x.marks exact_panel
  have h₁ := Allowance.box52b.full ChenTent.lines Allowance.good73 (le_trans (by decide) x.size)
    (by linarith only [hl.1]) (by linarith only [z73_range.1]) hz x.pane hy ht
    (by linarith only [hy,hl.1]) panel.outside.toFinset
    (exp_le_exp.mpr (by norm_num)) hm.1 hm.2
  exact x.boxed exact_panel Allowance.good73 hz h₁ Allowance.squares52b h₃ (by norm_num) (by norm_num)
set_option maxHeartbeats 2250000 in
theorem reflected :
    ChenLoghat.Blend.charge N z73 (ramp x.pane) ≤ B .first N z73 *
      (wallet.reflected panel N d + inactiveMark N panel.outside.toFinset/2) := by
  exact complete.direct x ChenTent.lines checked
    (by change (3328:ℝ)/64 - _ - 2*((1142:ℝ)/64) ≤ 1026/64; norm_num)
include x in
set_option maxHeartbeats 2250000 in
theorem effective (he : Even N) :
    (N:ℝ)/(600 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hl := logs x
  have hg := gross73 he (by linarith only [hl.1])
  refine x.combined_at (a:=600) (by norm_num) (κ:=685206/1000000) (δ:=831/1000000) exact_panel checked
    hg (ordinary x) (reflected x) (density73 N) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
  · change _ ≤ (1244754004:ℝ)
    norm_num
  · change (21614034665:ℝ)/100000000000+_+_ ≤ _
    norm_num
  · have h : (d:ℝ) ≤ 3328 := x.ceiling
    linarith only [x.hi,h]
  have h : (3297:ℝ) ≤ d := x.floor
  linarith only [x.lo,h]
set_option maxHeartbeats 2250000 in
theorem full (he : Even N) (hl : (3297:ℝ) ≤ 64*log N + 1)
    (hu : 64*log N ≤ 3328) :
    (N:ℝ)/(600 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  obtain ⟨d,x⟩ := Band.choose regular (by decide) hl hu
  exact effective x he
end Case52b
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsPanel52a -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho hS)
open ChenLoghat.Blend (flow1)
open Second.Early
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {I K J D : List ℕ} {z : ℝ}
open SignedReflection.Reciprocal.Micro.Joint.Beam
open ChenLoghat.WindowWide
open ChenLoghat.Wide
namespace Case52a
set_option maxHeartbeats 2250000 in
def panel : Band where
  x := sheet52a
  r := Case51b.panel.r
  inside := [89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13]
  outside := [677, 673, 661, 659, 653, 647, 643, 641, 631, 619, 617, 613, 607, 601, 599, 593, 587, 577, 571, 569, 563, 557, 547, 541, 523, 521, 509, 503, 499, 491, 487, 479, 467, 463, 461, 457, 449, 443, 439, 433, 431, 421, 419, 409, 401, 397, 389, 383, 379, 373, 367, 359, 353, 349, 347, 337, 331, 317, 313, 311, 307, 293, 283, 281, 277, 271, 269, 263, 257, 251, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149, 139, 137, 131, 127, 113, 109, 107, 103, 101, 97]
  top := 96
  first := 97
  coeff := 81424
  error := 145565190
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem exact_panel : panel.Exact := by
  apply Band.exact_of
  · apply Deep.Clipped.correct
    decide +kernel
  · change (96:ℝ)-1 ≤ z73
    norm_num
    exact z73_range.1
  change exp (73/16) < (96:ℝ)
  exact z73_range.2
set_option maxHeartbeats 2250000 in
theorem regular : panel.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 3265)
  · exact (by decide : 700 ≤ 1126)
  · exact (by decide : 0 < 32)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,panel,sheet52a]
set_option maxHeartbeats 2250000 in
def family : Deep.Family where
  base := [13, 11, 7, 5, 3]
  levels := [3, 15, 21, 33, 39, 105, 165, 195, 231, 273, 429, 1155, 1365, 2145, 3003, 15015]
  three := by decide
  primes := by decide +kernel
set_option maxHeartbeats 2250000 in
def stage : Deep.Stage := ⟨panel,family,[89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17]⟩
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem fit : stage.fit := Case51b.fit
set_option maxHeartbeats 285000000 in
set_option maxRecDepth 65536 in
theorem balance : stage.balanced := by
  exact Deep.Stage.rescale (u:=3264) (e:=144151935)
    Case51b.balance (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 2250000 in
theorem complete : stage.Verified := by
  refine ⟨exact_panel,fit,balance,certified52a,⟨_,checked56⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1158/64 := by rw [hy]; norm_num [stage,Band.y,panel,sheet52a]
    have h₂ : c.h = 32/64 := by rw [hh]; norm_num [stage,Band.h,panel,sheet52a]
    have h₃ : c.hi ≤ 29.556750 := hv.trans (by
      norm_num [stage,Band.peak,Band.aux,Band.Z,Band.h,panel,sheet52a])
    have h₄ := c.wide_T5_52a g h₁ h₂ h₃ hc d
    norm_num [stage,panel,ShortBesselRow.H,ShortBesselRow.C,Case51b.panel] at h₄ ⊢
    exact Deep.Stage.T5_weaken h₄ (by norm_num) (by norm_num)
  · intro g N
    have hN := short47_mass g N
    norm_num [stage,panel,sheet52a,Band.Z,Band.stop,ShortBesselRow.S,Case51b.panel] at hN ⊢
    exact hN
  intro g N
  have hN := short47_spacing g N
  norm_num [stage,panel,sheet52a,Band.Z,Band.stop,ShortBesselRow.T,Case51b.panel] at hN ⊢
  exact hN
end Case52a
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsClose52a -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho hS)
open ChenLoghat.Blend (flow1)
open Second.Early
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {I K J D : List ℕ} {z : ℝ}
open SignedReflection.Reciprocal.Micro.Joint.Beam
open ChenLoghat.Wide
open ChenLoghat.Blend (ramp)
namespace Case52a
set_option maxHeartbeats 2250000 in
def wallet : Band.Budget := ⟨fun _ => 0,986533664,22100952845⟩
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
theorem checked : wallet.check panel = true := by decide +kernel
variable (x : panel.Step N d)
include x in
set_option maxHeartbeats 2250000 in
lemma logs : 51 ≤ log N ∧ log N ≤ 52 :=
  x.logs (by change (51:ℝ)*64+1 ≤ 3265; norm_num)
    (by change (3296:ℝ) ≤ 52*64; norm_num)
set_option maxHeartbeats 2250000 in
theorem ordinary :
    ChenLoghat.Blend.debit N z73 (ramp x.pane) + B .first N z73 * inactiveMark N panel.outside.toFinset/2 ≤
      B .first N z73 * (77765347155/100000000000 + rho N * (19711141394770407624/20000000000)) := by
  have hl := logs x
  have hy : x.pane.Y = 1158/64 := by
    change panel.y = _
    norm_num [Band.y,panel,sheet52a]
  have ht : x.pane.h = 32/64 := by
    change panel.h = _
    norm_num [Band.h,panel,sheet52a]
  have h₃ := ChenLoghat.Rough.price24000_52 (z:=z73) (y:=exp (x.pane.Y-x.pane.h))
    hl.1 hl.2 (exp_le_exp.mpr (by norm_num)) (exp_le_exp.mpr (by rw [hy,ht]; norm_num)) z73_range.2
  have hz := below73 (N:=N) (by linarith only [hl.1])
  have hm := x.marks exact_panel
  have h₁ := Allowance.box52a.full ChenTent.lines Allowance.good73 (le_trans (by decide) x.size)
    (by linarith only [hl.1]) (by linarith only [z73_range.1]) hz x.pane hy ht
    (by linarith only [hy,hl.1]) panel.outside.toFinset
    (exp_le_exp.mpr (by norm_num)) hm.1 hm.2
  exact x.boxed exact_panel Allowance.good73 hz h₁ Allowance.squares52a h₃ (by norm_num) (by norm_num)
set_option maxHeartbeats 2250000 in
theorem reflected :
    ChenLoghat.Blend.charge N z73 (ramp x.pane) ≤ B .first N z73 *
      (wallet.reflected panel N d + inactiveMark N panel.outside.toFinset/2) := by
  exact complete.direct x ChenTent.lines checked
    (by change (3296:ℝ)/64 - _ - 2*((1126:ℝ)/64) ≤ 1026/64; norm_num)
include x in
set_option maxHeartbeats 2250000 in
theorem effective (he : Even N) :
    (N:ℝ)/(600 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hl := logs x
  have hg := gross73 he (by linarith only [hl.1])
  refine x.combined_at (a:=600) (by norm_num) (κ:=685097/1000000) (δ:=839/1000000) exact_panel checked
    hg (ordinary x) (reflected x) (density73 N) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
  · change _ ≤ (986533664:ℝ)
    norm_num
  · change (22100952845:ℝ)/100000000000+_+_ ≤ _
    norm_num
  · have h : (d:ℝ) ≤ 3296 := x.ceiling
    linarith only [x.hi,h]
  have h : (3265:ℝ) ≤ d := x.floor
  linarith only [x.lo,h]
set_option maxHeartbeats 2250000 in
theorem full (he : Even N) (hl : (3265:ℝ) ≤ 64*log N + 1)
    (hu : 64*log N ≤ 3296) :
    (N:ℝ)/(600 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  obtain ⟨d,x⟩ := Band.choose regular (by decide) hl hu
  exact effective x he
end Case52a
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsPanel53b -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho hS)
open ChenLoghat.Blend (flow1)
open Second.Early
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {I K J D : List ℕ} {z : ℝ}
open SignedReflection.Reciprocal.Micro.Joint.Beam
open ChenLoghat.WindowWide
open ChenLoghat.Wide
namespace Case53b
set_option maxHeartbeats 2250000 in
def panel : Band where
  x := sheet53b
  r := ⟨1120,39824785,1247599000,143132000,275910000,853510000,
    #[1016432593924, 1360330566538, 1474014975443, 1619881759793, 1672202846669, 1754756810746, 1788516480312, 1813313384911, 1959082290576, 2011402012776, 2072782169108, 2093964914021, 2125169958999, 2127728890918, 2207836491052, 2241641255197, 2271498322350, 2354317203505, 2388181305287, 2406895343172, 2440781321778, 2523773159239, 2410069347401, 2462487160162, 2545207290401, 2579033817045, 2608793522394, 2691644275297, 2722611529015, 2725522376166, 2744225545062, 2778122262937, 2805531068927, 2839436383624, 2858149012678, 2861122574543, 2892071275518, 2975126955638, 3004886692623, 3038847524335, 3121987432757, 3174728385623, 3058877704957, 3141841055621, 3175764631527, 3194474066649, 3228412541576, 3311494165581, 3341196752864, 3375169063622, 3455146727779, 3458326273929, 3489137526820, 3511068640760, 3572335381830, 3625099723897, 3772113056963, 3790819345711, 3824823514641, 3908044953826, 3960817101738, 4107817122459, 4221860852102, 4557132403181],
    #[1077118189787, 1953191798248, 2275514531564, 2721335226666, 2890761138449, 3168783493456, 3286327762034, 3456240824585, 4002098351280, 4207346682131, 4463042853427, 4541786272274, 4680538965230, 4682361447102, 5034281563066, 5182743644625, 5320312119381, 5698938441932, 5857566698424, 5946809508424, 6109089482517, 6516497711287, 6044162781465, 6297314520974, 6707275340367, 6878704408912, 7036338676439, 7471158154104, 7646843705697, 7652747579253, 7754661118095, 7939900314780, 8100930260650, 8290393129105, 8396650412454, 8403501369735, 8589763654792, 9072638288697, 9254228509272, 9457512317683, 9965274006760, 10295034851343, 9661915399906, 10172121765619, 10384520813925, 10503414620012, 10719466039349, 11258466180300, 11459936556217, 11686153564511, 12238723969299, 12250031797586, 12472810944800, 12615354048723, 13055945920274, 13433471247469, 14518637190932, 14742955053736, 14999967736375, 15639185110766, 16052247924303, 17236217140318, 18190899252675, 21206776713317]⟩
  inside := [139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13]
  outside := [499, 491, 487, 479, 467, 463, 461, 457, 449, 443, 439, 433, 431, 421, 419, 409, 401, 397, 389, 383, 379, 373, 367, 359, 353, 349, 347, 337, 331, 317, 313, 311, 307, 293, 283, 281, 277, 271, 269, 263, 257, 251, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149]
  top := 140
  first := 149
  coeff := 86128
  error := 396203769
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem exact_panel : panel.Exact := by
  apply Band.exact_of
  · apply Deep.Clipped.correct
    decide +kernel
  · change (140:ℝ)-1 ≤ z79
    norm_num
    exact z79_range.1
  change exp (79/16) < (140:ℝ)
  exact z79_range.2
set_option maxHeartbeats 2250000 in
theorem regular : panel.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 3361)
  · exact (by decide : 700 ≤ 1131)
  · exact (by decide : 0 < 30)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,panel,sheet53b]
set_option maxHeartbeats 2250000 in
def family : Deep.Family where
  base := [19, 17, 13, 11, 7, 5, 3]
  levels := [3, 15, 21, 33, 39, 51, 57, 105, 165, 195, 231, 255, 273, 285, 357, 399, 429, 561, 627, 663, 741, 969, 1155, 1365, 1785, 1995, 2145, 2805, 3003, 3135, 3315, 3705, 3927, 4389, 4641, 4845, 5187, 6783, 7293, 8151, 10659, 12597, 15015, 19635, 21945, 23205, 25935, 33915, 36465, 40755, 51051, 53295, 57057, 62985, 74613, 88179, 138567, 255255, 285285, 373065, 440895, 692835, 969969, 4849845]
  three := by decide
  primes := by decide +kernel
set_option maxHeartbeats 2250000 in
def stage : Deep.Stage := ⟨panel,family,[139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23]⟩
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem fit : stage.fit := by decide +kernel
set_option maxHeartbeats 285000000 in
set_option maxRecDepth 65536 in
theorem balance : stage.balanced := by
  apply Deep.fast_checked
  decide +kernel
set_option maxHeartbeats 2250000 in
theorem complete : stage.Verified := by
  refine ⟨exact_panel,fit,balance,certified53b,⟨_,checked56⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1161/64 := by rw [hy]; norm_num [stage,Band.y,panel,sheet53b]
    have h₂ : c.h = 30/64 := by rw [hh]; norm_num [stage,Band.h,panel,sheet53b]
    have h₃ : c.hi ≤ 30.572375 := hv.trans (by
      norm_num [stage,Band.peak,Band.aux,Band.Z,Band.h,panel,sheet53b])
    have h₄ := c.wide_T5_53b g h₁ h₂ h₃ hc d
    norm_num [stage,panel,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short53_mass g N
    norm_num [stage,panel,sheet53b,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short53_spacing g N
  norm_num [stage,panel,sheet53b,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Case53b
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsPanel53a -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho hS)
open ChenLoghat.Blend (flow1)
open Second.Early
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {I K J D : List ℕ} {z : ℝ}
open SignedReflection.Reciprocal.Micro.Joint.Beam
open ChenLoghat.WindowWide
open ChenLoghat.Wide
namespace Case53a
set_option maxHeartbeats 2250000 in
def panel : Band where
  x := sheet53a
  r := Case53b.panel.r
  inside := [139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13]
  outside := [499, 491, 487, 479, 467, 463, 461, 457, 449, 443, 439, 433, 431, 421, 419, 409, 401, 397, 389, 383, 379, 373, 367, 359, 353, 349, 347, 337, 331, 317, 313, 311, 307, 293, 283, 281, 277, 271, 269, 263, 257, 251, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149]
  top := 140
  first := 149
  coeff := 86128
  error := 392465998
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem exact_panel : panel.Exact := by
  apply Band.exact_of
  · apply Deep.Clipped.correct
    decide +kernel
  · change (140:ℝ)-1 ≤ z79
    norm_num
    exact z79_range.1
  change exp (79/16) < (140:ℝ)
  exact z79_range.2
set_option maxHeartbeats 2250000 in
theorem regular : panel.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 3329)
  · exact (by decide : 700 ≤ 1120)
  · exact (by decide : 0 < 30)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,panel,sheet53a]
set_option maxHeartbeats 2250000 in
def family : Deep.Family where
  base := [19, 17, 13, 11, 7, 5, 3]
  levels := [3, 15, 21, 33, 39, 51, 57, 105, 165, 195, 231, 255, 273, 285, 357, 399, 429, 561, 627, 663, 741, 969, 1155, 1365, 1785, 1995, 2145, 2805, 3003, 3135, 3315, 3705, 3927, 4389, 4641, 4845, 5187, 6783, 7293, 8151, 10659, 12597, 15015, 19635, 21945, 23205, 25935, 33915, 36465, 40755, 51051, 53295, 57057, 62985, 74613, 88179, 138567, 255255, 285285, 373065, 440895, 692835, 969969, 4849845]
  three := by decide
  primes := by decide +kernel
set_option maxHeartbeats 2250000 in
def stage : Deep.Stage := ⟨panel,family,[139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23]⟩
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem fit : stage.fit := Case53b.fit
set_option maxHeartbeats 285000000 in
set_option maxRecDepth 65536 in
theorem balance : stage.balanced := by
  exact Deep.Stage.rescale (u:=3392) (e:=396203769)
    Case53b.balance (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 2250000 in
theorem complete : stage.Verified := by
  refine ⟨exact_panel,fit,balance,certified53a,⟨_,checked56⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1150/64 := by rw [hy]; norm_num [stage,Band.y,panel,sheet53a]
    have h₂ : c.h = 30/64 := by rw [hh]; norm_num [stage,Band.h,panel,sheet53a]
    have h₃ : c.hi ≤ 30.244250 := hv.trans (by
      norm_num [stage,Band.peak,Band.aux,Band.Z,Band.h,panel,sheet53a])
    have h₄ := c.wide_T5_53a g h₁ h₂ h₃ hc d
    norm_num [stage,panel,ShortBesselRow.H,ShortBesselRow.C,Case53b.panel] at h₄ ⊢
    exact Deep.Stage.T5_weaken h₄ (by norm_num) (by norm_num)
  · intro g N
    have hN := short53_mass g N
    norm_num [stage,panel,sheet53a,Band.Z,Band.stop,ShortBesselRow.S,Case53b.panel] at hN ⊢
    exact hN
  intro g N
  have hN := short53_spacing g N
  norm_num [stage,panel,sheet53a,Band.Z,Band.stop,ShortBesselRow.T,Case53b.panel] at hN ⊢
  exact hN
end Case53a
end Second.Frames.Window.Bounds
end
end

/- LoghatPost52 -/
section
namespace ChenLoghat
open Second.Frames.Window.Bounds Real
theorem weak52 (N : ℕ) (he : Even N) (hl : 51 ≤ log N) (hu : log N ≤ 52) :
    (N:ℝ)/(600 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  rcases le_total (64*log N) 3296 with h0|h0
  · exact Case52a.full he (by linarith only [hl]) h0
  exact Case52b.full he (by linarith only [h0]) (by linarith only [hu])
theorem weak52top (N : ℕ) (he : Even N) (hl : 46 ≤ log N) (hu : log N ≤ 52) :
    (N:ℝ)/(600 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  rcases le_total (log N) 51 with h|h
  · exact weak51top N he hl h
  exact weak52 N he h hu
theorem positive52 (N : ℕ) (he : Even N) (hl : 46 ≤ log N) (hu : log N ≤ 52) :
    0 < ChenMiddle.count N := by
  have hh : (0:ℝ) < ChenMiddle.count N := lt_of_le_of_lt (by positivity) (weak52top N he hl hu)
  exact_mod_cast hh
end ChenLoghat
end

/- LoghatBoundsPanel54b -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho hS)
open ChenLoghat.Blend (flow1)
open Second.Early
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {I K J D : List ℕ} {z : ℝ}
open SignedReflection.Reciprocal.Micro.Joint.Beam
open ChenLoghat.WindowWide
open ChenLoghat.Wide
namespace Case54b
set_option maxHeartbeats 2250000 in
def panel : Band where
  x := sheet54b
  r := Case53b.panel.r
  inside := [139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13]
  outside := [499, 491, 487, 479, 467, 463, 461, 457, 449, 443, 439, 433, 431, 421, 419, 409, 401, 397, 389, 383, 379, 373, 367, 359, 353, 349, 347, 337, 331, 317, 313, 311, 307, 293, 283, 281, 277, 271, 269, 263, 257, 251, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149]
  top := 140
  first := 149
  coeff := 86128
  error := 403679312
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem exact_panel : panel.Exact := by
  apply Band.exact_of
  · apply Deep.Clipped.correct
    decide +kernel
  · change (140:ℝ)-1 ≤ z79
    norm_num
    exact z79_range.1
  change exp (79/16) < (140:ℝ)
  exact z79_range.2
set_option maxHeartbeats 2250000 in
theorem regular : panel.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 3425)
  · exact (by decide : 700 ≤ 1159)
  · exact (by decide : 0 < 28)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,panel,sheet54b]
set_option maxHeartbeats 2250000 in
def family : Deep.Family where
  base := [19, 17, 13, 11, 7, 5, 3]
  levels := [3, 15, 21, 33, 39, 51, 57, 105, 165, 195, 231, 255, 273, 285, 357, 399, 429, 561, 627, 663, 741, 969, 1155, 1365, 1785, 1995, 2145, 2805, 3003, 3135, 3315, 3705, 3927, 4389, 4641, 4845, 5187, 6783, 7293, 8151, 10659, 12597, 15015, 19635, 21945, 23205, 25935, 33915, 36465, 40755, 51051, 53295, 57057, 62985, 74613, 88179, 138567, 255255, 285285, 373065, 440895, 692835, 969969, 4849845]
  three := by decide
  primes := by decide +kernel
set_option maxHeartbeats 2250000 in
def stage : Deep.Stage := ⟨panel,family,[139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23]⟩
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem fit : stage.fit := Case53b.fit
set_option maxHeartbeats 285000000 in
set_option maxRecDepth 65536 in
theorem balance : stage.balanced := by
  exact Deep.Stage.rescale (u:=3392) (e:=396203769)
    Case53b.balance (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 2250000 in
theorem complete : stage.Verified := by
  refine ⟨exact_panel,fit,balance,certified54b,⟨_,checked56⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1187/64 := by rw [hy]; norm_num [stage,Band.y,panel,sheet54b]
    have h₂ : c.h = 28/64 := by rw [hh]; norm_num [stage,Band.h,panel,sheet54b]
    have h₃ : c.hi ≤ 31.103625 := hv.trans (by
      norm_num [stage,Band.peak,Band.aux,Band.Z,Band.h,panel,sheet54b])
    have h₄ := c.wide_T5_54b g h₁ h₂ h₃ hc d
    norm_num [stage,panel,ShortBesselRow.H,ShortBesselRow.C,Case53b.panel] at h₄ ⊢
    exact Deep.Stage.T5_weaken h₄ (by norm_num) (by norm_num)
  · intro g N
    have hN := short53_mass g N
    norm_num [stage,panel,sheet54b,Band.Z,Band.stop,ShortBesselRow.S,Case53b.panel] at hN ⊢
    exact hN
  intro g N
  have hN := short53_spacing g N
  norm_num [stage,panel,sheet54b,Band.Z,Band.stop,ShortBesselRow.T,Case53b.panel] at hN ⊢
  exact hN
end Case54b
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsPanel54a -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho hS)
open ChenLoghat.Blend (flow1)
open Second.Early
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {I K J D : List ℕ} {z : ℝ}
open SignedReflection.Reciprocal.Micro.Joint.Beam
open ChenLoghat.WindowWide
open ChenLoghat.Wide
namespace Case54a
set_option maxHeartbeats 2250000 in
def panel : Band where
  x := sheet54a
  r := Case53b.panel.r
  inside := [139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13]
  outside := [499, 491, 487, 479, 467, 463, 461, 457, 449, 443, 439, 433, 431, 421, 419, 409, 401, 397, 389, 383, 379, 373, 367, 359, 353, 349, 347, 337, 331, 317, 313, 311, 307, 293, 283, 281, 277, 271, 269, 263, 257, 251, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149]
  top := 140
  first := 149
  coeff := 86128
  error := 399941541
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem exact_panel : panel.Exact := by
  apply Band.exact_of
  · apply Deep.Clipped.correct
    decide +kernel
  · change (140:ℝ)-1 ≤ z79
    norm_num
    exact z79_range.1
  change exp (79/16) < (140:ℝ)
  exact z79_range.2
set_option maxHeartbeats 2250000 in
theorem regular : panel.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 3393)
  · exact (by decide : 700 ≤ 1147)
  · exact (by decide : 0 < 30)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,panel,sheet54a]
set_option maxHeartbeats 2250000 in
def family : Deep.Family where
  base := [19, 17, 13, 11, 7, 5, 3]
  levels := [3, 15, 21, 33, 39, 51, 57, 105, 165, 195, 231, 255, 273, 285, 357, 399, 429, 561, 627, 663, 741, 969, 1155, 1365, 1785, 1995, 2145, 2805, 3003, 3135, 3315, 3705, 3927, 4389, 4641, 4845, 5187, 6783, 7293, 8151, 10659, 12597, 15015, 19635, 21945, 23205, 25935, 33915, 36465, 40755, 51051, 53295, 57057, 62985, 74613, 88179, 138567, 255255, 285285, 373065, 440895, 692835, 969969, 4849845]
  three := by decide
  primes := by decide +kernel
set_option maxHeartbeats 2250000 in
def stage : Deep.Stage := ⟨panel,family,[139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23]⟩
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem fit : stage.fit := Case53b.fit
set_option maxHeartbeats 285000000 in
set_option maxRecDepth 65536 in
theorem balance : stage.balanced := by
  exact Deep.Stage.rescale (u:=3392) (e:=396203769)
    Case53b.balance (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 2250000 in
theorem complete : stage.Verified := by
  refine ⟨exact_panel,fit,balance,certified54a,⟨_,checked56⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1177/64 := by rw [hy]; norm_num [stage,Band.y,panel,sheet54a]
    have h₂ : c.h = 30/64 := by rw [hh]; norm_num [stage,Band.h,panel,sheet54a]
    have h₃ : c.hi ≤ 30.822375 := hv.trans (by
      norm_num [stage,Band.peak,Band.aux,Band.Z,Band.h,panel,sheet54a])
    have h₄ := c.wide_T5_54a g h₁ h₂ h₃ hc d
    norm_num [stage,panel,ShortBesselRow.H,ShortBesselRow.C,Case53b.panel] at h₄ ⊢
    exact Deep.Stage.T5_weaken h₄ (by norm_num) (by norm_num)
  · intro g N
    have hN := short53_mass g N
    norm_num [stage,panel,sheet54a,Band.Z,Band.stop,ShortBesselRow.S,Case53b.panel] at hN ⊢
    exact hN
  intro g N
  have hN := short53_spacing g N
  norm_num [stage,panel,sheet54a,Band.Z,Band.stop,ShortBesselRow.T,Case53b.panel] at hN ⊢
  exact hN
end Case54a
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsData55a -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho hS)
open ChenLoghat.Blend (flow1)
open Second.Early
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {I K J D : List ℕ} {z : ℝ}
open SignedReflection.Reciprocal.Micro.Joint.Beam
open ChenLoghat.WindowWide
open ChenLoghat.Wide
namespace Case55a
set_option maxHeartbeats 2250000 in
def panel : Band where
  x := sheet55a
  r := ⟨1120,39824785,1247599000,143132000,269780000,837870000,
    #[997135856113, 1333376209934, 1444540552630, 1587175338494, 1638337122277, 1719061654839, 1752073081578, 1776298246666, 1918836151160, 1969996168202, 2030013352510, 2050728822339, 2081239590998, 2083744239219, 2162073092959, 2195128211511, 2224321811959, 2305303670455, 2338416579415, 2356715269403, 2389849492285, 2470999850845, 2359806610432, 2411061846560, 2491947230586, 2525023431654, 2554121987202, 2635134632151, 2665413334176, 2668261086450, 2686549121026, 2719693719417, 2746492989906, 2779645958457, 2797943204758, 2800852127849, 2831112693116, 2912325051656, 2941423548240, 2974630632977, 3055925096098, 3107495220779, 2994208534395, 3075330728540, 3108501437425, 3126795528466, 3159980764616, 3241218280356, 3270260965902, 3303479193338, 3381680525151, 3384790410912, 3414916777822, 3436361841276, 3496267622397, 3547860476757, 3691609299807, 3709895252858, 3743144511783, 3824518277978, 3876118695076, 4019854383931, 4131365169533, 4459187690673],
    #[1036342038900, 1876121337863, 2185030141672, 2612222451581, 2774548035447, 3040896607231, 3153497601782, 3316047119187, 3838877861341, 4035451403456, 4280312337208, 4355737936704, 4488595598440, 4490357828069, 4827337175126, 4969497517964, 5101216268149, 5463748684163, 5615628706672, 5701072867960, 5856444240744, 6246494593162, 5794120958530, 6036493119649, 6428982831892, 6593101091960, 6744002930850, 7160259458656, 7328424827462, 7334091812993, 7431649778756, 7608971606995, 7763101985508, 7944461889696, 8046172710156, 8052745646162, 8231022656169, 8693223475490, 8867027992565, 9061601729736, 9547596278379, 9863212285327, 9257114883046, 9745446102705, 9948734457663, 10062526465056, 10269306761407, 10785167000362, 10977977688172, 11194477000404, 11723287199875, 11734122383034, 11947310713149, 12083737192060, 12505366760605, 12866648457752, 13905091504293, 14119642157656, 14365584077907, 14977258327232, 15372515986366, 16505420712487, 17418895880306, 20304415008573]⟩
  inside := [139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13]
  outside := [971, 967, 953, 947, 941, 937, 929, 919, 911, 907, 887, 883, 881, 877, 863, 859, 857, 853, 839, 829, 827, 823, 821, 811, 809, 797, 787, 773, 769, 761, 757, 751, 743, 739, 733, 727, 719, 709, 701, 691, 683, 677, 673, 661, 659, 653, 647, 643, 641, 631, 619, 617, 613, 607, 601, 599, 593, 587, 577, 571, 569, 563, 557, 547, 541, 523, 521, 509, 503, 499, 491, 487, 479, 467, 463, 461, 457, 449, 443, 439, 433, 431, 421, 419, 409, 401, 397, 389, 383, 379, 373, 367, 359, 353, 349, 347, 337, 331, 317, 313, 311, 307, 293, 283, 281, 277, 271, 269, 263, 257, 251, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149]
  top := 140
  first := 149
  coeff := 81587
  error := 1251739157
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem exact_panel : panel.Exact := by
  apply Band.exact_of
  · apply Deep.Clipped.correct
    decide +kernel
  · change (140:ℝ)-1 ≤ z79
    norm_num
    exact z79_range.1
  change exp (79/16) < (140:ℝ)
  exact z79_range.2
set_option maxHeartbeats 2250000 in
theorem regular : panel.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 3457)
  · exact (by decide : 700 ≤ 1175)
  · exact (by decide : 0 < 28)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,panel,sheet55a]
set_option maxHeartbeats 2250000 in
def family : Deep.Family where
  base := [19, 17, 13, 11, 7, 5, 3]
  levels := [3, 15, 21, 33, 39, 51, 57, 105, 165, 195, 231, 255, 273, 285, 357, 399, 429, 561, 627, 663, 741, 969, 1155, 1365, 1785, 1995, 2145, 2805, 3003, 3135, 3315, 3705, 3927, 4389, 4641, 4845, 5187, 6783, 7293, 8151, 10659, 12597, 15015, 19635, 21945, 23205, 25935, 33915, 36465, 40755, 51051, 53295, 57057, 62985, 74613, 88179, 138567, 255255, 285285, 373065, 440895, 692835, 969969, 4849845]
  three := by decide
  primes := by decide +kernel
set_option maxHeartbeats 2250000 in
def stage : Deep.Stage := ⟨panel,family,[139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23]⟩
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem fit : stage.fit := by decide +kernel
end Case55a
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsPanel55a -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho hS)
open ChenLoghat.Blend (flow1)
open Second.Early
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {I K J D : List ℕ} {z : ℝ}
open SignedReflection.Reciprocal.Micro.Joint.Beam
open ChenLoghat.WindowWide
open ChenLoghat.Wide
namespace Case55a
set_option maxHeartbeats 285000000 in
set_option maxRecDepth 65536 in
theorem balance : stage.balanced := by
  apply Deep.fast_checked
  decide +kernel
set_option maxHeartbeats 2250000 in
theorem complete : stage.Verified := by
  refine ⟨exact_panel,fit,balance,certified55a,⟨_,checked56⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1203/64 := by rw [hy]; norm_num [stage,Band.y,panel,sheet55a]
    have h₂ : c.h = 28/64 := by rw [hh]; norm_num [stage,Band.h,panel,sheet55a]
    have h₃ : c.hi ≤ 31.353625 := hv.trans (by
      norm_num [stage,Band.peak,Band.aux,Band.Z,Band.h,panel,sheet55a])
    have h₄ := c.wide_T5_55a g h₁ h₂ h₃ hc d
    norm_num [stage,panel,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short53_mass g N
    norm_num [stage,panel,sheet55a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short53_spacing g N
  norm_num [stage,panel,sheet55a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Case55a
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsPanel55b -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho hS)
open ChenLoghat.Blend (flow1)
open Second.Early
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {I K J D : List ℕ} {z : ℝ}
open SignedReflection.Reciprocal.Micro.Joint.Beam
open ChenLoghat.WindowWide
open ChenLoghat.Wide
namespace Case55b
set_option maxHeartbeats 2250000 in
def panel : Band where
  x := sheet55b
  r := Case55a.panel.r
  inside := [139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13]
  outside := [971, 967, 953, 947, 941, 937, 929, 919, 911, 907, 887, 883, 881, 877, 863, 859, 857, 853, 839, 829, 827, 823, 821, 811, 809, 797, 787, 773, 769, 761, 757, 751, 743, 739, 733, 727, 719, 709, 701, 691, 683, 677, 673, 661, 659, 653, 647, 643, 641, 631, 619, 617, 613, 607, 601, 599, 593, 587, 577, 571, 569, 563, 557, 547, 541, 523, 521, 509, 503, 499, 491, 487, 479, 467, 463, 461, 457, 449, 443, 439, 433, 431, 421, 419, 409, 401, 397, 389, 383, 379, 373, 367, 359, 353, 349, 347, 337, 331, 317, 313, 311, 307, 293, 283, 281, 277, 271, 269, 263, 257, 251, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149]
  top := 140
  first := 149
  coeff := 81587
  error := 1263223003
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem exact_panel : panel.Exact := by
  apply Band.exact_of
  · apply Deep.Clipped.correct
    decide +kernel
  · change (140:ℝ)-1 ≤ z79
    norm_num
    exact z79_range.1
  change exp (79/16) < (140:ℝ)
  exact z79_range.2
set_option maxHeartbeats 2250000 in
theorem regular : panel.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 3489)
  · exact (by decide : 700 ≤ 1191)
  · exact (by decide : 0 < 28)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,panel,sheet55b]
set_option maxHeartbeats 2250000 in
def family : Deep.Family where
  base := [19, 17, 13, 11, 7, 5, 3]
  levels := [3, 15, 21, 33, 39, 51, 57, 105, 165, 195, 231, 255, 273, 285, 357, 399, 429, 561, 627, 663, 741, 969, 1155, 1365, 1785, 1995, 2145, 2805, 3003, 3135, 3315, 3705, 3927, 4389, 4641, 4845, 5187, 6783, 7293, 8151, 10659, 12597, 15015, 19635, 21945, 23205, 25935, 33915, 36465, 40755, 51051, 53295, 57057, 62985, 74613, 88179, 138567, 255255, 285285, 373065, 440895, 692835, 969969, 4849845]
  three := by decide
  primes := by decide +kernel
set_option maxHeartbeats 2250000 in
def stage : Deep.Stage := ⟨panel,family,[139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23]⟩
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem fit : stage.fit := Case55a.fit
set_option maxHeartbeats 285000000 in
set_option maxRecDepth 65536 in
theorem balance : stage.balanced := by
  exact Deep.Stage.rescale (u:=3488) (e:=1251739157)
    Case55a.balance (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 2250000 in
theorem complete : stage.Verified := by
  refine ⟨exact_panel,fit,balance,certified55b,⟨_,checked56⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1219/64 := by rw [hy]; norm_num [stage,Band.y,panel,sheet55b]
    have h₂ : c.h = 28/64 := by rw [hh]; norm_num [stage,Band.h,panel,sheet55b]
    have h₃ : c.hi ≤ 31.603625 := hv.trans (by
      norm_num [stage,Band.peak,Band.aux,Band.Z,Band.h,panel,sheet55b])
    have h₄ := c.wide_T5_55b g h₁ h₂ h₃ hc d
    norm_num [stage,panel,ShortBesselRow.H,ShortBesselRow.C,Case55a.panel] at h₄ ⊢
    exact Deep.Stage.T5_weaken h₄ (by norm_num) (by norm_num)
  · intro g N
    have hN := short53_mass g N
    norm_num [stage,panel,sheet55b,Band.Z,Band.stop,ShortBesselRow.S,Case55a.panel] at hN ⊢
    exact hN
  intro g N
  have hN := short53_spacing g N
  norm_num [stage,panel,sheet55b,Band.Z,Band.stop,ShortBesselRow.T,Case55a.panel] at hN ⊢
  exact hN
end Case55b
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsPanel56a -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho hS)
open ChenLoghat.Blend (flow1)
open Second.Early
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {I K J D : List ℕ} {z : ℝ}
open SignedReflection.Reciprocal.Micro.Joint.Beam
open ChenLoghat.WindowWide
open ChenLoghat.Wide
namespace Case56a
set_option maxHeartbeats 2250000 in
def panel : Band where
  x := sheet56a
  r := Case55a.panel.r
  inside := [139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13]
  outside := [971, 967, 953, 947, 941, 937, 929, 919, 911, 907, 887, 883, 881, 877, 863, 859, 857, 853, 839, 829, 827, 823, 821, 811, 809, 797, 787, 773, 769, 761, 757, 751, 743, 739, 733, 727, 719, 709, 701, 691, 683, 677, 673, 661, 659, 653, 647, 643, 641, 631, 619, 617, 613, 607, 601, 599, 593, 587, 577, 571, 569, 563, 557, 547, 541, 523, 521, 509, 503, 499, 491, 487, 479, 467, 463, 461, 457, 449, 443, 439, 433, 431, 421, 419, 409, 401, 397, 389, 383, 379, 373, 367, 359, 353, 349, 347, 337, 331, 317, 313, 311, 307, 293, 283, 281, 277, 271, 269, 263, 257, 251, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149]
  top := 140
  first := 149
  coeff := 81587
  error := 1274706848
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem exact_panel : panel.Exact := by
  apply Band.exact_of
  · apply Deep.Clipped.correct
    decide +kernel
  · change (140:ℝ)-1 ≤ z79
    norm_num
    exact z79_range.1
  change exp (79/16) < (140:ℝ)
  exact z79_range.2
set_option maxHeartbeats 2250000 in
theorem regular : panel.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 3521)
  · exact (by decide : 700 ≤ 1207)
  · exact (by decide : 0 < 28)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,panel,sheet56a]
set_option maxHeartbeats 2250000 in
def family : Deep.Family where
  base := [19, 17, 13, 11, 7, 5, 3]
  levels := [3, 15, 21, 33, 39, 51, 57, 105, 165, 195, 231, 255, 273, 285, 357, 399, 429, 561, 627, 663, 741, 969, 1155, 1365, 1785, 1995, 2145, 2805, 3003, 3135, 3315, 3705, 3927, 4389, 4641, 4845, 5187, 6783, 7293, 8151, 10659, 12597, 15015, 19635, 21945, 23205, 25935, 33915, 36465, 40755, 51051, 53295, 57057, 62985, 74613, 88179, 138567, 255255, 285285, 373065, 440895, 692835, 969969, 4849845]
  three := by decide
  primes := by decide +kernel
set_option maxHeartbeats 2250000 in
def stage : Deep.Stage := ⟨panel,family,[139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23]⟩
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem fit : stage.fit := Case55a.fit
set_option maxHeartbeats 285000000 in
set_option maxRecDepth 65536 in
theorem balance : stage.balanced := by
  exact Deep.Stage.rescale (u:=3488) (e:=1251739157)
    Case55a.balance (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 2250000 in
theorem complete : stage.Verified := by
  refine ⟨exact_panel,fit,balance,certified56a,⟨_,checked56⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1235/64 := by rw [hy]; norm_num [stage,Band.y,panel,sheet56a]
    have h₂ : c.h = 28/64 := by rw [hh]; norm_num [stage,Band.h,panel,sheet56a]
    have h₃ : c.hi ≤ 31.853625 := hv.trans (by
      norm_num [stage,Band.peak,Band.aux,Band.Z,Band.h,panel,sheet56a])
    have h₄ := c.wide_T5_56a g h₁ h₂ h₃ hc d
    norm_num [stage,panel,ShortBesselRow.H,ShortBesselRow.C,Case55a.panel] at h₄ ⊢
    exact Deep.Stage.T5_weaken h₄ (by norm_num) (by norm_num)
  · intro g N
    have hN := short53_mass g N
    norm_num [stage,panel,sheet56a,Band.Z,Band.stop,ShortBesselRow.S,Case55a.panel] at hN ⊢
    exact hN
  intro g N
  have hN := short53_spacing g N
  norm_num [stage,panel,sheet56a,Band.Z,Band.stop,ShortBesselRow.T,Case55a.panel] at hN ⊢
  exact hN
end Case56a
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsPanel56b -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho hS)
open ChenLoghat.Blend (flow1)
open Second.Early
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {I K J D : List ℕ} {z : ℝ}
open SignedReflection.Reciprocal.Micro.Joint.Beam
open ChenLoghat.WindowWide
open ChenLoghat.Wide
namespace Case56b
set_option maxHeartbeats 2250000 in
def panel : Band where
  x := sheet56b
  r := ⟨1120,39824785,1247599000,143132000,261330000,818060000,
    #[972266382827, 1297942026679, 1405635411580, 1543819455988, 1593384778352, 1671589904130, 1703570829123, 1726997129718, 1865085094335, 1914647882107, 1972786623441, 1992859699033, 2022412918223, 2024844066772, 2100721502484, 2132743984183, 2161022951810, 2239474078995, 2271552101421, 2289278468888, 2321376989977, 2399990160544, 2292249565570, 2341903264266, 2420261099681, 2452303627189, 2480490824153, 2558971051062, 2588300324555, 2591061921093, 2608777913819, 2640886245611, 2666844986774, 2698961358038, 2716686200461, 2719506761945, 2748818474476, 2827490889113, 2855677856791, 2887846327220, 2966597789193, 3016554452099, 2906796999772, 2985382294115, 3017515628937, 3035237353108, 3067384681760, 3146081061926, 3174214100001, 3206393207950, 3282146214646, 3285160586561, 3314342682593, 3335118366756, 3393148226243, 3443126638099, 3582376346965, 3600080414747, 3632289353515, 3711116834385, 3761102438158, 3900339198446, 4008358825381, 4325913011728],
    #[984792236887, 1776917015680, 2068183113169, 2470837110016, 2623799358542, 2874742410999, 2980816093106, 3133534640225, 3625924757191, 3811022424283, 4041535477962, 4112577033546, 4237621032295, 4239311857397, 4556493127494, 4690303632433, 4814266345736, 5155463266932, 5298394516234, 5378800264439, 5525007752020, 5892027159733, 5466059334807, 5694131814611, 6063438176925, 6217852850258, 6359813926534, 6751422465091, 6909592755738, 6914952600192, 7006724889146, 7173529472567, 7318486377563, 7489080033248, 7584749062297, 7590959894538, 7758617684448, 8193338837777, 8356789190382, 8539782254582, 8996830401531, 9293632244317, 8723411652335, 9182651296349, 9373821448333, 9480826571600, 9675273454291, 10160345494352, 10341629249650, 10545196062353, 11042374481953, 11052587009684, 11253001625912, 11381291209246, 11777668149090, 12117319880927, 13093531474365, 13295020366137, 13526214524363, 14101193252241, 14472725963757, 15537574368288, 16396115677441, 19107762848078]⟩
  inside := [139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13]
  outside := [971, 967, 953, 947, 941, 937, 929, 919, 911, 907, 887, 883, 881, 877, 863, 859, 857, 853, 839, 829, 827, 823, 821, 811, 809, 797, 787, 773, 769, 761, 757, 751, 743, 739, 733, 727, 719, 709, 701, 691, 683, 677, 673, 661, 659, 653, 647, 643, 641, 631, 619, 617, 613, 607, 601, 599, 593, 587, 577, 571, 569, 563, 557, 547, 541, 523, 521, 509, 503, 499, 491, 487, 479, 467, 463, 461, 457, 449, 443, 439, 433, 431, 421, 419, 409, 401, 397, 389, 383, 379, 373, 367, 359, 353, 349, 347, 337, 331, 317, 313, 311, 307, 293, 283, 281, 277, 271, 269, 263, 257, 251, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149]
  top := 140
  first := 149
  coeff := 81587
  error := 1209258964
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem exact_panel : panel.Exact := by
  apply Band.exact_of
  · apply Deep.Clipped.correct
    decide +kernel
  · change (140:ℝ)-1 ≤ z79
    norm_num
    exact z79_range.1
  change exp (79/16) < (140:ℝ)
  exact z79_range.2
set_option maxHeartbeats 2250000 in
theorem regular : panel.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 3553)
  · exact (by decide : 700 ≤ 1223)
  · exact (by decide : 0 < 28)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,panel,sheet56b]
set_option maxHeartbeats 2250000 in
def family : Deep.Family where
  base := [19, 17, 13, 11, 7, 5, 3]
  levels := [3, 15, 21, 33, 39, 51, 57, 105, 165, 195, 231, 255, 273, 285, 357, 399, 429, 561, 627, 663, 741, 969, 1155, 1365, 1785, 1995, 2145, 2805, 3003, 3135, 3315, 3705, 3927, 4389, 4641, 4845, 5187, 6783, 7293, 8151, 10659, 12597, 15015, 19635, 21945, 23205, 25935, 33915, 36465, 40755, 51051, 53295, 57057, 62985, 74613, 88179, 138567, 255255, 285285, 373065, 440895, 692835, 969969, 4849845]
  three := by decide
  primes := by decide +kernel
set_option maxHeartbeats 2250000 in
def stage : Deep.Stage := ⟨panel,family,[139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23]⟩
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem fit : stage.fit := by decide +kernel
set_option maxHeartbeats 285000000 in
set_option maxRecDepth 65536 in
theorem balance : stage.balanced := by
  apply Deep.fast_checked
  decide +kernel
set_option maxHeartbeats 2250000 in
theorem complete : stage.Verified := by
  refine ⟨exact_panel,fit,balance,certified56b,⟨_,checked56⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 1251/64 := by rw [hy]; norm_num [stage,Band.y,panel,sheet56b]
    have h₂ : c.h = 28/64 := by rw [hh]; norm_num [stage,Band.h,panel,sheet56b]
    have h₃ : c.hi ≤ 32.103625 := hv.trans (by
      norm_num [stage,Band.peak,Band.aux,Band.Z,Band.h,panel,sheet56b])
    have h₄ := c.wide_T5_56b g h₁ h₂ h₃ hc d
    norm_num [stage,panel,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro g N
    have hN := short53_mass g N
    norm_num [stage,panel,sheet56b,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro g N
  have hN := short53_spacing g N
  norm_num [stage,panel,sheet56b,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Case56b
end Second.Frames.Window.Bounds
end
end
