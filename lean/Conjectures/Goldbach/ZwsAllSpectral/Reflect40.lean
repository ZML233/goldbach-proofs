import Conjectures.Goldbach.ZwsAllSpectral.Blend01
import Conjectures.Goldbach.ZwsAllSpectral.Reflect20
import Conjectures.Goldbach.ZwsAllSpectral.Reflect25
import Conjectures.Goldbach.ZwsAllSpectral.Reflect26
import Conjectures.Goldbach.ZwsAllSpectral.Reflect27
import Conjectures.Goldbach.ZwsAllSpectral.Reflect28
import Conjectures.Goldbach.ZwsAllSpectral.Reflect29
import Conjectures.Goldbach.ZwsAllSpectral.Reflect30
import Conjectures.Goldbach.ZwsAllSpectral.Reflect31
import Conjectures.Goldbach.ZwsAllSpectral.Reflect33
import Conjectures.Goldbach.ZwsAllSpectral.Reflect34
import Conjectures.Goldbach.ZwsAllSpectral.Reflect35
import Conjectures.Goldbach.ZwsAllSpectral.Reflect36
import Conjectures.Goldbach.ZwsAllSpectral.Reflect39

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

section
namespace SignedReflection.Reciprocal.Micro.Joint.Multi
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
def hull25 (t : ℕ) :=
  if t < 21 then expand25 (block25p0 (t-0)) 512 else
  if t < 42 then expand25 (block25p1 (t-21)) 512 else
  if t < 63 then expand25 (block25p2 (t-42)) 512 else
  if t < 84 then expand25 (block25p3 (t-63)) 512 else
  if t < 105 then expand25 (block25p4 (t-84)) 512 else
  0
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
lemma hull25_eq (t : ℕ) (ht : t < 105) : hull25 t = curve d25 fee25 t := by
  unfold hull25
  split
  · have he := block25p0_eq ⟨t-0,by omega⟩
    dsimp only at he
    rw [Nat.sub_add_cancel (by omega : 0 ≤ t)] at he
    exact he.symm
  split
  · have he := block25p1_eq ⟨t-21,by omega⟩
    dsimp only at he
    rw [Nat.sub_add_cancel (by omega : 21 ≤ t)] at he
    exact he.symm
  split
  · have he := block25p2_eq ⟨t-42,by omega⟩
    dsimp only at he
    rw [Nat.sub_add_cancel (by omega : 42 ≤ t)] at he
    exact he.symm
  split
  · have he := block25p3_eq ⟨t-63,by omega⟩
    dsimp only at he
    rw [Nat.sub_add_cancel (by omega : 63 ≤ t)] at he
    exact he.symm
  · have he := block25p4_eq ⟨t-84,by omega⟩
    dsimp only at he
    rw [Nat.sub_add_cancel (by omega : 84 ≤ t)] at he
    exact he.symm
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
def cached25 (t : ℕ) :=
  vec 1 (fun j => Ext.stripAt d25 j * Cmp.clip d25.width
    (remember 105 hull25 (turn t j))) 105
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
lemma cached25_eq (t : ℕ) : cached25 t = joint d25 fee25 t := by
  unfold cached25 joint jointAtom
  simp only [remember_eq _ _ _ (turn_lt _ _),hull25_eq _ (turn_lt _ _)]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
def covers25 (t : ℕ) := Cmp.below 421 (cached25 t * 15) (J500 * score t)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem audit25A : ∀ t : Fin 35, covers25 t.val = true := by decide +kernel
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem audit25B : ∀ t : Fin 35, covers25 (t.val+35) = true := by decide +kernel
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem audit25C : ∀ t : Fin 35, covers25 (t.val+70) = true := by decide +kernel
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem sieve500 : Sieve d25 fee25 421 J500 := by
  refine ⟨ok25,by decide,by decide +kernel,by decide +kernel,?_⟩
  intro t
  rw [←cached25_eq]
  by_cases h : t.val < 35
  · exact audit25A ⟨t.val,h⟩
  by_cases h' : t.val < 70
  · have he := audit25B ⟨t.val-35,by omega⟩
    dsimp only at he
    rw [Nat.sub_add_cancel (by omega : 35 ≤ t.val)] at he
    exact he
  have he := audit25C ⟨t.val-70,by omega⟩
  dsimp only at he
  rw [Nat.sub_add_cancel (by omega : 70 ≤ t.val)] at he
  exact he
end SignedReflection.Reciprocal.Micro.Joint.Multi
namespace ChenLoghat
def bounds25 (i : ℕ) : ℕ := [205305, 209437, 213602, 217799, 222027, 226283, 230568, 234880, 239222, 243589, 247985, 252409, 256859, 261334, 265834, 270360][i]?.getD 0
end ChenLoghat
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Multi
def b25 : Ext.Slice := ⟨24,45,125,by decide,by decide⟩
theorem packet25 : Packet d25 b25 2471 421 fee25 coeff25 J500 := by
  exact ⟨by decide,by decide +kernel,by decide,by decide,by decide,by decide,sieve500,verified25⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 32768 in
theorem paid25 : ∀ i : Fin 16, Ext.bill b25 i.val J500 (ChenLoghat.bounds25 i.val) 33 128 := by
  unfold Ext.bill
  decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Multi
namespace ChenLoghat
open Real SpectralChen.Intervals.Rows SignedReflection.Reciprocal.Micro
open SignedReflection.Reciprocal.Micro.Joint SignedReflection.Reciprocal.Micro.Joint.Multi
theorem reflected25 {N i : ℕ} (hn : 4 ≤ N) (hi : i < 16)
    (hl : 24+(i:ℝ)/16 ≤ log N) (hu : log N ≤ 24+((i:ℝ)+1)/16) :
    (∑ p ∈ SpectralChen.Intervals.Rows.rows .first N (exp (45/16)), ChenLoghat.weight N p * triples (exp (125/16)) (N-p) / 2) ≤
      ((bounds25 i:ℝ)/1000000) * B .first N (exp (45/16)) := by
  have hv : ((↑(33:ℕ):ℝ)/(↑(128:ℕ):ℝ))*((score N:ℝ)/15) ≤
      Multi.loss N * V N (exp ((b25.z:ℝ)/16)) := by
    have hx := Multi.v45 N
    norm_num [b25] at hx ⊢
    exact hx
  have hh := packet25.reflection hn hi (by decide) (paid25 ⟨i,hi⟩) hv
  dsimp [b25] at hh
  exact hh hl hu
end ChenLoghat
end
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Multi
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
def hull26 (t : ℕ) :=
  if t < 21 then expand26 (block26p0 (t-0)) 512 else
  if t < 42 then expand26 (block26p1 (t-21)) 512 else
  if t < 63 then expand26 (block26p2 (t-42)) 512 else
  if t < 84 then expand26 (block26p3 (t-63)) 512 else
  if t < 105 then expand26 (block26p4 (t-84)) 512 else
  0
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
lemma hull26_eq (t : ℕ) (ht : t < 105) : hull26 t = curve d26 fee26 t := by
  unfold hull26
  split
  · have he := block26p0_eq ⟨t-0,by omega⟩
    dsimp only at he
    rw [Nat.sub_add_cancel (by omega : 0 ≤ t)] at he
    exact he.symm
  split
  · have he := block26p1_eq ⟨t-21,by omega⟩
    dsimp only at he
    rw [Nat.sub_add_cancel (by omega : 21 ≤ t)] at he
    exact he.symm
  split
  · have he := block26p2_eq ⟨t-42,by omega⟩
    dsimp only at he
    rw [Nat.sub_add_cancel (by omega : 42 ≤ t)] at he
    exact he.symm
  split
  · have he := block26p3_eq ⟨t-63,by omega⟩
    dsimp only at he
    rw [Nat.sub_add_cancel (by omega : 63 ≤ t)] at he
    exact he.symm
  · have he := block26p4_eq ⟨t-84,by omega⟩
    dsimp only at he
    rw [Nat.sub_add_cancel (by omega : 84 ≤ t)] at he
    exact he.symm
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
def cached26 (t : ℕ) :=
  vec 1 (fun j => Ext.stripAt d26 j * Cmp.clip d26.width
    (remember 105 hull26 (turn t j))) 105
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
lemma cached26_eq (t : ℕ) : cached26 t = joint d26 fee26 t := by
  unfold cached26 joint jointAtom
  simp only [remember_eq _ _ _ (turn_lt _ _),hull26_eq _ (turn_lt _ _)]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
def covers26 (t : ℕ) := Cmp.below 429 (cached26 t * 15) (J528 * score t)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem audit26A : ∀ t : Fin 35, covers26 t.val = true := by decide +kernel
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem audit26B : ∀ t : Fin 35, covers26 (t.val+35) = true := by decide +kernel
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem audit26C : ∀ t : Fin 35, covers26 (t.val+70) = true := by decide +kernel
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem sieve528 : Sieve d26 fee26 429 J528 := by
  refine ⟨ok26,by decide,by decide +kernel,by decide +kernel,?_⟩
  intro t
  rw [←cached26_eq]
  by_cases h : t.val < 35
  · exact audit26A ⟨t.val,h⟩
  by_cases h' : t.val < 70
  · have he := audit26B ⟨t.val-35,by omega⟩
    dsimp only at he
    rw [Nat.sub_add_cancel (by omega : 35 ≤ t.val)] at he
    exact he
  have he := audit26C ⟨t.val-70,by omega⟩
  dsimp only at he
  rw [Nat.sub_add_cancel (by omega : 70 ≤ t.val)] at he
  exact he
end SignedReflection.Reciprocal.Micro.Joint.Multi
namespace ChenLoghat
def bounds26 (i : ℕ) : ℕ := [200252, 204085, 207947, 211840, 215762, 219712, 223690, 227696, 231734, 235801, 239900, 244029, 248190, 252386, 256618, 260883][i]?.getD 0
end ChenLoghat
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Multi
def b26 : Ext.Slice := ⟨25,45,132,by decide,by decide⟩
theorem packet26 : Packet d26 b26 3827 429 fee26 coeff26 J528 := by
  exact ⟨by decide,by decide +kernel,by decide,by decide,by decide,by decide,sieve528,verified26⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 32768 in
theorem paid26 : ∀ i : Fin 16, Ext.bill b26 i.val J528 (ChenLoghat.bounds26 i.val) 33 128 := by
  unfold Ext.bill
  decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Multi
namespace ChenLoghat
open Real SpectralChen.Intervals.Rows SignedReflection.Reciprocal.Micro
open SignedReflection.Reciprocal.Micro.Joint SignedReflection.Reciprocal.Micro.Joint.Multi
theorem reflected26 {N i : ℕ} (hn : 4 ≤ N) (hi : i < 16)
    (hl : 25+(i:ℝ)/16 ≤ log N) (hu : log N ≤ 25+((i:ℝ)+1)/16) :
    (∑ p ∈ SpectralChen.Intervals.Rows.rows .first N (exp (45/16)), ChenLoghat.weight N p * triples (exp (132/16)) (N-p) / 2) ≤
      ((bounds26 i:ℝ)/1000000) * B .first N (exp (45/16)) := by
  have hv : ((↑(33:ℕ):ℝ)/(↑(128:ℕ):ℝ))*((score N:ℝ)/15) ≤
      Multi.loss N * V N (exp ((b26.z:ℝ)/16)) := by
    have hx := Multi.v45 N
    norm_num [b26] at hx ⊢
    exact hx
  have hh := packet26.reflection hn hi (by decide) (paid26 ⟨i,hi⟩) hv
  dsimp [b26] at hh
  exact hh hl hu
end ChenLoghat
end
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Multi.Tight
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
def hull27 (t : ℕ) :=
  if t < 21 then expand27 (block27p0 (t-0)) 512 else
  if t < 42 then expand27 (block27p1 (t-21)) 512 else
  if t < 63 then expand27 (block27p2 (t-42)) 512 else
  if t < 84 then expand27 (block27p3 (t-63)) 512 else
  if t < 105 then expand27 (block27p4 (t-84)) 512 else
  0
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
lemma hull27_eq (t : ℕ) (ht : t < 105) : hull27 t = curve d27 fee27 t := by
  unfold hull27
  split
  · have he := block27p0_eq ⟨t-0,by omega⟩
    dsimp only at he
    rw [Nat.sub_add_cancel (by omega : 0 ≤ t)] at he
    exact he.symm
  split
  · have he := block27p1_eq ⟨t-21,by omega⟩
    dsimp only at he
    rw [Nat.sub_add_cancel (by omega : 21 ≤ t)] at he
    exact he.symm
  split
  · have he := block27p2_eq ⟨t-42,by omega⟩
    dsimp only at he
    rw [Nat.sub_add_cancel (by omega : 42 ≤ t)] at he
    exact he.symm
  split
  · have he := block27p3_eq ⟨t-63,by omega⟩
    dsimp only at he
    rw [Nat.sub_add_cancel (by omega : 63 ≤ t)] at he
    exact he.symm
  · have he := block27p4_eq ⟨t-84,by omega⟩
    dsimp only at he
    rw [Nat.sub_add_cancel (by omega : 84 ≤ t)] at he
    exact he.symm
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
def cached27 (t : ℕ) :=
  vec 1 (fun j => Ext.stripAt d27 j * Cmp.clip d27.width
    (remember 105 hull27 (turn t j))) 105
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
lemma cached27_eq (t : ℕ) : cached27 t = joint d27 fee27 t := by
  unfold cached27 joint jointAtom
  simp only [remember_eq _ _ _ (turn_lt _ _),hull27_eq _ (turn_lt _ _)]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
def covers27 (t : ℕ) := Cmp.below 445 (cached27 t * 15) (J552 * score t)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem audit27A : ∀ t : Fin 35, covers27 t.val = true := by decide +kernel
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem audit27B : ∀ t : Fin 35, covers27 (t.val+35) = true := by decide +kernel
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem audit27C : ∀ t : Fin 35, covers27 (t.val+70) = true := by decide +kernel
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem sieve552 : Sieve d27 fee27 445 J552 := by
  refine ⟨ok27,by decide,by decide +kernel,by decide +kernel,?_⟩
  intro t
  rw [←cached27_eq]
  by_cases h : t.val < 35
  · exact audit27A ⟨t.val,h⟩
  by_cases h' : t.val < 70
  · have he := audit27B ⟨t.val-35,by omega⟩
    dsimp only at he
    rw [Nat.sub_add_cancel (by omega : 35 ≤ t.val)] at he
    exact he
  have he := audit27C ⟨t.val-70,by omega⟩
  dsimp only at he
  rw [Nat.sub_add_cancel (by omega : 70 ≤ t.val)] at he
  exact he
end SignedReflection.Reciprocal.Micro.Joint.Multi.Tight
namespace ChenLoghat
def bounds27 (i : ℕ) : ℕ := [200391, 204092, 207823, 211587, 215385, 219219, 223087, 226987, 230919, 234880, 238868, 242883, 246921, 250982, 255066, 259171][i]?.getD 0
end ChenLoghat
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Multi.Tight
open Ext (Slice Rounding bin_start bill)
open SpectralChen.Intervals.Rows
open Real Finset SpectralChen.Intervals.Rows.Ordered
variable {a : Grid} {b : Slice} {i N r q y j n w v H : ℕ}
structure Packet (a : Grid) (b : Slice) (j n w v H : ℕ) : Prop where
  zlow : 180 ≤ 4*b.z
  start : Rounding (4*b.y) j = true
  align : a.y = 4*b.y
  lim : b.clock 15 - 4*b.z - 2*a.y + 1 ≤ n
  high : b.clock 15 ≤ a.top+4*b.z+a.y+18
  qhi : b.clock 15 ≤ 2*a.y+834
  sieve : Sieve a w n H
  checked : Fine.Verified (b.base+1) w v
variable (h : Packet a b j n w v H)
include h
lemma Packet.short (hq : q ∈ (b.trim i).short N) :
    q.Prime ∧ 4*b.z ≤ bin q ∧ bin q < b.clock i - 2*a.y := by
  obtain ⟨hb,hp,hz,-⟩ := mem_filter.mp hq
  have hu := Nat.floor_le (exp_pos ((b.trim i).b-2*(b.trim i).Y)).le
  have hx := (log_le_iff_le_exp (show (0:ℝ) < q by exact_mod_cast hp.pos)).mpr
    ((show (q:ℝ) ≤ (b.trim i).Q by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hb)).trans hu)
  have hw := (lt_log_iff_exp_lt (show (0:ℝ) < q by exact_mod_cast hp.pos)).mpr hz
  obtain ⟨ha,hb'⟩ := bin_log hp
  have he := b.clock_eq i
  dsimp [Ext.Slice.trim] at hw hx
  have hs : 4*b.z < bin q+1 := by exact_mod_cast (show 4*(b.z:ℝ) < bin q+1 by linarith)
  have ht : bin q+2*a.y < b.clock i := by
    rw [h.align]
    exact_mod_cast (show (bin q:ℝ)+2*(4*(b.y:ℝ)) < b.clock i by linarith)
  exact ⟨hp,by omega,by omega⟩
lemma Packet.long (hi : i < 16) (hr : r ∈ (b.trim i).long) :
    r.Prime ∧ a.y ≤ bin r ∧ bin r < a.top := by
  obtain ⟨_,hp,ha,hb⟩ := mem_filter.mp hr
  have hh : b.clock i ≤ a.top+4*b.z+a.y+18 :=
    le_trans (by unfold Ext.Slice.clock; omega) h.high
  rw [h.align] at hh
  have he := (Nat.cast_le (α:=ℝ)).mpr hh
  rw [←b.clock_eq] at he
  push_cast at he
  dsimp [Cell.U,Ext.Slice.trim] at ha hb
  refine ⟨hp,?_,?_⟩
  · rw [h.align]
    apply bin_start h.start hp
    push_cast
    linarith
  · exact_mod_cast (show (bin r:ℝ) < a.top by linarith [bin_log hp])
theorem Packet.frame (hi : i < 16) :
    Frame a (b.trim i) (4*b.z) (b.clock i) (b.base+1) n w v H := by
  have hm : b.clock i ≤ b.clock 15 := by unfold Ext.Slice.clock;omega
  refine ⟨h.zlow,fun hq => h.short hq,fun hr => h.long hi hr,hm.trans h.qhi,h.sieve,?_,h.checked⟩
  have := h.lim
  omega
omit h in
set_option maxHeartbeats 2600000 in
theorem Packet.reflection {m A D : ℕ} (hhp' : Packet a b j n w v H)
    (hn : 4 ≤ N) (hi : i < 16) (hd : 0 < D) (hb : bill b i H m A D)
    (hv : ((A:ℝ)/D) * ((score N:ℝ)/15) ≤ loss N * V N (exp (b.z/16)))
    (hl : (b.base:ℝ)+(i:ℝ)/16 ≤ log N)
    (hu : log N ≤ (b.base:ℝ)+((i:ℝ)+1)/16) :
    (∑ p ∈ SpectralChen.Intervals.Rows.rows .first N (exp (b.z/16)), ChenLoghat.weight N p * triples (exp (b.y/16)) (N-p) / 2) ≤
      ((m:ℝ)/1000000) * B .first N (exp (b.z/16)) := by
  have hh : Within N (b.clock i) := by
    constructor
    · rw [←b.clock_eq]
      dsimp [Ext.Slice.cell]
      linarith
    · rw [←b.clock_eq]
      dsimp [Ext.Slice.cell]
      linarith
    · omega
  have hc : (b.cell i).b ≤ (↑(b.base+1:ℕ):ℝ) := by
    dsimp [Ext.Slice.cell]
    push_cast
    linarith [show (i:ℝ) ≤ 15 by exact_mod_cast (by omega : i ≤ 15)]
  have hbase : (22:ℝ) ≤ b.base := by exact_mod_cast b.lo
  have hn' := size52 hn (by linarith [Nat.cast_nonneg (α:=ℝ) i])
  have hf := (thirteenTest (b.cell i) (by have := b.lo; omega : 22 ≤ b.base+1) hn' hc hu).trans
    (clip_charge (b:=b) (i:=i) hh.pos hu)
  refine le_of_mul_le_mul_left ?_ (loss_pos N)
  refine le_trans (mul_le_mul_of_nonneg_left hf (loss_pos N).le) ?_
  rw [mul_left_comm (loss N) ((b.cell i).b/4)]
  have hhp := (b.cell i).bpos
  refine (mul_le_mul_of_nonneg_left ((hhp'.frame hi).net hh) (by positivity)).trans ?_
  have h₁ := mul_le_mul_of_nonneg_left (Ext.price hd hb)
    (by positivity : (0:ℝ) ≤ (N:ℝ) * ((score N:ℝ)/15))
  have h₂ := mul_le_mul_of_nonneg_left hv
    (by positivity : (0:ℝ) ≤ ((m:ℝ)/1000000)*(N:ℝ)/6)
  change _ ≤ loss N * (((m:ℝ)/1000000)*((N:ℝ)*V N (exp (b.z/16))/6))
  rw [hhp'.align]
  linarith only [h₁,h₂]
end SignedReflection.Reciprocal.Micro.Joint.Multi.Tight
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Multi.Tight
def b27 : Ext.Slice := ⟨26,45,138,by decide,by decide⟩
theorem packet27 : Packet d27 b27 5569 445 fee27 coeff27 J552 := by
  exact ⟨by decide,by decide +kernel,by decide,by decide,by decide,by decide,sieve552,verified27⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 32768 in
theorem paid27 : ∀ i : Fin 16, Ext.bill b27 i.val J552 (ChenLoghat.bounds27 i.val) 33 128 := by
  unfold Ext.bill
  decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Multi.Tight
namespace ChenLoghat
open Real SpectralChen.Intervals.Rows SignedReflection.Reciprocal.Micro
open SignedReflection.Reciprocal.Micro.Joint SignedReflection.Reciprocal.Micro.Joint.Multi.Tight
theorem reflected27 {N i : ℕ} (hn : 4 ≤ N) (hi : i < 16)
    (hl : 26+(i:ℝ)/16 ≤ log N) (hu : log N ≤ 26+((i:ℝ)+1)/16) :
    (∑ p ∈ SpectralChen.Intervals.Rows.rows .first N (exp (45/16)), ChenLoghat.weight N p * triples (exp (138/16)) (N-p) / 2) ≤
      ((bounds27 i:ℝ)/1000000) * B .first N (exp (45/16)) := by
  have hv : ((↑(33:ℕ):ℝ)/(↑(128:ℕ):ℝ))*((score N:ℝ)/15) ≤
      Multi.loss N * V N (exp ((b27.z:ℝ)/16)) := by
    have hx := Multi.v45 N
    norm_num [b27] at hx ⊢
    exact hx
  have hh := packet27.reflection hn hi (by decide) (paid27 ⟨i,hi⟩) hv
  dsimp [b27] at hh
  exact hh hl hu
end ChenLoghat
end
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Multi.Third
set_option maxHeartbeats 1800000 in
theorem receipt28 : Receipt plan28 fee28 := by
  refine ⟨verified28,cap28,?_⟩
  intro u t
  change pays u.val t.val = true
  have hu := u.isLt
  generalize u.val = z at hu ⊢
  interval_cases z
  · exact check17p0 t
  · exact check17p1 t
  · exact check17p2 t
  · exact check17p3 t
  · exact check17p4 t
  · exact check17p5 t
  · exact check17p6 t
  · exact check17p7 t
  · exact check17p8 t
  · exact check17p9 t
  · exact check17p10 t
  · exact check17p11 t
  · exact check17p12 t
  · exact check17p13 t
  · exact check17p14 t
  · exact check17p15 t
end SignedReflection.Reciprocal.Micro.Joint.Multi.Third
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Multi.Third
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
def hull28 (t : ℕ) :=
  if t < 21 then expand28 (block28p0 (t-0)) 512 else
  if t < 42 then expand28 (block28p1 (t-21)) 512 else
  if t < 63 then expand28 (block28p2 (t-42)) 512 else
  if t < 84 then expand28 (block28p3 (t-63)) 512 else
  if t < 105 then expand28 (block28p4 (t-84)) 512 else
  0
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
lemma hull28_eq (t : ℕ) (ht : t < 105) : hull28 t = planned plan28 fee28 t := by
  unfold hull28
  split
  · have he := block28p0_eq ⟨t-0,by omega⟩
    dsimp only at he
    rw [Nat.sub_add_cancel (by omega : 0 ≤ t)] at he
    exact he.symm
  split
  · have he := block28p1_eq ⟨t-21,by omega⟩
    dsimp only at he
    rw [Nat.sub_add_cancel (by omega : 21 ≤ t)] at he
    exact he.symm
  split
  · have he := block28p2_eq ⟨t-42,by omega⟩
    dsimp only at he
    rw [Nat.sub_add_cancel (by omega : 42 ≤ t)] at he
    exact he.symm
  split
  · have he := block28p3_eq ⟨t-63,by omega⟩
    dsimp only at he
    rw [Nat.sub_add_cancel (by omega : 63 ≤ t)] at he
    exact he.symm
  · have he := block28p4_eq ⟨t-84,by omega⟩
    dsimp only at he
    rw [Nat.sub_add_cancel (by omega : 84 ≤ t)] at he
    exact he.symm
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
def cached28 (t : ℕ) :=
  vec 1 (fun j => Ext.stripAt plan28.toData j * Cmp.clip plan28.width
    (remember 105 hull28 (turn t j))) 105
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
lemma cached28_eq (t : ℕ) : cached28 t = joint plan28 fee28 t := by
  unfold cached28 joint jointAtom
  simp only [remember_eq _ _ _ (turn_lt _ _),hull28_eq _ (turn_lt _ _)]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
def covers28 (t : ℕ) := Cmp.below 461 (cached28 t * 15) (J572 * score t)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem audit28A : ∀ t : Fin 35, covers28 t.val = true := by decide +kernel
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem audit28B : ∀ t : Fin 35, covers28 (t.val+35) = true := by decide +kernel
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem audit28C : ∀ t : Fin 35, covers28 (t.val+70) = true := by decide +kernel
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem sieve572 : Sieve plan28 fee28 461 J572 := by
  refine ⟨receipt28,by decide,by decide +kernel,by decide +kernel,?_⟩
  intro t
  rw [←cached28_eq]
  by_cases h : t.val < 35
  · exact audit28A ⟨t.val,h⟩
  by_cases h' : t.val < 70
  · have he := audit28B ⟨t.val-35,by omega⟩
    dsimp only at he
    rw [Nat.sub_add_cancel (by omega : 35 ≤ t.val)] at he
    exact he
  have he := audit28C ⟨t.val-70,by omega⟩
  dsimp only at he
  rw [Nat.sub_add_cancel (by omega : 70 ≤ t.val)] at he
  exact he
end SignedReflection.Reciprocal.Micro.Joint.Multi.Third
namespace ChenLoghat
def bounds28 (i : ℕ) : ℕ := [202675, 206428, 210212, 214026, 217870, 221741, 225640, 229567, 233522, 237503, 241510, 245542, 249597, 253676, 257779, 261908][i]?.getD 0
end ChenLoghat
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Multi.Third
open Finset Real SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
variable {N a q r p : ℕ}
def loss17 (N : ℕ) : ℝ := if 17 ∣ N then 15/16 else 1
theorem loss17_pos (N : ℕ) : 0 < loss17 N := by unfold loss17; split <;> norm_num
def pass17 (N a : ℕ) := Multi.pass13 N a && decide (N % 17 ≠ a % 17)
def test17 (N a : ℕ) : ℝ := if pass17 N a then 1 else 0
lemma prime17 (hp : p.Prime) (hb : 188 ≤ bin p) : 17 < p := by
  by_contra! hn
  have hh := (bin_log hp).1
  have h₁ := log_le_log (by exact_mod_cast hp.pos : 0 < (p:ℝ))
    (by exact_mod_cast hn : (p:ℝ) ≤ 17)
  have h₂ : log 17 ≤ 2.9375 := by
    apply (log_le_iff_le_exp (by norm_num)).mpr
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 2.9375) 8)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  linarith [show (188:ℝ) ≤ bin p by exact_mod_cast hb]
lemma one_missing : ∀ v a : Fin 17, v.val ≠ 0 → a.val ≠ 0 →
    ∃ u : Fin 16, v.val = (a.val * (u.val+1))  %  17 := by decide +kernel
lemma fifteen_present : ∀ a : Fin 17, 15 ≤ vec 1
    (fun u => if a.val ≠ u+1 then 1 else 0) 16 := by decide +kernel
set_option maxHeartbeats 1800000 in
lemma loss17_bound (ha : ¬17 ∣ a)
    (s : Finset ℕ) (hs : ∀ p ∈ s, N % 17 ≠ (a*p) % 17)
    (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) {U : ℝ}
    (hu : ∀ u < 16, ∑ p ∈ s.filter (fun p => p % 17 ≠ u+1), f p ≤ U) :
    loss17 N * (∑ p ∈ s, f p) ≤ U := by
  by_cases h : 17 ∣ N
  · have hh := sum_le_sum (s:=range 16) (fun u hu' => hu u (mem_range.mp hu'))
    simp only [sum_filter,sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat] at hh
    rw [sum_comm] at hh
    have he : 15 * (∑ p ∈ s, f p) ≤ 16*U := by
      refine le_trans ?_ hh
      rw [mul_sum]
      refine sum_le_sum fun p _ => ?_
      have ht := fifteen_present ⟨p % 17,Nat.mod_lt _ (by decide)⟩
      rw [vec_one] at ht
      have hh' := (Nat.cast_le (α:=ℝ)).mpr ht
      simp only [Nat.cast_ofNat,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] at hh'
      have hh'' := mul_le_mul_of_nonneg_right hh' (hf p)
      simpa only [sum_mul,ite_mul,one_mul,zero_mul] using hh''
    rw [loss17,ite_eq_left h]
    linarith only [he]
  obtain ⟨u,he⟩ := one_missing ⟨N % 17,Nat.mod_lt _ (by decide)⟩
    ⟨a % 17,Nat.mod_lt _ (by decide)⟩ (fun h' => h (Nat.dvd_of_mod_eq_zero h'))
    (fun h' => ha (Nat.dvd_of_mod_eq_zero h'))
  have ht : s.filter (fun p => p % 17 ≠ u.val+1) = s := by
    refine filter_true_of_mem fun p hp he' => hs p hp ?_
    rw [Nat.mul_mod a p,he']
    exact he
  rw [loss17,ite_eq_right h,one_mul,←ht]
  exact hu _ u.isLt
def loss (N : ℕ) : ℝ := Multi.loss N * loss17 N
theorem loss_pos (N : ℕ) : 0 < loss N := mul_pos (Multi.loss_pos _) (loss17_pos _)
set_option maxHeartbeats 1800000 in
lemma loss_bound (ha : ¬11 ∣ a) (hb : ¬13 ∣ a) (hc : ¬17 ∣ a)
    (s : Finset ℕ) (hs : ∀ p ∈ s, (N % 11 ≠ (a*p) % 11 ∧ N % 13 ≠ (a*p) % 13) ∧ N % 17 ≠ (a*p) % 17)
    (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) {U : ℝ}
    (hu : ∀ u < 120, ∀ v < 16, ∑ p ∈ s.filter (fun p => ¬banned u p ∧ p % 17 ≠ v+1), f p ≤ U) :
    loss N * (∑ p ∈ s, f p) ≤ U := by
  rw [loss,mul_assoc,mul_sum]
  refine Multi.loss_bound ha hb s (fun p hp => (hs p hp).1) (fun p => loss17 N * f p)
    (fun p => mul_nonneg (loss17_pos N).le (hf p)) ?_
  intro u hu'
  rw [←mul_sum]
  refine loss17_bound hc _ (fun p hp => (hs p (mem_filter.mp hp).1).2) f hf ?_
  intro v hv
  rw [filter_filter]
  exact hu u hu' v hv
theorem target17 (c : Cell) (N : ℕ) : c.Target N 17 (test17 N) := by
  intro p hp h hpos
  have hn := (mem_rows.mp hp).1
  have h₁ : 17 < p := by exact_mod_cast h
  have ht : Multi.pass13 N (N-p) = true := by
    have he := Multi.target13 c N p hp (by linarith : (13:ℝ) < p) hpos
    by_contra hf
    simp [Multi.test13,hf] at he
  have hv : N % 17 ≠ (N-p) % 17 := by
    intro he
    have hd := (Nat.modEq_iff_dvd' (Nat.sub_le N p)).mp (show N-p ≡ N [MOD 17] from he.symm)
    rw [Nat.sub_sub_self hn.le] at hd
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 17) (mem_rows.mp hp).2.1).mp hd
    omega
  simp [test17,pass17,ht,hv]
theorem seventeenTest (c : Cell) {C : ℕ} (hC : 22 ≤ C) (hn : 68 ≤ N) (hu : c.b ≤ C) (hl : log N ≤ c.b) :
    Cell.hTripleWeight N c.z c.y ≤ c.qL C N (test17 N) := by
  have hF : ∀ u, 0 ≤ test17 N u := fun u => by unfold test17; split <;> norm_num
  refine le_trans ?_ (c.qSum_mass hC hF N)
  apply sum_le_sum
  intro t h
  by_cases hs : ChenLoghat.weight N t = 0
  · rw [hs,zero_mul,zero_div]
    exact mul_nonneg (c.qMass_nonneg hC _ _) (hF _)
  rcases Nat.eq_zero_or_pos (triples c.y (N-t)) with he|hp
  · rw [he,Nat.cast_zero,mul_zero,zero_div]
    exact mul_nonneg (c.qMass_nonneg hC _ _) (hF _)
  have ht : (17:ℝ) < t := by
    exact_mod_cast (show 17 < t by have := (ChenLoghat.weight_support hs).1; omega)
  rw [target17 c N t h ht hp,mul_one]
  exact c.qCharge_le hC (by omega) hu hl h
end SignedReflection.Reciprocal.Micro.Joint.Multi.Third
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Multi.Third
open Eleven (prime11)
open Real Finset SpectralChen.Intervals.Rows.Ordered
variable {a : Plan} {z d j w v n H N q r s C : ℕ} {c : Cell}
structure Frame (a : Plan) (c : Cell) (z d C n w v H : ℕ) : Prop where
  zlow : 188 ≤ z
  short_spec : ∀ {N q : ℕ}, q ∈ c.short N → q.Prime ∧ z ≤ bin q ∧ bin q < d-2*a.y
  long_spec : ∀ {r : ℕ}, r ∈ c.long → r.Prime ∧ a.y ≤ bin r ∧ bin r < a.top
  qhi : d ≤ 2*a.y+834
  sieve : Sieve a w n H
  lim : d-z-2*a.y+1 ≤ n
  checked : Fine.Verified C w v
variable (h : Frame a c z d C n w v H)
include h
set_option maxHeartbeats 5000000 in
theorem Frame.pair (hh : Within N d) (hq : q ∈ c.short N) (hr : r ∈ c.long) :
    loss N * (∑ s ∈ c.long, Sharp.kernel C (arg N q r s) * test17 N (q*r*s)) ≤
      (N:ℝ)/q*((Cmp.unit:ℝ)/E^2) *
        (1/(r:ℝ) * Cmp.lane (planned a w (turn (turn N q) (cls r)))
          (d-bin q-2*a.y-(bin r-a.y))) := by
  obtain ⟨hq,hz,-⟩ := h.short_spec hq
  obtain ⟨hr,hy,-⟩ := h.long_spec hr
  have hlo := h.sieve.sound.base.base.lo
  have ht := (turn_spec N q r hq (prime_seven hq (by have := h.zlow; omega))
    hr (prime_seven hr (by omega))).2
  obtain ⟨e,he,b,hb₀,he'⟩ := Tight.fine_shift hh hq hr
  let k := d-bin q-2*a.y-(bin r-a.y)
  let t := turn N (q*r)
  let A := c.long.filter (fun s => pass17 N (q*r*s))
  have ha (s : ℕ) (hs : s ∈ A) : s.Prime ∧ a.y ≤ bin s ∧ bin s < a.top ∧ pass t (cls s) := by
    obtain ⟨hs,hs'⟩ := mem_filter.mp hs
    obtain ⟨hp,hb,hb'⟩ := h.long_spec hs
    simp only [pass17,Multi.pass13,Eleven.pass11,Bool.and_eq_true] at hs'
    exact ⟨hp,hb,hb',ht s hs'.1.1.1⟩
  have hk : k < a.width := by have := h.sieve.len; have := h.lim; unfold k; omega
  have hmod : ¬11 ∣ q*r := by
    rw [(by decide : Nat.Prime 11).dvd_mul,not_or]
    refine ⟨fun hq' => ?_,fun hr' => ?_⟩
    · have hle := prime11 hq (by have := h.zlow; omega)
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) hq).mp hq'
      omega
    have hle := prime11 hr (by omega)
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) hr).mp hr'
    omega
  have hmod' : ¬13 ∣ q*r := by
    rw [(by decide : Nat.Prime 13).dvd_mul,not_or]
    refine ⟨fun hq' => ?_,fun hr' => ?_⟩
    · have hle := prime13 hq (by have := h.zlow; omega)
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 13) hq).mp hq'
      omega
    have hle := prime13 hr (by omega)
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 13) hr).mp hr'
    omega
  have hmod'' : ¬17 ∣ q*r := by
    rw [(by decide : Nat.Prime 17).dvd_mul,not_or]
    refine ⟨fun hq' => ?_,fun hr' => ?_⟩
    · have hle := prime17 hq (h.zlow.trans hz)
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 17) hq).mp hq'
      omega
    have hle := prime17 hr (by omega)
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 17) hr).mp hr'
    omega
  have hm₁ (e : ℕ) (he : e ≤ 6) : loss N * (∑ s ∈ A, 1/(s:ℝ) * (W w (k-e-(bin s-a.y)):ℝ)) ≤
      (Cmp.unit:ℝ) / E * Cmp.lane (planned a w t) k := by
    refine loss_bound hmod hmod' hmod'' A (fun _ hs => ?_) _ (by intro; positivity) ?_
    · have he' := (mem_filter.mp hs).2
      simp only [pass17,Multi.pass13,Eleven.pass11,Bool.and_eq_true,decide_eq_true_eq] at he'
      exact ⟨⟨he'.1.1.2,he'.1.2⟩,he'.2⟩
    intro u hu v' hv'
    refine h.sieve.inner hu hv' hk he _ ?_
    intro s hs
    obtain ⟨hs,hv⟩ := mem_filter.mp hs
    obtain ⟨hp,hb,hb',hm⟩ := ha s hs
    exact ⟨hp,hb,hb',hm,hv⟩
  let θ : ℝ := b / 15
  have ht₀ : 0 ≤ θ := by unfold θ; positivity
  have ht₁ : 0 ≤ 1-θ := by
    unfold θ
    linarith [show (b:ℝ) ≤ 15 by exact_mod_cast (by omega : b ≤ 15)]
  have hm : loss N * (∑ s ∈ A, 1/(s:ℝ) * ((1-θ)*(W w (k-e-(bin s-a.y)):ℝ) +
      θ*(W w (k-(e+1)-(bin s-a.y)):ℝ))) ≤
      (Cmp.unit:ℝ) / E * Cmp.lane (planned a w t) k := by
    have hp := add_le_add (mul_le_mul_of_nonneg_left (hm₁ e (by omega)) ht₁)
      (mul_le_mul_of_nonneg_left (hm₁ (e+1) (by omega)) ht₀)
    simp only [mul_sum] at hp ⊢
    rw [← sum_add_distrib] at hp
    refine le_trans (le_of_eq ?_) (hp.trans_eq (by ring))
    exact sum_congr rfl fun s _ => by ring
  rw [← turn_mul]
  have hp : ∀ s, Sharp.kernel C (arg N q r s) * test17 N (q*r*s) =
      if pass17 N (q*r*s) then Sharp.kernel C (arg N q r s) else 0 := by
    intro s
    simp only [test17,mul_ite,mul_one,mul_zero]
  simp_rw [hp]
  rw [← sum_filter]
  have hn := hh.pos
  have hq' := hq.pos
  have hr' := hr.pos
  have hE := E_pos
  have hm' := mul_le_mul_of_nonneg_left hm
    (show (0:ℝ) ≤ (N:ℝ)/q/r/E by positivity)
  refine le_trans ?_ (hm'.trans_eq (by unfold k; ring))
  rw [mul_left_comm _ (loss N)]
  apply mul_le_mul_of_nonneg_left _ (loss_pos _).le
  rw [mul_sum]
  refine sum_le_sum fun s hs => ?_
  obtain ⟨hs,hb,-⟩ := ha s hs
  have hh := h.checked.win (by unfold arg; have := hs.pos; positivity) hb₀
    (he' s hs).1 (he' s hs).2
  rw [show d-(bin q+bin r+bin s+e) = k-e-(bin s-a.y) by unfold k; omega,
    show k-e-(bin s-a.y)-1 = k-(e+1)-(bin s-a.y) by omega] at hh
  unfold θ
  have hs' := hs.pos
  rw [arg,Nat.cast_mul,Nat.cast_mul] at hh
  field_simp at hh ⊢
  rw [arg,Nat.cast_mul,Nat.cast_mul]
  linarith only [hh]
set_option maxHeartbeats 1800000 in
theorem Frame.short (hh : Within N d) (hq : q ∈ c.short N) :
    loss N * (∑ r ∈ c.long, ∑ s ∈ c.long, Sharp.kernel C (arg N q r s) * test17 N (q*r*s)) ≤
      ((N:ℝ) * ((Cmp.unit:ℝ)/E^4) * ((score N:ℝ)/15)) *
        ((E:ℝ)/q * atN R H (d-z-2*a.y-(bin q-z))) := by
  obtain ⟨hp,hz,-⟩ := h.short_spec hq
  have he : d-z-2*a.y-(bin q-z) = d-bin q-2*a.y := by omega
  have hk : d-bin q-2*a.y < n := by have := h.lim; omega
  have hm := h.sieve.outer (turn_lt N q) hk c.long (fun _ hr => h.long_spec hr)
  rw [turn_score N hp (prime_seven hp (by have := h.zlow; omega))] at hm
  rw [mul_sum]
  refine le_trans (sum_le_sum fun _ hr => h.pair hh hq hr) ?_
  rw [←mul_sum,he]
  have hE := E_pos
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq ?_
  have := hp.pos
  field_simp
set_option maxHeartbeats 1800000 in
theorem Frame.net (hh : Within N d) :
    loss N * (∑ q ∈ c.short N, ∑ r ∈ c.long, ∑ s ∈ c.long, Sharp.kernel C (arg N q r s) * test17 N (q*r*s)) ≤
      ((N:ℝ) * ((Cmp.unit:ℝ)/E^4) * ((score N:ℝ)/15)) * Sharp.total z (d-z-2*a.y+1) H := by
  have hz := h.zlow
  have hhi := h.qhi
  have hs : Above (c.short N) z := fun q hq => ⟨(h.short_spec hq).1,(h.short_spec hq).2.1⟩
  have ht : ∀ q ∈ c.short N, bin q-z < d-z-2*a.y+1-1 := by
    intro q hq
    obtain ⟨_,hp,hu⟩ := h.short_spec hq
    omega
  have ham := mass_fiber hs ht 1 (fun i => (atN R H (d-z-2*a.y-i):ℝ))
  simp only [feeAt,ite_self,Nat.cast_one,mul_one,one_mul] at ham
  rw [mul_sum]
  refine le_trans (sum_le_sum fun _ hq => h.short hh hq) ?_
  rw [←mul_sum,ham,Sharp.total,vec_one,Nat.cast_sum]
  have he := E_pos
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (by positivity)
  rw [Nat.cast_mul,Nat.add_sub_cancel]
  exact mul_le_mul_of_nonneg_right
    (mass_bound (by omega) (by have := mem_range.mp hi; omega) hs) (by positivity)
end SignedReflection.Reciprocal.Micro.Joint.Multi.Third
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Multi.Third
open Ext (Slice Rounding bin_start bill)
open SpectralChen.Intervals.Rows
open Real Finset SpectralChen.Intervals.Rows.Ordered
variable {a : Plan} {b : Slice} {i N r q y j n w v H : ℕ}
open SpectralChen.Intervals.Rows.Quadratic.Mark (log_lower)
set_option maxHeartbeats 2500000 in
theorem v47 (N : ℕ) :
    0.24169921875 * ((score N:ℝ)/15) ≤ loss N * V N (exp (47/16)) := by
  have hh : exp (47 / (16:ℝ)) < (19:ℕ) := by
    rw [← lt_log_iff_exp_lt (by positivity)]
    have h := log_lower (by norm_num : (0:ℝ)<19) 136
    norm_num at h ⊢
    linarith only [h]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Eleven.v_subset11 (N:=N) hh {3,5,7,11,13,17}
    (by simp) (by decide)) (loss_pos N).le)
  norm_num [prod_insert,score,loss,Multi.loss,Eleven.loss,Multi.loss13,loss17,Nat.dvd_iff_mod_eq_zero]
  split_ifs <;> norm_num
lemma size68 (hn : 4 ≤ N) (ha : 22 ≤ log N) : 68 ≤ N := by
  by_contra! h
  have h₁ := log_le_log (by positivity : (0:ℝ) < N)
    (show (N:ℝ) ≤ 2^7 by exact_mod_cast (by omega : N ≤ 2^7))
  rw [log_pow] at h₁
  push_cast at h₁
  linarith only [h₁,ha,Real.log_two_lt_d9]
set_option maxHeartbeats 1800000 in
theorem clip_charge (hn : 0 < N) (hl : log N ≤ (b.cell i).b) :
    (b.cell i).qL (b.base+1) N (test17 N) ≤ (b.cell i).b / 4 *
      ∑ q ∈ (b.trim i).short N, ∑ r ∈ (b.trim i).long, ∑ s ∈ (b.trim i).long,
        Sharp.kernel (b.base+1) (arg N q r s) * test17 N (q*r*s) := by
  classical
  let K (a : Cell.Triple) := Sharp.kernel (b.base+1) ((Cell.prod a:ℝ)/N)
  let F (a : Cell.Triple) := K a * test17 N (Cell.prod a)
  let A := ((b.cell i).sample N).filter fun a => K a ≠ 0
  have hA : A ⊆ (b.trim i).sample N := by
    intro a ha
    obtain ⟨q,r,s⟩ := a
    simp only [A,Cell.sample,mem_filter,mem_product] at ha
    exact mem_product.mpr ⟨(Ext.Slice.clip_product hn hl ha.1.1 ha.1.2.1 ha.1.2.2 ha.2).1,
      mem_product.mpr (Ext.Slice.clip_product hn hl ha.1.1 ha.1.2.1 ha.1.2.2 ha.2).2⟩
  have he : ∑ a ∈ (b.cell i).sample N, F a ≤ ∑ a ∈ (b.trim i).sample N, F a := by
    rw [←sum_subset (show A ⊆ (b.cell i).sample N from filter_subset _ _)
      (show ∀ a ∈ (b.cell i).sample N, a ∉ A → F a = 0 by
        intro a ha h
        have hz : K a = 0 := by by_contra hf; exact h (mem_filter.mpr ⟨ha,hf⟩)
        exact show K a * _ = _ by rw [hz,zero_mul])]
    exact sum_le_sum_of_subset_of_nonneg hA (fun _ _ _ =>
      mul_nonneg (Sharp.kernel_nn (by have := b.lo; omega) _) (by unfold test17;split <;> norm_num))
  have hp := (b.cell i).bpos
  simpa only [Cell.qL,Cell.qDensity,Cell.sample,sum_product,Cell.prod,K,F,arg,mul_sum,mul_assoc]
    using (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ (b.cell i).b/4))
structure Packet (a : Plan) (b : Slice) (j n w v H : ℕ) : Prop where
  zlow : 188 ≤ 4*b.z
  start : Rounding (4*b.y) j = true
  align : a.y = 4*b.y
  lim : b.clock 15 - 4*b.z - 2*a.y + 1 ≤ n
  high : b.clock 15 ≤ a.top+4*b.z+a.y+18
  qhi : b.clock 15 ≤ 2*a.y+834
  sieve : Sieve a w n H
  checked : Fine.Verified (b.base+1) w v
variable (h : Packet a b j n w v H)
include h
lemma Packet.short (hq : q ∈ (b.trim i).short N) :
    q.Prime ∧ 4*b.z ≤ bin q ∧ bin q < b.clock i - 2*a.y := by
  obtain ⟨hb,hp,hz,-⟩ := mem_filter.mp hq
  have hu := Nat.floor_le (exp_pos ((b.trim i).b-2*(b.trim i).Y)).le
  have hx := (log_le_iff_le_exp (show (0:ℝ) < q by exact_mod_cast hp.pos)).mpr
    ((show (q:ℝ) ≤ (b.trim i).Q by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hb)).trans hu)
  have hw := (lt_log_iff_exp_lt (show (0:ℝ) < q by exact_mod_cast hp.pos)).mpr hz
  obtain ⟨ha,hb'⟩ := bin_log hp
  have he := b.clock_eq i
  dsimp [Ext.Slice.trim] at hw hx
  have hs : 4*b.z < bin q+1 := by exact_mod_cast (show 4*(b.z:ℝ) < bin q+1 by linarith)
  have ht : bin q+2*a.y < b.clock i := by
    rw [h.align]
    exact_mod_cast (show (bin q:ℝ)+2*(4*(b.y:ℝ)) < b.clock i by linarith)
  exact ⟨hp,by omega,by omega⟩
lemma Packet.long (hi : i < 16) (hr : r ∈ (b.trim i).long) :
    r.Prime ∧ a.y ≤ bin r ∧ bin r < a.top := by
  obtain ⟨_,hp,ha,hb⟩ := mem_filter.mp hr
  have hh : b.clock i ≤ a.top+4*b.z+a.y+18 :=
    le_trans (by unfold Ext.Slice.clock; omega) h.high
  rw [h.align] at hh
  have he := (Nat.cast_le (α:=ℝ)).mpr hh
  rw [←b.clock_eq] at he
  push_cast at he
  dsimp [Cell.U,Ext.Slice.trim] at ha hb
  refine ⟨hp,?_,?_⟩
  · rw [h.align]
    apply bin_start h.start hp
    push_cast
    linarith
  · exact_mod_cast (show (bin r:ℝ) < a.top by linarith [bin_log hp])
theorem Packet.frame (hi : i < 16) :
    Frame a (b.trim i) (4*b.z) (b.clock i) (b.base+1) n w v H := by
  have hm : b.clock i ≤ b.clock 15 := by unfold Ext.Slice.clock;omega
  refine ⟨h.zlow,fun hq => h.short hq,fun hr => h.long hi hr,hm.trans h.qhi,h.sieve,?_,h.checked⟩
  have := h.lim
  omega
omit h in
set_option maxHeartbeats 2600000 in
theorem Packet.reflection {m A D : ℕ} (hhp' : Packet a b j n w v H)
    (hn : 4 ≤ N) (hi : i < 16) (hd : 0 < D) (hb : bill b i H m A D)
    (hv : ((A:ℝ)/D) * ((score N:ℝ)/15) ≤ loss N * V N (exp (b.z/16)))
    (hl : (b.base:ℝ)+(i:ℝ)/16 ≤ log N)
    (hu : log N ≤ (b.base:ℝ)+((i:ℝ)+1)/16) :
    (∑ p ∈ SpectralChen.Intervals.Rows.rows .first N (exp (b.z/16)), ChenLoghat.weight N p * triples (exp (b.y/16)) (N-p) / 2) ≤
      ((m:ℝ)/1000000) * B .first N (exp (b.z/16)) := by
  have hh : Within N (b.clock i) := by
    constructor
    · rw [←b.clock_eq]
      dsimp [Ext.Slice.cell]
      linarith
    · rw [←b.clock_eq]
      dsimp [Ext.Slice.cell]
      linarith
    · omega
  have hc : (b.cell i).b ≤ (↑(b.base+1:ℕ):ℝ) := by
    dsimp [Ext.Slice.cell]
    push_cast
    linarith [show (i:ℝ) ≤ 15 by exact_mod_cast (by omega : i ≤ 15)]
  have hbase : (22:ℝ) ≤ b.base := by exact_mod_cast b.lo
  have hn' := size68 hn (by linarith [Nat.cast_nonneg (α:=ℝ) i])
  have hf := (seventeenTest (b.cell i) (by have := b.lo; omega : 22 ≤ b.base+1) hn' hc hu).trans
    (clip_charge (b:=b) (i:=i) hh.pos hu)
  refine le_of_mul_le_mul_left ?_ (loss_pos N)
  refine le_trans (mul_le_mul_of_nonneg_left hf (loss_pos N).le) ?_
  rw [mul_left_comm (loss N) ((b.cell i).b/4)]
  have hhp := (b.cell i).bpos
  refine (mul_le_mul_of_nonneg_left ((hhp'.frame hi).net hh) (by positivity)).trans ?_
  have h₁ := mul_le_mul_of_nonneg_left (Ext.price hd hb)
    (by positivity : (0:ℝ) ≤ (N:ℝ) * ((score N:ℝ)/15))
  have h₂ := mul_le_mul_of_nonneg_left hv
    (by positivity : (0:ℝ) ≤ ((m:ℝ)/1000000)*(N:ℝ)/6)
  change _ ≤ loss N * (((m:ℝ)/1000000)*((N:ℝ)*V N (exp (b.z/16))/6))
  rw [hhp'.align]
  linarith only [h₁,h₂]
end SignedReflection.Reciprocal.Micro.Joint.Multi.Third
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Multi.Third
def b28 : Ext.Slice := ⟨27,47,143,by decide,by decide⟩
theorem packet28 : Packet plan28 b28 7612 461 fee28 coeff28 J572 := by
  exact ⟨by decide,by decide +kernel,by decide,by decide,by decide,by decide,sieve572,priceVerified28⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 32768 in
theorem paid28 : ∀ i : Fin 16, Ext.bill b28 i.val J572 (ChenLoghat.bounds28 i.val) 495 2048 := by
  unfold Ext.bill
  decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Multi.Third
namespace ChenLoghat
open Real SpectralChen.Intervals.Rows SignedReflection.Reciprocal.Micro
open SignedReflection.Reciprocal.Micro.Joint SignedReflection.Reciprocal.Micro.Joint.Multi
open SignedReflection.Reciprocal.Micro.Joint.Multi.Third
theorem reflected28 {N i : ℕ} (hn : 4 ≤ N) (hi : i < 16)
    (hl : 27+(i:ℝ)/16 ≤ log N) (hu : log N ≤ 27+((i:ℝ)+1)/16) :
    (∑ p ∈ SpectralChen.Intervals.Rows.rows .first N (exp (47/16)), ChenLoghat.weight N p * triples (exp (143/16)) (N-p) / 2) ≤
      ((bounds28 i:ℝ)/1000000) * B .first N (exp (47/16)) := by
  have hv : ((↑(495:ℕ):ℝ)/(↑(2048:ℕ):ℝ))*((score N:ℝ)/15) ≤
      Third.loss N * V N (exp ((b28.z:ℝ)/16)) := by
    have hx := Third.v47 N
    norm_num [b28] at hx ⊢
    exact hx
  have hh := packet28.reflection hn hi (by decide) (paid28 ⟨i,hi⟩) hv
  dsimp [b28] at hh
  exact hh hl hu
end ChenLoghat
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq.Long.Ridge
open Real Finset SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
abbrev Permits (d : ℕ) : Prop :=
  Nat.Prime d ∧ 3 ≤ d ∧ d ≤ 41 ∧
    (∀ v a : Fin d, v.val ≠ 0 → a.val ≠ 0 →
      ∃ u : Fin (d-1), v.val = (a.val * (u.val+1))  %  d) ∧
    ∀ a : Fin d, d-2 ≤ vec 1 (fun u => if a.val ≠ u+1 then 1 else 0) (d-1)
abbrev Enabled (P : List ℕ) : Prop := P.Nodup ∧ ∀ d ∈ P, Permits d
variable {P : List ℕ} {d N q r : ℕ}
set_option maxHeartbeats 1800000 in
lemma prime_factor (hd : Permits d) (ha : ¬d ∣ r)
    (s : Finset ℕ) (hs : ∀ p ∈ s, N % d ≠ (q*r*p) % d)
    (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) {U : ℝ}
    (hu : ∀ u < d-1, ∑ p ∈ s.filter (fun p => p % d ≠ u+1), f p ≤ U) :
    factor d (N*q) * (∑ p ∈ s, f p) ≤ U := by
  have hd₀ := hd
  obtain ⟨hp,h₃,_,_,hn⟩ := hd₀
  by_cases h : d ∣ N*q
  · have hh := sum_le_sum (s:=range (d-1)) (fun u hu' => hu u (mem_range.mp hu'))
    simp only [sum_filter,sum_const,card_range,nsmul_eq_mul] at hh
    rw [sum_comm] at hh
    have he : (↑(d-2:ℕ):ℝ) * (∑ p ∈ s, f p) ≤ (↑(d-1:ℕ):ℝ)*U := by
      refine le_trans ?_ hh
      rw [mul_sum]
      refine sum_le_sum fun p _ => ?_
      have ht := hn ⟨p % d,Nat.mod_lt _ hp.pos⟩
      rw [vec_one] at ht
      have hh' := (Nat.cast_le (α:=ℝ)).mpr ht
      simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] at hh'
      have hh'' := mul_le_mul_of_nonneg_right hh' (hf p)
      simpa only [sum_mul,ite_mul,one_mul,zero_mul] using hh''
    have hpos : 0 < (↑(d-1:ℕ):ℝ) := by exact_mod_cast (show 0 < d-1 by omega)
    rw [factor,ite_eq_left ⟨h₃,h⟩,div_mul_eq_mul_div,div_le_iff₀ hpos,mul_comm U]
    exact he
  have h₁ : ¬d ∣ q := fun e => h (dvd_mul_of_dvd_right e _)
  have h₂ : ¬d ∣ N := fun e => h (dvd_mul_of_dvd_left e _)
  have h₄ : ¬ d ∣ q*r := fun e => (hp.dvd_mul.mp e).elim h₁ ha
  obtain ⟨u,he⟩ := hd.2.2.2.1 ⟨N % d,Nat.mod_lt _ hp.pos⟩
    ⟨(q*r) % d,Nat.mod_lt _ hp.pos⟩ (fun h' => h₂ (Nat.dvd_of_mod_eq_zero h'))
    (fun h' => h₄ (Nat.dvd_of_mod_eq_zero h'))
  have ht : s.filter (fun p => p % d ≠ u.val+1) = s := by
    refine filter_true_of_mem fun p hsp he' => hs p hsp ?_
    rw [Nat.mul_mod (q*r) p,he']
    exact he
  rw [factor,ite_eq_right (fun h' => h h'.2),one_mul,←ht]
  exact hu _ u.isLt
set_option maxHeartbeats 2900000 in
lemma prime_loss (hd : Enabled P) (ha : ∀ d ∈ P, ¬d ∣ r)
    (s : Finset ℕ) (hs : ∀ p ∈ s, ∀ d ∈ P, N % d ≠ (q*r*p) % d)
    (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) {U : ℝ}
    (hu : ∀ g : ℕ → ℕ, Good P g → ∑ p ∈ s.filter (Allowed P g), f p ≤ U) :
    loss P (N*q) * (∑ p ∈ s, f p) ≤ U := by
  induction P generalizing f with
  | nil =>
    have h := hu (fun _ => 0) (by simp [Good])
    simpa [loss,Allowed] using h
  | cons d l ih =>
    obtain ⟨hd,hm⟩ := hd
    obtain ⟨hne,hnd⟩ := List.nodup_cons.mp hd
    rw [loss,mul_assoc,mul_sum]
    refine ih ⟨hnd,fun r hr => hm r (List.mem_cons_of_mem _ hr)⟩
      (fun r hr => ha r (List.mem_cons_of_mem _ hr))
      (fun p hp r hr => hs p hp r (List.mem_cons_of_mem _ hr))
      (fun p => factor d (N*q) * f p) (fun p => mul_nonneg (factor_pos _ _).le (hf p)) ?_
    intro g hg
    rw [←mul_sum]
    refine prime_factor (hm d List.mem_cons_self) (ha d List.mem_cons_self) _
      (fun p hp => hs p (mem_filter.mp hp).1 d List.mem_cons_self) f hf ?_
    intro u hu'
    let g' : ℕ → ℕ := Function.update g d u
    have h₁ : g' d = u := Function.update_self _ _ _
    have h₂ : ∀ r ∈ l, g' r = g r :=
      fun r hr => Function.update_of_ne (show r ≠ d from fun e => hne (e ▸ hr)) _ _
    have hg' : Good (d::l) g' := by
      intro r hr
      rcases List.mem_cons.mp hr with rfl|hr
      · rwa [h₁]
      rw [h₂ _ hr]
      exact hg _ hr
    have hsub : (s.filter (Allowed l g)).filter (fun p => p % d ≠ u+1) ⊆
        s.filter (Allowed (d::l) g') := by
      intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      obtain ⟨hp,hp'⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨hp,?_⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl|hr
      · rwa [h₁]
      rw [h₂ _ hr]
      exact hp' _ hr
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hf p)).trans (hu g' hg')
open SpectralChen.Intervals.Rows
theorem target41 (hP : Enabled P) (c : Cell) (N : ℕ) : c.Target N 41 (tested P N) := by
  intro p hp h hpos
  have hn := (mem_rows.mp hp).1
  have h₁ : 41 < p := by exact_mod_cast h
  have ht : pass N (N-p) = true := by
    have he := target c N p hp (by linarith : (7:ℝ) < p) hpos
    by_contra hf
    simp [test,hf] at he
  have hv : ∀ d ∈ P, N % d ≠ (N-p) % d := by
    intro d hd he
    have ht := (Nat.modEq_iff_dvd' (Nat.sub_le N p)).mp (show N-p ≡ N [MOD d] from he.symm)
    rw [Nat.sub_sub_self hn.le] at ht
    have := (Nat.prime_dvd_prime_iff_eq (hP.2 d hd).1 (mem_rows.mp hp).2.1).mp ht
    have := (hP.2 d hd).2.2.1
    omega
  simp only [tested,passes,ht,decide_eq_true hv,Bool.and_self,ite_true]
theorem test41 (hP : Enabled P) (c : Cell) {C : ℕ} (hC : 22 ≤ C) (hn : 4 ≤ N) (hu : c.b ≤ C) (hl : log N ≤ c.b) :
    Cell.hTripleWeight N c.z c.y ≤ c.qL C N (tested P N) := by
  have hF : ∀ u, 0 ≤ tested P N u := fun u => by unfold tested; split <;> norm_num
  refine le_trans ?_ (c.qSum_mass hC hF N)
  apply sum_le_sum
  intro t h
  by_cases hs : ChenLoghat.weight N t = 0
  · rw [hs,zero_mul,zero_div]
    exact mul_nonneg (c.qMass_nonneg hC _ _) (hF _)
  rcases Nat.eq_zero_or_pos (triples c.y (N-t)) with he|hp
  · rw [he,Nat.cast_zero,mul_zero,zero_div]
    exact mul_nonneg (c.qMass_nonneg hC _ _) (hF _)
  have ht : (41:ℝ) < t := by
    exact_mod_cast (show 41 < t by have := (mem_rows.mp h).2.2.2.1 rfl; omega)
  rw [target41 hP c N t h ht hp,mul_one]
  exact c.qCharge_le hC (by omega) hu hl h
end SignedReflection.Reciprocal.Micro.Joint.Seq.Long.Ridge
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq.Long.Ridge
open Real Finset SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
variable {a : Plan} {z d w v n H H' N q r s C u : ℕ} {c : Cell}
variable {P F : ℕ → ℕ}
def location (p : ℕ) := if p = 37 then 231 else if p = 41 then 237 else idx p
structure Marked (mods : List ℕ) (z : ℕ) (marks : Finset ℕ) : Prop where
  cover : ∀ p ∈ mods, z ≤ bin p → p ∈ marks
  table : ∀ p ∈ marks, 3 ≤ p ∧ location p = bin p
structure Cut (a : Plan) (c : Cell) (z d C n w v H u : ℕ) (P : ℕ → ℕ) (marks : Finset ℕ) : Prop where
  zlow : 188 ≤ z
  zupper : z ≤ 256
  eligible : Enabled a.prior
  valid : Marked a.prior z marks
  short_spec : ∀ {N q : ℕ}, q ∈ c.short N → q.Prime ∧ z ≤ bin q ∧ bin q < d-2*a.y
  long_spec : ∀ {r : ℕ}, r ∈ c.long → r.Prime ∧ a.y ≤ bin r
  qhi : d ≤ 2*a.y+834
  sieve : Layer a u w n H P
  lim : d-z-2*a.y+1 ≤ n
  checked : Fine.Verified C w v
  start : 960 ≤ a.top
  order : a.y ≤ a.top
variable {marks : Finset ℕ} (h : Cut a c z d C n w v H u P marks)
include h
set_option maxHeartbeats 5000000 in
theorem Cut.pair (hh : Within N d) (hsl : (d:ℝ) ≤ 64*log N + u) (hq : q ∈ c.short N) (hr : r ∈ c.long) :
    loss a.prior (N*q) * (∑ s ∈ low a c, Sharp.kernel C (arg N q r s) * tested a.prior N (q*r*s)) ≤
      (N:ℝ)/q*((Cmp.unit:ℝ)/E^2) *
        (1/(r:ℝ) * Cmp.lane (P (turn (turn N q) (cls r)))
          (d-bin q-2*a.y-(bin r-a.y))) := by
  obtain ⟨hq,hz,-⟩ := h.short_spec hq
  obtain ⟨hr,hy⟩ := h.long_spec hr
  have hlo := h.sieve.start
  have ht := (turn_spec N q r hq (prime_seven hq (by have := h.zlow; omega))
    hr (prime_seven hr (by omega))).2
  obtain ⟨e,he,b,hb₀,he'⟩ := fine_shift hh hsl hq hr
  let k := d-bin q-2*a.y-(bin r-a.y)
  let t := turn N (q*r)
  let A := (low a c).filter (fun s => passes a.prior N (q*r*s))
  have ha (s : ℕ) (hs : s ∈ A) : s.Prime ∧ a.y ≤ bin s ∧ bin s < a.top ∧ pass t (cls s) := by
    obtain ⟨hs,hs'⟩ := mem_filter.mp hs
    obtain ⟨hs,hb'⟩ := mem_filter.mp hs
    obtain ⟨hp,hb⟩ := h.long_spec hs
    simp only [passes,Bool.and_eq_true] at hs'
    exact ⟨hp,hb,hb',ht s hs'.1⟩
  have hk : k < n := by have := h.lim; unfold k; omega
  have hr₁ : 41 < r := by
    have ht : (4:ℝ) < log r := by
      linarith only [(bin_log hr).1,
        show (256:ℝ) ≤ bin r by exact_mod_cast hlo.trans hy]
    have hh := (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 4) 6).trans_lt
      (lt_log_iff_exp_lt (by exact_mod_cast hr.pos : (0:ℝ) < r) |>.mp ht)
    norm_num [Finset.sum_range_succ,Nat.factorial] at hh
    exact_mod_cast (show (41:ℝ) < r by linarith)
  have hmod : ∀ d ∈ a.prior, ¬ d ∣ r := by
    intro m hm he
    have hp := (h.eligible.2 m hm).1
    have := (Nat.prime_dvd_prime_iff_eq hp hr).mp he
    have := (h.eligible.2 m hm).2.2.1
    omega
  have hm₁ (e : ℕ) (he : e ≤ u+2) : loss a.prior (N*q) * (∑ s ∈ A, 1/(s:ℝ) * (W w (k-e-(bin s-a.y)):ℝ)) ≤
      (Cmp.unit:ℝ) / E * Cmp.lane (P t) k := by
    refine prime_loss h.eligible hmod A (fun _ hs => ?_) _ (by intro; positivity) ?_
    · have he' := (mem_filter.mp hs).2
      simp only [passes,Bool.and_eq_true,decide_eq_true_eq] at he'
      exact he'.2
    intro g hg
    refine h.sieve.inner hg hk he _ ?_
    intro s hs
    obtain ⟨hs,hv⟩ := mem_filter.mp hs
    obtain ⟨hp,hb,hb',hm⟩ := ha s hs
    exact ⟨hp,hb,hb',hm,hv⟩
  let θ : ℝ := b / 15
  have ht₀ : 0 ≤ θ := by unfold θ; positivity
  have ht₁ : 0 ≤ 1-θ := by
    unfold θ
    linarith [show (b:ℝ) ≤ 15 by exact_mod_cast (by omega : b ≤ 15)]
  have hm : loss a.prior (N*q) * (∑ s ∈ A, 1/(s:ℝ) * ((1-θ)*(W w (k-e-(bin s-a.y)):ℝ) +
      θ*(W w (k-(e+1)-(bin s-a.y)):ℝ))) ≤
      (Cmp.unit:ℝ) / E * Cmp.lane (P t) k := by
    have hp := add_le_add (mul_le_mul_of_nonneg_left (hm₁ e (by omega)) ht₁)
      (mul_le_mul_of_nonneg_left (hm₁ (e+1) (by omega)) ht₀)
    simp only [mul_sum] at hp ⊢
    rw [← sum_add_distrib] at hp
    refine le_trans (le_of_eq ?_) (hp.trans_eq (by ring))
    exact sum_congr rfl fun s _ => by ring
  rw [← turn_mul]
  have hp : ∀ s, Sharp.kernel C (arg N q r s) * tested a.prior N (q*r*s) =
      if passes a.prior N (q*r*s) then Sharp.kernel C (arg N q r s) else 0 := by
    intro s
    simp only [tested,mul_ite,mul_one,mul_zero]
  simp_rw [hp]
  rw [← sum_filter]
  have hn := hh.pos
  have hq' := hq.pos
  have hr' := hr.pos
  have hE := E_pos
  have hm' := mul_le_mul_of_nonneg_left hm
    (show (0:ℝ) ≤ (N:ℝ)/q/r/E by positivity)
  refine le_trans ?_ (hm'.trans_eq (by unfold k; ring))
  rw [mul_left_comm _ (loss a.prior (N*q))]
  apply mul_le_mul_of_nonneg_left _ (loss_pos _ _).le
  rw [mul_sum]
  refine sum_le_sum fun s hs => ?_
  obtain ⟨hs,hb,-⟩ := ha s hs
  have hh := h.checked.win (by unfold arg; have := hs.pos; positivity) hb₀
    (he' s hs).1 (he' s hs).2
  rw [show d-(bin q+bin r+bin s+e) = k-e-(bin s-a.y) by unfold k; omega,
    show k-e-(bin s-a.y)-1 = k-(e+1)-(bin s-a.y) by omega] at hh
  unfold θ
  have hs' := hs.pos
  rw [arg,Nat.cast_mul,Nat.cast_mul] at hh
  field_simp at hh ⊢
  rw [arg,Nat.cast_mul,Nat.cast_mul]
  linarith only [hh]
set_option maxHeartbeats 1800000 in
theorem Cut.inside (hh : Within N d) (hsl : (d:ℝ) ≤ 64*log N + u) (hq : q ∈ c.short N) :
    loss a.prior (N*q) * (∑ r ∈ low a c, ∑ s ∈ low a c, Sharp.kernel C (arg N q r s) * tested a.prior N (q*r*s)) ≤
      ((N:ℝ) * ((Cmp.unit:ℝ)/E^4) * ((score N:ℝ)/15)) *
        ((E:ℝ)/q * atN R H (d-z-2*a.y-(bin q-z))) := by
  obtain ⟨hp,hz,-⟩ := h.short_spec hq
  have he : d-z-2*a.y-(bin q-z) = d-bin q-2*a.y := by omega
  have hk : d-bin q-2*a.y < n := by have := h.lim; omega
  have hm := h.sieve.outer (turn_lt N q) hk (low a c) (fun _ hr => by
    obtain ⟨hr,hl⟩ := mem_filter.mp hr
    obtain ⟨hp,hy⟩ := h.long_spec hr
    exact ⟨hp,hy,hl⟩)
  rw [turn_score N hp (prime_seven hp (by have := h.zlow; omega))] at hm
  rw [mul_sum]
  refine le_trans (sum_le_sum fun _ hr => h.pair hh hsl hq (mem_filter.mp hr).1) ?_
  rw [←mul_sum,he]
  have hE := E_pos
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq ?_
  have := hp.pos
  field_simp
end SignedReflection.Reciprocal.Micro.Joint.Seq.Long.Ridge
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq.Long.Ridge
open Real Finset SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
variable {mods : List ℕ} {d N q z : ℕ} {marks : Finset ℕ}
lemma shift_loss (hm : Enabled mods) (hp : q.Prime) (hn : ¬ q ∣ N) :
    loss mods (N*q) = loss mods N * (if q ∈ mods then factor q q else 1) := by
  induction mods with
  | nil => simp [loss]
  | cons p l ih =>
    obtain ⟨hd,hs⟩ := hm
    obtain ⟨hnp,hnd⟩ := List.nodup_cons.mp hd
    have h₁ := ih ⟨hnd, fun d h => hs d (List.mem_cons_of_mem _ h)⟩
    by_cases he : q = p
    · subst p
      have he : factor q (N*q) = factor q q := by simp [factor]
      have hf : factor q N = 1 := by simp [factor,hn]
      simp [loss,h₁,he,hf,hnp]
    · have hl := (hs p List.mem_cons_self).1
      have hh : ¬ p ∣ q := fun h => he ((Nat.prime_dvd_prime_iff_eq hl hp).mp h).symm
      have hg : factor p (N*q) = factor p N := by simp [factor,hl.dvd_mul,hh]
      simp only [loss,h₁,hg,List.mem_cons,he,false_or]
      ring
set_option maxHeartbeats 1500000 in
lemma with_toll (hm : Enabled mods) (hr : Marked mods z marks) (hp : q.Prime)
    (hz : z ≤ bin q) (hn : ¬ q ∣ N)
    {x A T : ℝ} (ha : 0 ≤ A) (ht : 0 ≤ T)
    (hx : loss mods (N*q) * x ≤ A * ((E:ℝ)/q * T)) :
    loss mods N * x ≤ A * ((E:ℝ)/q * T + if q ∈ marks then (toll q:ℝ)*T else 0) := by
  rw [shift_loss hm hp hn] at hx
  by_cases h : q ∈ mods
  · have hq := (hm.2 q h).2.1
    rw [ite_eq_left h,factor,ite_eq_left ⟨hq,dvd_refl q⟩] at hx
    rw [ite_eq_left (hr.cover _ h hz)]
    have hn₁ : 0 < q-2 := by omega
    have hn₂ : 0 < q-1 := by omega
    have he : (↑(q-1:ℕ):ℝ) = (↑(q-2:ℕ):ℝ)+1 := by
      exact_mod_cast (show q-1=q-2+1 by omega)
    have hf : (↑(q-2:ℕ):ℝ) / (↑(q-1:ℕ):ℝ) * (1 + 1/(↑(q-2:ℕ):ℝ)) = 1 := by
      field_simp
      linarith
    have ht' := mul_le_mul_of_nonneg_right (toll_le hq) ht
    calc
      _ = loss mods N * ((↑(q-2:ℕ):ℝ)/(↑(q-1:ℕ):ℝ)) * x * (1+1/(↑(q-2:ℕ):ℝ)) := by
        conv_lhs => rw [←mul_one (loss mods N*x),←hf]
        ring
      _ ≤ A * ((E:ℝ)/q * T) * (1+1/(↑(q-2:ℕ):ℝ)) :=
        mul_le_mul_of_nonneg_right hx (by positivity)
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left ht' ha]
  · rw [ite_eq_right h,mul_one] at hx
    exact hx.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (ite_nonneg (mul_nonneg (Nat.cast_nonneg _) ht) le_rfl)) ha)
def supplementary (marks : Finset ℕ) (d y H : ℕ) : ℕ :=
  ∑ p ∈ marks, toll p * atN R H (d-location p-2*y)
def marked (z d y H : ℕ) (marks : Finset ℕ) : ℕ :=
  Sharp.total z (d-z-2*y+1) H + supplementary marks d y H
set_option maxRecDepth 32768 in
theorem location37 : location 37 = bin 37 :=
  binMark (i:=231) (by decide) (by norm_num) (by norm_num)
set_option maxRecDepth 32768 in
theorem location41 : location 41 = bin 41 :=
  binMark (i:=237) (by decide) (by norm_num) (by norm_num)
set_option maxHeartbeats 180000000 in
theorem enabled41 : Enabled [41,37,31,29,23,19,17,13,11] := by decide +kernel
theorem match41 : Marked [41,37,31,29,23,19,17,13,11] 212 {29,31,37,41} := by
  constructor
  · intro p hp hz
    rcases List.mem_cons.mp hp with hp|hp
    · simp [hp]
    rcases List.mem_cons.mp hp with hp|hp
    · simp [hp]
    have h := matched31x.cover _ hp hz
    simp at h
    rcases h with h|h <;> simp [h]
  intro p hp
  simp only [mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl
  · exact ⟨by decide,idx29⟩
  · exact ⟨by decide,idx31⟩
  · exact ⟨by decide,location37⟩
  · exact ⟨by decide,location41⟩
open ChenLoghat (inactiveMark)
set_option maxHeartbeats 12000000 in
theorem credit41 (N : ℕ) : Credit [41,37,31,29,23,19,17,13,11] 53 1785 8192 {29,31,37,41} N := by
  intro m hm
  have h₁ := v53 N
  have h₂ : (m:ℝ) ≤ 375000 := by exact_mod_cast hm
  have h₃ : (m:ℝ)/1000000 ≤ ((m:ℝ)/1000000 + inactiveMark N {29,31,37,41}/2) *
      factor 29 N * factor 31 N * factor 37 N * factor 41 N := by
    by_cases h : 29 ∣ N <;> by_cases h' : 31 ∣ N <;> by_cases h₄ : 37 ∣ N <;> by_cases h₅ : 41 ∣ N <;>
      norm_num [inactiveMark,factor,h,h',h₄,h₅] <;> linarith only [h₂]
  have h₄ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (m:ℝ)/1000000 by positivity)
  have h₅ := mul_le_mul_of_nonneg_right h₃ ((show (0:ℝ) ≤ (1785/8192:ℝ)*((score N:ℝ)/15) by positivity).trans h₁)
  rw [loss,loss,loss,loss]
  push_cast
  linarith only [h₄,h₅]
end SignedReflection.Reciprocal.Micro.Joint.Seq.Long.Ridge
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq.Long.Ridge
open Real Finset SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
variable {a : Plan} {z d w v n H H' N q r s C u : ℕ} {c : Cell}
variable {P F : ℕ → ℕ}
theorem difference (a : Plan) (c : Cell) (f : ℕ → ℕ → ℝ)
    (hs : ∀ r s, f r s = f s r) :
    (∑ r ∈ c.long, ∑ s ∈ c.long, f r s) -
      (∑ r ∈ high a c, ∑ s ∈ high a c, f r s) =
      (∑ r ∈ low a c, ∑ s ∈ low a c, f r s) +
        2*(∑ r ∈ high a c, ∑ s ∈ low a c, f r s) := by
  have he : (∑ r ∈ low a c, ∑ s ∈ high a c, f r s) =
      ∑ r ∈ high a c, ∑ s ∈ low a c, f r s := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => hs _ _
  simp_rw [sum_split a c, sum_add_distrib, he]
  ring
variable {marks : Finset ℕ} (h : Cut a c z d C n w v H u P marks)
include h
set_option maxHeartbeats 1800000 in
lemma Cut.gain_high (G : GRH) (hk₀ : 976 ≤ a.top) (ht : GainTail a n H H' P F)
    (hq : q ∈ c.short N) {k : ℕ} (hk : k < n) :
    (∑ r ∈ high a c, 1/(r:ℝ) * (Cmp.lane (P (turn (turn N q) (cls r))) (k-(bin r-a.y)):ℝ)) ≤
      1/(E:ℝ) * ((score N:ℝ)/15 * gainPrice a.top F (k-(a.top-a.y))) := by
  let j := k-(a.top-a.y)
  have hs : Above (high a c) a.top := fun r hr =>
    ⟨(h.long_spec (mem_filter.mp hr).1).1,le_of_not_gt (mem_filter.mp hr).2⟩
  have hb := gain_weighted G hs hk₀ F ht.zero j
  have hE := E_pos
  have htp : (0:ℝ) ≤ (score N:ℝ)/15 := by positivity
  have hc := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb htp)
    (show (0:ℝ) ≤ 1/E by positivity)
  refine le_trans ?_ hc
  rw [mul_sum,mul_sum]
  obtain ⟨hp,hz,-⟩ := h.short_spec hq
  refine sum_le_sum fun r hr => ?_
  obtain ⟨hp',hl⟩ := hs r hr
  have hg : 7 < r := prime_seven hp' (by have := h.start;omega)
  have hq' : 7 < q := prime_seven hp (by have := h.zlow;omega)
  have hm := ht.upper _ (turn_lt (turn N q) (cls r)) (k-(bin r-a.y)) (by omega)
  have he : turn (turn N q) (cls r) = turn (turn N q) r := by
    unfold turn cls
    conv_lhs => rw [Nat.mul_mod,←Nat.pow_mod]
    rw [←Nat.mul_mod]
  rw [he,turn_score _ hp' hg,turn_score _ hp hq',
    show k-(bin r-a.y)=j-(bin r-a.top) by have := h.order; unfold j;omega] at hm
  rw [he,show k-(bin r-a.y)=j-(bin r-a.top) by have := h.order; unfold j;omega]
  have h₁ : (Cmp.lane (P (turn (turn N q) r)) (j-(bin r-a.top)):ℝ)*15 ≤
      (F (j-(bin r-a.top)):ℝ)*score N := by exact_mod_cast hm
  have h₂ := hp'.pos
  field_simp
  linarith only [h₁]
set_option maxHeartbeats 1800000 in
theorem Cut.gain_outside (G : GRH) (hk₀ : 976 ≤ a.top) (ht : GainTail a n H H' P F)
    (hh : Within N d) (hsl : (d:ℝ) ≤ 64*log N + u) (hq : q ∈ c.short N) :
    loss a.prior (N*q) * (∑ r ∈ high a c, ∑ s ∈ low a c, Sharp.kernel C (arg N q r s) * tested a.prior N (q*r*s)) ≤
      ((N:ℝ) * ((Cmp.unit:ℝ)/E^4) * ((score N:ℝ)/15)) *
        ((E:ℝ)/q * gainPrice a.top F (d-bin q-2*a.y-(a.top-a.y))) := by
  obtain ⟨hp,hz,-⟩ := h.short_spec hq
  have hk : d-bin q-2*a.y < n := by have := h.lim; omega
  have hm := h.gain_high G hk₀ ht hq hk
  rw [mul_sum]
  refine le_trans (sum_le_sum fun _ hr => h.pair hh hsl hq (mem_filter.mp hr).1) ?_
  rw [←mul_sum]
  have hE := E_pos
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq ?_
  have := hp.pos
  field_simp
set_option maxHeartbeats 1800000 in
theorem Cut.gain_short (G : GRH) (hk₀ : 976 ≤ a.top) (ht : GainTail a n H H' P F)
    (hh : Within N d) (hsl : (d:ℝ) ≤ 64*log N + u) (hq : q ∈ c.short N) :
    loss a.prior (N*q) * ((∑ r ∈ c.long, ∑ s ∈ c.long, Sharp.kernel C (arg N q r s) * tested a.prior N (q*r*s)) -
      (∑ r ∈ high a c, ∑ s ∈ high a c, Sharp.kernel C (arg N q r s) * tested a.prior N (q*r*s))) ≤
      ((N:ℝ) * ((Cmp.unit:ℝ)/E^4) * ((score N:ℝ)/15)) *
        ((E:ℝ)/q * atN R H' (d-z-2*a.y-(bin q-z))) := by
  obtain ⟨hp,hz,-⟩ := h.short_spec hq
  let f (r s : ℕ) := Sharp.kernel C (arg N q r s) * tested a.prior N (q*r*s)
  have hs : ∀ r s, f r s = f s r := by
    intro r s
    unfold f arg
    rw [Nat.mul_right_comm q r s]
  have he : d-z-2*a.y-(bin q-z) = d-bin q-2*a.y := by omega
  have hk : d-bin q-2*a.y < n := by have := h.lim; omega
  have h₁ := h.inside hh hsl hq
  rw [he] at h₁
  have h₂ := h.gain_outside G hk₀ ht hh hsl hq
  have h₃ := Nat.cast_le (α:=ℝ) |>.mpr (ht.join _ hk)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h₃
  have h₄ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃
    (show (0:ℝ) ≤ E/(q:ℝ) by positivity))
    (show (0:ℝ) ≤ (N:ℝ) * ((Cmp.unit:ℝ)/E^4) * ((score N:ℝ)/15) by positivity)
  change loss a.prior (N*q) * ((∑ r ∈ c.long, ∑ s ∈ c.long, f r s) - (∑ r ∈ high a c, ∑ s ∈ high a c, f r s)) ≤ _
  rw [difference a c f hs,he]
  unfold f
  linarith only [h₁,h₂,h₄]
set_option maxHeartbeats 1800000 in
theorem Cut.gain_net (G : GRH) (hk₀ : 976 ≤ a.top) (hb : GainTail a n H H' P F)
    (hh : Within N d) (hsl : (d:ℝ) ≤ 64*log N + u) :
    loss a.prior N * (∑ q ∈ c.short N, ((∑ r ∈ c.long, ∑ s ∈ c.long, Sharp.kernel C (arg N q r s) * tested a.prior N (q*r*s)) -
      (∑ r ∈ high a c, ∑ s ∈ high a c, Sharp.kernel C (arg N q r s) * tested a.prior N (q*r*s)))) ≤
      ((N:ℝ) * ((Cmp.unit:ℝ)/E^4) * ((score N:ℝ)/15)) * marked z d a.y H' marks := by
  have hz := h.zlow
  have hhi := h.qhi
  have hs : Above (c.short N) z := fun q hq => ⟨(h.short_spec hq).1,(h.short_spec hq).2.1⟩
  have ht : ∀ q ∈ c.short N, bin q-z < d-z-2*a.y+1-1 := by
    intro q hq
    obtain ⟨_,hp,hu⟩ := h.short_spec hq
    omega
  have ham := mass_fiber hs ht 1 (fun i => (atN R H' (d-z-2*a.y-i):ℝ))
  simp only [feeAt,ite_self,Nat.cast_one,mul_one,one_mul] at ham
  let A := (N:ℝ) * ((Cmp.unit:ℝ)/E^4) * ((score N:ℝ)/15)
  let T := fun q : ℕ => (atN R H' (d-z-2*a.y-(bin q-z)):ℝ)
  have ha : 0 ≤ A := by unfold A; positivity
  have localBound (q : ℕ) (hq : q ∈ c.short N) :=
    with_toll h.eligible h.valid (h.short_spec hq).1 (h.short_spec hq).2.1
      (mem_filter.mp hq).2.2.2 ha (show 0 ≤ T q by unfold T; positivity)
      (h.gain_short G hk₀ hb hh hsl hq)
  rw [mul_sum]
  refine le_trans (sum_le_sum localBound) ?_
  rw [←mul_sum,sum_add_distrib, marked,Nat.cast_add]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) ha
  · unfold T
    rw [ham,Sharp.total,vec_one,Nat.cast_sum]
    have he := E_pos
    refine sum_le_sum fun i hi => ?_
    rw [Nat.cast_mul,Nat.add_sub_cancel]
    exact mul_le_mul_of_nonneg_right
      (mass_bound (by omega) (by have := mem_range.mp hi; omega) hs) (by positivity)
  rw [←sum_filter,supplementary,Nat.cast_sum]
  have hsub : (c.short N).filter (· ∈ marks) ⊆ marks := fun _ hq => (mem_filter.mp hq).2
  refine le_trans (b:=∑ q ∈ (c.short N).filter (· ∈ marks),
    ((toll q * atN R H' (d-location q-2*a.y):ℕ):ℝ)) ?_
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
  exact le_of_eq (sum_congr rfl fun q hq => by
    obtain ⟨hq,hq'⟩ := mem_filter.mp hq
    have := (h.short_spec hq).2.1
    unfold T
    rw [Nat.cast_mul,(h.valid.table q hq').2,
      show d-z-2*a.y-(bin q-z) = d-bin q-2*a.y by omega])
end SignedReflection.Reciprocal.Micro.Joint.Seq.Long.Ridge
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq.Long.Ridge
open Real Finset SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
open Ext (Slice)
open SpectralChen.Intervals.Rows
variable {a : Plan} {b : Slice} {i N r q y j n w v H H' u m A D : ℕ} {P F : ℕ → ℕ}
variable {marks : Finset ℕ}
def tollBill (b : Slice) (u i H m A D : ℕ) (marks : Finset ℕ) :=
  6*clock b u i*D*Cmp.unit*marked (4*b.z) (clock b u i) (4*b.y) H marks*1000000 ≤
    64*4*A*E^4*m
set_option maxHeartbeats 2000000 in
lemma toll_read (hd : 0 < D) (hb : tollBill b u i H m A D marks) :
    (markCell b u i).b/4*((Cmp.unit:ℝ)/E^4)*marked (4*b.z) (clock b u i) (4*b.y) H marks ≤
      ((m:ℝ)/1000000) * ((A:ℝ)/D) / 6 := by
  have hp := (Nat.cast_le (α:=ℝ)).mpr hb
  push_cast at hp
  have he := E_pos
  rw [←markClock] at hp
  field_simp
  linarith only [hp]
def upperPair (c : Cell) (a : Plan) (N C : ℕ) :=
  c.b/4 * ∑ q ∈ c.short N, ∑ r ∈ high a c, ∑ s ∈ high a c,
    Sharp.kernel C (arg N q r s) * tested a.prior N (q*r*s)
structure ShortWindow (a : Plan) (b : Slice) (j n w v H H' u : ℕ) (P F : ℕ → ℕ) (marks : Finset ℕ) : Prop where
  zlow : 188 ≤ 4*b.z
  zupper : 4*b.z ≤ 256
  eligible : Enabled a.prior
  valid : Marked a.prior (4*b.z) marks
  start : markRounding (4*b.y) j = true
  align : a.y = 4*b.y
  lim : 64*b.base+48 - 4*b.z - 2*a.y + 1 ≤ n
  qhi : 64*(b.base+1) ≤ 2*a.y+834
  sieve : Layer a u w n H P
  checked : Fine.Verified (b.base+1) w v
  cutoff : 976 ≤ a.top
  order : a.y ≤ a.top
  step : u ≤ 4
  tail : GainTail a n H H' P F
variable (h : ShortWindow a b j n w v H H' u P F marks)
include h
lemma ShortWindow.short (hq : q ∈ (markCell b u i).short N) :
    q.Prime ∧ 4*b.z ≤ bin q ∧ bin q < clock b u i - 2*a.y := by
  obtain ⟨hb,hp,hz,-⟩ := mem_filter.mp hq
  have hu := Nat.floor_le (exp_pos ((markCell b u i).b-2*(markCell b u i).Y)).le
  have hx := (log_le_iff_le_exp (show (0:ℝ) < q by exact_mod_cast hp.pos)).mpr
    ((show (q:ℝ) ≤ (markCell b u i).Q by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hb)).trans hu)
  have hw := (lt_log_iff_exp_lt (show (0:ℝ) < q by exact_mod_cast hp.pos)).mpr hz
  obtain ⟨ha,hb'⟩ := bin_log hp
  have he := markClock b u i
  dsimp [markCell] at hw hx he
  have hs : 4*b.z < bin q+1 := by exact_mod_cast (show 4*(b.z:ℝ) < bin q+1 by linarith)
  have ht : bin q+2*a.y < clock b u i := by
    rw [h.align]
    exact_mod_cast (show (bin q:ℝ)+2*(4*(b.y:ℝ)) < clock b u i by linarith)
  exact ⟨hp,by omega,by omega⟩
lemma ShortWindow.long (hr : r ∈ (markCell b u i).long) : r.Prime ∧ a.y ≤ bin r := by
  obtain ⟨_,hp,ha,_⟩ := mem_filter.mp hr
  refine ⟨hp,?_⟩
  rw [h.align]
  apply mark_start h.start hp
  dsimp [markCell] at ha
  push_cast
  linarith
theorem ShortWindow.frame (hi : u*(i+1) ≤ 48) :
    Cut a (markCell b u i) (4*b.z) (clock b u i) (b.base+1) n w v H u P marks := by
  have hm : clock b u i ≤ 64*(b.base+1) := by unfold clock; omega
  refine ⟨h.zlow,h.zupper,h.eligible,h.valid,fun hq => h.short hq,
    fun hr => h.long hr,hm.trans h.qhi,h.sieve,?_,h.checked,(by decide : 960 ≤ 976).trans h.cutoff,h.order⟩
  have := h.lim
  unfold clock
  omega
set_option maxHeartbeats 2600000 in
theorem ShortWindow.reflection (G : GRH)
    (hn : 4 ≤ N) (hi : u*(i+1) ≤ 48) (hd : 0 < D) (hb : tollBill b u i H' m A D marks)
    (hm : m ≤ 375000) (hv : Credit a.prior b.z A D marks N)
    (hl : (b.base:ℝ)+(u:ℝ)*(i:ℝ)/64 ≤ log N)
    (hu : log N ≤ (b.base:ℝ)+(u:ℝ)*((i:ℝ)+1)/64) :
    (∑ p ∈ SpectralChen.Intervals.Rows.rows .first N (exp (b.z/16)), ChenLoghat.weight N p * triples (exp (b.y/16)) (N-p) / 2) -
      upperPair (markCell b u i) a N (b.base+1) ≤
      ((m:ℝ)/1000000 + ChenLoghat.inactiveMark N marks / 2) * B .first N (exp (b.z/16)) := by
  have hsl : (clock b u i:ℝ) ≤ 64*log N+u := by
    rw [←markClock]
    dsimp [markCell]
    linarith only [hl]
  have hh : Within N (clock b u i) := by
    constructor
    · have hstep : (u:ℝ) ≤ 4 := by exact_mod_cast h.step
      linarith only [hsl,hstep]
    · rw [←markClock]
      dsimp [markCell]
      linarith only [hu]
    · omega
  have hc : (markCell b u i).b ≤ (↑(b.base+1:ℕ):ℝ) := by
    dsimp [markCell]
    push_cast
    have hi' : (u:ℝ)*((i:ℝ)+1) ≤ 48 := by exact_mod_cast hi
    linarith only [hi']
  have hf := test41 h.eligible (markCell b u i) (by have := b.lo; omega : 22 ≤ b.base+1) hn hc hu
  rw [Cell.qL_eq] at hf
  refine le_of_mul_le_mul_left ?_ (loss_pos a.prior N)
  refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub hf (le_refl (upperPair (markCell b u i) a N (b.base+1)))) (loss_pos a.prior N).le) ?_
  rw [upperPair,←mul_sub,mul_left_comm (loss a.prior N) ((markCell b u i).b/4)]
  have hhp := (markCell b u i).bpos
  have hg := (h.frame hi).gain_net G h.cutoff h.tail hh hsl
  rw [sum_sub_distrib] at hg
  refine (mul_le_mul_of_nonneg_left hg (by positivity)).trans ?_
  have h₁ := mul_le_mul_of_nonneg_left (toll_read hd hb)
    (by positivity : (0:ℝ) ≤ (N:ℝ) * ((score N:ℝ)/15))
  have h₂ := mul_le_mul_of_nonneg_left (hv m hm)
    (by positivity : (0:ℝ) ≤ (N:ℝ)/6)
  change _ ≤ loss a.prior N * (((m:ℝ)/1000000 + ChenLoghat.inactiveMark N marks / 2)*((N:ℝ)*V N (exp (b.z/16))/6))
  rw [h.align]
  linarith only [h₁,h₂]
end SignedReflection.Reciprocal.Micro.Joint.Seq.Long.Ridge
end
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq.Long.Ridge
set_option maxHeartbeats 360000000 in
set_option maxRecDepth 65536 in
def board : Multi.Grid := ⟨⟨976,1042,256,boxes29,fun _ _ => []⟩,fun _ _ => []⟩
set_option maxHeartbeats 360000000 in
set_option maxRecDepth 65536 in
def tower : Plan := ⟨board,[],packet board⟩
def capital : ℕ := 0x3e601b2c4e57e6000000003ba8ad6a1354460000000038f8a2e2b2fd610000000036506c9c973a8a0000000033b07d7e37a97c0000000031194da279535c000000002e8b58c35ef9ee000000002c07243040235700000000298d3ab0755deb00000000271e33df773c0d0000000024bab7d7a8fbfa00000000226374a5fb8e88000000002019169b8d8a1a000000001ddc4f6e313e52000000001bade138e0dea400000000198ea7e427ae6600000000177f861e957bee0000000015816bb9506d0c00000000139556ab571a2c0000000011bc50682ce7ce000000000ff7778c16b28d000000000e4807dcb87b66000000000caf5678e32666000000000b2ebcdf56fda40000000009c80edb345caf00000000087c69200dc4a300000000074b61d1238f7a0000000006348e5032979c0000000005377a850e97b500000000045399cd1b3d8c0000000003884a0962c1030000000002d4df991a7b5100000000023893c6c2e5800000000001b2827c2e49e00000000001419b5c0f59b50000000000e4a82735363400000000009a618ad88cb40000000000614ad405680e000000000037abc6b6748700000000001b8d22121eb300000000000ab0ab255640000000000002765711b4cf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxHeartbeats 360000000 in
set_option maxRecDepth 65536 in
theorem board_ok : Ext.Sound board.toData := by
  refine ⟨by decide,by decide,by decide,?_,?_,?_⟩
  · intro i hi
    change i < 1042-976 at hi
    change Band (976+i) (boxes29 (976+i))
    exact boxes29_band (by omega) (by omega)
  · decide +kernel
  · unfold Ext.Checked
    decide +kernel
set_option maxHeartbeats 360000000 in
set_option maxRecDepth 65536 in
def cache (t : ℕ) :=
  vec 1 (fun j => Ext.stripAt tower.toData j * Cmp.clip tower.width
    (Multi.remember 105 (planned3 tower Wing.fee) (turn t j))) 105
set_option maxHeartbeats 360000000 in
set_option maxRecDepth 65536 in
lemma cache_eq (t : ℕ) : cache t = joint3 tower Wing.fee t := by
  unfold cache joint3 joint3Atom
  simp only [Multi.remember_eq _ _ _ (turn_lt _ _)]
set_option maxHeartbeats 360000000 in
set_option maxRecDepth 65536 in
def fits (t : ℕ) := Cmp.below 61 (cache t * 15) (capital * score t)
set_option maxHeartbeats 360000000 in
set_option maxRecDepth 65536 in
theorem fitA : ∀ t : Fin 35, fits t.val = true := by decide +kernel
set_option maxHeartbeats 360000000 in
set_option maxRecDepth 65536 in
theorem fitB : ∀ t : Fin 35, fits (t.val+35) = true := by decide +kernel
set_option maxHeartbeats 360000000 in
set_option maxRecDepth 65536 in
theorem fitC : ∀ t : Fin 35, fits (t.val+70) = true := by decide +kernel
set_option maxHeartbeats 360000000 in
set_option maxRecDepth 65536 in
theorem upper_sieve : Sieve3 tower Wing.fee 61 capital := by
  refine ⟨initial (a:=board) board_ok (by decide +kernel),by decide,by decide +kernel,by decide +kernel,?_⟩
  intro t
  rw [←cache_eq]
  by_cases h : t.val < 35
  · exact fitA ⟨t.val,h⟩
  by_cases h' : t.val < 70
  · have he := fitB ⟨t.val-35,by omega⟩
    dsimp only at he
    rw [Nat.sub_add_cancel (by omega : 35 ≤ t.val)] at he
    exact he
  have he := fitC ⟨t.val-70,by omega⟩
  dsimp only at he
  rw [Nat.sub_add_cancel (by omega : 70 ≤ t.val)] at he
  exact he
set_option maxHeartbeats 360000000 in
set_option maxRecDepth 65536 in
def upperFees (i : ℕ) : ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 3, 4, 7, 10, 15, 21, 28, 37, 47, 59, 72, 88, 105, 124, 146, 169, 195, 223, 254, 287, 322, 360, 400, 444, 489, 538, 590, 644, 702, 762, 826, 893, 963, 1037, 1114, 1194][i]?.getD 0
set_option maxHeartbeats 360000000 in
set_option maxRecDepth 65536 in
def feeOk (d m : ℕ) :=
  6*d*8192*Cmp.unit*Sharp.total 212 (d-212-2*976+1) capital*1000000 ≤
    64*4*1785*E^4*m
set_option maxHeartbeats 360000000 in
set_option maxRecDepth 65536 in
theorem upperCosts : ∀ i : Fin 48, feeOk (2176+i.val+1) (upperFees i.val) := by
  unfold feeOk
  decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Seq.Long.Ridge
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq.Long.Ridge
open Real Finset SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
variable {d N q r : ℕ} {T : Finset ℕ}
def narrow (T : Finset ℕ) := T.filter fun p => bin p < 1042
variable (htop : Above T 976) (hd : d ≤ 2224)
theorem narrow_spec (hr : r ∈ narrow T) (ht : Above T 976) :
    r.Prime ∧ 976 ≤ bin r ∧ bin r < 1042 := by
  obtain ⟨hr,hb⟩ := mem_filter.mp hr
  exact ⟨(ht r hr).1,(ht r hr).2,hb⟩
include htop hd
set_option maxHeartbeats 5000000 in
theorem upper_inner (hh : Within N d) (hsl : (d:ℝ) ≤ 64*log N + 1)
    (hq : q.Prime) (hz : 212 ≤ bin q) (hr : r ∈ narrow T) :
    (∑ s ∈ narrow T, (Sharp.kernel 35 (arg N q r s) * test N (q*r*s))) ≤
      (N:ℝ)/q*((Cmp.unit:ℝ)/E^2) *
        (1/(r:ℝ) * Cmp.lane (planned3 tower Wing.fee (turn (turn N q) (cls r)))
          (d-bin q-2*976-(bin r-976))) := by
  obtain ⟨hr,hy,-⟩ := narrow_spec hr htop
  have ht := (turn_spec N q r hq (prime_seven hq (by omega))
    hr (prime_seven hr (by omega))).2
  obtain ⟨e,he,b,hb₀,he'⟩ := Seq.Long.fine_shift (u:=1) hh (by norm_num; exact hsl) hq hr
  let k := d-bin q-2*976-(bin r-976)
  let t := turn N (q*r)
  let A := (narrow T).filter (fun s => pass N (q*r*s))
  have ha (s : ℕ) (hs : s ∈ A) : s.Prime ∧ 976 ≤ bin s ∧ bin s < 1042 ∧ pass t (cls s) := by
    obtain ⟨hs,hs'⟩ := mem_filter.mp hs
    obtain ⟨hp,hb,hb'⟩ := narrow_spec hs htop
    exact ⟨hp,hb,hb',ht s hs'⟩
  have hk : k < 256 := by unfold k; omega
  have hm₁ (e : ℕ) (he : e ≤ 3) :
      (∑ s ∈ A, 1/(s:ℝ) * (W Wing.fee (k-e-(bin s-976)):ℝ)) ≤
      (Cmp.unit:ℝ) / E * Cmp.lane (planned3 tower Wing.fee t) k :=
    Sieve3.inner (f:=fun _ => 0) (by simp [tower,Good]) upper_sieve hk he A (fun s hs => by
      obtain ⟨hp,hb,hb',ht'⟩ := ha s hs
      exact ⟨hp,hb,hb',ht',by simp [tower,Allowed]⟩)
  let θ : ℝ := b / 15
  have ht₀ : 0 ≤ θ := by unfold θ; positivity
  have ht₁ : 0 ≤ 1-θ := by
    unfold θ
    linarith [show (b:ℝ) ≤ 15 by exact_mod_cast (by omega : b ≤ 15)]
  have hm : (∑ s ∈ A, 1/(s:ℝ) * ((1-θ)*(W Wing.fee (k-e-(bin s-976)):ℝ) +
      θ*(W Wing.fee (k-(e+1)-(bin s-976)):ℝ))) ≤
      (Cmp.unit:ℝ) / E * Cmp.lane (planned3 tower Wing.fee t) k := by
    have hp := add_le_add (mul_le_mul_of_nonneg_left (hm₁ e (by omega)) ht₁)
      (mul_le_mul_of_nonneg_left (hm₁ (e+1) (by omega)) ht₀)
    simp only [mul_sum] at hp ⊢
    rw [← sum_add_distrib] at hp
    refine le_trans (le_of_eq ?_) (hp.trans_eq (by ring))
    exact sum_congr rfl fun s _ => by ring
  rw [← turn_mul]
  have hp : ∀ s : ℕ, (Sharp.kernel 35 (arg N q r s) * test N (q*r*s)) =
      if pass N (q*r*s) then Sharp.kernel 35 (arg N q r s) else 0 := by
    intro s
    simp only [test,mul_ite,mul_one,mul_zero]
  simp_rw [hp]
  rw [← sum_filter]
  have hn := hh.pos
  have hq' := hq.pos
  have hr' := hr.pos
  have hE := E_pos
  have hm' := mul_le_mul_of_nonneg_left hm
    (show (0:ℝ) ≤ (N:ℝ)/q/r/E by positivity)
  refine le_trans ?_ (hm'.trans_eq (by unfold k; ring))
  rw [mul_sum]
  refine sum_le_sum fun s hs => ?_
  obtain ⟨hs,hb,-⟩ := ha s hs
  have hh := Wing.verified35.win (by unfold arg; have := hs.pos; positivity) hb₀
    (he' s hs).1 (he' s hs).2
  rw [show d-(bin q+bin r+bin s+e) = k-e-(bin s-976) by unfold k; omega,
    show k-e-(bin s-976)-1 = k-(e+1)-(bin s-976) by omega] at hh
  unfold θ
  have hs' := hs.pos
  rw [arg,Nat.cast_mul,Nat.cast_mul] at hh
  field_simp at hh ⊢
  rw [arg,Nat.cast_mul,Nat.cast_mul]
  linarith only [hh]
set_option maxHeartbeats 2400000 in
theorem upper_short (hh : Within N d) (hsl : (d:ℝ) ≤ 64*log N + 1) (hp : q.Prime) (hz : 212 ≤ bin q) :
    (∑ r ∈ narrow T, ∑ s ∈ narrow T, Sharp.kernel 35 (arg N q r s) * test N (q*r*s)) ≤
      ((N:ℝ) * ((Cmp.unit:ℝ)/E^4) * ((score N:ℝ)/15)) *
        ((E:ℝ)/q * atN R capital (d-212-2*976-(bin q-212))) := by
  have he : d-212-2*976-(bin q-212) = d-bin q-2*976 := by omega
  have hk : d-bin q-2*976 < 61 := by omega
  have hm := upper_sieve.outer (turn_lt N q) hk (narrow T) (fun _ hr => narrow_spec hr htop)
  change (∑ r ∈ narrow T, 1/(r:ℝ) * (Cmp.lane (planned3 tower Wing.fee (turn (turn N q) (cls r)))
    (d-bin q-2*976-(bin r-976)):ℝ)) ≤ _ at hm
  rw [turn_score N hp (prime_seven hp (by omega))] at hm
  refine le_trans (sum_le_sum fun _ hr => upper_inner htop hd hh hsl hp hz hr) ?_
  rw [←mul_sum,he]
  have hE := E_pos
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq ?_
  have := hp.pos
  field_simp
end SignedReflection.Reciprocal.Micro.Joint.Seq.Long.Ridge
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq.Long.Ridge
open Real Finset SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
variable {d N : ℕ} {L S : Finset ℕ} (hL : Above L 976) (hbound : d ≤ 2224)
include hL hbound
set_option maxHeartbeats 2800000 in
theorem upper_restrict (hh : Within N d) {S : Finset ℕ} (hs : Above S 212) :
    (∑ q ∈ S, ∑ r ∈ L, ∑ s ∈ L,
      (Sharp.kernel 35 (arg N q r s) * test N (q*r*s))) =
    ∑ q ∈ S.filter (fun q => bin q < d-2*976), ∑ r ∈ narrow L, ∑ s ∈ narrow L,
      (Sharp.kernel 35 (arg N q r s) * test N (q*r*s)) := by
  have hd := hbound
  have he (q : ℕ) (hq : q ∈ S) (r : ℕ) (hr : r ∈ L) (s : ℕ) (hs' : s ∈ L)
      (he' : ¬bin q < d-2*976 ∨ ¬bin r < 1042 ∨ ¬bin s < 1042) :
      Sharp.kernel 35 (arg N q r s) = 0 := by
    obtain ⟨hp,hq'⟩ := hs q hq
    obtain ⟨hr,hr'⟩ := hL r hr
    obtain ⟨hs,hs''⟩ := hL s hs'
    exact Wing.vanish hh hp hr hs (by omega)
  simp only [narrow,sum_filter]
  refine sum_congr rfl fun q hq => ?_
  by_cases hq' : bin q < d-2*976
  · rw [ite_eq_left hq']
    refine sum_congr rfl fun r hr => ?_
    by_cases hr' : bin r < 1042
    · rw [ite_eq_left hr']
      refine sum_congr rfl fun s hs' => ?_
      by_cases ht : bin s < 1042
      · rw [ite_eq_left ht]
      rw [ite_eq_right ht,he q hq r hr s hs' (Or.inr (Or.inr ht)),zero_mul]
    rw [ite_eq_right hr']
    exact sum_eq_zero fun s hs' => by rw [he q hq r hr s hs' (Or.inr (Or.inl hr')),zero_mul]
  rw [ite_eq_right hq']
  exact sum_eq_zero fun r hr => sum_eq_zero fun s hs' => by
    rw [he q hq r hr s hs' (Or.inl hq'),zero_mul]
set_option maxHeartbeats 2500000 in
theorem upper_net (hh : Within N d) (hsl : (d:ℝ) ≤ 64*log N + 1)
    {S : Finset ℕ} (hs : Above S 212) :
    (∑ q ∈ S, ∑ r ∈ L, ∑ s ∈ L,
      (Sharp.kernel 35 (arg N q r s) * test N (q*r*s))) ≤
      ((N:ℝ) * ((Cmp.unit:ℝ)/E^4) * ((score N:ℝ)/15)) * Sharp.total 212 (d-212-2*976+1) capital := by
  have hhi := hbound
  let T := S.filter (fun q => bin q < d-2*976)
  have hs' : Above T 212 := fun q hq => hs q (mem_filter.mp hq).1
  have ht : ∀ q ∈ T, bin q-212 < d-212-2*976+1-1 := by
    intro q hq
    have := (hs' q hq).2
    have := (mem_filter.mp hq).2
    omega
  have ham := mass_fiber hs' ht 1 (fun i => (atN R capital (d-212-2*976-i):ℝ))
  simp only [feeAt,ite_self,Nat.cast_one,mul_one,one_mul] at ham
  rw [upper_restrict hL hbound hh hs]
  refine le_trans (sum_le_sum fun q hq => upper_short hL hbound hh hsl (hs' q hq).1 (hs' q hq).2) ?_
  rw [←mul_sum,ham,Sharp.total,vec_one,Nat.cast_sum]
  have he := E_pos
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (by positivity)
  rw [Nat.cast_mul,Nat.add_sub_cancel]
  exact mul_le_mul_of_nonneg_right
    (mass_bound (by omega) (by have := mem_range.mp hi; omega) hs') (by positivity)
theorem upper_rebate (hh : Within N d) (hsl : (d:ℝ) ≤ 64*log N+1)
    (hs : Above S 212) (P : List ℕ) :
    (∑ q ∈ S, ∑ r ∈ L, ∑ s ∈ L, Sharp.kernel 35 (arg N q r s) * tested P N (q*r*s)) ≤
      ((N:ℝ) * ((Cmp.unit:ℝ)/E^4) * ((score N:ℝ)/15)) *
        Sharp.total 212 (d-212-2*976+1) capital := by
  refine le_trans ?_ (upper_net hL hbound hh hsl hs)
  refine sum_le_sum fun q _ => sum_le_sum fun r _ => sum_le_sum fun s _ => ?_
  have hn : 0 ≤ Sharp.kernel 35 (arg N q r s) := by
    exact ChenLoghat.WindowWide.kernel_nonneg (b:=((35:ℕ):ℝ)) (by norm_num) _
  refine mul_le_mul_of_nonneg_left ?_ hn
  unfold tested test passes
  simp only [Bool.and_eq_true]
  by_cases h : pass N (q*r*s) = true
  · rw [ite_eq_left h]
    split <;> norm_num
  rw [ite_eq_right h,ite_eq_right (fun he => h he.1)]
end SignedReflection.Reciprocal.Micro.Joint.Seq.Long.Ridge
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq.Long.Ridge
open Real Finset SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
open SpectralChen.Intervals.Rows
variable {N d m : ℕ} {a : Plan} {c : Cell}
set_option maxHeartbeats 2000000 in
lemma read_upper (hc : 64*c.b = d) (hb : feeOk d m) :
    c.b/4*((Cmp.unit:ℝ)/E^4)*Sharp.total 212 (d-212-2*976+1) capital ≤
      ((m:ℝ)/1000000) * ((1785:ℝ)/8192) / 6 := by
  have hp := (Nat.cast_le (α:=ℝ)).mpr hb
  push_cast at hp
  have he := E_pos
  rw [←hc] at hp
  field_simp
  linarith only [hp]
set_option maxHeartbeats 2000000 in
theorem pay_upper (hc : 64*c.b = d) (hb : feeOk d m)
    (hl : ((d:ℝ)-1)/64 ≤ log N) (hu : log N ≤ (d:ℝ)/64) (hn : 4 ≤ N)
    (hd : d ≤ 2224) (hS : Above (c.short N) 212) (hT : Above (high a c) 976) :
    upperPair c a N 35 ≤ ((m:ℝ)/1000000) * B .first N (exp (53/16)) := by
  have hh : Within N d := ⟨by linarith,by linarith,by omega⟩
  have h₀ := upper_rebate hT hd hh (by linarith) hS a.prior
  have h₁ := mul_le_mul_of_nonneg_left (read_upper hc hb)
    (by positivity : (0:ℝ) ≤ (N:ℝ) * ((score N:ℝ)/15))
  have h₂ := mul_le_mul_of_nonneg_left (Wing.product_lower N (le_refl (53/16 : ℝ)))
    (by positivity : (0:ℝ) ≤ ((m:ℝ)/1000000)*(N:ℝ)/6)
  refine (mul_le_mul_of_nonneg_left h₀ (div_nonneg c.bpos.le (by norm_num))).trans ?_
  change _ ≤ (m:ℝ)/1000000 * ((N:ℝ)*V N (exp (53/16))/6)
  linarith only [h₁,h₂]
end SignedReflection.Reciprocal.Micro.Joint.Seq.Long.Ridge
end
end
