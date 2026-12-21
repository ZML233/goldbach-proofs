import Conjectures.Goldbach.AlreadZetaCompositumC4.Block041
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block037
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block003

section FileGBStations
/-!
# 每层可同时尝试的独立位置

把 r 层的每一层展开为 r² 个备选地址。物理地址只由离末尾的层数与该层
选中的编号决定。相对位置以当前首行归一，公共频率吸收被除去的幂。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Arch
open ProbeCalculus Cone NumberField WindowPrice Finset Board Mixer Fan Batch Width EqualEdge
open scoped Classical BigOperators

structure Ticket (B U : Type) (a ν p : ℕ) extends Letter B U a ν p where
  slot : Fin ((2^ν)^2)

def slotMap {B U : Type} {a ν p s : ℕ} (c : Fin s → Ticket B U a ν p) :
    Fin s → Fin ((2^ν)^2) := fun i => (c i).slot

theorem slot_prepend {B U : Type} {a ν p s : ℕ} (c : Fin s → Ticket B U a ν p)
    (t : Ticket B U a ν p) :
    slotMap (prepend t c) = prepend t.slot (slotMap c) := by
  funext j
  cases j using Fin.cases with
  | zero => simp only [slotMap,head]
  | succ i => simp only [slotMap,back]

namespace Station
variable {r s : ℕ} (c : Fin s → Fin (r^2)) (t : Fin (r^2))

def index (j : Fin s) : ℕ := (r-s+j.val)*r^2+(c j).val

def baseIndex := if h : 0 < s then index c ⟨0,h⟩ else r^3

theorem index_bound (hs : s ≤ r) (j : Fin s) : index c j < r^3 := by
  have h : r-s+j.val+1 ≤ r := (address hs j).isLt
  have ht := Nat.mul_le_mul_right (r^2) h
  rw [Nat.succ_mul,← pow_succ'] at ht
  exact (Nat.add_lt_add_left (c j).isLt _).trans_le ht

theorem ordered {i j : Fin s} (h : i < j) : index c i < index c j := by
  have ht : r-s+i.val+1 ≤ r-s+j.val := by omega
  have hu := Nat.mul_le_mul_right (r^2) ht
  rw [Nat.succ_mul] at hu
  exact ((Nat.add_lt_add_left (c i).isLt _).trans_le hu).trans_le (Nat.le_add_right _ _)

theorem base_le (i : Fin s) : baseIndex c ≤ index c i := by
  have h : 0 < s := Nat.zero_lt_of_lt i.isLt
  rw [baseIndex,dif_pos h]
  exact (show (⟨0,h⟩ : Fin s) ≤ i from Nat.zero_le _).eq_or_lt.elim
    (fun he => le_of_eq (congrArg (index c) he)) (fun hl => (ordered c hl).le)

theorem base_zero (d : Fin (s+1) → Fin (r^2)) : baseIndex d = index d 0 := by
  exact dif_pos (Nat.succ_pos s)

theorem base_head : baseIndex (prepend t c) = (r-(s+1))*r^2+t.val := by
  simp only [base_zero,index,head,Fin.val_zero,Nat.add_zero]

theorem index_succ (hs : s+1 ≤ r) (j : Fin s) :
    index (prepend t c) j.succ = index c j := by
  have he : r-(s+1)+j.succ.val = r-s+j.val := congrArg Fin.val (address_succ hs j)
  simp only [index,he,back]

theorem base_step (hs : s+1 ≤ r) : baseIndex (prepend t c) < baseIndex c := by
  rw [base_zero,baseIndex]
  split
  · rename_i h
    rw [← index_succ c t hs ⟨0,h⟩]
    exact ordered _ (Fin.succ_pos _)
  exact index_bound _ hs _

def coord (hs : s ≤ r) (i : Fin s) : Fin (r^3) := ⟨index c i,index_bound c hs i⟩

theorem coord_succ (hs : s+1 ≤ r) (j : Fin s) :
    coord (prepend t c) hs j.succ = coord c (Nat.le_of_succ_le hs) j :=
  Fin.ext (index_succ c t hs j)

theorem coord_mono (hs : s ≤ r) : StrictMono (coord c hs) :=
  fun _ _ hij => ordered c hij

def gap (i : Fin s) := index c i - baseIndex c

theorem gap_mono : StrictMono (gap c) := by
  intro i j hij
  have hi := base_le c i
  have hj := ordered c hij
  unfold gap
  omega

def loc (i : Fin s) := stride r ^ gap c i

def carrier (κ : ℝ) := κ * stride r ^ baseIndex c

theorem loc_zero (d : Fin (s+1) → Fin (r^2)) : loc d 0 = 1 := by
  rw [loc,gap,base_zero,Nat.sub_self,pow_zero]

theorem loc_pos (i : Fin s) : 0 < loc c i := pow_pos (stride_pos r) _

theorem loc_one (i : Fin s) : 1 ≤ loc c i := one_le_pow₀ (stride_one r)

theorem carrier_pos {κ : ℝ} (hk : 0 < κ) : 0 < carrier c κ :=
  mul_pos hk (pow_pos (stride_pos r) _)

theorem at_coord (hs : s ≤ r) (i : Fin s) (κ : ℝ) :
    carrier c κ * loc c i = κ * position r (coord c hs i) := by
  simp only [carrier,loc,mul_assoc,← pow_add,gap,Nat.add_sub_of_le (base_le c i),position,coord]

theorem carrier_step (hs : s+1 ≤ r) {κ : ℝ} (hk : 0 < κ) :
    stride r * carrier (prepend t c) κ ≤ carrier c κ := by
  rw [carrier,carrier,mul_left_comm,← pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (stride_one r) (base_step c t hs)) hk.le

theorem front_step {i j : Fin (r^2)} (h : i < j) {κ : ℝ} (hk : 0 < κ) :
    stride r * carrier (prepend i c) κ ≤ carrier (prepend j c) κ := by
  rw [carrier,carrier,mul_left_comm,← pow_succ',base_head,base_head]
  apply mul_le_mul_of_nonneg_left _ hk.le
  exact pow_le_pow_right₀ (stride_one r) (Nat.add_lt_add_left h _)

theorem loc_step {i j : Fin s} (h : i < j) : stride r * loc c i ≤ loc c j := by
  rw [loc,loc,← pow_succ']
  exact pow_le_pow_right₀ (stride_one r) (gap_mono c h)

theorem loc_bound (hr : 120 ≤ r) (hs : s ≤ r) (i : Fin s) :
    (r:ℝ)*loc c i ≤ room r := by
  have he : 2 ≤ r := by omega
  have h₁ : 1 ≤ r := by omega
  have ha : gap c i ≤ r^3 := (Nat.sub_le _ _).trans (index_bound c hs i).le
  have ht : r + r^3*gap c i ≤ r^8 := by
    calc
      _ ≤ r^6 + r^3*r^3 := Nat.add_le_add (le_self_pow₀ h₁ (by decide)) (Nat.mul_le_mul_left _ ha)
      _ = 2*r^6 := by rw [← pow_add,show 3+3 = (6:ℕ) by decide,← two_mul]
      _ ≤ r*r^6 := Nat.mul_le_mul_right _ he
      _ = r^7 := (pow_succ' _ _).symm
      _ ≤ _ := pow_le_pow_right₀ h₁ (by decide)
  refine (mul_le_mul_of_nonneg_right (stride_le r) (loc_pos c i).le).trans ?_
  rw [loc,stride,← pow_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) ht

end Station

variable {K G E B U : Type} [Group G] [Field K] [NumberField K]
  {p : Nat.Primes} {g : G} {u : E → Period.Band G} {R : B → U → E → ℕ}
  {P : LeafPeriod u R p g} {r s n : ℕ} {κ η h : ℝ}


open Station
namespace LeafPeriod.Fits
variable (F : P.Fits r) (c : Fin s → Fin (r^2))
include F

theorem stationEarlier {i j : Fin s} (hj : i < j) : P.before (loc c) r j i := by
  unfold before
  rw [mul_left_comm ((r:ℝ)^502)]
  calc
    _ ≤ loc c i*(stride r*P.zone.lo) :=
      mul_le_mul_of_nonneg_left F.ratio (loc_pos c _).le
    _ = stride r*loc c i*P.zone.lo := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (loc_step c hj) P.zone.pos.le

theorem stationSeparated : Separated P (loc c : Fin s → ℝ) r := by
  refine ⟨loc_pos c,by have := F.min; omega,?_⟩
  intro i j h
  exact (lt_or_gt_of_ne h).elim (fun h => .inr (F.stationEarlier c h)) (fun h => .inl (F.stationEarlier c h))

theorem stationLow (j : Fin s) (e : E) : bottom r ≤ (u e).lo*loc c j := by
  refine le_trans ?_ (le_mul_of_one_le_right (u e).pos.le (loc_one c _))
  apply (inv_le_comm₀ (room_pos r) (u e).pos).mpr
  rw [← one_div]
  exact ((F.initial e).trans (stride_le r)).trans
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (le_self_pow₀ (show 1 ≤ r by have := F.min; omega) (by decide)))

theorem stationHigh (hs : s ≤ r) (j : Fin s) (e : E) :
    (u e).hi*loc c j ≤ room r :=
  (mul_le_mul_of_nonneg_right ((P.side e).2.trans F.high)
    (loc_pos c j).le).trans (loc_bound c F.min hs j)

theorem stationBelow {i j : Fin s} (hi : i < j) (e f : E) :
    (u e).hi * loc c i ≤ (u f).lo * loc c j := by
  have hv : loc c i*P.top ≤ loc c j*P.zone.lo :=
    (le_mul_of_one_le_left (mul_pos (loc_pos c i) P.positive).le
      (one_le_pow₀ F.rank)).trans (F.stationEarlier c hi)
  rw [mul_comm (u e).hi,mul_comm (u f).lo]
  exact (mul_le_mul_of_nonneg_left (P.side e).2 (loc_pos c i).le).trans
    (hv.trans (mul_le_mul_of_nonneg_left (P.side f).1 (loc_pos c j).le))

theorem stationDisjoint (hd : DisjointTags u) :
    DisjointTags (moved u (loc c : Fin s → ℝ) (loc_pos c)) := by
  rintro ⟨i,e⟩ ⟨j,f⟩ hne htag
  rcases lt_trichotomy i j with hlt|he|hgt
  · exact Or.inl (F.stationBelow c hlt e f)
  · subst j
    have h : e ≠ f := fun eq => hne (congrArg (Prod.mk i) eq)
    exact (hd e f h htag).imp (fun hx => mul_le_mul_of_nonneg_right hx (loc_pos c i).le)
      (fun hx => mul_le_mul_of_nonneg_right hx (loc_pos c i).le)
  exact Or.inr (F.stationBelow c hgt f e)

end LeafPeriod.Fits


namespace Station

def mapPair (c : Fin s → Fin (r^2)) (hs : s ≤ r) (e : Fin s × E) := (coord c hs e.1,e.2)

theorem map_injective (c : Fin s → Fin (r^2)) (hs : s ≤ r) :
    Function.Injective (mapPair (E := E) c hs) :=
  fun _ _ he => Prod.ext ((coord_mono c hs).injective (congrArg Prod.fst he))
    (congrArg (fun y : Fin (r^3) × E => y.2) he)

section Full
variable {u : E → Period.Band Gal(K/ℚ)} (hu : ∀ e, (u e).lo < (u e).hi)
  (g : Stretch η) (hk : 0 < κ)

def frameAt (u : E → Period.Band Gal(K/ℚ)) (g : Stretch η) (hk : 0 < κ)
    (n : ℕ) (c : Fin s → Fin (r^2)) :=
  windows (moved u (loc c) (loc_pos c)) g n (carrier_pos c hk)

include hu in
theorem same (c : Fin s → Fin (r^2)) (hs : s ≤ r) (e : Fin s × E) :
    frameAt u g hk n c e =
      windows (moved u (position r : Fin (r^3) → ℝ) (position_pos r)) g n hk (mapPair c hs e) := by
  rcases e with ⟨j,e⟩
  have x := Factors.ends (n := n) u (loc c) (loc_pos c)
    g (carrier_pos c hk) j e (hu e)
  have y := Factors.ends (n := n) u (position r : Fin (r^3) → ℝ) (position_pos r)
    g hk (coord c hs j) e (hu e)
  unfold frameAt mapPair
  apply Band.ext
  · rw [x.1,y.1,Factors.left,Factors.left,mul_assoc _ (carrier c κ),at_coord c hs,mul_assoc _ κ]
  · rw [x.2,y.2,Factors.right,Factors.right,mul_assoc _ (carrier c κ),at_coord c hs,mul_assoc _ κ]

def trimGrid (hu : ∀ e, (u e).lo < (u e).hi)
    (G : Grid h (windows (moved u (position r : Fin (r^3) → ℝ) (position_pos r)) g n hk))
    (c : Fin s → Fin (r^2)) (hs : s ≤ r) : Grid h (frameAt u g hk n c) where
  pos := G.pos
  phase := G.phase ∘ mapPair c hs
  inside := fun i => G.inside _
  injective := G.injective.comp (map_injective c hs)
  first := G.first ∘ mapPair c hs
  size := G.size ∘ mapPair c hs
  left := by
    intro i
    rw [same hu g hk c hs]
    exact G.left _
  right := by
    intro i
    rw [same hu g hk c hs]
    exact G.right _

include hu in
theorem kept (c : Fin s → Fin (r^2)) (t : Fin (r^2)) (hs : s+1 ≤ r) (j : Fin s) (e : E) :
    frameAt u g hk n (prepend t c) (j.succ,e) = frameAt u g hk n c (j,e) := by
  rw [same hu g hk _ hs,same hu g hk c (Nat.le_of_succ_le hs)]
  exact congrArg _ (Prod.ext (coord_succ c t hs j) rfl)

end Full
end Station
end Goldbach.Arithmetic.Terminal.Scale.BatchWidth
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open ProbeCalculus Cone NumberField WindowPrice Finset Board Mixer Fan Batch Width
open TreePrice TreePrice.Depth TreePrice.Zoom Launch EqualEdge
open Real (log exp)
open scoped Classical BigOperators

variable {K B E U : Type} [Field K] [NumberField K] [Fintype B] [Fintype E]
  [Fintype U] {p ν a l D s : ℕ} {ε : ℝ} {L : Low K D}
  {Y : Grounds L p ε} [NeZero p] [NeZero (D^l)]
  {Z : Stock Y (a+1) l ν}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ} {R : B → U → E → ℕ}

structure Stations (Z : Stock Y (a+1) l ν) (u : E → Period.Band Gal(K/ℚ))
    (q : B → E → ℕ) (R : B → U → E → ℕ) where
  κ : ℝ
  hk : 0 < κ
  strict : ∀ e, (u e).lo < (u e).hi
  tags : DisjointTags u
  binary : ∀ b j e, R b j e ≤ 1
  total : ∀ b, ∑ j, R b j = q b
  grid : Grid (mesh Y.base ν) (windows (moved u
    (position (2^ν) : Fin ((2^ν)^3) → ℝ) (position_pos (2^ν))) Z.stretch (a+1) hk)

theorem station_all (Z : Stock Y (a+1) l ν) (κ : ℝ) (hk : 0 < κ)
    (hu : ∀ e, (u e).lo < (u e).hi) (hd : DisjointTags u)
    (hr : ∀ b j e, R b j e ≤ 1) (ht : ∀ b, ∑ j, R b j = q b) :
    ∃ D : Stations Z u q R, D.κ = κ := by
  have hb := Z.rows
  exact ⟨⟨κ,hk,hu,hd,hr,ht,Classical.choice
    (EqualEdge.available _ (by unfold mesh; positivity))⟩,rfl⟩

namespace Stations
variable (D₀ : Stations Z u q R)
  (c : Fin s → Ticket B U a ν p) (hs : s ≤ 2^ν)

def drawing : Drawing q (Fin s) (a+1) ν p :=
  Drawing.of_marks R (fun i j => (c j).pick (i j)) D₀.binary D₀.total
    (Station.loc (slotMap c)) (Station.loc_pos (slotMap c)) (Station.carrier (slotMap c) D₀.κ)
    (Station.carrier_pos (slotMap c) D₀.hk) (fun j => (c j).coefficient)
    (fun j => (c j).low) (fun j => (c j).high)

def localGrid (hs : s ≤ 2^ν) : Z.SliceGrid u (D₀.drawing c) :=
  Station.trimGrid Z.stretch D₀.hk D₀.strict D₀.grid (slotMap c) hs

def tableAt (hs : s ≤ 2^ν) :=
  Z.supply u (D₀.drawing c) (D₀.localGrid c hs)

theorem marks (i : Fin s → Row B) (t : Path (a+1)) (j : Fin s) (e : E) :
    (D₀.tableAt c hs).a i t (j,e) =
      (i j).elim (fun b => R b ((c j).pick (i j) t) e) (fun _ => 0) := rfl

theorem arranged : Arrangement (D₀.tableAt c hs) R := by
  intro i j b hj
  refine ⟨(c j).pick (i j),fun t e => ?_⟩
  rw [D₀.marks,hj]
  rfl

theorem active_eq (i : Fin s → Row B) (t : Path (a+1)) (j : Fin s) (e : E) :
    (D₀.tableAt c hs).activeAt i t (j,e) = (D₀.tableAt c hs).a i t (j,e) := by
  have hw : ((D₀.tableAt c hs).V (j,e)).lo < ((D₀.tableAt c hs).V (j,e)).hi :=
    mul_lt_mul_of_pos_right (D₀.strict e) (Station.loc_pos (slotMap c) j)
  simp only [Inputs.activeAt,Function.comp_apply,Fan.live,if_pos hw]

theorem row (i : Fin s → Row B) : (D₀.tableAt c hs).R i = Z.row (rounds 1 i) := rfl

theorem shaped (i : Fin s → Row B) : ((D₀.tableAt c hs).R i).Shaped ε :=
  Z.shaped (rounds 1 i)

theorem physical (i : Fin s → Row B) (j : Fin s) (e : E) :
    ((D₀.tableAt c hs).dataPage i).windows (j,e) =
      Station.frameAt u Z.stretch D₀.hk (a+1) (slotMap c) (j,e) := rfl

theorem integral (j : Fin s) (e : E) :
    (D₀.tableAt c hs).grid.mother (j,e) = D₀.grid.mother (Station.mapPair (slotMap c) hs (j,e)) := rfl

end Stations
end Goldbach.Arithmetic.Terminal.Scale.BatchWidth
end
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open ProbeCalculus Cone NumberField WindowPrice Finset Board Mixer Fan Batch Width
open TreePrice TreePrice.Depth TreePrice.Zoom Launch EqualEdge
open Real (log exp)
open scoped Classical BigOperators

variable {K B E U : Type} [Field K] [NumberField K] [Fintype B] [Fintype E]
  [Fintype U] {p ν a l D s : ℕ} {ε : ℝ} {L : Low K D}
  {Y : Grounds L p ε} [NeZero p] [NeZero (D^l)]
  {Z : Stock Y (a+1) l ν}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ} {R : B → U → E → ℕ}

namespace Stations
variable (D₀ : Stations Z u q R)
  (c : Fin s → Ticket B U a ν p) (hs : s+1 ≤ 2^ν) (f : Ticket B U a ν p)

theorem old_marks (i : Fin s → Row B) (x : Row B) (t : Path (a+1)) (j : Fin s) (e : E) :
    (D₀.tableAt (prepend f c) hs).activeAt (prepend x i) t (j.succ,e) =
      (D₀.tableAt c (Nat.le_of_succ_le hs)).activeAt i t (j,e) := by
  rw [D₀.active_eq,D₀.active_eq,D₀.marks,D₀.marks,back,back]

theorem new_marks (i : Fin s → Row B) (x : Row B) (t : Path (a+1)) (e : E) :
    (D₀.tableAt (prepend f c) hs).activeAt (prepend x i) t (0,e) =
      x.elim (fun b => R b (f.pick x t) e) (fun _ => 0) := by
  rw [D₀.active_eq,D₀.marks,head,head]

theorem old_row (i : Fin s → Row B) (x : B ⊕ B) :
    (D₀.tableAt (prepend f c) hs).R (prepend (.inr x) i) =
      (D₀.tableAt c (Nat.le_of_succ_le hs)).R i := by
  rw [D₀.row,D₀.row,new_rounds]
  rfl

theorem new_row (i : Fin s → Row B) (b : B) :
    (D₀.tableAt (prepend f c) hs).R (prepend (.inl b) i) =
      Launch.grow ((D₀.tableAt c (Nat.le_of_succ_le hs)).R i) Y.β p := by
  rw [D₀.row,D₀.row,new_rounds]
  rfl

theorem old_band (i : Fin s → Row B) (x : Row B) (j : Fin s) (e : E) :
    ((D₀.tableAt (prepend f c) hs).dataPage (prepend x i)).windows (j.succ,e) =
      ((D₀.tableAt c (Nat.le_of_succ_le hs)).dataPage i).windows (j,e) := by
  rw [D₀.physical,D₀.physical]
  rw [slot_prepend]
  exact Station.kept D₀.strict Z.stretch D₀.hk _ _ hs j e

theorem old_mother (j : Fin s) (e : E) :
    (D₀.tableAt (prepend f c) hs).grid.mother (j.succ,e) =
      (D₀.tableAt c (Nat.le_of_succ_le hs)).grid.mother (j,e) := by
  rw [D₀.integral,D₀.integral]
  rw [slot_prepend]
  exact congrArg D₀.grid.mother (Prod.ext (Station.coord_succ _ _ hs j) rfl)

theorem old_tag (j : Fin s) (e : E) :
    ((D₀.tableAt (prepend f c) hs).V (j.succ,e)).tag =
      ((D₀.tableAt c (Nat.le_of_succ_le hs)).V (j,e)).tag := rfl

theorem old_coefficient (j : Fin s) :
    (D₀.tableAt (prepend f c) hs).c j.succ =
      (D₀.tableAt c (Nat.le_of_succ_le hs)).c j :=
  congrArg (fun x : Ticket B U a ν p => x.coefficient) (back f c j)

end Stations
end Goldbach.Arithmetic.Terminal.Scale.BatchWidth
end
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width
open TreePrice TreePrice.Depth TreePrice.Zoom Launch EqualEdge
open Real (log)
open scoped Classical BigOperators

variable {K B E U : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Fintype B] [Fintype E] [Fintype U] {ν a l D s : ℕ}
  {ε : ℝ} {L : Low K D} {v : FinPlace K}
  {Y : Grounds L v.resPrime.val ε} [NeZero (D^l)]
  {Z : Stock Y (a+1) l ν} {M : Mixer B}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ} {R : B → U → E → ℕ}
  {P : LeafPeriod u R v.resPrime (frob v)}

namespace Runtime
variable (F : Runtime Z P M)
  (D₀ : Stations Z u q R) (c : Fin s → Ticket B U a ν v.resPrime.val)
  (hs : s ≤ 2^ν)

include F D₀ in
theorem stageSource (b : B) :
    src u q b = finrank ℚ K*((2:ℝ)^(a+1)*log v.resPrime.val) :=
  source_eq D₀.total F.count F.per_leaf b

def stagePages (F : Runtime Z P M) (D₀ : Stations Z u q R)
    (c : Fin s → Ticket B U a ν v.resPrime.val) (hs : s ≤ 2^ν)
    (i : Fin s → Row B) :
    (D₀.tableAt c hs).Release v i (2^ν) (rounds 1 i) :=
  (F.fit.stationSeparated (slotMap c)).release rfl (D₀.arranged c hs) F.unram
    (Z.angle.trans (by norm_num)) Z.depth i

def stageRoutes (F : Runtime Z P M) (D₀ : Stations Z u q R)
    (c : Fin s → Ticket B U a ν v.resPrime.val) (hs : s ≤ 2^ν)
    (i : Fin s → Row B) : (D₀.tableAt c hs).Route Y.w D l (2^ν) i :=
  Z.route (D₀.drawing c) (D₀.localGrid c hs) F.time F.coprime F.weight
    (by simpa only [Fintype.card_fin] using hs) (F.stageSource D₀) i (F.stagePages D₀ c hs i)

theorem stageBounds (i : Fin s → Row B) : (F.stageRoutes D₀ c hs i).G.Bounds Y.R ε Y.C :=
  Z.cert

include F in
theorem stageEnds :
    (∀ e, bottom (2^ν) ≤ ((D₀.tableAt c hs).V e).lo) ∧
    (∀ e, ((D₀.tableAt c hs).V e).hi ≤ room (2^ν)) ∧
    DisjointTags (D₀.tableAt c hs).V :=
  ⟨fun e => F.fit.stationLow (slotMap c) e.1 e.2,fun e => F.fit.stationHigh (slotMap c) hs e.1 e.2,
    F.fit.stationDisjoint (slotMap c) D₀.tags⟩

end Runtime
end Goldbach.Arithmetic.Terminal.Scale.BatchWidth
end
end FileGBStations

section FileGBSpacing
/-!
# 旧列与当前列的分离

把所有旧列缩成各自右端点上的零宽带。
每个矩形的四项同时比较，故包含新旧交叉项。
即使一个原标记为零，比较两边仍可用同一张单位振幅表。
-/
noncomputable section
namespace Goldbach.Arithmetic.Endpoint
open Goldbach.Cubic.Period Goldbach.Cubic.Period.Arch Finset
open Goldbach.Cubic.Period.Family hiding cell
open scoped Classical BigOperators

variable {G I U J E : Type} [Fintype I] [Fintype E] [Fintype J] [DecidableEq J]
  {L t w D : ℝ}

def point (b : Band G) : Band G :=
  ⟨b.tag,b.amp,b.hi,b.hi,b.pos.trans_le b.ordered,le_rfl⟩

def normalize (b : Band G) : Band G where
  tag := b.tag
  amp := 1
  lo := if b.amp = 0 then b.hi else b.lo
  hi := b.hi
  pos := by split; exact b.pos.trans_le b.ordered; exact b.pos
  ordered := by split; exact le_rfl; exact b.ordered

theorem pair_normal (F : Form G) (x : Band G) (y : Cell G) (hx : x.amp = 0 ∨ x.amp = 1) :
    F.pair (cell (normalize x)) y = F.pair (cell x) y := by
  rcases hx with h|h
  · simp only [Form.pair,cell,normalize,h,if_true,rect]
    ring
  simp [Form.pair,cell,normalize,h]

theorem normal (F : Form G) {s : I → Band G} (ha : ∀ i, (s i).amp = 0 ∨ (s i).amp = 1) :
    F.onBands (normalize ∘ s) = F.onBands s := by
  simp only [Form.onBands,Form.total,Form.cross,Function.comp_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [pair_normal F _ _ (ha i),F.pair_symm,pair_normal F _ _ (ha j),F.pair_symm]

theorem normal_order {s : I → Band G} {a : I → ℕ} (ha : ∀ i, a i ≤ 1) :
    ∀ i, (withOrders s a i).amp = 0 ∨ (withOrders s a i).amp = 1 := by
  intro i
  change (a i:ℝ) = 0 ∨ (a i:ℝ) = 1
  rcases Nat.eq_zero_or_pos (a i) with h|h
  · exact Or.inl (by simp [h])
  exact Or.inr (by rw [le_antisymm (ha i) h,Nat.cast_one])

theorem identity_near {x : ℝ} (h : 0 ≤ x) (h' : x ≤ L) : Near L t x x :=
  ⟨h,h,h',h',by rw [sub_self,abs_zero]; exact sq_nonneg t⟩

theorem normal_close (b : Band G) (h : 1/b.lo ≤ L) :
    Close L t ((cell (normalize b)).scale 1) (cell (normalize b)) := by
  have hp := (cell_pos b).le
  have ht := cell_order b
  change (cell b).hi ≤ L at h
  refine ⟨rfl,rfl,rfl,?_,?_⟩
  · simp only [Cell.scale,mul_one]
    exact identity_near hp (ht.trans h)
  simp only [Cell.scale,mul_one,cell,normalize]
  split
  · exact identity_near hp (ht.trans h)
  exact identity_near (hp.trans ht) h

theorem point_close (b : Band G) (h : 1/b.lo ≤ L) (h' : 1/b.lo ≤ t^2) :
    Close L t ((cell (normalize b)).scale 1) (cell (normalize (point b))) := by
  have hp : 0 ≤ 1/b.hi := (cell_pos b).le
  have ht : 1/b.hi ≤ 1/b.lo := cell_order b
  refine ⟨rfl,rfl,rfl,?_,?_⟩
  · simp only [Cell.scale,mul_one]
    exact identity_near hp (ht.trans h)
  have he : (normalize (point b)).lo = b.hi := by
    change (if b.amp = 0 then b.hi else b.hi) = b.hi
    split <;> rfl
  simp only [Cell.scale,cell,mul_one,he]
  change Near L t (1/(if b.amp = 0 then b.hi else b.lo)) (1/b.hi)
  split
  · exact identity_near hp (ht.trans h)
  refine ⟨hp.trans ht,hp,h,ht.trans h,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr ht)]
  exact (sub_le_self _ hp).trans h'

def retain (d : J) (s : J × E → Band G) (i : J × E) :=
  if i.1 = d then s i else point (s i)

def row (d : J) (s : J × E → Band G) (i : E) := s (d,i)

variable (d : J) (s : J × E → Band G)

theorem retained (F : Form G) :
    F.onBands (retain d s) = F.onBands (row d s) := by
  simp only [Form.onBands,Form.total,Form.cross,Fintype.sum_prod_type]
  rw [sum_eq_single_of_mem d (mem_univ d)]
  · refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single_of_mem d (mem_univ d)]
    · simp only [retain,row,if_true]
    intro j _ hj
    refine sum_eq_zero fun k _ => ?_
    simp only [retain,if_neg hj,Form.pair,cell,point,rect]
    ring
  intro j _ hj
  refine sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => ?_
  simp only [retain,if_neg hj,Form.pair,cell,point,rect]
  ring

theorem close_rows (h : ∀ i, 1/(s i).lo ≤ L)
    (ho : ∀ i : J × E, i.1 ≠ d → 1/(s i).lo ≤ t^2) (i : J × E) :
    Close L t ((cell ((normalize ∘ s) i)).scale 1)
      (cell ((normalize ∘ retain d s) i)) := by
  simp only [Function.comp_apply,retain]
  split
  · exact normal_close _ (h i)
  next hi => exact point_close _ (h i) (ho i hi)

theorem retain_amp (ha : ∀ i, (s i).amp = 0 ∨ (s i).amp = 1) :
    ∀ i, (retain d s i).amp = 0 ∨ (retain d s i).amp = 1 := by
  intro i
  unfold retain
  split <;> exact ha i

variable [Group G] [Fintype U] [Nonempty U] (c : U → G) (hc : ∀ i, c i*c i = 1)

theorem cut_cost (D : ℝ) (ht : 0 < t) (ht' : 2*t ≤ 1)
    (ha : ∀ i, (s i).amp = 0 ∨ (s i).amp = 1) (h : ∀ i, 1/(s i).lo ≤ L)
    (ho : ∀ i : J × E, i.1 ≠ d → 1/(s i).lo ≤ t^2) :
    |contribution c hc D s - contribution c hc D (row d s)| ≤
      (Fintype.card (J × E):ℝ)^2*fee L t D := by
  have ha' := retain_amp d s ha
  have hh := contribution_diff c hc D zero_le_one ht ht' (close_rows d s h ho)
  simp only [one_mul,contribution,archGamma,sqMass,normal _ ha,normal _ ha',retained d s] at hh ⊢
  exact hh

end Goldbach.Arithmetic.Endpoint
end

noncomputable section
namespace Goldbach.Arithmetic.Endpoint
open Goldbach.Cubic.Period Goldbach.Cubic.Period.Arch Finset
open Goldbach.Cubic.Period.Family hiding cell
open scoped Classical BigOperators

variable {G J E : Type} [Fintype E] [Fintype J] [DecidableEq J] {t w L p D : ℝ}

theorem depth_limit (x : Band G) (ha : x.amp = 0 ∨ x.amp = 1)
    (h : 1/x.lo ≤ t^2) : |x.depth| ≤ t^2 := by
  rcases ha with ha|ha
  · simp only [Band.depth,ha,zero_mul,abs_zero]
    exact sq_nonneg _
  rw [Band.depth,ha,one_mul,abs_of_nonneg (sub_nonneg.mpr (show 1/x.hi ≤ 1/x.lo from cell_order x))]
  exact (sub_le_self _ (cell_pos x).le).trans h

variable (d : J) (s : J × E → Band G)

theorem depth_retained : depth (retain d s) = depth (row d s) := by
  rw [depth,depth,Fintype.sum_prod_type,sum_eq_single_of_mem d (mem_univ _)]
  · simp only [retain,row,if_true]
  intro j _ hj
  simp [retain,hj,point,Band.depth]

theorem depth_shift (ha : ∀ i, (s i).amp = 0 ∨ (s i).amp = 1)
    (ho : ∀ i : J × E, i.1 ≠ d → 1/(s i).lo ≤ t^2) :
    |depth s - depth (row d s)| ≤ (Fintype.card (J × E):ℝ)*t^2 := by
  rw [← depth_retained,depth,depth]
  refine total fun i => ?_
  by_cases hi : i.1 = d
  · simp only [retain,if_pos hi,sub_self,abs_zero]
    exact sq_nonneg t
  have hz : (retain d s i).depth = 0 := by simp [retain,hi,point,Band.depth]
  rw [hz,sub_zero]
  exact depth_limit _ (ha i) (ho i hi)

theorem old_cost (hp : 1 ≤ p) (ht : 0 < t) (hl : t ≤ 1)
    (hd : |D| ≤ p) (hg : |gamma0| ≤ p)
    {N : ℝ} (h₀ : 0 ≤ N) (hN : N ≤ p) (hw : t*|w| ≤ 1) :
    N^2*fee (2*p) t D + N*t^2*|w| ≤ 177*p^3*t := by
  have h₁ := Terminal.Chorus.kernel_total hp le_rfl hd hg ht.le hl h₀ hN
  have h₂ := Terminal.Chorus.length_total hp ht.le hw h₀ hN
  have h₃ : 0 ≤ p^3*t := mul_nonneg (pow_nonneg (zero_le_one.trans hp) _) ht.le
  linarith only [h₁,h₂,h₃]

variable [Group G] {U : Type} [Fintype U] [Nonempty U]
  (c : U → G) (hc : ∀ i, c i*c i = 1)

def quote (D w : ℝ) {I : Type} [Fintype I] (s : I → Band G) :=
  contribution c hc D s + depth s * w

theorem before_after (hp : 1 ≤ p) (ht : 0 < t) (hl : 2*t ≤ 1)
    (hd : |D| ≤ p) (hg : |gamma0| ≤ p) (hN : (Fintype.card (J × E):ℝ) ≤ p)
    (hw : t*|w| ≤ 1)
    (ha : ∀ i, (s i).amp = 0 ∨ (s i).amp = 1) (h : ∀ i, 1/(s i).lo ≤ p)
    (ho : ∀ i : J × E, i.1 ≠ d → 1/(s i).lo ≤ t^2) :
    |quote c hc D w s - quote c hc D w (row d s)| ≤ 177*p^3*t := by
  have hc' := cut_cost d s c hc D ht hl ha
    (fun i => (h i).trans (by linarith only [hp] : p ≤ 2*p)) ho
  have hδ := mul_le_mul_of_nonneg_right (depth_shift d s ha ho) (abs_nonneg w)
  rw [← abs_mul] at hδ
  have hu := old_cost hp ht (by linarith only [hl]) hd hg (Nat.cast_nonneg _) hN hw
  unfold quote
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hc',abs_le.mp hδ,hu]

theorem moved_price {I : Type} [Fintype I] (f : I → Band G) (D w : ℝ)
    {y : ℝ} (hy : 0 < y) :
    quote c hc D w (fun i => (f i).move y hy) = quote c hc D w f / y := by
  have hh : depth (fun i => (f i).move y hy) = depth f / y := by
    rw [depth,depth,sum_div]
    refine sum_congr rfl fun i _ => ?_
    simp only [Band.depth,Band.move,one_div,mul_inv,div_eq_mul_inv]
    ring
  simp only [quote,contribution,archGamma_move _ _ _ hy,sqMass,Form.onBands_move _ _ hy,hh]
  ring

end Goldbach.Arithmetic.Endpoint
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Inputs
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open WindowPrice Cone ProbeCalculus NumberField Finset Board Mixer Fan Batch EqualEdge Scale
open scoped Classical BigOperators

variable {K B J E : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  [Fintype B] [Fintype J] [DecidableEq J] [Fintype E]
  {n k l j r : ℕ} {C ℓ η W z ρ x : ℝ}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ}
  (A : Inputs u q J n k C ℓ η W z)
  (χ : (K →+* ℂ) → Gal(K/ℚ)) (hχ : ∀ σ, χ σ*χ σ = 1)
  (r₀ : Gal(K/ℚ) ≃ (K →+* ℂ))
  (e : (J → Row B) → ℝ) (o : J) (M : Mixer B)

def separate (r : ℕ) :=
  ∀ i : J × E, i.1 ≠ o → 1/(A.V i).lo ≤ tolerance r ^ 2

def part (i : J → Row B) (j : Path n) :=
  Endpoint.row o (withOrders A.V (A.a i j))

def current_leaf (i : J → Row B) (j : Path n) :=
  Endpoint.quote (fun σ => χ (r₀ σ)) (fun σ => hχ (r₀ σ)) (Chorus.discriminant K)
    ((A.R i).width+e i) (A.part o i j)

def current_cost := (2:ℝ)^n * 𝔼 i, ∑ j, A.current_leaf χ hχ r₀ e o i j

theorem current_width (i : J → Row B) :
    (∑ j, depth (A.part o i j)) =
      depth (withOrders (Endpoint.row o A.V) (fun k => initial (copies J q) i (o,k))) := by
  let a := fun (j : Path n) (k : E) => A.a i j (o,k)
  have hv : (∑ j, a j) = fun k => initial (copies J q) i (o,k) := by
    funext k
    simpa only [a,Finset.sum_apply] using congrFun (A.he i) (o,k)
  exact (Chorus.depth_add (Endpoint.row o A.V) a).trans (by rw [hv])

theorem current_scaled {v : ℝ} (hv : 0 < v)
    (hm : ∀ k, A.V (o,k) = (u k).move v hv) (i : J → Row B) (j : Path n) :
    A.current_leaf χ hχ r₀ e o i j =
      Endpoint.quote (fun σ => χ (r₀ σ)) (fun σ => hχ (r₀ σ)) (Chorus.discriminant K)
        ((A.R i).width+e i) (withOrders u (fun k => A.a i j (o,k))) / v := by
  have h : A.part o i j =
      fun k => (withOrders u (fun f => A.a i j (o,f)) k).move v hv := by
    funext k
    simp only [part,Endpoint.row,withOrders,hm,Period.Band.move]
  rw [current_leaf,h,Endpoint.moved_price]

variable (Z : A.ScheduleBound e ((r:ℝ)^10) r x)
  (hV : ∀ i, 1/(A.V i).lo ≤ (r:ℝ)^10) (ho : A.separate o r)

include Z hV ho

set_option maxRecDepth 6500 in
theorem leaf_change (i : J → Row B) (j : Path n) :
    Chorus.original χ hχ r₀ A.R e A.activeAt A.V i j ≤
      A.current_leaf χ hχ r₀ e o i j + 177*((r:ℝ)^10)^3*tolerance r := by
  rw [A.one_cost,add_comm (A.current_leaf ..),← sub_le_iff_le_add]
  refine (le_abs_self _).trans ?_
  exact Endpoint.before_after o (withOrders A.V (A.a i j))
    (fun σ => χ (r₀ σ)) (fun σ => hχ (r₀ σ)) Z.pay.pos Z.time.tol_pos Z.time.tol_small
    Z.pay.disc Z.pay.arch Z.pay.count (Z.size i).width
    (Endpoint.normal_order (s := A.V) (A.ha i j)) hV ho

include M in
set_option maxRecDepth 4500 in
set_option maxHeartbeats 1250000 in
theorem current_bound :
    A.original_cost χ hχ r₀ e ≤ A.current_cost χ hχ r₀ e o + (r:ℝ)⁻¹ := by
  let _ : Nonempty B := ⟨M.root⟩
  refine le_trans ?_ (add_le_add le_rfl (Z.time.final_loss Z.path))
  have hc : (𝔼 _i : J → Row B, (2:ℝ)^n*(177*((r:ℝ)^10)^3*tolerance r)) =
      (2:ℝ)^n*(177*((r:ℝ)^10)^3*tolerance r) := Fintype.expect_const _
  rw [original_cost,current_cost,← mul_add,← hc,← expect_add_distrib]
  refine mul_le_mul_of_nonneg_left (expect_le_expect fun i _ => ?_) (by positivity)
  refine (sum_le_sum (s := univ) fun j _ => A.leaf_change χ hχ r₀ e o Z hV ho i j).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,Fan.cardinal,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]

variable (m : J → Bool) (Y : Schedule.Layout M ρ l j (M.notch u q))
  (T : Glass.Realization K) (P : ℕ) [NeZero P] (H h d : ℝ)
  (V : Finset (FinPlace K))
  (hconj : ∀ σ, ComplexEmbedding.IsConj σ (χ σ))

include hconj in
set_option maxHeartbeats 1300000 in
theorem focus_price (Φ : (J → Row B) → ℝ) (hs : ∀ i, (A.R i).Shaped (e i)) :
    (∑ v ∈ V, v.place.weight * (A.tally M P H h Φ T.posted.C -
      A.tally M P H h Φ (T.posted.W v A.κ))) ≤
      A.current_cost χ hχ r₀ e o + 2/r := by
  refine (A.joint_at M T P H h V χ hχ hconj r₀ e Φ Z.grid hs).trans ?_
  refine (add_le_add (A.current_bound χ hχ r₀ e o M Z hV ho) (Z.error M)).trans_eq ?_
  rw [div_eq_mul_inv]
  ring

end Goldbach.Arithmetic.Terminal.Inputs
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open WindowPrice Cone NumberField Finset Board Mixer Fan Batch EqualEdge Filter
open scoped Classical BigOperators

variable {K J E : Type} [Field K] [NumberField K] [Fintype E]
  {u : E → Period.Band Gal(K/ℚ)} {r : ℕ} {x : ℝ}

theorem fixed_low (u : E → Period.Band Gal(K/ℚ)) :
    ∀ᶠ r : ℕ in atTop, ∀ i, 1/(u i).lo ≤ (r:ℝ) :=
  eventually_all.mpr fun i => tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)

namespace Clock
variable (T : Clock r x)
include T

theorem new_low {y m : ℝ} (hy : 0 < y) (hm : 0 < m)
    (h₁ : 1/y ≤ r) (h₂ : 1/m ≤ r) :
    1/(y*m) ≤ (r:ℝ)^10 := by
  rw [← one_div_mul_one_div]
  exact (mul_le_mul h₁ h₂ (one_div_pos.mpr hm).le (Nat.cast_nonneg _)).trans
    ((sq (r:ℝ)).symm.le.trans (pow_le_pow_right₀ T.oneR (by decide)))

set_option maxRecDepth 6500 in
theorem old_low {y m : ℝ} (hy : 0 < y) (h₁ : 1/y ≤ (r:ℝ)^10)
    (h₂ : (r:ℝ)^250*y ≤ m) : 1/m ≤ tolerance r ^ 2 := by
  have hr := zero_lt_one.trans_le T.oneR
  have hm : (r:ℝ)^240 ≤ m := by
    refine le_trans ?_ h₂
    have hf : 1 ≤ (r:ℝ)^10*y := (div_le_iff₀ hy).mp h₁
    refine (le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ (r:ℝ)^240) hf).trans_eq ?_
    rw [← mul_assoc,← pow_add]
  rw [tolerance,inv_pow,← pow_mul,← one_div]
  exact one_div_le_one_div_of_le (pow_pos hr _) hm

set_option maxRecDepth 6500 in
theorem calibrate (o : J) (z : J → ℝ) (hz : ∀ j, 0 < z j)
    (hu : ∀ k, 1/(u k).lo ≤ (r:ℝ)) (hc : 1/z o ≤ r)
    (ho : ∀ j, j ≠ o → (r:ℝ)^250*z o ≤ z j) :
    (∀ i, 1/(moved u z hz i).lo ≤ (r:ℝ)^10) ∧
    (∀ i : J × E, i.1 ≠ o → 1/(moved u z hz i).lo ≤ tolerance r ^ 2) := by
  have hf (i : J × E) (hi : i.1 ≠ o) : 1/(moved u z hz i).lo ≤ tolerance r ^ 2 := by
    have h₀ := (u i.2).pos
    refine T.old_low (mul_pos h₀ (hz o)) (T.new_low h₀ (hz o) (hu _) hc) ?_
    change (r:ℝ)^250*((u i.2).lo*z o) ≤ (u i.2).lo*z i.1
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ho _ hi) h₀.le
  refine ⟨fun i => ?_,hf⟩
  by_cases hi : i.1 = o
  · exact T.new_low (u i.2).pos (hz i.1) (hu _) (by rw [hi]; exact hc)
  exact (hf i hi).trans ((pow_le_one₀ T.tol_pos.le T.tol_one).trans
    (one_le_pow₀ T.oneR))

end Clock
end Goldbach.Arithmetic.Terminal.Scale
end

noncomputable section
namespace Goldbach.Arithmetic.EqualEdge
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Cone ProbeCalculus NumberField Finset Fan Real
open scoped Classical BigOperators

variable {K E : Type} [Field K] [NumberField K] {η h κ : ℝ} {n : ℕ}
  (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ)) (g : Stretch η) (hk : 0 < κ)
  (G : Grid h (windows s g n hk))

theorem window_left (i : E) (hi : (s i).lo < (s i).hi) :
    (windows s g n hk i).lo ≤ unitAt κ n*(s i).lo := by
  have h : (actualBand s i).lo = (s i).lo := by simp only [actualBand,dif_pos hi]
  apply (log_le_log_iff (windows s g n hk i).pos (mul_pos (unit_pos hk n) (s i).pos)).mp
  rw [low_eq,h,Real.log_mul (unit_pos hk n).ne' (s i).pos.ne']
  exact add_le_of_nonpos_right (drift g n).1

theorem window_right (i : E) (hi : (s i).lo < (s i).hi) :
    unitAt κ n*(s i).hi ≤ (windows s g n hk i).hi := by
  have h : (actualBand s i).hi = (s i).hi := by simp only [actualBand,dif_pos hi]
  have hp := (s i).pos.trans hi
  apply (log_le_log_iff (mul_pos (unit_pos hk n) hp) (windows s g n hk i).hi_pos).mp
  rw [high_eq,h,Real.log_mul (unit_pos hk n).ne' hp.ne']
  exact le_add_of_nonneg_right (drift g n).2

theorem window_gap {x : ℝ} (hx : 0 ≤ x) {i j : E}
    (hi : (s i).lo < (s i).hi) (hj : (s j).lo < (s j).hi)
    (he : x*(windows s g n hk i).hi ≤ (windows s g n hk j).lo) :
    x*(s i).lo ≤ (s j).lo := by
  have ha := (mul_le_mul_of_nonneg_left hi.le (unit_pos hk n).le).trans
    (window_right (n := n) s g hk i hi)
  apply le_of_mul_le_mul_left _ (unit_pos hk n)
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left ha hx).trans (he.trans (window_left s g hk j hj))

theorem mother_to_window {x : ℝ} (hx : 0 ≤ x) {i j : E}
    (he : x*(G.mother i).hi ≤ (G.mother j).lo) :
    x*(windows s g n hk i).hi ≤ (windows s g n hk j).lo :=
  (mul_le_mul_of_nonneg_left (Band.le_iff.mp (G.cover i)).2 hx).trans
    (he.trans (Band.le_iff.mp (G.cover j)).1)

end Goldbach.Arithmetic.EqualEdge
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Inputs
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open WindowPrice Cone ProbeCalculus NumberField Finset Board Mixer Fan Batch EqualEdge Scale
open scoped Classical BigOperators

variable {K B J E : Type} [Field K] [NumberField K]
  [Fintype B] [Fintype J] [DecidableEq J] [Fintype E]
  {n k r : ℕ} {C ℓ η W z x : ℝ} {u : E → Period.Band Gal(K/ℚ)}
  {q : B → E → ℕ} (A : Inputs u q J n k C ℓ η W z)

def spacing (o : J) (r : ℕ) : Prop :=
  ∀ j, j ≠ o → ∃ a,
    (A.V (o,a)).lo < (A.V (o,a)).hi ∧ (A.V (j,a)).lo < (A.V (j,a)).hi ∧
    (r:ℝ)^500*(windows A.V A.g n A.hk (o,a)).hi ≤ (windows A.V A.g n A.hk (j,a)).lo

theorem spacing_of_mother (o : J)
    (h : ∀ j, j ≠ o → ∃ a,
      (A.V (o,a)).lo < (A.V (o,a)).hi ∧ (A.V (j,a)).lo < (A.V (j,a)).hi ∧
      (r:ℝ)^500*(A.grid.mother (o,a)).hi ≤ (A.grid.mother (j,a)).lo) : A.spacing o r := by
  intro j hj
  obtain ⟨a,hn,ho,hd⟩ := h j hj
  exact ⟨a,hn,ho,mother_to_window A.V A.g A.hk A.grid (by positivity) hd⟩

variable {A} (o : J) (F : Clock r x) {v : J → ℝ} {hv : ∀ j, 0 < v j}
  (hm : A.V = moved u v hv) (hs : A.spacing o r)

include hm F hs
theorem ratio_bound (j : J) (hj : j ≠ o) : (r:ℝ)^250*v o ≤ v j := by
  obtain ⟨a,hn,ho,hd⟩ := hs j hj
  have he := window_gap (n := n) A.V A.g A.hk (by positivity : (0:ℝ) ≤ (r:ℝ)^500) hn ho hd
  rw [hm] at he
  change (r:ℝ)^500*((u a).lo*v o) ≤ (u a).lo*v j at he
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ F.oneR (by decide : 250 ≤ 500))
    (hv o).le).trans ?_
  rw [mul_left_comm] at he
  exact le_of_mul_le_mul_left he (u a).pos

theorem spaced (hu : ∀ k, 1/(u k).lo ≤ (r:ℝ)) (hc : 1/v o ≤ r) :
    (∀ i, 1/(A.V i).lo ≤ (r:ℝ)^10) ∧ A.separate o r := by
  have he := F.calibrate o v hv hu hc (ratio_bound o F hm hs)
  unfold separate
  rw [hm]
  exact he

end Goldbach.Arithmetic.Terminal.Inputs
end

/-!
# 同一条整值历史上的联合上侧

Route 发给下侧的页、实际母窗和叶在这里原样使用。
从首叶的三倍储备推出各行最后一轮的球形界。
共同深度上侧不要求预先提供逐叶或逐窗价格。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Inputs
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width
open TreePrice TreePrice.Depth TreePrice.Zoom Launch Scale EqualEdge
open Real (log)
open scoped Classical BigOperators

variable {K B J E : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Fintype B] [Fintype E] [Fintype J] [DecidableEq J]
  {M : Mixer B} {k a r D l : ℕ} {η C ℓ W z h x : ℝ}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ}
  {w : FinPlace K} [NeZero (D^l)]
  {A : Inputs u q J (a+1) k C ℓ η W z}
  {i : J → Row B} {e : (J → Row B) → ℝ}

namespace Route
variable (X : A.Route w D l r i)

theorem reserved {R C₀ ε : ℝ} (ha : X.G.Bounds R ε C₀)
    (hr : 3*ModO.repConstant A.β ≤ R) : (A.R i).Shaped ε := by
  have hs := TreePrice.start_uniform A.β A.hb ha hr l
  have hq := hs.iterate A.hb X.v.resPrime.val X.v.resPrime.property.two_le (rounds X.t i)
  rw [X.leaves] at hq
  exact hq.shaped A.hb

include X in
theorem final_width :
    (2:ℝ)^(a+1)*(A.R i).width = W + boost z i := by
  rw [← X.leaves,raised_width _ _ _ A.hb,mul_add]
  exact congrArg₂ (· + ·) X.base_width.symm (count_boost i X.period).symm

variable (F : Deep M K E r (a+1) k x C ℓ η W z h)
include F X

theorem min_width : (r:ℝ)^3 ≤ (A.R i).width := by
  have hb : 0 ≤ boost z i := by
    unfold boost
    refine sum_nonneg fun j _ => ?_
    rcases i j with t|t|t
    · exact F.z0
    · exact le_rfl
    · exact le_rfl
  have hw : W ≤ 2^(a+1)*(A.R i).width := by
    rw [X.final_width]
    exact le_add_of_nonneg_right hb
  simpa only [add_zero] using F.time.thickness F.lo F.mult hw (le_refl (0:ℝ))

theorem max_width (hj : Fintype.card J ≤ r) : (A.R i).width ≤ 2*(r:ℝ)^101 := by
  rw [← X.leaves]
  exact X.last_le F hj

theorem measured {ε : ℝ} (hj : Fintype.card J ≤ r) (hs : A.step = 1/(16*(A.b:ℝ)))
    (he : 0 ≤ ε) (he' : ε ≤ r) :
    Chorus.Size (A.R i) ε A.step (tolerance r) := by
  have hb : 0 < (A.b:ℝ) := by exact_mod_cast A.hb
  have hl : log A.b ≤ r := ((Real.log_le_iff_le_exp hb).mpr (A.hbox i).length).trans F.width
  rw [hs]
  exact F.time.measured A.hb hl ((X.min_width F).trans (le_add_of_nonneg_right he))
    (F.time.thickness_top (X.max_width F hj) he')

end Route

variable (F : Deep M K E r (a+1) k x C ℓ η W z h)
  (X : ∀ i, A.Route w D l r i) (hj : Fintype.card J ≤ r)
  (hb : (r:ℝ)^810 ≤ A.b) (hη : η = ((A.b:ℝ)^4)⁻¹)
  (hs : A.step = 1/(16*(A.b:ℝ)))
  (hu : Span u r) (hv : ∀ i, 1/(A.V i).lo ≤ (r:ℝ)^10)
  (hd : DisjointTags A.V)

include F X hj hb hη hs hu hv hd

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1100000 in
theorem route_schedule (he : ∀ i, 0 ≤ e i) (he' : ∀ i, e i ≤ r) :
    A.ScheduleBound e ((r:ℝ)^10) r x := by
  have hf : A.step ≤ ((r:ℝ)^360)⁻¹ := by
    rw [hs,← one_div]
    have hr := F.time.pos
    exact one_div_le_one_div_of_le (by positivity)
      (((pow_le_pow_right₀ F.time.oneR (by decide : 360 ≤ 810)).trans hb).trans
        (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)))
  have hr := (le_self_pow₀ F.time.oneR (by decide : (810:ℕ) ≠ 0)).trans hb
  exact ⟨F.time,hf,fun i hi => (F.time.mesh8 hf).trans (hu.minimum A.hv i hi),
    (F.time.spread hr F.mult A.g hη).trans_eq hs.symm,F.time.inverse hv,hd,
    F.cost_control hu A.hv hj,F.mult,fun i => (X i).measured F hj hs (he i) (he' i)⟩

variable [IsTotallyComplex K] {j s P : ℕ} [NeZero P] {ρ : ℝ}
  (m : J → Bool) (Y : Schedule.Layout M ρ s j (M.notch u q))
  (T : Glass.Realization K) (H y d : ℝ)
  (V : Finset (FinPlace K))
  (χ : (K →+* ℂ) → Gal(K/ℚ)) (hχ : ∀ σ, χ σ*χ σ = 1)
  (hconj : ∀ σ, ComplexEmbedding.IsConj σ (χ σ))
  (r₀ : Gal(K/ℚ) ≃ (K →+* ℂ))

include hconj

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1300000 in
theorem route_price {R C₀ ε : ℝ} (he : 0 ≤ ε) (he' : ε ≤ r)
    (ha : ∀ i, (X i).G.Bounds R ε C₀) (hr : 3*ModO.repConstant A.β ≤ R) :
    (∑ v ∈ V, v.place.weight * (A.value M m Y T.posted P H y d -
      A.local_value M m Y T P H y d v)) ≤
      A.whole_cost χ hχ r₀ (fun _ => ε) + (r:ℝ)⁻¹ := by
  have Z := route_schedule (e := fun _ => ε) F X hj hb hη hs hu hv hd
    (fun _ => he) (fun _ => he')
  exact A.common_price M (fun _ => ε) m Y T P H y d V χ hχ hconj r₀ Z
    (fun i => (X i).reserved (ha i) hr)

omit hv

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1700000 in
theorem route_current (Φ : (J → Row B) → ℝ) {R C₀ ε : ℝ} (he : 0 ≤ ε) (he' : ε ≤ r)
    (ha : ∀ i, (X i).G.Bounds R ε C₀) (hr : 3*ModO.repConstant A.β ≤ R)
    (o : J) {v : J → ℝ} {hv : ∀ j, 0 < v j}
    (hm : A.V = moved u v hv) (hg : A.spacing o r)
    (hu' : ∀ k, 1/(u k).lo ≤ (r:ℝ)) (hc : 1/v o ≤ r) :
    (∑ v ∈ V, v.place.weight * (A.tally M P H y Φ T.posted.C -
      A.tally M P H y Φ (T.posted.W v A.κ))) ≤
      A.current_cost χ hχ r₀ (fun _ => ε) o + 2/r := by
  obtain ⟨hi,ho⟩ := spaced o F.time hm hg hu' hc
  have Z := route_schedule (e := fun _ => ε) F X hj hb hη hs hu hi hd
    (fun _ => he) (fun _ => he')
  exact A.focus_price χ hχ r₀ (fun _ => ε) o M Z hi ho T P H y V hconj Φ
    (fun i => (X i).reserved (ha i) hr)

end Goldbach.Arithmetic.Terminal.Inputs
end

/-!
# 直接使用逐轮释放页的几何分离

取每一位置均为同一源行的字。输入正宽给出一个带号。
按路径求和的恒等式在每个位置都给出携带该带号的活跃叶。
页的时间次序遂同时保证所有旧列与当前列的间隔。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Inputs
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width
open TreePrice TreePrice.Depth TreePrice.Zoom Launch Scale EqualEdge
open Real (log)
open scoped Classical BigOperators

variable {K B J E : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Fintype B] [Fintype E] [Fintype J] [DecidableEq J]
  {k a r m : ℕ} {η C ℓ W z : ℝ}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ}
  (A : Inputs u q J (a+1) k C ℓ η W z)
  {b : B} {v : FinPlace K}

theorem source_band (h : 0 < src u q b) :
    ∃ e, 0 < q b e ∧ (u e).lo < (u e).hi := by
  by_contra hn
  have he : src u q b = 0 := by
    unfold src Period.Family.width
    refine sum_eq_zero fun e _ => ?_
    rcases Nat.eq_zero_or_pos (q b e) with h₀|hp
    · simp [withOrders,Period.Band.width,h₀]
    have hu : (u e).hi = (u e).lo := le_antisymm
      (not_lt.mp fun hlt => hn ⟨e,hp,hlt⟩) (u e).ordered
    simp [withOrders,Period.Band.width,hu,div_self (u e).pos.ne']
  exact h.ne' he

theorem aligned_active {i : J × E} (hi : (u i.2).lo < (u i.2).hi) :
    (A.V i).lo < (A.V i).hi := by
  rw [← one_lt_div (A.V i).pos,A.hv i]
  exact (one_lt_div (u i.2).pos).mpr hi

theorem source_mark {e : E} (hp : 0 < q b e) (hu : (u e).lo < (u e).hi) (j : J) :
    ∃ t, 0 < A.activeAt (fun _ => .inl b) t (j,e) := by
  have hh : 0 < ∑ t, A.a (fun _ => .inl b) t (j,e) := by
    have he := congrFun (A.he (fun _ => .inl b)) (j,e)
    rw [Finset.sum_apply] at he
    rw [he]
    exact hp
  have hi := A.aligned_active (i := (j,e)) hu
  by_contra hn
  apply hh.ne'
  refine sum_eq_zero fun t _ => ?_
  have he : ¬ 0 < A.activeAt (fun _ => .inl b) t (j,e) := fun h => hn ⟨t,h⟩
  simpa only [activeAt,Function.comp_apply,Fan.live,if_pos hi,not_lt,Nat.le_zero] using he

namespace Release
variable {A} (U : A.Release v (fun _ => .inl b) r m) (o : J)

def ordered : Prop :=
  ∀ j : J, j ≠ o → ∀ e t p,
    0 < A.activeAt (fun _ => .inl b) t (j,e) →
    0 < A.activeAt (fun _ => .inl b) p (o,e) →
    U.time t (j,e) < U.time p (o,e)

theorem ordered_of_blocks (a₀ : ℕ)
    (hold : ∀ j : J, j ≠ o → ∀ e t, 0 < A.activeAt (fun _ => .inl b) t (j,e) →
      U.time t (j,e) < a₀)
    (hnew : ∀ e t, 0 < A.activeAt (fun _ => .inl b) t (o,e) → a₀ ≤ U.time t (o,e)) :
    U.ordered o :=
  fun j hj e t p ht hp => (hold j hj e t ht).trans_le (hnew e p hp)

theorem spacing (hr : 0 < src u q b) (h : U.ordered o) : A.spacing o r := by
  obtain ⟨e,hp,hu⟩ := source_band hr
  obtain ⟨p,hp'⟩ := A.source_mark hp hu o
  have ht := U.last _ _ hp'
  have hh := U.now _ ht _ _ rfl hp'
  intro j hj
  obtain ⟨t,ht'⟩ := A.source_mark hp hu j
  have he := U.earlier _ ht _ _ (h j hj e t p ht' hp') ht'
  exact ⟨e,A.aligned_active hu,A.aligned_active hu,
    (mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ (r:ℝ)^500)).trans he⟩

end Release
end Goldbach.Arithmetic.Terminal.Inputs
end
end FileGBSpacing

section FileGBInvoice
/-!
# 当前列的行平均

每个位置有三类行。只有首类在该位置携带标记。
当前列与自己的宽度增量取对角项，其他位置按独立平均计算。
-/
noncomputable section
namespace Goldbach.Arithmetic.Board
open Mixer Finset
open scoped Classical BigOperators

variable {B J : Type} [Fintype B] [Fintype J] [DecidableEq J]
  (o : J) (f g : B → ℝ) (z : ℝ)

def source_pay : Row B → ℝ := Sum.elim f (fun _ => 0)

theorem source_total : scale B * (𝔼 i, source_pay f i) = ∑ b, f b := by
  rw [← count,Fintype.card_mul_expect]
  simp [Row,source_pay,Fintype.sum_sum_type]

theorem source_at [Nonempty B] : scale B * (𝔼 i : J → Row B, source_pay f (i o)) =
    ∑ b, f b := by
  rw [at_one o (source_pay f),source_total]

theorem average_gamma [Nonempty B] : (𝔼 i : Row B, gamma z i) = z/3 := by
  have hh : gamma (B := B) z = source_pay (fun _ : B => z) := by
    funext i
    rcases i with i|i|i <;> rfl
  have hp : 0 < (Fintype.card B:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [hh]
  apply mul_left_cancel₀ (show scale B ≠ 0 by unfold scale; positivity)
  rw [source_total,sum_const,card_univ,nsmul_eq_mul,scale]
  ring

theorem same_source [Nonempty B] :
    (𝔼 i : J → Row B, source_pay f (i o)*gamma z (i o)) =
      (𝔼 i : J → Row B, source_pay f (i o))*z := by
  rw [expect_mul]
  refine expect_congr rfl fun i _ => ?_
  rcases i o with b|b|b
  · rfl
  · simp only [source_pay,Sum.elim_inr,zero_mul]
  · simp only [source_pay,Sum.elim_inr,zero_mul]

theorem other_source [Nonempty B] {j : J} (hj : j ≠ o) :
    (𝔼 i : J → Row B, source_pay f (i o)*gamma z (i j)) =
      (𝔼 i : J → Row B, source_pay f (i o))*(z/3) := by
  have hz : (𝔼 i : Row B, (gamma z i-z/3)) = 0 := by
    rw [expect_sub_distrib,Fintype.expect_const,average_gamma,sub_self]
  have hh := off j o (source_pay f) (fun i => gamma z i-z/3) (Ne.symm hj) hz
  simp only [mul_sub,expect_sub_distrib,← expect_mul] at hh
  exact sub_eq_zero.mp hh

def mean_boost (J : Type) [Fintype J] (z : ℝ) := z + ((Fintype.card J:ℝ)-1)*(z/3)

theorem boost_sum [Nonempty B] :
    (𝔼 i : J → Row B, source_pay f (i o)*boost z i) =
      (𝔼 i : J → Row B, source_pay f (i o))*mean_boost J z := by
  let F (j : J) := 𝔼 i : J → Row B, source_pay f (i o)*gamma z (i j)
  have he : (𝔼 i : J → Row B, source_pay f (i o)*boost z i) = ∑ j, F j := by
    simp only [boost,mul_sum,expect_sum_comm,F]
  have hm : F o = (𝔼 i : J → Row B, source_pay f (i o))*z := same_source o f z
  have hu : ∑ j ∈ univ.erase o, F j =
      ∑ _j ∈ univ.erase o, (𝔼 i : J → Row B, source_pay f (i o))*(z/3) :=
    sum_congr rfl fun j hj => other_source o f z (mem_erase.mp hj).1
  have hj : 1 ≤ Fintype.card J := @Fintype.card_pos J _ ⟨o⟩
  rw [he,← add_sum_erase _ F (mem_univ o),hm,hu,sum_const,card_erase_of_mem (mem_univ o),
    card_univ,nsmul_eq_mul,Nat.cast_sub hj,Nat.cast_one,mean_boost]
  ring

theorem averaged_source [Nonempty B] (w p : ℝ) :
    scale B * (𝔼 i : J → Row B,
      (p*source_pay f (i o) + source_pay g (i o)*(w+boost z i))) =
    p*(∑ b, f b) + (∑ b, g b)*(w+mean_boost J z) := by
  simp only [mul_add,expect_add_distrib,← mul_expect,← expect_mul,
    boost_sum o g z]
  rw [← source_at o f,← source_at o g]
  ring

end Goldbach.Arithmetic.Board
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Inputs
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open WindowPrice Cone ProbeCalculus NumberField Finset Board Mixer Fan Batch EqualEdge Scale
open scoped Classical BigOperators

variable {K B J E U : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Fintype B] [Fintype J] [DecidableEq J] [Fintype E] [Fintype U]
  {n k : ℕ} {C ℓ η W z : ℝ}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ}
  (A : Inputs u q J n k C ℓ η W z) (o : J)
  (R : B → U → E → ℕ)

def local_order (i : J → Row B) (j : Path n) (x : E) := A.a i j (o,x)

def assigned : Prop :=
  ∀ (i : J → Row B) (b : B), i o = .inl b →
    ∃ π : Path n ≃ U, ∀ j, A.local_order o i j = R b (π j)

theorem sum_orders (i : J → Row B) :
    (∑ j, A.local_order o i j) = (i o).elim q (fun _ => 0) := by
  funext e
  have h := congrFun (A.he i) (o,e)
  rcases hi : i o with b|b <;>
    simpa only [local_order,Finset.sum_apply,initial,copies,hi,Sum.elim_inl,Sum.elim_inr,
      Pi.zero_apply] using h

theorem empty_order {i : J → Row B} {b : B ⊕ B} (hi : i o = .inr b) (j : Path n) :
    A.local_order o i j = 0 := by
  funext e
  have h := congrFun (A.sum_orders o i) e
  rw [hi,Sum.elim_inr,Finset.sum_apply,Pi.zero_apply] at h
  exact Nat.eq_zero_of_le_zero ((single_le_sum
    (s := univ) (f := fun t => A.local_order o i t e)
    (fun _ _ => Nat.zero_le _) (mem_univ j)).trans_eq h)

theorem depth_row (i : J → Row B) :
    (∑ j, depth (withOrders u (A.local_order o i j))) =
    source_pay (fun b => depth (withOrders u (q b))) (i o) := by
  rw [Chorus.depth_add u (A.local_order o i),A.sum_orders]
  rcases i o with b|b
  · rfl
  simp [source_pay,Period.Family.depth,withOrders,Period.Band.depth]

variable (χ : (K →+* ℂ) → Gal(K/ℚ)) (hχ : ∀ σ, χ σ*χ σ = 1)
  (r₀ : Gal(K/ℚ) ≃ (K →+* ℂ))

def cost_of (u : E → Period.Band Gal(K/ℚ)) (q : E → ℕ) :=
  contribution (fun σ => χ (r₀ σ)) (fun σ => hχ (r₀ σ))
    (Chorus.discriminant K) (withOrders u q)

theorem empty_cost (u : E → Period.Band Gal(K/ℚ)) : cost_of χ hχ r₀ u 0 = 0 := by
  have h (F : Form Gal(K/ℚ)) : F.onBands (withOrders u 0) = 0 := by
    simp [Form.onBands,Form.total,Form.cross,Form.pair,Goldbach.Cubic.Period.Arch.cell,withOrders]
  simp [cost_of,contribution,archGamma,sqMass,h]

def per_source (u : E → Period.Band Gal(K/ℚ)) (b : B) :=
  ∑ j, cost_of χ hχ r₀ u (R b j)

theorem row_arch (ha : A.assigned o R) (i : J → Row B) :
    (∑ j, cost_of χ hχ r₀ u (A.local_order o i j)) =
      source_pay (per_source R χ hχ r₀ u) (i o) := by
  rcases hi : i o with b|b
  · obtain ⟨π,hπ⟩ := ha i b hi
    refine Fintype.sum_equiv π _ (fun t => cost_of χ hχ r₀ u (R b t)) fun j => ?_
    rw [hπ]
  simp only [source_pay,Sum.elim_inr,A.empty_order o hi,empty_cost,sum_const_zero]

variable [IsTotallyComplex K]
set_option maxHeartbeats 1250000 in
theorem row_cost {v : ℝ} (hv : 0 < v) (hm : ∀ a, A.V (o,a) = (u a).move v hv)
    (ha : A.assigned o R) (ε : ℝ) (i : J → Row B) :
    v*(∑ j, A.current_leaf χ hχ r₀ (fun _ => ε) o i j) =
      source_pay (per_source R χ hχ r₀ u) (i o) +
      source_pay (fun b => depth (withOrders u (q b))) (i o)*((A.R i).width+ε) := by
  rw [mul_sum,← A.row_arch o R χ hχ r₀ ha i,← A.depth_row o i,sum_mul,
    ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [A.current_scaled χ hχ r₀ (fun _ => ε) o hv hm,mul_div_cancel₀ _ hv.ne']
  rfl

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1500000 in
theorem current_invoice [Nonempty B] {v : ℝ} (hv : 0 < v)
    (hm : ∀ a, A.V (o,a) = (u a).move v hv)
    (ha : A.assigned o R) (ε : ℝ)
    (hw : ∀ i, (2:ℝ)^n*(A.R i).width = W+boost z i) :
    Board.scale B * (v*A.current_cost χ hχ r₀ (fun _ => ε) o) =
      2^n*(∑ b, per_source R χ hχ r₀ u b) +
      depthSum u q * (W + 2^n*ε + mean_boost J z) := by
  let f := per_source R χ hχ r₀ u
  let g := fun b => depth (withOrders u (q b))
  refine Eq.trans ?_ (averaged_source o f g z (W+2^n*ε) (2^n))
  rw [current_cost,mul_left_comm v,mul_expect,mul_expect]
  apply congrArg (Board.scale B * ·)
  refine expect_congr rfl fun i _ => ?_
  rw [A.row_cost o R χ hχ r₀ hv hm ha ε i,
    show W + 2^n*ε + boost z i = (2:ℝ)^n*((A.R i).width+ε) by rw [mul_add,hw]; ring]
  unfold f g
  ring

end Goldbach.Arithmetic.Terminal.Inputs
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Inputs
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width
open TreePrice TreePrice.Depth TreePrice.Zoom Launch Scale EqualEdge
open scoped Classical BigOperators

variable {K B J E U : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  [Fintype B] [Fintype E] [Fintype J] [DecidableEq J] [Fintype U]
  {M : Mixer B} {k a r D l j s P : ℕ} [NeZero P] {η C ℓ W z h x ρ : ℝ}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ}
  {w : FinPlace K} [NeZero (D^l)]
  {A : Inputs u q J (a+1) k C ℓ η W z}
  (F : Deep M K E r (a+1) k x C ℓ η W z h)
  (X : ∀ i, A.Route w D l r i)
  (Φ : (J → Row B) → ℝ)
  (T : Glass.Realization K) (H y : ℝ)
  (V : Finset (FinPlace K))
  (χ : (K →+* ℂ) → Gal(K/ℚ)) (hχ : ∀ σ, χ σ*χ σ = 1)
  (hconj : ∀ σ, ComplexEmbedding.IsConj σ (χ σ))
  (r₀ : Gal(K/ℚ) ≃ (K →+* ℂ))

include F hconj
set_option maxRecDepth 4500 in
set_option maxHeartbeats 1900000 in
theorem settled (hj : Fintype.card J ≤ r) (hb : (r:ℝ)^810 ≤ A.b)
    (hη : η = ((A.b:ℝ)^4)⁻¹) (hs : A.step = 1/(16*(A.b:ℝ)))
    (hu : Span u r) (hd : DisjointTags A.V)
    {R C₀ ε : ℝ} (he : 0 ≤ ε) (he' : ε ≤ r)
    (ha : ∀ i, (X i).G.Bounds R ε C₀) (hr : 3*ModO.repConstant A.β ≤ R)
    (o : J) {v : J → ℝ} {hv : ∀ j, 0 < v j}
    (hm : A.V = moved u v hv) (hg : A.spacing o r)
    (hu' : ∀ k, 1/(u k).lo ≤ (r:ℝ)) (hc : 1/v o ≤ r)
    (L : B → U → E → ℕ) (hL : A.assigned o L) :
    Board.scale B * (v o * ∑ p ∈ V, p.place.weight * (A.tally M P H y Φ T.posted.C -
      A.tally M P H y Φ (T.posted.W p A.κ))) ≤
      2^(a+1)*(∑ b, per_source L χ hχ r₀ u b) +
      depthSum u q * (W + 2^(a+1)*ε + mean_boost J z) + Board.scale B*(v o*(2/r)) := by
  let _ : Nonempty B := ⟨M.root⟩
  have hp := route_current (P := P) F X hj hb hη hs hu hd T H y V χ hχ hconj r₀ Φ
    he he' ha hr o hm hg hu' hc
  have h₀ : 0 ≤ Board.scale B := by unfold Board.scale; positivity
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (hv o).le) h₀).trans_eq ?_
  have hm' (i : E) : A.V (o,i) = (u i).move (v o) (hv o) := by rw [hm]; rfl
  rw [mul_add (v o),mul_add (Board.scale B),
    A.current_invoice o L χ hχ r₀ (hv o) hm' hL ε (fun i => (X i).final_width)]

end Goldbach.Arithmetic.Terminal.Inputs
end

/-!
# 把当列的自身宽度并入有限接触

每叶的宽度为 y 乘群阶，z 等于树的叶数乘 y。
当列自身的 z 与该叶无穷项合并，留下同一个 Reading 的 W 及实际有限位费用。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Inputs
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic.Period Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open Goldbach.Cubic.Period.LatticeData
open NumberField Finset Mixer Board
open scoped Classical BigOperators

variable {K B E U : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Fintype B] [Fintype E] [Fintype U]
  (u : E → Band Gal(K/ℚ)) (q : B → E → ℕ) (R : B → U → E → ℕ)
  (χ : (K →+* ℂ) → Gal(K/ℚ)) (hχ : ∀ σ, χ σ*χ σ = 1)
  (r₀ : Gal(K/ℚ) ≃ (K →+* ℂ)) (D : Reading K) (x : ℝ)

theorem change_conjugation {c c' : Gal(K/ℚ) → Gal(K/ℚ)}
    (h : c = c') (hc : ∀ i, c i*c i = 1) (hc' : ∀ i, c' i*c' i = 1) :
    archGamma c hc u = archGamma c' hc' u := by
  subst c'
  rfl

theorem leaf_balance (hd : D.main.disc = Chorus.discriminant K)
    (hc : D.main.conj = fun g => χ (r₀ g))
    (f : E → ℕ) {y : ℝ} (hy : width (withOrders u f) = Fintype.card Gal(K/ℚ)*y) :
    cost_of χ hχ r₀ u f + depth (withOrders u f)*y =
      D.W x (withOrders u f) + recorded D x u f := by
  have hh := D.balance x (withOrders u f)
  have ha := change_conjugation (withOrders u f) hc D.main.invol (fun g => hχ (r₀ g))
  rw [Reading.gamma,ha,hd] at hh
  have hm : width (withOrders u f)*depth (withOrders u f) / Fintype.card Gal(K/ℚ) =
      depth (withOrders u f)*y := by
    have hp : (0:ℝ) < Fintype.card Gal(K/ℚ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [hy,div_eq_iff hp.ne']
    ring
  unfold cost_of contribution recorded
  rw [hm]
  linarith only [hh]

theorem depth_recover (hq : ∀ b, ∑ j, R b j = q b) :
    (∑ b, ∑ j, depth (withOrders u (R b j))) = depthSum u q := by
  unfold depthSum
  refine sum_congr rfl fun b _ => ?_
  rw [← hq b]
  simp only [depth,withOrders,Band.depth,Finset.sum_apply,Nat.cast_sum,sum_mul]
  rw [sum_comm]

def leaf_read := ∑ b, ∑ j, D.W x (withOrders u (R b j))

def leaf_contact := ∑ b, ∑ j, recorded D x u (R b j)

set_option maxHeartbeats 850000 in
theorem bill_balance (hd : D.main.disc = Chorus.discriminant K)
    (hc : D.main.conj = fun g => χ (r₀ g)) (hq : ∀ b, ∑ j, R b j = q b)
    {y : ℝ} (hy : ∀ b j, width (withOrders u (R b j)) = Fintype.card Gal(K/ℚ)*y)
    {m z : ℝ} (hz : z = m*y) :
    m*(∑ b, per_source R χ hχ r₀ u b) + depthSum u q * z =
      m*(leaf_read u R D x + leaf_contact u R D x) := by
  have h (b : B) (j : U) :=
    leaf_balance u χ hχ r₀ D x hd hc (R b j) (hy b j)
  have hs := sum_congr (s₁ := univ) rfl (fun b _ =>
    sum_congr (s₁ := univ) rfl (fun j _ => h b j))
  simp only [sum_add_distrib,← sum_mul,depth_recover u q R hq] at hs
  unfold per_source leaf_read leaf_contact
  rw [← hs,hz]
  ring

variable [LinearOrder Gal(K/ℚ)]
  (L : ∀ p : Nat.Primes, ℝ → LatticeData p)
  (P : ∀ v : FinPlace K, Prism v.resPrime K)
  (F : FormData K) (p : ℕ) {N : ℕ}

theorem leaf_book (hL : ∀ p, (L p x).covers u) (ht : capIndex u ≤ N)
    (hd : ∀ t : ℕ, t.Prime → F.cutoff < t → ¬ (t:ℤ) ∣ discr K) :
    Book.total (Book.run F.cutoff p N)
      (fun v => ∑ b, ∑ j, amount L P x u (R b j) v) =
        leaf_contact u R (Book.data L P F p) x := by
  let a : B × U → E → ℕ := fun i => R i.1 i.2
  simpa only [a,Fintype.sum_prod_type,leaf_contact] using
    (Mixer.sum_fees L P F p x u a hL ht hd)

end Goldbach.Arithmetic.Terminal.Inputs
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Inputs
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open Goldbach.Cubic.Period.LatticeData
open WindowPrice Cone ProbeCalculus NumberField Finset Board Mixer Fan Batch EqualEdge Scale
open scoped Classical BigOperators

variable {K B J E U V : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Fintype B] [Fintype J] [DecidableEq J] [Fintype E] [Fintype U] [Fintype V]
  {n k : ℕ} {C ℓ η W z : ℝ}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ}
  {A : Inputs u q J n k C ℓ η W z} {o : J}
  {R : B → U → E → ℕ}

theorem assigned.total (h : A.assigned o R) (b : B) :
    (∑ j, R b j) = q b := by
  let i : J → Row B := fun _ => .inl b
  obtain ⟨π,hπ⟩ := h i b rfl
  rw [← Equiv.sum_comp π (R b)]
  exact (sum_congr rfl fun p _ => (hπ p).symm).trans (A.sum_orders o i)

def duplicate (V : Type) (R : B → U → E → ℕ) (b : B) (j : V × U) := R b j.2

theorem duplicate_total (V : Type) [Fintype V] (h : ∀ b, ∑ j, R b j = q b) (b : B) (a : E) :
    (∑ j, duplicate V R b j) a = Fintype.card V*q b a := by
  rw [Fintype.sum_prod_type]
  simp only [duplicate,h,sum_const,card_univ,Pi.smul_apply,smul_eq_mul]

theorem repeated_read (V : Type) [Fintype V] (D : Period.Reading K) (x : ℝ) :
    leaf_read u (duplicate V R) D x = Fintype.card V*leaf_read u R D x := by
  simp only [leaf_read,Fintype.sum_prod_type,duplicate,sum_const,card_univ,
    nsmul_eq_mul,Finset.mul_sum]

theorem repeated_contact (V : Type) [Fintype V] (D : Period.Reading K) (x : ℝ) :
    leaf_contact u (duplicate V R) D x = Fintype.card V*leaf_contact u R D x := by
  simp only [leaf_contact,Fintype.sum_prod_type,duplicate,sum_const,card_univ,
    nsmul_eq_mul,Finset.mul_sum]

def old_mean (J : Type) [Fintype J] (z : ℝ) := ((Fintype.card J:ℝ)-1)*(z/3)

variable (χ : (K →+* ℂ) → Gal(K/ℚ)) (hχ : ∀ σ, χ σ*χ σ = 1)
  (r₀ : Gal(K/ℚ) ≃ (K →+* ℂ)) (D : Period.Reading K) (x : ℝ)

set_option maxHeartbeats 1100000 in
theorem price_identity (hR : A.assigned o R) (hd : D.main.disc = Chorus.discriminant K)
    (hc : D.main.conj = fun g => χ (r₀ g))
    {y : ℝ} (hy : ∀ b j, width (withOrders u (R b j)) = Fintype.card Gal(K/ℚ)*y)
    (hz : z = (2:ℝ)^n*y) (ε : ℝ) :
    (2:ℝ)^n*(∑ b, per_source R χ hχ r₀ u b) +
      depthSum u q * (W + 2^n*ε + mean_boost J z) =
    (2:ℝ)^n*(leaf_read u R D x + leaf_contact u R D x) +
      depthSum u q * (W + 2^n*ε + old_mean J z) := by
  rw [← bill_balance u q R χ hχ r₀ D x hd hc hR.total hy hz]
  unfold mean_boost old_mean
  ring

set_option maxHeartbeats 1450000 in
theorem repeated_price (V : Type) [Fintype V] (hR : A.assigned o (duplicate V R))
    (hd : D.main.disc = Chorus.discriminant K)
    (hc : D.main.conj = fun g => χ (r₀ g))
    {y : ℝ} (hy : ∀ b j, width (withOrders u (R b j)) = Fintype.card Gal(K/ℚ)*y)
    (hz : z = (2:ℝ)^n*y) (ε : ℝ) :
    (2:ℝ)^n*(∑ b, per_source (duplicate V R) χ hχ r₀ u b) +
      depthSum u q * (W + 2^n*ε + mean_boost J z) =
    (2:ℝ)^n*Fintype.card V*(leaf_read u R D x + leaf_contact u R D x) +
      depthSum u q * (W + 2^n*ε + old_mean J z) := by
  rw [price_identity χ hχ r₀ D x hR hd hc (y := y) (fun b j => hy b j.2) hz ε,
    repeated_read,repeated_contact,← mul_add,mul_assoc ((2:ℝ)^n)]

end Goldbach.Arithmetic.Terminal.Inputs
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Inputs
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width
open TreePrice TreePrice.Depth TreePrice.Zoom Launch Scale EqualEdge
open OAI.NumberTheory.Beal.Jets Goldbach.Cubic.Period.LatticeData
open scoped Classical BigOperators

variable {K B J E U : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  [Fintype B] [Fintype E] [Fintype J] [DecidableEq J] [Fintype U] [LinearOrder Gal(K/ℚ)]
  {M : Mixer B} {k a r D l j s P : ℕ} [NeZero P] {η C ℓ W z h x ρ : ℝ}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ}
  {w : FinPlace K} [NeZero (D^l)]
  {A : Inputs u q J (a+1) k C ℓ η W z}
  (F : Deep M K E r (a+1) k x C ℓ η W z h)
  (X : ∀ i, A.Route w D l r i)
  (Φ : (J → Row B) → ℝ)
  (T : Glass.Realization K) (H y : ℝ)
  (V : Finset (FinPlace K))
  (χ : (K →+* ℂ) → Gal(K/ℚ)) (hχ : ∀ σ, χ σ*χ σ = 1)
  (hconj : ∀ σ, ComplexEmbedding.IsConj σ (χ σ))
  (r₀ : Gal(K/ℚ) ≃ (K →+* ℂ))

include F hχ hconj
set_option maxRecDepth 4500 in
set_option maxHeartbeats 2400000 in
theorem joint_book (hj : Fintype.card J ≤ r) (hb : (r:ℝ)^810 ≤ A.b)
    (hη : η = ((A.b:ℝ)^4)⁻¹) (hs : A.step = 1/(16*(A.b:ℝ)))
    (hu : Span u r) (hd : DisjointTags A.V)
    {R C₀ ε : ℝ} (he : 0 ≤ ε) (he' : ε ≤ r)
    (ha : ∀ i, (X i).G.Bounds R ε C₀) (hr : 3*ModO.repConstant A.β ≤ R)
    (o : J) {v : J → ℝ} {hv : ∀ j, 0 < v j}
    (hm : A.V = moved u v hv) (hg : A.spacing o r)
    (hu' : ∀ k, 1/(u k).lo ≤ (r:ℝ)) (hc : 1/v o ≤ r)
    (I : Type) [Fintype I] (L : B → U → E → ℕ) (hL : A.assigned o (duplicate I L))
    (mesh : ∀ p : Nat.Primes, ℝ → Period.LatticeData p)
    (labs : ∀ v : FinPlace K, Prism v.resPrime K)
    (G : Period.FormData K) (p N : ℕ) (x₀ : ℝ)
    (hD : G.disc = Chorus.discriminant K) (hG : G.conj = fun g => χ (r₀ g))
    {y₀ : ℝ} (hy : ∀ b j, width (withOrders u (L b j)) = Fintype.card Gal(K/ℚ)*y₀)
    (hz : z = (2:ℝ)^(a+1)*y₀) (hcov : ∀ t, (mesh t x₀).covers u)
    (hcap : capIndex u ≤ N)
    (hbad : ∀ t : ℕ, t.Prime → G.cutoff < t → ¬ (t:ℤ) ∣ discr K) :
    Board.scale B * (v o * ∑ p ∈ V, p.place.weight * (A.tally M P H y Φ T.posted.C -
      A.tally M P H y Φ (T.posted.W p A.κ))) ≤
    2^(a+1)*Fintype.card I*(leaf_read u L (Period.Book.data mesh labs G p) x₀ +
      Period.Book.total (Period.Book.run G.cutoff p N)
        (fun t => ∑ b, ∑ j, Period.LatticeData.amount mesh labs x₀ u (L b j) t)) +
    depthSum u q * (W + 2^(a+1)*ε + old_mean J z) + Board.scale B*(v o*(2/r)) := by
  have hh := settled (P := P) F X Φ T H y V χ hχ hconj r₀ hj hb hη hs hu hd
    he he' ha hr o hm hg hu' hc (duplicate I L) hL
  have heq := repeated_price χ hχ r₀ (Period.Book.data mesh labs G p) x₀ I hL hD hG hy hz ε
  rw [leaf_book u L x₀ mesh labs G p hcov hcap hbad]
  exact hh.trans_eq (congrArg (· + Board.scale B*(v o*(2/r))) heq)

end Goldbach.Arithmetic.Terminal.Inputs
end
end FileGBInvoice

section FileGBHorizon
/-!
# 从一张原始叶表同时造出全部历史

原始低位资料、处、周期、叶宽与选择误差先固定。
层数、行指数、批宽和共同树深同步增长。公共频率在其后任取正数。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width Filter
open TreePrice TreePrice.Depth TreePrice.Zoom Launch EqualEdge
open Real (log)
open scoped Classical BigOperators

variable {K B E U : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Fintype B] [Fintype E] [Fintype U] {D a ν : ℕ} [NeZero D]
  {ε : ℝ} {L : Low K D} {v : FinPlace K}
  {Y : Grounds L v.resPrime.val ε} {M : Mixer B}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ} {R : B → U → E → ℕ}
  {P : LeafPeriod u R v.resPrime (frob v)}

def multiple (q : B → E → ℕ) (ν : ℕ) (b : B) (e : E) := ν^2*q b e

abbrev Leaves (U : Type) (ν : ℕ) := Fin (ν^2) × U

abbrev repeated (R : B → U → E → ℕ) (ν : ℕ) := Inputs.duplicate (Fin (ν^2)) R

theorem repeat_sum (ht : ∀ b, ∑ j, R b j = q b) (ν : ℕ) (b : B) :
    ∑ j, repeated R ν b j = multiple q ν b := by
  funext e
  simpa only [multiple,Fintype.card_fin] using Inputs.duplicate_total (Fin (ν^2)) ht b e

theorem repeat_count (hn : 2^(a+1) = ν^2*Fintype.card U) :
    Fintype.card (Leaves U ν) = 2^(a+1) := by
  unfold Leaves
  rw [Fintype.card_prod,Fintype.card_fin,hn]

structure Trial (Y : Grounds L v.resPrime.val ε) (P : LeafPeriod u R v.resPrime (frob v))
    (q : B → E → ℕ) (M : Mixer B) (a ν : ℕ) where
  Z : Stock Y (a+1) (turns D (2^ν) (a+1)) ν
  layout : Stations Z u (multiple q ν) (repeated R ν)
  work : Runtime Z (P.duplicate (Fin (ν^2))) M
  span : Span u (2^ν)
  positive : 0 < ε
  small : ε ≤ ((2^ν:ℕ):ℝ)

set_option maxRecDepth 5200 in
set_option maxHeartbeats 2300000 in
theorem trials (L : Low K D) (M : Mixer B) (P : LeafPeriod u R v.resPrime (frob v))
    (he : 0 < ε) (hc : v.resPrime.val.Coprime D)
    (ha : v.abv (NumberField.discr K) = 1)
    (hu : ∀ e, (u e).lo < (u e).hi) (hd : DisjointTags u)
    (hr : ∀ b j e, R b j e ≤ 1) (ht : ∀ b, ∑ j, R b j = q b)
    (hy : ∀ b j, Period.Family.width (withOrders u (R b j)) =
      Fintype.card Gal(K/ℚ)*log v.resPrime.val) :
    ∃ Y : Grounds L v.resPrime.val ε, ∀ᶠ ν : ℕ in atTop,
      ∀ a : ℕ, 2^(a+1) = ν^2*Fintype.card U → ∀ κ : ℝ, 0 < κ →
      ∃ T : Trial Y P q M a ν, T.layout.κ = κ := by
  obtain ⟨Y⟩ := grounds L v.resPrime.property.pos he
  refine ⟨Y,?_⟩
  have hg : Tendsto (fun ν : ℕ => (2:ℕ)^ν) atTop atTop :=
    tendsto_atTop.2 fun n => (eventually_ge_atTop n).mono
      fun t h => h.trans t.lt_two_pow_self.le
  have hw : ∀ᶠ r : ℕ in atTop, (log v.resPrime.val * v.place.weight)⁻¹ ≤ (r:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [price_parameters M u (Fintype.card U) (log v.resPrime.val) ε Y.positive,
    Y.eventually_large,hg.eventually P.eventually_fits,hg.eventually hw]
    with ν h hY hf hw'
  obtain ⟨F,hν,hU,hp,he',hs,_⟩ := h
  intro a hn κ hk
  obtain ⟨Z⟩ := stock F hY hν (F.duplicate_count hn hU) v.resPrime.property.two_le rfl
  have hp₀ := (Real.log_pos (Jets.prime_gt v.resPrime)).le
  have H : Calibrated M E Y a ν :=
    F.calibration hn hU F.box_nonneg F.box_le hp₀ hp Z.lower Z.upper
  obtain ⟨D₀,hD⟩ := station_all Z κ hk hu hd
    (show ∀ b j e, repeated R ν b j e ≤ 1 from fun b j e => hr b j.2 e) (repeat_sum ht ν)
  refine ⟨⟨Z,D₀,⟨H,?_,hc,ha,hw',repeat_count hn,fun b j => hy b j.2⟩,
    hs,he,he'⟩,hD⟩
  exact ⟨hf.min,hf.small,hf.high⟩

theorem depth_for_powers {d z : ℕ} (hd : 0 < d) (hz : Fintype.card U = 2^z) :
    ∃ a : ℕ, 2^(a+1) = ((2^d:ℕ)^2)*Fintype.card U := by
  refine ⟨d*2+z-1,?_⟩
  rw [hz,← pow_mul,← pow_add,Nat.sub_add_cancel (by omega : 1 ≤ d*2+z)]

namespace Trial
variable (T : Trial Y P q M a ν)

include T in
theorem card : Fintype.card (Leaves U ν) = 2^(a+1) := T.work.count

def numbering : Path (a+1) ≃ Leaves U ν :=
  Fintype.equivOfCardEq ((Fan.cardinal _).trans T.card.symm)

include T in
theorem binary : 2^(a+1) = ν^2*Fintype.card U := by
  have h := T.card
  unfold Leaves at h
  rw [Fintype.card_prod,Fintype.card_fin] at h
  exact h.symm

def letter {j : ℕ}
    (hf : (2:ℝ)^j*2^ν ≤ (v.resPrime.val:ℝ)^(ν^2*Fintype.card U)) :
    Ticket B (Leaves U ν) a ν v.resPrime.val :=
  ⟨Letter.power (fun _ => T.numbering) (by rw [T.binary]; exact hf),⟨0,by positivity⟩⟩

end Trial
end Goldbach.Arithmetic.Terminal.Scale.BatchWidth
end

/-!
# 同一试验的起表、平移矩形和当前列定位
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width
open TreePrice TreePrice.Depth TreePrice.Zoom Launch EqualEdge Moving
open Real (log)
open scoped Classical BigOperators

variable {K B E U : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Fintype B] [Fintype E] [Fintype U] {D a ν s m f : ℕ} [NeZero D]
  {ε w : ℝ} {L : Low K D} {v : FinPlace K}
  {Y : Grounds L v.resPrime.val ε} {M : Mixer B}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ} {R : B → U → E → ℕ}
  {P : LeafPeriod u R v.resPrime (frob v)}
  (T : Trial Y P q M a ν)

abbrev OptionAt (B U : Type) (a ν p : ℕ) := Ticket B (Leaves U ν) a ν p

def input (c : Fin s → OptionAt B U a ν v.resPrime.val) (hs : s ≤ 2^ν) :=
  T.layout.tableAt c hs

theorem assigned (c : Fin s → OptionAt B U a ν v.resPrime.val) (hs : s ≤ 2^ν)
    (o : Fin s) : (T.input c hs).assigned o (repeated R ν) := by
  intro i b hb
  obtain ⟨π,hπ⟩ := T.layout.arranged c hs i o b hb
  exact ⟨π,fun t => funext (hπ t)⟩

include T in
theorem input_width (b : B) :
    src u (multiple q ν) b = finrank ℚ K*((2:ℝ)^(a+1)*log v.resPrime.val) :=
  T.work.stageSource T.layout b

theorem spaced (c : Fin (s+1) → OptionAt B U a ν v.resPrime.val) (hs : s+1 ≤ 2^ν) :
    (T.input c hs).spacing 0 (2^ν) := by
  let i : Fin (s+1) → Row B := fun _ => .inl M.root
  have hp : 0 < src u (multiple q ν) M.root := by
    rw [T.input_width]
    exact mul_pos (Nat.cast_pos.mpr Module.finrank_pos)
      (mul_pos (by positivity) (Real.log_pos (Jets.prime_gt v.resPrime)))
  apply (T.work.stagePages T.layout c hs i).spacing 0 hp
  intro j hj e t b _ _
  have hh := T.work.fit.stationEarlier (slotMap c) (Fin.pos_of_ne_zero hj)
  have hlt := (T.work.fit.stationSeparated (slotMap c)).larger hh
  have hmem : j ∈ sources i := mem_sources.mpr ⟨M.root,rfl⟩
  exact tick_strict hmem hlt

variable (Ξ : PriceSystem K) [NeZero m]
  (hm : m ∣ D) (hf : (f:ℝ)*log m ≤ ((2^ν:ℕ):ℝ)) (hw : w ≤ ((2^ν:ℕ):ℝ))

include hm hf hw
set_option maxRecDepth 4500 in
set_option maxHeartbeats 1500000 in
theorem start (c : Fin 0 → OptionAt B U a ν v.resPrime.val) :
    table ((2^ν:ℕ)^6) (fun i j => (T.input c (Nat.zero_le _)).shortage Ξ (powers m f j)
      (((2^ν:ℕ):ℝ)^300) (((2^ν:ℕ):ℝ)^250) (Scale.depth (2^ν) w i)) ≤ 1 := by
  letI : NeZero (Purse.modulus D (turns D (2^ν) (a+1)) a) :=
    ⟨pow_ne_zero _ (NeZero.ne D)⟩
  exact T.Z.opening u (T.layout.drawing c) (T.layout.localGrid c (Nat.zero_le _))
    Ξ T.work.time hm hf hw

set_option maxRecDepth 5500 in
set_option maxHeartbeats 2500000 in
theorem box_ready (c : Fin s → OptionAt B U a ν v.resPrime.val) (hs : s ≤ 2^ν)
    {ρ : ℝ} {l j a' b' : ℕ}
    (G : Schedule.Layout M ρ l j (M.notch u (multiple q ν)))
    (hρ : 0 < ρ) (hG : 1+G.U ≤ (ν:ℝ)^10) (hw₀ : 0 ≤ w)
    (ha : (a':ℝ) ≤ (ν:ℝ)^10*((2^ν:ℕ):ℝ)^2) (hb : b' ≤ 1) :
    Box (T.input c hs) G Ξ (powers m f) (2^ν) a' b' ((ν:ℝ)^10) (((2^ν:ℕ):ℝ)^300)
      (((2^ν:ℕ):ℝ)^250) (((2^ν:ℕ):ℝ)^6) w := by
  letI : NeZero (Purse.modulus D (turns D (2^ν) (a+1)) a) :=
    ⟨pow_ne_zero _ (NeZero.ne D)⟩
  have hj : Fintype.card (Fin s) ≤ 2^ν := by simpa only [Fintype.card_fin] using hs
  refine Box.from_routes T.work.time G Ξ (powers m f) (T.work.stageRoutes T.layout c hs)
    T.Z.size rfl rfl rfl (by positivity) hj T.input_width hρ hG hb ?_
      (T.Z.divides T.work.time hm hf)
  intro i hi
  exact ⟨by positivity,(T.work.time.time.ceiling hj hG hw ha hi).trans
    (pow_le_pow_right₀ T.work.time.time.oneR (by decide : 9 ≤ 250))⟩

end Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
end

/-!
# 同一试验实际候选的上侧

当前列放在第零位，整条旧历史按原长度 s 计价。
一次取全部所需的有限处集合，副本倍数和标签宽度均已代入。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width
open TreePrice TreePrice.Depth TreePrice.Zoom Launch EqualEdge
open OAI.NumberTheory.Beal.Jets Goldbach.Cubic.Period.LatticeData
open Real (log)
open scoped Classical BigOperators

variable {K B E U : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  [Fintype B] [Fintype E] [Fintype U] [LinearOrder Gal(K/ℚ)]
  {D a ν s m l j : ℕ} [NeZero D] [NeZero m]
  {ε ρ : ℝ} {L : Low K D} {v : FinPlace K}
  {Y : Grounds L v.resPrime.val ε} {M : Mixer B}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ} {R : B → U → E → ℕ}
  {P : LeafPeriod u R v.resPrime (frob v)}
  (T : Trial Y P q M a ν)

include T in
theorem width_leaf (b : B) (j : U) :
    Period.Family.width (withOrders u (R b j)) = Fintype.card Gal(K/ℚ)*log v.resPrime.val := by
  have hν : 0 < ν := by
    by_contra! h
    have h₀ := Nat.eq_zero_of_le_zero h
    have hb := T.work.time.time.rank
    rw [h₀] at hb
    norm_num at hb
  exact T.work.per_leaf b (⟨0,pow_pos hν _⟩,j)

theorem previous (s : ℕ) (z : ℝ) : Inputs.old_mean (Fin (s+1)) z = s*(z/3) := by
  rw [Inputs.old_mean,Fintype.card_fin,Nat.cast_succ,add_sub_cancel_right]

set_option maxRecDepth 6400 in
set_option maxHeartbeats 3300000 in
theorem upper_at (c : Fin (s+1) → OptionAt B U a ν v.resPrime.val) (hs : s+1 ≤ 2^ν)
    (Φ : (Fin (s+1) → Row B) → ℝ)
    (A : Glass.Realization K) (H y : ℝ) (V : Finset (FinPlace K))
    (χ : (K →+* ℂ) → Gal(K/ℚ)) (hχ : ∀ σ, χ σ*χ σ = 1)
    (hconj : ∀ σ, ComplexEmbedding.IsConj σ (χ σ)) (r₀ : Gal(K/ℚ) ≃ (K →+* ℂ))
    (rates : ∀ p : Nat.Primes, ℝ → Goldbach.Cubic.Period.LatticeData p)
    (labs : ∀ w : FinPlace K, Prism w.resPrime K)
    (F : Period.FormData K) (p N : ℕ) (x : ℝ)
    (hD : F.disc = Chorus.discriminant K) (hG : F.conj = fun g => χ (r₀ g))
    (hcov : ∀ t, (rates t x).covers u) (hcap : capIndex u ≤ N)
    (hbad : ∀ t : ℕ, t.Prime → F.cutoff < t → ¬ (t:ℤ) ∣ NumberField.discr K) :
    Board.scale B * (∑ w ∈ V, w.place.weight * ((T.input c hs).tally M m H y Φ A.posted.C -
      (T.input c hs).tally M m H y Φ (A.posted.W w (T.input c hs).κ))) ≤
    2^(a+1)*((ν^2:ℕ):ℝ)*(Inputs.leaf_read u R (Period.Book.data rates labs F p) x +
      Period.Book.total (Period.Book.run F.cutoff p N)
        (fun t => ∑ b, ∑ j, Period.LatticeData.amount rates labs x u (R b j) t)) +
    depthSum u (multiple q ν) * (target Y.w D (2^ν) (a+1) + 2^(a+1)*ε +
      s*((2^(a+1)*log v.resPrime.val)/3)) + Board.scale B*(2/((2^ν:ℕ):ℝ)) := by
  have hj : Fintype.card (Fin (s+1)) ≤ 2^ν := by simpa only [Fintype.card_fin] using hs
  have hc : 1/Station.loc (slotMap c) (0 : Fin (s+1)) ≤ ((2^ν:ℕ):ℝ) := by
    rw [Station.loc_zero,div_one]
    exact T.work.fit.rank
  have ht := Inputs.joint_book (A := T.input c hs) (P := m) T.work.time
    (T.work.stageRoutes T.layout c hs) Φ A H y V χ hχ hconj r₀ hj T.Z.size rfl rfl
    T.span (T.work.stageEnds T.layout c hs).2.2 T.positive.le T.small
    (T.work.stageBounds T.layout c hs) Y.triple 0
    (v := Station.loc (slotMap c)) (hv := Station.loc_pos (slotMap c)) rfl (T.spaced c hs)
    T.work.fit.initial hc (Fin (ν^2)) R (T.assigned c hs 0)
    rates labs F p N x hD hG T.width_leaf rfl hcov hcap hbad
  simpa only [Station.loc_zero,one_mul,Fintype.card_fin,previous] using ht

set_option maxRecDepth 6400 in
set_option maxHeartbeats 3300000 in
theorem upper (c : Fin (s+1) → OptionAt B U a ν v.resPrime.val) (hs : s+1 ≤ 2^ν)
    (mix : Fin (s+1) → Bool) (G : Schedule.Layout M ρ l j (M.notch u (multiple q ν)))
    (A : Glass.Realization K) (H y d : ℝ) (V : Finset (FinPlace K))
    (χ : (K →+* ℂ) → Gal(K/ℚ)) (hχ : ∀ σ, χ σ*χ σ = 1)
    (hconj : ∀ σ, ComplexEmbedding.IsConj σ (χ σ)) (r₀ : Gal(K/ℚ) ≃ (K →+* ℂ))
    (rates : ∀ p : Nat.Primes, ℝ → Goldbach.Cubic.Period.LatticeData p)
    (labs : ∀ w : FinPlace K, Prism w.resPrime K)
    (F : Period.FormData K) (p N : ℕ) (x : ℝ)
    (hD : F.disc = Chorus.discriminant K) (hG : F.conj = fun g => χ (r₀ g))
    (hcov : ∀ t, (rates t x).covers u) (hcap : capIndex u ≤ N)
    (hbad : ∀ t : ℕ, t.Prime → F.cutoff < t → ¬ (t:ℤ) ∣ NumberField.discr K) :
    Board.scale B * (∑ w ∈ V, w.place.weight * ((T.input c hs).value M mix G A.posted m H y d -
      (T.input c hs).local_value M mix G A m H y d w)) ≤
    2^(a+1)*((ν^2:ℕ):ℝ)*(Inputs.leaf_read u R (Period.Book.data rates labs F p) x +
      Period.Book.total (Period.Book.run F.cutoff p N)
        (fun t => ∑ b, ∑ j, Period.LatticeData.amount rates labs x u (R b j) t)) +
    depthSum u (multiple q ν) * (target Y.w D (2^ν) (a+1) + 2^(a+1)*ε +
      s*((2^(a+1)*log v.resPrime.val)/3)) + Board.scale B*(2/((2^ν:ℕ):ℝ)) :=
  T.upper_at (m := m) c hs (height (board M u (multiple q ν) mix G) d)
    A H y V χ hχ hconj r₀ rates labs F p N x hD hG hcov hcap hbad

end Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
end

/-!
# 选择真正的分裂处并在原格上启动

在给出恒等算术 Frobenius 的同一个素理想上，实际 frob 由
Fontaine.unram_ext 确定。任意正指数的补段都可同时使用。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Arch
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width Filter Jets
open Real (log)
open scoped Classical BigOperators

variable {K B : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Fintype B]
  {p : Nat.Primes} {v : FinPlace K}

theorem actual_frob (hu : ¬ (v.resPrime.val:ℤ) ∣ NumberField.discr K)
    (he : IsArithFrobAt ℤ (1 : Gal(K/ℚ)) v.asIdeal) : frob v = 1 := by
  apply (Prism.branchEquiv (Prism.atPlace v)).injective
  apply Fontaine.unram_ext (Prism.unit_place v hu)
  intro x
  rw [Prism.branchEquiv_apply,Prism.branchEquiv_apply]
  have hz : ‖Prism.atPlace v (frob v x) - (Prism.atPlace v x)^v.resPrime.val‖ < 1 := by
    rw [← map_pow,← map_sub,Prism.norm_atPlace]
    exact frob_spec v x
  refine Prism.residue_join hz ?_
  rw [norm_sub_rev]
  exact Prism.residue_place v he x

theorem actual_place (hu : ¬ (p.val:ℤ) ∣ NumberField.discr K)
    (he : ∃ Q ∈ (Ideal.span {(p.val:ℤ)}).primesOver (𝓞 K),
      IsArithFrobAt ℤ (1 : Gal(K/ℚ)) Q) :
    ∃ v : FinPlace K, v.resPrime = p ∧ frob v = 1 ∧ v.abv (NumberField.discr K) = 1 := by
  obtain ⟨Q,hQ,hf⟩ := he
  obtain ⟨v,hv,hp⟩ := as_place p.property hQ
  have h : ¬ (v.resPrime.val:ℤ) ∣ NumberField.discr K := by rwa [hp]
  refine ⟨v,Subtype.ext hp,actual_frob h (by rwa [hv]),?_⟩
  rw [← Prism.norm_atPlace_int]
  exact Prism.unit_place v h

variable {ι : B → Type} [∀ b, Fintype (ι b)] {z N D : ℕ} [NeZero D] {ε : ℝ}
  {w : Cap.Window} {f : ∀ b, ι b → Period.Band Gal(K/ℚ)}

def tiles (w : Cap.Window) (f : ∀ b, ι b → Period.Band Gal(K/ℚ)) (p : Nat.Primes) (N : ℕ) :=
  Cap.Grid.u w f ((p.val:ℝ)^N)

def bits (w : Cap.Window) (f : ∀ b, ι b → Period.Band Gal(K/ℚ)) (z : ℕ) :=
  fun b (j : Fin z) => Cap.Grid.a w f b j

theorem bits_total (h : Cap.Route.Valid w f z) (b : B) :
    ∑ j, bits w f z b j = Cap.Grid.q w f z b := by
  funext e
  rw [Finset.sum_apply]
  exact Cap.Grid.a_sum h b e

theorem bits_count (w : Cap.Window) (f : ∀ b, ι b → Period.Band Gal(K/ℚ)) (z : ℕ)
    (b : B) (j : Fin z) (e : Cap.Grid.E w f) : bits w f z b j e ≤ 1 := by
  rcases Cap.Grid.a_binary w f b j e with h|h
  · exact h.le.trans (by decide : (0:ℕ) ≤ 1)
  exact h.le

theorem tile_width (h : Cap.Route.Valid w f z) (hw : w.hi = p.val*w.lo)
    (N : ℕ) (b : B) (j : Fin z) :
    Period.Family.width (Period.Family.withOrders (tiles w f p N) (bits w f z b j)) =
      Fintype.card Gal(K/ℚ)*log p.val :=
  Cap.Grid.leaf_width_all h (pow_pos (zero_lt_one.trans (Jets.prime_gt p)) N) hw b j

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem grid_trials (M : Mixer B) (hD : 1 < D) (he : 0 < ε) (hc : p.val.Coprime D)
    (hu : ¬ (p.val:ℤ) ∣ NumberField.discr K)
    (hf : ∃ Q ∈ (Ideal.span {(p.val:ℤ)}).primesOver (𝓞 K),
      IsArithFrobAt ℤ (1 : Gal(K/ℚ)) Q)
    (h : Cap.Route.Valid w f z) (hw : w.hi = p.val*w.lo) (hN : 0 < N) :
    ∃ (v : FinPlace K) (_ : v.resPrime = p) (L : Low K D)
      (Y : Grounds L v.resPrime.val ε)
      (P : LeafPeriod (tiles w f p N) (bits w f z) v.resPrime (frob v)),
      ∀ᶠ ν : ℕ in atTop, ∀ a : ℕ, 2^(a+1) = ν^2*z → ∀ κ : ℝ, 0 < κ →
        ∃ T : Trial Y P (Cap.Grid.q w f z) M a ν, T.layout.κ = κ := by
  obtain ⟨v,hv,hg,ha⟩ := actual_place hu hf
  subst p
  obtain ⟨L⟩ := Width.low_exists (K := K) hD
  let P := LeafPeriod.tiles w f z v.resPrime hw N hN (frob v) (by rw [hg,one_pow])
  have hX : w.hi/w.lo ≤ (v.resPrime.val:ℝ)^N := by
    rw [hw,mul_div_cancel_right₀ _ w.pos.ne']
    exact le_self_pow₀ (Jets.prime_gt v.resPrime).le hN.ne'
  obtain ⟨Y,hY⟩ := trials L M P he hc ha
    (fun e => (Cap.Grid.unit_positive (v := f) hX e).2.1)
    (Cap.Grid.disjoint hX f) (bits_count w f z) (bits_total h) (tile_width h hw N)
  refine ⟨v,rfl,L,Y,P,?_⟩
  exact hY.mono fun ν hh a hn => hh a (by rwa [Fintype.card_fin])

end Goldbach.Arithmetic.Terminal.Scale.BatchWidth
end
end FileGBHorizon
