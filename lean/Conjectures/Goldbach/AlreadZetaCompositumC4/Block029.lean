import Conjectures.Goldbach.AlreadZetaCompositumC4.Block027
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block028
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block023
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block022

section FileGBReady
/-!
# 真实未截顶读数的择史与平移

史长允许为零。树、前缀、信号和实际读数仍有字面定义，
只有计算统一预算时才把结束时的顶改成截断值。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open ProbeCalculus Cone NumberField WindowPrice Finset Board Mixer Module Fan Batch EqualEdge
open Real (log exp)
open scoped Classical BigOperators

variable {K B J E : Type} [Field K] [NumberField K]
  [Fintype B] [Fintype J] [DecidableEq J] [Fintype E] {I : Sector}
  {b n k l j p : ℕ} {η κ C ℓ H h d w W z ρ L : ℝ}

theorem count_le (a : Path n → E → ℕ) :
    activeCount a ≤ 2^n * Fintype.card E := by
  refine (Finset.sum_le_sum (s := univ) (g := fun _ => Fintype.card E)
    (f := fun i => (univ.filter (fun e => 0 < a i e)).card)
    (fun i _ => Finset.card_le_univ _)).trans_eq ?_
  rw [sum_const,card_univ,Fan.cardinal,smul_eq_mul]

def margin (J E : Type) [Fintype J] [Fintype E] (n : ℕ) (H h : ℝ) :=
  H * (((2:ℝ)^n*(Fintype.card J*Fintype.card E:ℝ)) * (4*h))

structure Inputs (u : E → Period.Band Gal(K/ℚ)) (q : B → E → ℕ)
    (J : Type) [Fintype J] (n k : ℕ) (C ℓ η W z : ℝ) where
  b : ℕ
  hb : 0 < b
  I : Sector
  β : Basis (K →+* ℂ) ℤ (𝓞 K)
  c : J → ℕ
  R : (J → Row B) → Leaf K b
  S : (J → Row B) → ℕ → Stage K b
  V : J × E → Period.Band Gal(K/ℚ)
  g : Stretch η
  κ : ℝ
  hk : 0 < κ
  T : (J → Row B) → Tree η n I
  a : (J → Row B) → Path n → J × E → ℕ
  hv : aligned u V
  hc : ∀ i, 1 ≤ c i
  hs : ∀ i, (c i:ℝ)*2^k ≤ exp z
  ha : ∀ y j i, a y j i ≤ 1
  he : ∀ y, ∑ j, a y j = initial (copies J q) y
  hsize : ∀ y, (2:ℝ)^n*(R y).width ≤ W + boost z y
  hbox : ∀ y, RangeBound (R y) (S y) β C ℓ
  step : ℝ
  grid : Grid step (windows V g n hk)

namespace Inputs
variable {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ}
  (A : Inputs u q J n k C ℓ η W z)
  (M : Mixer B) (m : J → Bool) (Y : Schedule.Layout M ρ l j (M.notch u q))
  (Ξ : PriceSystem K) (P : ℕ) [NeZero P]

def activeAt (x : J → Row B) := live A.V ∘ A.a x

def value (H h d : ℝ) :=
  color A.V A.β C ℓ H P h M A.c A.R A.S A.T A.activeAt
    (height (board M u q m Y) d) Ξ.C A.grid.mother

def nominal (H h d : ℝ) :=
  score M u q m A.c Y A.R A.S A.β A.V A.g A.hk A.T A.a Ξ C ℓ H h d P

set_option maxHeartbeats 1020000 in
theorem compare (hH : 0 ≤ H) (h d : ℝ) :
    A.value M m Y Ξ P H h d ≤ A.nominal M m Y Ξ P H h d ∧
      A.nominal M m Y Ξ P H h d ≤ A.value M m Y Ξ P H h d + margin J E n H A.step := by
  have he := compare_color A.V A.β C ℓ H P h M A.c A.R A.S A.T A.activeAt
    (height (board M u q m Y) d) Ξ.C A.grid Ξ.C_transfer A.hb hH
  refine ⟨he.1,he.2.trans (add_le_add le_rfl ?_)⟩
  refine extra_bound H M A.activeAt A.grid hH ?_
  intro x
  have hu := count_le (A.activeAt x)
  rw [Fintype.card_prod] at hu
  exact_mod_cast hu

theorem below (hH : 0 ≤ H) (h d : ℝ) {x : ℝ}
    (hl : x ≤ A.nominal M m Y Ξ P H h d) :
    x - margin J E n H A.step ≤ A.value M m Y Ξ P H h d :=
  sub_le_iff_le_add.mpr (hl.trans (A.compare M m Y Ξ P hH h d).2)

set_option maxHeartbeats 1020000 in
theorem midway_value (hρ : 0 < ρ) (hd : 0 ≤ d)
    (hh : d + Fintype.card J*Y.U ≤ h) (hH : 3^n*h ≤ H)
    (hn : 4*(n:ℝ)*η ≤ 1) (hP : log P ≤ W) (hz : 0 ≤ z)
    (hx : ∀ i, src u q i = finrank ℚ K*z) :
    A.value M m Y Ξ P H h d -
        (d + Board.center (board M u q m Y))*(finrank ℚ K*(W-log P)) ≤
      rough M J C ℓ z (Fintype.card J*Y.U) (finrank ℚ K) n k +
        4*n*η*d*(finrank ℚ K*W) := by
  have hu : 0 ≤ Y.U := (Y.bot M.root).trans (M.peak u q Y hρ _)
  have hp : 0 ≤ h := (add_nonneg hd (mul_nonneg (Nat.cast_nonneg _) hu)).trans hh
  have hv := (A.compare M m Y Ξ P ((mul_nonneg (by positivity) hp).trans hH) h d).1
  exact (sub_le_sub hv le_rfl).trans
    (running M u q m A.c Y A.R A.S A.β A.V A.g A.hk A.T A.a Ξ P
      A.hb hρ hd hh hH hn A.hv hP hz A.hc A.hs A.ha A.he hx A.hsize A.hbox)

structure Limits (p : ℕ) (L : ℝ) : Prop where
  low : ∀ e, L ≤ (A.V e).lo
  distinct : Period.Arch.DisjointTags A.V
  contained : ∃ U : Band, U.hi ≤ (2:ℝ)^p * U.lo ∧
    ∀ i, Set.Ico (A.V i).lo (A.V i).hi ⊆ (U : Set ℝ)

variable [IsGalois ℚ K]

set_option maxHeartbeats 1350000 in
theorem final_value (hp : 6 ≤ p) (hl : 0 < L) (hlm : A.Limits p L)
    (hρ : 0 < ρ) (h0 : 0 ≤ w) (hd : w ≤ d)
    (hD : log (discr K).natAbs + log P + Fintype.card J*z ≤ (2:ℝ)^p*log 2)
    (hcap : log P + (2:ℝ)^n*(2*p*log 2) ≤ W)
    (hW : 0 ≤ W) (hz : 0 ≤ z)
    (hh : d + Fintype.card J*Y.U ≤ h) (hH : 3^n*h ≤ H)
    (hn : 4*(n:ℝ)*η ≤ 1) (hx : ∀ i, src u q i = finrank ℚ K*z) :
    A.value M m Y Ξ P H h d ≤
      Board.bill (src u q) (M.dst u q) Y.t (M.notch u q)
        (finrank ℚ K*(W-log P)) d Y.U m w (finrank ℚ K*toll M J C ℓ n k) +
      4*n*η*offset (board M u q m Y) d w*(finrank ℚ K*W) +
      Warm.cooling J E η n p L W z C := by
  have hu : 0 ≤ Y.U := (Y.bot M.root).trans (M.peak u q Y hρ _)
  have hn' : 0 ≤ h := (add_nonneg (h0.trans hd) (mul_nonneg (Nat.cast_nonneg _) hu)).trans hh
  have hv := (A.compare M m Y Ξ P ((mul_nonneg (by positivity) hn').trans hH) h d).1
  obtain ⟨U,hU,hV⟩ := hlm.contained
  exact hv.trans (ending M u q m A.c Y A.R A.S A.β A.V A.g A.hk A.T A.a Ξ P U
    A.hb hρ h0 hd hp hD hU hl hlm.low hlm.distinct A.hv hV hcap hW hz A.hc A.hs
    hh hH hn A.ha A.he hx A.hsize A.hbox)

end Inputs
end Goldbach.Arithmetic.Terminal
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open WindowPrice NumberField Finset Board Mixer Module Moving
open Real (log)
open scoped Classical BigOperators

variable {K B D E : Type} [Field K] [NumberField K] [Fintype B] [Fintype E]
  {n k l j p r m N : ℕ} {η C ℓ H h W z ρ L : ℝ}
  (M : Mixer B) {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ}
  (Y : Schedule.Layout M ρ l j (M.notch u q))
  (Ξ : PriceSystem K) (P : ℕ → ℕ) [∀ t, NeZero (P t)] (d : ℕ → ℝ)
  (mix : D → Bool) (live : List D → Prop)
  (A : ∀ s : List D, live s → s.length ≤ r → Inputs u q (Fin s.length) n k C ℓ η W z)

def prices (K : Type) [Field K] [NumberField K] (W : ℝ) (P : ℕ → ℕ) (t : ℕ) :=
  finrank ℚ K * (W - log (P t))

def actual (H h : ℝ) (s : List D) : Cell :=
  if hs : live s ∧ s.length ≤ r then
    fun i t => (A s hs.1 hs.2).value M (fun j => mix (s.get j)) Y Ξ (P t) H h (d i)
  else 0

theorem actual_eq (s : List D) (hs : live s) (hr : s.length ≤ r) (H h : ℝ) :
    actual M Y Ξ P d mix live A H h s =
      fun i t => (A s hs hr).value M (fun j => mix (s.get j)) Y Ξ (P t) H h (d i) := by
  rw [actual,dif_pos ⟨hs,hr⟩]

theorem start_eq (h0 : live []) (hH : 0 ≤ H) (h : ℝ) (i t : ℕ) :
    actual M Y Ξ P d mix live A H h [] i t =
      (A [] h0 (Nat.zero_le _)).nominal M (fun j => mix ([].get j)) Y Ξ (P t) H h (d i) := by
  rw [actual_eq _ _ _ _ _ _ _ _ _ h0 (Nat.zero_le _)]
  have hm := (A [] h0 (Nat.zero_le _)).compare M (fun j => mix ([].get j)) Y Ξ (P t) hH h (d i)
  have he : margin (Fin ([] : List D).length) E n H (A [] h0 (Nat.zero_le _)).step = 0 := by
    simp [margin]
  rw [he,add_zero] at hm
  exact le_antisymm hm.1 hm.2

variable [IsGalois ℚ K]

set_option maxHeartbeats 1600000 in
theorem choose_history
    (hρ : 0 < ρ) (hη : 0 ≤ η) (hW : 0 ≤ W) (hz : 0 ≤ z)
    (hN : 0 < N) (hr : 0 < r) (hp : 6 ≤ p) (hl : 0 < L)
    (hd : ∀ i < N, cutoff r m Y.U ≤ d i)
    (hh : ∀ i < N, d i + r*Y.U ≤ h) (hH : 3^n*h ≤ H)
    (hn : 4*(n:ℝ)*η ≤ 1) (hx : ∀ i, src u q i = finrank ℚ K*z)
    (hD : ∀ t < N, log (discr K).natAbs + log (P t) + r*z ≤ (2:ℝ)^p*log 2)
    (hcap : ∀ t < N, log (P t) + (2:ℝ)^n*(2*p*log 2) ≤ W)
    (hlm : ∀ s : List D, ∀ hs : live s, ∀ hr : s.length = r, (A s hs hr.le).Limits p L)
    (ok : List D → D → Prop) (h0 : live [])
    (next : ∀ s : List D, live s → s.length < r → ∀ c, ok s c → live (c::s))
    (base : List D → D → Cell) {e₀ e₁ : ℝ}
    (start : table N (fun i t => d i * prices K W P t) ≤
      table N (fun i t => (A [] h0 (Nat.zero_le _)).nominal M (fun j => mix ([].get j))
        Y Ξ (P t) H h (d i)) + e₀)
    (step : ∀ s : List D, live s → s.length < r → ∀ c, ok s c →
      table N (actual M Y Ξ P d mix live A H h s) ≤ table N (base s c) + e₁) :
    ∃ s : List D, live s ∧ s.length < r ∧ ∀ c, ok s c →
      shortfall N (actual M Y Ξ P d mix live A H h) base (M.fees u q Y mix (prices K W P))
        (Board.scale B) s c ≤
        allowance M u q Y C ℓ η L W z h (finrank ℚ K) n k r m p e₀ e₁ := by
  have hu : 0 ≤ Y.U := (Y.bot M.root).trans (M.peak u q Y hρ _)
  have hw := cutoff_nonneg (m := m) hr hu
  have hh₀ : 0 ≤ h :=
    (add_nonneg (hw.trans (hd 0 hN)) (mul_nonneg (Nat.cast_nonneg _) hu)).trans (hh 0 hN)
  have hH₀ : 0 ≤ H := (mul_nonneg (by positivity) hh₀).trans hH
  have hb (t : ℕ) (_ht : t < N) : prices K W P t ≤ finrank ℚ K * W :=
    mul_le_mul_of_nonneg_left (sub_le_self W
      (Real.log_nonneg (by exact_mod_cast NeZero.pos (P t)))) (Nat.cast_nonneg _)
  refine draw M u q Y n k m p hρ hη (Nat.cast_nonneg _) hW hN hr mix
    (prices K W P) d hb hd hh live ok h0 next _ base ?_ step ?_
  · have he : actual M Y Ξ P d mix live A H h [] =
        fun i t => (A [] h0 (Nat.zero_le _)).nominal M (fun j => mix ([].get j))
          Y Ξ (P t) H h (d i) := funext fun i => funext fun t =>
        start_eq M Y Ξ P d mix live A h0 hH₀ h i t
    rw [he]
    exact start
  intro s hs hlen i hi t ht
  rw [actual_eq M Y Ξ P d mix live A s hs hlen.le]
  exact (A s hs hlen.le).final_value M (fun j => mix (s.get j)) Y Ξ (P t) hp hl
    (hlm s hs hlen) hρ hw (hd i hi) (by rw [Fintype.card_fin,hlen]; exact hD t ht)
    (hcap t ht) hW hz (by rw [Fintype.card_fin,hlen]; exact hh i hi) hH hn hx

end Goldbach.Arithmetic.Terminal
end
end FileGBReady

section FileGBFine
/-!
# 共用升段时钟

将散度、取素、矩阵宽度、终端截尾及双平均账单放在同一计数尺度上。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open WindowPrice NumberField Finset Board Mixer Module Moving
open Real (log exp)
open scoped Classical BigOperators

structure Clock (r : ℕ) (x : ℝ) : Prop where
  rank : 120 ≤ (r:ℝ)
  one : 1 ≤ x
  exp : Real.exp 1 ≤ x
  lg : log r ≤ x
  power : x^8 ≤ r
  enough : (r:ℝ)^120 ≤ room r

variable {K B D E : Type} [Field K] [NumberField K] [Fintype B] [Fintype E]
  {n k l j r : ℕ} {η C ℓ H h W z ρ x e₀ e₁ : ℝ}

theorem clocks : ∀ᶠ t : ℕ in Filter.atTop, Clock (2^t) ((t:ℝ)^10) := by
  filter_upwards [clock] with t ht
  exact ⟨ht.1,ht.2.1,ht.2.2.1,ht.2.2.2.1,ht.2.2.2.2.1,ht.2.2.2.2.2⟩

namespace Clock
variable (F : Clock r x)
include F

theorem minR : 8 ≤ (r:ℝ) := by linarith only [F.rank]

theorem oneR : 1 ≤ (r:ℝ) := by linarith only [F.rank]

theorem pos : 0 < r := by exact_mod_cast (zero_lt_one.trans_le F.oneR)

theorem xpos : 0 < x := zero_lt_one.trans_le F.one

theorem le : x ≤ r := (le_self_pow₀ F.one (by decide : (8:ℕ) ≠ 0)).trans F.power

theorem mp : 6 ≤ places r := by
  have hr : 120 ≤ r := by exact_mod_cast F.rank
  exact le_trans (by decide : 6 ≤ 2*120^8) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr _))

theorem tiny (hη : η ≤ ((r:ℝ)^200)⁻¹) : η ≤ 1/2 := by
  refine hη.trans ?_
  simpa only [one_div] using (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2)
    ((by linarith only [F.minR] : 2 ≤ (r:ℝ)).trans
      (le_self_pow₀ F.oneR (by decide : (200:ℕ) ≠ 0))))

theorem small (hn : (n:ℝ) ≤ r) (hη : η ≤ ((r:ℝ)^200)⁻¹) :
    4*(n:ℝ)*η ≤ 1 := by
  have hr := zero_lt_one.trans_le F.oneR
  have he := (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 4)).trans
    (by simpa only [pow_one] using grow F.oneR (by decide : 1 < 200) 4 (by linarith only [F.minR]) : 4*(r:ℝ) ≤ (r:ℝ)^200)
  exact (mul_le_mul_of_nonneg_left hη (by positivity : (0:ℝ) ≤ 4*n)).trans
    ((mul_le_mul_of_nonneg_right he (by positivity)).trans_eq (mul_inv_cancel₀ (by positivity)))

end Clock

variable (M : Mixer B)

structure Resources (K E : Type) [Field K] [NumberField K] [Fintype E]
    (r n k : ℕ) (x C ℓ η W z h : ℝ) : Prop where
  time : Clock r x
  deg : (finrank ℚ K : ℝ) ≤ r
  cardB : (Fintype.card B : ℝ) ≤ r
  cardE : (Fintype.card E : ℝ) ≤ r
  bad : log (NumberField.discr K).natAbs ≤ r
  cheb : Warm.fixedCost+1 ≤ r
  width : C ≤ r
  c0 : 0 ≤ C
  l0 : 0 ≤ ℓ
  z0 : 0 ≤ z
  z1 : z ≤ r
  axis : finrank ℚ K*z ≤ x
  mult : (2:ℝ)^n ≤ r
  gain : (r:ℝ) ≤ 2^k
  cap : Terminal.cap M C ℓ (finrank ℚ K) n ≤ x
  eta0 : 0 ≤ η
  eta : η ≤ ((r:ℝ)^200)⁻¹
  height : h ≤ (r:ℝ)^50
  lo : (r:ℝ)^12 ≤ W
  hi : W ≤ (r:ℝ)^101

variable {M} {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ}
  (Y : Schedule.Layout M ρ l j (M.notch u q))

namespace Resources

variable (F : Resources M K E r n k x C ℓ η W z h)
include F

theorem wr : 0 ≤ W := (by positivity : 0 ≤ (r:ℝ)^12).trans F.lo

theorem depth : (n:ℝ) ≤ r :=
  (by exact_mod_cast n.lt_two_pow_self.le : (n:ℝ) ≤ 2^n).trans F.mult

theorem size : 4*(n:ℝ)*η ≤ 1 := F.time.small F.depth F.eta

theorem linear {d : ℝ} (hd : 0 ≤ d) (hh : d ≤ h) :
    4*n*η*d*(finrank ℚ K*W) ≤ 1 :=
  main_term F.time.minR F.depth F.eta F.deg (hh.trans F.height) F.hi hd (Nat.cast_nonneg _) F.wr

theorem src_bound (hx : ∀ i, src u q i = finrank ℚ K*z) :
    ∑ i, src u q i ≤ (r:ℝ)^3 := by
  simp_rw [hx,sum_const,card_univ,nsmul_eq_mul]
  refine (mul_le_mul F.cardB (F.axis.trans F.time.le)
    (mul_nonneg (Nat.cast_nonneg _) F.z0) (Nat.cast_nonneg _)).trans ?_
  rw [← sq]
  exact pow_le_pow_right₀ F.time.oneR (by decide)

theorem allowed (hρ : 0 < ρ) (hU : 1+Y.U ≤ x) (hh : 0 ≤ h)
    (hx : ∀ i, src u q i = finrank ℚ K*z) (h₀ : e₀ ≤ 1) (h₁ : e₁*x ≤ 1) :
    allowance M u q Y C ℓ η (bottom r) W z h (finrank ℚ K) n k r 120 (places r) e₀ e₁ ≤
      Board.scale B * (125/x) := by
  have hv := F.time
  have ha := allowance_bound (n := n) (k := k) (m := 120) (p := places r)
    M u q Y hv.pos hv.one hv.exp hρ hU hv.lg hv.power (Nat.cast_nonneg (finrank ℚ K))
    F.c0 F.l0 F.gain F.cap
    (full_bound hv.minR F.deg F.hi F.wr (F.src_bound hx) hv.le) (hv.tiny F.eta) (low r)
    (cool E hv.minR hv.enough F.mult F.cardE F.width F.cheb F.z1 F.hi)
    (F.linear hh le_rfl) h₀ h₁
  simpa only [Nat.cast_ofNat, show (120:ℝ)+5 = 125 by norm_num] using ha

end Resources

theorem limits {J : Type} [Fintype J] (A : Inputs u q J n k C ℓ η W z)
    (F : Clock r x) (hb : ∀ i, bottom r ≤ (A.V i).lo)
    (ht : ∀ i, (A.V i).hi ≤ room r)
    (hd : Period.Arch.DisjointTags A.V) :
    A.Limits (places r) (bottom r) := by
  have hrm : 1 < room r := by
    unfold room
    exact one_lt_pow₀ (by norm_num : (1:ℝ) < 2) (pow_ne_zero 8 F.pos.ne')
  have he : bottom r < room r := (inv_lt_one_of_one_lt₀ hrm).trans hrm
  refine ⟨hb,hd,⟨⟨bottom r,room r,low r,he⟩,(area r).symm.le,?_⟩⟩
  exact fun i _ hy => ⟨(hb i).trans hy.1,hy.2.trans_le (ht i)⟩

end Goldbach.Arithmetic.Terminal.Scale
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open WindowPrice NumberField Finset Board Mixer Module Moving
open Real (log)
open scoped Classical BigOperators

variable {K B D E : Type} [Field K] [NumberField K] [Fintype B] [Fintype E]
  {n k l j r : ℕ} {η C ℓ H h W z ρ x e₀ e₁ : ℝ}
  (M : Mixer B) {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ}
  (Y : Schedule.Layout M ρ l j (M.notch u q))
  (Ξ : PriceSystem K) (P : ℕ → ℕ) [∀ t, NeZero (P t)] (d : ℕ → ℝ)
  (mix : D → Bool) (live : List D → Prop)
  (A : ∀ s : List D, live s → s.length ≤ r → Inputs u q (Fin s.length) n k C ℓ η W z)
  [IsGalois ℚ K]

set_option maxHeartbeats 1200000 in
theorem select (F : Resources M K E r n k x C ℓ η W z h)
    (hρ : 0 < ρ) (hU : 1+Y.U ≤ x)
    (hd : ∀ i < r^6, (r:ℝ)^6 ≤ d i)
    (hh : ∀ i < r^6, d i + r*Y.U ≤ h) (hH : 3^n*h ≤ H)
    (hx : ∀ i, src u q i = finrank ℚ K*z)
    (hP : ∀ t < r^6, log (P t) ≤ (r:ℝ)^10)
    (hlm : ∀ s : List D, ∀ hs : live s, ∀ hr : s.length = r,
      let Z := (A s hs hr.le).V
      (∀ i, bottom r ≤ (Z i).lo) ∧ (∀ i, (Z i).hi ≤ room r) ∧ Period.Arch.DisjointTags Z)
    (ok : List D → D → Prop) (h0 : live [])
    (next : ∀ s : List D, live s → s.length < r → ∀ c, ok s c → live (c::s))
    (base : List D → D → Cell) (h₀ : e₀ ≤ 1) (h₁ : e₁*x ≤ 1)
    (start : table (r^6) (fun i t => d i * prices K W P t) ≤
      table (r^6) (fun i t => (A [] h0 (Nat.zero_le _)).nominal M (fun j => mix ([].get j))
        Y Ξ (P t) H h (d i)) + e₀)
    (step : ∀ s : List D, live s → s.length < r → ∀ c, ok s c →
      table (r^6) (actual M Y Ξ P d mix live A H h s) ≤ table (r^6) (base s c) + e₁) :
    ∃ s : List D, live s ∧ s.length < r ∧ ∀ c, ok s c →
      shortfall (r^6) (actual M Y Ξ P d mix live A H h) base
        (M.fees u q Y mix (prices K W P)) (Board.scale B) s c ≤
          Board.scale B * (125/x) := by
  have hv := F.time
  have hu : 0 ≤ Y.U := (Y.bot M.root).trans (M.peak u q Y hρ _)
  have hN : 0 < r^6 := pow_pos hv.pos _
  have ht := cutoff_le hv.rank hu (hU.trans hv.le)
  have hz : 0 ≤ h :=
    (add_nonneg ((by positivity : (0:ℝ) ≤ r^6).trans (hd 0 hN))
      (mul_nonneg (Nat.cast_nonneg _) hu)).trans (hh 0 hN)
  have hb : ∀ s : List D, ∀ hs : live s, ∀ hr : s.length = r,
      (A s hs hr.le).Limits (places r) (bottom r) := by
    intro s hs hr
    obtain ⟨ha,hb,hc⟩ := hlm s hs hr
    exact limits _ hv ha hb hc
  obtain ⟨s,hs,hr,hn⟩ := choose_history M Y Ξ P d mix live A hρ F.eta0 F.wr F.z0
    hN hv.pos hv.mp (low r) (fun i hi => ht.trans (hd i hi)) hh hH F.size hx
    (fun t ht => discr hv.minR hv.enough F.bad (hP _ ht) F.z1)
    (fun t ht => price hv.minR (hP _ ht) F.mult F.lo)
    hb ok h0 next base start step
  exact ⟨s,hs,hr,fun c hc => (hn c hc).trans (Resources.allowed Y F hρ hU hz hx h₀ h₁)⟩

end Goldbach.Arithmetic.Terminal.Scale
end
end FileGBFine

section FileGBDeep
/-!
# 原文前缀顶和标记顶

在 G 的二百五十次与三百次尺度上重作衰减项和扩窗项估计。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open WindowPrice NumberField Finset Board Mixer Module Moving
open Real (log exp)
open scoped Classical BigOperators

variable {K B D E : Type} [Field K] [NumberField K] [Fintype B] [Fintype E]
  {n k l j r : ℕ} {η C ℓ H h W z ρ x e₀ e₁ : ℝ}
  (M : Mixer B)

structure Deep (K E : Type) [Field K] [NumberField K] [Fintype E]
    (r n k : ℕ) (x C ℓ η W z h : ℝ) : Prop extends Resources M K E r n k x C ℓ η W z 0 where
  stronger : η ≤ ((r:ℝ)^400)⁻¹
  bound : h ≤ (r:ℝ)^250

variable {M} {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ}
  (Y : Schedule.Layout M ρ l j (M.notch u q))

namespace Deep

variable (F : Deep M K E r n k x C ℓ η W z h)
include F

theorem loss {d : ℝ} (hd : 0 ≤ d) (hh : d ≤ h) :
    4*n*η*d*(finrank ℚ K*W) ≤ 1 := by
  have hr := F.time.oneR
  have he := F.deg
  have hw := F.wr
  have hn := F.depth
  have hW := F.hi
  have ht : (4:ℝ)*n*d*(finrank ℚ K*W) ≤ (r:ℝ)^400 := by
    have hg := hh.trans F.bound
    calc
      _ ≤ 4*(r:ℝ)*(r:ℝ)^250*((r:ℝ)*r^101) := by gcongr
      _ = 4*(r:ℝ)^353 := by ring
      _ ≤ _ := grow hr (by decide) _ (by linarith only [F.time.minR])
  rw [show 4*n*η*d*(finrank ℚ K*W) = η*(4*n*d*(finrank ℚ K*W)) by ring]
  have hr' := F.time.pos
  exact (mul_le_mul F.stronger ht (by positivity) (by positivity)).trans_eq
    (inv_mul_cancel₀ (by positivity))

theorem at_depth {h₀ : ℝ} (hp : h₀ ≤ h) :
    Deep M K E r n k x C ℓ η W z h₀ :=
  ⟨F.toResources,F.stronger,hp.trans F.bound⟩

theorem markers :
    3^n*h ≤ (r:ℝ)^300 := by
  have hr := F.time.oneR
  have hpow : (3:ℝ)^n ≤ (r:ℝ)^2 := by
    refine (pow_le_pow_left₀ (by norm_num) (by norm_num : (3:ℝ) ≤ 2^2) n).trans ?_
    rw [← pow_mul,mul_comm 2 n,pow_mul]
    exact pow_le_pow_left₀ (by positivity) F.mult _
  exact (mul_le_mul_of_nonneg_left F.bound (by positivity)).trans
    ((mul_le_mul_of_nonneg_right hpow (by positivity)).trans
      ((pow_add (r:ℝ) 2 250).symm.le.trans (pow_le_pow_right₀ hr (by decide))))

theorem total (hρ : 0 < ρ) (hU : 1+Y.U ≤ x) (hh : 0 ≤ h)
    (hx : ∀ i, src u q i = finrank ℚ K*z) (h₀ : e₀ ≤ 1) (h₁ : e₁*x ≤ 1) :
    allowance M u q Y C ℓ η (bottom r) W z h (finrank ℚ K) n k r 120 (places r) e₀ e₁ ≤
      Board.scale B * (125/x) := by
  have hv := F.time
  have ha := allowance_bound (n := n) (k := k) (m := 120) (p := places r)
    M u q Y hv.pos hv.one hv.exp hρ hU hv.lg hv.power (Nat.cast_nonneg (finrank ℚ K))
    F.c0 F.l0 F.gain F.cap
    (full_bound hv.minR F.deg F.hi F.wr (F.src_bound hx) hv.le) (hv.tiny F.eta) (low r)
    (cool E hv.minR hv.enough F.mult F.cardE F.width F.cheb F.z1 F.hi)
    (F.loss hh le_rfl) h₀ h₁
  simpa only [Nat.cast_ofNat, show (120:ℝ)+5 = 125 by norm_num] using ha

end Deep
end Goldbach.Arithmetic.Terminal.Scale
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open WindowPrice NumberField Finset Board Mixer Module Moving
open Real (log)
open scoped Classical BigOperators

variable {K B D E : Type} [Field K] [NumberField K] [Fintype B] [Fintype E]
  {n k l j r : ℕ} {η C ℓ H h W z ρ x e₀ e₁ : ℝ}
  (M : Mixer B) {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ}
  (Y : Schedule.Layout M ρ l j (M.notch u q))
  (Ξ : PriceSystem K) (P : ℕ → ℕ) [∀ t, NeZero (P t)] (d : ℕ → ℝ)
  (mix : D → Bool) (live : List D → Prop)
  (A : ∀ s : List D, live s → s.length ≤ r → Inputs u q (Fin s.length) n k C ℓ η W z)
  [IsGalois ℚ K]

set_option maxHeartbeats 1200000 in
theorem deep_select (F : Deep M K E r n k x C ℓ η W z h)
    (hρ : 0 < ρ) (hU : 1+Y.U ≤ x)
    (hd : ∀ i < r^6, (r:ℝ)^6 ≤ d i)
    (hh : ∀ i < r^6, d i + r*Y.U ≤ h) (hH : 3^n*h ≤ H)
    (hx : ∀ i, src u q i = finrank ℚ K*z)
    (hP : ∀ t < r^6, log (P t) ≤ (r:ℝ)^10)
    (hlm : ∀ s : List D, ∀ hs : live s, ∀ hr : s.length = r,
      let Z := (A s hs hr.le).V
      (∀ i, bottom r ≤ (Z i).lo) ∧ (∀ i, (Z i).hi ≤ room r) ∧ Period.Arch.DisjointTags Z)
    (ok : List D → D → Prop) (h0 : live [])
    (next : ∀ s : List D, live s → s.length < r → ∀ c, ok s c → live (c::s))
    (base : List D → D → Cell) (h₀ : e₀ ≤ 1) (h₁ : e₁*x ≤ 1)
    (start : table (r^6) (fun i t => d i * prices K W P t) ≤
      table (r^6) (fun i t => (A [] h0 (Nat.zero_le _)).nominal M (fun j => mix ([].get j))
        Y Ξ (P t) H h (d i)) + e₀)
    (step : ∀ s : List D, live s → s.length < r → ∀ c, ok s c →
      table (r^6) (actual M Y Ξ P d mix live A H h s) ≤ table (r^6) (base s c) + e₁) :
    ∃ s : List D, live s ∧ s.length < r ∧ ∀ c, ok s c →
      shortfall (r^6) (actual M Y Ξ P d mix live A H h) base
        (M.fees u q Y mix (prices K W P)) (Board.scale B) s c ≤
          Board.scale B * (125/x) := by
  have hv := F.time
  have hu : 0 ≤ Y.U := (Y.bot M.root).trans (M.peak u q Y hρ _)
  have hN : 0 < r^6 := pow_pos hv.pos _
  have ht := cutoff_le hv.rank hu (hU.trans hv.le)
  have hz : 0 ≤ h :=
    (add_nonneg ((by positivity : (0:ℝ) ≤ r^6).trans (hd 0 hN))
      (mul_nonneg (Nat.cast_nonneg _) hu)).trans (hh 0 hN)
  have hb : ∀ s : List D, ∀ hs : live s, ∀ hr : s.length = r,
      (A s hs hr.le).Limits (places r) (bottom r) := by
    intro s hs hr
    obtain ⟨ha,hb,hc⟩ := hlm s hs hr
    exact limits _ hv ha hb hc
  obtain ⟨s,hs,hr,hn⟩ := choose_history M Y Ξ P d mix live A hρ F.eta0 F.wr F.z0
    hN hv.pos hv.mp (low r) (fun i hi => ht.trans (hd i hi)) hh hH F.size hx
    (fun t ht => discr hv.minR hv.enough F.bad (hP _ ht) F.z1)
    (fun t ht => price hv.minR (hP _ ht) F.mult F.lo)
    hb ok h0 next base start step
  exact ⟨s,hs,hr,fun c hc => (hn c hc).trans (Deep.total Y F hρ hU hz hx h₀ h₁)⟩

end Goldbach.Arithmetic.Terminal.Scale
end
end FileGBDeep

section FileRieszDiagonal
/-!
SPDX-License-Identifier: Apache-2.0

# 层数、整数放大和行系数的共同选取

行长界要求层数不超过保留的二进制余量的指数。固定副本数时，
余量不能无限增长。令 t 为二的幂，取 t² 个副本，保留 t 位，
允许 2^t 层。行系数仍为整数，副本和原有的叶片仍可组成满二叉树。
-/

noncomputable section
namespace Goldbach.Arithmetic.Diagonal
open Goldbach.Cubic.Period Goldbach.Cubic.Period.Family
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open Finset Filter NumberField Mixer
open scoped Classical BigOperators Topology

def digits (d : ℕ) : ℕ := 2^d
def copies (d : ℕ) : ℕ := digits d ^ 2
def rounds (d : ℕ) : ℕ := 2^digits d
def clock (d : ℕ) : ℝ := (digits d : ℝ)^10

theorem positive (d : ℕ) : 0 < digits d := by unfold digits; positivity

theorem copies_pos (d : ℕ) : 0 < copies d := pow_pos (positive d) _

theorem enough (d : ℕ) : digits d ≤ copies d :=
  le_self_pow₀ (show 1 ≤ digits d from positive d) (by decide : (2:ℕ) ≠ 0)

theorem tend_digits : Tendsto digits atTop atTop :=
  tendsto_atTop.2 fun n => (eventually_ge_atTop n).mono fun d hd =>
    hd.trans d.lt_two_pow_self.le

theorem clocks : ∀ᶠ d : ℕ in atTop, Terminal.Scale.Clock (rounds d) (clock d) :=
  tend_digits.eventually Terminal.Scale.clocks

theorem binary {z w : ℕ} (hz : z = 2^w) (d : ℕ) :
    copies d * z = 2^(d*2+w) := by
  rw [hz,copies,digits,pow_add,pow_mul]

theorem gain (d : ℕ) : (rounds d:ℝ) ≤ 2^digits d := by
  simp [rounds]

/-- 增长量既控制历史的基数，也控制乘二后各行的真实长度。 -/
theorem row {p : Nat.Primes} {z d j : ℕ} (hf : Fits p z (digits d) (copies d) j) :
    ((2^j:ℕ):ℝ) * 2^digits d ≤
      Real.exp (Real.log ((p.val:ℝ)^(copies d*z))) := by
  have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  have hx : 0 < (p.val:ℝ)^(copies d*z) := pow_pos hp _
  rw [Real.exp_log hx]
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using hf.1

theorem ceiling {p : Nat.Primes} {z d j : ℕ}
    (hf : Fits p z (digits d) (copies d) j) :
    j ≤ copies d * (z*p.val) := by
  have hp : (p.val:ℝ) ≤ 2^p.val := by exact_mod_cast p.val.lt_two_pow_self.le
  have hu : (2:ℝ)^j ≤ 2^(copies d*(z*p.val)) := by
    calc
      _ ≤ (2:ℝ)^j * 2^digits d :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
      _ ≤ (p.val:ℝ)^(copies d*z) := hf.1
      _ ≤ ((2:ℝ)^p.val)^(copies d*z) := pow_le_pow_left₀ (by positivity) hp _
      _ = _ := by rw [← pow_mul,Nat.mul_comm p.val,Nat.mul_assoc]
  exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp hu

/-- 除以四次主量后，允许三次量的联合损失。 -/
theorem exit {x y c : ℝ}
    (h : ∃ᶠ d : ℕ in atTop,
      (copies d:ℝ)^2*x ≤ (copies d:ℝ)^2*y + (copies d:ℝ)*digits d*c) :
    x ≤ y := by
  by_contra! hlt
  obtain ⟨N,hN⟩ := exists_nat_gt (c/(x-y))
  obtain ⟨d,hd,hg⟩ := (h.and_eventually (tend_digits.eventually (eventually_ge_atTop N))).exists
  have hp : 0 < (digits d:ℝ) := by exact_mod_cast positive d
  have hc : c < (digits d:ℝ)*(x-y) :=
    (div_lt_iff₀ (sub_pos.mpr hlt)).mp (hN.trans_le (by exact_mod_cast hg))
  have he := mul_lt_mul_of_pos_left hc (show 0 < (digits d:ℝ)^3 by positivity)
  simp only [copies,Nat.cast_pow] at hd
  linarith only [he,hd]

variable {B H K : Type} [Fintype B] [Fintype H] [Field K] [NumberField K]
  (u : H → Band Gal(K/ℚ)) (q : B → H → ℕ)

theorem budget (d : ℕ) :
    gapCost u q (digits d) ≤ (digits d:ℝ) * gapCost u q 1 := by
  have hp : 1 ≤ (digits d:ℝ) := by exact_mod_cast (show 1 ≤ digits d from positive d)
  have hd : 0 ≤ depthSum u q := sum_nonneg fun i _ => (Mixer.nonneg u (q i)).2
  unfold gapCost
  rw [Nat.cast_one,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith only [hp]) (Real.log_nonneg (by norm_num))) hd

variable (R : Mixer B) [IsGalois ℚ K] [LinearOrder Gal(K/ℚ)]
  (L : ∀ p : Nat.Primes, ℝ → LatticeData p)
  (P : ∀ v : FinPlace K, Prism v.resPrime K) (F : FormData K)
  (p : Nat.Primes) (T : ℕ) (x : ℝ)

def Bills (z : ℕ) (E : ℝ) : Prop :=
  ∃ c : ℝ, ∃ᶠ d : ℕ in atTop, ∀ j, Fits p z (digits d) (copies d) j →
    ∃ b U t, R.atTwo u q L P F p T x (copies d) j b U t ≤
      (copies d:ℝ)^2*E + (copies d:ℝ)*digits d*c

theorem compare (hr : R.Scalable) (hs : Arch.DisjointTags u)
    (hL : ∀ q, (L q x).covers u) (ht : capIndex u ≤ T)
    (hd : ∀ l : ℕ, l.Prime → F.cutoff < l → ¬ (l:ℤ) ∣ discr K)
    (hp : 2 < p.val) (hf : p.val ≤ F.cutoff) {z : ℕ} (hz : 0 < z)
    (hw : ∀ i, src u q i = Fintype.card Gal(K/ℚ) * ((z:ℝ) * Real.log p.val))
    {E : ℝ} (h : Bills u q R L P F p T x z E) :
    R.netJ u q (Book.data L P F p.val) x ≤ E := by
  obtain ⟨c,h⟩ := h
  apply Diagonal.exit (c := c + gapCost u q 1)
  refine h.mono fun d he => ?_
  obtain ⟨j,hj,hj'⟩ := rounded u q hz hw _ _ (enough d)
  obtain ⟨b,U,t,hb⟩ := he j hj
  rw [R.exact_two u q L P F p T x hr hs hL ht hd hp hf] at hb
  have herr := hj'.2.trans (mul_le_mul_of_nonneg_left (budget u q d)
    (Nat.cast_nonneg (copies d)))
  linarith only [hb,herr]

end Goldbach.Arithmetic.Diagonal
end

noncomputable section
namespace Goldbach.Arithmetic.Diagonal
open Goldbach.Cubic.Period Goldbach.Cubic.Period.Family
open Finset Filter NumberField Mixer
open scoped Classical BigOperators Topology

variable {B H K : Type} [Fintype B] [Fintype H] [Field K] [NumberField K]
  {R : Mixer B} {ρ : ℝ} {r j j₀ : ℕ} {δ : B → ℝ}

/-- 同一组行序和同一套间隔在放大后依然适用。 -/
def rescale (G : Schedule.Layout R ρ r j₀ δ) (hρ : 0 < ρ)
    {A : ℕ} (hA : 0 < A) (hj : j ≤ A*j₀)
    {δ' : B → ℝ} (he : ∀ i, δ' i = (A:ℝ)*δ i) :
    Schedule.Layout R ρ (A*r) j δ' := by
  have h : (0:ℝ) < A := by exact_mod_cast hA
  have hb : (((A*r:ℕ):ℝ)+j)*ρ ≤ A*(((r:ℝ)+j₀)*ρ) := by
    have hj' : (j:ℝ) ≤ (A:ℝ)*j₀ := by exact_mod_cast hj
    rw [Nat.cast_mul,← mul_assoc,mul_add]
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl hj') hρ.le
  refine ⟨fun i => A*G.t i,fun i => A*G.u i,A*G.U,
    fun i => mul_nonneg h.le (G.bot i),?_,?_,?_,?_,?_,?_⟩
  · intro i
    rw [he,← mul_sub]
    exact mul_nonneg h.le (G.reduced i)
  · intro i k hk
    rw [he,he,← mul_sub,← mul_sub]
    exact mul_lt_mul_of_pos_left (G.order i k hk) h
  · intro i
    rw [← mul_sub]
    exact hb.trans (mul_le_mul_of_nonneg_left (G.gap i) h.le)
  · exact fun i k h₁ => mul_le_mul_of_nonneg_left (G.prev i k h₁) h.le
  · exact fun i => mul_le_mul_of_nonneg_left (G.high i) h.le
  · exact hb.trans (mul_le_mul_of_nonneg_left G.top h.le)

omit [Fintype B] in
theorem row_le (q : B → H → ℕ) (A : ℕ) (hr : ∀ i, ∑ e, q i e ≤ r) (i : B) :
    ∑ e, inflate q A i e ≤ A*r := by
  rw [show (∑ e, inflate q A i e) = A * ∑ e, q i e from (mul_sum ..).symm]
  exact Nat.mul_le_mul_left _ (hr i)

/-- 对固定网格，所有副本和所有可用的行指数只需一次选择基准布局。 -/
theorem scaled (u : H → Band Gal(K/ℚ)) (q : B → H → ℕ) (hR : R.Scalable)
    (hρ : 0 < ρ) (p : Nat.Primes) (z r : ℕ) :
    ∃ U : ℝ, ∀ d j, Fits p z (digits d) (copies d) j →
      ∃ G : Schedule.Layout R ρ (copies d*r) j (R.notch u (inflate q (copies d))),
        G.U = (copies d:ℝ)*U := by
  obtain ⟨G⟩ := Schedule.layout R hρ r (z*p.val) (R.notch u q)
  refine ⟨G.U,fun d j hj => ?_⟩
  exact ⟨rescale G hρ (copies_pos d) (ceiling hj) (R.notch_inflated u q hR (copies d)),rfl⟩

/-- 线性高度、叶数与树宽都能放在同一个时钟以内。 -/
theorem fits_linear (c : ℝ) :
    ∀ᶠ d : ℕ in atTop, 1+(copies d:ℝ)*c ≤ clock d := by
  obtain ⟨a,ha⟩ := exists_nat_gt (1+c)
  filter_upwards [tend_digits.eventually (eventually_ge_atTop a)] with d hd
  have ht : (1:ℝ) ≤ digits d := by exact_mod_cast (show 1 ≤ digits d from positive d)
  have hb : 1+c ≤ (digits d:ℝ) := ha.le.trans (by exact_mod_cast hd)
  change 1+(copies d:ℝ)*c ≤ (digits d:ℝ)^10
  rw [copies,Nat.cast_pow]
  calc
    _ ≤ (digits d:ℝ)^2*(1+c) := by linarith only [one_le_pow₀ (n := 2) ht]
    _ ≤ (digits d:ℝ)^2*digits d := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _ ≤ _ := (pow_succ _ 2).symm.le.trans (pow_le_pow_right₀ ht (by decide))

end Goldbach.Arithmetic.Diagonal
end

noncomputable section
namespace Goldbach.Carry.Cyc.Fiber.Assembly
open Finset Filter NumberField
open Goldbach.Cubic.Period
open Goldbach.Cubic.Period.Arch
open Goldbach.Cubic.Period.Arch.Far
open Goldbach.Cubic.Period.Arch.Cap
open Goldbach.Cyclotomic
open Goldbach.Arithmetic (Mixer)
open scoped Classical Topology

section Columns

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois ℚ F] [IsGalois ℚ E]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E]
variable {I : Type} [Fintype I] {J z : ℕ}

variable {E} {d : Ledger Gal(E/ℚ) I J} {act : Rows I J → Finset (Fin z)}
variable {w : Window} {c : I} {T : Mixer (Rows I J)}
variable {p : Nat.Primes} {D : RealBook.Schedule}

variable (E d act)

def AtClock (w : Window) (T : Mixer (Rows I J)) (p : Nat.Primes)
    (D : RealBook.Schedule) (z n : ℕ) (ε : ℝ) : Prop :=
  letI := Lens.galOrder E
  let X := (p.val:ℝ)^n
  letI := (d.whole w X).finite
  let u := (d.whole w X).terms
  let form := RealBook.mainData F E M (places E) (Lens.bound E p)
  let cutoff := max (Lens.bound E p) (Family.capIndex u)
  Goldbach.Arithmetic.Diagonal.Bills u (d.orders w z) T D (Lens.family E) form p cutoff X z
    ((z:ℝ) * leavesOn F E M d w z p D X + ε)

def Calibrated : Prop :=
  ∃ N : ℕ, ∀ (w : Window) (c : I) (T : Mixer (Rows I J))
    (p : Nat.Primes) (D : RealBook.Schedule), N < p.val → Setup E d act w c T p D →
      ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, AtClock F E M d w T p D z n ε

variable {E d act}

theorem Setup.settle_clock (h : Setup E d act w c T p D) (n : ℕ) (hn : 1 ≤ n)
    {ε : ℝ} (he : AtClock F E M d w T p D z n ε) :
    balanceAt F E M d act w c T p D n ≤ ε := by
  let _ := Lens.galOrder E
  let X := (p.val:ℝ)^n
  let _ := (d.whole w X).finite
  let u := (d.whole w X).terms
  let form := RealBook.mainData F E M (places E) (Lens.bound E p)
  let cutoff := max (Lens.bound E p) (Family.capIndex u)
  obtain ⟨hx,hc⟩ := h.power n hn
  have hz : 0 < z := Nat.lt_of_lt_of_le (by decide : 0 < 2) h.many
  have hw : ∀ i, Mixer.src u (d.orders w z) i =
      Fintype.card Gal(E/ℚ) * ((z:ℝ) * Real.log p.val) :=
    fun i => h.occupied.column_width hx h.period i
  have hb := Goldbach.Arithmetic.Diagonal.compare u (d.orders w z) T D (Lens.family E) form p cutoff X
    h.routed.1 (d.apart_whole w hx) (fun q => (hc q).columns) (le_max_right ..)
    (Lens.unramified_above E p) h.large (le_max_left ..) hz hw he
  rw [h.on_board F M n hn]
  exact sub_le_iff_le_add'.mpr hb

theorem Calibrated.discount (h : Calibrated F E M d act) : Discount F E M d act := by
  obtain ⟨N,h⟩ := h
  refine ⟨N,fun w c T p D hp hs ε hε => ?_⟩
  exact ((h w c T p D hp hs ε hε).and_eventually (eventually_ge_atTop 1)).mono
    fun n hn => hs.settle_clock F M n hn.2 hn.1

end Columns

end Goldbach.Carry.Cyc.Fiber.Assembly
end
end FileRieszDiagonal

section FileRieszLensMove
/-!
SPDX-License-Identifier: Apache-2.0

# 竖移与实际有限表

把端点与网格起点同乘正数，保持层号、Prism、整数阶数不变。
先逐格证明倒数尺度律，不需要网格覆盖。随后将覆盖传到实际整数槽。
固定表的截断效应另列，避免把变换后的表误认为原表。
-/
noncomputable section

namespace OAI.NumberTheory.Beal.Jets.Mesh
variable {p : Nat.Primes} {N : ℕ} {D : Type} (B : Mesh p N D) {t : ℝ}

/-- 全部小格与基带作同一个伸缩。 -/
def dilated (ht : 0 < t) : Mesh p N D where
  whole := B.whole.scale t ht
  single := by
    change t * B.whole.hi = (p.val : ℝ) * (t * B.whole.lo)
    rw [show B.whole.hi = _ from B.single, mul_left_comm]
  band d := (B.band d).scale t ht
  inside d := by
    intro x hx
    exact (Band.mem_scale _ _ ht).mpr (B.inside d ((Band.mem_scale _ _ ht).mp hx))
  sep d e h := Set.disjoint_left.mpr fun _ hx hy =>
    Set.disjoint_left.mp (B.sep d e h) ((Band.mem_scale _ _ ht).mp hx)
      ((Band.mem_scale _ _ ht).mp hy)
  cover x hx := by
    obtain ⟨d,hd⟩ := B.cover _ ((Band.mem_scale _ _ ht).mp hx)
    exact ⟨d,(Band.mem_scale _ _ ht).mpr hd⟩

theorem dilated_slab (ht : 0 < t) (s : Fin N) (d : D) :
    (B.dilated ht).slab s d = (B.slab s d).scale t ht := by
  apply Band.ext <;> simp only [slab,tile,dilated,Band.lo_scale,Band.hi_scale,mul_left_comm]

theorem dilated_aligned {ι : Type} {l h : ι → ℝ} (ha : B.Aligned l h) (ht : 0 < t) :
    (B.dilated ht).Aligned (fun i => l i * t) (fun i => h i * t) := by
  refine ⟨fun i => ?_,fun i => ?_,fun i s d x hx => ?_⟩
  · change t * B.whole.lo ≤ l i * t
    rw [mul_comm t]
    exact mul_le_mul_of_nonneg_right (ha.1 i) ht.le
  · change h i * t ≤ factor p N * (t * B.whole.lo)
    rw [mul_comm t, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ha.2.1 i) ht.le
  · rw [dilated_slab, Band.mem_scale] at hx
    rw [dilated_slab, Band.lo_scale, mul_comm t]
    simpa only [Set.mem_Ico,le_div_iff₀ ht,div_lt_iff₀ ht,
      mul_le_mul_iff_left₀ ht,mul_lt_mul_iff_left₀ ht] using ha.2.2 i s d _ hx

end OAI.NumberTheory.Beal.Jets.Mesh

namespace Goldbach.Cubic.Period.Vertical

open NumberField Finset Filter
open Goldbach.Carry.Cyc.Fiber
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets (Prism factor factor_pos)
open Goldbach.Arithmetic.Mixer (recorded)
open scoped Classical

variable {G ι κ : Type} {q : Nat.Primes} {t : ℝ}

def move (u : ι → Band G) (ht : 0 < t) := fun i => (u i).move t ht

def zoom (B : LatticeData q) (ht : 0 < t) : LatticeData q :=
  ⟨B.N,B.D,B.sized,B.mesh.dilated ht⟩

def transport (D : RealBook.Schedule) (ht : 0 < t) : RealBook.Schedule :=
  fun p x => zoom (D p x) ht

theorem zoom_cover {B : LatticeData q} {u : ι → Band G} (h : B.covers u) (ht : 0 < t) :
    (zoom B ht).covers (move u ht) :=
  B.mesh.dilated_aligned h ht

/-- 数值核只用层数与起点。切点可重新细分，实参也可不同。 -/
def Tracks (D D' : RealBook.Schedule) (x y t : ℝ) : Prop :=
  ∀ p, (D' p y).N = (D p x).N ∧
    (D' p y).mesh.whole.lo = (D p x).mesh.whole.lo * t

theorem tracks_transport (D : RealBook.Schedule) (x : ℝ) (ht : 0 < t) :
    Tracks D (transport D ht) x x t :=
  fun _ => ⟨rfl,mul_comm _ _⟩

/-- 一张表实现整条轨道。在 1 读原表在 x 的截面，在 t 读其 t 倍。 -/
def orbit (D : RealBook.Schedule) (x : ℝ) : RealBook.Schedule :=
  fun p y => if h : 0 < y then zoom (D p x) h else D p x

theorem tracks_orbit (D : RealBook.Schedule) (x : ℝ) (ht : 0 < t) :
    Tracks (orbit D x) (orbit D x) 1 t t := by
  intro p
  unfold orbit
  rw [dite_eq_left ht,dite_eq_left one_pos]
  change (D p x).N = (D p x).N ∧
    t * (D p x).mesh.whole.lo = 1 * (D p x).mesh.whole.lo * t
  exact ⟨rfl, by rw [one_mul, mul_comm]⟩

section Geometry
variable [Fintype ι] (u : ι → Band G)

theorem width (ht : 0 < t) : Family.width (move u ht) = Family.width u := by
  simp only [Family.width,move,Band.width_move]

theorem depth (ht : 0 < t) : Family.depth (move u ht) = Family.depth u / t := by
  simp only [Family.depth,move,Band.depth_move,Finset.sum_div]

theorem cap (ht : 0 < t) : Family.capIndex (move u ht) = Family.capIndex u := by
  simp only [Family.capIndex,move,Band.move,mul_div_mul_right _ _ ht.ne']

theorem mean (m : ℝ) (ht : 0 < t) :
    Family.width (move u ht) * Family.depth (move u ht) / m =
      (Family.width u * Family.depth u / m) / t := by
  rw [width,depth,← mul_div_assoc,div_right_comm]

theorem residual [Group G] [Fintype G] [DecidableEq G] (sh : G → ℕ → ℝ) (K : ℕ)
    (ht : 0 < t) :
    Family.residual sh K (move u ht) = Family.residual sh K u / t := by
  have he := Family.cost_shift sh K u u ht ht
  rw [div_self ht.ne'] at he
  have hs : Family.shifted u t = move u ht := by
    funext i
    exact dite_eq_left ht
  rw [hs] at he
  rw [Family.residual,he,mean,Family.residual,sub_div]

end Geometry

private theorem part_move (L : ℝ) (j : ℕ) (b c : Band G) (s : ℕ) (ht : 0 < t) :
    Region.part q (L*t) j (b.move t ht) (c.move t ht) s =
      Region.part q L j b c s / t := by
  simp only [Region.part,Region.edge,Band.move,← mul_assoc,
    ← max_mul_of_nonneg _ _ ht.le,← min_mul_of_nonneg _ _ ht.le,rescale _ _ _ _ ht]

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
variable (w : FinPlace E) (P : Prism w.resPrime E)

theorem term {C : ℝ} (hc : Prism.Bounded w.resPrime E C)
    (D D' : ℝ → LatticeData w.resPrime) (x y : ℝ)
    (hn : (D' y).N = (D x).N)
    (hl : (D' y).mesh.whole.lo = (D x).mesh.whole.lo * t)
    (j : ℕ) (b c : Band Gal(E/ℚ)) (ht : 0 < t) :
    (LatticeData.kernels w P D' hc y).term j (b.move t ht) (c.move t ht) =
      (LatticeData.kernels w P D hc x).term j b c / t := by
  unfold LatticeData.kernels
  generalize D x = B at hn hl ⊢
  generalize D' y = B' at hn hl ⊢
  rcases B with ⟨n,d,fd,m⟩
  rcases B' with ⟨n',d',fd',m'⟩
  change n' = n at hn
  subst n'
  change m'.whole.lo = m.whole.lo * t at hl
  simp only [Layers.term,Layers.shiftedTable,hl,Finset.sum_div]
  apply sum_congr rfl
  intro s _
  rw [part_move _ _ _ _ _ ht]
  exact (mul_div_assoc ..).symm

variable [Fintype ι] (u : ι → Band Gal(E/ℚ))
variable {D D' : RealBook.Schedule} {x y : ℝ}

theorem raw (ht : 0 < t) (h : Tracks D D' x y t) :
    (LatticeData.raw w P (D' w.resPrime)).linear.bill y (move u ht) =
      (LatticeData.raw w P (D w.resPrime)).linear.bill x u / t := by
  let hc := (Prism.uniform_bound w.resPrime E).choose_spec
  rw [LatticeData.raw,LatticeData.raw,Layers.linear, Layers.linear]
  simp only [Site.bill,Site.tally,Site.pair,Finset.sum_div,move]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  rw [← tsum_div_const]
  exact tsum_congr fun j => term w P hc (D w.resPrime) (D' w.resPrime) x y (h w.resPrime).1 (h w.resPrime).2 j (u i) (u k) ht

variable (R : ∀ w : FinPlace E, Prism w.resPrime E) (A : FormData E) (p : ℕ)

theorem remainder {n : ℕ} (z : Fin n → FinPlace E) (a : Fin n → ℝ)
    (ht : 0 < t) (h : Tracks D D' x y t) :
    (LatticeData.ledger D' R z a A).rem y (move u ht) =
      (LatticeData.ledger D R z a A).rem x u / t := by
  unfold Reading.rem Site.late LatticeData.ledger
  rw [Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [Site.times_bill,Site.times_bill,raw _ _ u ht h,mul_div_assoc]

theorem finitePart (ht : 0 < t) : A.finitePart (move u ht) = A.finitePart u / t :=
  residual u _ A.cutoff ht

theorem energy (ht : 0 < t) : A.energy (move u ht) = A.energy u / t := by
  have hg := Arch.archGamma_move A.conj A.invol u ht
  have hs := (Arch.square Gal(E/ℚ)).onBands_move u ht
  unfold FormData.energy Arch.contribution Arch.sqMass
  rw [finitePart]
  unfold move
  rw [hg,hs]
  ring

theorem book_rem (ht : 0 < t) (h : Tracks D D' x y t) :
    (Book.data D' R A p).rem y (move u ht) = (Book.data D R A p).rem x u / t := by
  unfold Book.data
  exact remainder u R A _ _ ht h

theorem book_J (ht : 0 < t) (h : Tracks D D' x y t) :
    (Book.data D' R A p).J y (move u ht) = (Book.data D R A p).J x u / t := by
  rw [Reading.J,Reading.J,book_rem u R A p ht h,add_div]
  exact congrArg (· + (Book.data D R A p).rem x u / t) (finitePart u A ht)

theorem book_W (ht : 0 < t) (h : Tracks D D' x y t) :
    (Book.data D' R A p).W y (move u ht) = (Book.data D R A p).W x u / t := by
  rw [Reading.W,Reading.W,book_rem u R A p ht h,sub_div]
  exact congrArg (· - (Book.data D R A p).rem x u / t) (energy u A ht)

theorem book_recorded (a : ι → ℕ) (ht : 0 < t) (h : Tracks D D' x y t) :
    recorded (Book.data D' R A p) y (move u ht) a =
      recorded (Book.data D R A p) x u a / t := by
  change (Book.data D' R A p).J y (move (Family.withOrders u a) ht) +
    Family.width (move (Family.withOrders u a) ht) * Family.depth (move (Family.withOrders u a) ht)
      / Fintype.card Gal(E/ℚ) = _
  rw [book_J _ R A p ht h,mean]
  exact (add_div ..).symm

section Integer
variable [LinearOrder Gal(E/ℚ)]

theorem amount (a : ι → ℕ) (ha : ∀ i, (u i).amp = a i) (ht : 0 < t)
    (h : Tracks D D' x y t) (hu : (D w.resPrime x).covers u)
    (hv : (D' w.resPrime y).covers (move u ht)) :
    LatticeData.amount D' R y (move u ht) a w = LatticeData.amount D R x u a w / t := by
  have he := raw w (R w) u ht h
  rw [LatticeData.raw_bill _ _ _ a _ _ hv ha,LatticeData.raw_bill _ _ _ a _ _ hu ha] at he
  exact he

theorem total (H : Finset ℕ) (a : ι → ℕ) (ha : ∀ i, (u i).amp = a i)
    (hu : ∀ q, (D q x).covers u) (ht : 0 < t) :
    Book.total H (LatticeData.amount (transport D ht) R x (move u ht) a) =
      Book.total H (LatticeData.amount D R x u a) / t := by
  change (∑ w ∈ Book.above E H, w.place.weight * LatticeData.amount (transport D ht) R x (move u ht) a w) =
    (∑ w ∈ Book.above E H, w.place.weight * LatticeData.amount D R x u a w) / t
  rw [Finset.sum_div]
  refine sum_congr rfl fun v _ => ?_
  rw [amount v u R a ha ht (tracks_transport D x ht) (hu _) (zoom_cover (hu _) ht),mul_div_assoc]

theorem realize (a : ι → ℕ) (ha : ∀ i, (u i).amp = a i) (hu : ∀ q, (D q x).covers u)
    (ht : 0 < t) {T S : ℕ} (hT : Family.capIndex u ≤ T) (hS : Family.capIndex u ≤ S)
    (hd : ∀ r : ℕ, r.Prime → A.cutoff < r → ¬ (r:ℤ) ∣ discr E) :
    Book.total (Book.run A.cutoff p T) (LatticeData.amount (transport D ht) R x (move u ht) a) =
      Book.total (Book.run A.cutoff p S) (LatticeData.amount D R x u a) / t := by
  rw [total u R _ a ha hu ht,Book.realize D R A p x u a ha hu hT hd,
    Book.realize D R A p x u a ha hu hS hd]

end Integer

section Truncation
/-- 固定网格的上边以外，每个延迟上的裁剪交长都为零。 -/
private theorem off {C : ℝ} (l : Layers q G C) (b c : Band G)
    (hb : Region.edge q l.start l.count ≤ b.lo) (j : ℕ) : l.term j b c = 0 := by
  unfold Layers.term
  refine sum_eq_zero fun s _ => ?_
  have hh := (Region.mono q l.pos (show s.val + 1 ≤ l.count from s.isLt)).trans hb
  rw [Region.part, Region.left_off (hh.trans (le_max_left ..)),mul_zero]

theorem raw_off (L : ℝ → LatticeData w.resPrime) (x : ℝ)
    (hu : ∀ i, (L x).mesh.upper ≤ (u i).lo) :
    (LatticeData.raw w P L).linear.bill x u = 0 := by
  let hc := (Prism.uniform_bound w.resPrime E).choose_spec
  rw [LatticeData.raw, Layers.linear]
  refine sum_eq_zero fun i _ => sum_eq_zero fun k _ => ?_
  exact (tsum_congr fun j => off (LatticeData.kernels w P L hc x) (u i) (u k) (hu i) j).trans tsum_zero

theorem rem_off (D : RealBook.Schedule) (x : ℝ) :
    ∀ᶠ t : ℝ in atTop, ∀ ht : 0 < t, (Book.data D R A p).rem x (move u ht) = 0 := by
  let z := Book.enum E (Book.above E (Book.small A.cutoff p))
  have h : ∀ᶠ t : ℝ in atTop, ∀ r i, (D (z r).resPrime x).mesh.upper ≤ (u i).lo * t :=
    eventually_all.mpr fun r => eventually_all.mpr fun i =>
      (eventually_ge_atTop ((D (z r).resPrime x).mesh.upper / (u i).lo)).mono fun _ he =>
        (div_le_iff₀' (u i).pos).mp he
  filter_upwards [h] with t ht ht'
  unfold Book.data Reading.rem Site.late LatticeData.ledger
  refine sum_eq_zero fun r _ => ?_
  rw [Site.times_bill,raw_off (z r) _ (move u ht') _ x (ht r),mul_zero]

/-- 不移动表时，远端精确丢失整项 rem。 -/
theorem fixed_tail (D : RealBook.Schedule) (x : ℝ) :
    ∀ᶠ t : ℝ in atTop, ∀ ht : 0 < t,
      (Book.data D R A p).J x (move u ht) = A.finitePart u / t ∧
      (Book.data D R A p).W x (move u ht) = A.energy u / t := by
  filter_upwards [rem_off u R A p D x] with t h ht
  rw [Reading.J, Reading.W, h ht, add_zero,sub_zero]
  exact ⟨finitePart u A ht,energy u A ht⟩

theorem fixed_necessary (D : RealBook.Schedule) (x : ℝ)
    (h : (∀ t : ℝ, ∀ ht : 0 < t, (Book.data D R A p).J x (move u ht) =
        (Book.data D R A p).J x u / t) ∨
      (∀ t : ℝ, ∀ ht : 0 < t, (Book.data D R A p).W x (move u ht) =
        (Book.data D R A p).W x u / t)) :
    (Book.data D R A p).rem x u = 0 := by
  obtain ⟨t,ht,hf⟩ := ((eventually_gt_atTop (0:ℝ)).and (fixed_tail u R A p D x)).exists
  rcases h with hj|hw
  · have e := (div_left_inj₀ ht.ne').mp ((hj t ht).symm.trans (hf ht).1)
    change A.finitePart u + (Book.data D R A p).rem x u = A.finitePart u at e
    linarith
  · have e := (div_left_inj₀ ht.ne').mp ((hw t ht).symm.trans (hf ht).2)
    change A.energy u - (Book.data D R A p).rem x u = A.energy u at e
    linarith

end Truncation

section Families
open Assembly RealBook
variable {I : Type}

/-- 同比移动全部行仍有固定起点。不把不同叶的倍率混成一个起点。 -/
theorem stable (U : I → Line G) (hs : Stable U D) (ht : 0 < t) :
    Stable (fun i => shiftLine (U i) t) (transport D ht) := by
  constructor
  · intro r z i
    have hm : Family.shifted (U i).terms t = move (U i).terms ht := by
      funext j
      exact dite_eq_left ht
    change (zoom (D r z) ht).covers (Family.shifted (U i).terms t)
    rw [hm]
    exact zoom_cover (hs.cover r z i) ht
  · intro r z
    exact congrArg (t * ·) (hs.start r z)

def pile (n : ℕ) (v : κ → Band G) (i : Fin n × κ) := v i.2

theorem pile_same (n : ℕ) (v : ι → Band G) :
    Refine.Same (pile n v) (boost (n:ℝ) v) := by
  intro g z
  change Arch.Far.profile (pile n v) g z = Arch.Far.profile (Arch.Far.times (n:ℝ) v) g z
  rw [Arch.Far.profile_times]
  simp only [Arch.Far.profile,Fintype.sum_prod_type,pile,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul]

theorem pile_read (n : ℕ) (ht : 0 < t) (h : Tracks D D' x y t) :
    (Book.data D' R A p).J y (pile n (move u ht)) =
        (n:ℝ)^2 * ((Book.data D R A p).J x u / t) ∧
    (Book.data D' R A p).W y (pile n (move u ht)) =
        (n:ℝ)^2 * ((Book.data D R A p).W x u / t) := by
  have he := pile_same n (move u ht)
  rw [he.book_J D' R A p y,he.book_W D' R A p y,Reading.J_boost,Reading.W_boost,
    book_J u R A p ht h,book_W u R A p ht h]
  exact ⟨rfl,rfl⟩

/-- 相同堆重复计费与堆内重复是不同操作。外层重复只出一次因子。 -/
theorem pile_repeat (n m : ℕ) (ht : 0 < t) (h : Tracks D D' x y t) :
    (∑ _ : Fin m, (Book.data D' R A p).J y (pile n (move u ht))) =
      (m:ℝ) * ((n:ℝ)^2 * ((Book.data D R A p).J x u / t)) := by
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,(pile_read u R A p n ht h).1]

end Families

section Actual
variable (F : Type) [Field F] [NumberField F] [Algebra F E] [IsGalois ℚ F]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E] (r : Nat.Primes)

theorem account_J (ht : 0 < t) (h : Tracks D D' x y t) :
    (Lens.account F E M r D').J y (move u ht) = (Lens.account F E M r D).J x u / t :=
  book_J u (Lens.family E) (RealBook.mainData F E M (Assembly.places E) (Lens.bound E r))
    r.val ht h

theorem account_W (ht : 0 < t) (h : Tracks D D' x y t) :
    (Lens.account F E M r D').W y (move u ht) = (Lens.account F E M r D).W x u / t :=
  book_W u (Lens.family E) (RealBook.mainData F E M (Assembly.places E) (Lens.bound E r))
    r.val ht h

theorem account_recorded (a : ι → ℕ) (ht : 0 < t) (h : Tracks D D' x y t) :
    recorded (Lens.account F E M r D') y (move u ht) a =
      recorded (Lens.account F E M r D) x u a / t :=
  book_recorded u (Lens.family E) (RealBook.mainData F E M (Assembly.places E) (Lens.bound E r))
    r.val a ht h

theorem same_account (D : RealBook.Schedule) (x : ℝ) (ht : 0 < t) :
    (Lens.account F E M r (orbit D x)).J t (move u ht) =
        (Lens.account F E M r (orbit D x)).J 1 u / t ∧
    (Lens.account F E M r (orbit D x)).W t (move u ht) =
        (Lens.account F E M r (orbit D x)).W 1 u / t :=
  ⟨account_J u F M r ht (tracks_orbit D x ht),account_W u F M r ht (tracks_orbit D x ht)⟩

/-- 每叶独立计费。每个叶的索引、倍率、实参、堆内重复数均可变。 -/
theorem leaves {I : Type} [Fintype I] {ι : I → Type} [∀ i, Fintype (ι i)]
    (v : ∀ i, ι i → Band Gal(E/ℚ)) (b : I → ℝ) (hb : ∀ i, 0 < b i)
    (n : I → ℕ) (D : RealBook.Schedule) (x : I → ℝ) :
    (∑ i, (Lens.account F E M r (transport D (hb i))).J (x i)
        (pile (n i) (move (v i) (hb i)))) =
      (∑ i, (n i:ℝ)^2 * (1 / b i) * (Lens.account F E M r D).J (x i) (v i)) ∧
    (∑ i, (Lens.account F E M r (transport D (hb i))).W (x i)
        (pile (n i) (move (v i) (hb i)))) =
      ∑ i, (n i:ℝ)^2 * (1 / b i) * (Lens.account F E M r D).W (x i) (v i) := by
  have he (i : I) := pile_read (v i) (Lens.family E)
    (RealBook.mainData F E M (Assembly.places E) (Lens.bound E r))
    r.val (n i) (hb i) (tracks_transport D (x i) (hb i))
  constructor
  · refine sum_congr rfl fun i _ => (he i).1.trans ?_
    change (n i:ℝ)^2 * ((Lens.account F E M r D).J (x i) (v i) / b i) = _
    ring
  · refine sum_congr rfl fun i _ => (he i).2.trans ?_
    change (n i:ℝ)^2 * ((Lens.account F E M r D).W (x i) (v i) / b i) = _
    ring

end Actual
end Goldbach.Cubic.Period.Vertical

end

/-!
SPDX-License-Identifier: Apache-2.0

# Independence of the starting level for the actual contact matrix

The triangular evaluation matrix of successive products of eta contains the
integral basis lattice. The discriminant bound forces equality of the two
lattices. This permits transport of an arbitrary column, even at ramified
primes, with error divisible by xi. At positive delay that error is bounded
by the norm of the comparison contact.
Uses the public JetsPart02 conventions of OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Prism

open NumberField Finset OAI.NumberTheory.Transcendence.Arith.Local
open Fontaine (Branch arithBasis)

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] (P : Prism p K)
variable (s : ℕ)

private theorem vanish_dvd (z : P.R) (hz : ∀ σ, P.ev (s,σ) z = 0) :
    P.xi s ∣ z := by
  rw [P.xi_eq_prod]
  suffices h : ∀ S : Finset (Branch p K), (∏ i ∈ S, P.eta (s,i)) ∣ z from h univ
  classical
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    obtain ⟨a,ha⟩ := ih
    have he := hz i
    rw [ha,map_mul,map_prod] at he
    have hn : (∏ j ∈ S, P.ev (s,i) (P.eta (s,j))) ≠ 0 :=
      prod_ne_zero_iff.mpr fun j hj => P.ev_eta_ne fun h => hi ((show j = i from (congrArg Prod.snd h).symm) ▸ hj)
    obtain ⟨b,hb⟩ := (P.ker (s,i) a).mp ((mul_eq_zero.mp he).resolve_left hn)
    rw [prod_insert hi]
    exact ⟨b,by rw [ha,hb]; ring⟩

section Basis
variable [LinearOrder (Branch p K)]

private def pivotProduct (S : Finset (Branch p K)) (j : Branch p K) :=
  ∏ i ∈ S.filter (· < j), P.eta (s,i)

/-- Eliminate one branch at a time, in increasing order. -/
private theorem divide (z : P.R) (S : Finset (Branch p K)) :
    ∃ (c : Branch p K → ℂ_[p]) (r : P.R), (∀ i ∈ S, ‖c i‖ ≤ 1) ∧
      z = (∑ i ∈ S, P.pivotProduct s S i * P.teich s (c i)) + (∏ i ∈ S, P.eta (s,i)) * r := by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨0,z,by simp⟩
  | insert a S ha ih =>
    obtain ⟨c,r,hc,hr⟩ := ih
    have hn : a ∉ S := fun h => (ha a h).false
    let v := P.ev (s,a) r
    have hv : ‖v‖ ≤ 1 := P.norm_ev_le_one ..
    obtain ⟨r',he⟩ := (P.ker (s,a) (r - P.teich s v)).mp (by
      rw [map_sub,P.ev_teich _ _ _ hv]; exact sub_self _)
    let c' := Function.update c a v
    refine ⟨c',r',?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · simpa only [c',Function.update_self] using hv
      · simpa only [c',Function.update_of_ne (ha i hi).ne] using hc i hi
    have hm : P.pivotProduct s (insert a S) a = ∏ i ∈ S, P.eta (s,i) := by
      simp only [pivotProduct,filter_insert,lt_irrefl,ite_false,filter_true_of_mem ha]
    have hs : (∑ i ∈ S, P.pivotProduct s (insert a S) i * P.teich s (c' i)) =
        ∑ i ∈ S, P.pivotProduct s S i * P.teich s (c i) := by
      refine sum_congr rfl fun i hi => ?_
      simp only [pivotProduct,filter_insert,(ha i hi).not_gt,ite_false,c',Function.update_of_ne (ha i hi).ne]
    rw [sum_insert hn,prod_insert hn,hm,hs,hr,show c' a = v from Function.update_self ..,
      sub_eq_iff_eq_add.mp he]
    ring

private def stair : Matrix (Branch p K) (Branch p K) ℂ_[p] :=
  Matrix.of fun i j => P.ev (s,i) (P.pivotProduct s univ j)

private theorem stair_det :
    ‖(P.stair s).det‖ ^ 2 ≤ ‖(discr K : ℂ_[p])‖ := by
  have ht : (P.stair s).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp only [stair,Matrix.of_apply,pivotProduct,map_prod]
    exact prod_eq_zero (mem_filter.mpr ⟨mem_univ i,hij⟩) (P.ev_eta_self _)
  let f (i j : Branch p K) := ‖P.ev (s,i) (P.eta (s,j))‖
  have hn (i : Branch p K) (j) (hj : j ∈ univ.filter (· < i)) : f i j ≠ 0 :=
    norm_ne_zero_iff.mpr (P.ev_eta_ne fun h => (mem_filter.mp hj).2.ne' (congrArg Prod.snd h))
  have hprod (i : Branch p K) : (∏ j ∈ univ.filter (· < i), f i j) ≠ 0 :=
    prod_ne_zero_iff.mpr (hn i)
  rw [Matrix.det_of_isLowerTriangular _ ht,norm_prod]
  simp only [stair,Matrix.of_apply,pivotProduct,map_prod,norm_prod]
  change (∏ i, ∏ j ∈ univ.filter (· < i), f i j)^2 ≤ _
  have hp : 0 < ∏ i, ∏ j ∈ univ.filter (· < i), f i j :=
    prod_pos fun i _ => prod_pos fun j hj => lt_of_le_of_ne (norm_nonneg _) (hn i j hj).symm
  have hd : 0 < ‖(discr K : ℂ_[p])‖ := norm_pos_iff.mpr (by exact_mod_cast discr_ne_zero K)
  apply (Real.log_le_log_iff (pow_pos hp 2) hd).mp
  rw [Real.log_pow,Real.log_prod (fun i _ => hprod i),Nat.cast_ofNat]
  have hlog (i : Branch p K) := Real.log_prod (hn i)
  simp_rw [hlog]
  exact P.contact_discr s

private theorem det_unit {B : Type} [Fintype B] [DecidableEq B]
    (C : Matrix B B ℂ_[p]) (h : ∀ i j, ‖C i j‖ ≤ 1) : ‖C.det‖ ≤ 1 := by
  let f (σ : Equiv.Perm B) := Equiv.Perm.sign σ • ∏ i, C (σ i) i
  have hf (σ) : ‖f σ‖ ≤ 1 := by
    have hp : ‖∏ i, C (σ i) i‖ ≤ 1 := by
      rw [norm_prod]
      exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => h _ i)
    unfold f
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ|hσ <;> rw [hσ] <;> simpa [Units.smul_def] using hp
  rw [Matrix.det_apply]
  suffices hs : ∀ S : Finset (Equiv.Perm B), ‖∑ σ ∈ S, f σ‖ ≤ 1 from hs univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hf a) ih)

private theorem det_bound (z : Branch p K → P.R) :
    ‖(Matrix.of fun i j : Branch p K => P.ev (s,i) (z j)).det‖ ^ 2 ≤ ‖(discr K : ℂ_[p])‖ := by
  choose c r h using fun j => P.divide s (z j) univ
  let C := Matrix.of fun i j => c j i
  have hm : (Matrix.of fun i j : Branch p K => P.ev (s,i) (z j)) = P.stair s * C := by
    ext i j
    rw [Matrix.of_apply,(h j).2,map_add,map_mul,map_prod,prod_eq_zero (mem_univ i)
      (P.ev_eta_self (s,i)),zero_mul,add_zero,map_sum,Matrix.mul_apply]
    exact sum_congr rfl fun a ha => by
      rw [map_mul,P.ev_teich _ _ _ ((h j).1 a ha)]
      rfl
  rw [hm,Matrix.det_mul,norm_mul,mul_pow]
  exact (mul_le_of_le_one_right (sq_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (det_unit C (fun i j => (h j).1 i (mem_univ i))))).trans
    (P.stair_det s)

private def liftCol (c : Branch p K → ℂ_[p]) : P.R :=
  ∑ j, P.of (arithBasis p K j) * P.teich s (c j)

omit [LinearOrder (Branch p K)] in
private theorem ev_lift (c : Branch p K → ℂ_[p]) (hc : ∀ j, ‖c j‖ ≤ 1)
    (d : ℕ) (σ : Branch p K) :
    P.ev (s+d,σ) (P.liftCol s c) = ∑ j, σ (arithBasis p K j) * (c j)^(p.val^d) := by
  rw [liftCol,map_sum]
  exact sum_congr rfl fun j _ => by rw [map_mul,P.ev_of,P.ev_shift_teich _ _ _ _ (hc j)]

/-- The integral basis spans every evaluated column over the closed unit ball. -/
private theorem represent (z : P.R) :
    ∃ c : Branch p K → ℂ_[p], (∀ j, ‖c j‖ ≤ 1) ∧ P.xi s ∣ z - P.liftCol s c := by
  let B := Matrix.of fun i j : Branch p K => i (arithBasis p K j)
  let v := fun i : Branch p K => P.ev (s,i) z
  have hb : B.det ^ 2 = (discr K : ℂ_[p]) := Fontaine.branch_det
  have hn : B.det ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : (2:ℕ) ≠ 0)] at hb
    exact (Int.cast_ne_zero.mpr (discr_ne_zero K)) hb.symm
  let c := fun j => B.cramer v j / B.det
  have hc (j) : ‖c j‖ ≤ 1 := by
    have he : B.updateCol j v = Matrix.of fun i k : Branch p K =>
        P.ev (s,i) (if k = j then z else P.of (arithBasis p K k)) := by
      ext i k
      rw [Matrix.updateCol_apply,Matrix.of_apply]
      by_cases h : k = j <;> simp only [h,ite_true,ite_false,B,v,Matrix.of_apply,P.ev_of]
    have hu := P.det_bound s (fun k => if k = j then z else P.of (arithBasis p K k))
    rw [← he,← hb,norm_pow] at hu
    change ‖B.cramer v j / B.det‖ ≤ 1
    rw [norm_div,
      div_le_one (norm_pos_iff.mpr hn),Matrix.cramer_apply]
    exact le_of_sq_le_sq hu (norm_nonneg _)
  refine ⟨c,hc,P.vanish_dvd s _ fun i => ?_⟩
  have hv := congrFun (Matrix.mulVec_cramer B v) i
  change (∑ j, B i j * B.cramer v j) = B.det * v i at hv
  rw [map_sub,sub_eq_zero]
  have he := P.ev_lift s c hc 0 i
  simp only [Nat.add_zero,pow_zero,pow_one] at he
  rw [he]
  change v i = ∑ j, B i j * (B.cramer v j / B.det)
  simp only [← mul_div_assoc,← sum_div,hv,mul_div_cancel_left₀ _ hn]

end Basis

private theorem compare_shift (r d : ℕ) (σ τ : Branch p K) :
    ‖P.ev (s+d,σ) (P.eta (s,τ))‖ ≤ ‖P.ev (r+d,σ) (P.eta (r,τ))‖ := by
  let e := Fintype.equivFin (Branch p K)
  let _ : LinearOrder (Branch p K) := LinearOrder.lift' e e.injective
  obtain ⟨c,hc,a,ha⟩ := P.represent s (P.eta (s,τ))
  have hz : P.ev (s,τ) (P.xi s) = 0 := (P.ker ..).mpr (P.eta_dvd_xi (s,τ))
  have hu := congrArg (P.ev (s,τ)) ha
  rw [map_sub,P.ev_eta_self,map_mul,hz,zero_mul,sub_eq_zero] at hu
  have he (n : ℕ) (i : Branch p K) :
      P.ev (s+n,i) (P.liftCol s c) = P.ev (r+n,i) (P.liftCol r c) :=
    (P.ev_lift s c hc n i).trans (P.ev_lift r c hc n i).symm
  have hz' : P.ev (r,τ) (P.liftCol r c) = 0 := (he 0 τ).symm.trans hu.symm
  have ht := P.contact_test r d σ τ (P.liftCol r c)
  rw [hz',zero_pow (pow_ne_zero d p.prop.ne_zero),sub_zero,← he d σ] at ht
  have hxi : ‖P.ev (s+d,σ) (P.xi s)‖ ≤ ‖P.ev (r+d,σ) (P.eta (r,τ))‖ := by
    obtain ⟨b,hb⟩ := P.eta_dvd_xi (r,τ)
    have heq : P.ev (s+d,σ) (P.xi s) = P.ev (r+d,σ) (P.xi r) := by
      rw [P.ev_shift_xi,P.ev_shift_xi]
    change P.xi r = _ at hb
    rw [heq,hb,map_mul,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (P.norm_ev_le_one ..)
  rw [sub_eq_iff_eq_add.mp ha,map_add,map_mul]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le
    (by rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _)
      (P.norm_ev_le_one ..)).trans hxi) ht)

/-- No unramifiedness or Galois hypothesis is used. -/
theorem contactAt_start (r d : ℕ) (σ τ : K →+* ℂ_[p]) :
    P.contactAt s d σ τ = P.contactAt r d σ τ := by
  unfold contactAt
  rw [le_antisymm (P.compare_shift s r d σ τ) (P.compare_shift r s d σ τ)]

end OAI.NumberTheory.Beal.Jets.Prism

namespace Goldbach.Cubic.Period.Vertical
open OAI.NumberTheory.Beal.Jets Goldbach.Arithmetic.Contact
open NumberField Finset Goldbach.Carry.Cyc.Fiber
open OAI.NumberTheory.Transcendence.Arith
open Goldbach.Arithmetic.Mixer (recorded)
open scoped Classical

variable {q : Nat.Primes} {ι G : Type} {t : ℝ}
variable {E : Type} [Field E] [NumberField E]

/-- Containment in the finite window. Neither grid alignment nor integral
amplitudes are needed for the real ledger. -/
def Fits (B : LatticeData q) (u : ι → Band G) : Prop :=
  ∀ i, B.mesh.whole.lo ≤ (u i).lo ∧ (u i).hi ≤ B.mesh.upper

theorem fits_of_cover {B : LatticeData q} {u : ι → Band G} (h : B.covers u) :
    Fits B u := fun i => ⟨h.1 i,h.2.1 i⟩

theorem fits_zoom {B : LatticeData q} {u : ι → Band G} (h : Fits B u) (ht : 0 < t) :
    Fits (zoom B ht) (move u ht) := by
  intro i
  change t * B.mesh.whole.lo ≤ (u i).lo * t ∧ (u i).hi * t ≤ factor q B.N * (t * B.mesh.whole.lo)
  rw [mul_comm t,← mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_right (h i).1 ht.le,mul_le_mul_of_nonneg_right (h i).2 ht.le⟩

section Table
variable {C : ℝ} [Group G] [Fintype G] (P : Prism q E)
variable (e : G ≃ (E →+* ℂ_[q])) (B : LatticeData q)

private theorem atLevel (s : Fin B.N) (j : ℕ) (hj : j ≤ s.val) :
    Mesh.atDelay (fun a b : Fin B.N => shifted (P.stack e a b)) s j =
      shifted (P.indexed e 0 j) := by
  unfold Mesh.atDelay
  apply congrArg (fun f : G → G → ℝ => shifted f)
  funext g k
  simp only [Prism.stack,Prism.indexed,Nat.sub_sub_self hj]
  exact P.contactAt_start _ _ _ _ _

/-- The actual term over a covering window has no grid parameters left. -/
theorem term_intrinsic (hc : Prism.Bounded q E C) (j : ℕ) (b c : Band G)
    (hb : B.mesh.whole.lo ≤ b.lo) (hb' : b.hi ≤ B.mesh.upper)
    (hl : B.mesh.whole.lo ≤ c.lo) :
    (Layers.shiftedTable P e B.mesh hc).term j b c =
      Mesh.partWeight j * (shifted (P.indexed e 0 j) b.tag c.tag * (b.amp*c.amp)) *
        contact b.lo b.hi (factor q j*c.lo) (factor q j*c.hi) := by
  let L := B.mesh.whole.lo
  have hL : 0 < L := B.mesh.whole.pos
  have he : (∑ s : Fin B.N, Region.part q L j b c s.val) =
      contact b.lo b.hi (factor q j*c.lo) (factor q j*c.hi) := by
    rw [Region.sum_part hL]
    have hx : L ≤ max b.lo (factor q j*c.lo) := hb.trans (le_max_left ..)
    have hy : min b.hi (factor q j*c.hi) ≤ Region.edge q L B.N :=
      (min_le_left ..).trans hb'
    unfold contact
    rw [max_eq_left hx,min_eq_left hy]
  rw [← he,Finset.mul_sum]
  simp only [Layers.term,Layers.shiftedTable]
  refine sum_congr rfl fun s _ => ?_
  by_cases hj : j ≤ s.val
  · rw [atLevel P e B s j hj]
  · have hlow : Region.edge q L (s.val+1) ≤ max b.lo (factor q j*c.lo) :=
      ((Region.mono q hL (Nat.lt_of_not_ge hj)).trans
        (mul_le_mul_of_nonneg_left hl (factor_pos q j).le)).trans (le_max_right ..)
    have hz : Region.part q B.mesh.whole.lo j b c s.val = 0 :=
      Region.left_off hlow
    unfold L
    rw [hz,mul_zero,mul_zero]

end Table

variable [IsGalois ℚ E] [Fintype ι] (w : FinPlace E) (P : Prism w.resPrime E)
variable (u : ι → Band Gal(E/ℚ)) {D D' : RealBook.Schedule} {x y : ℝ}

theorem raw_eq (hu : Fits (D w.resPrime x) u) (hv : Fits (D' w.resPrime y) u) :
    (LatticeData.raw w P (D w.resPrime)).linear.bill x u =
      (LatticeData.raw w P (D' w.resPrime)).linear.bill y u := by
  let hc := (Prism.uniform_bound w.resPrime E).choose_spec
  let e := Prism.branchEquiv (Prism.atPlace w)
  rw [LatticeData.raw,LatticeData.raw,Layers.linear,Layers.linear]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => tsum_congr fun j => ?_
  exact (term_intrinsic P e (D w.resPrime x) hc j (u i) (u k)
    (hu i).1 (hu i).2 (hu k).1).trans
    (term_intrinsic P e (D' w.resPrime y) hc j (u i) (u k)
      (hv i).1 (hv i).2 (hv k).1).symm

variable (R : ∀ w : FinPlace E, Prism w.resPrime E) (A : FormData E) (p : ℕ)

def Inside (D : RealBook.Schedule) (x : ℝ) (v : ι → Band G) : Prop :=
  ∀ q, Fits (D q x) v

theorem book_independent (hu : Inside D x u) (hv : Inside D' y u) :
    (Book.data D R A p).J x u = (Book.data D' R A p).J y u ∧
    (Book.data D R A p).W x u = (Book.data D' R A p).W y u := by
  have he : (Book.data D R A p).rem x u = (Book.data D' R A p).rem y u := by
    unfold Book.data Reading.rem Site.late LatticeData.ledger
    refine sum_congr rfl fun i _ => ?_
    rw [Site.times_bill,Site.times_bill]
    congr 1
    exact raw_eq _ _ u (D := D) (D' := D') (x := x) (y := y) (hu _) (hv _)
  rw [Reading.J,Reading.J,Reading.W,Reading.W,he]
  exact ⟨rfl,rfl⟩

/-- Same schedule and same x. The two families need only fit in the window. -/
theorem book_fixed (ht : 0 < t) (hu : Inside D x u) (hv : Inside D x (move u ht)) :
    (Book.data D R A p).J x (move u ht) = (Book.data D R A p).J x u / t ∧
    (Book.data D R A p).W x (move u ht) = (Book.data D R A p).W x u / t := by
  have hz : Inside (transport D ht) x (move u ht) := fun q => fits_zoom (hu q) ht
  have he := book_independent (move u ht) R A p hv hz
  exact ⟨he.1.trans (book_J u R A p ht (tracks_transport D x ht)),
    he.2.trans (book_W u R A p ht (tracks_transport D x ht))⟩

theorem recorded_fixed (a : ι → ℕ) (ht : 0 < t)
    (hu : Inside D x u) (hv : Inside D x (move u ht)) :
    recorded (Book.data D R A p) x (move u ht) a = recorded (Book.data D R A p) x u a / t := by
  have he := (book_fixed (Family.withOrders u a) R A p ht
    (D := D) (x := x) hu hv).1
  change (Book.data D R A p).J x (move (Family.withOrders u a) ht) +
    Family.width (move (Family.withOrders u a) ht) * Family.depth (move (Family.withOrders u a) ht)
      / Fintype.card Gal(E/ℚ) = _
  rw [he,mean]
  exact (add_div ..).symm

theorem total_fixed [LinearOrder Gal(E/ℚ)] (a : ι → ℕ) (ha : ∀ i, (u i).amp = a i)
    (ht : 0 < t) (hu : ∀ q, (D q x).covers u) (hv : ∀ q, (D q x).covers (move u ht))
    {T S : ℕ} (hT : Family.capIndex (move u ht) ≤ T) (hS : Family.capIndex u ≤ S)
    (hd : ∀ r : ℕ, r.Prime → A.cutoff < r → ¬ (r:ℤ) ∣ discr E) :
    Book.total (Book.run A.cutoff p T) (LatticeData.amount D R x (move u ht) a) =
      Book.total (Book.run A.cutoff p S) (LatticeData.amount D R x u a) / t := by
  have hj := (book_fixed u R A p ht (D := D) (x := x)
    (fun q => fits_of_cover (hu q)) (fun q => fits_of_cover (hv q))).1
  rw [Book.realize D R A p x (move u ht) a ha hv hT hd,
    Book.realize D R A p x u a ha hu hS hd,hj,mean,add_div]

variable (F : Type) [Field F] [NumberField F] [Algebra F E] [IsGalois ℚ F]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E] (r : Nat.Primes)

theorem account_fixed (ht : 0 < t) (hu : Inside D x u) (hv : Inside D x (move u ht)) :
    (Lens.account F E M r D).J x (move u ht) = (Lens.account F E M r D).J x u / t ∧
    (Lens.account F E M r D).W x (move u ht) = (Lens.account F E M r D).W x u / t :=
  book_fixed u (Lens.family E) (RealBook.mainData F E M (Assembly.places E) (Lens.bound E r))
    r.val ht hu hv

theorem pile_fixed (n : ℕ) (ht : 0 < t) (hu : Inside D x u) (hv : Inside D x (move u ht)) :
    (Lens.account F E M r D).J x (pile n (move u ht)) =
        (n:ℝ)^2 * ((Lens.account F E M r D).J x u / t) ∧
    (Lens.account F E M r D).W x (pile n (move u ht)) =
        (n:ℝ)^2 * ((Lens.account F E M r D).W x u / t) := by
  have he := pile_same n (move u ht)
  have h := account_fixed u F M r ht hu hv
  rw [he.account_J F E M r D x,he.account_W F E M r D x,Reading.J_boost,Reading.W_boost,h.1,h.2]
  exact ⟨rfl,rfl⟩

/-- Scale endpoints by A(z), so the reciprocal length is L(z)=1/A(z).
The outer sum bills each leaf separately, with no off-leaf cross terms. -/
theorem leaves_fixed {I : Type} [Fintype I] {ι : I → Type} [∀ i, Fintype (ι i)]
    (v : ∀ i, ι i → Band Gal(E/ℚ)) (b : I → ℝ) (hb : ∀ i, 0 < b i) (n : I → ℕ)
    (hu : ∀ i, Inside D x (v i)) (hv : ∀ i, Inside D x (move (v i) (hb i))) :
    (∑ i, (Lens.account F E M r D).J x (pile (n i) (move (v i) (hb i)))) =
      (∑ i, (n i:ℝ)^2 * (1 / b i) * (Lens.account F E M r D).J x (v i)) ∧
    (∑ i, (Lens.account F E M r D).W x (pile (n i) (move (v i) (hb i)))) =
      ∑ i, (n i:ℝ)^2 * (1 / b i) * (Lens.account F E M r D).W x (v i) := by
  have he (i : I) := pile_fixed (v i) F M r (n i) (hb i) (hu i) (hv i)
  constructor
  · refine sum_congr rfl fun i _ => ?_
    rw [(he i).1]
    ring
  · refine sum_congr rfl fun i _ => ?_
    rw [(he i).2]
    ring

/-- Multiplying the endpoints themselves by 1/A multiplies
the bill by A. -/
theorem compressed {a : ℝ} (ha : 0 < a) (hu : Inside D x u)
    (hv : Inside D x (move u (one_div_pos.mpr ha))) :
    (Lens.account F E M r D).J x (move u (one_div_pos.mpr ha)) =
        a * (Lens.account F E M r D).J x u ∧
    (Lens.account F E M r D).W x (move u (one_div_pos.mpr ha)) =
        a * (Lens.account F E M r D).W x u := by
  simpa only [one_div,div_inv_eq_mul,mul_comm a] using account_fixed u F M r (one_div_pos.mpr ha) hu hv

end Goldbach.Cubic.Period.Vertical

end

/-!
SPDX-License-Identifier: Apache-2.0

# Simultaneous finite-leaf realization and the obstruction outside a fixed window
-/
noncomputable section
namespace Goldbach.Cubic.Period.Vertical
open Goldbach.Carry.Cyc.Fiber NumberField Finset Filter
open OAI.NumberTheory.Beal.Jets Goldbach.Arithmetic.Contact
open OAI.NumberTheory.Transcendence.Arith
open Arch.Far (profile)
open scoped Classical

variable {G I ι κ : Type} {t : ℝ}

/-- One constant schedule, with real alignment of both endpoint systems. -/
theorem simultaneous [Fintype I] {α : I → Type} [∀ i, Fintype (α i)]
    (v : ∀ i, α i → Band G) (b : I → ℝ) (hb : ∀ i, 0 < b i) :
    ∃ D : RealBook.Schedule, (∀ q x, D q x = D q 0) ∧
      ∀ q x i, (D q x).covers (v i) ∧ (D q x).covers (move (v i) (hb i)) := by
  let U (i : I) := Sum.elim (v i) (move (v i) (hb i))
  choose B h using fun q => LatticeData.common q I (fun i => α i ⊕ α i) U
  refine ⟨fun q _ => B q,fun _ _ => rfl,fun q _ i => ?_⟩
  have hh := h q i
  exact ⟨⟨fun j => hh.1 (.inl j),fun j => hh.2.1 (.inl j),fun j => hh.2.2 (.inl j)⟩,
    ⟨fun j => hh.1 (.inr j),fun j => hh.2.1 (.inr j),fun j => hh.2.2 (.inr j)⟩⟩

theorem profile_move [Fintype ι] (u : ι → Band G) (ht : 0 < t) (g : G) (z : ℝ) :
    profile (move u ht) g z = profile u g (z/t) := by
  simp only [profile,move,Arch.Cap.Window.read_move]

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
variable (F : Type) [Field F] [NumberField F] [Algebra F E] [IsGalois ℚ F]
variable (M : ℕ) [Fact M.Prime] [IsCyclotomicExtension {M} F E] (p : Nat.Primes)

/-- A re-cut pile may have unrelated indexing. The profile multiplier c
enters quadratically, the endpoint multiplier t inversely. -/
theorem profile_account [Fintype ι] [Fintype κ]
    (u : ι → Band Gal(E/ℚ)) (v : κ → Band Gal(E/ℚ)) (c : ℝ) (ht : 0 < t)
    (h : ∀ g z, profile v g z = c * profile u g (z/t))
    {D : RealBook.Schedule} {x : ℝ} (hu : Inside D x u) (hv : Inside D x (move u ht)) :
    (Lens.account F E M p D).J x v = c^2 * ((Lens.account F E M p D).J x u / t) ∧
    (Lens.account F E M p D).W x v = c^2 * ((Lens.account F E M p D).W x u / t) := by
  have he : Refine.Same v (boost c (move u ht)) := by
    intro g z
    change profile v g z = profile (Arch.Far.times c (move u ht)) g z
    rw [Arch.Far.profile_times,profile_move,h]
  have hm := account_fixed u F M p ht hu hv
  rw [he.account_J F E M p D x,he.account_W F E M p D x,Reading.J_boost,Reading.W_boost,hm.1,hm.2]
  exact ⟨rfl,rfl⟩

theorem realize_leaves [Fintype I] {α : I → Type} [∀ i, Fintype (α i)]
    (v : ∀ i, α i → Band Gal(E/ℚ)) (b : I → ℝ) (hb : ∀ i, 0 < b i) (n : I → ℕ) :
    ∃ D : RealBook.Schedule, (∀ q x, D q x = D q 0) ∧
      (∀ q x i, (D q x).covers (v i) ∧ (D q x).covers (move (v i) (hb i))) ∧
      ∀ x, (∑ i, (Lens.account F E M p D).J x (pile (n i) (move (v i) (hb i)))) =
        (∑ i, (n i:ℝ)^2 * (1 / b i) * (Lens.account F E M p D).J x (v i)) ∧
      (∑ i, (Lens.account F E M p D).W x (pile (n i) (move (v i) (hb i)))) =
        ∑ i, (n i:ℝ)^2 * (1 / b i) * (Lens.account F E M p D).W x (v i) := by
  obtain ⟨D,he,hu⟩ := simultaneous v b hb
  refine ⟨D,he,hu,fun x => ?_⟩
  exact leaves_fixed F M p v b hb n (D := D) (x := x)
    (fun i q => fits_of_cover (hu q x i).1) (fun i q => fits_of_cover (hu q x i).2)

section Obstruction
/-- Every group label occurs with amplitude one across the same interval. -/
def testRow (N : ℕ) (g : G) : Band G :=
  ⟨g,1,1,(N:ℝ)+1,one_pos,le_add_of_nonneg_left (Nat.cast_nonneg _)⟩

private theorem hit_one (q : Nat.Primes) (N : ℕ) (hq : q.val ≤ N) :
    0 < contact 1 (N+1:ℝ) (factor q 1 * 1) (factor q 1 * (N+1:ℝ)) := by
  have hp := prime_gt q
  have h : (q.val:ℝ) < N + 1 := lt_of_le_of_lt (Nat.cast_le.mpr hq) (lt_add_of_pos_right _ one_pos)
  have hh : (N:ℝ) + 1 ≤ q.val * ((N:ℝ)+1) := le_mul_of_one_le_left (by positivity) hp.le
  simp only [contact,factor,pow_one,mul_one,max_eq_right hp.le,min_eq_left hh,ite_eq_left h]
  exact sub_pos.mpr ((inv_lt_inv₀ (show (0:ℝ)< N + 1 by positivity) (zero_lt_one.trans hp)).mpr h)

variable (w : FinPlace E) (P : Prism w.resPrime E)
private theorem positive_raw (N : ℕ) (L : ℝ → LatticeData w.resPrime) (x : ℝ)
    (hq : w.resPrime.val ≤ N) (h : Fits (L x) (testRow (G := Gal(E/ℚ)) N)) :
    0 < (LatticeData.raw w P L).linear.bill x (testRow (G := Gal(E/ℚ)) N) := by
  let q := w.resPrime
  let U := testRow (G := Gal(E/ℚ)) N
  let e := Prism.branchEquiv (Prism.atPlace w)
  let hc := (Prism.uniform_bound w.resPrime E).choose_spec
  let S := LatticeData.raw w P L
  have he (g k : Gal(E/ℚ)) (j : ℕ) :
      S.entry x j (U g) (U k) =
        Mesh.partWeight j * (shifted (P.indexed e 0 j) g k * (1*1)) *
          contact 1 (N+1:ℝ) (factor q j * 1) (factor q j * (N+1:ℝ)) :=
    term_intrinsic P e (L x) hc j (U g) (U k) (h g).1 (h g).2 (h k).1
  have h0 (g k : Gal(E/ℚ)) (j : ℕ) : 0 ≤ S.entry x j (U g) (U k) := by
    rw [he]
    have hw : 0 ≤ Mesh.partWeight j := by unfold Mesh.partWeight; split <;> norm_num
    have hn : 0 ≤ shifted (P.indexed e 0 j) g k :=
      shifted_nonneg _ (fun i l => P.contactAt_nonneg 0 j (e i) (e l)) g k
    exact mul_nonneg (mul_nonneg hw (mul_nonneg hn (by norm_num))) (Region.pos one_pos)
  have hr (g : Gal(E/ℚ)) : 0 < ∑ k, S.entry x 1 (U g) (U k) := by
    simp only [he,Mesh.partWeight,one_ne_zero,ite_false,one_mul,mul_one,← Finset.sum_mul,
      shifted_row]
    have hh := hit_one q N hq
    rw [mul_one] at hh
    refine mul_pos ?_ hh
    unfold Goldbach.Arithmetic.Contact.density
    refine div_pos ?_ (by positivity)
    refine sum_pos (fun i _ => ?_) univ_nonempty
    exact (Real.log_pos (prime_gt w.resPrime)).trans_eq (P.indexed_row e 0 1 one_pos i).symm
  have hel : S.linear = S := by
    unfold S
    rw [LatticeData.raw,Layers.linear]
  change 0 < S.linear.bill x U
  rw [hel]
  refine lt_of_lt_of_le (sum_pos (fun g _ => hr g) univ_nonempty) ?_
  refine sum_le_sum fun g _ => sum_le_sum fun k _ => ?_
  exact (S.summable x (U g) (U k)).le_tsum 1 fun j _ => h0 g k j

theorem positive_rem (R : ∀ w : FinPlace E, Prism w.resPrime E) (A : FormData E) (r : ℕ)
    (h : (Book.small A.cutoff r).Nonempty) {D : RealBook.Schedule} {x : ℝ}
    (hu : Inside D x (testRow (G := Gal(E/ℚ)) A.cutoff)) :
    0 < (Book.data D R A r).rem x (testRow (G := Gal(E/ℚ)) A.cutoff) := by
  let H := Book.small A.cutoff r
  let U := testRow (G := Gal(E/ℚ)) A.cutoff
  have hp : ∀ q ∈ H, Nat.Prime q := fun q hq => (mem_filter.mp hq).2.1
  have hv : (Book.above E H).Nonempty := by
    have hw := Book.prime_above (K := E) H (fun _ => 1) hp
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he,sum_empty] at hw
    have hs : (0 : ℝ) < ∑ _ ∈ H, (1:ℝ) := sum_pos (fun _ _ => one_pos) h
    exact hs.ne hw
  let B (v : FinPlace E) := (LatticeData.raw v (R v) (D v.resPrime)).linear.bill x U
  unfold Book.data Reading.rem Site.late LatticeData.ledger
  simp only [Site.times_bill]
  rw [Book.sum_enum (Book.above E H) (fun v => v.place.weight * B v)]
  refine sum_pos (fun v hq => mul_pos v.place.weight_pos ?_) hv
  exact positive_raw v (R v) A.cutoff (D v.resPrime) x
    (mem_Iic.mp (mem_filter.mp (Book.above_iff.mp hq)).1) (hu _)

/-- Any nonempty small-prime bill exhibits an actual obstruction to
unrestricted dilation of the bands with the table held fixed. -/
theorem counterexample (R : ∀ w : FinPlace E, Prism w.resPrime E) (A : FormData E) (r : ℕ)
    (h : (Book.small A.cutoff r).Nonempty) :
    ∃ (D : RealBook.Schedule) (u : Gal(E/ℚ) → Band Gal(E/ℚ)),
      (∀ q x, (D q x).covers u) ∧ ∀ x, ∀ᶠ t : ℝ in atTop, ∀ ht : 0 < t,
        (Book.data D R A r).J x (move u ht) < (Book.data D R A r).J x u / t ∧
        (Book.data D R A r).W x u / t < (Book.data D R A r).W x (move u ht) := by
  let U := testRow (G := Gal(E/ℚ)) A.cutoff
  choose B hb using fun q => LatticeData.common q Unit (fun _ => Gal(E/ℚ)) (fun _ => U)
  let D : RealBook.Schedule := fun q _ => B q
  refine ⟨D,U,fun q _ => hb q (),fun x => ?_⟩
  have he := positive_rem R A r h (D := D) (x := x) (fun q => fits_of_cover (hb q ()))
  filter_upwards [fixed_tail U R A r D x] with t ht ht'
  rw [(ht ht').1,(ht ht').2]
  exact ⟨(div_lt_div_iff_of_pos_right ht').mpr (lt_add_of_pos_right _ he),
    (div_lt_div_iff_of_pos_right ht').mpr (sub_lt_self _ he)⟩

end Obstruction
end Goldbach.Cubic.Period.Vertical
end
end FileRieszLensMove

section FileRieszLensCharge
/-!
SPDX-License-Identifier: Apache-2.0

# From genuine local probes to the averaged overlap fee

The integral basis argument below is extracted from our RieszLensMove,
whose elimination lemmas are private. We expose its column representation
here for further use. The subsequent transport changes both the prism and
the integer arguments of the evaluations, including at ramified places.
Uses the public JetsPart02 conventions of OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Prism

open NumberField Finset OAI.NumberTheory.Transcendence.Arith.Local
open Fontaine (Branch arithBasis)

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] (P : Prism p K)
variable (s : ℕ)

private theorem base_vanish_dvd (z : P.R) (hz : ∀ σ, P.ev (s,σ) z = 0) :
    P.xi s ∣ z := by
  rw [P.xi_eq_prod]
  suffices h : ∀ S : Finset (Branch p K), (∏ i ∈ S, P.eta (s,i)) ∣ z from h univ
  classical
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    obtain ⟨a,ha⟩ := ih
    have he := hz i
    rw [ha,map_mul,map_prod] at he
    have hn : (∏ j ∈ S, P.ev (s,i) (P.eta (s,j))) ≠ 0 :=
      prod_ne_zero_iff.mpr fun j hj => P.ev_eta_ne fun h => hi ((show j = i from (congrArg Prod.snd h).symm) ▸ hj)
    obtain ⟨b,hb⟩ := (P.ker (s,i) a).mp ((mul_eq_zero.mp he).resolve_left hn)
    rw [prod_insert hi]
    exact ⟨b,by rw [ha,hb]; ring⟩

section Basis
variable [LinearOrder (Branch p K)]

private def base_pivotProduct (S : Finset (Branch p K)) (j : Branch p K) :=
  ∏ i ∈ S.filter (· < j), P.eta (s,i)

/-- Eliminate one branch at a time, in increasing order. -/
private theorem base_divide (z : P.R) (S : Finset (Branch p K)) :
    ∃ (c : Branch p K → ℂ_[p]) (r : P.R), (∀ i ∈ S, ‖c i‖ ≤ 1) ∧
      z = (∑ i ∈ S, P.base_pivotProduct s S i * P.teich s (c i)) + (∏ i ∈ S, P.eta (s,i)) * r := by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨0,z,by simp⟩
  | insert a S ha ih =>
    obtain ⟨c,r,hc,hr⟩ := ih
    have hn : a ∉ S := fun h => (ha a h).false
    let v := P.ev (s,a) r
    have hv : ‖v‖ ≤ 1 := P.norm_ev_le_one ..
    obtain ⟨r',he⟩ := (P.ker (s,a) (r - P.teich s v)).mp (by
      rw [map_sub,P.ev_teich _ _ _ hv]; exact sub_self _)
    let c' := Function.update c a v
    refine ⟨c',r',?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · simpa only [c',Function.update_self] using hv
      · simpa only [c',Function.update_of_ne (ha i hi).ne] using hc i hi
    have hm : P.base_pivotProduct s (insert a S) a = ∏ i ∈ S, P.eta (s,i) := by
      simp only [base_pivotProduct,filter_insert,lt_irrefl,ite_false,filter_true_of_mem ha]
    have hs : (∑ i ∈ S, P.base_pivotProduct s (insert a S) i * P.teich s (c' i)) =
        ∑ i ∈ S, P.base_pivotProduct s S i * P.teich s (c i) := by
      refine sum_congr rfl fun i hi => ?_
      simp only [base_pivotProduct,filter_insert,(ha i hi).not_gt,ite_false,c',Function.update_of_ne (ha i hi).ne]
    rw [sum_insert hn,prod_insert hn,hm,hs,hr,show c' a = v from Function.update_self ..,
      sub_eq_iff_eq_add.mp he]
    ring

private def base_stair : Matrix (Branch p K) (Branch p K) ℂ_[p] :=
  Matrix.of fun i j => P.ev (s,i) (P.base_pivotProduct s univ j)

private theorem base_stair_det :
    ‖(P.base_stair s).det‖ ^ 2 ≤ ‖(discr K : ℂ_[p])‖ := by
  have ht : (P.base_stair s).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp only [base_stair,Matrix.of_apply,base_pivotProduct,map_prod]
    exact prod_eq_zero (mem_filter.mpr ⟨mem_univ i,hij⟩) (P.ev_eta_self _)
  let f (i j : Branch p K) := ‖P.ev (s,i) (P.eta (s,j))‖
  have hn (i : Branch p K) (j) (hj : j ∈ univ.filter (· < i)) : f i j ≠ 0 :=
    norm_ne_zero_iff.mpr (P.ev_eta_ne fun h => (mem_filter.mp hj).2.ne' (congrArg Prod.snd h))
  have hprod (i : Branch p K) : (∏ j ∈ univ.filter (· < i), f i j) ≠ 0 :=
    prod_ne_zero_iff.mpr (hn i)
  rw [Matrix.det_of_isLowerTriangular _ ht,norm_prod]
  simp only [base_stair,Matrix.of_apply,base_pivotProduct,map_prod,norm_prod]
  change (∏ i, ∏ j ∈ univ.filter (· < i), f i j)^2 ≤ _
  have hp : 0 < ∏ i, ∏ j ∈ univ.filter (· < i), f i j :=
    prod_pos fun i _ => prod_pos fun j hj => lt_of_le_of_ne (norm_nonneg _) (hn i j hj).symm
  have hd : 0 < ‖(discr K : ℂ_[p])‖ := norm_pos_iff.mpr (by exact_mod_cast discr_ne_zero K)
  apply (Real.log_le_log_iff (pow_pos hp 2) hd).mp
  rw [Real.log_pow,Real.log_prod (fun i _ => hprod i),Nat.cast_ofNat]
  have hlog (i : Branch p K) := Real.log_prod (hn i)
  simp_rw [hlog]
  exact P.contact_discr s

private theorem base_det_unit {B : Type} [Fintype B] [DecidableEq B]
    (C : Matrix B B ℂ_[p]) (h : ∀ i j, ‖C i j‖ ≤ 1) : ‖C.det‖ ≤ 1 := by
  let f (σ : Equiv.Perm B) := Equiv.Perm.sign σ • ∏ i, C (σ i) i
  have hf (σ) : ‖f σ‖ ≤ 1 := by
    have hp : ‖∏ i, C (σ i) i‖ ≤ 1 := by
      rw [norm_prod]
      exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => h _ i)
    unfold f
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ|hσ <;> rw [hσ] <;> simpa [Units.smul_def] using hp
  rw [Matrix.det_apply]
  suffices hs : ∀ S : Finset (Equiv.Perm B), ‖∑ σ ∈ S, f σ‖ ≤ 1 from hs univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hf a) ih)

private theorem base_det_bound (z : Branch p K → P.R) :
    ‖(Matrix.of fun i j : Branch p K => P.ev (s,i) (z j)).det‖ ^ 2 ≤ ‖(discr K : ℂ_[p])‖ := by
  choose c r h using fun j => P.base_divide s (z j) univ
  let C := Matrix.of fun i j => c j i
  have hm : (Matrix.of fun i j : Branch p K => P.ev (s,i) (z j)) = P.base_stair s * C := by
    ext i j
    rw [Matrix.of_apply,(h j).2,map_add,map_mul,map_prod,prod_eq_zero (mem_univ i)
      (P.ev_eta_self (s,i)),zero_mul,add_zero,map_sum,Matrix.mul_apply]
    exact sum_congr rfl fun a ha => by
      rw [map_mul,P.ev_teich _ _ _ ((h j).1 a ha)]
      rfl
  rw [hm,Matrix.det_mul,norm_mul,mul_pow]
  exact (mul_le_of_le_one_right (sq_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (base_det_unit C (fun i j => (h j).1 i (mem_univ i))))).trans
    (P.base_stair_det s)

def base_liftCol (c : Branch p K → ℂ_[p]) : P.R :=
  ∑ j, P.of (arithBasis p K j) * P.teich s (c j)

omit [LinearOrder (Branch p K)] in
private theorem base_ev_lift (c : Branch p K → ℂ_[p]) (hc : ∀ j, ‖c j‖ ≤ 1)
    (d : ℕ) (σ : Branch p K) :
    P.ev (s+d,σ) (P.base_liftCol s c) = ∑ j, σ (arithBasis p K j) * (c j)^(p.val^d) := by
  rw [base_liftCol,map_sum]
  exact sum_congr rfl fun j _ => by rw [map_mul,P.ev_of,P.ev_shift_teich _ _ _ _ (hc j)]

/-- The integral basis spans every evaluated column over the closed unit ball. -/
theorem base_represent (z : P.R) :
    ∃ c : Branch p K → ℂ_[p], (∀ j, ‖c j‖ ≤ 1) ∧ P.xi s ∣ z - P.base_liftCol s c := by
  let B := Matrix.of fun i j : Branch p K => i (arithBasis p K j)
  let v := fun i : Branch p K => P.ev (s,i) z
  have hb : B.det ^ 2 = (discr K : ℂ_[p]) := Fontaine.branch_det
  have hn : B.det ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : (2:ℕ) ≠ 0)] at hb
    exact (Int.cast_ne_zero.mpr (discr_ne_zero K)) hb.symm
  let c := fun j => B.cramer v j / B.det
  have hc (j) : ‖c j‖ ≤ 1 := by
    have he : B.updateCol j v = Matrix.of fun i k : Branch p K =>
        P.ev (s,i) (if k = j then z else P.of (arithBasis p K k)) := by
      ext i k
      rw [Matrix.updateCol_apply,Matrix.of_apply]
      by_cases h : k = j <;> simp only [h,ite_true,ite_false,B,v,Matrix.of_apply,P.ev_of]
    have hu := P.base_det_bound s (fun k => if k = j then z else P.of (arithBasis p K k))
    rw [← he,← hb,norm_pow] at hu
    change ‖B.cramer v j / B.det‖ ≤ 1
    rw [norm_div,
      div_le_one (norm_pos_iff.mpr hn),Matrix.cramer_apply]
    exact le_of_sq_le_sq hu (norm_nonneg _)
  refine ⟨c,hc,P.base_vanish_dvd s _ fun i => ?_⟩
  have hv := congrFun (Matrix.mulVec_cramer B v) i
  change (∑ j, B i j * B.cramer v j) = B.det * v i at hv
  rw [map_sub,sub_eq_zero]
  have he := P.base_ev_lift s c hc 0 i
  simp only [Nat.add_zero,pow_zero,pow_one] at he
  rw [he]
  change v i = ∑ j, B i j * (B.cramer v j / B.det)
  simp only [← mul_div_assoc,← sum_div,hv,mul_div_cancel_left₀ _ hn]

end Basis

/-- An integral change of arguments suffices to compare two prism models. -/
theorem compare_integral (Q : Prism p K) (d : ℕ) (σ τ σ' τ' : Branch p K)
    (f : 𝓞 K → 𝓞 K) (hs : ∀ x, σ' (f x) = σ x) (ht : ∀ x, τ' (f x) = τ x) :
    ‖P.ev (s+d,σ) (P.eta (s,τ))‖ ≤ ‖Q.ev (s+d,σ') (Q.eta (s,τ'))‖ := by
  let e := Fintype.equivFin (Branch p K)
  let _ : LinearOrder (Branch p K) := LinearOrder.lift' e e.injective
  obtain ⟨c,hc,a,ha⟩ := P.base_represent s (P.eta (s,τ))
  have hz : P.ev (s,τ) (P.xi s) = 0 := (P.ker ..).mpr (P.eta_dvd_xi (s,τ))
  have hu := congrArg (P.ev (s,τ)) ha
  rw [map_sub,P.ev_eta_self,map_mul,hz,zero_mul,sub_eq_zero] at hu
  let z := ∑ j, Q.of (f (arithBasis p K j)) * Q.teich s (c j)
  have he (n : ℕ) (i i' : Branch p K) (h : ∀ x, i' (f x) = i x) :
      P.ev (s+n,i) (P.base_liftCol s c) = Q.ev (s+n,i') z := by
    rw [P.base_ev_lift s c hc n i]
    unfold z
    rw [map_sum]
    exact sum_congr rfl fun j _ => by
      rw [map_mul,Q.ev_of,h,Q.ev_shift_teich _ _ _ _ (hc j)]
  have hz' : Q.ev (s,τ') z = 0 := (he 0 τ τ' ht).symm.trans hu.symm
  have hq := Q.contact_test s d σ' τ' z
  rw [hz',zero_pow (pow_ne_zero d p.prop.ne_zero),sub_zero,← he d σ σ' hs] at hq
  have hxi : ‖P.ev (s+d,σ) (P.xi s)‖ ≤ ‖Q.ev (s+d,σ') (Q.eta (s,τ'))‖ := by
    obtain ⟨b,hb⟩ := Q.eta_dvd_xi (s,τ')
    have heq : P.ev (s+d,σ) (P.xi s) = Q.ev (s+d,σ') (Q.xi s) := by
      rw [P.ev_shift_xi,Q.ev_shift_xi]
    change Q.xi s = _ at hb
    rw [heq,hb,map_mul,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (Q.norm_ev_le_one ..)
  rw [sub_eq_iff_eq_add.mp ha,map_add,map_mul]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le
    (by rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _)
      (P.norm_ev_le_one ..)).trans hxi) hq)

variable [IsGalois ℚ K] (Q : Prism p K) (σ : K →+* ℂ_[p])

/-- The conjugate branch pair tests exactly the same ring of integers.
Both the starting level and the prism may be changed. -/
theorem indexed_right (r d : ℕ) (g h z : Gal(K/ℚ)) :
    P.indexed (branchEquiv σ) s d (g*z) (h*z) = Q.indexed (branchEquiv σ) r d g h := by
  let e := branchEquiv σ
  have hs (i : Gal(K/ℚ)) (x : 𝓞 K) : e (i*z) (z⁻¹ • x : 𝓞 K) = e i x := by
    change σ (i (z (z.symm (x : K)))) = σ (i (x : K))
    rw [AlgEquiv.apply_symm_apply]
  unfold indexed
  rw [Q.contactAt_start r s]
  unfold contactAt
  rw [le_antisymm
    (P.compare_integral s Q d (e (g*z)) (e (h*z)) (e g) (e h) (fun x => z • x)
      (fun _ => rfl) (fun _ => rfl))
    (Q.compare_integral s P d (e g) (e h) (e (g*z)) (e (h*z)) (fun x => z⁻¹ • x)
      (hs g) (hs h))]

/-- In particular shifting the raw two-slot matrix and averaging is redundant. -/
theorem shifted_stack {N : ℕ} (i k : Fin N) :
    Goldbach.Arithmetic.Contact.shifted (P.stack (branchEquiv σ) i k) =
      Q.stack (branchEquiv σ) i k := by
  funext g h
  have hn : (Fintype.card Gal(K/ℚ):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold Goldbach.Arithmetic.Contact.shifted stack
  simp only [P.indexed_right k.val Q σ k.val,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    mul_div_cancel_left₀ _ hn]

end OAI.NumberTheory.Beal.Jets.Prism
end

noncomputable section
namespace Goldbach.Arithmetic.Mixer

open Goldbach.Cubic.Period Goldbach.Cubic.Period.Family
open Goldbach.Cubic.Period.LatticeData
open OAI.NumberTheory.Beal.Jets NumberField Finset
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [LinearOrder Gal(K/ℚ)]
variable {B E : Type} [Fintype B] [Fintype E] (M : Mixer B)
variable (v : FinPlace K) (P Q : Prism v.resPrime K)
variable (L : LatticeData v.resPrime) (u : E → Band Gal(K/ℚ))

/-- A single unrotated physical table gives exactly the averaged amount.
No condition on the discriminant, labels or alignment is required. -/
theorem scalar_amount (a : E → ℕ) :
    averaged v P L u a =
      let _ := L.sized
      (actual v L.mesh).cross Q (marks u L.mesh a) := by
  let _ := L.sized
  let e := Prism.branchEquiv (Prism.atPlace v)
  let lo := fun i => (u i).lo
  let hi := fun i => (u i).hi
  let tag := fun i => (u i).tag
  change (∑ z : Gal(K/ℚ), (L.mesh.toTable e).cross P
    (L.mesh.orders lo hi (fun i => tag i*z) a)) / (Fintype.card Gal(K/ℚ):ℝ) =
    (L.mesh.toTable e).cross Q (L.mesh.orders lo hi tag a)
  rw [Mesh.average_layers,Mesh.real_layers]
  have he : (fun i k : Fin L.N => Goldbach.Arithmetic.Contact.shifted (P.stack e i k)) =
      Q.stack e := funext fun i => funext fun k => P.shifted_stack Q (Prism.atPlace v) i k
  rw [he]

variable (D : ∀ p : Nat.Primes, ℝ → LatticeData p)
variable (W : ∀ w : FinPlace K, Prism w.resPrime K) (x : ℝ) (q : B → E → ℕ)

/-- The right side is the price in Schedule.acquire, with the original row
and with the available prism Q, which need not be the book's prism. -/
theorem assessed_price (c j : ℕ) (t : B → ℝ) (hs : Arch.DisjointTags u)
    (hD : ∀ l, (D l x).covers u) :
    M.assessed D W x u q c j t v =
      let _ := (D v.resPrime x).sized
      M.price (actual v (D v.resPrime x).mesh) Q
        (fun i => marks u (D v.resPrime x).mesh (q i)) c j t := by
  let _ := (D v.resPrime x).sized
  have he (a : E → ℕ) : amount D W x u a v =
      (actual v (D v.resPrime x).mesh).cross Q (marks u (D v.resPrime x).mesh a) :=
    scalar_amount v (W v) Q _ u a
  rw [M.one_fee D W x u q c j t hs hD v]
  simp_rw [he]
  exact (M.charge_eq v (D v.resPrime x).mesh u q Q hs (hD _) c j t).symm

end Goldbach.Arithmetic.Mixer

namespace Goldbach.Arithmetic.Schedule

open Goldbach.Cubic.Period Goldbach.Cubic.Period.Family
open Goldbach.Carry.Cyc.Fiber
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone NumberField Finset
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [LinearOrder Gal(K/ℚ)]
variable {B E : Type} [Fintype B] [Fintype E]
variable (H : Finset ℕ) (D : RealBook.Schedule) (x : ℝ)

/-- The product modulus contains exactly the primes of the requested book. -/
def support : Finset Nat.Primes := H.subtype Nat.Prime

omit [IsGalois ℚ K] [LinearOrder Gal(K/ℚ)] in
theorem mem_support (v : FinPlace K) (h : v ∈ Book.above K H) :
    v.resPrime ∈ support H :=
  mem_subtype.mpr (Book.above_iff.mp h)

/-- One rate works simultaneously for both unweighted and dyadic entries. -/
structure Stock (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] [LinearOrder Gal(K/ℚ)]
    (H : Finset ℕ) (D : RealBook.Schedule) (x : ℝ) where
  P : ∀ w : FinPlace K, Prism w.resPrime K
  ready : ∀ w, Available w (P w)
  rate : ℝ
  pos : 0 < rate
  holds : ∀ w ∈ Book.above K H,
    (actual w (D w.resPrime x).mesh).Rate (P w) 2 rate ∧
    (actual w (D w.resPrime x).mesh).Rate (P w) 1 rate

theorem stock : Nonempty (Stock K H D x) := by
  obtain ⟨Q,hQ⟩ := all_places K
  let V := Book.above K H
  obtain ⟨R,hR,h⟩ := uniform (fun i : V => i.val)
    (fun i => D i.val.resPrime x) (fun i => Q i.val) 2
  exact ⟨⟨Q,hQ,R,hR,fun v hv => h ⟨v,hv⟩⟩⟩

variable (M : Mixer B) (u : E → Goldbach.Cubic.Period.Band Gal(K/ℚ)) (q : B → E → ℕ)
variable (W : ∀ w : FinPlace K, Prism w.resPrime K)
variable {R : ℝ} {r j : ℕ} {δ : B → ℝ}

/-- The price is fixed before choosing the scale, cut, previous modulus
or common bottom. The acquired data include the actual supply implication. -/
def Issued (A : Layout M R r j δ) (c : ℕ) : Prop :=
  ∀ v ∈ Book.above K H, ∀ (a : ℕ) {κ : ℝ} (Z : ScaledModel v κ) (hk : 0 < κ)
    (C : Cut) (d : ℝ), 0 ≤ d →
    Nonempty (Acquired M (support H) A a u q Z hk C d c (M.assessed D W x u q c j A.t v))

theorem issue (s : Stock K H D x) (A : Layout M s.rate r j δ)
    (hs : Arch.DisjointTags u) (hD : ∀ l, (D l x).covers u)
    (hr : 1 ≤ r) (hq : ∀ i, ∑ e, q i e ≤ r) {c : ℕ} (hc : c = 2 ∨ c = 1) :
    Issued H D x M u q W A c := by
  intro v hv a κ Z hk C d hd
  let _ := (D v.resPrime x).sized
  have hR : (actual v (D v.resPrime x).mesh).Rate (s.P v) c s.rate := by
    rcases hc with rfl|rfl
    · exact (s.holds v hv).1
    · exact (s.holds v hv).2
  have hpos : 0 < c := by omega
  rw [M.assessed_price v (s.P v) u D W x q c j A.t hs hD]
  exact acquire M (support H) A a u q Z hk C d c (D v.resPrime x).mesh (s.P v)
    (s.ready v) (mem_support H v hv) hd hR hpos hr hq (hD _)

def rowBound (q : B → E → ℕ) := 1 + univ.sup (fun i => ∑ e, q i e)

theorem rowBound_pos : 1 ≤ rowBound q := Nat.le_add_right ..

theorem row_le (i : B) : ∑ e, q i e ≤ rowBound q :=
  (le_sup (f := fun k => ∑ e, q k e) (mem_univ i)).trans (Nat.le_add_left ..)

/-- Neither the available prism, the rate, nor the heights are parameters.
Both costs refer to one system of old and new moduli. -/
theorem supply (hs : Arch.DisjointTags u) (hD : ∀ l, (D l x).covers u) (j : ℕ) :
    ∃ (R : ℝ) (A : Layout M R (rowBound q) j (M.notch u q)), 0 < R ∧
      Issued H D x M u q W A 2 ∧ Issued H D x M u q W A 1 := by
  obtain ⟨s⟩ := stock (K := K) H D x
  obtain ⟨A⟩ := layout M s.pos (rowBound q) j (M.notch u q)
  exact ⟨s.rate,A,s.pos,issue H D x M u q W s A hs hD (rowBound_pos q) (row_le q) (.inl rfl),
    issue H D x M u q W s A hs hD (rowBound_pos q) (row_le q) (.inr rfl)⟩

abbrev Places (K : Type) [Field K] [NumberField K] (H : Finset ℕ) := ↥(Book.above K H)

/-- Simultaneous measurements. The places need not have the
same scaled model, sector, or old floor. -/
structure Labs (K : Type) [Field K] [NumberField K] (H : Finset ℕ) where
  κ : Places K H → ℝ
  pos : ∀ v, 0 < κ v
  lab : ∀ v, ScaledModel v.val (κ v)
  cut : Places K H → Cut
  floor : Places K H → ℝ
  nonneg : ∀ v, 0 ≤ floor v

variable {H D x M u q W} {A : Layout M R r j δ} {c : ℕ}

def receipts (H : Finset ℕ) (D : RealBook.Schedule) (x : ℝ) (M : Mixer B)
    (u : E → Goldbach.Cubic.Period.Band Gal(K/ℚ)) (q : B → E → ℕ)
    (W : ∀ w : FinPlace K, Prism w.resPrime K) (A : Layout M R r j δ) (c a : ℕ)
    (Z : Labs K H) :=
  ∀ v : Places K H, Acquired M (support H) A a u q (Z.lab v) (Z.pos v) (Z.cut v)
    (Z.floor v) c (M.assessed D W x u q c j A.t v.val)

def baseCost (K : Type) [Field K] [NumberField K] (H : Finset ℕ)
    (A : Layout M R r j δ) (a : ℕ) :=
  (Fintype.card (B ⊕ B) : ℝ) * (A.ceiling a *
    (Module.finrank ℚ K * Real.log (prior (support H) A.stepSize a)))

variable {a : ℕ} {Z : Labs K H}

def netCaps (Q : receipts H D x M u q W A c a Z) :=
  ∑ v : Places K H, v.val.place.weight * ((Q v).probe.cap - baseCost K H A a)

theorem Issued.collect (h : Issued H D x M u q W A c) (a : ℕ) (Z : Labs K H) :
    ∃ Q : receipts H D x M u q W A c a Z,
      Book.total H (M.assessed D W x u q c j A.t) ≤ netCaps Q := by
  let Q : receipts H D x M u q W A c a Z := fun v =>
    Classical.choice (h v.val v.property a (Z.lab v) (Z.pos v) (Z.cut v) (Z.floor v) (Z.nonneg v))
  refine ⟨Q,?_⟩
  let f (v : FinPlace K) := v.place.weight * M.assessed D W x u q c j A.t v
  change (∑ v ∈ Book.above K H, f v) ≤ _
  rw [← Finset.sum_attach (Book.above K H) f]
  exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (Q v).gain v.val.place.weight_pos.le

/-- The probe chosen at v bounds the signed overlap in GBSelect. The
remaining comparison is a bound for the *actual* cap of this probe. -/
theorem overlap_le (Q : receipts H D x M u q W A c a Z)
    (Y : Trial K) (v : Places K H) :
    Y.overlap (M.assessed D W x u q c j A.t) v.val ≤
      ((Q v).probe.cap - baseCost K H A a) - (Y.warmY v.val - Y.warm v.val - Y.reserve v.val) :=
  sub_le_sub (Q v).gain le_rfl

/-- Keep the real choice of probes when subtracting both terminal offsets. -/
theorem Issued.two (F : FormData K) (p : Nat.Primes) (T n : ℕ)
    (h : Issued (Book.run F.cutoff p.val T) D x M u (Mixer.inflate q n) W A 2)
    (a : ℕ) (Z : Labs K (Book.run F.cutoff p.val T)) :
    ∃ Q : receipts (Book.run F.cutoff p.val T) D x M u (Mixer.inflate q n) W A 2 a Z,
      ∀ b, M.atTwo u q D W F p T x n j b A.U A.t ≤
        netCaps Q - (Book.run F.cutoff p.val T).card * M.rightOff u (Mixer.inflate q n) b A.U A.t -
        M.leftOff u (Mixer.inflate q n) b A.U A.t -
        b * (Mixer.depthSum u (Mixer.inflate q n) / Fintype.card Gal(K/ℚ)) := by
  obtain ⟨Q,hQ⟩ := h.collect a Z
  exact ⟨Q,fun _ => sub_le_sub (sub_le_sub (sub_le_sub hQ le_rfl) le_rfl) le_rfl⟩

end Goldbach.Arithmetic.Schedule
end

noncomputable section
namespace Goldbach.Carry.Cyc.Fiber.Lens

open NumberField Goldbach.Arithmetic Goldbach.Arithmetic.Schedule
open Goldbach.Cubic.Period Goldbach.Cubic.Period.Family
open scoped Classical

variable {B I : Type} [Fintype B] [Fintype I] (M : Mixer B)
variable (F : Type) {K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Algebra F K] [IsGalois ℚ F] [IsGalois ℚ K]
variable (m : ℕ) [Fact m.Prime] [IsCyclotomicExtension {m} F K]
variable (u : I → Band Gal(K/ℚ)) (q : B → I → ℕ)
variable (D : RealBook.Schedule) (x : ℝ) (p : Nat.Primes) (T : ℕ)

local instance bookOrder : LinearOrder Gal(K/ℚ) := galOrder K

/-- Exact fee of the actual book paid by one family of unrotated probes.
The calibration b is free after all probes have been selected. -/
theorem period_charge (hr : M.Scalable) (hs : Arch.DisjointTags u)
    (hD : ∀ l, (D l x).covers u) (ht : capIndex u ≤ T) (hp : 2 < p.val) (n j : ℕ) :
    let H := Book.run (bound K p) p.val T
    let f := Mixer.inflate q n
    ∃ (R : ℝ) (A : Layout M R (rowBound f) j (M.notch u f)), 0 < R ∧
      Issued H D x M u f (family K) A 1 ∧ Issued H D x M u f (family K) A 2 ∧
      ∀ (a : ℕ) (Z : Labs K H), ∃ Q : receipts H D x M u f (family K) A 2 a Z,
        ∀ b, (n:ℝ)^2 * M.netJ u q (account F K m p D) x -
            Mixer.error u f (j * Real.log 2) ≤
          netCaps Q - H.card * M.rightOff u f b A.U A.t - M.leftOff u f b A.U A.t -
            b * (Mixer.depthSum u f / Fintype.card Gal(K/ℚ)) := by
  let H := Book.run (bound K p) p.val T
  let f := Mixer.inflate q n
  let V := RealBook.mainData F K m (Assembly.places K) (bound K p)
  obtain ⟨R,A,hR,h₂,h₁⟩ := Schedule.supply H D x M u f (family K) hs hD j
  refine ⟨R,A,hR,h₁,h₂,fun a Z => ?_⟩
  obtain ⟨Q,hQ⟩ := Issued.two (D := D) (x := x) (M := M) (u := u) (q := q)
    (W := family K) (A := A) V p T n h₂ a Z
  refine ⟨Q,fun b => ?_⟩
  have he := M.exact_two u q D (family K) V p T x hr hs hD ht (unramified_above K p)
    hp (le_max_left ..) n j b A.U A.t
  exact he.symm.trans_le (hQ b)

end Goldbach.Carry.Cyc.Fiber.Lens
end
end FileRieszLensCharge
