import Conjectures.Erdos.Oai14OrderTriple.GraphTest
import Conjectures.Erdos.Oai14OrderTriple.Invoices
import Conjectures.Erdos.Oai14OrderTriple.Trial

/-
SPDX-License-Identifier: Apache-2.0
A uniform bound on the Mertens mass needed by one book, with no dependence on the clock radius.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Relief Width ProbeCalculus Module Shaping Shaping.Batch
variable {G : Mesh α} {Y : Pattern T K α} {i : T.Loc} {d : ℝ} {M : Book T K}
    {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {q : ℕ} [Finite X] [Nonempty X] {x : X → Fin q → 𝓞 K}
variable {a : ℝ}
omit [LinearOrder α]
lemma within_shelf (m : Multiset Arc) (hm : Average a ε)
    (hd : ∀ E ∈ m, a ≤ E.x-u-G.size) :
    Within a (spanOf m + m.card * (G.size + ε)) (fun p => ∃ E ∈ m, touches G u E p) := by
  have ht := within_multiset (a:=a) m (fun E => (E.w - (-(G.size + ε))) * 1)
    (touches G u) (by
      intro E he
      apply (within_interval hm (E.x-u-G.size) (E.endPt-u) (hd E he) ?_).relax
      · rw [Arc.endPt]
        exact le_of_eq (by ring)
      · exact fun _ h => h
      rw [Arc.endPt]
      linarith only [E.pos,G.size_ge])
  rw [total_fee,mul_one,mul_neg,sub_neg_eq_add] at ht
  exact ht

lemma distant.within (hd : distant G u a M) (hm : Average a ε) :
    Within a (∑ i, (amount M i + pieces M i * (G.size + ε))) (relevant G u M) := by
  have he (i : T.Loc) :
      Within a (amount M i + pieces M i * (G.size+ε))
        (fun p => ∃ σ, ∃ E ∈ M (i,σ), touches G u E p) := by
    rw [amount,pieces,sum_mul,← sum_add_distrib]
    refine (within_sum univ _ _ (fun σ _ => within_shelf _ hm (hd (i,σ)))).relax
      le_rfl ?_
    exact fun _ ⟨σ,h⟩ => ⟨σ,mem_univ _,h⟩
  refine (within_sum univ _ _ (fun i _ => he i)).relax le_rfl ?_
  exact fun _ ⟨⟨i,σ⟩,h⟩ => ⟨i,mem_univ _,σ,h⟩

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Uniform bounds on the old marker lists, and coverage by constant histories.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace Relief
variable [NeZero q] (hp : Placed V) (ha : a < g.n 10000)
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) (j : Fin (g.n 100)) (k : Fin (n+1))
variable {a' : ℕ} {v : FinPlace K} {κ : ℝ} {Q : Finset Nat.Primes}
def anchorAt (V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000))
    (a : ℕ) (j : Fin (g.n 100)) :=
  Z.anchor (blocks T K α n (g.n 100) (V.level a)+j.val)

omit [NeZero q] in
lemma old_mem (V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000))
    (a : ℕ) (k : Key T K) (E : Arc) (h : E ∈ oldBook V x a k) :
    ∃ i : Pick (g.n 100) n, E ∈ oldBook V (fun _ => i) a k := by
  have he (d : ℕ) (hd : E ∈ V.bands x d k) : ∃ i, E ∈ V.bands (fun _ => i) d k := by
    induction d with
    | zero => simp [bands] at hd
    | succ d ih =>
      simp only [bands,Pi.add_apply,Multiset.mem_add] at hd ⊢
      rcases hd with h|h
      · obtain ⟨i,hi⟩ := ih h
        exact ⟨i,.inl hi⟩
      exact ⟨x d,.inr h⟩
  simp only [oldBook,Pi.add_apply,Multiset.mem_add] at h ⊢
  rcases h with h|h
  · obtain ⟨i,hi⟩ := he a h
    exact ⟨i,.inl hi⟩
  exact ⟨x 0,.inr h⟩

include hp ha
lemma old_amount : Limit g 10012 (amount (oldBook V x a) i) := by
  have hc := amount_bound hp (V.max_record x (hp.rich 0).divides ha) i
  rw [bands,slab,add_left_comm,amount_add] at hc
  exact hc.of (amount_pos ..) (le_add_of_nonneg_left (amount_pos ..))

lemma old_pieces : Limit g 20000 (pieces (oldBook V x a) i) := by
  have hc := remote_count V x a i hp ha
  simpa [print_apply,Multiset.card_sum,pieces] using hc

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Enough height for every reciprocal lid, with a total negligible recession fraction.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Relief Width ProbeCalculus Module Shaping Shaping.Batch
variable {G : Mesh α} {Y : Pattern T K α} {i : T.Loc} {d : ℝ} {M : Book T K}
    {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {q : ℕ} [Finite X] [Nonempty X] {x : X → Fin q → 𝓞 K}
open Scale
lemma cell_lower (G : Mesh α) (u z : ℝ) (i : T.Loc) (j : α) (r : ℝ)
    (hr : r ∈ cellBand G u i j) : exp (u-z)/r ≤ exp (-z)/T.share i := by
  have hp := (cellBand G u i j).mem_pos hr
  rw [cell_eq] at hr
  have he : T.share i * exp (u+G.first j) ≤ r := hr.1
  rw [div_le_div_iff₀ hp (T.share_pos i)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (exp_pos _).le)
  rw [mul_left_comm,← exp_add,mul_comm]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [G.first_ge j])) (T.share_pos i).le

lemma enough (G : Mesh α) (u : ℝ) (v : FinPlace K) (hz : Limit g 1 (exp (-z)))
    (hs : ∀ i, MinPow g (-1) (T.share i)) :
    EnoughDepth G T u (fraction g v.resPrime * g.r 3000000) (exp (u-z)) v := by
  intro i j r hr
  have hp := (cell_lower G u z i j r hr).trans ((hz.div (hs i)).to (reach g 4))
  rw [fraction,mul_right_comm,← g.r_add,show (-2999996:ℤ)+3000000=4 by decide]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hp (Relief.weight_pos v.resPrime).le)
  rw [lip,Relief.weight]
  exact le_of_eq (by ring)

lemma fractions (Q : Finset Nat.Primes) (hQ : ∑ p ∈ Q, Relief.weight p ≤ g.r 21000) :
    (∑ p ∈ Q, fraction g p) * g.r 170000 ≤ g.r (-1000000) := by
  rw [show (∑ p ∈ Q, fraction g p) = g.r (-2999996)*∑ p ∈ Q, Relief.weight p by
    simp [fraction,Finset.mul_sum]]
  have h := (Scale.power g 21000).of (sum_nonneg fun p (_ : p ∈ Q) => (Relief.weight_pos p).le) hQ
  exact (((Scale.power g (-2999996)).mul h).mul (Scale.power g 170000)).to (reach g (-1000000))

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Cancellation of the accumulated marker widths in a single leaf invoice.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Relief Width ProbeCalculus Module Shaping Shaping.Batch
variable {G : Mesh α} {Y : Pattern T K α} {i : T.Loc} {d : ℝ} {M : Book T K}
    {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {q : ℕ} [Finite X] [Nonempty X] {x : X → Fin q → 𝓞 K}
variable [IsTotallyComplex K] {J : Type} [Fintype J]
    {Y' : J → Pattern T K α} {Q : Finset Nat.Primes} {a : ℝ}
open Scale
def constantPart (G : Mesh α) (z ε : ℝ) (Y : Row K α) (i : T.Loc) :=
  unitRate G z Y i +
    R G z Y / T.share i * (span G Y / finrank ℚ K + sphereTerm K + 1/2 + 3*ε) + 2*ε

def residual (G : Mesh α) (z ε : ℝ) (Y : Pattern T K α) :=
  ∑ i : T.Loc, constantPart G z ε (row Y i) i

omit [IsTotallyComplex K] in
lemma R_pos (G : Mesh α) (z : ℝ) (Y : Row K α) : 0 ≤ R G z Y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => (Band.width_pos _).le

omit [IsTotallyComplex K] in
lemma net_length (i : T.Loc) (M : Book T K) (δ : ℝ) :
    Relief.length (leaves M i) (leafBand i) δ = amount M i - pieces M i * δ := by
  simp only [Relief.length,total,leaves,leafBand,Arc.band_len,Arc.shift,amount,
    spanOf,pieces,Finset.sum_mul,sum_sub_distrib]
  rfl

lemma leaf_offset (δ W : ℝ) (he : pieces M i * δ / (finrank ℚ K:ℝ) ≤ ε)
    (G : Mesh α) (z : ℝ) (Y : Row K α) :
    due G z Y i W (amount M i + span G Y) ε - (R G z Y*W + constantPart G z ε Y i) ≤
      Relief.length (leaves M i) (leafBand i) δ * (R G z Y / T.share i / finrank ℚ K) := by
  rw [due,targetU,constantPart,net_length]
  have h := mul_le_mul_of_nonneg_left he (div_nonneg (R_pos G z Y) (T.share_pos i).le)
  have hx : R G z Y / T.share i * T.share i = R G z Y := div_mul_cancel₀ _ (T.share_pos i).ne'
  linear_combination h + W * hx

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Canceling the old component of the comparison on a balanced set of packets.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Relief Width ProbeCalculus Module Shaping Shaping.Batch
variable {G : Mesh α} {Y : Pattern T K α} {i : T.Loc} {d : ℝ} {M : Book T K}
    {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {q : ℕ} [Finite X] [Nonempty X] {x : X → Fin q → 𝓞 K}
variable [IsTotallyComplex K] {J : Type} [Fintype J]
    {Y' : J → Pattern T K α} {Q : Finset Nat.Primes} {a : ℝ}
open Scale
def BalancedRows (Y' : J → Pattern T K α) := ∀ i, EvenLabels (fun j => row (Y' j) i)

variable [IsGalois ℚ K] {δ : ℝ}

lemma leaf_balance (hd : distant G u a M) (hs : ∀ p, relevant G u M p → p ∈ Q)
    (hm : Average a δ) (he : pieces M i * δ / (finrank ℚ K:ℝ) ≤ ε)
    (hb : BalancedRows Y') (z W : ℝ) :
    (∑ j, (due G z (row (Y' j) i) i W (amount M i + span G (row (Y' j) i)) ε -
      (R G z (row (Y' j) i)*W + constantPart G z ε (row (Y' j) i) i))) ≤
      ∑ v ∈ places K Q, v.place.weight *
        ∑ j, restored M G (Y' j) u (exp (u-z)) v i := by
  have h := (hd.complete hs i).sum_over hm (exp_pos (u-z)) (hb i) (places K Q) (sum_places K Q)
  refine le_trans ?_ h
  simp only [cell_width G u z,← Finset.sum_div,R]
  rw [Finset.sum_div,Finset.sum_div,Finset.mul_sum]
  exact sum_le_sum fun j _ => leaf_offset δ W he G z _

def volume (G : Mesh α) (z : ℝ) (Y : Pattern T K α) :=
  ∑ i, R G z (row Y i)

def netInvoice (G : Mesh α) (z ε : ℝ) (Y : Pattern T K α) (W : ℝ) :=
  volume G z Y * W + residual G z ε Y

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Quantitative overhead of the auxiliary modulus and the transformed rows.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    {I : Sector} {q m : ℕ} {B H t κ s : ℝ}
    {J R : Type} [Fintype J] [Fintype R] {v : FinPlace K}
open Hall Width ProbeCalculus SectorTap Module
variable {P : J → Panel K q I} {M : Matrix R J (𝓞 K)} {d : R → ℝ}
open Scale
lemma modulus (g : Rate) : ∃ n : ℕ, 0 < n ∧ 2*exp (g.r 100010) < n ∧
    Limit g 100011 (log n) := by
  set x := g.r 100010
  let n := ⌈3*exp x⌉₊
  have hp : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have hu : 0 ≤ x := (g.r_pos _).le
  have he : (n:ℝ) ≤ 4*exp x := by
    have h : (n:ℝ) < 3*exp x + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [h,one_le_exp hu]
  refine ⟨n,hp,(mul_lt_mul_of_pos_right (by norm_num : (2:ℝ) < 3) (exp_pos x)).trans_le
    (Nat.le_ceil _),?_⟩
  have h₁ : 0 ≤ log n := log_nonneg (by exact_mod_cast hp)
  have h₂ := log_le_log (Nat.cast_pos.mpr hp) he
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at h₂
  exact ((large g (x:=4)).add (power g 100010)).of h₁
    (h₂.trans (add_le_add (log_le_self (by norm_num)) le_rfl))

variable {g : Rate} {C : PriceSystem K} {r : J → ℝ}

lemma exponent_saving (h : ∀ i, Allow C v κ s m H (exp (g.r 100010)) (g.r 4) (r i) (P i))
    (pr : Profiles) (hk : 0 < κ) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hd : ∀ i, d i ≤ g.r 60004) (he : Limit g 1 (finrank ℚ K))
    (M : Matrix R J (𝓞 K)) :
    q*I.mass*((∑ i, r i) - Fintype.card J*(s*g.r 170000)) ≤
      C.C.cost (survey P m H M d) - (C.W v κ).cost (survey P m H M d) := by
  obtain ⟨n,hn,hb,hc⟩ := modulus g
  let _ : NeZero n := ⟨hn.ne'⟩
  have ht := rows_bill (fun i => (h i).small) hb (g.r_pos 60004).le hd M C
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((((power g 60004).mul (he.mul hc)).add (power g 4)).to (reach g 170000)) hs.1)
      (Nat.cast_nonneg _)) _) (mul_nonneg (Nat.cast_nonneg _) I.mass_pos.le))
    (survey_saving h pr hk hs ht)

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Individual calibration and the common residue bound for an arbitrary unit.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace Relief
variable [NeZero q] (hp : Placed V) (ha : a < g.n 10000)
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) (j : Fin (g.n 100)) (k : Fin (n+1))
variable {a' : ℕ} {v : FinPlace K} {κ : ℝ} {Q : Finset Nat.Primes}
open Hall Tensor
variable {v₀ : FinPlace K} {L : Ladder V} {m : ℕ} {s r : ℝ}
    (hl : Mounted L v₀)
include hl in
lemma unit_allowance (pr : Profiles) (bo : Bose) (se : Degree.SegreTheory)
    (hm : m ≤ 2*g.n 50000) (ha : a ≤ g.n 10000) (ho : o ≤ g.n 10000)
    (hk : 0 < κ) (hs : 0 ≤ s) (hr : Saves (L.unit a x o) v κ s L.top (D^m) r) :
    Allow L.C v κ s (D^m) L.top (exp (g.r 100010)) (g.r 4) r (L.unit a x o).panel := by
  have hh : 0 ≤ L.office.top := by change 0 ≤ L.top; rw [hl.top]; exact (g.r_pos _).le
  have hc := (L.circulate hl.place pr bo se (hl.ready hm)).price a o x ha ho 0 le_rfl hh
  rw [zero_mul,mul_zero,sub_zero] at hc
  have ht : (L.unit a x o).rent + q*I.mass*(L.top*(finrank ℚ K*log (D^m:ℕ))) -
      L.C.C.cost ((L.unit a x o).panel.inspect (D^m) 0 L.top) ≤
        q*I.mass * V.costError (g.r (-1)) := by
    rw [← neg_sub]
    exact neg_le.mp (abs_le.mp hc).1
  refine ⟨fun y i σ => ?_,(rebate _ pr L.C hk hs hr).trans
    (sub_le_sub (mul_le_mul_of_nonneg_left ?_ hs) le_rfl)⟩
  · have hb := (L.unit a x o).ok.small y i σ
    refine hb.trans (exp_le_exp.mpr ?_)
    rw [← hl.scales.size]
    exact (V.room_for x (L.rich o) (min_le_right a (g.n 10000))).size
  have he : (L.unit a x o).e ≤ q*I.mass*F.t := V.close_spread x (L.rich o) _
  have hb : F.t + V.costError (g.r (-1)) ≤ g.r 4 := by
    rw [hl.scales.loss]
    exact ((Scale.power g _).add hl.cost).to (reach g 4)
  linarith only [ht,he,mul_le_mul_of_nonneg_left hb (mul_nonneg (Nat.cast_nonneg (α:=ℝ) q)
    I.mass_pos.le)]

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
A place-by-place prior rebate for an old unramified prime.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace Relief
variable [NeZero q] (hp : Placed V) (ha : a < g.n 10000)
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) (j : Fin (g.n 100)) (k : Fin (n+1))
variable {a' : ℕ} {v : FinPlace K} {κ : ℝ} {Q : Finset Nat.Primes}
open Hall Tensor
variable {v₀ : FinPlace K} {L : Ladder V} {m : ℕ} {s r : ℝ}
    (hl : Mounted L v₀)
variable [IsGalois ℚ K]

omit [IsGalois ℚ K] in
lemma unit_surface (L : Ladder V) (ha : a < g.n 10000) (o : ℕ) :
    (L.unit (a+1) (post x a (j,k)) o).M = printAt (2*padding g)
      (oldBook V x a + pattern G (Y k.val) (anchorAt V a j)) := by
  rw [L.unit_eq ha,V.packet_marks,bands,slab,oldBook,bands_post x j k V a le_rfl]
  simp only [current,post,Function.update_self]
  rw [add_assoc,add_comm (V.old _)]
  rfl

include hl ha in
lemma previous_price [IsTotallyComplex K] (pr : Profiles) (bo : Bose) (se : Degree.SegreTheory)
    (hm : m ≤ 2*g.n 50000) (ho : o ≤ g.n 10000)
    (hu : v.abv (discr K) = 1) (hs : Fixed K T g F.ε z) (hz : Limit g 1 (exp (-z))) :
    let κ := exp (anchorAt V a j-z)
    Allow L.C v κ (fraction g v.resPrime) (D^m) L.top (exp (g.r 100010)) (g.r 4)
      (∑ i, restored (oldBook V x a) G (Y k.val) (anchorAt V a j) κ v i)
      (L.unit (a+1) (post x a (j,k)) o).panel := by
  have h := (fraction_range g v.resPrime).1.le
  refine unit_allowance (post x a (j,k)) hl pr bo se hm ha ho (exp_pos _) h ?_
  intro L' _
  let _ : NeZero (D^m) := ⟨(hl.ready hm).pos.ne'⟩
  have ht : 0 ≤ L.top := by rw [hl.top]; exact (g.r_pos _).le
  refine ⟨_,0,restore_crate (unit_surface x j k L ha o) pr hl.low (exp_pos _) hu
    (mul_nonneg h F.top) ?_,basic_prefix _ (mul_nonneg h ht),le_add_of_nonneg_right le_rfl⟩
  generalize anchorAt V a j = u
  rw [hl.scales.heat]
  exact enough _ _ _ hz hs.share

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
At primes outside the support the ordinary survey supplies every flag, at no extra cost.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open OrderTriple.Tree OrderTriple.Tensor OrderTriple.Hall OrderTriple.Polar Bridge
open OrderTriple.Press OrderTriple.Scale Matrix
open scoped Kronecker
variable {D : Type} [Fintype D] {q m : ℕ} {I : Sector} [DecidableEq P] [LinearOrder H]
variable (V : D × Channel P rank → Panel K q I) (M : Matrix D D (𝓞 K))
    (L : Forms K P rank) (m : ℕ) (s U : ℝ) (d : D → ℝ) (u : H → ℝ)
    {v : FinPlace K} {κ w₀ t : ℝ} {E : Endowment K} {g : Rate}
    {c : D × Channel P rank → ℝ} {C : PriceSystem K}

local instance : Costs := Cone.costs
local instance : Bose := bose

lemma ordinary_loss (hk : 0 < κ) (hv : E.w v = 0)
    (hs : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i, Allow C v κ t m s (exp (g.r 100010)) (g.r 4) (c i) (V i))
    (hu : Tiers w₀ U u) (hd : ∀ i, d i + U ≤ g.r 60004)
    (he : Limit g 1 (Module.finrank ℚ K)) :
    q*I.mass*((∑ i, c i) - Fintype.card (D × Channel P rank)*(t*g.r 170000)) ≤
      loss V M L m s U d u κ C v (E.flag v) := by
  have hb : ∀ i : D × Channel P rank, paired d (heat (P:=P) U u) i ≤ g.r 60004 := by
    rintro ⟨i,j|j⟩
    · exact hd i
    exact le_trans (add_le_add le_rfl
      ((le_add_of_nonneg_right hu.pos.le).trans (hu.bound j.1))) (hd i)
  rw [loss]
  refine (exponent_saving h profiles hk hs hb he (M ⊗ₖ diff L)).trans
    (sub_le_sub le_rfl ?_)
  change (C.W v κ).cost _ ≤ (C.W v κ).cost (primeTest V M (diff L) m s d (heat U u))
  rw [base_test,flag_test]
  exact (coords V M d u).free (f:=E.flag) (v:=v) hk C _ (by simp [Endowment.flag,Task.setWeights,hv])

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
The short priming depths and the old-prime support conditions used in the calibrated trial.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace Tensor
variable [NeZero q] [IsTotallyComplex K]
    {v₀ : FinPlace K} {L : Ladder V} (hp : Mounted L v₀)
    (hs : Stage G Y n g F.ε z) (ha : a < g.n 10000)
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) (j : Fin (g.n 100)) (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Relief
variable {S₀ : Finset (FinPlace K)} {P' : Finset Nat.Primes} {v : FinPlace K}
structure ShortTrial (L : Ladder V) (X' : History K (Pick (g.n 100) n) A') (a : ℕ)
    (U' : ℝ) : Prop extends Primed L.office X' a (g.n 10000) U' where
  short (i : A') : X'.depth i ≤ g.n 10000 * g.r 1
  top' : U' ≤ g.r 1

omit [IsTotallyComplex K] in
lemma ShortTrial.bound (h : ShortTrial L X' a U') (hp : Mounted L v₀) (i : A') :
    Tensor.raised L.floor X'.depth i + U' ≤ g.r 60004 := by
  have hh := h.short i
  rw [Tensor.raised,hp.floor]
  exact le_trans (add_le_add (add_le_add le_rfl hh) h.top')
    ((((Scale.power g 60000).add ((cast g 10000).mul (Scale.power g 1))).add
      (Scale.power g 1)).to (reach g 60004))

def currentRefund (_L : Ladder V) (X' : History K (Pick (g.n 100) n) A') (a : ℕ)
    (j : Fin (g.n 100)) (sym : J → Fin (n+1)) (z : ℝ) (v : FinPlace K) (y : A' × J) :=
  ∑ i, restored (oldBook V (X'.word y.1) a) G (Y (sym y.2).val) (anchorAt V a j)
    (V.graphDilation a j z) v i

def terminal (L : Ladder V) (X' : History K (Pick (g.n 100) n) A') (_a : ℕ)
    (sym : J → Fin (n+1)) (z : ℝ) :=
  ∑ y : A' × J, q*I.mass * netInvoice G z F.ε (Y (sym y.2).val) (L.office.raw (X'.count y.1))

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Mass of a pattern across all rows and the sum of its small-place contact terms.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Shaping Shaping.Batch Width ProbeCalculus Module
open Atlas Relief Terrace Sweep
variable {D q m l : ℕ} {S : Sites K D} {b : Batch S T q} {η d s : ℝ}
    {G : Mesh α} {Y : Pattern T K α} {U : Fan η T I} {p : Crate b U H}
    {v : FinPlace K} {M : Mosaic v.resPrime (tile G z)} {P : Jets.Prism v.resPrime K}
    {Z : ScaledModel v (exp (u-z))} {i : T.Loc} {N : T.Loc → Multiset (Slot K)}
    {j : α} {σ : Gal(K/ℚ)} {h : ℝ}
def onLeaf (Y : Pattern T K α) (i : T.Loc) := Mosaic.binary (row Y i)
def atOutput (Y : Pattern T K α) : Orders K α := fun j σ => ∑ i, onLeaf Y i j σ

def total_contact (M : Mosaic v.resPrime (tile G z)) (P : Jets.Prism v.resPrime K)
    (Y : Pattern T K α) := ∑ i, M.contact P (onLeaf Y i) / T.share i

lemma mass_leaf (i : T.Loc) : Atlas.mass (tile G z) (onLeaf Y i) = R G z (row Y i) := by
  simp only [Atlas.mass,onLeaf,Mosaic.binary,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    Finset.mul_sum,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,univ_inter]

lemma mass_output : Atlas.mass (tile G z) (atOutput Y) = volume G z Y := by
  simp only [volume,← mass_leaf,Atlas.mass,atOutput,Nat.cast_sum,Finset.mul_sum]
  rw [show (∑ i : T.Loc, ∑ j, ∑ σ, (tile G z j).width * (onLeaf Y i j σ:ℝ)) =
    ∑ j, ∑ i, ∑ σ, (tile G z j).width * (onLeaf Y i j σ:ℝ) from Finset.sum_comm]
  exact sum_congr rfl fun j _ => Finset.sum_comm

omit [Fintype α] [LinearOrder α] in
lemma output_le : atOutput Y j σ ≤ Fintype.card T.Loc := by
  rw [atOutput]
  refine (sum_le_sum (g:=fun _ => (1:ℕ)) fun i _ => ?_).trans (by simp)
  unfold onLeaf Mosaic.binary
  split <;> decide

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Recovery of the contact charge of every active leaf under arbitrary older markers.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Shaping Shaping.Batch Width ProbeCalculus Module
open Atlas Relief Terrace Sweep
variable {D q m l : ℕ} {S : Sites K D} {b : Batch S T q} {η d s : ℝ}
    {G : Mesh α} {Y : Pattern T K α} {U : Fan η T I} {p : Crate b U H}
    {v : FinPlace K} {M : Mosaic v.resPrime (tile G z)} {P : Jets.Prism v.resPrime K}
    {Z : ScaledModel v (exp (u-z))} {i : T.Loc} {N : T.Loc → Multiset (Slot K)}
    {j : α} {σ : Gal(K/ℚ)} {h : ℝ}
lemma current_marked [Z.WindowLaws] [NeZero q]
    (pr : Profiles) (hp : Jets.Available v P)
    (hm : p.M = N + printAt d (pattern G Y u)) (hh : 0 ≤ s*H)
    (hf : ∀ i, M.Fits P (onLeaf Y i) (T.share i) (s*H) 0) :
    MarkSave p Z s (total_contact M P Y) := by
  apply pigment_discount
  intro i
  have hx := typed_leaf U p.X i (p.X i).sig
  obtain ⟨_,F,hF,hr,_⟩ := M.choose_room (onLeaf Y i) (T.share_pos i) hh hp Z (exp_pos _) 0
  let w : Gal(K/ℚ) → α → Slot K := fun σ j => Placement.stamp i σ d (G.part (u+G.first j) j)
  have hw : ∀ τ j, (tile G z j).scale (exp (u-z)*T.share i)
      (mul_pos hF.pos hr.scale) ≤ (w τ j).band := by
    intro τ j
    rw [← cell_scale G u z]
    exact leaf_pad ..
  have hc := hr.markers pr hF hx w (fun _ _ => rfl) hw (hf i)
  have he : printAt d (pattern G Y u) i = ∑ τ, (row Y i τ).val.map (w τ) := by
    unfold printAt
    simp only [AddMonoidHom.coe_mk,ZeroHom.coe_mk,pattern,Mesh.row,Multiset.map_map]
    rfl
  rw [hm,Pi.add_apply,he]
  simpa only [zero_add] using! (no_deduction (M:=N i) hx hh).add hc

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
The output sees the full folded jet of order equal to the count of contributing leaves.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Shaping Shaping.Batch Width ProbeCalculus Module
open Atlas Relief Terrace Sweep
variable {D q m l : ℕ} {S : Sites K D} {b : Batch S T q} {η d s : ℝ}
    {G : Mesh α} {Y : Pattern T K α} {U : Fan η T I} {p : Crate b U H}
    {v : FinPlace K} {M : Mosaic v.resPrime (tile G z)} {P : Jets.Prism v.resPrime K}
    {Z : ScaledModel v (exp (u-z))} {i : T.Loc} {N : T.Loc → Multiset (Slot K)}
    {j : α} {σ : Gal(K/ℚ)} {h : ℝ}
lemma output_tiles (G : Mesh α) (u z : ℝ) (j : α) :
    (tile G z j).scale (exp (u-z)) (exp_pos _) = (G.part (u+G.first j) j).band := by
  apply Band.ext
  · simp only [tile,Mesh.part,Arc.band,Band.lo_scale]
    rw [← exp_add,show u-z+(z+G.first j)=u+G.first j by ring]
  simp only [tile,Mesh.part,Arc.band,Arc.endPt,Band.hi_scale]
  rw [← exp_add,show u-z+(z+G.first j+G.step j)=u+G.first j+G.step j by ring]

lemma check_output (hη : 0 ≤ η) (hd : 3*T.height*η ≤ d)
    (hm : p.M = N + printAt d (pattern G Y u)) (j : α) (σ : Gal(K/ℚ)) (i : T.Loc) :
    CheckMark (p.M i) σ (U.needs (G.part (u+G.first j) j).band i) (onLeaf Y i j σ) := by
  unfold onLeaf Mosaic.binary
  split
  next hj =>
    rw [hm,Pi.add_apply]
    exact jet_pad U _ i hη hd (Multiset.mem_add.mpr <| Or.inr
      (include_print (Multiset.mem_map.mpr ⟨j,hj,rfl⟩)))
  exact .inl rfl

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Output discount for an arbitrary prime power dividing the initial segment modulus.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Shaping Shaping.Batch Width ProbeCalculus Module
open Atlas Relief Terrace Sweep
variable {D q m l : ℕ} {S : Sites K D} {b : Batch S T q} {η d s : ℝ}
    {G : Mesh α} {Y : Pattern T K α} {U : Fan η T I} {p : Crate b U H}
    {v : FinPlace K} {M : Mosaic v.resPrime (tile G z)} {P : Jets.Prism v.resPrime K}
    {Z : ScaledModel v (exp (u-z))} {i : T.Loc} {N : T.Loc → Multiset (Slot K)}
    {j : α} {σ : Gal(K/ℚ)} {h : ℝ}
lemma current_prefix [NeZero q] [NeZero m] (pr : Profiles)
    (hp : Jets.Available v P) (hm : p.M = N + printAt d (pattern G Y u))
    (hη : 0 ≤ η) (hd : 3*T.height*η ≤ d)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (he : 3^T.height*t ≤ H) (hl : v.resPrime.val ^ l ∣ m)
    (hf : M.Fits P (atOutput Y) 1 (s*t) (l * log v.resPrime.val))
    (h0 : M.Fits P (atOutput Y) 1 (s*t) 0) :
    PrefixSave p.panel Z m s t ((l * log v.resPrime.val) * volume G z Y) := by
  let R := (p.panel.watch.scale s).read Z
  have h := Mosaic.prefix_gain (R:=R) (n:=Fintype.card T.Loc) hp (exp_pos _) p.panel.typed
    (mul_nonneg hs ht) hl hf h0 (F:=fun j => G.part (u+G.first j) j)
    (fun j => (output_tiles G u z j).le)
    (fun _ _ hz k j σ _ => provides_scaled (exp_pos _) pr p hz hs ht he output_le
      (fun i => onLeaf Y i j σ) rfl (check_output hη hd hm j σ) k)
  rw [mass_output] at h
  simpa only [sup_idem] using! (h.sup_left R).cost

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Combined contact and initial segment saving at a fixed finite place.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Shaping Shaping.Batch Width ProbeCalculus Module
open Atlas Relief Terrace Sweep
variable {D q m l : ℕ} {S : Sites K D} {b : Batch S T q} {η d s : ℝ}
    {G : Mesh α} {Y : Pattern T K α} {U : Fan η T I} {p : Crate b U H}
    {v : FinPlace K} {M : Mosaic v.resPrime (tile G z)} {P : Jets.Prism v.resPrime K}
    {Z : ScaledModel v (exp (u-z))} {i : T.Loc} {N : T.Loc → Multiset (Slot K)}
    {j : α} {σ : Gal(K/ℚ)} {h : ℝ}
structure Clear (M : Mosaic v.resPrime (tile G z)) (P : Jets.Prism v.resPrime K)
    (Y : Pattern T K α) (l : ℕ) (h t : ℝ) : Prop where
  leaf (i : T.Loc) : M.Fits P (onLeaf Y i) (T.share i) h 0
  cheap : M.Fits P (atOutput Y) 1 t 0
  full : M.Fits P (atOutput Y) 1 t (l * log v.resPrime.val)

def payout (M : Mosaic v.resPrime (tile G z)) (P : Jets.Prism v.resPrime K)
    (Y : Pattern T K α) (l : ℕ) :=
  total_contact M P Y + (l * log v.resPrime.val) * volume G z Y

lemma pattern_saving [NeZero q] [NeZero m] (pr : Profiles)
    (hp : Jets.Available v P) (hm : p.M = N + printAt d (pattern G Y u))
    (hη : 0 ≤ η) (hd : 3*T.height*η ≤ d)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (he : 3^T.height*t ≤ H) (hl : v.resPrime.val ^ l ∣ m)
    (hf : Clear M P Y l (s*H) (s*t)) :
    Saves p v (exp (u-z)) s t m (payout M P Y l) := by
  intro Z hZ
  exact ⟨_,_,current_marked pr hp hm (mul_nonneg hs ((mul_nonneg (by positivity) ht).trans he))
    hf.leaf,current_prefix pr hp hm hη hd hs ht he hl hf.full hf.cheap,le_rfl⟩

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Uniform contact thresholds for fixed local arrays, including every calibration initial segment.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Shaping Shaping.Batch Width ProbeCalculus Module
open Atlas Relief Terrace Sweep
variable {D q m l : ℕ} {S : Sites K D} {b : Batch S T q} {η d s : ℝ}
    {G : Mesh α} {Y : Pattern T K α} {U : Fan η T I} {p : Crate b U H}
    {v : FinPlace K} {M : Mosaic v.resPrime (tile G z)} {P : Jets.Prism v.resPrime K}
    {Z : ScaledModel v (exp (u-z))} {i : T.Loc} {N : T.Loc → Multiset (Slot K)}
    {j : α} {σ : Gal(K/ℚ)} {h : ℝ}
open Scale

lemma fit_soon (M : Mosaic v.resPrime (tile G z)) (P : Jets.Prism v.resPrime K)
    (a : Orders K α) (hc : 0 < c) :
    ∀ᶠ g : Rate in atTop, ∀ d h, Limit g 51000 d → MinPow g 60000 h →
      M.Fits P a c h d := by
  have he : ∀ᶠ g : Rate in atTop, ∀ E : ↥M.pieces,
      Limit g 1 (M.fee P a E) ∧ Limit g 1 (M.weighted a E) ∧ MinPow g (-1) (c*E.val.lo) :=
    eventually_all.mpr fun E => (eventual _).and
      ((eventual _).and (eventual_low (mul_pos hc E.val.pos)))
  filter_upwards [he] with g hg d h hd hh E
  exact ((hg E).1.add (hd.mul (hg E).2.1)).to ((hg E).2.2.mul hh)

def early (g : Rate) := g.r (-190000)

lemma clear_soon (M : Mosaic v.resPrime (tile G z)) (P : Jets.Prism v.resPrime K)
    (Y : Pattern T K α) :
    ∀ᶠ g : Rate in atTop, ∀ m ≤ 2*g.n 50000,
      Clear M P Y m (early g*g.r 3000000) (early g*g.r 250000) := by
  have he := eventually_all.mpr (fun i => fit_soon M P (onLeaf Y i) (T.share_pos i))
  filter_upwards [he,fit_soon M P (atOutput Y) zero_lt_one,eventual (log v.resPrime.val)]
    with g h hh hv m hm
  have h0 : Limit g 51000 0 := (large g).widen
  have hd := ((large g (x:=2)).mul (Scale.cast g 50000)).of (Nat.cast_nonneg (α:=ℝ) m)
    (by exact_mod_cast hm)
  have ht := (reach g (-190000)).mul (reach g 250000)
  exact ⟨fun i => h i _ _ h0 ((reach g (-190000)).mul (reach g 3000000)).lower,
    hh _ _ h0 ht,hh _ _ (hd.mul hv).widen ht⟩

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Fixed-place tariff for a primed current and its blank companion.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace Tensor
variable [NeZero q] [IsTotallyComplex K]
    {v₀ : FinPlace K} {L : Ladder V} (hp : Mounted L v₀)
    (hs : Stage G Y n g F.ε z) (ha : a < g.n 10000)
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) (j : Fin (g.n 100)) (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Relief
variable {S₀ : Finset (FinPlace K)} {P' : Finset Nat.Primes} {v : FinPlace K}
open Atlas
variable [IsGalois ℚ K] (h : ShortTrial L X' a U') (se : Degree.SegreTheory)
structure Bank (G : Mesh α) (z : ℝ) (v : FinPlace K) where
  M : Mosaic v.resPrime (tile G z)
  P : Jets.Prism v.resPrime K
  ready : Jets.Available v P

def Bank.cash (B : Bank G z v) (Y : Pattern T K α) (m : ℕ) := payout B.M B.P Y m
def Bank.valid (B : Bank G z v) (Y : ℕ → Pattern T K α) (n : ℕ) (g : Rate) :=
  ∀ i : Fin (n+1), ∀ m ≤ 2*g.n 50000,
    Clear B.M B.P (Y i.val) m (early g*g.r 3000000) (early g*g.r 250000)

omit [IsGalois ℚ K] [IsTotallyComplex K] in
lemma Bank.soon (B : Bank G z v) (Y : ℕ → Pattern T K α) (n : ℕ) :
    ∀ᶠ g : Rate in atTop, B.valid Y n g :=
  eventually_all.mpr fun i => clear_soon B.M B.P (Y i.val)

variable (B : Bank G z v) (hb : B.valid Y n g)
    (sym : J → Fin (n+1)) (hm : m ≤ 2*g.n 50000) (hv : v.resPrime.val ∣ D)

omit [IsTotallyComplex K] [IsGalois ℚ K] [Fintype J] in
include hp h se hb hm hv in
lemma active_small (y : A' × J) :
    Allow L.C v (V.graphDilation a j z) (early g)
      (D^m) L.top (exp (g.r 100010)) (g.r 4) (B.cash (Y (sym y.2).val) m)
      (Reduction.current L.office X' a j sym y) := by
  let _ : NeZero (D^m) := ⟨(hp.ready hm).pos.ne'⟩
  change Allow _ _ _ _ _ _ _ _ _
    (L.unit (a+1) (post (X'.word y.1) a (j,sym y.2)) (0+(X'.count y.1+0))).panel
  rw [zero_add,add_zero]
  have hr := hp.ready hm
  have he := hr.range _ (h.counts y.1).le
  refine unit_allowance _ hp profiles bose se hm h.level (h.counts _).le
    (exp_pos _) (g.r_pos _).le ?_
  have ha := unit_surface (X'.word y.1) j (sym y.2) L h.level (X'.count y.1)
  rw [map_add] at ha
  refine pattern_saving profiles B.ready ha hr.sign hr.pad
    (g.r_pos _).le he.pos he.height (pow_dvd_pow_of_dvd hv m) ?_
  rw [hp.top,hp.scales.heat]
  exact hb _ _ hm

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
The spare panel and the current panel have compatible rates at every fixed place.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace Tensor
variable [NeZero q]
    {v₀ : FinPlace K} {L : Ladder V} (hp : Mounted L v₀)
    (ha : a < g.n 10000)
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) (j : Fin (g.n 100)) (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Relief
variable {S₀ : Finset (FinPlace K)} {P' : Finset Nat.Primes} {v : FinPlace K}
open Atlas
variable (h : ShortTrial L X' a U') (se : Degree.SegreTheory)
open Polar Polar.Bridge
variable (B : Bank G z v) (hb : B.valid Y n g)
    (sym : J → Fin (n+1)) (hm : m ≤ 2*g.n 50000) (hv : v.resPrime.val ∣ D)
include hp h se hm in
lemma spare_small (y : A' × J) :
    Allow L.C v (V.graphDilation a j z) (early g)
      (D^m) L.top (exp (g.r 100010)) (g.r 4) 0
      (Reduction.spare L.office X' a j J y) := by
  let _ : NeZero (D^m) := ⟨(hp.ready hm).pos.ne'⟩
  change Allow _ _ _ _ _ _ _ _ _
    (L.unit (a+1) (post (X'.word y.1) a (j,0)) (0+(X'.count y.1+1))).panel
  rw [zero_add]
  have hr := hp.ready hm
  have he := hr.range _ (h.counts y.1).le
  exact unit_allowance _ hp profiles bose se hm h.level (h.counts _)
    (exp_pos _) (g.r_pos _).le (saves_nil _ (mul_nonneg (g.r_pos _).le F.top)
      (mul_nonneg (g.r_pos _).le he.pos))

def Bank.onPair (B : Bank G z v) (Y : ℕ → Pattern T K α) (m : ℕ) (sym : J → Fin (n+1)) :
    J ⊕ J → ℝ := Sum.elim (fun j => B.cash (Y (sym j).val) m) 0

include hp h se hb hm hv in
lemma fixed_allowance (y : A' × (J ⊕ J)) :
    Allow L.C v (V.graphDilation a j z) (early g)
      (D^m) L.top (exp (g.r 100010)) (g.r 4) (B.onPair Y m sym y.2)
      (Bridge.join (Reduction.current L.office X' a j sym) (Reduction.spare L.office X' a j J) y) := by
  rcases y with ⟨y,i|i⟩
  · exact active_small hp j h se B hb sym hm hv (y,i)
  exact spare_small hp j h se hm (y,i)

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Savings on the mixed test before the exchange of common observations.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace Tensor
variable [NeZero q]
    {v₀ : FinPlace K} {L : Ladder V} (hp : Mounted L v₀)
    (ha : a < g.n 10000)
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) (j : Fin (g.n 100)) (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Relief
variable {S₀ : Finset (FinPlace K)} {P' : Finset Nat.Primes} {v : FinPlace K}
open Atlas
variable (h : ShortTrial L X' a U') (se : Degree.SegreTheory)
open Polar Polar.Bridge
variable (B : Bank G z v) (hb : B.valid Y n g)
    (sym : J → Fin (n+1)) (hm : m ≤ 2*g.n 50000) (hv : v.resPrime.val ∣ D)
def mixedTest (V W : A' × J → Panel K q I) (M : Matrix A' A' (𝓞 K))
    (R : Matrix J J (𝓞 K)) (m : ℕ) (t : ℝ) (d : A' → ℝ) (e : J → ℝ) :=
  primeTest (Bridge.join V W) M (Reduction.echo R) m t d (Sum.elim e 0)

def Bank.total (B : Bank G z v) (Y : ℕ → Pattern T K α) (m : ℕ) (sym : J → Fin (n+1)) :=
  ∑ j, B.cash (Y (sym j).val) m

include hp h se hb hm hv in
lemma mixed_saving (R : Matrix J J (𝓞 K)) {e : J → ℝ} (he : ∀ i, e i ≤ U') (hu : 0 ≤ U') :
    let Q := mixedTest (Reduction.current L.office X' a j sym)
      (Reduction.spare L.office X' a j J) X'.mat R (D^m) L.top
      (Tensor.raised L.floor X'.depth) e
    q*I.mass*Fintype.card A'*(B.total Y m sym - 2*Fintype.card J*g.r (-20000)) ≤
      L.C.C.cost Q - (L.C.W v (V.graphDilation a j z)).cost Q := by
  have hd : ∀ i : A' × (J ⊕ J), paired (Tensor.raised L.floor X'.depth)
      (Sum.elim e 0) i ≤ g.r 60004 := by
    rintro ⟨i,j|j⟩
    · exact (add_le_add le_rfl (he j)).trans (h.bound hp i)
    exact (add_le_add le_rfl hu).trans (h.bound hp i)
  have hs : early g ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(g.r_pos _).le,(power g _).to (one_hi g)⟩
  refine le_trans ?_ (exponent_saving (fixed_allowance hp j h se B hb sym hm hv)
    profiles (exp_pos _) hs hd hp.coeff.degree _)
  simp only [Bank.total,Bank.onPair,Fintype.sum_prod_type,Fintype.sum_sum_type,Sum.elim_inl,
    Sum.elim_inr,Pi.zero_apply,sum_const_zero,add_zero,sum_const,card_univ,nsmul_eq_mul,
    Fintype.card_prod,Fintype.card_sum,Nat.cast_mul,Nat.cast_add,early,← g.r_add, show (-190000:ℤ)+170000 = -20000 by decide]
  exact le_of_eq (by ring_nf)

end OrderTriple.Press
end
