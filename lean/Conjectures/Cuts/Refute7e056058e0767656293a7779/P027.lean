import Conjectures.Cuts.Refute7e056058e0767656293a7779.P026

/- The joint experiment of Section 7 of Hexagon 2612.02598v2, using one
local route per block and one common posterior for all the routes. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Transfer.Program

variable {p k : ℕ} {I V J : Type} [DecidableEq I] [Fintype I] [Fintype J]
  [Fintype V] (F : Program p k I V J)

private lemma own_price (b : Option J) (e : Finset I) (he : e ∈ F.D.mixEdges b) :
    F.price (e.image (F.D.σ b)) = (F.A b).L e :=
  F.D.lift_on (.inr rfl) (fun b a _ => (F.A b).L a) b e he (fun _ => F.v₀)

private lemma new_arm (b : Option J) (i : I) (hi : i ∈ (F.A b).old) (j : I)
    (hj : j ∈ (F.A b).future) :
    F.newCap b {i,j} =
      F.price (({i,F.y b} : Finset I).image (F.D.σ b)) + sc p 220 := by
  have hn : ¬ ({i,j} : Finset I) ⊆ (F.A b).old :=
    fun h => Clone.not_old hj (h (mem_insert_of_mem (mem_singleton_self _)))
  have he := (F.pre b).same i hi j hj (F.y b) (F.ynew b)
  cases b with
  | none =>
    have hm : {i,F.y none} ∈ F.D.mixEdges none := mem_image.mpr ⟨i,hi,rfl⟩
    rw [newCap,bump,ite_eq_right hn,he,F.own_price none _ hm]
  | some z =>
    have hy : F.X z ≠ j := fun h => Clone.not_old hj (h ▸ F.Xold z)
    by_cases hx : F.X z = i
    · subst i
      have hm : {F.Y z,F.y none} ∈ F.D.mixEdges none := mem_image.mpr ⟨_,F.Yold z,rfl⟩
      have hi' : F.X z ∈ ({F.X z,j} : Finset I) ∧ ¬ ({F.X z,j} : Finset I) ⊆
          (F.A (some z)).old := ⟨mem_insert_self ..,hn⟩
      have himg : ({F.X z,F.y (some z)} : Finset I).image (F.D.σ (some z)) =
          ({F.Y z,F.y none} : Finset I).image (F.D.σ none) := by
        change ({F.D.X z,F.D.y (some z)} : Finset I).image (F.D.σ (some z)) = _
        rw [image_insert,image_singleton,F.D.σ_X,F.D.σ_y,image_insert,image_singleton]
        exact Finset.pair_comm ..
      rw [newCap,ite_eq_left hi',himg,F.own_price none _ hm]
    · have hm : {i,F.y (some z)} ∈ F.D.mixEdges (some z) :=
        mem_image.mpr ⟨i,mem_erase.mpr ⟨Ne.symm hx,hi⟩,rfl⟩
      have hi' : F.X z ∉ ({i,j} : Finset I) := by simp [hx,hy]
      rw [newCap,ite_eq_right (fun h => hi' h.1),bump,ite_eq_right hn,he,F.own_price _ _ hm]

private lemma new_old (b : Option J) (e : Finset I) (he : e ∈ pairs (F.A b).old) :
    F.newCap b e = Params.oldCap p := by
  have hs := (mem_powersetCard.mp he).1
  have hl := (F.pre b).old e he
  cases b <;> simp only [newCap,bump,hs,not_true_eq_false,and_false,ite_true,ite_false,hl]

private lemma slot_fee (b : Option J) (i : I) :
    F.alloc (F.D.σ b i) = F.α b i / ((F.A b).t : ℝ)^2 := by
  rw [(F.pre b).sz]
  cases b with
  | none => rfl
  | some j =>
    by_cases he : i = F.X j
    · subst i
      change F.alloc (F.D.σ (some j) (F.D.X j)) = _
      rw [F.D.σ_X,F.eqX]
      rfl
    by_cases hy : i = F.y (some j)
    · subst i
      change F.alloc (F.D.σ (some j) (F.D.y (some j))) = _
      rw [F.D.σ_y,F.eqY]
      rfl
    have he' : i ≠ F.D.X j := he
    have hy' : i ≠ F.D.y (some j) := hy
    rw [Wire.σ,ite_eq_right he',ite_eq_right hy']
    rfl

private lemma fixed_slot (R : Wire.Source F.D F.prior F.localP) (b : Option J)
    (i : I) (hi : i ∉ F.D.live b) (x : Wire.Space I J → V) (hx : 0 < R.T.w x) :
    x (F.D.σ b i) = F.v₀ := by
  have ht := hx.trans_le (R.T.map_ge (fun y => y ∘ F.D.σ b) x)
  rw [R.project b] at ht
  exact (padded_pos ht).1 i hi

variable {χ : ℝ} {S : StarInput p χ (Wire.Space I J) V}
  {R : Wire.Source F.D F.prior F.localP}

private def connection (h : F.Matched S R) (hs : Params.alphaPacket p < Params.beta p / 2)
    (b : Option J) : Route S I where
  A := F.target b (F.A b).π
  y := F.y b
  σ := F.D.σ b
  inj := F.D.slot_inj b
  mem := F.ynew b
  size := (F.Z b).good.size
  fut := (F.Z b).good.futures
  t := (F.pre b).sz
  be := (F.pre b).be
  gap := (F.pre b).gap
  eta := (F.pre b).eta
  rates i := by
    have hpos : 0 < Params.alphaTwo p k :=
      one_div_pos.mpr (mul_pos (Params.r_pos _ _) (pow_pos (Params.v_pos _) _))
    refine ⟨hpos.trans_le ((F.rate b).lo i),?_⟩
    change F.α b i < (F.A b).β / 2
    rw [(F.pre b).be]
    exact ((F.rate b).hi i).trans_lt hs
  same j hj := (F.rate b).same j hj _ (F.ynew b)
  Lold := F.new_old b
  Larm := by
    intro i hi j hj
    change 0 ≤ F.newCap b {i,j} ∧ F.newCap b {i,j} = F.newCap b {i,F.y b}
    rw [F.new_arm b i hi j hj,F.new_arm b i hi _ (F.ynew b)]
    have he := F.D.mix_keep b {i,F.y b} (mem_image.mpr ⟨i,hi,rfl⟩)
    rw [← h.mix] at he
    have hl := (S.limits _ he).1
    rw [h.L] at hl
    exact ⟨add_nonneg hl (Params.sc_pos _ _).le,rfl⟩
  swap := F.swap b
  eq_a i _ := by rw [h.alloc]; exact F.slot_fee b i
  old_image e he := by rw [h.old]; exact F.D.old_keep b e he
  mix_image e he := by
    rw [h.mix,h.L]
    refine ⟨F.D.mix_keep b e he,?_⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact (F.new_arm b i hi _ (F.ynew b)).symm.le
  dummy i hi hy x z hx hz := by
    have hn : i ∉ F.D.live b :=
      fun hm => Clone.not_old (show i ∈ (F.A b).future from hi)
        ((mem_insert.mp hm).resolve_left hy)
    exact (F.fixed_slot R b i hn x (h.pos x hx)).trans
      (F.fixed_slot R b i hn z (h.pos z hz)).symm
  support x hx := h.support x hx b


private lemma projected_law (h : F.Matched S R) (hs : Params.alphaPacket p < Params.beta p / 2)
    (b : Option J) : (F.connection h hs b).take S.T = F.localP b := by
  rw [h.law]
  exact R.project b

private lemma outside (h : F.Matched S R) (hs : Params.alphaPacket p < Params.beta p / 2)
    (b : Option J) : (F.connection h hs b).outside := by
  change ∃ (J' : Type) (_ : Fintype J'),
    Nonempty (Outside S.T (S.old ∪ S.mix) (F.D.σ b) (F.D.live b) J')
  rw [h.law,h.old,h.mix]
  apply F.D.outside_family F.prior R.S R.tO R.tdep R.tnn R.T R.source b
  intro i hi x z hx hz
  exact (F.fixed_slot R b i hi x hx).trans (F.fixed_slot R b i hi z hz).symm

private lemma read_cost (h : F.Matched S R) (hs : Params.alphaPacket p < Params.beta p / 2)
    (b : Option J) :
    ((F.connection h hs b).take S.T).avg
      (R3.Transfer.score (F.A b).future.card (Params.gap p) (raw₀ (F.Z b) (F.y b)) (raw₁ (F.Z b) (F.y b))
        (oldLogs (F.Z b))) =
    (F.P b).avg (R3.Transfer.J (F.Z b) (F.y b)) := by
  rw [F.projected_law h hs b, ← (F.pre b).gap]
  exact avg_pad (F.P b) (F.A b).old (F.y b) F.v₀ (J_dep _ _)

private def References : Prop :=
  ∀ b, Ref p (F.localP b) (F.D.live b) ∅ (raw₀ (F.Z b) (F.y b)) ∧
    Ref p (F.localP b) (F.D.live b) (univ.erase (F.y b)) (raw₁ (F.Z b) (F.y b))

private def note (h : F.Matched S R) (hs : Params.alphaPacket p < Params.beta p / 2)
    (hr : F.References) (b : Option J) : Reading (F.connection h hs b) where
  r₀ := raw₀ (F.Z b) (F.y b)
  r₁ := raw₁ (F.Z b) (F.y b)
  hold := oldLogs (F.Z b)
  holds := old_nonnegative _
  ref₀ := by rw [F.projected_law h hs b]; exact (hr b).1
  ref₁ := by rw [F.projected_law h hs b]; exact (hr b).2
  bound := (F.read_cost h hs b).trans_le (F.score b)

private def batch (h : F.Matched S R) (hs : Params.alphaPacket p < Params.beta p / 2)
    (hr : F.References) : Batch S I (Option J) where
  R := F.connection h hs
  read := F.note h hs hr
  seen := F.outside h hs
  size := by
    have hi : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨F.y none⟩
    exact le_trans (Nat.le_mul_of_pos_right _ hi) F.size
  separate := F.D.old_apart
  control := h.reg
  major x _ := by
    rw [h.H,h.old]
    exact F.D.lift_log F.K x

private lemma ref_eq (h : F.Matched S R) (hs : Params.alphaPacket p < Params.beta p / 2)
    (b : Option J) :
    (F.connection h hs b).ref = F.reference b := by
  funext i
  unfold Route.ref
  rw [h.prior]
  rfl

private lemma paid_of_batch (h : F.Matched S R) (hs : Params.alphaPacket p < Params.beta p / 2)
    (hr : F.References) {ε : ℝ} (hp : (F.batch h hs hr).furnished ε) : F.paid ε := by
  obtain ⟨Q,Y,hpr,hm,hcost⟩ := hp
  refine ⟨Q,Y,?_,hm,hcost.trans_eq ?_⟩
  · intro b
    rw [← F.ref_eq h hs b]
    exact hpr b
  · apply congrArg (· + ε)
    exact sum_congr rfl (fun b _ => F.read_cost h hs b)

theorem use_batch :
  ∀ᶠ p : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → k < p →
  ∀ (I V J : Type) [DecidableEq I] [Fintype I] [Fintype J] [Fintype V] [Nonempty V]
    (F : Program p k I V J),
    (∀ i, OptEstimates p k (F.Z i)) → (∀ i, Side p (F.Z i) (F.y i)) →
    ∀ (χ ε : ℝ) (S : StarInput p χ (Wire.Space I J) V)
       (R : Wire.Source F.D F.prior F.localP),
      Affordable p χ ε → F.Matched S R → F.paid ε := by
  filter_upwards [eventually_ge_atTop 1,Params.sc_large (by decide : 1 ≤ 800) 100,
    pay_at,arm_references] with p hp hv hpay href
  intro k hk hk' I V J di fi fj fv nv F he hw χ ε S R ha h
  have hs := (Params.alpha_order hp hv k).2.2.2.2.2
  have hr : F.References := fun b =>
    href k hk hk' I V (F.A b) (F.Z b) (F.pre b) (he b) (F.y b) (F.ynew b) (hw b)
      F.v₀ (F.P b) (F.h b) (F.tilt b)
  exact F.paid_of_batch h hs hr (hpay I _ V _ χ ε S (F.batch h hs hr) ha)

end R3.Transfer.Program

end

/-! Data shared by both applications of the weighted trial. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Promotion
open Site Params Pressure

variable {p k q : ℕ} {V : Type} [Fintype V]
  {A : OptProblem (Idx p k q) V}

structure Step (Z : OptResult A) where
  G : Input V p k q
  L : Finset (Label p q)
  C : Finset (Label p q)
  gate : Gate q (2^p) (2^k) V
  r : Label p q
  rep : Label p q → Fin (2^k)
  ν : Prob V
  σ : Prob V
  S : V → V → Prop
  l : ℝ
  W : V → V → ℝ
  hp : 1000 ≤ p
  space : OptScale.Space p
  post : Post p k Z
  hc : C ⊆ L
  hf : A.future = future (2^k) L
  hard : A.hard = R3.hard G.c G.E L C gate
  rate : ∀ i ∈ A.future, A.α i = alphaOne p k
  hr : r ∉ L
  domν : ν.dom (shiftPost p k) (Z.ν (first p k q))
  domσ : σ.dom (shiftPost p k) (Z.ν (first p k q))
  left : sound Z ν
  right : sound Z σ
  ok : Accepted p ν σ l W

namespace Step
variable {Z : OptResult A} (P : Step Z)

def B := nextBlock P.G Z P.L P.gate P.r P.rep P.ν P.σ P.S P.l
def m := useRep P.L P.rep
def J := born k P.r
def K := later k P.L P.r

theorem old_B : P.B.old = old (2^k) (insert P.r P.L) := old_eq rfl
theorem fresh_B : P.B.future = P.K := rfl
theorem cost_B : P.B.β = beta p := P.post.be
theorem tax_B (i : Idx p k q) : P.B.b i = alphaZero p / (t p:ℝ) := by
  change alphaZero p / (A.t:ℝ) = _
  rw [P.post.sz]

theorem part : Disjoint P.J P.K := born_disjoint _ _ _
include P in
theorem fst_fresh : first p k q ∈ A.future := P.hf.symm ▸ fstY_mem _ _
theorem left_old {i : Idx p k q} (h : i ∈ P.J) : i ∈ P.B.old := by
  rw [P.old_B,new_old]
  exact mem_union_right _ h

theorem old_law {i : Idx p k q} (h : i ∈ old (2^k) P.L) :
    P.B.π i = Z.ν (P.m i) := by
  change nextPrior _ _ _ _ _ _ i = _
  rw [nextPrior,ite_eq_left h]
  rfl

theorem left_law {i : Idx p k q} (h : i ∈ P.J) : P.B.π i = P.ν := by
  have h₁ := (mem_sdiff.mp (born_fresh k P.hr h)).2
  have h₂ : i ∉ future (2^k) (insert P.r P.L) := fun he => disjoint_left.mp P.part h he
  change nextPrior _ _ _ _ _ _ i = _
  rw [nextPrior,ite_eq_right h₁,ite_eq_right h₂]

theorem right_law {i : Idx p k q} (h : i ∈ P.K) : P.B.π i = P.σ := by
  have h₁ := ((later_mem _).mp h).1
  change nextPrior _ _ _ _ _ _ i = _
  rw [nextPrior,ite_eq_right h₁,ite_eq_left (show i ∈ future (2^k) (insert P.r P.L) from h)]

theorem pairs : Copies.retained P.m A.edges ⊆ P.B.edges :=
  retained_target P.hf P.fresh_B P.rep

theorem middle {i j : Idx p k q} (hi : i ∈ P.J) (hj : j ∈ P.K) :
    ({i,j} : Finset _) ∈ uncharged A P.B P.m :=
  cross_extra P.hf P.fresh_B P.rep P.hr hi hj

theorem middle_cap {i j : Idx p k q} (hi : i ∈ P.J) (hj : j ∈ P.K) :
    P.B.L {i,j} = P.l := by
  have h₁ : ¬({i,j} : Finset _) ⊆ old (2^k) (insert P.r P.L) :=
    fun h => (mem_sdiff.mp hj).2 (h (mem_insert_of_mem (mem_singleton_self j)))
  have h₂ : ({i,j} : Finset _) ⊆ future (2^k) P.L := by
    intro x hx
    rw [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact born_fresh _ P.hr hi
    · exact later_fresh _ _ _ hj
  change nextCap _ _ _ _ _ _ = _
  rw [nextCap,ite_eq_right h₁,ite_eq_left h₂]

theorem middle_cost {i j : Idx p k q} (hj : j ∈ P.K) : P.B.c {i,j} = beta p := by
  have h₁ : ¬({i,j} : Finset _) ⊆ P.B.old :=
    fun h => (mem_sdiff.mp (h (mem_insert_of_mem (mem_singleton_self j)))).2 hj
  rw [OptProblem.c,ite_eq_right h₁,P.cost_B]

theorem adjusted {e : Finset (Idx p k q)} (h : e ∈ Copies.retained P.m A.edges) :
    P.B.c e ≤ A.c (e.image P.m) ∧
    (A.c (e.image P.m)-P.B.c e) * (A.L (e.image P.m)+2) ≤ 1 ∧
    A.L (e.image P.m) ≤ P.B.L e := by
  have hm := (Copies.retained_iff.mp h).1
  have hc : P.B.g = A.g := rfl
  have hb : P.B.β = A.β := rfl
  rcases retained_shape P.hf h with ho | ⟨i,hi,j,hj,rfl⟩
  · have he : e.image P.m ⊆ A.old := by
      rw [old_eq P.hf]
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact old_image _ (ho hj)
    have ho' := ho.trans (old_step k P.L P.r)
    have hl := P.post.old _ (mem_powersetCard.mpr ⟨he,(simple A).1 _ hm⟩)
    have hl' : P.B.L e = oldCap p := ite_eq_left ho'
    rw [OptProblem.c,ite_eq_left (P.old_B.symm ▸ ho'),OptProblem.c,ite_eq_left he,hc,hb,hl,hl']
    simp
  · have hne : ¬({i,j} : Finset _) ⊆ future (2^k) P.L :=
      fun he => (mem_sdiff.mp (he (mem_insert_self _ _))).2 hi
    have hY : P.m j ∈ A.future := by rw [P.hf,m,fresh_image _ hj]; exact fstY_mem _ _
    have hX : P.m i ∈ A.old := by rw [old_eq P.hf]; exact old_image _ hi
    have he : ¬ ({P.m i,P.m j} : Finset _) ⊆ A.old :=
      fun he => (mem_sdiff.mp (he (mem_insert_of_mem (mem_singleton_self _)))).2 hY
    have hl := P.post.arm _ hX _ hY
    rw [image_insert,image_singleton,OptProblem.c,OptProblem.c,ite_eq_right he,P.old_B,hc,hb]
    by_cases ho : ({i,j} : Finset _) ⊆ old (2^k) (insert P.r P.L)
    · have hl' : P.B.L {i,j} = oldCap p := ite_eq_left ho
      rw [ite_eq_left ho,hl']
      refine ⟨sub_le_self _ Z.good.gap.1.le,?_,hl.trans (sc_mono P.space.hp (by decide))⟩
      rw [sub_sub_cancel]
      refine le_trans (mul_le_mul_of_nonneg_left (add_le_add_left hl _) Z.good.gap.1.le) ?_
      rw [P.post.gap]
      exact gap_charge P.hp
    · have hl' : P.B.L {i,j} = A.L {P.m i,P.m j} := by
        change nextCap A P.L P.r P.rep P.l {i,j} = _
        rw [nextCap,ite_eq_right ho,ite_eq_right hne,image_insert,image_singleton]
        rfl
      rw [ite_eq_right ho,hl']
      simp

end Step
end R3.Promotion

end

/-! Assembling the graph experiment and the simultaneous trials. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Transfer.Program

variable {I V J : Type} [Fintype I] [DecidableEq I] [Fintype J] [Fintype V]
    {p k : ℕ} (F : Program p k I V J)

lemma source_pos (R : Wire.Source F.D F.prior F.localP) (x : Wire.Space I J → V)
    (hx : 0 < R.T.w x) (b : Option J) : 0 < (F.localP b).w (x ∘ F.D.σ b) := by
  rw [← R.project]
  exact hx.trans_le (R.T.map_ge (fun z => z ∘ F.D.σ b) x)

def Pays (p : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k < p →
  ∀ (I V J : Type) [DecidableEq I] [Fintype I] [Fintype J] [Fintype V] [Nonempty V]
    (F : Program p k I V J) (χ ε : ℝ) (gate : (I → V) → Prop),
    F.Legal χ gate → Affordable p χ ε → F.paid ε

theorem legal_pay : ∀ᶠ p : ℕ in atTop, Pays p := by
  filter_upwards [good_mass,source_bounds,bounds_all,power_all,isolate_all,use_batch]
    with p hmass hden hb hp hiso hpays
  intro k hk hk' I V J di fi fj fv nv F χ ε gate h a
  obtain ⟨R⟩ := Wire.source_exists F.D F.prior F.localP F.v₀ F.inputs
  have hm := hmass k hk hk' I V J F χ gate h.toPrepared R
  have hd := hden k hk hk' I V J F χ gate h.toPrepared R
  have hB := hb k hk hk' I V J F χ gate h.toPrepared R
  have hU := hp k hk hk' I V J F h.est h.shift
  have hi := hiso k hk hk' I V J F χ gate h.toPrepared R hB
  have ht : ∀ x, F.good R gate x →
      R.tO x ≤ Real.exp (sc p 165) * kg F.H (F.D.old none) x := by
    intro x hx
    rw [Program.H, F.D.old_hub]
    exact (hd x hx).1
  have hsize : Fintype.card (Wire.Space I J) ≤ scN p 3 := by
    change Fintype.card (Option J × I) ≤ scN p 3
    rw [Fintype.card_prod]
    exact F.size
  let S : StarInput p χ (Wire.Space I J) V := {
    O := F.D.old none
    old := F.D.oldAll
    mix := F.D.mixAll
    π := F.prior
    T := R.T
    good := F.good R gate
    tO := R.tO
    R := R.S.R
    H := F.H
    U := F.U
    L := F.price
    a := F.alloc
    size := hsize
    edges := F.D.wire_edges
    sep := F.D.dye_disjoint
    base := F.D.root_old
    incident := F.D.wire_incident
    boundedH := hB.boundedH
    boundedU := hB.boundedU
    limits := hB.limits
    coeff := hB.coeff
    small := h.small
    mass := hm
    source := R.source
    tdep := R.tdep
    tnn := R.tnn
    rnn := R.S.rnn
    rnorm := R.S.rnorm
    core := hB.core
    tbound := ht
    rbound := hi.1
    ubound := hB.ubound
    isolate := hi.2
    powers := hU }
  apply hpays k hk hk' I V J F h.est h.side χ ε S R a
  refine ⟨rfl,fun _ hx => hx.1,rfl,rfl,rfl,rfl,rfl,rfl,hB.reg,?_⟩
  intro x hx
  exact h.post x hx.2.1 (F.source_pos R x hx.1)

end R3.Transfer.Program

end

/-! The transferred charges satisfy all monotonicity conditions of
the comparison trial, with no hypothesis of feasibility at the target. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Promotion.Step
open Site Params Pressure

variable {p k q : ℕ} {V : Type} [Fintype V]
  {A : OptProblem (Idx p k q) V} {Z : OptResult A} (P : Step Z)

theorem extra_cases {e : Finset (Idx p k q)} (h : e ∈ uncharged A P.B P.m) :
    e ⊆ P.B.old ∨ ∃ i ∈ P.J, ∃ j ∈ P.K, e = {i,j} := by
  rw [P.old_B]
  exact extra_shape P.hf P.fresh_B h

theorem caps (e : Finset (Idx p k q)) (h : e ∈ P.B.edges) : 0 ≤ P.B.L e := by
  by_cases he : e ∈ Copies.retained P.m A.edges
  · exact (Z.good.caps _ (Copies.retained_iff.mp he).1).trans (P.adjusted he).2.2
  rcases P.extra_cases (mem_sdiff.mpr ⟨h,he⟩) with ho|⟨i,hi,j,hj,rfl⟩
  · rw [P.old_B] at ho
    have hl : P.B.L e = oldCap p := ite_eq_left ho
    rw [hl]
    exact (sc_pos ..).le
  · rw [P.middle_cap hi hj]
    exact P.ok.lo

theorem cost_pos (e : Finset (Idx p k q)) : 0 < P.B.c e := by
  have hb : 0 < P.B.β := Z.good.beta.1
  have hg : P.B.g < P.B.β/2 := Z.good.gap.2
  rw [OptProblem.c]
  split <;> linarith

theorem small (i : Idx p k q) : 0 < P.B.α i ∧ P.B.α i < P.B.β/2 := by
  rw [P.cost_B]
  exact ⟨one_div_pos.mpr (pow_pos (v_pos p) 10),(P.space.alpha k P.G.small.le).zero.2⟩

theorem good (h : ∃ x, 0 < P.B.prior.w x ∧ P.B.hard x) : P.B.Good := by
  refine ⟨Z.good.size,?_,Z.good.beta,Z.good.gap,P.small,Z.good.eta,Z.good.refresh_rate,
    le_rfl,P.caps,empty_subset _,h,?_⟩
  · exact le_trans (by decide : 2 ≤ 4) (four_le_future _ _)
  · intro x hx
    apply hard_splice (empty_subset _)
    intro y hy
    obtain ⟨z,hz,he⟩ := hx y hy
    refine ⟨z,hz,?_⟩
    rw [P.old_B] at he
    exact he

theorem move_dom (i : Idx p k q) :
    ∃ a : ℝ, 0 ≤ a ∧ (P.B.π i).dom a (Z.ν (P.m i)) ∧ A.α (P.m i)*a ≤ 1 := by
  rcases old_or_fresh P.L i with hi|hi
  · refine ⟨0,le_rfl,?_,by simp⟩
    rw [P.old_law hi]
    intro x
    simp
  · have hm : P.m i = first p k q := fresh_image i hi
    rw [hm,P.rate _ P.fst_fresh]
    have hs : 0 ≤ shiftPost p k := mul_nonneg (r_pos ..).le (pow_nonneg (v_pos p).le _)
    refine ⟨shiftPost p k,hs,?_,rate_shift _ _⟩
    rcases born_or_later hi P.r with ha|ha
    · rw [P.left_law ha]
      exact P.domν
    · rw [P.right_law ha]
      exact P.domσ

theorem movement : Move Z P.B P.m := by
  refine ⟨P.good,rfl,P.pairs,fun _ h => (P.adjusted h).1,
    fun _ h => (P.adjusted h).2.1,fun _ h => (P.adjusted h).2.2,?_,P.move_dom,
    ref_charge P.post P.space⟩
  intro i
  exact div_le_div_of_nonneg_right (P.post.rates _).2 (Nat.cast_nonneg A.t)

include P in
theorem size : Fintype.card (Idx p k q) ≤ t p := slot_size Z P.post

theorem edge_card : (P.B.edges.card:ℝ) ≤ (t p:ℝ)^2 := by
  have hsub : P.B.edges ⊆ (univ : Finset (Idx p k q)).powersetCard 2 := filter_subset _ _
  have hn := card_le_card hsub
  rw [card_powersetCard,card_univ] at hn
  exact_mod_cast (hn.trans (Nat.choose_le_pow _ _)).trans (Nat.pow_le_pow_left P.size 2)

theorem uncharged_cost : ∑ _e ∈ uncharged A P.B P.m, (1:ℝ) ≤ (t p:ℝ)^2 := by
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans P.edge_card

end R3.Promotion.Step

end

/-! Both single-block applications of §7 of Hexagon 2612.02598v2
use the same minimizer of the average future score. On a failing
screen the alternative tilt supplies twice the required gain. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Transfer

section
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
  {p k : ℕ} {A : OptProblem I V} {Z : OptResult A}

private lemma best_arm (s : OptScale.Space p) (h : Pre p k Z) (ho : OptEstimates p k Z) :
    ∃ y ∈ A.future, (∀ j ∈ A.future, Z.Q.avg (J Z y) ≤ Z.Q.avg (J Z j)) ∧
      Z.Q.avg (J Z y) ≤ Z.E + (sc p 166)⁻¹ := by
  have hf : A.future.Nonempty := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) Z.good.futures)
  obtain ⟨y,hy,hm⟩ := A.future.exists_min_image (fun j => Z.Q.avg (J Z j)) hf
  have hp : 30 ≤ p := by have := s.big; omega
  exact ⟨y,hy,hm,choice_cost hp Z h ho hy hm⟩

private lemma pay_solo [Nonempty V] (pay : Program.Pays p) (scale : PaymentScale p)
    (s : OptScale.Space p) (hk : 1 ≤ k) (hk' : k < p) (h : Pre p k Z)
    (ho : OptEstimates p k Z) {y : I} (hy : y ∈ A.future) (hs : Side p Z y)
    {α : I → ℝ} (a : Rates p k A.future α)
    {P : Prob (I → V)} {w : (I → V) → ℝ} (ht : Change p Z y P w)
    (hb : ∀ x, w x ≤ sc p 145) (hr : P.avg (J Z y) ≤ Z.E + 1)
    {cost : ℝ} (hc : P.avg (J Z y) + soloError p ≤ cost) :
    Changed p Z y α cost := by
  have hc' := hr.trans (add_le_add (h.cost.trans (s.score k hk'.le).energy_le) le_rfl)
  let u : Solo p k Z := ⟨Classical.arbitrary V,h,y,hy,α,a,P,w,ht,hc'⟩
  obtain ⟨gate,hg⟩ := Meeting.solo_legal u ho hs hb scale.small_chi
  have hpaid := pay k hk hk' I V Empty u.build _ _ gate hg scale.solo
  exact single_success u hpaid hc

end

theorem single_from :
    ∀ᶠ p : ℕ in atTop, Program.Pays p → PaymentScale p → OptAt p → ∀ k : ℕ, 1 ≤ k → k < p →
    ∀ (I V : Type) [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
      (A : OptProblem I V) (Z : OptResult A), Pre p k Z →
    ∀ α : I → ℝ, Rates p k A.future α →
      ∃ y ∈ A.future, Changed p Z y α (Z.E + Params.epsOne p) := by
  filter_upwards [OptScale.space_at,side_estimates] with p s side pay scale opt k hk hk'
    I V _ _ _ _ A Z h α a
  have ho := opt I V k hk hk'.le A Z h.scaled
  obtain ⟨y,hy,_,hc⟩ := best_arm s h ho
  have hs := side k hk hk' I V A Z h ho y hy
  have ht : Change p Z y Z.Q (fun _ => 1) :=
    ⟨fun _ => zero_le_one,fun _ => (one_mul _).symm,Or.inl (fun _ => rfl)⟩
  refine ⟨y,hy,pay_solo pay scale s hk hk' h ho hy hs a ht (fun _ => Params.sc_one p 145)
    (hc.trans (add_le_add le_rfl (inv_le_one_of_one_le₀ (Params.sc_one p 166)))) ?_⟩
  linarith only [hc,scale.small,scale.one]

theorem sender_from :
    ∀ᶠ p : ℕ in atTop, Program.Pays p → PaymentScale p → OptAt p → ∀ k : ℕ, 1 ≤ k → k < p →
    ∀ (I V : Type) [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
      (A : OptProblem I V) (Z : OptResult A), Pre p k Z →
    ∃ S : Sender Z.Q A.future, Valid p Z S ∧
      (Changed p Z S.sel A.α (Z.E - Params.epsDrop p) ∨
        S.acceptable A.old (centreLoss p)) := by
  filter_upwards [OptScale.space_at,side_estimates,screen_or_drop] with p s side gate pay
    scale opt k hk hk' I V _ _ _ _ A Z h
  have ho := opt I V k hk hk'.le A Z h.scaled
  obtain ⟨y,hy,hm,hc⟩ := best_arm s h ho
  have hs := side k hk hk' I V A Z h ho y hy
  refine ⟨send p Z y hy,send_valid p Z y hy hm,?_⟩
  rcases gate k hk hk' I V A Z h ho y hy hs hc with ok|⟨P,w,ht,hb,hd⟩
  · exact Or.inr ok
  have hp : 0 < Params.epsDrop p := inv_pos.mpr (Params.sc_pos _ _)
  exact Or.inl (pay_solo pay scale s hk hk' h ho hy hs h.rates ht hb
    (by linarith only [hd,hp]) (by linarith only [hd,scale.drop]))

end R3.Transfer

end

/-! Joint transfer by reversing each incoming edge once, followed by
independent reoptimization. See Hexagon 2612.02598v2, §7. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Transfer.Meeting

variable {p k : ℕ} {I V J : Type} [Fintype I] [DecidableEq I]
  [Fintype V] [Fintype J] (M : Meeting p k I V J)

lemma all_costs (hp : 30 ≤ p) (he : ∀ b, OptEstimates p k (M.Z b))
    (scales : PaymentScale p) (b : Option J) :
    (M.tilted b).avg (R3.Transfer.J (M.Z b) (M.S b).sel) ≤
      (M.Z b).E + jointError p := by
  cases b with
  | none =>
    exact (choice_cost hp (M.Z none) (M.pre none) (he none) (M.S none).sel_mem
      (M.val none).select).trans (add_le_add_right scales.joint_le _)
  | some j => exact M.tilt_cost j

lemma aggregate (hp : 30 ≤ p) (he : ∀ b, OptEstimates p k (M.Z b))
    (scales : PaymentScale p) :
    (∑ b, (M.tilted b).avg (R3.Transfer.J (M.Z b) (M.S b).sel)) + jointError p ≤
      (∑ b, (M.Z b).E) + Params.decrease p := by
  have hs := sum_le_sum (s := univ) (fun b _ => M.all_costs hp he scales b)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at hs
  have hm : (Fintype.card (Option J):ℝ) * jointError p ≤ (Params.t p:ℝ) * jointError p :=
    mul_le_mul_of_nonneg_right M.card_bound scales.joint.eps.le
  exact (add_le_add_left hs _).trans (by
    rw [add_assoc]
    exact add_le_add_right ((add_le_add_left hm _).trans scales.many) _)

lemma seed_exists [Nonempty V] (hp : 30 ≤ p) (he : ∀ b, OptEstimates p k (M.Z b))
    (scale : PaymentScale p) (hmax : Params.energy p k ≤ sc p 8) :
    ∃ s : M.Seed, s.P = M.tilted ∧ s.h = M.tiltWeight := by
  have hb (b : Option J) := (M.all_costs hp he scale b).trans
    (add_le_add ((M.pre b).cost.trans hmax) scale.joint_unit)
  exact ⟨⟨Classical.arbitrary V, M.tilted, M.tiltWeight, M.tilt_valid (by omega)
    (he none), M.tilt_match, hb⟩,rfl,rfl⟩

lemma dispatch [Nonempty V] (hp : 30 ≤ p) (he : ∀ b, OptEstimates p k (M.Z b))
    (scale : PaymentScale p) (hmax : Params.energy p k ≤ sc p 8) (u : M.Fields)
    (hs : ∀ b, Side p (M.Z b) (M.S b).sel)
    (hpay : ∀ F : Program p k I V J, ∀ gate, F.Legal (centreLoss p) gate →
       F.paid (jointError p)) : M.success := by
  obtain ⟨s,hP,hh⟩ := M.seed_exists hp he scale hmax
  obtain ⟨gate,hg⟩ := M.meet_legal s u he hs (by rw [hh]; intro; rfl)
    (by rw [hh]; exact M.tilt_dep) (by rw [hh]; exact M.tilt_ready) scale.small_chi
  apply joint_success M s u (hpay _ gate hg)
  rw [hP]
  exact M.aggregate hp he scale

end R3.Transfer.Meeting
namespace R3.Transfer

theorem joint_from :
    ∀ᶠ p : ℕ in atTop, Program.Pays p → PaymentScale p → OptAt p →
    ∀ k : ℕ, 1 ≤ k → k < p →
    ∀ (I V J : Type) [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V] [Fintype J]
      (M : Meeting p k I V J), M.success := by
  filter_upwards [eventually_ge_atTop 30, fields_eventually, Params.score_scale,
    side_estimates] with p hp hf hs hside
  intro hpay hscale hopt k hk hk' I V J fi di fv nv fj M
  have he (b : Option J) := hopt I V k hk hk'.le (M.A b) (M.Z b) (M.pre b).scaled
  refine M.dispatch hp he hscale (hs k hk'.le).energy_le (hf k hk hk' I V J M)
    (fun b => hside k hk hk' I V _ _ (M.pre b) (he b) _ (M.S b).sel_mem) ?_
  exact fun F gate hg => hpay k hk hk' I V J F _ _ gate hg hscale.joint

end R3.Transfer

end

/-! Moving the priors, installing persistent pair screens and transferring
across all the incident blocks. See Hexagon 2612.02598v2, §7. -/

noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Transfer

theorem single :
    ∀ᶠ p : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → k < p →
    ∀ (I V : Type) [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
      (A : OptProblem I V) (Z : OptResult A), Pre p k Z →
    ∀ α : I → ℝ, Rates p k A.future α →
      ∃ y ∈ A.future, Changed p Z y α (Z.E + Params.epsOne p) := by
  filter_upwards [single_from, Program.legal_pay, payment_scale, opt_at] with p applyAt pay costs opt
  exact applyAt pay costs opt

theorem sender :
    ∀ᶠ p : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → k < p →
    ∀ (I V : Type) [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
      (A : OptProblem I V) (Z : OptResult A), Pre p k Z →
    ∃ S : Sender Z.Q A.future, Valid p Z S ∧
      (Changed p Z S.sel A.α (Z.E - Params.epsDrop p) ∨
        S.acceptable A.old (centreLoss p)) := by
  filter_upwards [sender_from, Program.legal_pay, payment_scale, opt_at] with p applyAt pay costs opt
  exact applyAt pay costs opt

theorem joint :
    ∀ᶠ p : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → k < p →
    ∀ (I V J : Type) [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V] [Fintype J]
      (M : Meeting p k I V J), M.success := by
  filter_upwards [joint_from, Program.legal_pay, payment_scale, opt_at] with p applyAt pay costs opt
  exact applyAt pay costs opt

end R3.Transfer

end

/-! Uniform splitting at the finitely many stages used by the Ramsey bound. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Site

theorem splitting (ho : ∀ᶠ p : ℕ in atTop, OptAt p)
    (hc : ∀ᶠ p : ℕ in atTop, Pressure.ComparisonAt p)
    (hi : ∀ᶠ p : ℕ in atTop, Pressure.InsertionAt p)
    (hp : ∀ᶠ p : ℕ in atTop, Promotion.PromotionAt p)
    (he : ∀ᶠ p : ℕ in atTop, CertifiedAt p) : Splitting := by
  apply conditional_splitting
  · filter_upwards [Transfer.single,Transfer.sender,Transfer.joint] with p h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  · filter_upwards [ho,hc,hi,hp,he] with p h₁ h₂ h₃ h₄ h₅
    exact ⟨h₁,h₂,h₃,h₄,h₅⟩

end R3.Site

end
