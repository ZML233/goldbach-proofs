import Conjectures.Erdos.Oai14OrderTriple.Construction
import Conjectures.Erdos.Oai14OrderTriple.JetTile
import Conjectures.Erdos.Oai14OrderTriple.Transport

/-
SPDX-License-Identifier: Apache-2.0
Joint reconstruction of old markers, all new digit taps, and the literal difference of output vectors.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open ProbeCalculus Cone WindowPrice
variable {η h H t z r r' s δ e e' : ℝ} {I : Sector} {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {W : World Z.series} {a : T.Loc → ℕ}
variable {U : Fan η T I} {X Y : T.Loc → Leaf K q} {M N : T.Loc → Multiset (Slot K)}
namespace Batch
variable {S : Sites K D} {b : Batch S T q}
variable {F : Figure K (Labels X) q} {G : Figure K (Labels (grow a X Y)) q}
variable (hF : F.Realizes S.union U (paper U X) (b.source X) H r e)
variable (hG : G.Realizes S.union U (paper U (grow a X Y)) (b.source (grow a X Y)) H r' e')
variable {x : W.Val (fun _ => F.Y)} {y : W.Val (fun _ => G.Y)}

lemma unscaled {L : ScaledModel v κ} {W : World L.series} {x : W.Val (fun _ => F.Y)} :
    W.Sees ((b.exhibit U X hF M t).read L) x ↔
    W.Sees (F.background.read L) x ∧
      ∀ i, Painted L W (U.tag i) (M i) t (fun u w => (X i).sig (F.p (x u w) i)) := by
  simpa only [Test.scale_one,one_mul] using
    (b.sees_exhibit U X hF (L:=L) (W:=W) (x:=x) (M:=M) (s:=1) (t:=t))

include hF in
lemma output_base (hx : W.Sees (F.background.read Z) x) :
    Actual S.union W H U (fun i j w => b.source X i (F.p (x j w))) (fun j w => F.out (x j w)) := by
  simpa only [one_mul] using b.get_actual U X hF (L:=Z) (W:=W) (x:=x) zero_le_one
    (by rwa [Test.scale_one])

lemma one_undo [Z.WindowLaws] (hd : Readable Z U a X Y M N H δ)
    (hh : 0 ≤ h) (he : 3^T.height*h ≤ H)
    (hxy : ∀ j w, F.p (x j w) = (unpair a X Y (G.p (y j w))).1)
    (hx : W.Sees (F.background.read Z) x)
    (hy : W.Sees ((b.exhibit U (grow a X Y) hG (M+N) H).read Z) y) :
    W.Sees ((b.exhibit U X hF M (H-δ)).read Z) x ∧
    W.Sees (heat Z.series (paper U Y) H) (fun i w => (unpair a X Y (G.p (y i w))).2) ∧
    W.At (up h) (gapVal (multiplier K a) (fun i w => G.out (y i w)) (fun i w => F.out (x i w))) := by
  rw [unscaled] at hy ⊢
  have hu := hy.1.assigns.map (.of_forall fun _ => hG.attach.loc)
  have res (i : T.Loc) := (hd.digit i).undo (M:=M i) (hd.nz i) (hd.gap i)
    (x:=fun j w => F.p (x j w) i) (y:=fun j w => G.p (y j w) i)
    (hu.typed (.of_forall fun _ => typed_leaf U (grow a X Y) i id))
    (hu.zero.map fun _ g => g i) (fun j w => congrFun (hxy j w) i) (hy.2 i)
  refine ⟨⟨hx,fun i => (res i).2.1⟩,World.sees_tap.mpr ⟨?_,World.at_pi.mpr fun i => (res i).1⟩,?_⟩
  · exact hu.map (.of_forall fun _ => Env.local_snd.comp (unpair_iso a X Y U).local)
  · exact diff_tree hh he (output_base hG hy.1) (output_base hF hx) (fun i => (a i:𝓞 K))
      fun i => move_matrix (res i).2.2 (b.code i).M

end Batch

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
The array interface for a shaped packet, its marker recovery bill and constant-scale background.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open ProbeCalculus Cone WindowPrice
variable {η h H t z r r' s δ e e' : ℝ} {I : Sector} {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {W : World Z.series} {a : T.Loc → ℕ}
variable {U : Fan η T I} {X Y : T.Loc → Leaf K q} {M N : T.Loc → Multiset (Slot K)}
namespace Batch
variable {S : Sites K D} {b : Batch S T q}
variable {F : Figure K (Labels X) q} {G : Figure K (Labels (grow a X Y)) q}
variable (hF : F.Realizes S.union U (paper U X) (b.source X) H r e)
variable (hG : G.Realizes S.union U (paper U (grow a X Y)) (b.source (grow a X Y)) H r' e')
variable {x : W.Val (fun _ => F.Y)} {y : W.Val (fun _ => G.Y)}

open OrderTriple.Hall

def display (M : T.Loc → Multiset (Slot K)) (t : ℝ) : Panel K q I where
  X := F.Y
  env := F.env
  out := F.out
  typed := hF.typed
  watch := b.exhibit U X hF M t

variable {m : ℕ}

lemma seen_prior :
    W.Sees (((display hF M t).prior m h).read Z) x ↔
      W.Sees ((b.exhibit U X hF M t).read Z) x ∧
      W.At (up h) (fun i w j => modO m (F.out (x i w) j)) :=
  prior_iff (P:=display hF M t)

lemma panel_read : ((display hF M t).prior m h).read Z =
    (b.exhibit U X hF M t + literal (hF.typed.post (reduce m)) h).read Z := rfl

lemma slide [Z.WindowLaws] (hd : 0 ≤ δ) :
    (((display hF M H).prior m h).read Z).UB (((display hF M (H-δ)).prior m h).read Z)
      (Asymptotic.const Z.U (q*I.mass*runLength M*δ)) := by
  rw [panel_read,panel_read,Test.read_add,Test.read_add,exhibit,exhibit,Test.read_add,
    Test.read_add,Test.read_pull,Test.read_pull]
  have ht := (pigment_ub U X M (L:=Z) (sub_le_self H hd)).comap
    (.of_forall fun _ => hF.attach.loc)
  rw [sub_sub_cancel] at ht
  exact (ht.sup_left _).sup_right _

include hF in
lemma ground (Z : ScaledModel v κ) :
    Steady (paper U X) F.p (F.background.read Z) (Asymptotic.const Z.U F.lo)
      (Asymptotic.const Z.U F.hi) := by
  simpa only [Test.scale_one,one_mul] using hF.attach.steady Z zero_le_one

lemma keep_prior : F.background.read Z ≤ ((display hF M t).prior m h).read Z := by
  rw [panel_read,Test.read_add,exhibit,Test.read_add]
  exact le_sup_of_le_left le_sup_left

end Batch

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
Connecting the physical digit extension to the array comparison.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open ProbeCalculus Cone WindowPrice
variable {η h H t z r r' s δ e e' : ℝ} {I : Sector} {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {W : World Z.series} {a : T.Loc → ℕ}
variable {U : Fan η T I} {X Y : T.Loc → Leaf K q} {M N : T.Loc → Multiset (Slot K)}
namespace Batch
variable {S : Sites K D} {b : Batch S T q}
variable {F : Figure K (Labels X) q} {G : Figure K (Labels (grow a X Y)) q}
variable (hF : F.Realizes S.union U (paper U X) (b.source X) H r e)
variable (hG : G.Realizes S.union U (paper U (grow a X Y)) (b.source (grow a X Y)) H r' e')
variable {x : W.Val (fun _ => F.Y)} {y : W.Val (fun _ => G.Y)}

open OrderTriple.Hall
variable {m : ℕ}

def motion [NeZero q] [Z.WindowLaws] (hd : Readable Z U a X Y M N H δ)
    (hd' : 0 ≤ δ) (hh : 0 ≤ h) (he : 3^T.height*h ≤ H)
    (hm : IsUnit (modO m (multiplier K a))) :
    Motion Z (display hF M H) (display hG (M+N) H) m h (multiplier K a) where
  X := Labels X
  V := Labels (grow a X Y)
  D := Labels Y
  base := paper U X
  larger := paper U (grow a X Y)
  digit := paper U Y
  old := F.p
  next := G.p
  pair := unpair a X Y
  iso := unpair_iso a X Y U
  left := hF.separate
  right := hG.separate
  former := F.background.read Z
  latter := G.background.read Z
  restored := ((display hF M (H-δ)).prior m h).read Z
  fresh := heat Z.series (paper U Y) H
  low := F.lo
  high := F.hi
  low' := G.lo
  high' := G.hi
  loss := q*I.mass*runLength M*δ
  gain := H*I.mass*(q*finrank ℚ K*∑ i, (Y i).width)
  first := ground hF Z
  last := ground hG Z
  pay := slide hF hd'
  value := paper_heat U Y ((by positivity : 0 ≤ 3^T.height*h).trans he)
  holds := keep_prior hG
  restore x y hxy hx hy := by
    obtain ⟨hw,hp⟩ := (seen_prior hG).mp hy
    obtain ⟨hw',ht,hg⟩ := one_undo hF hG hd hh he hxy hx hw
    exact ⟨(seen_prior hF).mpr ⟨hw',prefix_undo hm hg hp⟩,ht,hg⟩

end Batch

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
Separating the independent shadow leaves exactly the fees of the integral marker list.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open ProbeCalculus Cone WindowPrice
variable {η h H t z r r' s δ e e' : ℝ} {I : Sector} {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {W : World Z.series} {a : T.Loc → ℕ}
variable {U : Fan η T I} {X Y : T.Loc → Leaf K q} {M N : T.Loc → Multiset (Slot K)}
namespace Batch
variable {S : Sites K D} {b : Batch S T q}
variable {F : Figure K (Labels X) q} {G : Figure K (Labels (grow a X Y)) q}
variable (hF : F.Realizes S.union U (paper U X) (b.source X) H r e)
variable (hG : G.Realizes S.union U (paper U (grow a X Y)) (b.source (grow a X Y)) H r' e')
variable {x : W.Val (fun _ => F.Y)} {y : W.Val (fun _ => G.Y)}

open OrderTriple.Hall
lemma marks_pure {V : Type} {E : Env V} {x : V → Fin q → 𝓞 K}
    (hx : E.Typed I x) (m : Multiset (Slot K)) : (marks hx m t).Pure := by
  induction m using Multiset.induction_on with
  | empty => simp [Test.Pure]
  | cons s m ih =>
    simp [marks,Test.Pure,marked,Win.marker] at ih ⊢
    exact ih

lemma display_pure : (display hF M t).watch.Pure := by
  change (b.exhibit U X hF M t).Pure
  rw [exhibit,Test.Pure,Test.all_add]
  refine ⟨hF.attach.taps.pure,pure_pull ?_ _⟩
  rw [pigment,Test.Pure,Test.all_sum]
  exact fun i _ => marks_pure _ _

lemma display_fee : (display hF M t).watch.fee = (pigment U X M t).fee := by
  change (b.exhibit U X hF M t).fee = _
  rw [exhibit,map_add,hF.attach.taps.fee,zero_add,fee_separate _ hF.separate]

lemma marked_rms (X : T.Loc → Leaf K q) (l : T.Loc) (σ : Slot K) (i : Fin q) :
    (marked (typed_leaf U X l (X l).sig) σ i).rms =
      Real.log (1 + 𝔼 τ : K →+* ℂ, 𝔼 x, ‖τ ((X l).sig x i)‖ ^ 2) / 2 := by
  simp [marked,Win.marker,Win.rms,Cut.full]
  apply congrArg (fun x : ℝ => Real.log (1 + x))
  refine Eq.trans ?_ (Emb.expect_comp (σ.σ⁻¹).toRingHom _)
  refine Finset.expect_congr rfl fun τ _ => ?_
  let := Fintype.ofFinite (Labels X)
  exact expect_pi_eval (X:=fun l => (X l).α) l (fun x => ‖τ (σ.σ⁻¹ • (X l).sig x i)‖ ^ 2)

end Batch

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
Archimedean charges for arbitrary multisets of marker bands on each leaf.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open ProbeCalculus Cone WindowPrice
variable {η h H t z r r' s δ e e' : ℝ} {I : Sector} {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {W : World Z.series} {a : T.Loc → ℕ}
variable {U : Fan η T I} {X Y : T.Loc → Leaf K q} {M N : T.Loc → Multiset (Slot K)}

namespace Batch

def tariff (w : ℝ) (s : Slot K) :=
  s.band.width * (psi (s.band.lo/s.band.hi) + w)

def ledger (X : T.Loc → Leaf K q) (M : T.Loc → Multiset (Slot K)) (ε : ℝ) :=
  ∑ l, ((M l).map (tariff ((X l).width + sphereTerm K + ε))).sum

lemma single_fee [NeZero q] (U : Fan η T I) (l : T.Loc) (s : Slot K) (hs : (X l).Shaped ε) :
    (∑ i, Test.win (marked (typed_leaf U X l (X l).sig) s i) s.band H).fee ≤
      q * I.mass * tariff ((X l).width + sphereTerm K + ε) s := by
  let A (i : Fin q) := 1 + 𝔼 τ : K →+* ℂ, 𝔼 x, ‖τ ((X l).sig x i)‖ ^ 2
  have hm (i : Fin q) : (marked (typed_leaf U X l (X l).sig) s i).cut.I.mass =
    I.mass := U.tag_mass l
  simp [Test.win,marked_rms,hm,tariff]
  change (∑ i, I.mass * s.band.width * (psi _ + log (A i) / 2)) ≤ _
  rw [← Finset.mul_sum, ← Fintype.card_mul_expect, Fintype.card_fin,
    Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty, ← Finset.expect_div]
  rw [← mul_assoc, mul_comm _ (q:ℝ), ← mul_assoc, ← mul_assoc]
  have hI := I.mass_pos
  have hD := s.band.width_pos
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add le_rfl
  have hA (i) : 0 < A i := by unfold A; positivity
  refine (div_le_div_of_nonneg_right (expect_log_le hA) (by norm_num)).trans ?_
  unfold A
  rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty,sphereTerm,← add_sub_assoc]
  exact hs

lemma fee_ledger [NeZero q] (U : Fan η T I) (hs : ∀ l, (X l).Shaped ε) :
    (pigment U X M H).fee ≤ q * I.mass * ledger X M ε := by
  rw [pigment,map_sum,ledger,Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  unfold marks
  induction M l using Multiset.induction_on with
  | empty => simp
  | cons s m ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons,map_add,mul_add]
    exact add_le_add (single_fee U l s (hs l)) ih

end Batch

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
A realized packet with its paid shadow reference and finite list of markers.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open ProbeCalculus Cone WindowPrice
variable {η h H t z r r' s δ e e' : ℝ} {I : Sector} {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {W : World Z.series} {a : T.Loc → ℕ}
variable {U : Fan η T I} {X Y : T.Loc → Leaf K q} {M N : T.Loc → Multiset (Slot K)}
open OrderTriple.Hall
namespace Batch
variable {S : Sites K D} {b : Batch S T q}

structure Crate {S : Sites K D} (b : Batch S T q) (U : Fan η T I) (H : ℝ) where
  X : T.Loc → Leaf K q
  M : T.Loc → Multiset (Slot K)
  r : ℝ
  e : ℝ
  F : Figure K (Labels X) q
  ok : F.Realizes S.union U (paper U X) (b.source X) H r e

namespace Crate
variable (p : Crate b U H)
def panel := display p.ok p.M H
def rent := p.F.lo + q*I.mass*runLength p.M*H
def width := remaining p.X p.M
lemma pure : p.panel.watch.Pure := display_pure p.ok
lemma fee [NeZero q] (hs : ∀ l, (p.X l).Shaped ε) :
    p.panel.watch.fee ≤ q * I.mass * ledger p.X p.M ε := by
  rw [panel,display_fee]
  exact fee_ledger U hs

variable {J A : Type} [Fintype J] [Fintype A] {m : ℕ}
def cost (P : PriceSystem K) (R : J → Crate b U H) (m : ℕ) (h : ℝ)
    (L : Matrix A J (𝓞 K)) (d : A → ℝ) :=
  P.C.cost (survey (fun j => (R j).panel) m h L d) - ∑ j, (R j).rent

def bonus (Y : T.Loc → Leaf K q) (H : ℝ) (I : Sector) :=
  H*I.mass*(q*finrank ℚ K*∑ l, (Y l).width)
def waste (p : Crate b U H) (δ : ℝ) :=
  q*I.mass*runLength p.M*δ
def top (p : Crate b U H) (δ : ℝ) :=
  p.F.hi + p.waste δ

structure Enlarges (p p' : Crate b U H) (a : T.Loc → ℕ) (Y : T.Loc → Leaf K q)
    (N : T.Loc → Multiset (Slot K)) : Prop where
  signal : p'.X = grow a p.X Y
  marks : p'.M = p.M+N

end Crate
end Batch

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
Absorb marker capacities and the reference price into the net gain of a transition.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open ProbeCalculus Cone WindowPrice
variable {η h H t z r r' s δ e e' : ℝ} {I : Sector} {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {W : World Z.series} {a : T.Loc → ℕ}
variable {U : Fan η T I} {X Y : T.Loc → Leaf K q} {M N : T.Loc → Multiset (Slot K)}
open OrderTriple.Hall
namespace Batch
variable {S : Sites K D} {b : Batch S T q}
namespace Crate
variable {p p' : Crate b U H} {m : ℕ}
variable {J A : Type} [Fintype J] [Fintype A] {R R' : J → Crate b U H}
variable {G : Matrix A J (𝓞 K)} {d : A → ℝ}

lemma Enlarges.profit (he : Enlarges p p' a Y N) :
    bonus Y H I + p'.F.lo - p.top δ + p.rent - p'.rent =
      q*I.mass*H*(p'.width-p.width) - p.waste δ - (p.F.hi-p.F.lo) := by
  rw [bonus,top,rent,rent,width,width,remaining,remaining,show (∑ i, (p'.X i).width) = ∑ i, (grow a p.X Y i).width by rw [he.signal],he.marks,runLength_add]
  simp only [grow,extend_width,Finset.sum_add_distrib]
  ring

def ReadyAt (Z : ScaledModel v κ) (p p' : Crate b U H) (a : T.Loc → ℕ) (δ : ℝ) :=
  ∃ Y N, Enlarges p p' a Y N ∧ Readable Z U a p.X Y p.M N H δ

lemma ready_move [NeZero q] [Z.WindowLaws] (hv : ReadyAt Z p p' a δ)
    (hd : 0 ≤ δ) (hh : 0 ≤ h) (he : 3^T.height*h ≤ H)
    (hm : IsUnit (modO m (multiplier K a))) :
    ∃ f : Motion Z p.panel p'.panel m h (multiplier K a),
      f.gain + f.low' - (f.high + f.loss) + p.rent - p'.rent =
        q*I.mass*H*(p'.width-p.width) - p.waste δ - (p.F.hi-p.F.lo) := by
  obtain ⟨Y,N,hp,hr⟩ := hv
  have ep := hp.profit (δ:=δ)
  rcases p' with ⟨X',M',r',e',F',hF'⟩
  obtain ⟨hs,hn⟩ := hp
  change X' = _ at hs
  change M' = _ at hn
  subst X' M'
  refine ⟨motion p.ok hF' hr hd hh he hm,?_⟩
  exact ep
end Crate
end Batch

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
Unnormalized change in net cost of arbitrary rows, with a separate archimedean correction.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open ProbeCalculus Cone WindowPrice
variable {η h H t z r r' s δ e e' : ℝ} {I : Sector} {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {W : World Z.series} {a : T.Loc → ℕ}
variable {U : Fan η T I} {X Y : T.Loc → Leaf K q} {M N : T.Loc → Multiset (Slot K)}
open OrderTriple.Hall
namespace Batch
variable {S : Sites K D} {b : Batch S T q}
namespace Crate
variable {p p' : Crate b U H} {m : ℕ}
variable {J A : Type} [Fintype J] [Fintype A] {R R' : J → Crate b U H}
variable {G : Matrix A J (𝓞 K)} {d : A → ℝ}

def accrued (p p' : Crate b U H) (δ : ℝ) :=
  q*I.mass*H*(p'.width-p.width) - p.waste δ - (p.F.hi-p.F.lo)

lemma profit_local [NeZero q] [Z.WindowLaws] [Nonempty J]
    (hv : ∀ j, ReadyAt Z (R j) (R' j) a δ)
    (hd : 0 ≤ δ) (hh : 0 ≤ h) (he : 3^T.height*h ≤ H)
    (hm : IsUnit (modO m (multiplier K a))) (hd' : ∀ i, d i ≤ h) :
    Z.testPrice.cost (survey (fun j => (R j).panel) m h G d) +
      (∑ j, (accrued (R j) (R' j) δ - (R j).rent)) ≤
    Z.testPrice.cost (survey (fun j => (R' j).panel) m h G d) + -(∑ j, (R' j).rent) := by
  choose f hf using fun j => ready_move (hv j) hd hh he hm
  obtain ⟨j⟩ := ‹Nonempty J›
  obtain ⟨_,_,_,hr⟩ := hv j
  have hp := move_rows (M:=G) f hr.multiplier_ne hd'
  simp only [accrued,← hf,Finset.sum_sub_distrib,Finset.sum_add_distrib] at hp ⊢
  linarith only [hp]

lemma profit_pf [NeZero q] (pr : Profiles) [Nonempty J] (P : PriceSystem K) (hk : 0 < κ)
    (hv : ∀ (Z : ScaledModel v κ) [Z.WindowLaws], ∀ j, ReadyAt Z (R j) (R' j) a δ)
    (hd : 0 ≤ δ) (hh : 0 ≤ h) (he : 3^T.height*h ≤ H)
    (hm : IsUnit (modO m (multiplier K a))) (hd' : ∀ i, d i ≤ h) :
    cost P R m h G d + (∑ j, accrued (R j) (R' j) δ) ≤
      cost P R' m h G d + κ*((∑ j, (R j).panel.watch.fee) / v.place.weight) := by
  have ht := settle (v:=v) P hk
    (pure_survey (P:=fun j => (R j).panel) (m:=m) (M:=G) (d:=d) (H:=h) fun j => (R j).pure)
    (pure_survey (P:=fun j => (R' j).panel) fun j => (R' j).pure)
    (fun Z => let _ := pr.laws Z; profit_local (G:=G) (hv Z) hd hh he hm hd')
  rw [fee_survey,Finset.sum_sub_distrib] at ht
  simp only [cost]
  linarith only [ht]
end Crate
end Batch

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
Iterate uniform packet comparisons without dependence on the number of measurements.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open ProbeCalculus Cone WindowPrice
variable {η h H t z r r' s δ e e' : ℝ} {I : Sector} {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {W : World Z.series} {a : T.Loc → ℕ}
variable {U : Fan η T I} {X Y : T.Loc → Leaf K q} {M N : T.Loc → Multiset (Slot K)}
open OrderTriple.Hall
namespace Batch
variable {S : Sites K D} {b : Batch S T q}
namespace Crate
variable {p p' : Crate b U H} {m : ℕ}
variable {J A : Type} [Fintype J] [Fintype A] {R R' : J → Crate b U H}
variable {G : Matrix A J (𝓞 K)} {d : A → ℝ}

def credit (R : J → Crate b U H) := ∑ j, q*I.mass*H*(R j).width


def Moves (P : PriceSystem K) (m : ℕ) (h : ℝ) (R R' : J → Crate b U H) (ε : ℝ) : Prop :=
  ∀ {A : Type} [Fintype A] (G : Matrix A J (𝓞 K)) (d : A → ℝ), (∀ i, d i ≤ h) →
    cost P R m h G d - credit R ≤ cost P R' m h G d - credit R' + ∑ _ : J, q*I.mass*ε

variable {P : PriceSystem K} {R'' : J → Crate b U H}
lemma Moves.refl (R : J → Crate b U H) : Moves P m h R R 0 := by
  intro A _ G d _
  simp

lemma Moves.trans (u : Moves P m h R R' r) (w : Moves P m h R' R'' s) :
    Moves P m h R R'' (r+s) := by
  intro A _ G d hd
  simp only [mul_add,Finset.sum_add_distrib]
  linarith only [u G d hd,w G d hd]

lemma Moves.mono (u : Moves P m h R R' r) (hr : r ≤ s) : Moves P m h R R' s := by
  intro A _ G d hd
  have hi := I.mass_pos
  exact (u G d hd).trans (add_le_add le_rfl (Finset.sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_left hr (by positivity)))

def Expense (p : Crate b U H) (v : FinPlace K) (κ δ ε : ℝ) : Prop :=
  p.waste δ + p.e + κ*(p.panel.watch.fee / v.place.weight) ≤ q*I.mass*ε

lemma transit [NeZero q] (pr : Profiles) [Nonempty J] (P : PriceSystem K) (hk : 0 < κ)
    (hv : ∀ (Z : ScaledModel v κ) [Z.WindowLaws], ∀ j, ReadyAt Z (R j) (R' j) a δ)
    (hd : 0 ≤ δ) (hh : 0 ≤ h) (he : 3^T.height*h ≤ H)
    (hm : IsUnit (modO m (multiplier K a))) (hb : ∀ j, (R j).Expense v κ δ ε) :
    Moves P m h R R' ε := by
  intro A _ G d hd'
  have hf := profit_pf (G:=G) pr P hk hv hd hh he hm hd'
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun j _ => hb j
  have hu := Finset.sum_le_sum (s:=Finset.univ) fun j _ => (R j).ok.spread
  simp only [credit,accrued,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    mul_sub,← Finset.mul_sum,← Finset.sum_div] at hf hs hu ⊢
  linarith only [hf,hs,hu]
end Crate
end Batch

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
The places occurring over an ordinary prime away from the discriminant all have multiplicity one.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open IsDedekindDomain WindowPrice Cone
namespace BlockPrime
variable {p : ℕ} (R : Low K p)

lemma above (hp : p.Prime) (i : R.ι) : (R.v i).resPrime.val = p :=
  ((R.v i).prime_mem_iff p hp).mp (Ideal.pow_le_self (R.pos i).ne' (R.mem i))

lemma does_not_divide (hu : ¬(p:ℤ) ∣ discr K) (hp : p.Prime) (i : R.ι) :
    (R.v i).abv (discr K) = 1 := by
  have h := ((R.v i).abv_eq_one_iff (discr K : 𝓞 K)).mpr (by
    rw [FinPlace.intCast_mem,above R hp]
    exact hu)
  simpa using h

lemma step (hu : ¬(p:ℤ) ∣ discr K) (hp : p.Prime) (i : R.ι) :
    (R.v i).step = p := by
  have hv := above R hp i
  have he : (R.v i).e = 1 := by
    have hun := (not_dvd_discr_iff_isUnramifiedIn K (𝓞 K)
      (Nat.prime_iff_prime_int.mp hp)).mp hu
    rw [← hv] at hun
    exact hun.ramificationIdx_eq_one ⟨(R.v i).under_int.symm⟩
  simpa only [he,pow_one,hv] using (R.v i).step_pow_e

lemma simple (hu : ¬(p:ℤ) ∣ discr K) (hp : p.Prime) (i : R.ι) : R.m i = 1 := by
  have hv := ((R.v i).mem_pow_iff _ _).mp (R.mem i)
  push_cast at hv
  have hh := (R.v i).abv_resPrime
  rw [above R hp i] at hh
  rw [hh,← step R hu hp i,← zpow_neg_one] at hv
  have := (zpow_le_zpow_iff_right₀ (R.v i).one_lt_step).mp hv
  have h := R.pos i
  omega

lemma total_log (hu : ¬(p:ℤ) ∣ discr K) (hp : p.Prime) :
    ∑ i, log (Nat.card (R.k i)) = (finrank ℚ K : ℝ)*log p := by
  simpa only [simple R hu hp,Nat.cast_one,one_mul] using R.log_sum
end BlockPrime

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
Integral representatives supported at a prescribed factor of a rational prime.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open IsDedekindDomain WindowPrice Cone
namespace BlockPrime
variable {p : ℕ} (R : Low K p)

lemma cast_mem (i : R.ι) : (p:𝓞 K) ∈ R.prime i :=
  Ideal.pow_le_self (R.pos i).ne' (R.mem i)

lemma cast_eq (i : R.ι) : (p:R.k i) = 0 := by
  simpa using (Res.red_eq_zero _).mpr (cast_mem R i)

lemma tiny (a : ∀ i, R.k i) :
    ∃ z : 𝓞 K, (∀ i, R.red i z = a i) ∧
      ∀ σ : K →+* ℂ, ‖embO σ z‖ ≤ (p:ℝ)*cell K := by
  let : NeZero p := ⟨(zero_lt_one.trans R.gt).ne'⟩
  obtain ⟨x,hx⟩ := R.crt (fun _ => 1) (fun i => resLift (R.v i) (a i))
  let y := modO p x
  let b := RingOfIntegers.basis K
  refine ⟨ModO.rep b y,fun i => ?_,fun σ => ?_⟩
  · have h : R.red i x = a i := by
      have hr := (Res.red_eq_zero (R.v i)).mpr (show _ ∈ R.prime i from by
        simpa only [pow_one] using hx i)
      rw [map_sub,red_lift,sub_eq_zero] at hr
      exact hr
    rw [← ModO.lift_modO (R.red i) (cast_eq R i),ModO.modO_rep]
    exact h
  · rw [mul_comm]
    exact ModO.norm_rep_le b y σ

def spot (i : R.ι) (a : R.k i) (j : R.ι) : R.k j :=
  if h : i = j then h ▸ a else 0

def digit (i : R.ι) (a : R.k i) := (tiny R (spot R i a)).choose

lemma red_digit (i : R.ι) (a : R.k i) : R.red i (digit R i a) = a := by
  rw [digit,(tiny R (spot R i a)).choose_spec.1]
  simp [spot]

lemma far_digit {i j : R.ι} (h : i ≠ j) (a : R.k i) : R.red j (digit R i a) = 0 := by
  rw [digit,(tiny R (spot R i a)).choose_spec.1]
  simp [spot,h]
end BlockPrime

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
Residue components with a twisted signal, exact entropy, and a uniform bound at every embedding.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open IsDedekindDomain WindowPrice Cone
namespace BlockPrime
variable {p : ℕ} (R : Low K p)

variable (g : Gal(K/ℚ)) (q : ℕ)

def slice (i : R.ι) : Leaf K q :=
  ⟨Fin q → R.k i, fun x j => g • digit R i (x j)⟩

lemma slice_small (i : R.ι) (z : (slice R g q i).α) :
    Small (p*cell K) ((slice R g q i).sig z) := by
  intro j σ
  change ‖embO σ (g • digit R i (z j))‖ ≤ _
  exact (tiny R (spot R i (z j))).choose_spec.2 (σ.comp g.toRingHom)

lemma slice_width [NeZero q] (i : R.ι) :
    (finrank ℚ K : ℝ)*(slice R g q i).width = log (Nat.card (R.k i)) := by
  have h := leaf_log (slice R g q i)
  change log (Nat.card (Fin q → R.k i)) = _ at h
  rw [Nat.card_fun,Nat.card_fin,Nat.cast_pow,log_pow,mul_assoc] at h
  have hq := NeZero.pos q
  exact mul_left_cancel₀ (by positivity : (q:ℝ) ≠ 0) h.symm

variable {q}
def BlankAt (X : Leaf K q) (i : R.ι) :=
  ∀ (z : X.α) (j : Fin q), R.red i (g⁻¹ • X.sig z j) = 0

lemma next_blank (X : Leaf K q) {i k : R.ι} (hi : i ≠ k) {a : ℕ}
    (ha : a=p ∨ BlankAt R g X k) : BlankAt R g (extend a X (slice R g q i)) k := by
  rintro ⟨z,u⟩ j
  change R.red k (g⁻¹ • ((a:𝓞 K)*X.sig z j + g • digit R i (u j))) = 0
  rw [smul_add,smul_mul',show g⁻¹ • (a : 𝓞 K) = a from map_natCast
    (MulSemiringAction.toRingHom _ _ g⁻¹) _,inv_smul_smul,map_add,map_mul,map_natCast,far_digit R hi]
  rcases ha with rfl | h
  · rw [cast_eq,zero_mul,add_zero]
  · rw [h,mul_zero,add_zero]
end BlockPrime

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
A single marker reads the current residue digit. The signal is zero at each factor still to come.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open IsDedekindDomain WindowPrice Cone
namespace BlockPrime
variable {p : ℕ} (R : Low K p)

open ProbeCalculus
variable {κ t : ℝ} {I : Sector} {X : Leaf K q}
variable {σ : Slot K} {N : Multiset (Slot K)} {a : ℕ}

lemma read_slice {i : R.ι} {Z : ScaledModel (R.v i) κ} [Z.WindowLaws]
    (hk : 0 ≤ κ) (ht : 0 ≤ t) (hs : σ ∈ N)
    (he : t*σ.band.hi ≤ κ*log (R.v i).step) (hc : log (Nat.card (R.k i)) ≤ σ.band.len)
    (ha : a=p ∨ BlankAt R σ.σ X i) :
    Finds Z I a X (slice R σ.σ q i) N t := by
  refine finds_local hk ht hs he hc ?_
  have eq (z : X.α × (slice R σ.σ q i).α) (j : Fin q) :
      R.red i (σ.σ⁻¹ • (extend a X (slice R σ.σ q i)).sig z j) = z.2 j := by
    change R.red i (σ.σ⁻¹ • ((a:𝓞 K)*X.sig z.1 j + σ.σ • digit R i (z.2 j))) = _
    rw [smul_add,smul_mul',show σ.σ⁻¹ • (a : 𝓞 K) = a from map_natCast
      (MulSemiringAction.toRingHom _ _ σ.σ⁻¹) _,inv_smul_smul,map_add,map_mul,map_natCast,red_digit]
    rcases ha with rfl | h
    · rw [cast_eq,zero_mul,zero_add]
    · rw [h,mul_zero,zero_add]
  intro x y h
  exact funext fun j => (eq x j).symm.trans ((h j).trans (eq y j))

def idle (K : Type) [Field K] [NumberField K] (q : ℕ) : Leaf K q := ⟨Unit,fun _ => 0⟩

lemma idle_width : (idle K q).width = 0 := by rw [Leaf.width, ← Nat.card_eq_fintype_card]; change log (Nat.card Unit) / _ = _; simp
lemma read_idle {Z : ScaledModel v κ} : Finds Z I a X (idle K q) N t := by
  have : Subsingleton (idle K q).α := inferInstanceAs (Subsingleton Unit)
  exact finds_blank
end BlockPrime

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
Uniform RMS and coordinate bounds with a reserve for later independent digits.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open WindowPrice Cone BlockPrime
variable {X Y : Leaf K q} {a : ℕ} {r s u t B' : ℝ}

structure Tame (X : Leaf K q) (u B ε C : ℝ) : Prop where
  pos : 0 ≤ B
  point (z : X.α) (j : Fin q) (σ : K →+* ℂ) :
    ‖embO σ (X.sig z j)‖ + B ≤ exp (X.width+u) * C
  mean : 𝔼 z, power B (X.sig z) ≤ exp (X.width+u + sphereTerm K + ε)^2

lemma Sound.tame (h : Sound X B ε C) (hB : 0 ≤ B) : Tame X 0 B ε (C+B) := by
  refine ⟨hB,fun z j σ => ?_,by simpa using h.power_le⟩
  rw [add_zero,mul_add]
  exact add_le_add (h.small z j σ) (le_mul_of_one_le_left hB (one_le_exp_iff.mpr X.width_nonneg))

lemma Tame.shaped [NeZero q] (h : Tame X u B ε C) : X.Shaped (ε+u) := by
  have hs : Sound X B (ε+u) (exp u*C) := by
    refine ⟨fun z j σ => ?_,?_⟩
    · rw [← mul_assoc,← exp_add]
      exact (le_add_of_nonneg_right h.pos).trans (h.point z j σ)
    · rw [show X.width+sphereTerm K+(ε+u) = X.width+u+sphereTerm K+ε by ring]
      exact h.mean
  exact hs.shaped h.pos

lemma Tame.mono (h : Tame X u B ε C) (hb : 0 ≤ B') (hl : B' ≤ B) : Tame X u B' ε C := by
  refine ⟨hb,fun z i σ => (add_le_add le_rfl hl).trans (h.point z i σ),le_trans ?_ h.mean⟩
  refine Finset.expect_le_expect fun z _ => ?_
  simpa using power_scaled (x:=X.sig z) (y:=X.sig z) (B':=B) hb le_rfl
    (by intro i σ; simpa using hl)

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
A digit extension pays for its signal by consuming part of the coordinate reserve.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open WindowPrice Cone BlockPrime
variable {X Y : Leaf K q} {a : ℕ} {r s u t B' : ℝ}

omit [NumberField K] in
lemma extend_estimate (ha : ∀ z, Small s (Y.sig z)) (hc : s+B' ≤ (a:ℝ)*B)
    (x : X.α) (y : Y.α) (i : Fin q) (σ : K →+* ℂ) :
    ‖embO σ ((extend a X Y).sig (x,y) i)‖ + B' ≤
      (a:ℝ)*(‖embO σ (X.sig x i)‖ + B) := by
  change ‖embO σ ((a:𝓞 K)*X.sig x i + Y.sig y i)‖ + B' ≤ _
  rw [map_add,map_mul,map_natCast,mul_add]
  refine (add_le_add_left (norm_add_le ..) B').trans ?_
  rw [add_assoc,norm_mul,Complex.norm_natCast]
  exact add_le_add le_rfl ((add_le_add (ha y i σ) le_rfl).trans hc)

lemma Tame.grow (h : Tame X u B ε C) (hn : 0 < a) (ha : ∀ z, Small s (Y.sig z))
    (hb : 0 ≤ B') (hc : s+B' ≤ (a:ℝ)*B) (hr : r = u + log a - Y.width) :
    Tame (extend a X Y) r B' ε C := by
  have hw : (extend a X Y).width+r = log a + (X.width+u) := by rw [extend_width,hr]; ring
  have he := extend_estimate (X:=X) ha hc
  have hp : 0 < (a:ℝ) := by positivity
  refine ⟨hb,?_,?_⟩
  · rintro ⟨x,y⟩ i σ
    rw [hw,exp_add,exp_log hp,mul_assoc]
    exact (he x y i σ).trans (mul_le_mul_of_nonneg_left (h.point x i σ) hp.le)
  · rw [hw,add_assoc _ _ (sphereTerm K),add_assoc _ _ ε,exp_add,exp_log hp,mul_pow]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h.mean (sq_nonneg _))
    change (𝔼 z : X.α × Y.α, power B' ((extend a X Y).sig z)) ≤ _
    rw [← Finset.univ_product_univ,Finset.expect_product,Finset.mul_expect]
    exact Finset.expect_le_expect fun x _ => Finset.expect_le Finset.univ_nonempty
      (fun y _ => power_scaled hb (by exact_mod_cast (show 1 ≤ a from hn) : 1 ≤ (a:ℝ)) (he x y))

lemma Tame.idle_step (h : Tame X u B ε C) : Tame (extend 1 X (idle K q)) u B ε C :=
  h.grow Nat.one_pos (s:=0) (by intro z i σ; simp [idle]) h.pos (by simp)
    (by simp [idle_width])

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
Exact width and height budgets for a string of residue components at one rational prime.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open IsDedekindDomain WindowPrice Cone
namespace BlockPrime
variable {p : ℕ} (R : Low K p)

lemma log_slice (hp : p.Prime) (i : R.ι) :
    log (Nat.card (R.k i)) = (R.v i).f * log p := by
  rw [Nat.card_eq_fintype_card,Res.card,FinPlace.absNorm_eq,above R hp i,
    Nat.cast_pow,log_pow]

lemma log_lower (hp : p.Prime) (i : R.ι) : log p ≤ log (Nat.card (R.k i)) := by
  rw [log_slice R hp]
  exact le_mul_of_one_le_left (log_nonneg (by exact_mod_cast hp.one_lt.le))
    (by exact_mod_cast (R.v i).f_pos)

lemma count (hu : ¬(p:ℤ) ∣ discr K) (hp : p.Prime) : Fintype.card R.ι ≤ finrank ℚ K := by
  have := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => log_lower R hp i)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,total_log R hu hp] at this
  exact_mod_cast le_of_mul_le_mul_right this (log_pos (by exact_mod_cast hp.one_lt))

lemma occurs (hp : p.Prime) : Nonempty R.ι := by
  by_contra! he
  have h := R.log_sum
  have hf : 0 < (finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos
  have hl := log_pos (show 1 < (p:ℝ) by exact_mod_cast hp.one_lt)
  rw [Finset.univ_eq_empty,Finset.sum_empty] at h
  exact (mul_pos hf hl).ne' h.symm

variable (g : Gal(K/ℚ)) (q : ℕ)
def space (S : Finset R.ι) := ∑ i ∈ S, (slice R g q i).width

lemma full_space [NeZero q] (hu : ¬(p:ℤ) ∣ discr K) (hp : p.Prime) :
    space R g q Finset.univ = log p := by
  have hf : 0 < (finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos
  apply mul_left_cancel₀ hf.ne'
  simp only [space,Finset.mul_sum,slice_width,total_log R hu hp]
end BlockPrime

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
A fixed additive reserve renews itself after each complete run or full rational digit.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open IsDedekindDomain WindowPrice Cone
namespace BlockPrime
variable {p : ℕ} (R : Low K p)

def stock (K : Type) [Field K] [NumberField K] := 2 * finrank ℚ K * cell K

lemma stock_pos : 0 ≤ stock K := by
  have hc : 0 ≤ cell K := cell_pos
  unfold stock
  positivity

lemma reset (hp : p.Prime) {d : ℕ} (hd : d ≤ finrank ℚ K) :
    (d:ℝ)*(p*cell K) + stock K ≤ p*stock K := by
  have hc : 0 ≤ cell K := cell_pos
  have hh : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have he : (d:ℝ) ≤ finrank ℚ K := by exact_mod_cast hd
  have hu := mul_le_mul_of_nonneg_right he (show 0 ≤ (p:ℝ)*cell K by positivity)
  have hv := mul_le_mul_of_nonneg_right hh
    (show 0 ≤ (finrank ℚ K:ℝ)*cell K by positivity)
  unfold stock
  linarith only [hu,hv]

def storeAt (S : Finset R.ι) := (S.card:ℝ) * (p*cell K) + stock K

lemma store_pos (S : Finset R.ι) : 0 ≤ storeAt R S := add_nonneg (mul_nonneg (by positivity) (mul_nonneg (by positivity) cell_pos)) stock_pos

lemma store_out {S : Finset R.ι} {i : R.ι} (hi : i ∈ S) :
    p*cell K + storeAt R (S.erase i) = storeAt R S := by
  unfold storeAt
  rw [← Finset.card_erase_add_one hi,Nat.cast_add,Nat.cast_one]
  ring

lemma full_reset [NeZero q] [NeZero p] (hp : p.Prime) {X : Leaf K q}
    (h : Tame X 0 (stock K) ε C) :
    Tame (extend p X (rational K q p)) 0 (stock K) ε C := by
  refine h.grow hp.pos (s:=p*cell K) ?_ stock_pos ?_ (by rw [rational_size]; ring)
  · intro z i σ
    rw [mul_comm]
    exact ModO.norm_rep_le _ (z i) σ
  · simpa using reset (K:=K) hp (show 1 ≤ finrank ℚ K from Module.finrank_pos)
end BlockPrime

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
A run keeps every pending residue coordinate blank and restores the original reserve at the end.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open IsDedekindDomain WindowPrice Cone
namespace BlockPrime
variable {p : ℕ} (R : Low K p)

variable {g : Gal(K/ℚ)} {S : Finset R.ι} {X : Leaf K q} {i : R.ι}
structure Waiting (g : Gal(K/ℚ)) (S : Finset R.ι) (X : Leaf K q) (ε C : ℝ) : Prop where
  good : Tame X (space R g q S) (storeAt R S) ε C
  blank : ∀ j ∈ S, BlankAt R g X j

lemma space_out {q : ℕ} {g : Gal(K/ℚ)} (hi : i ∈ S) :
    space R g q (S.erase i) = space R g q S - (slice R g q i).width := by
  rw [eq_sub_iff_add_eq]
  exact Finset.sum_erase_add _ _ hi

lemma first [NeZero q] (hu : ¬(p:ℤ) ∣ discr K) (hp : p.Prime)
    (h : Tame X 0 (stock K) ε C) :
    Waiting R g (Finset.univ.erase i) (extend p X (slice R g q i)) ε C := by
  constructor
  · refine h.grow hp.pos (slice_small R g q i) (store_pos R _) ?_ ?_
    · rw [store_out R (Finset.mem_univ _),storeAt,Finset.card_univ]
      exact reset hp (count R hu hp)
    · rw [space_out R (Finset.mem_univ _),full_space R g q hu hp,zero_add]
  · exact fun _ hj => next_blank R g X (Finset.mem_erase.mp hj).1.symm (.inl rfl)

lemma another (h : Waiting R g S X ε C) (hi : i ∈ S) :
    Waiting R g (S.erase i) (extend 1 X (slice R g q i)) ε C := by
  constructor
  · refine h.good.grow Nat.one_pos (slice_small R g q i) (store_pos R _) ?_ ?_
    · rw [store_out R hi,Nat.cast_one,one_mul]
    · simp [space_out R hi]
  · exact fun j hj => next_blank R g X (Finset.mem_erase.mp hj).1.symm
      (.inr (h.blank j (Finset.mem_erase.mp hj).2))

lemma last (h : Waiting R g ∅ X ε C) : Tame X 0 (stock K) ε C := by
  simpa [space,storeAt] using h.good

end BlockPrime

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
Control the old marker bill by its total length and a uniform lower cutoff.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open ProbeCalculus Cone WindowPrice
variable {η h H t z r r' s δ e e' : ℝ} {I : Sector} {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {W : World Z.series} {a : T.Loc → ℕ}
variable {U : Fan η T I} {X Y : T.Loc → Leaf K q} {M N : T.Loc → Multiset (Slot K)}
open OrderTriple.Hall
namespace Batch
variable {S : Sites K D} {b : Batch S T q}

def Above (M : T.Loc → Multiset (Slot K)) (r : ℝ) :=
  ∀ i, ∀ s ∈ M i, r ≤ s.band.lo

def Rated (M : T.Loc → Multiset (Slot K)) (z B : ℝ) :=
  ∀ i, ∀ s ∈ M i, psi (s.band.lo/s.band.hi) + z ≤ B*s.band.len

lemma length_pos (M : Multiset (Slot K)) : 0 ≤ extent M := by
  induction M using Multiset.induction_on with
  | empty => exact (extent_zero).ge
  | cons s m h =>
    unfold extent
    rw [Multiset.map_cons,Multiset.sum_cons]
    exact add_nonneg (log_nonneg ((one_le_div s.band.pos).mpr s.band.lt.le)) h

lemma length_nn (M : T.Loc → Multiset (Slot K)) : 0 ≤ runLength M :=
  Finset.sum_nonneg fun _ _ => length_pos _

lemma ledger_le (hr : 0 < r) (hb : 0 ≤ B) (hM : Above M r) (hd : Rated M z B)
    (hx : ∀ i, (X i).width + sphereTerm K + ε ≤ z) :
    ledger X M ε ≤ 1/r*(B*runLength M) := by
  rw [ledger,runLength,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  have hm := hM l
  have hc := hd l
  clear hM hd
  generalize M l = m₀ at hm hc ⊢
  induction m₀ using Multiset.induction_on with
  | empty => simp
  | cons s m ih =>
    have hp : 0 ≤ s.band.len := log_nonneg ((one_le_div s.band.pos).mpr s.band.lt.le)
    simp only [Multiset.forall_mem_cons] at hm hc
    simp only [extent,Multiset.map_cons,Multiset.sum_cons,mul_add]
    refine add_le_add ?_ (ih hm.2 hc.2)
    have h₁ : s.band.width ≤ 1/r :=
      (sub_le_self _ (one_div_nonneg.mpr s.band.hi_pos.le)).trans
        (one_div_le_one_div_of_le hr hm.1)
    exact (mul_le_mul_of_nonneg_left ((add_le_add le_rfl (hx l)).trans hc.1)
      s.band.width_pos.le).trans (mul_le_mul_of_nonneg_right h₁ (mul_nonneg hb hp))
end Batch

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
The single-place loss is uniformly controlled by separation from all previous bands.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open ProbeCalculus Cone WindowPrice
variable {η h H t z r r' s δ e e' : ℝ} {I : Sector} {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {W : World Z.series} {a : T.Loc → ℕ}
variable {U : Fan η T I} {X Y : T.Loc → Leaf K q} {M N : T.Loc → Multiset (Slot K)}
open OrderTriple.Hall
namespace Batch
variable {S : Sites K D} {b : Batch S T q}
namespace Crate
variable {p p' : Crate b U H} {m : ℕ}
variable {J A : Type} [Fintype J] [Fintype A] {R R' : J → Crate b U H}
variable {G : Matrix A J (𝓞 K)} {d : A → ℝ}

lemma small_price (hk : 0 < κ) (hr : 0 < r) (hs : κ * finrank ℚ K ≤ r*δ) :
    κ * (1 / v.place.weight) * (1/r) ≤ δ := by
  have hf : 0 < (finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos
  have hw : 1 / v.place.weight ≤ finrank ℚ K := by
    rw [Place.weight,one_div,inv_div]
    exact div_le_self hf.le (by exact_mod_cast v.place.deg_pos)
  rw [← mul_div_assoc,mul_one,div_le_iff₀ hr,mul_comm δ]
  exact (mul_le_mul_of_nonneg_left hw hk.le).trans hs

lemma expense [NeZero q] (hk : 0 < κ) (hr : 0 < r) (hb : 0 ≤ B) (hl : runLength p.M ≤ L)
    (hu : p.e ≤ q*I.mass*t) (hM : Above p.M r) (hd : Rated p.M z B)
    (hx : ∀ i, (p.X i).width + sphereTerm K + ε ≤ z) (hp : ∀ i, (p.X i).Shaped ε)
    (hs : κ*finrank ℚ K ≤ r*δ) (hδ : 0 ≤ δ) :
    Expense p v κ δ (L*δ+t+δ*(B*L)) := by
  have hw := I.mass_pos
  have hq : 0 ≤ (q:ℝ)*I.mass := by positivity
  have ha := (p.fee hp).trans (mul_le_mul_of_nonneg_left (ledger_le hr hb hM hd hx) hq)
  have h₁ : p.waste δ ≤ q*I.mass*(L*δ) := by
    rw [waste,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl hδ) hq
  have h₂ := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right ha v.place.weight_pos.le) hk.le
  rw [Expense,mul_add,mul_add]
  refine add_le_add (add_le_add h₁ hu) (h₂.trans ?_)
  convert mul_le_mul_of_nonneg_left (mul_le_mul (small_price (v:=v) hk hr hs)
    (mul_le_mul_of_nonneg_left hl hb) (mul_nonneg hb (length_nn _)) hδ) hq using 1
  ring
end Crate
end Batch

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
Concatenating deterministic alphabet expansions and their marker lists.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open ProbeCalculus Cone WindowPrice
variable {η h H t z r r' s δ e e' : ℝ} {I : Sector} {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {W : World Z.series} {a : T.Loc → ℕ}
variable {U : Fan η T I} {X Y : T.Loc → Leaf K q} {M N : T.Loc → Multiset (Slot K)}
open OrderTriple.Hall
namespace Batch
variable {S : Sites K D} {b : Batch S T q}
open BlockPrime
variable {A D₀ J₀ u w : ℝ}

structure Load (K : Type) [Field K] [NumberField K] (T : Layout) (q : ℕ) where
  X : T.Loc → Leaf K q
  M : T.Loc → Multiset (Slot K)

structure Drop (K : Type) [Field K] [NumberField K] (T : Layout) (q : ℕ) where
  a : T.Loc → ℕ
  Y : T.Loc → Leaf K q
  N : T.Loc → Multiset (Slot K)
  v : FinPlace K
  peak : ℝ

namespace Drop
variable (f : Drop K T q) (c : Load K T q)
def nextLoad := Load.mk (T:=T) (grow f.a c.X f.Y) (c.M+f.N)

def applyAll : Load K T q → List (Drop K T q) → Load K T q
  | c, [] => c
  | c, f::l => applyAll (f.nextLoad c) l

def listMarks (l : List (Drop K T q)) := (l.map Drop.N).sum
def increases (l : List (Drop K T q)) (i : T.Loc) := (l.map fun g => (g.Y i).width).sum
def sumWidth (c : Load K T q) := ∑ i, (c.X i).width

variable (l l' : List (Drop K T q))

lemma apply_append : applyAll c (l++l') = applyAll (applyAll c l) l' := by
  induction l generalizing c <;> simp [applyAll, *]

lemma marks_apply : (applyAll c l).M = c.M + listMarks l := by
  induction l generalizing c with
  | nil => simp [applyAll,listMarks]
  | cons d l ih => rw [applyAll,ih]; simp [nextLoad,listMarks,add_assoc]

lemma widths (i : T.Loc) : ((applyAll c l).X i).width = (c.X i).width + increases l i := by
  induction l generalizing c with
  | nil => simp [applyAll,increases]
  | cons d l ih => rw [applyAll,ih]; simp [nextLoad,increases,grow,extend_width,add_assoc]

lemma sum_next : sumWidth (f.nextLoad c) = sumWidth c + ∑ i, (f.Y i).width := by
  simp [sumWidth,nextLoad,grow,extend_width,Finset.sum_add_distrib]

lemma lump : sumWidth c ≤ sumWidth (applyAll c l) := by
  induction l generalizing c with
  | nil => exact le_rfl
  | cons s l ih =>
    refine le_trans ?_ (ih (s.nextLoad c))
    rw [sum_next]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Leaf.width_nonneg _)

lemma length_next : runLength c.M ≤ runLength (f.nextLoad c).M := by
  simp only [nextLoad,runLength_add]
  exact le_add_of_nonneg_right (length_nn _)

end Drop
end Batch

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
Choose one canonical realization for every load, independently of the observed rows.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open ProbeCalculus Cone WindowPrice
variable {η h H t z r r' s δ e e' : ℝ} {I : Sector} {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {W : World Z.series} {a : T.Loc → ℕ}
variable {U : Fan η T I} {X Y : T.Loc → Leaf K q} {M N : T.Loc → Multiset (Slot K)}
open OrderTriple.Hall
namespace Batch
variable {S : Sites K D} {b : Batch S T q}
open BlockPrime
variable {A D₀ J₀ u w : ℝ}

open Drop

structure Shop {S : Sites K D} (b : Batch S T q) (U : Fan η T I) (H : ℝ) where
  ε : ℝ
  C : ℝ
  A : ℝ
  d : ℝ
  J₀ : ℝ
  L : ℝ
  z : ℝ
  B : ℝ
  δ : ℝ
  t : ℝ
  a_pos : 0 ≤ A
  c_pos : 0 ≤ C
  b_pos : 0 ≤ B
  top : 0 ≤ H
  step : 0 ≤ δ
  codes : b.Good (stock K) ε C
  shape : BoxScale S.union q d
  coeff : C ≤ exp d
  lift : exp A * (C+cell K+stock K) ≤ exp d
  margin : J₀ + sphereTerm K + (ε+A) ≤ z
  limit : T.joins * vertexFee K q (H+H) J₀ d ≤ q*I.mass*t

def Mild (X : T.Loc → Leaf K q) (A ε C : ℝ) :=
  ∀ i, ∃ u B, u ≤ A ∧ Tame (X i) u B ε (C+cell K+stock K)

structure Enough (c : Load K T q) (F : Shop b U H) : Prop where
  size : logBound c.X F.d ≤ F.J₀
  length : runLength c.M ≤ F.L
  fees : Rated c.M F.z F.B

structure Suited (c : Load K T q) (F : Shop b U H) : Prop extends Enough c F where
  tame : Mild c.X F.A F.ε F.C

variable {c : Load K T q} {F : Shop b U H}

lemma Mild.small (ht : Mild X F.A F.ε F.C) (i : T.Loc) (x : (X i).α) :
    Small (exp ((X i).width+F.d)) ((X i).sig x) := by
  obtain ⟨u,B,hu,h⟩ := ht i
  intro j σ
  rw [exp_add]
  have he := h.point x j σ
  rw [exp_add,mul_assoc] at he
  exact (le_add_of_nonneg_right h.pos).trans (he.trans (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (exp_le_exp.mpr hu) (add_nonneg (add_nonneg F.c_pos cell_pos) stock_pos)).trans
    F.lift) (exp_pos _).le))

lemma Suited.exists_build (hc : Suited c F) :
    ∃ G : Figure K (Labels c.X) q, G.Realizes S.union U (paper U c.X) (b.source c.X) (H+H)
      (logBound c.X F.d) (T.joins * vertexFee K q (H+H) F.J₀ F.d) :=
  b.realize U c.X F.codes F.shape F.coeff hc.tame.small (add_nonneg F.top F.top) hc.size

def Suited.build (hc : Suited c F) : Crate b U H :=
  ⟨c.X,c.M,_,_,(hc.exists_build.choose.trim (paper U c.X) H),hc.exists_build.choose_spec.trim F.top F.top⟩
end Batch

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
All proper prefixes obey the final size and fee constraints. Each is realized before changing scale.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open ProbeCalculus Cone WindowPrice
variable {η h H t z r r' s δ e e' : ℝ} {I : Sector} {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {W : World Z.series} {a : T.Loc → ℕ}
variable {U : Fan η T I} {X Y : T.Loc → Leaf K q} {M N : T.Loc → Multiset (Slot K)}
open OrderTriple.Hall
namespace Batch
variable {S : Sites K D} {b : Batch S T q}
open BlockPrime
variable {A D₀ J₀ u w : ℝ}
open Drop
variable {c : Load K T q} {F : Shop b U H} {f : Drop K T q} {l : List (Drop K T q)}

lemma Enough.before (he : Enough (applyAll c l) F) : Enough c F := by
  constructor
  · refine le_trans ?_ he.size
    rw [logBound_eq,logBound_eq]
    exact add_le_add (lump c l) le_rfl
  · have hl := he.length
    rw [marks_apply,runLength_add] at hl
    exact (le_add_of_nonneg_right (length_nn _)).trans hl
  · have hf := he.fees
    rw [marks_apply] at hf
    exact fun i s hs => hf i s (Multiset.mem_add.mpr (Or.inl hs))

lemma Enough.width (he : Enough c F) (i : T.Loc) : (c.X i).width ≤ F.J₀ := by
  refine le_trans ?_ he.size
  rw [logBound_eq]
  have hd := F.shape.pos
  have hj := T.joins_pos
  exact (Finset.single_le_sum (f:=fun i => (c.X i).width)
    (fun _ _ => Leaf.width_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_right
      (by positivity))

lemma Suited.shaped [NeZero q] (hc : Suited c F) (i : T.Loc) :
    (c.X i).Shaped (F.ε+F.A) := by
  obtain ⟨u,B,hu,h⟩ := hc.tame i
  exact le_trans h.shaped (add_le_add le_rfl (add_le_add le_rfl hu))

def Shop.error (F : Shop b U H) := F.L*F.δ+F.t+F.δ*(F.B*F.L)

lemma Suited.spend [NeZero q] (hc : Suited c F) (hk : 0 < κ) (hr : 0 < r)
    (hM : Above c.M r) (hs : κ*finrank ℚ K ≤ r*F.δ) :
    hc.build.Expense v κ F.δ F.error := by
  refine Crate.expense (p:=hc.build) hk hr F.b_pos hc.length F.limit hM hc.fees ?_
    hc.shaped hs F.step
  intro i
  exact (add_le_add (add_le_add (hc.toEnough.width i) le_rfl) le_rfl).trans F.margin
end Batch

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
Gap, digit, and coprimality hypotheses for one physical scale, independent of the array.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open ProbeCalculus Cone WindowPrice
variable {η h H t z r r' s δ e e' : ℝ} {I : Sector} {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {W : World Z.series} {a : T.Loc → ℕ}
variable {U : Fan η T I} {X Y : T.Loc → Leaf K q} {M N : T.Loc → Multiset (Slot K)}
open OrderTriple.Hall
namespace Batch
variable {S : Sites K D} {b : Batch S T q}
open BlockPrime
variable {A D₀ J₀ u w : ℝ}
open Drop
variable {c : Load K T q} {F : Shop b U H} {f : Drop K T q} {l : List (Drop K T q)}

omit [NumberField K] in
lemma unit_mod {m n : ℕ} (h : n.Coprime m) :
    IsUnit (modO m (n : 𝓞 K)) := by
  have hh := h.isCoprime.map (Int.castRingHom (ModO K m))
  rw [map_natCast,map_natCast,ModO.cast_self,isCoprime_zero_right] at hh
  rw [map_natCast]
  exact hh

omit [NumberField K] in
lemma unit_mult {m : ℕ} (hm : ∀ i, (a i).Coprime D) :
    IsUnit (modO (D^m) (multiplier K a)) := by
  rw [multiplier,map_prod]
  suffices hu : ∀ s : Finset T.Loc, IsUnit (∏ i ∈ s, modO (D^m) (a i:𝓞 K)) from hu _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (unit_mod ((hm i).pow_right _)).mul ih

namespace Drop

def temp (f : Drop K T q) (H : ℝ) := f.peak * (H+1) / log 2

structure Legal (f : Drop K T q) (U : Fan η T I) (X : T.Loc → Leaf K q) (H A : ℝ) (D : ℕ) : Prop where
  pos : 0 < f.temp H
  factor (i : T.Loc) : f.a i = f.v.resPrime.val ∨ f.a i = 1
  skip : ¬f.v.resPrime.val ∣ D
  log_le : log f.v.resPrime.val ≤ A
  decode (Z : ScaledModel f.v (f.temp H)) [Z.WindowLaws] (i : T.Loc) :
    Finds Z (U.tag i) (f.a i) (X i) (f.Y i) (f.N i) H

def Apart (f : Drop K T q) (M : T.Loc → Multiset (Slot K)) (H A δ : ℝ) :=
  ∃ r, 0 < r ∧ Above M r ∧ f.temp H * (finrank ℚ K+A) ≤ r*δ

lemma Legal.unit {m : ℕ} (h : f.Legal U X H A D) :
    IsUnit (modO (D^m) (multiplier K f.a)) := by
  apply unit_mult
  intro i
  rcases h.factor i with he|he
  · rw [he]
    exact f.v.resPrime.prop.coprime_iff_not_dvd.mpr h.skip
  rw [he]
  exact Nat.coprime_one_left _

lemma Legal.read {Z : ScaledModel f.v (f.temp H)} [Z.WindowLaws]
    (h : f.Legal U X H A D) (hd : 0 ≤ δ) (hh : f.Apart M H A δ) :
    Readable Z U f.a X f.Y M f.N H δ := by
  obtain ⟨r,_,hM,hr⟩ := hh
  have hp := f.v.resPrime.prop
  refine ⟨h.decode Z,fun i => ?_,fun i s hs => ?_⟩
  · rcases h.factor i with e|e <;> rw [e]
    exact hp.ne_zero
    exact one_ne_zero
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (hM i s hs) hd)
    apply le_trans _ hr
    apply mul_le_mul_of_nonneg_left _ h.pos.le
    have hu := log_nonneg (show 1 ≤ (f.v.resPrime.val:ℝ) by exact_mod_cast hp.one_lt.le)
    refine le_trans ?_ (h.log_le.trans (le_add_of_nonneg_left (by positivity)))
    rcases h.factor i with e|e
    · rw [e,FinPlace.abv_resPrime,log_inv,neg_neg]
    · simpa [e] using hu

end Drop
end Batch

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
Independent validity of the digit schedule and of the physical frequency ordering.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open ProbeCalculus Cone WindowPrice
variable {η h H t z r r' s δ e e' : ℝ} {I : Sector} {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {W : World Z.series} {a : T.Loc → ℕ}
variable {U : Fan η T I} {X Y : T.Loc → Leaf K q} {M N : T.Loc → Multiset (Slot K)}
open OrderTriple.Hall
namespace Batch
variable {S : Sites K D} {b : Batch S T q}
open BlockPrime
variable {A D₀ J₀ u w : ℝ}
open Drop
variable {c : Load K T q} {F : Shop b U H} {f : Drop K T q} {l : List (Drop K T q)}

def FitRun (F : Shop b U H) : List (Drop K T q) → (T.Loc → Leaf K q) → Prop
  | [], _ => True
  | f::l, X => f.Legal U X H F.A D ∧ Mild (grow f.a X f.Y) F.A F.ε F.C ∧
      FitRun F l (grow f.a X f.Y)

def Spaced (H A δ : ℝ) : List (Drop K T q) → (T.Loc → Multiset (Slot K)) → Prop
  | [], _ => True
  | f::l, M => f.Apart M H A δ ∧ Spaced H A δ l (M+f.N)

lemma FitRun.append {l' : List (Drop K T q)} (h : FitRun F l c.X)
    (h' : FitRun F l' (applyAll c l).X) : FitRun F (l++l') c.X := by
  induction l generalizing c with
  | nil => exact h'
  | cons f l ih =>
    rw [FitRun] at h
    rw [List.cons_append,FitRun]
    exact ⟨h.1,h.2.1,ih (c:=f.nextLoad c) h.2.2 h'⟩

lemma Spaced.append {l' : List (Drop K T q)} (h : Spaced H A δ l M)
    (h' : Spaced H A δ l' (M+listMarks l)) : Spaced H A δ (l++l') M := by
  induction l generalizing M with
  | nil => simpa [listMarks] using h'
  | cons f l ih =>
    rw [Spaced] at h
    rw [List.cons_append,Spaced]
    refine ⟨h.1,ih h.2 ?_⟩
    simpa only [listMarks,List.map_cons,List.sum_cons,add_assoc] using h'

lemma FitRun.end_mild (h : FitRun F l c.X) (hc : Mild c.X F.A F.ε F.C) :
    Mild (applyAll c l).X F.A F.ε F.C := by
  induction l generalizing c with
  | nil => exact hc
  | cons f l ih =>
    rw [FitRun] at h
    exact ih (c:=f.nextLoad c) h.2.2 h.2.1

lemma Suited.next {c : Load K T q} (he : Enough (applyAll c (f::l)) F)
    (h : FitRun F (f::l) c.X) : Suited (f.nextLoad c) F := by
  rw [FitRun] at h
  exact ⟨Enough.before (c:=f.nextLoad c) (l:=l) he,h.2.1⟩
end Batch

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
A complete run consumes a list of instructions and returns each leaf in shape for the next run.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open ProbeCalculus Cone WindowPrice
variable {η h H t z r r' s δ e e' : ℝ} {I : Sector} {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {W : World Z.series} {a : T.Loc → ℕ}
variable {U : Fan η T I} {X Y : T.Loc → Leaf K q} {M N : T.Loc → Multiset (Slot K)}
open OrderTriple.Hall
namespace Batch
variable {S : Sites K D} {b : Batch S T q}
open BlockPrime
variable {A D₀ J₀ u w : ℝ}
open Drop
variable {c : Load K T q} {F : Shop b U H} {f : Drop K T q} {l : List (Drop K T q)}

def FitLeaf (F : Shop b U H) (x : Leaf K q) :=
  Tame x 0 (stock K) F.ε (F.C + cell K + stock K)
def Fresh (F : Shop b U H) (X : T.Loc → Leaf K q) := ∀ i, FitLeaf F (X i)
lemma Fresh.mild (hx : Fresh F X) : Mild X F.A F.ε F.C :=
  fun i => ⟨_,_,F.a_pos,hx i⟩

lemma fresh_inputs [NeZero q] {a : ℕ} (ha : 2^T.height ∣ a) : Fresh F (b.inputs a) :=
  fun i => (F.codes.sound b stock_pos ha i).tame stock_pos

def Course (F : Shop b U H) (l : List (Drop K T q)) : Prop :=
  ∀ c : Load K T q, Fresh F c.X → FitRun F l c.X ∧ Fresh F (applyAll c l).X

lemma course_nil : Course F [] := fun _ h => ⟨trivial,h⟩

lemma Course.append {l' : List (Drop K T q)} (hl : Course F l) (hr : Course F l') :
    Course F (l++l') := by
  intro c hx
  obtain ⟨ha,hb⟩ := hl c hx
  obtain ⟨hc,hd⟩ := hr _ hb
  rw [apply_append]
  exact ⟨ha.append hc,hd⟩

lemma course_flat {α : Type} {L : List α} {g : α → List (Drop K T q)}
    (hf : ∀ i ∈ L, Course F (g i)) : Course F (L.flatMap g) := by
  induction L with
  | nil => exact course_nil
  | cons a l ih => exact (hf a List.mem_cons_self).append (ih fun i hi => hf i (List.mem_cons_of_mem _ hi))

lemma temp_pos (f : Drop K T q) (hp : 0 < f.peak) (hH : 0 ≤ H) : 0 < f.temp H :=
  div_pos (mul_pos hp (by linarith)) (log_pos (by norm_num))

lemma temp_limit (f : Drop K T q) (hp : 0 < f.peak) (hH : 0 ≤ H)
    (hi : s ≤ f.peak) {p : ℕ} (hn : p.Prime) : H*s ≤ f.temp H*log p := by
  have h₁ := mul_le_mul_of_nonneg_left hi hH
  have h₂ : log 2 ≤ log p := log_le_log (by norm_num) (by exact_mod_cast hn.two_le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂ (temp_pos _ hp hH).le)
  rw [Drop.temp,div_mul_cancel₀ _ (log_pos (by norm_num : (1:ℝ)<2)).ne']
  linarith
end Batch

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
Closing a disconnected family by a full rational digit at every leaf.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open ProbeCalculus Cone WindowPrice
variable {η h H t z r r' s δ e e' : ℝ} {I : Sector} {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {W : World Z.series} {a : T.Loc → ℕ}
variable {U : Fan η T I} {X Y : T.Loc → Leaf K q} {M N : T.Loc → Multiset (Slot K)}
open OrderTriple.Hall
namespace Batch
variable {S : Sites K D} {b : Batch S T q}
open BlockPrime
variable {A D₀ J₀ u w : ℝ}
open Drop
variable {c : Load K T q} {F : Shop b U H} {f : Drop K T q} {l : List (Drop K T q)}

def close (v : FinPlace K) (q : ℕ) (N : T.Loc → Multiset (Slot K)) (w : ℝ) :
    Drop K T q :=
  ⟨fun _ => v.resPrime.val,fun _ => rational K q v.resPrime.val,N,v,w⟩

structure Completes (p : Nat.Primes) (N : T.Loc → Multiset (Slot K)) (w : ℝ) : Prop where
  pos : 0 < w
  cap : ∀ i, ∀ s ∈ N i, s.band.hi ≤ w
  covers : ∀ i, ∃ E, Jets.Period p E ∧ E.hi ≤ w ∧ Turns p (N i) E

lemma closing [IsGalois ℚ K] [NeZero q] (pr : Profiles) (lo : Jets.Lower K)
    (hu : v.abv (discr K) = 1) (hn : ¬v.resPrime.val ∣ D)
    (hl : log v.resPrime.val ≤ F.A) (he : Completes v.resPrime N w) :
    Course F [close v q N w] := by
  intro c h
  let f := close v q N w
  have hp : 0 < f.peak := he.pos
  have hs : Fresh F (grow f.a c.X f.Y) :=
    fun i => full_reset v.resPrime.prop (h i)
  refine ⟨?_,hs⟩
  rw [FitRun]
  refine ⟨⟨temp_pos f hp F.top,fun _ => .inl rfl,hn,hl,?_⟩,hs.mild,trivial⟩
  intro Z _ i
  obtain ⟨E,hm,hE,hc⟩ := he.covers i
  exact finds_rational (Z:=Z) (v:=v) pr lo (temp_pos f hp F.top) hu F.top hc hm
    (temp_limit f hp F.top hE v.resPrime.prop)
    (fun s hs => temp_limit f hp F.top (he.cap i s hs) v.resPrime.prop)

lemma close_increase [NeZero q] (v : FinPlace K) (N : T.Loc → Multiset (Slot K)) (i : T.Loc) :
    increases [close v q N w] i = log v.resPrime.val := by
  simp [increases,close,rational_size]
end Batch

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
A stack of one-band residue readings at a single leaf and automorphism.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open ProbeCalculus Cone WindowPrice
variable {η h H t z r r' s δ e e' : ℝ} {I : Sector} {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {W : World Z.series} {a : T.Loc → ℕ}
variable {U : Fan η T I} {X Y : T.Loc → Leaf K q} {M N : T.Loc → Multiset (Slot K)}
open OrderTriple.Hall
namespace Batch
variable {S : Sites K D} {b : Batch S T q}
open BlockPrime
variable {A D₀ J₀ u w : ℝ}
open Drop
variable {c : Load K T q} {F : Shop b U H} {f : Drop K T q} {l : List (Drop K T q)}
variable {p : ℕ} {R : Low K p}


structure Run (T : Layout) {p : ℕ} (R : Low K p) where
  i : T.Loc
  g : Gal(K/ℚ)
  E : R.ι → Band

namespace Run
variable (a : Run T R)
def insertSlot (i : T.Loc) (s : Slot K) (j : T.Loc) : Multiset (Slot K) :=
  if j=i then {s} else 0

def piece (m : ℕ) (j : R.ι) (q : ℕ) : Drop K T q where
  a k := if k=a.i then m else 1
  Y k := if k=a.i then slice R a.g q j else idle K q
  N := insertSlot a.i ⟨a.g,a.E j⟩
  v := R.v j
  peak := (a.E j).hi

structure OK (D : ℕ) (A : ℝ) : Prop where
  prime : p.Prime
  unit : ¬(p:ℤ) ∣ discr K
  skip : ¬p ∣ D
  cheap : log p ≤ A
  period : ∀ j, log (Nat.card (R.k j)) ≤ (a.E j).len

variable {a} {m : ℕ} {j : R.ι}

lemma OK.legal (ha : a.OK D F.A) (hm : m=p ∨ m=1)
    (hx : m=p ∨ BlankAt R a.g (X a.i) j) :
    (a.piece m j q).Legal U X H F.A D := by
  let f := a.piece m j q
  have ht : 0 < f.peak := (a.E j).hi_pos
  have he := above R ha.prime j
  refine ⟨temp_pos f ht F.top,?_,?_,?_,?_⟩
  · intro i
    simp only [piece,he]
    split
    · exact hm
    exact .inr rfl
  · change ¬(R.v j).resPrime.val ∣ D
    rw [he]
    exact ha.skip
  · change log (R.v j).resPrime.val ≤ F.A
    rw [he]
    exact ha.cheap
  · intro Z hw i
    let : @ScaledModel.WindowLaws K _ _ (R.v j) (f.temp H) Z := hw
    by_cases hi : i = a.i
    · subst i
      have hu := temp_limit f ht F.top (le_refl f.peak) ha.prime
      rw [← step R ha.unit ha.prime j] at hu
      change Finds Z _ (if a.i=a.i then m else 1) _
        (if a.i=a.i then _ else _) (insertSlot _ _ _) _
      rw [ite_eq_left rfl,ite_eq_left rfl]
      exact read_slice R (σ:=⟨a.g,a.E j⟩) (temp_pos f ht F.top).le F.top
        (by simp [insertSlot]) hu (ha.period j) hx
    · change Finds Z _ _ _ (if i=a.i then _ else _) _ _
      rw [ite_eq_right hi]
      exact read_idle

end Run
end Batch

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
Unused residue components account for the temporary difference between size and entropy.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open ProbeCalculus Cone WindowPrice
variable {η h H t z r r' s δ e e' : ℝ} {I : Sector} {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {W : World Z.series} {a : T.Loc → ℕ}
variable {U : Fan η T I} {X Y : T.Loc → Leaf K q} {M N : T.Loc → Multiset (Slot K)}
open OrderTriple.Hall
namespace Batch
variable {S : Sites K D} {b : Batch S T q}
open BlockPrime
variable {A D₀ J₀ u w : ℝ}
open Drop
variable {c : Load K T q} {F : Shop b U H} {f : Drop K T q} {l : List (Drop K T q)}
variable {p : ℕ} {R : Low K p}

namespace Run
variable {a : Run T R} {m : ℕ} {j : R.ι} {V : Finset R.ι}

structure Pending (a : Run T R) (F : Shop b U H) (V : Finset R.ι) (X : T.Loc → Leaf K q) : Prop where
  here : Waiting R a.g V (X a.i) F.ε (F.C + cell K + stock K)
  there : ∀ i, i ≠ a.i → FitLeaf F (X i)

lemma pass (hx : ∀ i, i ≠ a.i → FitLeaf F (X i))
    (h : Waiting R a.g V (extend m (X a.i) (slice R a.g q j)) F.ε (F.C + cell K + stock K)) :
    Pending a F V (grow (a.piece m j q).a X (a.piece m j q).Y) := by
  constructor
  · simpa [grow,piece] using h
  · intro i hi
    simp only [grow,piece,ite_eq_right hi]
    exact Tame.idle_step (hx i hi)

lemma Pending.mild [NeZero q] (h : Pending a F V X) (ha : a.OK D F.A) : Mild X F.A F.ε F.C := by
  intro i
  by_cases hi : i = a.i
  · subst i
    refine ⟨_,_,le_trans ?_ ha.cheap,h.here.good⟩
    rw [← full_space R a.g q ha.unit ha.prime]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ V)
      (fun _ _ _ => Leaf.width_nonneg _)
  exact ⟨_,_,F.a_pos,h.there i hi⟩

lemma Pending.done (h : Pending a F ∅ X) : Fresh F X := by
  intro i
  by_cases hi : i = a.i
  · subst i
    exact last R h.here
  exact h.there i hi

lemma starts [NeZero q] (ha : a.OK D F.A) (hx : Fresh F X) :
    Pending a F (Finset.univ.erase j) (grow (a.piece p j q).a X (a.piece p j q).Y) :=
  pass (fun i _ => hx i) (first R ha.unit ha.prime (hx a.i))

lemma continues (h : Pending a F V X) (hi : j ∈ V) :
    Pending a F (V.erase j) (grow (a.piece 1 j q).a X (a.piece 1 j q).Y) :=
  pass h.there (another R h.here hi)
end Run
end Batch

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
Traverse all the residue places once, with multiplication by the rational prime only at the first step.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open ProbeCalculus Cone WindowPrice
variable {η h H t z r r' s δ e e' : ℝ} {I : Sector} {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {W : World Z.series} {a : T.Loc → ℕ}
variable {U : Fan η T I} {X Y : T.Loc → Leaf K q} {M N : T.Loc → Multiset (Slot K)}
open OrderTriple.Hall
namespace Batch
variable {S : Sites K D} {b : Batch S T q}
open BlockPrime
variable {A D₀ J₀ u w : ℝ}
open Drop
variable {c : Load K T q} {F : Shop b U H} {f : Drop K T q} {l : List (Drop K T q)}
variable {p : ℕ} {R : Low K p}

namespace Run
variable {a : Run T R} {m : ℕ} {j : R.ι} {V : Finset R.ι}

def stack (a : Run T R) (q : ℕ) (m : ℕ) : List R.ι → List (Drop K T q)
  | [] => []
  | j :: L => a.piece m j q :: stack a q 1 L

def drops (a : Run T R) (q : ℕ) := a.stack q p Finset.univ.toList

lemma rest [NeZero q] (ha : a.OK D F.A) {L : List R.ι}
    (hl : L.Nodup) (hx : Pending a F L.toFinset c.X) :
    FitRun F (a.stack q 1 L) c.X ∧ Fresh F (applyAll c (a.stack q 1 L)).X := by
  induction L generalizing c with
  | nil => exact ⟨trivial,Pending.done (a:=a) (by simpa [stack,applyAll] using hx)⟩
  | cons i L ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hl
    have hm : i ∈ (i::L).toFinset := by simp
    have hh := continues hx hm
    rw [List.toFinset_cons,Finset.erase_insert (by simpa)] at hh
    have ht := ih (c:=(a.piece 1 i q).nextLoad c) hn hh
    rw [stack,FitRun]
    exact ⟨⟨ha.legal (.inr rfl) (.inr (hx.here.blank i hm)),hh.mild ha,ht.1⟩,ht.2⟩

lemma course [NeZero q] (ha : a.OK D F.A) : Course F (a.drops q) := by
  intro c hx
  unfold drops
  generalize he : (Finset.univ : Finset R.ι).toList = L
  have hn : L.Nodup := he ▸ Finset.nodup_toList _
  have ht : L.toFinset = Finset.univ := by rw [← he]; simp
  cases L with
  | nil => exact ⟨trivial,hx⟩
  | cons i L =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hn
    have hh := starts (j:=i) ha hx
    rw [← ht,List.toFinset_cons,Finset.erase_insert (by simpa)] at hh
    have hr := rest (c:=(a.piece p i q).nextLoad c) ha hn hh
    rw [stack,FitRun]
    exact ⟨⟨ha.legal (.inl rfl) (.inl rfl),hh.mild ha,hr.1⟩,hr.2⟩

lemma count_drops (ha : a.OK D A) : (a.drops q).length ≤ finrank ℚ K := by
  have h (L : List R.ι) (m : ℕ) : (a.stack q m L).length = L.length := by
    induction L generalizing m <;> simp [stack, *]
  rw [drops,h,Finset.length_toList,Finset.card_univ]
  exact count R ha.unit ha.prime
end Run
end Batch

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
The total increase of a complete place traversal is exactly the logarithm of the rational prime.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open ProbeCalculus Cone WindowPrice
variable {η h H t z r r' s δ e e' : ℝ} {I : Sector} {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {W : World Z.series} {a : T.Loc → ℕ}
variable {U : Fan η T I} {X Y : T.Loc → Leaf K q} {M N : T.Loc → Multiset (Slot K)}
open OrderTriple.Hall
namespace Batch
variable {S : Sites K D} {b : Batch S T q}
open BlockPrime
variable {A D₀ J₀ u w : ℝ}
open Drop
variable {c : Load K T q} {F : Shop b U H} {f : Drop K T q} {l : List (Drop K T q)}
variable {p : ℕ} {R : Low K p}

namespace Run
variable {a : Run T R} {m : ℕ} {j : R.ι} {V : Finset R.ι}

lemma account {α : Type} [AddCommMonoid α] (w : Drop K T q → α) (z : R.ι → α)
    (h : ∀ m j, w (a.piece m j q) = z j) :
    ((a.drops q).map w).sum = ∑ j, z j := by
  have he (L : List R.ι) (m : ℕ) : (a.stack q m L).map w = L.map z := by
    induction L generalizing m <;> simp [stack, *]
  rw [drops,he,← List.sum_toFinset z (Finset.nodup_toList _)]
  simp

def stripes (a : Run T R) := ∑ j, insertSlot a.i ⟨a.g,a.E j⟩
lemma list_eq (a : Run T R) : listMarks (a.drops q) = a.stripes :=
  account _ _ fun _ _ => rfl

lemma gain [NeZero q] (ha : a.OK D A) (i : T.Loc) :
    increases (a.drops q) i = if i = a.i then log p else 0 := by
  refine (account (a:=a) (fun f : Drop K T q => (f.Y i).width)
    (fun j => if i=a.i then (slice R a.g q j).width else 0) ?_).trans ?_
  · intro m j
    by_cases hi : i=a.i <;> simp [piece,hi,idle_width]
  · by_cases hi : i=a.i
    · simpa [hi,space] using full_space R a.g q ha.unit ha.prime
    · simp [hi]

lemma stripes_extent (a : Run T R) (i : T.Loc) :
    extent (a.stripes i) = if i=a.i then ∑ j, (a.E j).len else 0 := by
  rw [stripes,Finset.sum_apply]
  by_cases hi : i=a.i
  · simp only [insertSlot,ite_eq_left hi]
    have hh (S : Finset R.ι) :
        extent (∑ j ∈ S, ({⟨a.g,a.E j⟩} : Multiset (Slot K))) = ∑ j ∈ S, (a.E j).len := by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert j S hj ih =>
        rw [Finset.sum_insert hj,Finset.sum_insert hj,extent_add,ih]
        simp [extent]
    exact hh _
  · simp [insertSlot,hi]
end Run
end Batch

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
Compose ordered frequency blocks using explicit logarithmic margins at their boundaries.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open ProbeCalculus Cone WindowPrice
variable {η h H t z r r' s δ e e' : ℝ} {I : Sector} {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {W : World Z.series} {a : T.Loc → ℕ}
variable {U : Fan η T I} {X Y : T.Loc → Leaf K q} {M N : T.Loc → Multiset (Slot K)}
open OrderTriple.Hall
namespace Batch
variable {S : Sites K D} {b : Batch S T q}
open BlockPrime
variable {A D₀ J₀ u w : ℝ}
open Drop
variable {c : Load K T q} {F : Shop b U H} {f : Drop K T q} {l : List (Drop K T q)}

lemma Above.mono (h : Above M r) (he : s ≤ r) : Above M s :=
  fun i d hd => he.trans (h i d hd)

lemma Above.add (h : Above M r) (h' : Above N r) : Above (M+N) r := by
  intro i d hd
  exact (Multiset.mem_add.mp hd).elim (h i d) (h' i d)

def Passes (F : Shop b U H) (l : List (Drop K T q)) (r s : ℝ) :=
  ∀ M, Above M (exp s) → Spaced H F.A F.δ l M ∧ Above (M+listMarks l) (exp r)

lemma Passes.mono (h : Passes F l r s) (hl : t ≤ r) (hu : s ≤ w) : Passes F l t w := by
  intro M hm
  obtain ⟨hc,hd⟩ := h M (hm.mono (exp_le_exp.mpr hu))
  exact ⟨hc,hd.mono (exp_le_exp.mpr hl)⟩

lemma Passes.append {l' : List (Drop K T q)} (h : Passes F l t s)
    (h' : Passes F l' r t) : Passes F (l++l') r s := by
  intro M hm
  obtain ⟨hc,hd⟩ := h M hm
  obtain ⟨ha,hb⟩ := h' _ hd
  exact ⟨hc.append ha,by simpa [listMarks,add_assoc] using hb⟩

lemma pass_empty (h : r ≤ s) : Passes F [] r s :=
  fun _ hm => ⟨trivial,by simpa [listMarks] using hm.mono (exp_le_exp.mpr h)⟩

def Gap (F : Shop b U H) (u : ℝ) :=
  ((H+1)/log 2)*(finrank ℚ K+F.A) ≤ exp u * F.δ

lemma pass_one (hg : Gap F u) (hp : 0 < f.peak) (he : f.peak ≤ exp (s-u))
    (hr : r ≤ s) (hm : Above f.N (exp r)) : Passes F [f] r s := by
  intro M hM
  refine ⟨⟨⟨exp s,exp_pos _,hM,?_⟩,trivial⟩,?_⟩
  · rw [Drop.temp,mul_div_assoc,mul_assoc]
    refine (mul_le_mul_of_nonneg_left hg hp.le).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ F.step
    rwa [exp_sub,le_div_iff₀ (exp_pos _)] at he
  · simpa [listMarks] using (hM.mono (exp_le_exp.mpr hr)).add hm
end Batch

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
Simultaneous ordinary prime periods at prescribed separated scales, including integer multiples of a period.
-/
noncomputable section
namespace OrderTriple.Placement
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {τ u ξ r s t x : ℝ} {a b n : ℕ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D : ℕ} {p : Nat.Primes} {B L : ℝ}

variable {d x : ι → ℝ}

structure Desired (d x : ι → ℝ) (τ L ξ B : ℝ) (n : ℕ) : Prop where
  unit (i : ι) : 1 ≤ d i
  scale (i : ι) : L ≤ x i
  low : 1 ≤ L
  hi : ξ ≤ 1
  pos : 0 < τ
  tiny : τ ≤ 1
  gap {i j : ι} : i ≠ j → 2*(d i*x i) ≤ d j*x j ∨ 2*(d j*x j) ≤ d i*x i
  width : 2*τ*(∏ i, 2*(d i*x i/τ)) ≤ B
  limit : 0 < B
  accurate (i : ι) : (n+2:ℝ)*B*(d i*ξ) ≤ τ^2

lemma Desired.grid (h : Desired d x τ L ξ B n) (hs : Supply K D L ξ) :
    ∃ P : ι → Nat.Primes, (∀ i, Free K D (P i) ∧ x i < log (P i).val ∧
      log (P i).val ≤ 3*x i) ∧ Nonempty (Stamp (fun i => d i*log (P i).val) τ B n) := by
  have hd i : 0 < d i := zero_lt_one.trans_le (h.unit i)
  have hx i : 1 ≤ x i := h.low.trans (h.scale i)
  have ht := h.pos
  have hv i : 1 ≤ d i*x i/τ :=
    (one_le_div ht).mpr (h.tiny.trans (one_le_mul_of_one_le_of_one_le (h.unit i) (hx i)))
  choose M hm hu using fun i => bertrand (hv i)
  have h₁ i : x i < τ*(M i).val/d i := by
    rw [lt_div_iff₀' (hd i)]
    exact (div_lt_iff₀' ht).mp (hm i)
  have h₂ i : τ*(M i).val/d i ≤ 2*x i := by
    rw [div_le_iff₀' (hd i)]
    have hh := mul_le_mul_of_nonneg_left (hu i) ht.le
    rwa [mul_left_comm τ 2,mul_div_cancel₀ _ ht.ne',mul_left_comm 2] at hh
  choose P hf hl hr using fun i => hs _ ((h.scale i).trans (h₁ i).le)
  refine ⟨P,fun i => ⟨hf i,(h₁ i).trans (hl i),by linarith only [hr i,h₂ i,h.hi,hx i]⟩,?_⟩
  have hh : PairwiseMod (fun i => (M i).val) := by
    refine ⟨fun i => (M i).prop.pos,fun {i j} hij =>
      (Nat.coprime_primes (M i).prop (M j).prop).mpr ?_⟩
    have he (a b : ι) (hab : 2*(d a*x a) ≤ d b*x b) : ((M a).val:ℝ) < (M b).val := by
      refine (hu a).trans_lt (lt_of_le_of_lt ?_ (hm b))
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hab ht.le
    rcases h.gap hij with e|e
    · exact (show (M i).val < (M j).val by exact_mod_cast he _ _ e).ne
    exact (show (M j).val < (M i).val by exact_mod_cast he _ _ e).ne'
  have hb := h.limit
  have hc : Clock (fun i => d i*log (P i).val) τ B n := by
    refine ⟨_,hh,ht,le_trans (mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hu i)) (by positivity))
      h.width,hb,fun i => ?_⟩
    apply le_trans _ (h.accurate i)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [abs_of_neg (sub_neg.mpr ((div_lt_iff₀' (hd i)).mp (hl i)))]
    have hu' := mul_le_mul_of_nonneg_left (hr i) (hd i).le
    rw [mul_add,mul_div_cancel₀ _ (hd i).ne'] at hu'
    linarith only [hu']
  exact ⟨hc.stamp⟩

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
A roof of the prescribed length recovers the full period at every conjugate and supplies the required leaf jet.
-/
noncomputable section
namespace OrderTriple.Placement
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {τ u ξ r s t x : ℝ} {a b n : ℕ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D : ℕ} {p : Nat.Primes} {B L : ℝ}
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Shaping OrderTriple.Shaping.Batch
variable {T : Layout} {I : Sector} {η z y d g h w v : ℝ} {q : ℕ}


lemma logp (p : Nat.Primes) : 0 < log p.val := log_pos (by exact_mod_cast p.prop.one_lt)

def periodBand (p : Nat.Primes) (d : ℝ) := (Arc.mk d (log p.val) (logp p)).band

lemma period_ok (p : Nat.Primes) (d : ℝ) : Jets.Period p (periodBand p d) := by
  change exp (d+log p.val) = (p.val:ℝ)*exp d
  rw [exp_add,exp_log (by exact_mod_cast p.prop.pos),mul_comm]

lemma turns {M : Multiset (Slot K)} (h : ∀ σ, Roof p σ d M 0 (log p.val)) :
    Turns p M (periodBand p d) := by
  intro σ r hr
  have hp := (periodBand p d).mem_pos hr
  have hv := ((Arc.mk d (log p.val) (logp p)).band_log hp).mp hr
  change d ≤ log r ∧ log r < d+log p.val at hv
  obtain ⟨s,hs,he,k,hk,hk'⟩ := h σ (log r - d) (by linarith) (by linarith)
  refine ⟨s,hs,he,k,hk,?_⟩
  rw [show d + (log r - d) = log r by ring,add_comm,exp_add,exp_nat_mul,exp_log (by exact_mod_cast p.prop.pos),
    exp_log hp] at hk'
  exact hk'

lemma finish {M : T.Loc → Multiset (Slot K)}
    (hp : ∀ i, shade T i + log p.val ≤ w)
    (hc : ∀ i, ∀ s ∈ M i, s.band.hi ≤ exp w)
    (hh : ∀ i σ, Roof p σ (shade T i) (M i) 0 (log p.val)) : Completes p M (exp w) :=
  ⟨exp_pos _,hc,fun i => ⟨_,period_ok p (shade T i),exp_le_exp.mpr (hp i),turns (hh i)⟩⟩

lemma jet_pad (U : Fan η T I) (E : Arc) (i : T.Loc) (hη : 0 ≤ η)
    (hd : 3*T.height*η ≤ d) {σ : Gal(K/ℚ)} {M : Multiset (Slot K)}
    (hm : (⟨σ,E.pad (shade T i) d⟩ : Slot K) ∈ M) : CheckMark M σ (U.needs E.band i) 1 :=
  .inr ⟨rfl,_,hm,rfl,needed_pad U E i hη hd⟩

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Concatenate coverage intervals independently at a fixed leaf and automorphism.
-/
noncomputable section
namespace OrderTriple.Placement
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {τ u ξ r s t x : ℝ} {a b n : ℕ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D : ℕ} {p : Nat.Primes} {B L : ℝ}
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Shaping OrderTriple.Shaping.Batch
variable {T : Layout} {I : Sector} {η z y d g h w v : ℝ} {q : ℕ}

variable {M N : Book T K} {k : Key T K} {i : T.Loc} {s : Slot K}
variable {m m' : Multiset Arc} {E : Arc} {P : ℝ}

def Tiled (P τ : ℝ) (m : Multiset Arc) (z w : ℝ) : Prop :=
  ∀ y, z ≤ y → y < z+w → ∃ E ∈ m, ∃ t, Hits τ P E.x t ∧ t ≤ y ∧ y < t+E.w

lemma tiled_empty : Tiled P τ m z 0 := by intro y h h'; linarith
lemma Tiled.sub (h : Tiled P τ m z w) (hs : m ≤ m') : Tiled P τ m' z w := by
  intro y hy hy'
  obtain ⟨E,he,ht⟩ := h y hy hy'
  exact ⟨_,Multiset.mem_of_le hs he,ht⟩

lemma Tiled.mono (h : Tiled P τ m z w) (hu : u ≤ w) : Tiled P τ m z u :=
  fun y hy hy' => h y hy (hy'.trans_le (add_le_add le_rfl hu))

lemma Tiled.splice (h : Tiled P τ m z w) (h' : Tiled P τ m (z+w) u) :
    Tiled P τ m z (w+u) := by
  intro y hy hy'
  rcases lt_or_ge y (z+w) with ht|ht
  · exact h y hy ht
  exact h' y ht (by linarith)

lemma Tiled.join (h : Tiled P τ m z w) (h' : Tiled P τ m' (z+w) u) :
    Tiled P τ (m+m') z (w+u) :=
  (h.sub (Multiset.le_add_right ..)).splice (h'.sub (Multiset.le_add_left ..))

lemma tiled_one (hm : E ∈ m) (he : Hits τ P E.x z) : Tiled P τ m z E.w :=
  fun _ hy hz => ⟨_,hm,z,he,hy,hz⟩

lemma Tiled.roof {σ : Gal(K/ℚ)} (h : Tiled (ePeriod K p) τ (M (i,σ)) z w) :
    Roof p σ (shade T i) (printAt τ M i) z w := by
  intro y hy hy'
  obtain ⟨E,he,t,ht,hl,hu⟩ := h y hy hy'
  exact fill E ht (include_print he) y hl hu

lemma tiled_turns (h : ∀ j, Tiled (ePeriod K p) τ (M j) 0 (log p.val))
    (hp : ∀ i, shade T i + log p.val ≤ w)
    (he : ∀ j, ∀ E ∈ M j, shade T j.1 + E.endPt + |τ| ≤ w) :
    Completes p (printAt τ M) (exp w) := by
  refine finish hp ?_ (fun i σ => (h (i,σ)).roof)
  intro i s hs
  obtain ⟨σ,E,hE,rfl⟩ := mem_print.mp hs
  exact exp_le_exp.mpr (he (i,σ) E hE)

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Packing intervals by their frontSum lengths in a finite linear order.
-/
noncomputable section
namespace OrderTriple.Placement
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {τ u ξ r s t x : ℝ} {a b n : ℕ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D : ℕ} {p : Nat.Primes} {B L : ℝ}
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Shaping OrderTriple.Shaping.Batch
variable {T : Layout} {I : Sector} {η z y d g h w v : ℝ} {q : ℕ}

variable {M N : Book T K} {k : Key T K} {i : T.Loc} {s : Slot K}
variable {m m' : Multiset Arc} {E : Arc} {P : ℝ}

variable {α : Type} [LinearOrder α] {V : Finset α} {f : α → ℝ}

def frontSum (V : Finset α) (f : α → ℝ) (i : α) := ∑ j ∈ V.filter (· < i), f j

lemma prefix_nonneg (hf : ∀ i, 0 ≤ f i) (i : α) : 0 ≤ frontSum V f i :=
  sum_nonneg fun _ _ => hf _

lemma prefix_end (hf : ∀ i, 0 ≤ f i) {i : α} (hi : i ∈ V) :
    frontSum V f i + f i ≤ ∑ j ∈ V, f j := by
  have hn : i ∉ V.filter (· < i) := by simp
  rw [add_comm,frontSum,← sum_insert hn]
  exact sum_le_sum_of_subset_of_nonneg (insert_subset hi (filter_subset _ _)) fun j _ _ => hf j

lemma prefix_order (hf : ∀ i, 0 ≤ f i) {i j : α} (hi : i ∈ V) (hj : i < j) :
    frontSum V f i + f i ≤ frontSum V f j := by
  have hn : i ∉ V.filter (· < i) := by simp
  rw [add_comm,frontSum,← sum_insert hn]
  exact sum_le_sum_of_subset_of_nonneg (insert_subset (mem_filter.mpr ⟨hi,hj⟩)
    (fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans hj⟩)) fun k _ _ => hf k

lemma ordered_tiles (h : ∀ i ∈ V, Tiled P τ m (z + frontSum V f i) (f i)) :
    Tiled P τ m z (∑ i ∈ V, f i) := by
  induction V using Finset.induction_on_max with
  | empty => rw [sum_empty]; exact tiled_empty
  | insert a V ha ih =>
    have hn : a ∉ V := fun ho => lt_irrefl _ (ha a ho)
    rw [sum_insert hn,add_comm]
    apply Tiled.splice
    · apply ih
      intro i hi
      simpa [frontSum,Finset.filter_insert,not_lt.mpr (ha i hi).le] using h i (mem_insert_of_mem hi)
    · have he := h a (mem_insert_self ..)
      have eq : V.filter (· < a) = V := filter_true_of_mem ha
      simpa [frontSum,Finset.filter_insert,eq] using he

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Allocate an exact length across all residue places with a small bounded loss in digit width.
-/
noncomputable section
namespace OrderTriple.Placement
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {τ u ξ r s t x : ℝ} {a b n : ℕ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D : ℕ} {p : Nat.Primes} {B L : ℝ}
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Shaping OrderTriple.Shaping.Batch
variable {T : Layout} {I : Sector} {η z y d g h w v : ℝ} {q : ℕ}

variable {M N : Book T K} {k : Key T K} {i : T.Loc} {s : Slot K}
variable {m m' : Multiset Arc} {E : Arc} {P : ℝ}
open BlockPrime
variable {A : ℝ}

structure Spool (K : Type) [Field K] [NumberField K] (D : ℕ) (L A ξ w : ℝ) where
  p : Nat.Primes
  R : Width.Low K p.val
  free : Free K D p
  hi : log p.val ≤ A
  lo : L ≤ log p.val
  near : w - finrank ℚ K*log p.val ≤ ξ
  cuts : R.ι → ℝ
  covers (i : R.ι) : log (Nat.card (R.k i)) ≤ cuts i
  sum : ∑ i, cuts i = w

lemma spool_exists (hs : Supply K D L ξ) (hl : finrank ℚ K*(L+ξ) ≤ w)
    (hu : w ≤ finrank ℚ K*A) :
    Nonempty (Spool K D L A (finrank ℚ K*ξ) w) := by
  let e := (finrank ℚ K : ℝ)
  have hf : 0 < e := by unfold e; exact_mod_cast Module.finrank_pos
  have hg : L ≤ w/e-ξ := (le_sub_iff_add_le).mpr ((le_div_iff₀' hf).mpr hl)
  obtain ⟨p,hp,hg',hh⟩ := hs _ hg
  rw [sub_add_cancel] at hh
  have hc : 0 ≤ w-e*log p.val := sub_nonneg.mpr ((le_div_iff₀' hf).mp hh)
  have he : w-e*log p.val ≤ e*ξ := by
    have h := (div_le_iff₀' hf).mp (sub_le_iff_le_add.mp hg'.le)
    linarith
  obtain ⟨R⟩ := Width.low_exists (K:=K) p.prop.one_lt
  have := occurs R p.prop
  let C := (Fintype.card R.ι:ℝ)
  have hn : 0 < C := by unfold C; positivity
  refine ⟨⟨p,R,hp,hh.trans ((div_le_iff₀' hf).mpr hu),hg.trans hg'.le,he,
    fun i => log (Nat.card (R.k i)) + (w-e*log p.val)/C,
    fun i => le_add_of_nonneg_right (div_nonneg hc hn.le),?_⟩⟩
  rw [sum_add_distrib,total_log R hp.2 p.prop,sum_const,card_univ,nsmul_eq_mul]
  change e*log p.val + C*((w-e*log p.val)/C) = w
  rw [mul_div_cancel₀ _ hn.ne']; ring

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Lay out the residue pieces with prescribed initial positions for each completion period.
-/
noncomputable section
namespace OrderTriple.Placement
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {τ u ξ r s t x : ℝ} {a b n : ℕ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D : ℕ} {p : Nat.Primes} {B L : ℝ}
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Shaping OrderTriple.Shaping.Batch
variable {T : Layout} {I : Sector} {η z y d g h w v : ℝ} {q : ℕ}

variable {M N : Book T K} {k : Key T K} {i : T.Loc} {s : Slot K}
variable {m m' : Multiset Arc} {E : Arc} {P : ℝ}
open BlockPrime
variable {A : ℝ}
namespace Spool
variable (V : Spool K D L A ξ w) (k : Key T K)

lemma positive (i : V.R.ι) : 0 < V.cuts i :=
  (logp V.p).trans_le ((log_lower V.R V.p.prop i).trans (V.covers i))

lemma len_ge (i : V.R.ι) : L ≤ V.cuts i :=
  V.lo.trans ((log_lower V.R V.p.prop i).trans (V.covers i))

lemma len_le (i : V.R.ι) : V.cuts i ≤ w :=
  (single_le_sum (f:=V.cuts) (fun j _ => (V.positive j).le) (mem_univ i)).trans_eq V.sum

lemma count_bound : Fintype.card V.R.ι ≤ finrank ℚ K := count V.R V.free.2 V.p.prop

lemma budget : finrank ℚ K*log V.p.val ≤ w :=
  (total_log V.R V.free.2 V.p.prop).symm.le.trans
    ((sum_le_sum (s:=univ) (fun i _ => V.covers i)).trans_eq V.sum)

lemma nonempty : Nonempty V.R.ι := occurs V.R V.p.prop

abbrev ord : LinearOrder V.R.ι := LinearOrder.lift' (Fintype.equivFin V.R.ι)
  (Fintype.equivFin V.R.ι).injective

def initial (i : V.R.ι) : ℝ :=
  let _ := V.ord
  frontSum univ V.cuts i

lemma offsets (i : V.R.ι) : 0 ≤ V.initial i ∧ V.initial i + V.cuts i ≤ w := by
  let _ := V.ord
  exact ⟨prefix_nonneg (fun j => (V.positive j).le) i,
    (prefix_end (fun j => (V.positive j).le) (mem_univ i)).trans_eq V.sum⟩

variable (x : V.R.ι → ℝ)
def arc (i : V.R.ι) : Arc := ⟨x i,V.cuts i,V.positive i⟩
def group := univ.val.map (V.arc x)

lemma group_span : spanOf (V.group x) = w := by
  change ((V.group x).map Arc.w).sum = _
  rw [group,Multiset.map_map]
  exact V.sum

lemma tile (h : ∀ i, Hits τ P (x i) (z + V.initial i)) :
    Tiled P τ (V.group x) z w := by
  let _ := V.ord
  convert ordered_tiles (m:=V.group x) (z:=z) (P:=P) (τ:=τ) (V:=univ) (f:=V.cuts)
    (fun i _ => tiled_one (E:=V.arc x i) (Multiset.mem_map.mpr ⟨i,mem_univ _,rfl⟩) (h i))
    using 1
  exact V.sum.symm
end Spool

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
A bounded schedule that realizes precisely the displayed bands and their nominal leaf widths up to a fixed tolerance.
-/
noncomputable section
namespace OrderTriple.Placement
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {τ u ξ r s t x : ℝ} {a b n : ℕ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D : ℕ} {p : Nat.Primes} {B L : ℝ}
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Shaping OrderTriple.Shaping.Batch
variable {T : Layout} {I : Sector} {η z y d g h w v : ℝ} {q : ℕ}

variable {M N : Book T K} {k : Key T K} {i : T.Loc} {s : Slot K}
variable {m m' : Multiset Arc} {E : Arc} {P : ℝ}
open BlockPrime
variable {A : ℝ}
open Drop
variable {η H s r' s' ξ' : ℝ} {n' : ℕ}
variable {S : Sites K D} {b : Batch S T q} {U : Fan η T I} {F : Shop b U H}

def Ticket (F : Shop b U H) (τ : ℝ) (M : Book T K) (r s ξ : ℝ) (n : ℕ) :=
  ∃ l : List (Drop K T q), Course F l ∧ Passes F l r s ∧ listMarks l = printAt τ M ∧
    (∀ i, |finrank ℚ K*increases l i - amount M i| ≤ ξ) ∧ l.length ≤ n

lemma ticket_zero (h : r ≤ s) : Ticket F τ 0 r s 0 0 := by
  refine ⟨[],course_nil,pass_empty h,by simp [listMarks],fun i => ?_,le_rfl⟩
  simp [increases,amount]

lemma Ticket.add (h : Ticket F τ M t s ξ n) (h' : Ticket F τ N r t ξ' n') :
    Ticket F τ (M+N) r s (ξ+ξ') (n+n') := by
  obtain ⟨l,hl,hs,hm,hx,hb⟩ := h
  obtain ⟨l',hl',hs',hm',hx',hb'⟩ := h'
  refine ⟨l++l',hl.append hl',hs.append hs',?_,fun i => ?_,?_⟩
  · simp [map_add,← hm,← hm',listMarks]
  · rw [amount_add,show increases (l++l') i = increases l i + increases l' i by simp [increases],
      mul_add,add_sub_add_comm]
    exact (abs_add_le ..).trans (add_le_add (hx i) (hx' i))
  · rw [List.length_append]
    exact Nat.add_le_add hb hb'

lemma Ticket.mono (h : Ticket F τ M r s ξ n) (hr : r' ≤ r) (hs : s ≤ s') (he : ξ ≤ ξ')
    (hn : n ≤ n') : Ticket F τ M r' s' ξ' n' := by
  obtain ⟨l,a,b,c,d,e⟩ := h
  exact ⟨l,a,b.mono hr hs,c,fun i => (d i).trans he,e.trans hn⟩

lemma single_amount :
    amount (singleton k m) i = if i=k.1 then spanOf m else 0 := by
  rcases k with ⟨j,σ⟩
  by_cases hi : i=j
  · subst i
    rw [amount,sum_eq_single_of_mem σ (mem_univ _)]
    · simp [singleton]
    intro g _ hg
    simp [singleton,hg]
  · simp [amount,singleton,hi]

end OrderTriple.Placement
end
