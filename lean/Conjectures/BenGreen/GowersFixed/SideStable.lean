import Mathlib
import Conjectures.BenGreen.GowersFixed.Analysis
import Conjectures.BenGreen.GowersFixed.ChenYe
import Conjectures.BenGreen.GowersFixed.Contract
import Conjectures.BenGreen.GowersFixed.Jet
import Conjectures.BenGreen.GowersFixed.Polar
import Conjectures.BenGreen.GowersFixed.Projection

-- SPDX-License-Identifier: Apache-2.0

/-! Comparing averages over two grids, one coordinate at a time. -/
noncomputable section
namespace BGFixed.Side
open Finset Function Module
open scoped BigOperators Matrix

variable {K X Y V W : Type} [Field K] [Fintype V] [Fintype W]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    {d : ℕ} {c : ℝ}

omit [Fintype V] [AddCommGroup X] in
lemma comp_cons (D : V → X) (x : V) (z : Tup d V) :
    D ∘ Fin.cons x z = Fin.cons (D x) (D ∘ z) := by
  funext i
  cases i using Fin.cases <;> simp

lemma avg_grid (f : Y → ℝ) (D : V → X) (D' : W → X) (hc : 0 ≤ c)
    (h : ∀ L : X →ₗ[K] Y, (𝔼 v, f (L (D v))) ≤ c * 𝔼 w, f (L (D' w)))
    {F : Tup d X → Y} (hf : Slots K univ F) :
    (𝔼 x : Tup d V, f (F (D ∘ x))) ≤ c^d * (𝔼 y : Tup d W, f (F (D' ∘ y))) := by
  induction d with
  | zero =>
    have he (x : Tup 0 V) : D ∘ x = (0 : Tup 0 X) := Subsingleton.elim _ _
    have he' (x : Tup 0 W) : D' ∘ x = (0 : Tup 0 X) := Subsingleton.elim _ _
    simp only [he,he',Fintype.expect_const,pow_zero,one_mul,le_refl]
  | succ d ih =>
    have tail (u : X) : Slots K univ (fun z : Tup d X => F (Fin.cons u z)) := by
      refine ⟨fun x y he => congrArg (fun z => F (Fin.cons u z))
        (funext fun i => he i (mem_univ _)),fun x i _ => hf.multi.slice u x i,?_⟩
      intro z i _ a v
      simpa only [Fin.cons_update] using hf.smul (Fin.cons u z) i.succ (mem_univ _) a v
    rw [avg_cons,avg_cons (X := W),pow_succ,mul_assoc]
    simp only [comp_cons]
    refine (avg_le (fun x => ih (tail (D x)))).trans ?_
    rw [← mul_expect]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hc _)
    rw [expect_comm,expect_comm (ι := W)]
    rw [mul_expect]
    refine avg_le fun z => ?_
    have hl (u : Tup d X) :
        ∃ L : X →ₗ[K] Y, ∀ v, F (Fin.cons v u) = L v :=
      ⟨hf.lin (mem_univ 0) (Fin.cons 0 u),fun v => by
        change _ = F (update _ _ _)
        rw [Fin.update_cons_zero]⟩
    obtain ⟨L,he⟩ := hl (D' ∘ z)
    simp only [he]
    exact h L

end BGFixed.Side

end

noncomputable section
namespace BGFixed.Side
open Finset Function Module
open scoped BigOperators Matrix
variable {K X I J H : Type} [Field K] [Fintype J] [Fintype X] [AddCommGroup X]
  {d : ℕ} [Fintype H] [AddCommGroup H]

def height (F : Fam X I J K d) : ℝ := 𝔼 a, (Matrix.rank (F a) : ℝ)

def cbr {M : Type} [AddCommGroup M] (F : H → M) (x y : H) : M := F x + F y - F (x+y)

def cost (F : H → Fam X I J K d) : ℝ := ∑ x, ∑ y, height (cbr F x y)

def distR (F G : H → Fam X I J K d) : ℝ :=
  (Fintype.card H : ℝ) * ∑ x, height (F x - G x)

def factor (X : Type) [Fintype X] (d : ℕ) : ℝ := (Fintype.card (Tup d X) : ℝ)^2

omit [AddCommGroup X] in
lemma height_nn (F : Fam X I J K d) : 0 ≤ height F :=
  expect_nonneg fun _ _ => Nat.cast_nonneg _

omit [AddCommGroup X] in
lemma cost_nn (F : H → Fam X I J K d) : 0 ≤ cost F :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => height_nn _

omit [AddCommGroup X] [AddCommGroup H] in
lemma dist_nn (F G : H → Fam X I J K d) : 0 ≤ distR F G :=
  mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => height_nn _)

lemma factor_pos (X : Type) [Fintype X] [Nonempty X] (d : ℕ) : 0 < factor X d := by
  unfold factor
  positivity

variable [DecidableEq X] [Module K X] [Fintype K]

lemma input_bound [Fintype I] (hK : 4 ≤ qF K) (hh : (1 + 4 / qF K)^d ≤ 2)
    {F : Fam X I J K d} (hf : Slots K univ F) :
    ((linz d F).rank : ℝ) ≤ factor X d * (2^(d+1) * height F) := by
  refine (multi_rank hK hf).trans ((mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)).trans ?_)
  have hn : (Fintype.card (Tup d X) : ℝ) ≠ 0 := by positivity
  have hs : ∑ x, ((F x).rank : ℝ) = (Fintype.card (Tup d X) : ℝ) * height F := by
    rw [height,Fintype.expect_eq_sum_div_card,mul_div_cancel₀ _ hn]
  rw [ico_rank,Nat.cast_mul,Nat.cast_sum,hs]
  simp only [factor,Tup,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
  rw [mul_pow,pow_succ]
  exact le_of_eq (by ring)

variable [Fintype I] [DecidableEq I] [DecidableEq J]

lemma input_cob (hK : 4 ≤ qF K) (hh : (1 + 4 / qF K)^d ≤ 2)
    {F : H → Fam X I J K d} (hf : ∀ x, Slots K univ (F x)) :
    defectR (fun x => linz d (F x)) ≤ factor X d * (2^(d+1) * cost F) := by
  simp only [defectR,cost,mul_sum]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  have ht : Slots K univ (cbr F x y) := ((hf x).plus (hf y)).minus (hf (x+y))
  have hu := input_bound hK hh ht
  simpa only [cbr,cob,linz_sub,linz_add] using hu

omit [Fintype K] [Module K X] [Fintype I] [DecidableEq I] [DecidableEq J] in
lemma read_bound {M : Wide X I J K d} (h : Polar d M) :
    factor X d * (𝔼 a, height (take M a)) ≤ M.rank := by
  have hn : (Fintype.card (Tup d X) : ℝ) ≠ 0 := by positivity
  have hr : (∑ a, ∑ u, ((take M a u).rank : ℝ)) ≤ M.rank := by exact_mod_cast h.rank_read
  simp only [height,Fintype.expect_eq_sum_div_card,← sum_div,factor]
  apply le_trans _ hr
  field_simp
  exact le_rfl

end BGFixed.Side

end

noncomputable section
namespace BGFixed.Side
open Finset Function Module
open scoped BigOperators Matrix
variable {K X I J H : Type} [Field K] [Fintype J] [Fintype X] [AddCommGroup X]
  {d : ℕ} [Fintype H] [AddCommGroup H]
variable [DecidableEq X] [Fintype I] [DecidableEq I] [DecidableEq J]

lemma read_cost {G : H → Wide X I J K d} (hg : ∀ x, Polar d (G x)) :
    factor X d * (𝔼 a, cost (fun x => take (G x) a)) ≤ defectR G := by
  simp only [cost,defectR,expect_sum_comm,mul_sum]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  have hp : Polar d (cob G x y) := ((hg x).plus (hg y)).minus (hg (x+y))
  have h := read_bound hp
  have he (a : Tup d X) : take (cob G x y) a = cbr (fun z => take (G z) a) x y := by
    funext u
    simp only [cob,cbr,take_sub,take_add,Pi.sub_apply,Pi.add_apply]
  simp only [he] at h
  exact h

omit [AddCommGroup H] [Fintype I] [DecidableEq I] [DecidableEq J] in
lemma read_dist {F : H → Fam X I J K d} (hf : ∀ x, Multi (F x))
    {G : H → Wide X I J K d} (hg : ∀ x, Polar d (G x)) :
    factor X d * (𝔼 a, distR F (fun x => take (G x) a)) ≤
      (Fintype.card H : ℝ) * ∑ x, Rrank (linz d (F x) - G x) := by
  simp only [distR,← mul_expect,expect_sum_comm]
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  have hp := read_bound ((polar_input (hf x)).minus (hg x))
  have he (a : Tup d X) : take (linz d (F x) - G x) a = F x - take (G x) a := by
    funext u
    rw [take_sub,take_linz,Pi.sub_apply]
  simpa only [he] using hp

lemma pick_anchor {F : H → Fam X I J K d} (hf : ∀ x, Multi (F x))
    {G : H → Wide X I J K d} (hg : ∀ x, Polar d (G x))
    {t : ℝ} (ht : 0 < t)
    (hc : defectR G ≤ 663 * t * defectR (fun x => linz d (F x)))
    (hd : (Fintype.card H : ℝ) * (∑ x, Rrank (linz d (F x) - G x)) ≤
      30 / t^3 * defectR (fun x => linz d (F x))) :
    ∃ a, factor X d * (cost (fun x => take (G x) a) +
      t^4 * distR F (fun x => take (G x) a)) ≤ 693 * t * defectR (fun x => linz d (F x)) := by
  apply (exists_le_of_expect_le univ_nonempty (f := fun a =>
    factor X d * (cost (fun x => take (G x) a) + t^4 * distR F (fun x => take (G x) a)))
      ?_).imp (fun _ h => h.2)
  rw [← mul_expect,expect_add_distrib,← mul_expect,mul_add,mul_left_comm (factor _ _) (t^4)]
  refine (add_le_add ((read_cost hg).trans hc)
    (mul_le_mul_of_nonneg_left ((read_dist hf hg).trans hd) (pow_nonneg ht.le 4))).trans ?_
  field_simp
  exact le_of_eq (by ring)

end BGFixed.Side

end

noncomputable section
namespace BGFixed.Side
open Finset Function Module
open scoped BigOperators Matrix
variable {K X I J H : Type} [Field K] [Fintype J] [Fintype X] [AddCommGroup X]
  {d : ℕ} [Fintype H] [AddCommGroup H]
variable [Fintype I] [DecidableEq I] [DecidableEq J] [DecidableEq X]
  [Module K X] [Fintype K]

lemma field_step (h2 : (2:K) ≠ 0) (hq : 4 ≤ qF K)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (ht : (1 + 4/qF K)^d ≤ 1 + t^4/100)
    (F : H → Fam X I J K d) (hf : ∀ x, Slots K univ (F x))
    (ho : ∀ x, F (-x) = -F x) :
    ∃ G : H → Fam X I J K d, (∀ x, Multi (G x)) ∧ (∀ x, G (-x) = -G x) ∧
      cost G + t^4 * distR F G ≤ 693 * t * (2^(d+1) * cost F) := by
  have he : 0 ≤ t^4 / 100 := by positivity
  let R := blockRules (X := X) (I := I) (J := J) he hq ht
  have hm (x : H) : R.input (linz d (F x)) := ⟨F x,hf x,rfl⟩
  have hw (x : H) : linz d (F (-x)) = - linz d (F x) := by
    rw [ho]
    exact map_neg (linzMap d) _
  obtain ⟨W,hw',hwodd,hd,hc⟩ :=
    odd_correct h2 R (fun x => linz d (F x)) hm hw t ht0 he le_rfl ht1
  have hW : ∀ x, Polar d (W x) := hw'
  obtain ⟨a,ha⟩ := pick_anchor (fun x => (hf x).multi) hW ht0 hc hd
  refine ⟨fun x => take (W x) a,fun x => (hW x).read a,?_,?_⟩
  · intro x
    simp only [hwodd]
    rfl
  · have hh : (1+4/qF K)^d ≤ 2 := ht.trans (by
      linarith only [pow_le_one₀ ht0.le ht1 (n := 4)])
    apply le_of_mul_le_mul_left _ (factor_pos X d)
    refine ha.trans ?_
    rw [mul_left_comm (factor _ _) (693 * t)]
    exact mul_le_mul_of_nonneg_left (input_cob hq hh hf) (by positivity)

end BGFixed.Side

end

noncomputable section
namespace BGFixed.Side
open Finset Function Module
open scoped BigOperators Matrix
variable {K E I J : Type} [Field K] [Field E] [Algebra K E]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {B D V : Type} [Fintype B] [DecidableEq B] [Fintype D] [AddCommGroup V] [Module K V] [Fintype V]
  [Fintype E] {d : ℕ}

omit [Fintype E] [Fintype D] in
lemma rank_mix (s : Finset D) (M : D → Matrix I J E) (a : D → E) :
    ((∑ j ∈ s, a j • M j).rank : ℝ) ≤ ∑ j ∈ s, ((M j).rank : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [sum_insert hj,sum_insert hj]
    refine le_trans (Nat.cast_le.mpr (rank_add_le _ _)) ?_
    rw [Nat.cast_add]
    exact add_le_add (Nat.cast_le.mpr (Submodule.finrank_mono (colSpace_smul_le _ _))) ih

lemma lift_one (b : Basis B K V) (e : Basis D K E) (L : (B → E) →ₗ[E] Matrix I J E) :
    (𝔼 x, ((L x).rank : ℝ)) ≤ (Fintype.card D : ℝ) * 𝔼 x, ((L (liftVec E b x)).rank : ℝ) := by
  classical
  have hs : Surjective (spread b e) := fun y => basis_spans b e y
  rw [← avg_surj (L := (spread b e).toAddMonoidHom) hs]
  have h (x : D → V) : ((L (spread b e x)).rank : ℝ) ≤
      ∑ j, ((L (liftVec E b (x j))).rank : ℝ) := by
    change ((L (∑ j, e j • liftVec E b (x j))).rank : ℝ) ≤ _
    rw [map_sum]
    simp only [map_smul]
    exact rank_mix _ _ _
  refine (avg_le h).trans ?_
  rw [expect_sum_comm]
  have h' (j : D) : (𝔼 x : D → V, ((L (liftVec E b (x j))).rank : ℝ)) =
      𝔼 x : V, ((L (liftVec E b x)).rank : ℝ) :=
    avg_surj (L := (LinearMap.proj j : (D → V) →ₗ[K] V).toAddMonoidHom)
      (fun x => ⟨fun _ => x,rfl⟩) (fun x => ((L (liftVec E b x)).rank : ℝ))
  simp only [h',sum_const,card_univ,nsmul_eq_mul,le_refl]

lemma lift_height (b : Basis B K V) (e : Basis D K E)
    {F : Fam V I J K d} {G : Fam (B → E) I J E d}
    (hg : Slots E univ G)
    (h : ∀ x, G (liftVec E b ∘ x) = (Algebra.linearMap K E).mapMatrix (F x)) :
    height G ≤ (Fintype.card D : ℝ)^d * height F := by
  have hw := avg_grid (fun M : Matrix I J E => (M.rank : ℝ)) id (liftVec E b)
    (Nat.cast_nonneg (Fintype.card D)) (lift_one b e) hg
  refine hw.trans (mul_le_mul_of_nonneg_left (avg_le (fun x => ?_)) (by positivity))
  simp only [h]
  exact Nat.cast_le.mpr (extend_rank E _)

omit [Fintype E] [Module K V] in
lemma lower_one {X : Type} [AddCommGroup X] [Module K X] [Fintype X] (D' : V → X)
    (L : X →ₗ[K] Matrix I J E) :
    (𝔼 v, ((L (D' v)).rank : ℝ)) ≤ 2 * 𝔼 x, ((L x).rank : ℝ) := by
  refine expect_le univ_nonempty fun v _ => ?_
  have h (x : X) : ((L (D' v)).rank : ℝ) ≤
      ((L (D' v + x)).rank : ℝ) + (L x).rank := by
    have hr := rank_sub_le (L (D' v + x)) (L x)
    rw [map_add,add_sub_cancel_right] at hr
    rw [map_add]
    exact_mod_cast hr
  have he : (𝔼 x : X, ((L (D' v + x)).rank : ℝ)) = 𝔼 x : X, ((L x).rank : ℝ) :=
    Fintype.expect_equiv (Equiv.addLeft (D' v)) _ _ (fun _ => rfl)
  have ht := avg_le h
  rw [Fintype.expect_const,expect_add_distrib,he,← two_mul] at ht
  exact ht

end BGFixed.Side

end

noncomputable section
namespace BGFixed.Side
open Finset Function Module
open scoped BigOperators Matrix
variable {K E I J : Type} [Field K] [Field E] [Algebra K E]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {B D V : Type} [Fintype B] [DecidableEq B] [Fintype D] [AddCommGroup V] [Module K V] [Fintype V]
  [Fintype E] {d : ℕ}
variable {H : Type} [Fintype H] [AddCommGroup H]

lemma lift_family (b : Basis B K V) (e : Basis D K E) [Nonempty D]
    (F : H → Fam V I J K d) (hf : ∀ x, Slots K univ (F x)) (ho : ∀ x, F (-x) = -F x) :
    ∃ G : H → Fam (B → E) I J E d, (∀ x, Slots E univ (G x)) ∧
      (∀ x, G (-x) = -G x) ∧
      (∀ x u, G x (liftVec E b ∘ u) = (Algebra.linearMap K E).mapMatrix (F x u)) ∧
      cost G ≤ (Fintype.card D : ℝ)^d * cost F := by
  choose G hg hh using fun x => extend_slots (E := E) b (Algebra.linearMap K E).mapMatrix (hf x)
  refine ⟨G,hg,?_,hh,?_⟩
  · intro x
    funext u
    choose y hy using fun i => basis_spans b e (u i)
    have ha : Slots E univ (G (-x) + G x) := (hg _).plus (hg _)
    have hz (a : Fin d → D) : (G (-x) + G x) (fun i => liftVec E b (y i (a i))) = 0 := by
      simp only [Pi.add_apply,hh _ (fun i => y i (a i)),ho,Pi.neg_apply,map_neg,neg_add_cancel]
    have he := span_zero ha (fun i j => liftVec E b (y i j)) e hz
    rw [show (fun i => ∑ j, e j • liftVec E b (y i j)) = u from funext hy] at he
    exact eq_neg_of_add_eq_zero_left he
  · simp only [cost,mul_sum]
    refine sum_le_sum fun x _ => sum_le_sum fun y _ =>
      lift_height b e ((hg x |>.plus (hg y)).minus (hg (x+y))) ?_
    intro u
    simp only [cbr,Pi.add_apply,Pi.sub_apply,Function.comp_def,hh,map_add,map_sub]

end BGFixed.Side

end

noncomputable section
namespace BGFixed.Side
open Finset Function Module
open scoped BigOperators Matrix
variable {p : ℕ} [Fact p.Prime] {E X I J V H : Type} [Field E] [Algebra (ZMod p) E]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
  [AddCommGroup X] [Module (ZMod p) X] [Fintype X]
  [Fintype E] [Fintype H] [AddCommGroup H] {d : ℕ}

def project (D : V →ₗ[ZMod p] X) (L : E →ₗ[ZMod p] ZMod p) :
    Fam X I J E d →+ Fam V I J (ZMod p) d where
  toFun G x := L.mapMatrix (G (D ∘ x))
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

omit [Fintype X] [Fintype V] [Fintype E] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
lemma project_mult (D : V →ₗ[ZMod p] X) (L : E →ₗ[ZMod p] ZMod p)
    {G : Fam X I J E d} (hg : Multi G) : Multi (project D L G) :=
  ((hg.slots.pre (fun _ => D)).post L.mapMatrix).multi

lemma project_height (D : V →ₗ[ZMod p] X) (L : E →ₗ[ZMod p] ZMod p)
    {G : Fam X I J E d} (hg : Multi G) :
    height (project D L G) ≤ (finrank (ZMod p) E : ℝ) * 2^d * height G := by
  have h := avg_grid (fun M : Matrix I J E => (M.rank : ℝ)) D id
    (show (0:ℝ) ≤ 2 by norm_num) (lower_one (K := ZMod p) D) hg.slots
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  rw [mul_expect]
  refine avg_le fun x => ?_
  change ((L.mapMatrix (G (D ∘ x))).rank : ℝ) ≤ _
  exact_mod_cast restrict_rank L (G (D ∘ x))

lemma project_both (D : V →ₗ[ZMod p] X) (L : E →ₗ[ZMod p] ZMod p)
    {F G : H → Fam X I J E d} (hf : ∀ x, Multi (F x)) (hg : ∀ x, Multi (G x)) {t : ℝ} :
    cost (fun x => project D L (G x)) +
      t^4 * distR (fun x => project D L (F x)) (fun x => project D L (G x)) ≤
    (finrank (ZMod p) E : ℝ) * 2^d * (cost G + t^4 * distR F G) := by
  let c := (finrank (ZMod p) E : ℝ) * 2^d
  rw [mul_add, mul_left_comm _ (t^4)]
  apply add_le_add
  · simp only [cost,cbr,← map_add,← map_sub,mul_sum]
    exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
      project_height D L (((hg x).add (hg y)).sub (hg (x+y)))
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold distR
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← map_sub]
    exact project_height D L ((hf x).sub (hg x))

end BGFixed.Side

end

noncomputable section
namespace BGFixed.Side
open Finset Function Module
open scoped BigOperators Matrix
variable {K X I J H : Type} [Field K] [Fintype J] [Fintype X] [AddCommGroup X]
  {d : ℕ} [Fintype H] [AddCommGroup H]
variable [Fintype I] [DecidableEq I] [DecidableEq J]

omit [AddCommGroup X] in
lemma height_add (M N : Fam X I J K d) : height (M+N) ≤ height M + height N := by
  unfold height
  rw [← expect_add_distrib]
  exact avg_le fun x => by exact_mod_cast rank_add_le (M x) (N x)

omit [AddCommGroup X] in
lemma height_sub (M N : Fam X I J K d) : height (M-N) ≤ height M + height N := by
  unfold height
  rw [← expect_add_distrib]
  exact avg_le fun x => by exact_mod_cast rank_sub_le (M x) (N x)

omit [AddCommGroup X] in
lemma height_smul (c : K) (M : Fam X I J K d) : height (c • M) ≤ height M :=
  avg_le fun x => Nat.cast_le.mpr (Submodule.finrank_mono (colSpace_smul_le c (M x)))

omit [AddCommGroup X] [AddCommGroup H] in
lemma dist_tri (F G L : H → Fam X I J K d) : distR F L ≤ distR F G + distR G L := by
  unfold distR
  rw [← mul_add,← sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (Nat.cast_nonneg _)
  simpa only [sub_add_sub_cancel] using height_add (F x - G x) (G x - L x)

omit [AddCommGroup X] [AddCommGroup H] [DecidableEq I] [DecidableEq J] [Fintype I] in
lemma dist_self (F : H → Fam X I J K d) : distR F F = 0 := by
  simp [distR,height]

lemma zero_cost {F : H → Fam X I J K d} (h : cost F ≤ 0) (x y : H) : F (x+y) = F x + F y := by
  have h0 := le_antisymm h (cost_nn F)
  have ht := (sum_eq_zero_iff_of_nonneg (fun a _ =>
    sum_nonneg (s := univ) fun b _ => height_nn (cbr F a b))).mp h0 x (mem_univ _)
  have hz := (sum_eq_zero_iff_of_nonneg (fun b _ => height_nn (cbr F x b))).mp ht y (mem_univ _)
  rw [height,Fintype.expect_eq_sum_div_card,div_eq_zero_iff] at hz
  have hn : (Fintype.card (Tup d X) : ℝ) ≠ 0 := by positivity
  have hc := hz.resolve_right hn
  suffices hcb : cbr F x y = 0 from (sub_eq_zero.mp hcb).symm
  funext u
  apply (rank_eq_zero_iff _).mp
  exact Nat.cast_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun v _ =>
    Nat.cast_nonneg (α := ℝ) (cbr F x y v).rank)).mp hc u (mem_univ _))

end BGFixed.Side

end

/-! Choosing a single extension and contraction scale for each arity. -/
noncomputable section
namespace BGFixed.Side
open Filter Topology

lemma growth {x : ℝ} (h : 0 ≤ x) (hx : x ≤ 1) (d : ℕ) :
    (1+x)^d ≤ 1 + (2^d-1) * x := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ,pow_succ]
    refine le_trans (mul_le_mul_of_nonneg_right ih (by positivity)) ?_
    have h1 : 1 ≤ (2:ℝ)^d := one_le_pow₀ (by norm_num)
    linarith only [mul_nonneg (sub_nonneg.mpr h1) (mul_nonneg h (sub_nonneg.mpr hx))]

theorem parameters (p d : ℕ) (hp : 5 ≤ p) :
    ∃ (m : ℕ) (t : ℝ), m ≠ 0 ∧ 0 < t ∧ t ≤ 1 ∧ 4 ≤ (p:ℝ)^m ∧
      (1 + 4 / (p:ℝ)^m)^d ≤ 1 + t^4/100 ∧
      (m:ℝ) * 2^d * (693 * t * (2^(d+1) * (m:ℝ)^d)) = 1 / 2 := by
  have hp' : (5:ℝ) ≤ p := by exact_mod_cast hp
  have hp1 : (1:ℝ) < p := by linarith
  let A : ℝ := 1386 * (2:ℝ)^d * 2^(d+1)
  have ha : 1 ≤ A := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num)))
    (one_le_pow₀ (by norm_num))
  have ha0 : 0 < A := lt_of_lt_of_le zero_lt_one ha
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt ((d+1)*4) hp1
  obtain ⟨m,h1,hm⟩ := ((hlim.eventually (gt_mem_nhds
    (show (0:ℝ) < 1 / (400 * 2^d * A^4) by positivity))).and (eventually_ge_atTop 1)).exists
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0:ℝ) < m := zero_lt_one.trans_le hm1
  have hm' : m ≠ 0 := by omega
  let t : ℝ := 1 / (A * (m:ℝ)^(d+1))
  have hq : (4:ℝ) ≤ (p:ℝ)^m := by
    have h := pow_le_pow_right₀ hp1.le hm
    rw [pow_one] at h
    linarith
  have hx : 4 / (p:ℝ)^m ≤ 1 := (div_le_one (by linarith)).mpr hq
  refine ⟨m,t,hm',by unfold t; positivity,?_,hq,?_,?_⟩
  · unfold t
    exact one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (one_le_mul_of_one_le_of_one_le ha (one_le_pow₀ hm1)) |>.trans (by norm_num)
  · refine (growth (by positivity) hx d).trans (add_le_add le_rfl ?_)
    refine le_trans (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (by positivity)) ?_
    change (m:ℝ)^((d+1)*4) / (p:ℝ)^m < 1 / (400 * 2^d * A^4) at h1
    rw [pow_mul] at h1
    unfold t
    have hp0 : 0 < (p:ℝ) := zero_lt_one.trans hp1
    field_simp at h1 ⊢
    linarith only [h1]
  · unfold t A
    simp only [pow_succ]
    field_simp
    ring

end BGFixed.Side

end

noncomputable section
namespace BGFixed.Side
open Finset Function Module
open scoped BigOperators Matrix
variable {p : ℕ} [Fact p.Prime] {I J V H : Type}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
  [Fintype H] [AddCommGroup H] {d : ℕ}

lemma nonzero_two (hp : 5 ≤ p) : (2:ZMod p) ≠ 0 := by
  intro h
  have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  omega

lemma base_step (E : Type) [Field E] [Fintype E] [Algebra (ZMod p) E]
    (hp : 5 ≤ p) (hq : 4 ≤ qF E) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (ht : (1 + 4/qF E)^d ≤ 1 + t^4/100)
    (hscale : (finrank (ZMod p) E : ℝ) * 2^d *
      (693 * t * (2^(d+1) * (finrank (ZMod p) E : ℝ)^d)) = 1 / 2)
    (F : H → Fam V I J (ZMod p) d) (hf : ∀ x, Multi (F x))
    (ho : ∀ x, F (-x) = -F x) :
    ∃ G : H → Fam V I J (ZMod p) d, (∀ x, Multi (G x)) ∧ (∀ x, G (-x) = -G x) ∧
      cost G + t^4 * distR F G ≤ 1 / 2 * cost F := by
  classical
  let b := finBasis (ZMod p) V
  let e := finBasis (ZMod p) E
  have hne : Nonempty (Fin (finrank (ZMod p) E)) := Fin.pos_iff_nonempty.mp finrank_pos
  obtain ⟨A,ha,hao,hae,hac⟩ := lift_family b e F (fun x => (hf x).slots) ho
  rw [Fintype.card_fin] at hac
  have h2 : (2:E) ≠ 0 := by
    intro he
    apply nonzero_two hp
    exact (algebraMap (ZMod p) E).injective (by simpa only [map_ofNat,map_zero] using he)
  obtain ⟨B,hb,hbo,hbc⟩ := field_step h2 hq ht0 ht1 ht A ha hao
  obtain ⟨L,hL⟩ := Module.Projective.exists_dual_eq_one (ZMod p) (one_ne_zero : (1:E) ≠ 0)
  let D := liftVec E b
  have hrepr : (fun x => project D L (A x)) = F := by
    funext x u
    change L.mapMatrix (A x (liftVec E b ∘ u)) = F x u
    rw [hae,map_section hL]
  have h := project_both (t := t) D L (fun x => (ha x).multi) hb
  rw [hrepr] at h
  refine ⟨fun x => project D L (B x),fun x => project_mult D L (hb x),
    fun x => by simp only [hbo,map_neg],h.trans ?_⟩
  have h₁ := hbc.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hac (by positivity)) (by positivity))
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_
  rw [← hscale]
  exact le_of_eq (by ring)

def Improves (p d : ℕ) [Fact p.Prime] (t : ℝ) : Prop :=
  ∀ {I J V H : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [AddCommGroup V] [Module (ZMod p) V] [Fintype V] [Fintype H] [AddCommGroup H]
    (F : H → Fam V I J (ZMod p) d), (∀ x, Multi (F x)) → (∀ x, F (-x) = -F x) →
    ∃ G : H → Fam V I J (ZMod p) d, (∀ x, Multi (G x)) ∧ (∀ x, G (-x) = -G x) ∧
      cost G + t^4 * distR F G ≤ 1 / 2 * cost F

theorem prime_step (p d : ℕ) [Fact p.Prime] (hp : 5 ≤ p) : ∃ t, 0 < t ∧ Improves p d t := by
  obtain ⟨m,t,hm,ht0,ht1,hq,ht,hscale⟩ := parameters p d hp
  let _ := Fintype.ofFinite (GaloisField p m)
  have he : qF (GaloisField p m) = (p:ℝ)^m := by
    rw [qF,← Nat.card_eq_fintype_card,GaloisField.card _ _ hm,Nat.cast_pow]
  rw [← he] at hq ht
  refine ⟨t,ht0,?_⟩
  intro I J V H _ _ _ _ _ _ _ _ _ F hf ho
  apply base_step (GaloisField p m) hp hq ht0 ht1 ht _ F hf ho
  rw [GaloisField.finrank p hm]
  exact hscale

end BGFixed.Side

end

noncomputable section
namespace BGFixed.Side
open Finset Function Module
open scoped BigOperators Matrix
variable {p : ℕ} [Fact p.Prime] {I J V H : Type}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
  [Fintype H] [AddCommGroup H] {d : ℕ}

lemma odd_stable {t : ℝ} (ht : 0 < t) (hi : Improves p d t)
    (F : H → Fam V I J (ZMod p) d) (hf : ∀ x, Multi (F x))
    (ho : ∀ x, F (-x) = -F x) :
    ∃ L : H → Fam V I J (ZMod p) d, (∀ x, Multi (L x)) ∧
      (∀ x y, L (x+y) = L x + L y) ∧ distR F L ≤ (1 / t^4) * cost F := by
  classical
  let S := {G : H → Fam V I J (ZMod p) d // (∀ x, Multi (G x)) ∧ ∀ x, G (-x) = -G x}
  let _ : Nonempty S := ⟨⟨F,hf,ho⟩⟩
  obtain ⟨⟨L,hl,hl'⟩,hmin⟩ := Finite.exists_min (fun x : S => cost x.val + t^4 * distR F x.val)
  obtain ⟨G,hg,hg',hs⟩ := hi L hl hl'
  have h1 : cost L + t^4 * distR F L ≤ cost G + t^4 * distR F G := hmin ⟨G,hg,hg'⟩
  have h2 : cost L + t^4 * distR F L ≤ cost F + t^4 * distR F F := hmin ⟨F,hf,ho⟩
  have hzero : cost L ≤ 0 := by
    have h3 := mul_le_mul_of_nonneg_left (dist_tri F L G) (pow_nonneg ht.le 4)
    linarith only [h1,h3,hs]
  refine ⟨L,hl,zero_cost hzero,?_⟩
  rw [dist_self,mul_zero,add_zero] at h2
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (pow_pos ht 4)]
  linarith only [h2,cost_nn L]

omit [Module (ZMod p) V] in
lemma odd_approx (hp : 5 ≤ p) (F : H → Fam V I J (ZMod p) d) (hf : ∀ x, Multi (F x)) :
    ∃ G : H → Fam V I J (ZMod p) d, (∀ x, Multi (G x)) ∧ (∀ x, G (-x) = -G x) ∧
      distR F G ≤ 2 * cost F ∧ cost G ≤ 2 * cost F := by
  let c : ZMod p := 2⁻¹
  let G (x : H) := c • (F x - F (-x))
  refine ⟨G,?_,?_,?_,?_⟩
  · intro x u i a b
    simpa only [G,Pi.smul_apply,Pi.sub_apply,smul_add] using
      congrArg (c • ·) (((hf x).sub (hf (-x))) u i a b)
  · intro x
    simp only [G,neg_neg,← smul_neg,neg_sub]
  · have h2 : c + c = 1 := by
      rw [← two_mul]
      exact mul_inv_cancel₀ (nonzero_two hp)
    have h (x y : H) : height (F y - G y) ≤ height (cbr F x y) + height (cbr F (x+y) (-y)) := by
      have he : F y - G y = c • (cbr F x y + cbr F (x+y) (-y)) := by
        have hx : cbr F x y + cbr F (x+y) (-y) = F y + F (-y) := by
          simp only [cbr,add_neg_cancel_right]
          abel
        rw [hx,← sub_eq_zero]
        change F y - c • (F y - F (-y)) - c • (F y + F (-y)) = 0
        rw [sub_sub,← smul_add,show (F y - F (-y)) + (F y + F (-y)) = F y + F y by abel,
          smul_add,← add_smul,h2,one_smul,sub_self]
      rw [he]
      exact (height_smul _ _).trans (height_add _ _)
    have he : (∑ x, ∑ y, height (cbr F (x+y) (-y))) = cost F := by
      unfold cost
      rw [sum_comm,sum_comm (f := fun x y => height (cbr F x y))]
      refine Fintype.sum_equiv (Equiv.neg H) _ _ fun y => ?_
      exact Fintype.sum_equiv (Equiv.addRight y) _ _ fun _ => rfl
    have hh := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ => h x y
    simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,he] at hh
    rw [two_mul]
    exact hh
  · have h (x y : H) : height (cbr G x y) ≤ height (cbr F x y) + height (cbr F (-x) (-y)) := by
      have he : cbr G x y = c • (cbr F x y - cbr F (-x) (-y)) := by
        simp only [cbr,G,neg_add,← smul_add,← smul_sub]
        congr 1
        abel
      rw [he]
      exact (height_smul _ _).trans (height_sub _ _)
    have he : (∑ x, ∑ y, height (cbr F (-x) (-y))) = cost F := by
      refine Fintype.sum_equiv (Equiv.neg H) _ _ fun x => ?_
      exact Fintype.sum_equiv (Equiv.neg H) _ _ fun _ => rfl
    have hh := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ => h x y
    simp only [sum_add_distrib,he] at hh
    rw [two_mul]
    exact hh

end BGFixed.Side

end

/-! Matrix stability with any fixed number of additive side variables. -/
noncomputable section
namespace BGFixed.Side
open Finset Function Module
open scoped BigOperators Matrix
variable {p : ℕ} [Fact p.Prime] {I J V H : Type}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
  [Fintype H] [AddCommGroup H] {d : ℕ}

def StableSide (p d : ℕ) [Fact p.Prime] (C : ℝ) : Prop :=
  ∀ {I J V H : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [AddCommGroup V] [Module (ZMod p) V] [Fintype V] [Fintype H] [AddCommGroup H]
    (F : H → Fam V I J (ZMod p) d), (∀ x, Multi (F x)) →
    ∃ L : H → Fam V I J (ZMod p) d, (∀ x, Multi (L x)) ∧
      (∀ x y, L (x+y) = L x + L y) ∧ distR F L ≤ C * cost F

theorem stable_side (p d : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ∃ C, 0 < C ∧ StableSide p d C := by
  obtain ⟨t,ht,hi⟩ := prime_step p d hp
  refine ⟨2 + 2 / t^4, by positivity,?_⟩
  intro I J V H _ _ _ _ _ _ _ _ _ F hf
  obtain ⟨G,hg,ho,hd,hc⟩ := odd_approx hp F hf
  obtain ⟨L,hl,ha,hd'⟩ := odd_stable ht hi G hg ho
  refine ⟨L,hl,ha,(dist_tri F G L).trans ?_⟩
  refine (add_le_add hd (hd'.trans (mul_le_mul_of_nonneg_left hc (by positivity)))).trans ?_
  exact le_of_eq (by ring)

omit [DecidableEq I] [DecidableEq J] [Fintype I] [AddCommGroup V] [Module (ZMod p) V] in
lemma mean_side [Nonempty V] (F G : H → Fam V I J (ZMod p) d)
    {C : ℝ} (h : distR F G ≤ C * cost F) :
    (𝔼 x, 𝔼 u, ((F x u - G x u).rank : ℝ)) ≤
      C * 𝔼 x, 𝔼 y, 𝔼 u, ((F x u + F y u - F (x+y) u).rank : ℝ) := by
  change (𝔼 x, height (F x - G x)) ≤ C * 𝔼 x, 𝔼 y, height (cbr F x y)
  simp only [Fintype.expect_eq_sum_div_card,← sum_div]
  have hp : 0 < (Fintype.card H:ℝ) := by positivity
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right hp, ← mul_div_assoc, le_div_iff₀ hp, mul_comm]
  exact h

end BGFixed.Side

end
