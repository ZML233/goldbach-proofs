import Conjectures.Goldbach.ChenG3SwitchedUpper6633800.Sieve
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Tree

/- SPDX-License-Identifier: Apache-2.0
Odd stopping ranks and the finite projective volume certificate.
-/

section

/-
The disjoint-volume estimate adapts Goldbach-Proofs contributors,
BuchstabD1aMultibandL2c/Switch/{Pyramid,Volume,Start,Tree}.lean at 3cb47ec6d.
Use the verified projective fee only for the geometric integration.
The stopping condition and the allowed region are independent of that fee.
-/
section
open Finset MeasureTheory
open scoped ENNReal Classical
open private EXBrick.SW613.Cones.tileUnion EXBrick.SW613.Cones.piece_cost from
  Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Start
noncomputable section
namespace EXBrick.Motion.Charts
open EXBrick.SW613 EXBrick.SW613.Star EXBrick.SW613.Slots EXBrick.SW613.Volume
open EXBrick.SW613.Pyramid EXBrick.SW613.High
open EXBrick.SW613.Cones (Piece Row Hull)

structure Raw (P : Finset ℕ) (x w : ℕ → ℝ) (f : Finset ℕ → ℝ) (s : Finset ℕ) : Prop where
  sub : s ⊆ P
  ne : s.Nonempty
  low : ∀ i ∈ s, 0.01 ≤ x i
  ordered : ∀ p ∈ s, ∀ q ∈ s, p ≤ q → x p ≤ x q
  gap_nonneg : 0 ≤ EXBrick.SW613.Star.gap x s (s.min' ne)
  cost : f s ≤ (∏ q ∈ s, w q) * fee (x (s.min' ne)) (EXBrick.SW613.Star.gap x s (s.min' ne))

variable {n : ℕ} {P s : Finset ℕ} {x w : ℕ → ℝ} {f : Finset ℕ → ℝ}

theorem Raw.height_nonnegative (hs : Raw P x w f s) : 0 ≤ height x s := by
  have hx (i : ℕ) (hi : i ∈ s) : 0 < x i :=
    lt_of_lt_of_le (by norm_num) (hs.low i hi)
  rw [height,dite_eq_left hs.ne]
  exact div_nonneg (fee_nonneg (hx _ (min'_mem _ _)) hs.gap_nonneg)
    (prod_pos hx).le

theorem Raw.cost_height (hs : Raw P x w f s) :
    f s ≤ height x s * ∏ i ∈ s, (w i * x i) := by
  have hx : 0 < ∏ i ∈ s, x i := prod_pos fun i hi =>
    lt_of_lt_of_le (by norm_num) (hs.low i hi)
  rw [height,dite_eq_left hs.ne,prod_mul_distrib,mul_left_comm,div_mul_cancel₀ _ hx.ne']
  exact hs.cost

theorem Raw.scale_pos (hs : Raw P x w f s) : 0 < scale x s := by
  have hx (i : ℕ) (hi : i ∈ s) : 0 < x i :=
    lt_of_lt_of_le (by norm_num) (hs.low i hi)
  rw [scale,dite_eq_left hs.ne]
  exact mul_pos (pow_pos (hx _ (min'_mem _ _)) _) (prod_pos hx)


abbrev Zone (n : ℕ) := (Fin n → ℝ) → Prop

def Covers (Y : Zone n) (rs : List Row) (W : ℕ) : Prop :=
  ∃ L : List (Piece n), (∀ p ∈ L, p.Valid) ∧ (L.map Piece.cost).sum ≤ W ∧
    ∀ u X : Fin n → ℝ, Y u → StrictMono X →
      (∀ i, X i ≤ 1000000*u i ∧ 1000000*u i ≤ X i+0.0001) →
      (∀ r ∈ rs, 0 ≤ r.eval (fun i => 1000000*u i)) →
      ∃ p ∈ L, Hull (fun i => Cones.point n (p.ps i)) X

variable {Y : Zone n} {rs : List Row} {W : ℕ}

def Below (Y : Zone n) (rs : List Row) (L : List (Piece n)) : Prop :=
  ∀ u X : Fin n → ℝ, Y u → StrictMono X →
    (∀ i, X i ≤ 1000000*u i ∧ 1000000*u i ≤ X i+0.0001) →
    (∀ r ∈ rs, 0 ≤ r.eval (fun i => 1000000*u i)) →
    ∃ p ∈ L, Hull (fun i => Cones.point n (p.ps i)) X

def Inside (Y : Zone n) (rs : List Row) (u : Fin n → ℝ) : Prop :=
  Y u ∧ ∀ r ∈ rs, 0 ≤ r.eval (fun i => 1000000*u i)

theorem under_tile {L : List (Piece n)} (hlc : Below Y rs L) {l : ℕ → ℝ} {g : ℝ} (hs : Raw P x w f s)
    (hc : s.card = n) (hu : ∀ i ∈ P, x i ≤ 0.204318)
    (hi : Inside Y rs (fun i => x (s.orderEmbOfFin hc i)))
    (hl : Slots (P.filter (fun i => 0.01 ≤ x i)) x (fun i => w i * x i) l (1/10^10))
    (hgp : 0 < g) (he : g^(n+2) = scale x s) :
    atom l (fun i => w i * x i) s hc (height x s) g ⊆ EXBrick.SW613.Cones.tileUnion L := by
  intro z hz
  let e := s.orderEmbOfFin hc
  let u := fun i => x (e i)
  let t := x (s.min' hs.ne)
  have hm (i : Fin n) : e i ∈ s := s.orderEmbOfFin_mem hc i
  have hmap : univ.map e.toEmbedding = s := s.map_orderEmbOfFin_univ hc
  have hsum : ∑ i ∈ s, x i = ∑ i, u i := by
    conv_lhs => rw [← hmap,sum_map]
    rfl
  have hp : ∏ i ∈ s, x i = ∏ i, u i := by
    conv_lhs => rw [← hmap,prod_map]
    rfl
  have hg : EXBrick.SW613.Star.gap x s (s.min' hs.ne) = 0.613 - (∑ i, u i) - 2*t := by
    rw [EXBrick.SW613.Star.gap,hsum]
  have hsub : s ⊆ P.filter (fun i => 0.01 ≤ x i) :=
    fun i hi => mem_filter.mpr ⟨hs.sub hi,hs.low i hi⟩
  have hz' := atom_project hz
  obtain ⟨h₁,h₂⟩ := prism_bounds hsub hs.ordered hl hz'
  let r := z (pole n)
  let X := fun i : Fin n => 1000000 * (z i.succ.succ / r)
  have hr : 0 < r := hz.1
  have hX (i : Fin n) : X i ≤ 1000000*u i ∧ 1000000*u i ≤ X i+0.0001 := by
    have hv : z i.succ.succ / r + 1/10^10 ∈ Set.Ioc (u i) (u i+1/10^10) := h₂ i
    unfold X
    constructor <;> linarith only [hv.1,hv.2]
  have hX' : StrictMono X := by
    intro i j hij
    have hv : z i.succ.succ / r + 1/10^10 < z j.succ.succ / r + 1/10^10 := h₁ hij
    unfold X
    linarith only [hv]
  have he' : g^(n+2) = t^2 * ∏ i, u i := by
    rw [he,scale,dite_eq_left hs.ne,hp]
  have hh := prism_height hz'
  change z 0 / r ∈ Set.Ioc 0 (height x s * g^(n+2)) at hh
  have hz₀ : 0 < z 0 := (div_pos_iff_of_pos_right hr).mp hh.1
  have hz₁ : z 0 ≤ r * (fee t (0.613 - (∑ i, u i) - 2*t) * t^2) := by
    have hx : 0 < ∏ i, u i := prod_pos fun i _ =>
      lt_of_lt_of_le (by norm_num) (hs.low _ (hm i))
    have h := (div_le_iff₀ hr).mp hh.2
    rw [height,dite_eq_left hs.ne,hg,hp,he'] at h
    refine h.trans_eq ?_
    change fee t _ / _ * _ * r = _
    field_simp
  have hb : r^(n+2) * (t^2 * ∏ i, u i) ≤ 1 := by
    rw [← he',← mul_pow]
    exact pow_le_one₀ (mul_pos hr hgp).le hz.2.1
  obtain ⟨p,hp',hh'⟩ := hlc u X hi.1 hX' hX hi.2
  refine ⟨p,hp',u,X,t,z 0,r,fun i => ⟨hs.low _ (hm i),hu _ (hs.sub (hm i))⟩,
    ?_,hg ▸ hs.gap_nonneg,hX,hr,hz₀,hz₁,hb,?_,hh'⟩
  · intro i hi₀
    obtain ⟨i,h⟩ := i
    change i = 0 at hi₀
    subst i
    exact congrArg x (orderEmbOfFin_zero hc h)
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      simp only [point,X,Fin.cons_succ]
      field_simp

theorem raw_bound {L : List (Piece n)} (hlc : Below Y rs L) (μ : Measure ℝ) [SigmaFinite μ]
    (hμ : ∀ a b : ℝ, μ (Set.Ioc a b) = ENNReal.ofReal (b-a))
    (hj : Jacobian μ (n+2)) (Fs : Finset (Finset ℕ)) (hw : ∀ i ∈ P, 0 ≤ w i)
    (hu : ∀ i ∈ P, x i ≤ 0.204318)
    (hm : ∀ a b : ℝ, 0.01 ≤ a → a ≤ b → b ≤ 1 →
      (∑ i ∈ P with a ≤ x i ∧ x i ≤ b, w i * x i) ≤ b-a+1/10^10)
    (hs : ∀ s ∈ Fs, Raw P x w f s) (hc : ∀ s ∈ Fs, s.card = n)
    (hi : ∀ s, ∀ hs : s ∈ Fs, Inside Y rs (fun i => x (s.orderEmbOfFin (hc s hs) i))) :
    ENNReal.ofReal (∑ s ∈ Fs, f s) ≤ ((n+2:ℕ):ℝ≥0∞) * product μ (n+2) (EXBrick.SW613.Cones.tileUnion L) := by
  let Q := P.filter (fun i => 0.01 ≤ x i)
  let m := fun i => w i * x i
  have hn (i : ℕ) (hi : i ∈ Q) : 0 ≤ m i := mul_nonneg (hw i (mem_filter.mp hi).1)
    ((show (0:ℝ) ≤ 0.01 by norm_num).trans (mem_filter.mp hi).2)
  have hmass (p : ℕ) (hp : p ∈ Q) (q : ℕ) (hq : q ∈ Q) (hpq : x p ≤ x q) :
      (∑ i ∈ Q with x p ≤ x i ∧ x i ≤ x q, m i) ≤ x q-x p+1/10^10 := by
    have h₀ := (mem_filter.mp hp).2
    have h₁ := hu q (mem_filter.mp hq).1
    have he : Q.filter (fun i => x p ≤ x i ∧ x i ≤ x q) =
        P.filter (fun i => x p ≤ x i ∧ x i ≤ x q) := by
      ext i
      simp only [Q,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h₀.trans h.2.1⟩,h.2⟩⟩
    rw [he]
    exact hm _ _ h₀ hpq (by linarith only [h₁])
  obtain ⟨l,hl⟩ := EXBrick.SW613.Slots.assign hn hmass
  have hsub (s : Finset ℕ) (h : s ∈ Fs) : s ⊆ Q := fun i hi =>
    mem_filter.mpr ⟨(hs s h).sub hi,(hs s h).low i hi⟩
  have hH (s : Finset ℕ) (h : s ∈ Fs) := (hs s h).height_nonnegative
  have hroot (s : Finset ℕ) : ∃ g : ℝ, 0 < g ∧ (s ∈ Fs → g^(n+2) = scale x s) := by
    by_cases h : s ∈ Fs
    · obtain ⟨g,hg,he⟩ := root_exists (Raw.scale_pos (hs s h)) (show 0 < n+2 by omega)
      exact ⟨g,hg,fun _ => he⟩
    exact ⟨1,zero_lt_one,fun hs => (h hs).elim⟩
  choose g hg he using hroot
  have hμ' : μ (Set.Ioc 0 1) = 1 := by rw [hμ,sub_zero,ENNReal.ofReal_one]
  exact (ENNReal.ofReal_le_ofReal (sum_le_sum (fun s h => (hs s h).cost_height))).trans
    (sum_atom μ hμ' hj Fs (height x) g hn hl hc hsub hH (fun s _ => hg s)
      _ (fun s h => under_tile hlc (hs s h) (hc s h) hu (hi s h) hl (hg s) (he s h)))


theorem priced (hn : 0 < n) (h : Covers Y rs W) (Fs : Finset (Finset ℕ))
    (hm : Wang2.Tail.Measure P x w 0.195) (hs : ∀ s ∈ Fs, Raw P x w f s)
    (hc : ∀ s ∈ Fs, s.card = n)
    (hi : ∀ s, ∀ hs : s ∈ Fs, Inside Y rs (fun i => x (s.orderEmbOfFin (hc s hs) i))) :
    (∑ s ∈ Fs, f s) ≤ (W:ℝ)/10^18 := by
  obtain ⟨L,hl,hcst,hcov⟩ := h
  have he := raw_bound (Y:=Y) (rs:=rs) (L:=L) hcov volume
    (fun _ _ => Real.volume_Ioc) (jacobian_volume _) Fs hm.nn
    (fun i hi => (hm.cap i hi).trans (by norm_num)) hm.moment hs hc hi
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  refine he.trans ((EXBrick.SW613.Cones.piece_cost hn L hl).trans (ENNReal.ofReal_le_ofReal ?_))
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcst) (by positivity)

end EXBrick.Motion.Charts
end
end

end

section

/-
The cone rules use the packed row, board and flag representation of
Goldbach-Proofs, BuchstabD1aMultibandL2c/Switch/Tree.lean at 3cb47ec6d.
Rows tested for feasibility concern the actual labels. The integer
polytope billed at a leaf also contains the displaced prime slots.
-/
section
open Finset
open scoped Classical
noncomputable section
namespace EXBrick.Motion.Charts
open EXBrick.SW613.Packed EXBrick.SW613.Cones

variable {n W V : ℕ} {rs : List Row} {Y : Zone n}

def faces (n : ℕ) : List Row :=
  (List.range (n-1)).map fun i => ⟨B^(i+2),B^(i+1)⟩

theorem faces_ok {X : Fin n → ℝ} (h : StrictMono X) {r : Row} (hr : r ∈ faces n) :
    0 ≤ r.eval X := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  have h₀ : i < n-1 := List.mem_range.mp hi
  let a := (⟨i,by omega⟩ : Fin n)
  let b := (⟨i+1,by omega⟩ : Fin n)
  have he (c : Fin n) (x : ℕ) (hx : x = c.val) :
      ∑ j : Fin n, (d B (B^(x+1)) (j.val+1) : ℝ) * X j = X c := by
    subst x
    rw [sum_eq_single c]
    · simp [digit_pow]
    · intro j _ hj
      have hj' : c.val ≠ j.val := fun e => hj (Fin.ext e.symm)
      simp [digit_pow,Ne.symm hj']
    · simp
  rw [Row.eval,show (i+2) = i+1+1 from rfl]
  simp only [Row.coeff,sub_mul,sum_sub_distrib,he b (i+1) rfl,he a i rfl]
  simp only [digit_pow,
    show 0 ≠ i+1 from by omega,show 0 ≠ i+1+1 from by omega,ite_false,Nat.cast_zero,
    sub_zero,zero_add]
  exact sub_nonneg.mpr (h.monotone (show a ≤ b from Nat.le_succ i))

def mild (n : ℕ) (r : Row) : Bool :=
  decide (r.pos % B + 1 < B) && maskOK 72 8 n (r.pos / B)

def pad (r : Row) : Row := if r.pos < B then r else ⟨r.pos+1,r.neg⟩

private theorem pad_add (r : Row) (h : r.pos % B + 1 < B) (X : Fin n → ℝ) :
    (Row.mk (r.pos+1) r.neg).eval X = r.eval X + 1 := by
  have hd : (r.pos+1) / B = r.pos / B := by
    unfold B at h ⊢
    norm_num at h ⊢
    omega
  have hm : (r.pos+1) % B = r.pos % B + 1 := by
    have g := Nat.mod_add_div (r.pos+1) B
    rw [hd] at g
    have := Nat.mod_add_div r.pos B
    omega
  have e : d B (r.pos+1) 0 = d B r.pos 0 + 1 := by simpa [d] using hm
  simp only [Row.eval,Row.coeff,d_succ,hd,e,Nat.cast_add,Nat.cast_one]
  ring

private theorem pad_ok (hn : n ≤ 7) {r : Row} (h : mild n r = true)
    {u X : Fin n → ℝ} (hu : ∀ i, X i ≤ 1000000*u i ∧ 1000000*u i ≤ X i+0.0001)
    (he : 0 ≤ r.eval (fun i => 1000000*u i)) : 0 ≤ (pad r).eval X := by
  obtain ⟨hc,hm⟩ := Bool.and_eq_true_iff.mp h
  by_cases ha : r.pos < B
  · rw [pad,ite_eq_left ha]
    refine he.trans (add_le_add le_rfl (sum_le_sum fun i _ => ?_))
    have hh : r.coeff (i.val+1) ≤ 0 := by
      rw [Row.coeff,d_succ,Nat.div_eq_of_lt ha]
      simp [d]
    exact mul_le_mul_of_nonpos_left (hu i).1 hh
  rw [pad,ite_eq_right ha,pad_add r (of_decide_eq_true hc)]
  have hh := sum_le_sum (s:=univ) (fun (i : Fin n) _ =>
    show r.coeff (i.val+1) * (1000000*u i) ≤ r.coeff (i.val+1) * X i + 0.1 by
      have h₀ := mask_le (by decide : 8 ≤ 72) hm i.isLt
      have hh : r.coeff (i.val+1) ≤ 255 := by
        rw [Row.coeff,d_succ]
        refine (sub_le_self _ (Nat.cast_nonneg _)).trans ?_
        exact_mod_cast (show d B (r.pos / B) i.val ≤ 255 from h₀)
      linarith only [mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr (hu i).1),(hu i).2])
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at hh
  have hn' : (n:ℝ) ≤ 7 := by exact_mod_cast hn
  unfold Row.eval at *
  linarith only [he,hh,hn']

def paid (n : ℕ) (rs : List Row) (a : ℕ) (c : BoardCode) (p : Program) : Option ℕ :=
  if n ≤ 7 ∧ rs.all (mild n) = true then payable n (faces n ++ rs.map pad) a c p else none

theorem paid_sound {a : ℕ} {c : BoardCode} {p : Program}
    (h : paid n rs a c p = some W) : Covers Y rs W := by
  unfold paid at h
  split at h
  · rename_i h₀
    unfold payable at h
    dsimp only at h
    split at h
    · rename_i hcheck
      obtain ⟨L,hl,hcost,hc⟩ := amount_sound (Board.valid_of_check hcheck) h
      refine ⟨L,hl,hcost,fun u X _ hX hu hr => hc X fun i hi => ?_⟩
      apply selected_nonneg _ (decode_rows hi)
      intro r hj
      rcases List.mem_append.mp hj with h|h
      · exact faces_ok hX h
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
      exact pad_ok h₀.1 (List.all_eq_true.mp h₀.2 _ hs) hu (hr _ hs)
    contradiction
  contradiction

theorem Covers.split {r : Row} (a : Covers Y (r::rs) W)
    (b : Covers Y (r.flip::rs) V) : Covers Y rs (W+V) := by
  obtain ⟨L,hL,h₁,hl⟩ := a
  obtain ⟨R,hR,h₂,hr⟩ := b
  refine ⟨L++R,fun u hu => (List.mem_append.mp hu).elim (hL u) (hR u),?_,?_⟩
  · rw [List.map_append,List.sum_append]
    exact Nat.add_le_add h₁ h₂
  intro u X hy hx hu hs
  rcases le_total 0 (r.eval (fun i => 1000000*u i)) with he|he
  · obtain ⟨p,hp,hx⟩ := hl u X hy hx hu (List.forall_mem_cons.mpr ⟨he,hs⟩)
    exact ⟨p,List.mem_append.mpr (.inl hp),hx⟩
  have he' : 0 ≤ r.flip.eval (fun i => 1000000*u i) := by rw [flip_eval];exact neg_nonneg.mpr he
  obtain ⟨p,hp,hx⟩ := hr u X hy hx hu (List.forall_mem_cons.mpr ⟨he',hs⟩)
  exact ⟨p,List.mem_append.mpr (.inr hp),hx⟩

end EXBrick.Motion.Charts
end
end

end

section

/-
Certificate composition follows Goldbach-Proofs, BuchstabD1aMultibandL2c
Switch/{Tree,FitData}.lean at 3cb47ec6d. The terminal tests are given
separately for each of the three stopping regions.
-/
section
noncomputable section
namespace EXBrick.Motion.Charts
open EXBrick.SW613.Cones

variable {n : ℕ} {rs : List Row} {Y : Zone n} {W : ℕ}

def Blocks (Y : Zone n) (q : List Row) : Prop :=
  ∀ u : Fin n → ℝ, Y u → (∀ r ∈ q, 0 ≤ r.eval (fun i => 1000000*u i)) → False

def Rules (Y : Zone n) (g : ℕ → List Row) : Prop := ∀ i, Blocks Y (g i)

def terms : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | k+1, z => (z &&& 63, (z >>> 6) &&& 65535) :: terms k (z >>> 22)

def span (z : ℕ) := (z >>> 16) &&& 7

def witness (z : ℕ) : Mix := ⟨z &&& 65535,terms (span z) (z >>> 19)⟩

def compareRows (n : ℕ) (rs : List Row) : List Row → ℕ → Bool
  | [],_ => true
  | r::l,z => (witness z).proves n rs.length (fun i => rs[i]?.getD unitRow) r &&
      compareRows n rs l (z >>> (19 + 22 * span z))

theorem compareRows_sound {l : List Row} {z : ℕ} {X : Fin n → ℝ}
    (h : compareRows n rs l z = true) (hs : ∀ r ∈ rs, 0 ≤ r.eval X) :
    ∀ r ∈ l, 0 ≤ r.eval X := by
  induction l generalizing z with
  | nil => simp
  | cons r l ih =>
    obtain ⟨hr,hl⟩ := Bool.and_eq_true_iff.mp h
    refine List.forall_mem_cons.mpr ⟨Mix.proves_sound hr ?_,ih hl⟩
    intro i hi
    rw [List.getElem?_eq_getElem hi]
    exact hs _ (List.getElem_mem hi)

theorem avoid {q : List Row} {z : ℕ} (ha : Blocks Y q)
    (h : compareRows n rs q z = true) : Covers Y rs 0 := by
  exact ⟨[],by simp,by simp,fun u _ hy _ _ hr => (ha u hy (compareRows_sound h hr)).elim⟩

inductive Certificate where
  | region (a : ℕ) (c : BoardCode) (p : Program)
  | discardCell (i z : ℕ)
  | divide (r : Row) (l t : Certificate)

def tally (n : ℕ) (g : ℕ → List Row) : Certificate → List Row → Option ℕ
  | .region a c p,rs => paid n rs a c p
  | .discardCell i z,rs => if compareRows n rs (g i) z then some 0 else none
  | .divide r l t,rs => merge (tally n g l (r::rs)) (tally n g t (r.flip::rs))

theorem covers_of_tally {t : Certificate} {g : ℕ → List Row} (hg : Rules Y g)
    (h : tally n g t rs = some W) : Covers Y rs W := by
  induction t generalizing rs W with
  | region => exact paid_sound h
  | discardCell i z =>
    rw [tally] at h
    split at h
    · rename_i hc
      cases h
      exact avoid (hg i) hc
    contradiction
  | divide r l t hl ht =>
    rw [tally] at h
    cases a : tally n g l (r::rs) <;> cases b : tally n g t (r.flip::rs) <;>
      rw [a,b,merge] at h <;> cases h
    exact (hl a).split (ht b)

theorem Covers.raise {W' : ℕ} (h : Covers Y rs W) (h' : W ≤ W') : Covers Y rs W' := by
  obtain ⟨l,hl,hc,hb⟩ := h
  exact ⟨l,hl,hc.trans h',hb⟩

end EXBrick.Motion.Charts
end
end

end

section

/-
Adapted from Goldbach-Proofs, BuchstabD1aMultibandL2c/Switch/
BoardData.lean and Tree.lean at 3cb47ec6d. Field widths are specified
per board. Every entry after decompression is checked by Board.check.
-/
noncomputable section
namespace EXBrick.Motion.Charts.Dense
open SW613.Cones SW613.Cones.BoardStream

def board (n : ℕ) (rs : List Row) (code : BoardCode) : Board :=
  let ps := code.1
  let v := ps &&& 4095
  let num := bits ps 12 6
  let den := bits ps 18 6
  let slotSize := bits ps 24 6
  let b := bits ps 30 6
  let w := 41 + slotSize + n*num + den
  let recd := fun i => bits ps (36+w*i) w
  let slot := fun i => bits (recd i) 0 slotSize
  let baseAt := fun i => code.2.2.1 >>> ((slot i-1)*(b + b*n*(n+3)/2))
  { m := rs.length
    v := v
    row := fun j => rs[j]?.getD ⟨0,0⟩
    p := fun i => expand num n (recd i >>> (41+slotSize))
    root := fun i => bits (recd i) slotSize 41
    index := fun i => if slot i = 0 then 1 else bits (baseAt i) 0 b
    cols := fun i j =>
      expand b (j+1) (bits (baseAt i) (b+b*j*(j+3)/2) (b*(j+2))) <<< (72*(n-(j+1)))
    inc := fun r => bits code.2.1 (r*v) v }

def pairs (b : ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | k+1,z =>
    let a := bits z 5 b
    if a = 0 then [] else (z &&& 31,a) :: pairs b k (z >>> (b+5))

def readMix (n b z : ℕ) : Mix := ⟨bits z 0 b,pairs b n (z >>> b)⟩

def bounded (n : ℕ) (code : BoardCode) : ℕ → Mix :=
  let t := code.2.2.2
  let b := bits t 10 6
  fun i => readMix n b (t >>> (16+(b+(5+b)*n)*i))

def forbidden (n m : ℕ) (code : BoardCode) : List (ℕ × Mix) :=
  let t := code.2.2.2
  let b := bits t 10 6
  let w := b+(5+b)*n
  (List.range (t &&& 1023)).map fun i =>
    let z := t >>> (16+(n+1)*w+(m+w)*i)
    (bits z 0 m,readMix n b (z >>> m))

def checkCost (n : ℕ) (rs : List Row) (x : ℕ) (d : BoardCode) (p : Program) : Option ℕ :=
  let R := selectRows rs x
  let P := board n R d
  if P.check n (bounded n d) (forbidden n R.length d)
  then amount P p n else none

theorem rows {n : ℕ} {rs : List Row} {code : BoardCode} {j : ℕ}
    (hj : j ∈ (board n rs code).ids) :
    (board n rs code).row j ∈ rs := by
  have h : j < rs.length := Finset.mem_range.mp hj
  change rs[j]?.getD ⟨0,0⟩ ∈ rs
  rw [List.getElem?_eq_getElem h]
  exact List.getElem_mem h

variable {n W : ℕ} {rs : List Row} {Y : Zone n}

def paid (n : ℕ) (rs : List Row) (a : ℕ) (c : BoardCode) (p : Program) : Option ℕ :=
  if n ≤ 7 ∧ rs.all (mild n) = true then checkCost n (faces n ++ rs.map pad) a c p else none

theorem paid_sound {a : ℕ} {c : BoardCode} {p : Program}
    (h : paid n rs a c p = some W) : Covers Y rs W := by
  unfold paid at h
  split at h
  · rename_i h₀
    unfold checkCost at h
    dsimp only at h
    split at h
    · rename_i hcheck
      obtain ⟨L,hl,hcost,hc⟩ := amount_sound (Board.valid_of_check hcheck) h
      refine ⟨L,hl,hcost,fun u X _ hX hu hr => hc X fun i hi => ?_⟩
      apply selected_nonneg _ (rows hi)
      intro r hj
      rcases List.mem_append.mp hj with h|h
      · exact faces_ok hX h
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
      exact EXBrick.Motion.Charts.pad_ok h₀.1 (List.all_eq_true.mp h₀.2 _ hs) hu (hr _ hs)
    contradiction
  contradiction

def tally (n : ℕ) (g : ℕ → List Row) : Certificate → List Row → Option ℕ
  | .region a c p,rs => paid n rs a c p
  | .discardCell i z,rs => if compareRows n rs (g i) z then some 0 else none
  | .divide r l t,rs => merge (tally n g l (r::rs)) (tally n g t (r.flip::rs))

theorem covers_of_tally {t : Certificate} {g : ℕ → List Row} (hg : Rules Y g)
    (h : tally n g t rs = some W) : Covers Y rs W := by
  induction t generalizing rs W with
  | region => exact paid_sound h
  | discardCell i z =>
    rw [tally] at h
    split at h
    · rename_i hc
      cases h
      exact avoid (hg i) hc
    contradiction
  | divide r l t hl ht =>
    rw [tally] at h
    cases a : tally n g l (r::rs) <;> cases b : tally n g t (r.flip::rs) <;>
      rw [a,b,merge] at h <;> cases h
    exact (hl a).split (ht b)

end EXBrick.Motion.Charts.Dense
end

end

section

/-
Build rows in millionths using the digit identities in Goldbach-Proofs,
BuchstabD1aMultibandL2c/Switch/Packed.lean at 3cb47ec6d.
A bound on the coefficient sum rules out all carries.
-/
open Finset
noncomputable section
namespace EXBrick.Motion.Charts
open SW613.Cones SW613.Packed

def scaleUp {n : ℕ} (u : Fin n → ℝ) := fun i => 1000000*u i

def Holds {n : ℕ} (u : Fin n → ℝ) (l : List Row) : Prop :=
  ∀ r ∈ l, 0 ≤ r.eval (scaleUp u)

structure Form (n : ℕ) where
  bits : ℕ
  cap : ℕ
  val : (Fin n → ℝ) → ℝ
  digit : cap < B → ∀ i < n+1, d B bits i ≤ cap
  correct : cap < B → ∀ u, (Row.mk bits 0).eval (scaleUp u) = 1000000 * val u

namespace Form
variable {n : ℕ} {u : Fin n → ℝ}

def lit (k : ℕ) : Form n where
  bits := k
  cap := k
  val := fun _ => (k:ℝ)/1000000
  digit h i _ := by
    cases i with
    | zero => simp [d,Nat.mod_eq_of_lt h]
    | succ i => rw [d_succ,Nat.div_eq_of_lt h];simp [d]
  correct h u := by
    have hz (i : ℕ) : d B k (i+1) = 0 := by rw [d_succ,Nat.div_eq_of_lt h];simp [d]
    have hz' (i : ℕ) : d B 0 i = 0 := by simp [d]
    simp only [Row.eval,Row.coeff,hz,hz',Nat.cast_zero,sub_zero,zero_mul,sum_const_zero,add_zero,
      show d B k 0 = k by simp [d,Nat.mod_eq_of_lt h]]
    ring

def axis (i : Fin n) : Form n where
  bits := B^(i.val+1)
  cap := 1
  val := fun u => u i
  digit _ j _ := by rw [digit_pow];split <;> decide
  correct _ u := by
    have hz' (j : ℕ) : d B 0 j = 0 := by simp [d]
    rw [Row.eval,sum_eq_single i]
    · simp [Row.coeff,digit_pow,hz',scaleUp]
    · intro j _ hj
      have hj' : i.val ≠ j.val := fun e => hj (Fin.ext e.symm)
      simp [Row.coeff,digit_pow,Ne.symm hj',hz']
    · simp

private theorem sum_digits {a b : Form n} (h : a.cap+b.cap < B) (i : ℕ) (hi : i < n+1) :
    d B (a.bits+b.bits) i = d B a.bits i + d B b.bits i := by
  let l := [(a.bits,1),(b.bits,1)]
  have hd (j : ℕ) : lin B l j = d B a.bits j + d B b.bits j := by simp [lin,l]
  have hs (j : ℕ) (hj : j < n+1) : lin B l j < B := by
    rw [hd]
    exact lt_of_le_of_lt (Nat.add_le_add (a.digit (by omega) j hj) (b.digit (by omega) j hj)) h
  simpa only [show tot l = a.bits+b.bits by simp [l,tot],hd] using digit_tot hs hi

def plus (a b : Form n) : Form n where
  bits := a.bits+b.bits
  cap := a.cap+b.cap
  val := fun u => a.val u + b.val u
  digit h i hi := by
    rw [sum_digits h i hi]
    exact Nat.add_le_add (a.digit (by omega) i hi) (b.digit (by omega) i hi)
  correct h u := by
    have hc (i : ℕ) (hi : i < n+1) : (Row.mk (a.bits+b.bits) 0).coeff i =
        (Row.mk a.bits 0).coeff i + (Row.mk b.bits 0).coeff i := by
      simp only [Row.coeff,sum_digits h i hi,Nat.cast_add,show d B 0 i = 0 by simp [d],
        Nat.cast_zero,sub_zero]
    rw [mul_add,← a.correct (by omega) u,← b.correct (by omega) u]
    simp only [Row.eval,hc 0 (Nat.succ_pos n),fun i : Fin n => hc (i.val+1)
      (Nat.succ_lt_succ i.isLt),add_mul,sum_add_distrib]
    ring

instance : Add (Form n) := ⟨plus⟩

def times : ℕ → Form n → Form n
  | 0,_ => lit 0
  | k+1,a => times k a + a

theorem val_lit (k : ℕ) : (lit k).val u = (k:ℝ)/1000000 := rfl
theorem val_axis (i : Fin n) : (axis i).val u = u i := rfl
theorem val_plus (a b : Form n) : (a+b).val u = a.val u + b.val u := rfl

theorem val_times (k : ℕ) (a : Form n) : (times k a).val u = k * a.val u := by
  induction k with
  | zero => simp [times,val_lit]
  | succ k ih => simp only [times,val_plus,ih,Nat.cast_add,Nat.cast_one,add_mul,one_mul]

def leRow (a b : Form n) : Row :=
  if a.cap+b.cap < B then ⟨b.bits,a.bits⟩ else unitRow.flip

theorem leRow_eval {a b : Form n} (h : a.cap+b.cap < B) :
    (a.leRow b).eval (scaleUp u) = 1000000 * (b.val u - a.val u) := by
  rw [leRow,ite_eq_left h,mul_sub,← b.correct (by omega),← a.correct (by omega)]
  simp only [Row.eval,Row.coeff,sub_mul,sum_sub_distrib]
  ring

theorem leRow_iff {a b : Form n} (h : a.cap+b.cap < B) :
    0 ≤ (a.leRow b).eval (scaleUp u) ↔ a.val u ≤ b.val u := by
  rw [leRow_eval h]
  constructor <;> intro <;> linarith

theorem le_of_row {a b : Form n} (h : 0 ≤ (a.leRow b).eval (scaleUp u)) : a.val u ≤ b.val u := by
  by_cases he : a.cap+b.cap < B
  · exact (leRow_iff he).mp h
  rw [leRow,ite_eq_right he,flip_eval,unit_eval] at h
  norm_num at h

end Form
variable {n : ℕ} {u : Fin n → ℝ} {l r : List Row} {a b : Form n}

theorem holds_cons :
    Holds u (a.leRow b :: l) → a.val u ≤ b.val u ∧ Holds u l := by
  intro h
  obtain ⟨hg,hr⟩ := List.forall_mem_cons.mp h
  exact ⟨Form.le_of_row hg,hr⟩

theorem holds_append : Holds u (l++r) ↔ Holds u l ∧ Holds u r := by
  simp only [Holds,List.forall_mem_append]

theorem holds_pair : Holds u [a.leRow b] → a.val u ≤ b.val u :=
  fun h => (holds_cons h).1

end EXBrick.Motion.Charts
end

end

section

/-
A family of linear inequalities. Negating a condition from the earlier
stage uses a strict margin, so ties never remove an admissible label.
-/
noncomputable section
namespace EXBrick.Motion.Charts
open SW613.Cones Form

abbrev Clause (n : ℕ) := List (Form n × Form n)

variable {n : ℕ} {u : Fin n → ℝ} {l r : Clause n} {a b : Form n}

def encode (q : Clause n) : List Row := q.map fun p => p.1.leRow p.2
def Satisfies (u : Fin n → ℝ) (q : Clause n) : Prop :=
  ∀ p ∈ q, p.1.val u ≤ p.2.val u

theorem encoded (h : Holds u (encode l)) : Satisfies u l :=
  fun p hp => le_of_row (h _ (List.mem_map.mpr ⟨p,hp,rfl⟩))

theorem sat_nil : Satisfies u [] := by simp [Satisfies]
theorem sat_cons : Satisfies u ((a,b)::l) ↔ a.val u ≤ b.val u ∧ Satisfies u l :=
  List.forall_mem_cons
theorem sat_append : Satisfies u (l++r) ↔ Satisfies u l ∧ Satisfies u r :=
  List.forall_mem_append
theorem sat_join {L : List (Form n)} {q : Form n → Clause n} :
    Satisfies u (L.flatMap q) ↔ ∀ a ∈ L, Satisfies u (q a) := by
  constructor
  · exact fun h a ha p hp => h _ (List.mem_flatMap.mpr ⟨a,ha,hp⟩)
  intro h p hp
  obtain ⟨a,ha,hp'⟩ := List.mem_flatMap.mp hp
  exact h a ha p hp'

def reduced (q : Clause n) (z : ℕ) : Row :=
  match q[z &&& 15]? with
  | some (a,b) => (b + lit 1).leRow a
  | none => unitRow.flip

def rebut : List (Clause n) → ℕ → List Row
  | [],_ => []
  | q::qs,z => reduced q z :: rebut qs (z >>> 4)

theorem reduced_false {z : ℕ} (h : 0 ≤ (reduced l z).eval (scaleUp u))
    (g : Satisfies u l) : False := by
  rw [reduced] at h
  split at h
  · rename_i a b he
    have k := g _ (List.mem_of_getElem? he)
    have hi := le_of_row h
    simp only [val_plus,val_lit,Nat.cast_one] at hi
    change a.val u ≤ b.val u at k
    linarith
  rw [flip_eval,unit_eval] at h
  norm_num at h

theorem rebut_false {qs : List (Clause n)} {z : ℕ} (h : Holds u (rebut qs z))
    (g : ∃ q ∈ qs, Satisfies u q) : False := by
  induction qs generalizing z with
  | nil => simp at g
  | cons q qs ih =>
    obtain ⟨q',hm,hs⟩ := g
    obtain ⟨h₀,h₁⟩ := List.forall_mem_cons.mp h
    rcases List.mem_cons.mp hm with rfl|ha
    · exact reduced_false h₀ hs
    exact ih h₁ ⟨q',ha,hs⟩

end EXBrick.Motion.Charts
end

end

section

/-
Keep the possible bounds for splitting the two remaining bins.
Each step sends a label to the third bin or appends one bound.
-/
open Finset
open scoped Classical
noncomputable section
namespace EXBrick.Motion.Charts
open Form

structure Bin (n : ℕ) where
  source : (Fin n → ℝ) → Multiset ℝ
  work : Form n
  dual : Form n
  bounds : List (Form n)
  floor_mem : lit 335560 ∈ bounds
  split : ∀ u : Fin n → ℝ, (∀ i, 0 ≤ u i) →
    ∃ r d : Multiset ℝ, source u = r+d ∧ r.sum = work.val u ∧ d.sum = dual.val u ∧
      ∀ X : ℝ, (∀ b ∈ bounds, b.val u ≤ X) → SplitAt r X

namespace Bin
variable {n : ℕ}

def empty : Bin n where
  source := fun _ => 0
  work := lit 0
  dual := lit 0
  bounds := [lit 335560]
  floor_mem := List.mem_singleton_self _
  split _ _ := ⟨0,0,by simp,by simp [val_lit],by simp [val_lit],fun X _ => SplitAt.zero X⟩

def put (q : Bin n) (i : Fin n) (f : Bool) : Bin n where
  source := fun u => u i ::ₘ q.source u
  work := if f then q.work else axis i + q.work
  dual := if f then axis i + q.dual else q.dual
  bounds := if f then q.bounds else (q.work + times 2 (axis i)) :: q.bounds
  floor_mem := by split
                  · exact q.floor_mem
                  exact List.mem_cons_of_mem _ q.floor_mem
  split u hu := by
    obtain ⟨r,d,he,hr,hd,hw⟩ := q.split u hu
    cases f
    · refine ⟨u i ::ₘ r,d,by rw [he,Multiset.cons_add],?_,hd,?_⟩
      · rw [Multiset.sum_cons,hr]
        rfl
      intro X hb
      obtain ⟨hx,ht⟩ := List.forall_mem_cons.mp hb
      apply (hw X ht).extend (hu i)
      simpa only [hr,val_plus,val_times,Nat.cast_ofNat,val_axis] using hx
    exact ⟨r,u i ::ₘ d,by rw [he,Multiset.add_cons],hr,by rw [Multiset.sum_cons,hd]; rfl,hw⟩

def full (q : Bin n) (f : Bool) (t : Form n) : List (Form n) :=
  if f then q.bounds else (q.work + times 2 t) :: q.bounds

def prior (q : Bin n) (f : Bool) : List (Form n) := if f then [] else q.bounds.reverse

def expense (q : Bin n) (f : Bool) (t : Form n) :=
  if f then q.dual + t else q.dual

variable {q : Bin n} {f : Bool} {u : Fin n → ℝ} {t X : Form n} {y : ℝ}

theorem full_mem (q : Bin n) (f : Bool) (t : Form n) : lit 335560 ∈ q.full f t := by
  rw [full]
  split
  · exact q.floor_mem
  exact List.mem_cons_of_mem _ q.floor_mem

theorem best (u : Fin n → ℝ) (q : Bin n) (f : Bool) (t : Form n) :
    ∃ X ∈ q.full f t, (∀ b ∈ q.full f t, b.val u ≤ X.val u) ∧ 0.33556 ≤ X.val u := by
  let F := (q.full f t).toFinset
  have h₀ : lit 335560 ∈ F := List.mem_toFinset.mpr (q.full_mem ..)
  obtain ⟨X,hX,h⟩ := exists_max_image F (fun b => b.val u) ⟨_,h₀⟩
  refine ⟨X,List.mem_toFinset.mp hX,fun b hb => h b (List.mem_toFinset.mpr hb),?_⟩
  have hi := h _ h₀
  rw [val_lit] at hi
  linarith

theorem place (hu : ∀ i, 0 ≤ u i) (hy : 0 ≤ y) (ht : y ≤ t.val u)
    (hw : ∀ b ∈ q.full f t, b.val u ≤ X.val u) :
    ∃ r d : Multiset ℝ, y ::ₘ q.source u = r+d ∧ d.sum ≤ (q.expense f t).val u ∧
      SplitAt r (X.val u) := by
  obtain ⟨r,d,he,hr,hd,hp⟩ := q.split u hu
  cases f
  · obtain ⟨hx,hb⟩ := List.forall_mem_cons.mp hw
    simp only [val_plus,val_times,Nat.cast_ofNat] at hx
    exact ⟨y ::ₘ r,d,by rw [he,Multiset.cons_add],hd.le,
      (hp _ hb).extend hy (by rw [hr];linarith)⟩
  refine ⟨r,y ::ₘ d,by rw [he,Multiset.add_cons],?_,hp _ hw⟩
  rw [Multiset.sum_cons,hd]
  change y + q.dual.val u ≤ q.dual.val u + t.val u
  linarith only [ht]

theorem place_tight (hu : ∀ i, 0 ≤ u i) (hy : 0 ≤ y) (ht : y ≤ t.val u)
    (hw : ∀ b ∈ q.full f t, b.val u ≤ X.val u)
    (hx : ∀ b ∈ q.full f t, b.val u + 3*(q.expense f t).val u ≤
      (q.source u).sum + t.val u + 0.500936)
    (hb : ∀ b ∈ q.prior f, b.val u + 3*(q.expense f t).val u ≤
      (q.source u).sum + 0.500936) {A : ℝ} (ha : 0 ≤ A) (ha' : A ≤ 0.33556) :
    ∃ l w d : Multiset ℝ, y ::ₘ q.source u = l+w+d ∧ l.sum ≤ A ∧ A+w.sum ≤ X.val u ∧
      d.sum ≤ (q.expense f t).val u ∧ A+w.sum+3*d.sum ≤ y+(q.source u).sum+0.500936 := by
  obtain ⟨r,d,he,hr,hd,hp⟩ := q.split u hu
  obtain ⟨V,hV,hj,hk⟩ := best u q true t
  have hv : V ∈ q.full f t := by
    cases f
    · exact List.mem_cons_of_mem _ hV
    exact hV
  have hw' := hw V hv
  cases f
  · let Y := max (V.val u) (q.work.val u + 2*y)
    obtain ⟨hg,hg'⟩ := List.forall_mem_cons.mp hw
    have hq := hx _ (List.mem_cons_self (a:=q.work + times 2 t) (l:=q.bounds))
    have hb' := hb V (List.mem_reverse.mpr hV)
    simp only [val_plus,val_times,Nat.cast_ofNat] at hg hq
    have hu' : SplitAt (y ::ₘ r) Y := by
      refine ((hp _ hj).raise (by linarith only [hk]) (le_max_left ..)).extend hy ?_
      rw [hr];exact le_max_right ..
    obtain ⟨l,w,hl,hla,hw₀⟩ := hu' A ha (ha'.trans (hk.trans (le_max_left ..)))
    have hD : d.sum = (q.expense false t).val u := hd
    refine ⟨l,w,d,by rw [← hl,he,Multiset.cons_add],hla,?_,hD.le,?_⟩
    · exact hw₀.trans (max_le hw' (by linarith only [hg,ht]))
    rw [hD]
    unfold Y at hw₀
    rcases max_choice (V.val u) (q.work.val u + 2*y) with h|h <;>
      rw [h] at hw₀ <;> linarith only [hb',hq,hw₀,hy,ht]
  obtain ⟨l,w,hl,hla,hw₀⟩ := hp _ hj A ha (ha'.trans hk)
  have hD : (q.expense true t).val u = d.sum + t.val u := by
    rw [hd]
    rfl
  refine ⟨l,w,y ::ₘ d,by rw [← hl,he,Multiset.add_cons],hla,hw₀.trans hw',?_,?_⟩
  · rw [Multiset.sum_cons,hD];linarith only [ht]
  have h := hx V hv
  rw [Multiset.sum_cons]
  linarith only [h,hD,hw₀,ht]

end Bin
end EXBrick.Motion.Charts
end

end

section

/-
A choice of the third bin can be certified at both endpoints of
the interval for the next even label. Two different choices can
also be joined by the bound on the remaining width.
-/
open Finset
noncomputable section
namespace EXBrick.Motion.Charts
open Form Lane

structure Choice (n : ℕ) where
  bin : Bin n
  reserve : Bool

namespace Choice
variable {n : ℕ} (q p : Choice n) (s t : Form n)
def widths := q.bin.full q.reserve t
def cost := q.bin.expense q.reserve t

def charge (D : Form n) (fixed : Bool) (X : Form n) : Clause n :=
  (if fixed then [(X,lit 390000)] else []) ++
    [(times 2 X+D,lit 1003000),(X+D,lit 626880),(X+times 3 D,s+t+lit 500936)]

def cheap (fixed : Bool) : Clause n :=
  (q.widths t).flatMap (charge s t (q.cost t) fixed) ++
  (q.bin.prior q.reserve).flatMap fun X => [(X+times 3 (q.cost t),s+lit 500936)]

def upper (W : Form n) : Clause n :=
  [(W,lit 390000),(W+p.cost t,lit 626880),(times 2 W+p.cost t,lit 1003000)] ++
  (q.widths t).reverse.flatMap fun X =>
    [(times 3 W+times 9 (p.cost t)+times 7 X,lit 6016872)]

def bridge : Clause n :=
  q.cheap s t false ++
  ((p.widths t).reverse.flatMap (q.upper p t) ++
  (q.widths t).reverse.flatMap fun X =>
    [(times 21 (p.cost t)+times 14 X,lit 10527552)])

variable {q p s t} {X Y D : Form n} {u : Fin n → ℝ} {A y T : ℝ} {fixed : Bool}

theorem charge_ok (h : Satisfies u (charge s t D fixed X)) :
    (fixed = true → X.val u ≤ 0.39) ∧ 2*X.val u+D.val u ≤ 1.003 ∧
      X.val u+D.val u ≤ 0.62688 ∧ X.val u+3*D.val u ≤ s.val u+t.val u+0.500936 := by
  cases fixed
  · simp only [charge,Bool.false_eq_true,ite_false,List.nil_append,sat_cons,sat_nil,
      and_true,val_times,val_lit,val_plus] at h
    norm_num at h ⊢
    exact h
  simp only [charge,ite_true,List.cons_append,List.nil_append,sat_cons,sat_nil,
    and_true,val_times,val_lit,val_plus] at h
  norm_num at h ⊢
  exact h

theorem cheap_ok (h : Satisfies u (q.cheap s t fixed)) (hx : X ∈ q.widths t) :
    (fixed = true → X.val u ≤ 0.39) ∧ 2*X.val u+(q.cost t).val u ≤ 1.003 ∧
      X.val u+(q.cost t).val u ≤ 0.62688 ∧
      X.val u+3*(q.cost t).val u ≤ s.val u+t.val u+0.500936 := by
  exact charge_ok (sat_join.mp (sat_append.mp h).1 X hx)

theorem cheap_place (h : Satisfies u (q.cheap s t fixed))
    (hu : ∀ i, 0 ≤ u i) (he : (q.bin.source u).sum = s.val u)
    (hy : 0 ≤ y) (ht : y ≤ t.val u)
    (ha : 0 ≤ A) (ha' : A ≤ 0.33556)
    (hz : y + (q.bin.source u).sum ≤ T)
    (hx : X ∈ q.widths t) (hw : ∀ b ∈ q.widths t, b.val u ≤ X.val u)
    (hl : X.val u + T + slack 1 T ≤ 1.003) :
    Plan T A (y ::ₘ q.bin.source u) := by
  have hb (b : Form n) (h' : b ∈ q.bin.prior q.reserve) :
      b.val u + 3*(q.cost t).val u ≤ (q.bin.source u).sum + 0.500936 := by
    have h₀ := sat_join.mp (sat_append.mp h).2 b h'
    simp only [sat_cons,sat_nil,and_true,val_plus,val_times,val_lit] at h₀
    rw [he]
    norm_num at h₀ ⊢
    exact h₀
  have hg (b : Form n) (h' : b ∈ q.widths t) :
      b.val u + 3*(q.cost t).val u ≤ (q.bin.source u).sum + t.val u + 0.500936 := by
    rw [he];exact (cheap_ok h h').2.2.2
  obtain ⟨l,w,d,ha₀,hl₀,hw₀,hd₀,h₀⟩ := Bin.place_tight hu hy ht hw hg hb ha ha'
  change d.sum ≤ (q.cost t).val u at hd₀
  obtain ⟨_,hq,hs,_⟩ := cheap_ok h hx
  have hj := congrArg Multiset.sum ha₀
  rw [Multiset.sum_cons,Multiset.sum_add,Multiset.sum_add] at hj
  apply Plan.unity
  refine ⟨l,w,d,ha₀,hl₀,?_⟩
  rcases le_total T (A+w.sum+d.sum) with h'|h'
  · exact .inl ⟨h',by linarith only [hw₀,hd₀,hs],by linarith only [hw₀,hd₀,hq],
      by linarith only [hz,h₀]⟩
  exact .inr ⟨h',by linarith only [hw₀,hl],.inr (by linarith only [hj,h₀])⟩

theorem over_ok (h : Satisfies u (q.upper p t Y)) (hx : X ∈ q.widths t) :
    Y.val u ≤ 0.39 ∧ Y.val u+(p.cost t).val u ≤ 0.62688 ∧
    2*Y.val u+(p.cost t).val u ≤ 1.003 ∧
    3*Y.val u+9*(p.cost t).val u+7*X.val u ≤ 6.016872 := by
  obtain ⟨h₀,h₁⟩ := sat_append.mp h
  have h₂ := sat_join.mp h₁ X (List.mem_reverse.mpr hx)
  simp only [sat_cons,sat_nil,and_true,val_times,val_plus,val_lit] at h₀ h₂
  norm_num at h₀ h₂ ⊢
  exact ⟨h₀.1,h₀.2.1,h₀.2.2,h₂⟩

theorem high_place (h : Satisfies u (q.bridge p s t))
    (hu : ∀ i, 0 ≤ u i) (hy : 0 ≤ y) (ht : y ≤ t.val u)
    (ha : 0 ≤ A) (ha' : A ≤ 0.33556)
    (hx : X ∈ q.widths t) (hl : 1.003 ≤ X.val u + T + slack 1 T) :
    Plan T A (y ::ₘ p.bin.source u) := by
  obtain ⟨Y,hY,hj,hk⟩ := Bin.best u p.bin p.reserve t
  obtain ⟨r,d,hr,hd,hp⟩ := Bin.place hu hy ht hj
  obtain ⟨h₁,h₂⟩ := sat_append.mp (sat_append.mp h).2
  have h₃ := sat_join.mp h₂ X (List.mem_reverse.mpr hx)
  simp only [sat_cons,sat_nil,and_true,val_lit,val_plus,val_times] at h₃
  push_cast at h₃
  obtain ⟨hg,hb,hq,hp'⟩ := over_ok (sat_join.mp h₁ Y (List.mem_reverse.mpr hY)) hx
  have hs : slack 1 T ≤ (0.626734-T)*(4/7) := slack_le'
  have hv : slack 1 T ≤ 0.613-T := slack_le
  have hm : Room 1 T (Y.val u) ((p.cost t).val u) :=
    ⟨hk,by linarith only [hg,hv],by linarith only [hs,h₃,hl],hb,hq,by linarith only [hl,hs,hp']⟩
  obtain ⟨l,w,he,hl',hw⟩ := hp A ha (ha'.trans hk)
  exact Plan.unity (hm.arrange (by rw [hr,he]) hl' hw hd)

theorem cheap_fits (h : Satisfies u (q.cheap s t true))
    (hu : ∀ i, 0 ≤ u i) (he : (q.bin.source u).sum = s.val u) :
    Fits (q.bin.source u) (t.val u) := by
  intro ν hν hν' y hy ht T _ _ hz
  obtain ⟨X,hx,hw,_⟩ := Bin.best u q.bin q.reserve t
  have hv : slack 1 T ≤ 0.613-T := slack_le
  exact cheap_place h hu he hy ht (by linarith) (by linarith) hz hx hw
    (by linarith only [hv,(cheap_ok h hx).1 rfl])

theorem bridge_fits (h : Satisfies u (q.bridge p s t))
    (hu : ∀ i, 0 ≤ u i) (he : (q.bin.source u).sum = s.val u)
    (ha : q.bin.source u = p.bin.source u) :
    Fits (q.bin.source u) (t.val u) := by
  intro ν hν hν' y hy ht T _ _ hz
  obtain ⟨X,hx,hw,_⟩ := Bin.best u q.bin q.reserve t
  rcases le_total (X.val u + T + slack 1 T) 1.003 with k|k
  · exact cheap_place (sat_append.mp h).1 hu he hy ht (by linarith) (by linarith) hz hx hw k
  rw [ha]
  exact high_place h hu hy ht (by linarith) (by linarith) hx k

end Choice
end EXBrick.Motion.Charts
end

end

section

/-
Adapted from the local Packing.lean of astra_gb_sniper_1797493070_10_r2
and Goldbach-Proofs, PortWangRefinedExcludedSemiprimeUpper/BrickAuxStarLift.lean
by gfhdhytghd at 685f375c964fea0d1fdcc0638ef9dc3d42e0d15b.
-/
open Finset
namespace EXBrick.Motion.Lane

variable {A T x y : ℝ} {s : Multiset ℝ} {r : ℕ} {v : Fin r → ℝ}

lemma pair (ha : 0 ≤ A) (ha' : A ≤ 0.33556) (hl : 0.50152 ≤ T) (hu : T ≤ 0.613)
    (h : Route T A s) (hx : x ≤ 0.202) (hy : 0 ≤ y) (hy' : y ≤ x)
    (hc : s.sum+3*x ≤ 0.613) (hm : ∀ a ∈ x ::ₘ s, x ≤ a)
    (hp : test (x ::ₘ s)) (ht : (y ::ₘ x ::ₘ s).sum ≤ T) :
    Route T A (y ::ₘ x ::ₘ s) := by
  rw [Multiset.sum_cons] at ht
  obtain ⟨hfirst,hwide⟩ := hp x s rfl fun a ha => hm a (Multiset.mem_cons_of_mem ha)
  by_cases hs : 0.613 - (x ::ₘ s).sum - 2*x < x - 0.018312 ∧
      ((x ::ₘ s).card = 7 → 0.613 - (x ::ₘ s).sum - 2*x < 0.75*x - 0.013734 ∨
        0.613 - (x ::ₘ s).sum - 2*x < 2*x - 0.054936)
  · by_cases hc' : (x ::ₘ s).card = 3
    · obtain ⟨a,b,rfl,hb,hba,hc₀,h⟩ := (hfirst hs.1).1 hc'
      simp only [Multiset.sum_cons,Multiset.sum_zero] at ht
      exact h.route hba hc₀ hb hy' hy ha ha' hl (by linarith)
    exact route ((hfirst hs.1).2 hc' hs.2 A ha ha' y hy hy' T hl hu ht)
  have hw : s.sum+4*x ≤ 0.631312 ∨
      (s.card = 6 ∧ s.sum+3.75*x ≤ 0.626734 ∧ s.sum+5*x ≤ 0.667936) := by
    simp only [Multiset.sum_cons,Multiset.card_cons] at hs
    by_cases g : s.sum+4*x ≤ 0.631312
    · exact .inl g
    have h' := fun h => hs ⟨by linarith,h⟩
    have h₆ : s.card = 6 := by by_contra h; exact h' fun _ => by omega
    exact .inr ⟨h₆,le_of_not_gt (fun k => h' fun _ => .inl (by linarith)),
      le_of_not_gt (fun k => h' fun _ => .inr (by linarith))⟩
  rw [Multiset.sum_cons] at ht
  obtain ⟨B,hB,h,hnext⟩ := h
  by_cases he : x ≤ B
  · have g := insert_one he h (hy.trans hy') (by linarith) (by linarith)
      (by linarith) (Or.inl (by linarith))
    refine ⟨B,hB,insert_one (hy'.trans he) g hy ?_ ?_ ?_ ?_,?_⟩
    · rw [Multiset.sum_cons]; linarith
    · rw [Multiset.sum_cons]; linarith
    · rw [Multiset.sum_cons]
      rcases hw with hw|⟨_,hw,_⟩ <;> linarith
    · rw [Multiset.sum_cons]
      rcases hw with hw|⟨_,_,hw⟩
      · left; linarith
      · right; linarith
    intro a b ha _ hmin
    have := hmin y (Multiset.mem_cons_self ..)
    exfalso; linarith
  refine route (Plan.unity (hnext x y (not_le.mp he) hx
    (fun a ha => hm a (Multiset.mem_cons_of_mem ha)) hy hy' ?_ (by linarith) ?_))
  · intro hn
    exact hw.resolve_right (fun k => hn k.1)
  · rcases hw with hw|⟨hh,_⟩
    · exact hwide (by rw [Multiset.sum_cons]; linarith)
    rintro ⟨_,_,_,_,rfl,_⟩
    simp at hh

def scaledTest (s : Multiset ℝ) : Prop := test (s.map (fun t => 1.00321*t))

lemma march (ha : 0 ≤ A) (ha' : A ≤ 0.33556)
    (hpos : ∀ i, 0 ≤ v i) (hcap : ∀ i, v i ≤ 0.202) (hmono : Antitone v)
    (hc : ∀ {i} (hi : i < r), Odd (i+1) → (part v i).sum + 3*v ⟨i,hi⟩ ≤ 0.613)
    (hm : ∀ i, (part v i).sum ≤ T)
    (ht : ∀ j : Fin r, Odd (j.val+1) → test ((Iic j).val.map v))
    (he : (univ.val.map v).sum = T) (hl : 0.50152 ≤ T) (hu : T ≤ 0.613) (n : ℕ) :
    Route T A (part v (2*n)) := by
  induction n with
  | zero =>
    apply route
    apply Plan.unity
    refine ⟨0,0,0,by simp [part,WangS1.Split.initial],?_⟩
    rw [Multiset.sum_zero]
    have h : slack 1 T ≤ 0.613-T := slack_le
    exact ⟨by linarith,Or.inr ⟨by linarith,by linarith,Or.inl (by linarith)⟩⟩
  | succ n ih =>
    rw [Nat.mul_succ]
    by_cases hi : 2*n < r
    · let j : Fin r := ⟨2*n,hi⟩
      have ho : Odd (2*n+1) := ⟨n,rfl⟩
      have hstep (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ v j)
          (hh : (y ::ₘ part v (2*n+1)).sum ≤ T) :
          Route T A (y ::ₘ part v (2*n+1)) := by
        rw [part_next v hi] at hh ⊢
        refine pair ha ha' hl hu ih (hcap j) hy hy' (hc hi ho) ?_ ?_ hh
        · rw [← part_next v hi,part_Iic v hi]
          intro a ha
          obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp ha
          exact hmono (mem_Iic.mp hb)
        · rw [← part_next v hi,part_Iic v hi]
          exact ht j ho
      by_cases h : 2*n+1 < r
      · have htop := hm (2*n+2)
        rw [part_next v h] at htop ⊢
        exact hstep _ (hpos _) (hmono (show j ≤ (⟨2*n+1,h⟩ : Fin r) from Nat.le_succ _)) htop
      · obtain ⟨B,hB,⟨L,W,D,he',hs'⟩,_⟩ := hstep 0 le_rfl (hpos j)
          (by rw [Multiset.sum_cons,zero_add]; exact hm _)
        rw [part_all v (show r ≤ 2*n+2 by omega),← part_all v (show r ≤ 2*n+1 by omega)]
        refine ⟨B,hB,erase_zero he' hs',?_⟩
        intro a b ha _ _ hb _ _ hh
        rw [part_all v (by omega : r ≤ 2*n+1),he] at hh
        exfalso; linarith
    · rwa [part_all v (by omega : r ≤ 2*n+2),← part_all v (by omega : r ≤ 2*n)]

theorem can_pack (ν : ℝ) (hν : 0.014 ≤ ν) (hν' : ν ≤ 0.3345) :
    EXBrick.WSort.CanPack scaledTest 0.611038 ν := by
  intro r v p ht hmass
  let u : Fin r → ℝ := fun i => 1.00321*v i
  let T := (univ.val.map u).sum
  have hm : 0.49992 ≤ (univ.val.map v).sum := by
    rw [part_end,Multiset.sum_coe]
    exact hmass
  have he : T = 1.00321*(univ.val.map v).sum := scaled_sum v univ
  have hu := part_upper p r
  rw [part_all v le_rfl] at hu
  have ht' : ∀ j : Fin r, Odd (j.val+1) → test ((Iic j).val.map u) := by
    intro j hj
    simpa only [scaledTest,Multiset.map_map,Function.comp_def,u] using ht j hj
  have hT : T ≤ 0.613 := by linarith
  have h := march (A:=1.00321*(ν-0.00002)) (by linarith) (by linarith)
    (fun i => show 0 ≤ u i by unfold u; linarith [p.pos i])
    (fun i => by unfold u; linarith [p.cap i])
    (fun i j ij => by unfold u; linarith [p.mono ij])
    (fun {i} hi ho => by
      unfold part u
      rw [scaled_sum]
      have g := part_cube p hi ho
      unfold part at g
      linarith)
    (fun i => by
      unfold part u
      rw [scaled_sum]
      have g := part_lower p i
      unfold part at g
      linarith)
    ht' (show (univ.val.map u).sum = T from rfl) (by linarith) hT r
  rw [part_all u (by omega : r ≤ 2*r)] at h
  obtain ⟨B,hB,⟨l,w,d,he',hs⟩,_⟩ := h
  apply lift_limits v he'
  exact hs.last hB hT (by unfold T; rw [he',Multiset.sum_add,Multiset.sum_add])

end EXBrick.Motion.Lane

end

section

/-
Adapted from LogStop.lean by astra_gb_sniper_1797493070_10_r2 and
Goldbach-Proofs, PortWangRefinedExcludedSemiprimeUpper/BrickAuxStarStop.lean
by gfhdhytghd at 685f375c964fea0d1fdcc0638ef9dc3d42e0d15b.
The cost of a delayed stop is bounded also by its full remaining density.
-/
section
open Finset Filter WangSieve Dyadic2k.RI
open scoped Classical
noncomputable section
namespace EXBrick.Motion.Lane
open WHigh
open Wang2.Sort (bin)

def Cap (w t Δ f : ℝ) : Prop :=
  f ≤ w * (1.126/t) ∧ f ≤ w * Wang2.Tail.fee t Δ ∧
  (Δ ≤ 0.99*t → f ≤ w * (curved (Δ/t)/t))

theorem scaled_cap {w t Δ f : ℝ} (hw : 0 ≤ w) (ht : 0.01001 ≤ t) (hd : 0 ≤ Δ)
    (ha : f ≤ w * (1.126/t)) (hb : f ≤ w * Wang2.Tail.fee t Δ)
    (hc : Δ ≤ 0.99*t → f ≤ w * logCharge t Δ) :
    Cap w (1.00321*t) (1.00321*Δ) (f/1.00321) := by
  have hp : 0 < t := by linarith
  have he : 1.00321*Δ/(1.00321*t) = Δ/t := by field_simp
  refine ⟨?_,?_,?_⟩
  · refine (div_le_div_of_nonneg_right ha (by norm_num : (0:ℝ) ≤ 1.00321)).trans_eq ?_
    field_simp
  · refine (div_le_div_of_nonneg_right hb (by norm_num : (0:ℝ) ≤ 1.00321)).trans_eq ?_
    unfold Wang2.Tail.fee
    rw [he]
    field_simp
  intro h
  have hg := (hc (by linarith)).trans (mul_le_mul_of_nonneg_left (log_majorant ht hd) hw)
  refine (div_le_div_of_nonneg_right hg (by norm_num : (0:ℝ) ≤ 1.00321)).trans_eq ?_
  rw [he]
  field_simp

structure Hit (P : Finset ℕ) (x w : ℕ → ℝ) (F : Finset ℕ → ℝ) (s : Finset ℕ) : Prop where
  sub : s ⊆ P
  ne : s.Nonempty
  odd : Odd s.card
  ordered : ∀ p ∈ s, ∀ q ∈ s, p ≤ q → x p ≤ x q
  cubes : Cubes x s 0
  bad : ¬test (s.val.map x)
  before : ∀ p ∈ s, Odd (s.filter (p ≤ ·)).card → s.filter (p ≤ ·) ≠ s →
    test ((s.filter (p ≤ ·)).val.map x)
  gap : 0 ≤ 0.613 - (∑ i ∈ s, x i) - 2*x (s.min' ne)
  low : 0.01005 ≤ x (s.min' ne)
  cost : Cap (∏ i ∈ s, w i) (x (s.min' ne))
    (0.613 - (∑ i ∈ s, x i) - 2*x (s.min' ne)) (F s)

variable {s : Multiset ℝ} {t : ℝ}

theorem failure (h : ¬test s) (ht : t ∈ s) (hm : ∀ a ∈ s, t ≤ a) :
    (0.613 - s.sum - 2*t < t - 0.018312 ∧
      ((s.card = 3 ∧ ¬ ∃ a b : ℝ, s = t ::ₘ a ::ₘ b ::ₘ 0 ∧ t ≤ b ∧ b ≤ a ∧
        a ≤ 0.195 ∧ Permit a b t) ∨ (s.card ≠ 3 ∧ (s.card = 7 →
          0.613 - s.sum - 2*t < 0.75*t - 0.013734 ∨
          0.613 - s.sum - 2*t < 2*t - 0.054936) ∧ ¬ Fits s t))) ∨
    (s.sum+3*t ≤ 0.631312 ∧ ∃ r : Multiset ℝ, s = t ::ₘ r ∧ Ban r t) := by
  by_contra hn
  apply h
  intro x r he hmin
  have hxt : x = t := by
    apply le_antisymm _ (hm x (he.symm ▸ Multiset.mem_cons_self ..))
    rw [he,Multiset.mem_cons] at ht
    rcases ht with h'|h'
    · exact h'.symm.le
    exact hmin t h'
  subst x
  constructor
  · intro h₁
    constructor
    · intro hc
      obtain ⟨a,b,he',h'⟩ := of_not_not fun hg =>
        hn (.inl ⟨h₁,.inl ⟨hc,hg⟩⟩)
      exact ⟨a,b,by simpa only [Multiset.cons_inj_right] using (he.symm.trans he'),h'⟩
    intro hc h7
    exact of_not_not fun hf => hn (.inl ⟨h₁,.inr ⟨hc,h7,hf⟩⟩)
  exact fun h₁ hb => hn (.inr ⟨h₁,r,he,hb⟩)

theorem floor_of_failure (h : ¬test s) (ht : t ∈ s) (hm : ∀ a ∈ s, t ≤ a)
    (hg : 0 ≤ 0.613 - s.sum - 2*t) : 0.01005 ≤ t := by
  rcases failure h ht hm with ⟨h₀,_⟩|⟨_,_,_,a,b,u,y,_,_,hy,_,_,_,_,hl,_,_,_,hp⟩
  · linarith
  linarith only [hl.1,hy,hp]

theorem hit {η : ℝ} (hη : 0 < η) (hη' : η < 1/10^10) :
    ∀ᶠ k : ℕ in atTop, ∀ L, BB.Blocks.Site k L → ∀ F ∈ stops k L η scaledTest,
      Hit (ps η L) (fun q => 1.00321*bin k q) phiWeight
        (fun s => Cut.lost (ps η L) (level L) s * densityLimit z /
          rosserDensityProduct (ps η L) / 1.00321) F := by
  filter_upwards [eventually_on_block lost_price_coarse,eventually_on_block lost_price,eventually_on_block log_lost, eventually_ge_atTop 1000000,
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (100000/η))]
    with k hrough hfee hlog hk hkη L hs F hstop
  have hL : 2 ≤ L := le_trans (by decide) hs.big
  have hL' : (1:ℝ) < L := by exact_mod_cast hL
  have hk' : 0 < k := by omega
  have hsub : F ⊆ ps η L := mem_powerset.mp (mem_filter.mp hstop).1
  have hf := (mem_filter.mp hstop).2
  let p := F.min' hf.nonempty
  let t := bin k p
  let Δ := 0.613*100000/100321 - (∑ q ∈ F, bin k q) - 2*t
  let x := Real.log p / Real.log L
  let A := θ - (∑ q ∈ F, Real.log q / Real.log L) - 2*x
  have hp : p ∈ F := min'_mem _ _
  have hmin (q : ℕ) (hq : q ∈ F) : t ≤ bin k q :=
    JointTenth.Sort.bin_mono k (min'_le F q hq)
  have hA : 0 ≤ A := stop_gap_nonneg hL hstop hf.nonempty
  have hlow (q : ℕ) (hq : q ∈ F) : η ≤ Real.log q / Real.log L := by
    rw [le_div_iff₀ (Real.log_pos hL'), ← Real.log_rpow (zero_lt_one.trans hL')]
    exact Real.log_le_log (by positivity) (band_mem.mp (hsub hq)).2.2.2.1.le
  have hcard : ((F.card:ℝ)+2) * (1/(k:ℝ)) ≤ 1/100000 := by
    have hsum := sum_le_sum hlow
    rw [sum_const, nsmul_eq_mul] at hsum
    have hmul := (div_le_iff₀ hη).mp hkη
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]
    apply le_of_mul_le_mul_right _ hη
    unfold A x θ at hA
    linarith only [hA,hsum,hlow p hp,hmul]
  have hb (q : ℕ) (hq : q ∈ F) : bin k q - Real.log q / Real.log L ≤ 1/(k:ℝ) := by
    refine (abs_le.mp (Wang2.Tail.bin_close hk' hL hs.low hs.high
      (band_gt (hsub hq)).1.pos ?_)).2
    exact (band_mem.mp (hsub hq)).2.2.2.2.trans
      ((Real.rpow_le_rpow_of_exponent_le hL'.le (by norm_num [z] : z ≤ 201/1000)).trans
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hs.high) (by norm_num)))
  have hle : A ≤ Δ := by
    have hsum := sum_le_sum hb
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hsum
    unfold A x Δ t θ
    linarith only [hsum,hcard,hb p hp]
  have hd := hA.trans hle
  have he : 0.613 - (∑ q ∈ F, 1.00321*bin k q) - 2*(1.00321*t) = 1.00321*Δ := by
    rw [← mul_sum]
    unfold Δ
    ring
  have hbad : ¬ test (F.val.map (fun q => 1.00321*bin k q)) := by
    simpa only [Sort.allow,scaledTest,Multiset.map_map,Function.comp_def] using hf.bad
  have htt : 0.01005 ≤ 1.00321*t := floor_of_failure hbad
    (Multiset.mem_map.mpr ⟨p,mem_def.mp hp,rfl⟩)
    (by
      intro a ha
      obtain ⟨q,hq,rfl⟩ := Multiset.mem_map.mp ha
      exact mul_le_mul_of_nonneg_left (hmin q hq) (by norm_num))
    (by rw [← sum_eq_multiset_sum,he]; positivity)
  have ht : 0.01 ≤ t := by linarith
  refine ⟨hsub,hf.nonempty,hf.odd,fun _ _ _ _ h =>
      mul_le_mul_of_nonneg_left (JointTenth.Sort.bin_mono k h) (by norm_num),
    stop_cubes hL hstop hcard hb,hbad,?_,?_,htt,?_⟩
  · intro q hq ho hn
    simpa only [Sort.allow,scaledTest,Multiset.map_map,Function.comp_def] using hf.before q hq ho hn
  · rw [he]
    positivity
  have hclose : t ≤ x + 1/1000000 := by
    have h' : 1/(k:ℝ) ≤ 1/1000000 := by
      apply one_div_le_one_div_of_le (by norm_num)
      exact_mod_cast hk
    exact sub_le_iff_le_add'.mp ((hb p hp).trans h')
  have hx : 0.01 ≤ x := by linarith only [htt,hclose]
  have hpos : 0 < rosserDensityProduct (ps η L) := by
    apply prod_pos
    intro q hq
    have hq' : (2 : ℝ) < q := by exact_mod_cast (band_gt hq).2
    exact sub_pos.mpr ((div_lt_one (by linarith : 0 < (q:ℝ)-1)).mpr (by linarith))
  have hw : 0 ≤ ∏ q ∈ F, 1 / ((q:ℝ)-1) :=
    prod_nonneg (fun q hq => (phiWeight_bounds (band_gt (hsub hq)).2).1)
  rw [he]
  refine scaled_cap hw (by linarith) hd ?_ ?_ ?_
  · rw [div_le_iff₀ hpos, mul_comm _ (rosserDensityProduct _)]
    exact (hrough L hs.low hstop hf.nonempty hx).trans
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ((div_le_div_iff₀ (by linarith : 0 < x)
          (by linarith : 0 < t)).mpr (by linarith only [hx,hclose])) hw) hpos.le)
  · rw [div_le_iff₀ hpos, mul_comm _ (rosserDensityProduct _)]
    exact (hfee L hs.low hη'.le hstop hf.nonempty hx).trans
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Wang2.Cut.price_round hx ht hclose hA hle) hw) hpos.le)

  intro hgap
  rw [div_le_iff₀ hpos,mul_comm _ (rosserDensityProduct _)]
  exact hlog L hs.low hη'.le hstop hf.nonempty t Δ hx hA ht (by norm_num; exact hclose) hle hgap

end EXBrick.Motion.Lane
end
end

end

section

/-
Conversion of the two sieve bounds to the same projective price at
all three small cardinalities. For larger cardinalities we retain
the original logarithmic bound, with the smaller gap.
-/
open Finset
namespace EXBrick.Motion.Lane

theorem Cap.fee {w t Δ f δ : ℝ} (h : Cap w t Δ f) (hw : 0 ≤ w)
    (ht : 0.01005 ≤ t) (hd : 0 ≤ Δ) (he : Δ ≤ δ) :
    f ≤ w * SW613.High.fee t δ := by
  have ht' : 0 < t := by linarith
  have hr : 0 < t+Δ := by linarith
  have hr' : 0 < t+δ := by linarith
  rw [SW613.High.fee,mul_min_of_nonneg _ _ hw]
  refine le_min h.1 ?_
  split
  · rename_i hδ
    refine (h.2.2 (he.trans hδ)).trans
      (mul_le_mul_of_nonneg_left ?_ hw)
    have hc : Δ / t / (1 + Δ / t) = Δ / (t+Δ) := by field_simp
    have hm : Δ/(t+Δ) ≤ δ/(t+δ) := by
      rw [div_le_div_iff₀ hr hr']
      nlinarith only [mul_le_mul_of_nonneg_left he ht'.le]
    unfold curved
    rw [hc,div_le_div_iff₀ ht' (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hm ht'.le,ht']
  refine h.2.1.trans (mul_le_mul_of_nonneg_left ?_ hw)
  unfold Wang2.Tail.fee
  gcongr

variable {P s : Finset ℕ} {x w : ℕ → ℝ} {f : Finset ℕ → ℝ}
variable (h : Hit P x w f s)

theorem Hit.minimum (h : Hit P x w f s) (p : ℕ) (hp : p ∈ s) :
    x (s.min' h.ne) ≤ x p := h.ordered _ (min'_mem ..) p hp (min'_le _ _ hp)

theorem Hit.raw (h : Hit P x w f s) (hm : Wang2.Tail.Measure P x w 0.195) :
    Charts.Raw P x w f s := by
  have he : 0.613 - (∑ i ∈ s, x i) - 2*x (s.min' h.ne) ≤
      SW613.Star.gap x s (s.min' h.ne) := by unfold SW613.Star.gap; linarith
  exact ⟨h.sub,h.ne,fun p hp => le_trans (by norm_num) (h.low.trans (h.minimum p hp)),
    h.ordered,h.gap.trans he,
    h.cost.fee (prod_nonneg fun _ hi => hm.nn _ (h.sub hi)) h.low h.gap he⟩

theorem Hit.reject (h : Hit P x w f s) :
    let v := s.val.map x
    let t := x (s.min' h.ne)
    (0.613 - v.sum - 2*t < t - 0.018312 ∧
      ((s.card = 3 ∧ ¬ ∃ a b : ℝ, v = t ::ₘ a ::ₘ b ::ₘ 0 ∧ t ≤ b ∧ b ≤ a ∧
        a ≤ 0.195 ∧ Permit a b t) ∨ (s.card ≠ 3 ∧ (s.card = 7 →
          0.613 - v.sum - 2*t < 0.75*t - 0.013734 ∨
          0.613 - v.sum - 2*t < 2*t - 0.054936) ∧ ¬ Fits v t))) ∨
    (v.sum+3*t ≤ 0.631312 ∧ ∃ r : Multiset ℝ, v = t ::ₘ r ∧ Ban r t) := by
  have hh := failure h.bad (Multiset.mem_map.mpr
    ⟨s.min' h.ne,mem_def.mp (min'_mem _ _),rfl⟩) (by
      intro a ha
      obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp ha
      exact h.minimum p hp)
  simpa only [Multiset.card_map,card_def] using hh

theorem Hit.narrow (h : Hit P x w f s) (h₃ : s.card ≠ 3) (h₅ : s.card ≠ 5) :
    let v := s.val.map x
    let t := x (s.min' h.ne)
    0.613 - v.sum - 2*t < t - 0.018312 ∧ (s.card = 7 →
      0.613 - v.sum - 2*t < 0.75*t - 0.013734 ∨
      0.613 - v.sum - 2*t < 2*t - 0.054936) ∧ ¬ Fits v t := by
  rcases h.reject with ⟨ha,hb|hb⟩|⟨_,_,he,a,b,t,y,he',_⟩
  · exact (h₃ hb.1).elim
  · exact ⟨ha,hb.2⟩
  have heq := congrArg Multiset.card he
  simp only [he',Multiset.card_map,Multiset.card_cons,Multiset.card_zero] at heq
  exact (h₅ heq).elim

end EXBrick.Motion.Lane

end

section

/-
Use the original ordering of the primes to recover the earlier
three-label test. The labels themselves need only be weakly increasing.
-/
open Finset
namespace EXBrick.Motion.Lane

def OpenThree (a b t : ℝ) : Prop :=
  Permit a b t ∨ a+b+4*t ≤ 0.631312

def Base {n : ℕ} (u : Fin n → ℝ) : Prop :=
  Monotone u ∧ (∀ i, 0.01005 ≤ u i) ∧ ∀ i, u i ≤ 0.195

def Three (u : Fin 3 → ℝ) : Prop :=
  Base u ∧ u 2+u 1+3*u 0 ≤ 0.613 ∧
    0.631312 ≤ u 2+u 1+4*u 0 ∧ ¬Permit (u 2) (u 1) (u 0)

def Five (u : Fin 5 → ℝ) : Prop :=
  Base u ∧ u 4+u 3+3*u 2 ≤ 0.613 ∧
  u 4+u 3+u 2+u 1+3*u 0 ≤ 0.613 ∧
  0.631312 ≤ u 4+u 3+u 2+u 1+4*u 0 ∧ OpenThree (u 4) (u 3) (u 2) ∧
  ¬Fits (u 0 ::ₘ u 1 ::ₘ u 2 ::ₘ u 3 ::ₘ u 4 ::ₘ 0) (u 0)

def Extra (u : Fin 5 → ℝ) : Prop :=
  Base u ∧ u 4+u 3+u 2+u 1+3*u 0 ≤ 0.613 ∧
  u 4+u 3+u 2+u 1+4*u 0 ≤ 0.631312 ∧
  Watch (u 4) (u 3) (u 2) (u 1) (u 0)

variable {n : ℕ} {P s : Finset ℕ} {x w : ℕ → ℝ} {f : Finset ℕ → ℝ}
variable {e : Fin n ↪o ℕ}

theorem top_map (h : univ.map e.toEmbedding = s) (i : Fin n) :
    s.filter (e i ≤ ·) = (Ici i).map e.toEmbedding := by
  rw [← h,filter_map]
  congr 1
  ext j
  simp

theorem mapped (x : ℕ → ℝ) (hc : s.card = n) :
    s.val.map x = univ.val.map (fun i => x (s.orderEmbOfFin hc i)) := by
  have h := congrArg (fun v : Finset ℕ => v.val.map x) (s.map_orderEmbOfFin_univ hc)
  simp only [Finset.map_val,Multiset.map_map,Function.comp_def] at h
  exact h.symm

theorem Hit.base (h : Hit P x w f s) (hm : Wang2.Tail.Measure P x w 0.195)
    (hc : s.card = n) : Base (fun i => x (s.orderEmbOfFin hc i)) := by
  have hi := s.orderEmbOfFin_mem hc
  exact ⟨fun i j hij => h.ordered _ (hi i) _ (hi j) ((s.orderEmbOfFin hc).monotone hij),
    fun i => h.low.trans (h.minimum _ (hi i)),fun i => hm.cap _ (h.sub (hi i))⟩

theorem Hit.three (h : Hit P x w f s) (hm : Wang2.Tail.Measure P x w 0.195)
    (hc : s.card = 3) : Three (fun i => x (s.orderEmbOfFin hc i)) := by
  let u := fun i => x (s.orderEmbOfFin hc i)
  have he : s.val.map x = u 0 ::ₘ u 1 ::ₘ u 2 ::ₘ 0 := by
    rw [mapped x hc,show (univ : Finset (Fin 3)).val = 0 ::ₘ 1 ::ₘ 2 ::ₘ 0 by decide]
    rfl
  have ht : x (s.min' h.ne) = u 0 := congrArg x (orderEmbOfFin_zero hc (by decide)).symm
  obtain hb := h.base hm hc
  have hg := h.gap
  rw [sum_eq_multiset_sum,he,ht] at hg
  simp only [Multiset.sum_cons,Multiset.sum_zero] at hg
  refine ⟨hb,show u 2 + u 1 + 3 * u 0 ≤ _ from by linarith,?_⟩
  have hrej := h.reject
  dsimp only at hrej
  rw [he,ht] at hrej
  rcases hrej with ⟨h₁,⟨_,h₂⟩|h₂⟩|⟨_,r,h₁,a,b,t,y,h₂,_⟩
  · simp only [Multiset.sum_cons,Multiset.sum_zero] at h₁
    refine ⟨show 0.631312 ≤ u 2+u 1+4*u 0 from by linarith,fun hp => ?_⟩
    exact h₂ ⟨u 2,u 1,by rw [Multiset.cons_swap (u 1) (u 2)],hb.1 (by decide),
      hb.1 (by decide),hb.2.2 _,hp⟩
  · exact (h₂.1 hc).elim
  rw [h₂] at h₁
  have := congrArg Multiset.card h₁
  simp at this

theorem open_of_test {a b t : ℝ} (ht : t ≤ b) (hb : b ≤ a)
    (hf : test (t ::ₘ b ::ₘ a ::ₘ 0)) : OpenThree a b t := by
  by_cases hg : a+b+4*t ≤ 0.631312
  · exact .inr hg
  have hs := hf t (b ::ₘ a ::ₘ 0) rfl (by simp [ht,ht.trans hb])
  obtain ⟨c,d,he,_,hcd,_,hp⟩ := (hs.1 (by
    simp only [Multiset.sum_cons,Multiset.sum_zero]
    linarith)).1 (by simp)
  have h₁ : b ∈ c ::ₘ d ::ₘ (0:Multiset ℝ) := he ▸ Multiset.mem_cons_self ..
  have h₂ : d ∈ b ::ₘ a ::ₘ (0:Multiset ℝ) := he.symm ▸
    Multiset.mem_cons_of_mem (Multiset.mem_cons_self ..)
  simp only [Multiset.mem_cons,Multiset.notMem_zero,or_false] at h₁ h₂
  have e : d = b := by rcases h₁ with h|h <;> rcases h₂ with k|k <;> linarith
  subst d
  rw [Multiset.cons_swap c b,Multiset.cons_inj_right,Multiset.cons_inj_left] at he
  exact .inl (he.symm ▸ hp)

theorem Hit.firstThree (h : Hit P x w f s) (hm : Wang2.Tail.Measure P x w 0.195)
    (hc : s.card = 5) :
    let u := fun i => x (s.orderEmbOfFin hc i)
    u 4+u 3+3*u 2 ≤ 0.613 ∧ OpenThree (u 4) (u 3) (u 2) := by
  intro u
  let e := s.orderEmbOfFin hc
  let R := s.filter (e 2 ≤ ·)
  have he : R.val.map x = u 2 ::ₘ u 3 ::ₘ u 4 ::ₘ 0 := by
    rw [show R = (Ici 2).map e.toEmbedding from top_map (s.map_orderEmbOfFin_univ hc) 2,
      Finset.map_val,Multiset.map_map,show (Ici (2:Fin 5)).val = 2 ::ₘ 3 ::ₘ 4 ::ₘ 0 by decide]
    rfl
  have hr : R.card = 3 := by
    have hh := congrArg Multiset.card he
    simp only [Multiset.card_map,Multiset.card_cons,Multiset.card_zero] at hh
    exact hh
  have ho : Odd R.card := by rw [hr]; decide
  have hg := h.cubes R (filter_subset ..) (by simpa) (u 2)
    (fun i hi => h.ordered _ (s.orderEmbOfFin_mem hc 2) i (mem_filter.mp hi).1
      (mem_filter.mp hi).2) (by simp)
  rw [sum_eq_multiset_sum,he] at hg
  simp only [Multiset.sum_cons,Multiset.sum_zero] at hg
  have hf : test (R.val.map x) := h.before _ (s.orderEmbOfFin_mem hc 2) ho
    (fun he => by change R = s at he; rw [he,hc] at hr; contradiction)
  rw [he] at hf
  have hu : Monotone u := (h.base hm hc).1
  exact ⟨by linarith,open_of_test (hu (by decide)) (hu (by decide)) hf⟩

theorem watch_ordered {a b t y p c d u v : ℝ} (h : p ≤ y) (h₁ : y ≤ t) (h₂ : t ≤ b)
    (h₃ : b ≤ a) (hp : p ≤ v) (hv : v ≤ u) (hu : u ≤ d) (hd : d ≤ c)
    (he : p ::ₘ y ::ₘ t ::ₘ b ::ₘ a ::ₘ 0 = p ::ₘ v ::ₘ u ::ₘ c ::ₘ d ::ₘ (0:Multiset ℝ))
    (hw : Watch c d u v p) : Watch a b t y p := by
  rw [Multiset.cons_swap c d] at he
  have hg : [p,y,t,b,a].Perm [p,v,u,d,c] := Multiset.coe_eq_coe.mp he
  have hg' := hg.eq_of_pairwise (le:=(· ≤ ·)) (fun _ _ _ _ => le_antisymm)
    (by simp; grind) (by simp; grind)
  simp only [List.cons.injEq,true_and,and_true] at hg'
  obtain ⟨rfl,rfl,rfl,rfl⟩ := hg'
  exact hw

theorem Hit.five (h : Hit P x w f s) (hm : Wang2.Tail.Measure P x w 0.195)
    (hc : s.card = 5) :
    let u := fun i => x (s.orderEmbOfFin hc i)
    Five u ∨ Extra u := by
  intro u
  have he : s.val.map x = u 0 ::ₘ u 1 ::ₘ u 2 ::ₘ u 3 ::ₘ u 4 ::ₘ 0 := by
    rw [mapped x hc,show (univ : Finset (Fin 5)).val = 0 ::ₘ 1 ::ₘ 2 ::ₘ 3 ::ₘ 4 ::ₘ 0 by decide]
    rfl
  have ht : x (s.min' h.ne) = u 0 := congrArg x (orderEmbOfFin_zero hc (by decide)).symm
  obtain hb := h.base hm hc
  have hu : Monotone u := hb.1
  have hg := h.gap
  rw [sum_eq_multiset_sum,he,ht] at hg
  simp only [Multiset.sum_cons,Multiset.sum_zero] at hg
  have g : u 4+u 3+u 2+u 1+3*u 0 ≤ 0.613 := by linarith
  have hrej := h.reject
  dsimp only at hrej
  rw [he,ht] at hrej
  rcases hrej with ⟨h₁,h₂|h₂⟩|⟨h₁,r,hr,a,b,t,y,h₂,hy,h₃,h₄,h₅,h₆⟩
  · exact False.elim (by have := h₂.1;omega)
  · simp only [Multiset.sum_cons,Multiset.sum_zero] at h₁
    obtain ⟨hp,hq⟩ := h.firstThree hm hc
    exact .inl ⟨hb,hp,g,by linarith,hq,h₂.2.2⟩
  simp only [Multiset.sum_cons,Multiset.sum_zero] at h₁
  rw [h₂] at hr
  have hw := watch_ordered (hu (by decide)) (hu (by decide)) (hu (by decide)) (hu (by decide))
    hy h₃ h₄ h₅ hr h₆
  exact .inr ⟨hb,g,by linarith,hw⟩

def Seven (u : Fin 7 → ℝ) : Prop :=
  Base u ∧ u 6+u 5+3*u 4 ≤ 0.613 ∧ u 6+u 5+u 4+u 3+3*u 2 ≤ 0.613 ∧
  u 6+u 5+u 4+u 3+u 2+u 1+3*u 0 ≤ 0.613 ∧
  0.631312 ≤ u 6+u 5+u 4+u 3+u 2+u 1+4*u 0 ∧
  (2.506936 ≤ 4*(u 6+u 5+u 4+u 3+u 2+u 1)+15*u 0 ∨
   0.667936 ≤ u 6+u 5+u 4+u 3+u 2+u 1+5*u 0)

theorem Hit.seven (h : Hit P x w f s) (hm : Wang2.Tail.Measure P x w 0.195)
    (hc : s.card = 7) : Seven (fun i => x (s.orderEmbOfFin hc i)) := by
  let e := s.orderEmbOfFin hc
  let u := fun i => x (e i)
  have he : s.val.map x = u 0 ::ₘ u 1 ::ₘ u 2 ::ₘ u 3 ::ₘ u 4 ::ₘ u 5 ::ₘ u 6 ::ₘ 0 := by
    rw [mapped x hc,show (univ : Finset (Fin 7)).val =
      0 ::ₘ 1 ::ₘ 2 ::ₘ 3 ::ₘ 4 ::ₘ 5 ::ₘ 6 ::ₘ 0 by decide]
    rfl
  have ht : x (s.min' h.ne) = u 0 := congrArg x (orderEmbOfFin_zero hc (by decide)).symm
  obtain ⟨hw,h7,_⟩ := h.narrow (by omega) (by omega)
  have h7' := h7 hc
  have hg := h.gap
  rw [sum_eq_multiset_sum] at hg
  rw [he,ht] at hg hw h7'
  simp only [Multiset.sum_cons,Multiset.sum_zero] at hg hw h7'
  change Seven u
  refine ⟨h.base hm hc,?_,?_,by linarith,by linarith,?_⟩
  · let R := s.filter (e 4 ≤ ·)
    have he' : R.val.map x = u 4 ::ₘ u 5 ::ₘ u 6 ::ₘ 0 := by
      rw [show R = (Ici 4).map e.toEmbedding from top_map (s.map_orderEmbOfFin_univ hc) 4,
        Finset.map_val,Multiset.map_map,show (Ici (4:Fin 7)).val = 4 ::ₘ 5 ::ₘ 6 ::ₘ 0 by decide]
      rfl
    have hr : R.card = 3 := by
      have hh := congrArg Multiset.card he'
      simp only [Multiset.card_map,Multiset.card_cons,Multiset.card_zero] at hh
      exact hh
    have hg' := h.cubes R (filter_subset ..) (by rw [hr]; decide) (u 4)
      (fun j hj => h.ordered _ (s.orderEmbOfFin_mem hc 4) j (mem_filter.mp hj).1
        (mem_filter.mp hj).2) (by simp)
    rw [sum_eq_multiset_sum,he'] at hg'
    simp only [Multiset.sum_cons,Multiset.sum_zero] at hg'
    linarith only [hg']
  · let R := s.filter (e 2 ≤ ·)
    have he' : R.val.map x = u 2 ::ₘ u 3 ::ₘ u 4 ::ₘ u 5 ::ₘ u 6 ::ₘ 0 := by
      rw [show R = (Ici 2).map e.toEmbedding from top_map (s.map_orderEmbOfFin_univ hc) 2,
        Finset.map_val,Multiset.map_map,show (Ici (2:Fin 7)).val = 2 ::ₘ 3 ::ₘ 4 ::ₘ 5 ::ₘ 6 ::ₘ 0 by decide]
      rfl
    have hr : R.card = 5 := by
      have hh := congrArg Multiset.card he'
      simp only [Multiset.card_map,Multiset.card_cons,Multiset.card_zero] at hh
      exact hh
    have hg' := h.cubes R (filter_subset ..) (by rw [hr]; decide) (u 2)
      (fun j hj => h.ordered _ (s.orderEmbOfFin_mem hc 2) j (mem_filter.mp hj).1
        (mem_filter.mp hj).2) (by simp)
    rw [sum_eq_multiset_sum,he'] at hg'
    simp only [Multiset.sum_cons,Multiset.sum_zero] at hg'
    linarith only [hg']
  rcases h7' with h'|h'
  · left;linarith only [h']
  right;linarith only [h']

end EXBrick.Motion.Lane

end

section

/-
Rows for the three-label pass rule, in the same units as the
integer certificates.
-/
noncomputable section
namespace EXBrick.Motion.Charts
open SW613.Cones Form Lane

variable {n : ℕ} (a b t X : Form n) (u : Fin n → ℝ)

def rowA : Clause n :=
  [(times 2 (b + times 3 t) + a,lit 1003000),
   (b + times 3 t + times 3 a,lit 1002456)]

def rowPair : Clause n :=
  [(times 2 (a+b+t) + times 2 t,lit 1003000),
   (a+b+t+times 6 t,lit 1002456),
   (times 6 t,lit 666896)]

def rowLate : Clause n :=
  [(times 2 (b+t),lit 490886),(a+times 2 t,lit 390000),
    (a+times 2 t+(b+t),lit 626880),(times 2 (a+times 2 t)+(b+t),lit 1003000),
    (X + lit 335560+(b+t),lit 1003000)]

def rowHigh : Clause n :=
  [(a+times 2 t,lit 390000),(times 21 (b+t)+times 14 X,lit 10527552),
   (a+times 2 t+(b+t),lit 626880),(times 2 (a+times 2 t)+(b+t),lit 1003000),
   (times 3 (a+times 2 t) + times 9 (b+t) + times 7 X,lit 6016872),
   (lit 335560 + (b+t),lit 626880),(times 2 (lit 335560)+(b+t),lit 1003000),
   (times 3 (lit 335560) + times 9 (b+t) + times 7 X,lit 6016872)]

def choices : List (Clause n) :=
  [[(b+times 3 t,lit 390000)],rowA a b t ++ rowLate a b t (b+times 3 t),
    rowPair a b t ++ rowLate a b t (a+b+t),rowA a b t ++ rowHigh a b t (b+times 3 t),
    rowPair a b t ++ rowHigh a b t (a+b+t),rowPair a b t ++ [(a+b+t,lit 390000)]]

def earlier : List (Clause n) :=
  choices a b t ++ [[(a+b+times 4 t,lit 631312)]]

theorem rowA_iff : Satisfies u (rowA a b t) ↔ lowA (a.val u) (b.val u) (t.val u) := by
  simp only [rowA,sat_cons,sat_nil,and_true,val_plus,val_times,val_lit,lowA]
  norm_num

theorem rowPair_iff :
    Satisfies u (rowPair a b t) ↔ lowPair (a.val u) (b.val u) (t.val u) := by
  simp only [rowPair,sat_cons,sat_nil,and_true,val_plus,val_times,val_lit,lowPair]
  norm_num

theorem rowLate_iff :
    Satisfies u (rowLate a b t X) ↔ late (a.val u) (b.val u) (t.val u) (X.val u) := by
  simp only [rowLate,sat_cons,sat_nil,and_true,val_plus,val_times,val_lit,late]
  norm_num

theorem rowHigh_iff :
    Satisfies u (rowHigh a b t X) ↔ high (a.val u) (b.val u) (t.val u) (X.val u) := by
  simp only [rowHigh,sat_cons,sat_nil,and_true,val_plus,val_times,val_lit,high]
  norm_num

theorem choices_iff : (∃ q ∈ choices a b t, Satisfies u q) ↔
    Permit (a.val u) (b.val u) (t.val u) := by
  simp [choices]
  simp only [
    sat_append,rowLate_iff,rowPair_iff,rowA_iff,rowHigh_iff,sat_cons,sat_nil,and_true,
    val_plus,val_times,val_lit,Permit]
  norm_num

theorem earlier_iff : (∃ q ∈ earlier a b t, Satisfies u q) ↔
    OpenThree (a.val u) (b.val u) (t.val u) := by
  simp only [earlier,List.mem_append,or_and_right,exists_or,choices_iff,List.mem_singleton,
    exists_eq_left,sat_cons,sat_nil,and_true,val_plus,val_times,val_lit,OpenThree]
  norm_num

def decisions : List (Clause 3) := choices (axis 2) (axis 1) (axis 0)

def rules3 (k : ℕ) : List Row :=
  match decisions[k]? with
  | some q => encode q
  | none => [unitRow.flip]

theorem block3 : Rules Three rules3 := by
  intro i u hu hh
  rw [rules3] at hh
  split at hh
  · rename_i q hq
    exact hu.2.2.2 ((choices_iff (axis 2) (axis 1) (axis 0) u).mp
      ⟨q,List.mem_of_getElem? hq,encoded hh⟩)
  have h := hh _ (List.mem_singleton_self _)
  rw [flip_eval,unit_eval] at h
  norm_num at h

def previous : List (Clause 5) := earlier (axis 4) (axis 3) (axis 2)

theorem blockEarlier (z : ℕ) : Blocks Five (rebut previous z) := by
  intro u hu hh
  exact rebut_false hh ((earlier_iff (axis 4) (axis 3) (axis 2) u).mpr hu.2.2.2.2.1)

end EXBrick.Motion.Charts
end

end

section

/-
The first five bits, starting at the largest label, select the
elements of the third bin. The sixth bit sends the reserve there.
-/
noncomputable section
namespace EXBrick.Motion.Charts
open Lane Form

def fiveChoice (m : ℕ) : Choice 5 :=
  let a := Bin.empty.put 4 (m.testBit 0)
  let b := a.put 3 (m.testBit 1)
  let c := b.put 2 (m.testBit 2)
  let d := c.put 1 (m.testBit 3)
  let e := d.put 0 (m.testBit 4)
  ⟨e,m.testBit 5⟩

def fiveSum : Form 5 := axis 4 + axis 3 + axis 2 + axis 1 + axis 0

def caseFive (i j : ℕ) : Clause 5 :=
  if i = j then (fiveChoice i).cheap fiveSum (axis 0) true else
    (fiveChoice i).bridge (fiveChoice j) fiveSum (axis 0)

def rules5 (z : ℕ) : List SW613.Cones.Row :=
  if z < 65536 then encode (caseFive (z &&& 255) (z >>> 8)) else rebut previous (z-65536)

theorem caseFive_ok (i j : ℕ) (u : Fin 5 → ℝ) (hu : Base u) (h : Satisfies u (caseFive i j)) :
    Fits (u 0 ::ₘ u 1 ::ₘ u 2 ::ₘ u 3 ::ₘ u 4 ::ₘ 0) (u 0) := by
  have he : ((fiveChoice i).bin.source u).sum = fiveSum.val u := by
    change (u 0 ::ₘ u 1 ::ₘ u 2 ::ₘ u 3 ::ₘ u 4 ::ₘ (0:Multiset ℝ)).sum = _
    simp only [Multiset.sum_cons,Multiset.sum_zero,fiveSum,val_plus,val_axis]
    ring
  have hp (k) : 0 ≤ u k := le_trans (by norm_num) (hu.2.1 k)
  rw [caseFive] at h
  split at h
  · exact Choice.cheap_fits h hp he
  exact Choice.bridge_fits h hp he rfl

theorem block5 : Rules Five rules5 := by
  intro z u hu hr
  rw [rules5] at hr
  split at hr
  · exact hu.2.2.2.2.2 (caseFive_ok _ _ u hu.1 (encoded hr))
  exact blockEarlier _ u hu hr

end EXBrick.Motion.Charts
end

end

section

/-
Initial half-spaces for the three small stopping regions.
-/
noncomputable section
namespace EXBrick.Motion.Charts
open SW613.Cones Form Lane

variable {n : ℕ} {u : Fin n → ℝ} {q : Clause n}

def modest (q : Clause n) : Bool := q.all (fun p => decide (p.1.cap + p.2.cap < B))

theorem holds_of_sat (hq : modest q = true) (hs : Satisfies u q) :
    Holds u (encode q) := by
  intro r hr
  obtain ⟨⟨a,b⟩,hp,rfl⟩ := List.mem_map.mp hr
  exact (leRow_iff (of_decide_eq_true (List.all_eq_true.mp hq _ hp))).mpr (hs _ hp)

def start3 : Clause 3 :=
  let a : Form 3 := Form.axis 2
  let b : Form 3 := Form.axis 1
  let t : Form 3 := Form.axis 0
  [(t,b),(b,a),(a,lit 195000),(lit 10050,t),
    (lit 631312,a+b+times 4 t),(a+b+times 3 t,lit 613000)]

def start5 : Clause 5 :=
  let a : Form 5 := Form.axis 4
  let b : Form 5 := Form.axis 3
  let c : Form 5 := Form.axis 2
  let y : Form 5 := Form.axis 1
  let t : Form 5 := Form.axis 0
  [(t,y),(y,c),(c,b),(b,a),(a,lit 195000),(lit 10050,t),
    (lit 631312,a+b+c+y+times 4 t),
    (a+b+times 3 c,lit 613000),(a+b+c+y+times 3 t,lit 613000)]

def startE : Clause 5 :=
  let a : Form 5 := Form.axis 4
  let b : Form 5 := Form.axis 3
  let c : Form 5 := Form.axis 2
  let y : Form 5 := Form.axis 1
  let t : Form 5 := Form.axis 0
  [(t,y),(y,c),(c,b),(b,a),(a,lit 195000),(lit 10050,t),
    (a+times 2 b+times 6 c,lit 1003000),(b+c,lit 245443),(b+times 2 c,lit 334334),
    (lit 500936,t+times 2 b+times 2 y),(lit 390000,b+c+times 2 y),
    (a+b+c+y+times 4 t,lit 631312),
    (lit 1503936,times 5 b+times 2 c+times 7 y),(a+b+c+y+times 3 t,lit 613000)]

def startF : Clause 5 :=
  let a : Form 5 := Form.axis 4
  let b : Form 5 := Form.axis 3
  let c : Form 5 := Form.axis 2
  let y : Form 5 := Form.axis 1
  let t : Form 5 := Form.axis 0
  [(t,y),(y,c),(c,b),(b,a),(a,lit 195000),(lit 10050,t),
    (lit 1003000,a+times 2 b+times 6 c),(b+c,lit 245443),
    (a+times 2 b+times 2 c,lit 667440),
    (lit 500936,t+times 2 b+times 2 y),(lit 390000,b+c+times 2 y),
    (a+b+c+y+times 4 t,lit 631312),
    (lit 1503936,times 5 b+times 2 c+times 7 y),(a+b+c+y+times 3 t,lit 613000),
    (a+b+times 2 c,lit 501500),(a+b+times 7 c,lit 1002456),
    (a+times 2 c,lit 390000),(times 2 a+b+times 5 c,lit 1003000),
    (lit 1503936,times 2 a+times 5 b+times 2 c+times 3 y)]

def sevenRows : Clause 7 :=
  let a : Form 7 := Form.axis 6
  let b : Form 7 := Form.axis 5
  let c : Form 7 := Form.axis 4
  let d : Form 7 := Form.axis 3
  let e : Form 7 := Form.axis 2
  let y : Form 7 := Form.axis 1
  let t : Form 7 := Form.axis 0
  [(t,y),(y,e),(e,d),(d,c),(c,b),(b,a),(a,lit 195000),(lit 10050,t),
    (lit 631312,a+b+c+d+e+y+times 4 t),
    (a+b+times 3 c,lit 613000),(a+b+c+d+times 3 e,lit 613000),
    (a+b+c+d+e+y+times 3 t,lit 613000)]

def topSix : Form 7 := Form.axis 6+Form.axis 5+Form.axis 4+Form.axis 3+Form.axis 2+Form.axis 1

def startT : Clause 7 := sevenRows ++ [(lit 2506936,times 4 topSix+times 15 (Form.axis 0))]

def startX : Clause 7 :=
  sevenRows ++ [(times 4 topSix+times 15 (Form.axis 0),lit 2506936),
    (lit 667936,topSix+times 5 (Form.axis 0))]

def absurdRows (_ : ℕ) := [unitRow.flip]

theorem blockAny (Y : Zone n) : Rules Y absurdRows := by
  intro i u _ hh
  have h := hh _ (List.mem_singleton_self _)
  rw [flip_eval,unit_eval] at h
  norm_num at h

end EXBrick.Motion.Charts
end

end

section

/-
Initial half-spaces for the three small stopping regions.
-/
noncomputable section
namespace EXBrick.Motion.Charts
open SW613.Cones Form Lane

theorem inside3 {u : Fin 3 → ℝ} (h : Three u) : Inside Three (encode start3) u := by
  refine ⟨h,holds_of_sat (q:=start3) (by decide +kernel) ?_⟩
  obtain ⟨⟨hm,hl,hc⟩,hg,hw,_⟩ := h
  simp only [start3,sat_cons,sat_nil,and_true,val_plus,val_times,val_lit,val_axis]
  exact ⟨hm (by decide),hm (by decide),by linarith [hc 2],by linarith [hl 0],
    by push_cast; linarith,by push_cast; linarith⟩

theorem inside5 {u : Fin 5 → ℝ} (h : Five u) : Inside Five (encode start5) u := by
  refine ⟨h,holds_of_sat (q:=start5) (by decide +kernel) ?_⟩
  obtain ⟨⟨hm,hl,hc⟩,hg,hw,ht,_⟩ := h
  simp only [start5,sat_cons,sat_nil,and_true,val_plus,val_times,val_lit,val_axis]
  exact ⟨hm (by decide),hm (by decide),hm (by decide),hm (by decide),by linarith [hc 4],
    by linarith [hl 0],by push_cast; linarith,by push_cast; linarith,by push_cast; linarith⟩

end EXBrick.Motion.Charts
end

end

section

/-
Initial half-spaces for the three small stopping regions.
-/
noncomputable section
namespace EXBrick.Motion.Charts
open SW613.Cones Form Lane

theorem insideExtra {u : Fin 5 → ℝ} (h : Extra u) :
    Inside Extra (encode startE) u ∨ Inside Extra (encode startF) u := by
  have horig := h
  obtain ⟨⟨hm,hl,hc⟩,hg,hw,X,hf,⟨h₁,h₂,_,h₄,h₅⟩,hv,h₆,h₇,h₈⟩ := h
  by_cases ha : u 4+2*u 3+6*u 2 ≤ 1.003
  · left
    refine ⟨horig,holds_of_sat (q:=startE) (by decide +kernel) ?_⟩
    simp only [startE,sat_cons,sat_nil,and_true,val_plus,val_times,val_lit,val_axis]
    push_cast
    exact ⟨hm (by decide),hm (by decide),hm (by decide),hm (by decide),by linarith only [hc 4],
      by linarith only [hl 0],by linarith only [ha],by linarith only [h₁],
      by linarith only [ha,hm (by decide : (3:Fin 5) ≤ 4)],by linarith only [h₈],
      by linarith only [hv],by linarith only [hw],by linarith only [h₆],by linarith only [hg]⟩
  right
  refine ⟨horig,holds_of_sat (q:=startF) (by decide +kernel) ?_⟩
  rcases hf with ⟨_,h₀,_⟩|⟨rfl,h₀,h₀',_⟩
  · linarith only [h₀,ha]
  simp only [startF,sat_cons,sat_nil,and_true,val_plus,val_times,val_lit,val_axis]
  push_cast
  exact ⟨hm (by decide),hm (by decide),hm (by decide),hm (by decide),by linarith only [hc 4],
    by linarith only [hl 0],by linarith only [ha],by linarith only [h₁],
    by linarith only [h₅],by linarith only [h₈],by linarith only [hv],
    by linarith only [hw],by linarith only [h₆],by linarith only [hg],
    by linarith only [h₀],by linarith only [h₀'],by linarith only [h₂],by linarith only [h₄],
    by linarith only [h₇]⟩

end EXBrick.Motion.Charts
end

end

section

/-
Initial half-spaces for the three small stopping regions.
-/
noncomputable section
namespace EXBrick.Motion.Charts
open SW613.Cones Form Lane

theorem insideSeven {u : Fin 7 → ℝ} (h : Seven u) :
    Inside Seven (encode startT) u ∨ Inside Seven (encode startX) u := by
  have horig := h
  obtain ⟨⟨hm,hl,hc⟩,h₁,h₂,h₃,h₄,h₅⟩ := h
  have hs : Satisfies u sevenRows := by
    simp only [sevenRows,sat_cons,sat_nil,and_true,val_plus,val_times,val_lit,val_axis]
    push_cast
    exact ⟨hm (by decide),hm (by decide),hm (by decide),hm (by decide),hm (by decide),hm (by decide),
      by linarith only [hc 6],by linarith only [hl 0],by linarith only [h₄],
      by linarith only [h₁],by linarith only [h₂],by linarith only [h₃]⟩
  by_cases ha : 2.506936 ≤ 4*(u 6+u 5+u 4+u 3+u 2+u 1)+15*u 0
  · left
    refine ⟨horig,holds_of_sat (q:=startT) (by decide +kernel) ?_⟩
    rw [startT,sat_append]
    refine ⟨hs,?_⟩
    simp only [sat_cons,sat_nil,and_true,topSix,val_plus,val_times,val_lit,val_axis]
    push_cast
    linarith only [ha]
  right
  refine ⟨horig,holds_of_sat (q:=startX) (by decide +kernel) ?_⟩
  rw [startX,sat_append]
  refine ⟨hs,?_⟩
  simp only [sat_cons,sat_nil,and_true,topSix,val_plus,val_times,val_lit,val_axis]
  push_cast
  exact ⟨by linarith only [ha],by linarith only [h₅.resolve_left ha]⟩

end EXBrick.Motion.Charts
end

end
