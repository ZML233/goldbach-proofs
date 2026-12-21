import Mathlib
import Conjectures.ArxivProblems.CoverSchedule.Packing
import Conjectures.ArxivProblems.CoverSchedule.Fragments
import Conjectures.ArxivProblems.CoverSchedule.Thinning

namespace SC21
open Finset
open scoped Classical
noncomputable section
variable {n d N l : ℕ} {h : Stage d N l}
variable {i j m k : ℕ} {v : Fin n} {b : Bool} {Z W : Hist n} {T S : Pt n}

variable {p t : ℝ} {K H : Fam n} {C : Hist n → Pt n → Pt n}
lemma shield_weight (h : Stage d N l) (k : ℕ) (hk : k ≤ l) :
    1 ≤ DD d ^ (2*l) * gamma d ^ k := by
  have g : gamma d ^ l ≤ gamma d ^ k :=
    pow_le_pow_of_le_one h.gp.le h.gu hk
  have ep : DD d ^ (2*l) * gamma d ^ l = 1 := by
    rw [pow_mul,gamma,←mul_pow,←mul_pow,mul_one_div_cancel h.dp.ne', one_pow,one_pow]
  exact ep.ge.trans (mul_le_mul_of_nonneg_left g (pow_nonneg h.dp.le _))

theorem heavy_shift (h : Stage d N l) (K H : Fam n) (p : ℝ)
    (hC : ∀ Z U, (C Z U).card ≤ 16*d^2)
    (hK : ∀ U, Known (2*U.card+1) (fun Z => C Z U))
    (X T : Pt n) (ht : T.card < l) :
    rolls n h (fun Z => ind (finalR l Z = X ∧ tooHeavy K H p d N l C Z T)) ≤
    2 * DD d ^ (2*l) * rolls n h (fun Z => ind (finalR l Z = X ∧
      heavy K (restrictH H (live (2*T.card) Z)) p d N T)) := by
  let f := fun (M B : Pt n) => ind (B = X ∧ heavy K (restrictH H M) p d N T)
  have s := pay_all one_pay h true f (fun _ _ => ind_nn _) C hC hK T ht
  rw [mul_comm (2:ℝ),mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left s (pow_nonneg h.dp.le _))
  rw [← Avg.mul]
  apply Avg.mono
  intro Z _
  change ind _ ≤ DD d ^ (2*l) * (gamma d ^ (shield C Z T ∩ finalR l Z).card *
    ind (finalR l Z = X ∧ heavy K (restrictH H (mask C Z T)) p d N T))
  by_cases e : finalR l Z = X ∧ tooHeavy K H p d N l C Z T
  · rw [ind_of e,ind_of (show finalR l Z = X ∧ heavy K (restrictH H (mask C Z T)) p d N T
      from ⟨e.1,e.2.2⟩),mul_one]
    exact shield_weight h _ e.2.1
  rw [ind_not e]
  exact mul_nonneg (pow_nonneg h.dp.le _) (mul_nonneg (pow_nonneg h.gp.le _) (ind_nn _))


theorem light_shift (h : Stage d N l) (K H : Fam n) (p : ℝ)
    (hC : ∀ Z U, (C Z U).card ≤ 16*d^2)
    (hK : ∀ U, Known (2*U.card+1) (fun Z => C Z U))
    (Y T : Pt n) (ht : T.card < l) :
    rolls n h (fun Z => ind (lightEvent K H p d N T Y (mask C Z T)
      (layer (2*T.card) false Z))) ≤
    2 * rolls n h (fun Z => rolls n h (fun W =>
      ind (lightEvent K H p d N T Y (live (2*T.card) Z) (layer (2*T.card) false W)))) := by
  let F := fun Z R => ind (lightEvent K H p d N T Y (mask C Z T) R)
  have hk : Known (2*T.card) F := by
    intro Z W u
    have mw : mask C Z T = mask C W T := mask_known hK T u
    unfold F; rw [mw]
  have a := roll_fresh h (by omega : 2*T.card < 2*l) F hk
  let f := fun (M _ : Pt n) => rolls n h (fun W =>
    ind (lightEvent K H p d N T Y M (layer (2*T.card) false W)))
  have s := pay_all one_pay h false f
    (fun _ _ => Avg.ind_nonneg _ _) C hC hK T ht
  refine a.trans_le ?_
  simpa only [pay,seenB,Bool.false_eq_true,ite_false,inter_empty,card_empty,pow_zero,
    one_mul, F,f,mask,shield] using s

end
end SC21

namespace SC21
open Finset
open scoped Classical
noncomputable section

variable {n d N l : ℕ} {K H : Fam n} {p t W b : ℝ}

lemma flag_price_one (h : Stage d N l) (K H : Fam n) (p : ℝ) (T : Pt n) :
    zeta d l * rolls n h (fun Z => ind (flagged h K H p (finalR l Z) T)) ≤
      rolls n h (fun Z => ind (T.card < l ∧
        heavy K (restrictH H (live (2*T.card) Z)) p d N T)) := by
  let A := rolls n h
  let bad := fun Z : Hist n => heavy K (restrictH H (live (2*T.card) Z)) p d N T
  let f := fun Z : Hist n => ind (flagged h K H p (finalR l Z) T)
  let g := fun Z : Hist n => ind (T.card < l ∧ bad Z)
  change zeta d l * A f ≤ A g
  rw [A.fiber (finalR l) f,A.fiber (finalR l) g,mul_sum]
  apply sum_le_sum
  intro X _
  have he : A (fun Z => ind (finalR l Z = X) * f Z) =
      A (fun Z => ind (finalR l Z = X)) * ind (flagged h K H p X T) := by
    rw [← A.mul']
    apply A.congr
    intro Z _
    exact ind_move (fun h' => by unfold f; rw [h'])
  rw [he]
  by_cases hf : flagged h K H p X T
  · rw [ind_of hf,mul_one]
    apply hf.2.le.trans
    apply A.mono
    intro Z _
    unfold g bad
    rw [← ind_mul]
    exact ind_mono (fun h' => ⟨h'.1,hf.1,h'.2⟩)
  rw [ind_not hf,mul_zero,mul_zero]
  exact A.nonneg (fun _ _ => mul_nonneg (ind_nn _) (ind_nn _))

lemma flag_price (law : Law K p t) (h : Stage d N l) (hr : rankLE H d)
    (hw : 0 < W) (hu : W ≤ 1) (hh : prob K t (hit H) ≤ rare N * W)
    (hb : 0 < b) (hs : b ≤ rho (p/8) * (1/DD d)^(3*l+4)) :
    rolls n h (fun Z => ∑ T : Pt n, ind (flagged h K H p (finalR l Z) T) * b^T.card) ≤
      W/100 := by
  let A := rolls n h
  let G := fun Z : Hist n => fun m : ℕ => restrictH H (live (2*m) Z)
  let chargeAt := fun Z : Hist n => fun T : Pt n =>
    ind (T.card < l ∧ heavy K (G Z T.card) p d N T) * b^T.card
  have hh' : ∀ Z, (∑ T : Pt n, chargeAt Z T) ≤ zeta d l * (W/100) :=
    fun Z => sum_heavy law h.hd h.hl h.hld h.hN h.hNd hw hu hr hh (G Z)
      (fun _ => filter_subset _ _) hb hs
  apply le_of_mul_le_mul_left _ h.zp
  apply le_trans _ (A.le_const (fun Z _ => hh' Z))
  rw [A.sum,A.sum,mul_sum]
  apply sum_le_sum
  intro T _
  unfold chargeAt G
  rw [A.mul',A.mul',← mul_assoc]
  exact mul_le_mul_of_nonneg_right (flag_price_one h K H p T) (pow_nonneg hb.le _)

lemma book_point {Ω : Type} {A : Avg Ω} {f g : Ω → ℝ} {c W : ℝ}
    (hw : 0 < W) (hc : 0 < c) (hf : A f ≤ (7/8:ℝ)*c*W)
    (hg : (9/10:ℝ)*W ≤ A g) (hn : ∀ i, 0 ≤ f i) :
    ∃ i, 0 < g i ∧ f i ≤ c * g i := by
  have hlt : A f < A (fun i => c * g i) := by
    rw [A.mul]
    refine hf.trans_lt (lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hg hc.le))
    linarith [mul_pos hc hw]
  by_contra hn'
  apply hlt.not_ge
  apply A.mono
  intro i _
  by_cases hp : 0 < g i
  · exact le_of_not_gt (fun hh => hn' ⟨i,hp,hh.le⟩)
  exact (mul_nonpos_of_nonneg_of_nonpos hc.le (le_of_not_gt hp)).trans (hn i)

theorem booked (bill : BillProp) : StepProp := by
  intro n d N l K H p t b w law h hr hk he hp hb hs hw hh
  have hc : 0 < DD d * b / eta d N l := div_pos (mul_pos h.dp hb) h.ep
  have hu : DD d * b / eta d N l ≤ (1/DD d)^4 := by
    have hs' : rho (p/8) ≤ 1 := (rho_le _).trans (by linarith [law.pu])
    apply hs.trans
    apply le_trans (mul_le_of_le_one_left (pow_nonneg h.turn.1.le _) hs')
    exact pow_le_pow_of_le_one h.turn.1.le h.turn.2 (by omega)
  have hf := flag_price law h hr hw hp.2.1 hh hc hs
  obtain ⟨F,g,hF,hg⟩ := clip_pack h.hd hr he hp hb h.ep h.eu hu (rolls n h)
    (finalR l) (roll_B h) (flagged h K H p) hf
  have hP := bill law h hr hk he hw hp.2.1 hh F (fun X => ⟨(hF X).1,(hF X).2.2⟩)
  have h0 : 0 < rare N ^ 2 := by unfold rare; positivity
  obtain ⟨Z,hz,hZ⟩ := book_point hw h0 hP hg (fun _ => pn K law.tp _)
  let X := finalR l Z
  exact ⟨F X,g X,(hF X).1.trans (filter_subset _ _),(hF X).2.1,hz,hZ⟩

end
end SC21

namespace SC21
open Finset
open scoped Classical
noncomputable section

variable {n d N l : ℕ} {K H : Fam n} {p : ℝ}
variable {E X Y : Pt n}

lemma pick_aux (h : Stage d N l) (X : Pt n) (v : Fin n) {i : ℕ} (hi : i < 2*l) :
    rolls n h (fun Z => ind (finalR l Z = X ∧ (i,true,v) ∉ Z)) =
      gamma d * rolls n h (fun Z => ind (finalR l Z = X)) := by
  let A := rolls n h
  let f := fun Z => ind (finalR l Z = X)
  have he : A (fun Z => ind ((i,true,v) ∈ Z) * f Z) = (1-gamma d) * A f := by
    refine aux_force h hi v f ?_
    intro Z W hw
    have hx : ∀ x ∈ W, x.2.1 = true := fun x h => by rw [mem_singleton.mp (hw h)]
    have ha : finalR l (Z ∪ W) = finalR l Z := by simpa [seenB] using view_add_aux hx true l Z
    unfold f
    rw [ha]
  calc
    _ = A (fun Z => f Z - ind ((i,true,v) ∈ Z) * f Z) := by
      apply A.congr
      intro Z _
      by_cases hx : finalR l Z = X <;> by_cases h' : (i,true,v) ∈ Z <;> simp [f,ind,h',hx]
    _ = _ := by
      rw [A.sub,he]
      change A f - (1-gamma d) * A f = gamma d * A f
      ring

lemma pick_live (h : Stage d N l) (he : E.card ≤ d) (hs : E ⊆ X) :
    rolls n h (fun Z => ind (finalR l Z = X ∧ ¬ E ⊆ live (2*l) Z)) ≤
      (1/64:ℝ) * rolls n h (fun Z => ind (finalR l Z = X)) := by
  let A := rolls n h
  let I := E ×ˢ range (2*l)
  let Q := fun (j : Fin n × ℕ) (Z : Hist n) => finalR l Z = X ∧ (j.2,true,j.1) ∉ Z
  have hm : ∀ Z ∈ A.supp, finalR l Z = X ∧ ¬ E ⊆ live (2*l) Z → ∃ j ∈ I, Q j Z := by
    rintro Z _ ⟨hx,hn⟩
    by_contra h0
    apply hn
    intro v hv
    apply in_live.mpr
    intro i hi b
    cases b with
    | false =>
      have hk : v ∈ finalR l Z := hx.symm ▸ hs hv
      exact in_keep.mp hk i (by omega)
    | true =>
      by_contra h'
      exact h0 ⟨(v,i),mem_product.mpr ⟨hv,mem_range.mpr hi⟩,hx,h'⟩
  apply (A.union I Q hm).trans
  apply le_trans (sum_cap (c:=gamma d * A (fun Z => ind (finalR l Z = X))) (by
    intro j hj
    exact (pick_aux h X j.1 (mem_range.mp (mem_product.mp hj).2)).le))
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (A.ind_nonneg _)
  have hI : I.card ≤ 2*d*d := by
    rw [show I = E ×ˢ range (2*l) by rfl,card_product,card_range,mul_comm]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h.hld) he
  have hD := h.dp
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hI) h.gp.le)
  unfold gamma
  push_cast
  rw [one_div_pow,← div_eq_mul_one_div, div_le_iff₀ (pow_pos hD _)]
  unfold DD
  nlinarith [sq_nonneg (d:ℝ)]

lemma pick_tags (h : Stage d N l) (he : E.card ≤ d)
    (C : Hist n → Pt n → Pt n) (hf : ∀ T ⊆ E, ¬ flagged h K H p X T)
    (hshift : ∀ X T : Pt n, T.card < l →
      rolls n h (fun Z => ind (finalR l Z = X ∧ tooHeavy K H p d N l C Z T)) ≤
        2 * DD d ^ (2*l) * rolls n h (fun Z => ind (finalR l Z = X ∧
          heavy K (restrictH H (live (2*T.card) Z)) p d N T))) :
    rolls n h (fun Z => ind (finalR l Z = X ∧
      ∃ T ⊆ E, T.card < l ∧ tooHeavy K H p d N l C Z T)) ≤
      (1/64:ℝ) * rolls n h (fun Z => ind (finalR l Z = X)) := by
  let A := rolls n h
  let J := E.powerset.filter (fun T => T.card < l)
  let Q := fun (T : Pt n) (Z : Hist n) => finalR l Z = X ∧ tooHeavy K H p d N l C Z T
  let R := A (fun Z => ind (finalR l Z = X))
  have he' : ∀ T ∈ J, A (fun Z => ind (Q T Z)) ≤ (2 * DD d ^ (2*l) * zeta d l) * R := by
    intro T ht
    obtain ⟨ht,hl⟩ := mem_filter.mp ht
    apply (hshift X T hl).trans
    rw [mul_assoc (2 * DD d ^ (2*l))]
    have hD := h.dp
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le_of_not_gt (fun h' => hf T (mem_powerset.mp ht) ⟨hl,h'⟩)
  apply le_trans _ (le_trans (sum_cap he') _)
  · apply A.union J Q
    rintro Z _ ⟨hx,T,ht,hl,hh⟩
    exact ⟨T,mem_filter.mpr ⟨mem_powerset.mpr ht,hl⟩,hx,hh⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (tag_count h.hd h.hl he) (A.ind_nonneg _)

theorem pick_lower {n d N l : ℕ} {K H : Fam n} {p : ℝ} (h : Stage d N l)
    (hr : rankLE H d) (F : Pt n → Fam n)
    (hf : ∀ X, F X ⊆ restrictH H X ∧ ∀ E ∈ F X, ∀ T ⊆ E, ¬ flagged h K H p X T)
    (Y : Pt n) (C : Hist n → Pt n → Pt n)
    (hshift : ∀ X T : Pt n, T.card < l →
      rolls n h (fun Z => ind (finalR l Z = X ∧ tooHeavy K H p d N l C Z T)) ≤
        2 * DD d ^ (2*l) * rolls n h (fun Z => ind (finalR l Z = X ∧
          heavy K (restrictH H (live (2*T.card) Z)) p d N T))) :
    (19/20:ℝ) * rolls n h (fun Z => ind (hit (F (finalR l Z)) Y)) ≤
      rolls n h (fun Z => ind (safePick K H p d N l C F Y Z)) := by
  let A := rolls n h
  let P := fun Z => hit (F (finalR l Z)) Y
  let Q := safePick K H p d N l C F Y
  change (19/20:ℝ) * A (fun Z => ind (P Z)) ≤ A (fun Z => ind (Q Z))
  rw [A.fiber (finalR l) (fun Z => ind (P Z)),A.fiber (finalR l) (fun Z => ind (Q Z)),mul_sum]
  apply sum_le_sum
  intro X _
  have he : A (fun Z => ind (finalR l Z = X) * ind (P Z)) =
      A (fun Z => ind (finalR l Z = X)) * ind (hit (F X) Y) := by
    rw [← A.mul']
    apply A.congr
    intro Z _
    exact ind_move (fun hz => by unfold P; rw [hz])
  rw [he]
  by_cases hx : hit (F X) Y
  · rw [ind_of hx,mul_one]
    obtain ⟨E,hE,hy⟩ := hx
    obtain ⟨he',hs⟩ := mem_filter.mp ((hf X).1 hE)
    let bad := fun Z => ¬ E ⊆ live (2*l) Z
    let tag := fun Z => ∃ T ⊆ E, T.card < l ∧ tooHeavy K H p d N l C Z T
    let R := A (fun Z => ind (finalR l Z = X))
    let U := A (fun Z => ind (finalR l Z = X) * ind (Q Z))
    let V := A (fun Z => ind (finalR l Z = X ∧ bad Z))
    let W := A (fun Z => ind (finalR l Z = X ∧ tag Z))
    have hv : V ≤ (1/64:ℝ) * R := pick_live h (hr E he') hs
    have hw : W ≤ (1/64:ℝ) * R := pick_tags h (hr E he') C ((hf X).2 E hE) hshift
    have h0 : 0 ≤ R := A.ind_nonneg _
    have hR : R ≤ U + V + W := by
      unfold R U V W
      rw [← A.add,← A.add]
      apply A.mono
      intro Z _
      rw [← ind_mul]
      apply le_trans (ind_or (Q:=finalR l Z = X ∧ tag Z)
        (P:=(finalR l Z = X ∧ Q Z) ∨ (finalR l Z = X ∧ bad Z)) ?_)
      · exact add_le_add_left (ind_or id) _
      intro hz
      by_cases hb : bad Z
      · exact Or.inl (Or.inr ⟨hz,hb⟩)
      by_cases ht : tag Z
      · exact Or.inr ⟨hz,ht⟩
      refine Or.inl (Or.inl ⟨hz,E,?_,hy,not_not.mp hb,?_⟩)
      · rw [hz]; exact hE
      · exact fun T htE htl hh => ht ⟨T,htE,htl,hh⟩
    change 19/20 * R ≤ U
    linarith
  rw [ind_not hx,mul_zero,mul_zero]
  exact A.nonneg (fun _ _ => mul_nonneg (ind_nn _) (ind_nn _))


end
end SC21

namespace SC21
open Finset
open scoped Classical
noncomputable section

variable {n d N l : ℕ} {K H : Fam n} {p : ℝ}

theorem point_bill (h : Stage d N l) (hr : rankLE H d) (F : Pt n → Fam n)
    (hf : ∀ X, F X ⊆ restrictH H X ∧ ∀ E ∈ F X, ∀ T ⊆ E, ¬ flagged h K H p X T)
    (Y : Pt n) :
    (19/20:ℝ) * rolls n h (fun Z => ind (hit (F (finalR l Z)) Y)) ≤
      rare N / 100 * ind (hit H Y) + 2 * lightBill h K H p Y := by
  obtain ⟨C,hC,hK,hc,_,hg⟩ := grow (d:=d) (l:=l) H Y
  refine (pick_lower h hr F hf Y C (heavy_shift h K H p hC hK)).trans ?_
  let tail := fun Z => ∃ T ⊆ finalR l Z, l ≤ T.card ∧ generated (C Z) T
  let good := fun (T : Pt n) Z => T.card < l ∧
    lightEvent K H p d N T Y (mask C Z T) (layer (2*T.card) false Z)
  let A := rolls n h
  have small : A (fun Z => ind (tail Z ∧ hit H Y)) ≤ rare N / 100 * ind (hit H Y) := by
    simp_rw [ind_mul,Avg.mul']
    exact mul_le_mul_of_nonneg_right (gen_tail h C hC hK hc) (ind_nn _)
  have pick (Z : Hist n) (_ : Z ∈ A.supp) (hZ : safePick K H p d N l C F Y Z) :
      (tail Z ∧ hit H Y) ∨ ∃ T : Pt n, good T Z := by
    obtain ⟨E,he,hy,hl,hf'⟩ := hZ
    obtain ⟨hh,hb⟩ := mem_filter.mp ((hf _).1 he)
    by_cases u : tail Z
    · exact Or.inl ⟨u,E,hh,hy⟩
    obtain ⟨T,ht,hl',hc',pv,ms⟩ := hg Z E hh hy hb hl u
    exact Or.inr ⟨T,hl',fun a => hf' T ht hl' ⟨hc',a⟩,pv,ms⟩
  refine (A.split pick).trans (add_le_add small ?_)
  refine (A.union univ good (fun _ _ hQ => ?_)).trans ?_
  · obtain ⟨T,hT⟩ := hQ
    exact ⟨T,mem_univ _,hT⟩
  unfold lightBill
  rw [Finset.mul_sum]
  refine sum_le_sum fun T _ => ?_
  unfold good
  simp_rw [ind_mul,Avg.mul]
  rw [mul_left_comm]
  exact ind_guard fun ht => light_shift h K H p hC hK Y T ht

theorem bill : BillProp := by
  intro n d N l K H p t W law h hr _ _ hW hW1 hP F hf
  let M := mu law.toDomain law.tp
  let A := rolls n h
  have a : M (fun Y => (19/20:ℝ) * A (fun Z => ind (hit (F (finalR l Z)) Y))) ≤
      M (fun Y => rare N / 100 * ind (hit H Y) + 2 * lightBill h K H p Y) :=
    M.mono fun Y _ => point_bill h hr F hf Y
  rw [M.mul,M.comm,M.add,M.mul,M.mul] at a
  unfold M A at a
  simp_rw [mu_prob] at a
  have r : 0 < rare N := pow_pos (by norm_num) _
  have b := light_avg law h hr hW hW1 hP
  linarith only [a,b,mul_le_mul_of_nonneg_left hP r.le,
    mul_nonneg (sq_nonneg (rare N)) hW.le]

end
end SC21

theorem Conjectures.ArxivProblems.CoverSchedule : (∀ n : ℕ,
letI := Classical.propDecidable
let U := (Finset.univ : Finset (Fin n))
let S := U.powerset
let hit := fun (H : Finset (Finset (Fin n))) (X : Finset (Fin n)) => ∃ E ∈ H, E ⊆ X
let mass := fun (x : ℝ) (X : Finset (Fin n)) => x ^ X.card * (1-x) ^ (n-X.card)
let rho := fun z : ℝ => 1 - Real.exp (-z)
let tau := fun (q : ℝ) (H : Finset (Finset (Fin n))) =>
  sInf {w : ℝ | ∃ G ∈ S.powerset, ∅ ∉ G ∧ (∀ E ∈ H, hit G E) ∧ w = ∑ T ∈ G, q ^ T.card}
let rankLE := fun (H : Finset (Finset (Fin n))) (r : ℕ) => ∀ E ∈ H, E.card ≤ r
let down := fun D : Finset (Finset (Fin n)) => D.Nonempty ∧ ∀ X ∈ D, ∀ Y ⊆ X, Y ∈ D
∀ (K : Finset (Finset (Fin n))) (p q t : ℝ), down K → 0 < q → 0 < p → p ≤ 1 → p/2 < t → t ≤ p →
let mu := fun (z : ℝ) (D : Finset (Finset (Fin n))) =>
  (∑ X ∈ D, mass (rho z) X) / (∑ X ∈ K, mass (rho z) X)
let bound := fun H : Finset (Finset (Fin n)) =>
  min 1 (tau q H) ≤ 2 * mu t (K.filter (hit H))
(∀ D ⊆ K, down D → mu t D ≤ mu (p/8) D ^ 2) →
∀ d h : ℕ, 1 ≤ h → h ≤ d →
64 * (2048:ℝ)^4 * 2^(100*((d+h-1)/h)) * (256*(d:ℝ))^(100*h) * q ≤ p →
∀ H ⊆ K, ∅ ∉ H → rankLE H d → bound H) := by
  exact SC21.close_schedule (SC21.booked SC21.bill)
