import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part20Wave
-- SPDX-License-Identifier: Apache-2.0

-- Stage
namespace ShiftFactor
open Polynomial Finset Filter
open scoped Classical ComplexConjugate
noncomputable section

variable {p : Plan} {q n : ℕ} {r : Regime p q}

def Regime.factor (r : Regime p q) (n : ℕ) : ℝ := (q:ℝ)^r.quad n

structure Stage (r : Regime p q) (n : ℕ) : Prop where
  pos : 0 < n
  big : 100*r.B ≤ r.order n
  space : 100000*r.order n^3 ≤ p.width (p.level n)

namespace Regime
lemma ready (r : Regime p q) : ∀ᶠ n : ℕ in atTop, Stage r n := by
  filter_upwards [eventually_gt_atTop 0,r.grows.eventually (eventually_ge_atTop (100*r.B)),
    r.outgrows_nat 100000 3] with n ht hu hw
  exact ⟨ht,hu,hw⟩

lemma rq (r : Regime p q) : 2 ≤ (q:ℝ) := by exact_mod_cast r.qlarge
lemma rq1 (r : Regime p q) : 1 ≤ (q:ℝ) := by linarith [r.rq]
lemma factor_pow (r : Regime p q) (n i : ℕ) :
    (q:ℝ)^(i*r.quad n) = r.factor n^i := by rw [factor,mul_comm,pow_mul]
end Regime

namespace Stage
variable (h : Stage r n)
include h

lemma one : 1 ≤ r.order n := by have := h.big;have := r.bpos;omega
lemma quad_one : 1 ≤ r.quad n := Nat.one_le_pow _ _ h.one
lemma room : 100000*r.quad n ≤ p.width (p.level n) :=
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h.one (by decide : 2 ≤ 3))).trans h.space
lemma ap_room : r.span n+r.span n+r.cut n ≤ n-r.order n^3 := by
  have h1 := h.space.trans (Regime.width_le p h.pos)
  have h2 := h.room.trans (Regime.width_le p h.pos)
  unfold Regime.span Regime.cut
  omega

lemma n_size : (n:ℝ)+1 ≤ r.factor n := by
  have hb : r.B*r.order n ≤ r.quad n := by
    rw [Regime.quad,sq];exact Nat.mul_le_mul_right _ (by have := h.big;omega)
  exact (by exact_mod_cast r.small_n h.one : (n:ℝ)+1 ≤ (q:ℝ)^(r.B*r.order n)).trans
    (pow_le_pow_right₀ r.rq1 hb)

lemma factor_big : 2 ≤ r.factor n :=
  (by exact_mod_cast (show 2 ≤ n+1 by have := h.pos;omega) : (2:ℝ) ≤ (n:ℝ)+1).trans h.n_size

lemma factor_one : 1 ≤ r.factor n := by linarith [h.factor_big]
lemma factor_pos : 0 < r.factor n := by linarith [h.factor_big]

lemma cost {k : ℕ} (hk : k ≤ 4) : divCost k n ≤ r.factor n := by
  have hh : (n:ℝ)+1 ≤ (q:ℝ)^(r.B*r.order n) := by exact_mod_cast r.small_n h.one
  have ht : (2:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast (show 2 ≤ n+1 by have := h.pos;omega)
  refine (divCost_rate (ht.trans hh) hh hk).trans ?_
  rw [←pow_mul,Regime.factor,Regime.quad,sq,mul_right_comm]
  exact pow_le_pow_right₀ r.rq1 (Nat.mul_le_mul_right _ (by have := h.big;omega))

lemma low_count {d : ℕ} (hd : d ≤ r.span n) :
    (q:ℝ)^(d+r.span n+1) ≤ r.factor n^41 := by
  rw [←r.factor_pow]
  apply pow_le_pow_right₀ r.rq1
  have := h.quad_one
  unfold Regime.span at *
  omega

end Stage

end
end ShiftFactor

-- Motion
namespace ShiftFactor
open Finset FqMonicThree.Jet
open scoped Classical
noncomputable section

structure Motion (G E : Type) [CommGroup G] where
  act : G → E → E
  unit : ∀ x, act 1 x = x
  mul : ∀ g h x, act (g*h) x = act g (act h x)

namespace Motion
variable {G E J : Type} [CommGroup G] (a : Motion G E)

lemma back (g : G) (x : E) : a.act g⁻¹ (a.act g x) = x := by
  rw [←a.mul,inv_mul_cancel,a.unit]

lemma forth (g : G) (x : E) : a.act g (a.act g⁻¹ x) = x := by
  rw [←a.mul,mul_inv_cancel,a.unit]

def swap (g : G) : E ≃ E := ⟨a.act g, a.act g⁻¹,a.back g,a.forth g⟩

def blend (S : Finset J) (d : J → G) (w : J → ℂ) (v : E → ℂ) (x : E) :=
  ∑ i ∈ S, w i * v (a.act (d i)⁻¹ x)

def symbol (S : Finset J) (d : J → G) (w : J → ℂ) (χ : GroupDual G) :=
  ∑ i ∈ S, w i * (χ (d i):ℂ)

variable [Fintype G]
def hat (v : E → ℂ) (χ : GroupDual G) (x : E) :=
  coefficient (fun g => v (a.act g⁻¹ x)) χ

lemma move_hat (d : G) (v : E → ℂ) (χ : GroupDual G) (x : E) :
    a.hat (fun y => v (a.act d⁻¹ y)) χ x = (χ d:ℂ) * a.hat v χ x := by
  unfold hat coefficient
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight d) _ _ fun g => ?_
  change v (a.act d⁻¹ (a.act g⁻¹ x)) * _ =
    (χ d:ℂ)*(v (a.act (g*d)⁻¹ x) * (↑((χ (g*d))⁻¹):ℂ))
  rw [mul_inv_rev,a.mul,map_mul,mul_inv_rev,Units.val_mul]
  rw [←mul_assoc,mul_comm _ (v _),mul_assoc,←mul_assoc (χ d:ℂ),←Units.val_mul,
    mul_inv_cancel,Units.val_one,one_mul]

lemma blend_hat (S : Finset J) (d : J → G) (w : J → ℂ) (v : E → ℂ) (χ : GroupDual G) (x : E) :
    a.hat (a.blend S d w v) χ x = symbol S d w χ * a.hat v χ x := by
  unfold symbol
  rw [sum_mul]
  conv => lhs;unfold hat coefficient blend
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc,←a.move_hat]
  simp [hat,coefficient,mul_sum,mul_assoc]

variable [Fintype E]
def sqMass (v : E → ℂ) : ℝ := ∑ x, ‖v x‖^2

lemma plancherel (v : E → ℂ) :
    ∑ x, ∑ χ ∈ dual G, ‖a.hat v χ x‖^2 = (Fintype.card G:ℝ)^2*sqMass v := by
  unfold dual hat
  simp_rw [normsq_plancherel]
  rw [←mul_sum,sum_comm]
  have he (g : G) : ∑ x, ‖v (a.act g⁻¹ x)‖^2 = sqMass v :=
    Equiv.sum_comp (a.swap g⁻¹) (fun x => ‖v x‖^2)
  simp_rw [he]
  rw [sum_const,card_univ,nsmul_eq_mul,sq,mul_assoc]

end Motion
end
end ShiftFactor

-- Multiplier
namespace ShiftFactor.Motion
open Finset FqMonicThree.Jet
open scoped Classical
noncomputable section
variable {G E J : Type} [CommGroup G] [Fintype G] (a : Motion G E)
  {S : Finset J} {d : J → G} {w : J → ℂ} {v v' : E → ℂ}

lemma symbol_le (hw : ∀ i ∈ S, ‖w i‖ ≤ 1) (d : J → G) (χ : GroupDual G) :
    ‖symbol S d w χ‖ ≤ S.card := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,norm_eval_character,mul_one]
  simpa using sum_le_sum hw

lemma energy_dichotomy {A B : ℝ} (χ : GroupDual G) (x : E)
    (ha : ‖symbol S d w χ‖ ≤ A ∨ a.hat v χ x = a.hat v' χ x)
    (hb : ‖symbol S d w χ‖ ≤ B) :
    ‖a.hat (a.blend S d w v) χ x‖^2 ≤
      A^2 * ‖a.hat v χ x‖^2 + B^2 * ‖a.hat v' χ x‖^2 := by
  rw [a.blend_hat,norm_mul,mul_pow]
  rcases ha with h|h
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) h _) (sq_nonneg _)) (by positivity)
  rw [h]
  exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hb _) (sq_nonneg _))

lemma multiplier [Fintype E] {A B : ℝ}
    (ha : ∀ χ, ‖symbol S d w χ‖ ≤ A ∨ ∀ x, a.hat v χ x = a.hat v' χ x)
    (hb : ∀ χ, ‖symbol S d w χ‖ ≤ B) :
    sqMass (a.blend S d w v) ≤ A^2 * sqMass v + B^2 * sqMass v' := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card G:ℝ)^2)
  rw [mul_add,mul_left_comm _ (A^2),mul_left_comm ((Fintype.card G:ℝ)^2) (B^2),
    ←a.plancherel,←a.plancherel,←a.plancherel]
  simp only [mul_sum,←sum_add_distrib]
  exact sum_le_sum fun x _ => sum_le_sum fun χ _ =>
    a.energy_dichotomy χ x ((ha χ).imp_right (fun h => h x)) (hb χ)

omit [Fintype G] in
lemma char_cut {H : Type} [CommGroup H] [Fintype H]
    (π : G →* H) (χ : GroupDual G) (t : H) {A : ℝ}
    (hb : ∀ ψ : GroupDual H, ‖∑ i ∈ S, ((χ*(ψ.comp π)) (d i):ℂ)‖ ≤ A) :
    ‖∑ i ∈ S.filter (fun i => π (d i)=t), (χ (d i):ℂ)‖ ≤ A := by
  let _ : Fintype (GroupDual H) := dualFintype
  have he : (∑ ψ ∈ dual H, (ψ t⁻¹:ℂ) * ∑ i ∈ S, ((χ*(ψ.comp π)) (d i):ℂ)) =
      (Fintype.card H:ℂ) * ∑ i ∈ S.filter (fun i => π (d i)=t), (χ (d i):ℂ) := by
    simp_rw [mul_sum]
    rw [sum_comm,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    have h := congrArg (· * (χ (d i):ℂ)) (char_orth t (π (d i)))
    rw [sum_mul] at h
    refine Eq.trans ?_ (h.trans (by split <;> simp))
    exact sum_congr rfl fun ψ _ => by
      rw [MonoidHom.mul_apply,MonoidHom.comp_apply,Units.val_mul];ring
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card H:ℝ))
  conv => lhs;rw [←Complex.norm_natCast,←norm_mul,←he]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (sum_le_sum (g:=fun _ => A) fun ψ _ => ?_) ?_
  · rw [norm_mul,norm_eval_character,one_mul];exact hb ψ
  rw [sum_const,nsmul_eq_mul,dual_card]

omit [Fintype G] in
lemma low_weight {H : Type} [CommGroup H] [Fintype H]
    (π : G →* H) (χ : GroupDual G) {A : ℝ} (hA : 0 ≤ A)
    (hw : ∀ i ∈ S, ‖w i‖ ≤ 1)
    (hl : ∀ i ∈ S, ∀ j ∈ S, π (d i) = π (d j) → w i = w j)
    (hb : ∀ ψ : GroupDual H, ‖∑ i ∈ S, ((χ*(ψ.comp π)) (d i):ℂ)‖ ≤ A) :
    ‖symbol S d w χ‖ ≤ (Fintype.card H:ℝ)*A := by
  rw [symbol,←sum_fiberwise S (fun i => π (d i))]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (sum_le_sum (g:=fun _ => A) fun t _ => ?_)
    (by rw [sum_const,nsmul_eq_mul,card_univ])
  by_cases he : (S.filter (fun i => π (d i)=t)).Nonempty
  · obtain ⟨j,hj⟩ := he
    obtain ⟨hj,hjt⟩ := mem_filter.mp hj
    have h : ∀ i ∈ S.filter (fun i => π (d i)=t), w i * (χ (d i):ℂ) = w j * (χ (d i):ℂ) := by
      intro i hi
      obtain ⟨hi,hit⟩ := mem_filter.mp hi
      rw [hl i hi j hj (hit.trans hjt.symm)]
    rw [sum_congr rfl h,←mul_sum,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw j hj)).trans (char_cut π χ t hb)
  rw [not_nonempty_iff_eq_empty.mp he,sum_empty,norm_zero]
  exact hA

end
end ShiftFactor.Motion

-- Tag
namespace ShiftFactor
open Polynomial Finset FqMonicThree.Jet
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {M A F G : K[X]} {l j : ℕ}

abbrev Space (M : K[X]) (l : ℕ) := AdjoinRoot M × unitsAt K l

def spin (M : K[X]) (l : ℕ) : Motion (Class M l) (Space M l) where
  act g x := (g.1.val*x.1,g.2*x.2)
  unit x := by simp
  mul g h x := by simp [mul_assoc]

def tag (M : K[X]) (l : ℕ) (F : K[X]) : Space M l :=
  (AdjoinRoot.mk M F, if h : F.Monic then reciprocalAt K l F h else 1)

def ticket (M : K[X]) (l : ℕ) (F : K[X]) : Class M l :=
  if h : F.Monic ∧ IsCoprime F M then label M l F h.1 h.2 else 1

lemma ticket_val (hf : F.Monic) (hc : IsCoprime F M) (l : ℕ) :
    ticket M l F = (residueUnit K F M hc,reciprocalAt K l F hf) :=
  dite_eq_left ⟨hf,hc⟩

lemma ticket_ray (hf : F.Monic) (hc : IsCoprime F M) (χ : Char M l) :
    (χ (ticket M l F):ℂ) = ray χ F := by
  rw [ticket_val hf hc,ray,FqMonicThree.TrueL.rayWeight,dite_eq_left ⟨hf,hc⟩]
  rfl

lemma tag_mul (M : K[X]) (l : ℕ) (hf : F.Monic) (hg : G.Monic) :
    tag M l (F*G) = tag M l F * tag M l G := by
  have h : F.leadingCoeff*G.leadingCoeff ≠ 0 := by rw [hf.leadingCoeff,hg.leadingCoeff];simp
  apply Prod.ext
  · exact map_mul _ _ _
  change (tag M l (F*G)).2 = (tag M l F).2 * (tag M l G).2
  simp only [tag,dite_eq_left hf,dite_eq_left hg,dite_eq_left (hf.mul hg)]
  apply Subtype.ext
  apply Units.ext
  rw [Subgroup.coe_mul,Units.val_mul,reciprocalAt_val,reciprocalAt_val,reciprocalAt_val,
    reverse_mul h,map_mul]

lemma spin_tag (ha : A.Monic) (hc : IsCoprime A M) (hf : F.Monic) (l : ℕ) :
    (spin M l).act (ticket M l A) (tag M l F) = tag M l (A*F) := by
  rw [ticket_val ha hc,tag_mul M l ha hf]
  simp [spin,tag,ha,residueUnit_val]

lemma tag_iff (M : K[X]) (l : ℕ) (hf : F.Monic) (hg : G.Monic)
    (hf' : F.natDegree=j) (hg' : G.natDegree=j) :
    tag M l F = tag M l G ↔ Agree M j l F G := by
  simp only [tag,dite_eq_left hf,dite_eq_left hg,Prod.mk.injEq,Agree,AdjoinRoot.mk_eq_mk]
  apply and_congr_right
  intro _
  rw [←Subtype.val_inj,←Units.val_inj,reciprocalAt_val,reciprocalAt_val,←reverse_test hf' hg']
  exact AdjoinRoot.mk_eq_mk

def reduceMod (hd : A ∣ M) : AdjoinRoot M →+* AdjoinRoot A :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr hd)

lemma reduce_mk (hd : A ∣ M) (F : K[X]) :
    reduceMod hd (AdjoinRoot.mk M F) = AdjoinRoot.mk A F := rfl

end
end ShiftFactor

-- ProjectLabel
namespace ShiftFactor
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] {M A F G : K[X]} {l j L : ℕ}

abbrev LowGroup (A : K[X]) (L : ℕ) := (AdjoinRoot A)ˣ × (TruncAt K L)ˣ

def shrink (hd : A ∣ M) (hl : L ≤ l) : Class M l →* LowGroup A L :=
  let a := (Units.map (reduceMod hd).toMonoidHom).comp
    (MonoidHom.fst (AdjoinRoot M)ˣ (unitsAt K l))
  let hX : (X:K[X])^(L+1) ∣ X^(l+1) := pow_dvd_pow _ (by omega)
  let b := (Units.map (reduceMod hX).toMonoidHom).comp
    ((unitsAt K l).subtype.comp (MonoidHom.snd (AdjoinRoot M)ˣ (unitsAt K l)))
  a.prod b

lemma shrink_first (hd : A ∣ M) (hl : L ≤ l) (g : Class M l) :
    (shrink hd hl g).1.val = reduceMod hd g.1.val := rfl

lemma shrink_second (hd : A ∣ M) (hl : L ≤ l) (g : Class M l) :
    (shrink hd hl g).2.val = reduceMod (show (X:K[X])^(L+1) ∣ X^(l+1) from
      pow_dvd_pow _ (by omega)) g.2.val.val := rfl

lemma shrink_low (hd : A ∣ M) (hl : L ≤ l) (hf : F.Monic) (hg : G.Monic)
    (hfc : IsCoprime F M) (hgc : IsCoprime G M) (hf' : F.natDegree=j) (hg' : G.natDegree=j)
    (h : shrink hd hl (ticket M l F) = shrink hd hl (ticket M l G)) :
    Agree A j L F G := by
  rw [ticket_val hf hfc,ticket_val hg hgc] at h
  have h1 := congrArg (fun g : LowGroup A L => g.1.val) h
  have h2 := congrArg (fun g : LowGroup A L => g.2.val) h
  simp only [shrink_first,residueUnit_val,reduce_mk] at h1
  simp only [shrink_second,reciprocalAt_val,classAt,reduce_mk] at h2
  exact ⟨AdjoinRoot.mk_eq_mk.mp h1,(reverse_test hf' hg' L).mp (AdjoinRoot.mk_eq_mk.mp h2)⟩

abbrev adjoinFinite [Fintype K] (hm : M.Monic) : Fintype (AdjoinRoot M) :=
  Fintype.ofEquiv _ (AdjoinRoot.powerBasisAux' hm).equivFun.symm.toEquiv

variable [Fintype K]

lemma raw_size (ha : A.Monic) (L : ℕ) :
    Nat.card (AdjoinRoot A × TruncAt K L) = Fintype.card K^(A.natDegree+L+1) := by
  rw [Nat.card_prod,card_residue_eq K A ha,TruncAt,card_residue_eq K _ (monic_X_pow _),
    natDegree_X_pow,Nat.card_eq_fintype_card,←pow_add,add_assoc]

lemma low_size (ha : A.Monic) (L : ℕ) [Fintype (LowGroup A L)] :
    Fintype.card (LowGroup A L) ≤ Fintype.card K^(A.natDegree+L+1) := by
  let _ := adjoinFinite ha
  rw [←raw_size ha,←Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective (fun g : LowGroup A L => (g.1.val,g.2.val))
    (fun _ _ he => Prod.ext (Units.ext (congrArg Prod.fst he)) (Units.ext (congrArg Prod.snd he)))

lemma space_size (ha : A.Monic) (L : ℕ) [Fintype (Space A L)] :
    Fintype.card (Space A L) ≤ Fintype.card K^(A.natDegree+L+1) := by
  let _ := adjoinFinite ha
  rw [←raw_size ha,←Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective (fun g : Space A L => (g.1,g.2.val.val))
    (fun _ _ he => Prod.ext (Prod.mk.inj he).1
      (Subtype.ext (Units.ext (congrArg Prod.snd he))))

end
end ShiftFactor

-- Bridge
namespace ShiftFactor
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] {N A F G : K[X]} {l j L : ℕ}

lemma link_unit (h : A ∣ G-F) (hf : IsCoprime F N) (hg : IsCoprime G N) :
    ∃ U : K[X], IsCoprime U (N*A) ∧ A ∣ U-1 ∧ N*A ∣ U*F-G := by
  obtain ⟨T,ht⟩ := h
  obtain ⟨x,y,hxy⟩ := hf
  let U := 1+A*(x*T)
  have he : U*F = G+N*(A*(-y*T)) := by
    unfold U
    linear_combination A*T*hxy-ht
  have hu : IsCoprime U N :=
    IsCoprime.of_isCoprime_of_dvd_left (by rw [he];exact hg.add_mul_left_left _) (dvd_mul_right U F)
  refine ⟨U,hu.mul_right (by simp [U,isCoprime_one_left]),by simp [U],?_⟩
  rw [he,add_sub_cancel_left,←mul_assoc]
  exact dvd_mul_right _ _

lemma link_jet (hl : L ≤ l) (hf : F.Monic) (hg : G.Monic)
    (hf' : F.natDegree=j) (hg' : G.natDegree=j) (h : (G-F).degree < ↑(j-L)) :
    ∃ v : unitsAt K l,
      reduceMod (show (X:K[X])^(L+1) ∣ X^(l+1) from pow_dvd_pow _ (by omega)) v.val.val = 1 ∧
      v * reciprocalAt K l F hf = reciprocalAt K l G hg := by
  let B := reciprocalAt K l F hf
  let C := reciprocalAt K l G hg
  let π := reduceMod (show (X:K[X])^(L+1) ∣ X^(l+1) from pow_dvd_pow _ (by omega))
  have he : π C.val.val = π B.val.val := by
    unfold C B π
    rw [reciprocalAt_val,reciprocalAt_val,classAt,reduce_mk,reduce_mk,AdjoinRoot.mk_eq_mk]
    exact (reverse_test hg' hf' L).mpr h
  refine ⟨C*B⁻¹,?_,inv_mul_cancel_right _ _⟩
  change π _ = 1
  rw [Subgroup.coe_mul,Units.val_mul,map_mul,he,←map_mul,←Units.val_mul,←Subgroup.coe_mul,
    mul_inv_cancel,Subgroup.coe_one,Units.val_one,map_one]

lemma link (hl : L ≤ l) (hf : F.Monic) (hg : G.Monic)
    (hf' : F.natDegree=j) (hg' : G.natDegree=j) (h : Agree A j L G F)
    (hfc : IsCoprime F N) (hgc : IsCoprime G N) :
    ∃ u : Class (N*A) l, shrink (dvd_mul_left A N) hl u = 1 ∧
      ∀ Z : K[X], Z.Monic →
        (spin (N*A) l).act u (tag (N*A) l (Z*F)) = tag (N*A) l (Z*G) := by
  obtain ⟨U,hu,ha,he⟩ := link_unit h.1 hfc hgc
  obtain ⟨v,hv,hb⟩ := link_jet hl hf hg hf' hg' h.2
  refine ⟨(residueUnit K U (N*A) hu,v),?_,?_⟩
  · apply Prod.ext
    · apply Units.ext
      simp only [shrink_first,residueUnit_val,reduce_mk,Prod.fst_one,Units.val_one]
      rw [←map_one (AdjoinRoot.mk A),AdjoinRoot.mk_eq_mk]
      exact ha
    exact Units.ext hv
  intro Z hz
  rw [mul_comm Z F,mul_comm Z G,tag_mul _ _ hf hz,tag_mul _ _ hg hz]
  apply Prod.ext
  · simp only [spin,tag,Prod.fst_mul,residueUnit_val]
    rw [←mul_assoc,←map_mul,AdjoinRoot.mk_eq_mk.mpr he]
  simp only [spin,tag,Prod.snd_mul,dite_eq_left hf,dite_eq_left hg]
  rw [←mul_assoc,hb]

end
end ShiftFactor

-- Pile
namespace ShiftFactor
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

variable {E I J G : Type} [CommGroup G]

def atom (z x : E) : ℂ := if z=x then 1 else 0
def pile (S : Finset I) (d : I → E) (w : I → ℂ) (x : E) :=
  ∑ i ∈ S, w i * atom (d i) x

lemma pile_sum [Fintype E] (S : Finset I) (d : I → E) (w : I → ℂ) (f : E → ℂ) :
    ∑ x, pile S d w x * f x = ∑ i ∈ S, w i * f (d i) := by
  simp only [pile,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp [atom,ite_mul]

lemma pile_eq [DecidableEq E] (S : Finset I) (d : I → E) (w : I → ℂ) (x : E) :
    pile S d w x = ∑ i ∈ S with d i = x, w i := by
  rw [pile,sum_filter]
  exact sum_congr rfl fun i _ => by by_cases h : d i=x <;> simp [atom,h]

namespace Motion
variable (a : Motion G E)

lemma shift_atom (g : G) (z x : E) : atom z (a.act g⁻¹ x) = atom (a.act g z) x := by
  have h : z = a.act g⁻¹ x ↔ a.act g z = x :=
    ⟨fun he => by rw [he,a.forth], fun he => by rw [←he,a.back]⟩
  unfold atom
  rw [h]

lemma blend_pile (T : Finset J) (g : J → G) (u : J → ℂ)
    (S : Finset I) (d : I → E) (w : I → ℂ) :
    a.blend T g u (pile S d w) =
      pile (T ×ˢ S) (fun x => a.act (g x.1) (d x.2)) (fun x => u x.1 * w x.2) := by
  funext x
  simp [blend,pile,sum_product,mul_sum,a.shift_atom,mul_assoc]

variable [Fintype G]
lemma hat_atom (χ : GroupDual G) (g : G) (x z : E) :
    a.hat (atom (a.act g z)) χ x = (χ g:ℂ) * a.hat (atom z) χ x := by
  rw [←a.move_hat,show (fun y => atom z (a.act g⁻¹ y)) = atom (a.act g z) from
    funext (a.shift_atom g z)]

lemma hat_pile (S : Finset I) (d : I → E) (w : I → ℂ) (χ : GroupDual G) (x : E) :
    a.hat (pile S d w) χ x = ∑ i ∈ S, w i * a.hat (atom (d i)) χ x := by
  simp only [hat,coefficient,pile,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

end Motion

end
end ShiftFactor

-- Averaging
namespace ShiftFactor
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

variable {I E : Type} [DecidableEq E]
  {S : Finset I} {d : I → E} {v w : I → ℂ}

structure Imitates (S : Finset I) (d : I → E) (v w : I → ℂ) : Prop where
  vanishes : ∀ i ∈ S, v i = 0 → w i = 0
  small : ∀ i ∈ S, ‖w i‖ ≤ 1
  eq : ∀ x, (∑ i ∈ S with d i=x, v i) = ∑ i ∈ S with d i=x, w i

lemma Imitates.test [Fintype E] (h : Imitates S d v w) (f : I → ℂ)
    (hf : ∀ i ∈ S, v i ≠ 0 → ∀ j ∈ S, v j ≠ 0 → d i=d j → f i=f j) :
    ∑ i ∈ S, v i*f i = ∑ i ∈ S, w i*f i := by
  rw [←sum_fiberwise S d,←sum_fiberwise S d (fun i => w i*f i)]
  refine sum_congr rfl fun x _ => ?_
  by_cases he : ∃ j ∈ S, d j=x ∧ v j ≠ 0
  · obtain ⟨j,hj,rfl,hn⟩ := he
    have h0 (g : I → ℂ) (hg : ∀ i ∈ S, v i = 0 → g i = 0) :
        ∑ i ∈ S with d i=d j, g i*f i = (∑ i ∈ S with d i=d j, g i)*f j := by
      rw [sum_mul]
      refine sum_congr rfl fun i hi => ?_
      obtain ⟨hi,he⟩ := mem_filter.mp hi
      by_cases hv : v i=0
      · simp [hg i hi hv]
      rw [hf i hi hv j hj hn he]
    rw [h0 v (fun _ _ => id),h0 w h.vanishes,h.eq]
  push Not at he
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨hi,hd⟩ := mem_filter.mp hi
  rw [h.vanishes i hi (he i hi hd),he i hi hd]

lemma imitate [Fintype E] {B : ℝ} (hv : ∀ i ∈ S, ‖v i‖ ≤ 1)
    (hb : ∀ x, ‖∑ i ∈ S with d i=x, v i‖ ≤ B) :
    ∃ w, Imitates S d v w ∧ ∑ i ∈ S, ‖w i‖ ≤ Fintype.card E * B := by
  let T (x : E) := (S.filter (fun i => d i=x)).filter (fun i => v i≠0)
  let a (x : E) := (∑ i ∈ T x, v i)/(T x).card
  let w (i : I) := if v i=0 then (0:ℂ) else a (d i)
  have hs (x : E) : (∑ i ∈ S with d i=x, v i) = (T x).card * a x := by
    have ht : ∑ i ∈ T x, v i = ∑ i ∈ S with d i=x, v i :=
      sum_subset (filter_subset _ _) (by intro i hi hn;by_contra h;exact hn (mem_filter.mpr ⟨hi,h⟩))
    rw [←ht]
    by_cases hp : (T x).Nonempty
    · exact (mul_div_cancel₀ _ (by exact_mod_cast (card_pos.mpr hp).ne' : ((T x).card:ℂ) ≠ 0)).symm
    simp [not_nonempty_iff_eq_empty.mp hp]
  have hw (x : E) (i : I) (hi : i ∈ S.filter (fun i => d i=x)) :
      w i = if v i≠0 then a x else 0 := by simp [w,(mem_filter.mp hi).2]
  refine ⟨w,⟨fun i _ he => by simp [w,he],?_,?_⟩,?_⟩
  · intro i hi
    by_cases h : v i=0
    · simp [w,h]
    have hp : (T (d i)).Nonempty := ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨hi,rfl⟩,h⟩⟩
    unfold w a;rw [ite_eq_right h,norm_div,Complex.norm_natCast,div_le_iff₀
      (by exact_mod_cast card_pos.mpr hp : (0:ℝ)<(T (d i)).card),one_mul]
    refine (norm_sum_le _ _).trans ?_
    simpa using sum_le_sum (s:=T (d i)) (fun j hj => hv j (mem_filter.mp (mem_filter.mp hj).1).1)
  · intro x
    rw [hs,sum_congr rfl (hw x),←sum_filter,sum_const,nsmul_eq_mul]
  rw [←sum_fiberwise S d]
  refine le_trans (sum_le_sum (g:=fun _ => B) fun x _ => ?_)
    (by rw [sum_const,nsmul_eq_mul,card_univ])
  have hx := hb x
  rw [hs,norm_mul,Complex.norm_natCast] at hx
  have he (i) (hi : i ∈ S.filter (fun i => d i=x)) :
      ‖w i‖ = if v i≠0 then ‖a x‖ else 0 := by rw [hw x i hi];split <;> simp
  rw [sum_congr rfl he,←sum_filter,sum_const,nsmul_eq_mul]
  exact hx

end
end ShiftFactor
