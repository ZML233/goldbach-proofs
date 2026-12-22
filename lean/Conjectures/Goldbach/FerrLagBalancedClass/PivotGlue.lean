import Conjectures.Goldbach.FerrLagBalancedClass.Pivot
import Conjectures.Goldbach.FerrLagBalancedClass.Wheel
import Conjectures.Goldbach.FerrLagBalancedClass.CrossChoose

/- CRT layout with the coordinate modulo three separated from
   the other small primes. The gluing and auxiliary choice formulas
   adapt Goldbach Proofs EdgeCRTPair. -/
noncomputable section
open Finset Five.Aux Five.Contract
open scoped BigOperators Classical
namespace LagBalanced.Pivot
open LagBalanced.Moment LagBalanced.Cross

variable {Q A B d e f : ℕ} {K : ℝ} {P P' : ℕ}

def partner (n x : ZMod A) (s : Tri (Fin e)) : ZMod A :=
  n - x - 2^s.1.val - 2^s.2.1.val - 2^s.2.2.val

theorem good_side (hA : GoodWheel K 0.00001 P d A e) (n : ZMod A) :
    ∃ x : ZMod A, Real.exp K ≤ active A e x ∧
      0.99999 ≤ prob (fun s : Tri (Fin e) => 1/2 ≤ active A e (partner n x s)) := by
  let : NeZero e := ⟨hA.dpos.ne'⟩
  obtain ⟨x,hx,hp⟩ := hA.choose_prod n
  refine ⟨x, ?_, ?_⟩
  · simpa only [active, hx, ite_true, Fintype.expect_const, mul_one] using hA.lower
  · refine (by norm_num : (0.99999:ℝ) ≤ 1 - 0.00001).trans (hp.trans_eq ?_)
    unfold prob partner
    refine expect_congr rfl fun i _ => ?_
    split_ifs <;> rfl

def glue (ha : Q.Coprime A) (hb : (Q*A).Coprime B)
    (u : ZMod Q) (x : ZMod A) (y : ZMod B) : ZMod (Q*A*B) :=
  (ZMod.chineseRemainder hb).symm ((ZMod.chineseRemainder ha).symm (u,x),y)

def join (ha : d.Coprime e) (hb : (d*e).Coprime f) :
    (Fin d × Fin e × Fin f) ≃ Fin (d*e*f) :=
  (Equiv.prodAssoc (Fin d) (Fin e) (Fin f)).symm.trans
    (((labelCRT ha).symm.prodCongr (Equiv.refl (Fin f))).trans (labelCRT hb).symm)

theorem join_val (ha : d.Coprime e) (hb : (d*e).Coprime f)
    (a : Fin d) (s : Fin e) (r : Fin f) :
    join ha hb (a,s,r) = (labelCRT hb).symm ((labelCRT ha).symm (a,s),r) := rfl

theorem glue_cut (ha : Q.Coprime A) (hb : (Q*A).Coprime B)
    (hde : d.Coprime e) (hef : (d*e).Coprime f) (he : 2 ∣ d)
    (hp : 2^d ≡ 1 [MOD Q]) (hA : 2^e ≡ 1 [MOD A]) (hB : 2^f ≡ 1 [MOD B])
    (u : ZMod Q) (x : ZMod A) (y : ZMod B) (b : Bool) :
    cut (Q*A*B) (d*e*f) b (glue ha hb u x y) = cut Q d b u * active A e x * active B f y := by
  rw [glue, cut_prod hb hef (dvd_mul_of_dvd_left he e) (period_prod ha hp hA) hB,
    RingEquiv.apply_symm_apply, cut_prod ha hde he hp hA, RingEquiv.apply_symm_apply]

theorem glue_balance (ha : Q.Coprime A) (hb : (Q*A).Coprime B)
    (hde : d.Coprime e) (hef : (d*e).Coprime f)
    (hp : 2^d ≡ 1 [MOD Q]) (hA : 2^e ≡ 1 [MOD A]) (hB : 2^f ≡ 1 [MOD B])
    (n : ZMod (Q*A*B)) (x : ZMod A) (y : ZMod B)
    (u v : ZMod Q) (a b c : Fin d) (s : Tri (Fin e)) (r : Tri (Fin f))
    (h : u + v + 2^a.val + 2^b.val + 2^c.val =
      (ZMod.chineseRemainder ha (ZMod.chineseRemainder hb n).1).1) :
    let t₀ := ZMod.chineseRemainder hb n
    let l := ZMod.chineseRemainder ha t₀.1
    glue ha hb u x (partner t₀.2 y r) + glue ha hb v (partner l.2 x s) y +
      2^(join hde hef (a,s.1,r.1)).val + 2^(join hde hef (b,s.2.1,r.2.1)).val +
      2^(join hde hef (c,s.2.2,r.2.2)).val = n := by
  dsimp only
  apply (ZMod.chineseRemainder hb).injective
  simp only [map_add,glue,RingEquiv.apply_symm_apply,join_val,
    labelCRT_pow_symm hb hef (period_prod ha hp hA) hB]
  apply Prod.ext
  · apply (ZMod.chineseRemainder ha).injective
    simp only [Prod.fst_add,map_add,RingEquiv.apply_symm_apply,labelCRT_pow_symm ha hde hp hA]
    apply Prod.ext
    · exact h
    · simp only [Prod.snd_add,partner]
      abel
  · simp only [Prod.snd_add,partner]
    abel

theorem fst_project (ha : Q.Coprime A) (ht : 3 ∣ Q) (z : ZMod (Q*A)) :
    project (dvd_mul_of_dvd_left ht A) z = project ht (ZMod.chineseRemainder ha z).1 := by
  exact DFunLike.congr_fun (Subsingleton.elim (project (dvd_mul_of_dvd_left ht A))
    ((project ht).comp ((RingHom.fst (ZMod Q) (ZMod A)).comp (ZMod.chineseRemainder ha).toRingHom))) z

theorem left_three (h : Nat.Coprime 3 Q) (z : ZMod (3*Q)) :
    project (dvd_mul_right 3 Q) z = (ZMod.chineseRemainder h z).1 := by
  exact DFunLike.congr_fun (Subsingleton.elim (project (dvd_mul_right 3 Q))
    ((RingHom.fst (ZMod 3) (ZMod Q)).comp (ZMod.chineseRemainder h).toRingHom)) z

theorem glue_project (ha : Q.Coprime A) (hb : (Q*A).Coprime B) (ht : 3 ∣ Q)
    (u : ZMod Q) (x : ZMod A) (y : ZMod B) :
    project (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ht A) B) (glue ha hb u x y) =
      project ht u := by
  rw [fst_project hb (dvd_mul_of_dvd_left ht A), fst_project ha ht, glue, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

theorem flip_step (h : Nat.Coprime 3 Q) (p : ZMod 3) (b : Bool) (x : ZMod Q) :
    project (dvd_mul_right 3 Q) (lift h p b x) = p + 2^b.toNat := by
  rw [left_three h, lift, RingEquiv.apply_symm_apply]

theorem proj_sub {b : Bool} {p : ZMod 3} {u : ZMod Q}
    (ht : 3 ∣ Q) (hu : project ht u = p + 2^b.toNat) {i : ℕ} (hi : i % 2 = b.toNat) :
    project ht (u - 2^i) = p := by
  have hm : i ≡ b.toNat [MOD 2] := by
    rw [← hi]; exact (Nat.mod_modEq _ _).symm
  rw [map_sub, map_pow, map_ofNat, hu,
    pow_eq_pow_of_modEq hm (by decide : (2:ZMod 3)^2=1), add_sub_cancel_right]

end LagBalanced.Pivot
