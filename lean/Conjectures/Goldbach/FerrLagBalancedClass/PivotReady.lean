import Conjectures.Goldbach.FerrLagBalancedClass.PivotLayout
import Conjectures.Goldbach.FerrLagBalancedClass.WheelHellinger

/- Three middle shifts after separating exponent parity. The level
   is the mean over the whole period, including both parities.
   Adapted from the frequency argument of Goldbach Proofs EdgeCRT. -/
noncomputable section
open Finset Five.Aux Five.Contract
open scoped BigOperators Classical
namespace LagBalanced.Pivot
open LagBalanced.Moment LagBalanced.Cross

variable {q m Q d e f : ℕ} {J : Type}

def seq (a : (Fin (2*d) × Fin e × Fin f) ≃ Fin m) (eps : Bool) (F : Fin m → J → ℝ)
    (b : Bool) (i : Fin d) (s : Fin e) (r : Fin f) :=
  F (a (index d (orient eps b) i,s,r))

theorem level_mean (a : (Fin (2*d) × Fin e × Fin f) ≃ Fin m)
    (eps : Bool) (F : Fin m → J → ℝ) (j : J) :
    (level (seq a eps F true) j + level (seq a eps F false) j)/2 =
      𝔼 i, F i j ^ 2 := by
  let h (i : Fin (2*d)) := 𝔼 s : Fin e, 𝔼 r : Fin f, F (a (i,s,r)) j ^ 2
  have hh : (𝔼 t : Bool × Fin d, h (index d t.1 t.2)) = 𝔼 i, h i :=
    Fintype.expect_equiv (split d) _ _ (fun _ => rfl)
  have hw : (𝔼 i, h i) = 𝔼 i, F i j ^ 2 := by
    calc
      _ = 𝔼 u : Fin (2*d) × Fin e × Fin f, F (a u) j ^ 2 := by
        simp only [prod_mean,h]
      _ = _ := Fintype.expect_equiv a _ _ (fun _ => rfl)
  rw [← hw,← hh,prod_mean,expect_eq_sum_div_card,Fintype.sum_bool,card_univ,Fintype.card_bool]
  cases eps <;> simp only [level,seq,orient,h,ite_true,Bool.false_eq_true,ite_false,Bool.not_false,
    Bool.not_true,Nat.cast_ofNat] <;> ring

variable [NeZero Q] [NeZero d] [NeZero e] [NeZero f]
  {ht : 3 ∣ q} {p : ZMod 3} {R : ℝ} {n : ZMod q}

set_option maxHeartbeats 1600000 in
theorem ready (hk : Cert.InputBound) (ho : Odd Q) (hs : Squarefree Q) (hn : ¬ 3 ∣ Q)
    (hp : 2^d ≡ 1 [MOD Q]) (L : Layout q m Q d e f n R ht p)
    (S : Finset J) (F : Fin m → J → ℝ) (g : Bool → ZMod q → J → ℝ)
    (hf : ∀ i j, j ∈ S → 0 ≤ F i j ∧ F i j ≤ 1)
    (hw : ∀ b x, R ≤ cut q m b x →
      (∑ j ∈ S, g b x j ^ 2) ≤ 2.502 ∧
      (∑ j ∈ S.filter (fun j => 0.5221 < 𝔼 i, F i j ^ 2), g b x j ^ 2) ≤ 0.00001) :
    ∃ (x y : ZMod q) (l r : Bool) (i j k : Fin m),
      x + y + 2^i.val + 2^j.val + 2^k.val = n ∧
      project ht x = p + 2^l.toNat ∧ project ht y = p + 2^r.toNat ∧
      R ≤ cut q m l x ∧ R ≤ cut q m r y ∧
      (∑ t ∈ S, g l x t * g r y t * (F i t * F j t * F k t)) ≤ 0.996 := by
  let V := fun b => pos Q d (orient L.eps b)
  let Z := fun b => sideD Q d (orient L.eps b)
  let z := seq L.key L.eps F
  let u := fun b x y => g (orient L.eps b) (L.x b x y)
  let v := fun b x y => g (orient L.eps b) (L.y b x y)
  let t := fun j => (level (z true) j + level (z false) j)/2
  have e₁ (b : Bool) : Energy (Z b) L.GB S t (u b) := by
    unfold t z
    simp_rw [level_mean]
    exact fun x y h => hw _ _ (L.x_act _ _ _ h)
  have e₂ (b : Bool) : Energy (Z b) L.GA S t (v b) := by
    unfold t z
    simp_rw [level_mean]
    exact fun x y h => hw _ _ (L.y_act _ _ _ h)
  have hel (l r a b : Bool) : 0.9497 ≤ 𝔼 x,
      Real.sqrt (d2 (Z l) (V (!l)) x * twoRight (Z r) (V a) (V b) (L.target-x)) := by
    unfold Z V
    rw [orient_not]
    exact hellinger hk ho hs hn hp _ _ _ _ L.target
  obtain ⟨l,r,a,b,c,x,y,i,j,k,s,w,hpair,hadd,hx,hy,hcost⟩ := select_edge
    L.zero L.target V Z (fun b x => side_nn _ x) (fun b => mean_side _) L.GA L.GB S z
    (fun _ _ _ _ t ht' => (hf _ t ht').2) (fun _ _ _ _ t ht' => (hf _ t ht').1)
    u v e₁ e₂ hel L.probA L.probB
  refine ⟨L.x l x w,L.y r y s,orient L.eps l,orient L.eps r,_,_,_,
    L.balance l r a b c hpair x y i j k s w hadd,L.x_proj _ _ _,L.y_proj _ _ _,
    L.x_act _ _ _ hx,L.y_act _ _ _ hy,hcost⟩

end LagBalanced.Pivot
