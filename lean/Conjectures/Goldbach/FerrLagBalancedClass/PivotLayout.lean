import Conjectures.Goldbach.FerrLagBalancedClass.PivotSigns

/- The auxiliary wheel choices use the arrangement of Goldbach Proofs
   EdgeCRTPair. A separate order-two component enforces a specified
   nonzero residue for both prime endpoints. -/
noncomputable section
open Finset Five.Aux Five.Contract
open scoped BigOperators Classical
namespace LagBalanced.Pivot
open LagBalanced.Moment LagBalanced.Cross

variable {Q A B d e f : ℕ} {K : ℝ} {P P' : ℕ}

structure Layout (q m Q d e f : ℕ) [NeZero Q] (n : ZMod q) (R : ℝ)
    (ht : 3 ∣ q) (p : ZMod 3) where
  target : ZMod Q
  key : (Fin (2*d) × Fin e × Fin f) ≃ Fin m
  eps : Bool
  zero : Bool
  GA : Tri (Fin e) → Prop
  GB : Tri (Fin f) → Prop
  probA : 0.99999 ≤ prob GA
  probB : 0.99999 ≤ prob GB
  x : Bool → ZMod Q → Tri (Fin f) → ZMod q
  y : Bool → ZMod Q → Tri (Fin e) → ZMod q
  x_act : ∀ l u r, ok (sideD Q d (orient eps l)) GB u r →
    R ≤ cut q m (orient eps l) (x l u r)
  y_act : ∀ l v s, ok (sideD Q d (orient eps l)) GA v s →
    R ≤ cut q m (orient eps l) (y l v s)
  x_proj : ∀ l u r, project ht (x l u r) = p + digit eps l
  y_proj : ∀ l v s, project ht (y l v s) = p + digit eps l
  balance : ∀ l r a b c, paired zero l r a b c → ∀ (u v : ZMod Q)
    (i j k : Fin d) (s : Tri (Fin e)) (t : Tri (Fin f)),
    u + v + pos Q d (orient eps a) i + pos Q d (orient eps b) j +
      pos Q d (orient eps c) k = target →
    x l u t + y r v s +
      2^(key (index d (orient eps a) i,s.1,t.1)).val +
      2^(key (index d (orient eps b) j,s.2.1,t.2.1)).val +
      2^(key (index d (orient eps c) k,s.2.2,t.2.2)).val = n

theorem big_period (h : Nat.Coprime 3 Q) (hp : 2^d ≡ 1 [MOD Q]) :
    2^(2*d) ≡ 1 [MOD 3*Q] := period_prod h (by decide) hp

private theorem weight_floor {u v w : ℝ} (hu : 0.00000001 ≤ u) (hv : Real.exp K ≤ v)
    (hw : 1/2 ≤ w) : 0.00000000375 * Real.exp K ≤ 3/4*u*v*w := by
  have hp := Real.exp_pos K
  have hu₀ : 0 ≤ u := by linarith
  have hv₀ : 0 ≤ v := hp.le.trans hv
  calc
    _ = 3/4 * 0.00000001 * Real.exp K * (1/2) := by ring
    _ ≤ _ := by gcongr

theorem layout [NeZero Q] (h : Nat.Coprime 3 Q) (hp : 2^d ≡ 1 [MOD Q])
    (hA : GoodWheel K 0.00001 P (2*d) A e)
    (hB : GoodWheel K 0.00001 P' (2*d*e) B f)
    (ha : (3*Q).Coprime A) (hb : (3*Q*A).Coprime B) (n : ZMod (3*Q*A*B))
    (ht : 3 ∣ 3*Q*A*B) (p : ZMod 3) (hp0 : p ≠ 0) :
    Nonempty (Layout (3*Q*A*B) (2*d*e*f) Q d e f n (0.00000000375 * Real.exp K) ht p) := by
  let t₀ := ZMod.chineseRemainder hb n
  let u := ZMod.chineseRemainder ha t₀.1
  let z := ZMod.chineseRemainder h u.1
  obtain ⟨eps,zero,hz⟩ := choose_signs z.1 p
  obtain ⟨x,hx,px⟩ := good_side hA u.2
  obtain ⟨y,hy,py⟩ := good_side hB t₀.2
  have hde := hA.cop.symm
  have hef := hB.cop.symm
  have hq := big_period h hp
  have heq := glue_cut ha hb hde hef (dvd_mul_right _ _) hq hA.period hB.period
  refine ⟨⟨z.2, join hde hef, eps,zero, _, _, px, py,
    (fun l t r => glue ha hb (lift h p (orient eps l) t) x (partner t₀.2 y r)),
    (fun r t s => glue ha hb (lift h p (orient eps r) t) (partner u.2 x s) y),
    ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro l t r hr
    rw [heq,cut_lift h hp0]
    exact weight_floor hr.1 hx hr.2
  · intro r t s hs
    rw [heq,cut_lift h hp0,mul_right_comm (3/4 * _)]
    exact weight_floor hs.1 hy hs.2
  · intro l t r
    exact (glue_project ha hb (dvd_mul_right _ _) _ _ _).trans (flip_step _ _ _ _)
  · intro r t s
    exact (glue_project ha hb (dvd_mul_right _ _) _ _ _).trans (flip_step _ _ _ _)
  · intro l r a b c hw t v i j k s w hs
    exact glue_balance ha hb hde hef hq hA.period hB.period n x y _ _ _ _ _ s w
      (lift_balance h p u.1 eps zero l r a b c t v i j k hz hw hs)

end LagBalanced.Pivot
