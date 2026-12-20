import Conjectures.Erdos.P114.M2763
namespace EHP.Certificates
def clearedStripTest {K : Type*} [CommRing K] [LinearOrder K] (m : ℕ)
    (H Q A G h x a D W Z : K) : Prop :=
  let U := W^2+D*Z
  let td := H^2*Q^2*A
  let tn := (m:K)*h^2*((m:K)*Q^2-x^2)*A+a*H^2*Q^2
  0<x ∧ ((m:K)*((m:K)-1)*h^2*A+a*H^2<0 ∨ (0<D ∧
    (Q^2*U^m < (m:K)^m*x^2*D^(2*m-2)*G^2 ∨
     tn^m*Q^(2*m-2)*G^2 < (m:K)^m*x^(2*m-2)*D^2*td^m ∨
     tn*Q^2*U < (m:K)^2*D^2*td*x^2)))
instance (m : ℕ) (H Q A G h x a D W Z : ℤ) :
    Decidable (clearedStripTest m H Q A G h x a D W Z) := by
  unfold clearedStripTest
  infer_instance
theorem clearedStripTest_cast (m : ℕ) (H Q A G h x a D W Z : ℤ)
    (cert : clearedStripTest m H Q A G h x a D W Z) :
    clearedStripTest m (H:ℚ) Q A G h x a D W Z := by
  unfold clearedStripTest at cert ⊢
  dsimp only at cert ⊢
  exact_mod_cast cert
theorem signed_of_cleared_strip {m : ℕ} (hm : 3≤m) (hm' : m≤6)
    (H Q A G h x a D W Z : ℚ) (hH : 0<H) (hQ : 0<Q) (hA : 0<A) (hG : 0<G)
    (cert : clearedStripTest m H Q A G h x a D W Z) :
    EHP.signedHasseStripTest m (h/H) (x/Q) (a/A) (D/G) (W/G) (Z/G) := by
  let U := W^2+D*Z
  let td := H^2*Q^2*A
  let tn := (m:ℚ)*h^2*((m:ℚ)*Q^2-x^2)*A+a*H^2*Q^2
  change 0<x ∧ (_ ∨ (0<D ∧
    (Q^2*U^m < (m:ℚ)^m*x^2*D^(2*m-2)*G^2 ∨
     tn^m*Q^(2*m-2)*G^2 < (m:ℚ)^m*x^(2*m-2)*D^2*td^m ∨
     tn*Q^2*U < (m:ℚ)^2*D^2*td*x^2))) at cert
  obtain ⟨hx,neg | ⟨hD,first | second | third⟩⟩ := cert
  all_goals refine ⟨div_pos hx hQ,?_⟩
  · left
    apply (mul_lt_mul_iff_of_pos_right (show 0<H^2*A by positivity)).mp
    convert neg using 1 <;> field_simp [hH.ne',hA.ne']; ring
  all_goals
    right
    refine ⟨div_pos hD hG,?_⟩
    have htd : 0<td := by dsimp only [td]; positivity
    have t : (m:ℚ)*(h/H)^2*((m:ℚ)-(x/Q)^2)+a/A=tn/td := by
      dsimp only [tn,td]
      field_simp [hH.ne',hQ.ne',hA.ne']
  · left
    have rev : (W/G)^2/(D/G)+Z/G = U/(D*G) := by
      dsimp only [U]
      field_simp [hD.ne',hG.ne']
    rw [rev]
    apply (mul_lt_mul_iff_of_pos_right (show 0<(D*G)^m*Q^2 by positivity)).mp
    convert first using 1
    · rw [div_pow]
      field_simp [hD.ne',hG.ne']
    · interval_cases m <;> norm_num <;> field_simp [hG.ne',hQ.ne']
  · right; left
    rw [t]
    apply (mul_lt_mul_iff_of_pos_right (show 0<td^m*Q^(2*m-2)*G^2 by positivity)).mp
    convert second using 1 <;> simp only [div_pow] <;>
      field_simp [htd.ne',hQ.ne',hG.ne']
  · right; right
    have rev : (W/G)^2+(D/G)*(Z/G)=U/G^2 := by
      dsimp only [U]
      field_simp [hG.ne']
    rw [t,rev]
    apply (mul_lt_mul_iff_of_pos_right (show 0<td*x^2*G^2 by positivity)).mp
    convert third using 1 <;> field_simp [htd.ne',hQ.ne',hG.ne',hx.ne']
end EHP.Certificates
