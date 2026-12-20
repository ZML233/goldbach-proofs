import Conjectures.Goldbach.FnsTwistsAtTwo.LocalCompatibility
import Conjectures.Goldbach.FnsIrreducibility.Proof001

/- OrbitPoint13 -/
section
noncomputable section
namespace FNSBridge.Mod13
open WeierstrassCurve WeierstrassCurve.Affine FNS29
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped Classical
set_option maxHeartbeats 850000 in

def ax {E : WeierstrassCurve ℚ} : GeometricPoint E → (AlgebraicClosure ℚ)
  | .zero => 0
  | .some x _ _ => x
set_option maxHeartbeats 850000 in

def ay {E : WeierstrassCurve ℚ} : GeometricPoint E → (AlgebraicClosure ℚ)
  | .zero => 0
  | .some _ y _ => y

variable {E : WeierstrassCurve ℚ} {P Q : GeometricPoint E}
set_option maxHeartbeats 850000 in

theorem ax_neg (P : GeometricPoint E) : ax (-P) = ax P := by
  cases P with
  | zero => rfl
  | some => rfl
set_option maxHeartbeats 850000 in

theorem ax_map (P : GeometricPoint E) (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) :
    ax (Point.map (W' := E.toAffine) g.toAlgHom P)=g (ax P) := by
  cases P with
  | zero => exact (map_zero g).symm
  | some => rfl
set_option maxHeartbeats 850000 in

theorem ax_ne_of (hp : P ≠ 0) (hq : Q ≠ 0) (h : P ≠ Q) (k : P ≠ -Q) : ax P ≠ ax Q := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y hx =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some u v hu =>
      intro e
      exact (Point.X_eq_iff (h₁:=hx) (h₂:=hu)).mp e |>.elim h k
set_option maxHeartbeats 850000 in

theorem mult_ne_zero (ho : addOrderOf P=13) {i : ℕ} (lo : 0 < i) (hi : i < 13) : i • P ≠ 0 := by
  intro h
  have he := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h
  rw [ho] at he
  exact Nat.not_dvd_of_pos_of_lt lo hi he
set_option maxHeartbeats 850000 in

theorem ax_distinct (ho : addOrderOf P=13) {i j : ℕ} (li : 0 < i) (lj : 0 < j)
    (hi : i≤6) (hj : j≤6) (ne : i≠j) : ax (i • P) ≠ ax (j • P) := by
  apply ax_ne_of (mult_ne_zero ho li (by omega)) (mult_ne_zero ho lj (by omega))
  · intro e
    rw [nsmul_eq_nsmul_iff_modEq,ho,Nat.ModEq,Nat.mod_eq_of_lt (by omega : i < 13),
      Nat.mod_eq_of_lt (by omega : j < 13)] at e
    exact ne e
  · intro e
    exact mult_ne_zero ho (by omega : 0 < i+j) (by omega) (by rw [add_smul,e,neg_add_cancel])
set_option maxHeartbeats 850000 in

theorem ax_mult (ho : addOrderOf P=13) {i j : ℕ}
    (h : i % 13=j ∨ i % 13+j=13) : ax (i • P) = ax (j • P) := by
  have he : i • P=(i % 13) • P := by
    rw [nsmul_eq_nsmul_iff_modEq,ho,Nat.ModEq,Nat.mod_mod]
  rw [he]
  rcases h with h|h
  · rw [h]
  have hh : (i % 13) • P= -(j • P) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← add_smul,h,← ho,addOrderOf_nsmul_eq_zero]
  rw [hh,ax_neg]
set_option maxHeartbeats 850000 in

def cycleProd (P : GeometricPoint E) :=
  (ax P-ax (2 • P))*(ax (2 • P)-ax (4 • P))*(ax (4 • P)-ax (8 • P))*
  (ax (8 • P)-ax (16 • P))*(ax (16 • P)-ax (32 • P))*(ax (32 • P)-ax P)
set_option maxHeartbeats 850000 in

theorem cycle_double (ho : addOrderOf P=13) : cycleProd (2 • P)=cycleProd P := by
  have hh : ax (64 • P)=ax P := by
    simpa using ax_mult ho (i:=64) (j:=1) (by decide)
  unfold cycleProd
  simp only [← mul_smul,show (2:ℕ)*2=4 by rfl,show (4:ℕ)*2=8 by rfl,
    show (8:ℕ)*2=16 by rfl,show (16:ℕ)*2=32 by rfl,show (32:ℕ)*2=64 by rfl,hh]
  ring
set_option maxHeartbeats 850000 in

theorem cycle_fixed (ho : addOrderOf P=13) (m : ℤ) (hn : m • P ≠ 0) :
    cycleProd (m • P)=cycleProd P := by
  have ht : 13 • P = 0 := by rw [← ho,addOrderOf_nsmul_eq_zero]
  have he : ∀ n : ℕ, cycleProd ((2^n:ℕ) • P) = cycleProd P := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_smul]
      have hh : addOrderOf ((2^n:ℕ) • P)=13 := by
        have _ : Fact (Nat.Prime 13) := ⟨by decide⟩
        apply addOrderOf_eq_prime (by rw [smul_comm,ht,nsmul_zero])
        intro hz
        have hh := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz
        rw [ho] at hh
        exact (by decide : ¬ 13 ∣ (2:ℕ)) ((by decide : Nat.Prime 13).dvd_of_dvd_pow hh)
      exact (cycle_double hh).trans ih
  have hu : ¬ (13:ℤ) ∣ m := by
    intro hm
    apply hn
    rw [← addOrderOf_dvd_iff_zsmul_eq_zero,ho]
    exact hm
  have hv : ∀ x : ZMod 13, x ≠ 0 → ∃ n : Fin 12, (2:ZMod 13)^n.val=x := by decide +kernel
  obtain ⟨n,hn⟩ := hv m (fun e => hu ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e))
  have hq : ((2:ℕ)^n.val) • P = m • P := by
    rw [← natCast_zsmul,← addOrderOf_dvd_sub_iff_zsmul_eq_zsmul,ho,
      ← ZMod.intCast_eq_intCast_iff_dvd_sub]
    push_cast
    exact hn.symm
  rw [← hq,he]
set_option maxHeartbeats 850000 in

theorem cycle_rational (ho : addOrderOf P=13)
    (hs : ∀ g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∃ m : ℤ, Point.map (W':=E.toAffine) g.toAlgHom P = m • P) :
    ∃ r : ℚ, (r:(AlgebraicClosure ℚ))=cycleProd P := by
  have hh : cycleProd P ∈ Set.range (algebraMap ℚ (AlgebraicClosure ℚ)) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro g
    obtain ⟨m,hm⟩ := hs g
    have hn : m • P ≠ 0 := by
      rw [← hm]
      intro hz
      have h0 := Point.map_injective (W':=E.toAffine) g.toAlgHom
        (hz.trans (map_zero _).symm)
      rw [h0,addOrderOf_zero] at ho
      omega
    have ht := cycle_fixed ho m hn
    rw [← hm] at ht
    unfold cycleProd at ht ⊢
    simp only [← map_nsmul,ax_map] at ht
    simpa only [map_mul,map_sub] using ht
  simpa using hh

end FNSBridge.Mod13
end
end

/- OrbitChord13 -/
section
noncomputable section
namespace FNSBridge.Mod13
open WeierstrassCurve WeierstrassCurve.Affine FNS29
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped Classical

variable {a b : ℤ} {P Q : GeometricPoint (frey a b)}
set_option maxHeartbeats 950000 in

theorem on_curve (hn : P ≠ 0) :
    ay P ^2 = ax P ^3+3*(b:(AlgebraicClosure ℚ))*ax P-2*a := by
  cases P with
  | zero => exact (hn rfl).elim
  | some x y h =>
    have he := (((frey a b).toAffine.baseChange (AlgebraicClosure ℚ)).equation_iff x y).mp h.1
    simpa [ax,ay,frey,Affine.baseChange,sub_eq_add_neg] using he
set_option maxHeartbeats 950000 in

theorem ay_neg (P : GeometricPoint (frey a b)) : ay (-P) = -ay P := by
  cases P with
  | zero => exact (neg_zero (G:=(AlgebraicClosure ℚ))).symm
  | some x y h =>
    change ((frey a b).toAffine.baseChange (AlgebraicClosure ℚ)).negY x y = -y
    simp [negY,frey,Affine.baseChange]
set_option maxHeartbeats 950000 in

theorem tangent_eq (hn : P ≠ 0) (h2 : 2 • P ≠ 0) :
    4*ay P^2*(ax (2 • P)-ax P+3*ax P) = (3*ax P^2+3*b)^2 ∧
    2*ay P*(ay (2 • P)+ay P) = -(3*ax P^2+3*b)*(ax (2 • P)-ax P) := by
  cases P with
  | zero => exact (hn rfl).elim
  | some x y h =>
    have hy : y ≠ ((frey a b).toAffine.baseChange (AlgebraicClosure ℚ)).negY x y := by
      intro he
      apply h2
      rw [two_smul,Point.add_of_Y_eq rfl he]
    rw [two_smul,Point.add_self_of_Y_ne hy]
    simp only [ax,ay,slope_of_Y_ne rfl hy,addY,negAddY,addX]
    have nz := sub_ne_zero.mpr hy
    simp [negY,frey,Affine.baseChange] at nz ⊢
    constructor <;> field_simp <;> ring
set_option maxHeartbeats 950000 in

theorem chord_eq (hp : P ≠ 0) (hq : Q ≠ 0) (hne : ax Q ≠ ax P) :
    (ax Q-ax P)^2*(ax (Q+P)-ax P) =
      2*ay P^2+(3*ax P^2+3*b)*(ax Q-ax P)-2*ay P*ay Q := by
  have hs : ax (Q+P) = ((ay Q-ay P)/(ax Q-ax P))^2-ax Q-ax P := by
    cases P with
    | zero => exact (hp rfl).elim
    | some x y hx =>
      cases Q with
      | zero => exact (hq rfl).elim
      | some u v hu =>
        change u ≠ x at hne
        rw [Point.add_some (fun h => hne h.1)]
        simp only [ax,ay,slope_of_X_ne hne,addX]
        simp [frey,Affine.baseChange]
  rw [hs]
  field_simp [sub_ne_zero.mpr hne]
  linear_combination on_curve hq - on_curve hp
set_option maxHeartbeats 950000 in

theorem abscissa_rec (hp : P ≠ 0) (h2 : 2 • P ≠ 0) (hq : Q ≠ 0) (hne : ax Q ≠ ax P) :
    (ax Q-ax P)^2*(ax (Q+P)-ax P)*(ax (Q-P)-ax P) =
      4*ay P^2*((ax (2 • P)-ax P)-(ax Q-ax P)) := by
  have e := chord_eq (neg_ne_zero.mpr hp) hq (by rwa [ax_neg])
  rw [ax_neg,ay_neg,← sub_eq_add_neg] at e
  have f := chord_eq hp hq hne
  have g := (tangent_eq hp h2).1
  apply mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr hne))
  rw [show (ax Q-ax P)^2*((ax Q-ax P)^2*(ax (Q+P)-ax P)*(ax (Q-P)-ax P)) =
    ((ax Q-ax P)^2*(ax (Q+P)-ax P))*((ax Q-ax P)^2*(ax (Q-P)-ax P)) by ring,f,e]
  linear_combination -(ax Q-ax P)^2*g - 4*ay P^2*(on_curve hq - on_curve hp)
set_option maxHeartbeats 950000 in

theorem triple_eq (hp : P ≠ 0) (h2 : 2 • P ≠ 0) (hne : ax (2 • P) ≠ ax P) :
    (ax (2 • P)-ax P)^2*(ax (3 • P)-ax P) =
      4*ay P^2+2*(3*ax P^2+3*b)*(ax (2 • P)-ax P) := by
  have e := chord_eq hp h2 hne
  rw [show 2 • P + P = 3 • P by rw [← succ_nsmul]] at e
  linear_combination e - (tangent_eq hp h2).2

end FNSBridge.Mod13
end
end
