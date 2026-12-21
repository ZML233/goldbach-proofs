import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Piece
import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Moments

noncomputable section
namespace L4Edge
open Finset Filter Goldbach.Dyadic2k.HighModulus
open scoped Classical

def Twisted (H U : ℕ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → (q:ℝ) ≤ (Real.log H)^U →
    ∀ b : ℕ, 0 < b → (b:ℝ) ≤ (H:ℝ)^3 →
    let ψ := χ.changeLevel (dvd_mul_right q b)
    ∀ u v : ℕ, ablRoughPrimeBound (H:ℝ) < u → u ≤ v → v ≤ H →
      ∀ g : ℕ → ℝ, Antitone g → (∀ r, 0 ≤ g r ∧ g r ≤ 2) →
        ‖∑ p ∈ (Icc u v).filter Nat.Prime, ((g p - 1 : ℝ):ℂ) * ψ (p : ZMod (q*b))‖ ≤
          (v:ℝ)/(4*Real.log H^(U+1))

variable {H N P k U M D : ℕ} {m C : ℝ} {a b : Ar} {K : ℕ → ℝ}

theorem Piece.cancellation (hp : Piece H N P m M D b a)
    (hl : 1 ≤ Real.log H) (ht : Twisted H U) :
    R4ShortAt H D U 3 U (fun n => (a n:ℂ)) := by
  intro q hq χ hχ hq' j x y hj hj'
  let ψ := χ.changeLevel (dvd_mul_right q j)
  let f (n : ℕ) := ψ (n : ZMod (q*j))
  let _ : NeZero (q*j) := ⟨(Nat.mul_pos (NeZero.pos q) hj).ne'⟩
  have hf : Cancellation H (ablRoughPrimeBound (H:ℝ)) U f := by
    refine ⟨?_,fun n => DirichletCharacter.norm_le_one ψ _,ht q χ hχ hq' j hj hj'⟩
    intro u v
    rw [show f (u*v) = ψ ((u*v:ℕ) : ZMod (q*j)) from rfl,Nat.cast_mul,map_mul]
  have he : coprimeCharacterMoment χ j (Ioc x y) (fun n => (a n:ℂ)) =
      ∑ n ∈ Ioc x y, (a n:ℂ)*f n := by
    rw [coprimeCharacterMoment,sum_filter]
    apply sum_congr rfl
    intro n _
    simp only [f,ψ,changeLevel_natCast_mul_level,mul_ite,mul_zero]
  rw [he]
  exact moment hl hp.small hp.regular hp.support hf x y

def kernel (k N : ℕ) (w : Ar) (n : ℕ) : ℝ :=
  ∑ r ∈ WangS7.r7Above (49999/100000) k, w r * FIGold.apKernel N r n

theorem total_kernel (k N : ℕ) (w : Ar) (f : ℕ → ℝ) :
    total N (kernel k N w) f =
      weightedError (WangS7.r7Above (49999/100000) k) w (FIGold.apSum N f) := by
  unfold total kernel weightedError FIGold.apSum
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

theorem panel_bound (h : Window (2^k) N m) (ht : Twisted (2^k) U) (w : Ar)
    (hu : ∀ (M D : ℕ) (B A : Ar), R4Physical (2^k) P M D B A → FIGold.Inside N B A →
      m-0.0001 ≤ Real.log D/Real.log (2^k:ℕ) →
      R4ShortAt (2^k) D U 3 U (fun n => (A n:ℂ)) →
      |weightedError (WangS7.r7Above (49999/100000) k) w
        (fun r => FIGold.apCentered N r (B*A))| ≤ C) :
    PerPanel k N P (ablRoughPrimeBound ((2^k:ℕ):ℝ)) m C (kernel k N w) := by
  intro a b ha hb i hi
  obtain ⟨M,D,B,A,hp,he⟩ := panel_piece h ha hb i hi
  rw [he,total_kernel]
  exact hu M D B A hp.phys hp.inside hp.exponent (hp.cancellation h.log ht)

end L4Edge
end
