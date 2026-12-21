import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Cell
import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Total
import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Moments

/- The order of the dyadic variables is chosen separately on each
   rectangle. Only the smaller one needs character cancellation. -/
noncomputable section
namespace L4Edge
open Finset Goldbach.Dyadic2k.HighModulus
open scoped Classical

structure Piece (H N P : ℕ) (m : ℝ) (M D : ℕ) (B A : Ar) : Prop where
  phys : R4Physical H P M D B A
  inside : FIGold.Inside N B A
  exponent : m-0.0001 ≤ expo H D
  regular : Regular A
  small : 2*D ≤ H
  support : ∀ n : ℕ, A n ≠ 0 → 1 < n ∧ Clean (ablRoughPrimeBound (H:ℝ)) n ∧ n ≤ 2*D

variable {H N P k z d M D : ℕ} {m : ℝ} {a b : Ar} {T S : ℕ → Prop}

theorem Row.power (hb : Row N m z b) (hlog : 1 ≤ Real.log H)
    (T : ℕ → Prop) (e : ℕ) (he : 1 ≤ e) (n : ℕ) :
    |clip b T n| ≤ (Real.log H*(n.divisors.card:ℝ))^e := by
  have hl := zero_lt_one.trans_le hlog
  by_cases hn : clip b T n = 0
  · rw [hn,abs_zero]
    positivity
  obtain ⟨ht,hh⟩ := clip_active hn
  have hn₀ : 0 < n := Nat.pos_of_ne_zero fun he => hh (by simp [he])
  rw [clip_eq,ite_eq_left ht]
  refine (hb.bound n hn₀).trans (le_trans ?_
    (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hlog (tau_one hn₀)) he))
  rw [pow_one]
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) hlog

theorem make_piece (h : Window H N m) (hp : Panel H P m M D) (hle : D ≤ M)
    (hb : Row N m (ablRoughPrimeBound (H:ℝ)) b)
    (ha : Row N m (ablRoughPrimeBound (H:ℝ)) a)
    (hs : Segment S) (ht' : ∀ n, T n → n ∈ Ioc M (2*M))
    (hs' : ∀ n, S n → n ∈ Ioc D (2*D))
    (hc : ∀ x y, T x → S y → x*y < N) : Piece H N P m M D (clip b T) (clip a S) := by
  have hm := hp.lowerM
  have hd := hp.lowerD
  have he : D*D ≤ H := (Nat.mul_le_mul_right _ hle).trans hp.upper
  have hD : 0 < D := by omega
  have hhalf := h.half hD he
  have hi : FIGold.Inside N (clip b T) (clip a S) :=
    fun y x hy hx => hc x y (clip_active hx).1 (clip_active hy).1
  have hx : ∀ n, clip b T n ≠ 0 → n ∈ Ioc M (2*M) := fun n hn => ht' n (clip_active hn).1
  have hy : ∀ n, clip a S n ≠ 0 → n ∈ Ioc D (2*D) := fun n hn => hs' n (clip_active hn).1
  have hz (n : ℕ) (hn : clip a S n ≠ 0) : Clean (ablRoughPrimeBound (H:ℝ)) n :=
    (ha.support n (clip_active hn).2).2
  have hphys : R4Physical H P M D (clip b T) (clip a S) := by
    refine ⟨hd,hle,hp.lower,hp.upper,⟨?_,hhalf.1⟩,hhalf.2,hx,hy,
      fun n x hn hx => (hi n x hn hx).trans_le h.hi,?_,
      hb.power h.log T 7 (by decide),ha.power h.log S 4 (by decide)⟩
    · exact (show 333/1000 ≤ m - 0.0001 by linarith [h.level.low]).trans hp.sizeD
    intro n hn p hpr hpn
    obtain ⟨hle',hq⟩ := Nat.mem_primesLE.mp hpr
    have hn' := hD.trans (mem_Ioc.mp (hy n hn)).1
    exact (hz n hn p (hq.mem_primeFactors hpn hn'.ne')).not_ge hle'
  refine ⟨hphys,hi,hp.sizeD,ha.short S hs (fun n hn => h.short hD he (hs' n hn)),
    (Nat.mul_le_mul_right D (by omega : 2 ≤ M)).trans hp.upper,?_⟩
  intro n hn
  obtain ⟨hd₁,hd₂⟩ := mem_Ioc.mp (hy n hn)
  exact ⟨by omega,hz n hn,hd₂⟩

theorem panel_piece (h : Window (2^k) N m)
    (ha : Row N m (ablRoughPrimeBound ((2^k:ℕ):ℝ)) a)
    (hb : Row N m (ablRoughPrimeBound ((2^k:ℕ):ℝ)) b)
    (i : Tag) (hi : i ∈ panels k P m) :
    ∃ (M D : ℕ) (B A : Ar), Piece (2^k) N P m M D B A ∧
      clip a (col (2^k) P i) * clip b (row (2^k) N P i) = B*A := by
  have hp := (mem_filter.mp hi).2
  have h₁ : ∀ n, col (2^k) P i n → n ∈ Ioc (width i) (2*width i) := fun _ h => h.1
  have h₂ : ∀ n, row (2^k) N P i n → n ∈ Ioc (depth i) (2*depth i) := fun _ h => h.1
  rcases le_total (depth i) (width i) with hle|hle
  · exact ⟨_,_,_,_,make_piece (T:=col (2^k) P i) (S:=row (2^k) N P i)
      h hp hle ha hb (next_segment _ _ _ _ _) h₁ h₂
      (fun _ _ h₁ h₂ => cuts_inside h₁ h₂),rfl⟩
  exact ⟨_,_,_,_,make_piece (S:=col (2^k) P i) (T:=row (2^k) N P i)
    h hp.swap hle hb ha (first_segment _ _ _) h₂ h₁
    (fun _ _ h₂ h₁ => (Nat.mul_comm ..).trans_lt (cuts_inside h₁ h₂)),mul_comm ..⟩

end L4Edge
end
