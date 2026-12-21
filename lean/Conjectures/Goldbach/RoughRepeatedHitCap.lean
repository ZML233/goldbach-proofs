import Mathlib

namespace RepeatCharge
open Finset
noncomputable section
private def D (x : ℝ) (F : ℝ → ℝ) (t : ℝ) := F (t+x)-F (t-x)
private def Q (x : ℝ) := (max x 0)^2
private theorem qm : Monotone Q := by
  intro x y h
  unfold Q
  gcongr
private theorem symQ (x : ℝ) : Q x + Q (-x) = x^2 := by
  unfold Q
  rcases le_total x 0 with h|h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)];ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)];ring
private theorem profile {x : ℝ} (hx : 0 ≤ x) :
    Monotone (D x (D x Q)) ∧ ∀ t, 0 ≤ D x (D x Q) t ∧ D x (D x Q) t ≤ 8*x^2 := by
  let F := D x (D x Q)
  have fr (t : ℝ) : F t + F (-t) = 8*x^2 := by
    simp only [F,D,add_sub_cancel_right,sub_add_cancel]
    have a := symQ (t+x+x)
    have b := symQ (t-x-x)
    rw [show -(t+x+x) = -t-x-x by ring] at a
    rw [show -(t-x-x) = -t+x+x by ring] at b
    linarith [symQ t]
  have fl (t : ℝ) (ht : t ≤ 0) : F t = Q (t+x+x) := by
    simp only [F,D,add_sub_cancel_right,sub_add_cancel]
    have e (z : ℝ) (h : z ≤ 0) : Q z = 0 := by simp [Q,max_eq_right h]
    rw [e t ht, e (t-x-x) (by linarith)]
    ring
  have lo (t : ℝ) (ht : t ≤ 0) : 0 ≤ F t ∧ F t ≤ 8*x^2 := by
    rw [fl t ht]
    refine ⟨sq_nonneg _,?_⟩
    apply le_trans (qm (show t+x+x ≤ 2*x by linarith))
    unfold Q
    rw [max_eq_left (by positivity)]
    nlinarith [sq_nonneg x]
  have lm (t u : ℝ) (h : t ≤ u) (hu : u ≤ 0) : F t ≤ F u := by
    rw [fl t (h.trans hu), fl u hu]
    exact qm (by linarith)
  have rm (t u : ℝ) (h : t ≤ u) (ht : 0 ≤ t) : F t ≤ F u := by
    linarith [lm (-u) (-t) (by linarith) (by linarith),fr t,fr u]
  constructor
  · intro t u h
    rcases le_total u 0 with hu|hu
    · exact lm t u h hu
    rcases le_total t 0 with ht|ht
    · exact (lm t 0 ht le_rfl).trans (rm 0 u hu le_rfl)
    · exact rm t u h ht
  · intro t
    change 0 ≤ F t ∧ F t ≤ _
    rcases le_total t 0 with h|h
    · exact lo t h
    · obtain ⟨ha,hb⟩ := lo (-t) (by linarith)
      constructor <;> linarith [fr t]

-- Three differences of a monotone function with values in [0,M] lie in [-2M,M].
-- Pair the two-minus vertices of the sign cube with adjacent one-minus vertices.
private theorem three {F : ℝ → ℝ} {M : ℝ} (hm : Monotone F)
    (hF : ∀ t, 0 ≤ F t ∧ F t ≤ M) {x y z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (t : ℝ) :
    -2*M ≤ D x (D y (D z F)) t ∧ D x (D y (D z F)) t ≤ M := by
  unfold D
  constructor
  · linarith only [
      hm (show t+x+y-z ≤ t+x+y+z by linarith),
      hm (show t-x-y-z ≤ t+x-y-z by linarith),
      (hF (t+x-y+z)).2,(hF (t-x+y+z)).2,
      (hF (t-x+y-z)).1,(hF (t-x-y+z)).1]
  · linarith only [
      hm (show t+x-y-z ≤ t+x+y-z by linarith),
      hm (show t-x+y-z ≤ t-x+y+z by linarith),
      hm (show t-x-y+z ≤ t+x-y+z by linarith),
      (hF (t+x+y+z)).2,(hF (t-x-y-z)).1]

private theorem bound {F : ℝ → ℝ} {M : ℝ} (hm : Monotone F)
    (hF : ∀ t, 0 ≤ F t ∧ F t ≤ M) {l : List ℝ}
    (hl : ∀ x ∈ l, 0 ≤ x) (hn : l.length ≤ 5) (t : ℝ) : l.foldr D F t ≤ 6*M := by
  have h0 : 0 ≤ M := le_trans (hF 0).1 (hF 0).2
  rcases l with _|⟨a, _|⟨b, _|⟨c, _|⟨d, _|⟨e, _|⟨f,l⟩⟩⟩⟩⟩⟩
  · simpa using (hF t).2.trans (show M ≤ 6*M by linarith)
  · simp only [List.foldr_cons,List.foldr_nil,D]
    linarith [(hF (t+a)).2,(hF (t-a)).1]
  · simp only [List.foldr_cons,List.foldr_nil,D]
    linarith [(hF (t+a+b)).2,(hF (t+a-b)).1,(hF (t-a+b)).1,(hF (t-a-b)).2]
  · simp at hl
    exact (three hm hF hl.1 hl.2.1 hl.2.2 t).2.trans (by linarith)
  · simp at hl
    have h := three hm hF hl.2.1 hl.2.2.1 hl.2.2.2
    change D b (D c (D d F)) (t+a) - D b (D c (D d F)) (t-a) ≤ _
    linarith [(h (t+a)).2,(h (t-a)).1]
  · simp at hl
    have h := three hm hF hl.2.2.1 hl.2.2.2.1 hl.2.2.2.2
    let G := D c (D d (D e F))
    change G (t+a+b) - G (t+a-b) - (G (t-a+b)-G (t-a-b)) ≤ _
    linarith only [(h (t+a+b)).2,(h (t+a-b)).1,(h (t-a+b)).1,(h (t-a-b)).2]
  · simp at hn; omega

end
end RepeatCharge
open RepeatCharge Finset
set_option maxHeartbeats 1100000 in

theorem Conjectures.Goldbach.RoughRepeatedHitCap : (by
  classical
  exact
    let X := fun n : ℕ => n.primeFactorsList.map (fun p => Real.log (p:ℝ) / Real.log (n:ℝ))
    let b := fun n : ℕ => max (((X n).foldr
      (fun x (F : ℝ → ℝ) (t : ℝ) => F (t+x) - F (t-x)) (fun t : ℝ => (max t 0)^2)) 0) 0
    let I := fun N : ℕ => (Finset.Ico 2 N).filter
      (fun n => (N-n).Prime ∧ ¬ Squarefree n ∧ (X n).length ≤ 7)
    ∀ N : ℕ, 4 ≤ N →
      (∑ n ∈ I N, b n) * (Real.log (N:ℝ))^2 ≤
        12 * Real.sqrt (N:ℝ) * (Real.log (N:ℝ))^2 +
        192 * ∑ m ∈ (Finset.Ico 2 N).filter Nat.Prime, (Real.log (m:ℝ))^2 *
          min (N.primeCounting : ℝ) ((N:ℝ) / (m:ℝ)^2)) := by
  classical
  intro X b I N hN
  let S := (Ico 2 N).filter Nat.Prime
  let J := (I N).filter fun n => n*n ≤ N
  let U := fun p => (I N).filter fun n => p^2 ∣ n
  let L := Real.log (N:ℝ)
  have prop (n : ℕ) (hn : n ∈ I N) :
      2 ≤ n ∧ n < N ∧ Nat.Prime (N-n) ∧ ¬Squarefree n ∧ (X n).length ≤ 7 :=
    ⟨(mem_Ico.mp (mem_filter.mp hn).1).1,(mem_Ico.mp (mem_filter.mp hn).1).2,(mem_filter.mp hn).2⟩
  have small : (J.card:ℝ) ≤ Real.sqrt (N:ℝ) := by
    have sub : J ⊆ Icc 1 N.sqrt := by
      intro n hn
      obtain ⟨hna,hnb⟩ := mem_filter.mp hn
      exact mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 2) (prop n hna).1,Nat.le_sqrt.mpr hnb⟩
    have le := card_le_card sub
    rw [Nat.card_Icc] at le
    apply Real.le_sqrt_of_sq_le
    have hm : J.card * J.card ≤ N := Nat.le_sqrt.mp (by omega)
    rw [sq]
    exact_mod_cast hm
  have cap (p : ℕ) (hp : p ∈ S) :
      ((U p).card:ℝ) ≤ min (N.primeCounting : ℝ) ((N:ℝ) / (p:ℝ)^2) := by
    have hp0 := (mem_filter.mp hp).2.pos
    apply le_min
    · apply Nat.cast_le.mpr
      change (U p).card ≤ Nat.count Nat.Prime (N+1)
      rw [Nat.count_eq_card_filter_range]
      apply card_le_card_of_injOn (fun n => N-n)
      · intro n hn
        exact mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega),(prop n (mem_filter.mp hn).1).2.2.1⟩
      · intro n hn m hm h
        have a := (prop n (mem_filter.mp hn).1).2.1
        have z := (prop m (mem_filter.mp hm).1).2.1
        dsimp at h
        omega
    · have hh : (U p).card ≤ (Icc 1 (N/p^2)).card := by
        apply card_le_card_of_injOn (fun n => n/p^2)
        · intro n hn
          obtain ⟨ha,hb⟩ := mem_filter.mp hn
          obtain ⟨h1,h2,_⟩ := prop n ha
          exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hb) (by positivity),
            Nat.div_le_div_right h2.le⟩
        · intro n hn m hm h
          exact (Nat.mul_div_cancel' (mem_filter.mp hn).2).symm.trans
            ((congrArg (p^2 * ·) h).trans (Nat.mul_div_cancel' (mem_filter.mp hm).2))
      simp only [Nat.card_Icc,Nat.add_sub_cancel] at hh
      refine le_trans (Nat.cast_le.mpr hh) ?_
      rw [← Nat.cast_pow]; exact Nat.cast_div_le
  have charge (n : ℕ) (hn : n ∈ I N) : b n * L^2 ≤
      (if n*n ≤ N then 12*L^2 else 0) +
        ∑ p ∈ S, if p^2 ∣ n then 192*(Real.log p)^2 else 0 := by
    obtain ⟨hn2,hnN,_,hns,hlen⟩ := prop n hn
    rw [Nat.squarefree_iff_prime_squarefree] at hns
    push Not at hns
    obtain ⟨p,hp,hpd⟩ := hns
    have hp0 := hp.pos
    have hp1 := hp.one_lt
    have hpn : p*p ≤ n := Nat.le_of_dvd (by omega) hpd
    have hpN : p ∈ S := mem_filter.mpr ⟨mem_Ico.mpr ⟨hp.two_le,by nlinarith⟩,hp⟩
    have ln : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1<n by omega))
    have lp : 0 ≤ Real.log p := Real.log_natCast_nonneg _
    let x := Real.log p / Real.log n
    have hx : 0 ≤ x := div_nonneg lp ln.le
    have bb : b n ≤ 48*x^2 := by
      let f := fun v : ℕ => Real.log v / Real.log n
      have hm : (n/(p*p)) ≠ 0 := (Nat.div_pos hpn (by positivity)).ne'
      have per := Nat.perm_primeFactorsList_mul hm (show p*p ≠ 0 by positivity)
      rw [Nat.div_mul_cancel hpd] at per
      have per2 := Nat.perm_primeFactorsList_mul hp0.ne' hp0.ne'
      rw [Nat.primeFactorsList_prime hp] at per2
      let l := (n/(p*p)).primeFactorsList.map f
      have hh : (X n).Perm (l ++ [x,x]) := by
        have eq (w : List ℕ) : w.map (fun p => Real.log (p:ℝ)/Real.log (n:ℝ)) = w.map f := by
          induction w with
          | nil => rfl
          | cons p w ih => exact congrArg (List.cons _) ih
        unfold X
        rw [eq]
        have e := (per.trans (List.Perm.append_left _ per2)).map f
        rw [List.map_append] at e
        exact e
      have hl : l.length ≤ 5 := by rw [hh.length_eq,List.length_append] at hlen; simp at hlen; omega
      have hl0 : ∀ v ∈ l, 0 ≤ v := by
        intro v hv
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
        exact div_nonneg (Real.log_natCast_nonneg _) ln.le
      have comm (a b : ℝ) (F : ℝ → ℝ) : D b (D a F) = D a (D b F) := by
        funext t
        unfold D
        rw [show t+b+a = t+a+b by ring,show t+b-a=t-a+b by ring,
          show t-b+a=t+a-b by ring,show t-b-a=t-a-b by ring]
        ring
      change max ((X n).foldr D Q 0) 0 ≤ _
      rw [hh.foldr_eq' (f:=D) (fun a _ b _ => comm a b) Q,List.foldr_append]
      obtain ⟨hh1,hh2⟩ := profile hx
      exact max_le ((bound hh1 hh2 hl0 hl 0).trans (by linarith)) (by positivity)
    have ub := mul_le_mul_of_nonneg_right bb (sq_nonneg L)
    by_cases sm : n*n ≤ N
    · have he := Real.log_le_log (by positivity : 0 < (p:ℝ)*p) (show (p:ℝ)*p ≤ n by exact_mod_cast hpn)
      rw [Real.log_mul (by positivity) (by positivity)] at he
      have h2 : x ≤ 1/2 := (div_le_iff₀ ln).mpr (by linarith)
      rw [ite_eq_left sm]
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
        (bb.trans (by nlinarith)) (sq_nonneg L)) (sum_nonneg fun i _ => by split <;> positivity)
    · have hN0 : 0 < N := by omega
      have he := Real.log_le_log (by positivity : 0 < (N:ℝ)) (show (N:ℝ) ≤ (n:ℝ)*n by exact_mod_cast le_of_not_ge sm)
      rw [Real.log_mul (by positivity) (by positivity)] at he
      have hxl : x * L ≤ 2*Real.log p := by
        calc
          _ ≤ x * (Real.log n + Real.log n) := mul_le_mul_of_nonneg_left he hx
          _ = _ := by unfold x; field_simp; ring
      have hl : 0 ≤ L := Real.log_natCast_nonneg _
      have hsq := pow_le_pow_left₀ (mul_nonneg hx hl) hxl 2
      rw [ite_eq_right sm,zero_add]
      refine le_trans ?_ (single_le_sum (f:=fun i : ℕ => if i^2 ∣ n then 192*(Real.log i)^2 else 0)
        (fun i _ => by split <;> positivity) hpN)
      rw [ite_eq_left (show p^2 ∣ n by rwa [sq])]
      nlinarith only [ub,hsq]
  rw [sum_mul]
  apply le_trans (sum_le_sum charge)
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,sum_comm]
  apply add_le_add
  · change (J.card:ℝ) * (12*L^2) ≤ 12 * Real.sqrt (N:ℝ) * L^2
    nlinarith only [mul_le_mul_of_nonneg_right small (sq_nonneg L)]
  · rw [mul_sum]
    apply sum_le_sum
    intro p hp
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    change ((U p).card:ℝ) * _ ≤ _
    nlinarith only [mul_le_mul_of_nonneg_right (cap p hp) (sq_nonneg (Real.log p))]
