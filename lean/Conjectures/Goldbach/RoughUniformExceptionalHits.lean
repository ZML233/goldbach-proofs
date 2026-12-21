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
private theorem repeatCap : (by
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


namespace OuterCap
open Finset
private theorem totalLog (l : List ℕ) (hl : 0 ∉ l) :
    (l.map (fun x : ℕ => Real.log (x:ℝ))).sum = Real.log (l.prod:ℝ) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp at hl
    rw [List.map_cons,List.sum_cons,ih hl.2,List.prod_cons,Nat.cast_mul,
      Real.log_mul (by exact_mod_cast Ne.symm hl.1) (by exact_mod_cast List.prod_ne_zero hl.2)]

private theorem height (l : List ℝ) (hl : ∀ x ∈ l, 0 ≤ x) (y : ℝ) (hy : y + l.sum ≤ 1) :
    |l.foldr D Q y| ≤ (2:ℝ)^l.length := by
  induction l generalizing y with
  | nil =>
    simp at hy
    change |(max y 0)^2| ≤ (2:ℝ)^0
    rw [abs_of_nonneg (sq_nonneg _),pow_zero]
    exact pow_le_one₀ (le_max_right _ _) (max_le hy zero_le_one)
  | cons x xs ih =>
    simp at hl hy
    rw [List.foldr_cons,List.length_cons,pow_succ]
    rw [D]
    refine (abs_sub _ _).trans ?_
    linarith only [ih hl.2 (y+x) (by linarith),ih hl.2 (y-x) (by linarith)]

private theorem tailAux (i : ℕ) (hi : 2 ≤ i) :
    (Real.log (i:ℝ))^2 / (i:ℝ)^2 ≤
      32 / Real.sqrt ((i-1:ℕ):ℝ) - 32 / Real.sqrt (i:ℝ) := by
  have ha : 0 < (i:ℝ) := by positivity
  have hb : 0 < ((i-1:ℕ):ℝ) := by exact_mod_cast (show 0 < i-1 by omega)
  have hs := Real.log_le_rpow_div ha.le (by norm_num : (0:ℝ) < 1/4)
  have hs2 := pow_le_pow_left₀ (Real.log_natCast_nonneg i) hs 2
  rw [div_pow,← Real.rpow_mul_natCast ha.le,show (1/4:ℝ)*(2:ℕ)=1/2 by norm_num,
      ← Real.sqrt_eq_rpow] at hs2
  let a := Real.sqrt (i:ℝ)
  let b := Real.sqrt ((i-1:ℕ):ℝ)
  have hpa : 0 < a := Real.sqrt_pos.2 ha
  have hpb : 0 < b := Real.sqrt_pos.2 hb
  have eq : (i:ℝ) = a^2 := (Real.sq_sqrt ha.le).symm
  have hdiff : a^2-b^2 = 1 := by
    rw [← eq,show b^2 = _ from Real.sq_sqrt hb.le,Nat.cast_sub (by omega)]
    push_cast;ring
  have hba : b ≤ a := Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le i 1)
  refine le_trans (div_le_div_of_nonneg_right hs2 (sq_nonneg _)) ?_
  change a / (1/4)^2 / (i:ℝ)^2 ≤ 32 / b - 32 / a
  rw [eq]
  have hh : b ≤ 2*a^2*(a-b) := by
    have e : (a+b)*(a-b)=1 := by nlinarith
    nlinarith only [congrArg (fun x => b*x) e, mul_le_mul_of_nonneg_right
      (show b*(a+b) ≤ 2*a^2 by nlinarith) (sub_nonneg.mpr hba)]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hh hpa.le]
private theorem tails (N K : ℕ) (hK : 2 ≤ K) :
    192 * ∑ m ∈ (Finset.Ico 2 N).filter Nat.Prime, (Real.log (m:ℝ))^2 *
        min (N.primeCounting : ℝ) ((N:ℝ) / (m:ℝ)^2) ≤
      192 * (K:ℝ) * (N.primeCounting:ℝ) * (Real.log (K:ℝ))^2 +
        6144 * (N:ℝ) / Real.sqrt (K:ℝ) := by
  let S := (Ico 2 N).filter Nat.Prime
  let f := fun m : ℕ => (Real.log (m:ℝ))^2 * min (N.primeCounting : ℝ) ((N:ℝ) / (m:ℝ)^2)
  have u : ∑ m ∈ S.filter (· ≤ K), f m ≤ (K:ℝ)*N.primeCounting*(Real.log K)^2 := by
    have hsub : S.filter (· ≤ K) ⊆ Icc 1 K := by
      intro i hi
      have h := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hi).1).1).1
      exact mem_Icc.mpr ⟨by omega,(mem_filter.mp hi).2⟩
    calc
      _ ≤ ∑ m ∈ S.filter (· ≤ K), (Real.log K)^2 * N.primeCounting := by
        apply sum_le_sum
        intro m hm
        have mm := mem_Icc.mp (hsub hm)
        have pm : 0 < m := mm.1
        have hl := Real.log_natCast_nonneg m
        exact mul_le_mul (pow_le_pow_left₀ hl (Real.log_le_log (by positivity) (by exact_mod_cast mm.2)) 2)
          (min_le_left _ _) (by positivity) (by positivity)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        have h := card_le_card hsub
        rw [Nat.card_Icc] at h
        rw [show (K:ℝ)*N.primeCounting*(Real.log K)^2 = K*((Real.log K)^2 * N.primeCounting) by ring]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show (S.filter (· ≤ K)).card ≤ K by omega))
          (by positivity)
  have v : ∑ m ∈ S.filter (fun i => ¬ i ≤ K), f m ≤ (N:ℝ)*(32/Real.sqrt K) := by
    let t := fun i : ℕ => -(32:ℝ)/Real.sqrt ((i-1:ℕ):ℝ)
    calc
      _ ≤ ∑ m ∈ Ico (K+1) (max K N+1), f m := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro m hm
          have h := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hm).1).1).2
          have := (mem_filter.mp hm).2
          exact mem_Ico.mpr ⟨by omega,by omega⟩
        · intros; unfold f; positivity
      _ ≤ ∑ m ∈ Ico (K+1) (max K N+1), (N:ℝ)*(t (m+1)-t m) := by
        apply sum_le_sum
        intro m hm
        have h := (mem_Ico.mp hm).1
        apply (mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)).trans
        rw [show (Real.log (m:ℝ))^2 * ((N:ℝ)/(m:ℝ)^2) =
          N*((Real.log (m:ℝ))^2/(m:ℝ)^2) by ring]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        unfold t
        rw [Nat.add_sub_cancel, neg_div, neg_div, neg_sub_neg]
        exact tailAux m (by omega)
      _ ≤ _ := by
        rw [← mul_sum,sum_Ico_sub t (by omega)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        unfold t
        simp only [Nat.add_sub_cancel,neg_div]
        linarith [show (0:ℝ) ≤ 32/Real.sqrt (max K N:ℕ) by positivity]
  change 192 * (∑ m ∈ S, f m) ≤ _
  rw [← sum_filter_add_sum_filter_not S (· ≤ K)]
  rw [div_eq_mul_inv (6144 * (N:ℝ))]
  rw [div_eq_mul_inv] at v
  linarith only [u,v]
end OuterCap
open OuterCap

set_option maxHeartbeats 2000000 in

theorem Conjectures.Goldbach.RoughUniformExceptionalHits : (by
  classical
  exact
    let I := fun N : ℕ => (Finset.Ico 2 N).filter (fun n => (N-n).Prime)
    let X := fun n : ℕ => n.primeFactorsList.map (fun p => Real.log (p:ℝ) / Real.log (n:ℝ))
    let b := fun n : ℕ => max (((X n).foldr
      (fun x (F : ℝ → ℝ) (t : ℝ) => F (t+x) - F (t-x)) (fun t : ℝ => (max t 0)^2)) 0) 0
    let bad := fun N n : ℕ => ¬ Squarefree n ∨ ¬ n.Coprime N ∨
      (n:ℝ)*(Real.log (N:ℝ))^3 < N ∨ ((N-n:ℕ):ℝ)*(Real.log (N:ℝ))^3 < N
    ∀ N K : ℕ, 4 ≤ N → 2 ≤ K →
      ∀ T : Finset ℕ, T ⊆ I N → (∀ n ∈ T, (X n).length ≤ 7 ∧ bad N n) →
      (∑ n ∈ T, b n) * (Real.log (N:ℝ))^2 ≤
        (268 * Real.sqrt (N:ℝ) + 256) * (Real.log (N:ℝ))^2 + 256 * (N:ℝ) / Real.log (N:ℝ) +
        192 * (K:ℝ) * (N.primeCounting:ℝ) * (Real.log (K:ℝ))^2 +
        6144 * (N:ℝ) / Real.sqrt (K:ℝ)) := by
  classical
  intro I X b bad N K hN hK T hT ht
  let L := Real.log (N:ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  let S := T.filter Squarefree
  let J := (Ico 2 N).filter (fun n => (N-n).Prime ∧ ¬ Squarefree n ∧ (X n).length ≤ 7)
  have sub : T.filter (fun n => ¬ Squarefree n) ⊆ J := by
    intro n hn
    obtain ⟨hh,hns⟩ := mem_filter.mp hn
    obtain ⟨i,pr⟩ := mem_filter.mp (hT hh)
    exact mem_filter.mpr ⟨i,pr,hns,(ht n hh).1⟩
  have recs := repeatCap N hN
  change (∑ n ∈ J, b n) * L^2 ≤ _ at recs
  have hrec := (mul_le_mul_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg (f:=b) sub (fun _ _ _ => le_max_right _ _)) (sq_nonneg L)).trans recs
  have hb (n : ℕ) (hn : n ∈ S) : b n ≤ 128 := by
    have hm := (mem_filter.mp hn).1
    have hn2 := (mem_Ico.mp (mem_filter.mp (hT hm)).1).1
    have ln := Real.log_pos (by exact_mod_cast (show 1 < n by omega) : (1:ℝ) < n)
    let f := fun i : ℕ => Real.log (i:ℝ) / Real.log n
    have eq : X n = n.primeFactorsList.map f := by
      unfold X
      generalize n.primeFactorsList = l
      induction l with
      | nil => rfl
      | cons p l ih => exact congrArg (List.cons _) ih
    have hl : ∀ x ∈ X n, 0 ≤ x := by
      rw [eq]
      intro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact div_nonneg (Real.log_natCast_nonneg _) ln.le
    have sm : (X n).sum = 1 := by
      have dd (l : List ℕ) : (l.map f).sum =
          (l.map (fun i : ℕ => Real.log (i:ℝ))).sum / Real.log n := by
        induction l with
        | nil => simp
        | cons a l ih => simp only [List.map_cons,List.sum_cons,ih,add_div]; rfl
      have hn0 : 0 ∉ n.primeFactorsList := fun h => (Nat.prime_of_mem_primeFactorsList h).ne_zero rfl
      rw [eq,dd,totalLog _ hn0,Nat.prod_primeFactorsList (by omega),div_self ln.ne']
    have le := height _ hl 0 (by linarith)
    have pow : (2:ℝ)^(X n).length ≤ 128 :=
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (ht n hm).1).trans (by norm_num)
    exact max_le ((le_abs_self _).trans (le.trans pow)) (by norm_num)
  let W := Icc 1 N.sqrt
  let Y := range (⌊(N:ℝ)/L^3⌋₊+1)
  let m := fun i : ℕ => N-i
  let G := Y ∪ Y.image m ∪ (W.image m ∪ W.image (fun i => N-N/i))
  have subS : S ⊆ G := by
    intro n hn
    obtain ⟨hm,hs⟩ := mem_filter.mp hn
    obtain ⟨hi,pr⟩ := mem_filter.mp (hT hm)
    obtain ⟨hn2,hnN⟩ := mem_Ico.mp hi
    have e : m (N-n) = n := by unfold m;omega
    have inY (i : ℕ) (le : (i:ℝ)*L^3 < N) : i ∈ Y :=
      mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor ((le_div_iff₀ (by positivity)).mpr le.le)))
    rcases (ht n hm).2 with h|h|h|h
    · exact (h hs).elim
    · apply mem_union_right
      have ng : n.gcd N ≠ 1 := h
      have a := Nat.gcd_dvd_left n N
      have d := Nat.gcd_dvd_right n N
      have en := (pr.dvd_iff_eq ng).mp (Nat.dvd_sub d a)
      have hd : N-n ∣ N := en.symm ▸ d
      let p := N-n
      let q := N/p
      have eq : p*q = N := Nat.mul_div_cancel' hd
      have pp : 0 < p := pr.pos
      rcases le_total p q with h|h
      · apply mem_union_left; exact mem_image.mpr ⟨p,mem_Icc.mpr ⟨pp,Nat.le_sqrt.mpr
          ((Nat.mul_le_mul_left p h).trans_eq eq)⟩, e⟩
      · apply mem_union_right
        have pq : 0 < q := Nat.div_pos (Nat.sub_le N n) pp
        refine mem_image.mpr ⟨q,mem_Icc.mpr ⟨pq,Nat.le_sqrt.mpr
          ((Nat.mul_le_mul_right q h).trans_eq eq)⟩,?_⟩
        rw [show N/q=p by exact (Nat.div_eq_of_eq_mul_left pq eq.symm)]
        exact e
    · exact mem_union_left _ (mem_union_left _ (inY n h))
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨_,inY (N-n) h,e⟩))
  have c : S.card ≤ Y.card + Y.card + (W.card + W.card) := by
    apply le_trans (card_le_card subS)
    exact (card_union_le _ _).trans (add_le_add
      ((card_union_le _ _).trans (add_le_add le_rfl card_image_le))
      ((card_union_le _ _).trans (add_le_add card_image_le card_image_le)))
  have cw : (W.card:ℝ) ≤ Real.sqrt N := by
    apply Real.le_sqrt_of_sq_le
    unfold W
    rw [Nat.card_Icc,sq]
    exact_mod_cast (show (N.sqrt+1-1)*(N.sqrt+1-1) ≤ N by simpa using Nat.sqrt_le N)
  have cy : (Y.card:ℝ) ≤ (N:ℝ)/L^3+1 := by
    unfold Y; rw [card_range,Nat.cast_add,Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  have cs : (S.card:ℝ) ≤ (N:ℝ)/L^3 + 1 + ((N:ℝ)/L^3+1) + (Real.sqrt N + Real.sqrt N) :=
    (Nat.cast_le.mpr c).trans (by push_cast; gcongr)
  have su := sum_le_sum hb
  rw [sum_const,nsmul_eq_mul] at su
  have c1 := mul_le_mul_of_nonneg_right (su.trans
    (mul_le_mul_of_nonneg_right cs (by norm_num : (0:ℝ) ≤ 128))) (sq_nonneg L)
  change (∑ n ∈ T, b n) * L^2 ≤ (268*Real.sqrt N+256)*L^2 + 256*N/L + _ + _
  rw [← sum_filter_add_sum_filter_not T Squarefree,add_mul]
  have divi : (N:ℝ)/L^3 * L^2 = (N:ℝ)/L := by field_simp
  have eqd : 256*(N:ℝ)/L = 256*((N:ℝ)/L) := by ring
  rw [eqd]
  change (∑ n ∈ S, b n)*L^2 + _ ≤ _
  change _ ≤ 12 * Real.sqrt (N:ℝ)*L^2 + _ at hrec
  linarith only [c1,hrec,divi,tails N K hK]
