import Mathlib
namespace PeriodicWeights
open Finset
lemma pack {t H m : ℕ} (ht : 0 < t) (hm : 0 < m)
    (I : Finset (ℕ × ℕ)) (v : ℕ → ℕ → ℕ → ℂ)
    (S : Finset (ℕ × ℕ × ℕ)) (d : ℕ → ℕ → ℕ)
    (ok : ∀ x ∈ S, (x.1,x.2.1) ∈ I ∧ x.2.2 ≤ H ∧ m ≤ d x.1 x.2.1 ∧
          (d x.1 x.2.1).Coprime t ∧ d x.1 x.2.1 ∣ x.2.2) :
    (∑ x ∈ S, ‖v x.1 x.2.1 (x.2.2 % t)‖^2) ≤
      (1 + ((H/(t*m) : ℕ):ℝ)) * ∑ j ∈ I, ∑ z ∈ range t, ‖v j.1 j.2 z‖^2 := by
  let N := H/(t*m)
  let code := fun x : ℕ × ℕ × ℕ => (x.2.2 / d x.1 x.2.1 / t,(x.1,x.2.1),x.2.2 % t)
  let G := fun c : ℕ × (ℕ × ℕ) × ℕ => ‖v c.2.1.1 c.2.1.2 c.2.2‖^2
  have e : (1 + ((H/(t*m) : ℕ):ℝ)) * (∑ j ∈ I, ∑ z ∈ range t, ‖v j.1 j.2 z‖^2) =
      ∑ c ∈ range (1+N) ×ˢ I ×ˢ range t, G c := by
    simp [sum_product,G,N,nsmul_eq_mul]
  rw [e]
  refine sum_le_sum_of_injOn code ?_ ?_ (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)
  · rintro ⟨x,y,a⟩ ha ⟨u,w,c⟩ hc he
    simp only [code,Prod.mk.injEq] at he
    obtain ⟨h,⟨rfl,rfl⟩,r⟩ := he
    obtain ⟨_,_,_,co,da⟩ := ok _ ha
    obtain ⟨_,_,_,_,dc⟩ := ok _ hc
    have z : (a / d x y) % t = (c / d x y) % t := by
      apply Nat.ModEq.cancel_left_of_coprime (c:=d x y) co.symm
      rw [Nat.mul_div_cancel' da,Nat.mul_div_cancel' dc]
      exact r
    have k := Nat.mod_add_div (a / d x y) t
    rw [z,h,Nat.mod_add_div] at k
    have hh : c = a := by
      calc
        c = d x y * (c / d x y) := (Nat.mul_div_cancel' dc).symm
        _ = a := by rw [k,Nat.mul_div_cancel' da]
    rw [hh]
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨f,h,u,_⟩ := ok _ hx
    refine mem_product.mpr ⟨mem_range.mpr ?_,mem_product.mpr ⟨f,mem_range.mpr (Nat.mod_lt _ ht)⟩⟩
    change x.2.2 / d x.1 x.2.1 / t < 1 + N
    unfold N
    rw [Nat.div_div_eq_div_mul,mul_comm t,add_comm]
    exact Nat.lt_succ_of_le ((Nat.div_le_div_right h).trans
      (Nat.div_le_div_left (Nat.mul_le_mul_right t u) (Nat.mul_pos hm ht)))
end PeriodicWeights


theorem Conjectures.Goldbach.RoughPeriodicEnergyOfUnrestrictedPrimeReciprocalCollisions : (by
  classical
  exact
    ∀ (P K H t D : ℕ) (S : Finset (ℕ × ℕ × ℕ)) (v : ℕ → ℕ → ℕ → ℂ),
    2 ≤ P → 0 < K → K ≤ P → 0 < H → 0 < t →
    (∀ n : ℕ, 0 < n → n ≤ H*K → n.divisors.card ≤ D) →
    (∀ x ∈ S, x.1.Prime ∧ x.2.1.Prime ∧ P ≤ x.2.1 ∧ x.2.1 < x.1 ∧
      x.1 < P+K ∧ 0 < x.2.2 ∧ x.2.2 ≤ H ∧ (x.1 * x.2.1).Coprime t) →
    let a := fun x : ℕ × ℕ × ℕ => x.2.2 * (x.1 - x.2.1)
    let b := fun x : ℕ × ℕ × ℕ => x.1 * x.2.1
    let w := fun x : ℕ × ℕ × ℕ => ‖v x.1 x.2.1 (x.2.2 % t)‖
    let T := fun x : ℕ × ℕ × ℕ => S.filter fun y => a x * b y = a y * b x
    let I := S.image fun x => (x.1,x.2.1)
    (∀ x ∈ S, (T x).card ≤ D * (if b x ∣ a x then K else 2)) ∧
    (∑ x ∈ S, ∑ y ∈ T x, w x * w y) ≤
      (D:ℝ) * (2 * (1 + ((H/t : ℕ):ℝ)) +
        (K:ℝ) * (1 + ((H/(t*P^2) : ℕ):ℝ))) *
      ∑ j ∈ I, ∑ z ∈ Finset.range t, ‖v j.1 j.2 z‖^2) := by
  intro P K H t D S v hp hk kp hh ht hD hS a b w T I
  have gp (x) (h : x ∈ S) : 0 < x.1 - x.2.1 ∧ x.1 - x.2.1 < K := by
    obtain ⟨_,_,_,_,_,_,_⟩ := hS x h
    omega
  have cop (x) (h : x ∈ S) : (b x).Coprime (x.1-x.2.1) := by
    obtain ⟨p,q,l,j,_⟩ := hS x h
    have gd := gp x h
    exact (p.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt gd.1 (by omega))).mul_left
        (q.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt gd.1 (by omega)))
  let g := fun x : ℕ × ℕ × ℕ => x.1 - x.2.1
  have bd (x) (hx : x ∈ S) : (T x).card ≤ D * (if b x ∣ a x then K else 2) := by
    obtain ⟨p,q,l,j,_,tx,u,_⟩ := hS x hx
    have pa : 0 < a x := Nat.mul_pos tx (gp _ hx).1
    have ca : a x ≤ H*K := Nat.mul_le_mul u (gp _ hx).2.le
    have find : ∃ r : ℕ, ¬ b x ∣ a x → r.Prime ∧ r ∣ b x ∧ ¬ r ∣ a x := by
      by_cases z : x.1 ∣ a x
      · refine ⟨_,fun nd => ⟨q,dvd_mul_left _ _,fun e => nd ?_⟩⟩
        exact ((Nat.coprime_primes p q).mpr j.ne').mul_dvd_of_dvd_of_dvd z e
      exact ⟨_,fun _ => ⟨p,dvd_mul_right _ _,z⟩⟩
    obtain ⟨r,hr⟩ := find
    have loc (nd : ¬ b x ∣ a x) (y) (hy : y ∈ T x) : y.1 = r ∨ y.2.1 = r := by
      obtain ⟨pr,dr,nr⟩ := hr nd
      obtain ⟨h,e⟩ := Finset.mem_filter.mp hy
      have dv : r ∣ b y := (pr.coprime_iff_not_dvd.mpr nr).dvd_of_dvd_mul_left
        (m:=a x) (e.symm ▸ dvd_mul_of_dvd_right dr (a y))
      rw [← (hS y h).1.dvd_iff_eq pr.ne_one,← (hS y h).2.1.dvd_iff_eq pr.ne_one]
      exact pr.dvd_mul.mp dv
    let tag := fun y : ℕ × ℕ × ℕ => if b x ∣ a x then y.2.1-P else if y.1=r then 0 else 1
    let code := fun y : ℕ × ℕ × ℕ => (g y,tag y)
    have le : (T x).card ≤ ((a x).divisors ×ˢ Finset.range (if b x ∣ a x then K else 2)).card := by
      apply Finset.card_le_card_of_injOn code
      · intro y hy
        obtain ⟨h,e⟩ := Finset.mem_filter.mp hy
        refine Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨?_,pa.ne'⟩,Finset.mem_range.mpr ?_⟩
        · apply (cop y h).symm.dvd_of_dvd_mul_right
          rw [e]
          exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
        · change tag y < _
          obtain ⟨_,_,_,_,_,_⟩ := hS y h
          unfold tag
          split_ifs <;> omega
      · intro y hy z hz eq
        obtain ⟨h₁,e₁⟩ := Finset.mem_filter.mp hy
        obtain ⟨h₂,e₂⟩ := Finset.mem_filter.mp hz
        obtain ⟨h,f⟩ := Prod.mk.inj eq
        have v := (gp y h₁).1
        have w := (gp z h₂).1
        change g y = g z at h
        change tag y = tag z at f
        unfold g at h
        unfold tag at f
        have yz : y.1 = z.1 ∧ y.2.1 = z.2.1 := by
          by_cases d : b x ∣ a x
          · have Y := (hS y h₁).2.2.1
            have Z := (hS z h₂).2.2.1
            simp only [ite_eq_left d] at f
            omega
          · have ey := loc d y hy
            have ez := loc d z hz
            split_ifs at f <;> omega
        obtain ⟨yl,yr⟩ := yz
        refine Prod.ext yl (Prod.ext yr ?_)
        apply Nat.mul_right_cancel v
        apply Nat.mul_right_cancel (Nat.mul_pos p.pos q.pos)
        dsimp [a,b] at e₁ e₂
        rw [yl,yr] at e₁ ⊢
        exact e₁.symm.trans e₂
    rw [Finset.card_product,Finset.card_range] at le
    exact le.trans (Nat.mul_le_mul_right _ (hD _ pa ca))
  refine ⟨bd,?_⟩
  have flip : (∑ x ∈ S, ∑ y ∈ T x, w y^2) = ∑ x ∈ S, ∑ _y ∈ T x, w x^2 := by
    simp only [T,Finset.sum_filter]
    rw [Finset.sum_comm]
    simp only [eq_comm]
  let L := ∑ j ∈ I, ∑ z ∈ Finset.range t, ‖v j.1 j.2 z‖^2
  let U := S.filter fun x => b x ∣ a x
  have allS : (∑ x ∈ S, w x ^ 2) ≤ (1+((H/t:ℕ):ℝ))*L := by
    simpa only [Nat.mul_one] using
      (PeriodicWeights.pack (H:=H) ht (m:=1) (by decide) I v S (fun _ _ => 1)
      (fun x h => ⟨Finset.mem_image_of_mem (fun x : ℕ × ℕ × ℕ => (x.1,x.2.1)) h,
        (hS x h).2.2.2.2.2.2.1,le_rfl,Nat.coprime_one_left _,one_dvd _⟩))
  have allU : (∑ x ∈ U, w x ^ 2) ≤ (1+((H/(t*P^2):ℕ):ℝ))*L := by
    apply PeriodicWeights.pack (H:=H) ht (m:=P^2) (by positivity) I v U (fun i j => i*j)
    intro x hx
    obtain ⟨h,d⟩ := Finset.mem_filter.mp hx
    obtain ⟨p,q,l,j,_,_,u,r⟩ := hS x h
    refine ⟨Finset.mem_image_of_mem (fun x : ℕ × ℕ × ℕ => (x.1,x.2.1)) h,u,?_,r,?_⟩
    · rw [pow_two]
      exact Nat.mul_le_mul (by omega) l
    · exact (cop x h).dvd_of_dvd_mul_right d
  have A : (∑ x ∈ S, ∑ _y ∈ T x, w x^2) ≤ (D:ℝ) *
      (2 * (1 + ((H/t : ℕ):ℝ)) + (K:ℝ) * (1 + ((H/(t*P^2) : ℕ):ℝ))) * L := by
    calc
      _ ≤ (D:ℝ)*(2 * (∑ x ∈ S, w x^2) + K * (∑ x ∈ U, w x^2)) := by
        unfold U
        rw [Finset.sum_filter,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
        refine Finset.sum_le_sum fun x h => ?_
        rw [Finset.sum_const,nsmul_eq_mul]
        refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (bd x h)) (sq_nonneg (w x))).trans ?_
        split_ifs <;> push_cast <;> nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) D) (sq_nonneg (w x))]
      _ ≤ _ := by
        rw [mul_assoc,add_mul,mul_assoc,mul_assoc (K:ℝ)]
        exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left allS (by norm_num)) (mul_le_mul_of_nonneg_left allU (Nat.cast_nonneg K))) (Nat.cast_nonneg D)
  have z : 2 * (∑ x ∈ S, ∑ y ∈ T x, w x * w y) ≤
      (∑ x ∈ S, ∑ _y ∈ T x, w x^2) + ∑ x ∈ S, ∑ y ∈ T x, w y^2 := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun y _ => by nlinarith [sq_nonneg (w x - w y)]
  rw [flip] at z
  exact (show _ ≤ _ from le_of_mul_le_mul_left (z.trans (by rw [two_mul]; exact add_le_add A A)) (by norm_num : (0:ℝ)<2))
