import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.LowLabel

noncomputable section
namespace L4Edge.Low
open Finset
open scoped Classical
variable {L M n p q r a b c : ℕ} {m : ℝ} {x : Point}

theorem separated (ha : a ∈ upper L m) (hb : b ∈ lower L m) : ¬ a ∣ b := by
  intro h
  obtain rfl := (Nat.prime_dvd_prime_iff_eq (upper_spec ha).1 (lower_spec hb).1).mp h
  exact (lower_spec hb).2.2.2.not_ge (upper_spec ha).2.2

theorem separates_three (ha : a ∈ upper L m)
    (hp : p ∈ lower L m) (hq : q ∈ lower L m) (hr : r ∈ lower L m) :
    ¬ a ∣ p*q*r := by
  have h := (upper_spec ha).1
  rw [h.dvd_mul,h.dvd_mul]
  exact fun hv => hv.elim (fun v => v.elim (separated ha hp) (separated ha hq))
    (separated ha hr)

theorem right_orbit (hp : p = 1 ∨ p ∈ lower L m) (hr : r ∈ upper L m) :
    terms L m (p*r) = {(1,p,r)} := by
  ext ⟨a,b,c⟩
  rw [terms,mem_filter,board_iff,mem_singleton]
  simp only [prod]
  constructor
  · rintro ⟨h,he⟩
    have hd : r ∣ a*b*c := he.symm ▸ dvd_mul_left _ _
    have hj : a=1 ∧ c=r := by
      rcases h with ⟨ha,hb,hc⟩|⟨ha,hb,hc⟩|⟨ha,hb,hc⟩
      · rw [ha,hb,one_mul,one_mul] at hd
        exact ⟨ha,((Nat.prime_dvd_prime_iff_eq (upper_spec hr).1 (upper_spec hc).1).mp hd).symm⟩
      · rw [ha,one_mul,(upper_spec hr).1.dvd_mul] at hd
        exact ⟨ha,((Nat.prime_dvd_prime_iff_eq (upper_spec hr).1 (upper_spec hc).1).mp
          (hd.resolve_left (separated hr hb))).symm⟩
      exact (separates_three hr ha hb hc hd).elim
    obtain ⟨rfl,rfl⟩ := hj
    rw [one_mul] at he
    obtain rfl := Nat.eq_of_mul_eq_mul_right (upper_spec hr).1.pos he
    rfl
  rintro h
  obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj
  refine ⟨?_,by rw [one_mul]⟩
  rcases hp with h|h
  · exact Or.inl ⟨rfl,h,hr⟩
  exact Or.inr (Or.inl ⟨rfl,h,hr⟩)

def orbit (p q r : ℕ) : Finset Point :=
  {(p,q,r),(p,r,q),(q,p,r),(q,r,p),(r,p,q),(r,q,p)}

theorem pair_left (ha : a.Prime) (_hb : b.Prime) (hp : p.Prime)
    (hq : q.Prime) (he : a*b = p*q) :
    a=p ∧ b=q ∨ a=q ∧ b=p := by
  have hd : a ∣ p*q := he ▸ dvd_mul_right _ _
  rcases ha.dvd_mul.mp hd with h|h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq ha hp).mp h
    exact Or.inl ⟨rfl,Nat.eq_of_mul_eq_mul_left ha.pos he⟩
  obtain rfl := (Nat.prime_dvd_prime_iff_eq ha hq).mp h
  rw [mul_comm p] at he
  exact Or.inr ⟨rfl,Nat.eq_of_mul_eq_mul_left ha.pos he⟩

theorem three_orbit (hp : p ∈ lower L m) (hq : q ∈ lower L m)
    (hr : r ∈ lower L m) : terms L m (p*q*r) = orbit p q r := by
  have hp' := (lower_spec hp).1
  have hq' := (lower_spec hq).1
  have hr' := (lower_spec hr).1
  ext ⟨a,b,c⟩
  rw [terms,mem_filter,board_iff]
  simp only [prod,orbit,mem_insert,mem_singleton,Prod.mk.injEq]
  constructor
  · rintro ⟨h,he⟩
    have hu : c ∉ upper L m := fun hc =>
      separates_three hc hp hq hr (he ▸ dvd_mul_left _ _)
    obtain ⟨ha,hb,hc⟩ := h.resolve_left (fun ht => hu ht.2.2) |>.resolve_left
      (fun ht => hu ht.2.2)
    have ha' := (lower_spec ha).1
    have hb' := (lower_spec hb).1
    have hc' := (lower_spec hc).1
    rw [mul_assoc a] at he
    have hd : a ∣ p*q*r := he ▸ dvd_mul_right _ _
    rw [ha'.dvd_mul,ha'.dvd_mul] at hd
    rcases hd with (hd|hd)|hd
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq ha' hp').mp hd
      rw [mul_assoc a] at he
      rcases pair_left hb' hc' hq' hr' (Nat.eq_of_mul_eq_mul_left ha'.pos he) with h|h
      · exact Or.inl ⟨rfl,h⟩
      exact Or.inr (Or.inl ⟨rfl,h⟩)
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq ha' hq').mp hd
      rw [mul_comm p a,mul_assoc a] at he
      rcases pair_left hb' hc' hp' hr' (Nat.eq_of_mul_eq_mul_left ha'.pos he) with h|h
      · exact Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,h⟩)))
    obtain rfl := (Nat.prime_dvd_prime_iff_eq ha' hr').mp hd
    rw [mul_comm (p*q) a] at he
    rcases pair_left hb' hc' hp' hq' (Nat.eq_of_mul_eq_mul_left ha'.pos he) with h|h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))))
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,h⟩))))
  intro he
  rcases he with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    exact ⟨Or.inr (Or.inr ⟨by assumption,by assumption,by assumption⟩),by ac_rfl⟩

theorem three_model (hp : p ∈ lower L m) (hq : q ∈ lower L m)
    (hr : r ∈ lower L m) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hv : expo L (p*q*r)*M + 3 ≤ M) :
    model L m M (p*q*r) =
      cut m M (idx L M p) + cut m M (idx L M q) + cut m M (idx L M r) - 2 := by
  let t := cut m M (idx L M p) + cut m M (idx L M q) + cut m M (idx L M r) - 2
  have hc : (orbit p q r).card = 6 := by
    simp [orbit,hpq,hpr,hqr,hpq.symm,hpr.symm,hqr.symm]
  have h₁ := (lower_spec hp).1
  have h₂ := (lower_spec hq).1
  have h₃ := (lower_spec hr).1
  have he (x : Point) (hx : x ∈ orbit p q r) : fee L m M x = t/6 := by
    have hv' := tag_live h₁.pos h₂.pos h₃.pos hv
    simp only [fee,value,kind]
    have hc' : total (tag L M x) = total (tag L M (p,q,r)) := by
      simp only [orbit,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [total,tag] <;> omega
    rw [hc',ite_eq_left hv']
    simp only [orbit,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [tag,h₁.ne_one,h₂.ne_one,h₃.ne_one,t] <;> ring
  rw [model,three_orbit hp hq hr,sum_congr rfl he,sum_const,hc,nsmul_eq_mul]
  dsimp [t]
  ring

end L4Edge.Low
end
