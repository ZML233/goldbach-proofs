import Conjectures.ArxivProblems.KendallPerfect.Core
open Equiv Function Finset
namespace Kendall.Growing
noncomputable section
variable {n : ℕ}
def high (p : ℕ) (σ : G n) (x : Fin (n+1)) : Prop := p-1 ≤ (σ x).val
instance (p : ℕ) (σ : G n) (x : Fin (n+1)) : Decidable (high p σ x) := by
  unfold high
  infer_instance

def dn (p : ℕ) (σ : G n) :=
  univ.filter fun i : Fin n => high p σ i.castSucc ∧ ¬ high p σ i.succ

def up (p : ℕ) (σ : G n) :=
  univ.filter fun i : Fin n => ¬ high p σ i.castSucc ∧ high p σ i.succ

def spill (p : ℕ) (σ : G n) :=
  univ.filter fun i : Fin n => tag p (σ i.castSucc) = 2 ∨ tag p (σ i.succ) = 2

def IV (p : ℕ) (σ : G n) (z : Fin (n+1) × Fin (n+1)) : Prop :=
  high p σ z.1 ∧ ¬ high p σ z.2 ∧ z.1 < z.2

instance (p : ℕ) (σ : G n) (z) : Decidable (IV p σ z) := by
  unfold IV
  infer_instance

def rank (p : ℕ) (σ : G n) := (univ.filter (IV p σ)).card

lemma rank_one (p : ℕ) : rank p (1 : G n) = 0 := by
  simp only [rank,card_eq_zero,eq_empty_iff_forall_notMem,mem_filter,mem_univ,true_and,
    IV,high,Perm.one_apply]
  intro z
  omega

lemma up_le (p : ℕ) (σ : G n) : (up p σ).card ≤ (dn p σ).card + 1 := by
  let b (x : Fin (n+1)) : ℕ := if high p σ x then 1 else 0
  have eq (i : Fin n) :
      (if ¬ high p σ i.castSucc ∧ high p σ i.succ then 1 else 0 : ℕ) + b i.castSucc =
      (if high p σ i.castSucc ∧ ¬ high p σ i.succ then 1 else 0 : ℕ) + b i.succ := by
    by_cases a : high p σ i.castSucc <;> by_cases c : high p σ i.succ <;> simp [a,c,b]
  have h := sum_congr (s₁:=univ) rfl (fun i _ => eq i)
  simp only [sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,mul_one] at h
  have e := (Fin.sum_univ_castSucc b).symm.trans (Fin.sum_univ_succ b)
  have he : b (Fin.last n) ≤ 1 := by unfold b; split <;> simp
  unfold up dn
  omega

lemma spill_le {p : ℕ} (σ : G n) (hn : n+1=2*p) (hp : 3 ≤ p) :
    (spill p σ).card ≤ 4 := by
  let A := {x : Fin (n+1) // tag p x = 2}
  let L := univ.filter fun i : Fin n => tag p (σ i.castSucc) = 2
  let R := univ.filter fun i : Fin n => tag p (σ i.succ) = 2
  have hl : L.card ≤ Fintype.card A := by
    rw [← Fintype.card_coe L]
    refine Fintype.card_le_of_injective
      (fun i : L => (⟨σ i.val.castSucc,(mem_filter.mp i.property).2⟩ : A)) ?_
    exact fun _ _ e => Subtype.ext (Fin.ext (congrArg (@Fin.val (n+1))
      (σ.injective (congrArg Subtype.val e))))
  have hr : R.card ≤ Fintype.card A := by
    rw [← Fintype.card_coe R]
    refine Fintype.card_le_of_injective
      (fun i : R => (⟨σ i.val.succ,(mem_filter.mp i.property).2⟩ : A)) ?_
    exact fun _ _ e => Subtype.ext (Fin.succ_injective _ (σ.injective (congrArg Subtype.val e)))
  have h : Fintype.card A ≤ 2 := tag_bound hn hp 2
  have ee : spill p σ = L ∪ R := by ext; simp [spill,L,R]
  rw [ee]
  exact (card_union_le _ _).trans (by omega)

lemma rank_ge (p : ℕ) (σ : G n) :
    (dn p σ).card * ((dn p σ).card + 1) ≤ 2 * rank p σ := by
  let D := dn p σ
  let U := (D ×ˢ D).filter (fun z => z.1 ≤ z.2)
  let V := (D ×ˢ D).filter (fun z => z.2 ≤ z.1)
  have hm (z : Fin n × Fin n) (hz : z ∈ U) :
      (z.1.castSucc,z.2.succ) ∈ univ.filter (IV p σ) := by
    obtain ⟨h,h'⟩ := mem_filter.mp hz
    obtain ⟨h₁,h₂⟩ := mem_product.mp h
    refine mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h₁).2.1,(mem_filter.mp h₂).2.2,?_⟩
    exact Nat.lt_succ_of_le h'
  have hu : U.card ≤ rank p σ :=
    card_le_card_of_injOn (fun z => (z.1.castSucc,z.2.succ)) (fun z hz => hm z hz)
      fun _ _ _ _ e => Prod.ext (Fin.ext (congrArg (@Fin.val (n+1)) (congrArg Prod.fst e)))
        (Fin.succ_injective _ (congrArg Prod.snd e))
  have hv : V.card ≤ U.card := by
    apply card_le_card_of_injOn Prod.swap
    · intro z hz
      simpa [U,V,and_comm] using hz
    · exact Prod.swap_injective.injOn
  have he : U ∪ V = D ×ˢ D := by
    ext z
    simp only [U,V,mem_union,mem_filter]
    exact ⟨fun h => h.elim And.left And.left,fun h =>
      (le_total z.1 z.2).imp (And.intro h) (And.intro h)⟩
  have hl : D.card ≤ (U ∩ V).card := by
    apply card_le_card_of_injOn fun a => (a,a)
    · intro a ha
      simp [U,V,show a ∈ D from ha]
    · exact fun _ _ _ _ e => congrArg Prod.fst e
  have e := card_union_add_card_inter U V
  rw [he,card_product] at e
  change D.card * (D.card+1) ≤ _
  nlinarith

lemma moved_lt (i : Fin n) (a b : Fin (n+1))
    (h : (a,b) ≠ (i.castSucc,i.succ)) (h' : (a,b) ≠ (i.succ,i.castSucc)) :
    (s i a < s i b) ↔ a < b := by
  by_cases eq : a=b
  · simp [eq]
  have e : i.succ.val = i.castSucc.val+1 := rfl
  simp only [s,swap_apply_def]
  simp only [ne_eq,Prod.mk.injEq] at h h'
  split_ifs <;> omega

lemma rank_step (p : ℕ) (σ : G n) (i : Fin n) :
    rank p (σ * s i) + (if i ∈ dn p σ then 1 else 0) =
    rank p σ + (if i ∈ up p σ then 1 else 0) := by
  let u := (s i).prodCongr (s i)
  let z := (i.castSucc,i.succ)
  let w := (i.succ,i.castSucc)
  have pt (x : Fin (n+1) × Fin (n+1)) :
      (if IV p (σ*s i) x then 1 else 0 : ℕ) +
      (if x=w then (if i ∈ dn p σ then 1 else 0) else 0) =
      (if IV p σ (u x) then 1 else 0) +
      (if x=z then (if i ∈ up p σ then 1 else 0) else 0) := by
    have el : i.castSucc < i.succ := Nat.lt_succ_self _
    have eg : ¬ i.succ < i.castSucc := not_lt_of_ge el.le
    by_cases a : x=z
    · rw [a]
      simp [z,w,u,s,IV,el,eg,el.ne,up,high,and_comm]
    by_cases b : x=w
    · rw [b]
      simp [z,w,u,s,IV,el,eg,el.ne,dn,high,and_comm]
    simp only [IV,high,u,Perm.mul_apply,prodCongr_apply,Prod.map_fst,Prod.map_snd,moved_lt i x.1 x.2 a b,
      ite_eq_right a,ite_eq_right b]
    congr 2
  have ht := sum_congr (s₁:=univ) rfl fun x _ => pt x
  rw [sum_add_distrib,sum_add_distrib,
    Equiv.sum_comp u (fun y => if IV p σ y then 1 else (0:ℕ))] at ht
  simpa only [sum_boole,Nat.cast_id,sum_ite_eq',mem_univ,ite_true,rank] using ht

def Δ (C : Finset (G n)) (p : ℕ) (σ : G n) : ℕ := (err C (tag p) σ).natAbs

lemma laplace {C : Finset (G n)} (hc : Cover C) (p : ℕ) (σ : G n) :
    (n+1) * Δ C p σ ≤ ∑ i : Fin n, (err C (tag p) σ - err C (tag p) (σ*s i)).natAbs := by
  have h := balance hc (tag p) σ
  have e : ∑ i : Fin n, (err C (tag p) σ - err C (tag p) (σ*s i)) =
      ((n:ℤ)+1) * err C (tag p) σ := by
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith
  have H := Finset.abs_sum_le_sum_abs (fun i : Fin n =>
    err C (tag p) σ - err C (tag p) (σ*s i)) univ
  rw [e,abs_mul,abs_of_nonneg (by omega : (0:ℤ) ≤ n+1)] at H
  unfold Δ
  apply Int.ofNat_le.mp
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sum,Int.natCast_natAbs] using H

lemma level_same (p : ℕ) (σ : G n) (i : Fin n)
    (h : i ∉ dn p σ) (g : i ∉ up p σ) (w : i ∉ spill p σ) :
    tag p (σ i.castSucc) = tag p (σ i.succ) := by
  have hh : ¬(high p σ i.castSucc ∧ ¬high p σ i.succ) :=
    fun e => h (mem_filter.mpr ⟨mem_univ _,e⟩)
  have hg : ¬(¬high p σ i.castSucc ∧ high p σ i.succ) :=
    fun e => g (mem_filter.mpr ⟨mem_univ _,e⟩)
  have hw : ¬(tag p (σ i.castSucc) = 2 ∨ tag p (σ i.succ) = 2) :=
    fun e => w (mem_filter.mpr ⟨mem_univ _,e⟩)
  clear h g w
  unfold high at hh hg
  unfold tag at *
  split_ifs at * <;> first | rfl | omega

def peak (C : Finset (G n)) (p k : ℕ) : ℕ :=
  (univ.filter (fun σ : G n => rank p σ ≤ k)).sup (Δ C p)

lemma attain (C : Finset (G n)) (p k : ℕ) :
    ∃ σ, rank p σ ≤ k ∧ peak C p k = Δ C p σ := by
  have h : (univ.filter (fun σ : G n => rank p σ ≤ k)).Nonempty :=
    ⟨1,by simp [rank_one]⟩
  obtain ⟨σ,hσ,he⟩ := exists_mem_eq_sup _ h (Δ C p)
  exact ⟨σ,(mem_filter.mp hσ).2,he⟩

lemma le_peak (C : Finset (G n)) (p : ℕ) (σ : G n) {k : ℕ} (h : rank p σ ≤ k) :
    Δ C p σ ≤ peak C p k :=
  le_sup (f:=Δ C p) (mem_filter.mpr ⟨mem_univ _,h⟩)

lemma price (C : Finset (G n)) (p : ℕ) (σ : G n) (k : ℕ) (h : rank p σ ≤ k)
    (i : Fin n) :
    (err C (tag p) σ - err C (tag p) (σ*s i)).natAbs ≤
      (if i ∈ dn p σ then Δ C p σ + peak C p (k-1) else 0) +
      (if i ∈ up p σ then Δ C p σ + peak C p (k+1) else 0) +
      (if i ∈ spill p σ then Δ C p σ + peak C p k else 0) := by
  have tri : (err C (tag p) σ - err C (tag p) (σ*s i)).natAbs ≤
      Δ C p σ + Δ C p (σ*s i) := Int.natAbs_sub_le _ _
  have r := rank_step p σ i
  by_cases a : i ∈ dn p σ
  · have b : i ∉ up p σ := by
      intro q
      exact (mem_filter.mp q).2.1 (mem_filter.mp a).2.1
    rw [ite_eq_left a,ite_eq_right b] at r ⊢
    have H := le_peak C p (σ*s i) (k:=k-1) (by omega)
    omega
  by_cases b : i ∈ up p σ
  · rw [ite_eq_right a,ite_eq_left b] at r ⊢
    have H := le_peak C p (σ*s i) (k:=k+1) (by omega)
    omega
  rw [ite_eq_right a,ite_eq_right b] at r ⊢
  by_cases c : i ∈ spill p σ
  · rw [ite_eq_left c]
    have H := le_peak C p (σ*s i) (k:=k) (by omega)
    omega
  rw [invariant C _ _ _ (level_same p σ i a b c),sub_self]
  simp

lemma shell {C : Finset (G n)} (hc : Cover C) {p : ℕ} (hn : n+1 = 2*p)
    (hp : 3 ≤ p) (k d : ℕ) (hd : 2*k < (d+1)*(d+2)) :
    (2*p)*peak C p k ≤ d*(peak C p k + peak C p (k-1)) +
      (d+1)*(peak C p k + peak C p (k+1)) + 8*peak C p k := by
  obtain ⟨σ,hσ,he⟩ := attain C p k
  have e := (laplace hc p σ).trans (sum_le_sum fun i _ => price C p σ k hσ i)
  simp only [sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,
    filter_mem_eq_inter,univ_inter,←he,hn] at e
  have hm : (dn p σ).card ≤ d := by
    by_contra! q
    have l := (Nat.mul_le_mul q (Nat.add_le_add_right q 1)).trans (rank_ge p σ)
    exact (Nat.not_le.mpr hd) (l.trans (Nat.mul_le_mul_left _ hσ))
  have hu := (up_le p σ).trans (Nat.add_le_add_right hm 1)
  simp only [←Nat.mul_add] at e
  apply e.trans
  apply Nat.add_le_add
  · exact Nat.add_le_add (Nat.mul_le_mul_right _ hm) (Nat.mul_le_mul_right _ hu)
  · exact (Nat.mul_le_mul_right (peak C p k + peak C p k) (spill_le σ hn hp)).trans (by omega)

def safe (p d a b : ℕ) : Prop :=
  d*(a*b+b*b)+(d+1)*(a*b+a*a)+8*(a*b) ≤ (2*p)*(a*b)

lemma push {p d a b x y z : ℕ} (h : safe p d a b) (ha : 0 < a) (_hb : 0 < b)
    (h₀ : (2*p)*y ≤ d*(y+x)+(d+1)*(y+z)+8*y)
    (h₁ : d = 0 ∨ a*x ≤ b*y) :
    a*y ≤ b*z := by
  unfold safe at h
  have h₂ : d*b*(a*x) ≤ d*b*(b*y) := by
    rcases h₁ with rfl|h'
    · simp
    exact Nat.mul_le_mul_left _ h'
  by_contra! h'
  have t := Nat.mul_lt_mul_of_pos_left h' (show 0 < (d+1)*a from Nat.mul_pos (Nat.succ_pos _) ha)
  have ha' := Nat.mul_le_mul_right y h
  have hb' := Nat.mul_le_mul_right (a*b) h₀
  nlinarith only [ha',hb',h₂,t]

def Top (f : ℕ → ℕ) (k a b : ℕ) := k=0 ∨ a * f (k-1) ≤ b * f k

def FilterBound (p : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ k d, 2*k < (d+1)*(d+2) →
    (2*p)*f k ≤ d*(f k+f (k-1))+(d+1)*(f k+f (k+1))+8*f k

lemma step_up {f : ℕ → ℕ} {k p d a b : ℕ} (H : FilterBound p f)
    (hk : Top f k a b) (hd : 2*k < (d+1)*(d+2)) (ha : 0 < a) (hb : 0 < b)
    (hs : safe p d a b) : a * f k ≤ b * f (k+1) := by
  rcases hk with rfl|hk
  · apply push (d:=0) (p:=p) _ ha hb (H 0 0 (by decide)) (Or.inl rfl)
    unfold safe at *
    have le : (a*b + a*a) ≤ (d+1)*(a*b + a*a) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    simp
    omega
  exact push hs ha hb (H _ _ hd) (Or.inr hk)

lemma ladder {f : ℕ → ℕ} {p d a b k l : ℕ} (H : FilterBound p f)
    (hk : Top f k a b) (hd : 2*(k+l) ≤ (d+1)*(d+2)) (ha : 0 < a) (hb : 0 < b)
    (hs : safe p d a b) :
    Top f (k+l) a b ∧ a^l * f k ≤ b^l * f (k+l) := by
  induction l with
  | zero => simpa using hk
  | succ l ih =>
    obtain ⟨ht,hv⟩ := ih (by omega)
    have hm := step_up H ht (d:=d) (by omega) ha hb hs
    constructor
    · exact Or.inr hm
    · rw [pow_succ',pow_succ, mul_assoc,mul_assoc]
      exact (Nat.mul_le_mul_left a hv).trans
        (by rw [mul_left_comm];exact Nat.mul_le_mul_left _ hm)

def cap (p : ℕ) := 2*p*((p-1).factorial^2*2)

lemma limits {C : Finset (G n)} {p : ℕ} (hn : n+1=2*p)
    (hp : 3 ≤ p) (hpr : p.Prime) :
    1 ≤ peak C p 0 ∧ ∀ j, peak C p j ≤ cap p := by
  obtain ⟨hd,hh⟩ := tag_vol hn hp hpr
  constructor
  · apply le_trans _ (le_peak C p 1 (rank_one p).le)
    unfold Δ
    have := nonzero hn C hd 1
    omega
  intro j
  obtain ⟨σ,-,h⟩ := attain C p j
  rw [h]
  unfold cap
  apply le_trans _ (Nat.mul_le_mul_left (2*p) hh)
  rw [←hn]
  apply Int.ofNat_le.mp
  simpa only [Δ,Int.natCast_natAbs,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    using maxerr C (tag p) σ

lemma cap_power {p : ℕ} (hp : 4 ≤ p) : cap p ≤ p^(2*p) := by
  have e : (p-1).factorial ≤ p^(p-1) :=
    (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)
  calc
    cap p = (4*p)*((p-1).factorial)^2 := by unfold cap;ring
    _ ≤ p^2*(p^(p-1))^2 := Nat.mul_le_mul (by rw [sq];exact Nat.mul_le_mul_right _ hp)
      (Nat.pow_le_pow_left e _)
    _ = _ := by rw [←pow_mul,←pow_add];congr 1;omega

lemma three_big (m : ℕ) (h : 5 ≤ m) : 36*(m+1) ≤ 3^m := by
  induction m, h using Nat.le_induction with
  | base => decide
  | succ m hm ih => rw [pow_succ];omega

lemma no_large {p : ℕ} (hp : 180 ≤ p) {f : ℕ → ℕ} (h : FilterBound p f)
    (hl : 1 ≤ f 0) (hc : ∀ j, f j ≤ cap p) : False := by
  let d := p/3
  let m := p/36
  let l := m * (2*p)
  have h3 : p < 3^m := lt_of_lt_of_le (by dsimp [m];omega) (three_big m (by dsimp [m];omega))
  have hk : 2*(0+l) ≤ (d+1)*(d+2) := by
    have a : 36*m ≤ p := by dsimp [m];omega
    have b : p ≤ 3*(d+1) := by dsimp [d];omega
    have c : p ≤ 3*(d+2) := by dsimp [d];omega
    unfold l
    nlinarith only [Nat.mul_le_mul_right p a,Nat.mul_le_mul b c]
  have hs : safe p d 3 1 := by unfold safe d; omega
  have e := (ladder h (k:=0) (Or.inl rfl) hk (by decide) (by decide) hs).2
  rw [one_pow,one_mul,zero_add] at e
  have eq : 3^l ≤ cap p := (Nat.le_mul_of_pos_right _ hl).trans (e.trans (hc _))
  have key := Nat.pow_lt_pow_left h3 (show 2*p ≠ 0 by omega)
  rw [←pow_mul] at key
  exact (key.not_ge (eq.trans (cap_power (by omega))))

theorem no_code_large {p : ℕ} (hp : 180 ≤ p) (hpr : p.Prime)
    {C : Finset (G n)} (hn : n+1 = 2*p) (hc : Cover C) : False := by
  obtain ⟨hl,hm⟩ := limits (C:=C) hn (by omega) hpr
  exact no_large hp (shell hc hn (by omega)) hl hm

abbrev Ticket := List (ℕ × ℕ × ℕ)
instance (p d a b : ℕ) : Decidable (safe p d a b) := by unfold safe; infer_instance

def test (p q k m g : ℕ) : Ticket → Bool
  | [] => decide (10^k * cap q < g)
  | (d,a,l) :: t =>
    decide (0 < a ∧ a ≤ m ∧ 2*(k+l) ≤ (d+1)*(d+2) ∧ safe p d a 10) &&
      test p q (k+l) a (g*a^l) t

lemma unpack {f : ℕ → ℕ} {p q : ℕ} (H : FilterBound p f)
    (M : ∀ j, f j ≤ cap q) {k m g : ℕ} (h : Top f k m 10)
    (u : g ≤ 10^k * f k) {t : Ticket} (r : test p q k m g t = true) : False := by
  induction t generalizing k m g with
  | nil =>
    simp only [test,decide_eq_true_eq] at r
    exact r.not_ge (u.trans (Nat.mul_le_mul_left _ (M k)))
  | cons x t ih =>
    obtain ⟨d,a,l⟩ := x
    simp only [test,Bool.and_eq_true,decide_eq_true_eq] at r
    obtain ⟨⟨ha,hm,hk,hs⟩,ht⟩ := r
    have h' : Top f k a 10 :=
      h.imp_right (fun hv => (Nat.mul_le_mul_right _ hm).trans hv)
    obtain ⟨hs',hg⟩ := ladder H h' hk ha (by decide) hs
    apply ih hs' _ ht
    calc
      g*a^l ≤ 10^k*f k*a^l := Nat.mul_le_mul_right _ u
      _ = 10^k*(a^l*f k) := by ring
      _ ≤ 10^k*(10^l*f (k+l)) := Nat.mul_le_mul_left _ hg
      _ = _ := by rw [pow_add,mul_assoc]

lemma exclude {f : ℕ → ℕ} {p : ℕ} (H : FilterBound p f)
    (U : 1 ≤ f 0) (M : ∀ j, f j ≤ cap p) (r q : ℕ) (hr : r ≤ p)
    (hq : p ≤ q) (t : Ticket) (e : test r q 0 9999 1 t = true) : False := by
  have H' : FilterBound r f := fun k d hk =>
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hr)).trans (H k d hk)
  have hq' : cap p ≤ cap q := Nat.mul_le_mul (Nat.mul_le_mul_left _ hq)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
      (Nat.factorial_le (Nat.sub_le_sub_right hq 1)) _))
  exact unpack H' (fun j => (M j).trans hq') (Or.inl rfl) (by simpa using U) e

lemma ticket_41 : test 41 41 0 9999 1
    [(0,730,1),(1,354,2),(2,229,3),(3,167,4),(4,129,5),(5,104,6),(6,86,7),(7,72,8),(8,61,9),(9,53,10),(10,46,11),(11,40,12),(12,35,13),(13,30,14),(14,26,15),(15,22,16),(16,19,17),(17,15,18) ] = true := by decide +kernel

lemma ticket_42 : test 42 43 0 9999 1
    [(0,750,1),(1,364,2),(2,236,3),(3,172,4),(4,133,5),(5,107,6),(6,89,7),(7,75,8),(8,64,9),(9,55,10),(10,48,11),(11,41,12),(12,36,13),(13,32,14),(14,28,15),(15,24,16),(16,20,17),(17,17,18),(18,13,19) ] = true := by decide +kernel

lemma ticket_44 : test 44 47 0 9999 1
    [(0,790,1),(1,384,2),(2,249,3),(3,182,4),(4,141,5),(5,114,6),(6,94,7),(7,80,8),(8,68,9),(9,59,10),(10,51,11),(11,45,12),(12,40,13),(13,35,14),(14,30,15),(15,27,16),(16,23,17),(17,20,18),(18,17,19),(19,13,20) ] = true := by decide +kernel

lemma ticket_48 : test 48 51 0 9999 1
    [(1,424,3),(3,202,7),(5,127,11),(7,90,15),(9,67,19),(11,52,23),(13,41,27),(15,32,31),(17,25,35),(19,19,39),(21,13,43) ] = true := by decide +kernel

lemma ticket_52 : test 52 59 0 9999 1
    [(1,464,3),(3,222,7),(5,141,11),(7,100,15),(9,75,19),(11,59,23),(13,47,27),(15,38,31),(17,30,35),(19,24,39),(21,19,43),(23,13,47) ] = true := by decide +kernel

lemma ticket_60 : test 60 68 0 9999 1
    [(4,205,15),(9,92,40),(14,53,65),(19,33,90),(24,20,115),(27,12,81) ] = true := by decide +kernel

lemma ticket_69 : test 69 88 0 9999 1
    [(4,241,15),(9,110,40),(14,65,65),(19,43,90),(24,29,115),(29,18,140),(31,14,63) ] = true := by decide +kernel

lemma ticket_89 : test 89 137 0 9999 1
    [(4,321,15),(9,150,40),(14,92,65),(19,64,90),(24,46,115),(29,34,140),(34,24,165),(39,17,190),(41,13,83) ] = true := by decide +kernel

lemma ticket_138 : test 138 180 0 9999 1
    [(4,517,15),(9,248,40),(14,158,65),(19,113,90),(24,86,115),(29,68,140),(34,55,165),(39,45,190),(44,37,215),(49,30,240),(54,24,265),(59,19,290),(64,14,315),(66,11,133) ] = true := by decide +kernel

theorem no_above40 {p : ℕ} (hp : 41 ≤ p) (hpr : p.Prime)
    {C : Finset (G n)} (hn : n+1 = 2*p) (hc : Cover C) : False := by
  obtain ⟨hl,hm⟩ := limits (C:=C) hn (by omega) hpr
  have H := shell hc hn (by omega)
  by_cases h41 : p ≤ 41
  · exact exclude H hl hm 41 41 (by omega) h41 _ ticket_41
  by_cases h42 : p ≤ 43
  · exact exclude H hl hm 42 43 (by omega) h42 _ ticket_42
  by_cases h44 : p ≤ 47
  · exact exclude H hl hm 44 47 (by omega) h44 _ ticket_44
  by_cases h48 : p ≤ 51
  · exact exclude H hl hm 48 51 (by omega) h48 _ ticket_48
  by_cases h52 : p ≤ 59
  · exact exclude H hl hm 52 59 (by omega) h52 _ ticket_52
  by_cases h60 : p ≤ 68
  · exact exclude H hl hm 60 68 (by omega) h60 _ ticket_60
  by_cases h69 : p ≤ 88
  · exact exclude H hl hm 69 88 (by omega) h69 _ ticket_69
  by_cases h89 : p ≤ 137
  · exact exclude H hl hm 89 137 (by omega) h89 _ ticket_89
  by_cases h138 : p ≤ 180
  · exact exclude H hl hm 138 180 (by omega) h138 _ ticket_138
  exact no_large (by omega) H hl hm


def raise (p : ℕ) (f : G n → ℕ) (σ : G n) := ∑ i ∈ up p σ, f (σ*s i)
def lower (p : ℕ) (f : G n → ℕ) (σ : G n) := ∑ i ∈ dn p σ, f (σ*s i)

lemma cross {p : ℕ} {σ : G n} {i j : Fin n} (h : i ∈ up p σ)
    (g : j ∈ dn p (σ*s i)) (ne : i ≠ j) :
    j ∈ dn p σ ∧ i ∈ up p (σ*s j) ∧ σ*s i*s j = σ*s j*s i := by
  obtain ⟨ha,hb⟩ := (mem_filter.mp h).2
  obtain ⟨hc,hd⟩ := (mem_filter.mp g).2
  unfold high at ha hb hc hd
  simp only [Perm.mul_apply,s] at hc hd
  have x : i.castSucc ≠ j.castSucc := by simpa using ne
  have y : i.succ ≠ j.succ := by simpa using ne
  have u : i.castSucc ≠ j.succ := by
    intro e
    rw [←e,swap_apply_left] at hd
    exact hd hb
  have v : i.succ ≠ j.castSucc := by
    intro e
    rw [←e,swap_apply_right] at hc
    exact ha hc
  rw [swap_apply_of_ne_of_ne x.symm v.symm] at hc
  rw [swap_apply_of_ne_of_ne u.symm y.symm] at hd
  refine ⟨mem_filter.mpr ⟨mem_univ _,hc,hd⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · simp only [high,Perm.mul_apply,s,swap_apply_of_ne_of_ne x u,swap_apply_of_ne_of_ne v y]
    exact ⟨ha,hb⟩
  rw [mul_assoc,mul_assoc]
  congr 1
  ext a
  simp only [Perm.mul_apply,s]
  by_cases e : a = i.castSucc
  · simp [e,swap_apply_of_ne_of_ne x u,swap_apply_of_ne_of_ne v y]
  by_cases e' : a = i.succ
  · simp [e',swap_apply_of_ne_of_ne x u,swap_apply_of_ne_of_ne v y]
  by_cases b : a = j.castSucc
  · simp [b,swap_apply_of_ne_of_ne x.symm v.symm,swap_apply_of_ne_of_ne u.symm y.symm]
  by_cases c : a = j.succ
  · simp [c,swap_apply_of_ne_of_ne x.symm v.symm,swap_apply_of_ne_of_ne u.symm y.symm]
  rw [swap_apply_of_ne_of_ne e e',swap_apply_of_ne_of_ne b c,swap_apply_of_ne_of_ne e e']

lemma inv_edge (p : ℕ) (σ : G n) (i : Fin n) :
    i ∈ up p (σ*s i) ↔ i ∈ dn p σ := by
  simp [up,dn,high,s,and_comm]

lemma inv_step (σ : G n) (i : Fin n) : σ*s i*s i = σ := by
  rw [mul_assoc,s,swap_mul_self,mul_one]

lemma swapUD (p : ℕ) (f : G n → ℕ) (σ : G n) :
    raise p (lower p f) σ ≤ lower p (raise p f) σ + f σ := by
  let A (i j : Fin n) := if i ∈ up p σ then
    if j ∈ dn p (σ*s i) then f (σ*s i*s j) else 0 else 0
  let B (i j : Fin n) := if j ∈ dn p σ then
    if i ∈ up p (σ*s j) then f (σ*s j*s i) else 0 else 0
  have E (i j : Fin n) :
      A i j + (if i = j then if j ∈ dn p σ then f σ else 0 else 0) ≤
      B i j + (if i = j then if i ∈ up p σ then f σ else 0 else 0) := by
    by_cases e : i=j
    · subst j
      simp only [A,B,inv_step,inv_edge,ite_true]
      split_ifs <;> omega
    simp only [ite_eq_right e,add_zero,A,B]
    by_cases x : i ∈ up p σ
    · by_cases y : j ∈ dn p (σ*s i)
      · obtain ⟨h₁,h₂,h₃⟩ := cross x y e
        rw [ite_eq_left x,ite_eq_left y,ite_eq_left h₁,ite_eq_left h₂,h₃]
      · simp [y]
    simp [x]
  have h := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) fun j _ => E i j)
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true] at h
  rw [sum_comm (f:=B)] at h
  have aa : ∑ i, ∑ j, A i j = raise p (lower p f) σ := by
    simp only [A,raise,lower,←ite_sum_zero,←sum_filter,filter_mem_eq_inter,univ_inter]
  have bb : ∑ j, ∑ i, B i j = lower p (raise p f) σ := by
    simp only [B,raise,lower,←ite_sum_zero,←sum_filter,filter_mem_eq_inter,univ_inter]
  rw [aa,bb] at h
  simp only [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul] at h
  have l := Nat.mul_le_mul_right (f σ) (up_le p σ)
  rw [Nat.add_mul,one_mul] at l
  omega

def V (C : Finset (G n)) (p : ℕ) (σ : G n) :=
  (univ.filter (fun τ : G n => ∀ i, high p τ i ↔ high p σ i)).sup (Δ C p)

lemma atV (C : Finset (G n)) (p : ℕ) (σ : G n) :
    ∃ τ, (∀ i, high p τ i ↔ high p σ i) ∧ V C p σ = Δ C p τ := by
  have h : (univ.filter (fun τ : G n => ∀ i, high p τ i ↔ high p σ i)).Nonempty :=
    ⟨σ,by simp⟩
  obtain ⟨τ,g,e⟩ := exists_mem_eq_sup _ h (Δ C p)
  exact ⟨τ,(mem_filter.mp g).2,e⟩

lemma toV (C : Finset (G n)) (p : ℕ) (σ τ : G n)
    (h : ∀ i, high p τ i ↔ high p σ i) : Δ C p τ ≤ V C p σ :=
  le_sup (f:=Δ C p) (mem_filter.mpr ⟨mem_univ _,h⟩)

lemma normal {p : ℕ} {C : Finset (G n)} {σ τ : G n}
    (h : ∀ i, high p τ i ↔ high p σ i) (i : Fin n) :
    Δ C p (τ*s i) ≤ V C p (σ*s i) := toV _ _ _ _ fun j => h (s i j)

lemma finitejump {p : ℕ} (σ : G n) (i : Fin n)
    (a : i ∉ dn p σ) (b : i ∉ up p σ) :
    ∀ j, high p (σ*s i) j ↔ high p σ j := by
  have e : high p σ i.castSucc ↔ high p σ i.succ := by
    constructor
    · exact fun h => Classical.byContradiction fun q => a (mem_filter.mpr ⟨mem_univ _,h,q⟩)
    exact fun h => Classical.byContradiction fun q => b (mem_filter.mpr ⟨mem_univ _,q,h⟩)
  intro j
  change high p σ (s i j) ↔ high p σ j
  unfold s
  by_cases u : j=i.castSucc
  · rw [u,swap_apply_left,e]
  by_cases v : j=i.succ
  · rw [v,swap_apply_right,e]
  rw [swap_apply_of_ne_of_ne u v]

lemma yShell {p : ℕ} {C : Finset (G n)} (hn : n+1=2*p) (hp : 3 ≤ p)
    (hc : Cover C) (d : ℕ) (σ : G n) (hd : 2 * rank p σ < (d+1)*(d+2)) :
    2*p * V C p σ ≤ (2*d+9)*V C p σ + raise p (V C p) σ + lower p (V C p) σ := by
  obtain ⟨τ,h,e⟩ := atV C p σ
  have dd : dn p τ = dn p σ := by ext; simp [dn,h]
  have uu : up p τ = up p σ := by ext; simp [up,h]
  have l (i : Fin n) :
      (err C (tag p) τ - err C (tag p) (τ*s i)).natAbs ≤
        (if i ∈ dn p σ then V C p σ + V C p (σ*s i) else 0) +
        (if i ∈ up p σ then V C p σ + V C p (σ*s i) else 0) +
        (if i ∈ spill p τ then 2 * V C p σ else 0) := by
    have tri : (err C (tag p) τ - err C (tag p) (τ*s i)).natAbs ≤
        Δ C p τ + Δ C p (τ*s i) := Int.natAbs_sub_le _ _
    have ll := normal (C:=C) h i
    by_cases a : i ∈ dn p σ
    · rw [ite_eq_left a]
      omega
    by_cases b : i ∈ up p σ
    · rw [ite_eq_left b]
      omega
    rw [←dd] at a
    rw [←uu] at b
    by_cases c : i ∈ spill p τ
    · have l' := toV C p σ (τ*s i) fun j => (finitejump τ i a b j).trans (h j)
      rw [ite_eq_left c]
      omega
    rw [invariant C _ _ _ (level_same p τ i a b c),sub_self]
    simp
  have hm : (dn p σ).card ≤ d := by
    by_contra! q
    have g := (Nat.mul_le_mul q (Nat.add_le_add_right q 1)).trans (rank_ge p σ)
    exact (Nat.not_le.mpr hd) g
  have b := (laplace hc p τ).trans (sum_le_sum fun i _ => l i)
  simp only [sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,
    filter_mem_eq_inter,univ_inter,←e,hn] at b
  have bd := Nat.mul_le_mul_right (V C p σ) hm
  have bu := Nat.mul_le_mul_right (V C p σ) ((up_le p σ).trans (Nat.add_le_add_right hm 1))
  have bs := Nat.mul_le_mul_right (2*V C p σ) (spill_le τ hn hp)
  unfold raise lower
  nlinarith only [b,bd,bu,bs]

def route (p : ℕ) (f : G n → ℕ) : ℕ → G n → ℕ
  | 0 => f
  | k+1 => raise p (route p f k)

lemma route_raise (p : ℕ) (f : G n → ℕ) (k : ℕ) :
    route p (raise p f) k = route p f (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [route,ih,←route]

lemma route_add (p : ℕ) (f g : G n → ℕ) (k : ℕ) :
    route p (fun σ => f σ + g σ) k = fun σ => route p f k σ + route p g k σ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext σ
    simp only [route,raise,ih,sum_add_distrib]

lemma route_mul (p : ℕ) (f : G n → ℕ) (a k : ℕ) :
    route p (fun σ => a * f σ) k = fun σ => a * route p f k σ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext σ
    simp only [route,raise,ih,mul_sum]

lemma rank_up {p : ℕ} {σ : G n} {i : Fin n} (h : i ∈ up p σ) :
    rank p (σ*s i) = rank p σ + 1 := by
  have q : i ∉ dn p σ := fun g => (mem_filter.mp h).2.1 (mem_filter.mp g).2.1
  simpa only [ite_eq_right q,ite_eq_left h,add_zero] using rank_step p σ i

lemma route_mono (p : ℕ) (f g : G n → ℕ) (k : ℕ) (σ : G n)
    (h : ∀ τ, rank p τ = rank p σ + k → f τ ≤ g τ) :
    route p f k σ ≤ route p g k σ := by
  induction k generalizing σ with
  | zero => exact h _ rfl
  | succ k ih =>
    rw [route,route,raise,raise]
    apply sum_le_sum
    intro i hi
    apply ih
    intro τ ht
    rw [rank_up hi] at ht
    exact h τ (by omega)

lemma route_lower (p : ℕ) (f : G n → ℕ) (k : ℕ) (σ : G n) :
    route p (lower p f) (k+1) σ ≤ lower p (route p f (k+1)) σ + (k+1)*route p f k σ := by
  induction k generalizing σ with
  | zero => simpa only [zero_add,one_mul,route] using swapUD p f σ
  | succ k ih =>
    calc
      _ ≤ raise p (fun τ => lower p (route p f (k+1)) τ + (k+1)*route p f k τ) σ :=
        sum_le_sum fun i _ => ih (σ*s i)
      _ = raise p (lower p (route p f (k+1))) σ + (k+1)*route p f (k+1) σ := by
        simp only [raise,sum_add_distrib,mul_sum,route]
      _ ≤ (lower p (route p f (k+2)) σ + route p f (k+1) σ) + (k+1)*route p f (k+1) σ :=
        Nat.add_le_add_right (swapUD p (route p f (k+1)) σ) _
      _ = _ := by ring

lemma from_zero (p : ℕ) (f : G n → ℕ) (k : ℕ) :
    route p (lower p f) k 1 ≤ k * route p f (k-1) 1 := by
  have emp : dn p (1 : G n) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have e := (mem_filter.mp hi).2
    simp only [high,Perm.one_apply,Fin.val_castSucc,Fin.val_succ] at e
    omega
  cases k with
  | zero => simp [route,lower,emp]
  | succ k => simpa [lower,emp] using route_lower p f k 1

lemma route_bound {p : ℕ} {C : Finset (G n)} (hn : n+1=2*p) (hp : 3 ≤ p)
    (hc : Cover C) (d k : ℕ) (hd : 2*k < (d+1)*(d+2)) :
    2*p * route p (V C p) k 1 ≤ (2*d+9)*route p (V C p) k 1 +
      route p (V C p) (k+1) 1 + k * route p (V C p) (k-1) 1 := by
  have l := route_mono p (fun σ => 2*p * V C p σ)
    (fun σ => (2*d+9)*V C p σ + raise p (V C p) σ + lower p (V C p) σ)
    k 1 (fun τ h => yShell hn hp hc d τ (by rw [h,rank_one,zero_add];exact hd))
  rw [route_mul,route_add,route_add,route_mul,route_raise] at l
  exact l.trans (Nat.add_le_add_left (from_zero p (V C p) k) _)

lemma involutions (p : ℕ) (k : ℕ) :
    route p (fun _ : G n => 1) (k+1) 1 ≤ route p (fun _ : G n => 1) k 1 +
      k*route p (fun _ : G n => 1) (k-1) 1 := by
  let O := fun _ : G n => 1
  have e (σ : G n) (_ : rank p σ = rank p (1 : G n) + k) :
      raise p O σ ≤ O σ + lower p O σ := by simpa [raise,lower,O,add_comm] using up_le p σ
  have l := route_mono p _ _ k 1 e
  rw [route_raise,route_add] at l
  exact l.trans (Nat.add_le_add_left (from_zero p O k) _)

lemma cap_le {p : ℕ} (hn : n+1 = 2*p) (hp : 3 ≤ p) (hpr : p.Prime)
    (C : Finset (G n)) (j : ℕ) :
    route p (V C p) j 1 ≤ cap p * route p (fun _ : G n => 1) j 1 := by
  rw [← show route p (fun _ : G n => cap p * 1) j 1 =
    cap p * route p (fun _ : G n => 1) j 1 by rw [route_mul p (fun _ => 1)]]
  apply route_mono
  intro τ _
  obtain ⟨σ,-,g⟩ := atV C p τ
  rw [g,mul_one]
  exact (le_peak C p σ (le_refl _)).trans ((limits (C:=C) hn hp hpr).2 _)

def checkRoute (p : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, a, _, u, _ => decide (cap p*u < a)
  | r+1,k,d,a,b,u,v =>
    let j := if 2*k < (d+1)*(d+2) then d else d+1
    let w := 2*p*a - ((2*j+9)*a+k*b)
    decide (2*k < (j+1)*(j+2) ∧ 0 < w) &&
      checkRoute p r (k+1) j w a (u+k*v) u

lemma iterate_route {p : ℕ} {S I : ℕ → ℕ}
    (hs : ∀ d k : ℕ, 2*k < (d+1)*(d+2) →
      2*p*S k ≤ (2*d+9)*S k + S (k+1) + k*S (k-1))
    (hi : ∀ k : ℕ, I (k+1) ≤ I k + k*I (k-1))
    (hc : ∀ k, S k ≤ cap p * I k)
    {r k d a b u v : ℕ} (ht : checkRoute p r k d a b u v = true)
    (ha : 0 < a) (hl : a ≤ S k) (hx : a*S (k-1) ≤ b*S k)
    (hu : I k ≤ u) (hv : I (k-1) ≤ v) : False := by
  induction r generalizing k d a b u v with
  | zero =>
    simp only [checkRoute,decide_eq_true_eq] at ht
    exact ht.not_ge (hl.trans ((hc k).trans (Nat.mul_le_mul_left _ hu)))
  | succ r ih =>
    let j := if 2*k < (d+1)*(d+2) then d else d+1
    let w := 2*p*a - ((2*j+9)*a+k*b)
    change (decide (2*k < (j+1)*(j+2) ∧ 0 < w) &&
      checkRoute p r (k+1) j w a (u+k*v) u) = true at ht
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ht
    obtain ⟨⟨hj,hw⟩,he⟩ := ht
    have eq : w + ((2*j+9)*a+k*b) = 2*p*a := by dsimp [w] at *;omega
    have h₁ := Nat.mul_le_mul_left a (hs j k hj)
    have h₂ := Nat.mul_le_mul_left k hx
    have h₃ := congrArg (fun i => i*S k) eq
    have hn : w*S k ≤ a*S (k+1) := by
      nlinarith only [h₁,h₂,h₃]
    have h' : w ≤ S (k+1) := by
      apply Nat.le_of_mul_le_mul_left _ ha
      rw [mul_comm a w]
      exact (Nat.mul_le_mul_left _ hl).trans hn
    exact ih he hw h' hn ((hi k).trans (Nat.add_le_add hu (Nat.mul_le_mul_left _ hv))) hu

lemma criterion {p : ℕ} {C : Finset (G n)} (hn : n+1=2*p) (hp : 3 ≤ p)
    (hpr : p.Prime) (hc : Cover C) (r : ℕ)
    (e : checkRoute p r 0 0 1 1 1 1 = true) : False := by
  let S := fun k => route p (V C p) k 1
  let I := fun k => route p (fun _ : G n => 1) k 1
  have h : 1 ≤ S 0 := by
    apply le_trans _ (toV C p 1 1 (fun _ => Iff.rfl))
    have hd := (tag_vol hn hp hpr).1
    have := nonzero hn C hd 1
    unfold Δ
    omega
  exact iterate_route (S:=S) (I:=I) (route_bound hn hp hc) (involutions p)
    (cap_le hn hp hpr C) e (by decide) h le_rfl le_rfl le_rfl

lemma p29 : checkRoute 29 90 0 0 1 1 1 1 = true := by decide +kernel
lemma p31 : checkRoute 31 91 0 0 1 1 1 1 = true := by decide +kernel
lemma p37 : checkRoute 37 103 0 0 1 1 1 1 = true := by decide +kernel

lemma small_list : ∀ p : Fin 41, p.val.Prime → 3 ≤ p.val →
    p.val ∈ ([3,5,7,11,13,17,19,23,29,31,37] : List ℕ) := by decide +kernel

theorem reduced {m p : ℕ} (he : m = 2*p) (hp : 3 ≤ p) (hpr : p.Prime)
    (C : Finset (Perm (Fin m)))
    (hc : ∀ π, ∃! c, c ∈ C ∧
      (π = c ∨ ∃ i j : Fin m, i.val+1=j.val ∧ π=c*swap i j)) :
    p ∈ ([3,5,7,11,13,17,19,23] : List ℕ) := by
  cases m with
  | zero => omega
  | succ n =>
    change Cover C at hc
    by_cases h : 41 ≤ p
    · exact (no_above40 h hpr he hc).elim
    have hL : p ∈ ([3,5,7,11,13,17,19,23,29,31,37] : List ℕ) :=
      small_list ⟨p,by omega⟩ hpr hp
    by_cases e : p = 29
    · subst p
      exact (criterion he hp hpr hc _ p29).elim
    by_cases e' : p = 31
    · subst p
      exact (criterion he hp hpr hc _ p31).elim
    by_cases e'' : p = 37
    · subst p
      exact (criterion he hp hpr hc _ p37).elim
    simpa only [List.mem_cons,List.not_mem_nil,or_false,e,e',e''] using hL

theorem no_29_and_up (p : ℕ) (hpr : p.Prime) (hp : 29 ≤ p) :
    ¬ ∃ C : Finset (Equiv.Perm (Fin (2*p))),
      ∀ π, ∃! c, c ∈ C ∧ (π=c ∨ ∃ i j : Fin (2*p), i.val+1=j.val ∧ π=c*Equiv.swap i j) := by
  rintro ⟨C,hc⟩
  have h := reduced rfl (by omega) hpr C hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  omega

end
end Kendall.Growing
