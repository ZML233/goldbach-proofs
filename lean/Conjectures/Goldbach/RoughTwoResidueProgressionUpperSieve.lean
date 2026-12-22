import Mathlib
noncomputable section
namespace Two
open Finset

abbrev Family := Finset (Finset ℕ)
def wt (μ : ℕ → ℝ) (s : Finset ℕ) := ∏ p ∈ s, μ p / (1 - μ p)
def total (D : Family) (μ : ℕ → ℝ) := ∑ s ∈ D, wt μ s
def M (D : Family) (μ : ℕ → ℝ) (s : Finset ℕ) :=
  ∑ t ∈ D.filter (fun t => s ⊆ t), wt μ t
def lam (D : Family) (μ : ℕ → ℝ) (s : Finset ℕ) :=
  (∏ p ∈ s, -1 / μ p) * M D μ s
def Down (D : Family) := ∀ t ∈ D, ∀ s, s ⊆ t → s ∈ D
def Good (D : Family) (μ : ℕ → ℝ) := ∀ t ∈ D, ∀ p ∈ t, 0 < μ p ∧ μ p < 1

theorem wt_pos {D : Family} {μ : ℕ → ℝ} (hg : Good D μ) {t : Finset ℕ} (ht : t ∈ D) :
    0 < wt μ t := prod_pos fun p hp =>
      div_pos (hg t ht p hp).1 (sub_pos.mpr (hg t ht p hp).2)

theorem lam_zero (D : Family) (μ : ℕ → ℝ) : lam D μ ∅ = total D μ := by
  simp [lam, M, total]

private theorem transform (D : Family) (μ G : ℕ → ℝ) (hd : Down D) :
    (∑ t ∈ D, lam D μ t * ∏ i ∈ t, G i) =
      ∑ e ∈ D, wt μ e * ∏ p ∈ e, (1 + (-1 / μ p * G p)) := by
  simp only [lam,M,sum_filter,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  rw [prod_one_add,mul_sum]
  refine Eq.trans (sum_subset (s₂ := D) (s₁ := e.powerset)
    (fun t ht => hd e he t (mem_powerset.mp ht))
    (f := fun t => (∏ i ∈ t, -1/μ i) * (if t ⊆ e then wt μ e else 0) * ∏ i ∈ t,G i)
    (by intro t _ h; rw [if_neg (mt mem_powerset.mpr h),mul_zero,zero_mul])).symm ?_
  refine sum_congr rfl fun t ht => ?_
  rw [if_pos (mem_powerset.mp ht), prod_mul_distrib]
  ring

theorem ortho (D : Family) (μ : ℕ → ℝ) (hd : Down D) (hg : Good D μ)
    (s : Finset ℕ) (hs : s ∈ D) :
    (∑ t ∈ D, lam D μ t * ∏ i ∈ s ∪ t, μ i) = if s = ∅ then 1 else 0 := by
  let G (i : ℕ) := if i ∈ s then (1:ℝ) else μ i
  have eq (t : Finset ℕ) : (∏ i ∈ s ∪ t, μ i) = (∏ i ∈ t, G i) * ∏ i ∈ s, μ i := by
    rw [← prod_sdiff (show s ⊆ s ∪ t from subset_union_left)]
    congr 1
    rw [show (s ∪ t) \ s = t \ s by ext; simp]
    refine prod_subset_one_on_sdiff sdiff_subset ?_ ?_
    · intro i h
      have hi : i ∈ s := by
        by_contra hn
        exact (mem_sdiff.mp h).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,hn⟩)
      simp [G,hi]
    · intro i h; simp [G,(mem_sdiff.mp h).2]
  simp_rw [eq, ← mul_assoc]
  rw [← sum_mul,transform D μ G hd]
  have red : (∑ e ∈ D, wt μ e * ∏ p ∈ e, (1 + -1/μ p * G p)) =
      ∑ e ∈ s.powerset, ∏ _p ∈ e, (-1:ℝ) := by
    rw [← sum_subset (s₁ := s.powerset) (s₂ := D)
      (fun e he => hd s hs e (mem_powerset.mp he)) (f := fun e =>
        wt μ e * ∏ p ∈ e, (1 + -1/μ p * G p)) (by
          intro e he hn
          obtain ⟨p,hp,hps⟩ := not_subset.mp (mt mem_powerset.mpr hn)
          rw [prod_eq_zero hp (by simp [G,hps,div_mul_cancel₀ _ (hg e he p hp).1.ne']),mul_zero])]
    refine sum_congr rfl fun e he => ?_
    rw [wt, ← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    have hps := (mem_powerset.mp he) hp
    obtain ⟨hl,hu⟩ := hg s hs p hps
    rw [show G p = 1 by simp [G,hps]]
    field_simp
    ring
  rw [red,← prod_one_add]
  by_cases h : s = ∅
  · simp [h]
  · obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr h
    rw [prod_eq_zero hi (by norm_num),zero_mul,if_neg h]

theorem coeff (D : Family) (μ : ℕ → ℝ) (hd : Down D) (hg : Good D μ)
    (s : Finset ℕ) (hs : s ∈ D) : |lam D μ s| ≤ total D μ := by
  have hm (t : Finset ℕ) : 0 ≤ M D μ t :=
    sum_nonneg fun e he => (wt_pos hg (mem_filter.mp he).1).le
  induction s using Finset.induction_on with
  | empty =>
    rw [lam_zero,total, abs_of_nonneg (sum_nonneg (fun t ht => (wt_pos hg ht).le))]
  | @insert p s hn ih =>
    have hsub := hd _ hs s (subset_insert p s)
    obtain ⟨hp,hp'⟩ := hg _ hs p (mem_insert_self _ _)
    let A := D.filter (fun e => insert p s ⊆ e)
    let B := (D.filter (fun e => s ⊆ e)).filter (fun e => p ∉ e)
    have add : M D μ s = M D μ (insert p s) + ∑ e ∈ B, wt μ e := by
      have he : (D.filter (fun e => s ⊆ e)).filter (fun e => p ∈ e) = A := by
        ext e; simp [A,insert_subset_iff];tauto
      have heq := (sum_filter_add_sum_filter_not (D.filter (fun e => s ⊆ e))
        (fun e => p ∈ e) (wt μ)).symm
      rw [he] at heq
      exact heq
    have bound : M D μ (insert p s) * (1 - μ p) ≤ μ p * ∑ e ∈ B, wt μ e := by
      change (∑ e ∈ A,wt μ e) * _ ≤ _
      rw [sum_mul,mul_sum]
      have mem (e) (he : e ∈ A) := (insert_subset_iff.mp (mem_filter.mp he).2).1
      have hin : Set.InjOn (fun e : Finset ℕ => e.erase p) A := by
        intro e he e' he' heq
        simpa only [insert_erase (mem e he), insert_erase (mem e' he')] using
          congrArg (insert p) heq
      have sub : A.image (fun e => e.erase p) ⊆ B := by
        intro r hr
        obtain ⟨e,he,rfl⟩ := mem_image.mp hr
        obtain ⟨h1,h2⟩ := mem_filter.mp he
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨hd e h1 _ (erase_subset _ _), ?_⟩,notMem_erase _ _⟩
        intro x hx
        exact mem_erase.mpr ⟨by rintro rfl; exact hn hx, h2 (mem_insert_of_mem hx)⟩
      refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg sub (f := fun e => μ p * wt μ e)
        (fun e he _ => mul_nonneg hp.le (wt_pos hg (mem_filter.mp (mem_filter.mp he).1).1).le))
      rw [sum_image hin]
      refine sum_congr rfl fun e he => ?_
      have hw : wt μ e = μ p / (1 - μ p) * wt μ (e.erase p) := by
        unfold wt
        exact (mul_prod_erase e _ (mem e he)).symm
      rw [hw, mul_right_comm, div_mul_cancel₀ _ (sub_pos.mpr hp').ne']
    have hl : M D μ (insert p s) ≤ μ p * M D μ s := by rw [add];linarith
    refine le_trans ?_ (ih hsub)
    simp only [lam,prod_insert hn,abs_mul,abs_div,abs_neg,abs_one,abs_of_pos hp,abs_of_nonneg (hm _)]
    rw [mul_comm (1 / μ p),mul_assoc]
    exact mul_le_mul_of_nonneg_left (by rw [one_div,inv_mul_le_iff₀ hp];exact hl) (abs_nonneg _)

theorem sieve (P : Finset ℕ) (D : Family) (μ : ℕ → ℝ)
    (hd : Down D) (hg : Good D μ) (hz : ∅ ∈ D) (hP : ∀ s ∈ D, s ⊆ P)
    (m : ℕ) (bad : ℕ → ℕ → Prop) [∀ i p, Decidable (bad i p)]
    (hc : ∀ s : Finset ℕ, s ⊆ P →
      |(((range m).filter (fun i => ∀ p ∈ s, bad i p)).card : ℝ) - m * ∏ p ∈ s, μ p| ≤ 2^s.card) :
    (((range m).filter (fun i => ∀ p ∈ P, ¬bad i p)).card : ℝ) ≤
      (m:ℝ) / total D μ + (∑ s ∈ D, (2:ℝ)^s.card)^2 := by
  let L := lam D μ
  let Z := total D μ
  let X (s : Finset ℕ) (i : ℕ) : ℝ := if ∀ p ∈ s, bad i p then 1 else 0
  let K (i : ℕ) := ∑ s ∈ D, L s * X s i
  let A := (range m).filter (fun i => ∀ p ∈ P, ¬bad i p)
  let c (s : Finset ℕ) := ∑ i ∈ range m, X s i
  have zpos : 0 < Z := sum_pos (fun s hs => wt_pos hg hs) ⟨∅,hz⟩
  have kval (i) (hi : i ∈ A) : K i = Z := by
    unfold K
    rw [sum_eq_single_of_mem ∅ hz]
    · simp [X,L,Z,lam_zero]
    · intro s hs hn
      obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr hn
      have h : ¬∀ p ∈ s, bad i p := fun h => (mem_filter.mp hi).2 p (hP s hs hp) (h p hp)
      simp [X,h]
  have low : (A.card:ℝ) * Z^2 ≤ ∑ i ∈ range m, K i ^ 2 := by
    calc
      _ = ∑ _i ∈ A, Z ^ 2 := by simp
      _ = ∑ i ∈ A, K i ^ 2 := sum_congr rfl fun i hi => by rw [kval i hi]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
  have xx (s t : Finset ℕ) (i : ℕ) : X s i * X t i = X (s ∪ t) i := by
    simp only [X,forall_mem_union]
    split_ifs <;> ring <;> tauto
  have eq : (∑ i ∈ range m, K i ^ 2) =
      ∑ s ∈ D, ∑ t ∈ D, L s * L t * c (s ∪ t) := by
    unfold K
    simp only [sq,sum_mul,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    unfold c
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [← xx];ring
  have bound (s t : Finset ℕ) (hs : s ∈ D) (ht : t ∈ D) :
      L s * L t * c (s ∪ t) ≤
        m * L s * (L t * ∏ p ∈ s ∪ t, μ p) + Z^2 * 2^s.card * 2^t.card := by
    have h := hc (s ∪ t) (union_subset (hP s hs) (hP t ht))
    have ce (r) : c r = (((range m).filter (fun i => ∀ p ∈ r, bad i p)).card : ℝ) := by
      simp [c,X]
    rw [← ce] at h
    have hl : |L s * L t| ≤ Z ^ 2 := by
      rw [abs_mul,sq]
      exact mul_le_mul (coeff D μ hd hg s hs) (coeff D μ hd hg t ht) (abs_nonneg _) zpos.le
    have h2 : (2:ℝ) ^ (s ∪ t).card ≤ 2^s.card * 2^t.card := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (card_union_le _ _)
    have hb := mul_le_mul hl (h.trans h2) (abs_nonneg _) (sq_nonneg _)
    rw [← abs_mul] at hb
    linarith only [(le_abs_self _).trans hb]
  have hi := sum_le_sum (s := D) fun s hs => sum_le_sum (s := D) fun t ht => bound s t hs ht
  have main : (∑ s ∈ D,∑ t ∈ D,(m:ℝ) * L s * (L t * ∏ p ∈ s ∪ t, μ p)) = m * Z := by
    simp_rw [← mul_sum]
    rw [sum_eq_single_of_mem ∅ hz]
    · unfold L;rw [ortho D μ hd hg _ hz];simp [lam_zero,Z]
    · intro s hs hn;unfold L; rw [ortho D μ hd hg _ hs,if_neg hn,mul_zero]
  simp only [sum_add_distrib] at hi
  rw [main] at hi
  rw [eq] at low

  have hb := low.trans hi
  have he : (∑ s ∈ D, ∑ t ∈ D, Z^2 * 2^s.card * 2^t.card) =
      (∑ s ∈ D, (2:ℝ)^s.card)^2 * Z^2 := by
    simp_rw [← mul_sum]
    rw [← sum_mul,← mul_sum]
    ring
  rw [he] at hb
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos zpos)
  change (A.card:ℝ) * Z^2 ≤ ((m:ℝ) / Z + _) * Z^2
  rw [add_mul, show (m:ℝ) / Z * Z^2 = m * Z by field_simp]
  exact hb
end Two

namespace Two
open Finset
open scoped Classical
noncomputable section
private def okp (N p x : ℕ) := p ∣ x ∨ x % p = N % p

private theorem single (N a v p : ℕ) (hp : p.Prime) (hc : ¬ p ∣ v) :
    (∑ i ∈ range p, if okp N p (a+v*i) then (1:ℝ) else 0) =
      (if p ∣ N then (1:ℝ) else 2) := by
  let f := fun i : ℕ => (a+v*i) % p
  have hi : Set.InjOn f ↑(range p) := by
    intro i hi j hj h
    have hh : a+v*i ≡ a+v*j [MOD p] := h
    have he := Nat.ModEq.cancel_left_of_coprime (hp.coprime_iff_not_dvd.mpr hc).gcd_eq_one
      (Nat.ModEq.add_left_cancel' a hh)
    change i % p = j % p at he
    rwa [Nat.mod_eq_of_lt (mem_range.mp hi),Nat.mod_eq_of_lt (mem_range.mp hj)] at he
  have im : (range p).image f = range p := by
    refine eq_of_subset_of_card_le ?_ (card_image_of_injOn hi).ge
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.mod_lt _ hp.pos)
  let g := fun i : ℕ => if i=0 ∨ i=N % p then (1:ℝ) else 0
  have h : (∑ i ∈ range p, if okp N p (a+v*i) then (1:ℝ) else 0) = ∑ i ∈ range p, g i := by
    calc
      _ = ∑ i ∈ range p, g (f i) := by
        refine sum_congr rfl fun i _ => ?_
        simp only [g,f,okp,Nat.dvd_iff_mod_eq_zero]
      _ = ∑ i ∈ (range p).image f, g i := (sum_image hi).symm
      _ = _ := by rw [im]
  rw [h]
  by_cases hd : p ∣ N
  · simp [g,hd,Nat.mod_eq_zero_of_dvd hd,hp.pos]
  have hn : N % p ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
  have hg (i : ℕ) : g i = (if i=0 then 1 else 0) + (if i=N % p then 1 else 0) := by
    unfold g;by_cases h : i=N % p
    · subst i; simp [hn]
    · simp [h]
  simp only [hg,sum_add_distrib]
  simp [hd,hp.pos,Nat.mod_lt _ hp.pos];norm_num

private lemma blocks (p t : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (p*t), f i = ∑ i ∈ range p, ∑ j ∈ range t, f (i+p*j) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp only [sum_range_succ (n:=t),sum_add_distrib]
    congr 1
    exact sum_congr rfl fun i _ => by rw [Nat.add_comm]

private def cnt (N a v M : ℕ) (s : Finset ℕ) : ℝ :=
  ∑ i ∈ range M, if ∀ p ∈ s, okp N p (a+v*i) then (1:ℝ) else 0

private lemma full (N t : ℕ) (s : Finset ℕ) (a v : ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ ¬ p ∣ v) :
    cnt N a v ((∏ p ∈ s, p)*t) s = (t:ℝ) * ∏ p ∈ s, (if p ∣ N then (1:ℝ) else 2) := by
  induction s using Finset.induction_on generalizing a v with
  | empty => simp [cnt]
  | @insert p s hn ih =>
    obtain ⟨hp,hv⟩ := hs p (mem_insert_self _ _)
    have hs' (q : ℕ) (hq : q ∈ s) : q.Prime ∧ ¬q ∣ v*p := by
      obtain ⟨h1,h2⟩ := hs q (mem_insert_of_mem hq)
      refine ⟨h1,fun h => ?_⟩
      have h3 := (h1.dvd_mul.mp h).resolve_left h2
      exact hn ((Nat.prime_dvd_prime_iff_eq h1 hp).mp h3 ▸ hq)
    unfold cnt
    rw [prod_insert hn,prod_insert hn,mul_assoc,blocks]
    let c := (t:ℝ) * ∏ q ∈ s, (if q ∣ N then (1:ℝ) else 2)
    have e (i j : ℕ) : a+v*(i+p*j) = a+v*i+v*p*j := by ring
    have r (i j : ℕ) : okp N p (a+v*i+v*p*j) ↔ okp N p (a+v*i) := by
      have hh : (a+v*i+v*p*j) % p=(a+v*i) % p := by
        rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (show p ∣ v*p*j from dvd_mul_of_dvd_left (dvd_mul_left _ _) _)]
        simp
      simp only [okp,Nat.dvd_iff_mod_eq_zero,hh]
    trans ∑ i ∈ range p, (if okp N p (a+v*i) then (1:ℝ) else 0)*c
    · refine sum_congr rfl fun i _ => ?_
      simp only [e,forall_mem_insert,r]
      by_cases h : okp N p (a+v*i)
      · simp only [h,true_and,ite_true,one_mul]
        exact ih (a+v*i) (v*p) hs'
      · simp [h]
    · rw [← sum_mul,single N a v p hp hv]; unfold c;ring

private lemma cnt_mono (N a v : ℕ) (s : Finset ℕ) {m l : ℕ} (h : m ≤ l) :
    cnt N a v m s ≤ cnt N a v l s := by
  unfold cnt
  refine sum_le_sum_of_subset_of_nonneg (range_mono h) ?_
  intro i _ _
  split <;> norm_num

theorem crt (N a v M : ℕ) (_hN : 0 < N) (_hv : 0 < v) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ ¬ p ∣ v) :
    |(((Finset.range M).filter (fun i => ∀ p ∈ s, p ∣ (a+v*i) ∨ (a+v*i) % p = N % p)).card:ℝ) -
      M * ∏ p ∈ s, (if p ∣ N then (1:ℝ) else 2) / (p:ℝ)| ≤ 2^s.card := by
  let d := ∏ p ∈ s, p
  let c := ∏ p ∈ s, (if p ∣ N then (1:ℝ) else 2)
  have hd : 0 < d := Finset.prod_pos (fun p hp => (hs p hp).1.pos)
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hpos (p : ℕ) : 0 ≤ (if p ∣ N then (1:ℝ) else 2) := by split <;> norm_num
  have hcn : 0 ≤ c := prod_nonneg (fun p _ => hpos p)
  have hcu : c ≤ (2:ℝ)^s.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun p _ => hpos p) (fun p _ => by split <;> norm_num)
  let t := M/d
  have hlo : d*t ≤ M := Nat.mul_div_le M d
  have hhi : M ≤ d*(t+1) := by
    rw [Nat.mul_succ]; have h1 := Nat.mod_add_div M d
    have h2 := Nat.mod_lt M hd
    unfold t; omega
  have hf := cnt_mono N a v s hlo
  have hg := cnt_mono N a v s hhi
  rw [show d = ∏ p ∈ s, p from rfl,full N t s a v hs] at hf
  rw [show d = ∏ p ∈ s, p from rfl,full N (t+1) s a v hs,Nat.cast_add,Nat.cast_one] at hg
  change (t:ℝ)*c ≤ cnt N a v M s at hf
  change cnt N a v M s ≤ ((t:ℝ)+1)*c at hg
  have he : (((Finset.range M).filter (fun i => ∀ p ∈ s, p ∣ (a+v*i) ∨ (a+v*i) % p = N % p)).card:ℝ) =
      cnt N a v M s := by
    unfold cnt okp
    rw [Finset.card_filter,Nat.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : ∀ p ∈ s, p ∣ (a+v*i) ∨ (a+v*i) % p = N % p <;> simp [h]
  rw [he,Finset.prod_div_distrib,← Nat.cast_prod]
  change |cnt N a v M s - M * (c / d)| ≤ _
  have hl : (t:ℝ) ≤ (M:ℝ)/d := (le_div_iff₀ hd').mpr (by rw [mul_comm];exact_mod_cast hlo)
  have hu : (M:ℝ)/d ≤ t+1 := (div_le_iff₀ hd').mpr (by rw [mul_comm];exact_mod_cast hhi)
  rw [show (M:ℝ)*(c/d) = (M:ℝ)/d*c by ring]
  exact abs_le.mpr ⟨by linarith [mul_le_mul_of_nonneg_right hu hcn],
    by linarith [mul_le_mul_of_nonneg_right hl hcn]⟩

end
end Two
namespace Two
open Finset
private lemma recover (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    (∏ p ∈ S, p).primeFactors = S := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hpnot ih =>
    have hp := hS p (mem_insert_self p s)
    have hs : ∀ q ∈ s, Nat.Prime q := fun q hq => hS q (mem_insert_of_mem hq)
    have hpos : 0 < ∏ q ∈ s, q := prod_pos (fun q hq => (hs q hq).pos)
    rw [prod_insert hpnot, Nat.primeFactors_mul hp.ne_zero hpos.ne',hp.primeFactors,ih hs]
    ext q; simp

theorem divisor (R : ℕ) (hr : 2 ≤ R) (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    (∑ s ∈ P.powerset.filter (fun s => (∏ p ∈ s,p) ≤ R), (2:ℝ)^s.card) ≤ R * (1 + Real.log R) := by
  let d (s : Finset ℕ) := ∏ p ∈ s,p
  let D := P.powerset.filter (fun s => d s ≤ R)
  let U := D.sigma (fun s => s.powerset)
  let V := (Icc 1 R).sigma (fun i => Icc 1 (R/i))
  let f : (Σ _ : Finset ℕ, Finset ℕ) → (Σ _ : ℕ, ℕ) := fun z => ⟨d z.2,d (z.1 \ z.2)⟩
  let g : (Σ _ : ℕ, ℕ) → (Σ _ : Finset ℕ, Finset ℕ) :=
    fun z => ⟨(z.2*z.1).primeFactors,z.1.primeFactors⟩
  have pair (z) (hz : z ∈ U) : f z ∈ V ∧ g (f z) = z := by
    rcases z with ⟨s,t⟩
    obtain ⟨hs,ht⟩ := mem_sigma.mp hz
    obtain ⟨hsp,hle⟩ := mem_filter.mp hs
    have hs' := mem_powerset.mp hsp
    have ht' : t ⊆ s := mem_powerset.mp ht
    have pos (a : Finset ℕ) (ha : a ⊆ s) : 0 < d a :=
      prod_pos (fun p h => (hp p (hs' (ha h))).pos)
    have h1 := pos t ht'
    have h2 := pos (s \ t) sdiff_subset
    have e : d (s \ t) * d t = d s := prod_sdiff ht'
    constructor
    · apply mem_sigma.mpr
      exact ⟨mem_Icc.mpr ⟨h1,le_trans (Nat.le_mul_of_pos_left _ h2) (e.le.trans hle)⟩,
        mem_Icc.mpr ⟨h2,(Nat.le_div_iff_mul_le h1).mpr (e.le.trans hle)⟩⟩
    · dsimp only [f,g]
      rw [e,show (d s).primeFactors = s from recover s (fun p h => hp p (hs' h)),
        show (d t).primeFactors = t from recover t (fun p h => hp p (hs' (ht' h)))]
  have hc : U.card ≤ V.card := card_le_card_of_injOn f (fun z hz => (pair z hz).1)
    (fun a ha b hb e => (pair a ha).2.symm.trans ((congrArg g e).trans (pair b hb).2))
  have HH := harmonic_le_one_add_log R
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at HH
  calc
    _ = (U.card:ℝ) := by simp [U,D,d,card_sigma,card_powerset]
    _ ≤ (V.card:ℝ) := by exact_mod_cast hc
    _ = ∑ i ∈ Icc 1 R, ((R/i:ℕ):ℝ) := by simp [V,card_sigma,Nat.card_Icc]
    _ ≤ (R:ℝ) * ∑ i ∈ Icc 1 R, (i:ℝ)⁻¹ := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      rw [← div_eq_mul_inv]
      exact Nat.cast_div_le
    _ ≤ _ := mul_le_mul_of_nonneg_left HH (by positivity)
end Two
namespace Two
open Finset Real
set_option maxHeartbeats 1600000 in
theorem rankin (P : Finset ℕ) (μ : ℕ → ℝ) (R : ℕ) (hr : 2 ≤ R)
    (hp : ∀ p ∈ P, p.Prime) (hm : ∀ p ∈ P, 0 < μ p ∧ μ p < 1)
    (hl : (∑ p ∈ P, μ p * Real.log p) ≤ Real.log R / 2) :
    1 / (∑ s ∈ P.powerset.filter (fun s => (∏ p ∈ s, p) ≤ R), ∏ p ∈ s, μ p / (1 - μ p)) ≤
      2 * ∏ p ∈ P, (1 - μ p) := by
  let w (s : Finset ℕ) := ∏ p ∈ s, μ p / (1-μ p)
  let d (s : Finset ℕ) := ∏ p ∈ s, p
  let c (s : Finset ℕ) := ∏ p ∈ s, (1-μ p)
  have iden (S : Finset ℕ) (hS : S ⊆ P) :
      (∑ s ∈ S.powerset, w s) * c S = 1 ∧
      (∑ s ∈ S.powerset, w s * log (d s)) * c S = ∑ p ∈ S, μ p * log p := by
    induction S using Finset.induction_on with
    | empty => simp [w,c,d]
    | @insert p S hps ih =>
      have hSP : S ⊆ P := fun _ h => hS (mem_insert_of_mem h)
      obtain ⟨ha,hb⟩ := ih hSP
      have hpp := hS (mem_insert_self p S)
      have hn : 1 - μ p ≠ 0 := (sub_pos.mpr (hm p hpp).2).ne'
      have cp : c (insert p S) = (1-μ p)*c S := prod_insert hps
      let r := μ p / (1-μ p)
      have wp (s) (hs : s ∈ S.powerset) : w (insert p s) = r*w s :=
        prod_insert (fun h => hps (mem_powerset.mp hs h))
      have lp (s) (hs : s ∈ S.powerset) :
          w (insert p s) * log (d (insert p s)) =
          r * log p * w s + r * (w s * log (d s)) := by
        have hsd : 0 < d s := prod_pos (fun i hi => (hp i (hSP (mem_powerset.mp hs hi))).pos)
        have e : d (insert p s) = p * d s := prod_insert (fun h => hps (mem_powerset.mp hs h))
        rw [wp s hs,e,Nat.cast_mul,log_mul (by exact_mod_cast (hp p hpp).ne_zero) (by exact_mod_cast hsd.ne')]
        ring
      constructor
      · rw [sum_powerset_insert hps, sum_congr rfl wp, ← mul_sum, cp]
        unfold r
        field_simp
        <;> nlinarith [congrArg (fun z : ℝ => z * μ p) ha]
      · rw [sum_powerset_insert hps, sum_congr rfl lp, sum_add_distrib,
          ← mul_sum, ← mul_sum,cp,sum_insert hps,← hb]
        calc
          _ = (μ p * log p) * ((∑ s ∈ S.powerset, w s) * c S) +
                (∑ s ∈ S.powerset, w s * log (d s)) * c S := by
                  unfold r; field_simp; ring
          _ = _ := by rw [ha,mul_one]
  obtain ⟨ha,hb⟩ := iden P (Subset.rfl)
  have hL : 0 < log (R:ℝ) := log_pos (by exact_mod_cast (show 1 < R by omega))
  have cp : 0 < c P := prod_pos (fun i hi => sub_pos.mpr (hm i hi).2)
  have bound : (∑ s ∈ P.powerset, w s) * log R ≤
      (∑ s ∈ P.powerset, w s * log (d s)) +
        (∑ s ∈ P.powerset.filter (fun s => d s ≤ R), w s) * log R := by
    rw [sum_filter, sum_mul, sum_mul, ← sum_add_distrib]
    apply sum_le_sum
    intro s hs
    have hsp := mem_powerset.mp hs
    have hw : 0 ≤ w s := prod_nonneg fun i hi =>
      div_nonneg (hm i (hsp hi)).1.le (sub_pos.mpr (hm i (hsp hi)).2).le
    split
    · have hd : 1 ≤ d s := prod_pos (fun i hi => (hp i (hsp hi)).pos)
      exact le_add_of_nonneg_left (mul_nonneg hw (log_nonneg (by exact_mod_cast hd)))
    · rw [zero_mul, add_zero]
      exact mul_le_mul_of_nonneg_left (log_le_log (by positivity) (by exact_mod_cast (show R ≤ d s by omega))) hw
  let Z := ∑ s ∈ P.powerset.filter (fun s => d s ≤ R), w s
  have key : 1 ≤ 2 * c P * Z := by
    apply le_of_mul_le_mul_right _ hL
    unfold Z
    linarith only [mul_le_mul_of_nonneg_right bound cp.le,congrArg (fun z : ℝ => z * log R) ha,hb,hl]
  have hz : 0 < Z := pos_of_mul_pos_right (by linarith : 0 < 2 * c P * Z) (by positivity)
  exact (div_le_iff₀ hz).mpr key
end Two

theorem Conjectures.Goldbach.RoughTwoResidueProgressionUpperSieve : (by
  classical
  exact
    ∀ N a v M R : ℕ, 0 < N → Even N → 0 < v → 2 ≤ R →
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ ¬ p ∣ v) →
    let ν := fun p : ℕ => if p ∣ N then (1:ℝ) else 2
    let μ := fun p : ℕ => ν p / (p:ℝ)
    let D := P.powerset.filter (fun s => (∏ p ∈ s, p) ≤ R)
    let Z := ∑ s ∈ D, ∏ p ∈ s, μ p / (1 - μ p)
    let T := ((Finset.range M).filter (fun i =>
      ∀ p ∈ P, ¬ p ∣ (a+v*i) ∧ (a+v*i) % p ≠ N % p)).card
    let E := ((R:ℝ)*(1 + Real.log R))^2
    (T:ℝ) ≤ (M:ℝ)/Z + E ∧
    ((∑ p ∈ P, μ p * Real.log p) ≤ Real.log R / 2 →
      (T:ℝ) ≤ 2 * M * (∏ p ∈ P, (1 - μ p)) + E)) := by
  classical
  intro N a v m R hN he hv hr P hP ν μ D Z T E
  have hp (p) (h : p ∈ P) := (hP p h).1
  have hmu (p) (h : p ∈ P) : 0 < μ p ∧ μ p < 1 := by
    have h0 : (0:ℝ) < p := by exact_mod_cast (hp p h).pos
    have h1 : (1:ℝ) < p := by exact_mod_cast (hp p h).one_lt
    unfold μ ν
    by_cases hpn : p ∣ N
    · rw [if_pos hpn]
      exact ⟨by positivity, (div_lt_one h0).mpr h1⟩
    · have h2 : 2 < p := by
        have hn : p ≠ 2 := fun hh => hpn (hh.symm ▸ even_iff_two_dvd.mp he)
        have := (hp p h).two_le
        omega
      rw [if_neg hpn]
      exact ⟨by positivity, (div_lt_one h0).mpr (by exact_mod_cast h2)⟩
  have sub (s) (h : s ∈ D) : s ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp h).1
  have hd : Two.Down D := by
    intro t ht s hs
    have hpos : 0 < ∏ p ∈ t, p := Finset.prod_pos fun p h => (hp p (sub t ht h)).pos
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (hs.trans (sub t ht)),le_trans ?_ (Finset.mem_filter.mp ht).2⟩
    exact Nat.le_of_dvd hpos (Finset.prod_dvd_prod_of_subset s t (fun x => x) hs)
  have hg : Two.Good D μ := fun t ht p h => hmu p (sub t ht h)
  have hz : ∅ ∈ D := by simp [D,show 1 ≤ R by omega]
  let bad (i p : ℕ) := p ∣ (a+v*i) ∨ (a+v*i) % p = N % p
  have h0 := Two.sieve P D μ hd hg hz sub m bad
    (fun s hs => Two.crt N a v m hN hv s (fun p h => hP p (hs h)))
  have ht : ((Finset.range m).filter (fun i => ∀ p ∈ P, ¬bad i p)).card = T := by
    unfold T
    congr 1
    ext i
    simp [bad,not_or]
  rw [ht] at h0
  have hu : (T:ℝ) ≤ (m:ℝ) / Z + E :=
    h0.trans (add_le_add_right (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity)
      (Two.divisor R hr P hp) 2) _)
  refine ⟨hu, ?_⟩
  intro hl
  have hrk : 1 / Z ≤ 2 * ∏ p ∈ P, (1 - μ p) := Two.rankin P μ R hr hp hmu hl
  refine hu.trans (add_le_add_left ?_ E)
  simpa only [mul_one_div,← mul_assoc,mul_comm (m:ℝ) 2] using
    mul_le_mul_of_nonneg_left hrk (Nat.cast_nonneg (α:=ℝ) m)
