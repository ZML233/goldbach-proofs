import Mathlib
open Finset Filter
open scoped Topology
namespace VanD
set_option maxHeartbeats 1200000 in
lemma disk {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x : X) (v : I → X) (m : ℕ) (hm : 0 < m) (M : ℝ) (hM : 0 ≤ M)
    (hv : ∀ i, ‖v i‖ ≤ M) (s : Finset I) (e : I → X → ℝ) (a δ : ℝ)
    (he : ∀ y, dist y x ≤ s.card * (m:ℝ) * M → ∀ i, |e i y| ≤ δ)
    (ha : ∀ y, dist y x ≤ s.card * (m:ℝ) * M → a ≤ ∑ i ∈ s, (e i (y + v i) - e i y)) :
    a * m ≤ s.card * (2*δ) := by
  classical
  induction s using Finset.induction_on generalizing e a δ with
  | empty =>
    have := ha x (by simp)
    simp only [sum_empty] at this
    simpa using mul_nonpos_of_nonpos_of_nonneg this (Nat.cast_nonneg (α:=ℝ) m)
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one] at he ha ⊢
    let p (y : X) (k : ℕ) := y + (k:ℝ) • v i
    have hpy (y : X) (hy : dist y x ≤ s.card * (m:ℝ) * M) (k : ℕ) (hk : k ≤ m) :
        dist (p y k) x ≤ ((s.card:ℝ)+1) * m * M := by
      refine (dist_triangle _ y _).trans ?_
      unfold p
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (k:ℝ))]
      have h := mul_le_mul (show (k:ℝ) ≤ m by exact_mod_cast hk) (hv i) (norm_nonneg _) (by positivity)
      linarith
    let E (j : I) (y : X) := ∑ k ∈ range m, e j (p y k)
    have hE (y : X) (hy : dist y x ≤ s.card * (m:ℝ) * M) (j : I) : |E j y| ≤ m*δ := by
      exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k hk =>
        he _ (hpy y hy k (mem_range.mp hk).le) j).trans_eq (by simp))
    have hA (y : X) (hy : dist y x ≤ s.card * (m:ℝ) * M) :
        (m:ℝ)*a-2*δ ≤ ∑ j ∈ s, (E j (y+v j) - E j y) := by
      have hl := sum_le_sum (s:=range m) (fun k hk => ha _ (hpy y hy k (mem_range.mp hk).le))
      simp only [sum_const,card_range,nsmul_eq_mul,sum_insert hi,sum_add_distrib] at hl
      have hp (k : ℕ) : p y k + v i = p y (k+1) := by
        simp [p,add_smul,add_assoc]
      simp_rw [hp] at hl
      rw [sum_range_sub (fun k => e i (p y k)),sum_comm (s:=range m) (t:=s)] at hl
      have hswap (j : I) (k : ℕ) : p y k + v j = p (y+v j) k := by
        unfold p
        abel
      simp_rw [hswap,sum_sub_distrib] at hl
      unfold E
      rw [sum_sub_distrib]
      linarith [(abs_le.mp (he _ (hpy y hy m le_rfl) i)).2,
        (abs_le.mp (he _ (hpy y hy 0 (Nat.zero_le _)) i)).1]
    have hh := ih E _ _ hE hA
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < m by positivity)
    linarith
end VanD
set_option maxHeartbeats 1600000 in

theorem Conjectures.Bsd.ClosureDivergence : (by classical exact ∀ {X : Type*} {I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X] [Fintype I] {N : Type*} {l : Filter N} [l.NeBot] {s : N → ℝ}, Filter.Tendsto s l (nhds 0) → (∀ᶠ (n : N) in l, 0 < s n) → ∀ {v : I → N → X} {w : I → X}, (∀ (i : I), Filter.Tendsto (v i) l (nhds (w i))) → ∀ {x : X} {G : N × X → ℝ} {g : ℝ}, Filter.Tendsto G (l ×ˢ nhds x) (nhds g) → ∀ {e : I → N × X → ℝ}, (∀ᶠ (y : X) in nhds x, ∀ (i : I), Filter.Tendsto (e i) (l ×ˢ nhds y) (nhds 0)) → (∀ᶠ (z : N × X) in l ×ˢ nhds x, G z ≤ ∑ i, (e i (z.1, z.2 + s z.1 • v i z.1) - e i z) / s z.1) → g ≤ 0) := by
  classical
  intro X I _ _ _ _ N l _ s hs hp v w hv x G g hg e he h
  by_contra! hpos
  have hh := (hg.eventually (lt_mem_nhds (show g/2 < g by linarith))).and h
  obtain ⟨T,hT,U,hU,hTU⟩ := Filter.mem_prod_iff.mp hh
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hU he)
  let k : ℝ := (univ : Finset I).card
  let M := (∑ i, ‖w i‖) + 1
  have hk : 0 ≤ k := by unfold k; positivity
  have hM : 0 < M := by unfold M; positivity
  let c := r / (2*(k+1)*M)
  have hc : 0 < c := by unfold c; positivity
  let δ := c*g/(8*(k+1))
  have hd : 0 < δ := by unfold δ; positivity
  have hE : ∀ᶠ n in l, ∀ y ∈ Metric.closedBall x r, ∀ i, |e i (n,y)| ≤ δ := by
    have hb : ∀ᶠ z in l ×ˢ 𝓝ˢ (Metric.closedBall x r), ∀ i, |e i z| ≤ δ := by
      apply (isCompact_closedBall x r).mem_prod_nhdsSet_of_forall
      intro y hy
      change ∀ᶠ z in l ×ˢ 𝓝 y, ∀ i, |e i z| ≤ δ
      exact eventually_all.mpr fun i => ((hr' hy).2 i).eventually
        (show ∀ᶠ z : ℝ in 𝓝 0, |z| ≤ δ by
          filter_upwards [Metric.closedBall_mem_nhds (0:ℝ) hd] with z hz
          simpa [Metric.mem_closedBall,Real.dist_eq] using hz)
    exact hb.curry.mono fun _ hz => hz.self_of_nhdsSet
  have hV : ∀ᶠ n in l, ∀ i, ‖v i n‖ ≤ M := by
    refine eventually_all.mpr fun i => ?_
    have hi := single_le_sum (f:=fun j => ‖w j‖) (fun j _ => norm_nonneg _) (mem_univ i)
    exact ((hv i).norm.eventually (gt_mem_nhds (show ‖w i‖ < M by unfold M; linarith))).mono
      fun _ h => le_of_lt h
  obtain ⟨n,hn,hsn,hsc,hen,hvn⟩ :=
    (show ∀ᶠ n in l, n ∈ T ∧ 0 < s n ∧ s n < c ∧
      (∀ y ∈ Metric.closedBall x r, ∀ i, |e i (n,y)| ≤ δ) ∧ ∀ i, ‖v i n‖ ≤ M from
      (eventually_mem_set.mpr hT).and (hp.and ((hs.eventually (gt_mem_nhds hc)).and (hE.and hV)))).exists
  let m := ⌈c / s n⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hlo : c ≤ m * s n := (div_le_iff₀ hsn).mp (Nat.le_ceil _)
  have hhi : (m:ℝ) * s n ≤ 2*c := by
    have h1 : (m:ℝ)-1 < c/s n := sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (by positivity))
    linarith [(lt_div_iff₀ hsn).mp h1]
  have hb : k * m * (s n * M) ≤ r := by
    calc
      _ = k * ((m:ℝ)*s n) * M := by ring
      _ ≤ (k+1) * (2*c) * M := by gcongr; linarith
      _ = r := by unfold c; field_simp
  have hstep (i : I) : ‖s n • v i n‖ ≤ s n * M := by
    rw [norm_smul,Real.norm_of_nonneg hsn.le]
    exact mul_le_mul_of_nonneg_left (hvn i) hsn.le
  have hmain := VanD.disk x (fun i => s n • v i n) m hm (s n * M) (by positivity)
    hstep univ (fun i y => e i (n,y)) (g/2*s n) δ
    (fun y hy => hen y (Metric.mem_closedBall.mpr (hy.trans hb))) (by
      intro y hy
      have hu : y ∈ U := (hr' (Metric.mem_closedBall.mpr (hy.trans hb))).1
      obtain ⟨hl,hj⟩ := @hTU (n,y) ⟨hn,hu⟩
      change g/2 < G (n,y) at hl
      change G (n,y) ≤ ∑ i, (e i (n,y+s n • v i n)-e i (n,y))/s n at hj
      have hJ := hl.le.trans hj
      simp only [div_eq_mul_inv,← sum_mul] at hJ
      rw [← div_eq_mul_inv,← div_eq_mul_inv] at hJ
      exact (le_div_iff₀ hsn).mp hJ)
  have hub : k * (2*δ) < c*g/2 := by
    unfold δ
    field_simp
    linarith
  exact (not_lt_of_ge (show c*g/2 ≤ k*(2*δ) from
    (show c*g/2 ≤ g/2*s n*m by nlinarith [mul_le_mul_of_nonneg_left hlo hpos.le]).trans hmain)) hub
