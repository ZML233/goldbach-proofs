import Conjectures.TriangleLogSaving.Jr13.G278Jr13Packets

/- The recovery equations and connector exception adapt JE09 Five, Uniform
   and CliqueRecovery from goldbach-proofs commit
   cf84d48d5d1f055a50680fc29f5047e97f87b230. -/

namespace JR13

open Finset Filter
open Puncture (V normal bil nulls)
open TLS09 (Pos link atRow link_inj modulus Clear Avoid X Y rate shift countRow count_link)
open scoped Classical
noncomputable section

private lemma single_bridge {r : ℕ} {u : Bool} (h : u = true → 140 ≤ r) (he : 4 = r) :
    bv r u = coefficient 4 := by
  subst r
  have hn : u ≠ true := fun h' => by have := h h'; omega
  simp [bv, hn]

private lemma clear_scaled_bridge {n : V} {i j : ℕ}
    (h : bil n (coefficient 4) = 0) (hy : Y n (coefficient 3) ≠ 0) (hij : j ≠ i+1) :
    X n (coefficient 3) ≠ 0 ∧
      (X n (coefficient 3) : ℝ) * rate ^ i + Y n (coefficient 3) * rate ^ j ≠ 0 := by
  have h4 : bil n (coefficient 4) = 2 * bil n (TLS09.vec 4) := by
    simp [coefficient, bil]; ring
  have hx3 : X n (coefficient 3) = 2 * X n (TLS09.vec 3) := by
    simp [TLS09.first_xy, coefficient]; ring
  have hy3 : Y n (coefficient 3) = 2 * Y n (TLS09.vec 3) := by
    simp [TLS09.last_xy, coefficient]; ring
  have old_h : bil n (TLS09.vec 4) = 0 := by rw [h4] at h; omega
  have old_y : Y n (TLS09.vec 3) ≠ 0 := by intro hh; exact hy (by simp [hy3,hh])
  obtain ⟨first,scaled⟩ := TLS09.clear_bridge (i := i) (j := j) old_h old_y hij
  constructor
  · simpa [hx3] using first
  · rw [hx3,hy3]
    push_cast
    intro he
    apply scaled
    linear_combination he / 2

lemma clear_from_residues {a b c r i j : ℕ} {u v w : Bool}
    (hu : u = true → 140 ≤ a) (hv : v = true → 140 ≤ b) (hw : w = true → 140 ≤ c)
    (test : Residues a b c r u v w) (ports : r < 3 → j = i)
    (same : j = i → Avoid a b c r)
    (next_bridge : r = 3 → j = i+1 → Avoid a b c 4) :
    Clear (bv a u) (bv b v) (bv c w) (coefficient r) i j := by
  let n := normal (bv a u) (bv b v) (bv c w)
  obtain ⟨hx,hy,hz⟩ := test
  have hy' (h : j < i) := hy (by by_contra! h'; exact h.ne (ports h'))
  refine ⟨?_,fun h => TLS09.nonzero_of_no_div (hy' h),?_⟩
  all_goals
    by_cases hex : r = 3 → Avoid a b c 4
    · have hh := hx (fun h => same (ports h)) hex
      first
      | exact TLS09.nonzero_of_no_div hh
      | exact TLS09.clear_regular hh hy' (fun h => hz (same h))
    push Not at hex
    obtain ⟨rfl,hn⟩ := hex
    have h0 : bil n (coefficient 4) = 0 := by
      obtain ⟨hA,hB,hC⟩ := nulls (bv a u) (bv b v) (bv c w)
      by_cases ea : 4 = a
      · rw [← single_bridge hu ea]; exact hA
      by_cases eb : 4 = b
      · rw [← single_bridge hv eb]; exact hB
      have ec : 4 = c := by by_contra h; exact hn ⟨ea,eb,h⟩
      rw [← single_bridge hw ec]; exact hC
    have h := clear_scaled_bridge (i := i) (j := j) h0
      (TLS09.nonzero_of_no_div (hy le_rfl)) (fun eq => hn (next_bridge rfl eq))
    first | exact h.1 | exact h.2

lemma exterior_form {L : Layout} {i : ℕ} (hi : i < L.K)
    {a : Pos} (ha : a ∈ readers L) :
    ∃ j r : ℕ, j ≤ L.K ∧ r ∈ I ∧ r ≠ 4 ∧ (r < 3 → j = i) ∧ a = link j r := by
  obtain ⟨m,r,hm,hr,_,rfl⟩ := reader_rep ha
  by_cases h : r < 3
  · exact ⟨i,r,hi.le,mem_range.mpr hr,by omega,fun _ => rfl,by simp [link,h]⟩
  by_cases he : r = 4
  · subst r
    exact ⟨m+1,3,hm,mem_range.mpr (by decide : 3 < 1133),by decide,
      fun h => (lt_irrefl _ h).elim,rfl⟩
  exact ⟨m,r,hm.le,mem_range.mpr hr,he,fun h' => (h h').elim,rfl⟩

variable [TableGeometry] [PacketCertificates]

private lemma comparable {i r t : ℕ} (h : par r < par t) :
    tag (link i r) ≠ tag (link i t) := by
  rw [link_parent,link_parent]
  exact fun eq => h.ne (link_inj i eq)

private lemma off_reps {A : Finset Pos} {a b c r : Pos} (hr : r ∉ packets A a b c) :
    r ∉ ({a,b,c} : Finset Pos) := by
  intro h
  apply hr
  rcases mem_insert.mp h with rfl|h
  · exact mem_union_left _ (mem_union_left _ (packet_mem ..))
  rcases mem_insert.mp h with rfl|h
  · exact mem_union_left _ (mem_union_right _ (packet_mem ..))
  · obtain rfl := mem_singleton.mp h
    exact mem_union_right _ (packet_mem ..)

theorem recover_clique {L : Layout} {e : Pos} {m d : Pos → ℝ}
    (hv : L.v < 1120)
    (stable : ∀ v : Fin 1120, ∀ a b c r : Fin 1133, ∀ u w z : Bool,
      (caseFor v a b c r u w z).stable L.K)
    (he : e ∈ readers L) (h : Scene L e m d)
    (pairwise : ∀ a ∈ active L e d, ∀ b ∈ active L e d, touch L a b) :
    ∀ x ∈ pts L, d x = 0 := by
  obtain ⟨W,hW,fam,h3⟩ := (rep_fam (act_in L e d) pairwise).fill
  obtain ⟨i,a,b,c,ht⟩ := fam.triangle h3
  have hs := fam.rows
  rw [ht.eq] at hW hs
  have ha := hs (show link i a ∈ ({link i a,link i b,link i c} : Finset Pos) by simp)
  have hb := hs (show link i b ∈ ({link i a,link i b,link i c} : Finset Pos) by simp)
  have hc := hs (show link i c ∈ ({link i a,link i b,link i c} : Finset Pos) by simp)
  have hab := comparable (i := i) ht.rs
  have hac := comparable (i := i) (ht.rs.trans ht.st)
  have hbc := comparable (i := i) ht.st
  obtain ⟨o,ho,hout,hoff⟩ := outside_packets he (packets_cover (act_in L e d) hW)
  obtain ⟨j,r,hj,hr,hn,hg,rfl⟩ := exterior_form ht.pos ho
  let flag := fun p => paired (active L e d) (link i p)
  have off : link j r ∉ ({link i a,link i b,link i c} : Finset Pos) := off_reps hout
  have avoid {s : ℕ} (heq : link j r = link i s) : Avoid a b c s := by
    refine ⟨fun h => off ?_,fun h => off ?_,fun h => off ?_⟩
    · rw [heq,h]; simp
    · rw [heq,h]; simp
    · rw [heq,h]; simp
  have test := PacketCertificates.tested a ht.r_in b ht.s_in c ht.t_in
    ht.rs ht.st ht.hit_rs ht.hit_st ht.hit_rt (flag a) (flag b) (flag c)
    paired_high paired_high paired_high r hr hn
  have clear := clear_from_residues paired_high paired_high paired_high test hg
    (fun eq => avoid (by rw [eq]))
    (fun h eq => avoid (by rw [h,eq]; rfl))
  apply from_zero d
  apply no_scores h hoff
  apply stable ⟨L.v,hv⟩ ⟨a,mem_range.mp ht.r_in⟩ ⟨b,mem_range.mp ht.s_in⟩
    ⟨c,mem_range.mp ht.t_in⟩ ⟨r,mem_range.mp hr⟩ (flag a) (flag b) (flag c)
    i j ht.pos.le hj clear _ _ _ _ (total L d)
  · intro k
    have eq := (packets_sum h ha hb hc hab hac hbc ho hout hoff
      (fun t => potential t k)).trans (potential_equation L d k)
    rw [packet_pot _ _ ht.r_in,packet_pot _ _ ht.s_in,packet_pot _ _ ht.t_in,link_potential] at eq
    exact eq
  · have eq := (packets_sum h ha hb hc hab hac hbc ho hout hoff
      (fun t => (countRow t.2 : ℝ))).trans (by
        simpa [parentWeight,countRow] using parent_equation L d)
    rw [packet_count _ _ ht.r_in,packet_count _ _ ht.s_in,packet_count _ _ ht.t_in,count_link] at eq
    exact eq


theorem eventual_recovery_from_stability [DisjointCertificates]
    (stability : ∃ N : ℕ, ∀ K ≥ N, StableCases K) :
    ∃ N : ℕ, ∀ L : Layout, N ≤ L.K → L.v < 1120 → recovers L := by
  obtain ⟨N,hN⟩ := stability
  refine ⟨N,fun L hk hv e he m d h => ?_⟩
  by_cases intersect : ∀ a ∈ active L e d, ∀ b ∈ active L e d, touch L a b
  · exact recover_clique hv (hN L.K hk) he h intersect
  · push Not at intersect
    obtain ⟨a,ha,b,hb,hd⟩ := intersect
    exact recover_disjoint h ha hb (Classical.byContradiction hd)

end
end JR13
