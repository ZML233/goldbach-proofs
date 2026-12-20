import Mathlib

private inductive BipReach {α β ι : Type} {w : ℕ}
    (l : ι → α) (r : ι → β) (c : ι → Fin w) (a b : Fin w) (s : Finset ι) (u : α) :
    Sum α β → Prop
  | base : BipReach l r c a b s u (Sum.inl u)
  | stepB {e : ι} : e ∈ s → BipReach l r c a b s u (Sum.inl (l e)) → c e = b →
      BipReach l r c a b s u (Sum.inr (r e))
  | stepA {e : ι} : e ∈ s → BipReach l r c a b s u (Sum.inr (r e)) → c e = a →
      BipReach l r c a b s u (Sum.inl (l e))

private lemma bipReach_inr_witness {α β ι : Type} {w : ℕ}
    {l : ι → α} {r : ι → β} {c : ι → Fin w} {a b : Fin w} {s : Finset ι} {u : α} {y : β}
    (h : BipReach l r c a b s u (Sum.inr y)) :
    ∃ e ∈ s, c e = b ∧ r e = y ∧ BipReach l r c a b s u (Sum.inl (l e)) := by
  cases h with
  | stepB he hprev hc => exact ⟨_, he, hc, rfl, hprev⟩

private lemma bipReach_inl_witness {α β ι : Type} {w : ℕ}
    {l : ι → α} {r : ι → β} {c : ι → Fin w} {a b : Fin w} {s : Finset ι} {u x : α}
    (h : BipReach l r c a b s u (Sum.inl x)) :
    x = u ∨ ∃ e ∈ s, c e = a ∧ l e = x ∧
      BipReach l r c a b s u (Sum.inr (r e)) := by
  cases h with
  | base => exact Or.inl rfl
  | stepA he hprev hc => exact Or.inr ⟨_, he, hc, rfl, hprev⟩

private theorem bip_edge_color {α β ι : Type} [DecidableEq α] [DecidableEq β]
    (l : ι → α) (r : ι → β) (w : ℕ) (hw : 0 < w) (E : Finset ι)
    (hl : ∀ x, (E.filter fun e => l e = x).card ≤ w)
    (hr : ∀ y, (E.filter fun e => r e = y).card ≤ w) :
    ∃ c : ι → Fin w,
      (∀ e1 ∈ E, ∀ e2 ∈ E, e1 ≠ e2 → l e1 = l e2 → c e1 ≠ c e2) ∧
      (∀ e1 ∈ E, ∀ e2 ∈ E, e1 ≠ e2 → r e1 = r e2 → c e1 ≠ c e2) := by
  classical
  induction E using Finset.induction_on with
  | empty =>
      refine ⟨fun _ => ⟨0, hw⟩, ?_, ?_⟩ <;> simp
  | insert e0 s he0 ih =>
      have hl_s : ∀ x, (s.filter fun e => l e = x).card ≤ w := by
        intro x
        exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert e0 s))) (hl x)
      have hr_s : ∀ y, (s.filter fun e => r e = y).card ≤ w := by
        intro y
        exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert e0 s))) (hr y)
      obtain ⟨c, hcL, hcR⟩ := ih hl_s hr_s
      let u := l e0
      let v := r e0
      let usedL : Finset (Fin w) := (s.filter fun e => l e = u).image c
      let usedR : Finset (Fin w) := (s.filter fun e => r e = v).image c
      have hdegU : (s.filter fun e => l e = u).card < w := by
        have h := hl u
        have hf : (insert e0 s).filter (fun e => l e = u) =
            insert e0 (s.filter fun e => l e = u) := by
          ext e
          by_cases he : e = e0
          · subst e; simp [u]
          · simp [Finset.mem_filter, Finset.mem_insert, he]
        rw [hf] at h
        have hnot : e0 ∉ s.filter (fun e => l e = u) := by simp [he0]
        rw [Finset.card_insert_of_notMem hnot] at h
        omega
      have hdegV : (s.filter fun e => r e = v).card < w := by
        have h := hr v
        have hf : (insert e0 s).filter (fun e => r e = v) =
            insert e0 (s.filter fun e => r e = v) := by
          ext e
          by_cases he : e = e0
          · subst e; simp [v]
          · simp [Finset.mem_filter, Finset.mem_insert, he]
        rw [hf] at h
        have hnot : e0 ∉ s.filter (fun e => r e = v) := by simp [he0]
        rw [Finset.card_insert_of_notMem hnot] at h
        omega
      have hcardU : usedL.card < (Finset.univ : Finset (Fin w)).card := by
        have hle : usedL.card ≤ (s.filter fun e => l e = u).card := Finset.card_image_le
        have hc : (Finset.univ : Finset (Fin w)).card = w := Fintype.card_fin w
        omega
      have hcardR : usedR.card < (Finset.univ : Finset (Fin w)).card := by
        have hle : usedR.card ≤ (s.filter fun e => r e = v).card := Finset.card_image_le
        have hc : (Finset.univ : Finset (Fin w)).card = w := Fintype.card_fin w
        omega
      obtain ⟨a, _, haU⟩ := Finset.exists_mem_notMem_of_card_lt_card hcardU
      obtain ⟨b0, _, hbR0⟩ := Finset.exists_mem_notMem_of_card_lt_card hcardR
      by_cases hcommon : ∃ x : Fin w, x ∉ usedL ∧ x ∉ usedR
      · obtain ⟨col, hcU, hcV⟩ := hcommon
        let cnew : ι → Fin w := fun e => if e = e0 then col else c e
        have hnotL : ∀ e ∈ s, l e = u → c e ≠ col := by
          intro e hes hlu hceq
          apply hcU
          rw [← hceq]
          exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨hes, hlu⟩, rfl⟩
        have hnotR : ∀ e ∈ s, r e = v → c e ≠ col := by
          intro e hes hrv hceq
          apply hcV
          rw [← hceq]
          exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨hes, hrv⟩, rfl⟩
        refine ⟨cnew, ?_, ?_⟩
        · intro e1 he1 e2 he2 hne hlu
          rw [Finset.mem_insert] at he1 he2
          rcases he1 with he1e | he1s <;> rcases he2 with he2e | he2s
          · exact False.elim (hne (he1e.trans he2e.symm))
          · dsimp [cnew]
            rw [if_pos he1e, if_neg (fun h : e2 = e0 => he0 (h ▸ he2s))]
            have hlu2 : l e2 = u := by simpa [u, he1e] using hlu.symm
            exact (hnotL e2 he2s hlu2).symm
          · dsimp [cnew]
            rw [if_neg (fun h : e1 = e0 => he0 (h ▸ he1s)), if_pos he2e]
            have hlu2 : l e1 = u := by simpa [u, he2e] using hlu
            exact hnotL e1 he1s hlu2
          · dsimp [cnew]
            rw [if_neg (fun h : e1 = e0 => he0 (h ▸ he1s)),
              if_neg (fun h : e2 = e0 => he0 (h ▸ he2s))]
            exact hcL e1 he1s e2 he2s hne hlu
        · intro e1 he1 e2 he2 hne hrv
          rw [Finset.mem_insert] at he1 he2
          rcases he1 with he1e | he1s <;> rcases he2 with he2e | he2s
          · exact False.elim (hne (he1e.trans he2e.symm))
          · dsimp [cnew]
            rw [if_pos he1e, if_neg (fun h : e2 = e0 => he0 (h ▸ he2s))]
            have hrv2 : r e2 = v := by simpa [v, he1e] using hrv.symm
            exact (hnotR e2 he2s hrv2).symm
          · dsimp [cnew]
            rw [if_neg (fun h : e1 = e0 => he0 (h ▸ he1s)), if_pos he2e]
            have hrv2 : r e1 = v := by simpa [v, he2e] using hrv
            exact hnotR e1 he1s hrv2
          · dsimp [cnew]
            rw [if_neg (fun h : e1 = e0 => he0 (h ▸ he1s)),
              if_neg (fun h : e2 = e0 => he0 (h ▸ he2s))]
            exact hcR e1 he1s e2 he2s hne hrv
      · have hneq : ∀ x : Fin w, x ∉ usedL → x ∈ usedR := by
          intro x hxU; by_contra hxR; exact hcommon ⟨x,hxU,hxR⟩
        have hneq2 : ∀ x : Fin w, x ∉ usedR → x ∈ usedL := by
          intro x hxR; by_contra hxU; exact hcommon ⟨x,hxU,hxR⟩
        have haR : a ∈ usedR := hneq a haU
        have hbU : b0 ∈ usedL := hneq2 b0 hbR0
        have hab : a ≠ b0 := by intro h; apply hbR0; rw [←h]; exact haR
        have hnv : ¬ BipReach l r c a b0 s u (Sum.inr v) := by
          intro hrch
          obtain ⟨e, hes, hce, hrv, _⟩ := bipReach_inr_witness hrch
          apply hbR0
          rw [← hce]
          exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨hes, hrv⟩, rfl⟩
        let Sw : ι → Prop := fun e => e ∈ s ∧
          ((c e = b0 ∧ BipReach l r c a b0 s u (Sum.inl (l e))) ∨
           (c e = a ∧ BipReach l r c a b0 s u (Sum.inr (r e))))
        let τ : Fin w ≃ Fin w := Equiv.swap a b0
        let csw : ι → Fin w := fun e => if Sw e then τ (c e) else c e
        have hsw_b : ∀ e ∈ s, c e = b0 →
            BipReach l r c a b0 s u (Sum.inl (l e)) → Sw e := by
          intro e hes hce hr; exact ⟨hes, Or.inl ⟨hce, hr⟩⟩
        have hsw_a : ∀ e ∈ s, c e = a →
            BipReach l r c a b0 s u (Sum.inr (r e)) → Sw e := by
          intro e hes hce hr; exact ⟨hes, Or.inr ⟨hce, hr⟩⟩
        have hreachB : ∀ e ∈ s, c e = b0 →
            BipReach l r c a b0 s u (Sum.inl (l e)) →
            BipReach l r c a b0 s u (Sum.inr (r e)) := by
          intro e hes hce hr; exact BipReach.stepB hes hr hce
        have hreachA : ∀ e ∈ s, c e = a →
            BipReach l r c a b0 s u (Sum.inr (r e)) →
            BipReach l r c a b0 s u (Sum.inl (l e)) := by
          intro e hes hce hr; exact BipReach.stepA hes hr hce
        have hallL : ∀ x, BipReach l r c a b0 s u (Sum.inl x) →
            ∀ e ∈ s, l e = x → (c e = a ∨ c e = b0) → Sw e := by
          intro x hx e hes hlx hcol
          rcases hcol with hca | hcb
          · obtain hxu | ⟨e0', he0s, hce0a, hl0, hre0⟩ := bipReach_inl_witness hx
            · exfalso; apply haU; rw [← hca]
              have hlu' : l e = u := hlx.trans hxu
              exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨hes, hlu'⟩, rfl⟩
            · have heq : e = e0' := by
                by_contra hne
                exact hcL e hes e0' he0s hne (hlx.trans hl0.symm) (hca.trans hce0a.symm)
              subst e
              exact hsw_a e0' he0s hce0a hre0
          · exact hsw_b e hes hcb (by rw [hlx]; exact hx)
        have hallR : ∀ y, BipReach l r c a b0 s u (Sum.inr y) →
            ∀ e ∈ s, r e = y → (c e = a ∨ c e = b0) → Sw e := by
          intro y hy e hes hry hcol
          obtain ⟨e0', he0s, hce0b, hre0, hleft0⟩ := bipReach_inr_witness hy
          rcases hcol with hca | hcb
          · exact hsw_a e hes hca (by rw [hry]; exact hy)
          · have heq : e = e0' := by
              by_contra hne
              exact hcR e hes e0' he0s hne (hry.trans hre0.symm) (hcb.trans hce0b.symm)
            subst e
            exact hsw_b e0' he0s hce0b hleft0
        have hτinj : Function.Injective τ := τ.injective
        have hτa : τ a = b0 := Equiv.swap_apply_left a b0
        have hτb : τ b0 = a := Equiv.swap_apply_right a b0
        have hproper : ∀ e1 ∈ s, ∀ e2 ∈ s, e1 ≠ e2 → l e1 = l e2 → csw e1 ≠ csw e2 := by
          intro e1 he1 e2 he2 hne hlu
          by_cases hs1 : Sw e1
          · have hLreach : BipReach l r c a b0 s u (Sum.inl (l e1)) := by
              rcases hs1 with ⟨_, hb | ha⟩
              · exact hb.2
              · exact hreachA e1 he1 ha.1 ha.2
            by_cases hcol2 : c e2 = a ∨ c e2 = b0
            · have hs2 : Sw e2 := hallL (l e1) hLreach e2 he2 hlu.symm hcol2
              have hcc := hcL e1 he1 e2 he2 hne hlu
              dsimp [csw]
              rw [if_pos hs1, if_pos hs2]
              exact hτinj.ne hcc
            · have hnotsw2 : ¬ Sw e2 := by
                intro h2; rcases h2 with ⟨_, hb | ha⟩
                · exact hcol2 (Or.inr hb.1)
                · exact hcol2 (Or.inl ha.1)
              dsimp [csw]
              rw [if_pos hs1, if_neg hnotsw2]
              rcases hs1 with ⟨_, hb1 | ha1⟩
              · rw [hb1.1, hτb]
                intro heq; apply hcol2; exact Or.inl heq.symm
              · rw [ha1.1, hτa]
                intro heq; apply hcol2; exact Or.inr heq.symm
          · by_cases hs2 : Sw e2
            · have hLreach : BipReach l r c a b0 s u (Sum.inl (l e2)) := by
                rcases hs2 with ⟨_, hb | ha⟩
                · exact hb.2
                · exact hreachA e2 he2 ha.1 ha.2
              have hnotcol1 : ¬(c e1 = a ∨ c e1 = b0) := by
                intro hcol1
                have hs1' : Sw e1 := hallL (l e2) hLreach e1 he1 hlu hcol1
                exact hs1 hs1'
              dsimp [csw]
              rw [if_neg hs1, if_pos hs2]
              rcases hs2 with ⟨_, hb2 | ha2⟩
              · rw [hb2.1, hτb]
                intro heq; apply hnotcol1; exact Or.inl heq
              · rw [ha2.1, hτa]
                intro heq; apply hnotcol1; exact Or.inr heq
            · dsimp [csw]
              rw [if_neg hs1, if_neg hs2]
              exact hcL e1 he1 e2 he2 hne hlu
        have hproperR : ∀ e1 ∈ s, ∀ e2 ∈ s, e1 ≠ e2 → r e1 = r e2 → csw e1 ≠ csw e2 := by
          intro e1 he1 e2 he2 hne hrv
          by_cases hs1 : Sw e1
          · have hRreach : BipReach l r c a b0 s u (Sum.inr (r e1)) := by
              rcases hs1 with ⟨_, hb | ha⟩
              · exact hreachB e1 he1 hb.1 hb.2
              · exact ha.2
            by_cases hcol2 : c e2 = a ∨ c e2 = b0
            · have hs2 : Sw e2 := hallR (r e1) hRreach e2 he2 hrv.symm hcol2
              have hcc := hcR e1 he1 e2 he2 hne hrv
              dsimp [csw]
              rw [if_pos hs1, if_pos hs2]
              exact hτinj.ne hcc
            · have hnotsw2 : ¬ Sw e2 := by
                intro h2; rcases h2 with ⟨_, hb | ha⟩
                · exact hcol2 (Or.inr hb.1)
                · exact hcol2 (Or.inl ha.1)
              dsimp [csw]
              rw [if_pos hs1, if_neg hnotsw2]
              rcases hs1 with ⟨_, hb1 | ha1⟩
              · rw [hb1.1, hτb]
                intro heq; apply hcol2; exact Or.inl heq.symm
              · rw [ha1.1, hτa]
                intro heq; apply hcol2; exact Or.inr heq.symm
          · by_cases hs2 : Sw e2
            · have hRreach : BipReach l r c a b0 s u (Sum.inr (r e2)) := by
                rcases hs2 with ⟨_, hb | ha⟩
                · exact hreachB e2 he2 hb.1 hb.2
                · exact ha.2
              have hnotcol1 : ¬(c e1 = a ∨ c e1 = b0) := by
                intro hcol1
                have hs1' : Sw e1 := hallR (r e2) hRreach e1 he1 hrv hcol1
                exact hs1 hs1'
              dsimp [csw]
              rw [if_neg hs1, if_pos hs2]
              rcases hs2 with ⟨_, hb2 | ha2⟩
              · rw [hb2.1, hτb]
                intro heq; apply hnotcol1; exact Or.inl heq
              · rw [ha2.1, hτa]
                intro heq; apply hnotcol1; exact Or.inr heq
            · dsimp [csw]
              rw [if_neg hs1, if_neg hs2]
              exact hcR e1 he1 e2 he2 hne hrv
        let cnew : ι → Fin w := fun e => if e = e0 then b0 else csw e
        have hsw_not_b0_L : ∀ e ∈ s, l e = u → csw e ≠ b0 := by
          intro e hes hlu
          by_cases hcol : c e = a ∨ c e = b0
          · rcases hcol with hca | hcb
            · exfalso; apply haU; rw [← hca]
              exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨hes, hlu⟩, rfl⟩
            · have hsw : Sw e := hsw_b e hes hcb (by rw [hlu]; exact BipReach.base)
              dsimp [csw]; rw [if_pos hsw]
              have hτb : τ b0 = a := Equiv.swap_apply_right a b0
              rw [hcb, hτb]
              exact hab
          · have hnotsw : ¬ Sw e := by
              intro hsw; rcases hsw with ⟨_, hb | ha⟩
              · exact hcol (Or.inr hb.1)
              · exact hcol (Or.inl ha.1)
            dsimp [csw]; rw [if_neg hnotsw]
            intro hce; exact hcol (Or.inr hce)
        have hsw_not_b0_R : ∀ e ∈ s, r e = v → csw e ≠ b0 := by
          intro e hes hrv
          have hnotsw : ¬ Sw e := by
            intro hsw; rcases hsw with ⟨_, hb | ha⟩
            · have hrb := hreachB e hes hb.1 hb.2
              rw [hrv] at hrb; exact hnv hrb
            · have hrb : BipReach l r c a b0 s u (Sum.inr v) := by rw [← hrv]; exact ha.2
              exact hnv hrb
          dsimp [csw]; rw [if_neg hnotsw]
          intro hce; apply hbR0; rw [← hce]
          exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨hes, hrv⟩, rfl⟩
        refine ⟨cnew, ?_, ?_⟩
        · intro e1 he1 e2 he2 hne hlu
          rw [Finset.mem_insert] at he1 he2
          rcases he1 with he1e | he1s <;> rcases he2 with he2e | he2s
          · exact False.elim (hne (he1e.trans he2e.symm))
          · dsimp [cnew]
            rw [if_pos he1e, if_neg (fun h : e2 = e0 => he0 (h ▸ he2s))]
            have hlu2 : l e2 = u := by simpa [u, he1e] using hlu.symm
            exact (hsw_not_b0_L e2 he2s hlu2).symm
          · dsimp [cnew]
            rw [if_neg (fun h : e1 = e0 => he0 (h ▸ he1s)), if_pos he2e]
            have hlu2 : l e1 = u := by simpa [u, he2e] using hlu
            exact hsw_not_b0_L e1 he1s hlu2
          · dsimp [cnew]
            rw [if_neg (fun h : e1 = e0 => he0 (h ▸ he1s)),
              if_neg (fun h : e2 = e0 => he0 (h ▸ he2s))]
            exact hproper e1 he1s e2 he2s hne hlu
        · intro e1 he1 e2 he2 hne hrv
          rw [Finset.mem_insert] at he1 he2
          rcases he1 with he1e | he1s <;> rcases he2 with he2e | he2s
          · exact False.elim (hne (he1e.trans he2e.symm))
          · dsimp [cnew]
            rw [if_pos he1e, if_neg (fun h : e2 = e0 => he0 (h ▸ he2s))]
            have hrv2 : r e2 = v := by simpa [v, he1e] using hrv.symm
            exact (hsw_not_b0_R e2 he2s hrv2).symm
          · dsimp [cnew]
            rw [if_neg (fun h : e1 = e0 => he0 (h ▸ he1s)), if_pos he2e]
            have hrv2 : r e1 = v := by simpa [v, he2e] using hrv
            exact hsw_not_b0_R e1 he1s hrv2
          · dsimp [cnew]
            rw [if_neg (fun h : e1 = e0 => he0 (h ▸ he1s)),
              if_neg (fun h : e2 = e0 => he0 (h ▸ he2s))]
            exact hproperR e1 he1s e2 he2s hne hrv
private lemma block_balanced {w : ℕ} (hw : 0 < w) {k : ℕ} {col : ℕ → Fin w}
    (hcol : ∀ t1 < k, ∀ t2 < k, t1 ≠ t2 → t1 / w = t2 / w → col t1 ≠ col t2) :
    ∀ b ≤ k, ∀ j1 j2 : Fin w,
      ((Finset.range b).filter fun t => col t = j1).card ≤
      ((Finset.range b).filter fun t => col t = j2).card + 1 := by
  have hformula : ∀ b ≤ k, ∀ j : Fin w,
      ((Finset.range b).filter fun t => col t = j).card =
        b / w + if j ∈ (Finset.Ico ((b / w) * w) b).image col then 1 else 0 := by
    intro b hb
    induction b with
    | zero =>
        intro j; simp
    | succ y ihy =>
        have hyk : y < k := by omega
        have hstep := ihy (by omega)
        have hmodlt : y % w < w := Nat.mod_lt y hw
        have hy_eq : y = y / w * w + y % w := by
          have := Nat.div_add_mod y w
          rw [Nat.mul_comm] at this
          exact this.symm
        have hqw : y / w * w ≤ y := by omega
        have hincol : ∀ {t1 t2}, t1 ∈ Finset.Ico (y / w * w) y →
            t2 ∈ Finset.Ico (y / w * w) y → col t1 = col t2 → t1 = t2 := by
          intro t1 t2 ht1 ht2 hceq
          rw [Finset.mem_Ico] at ht1 ht2
          have ht1k : t1 < k := by omega
          have ht2k : t2 < k := by omega
          have hupper1 : t1 < (y / w + 1) * w := by rw [Nat.add_mul, one_mul]; omega
          have hupper2 : t2 < (y / w + 1) * w := by rw [Nat.add_mul, one_mul]; omega
          have hdiv1 : t1 / w = y / w := Nat.div_eq_of_lt_le ht1.1 hupper1
          have hdiv2 : t2 / w = y / w := Nat.div_eq_of_lt_le ht2.1 hupper2
          by_contra hne
          exact hcol t1 ht1k t2 ht2k hne (hdiv1.trans hdiv2.symm) hceq
        intro j
        have hnewformula : ((Finset.range (y + 1)).filter fun t => col t = j).card =
            ((Finset.range y).filter fun t => col t = j).card + if col y = j then 1 else 0 := by
          rw [Finset.range_add_one, Finset.filter_insert]
          by_cases hcj : col y = j
          · rw [if_pos hcj, if_pos hcj, Finset.card_insert_of_notMem]
            simp
          · rw [if_neg hcj, if_neg hcj, add_zero]
        by_cases hcl : y % w + 1 < w
        · have hdiv_succ : (y + 1) / w = y / w := by
            have hy1 : y + 1 = y / w * w + (y % w + 1) := by omega
            rw [hy1, Nat.add_comm (y / w * w) (y % w + 1), Nat.mul_comm (y / w) w]
            rw [Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt hcl, zero_add]
          have hIco_succ : Finset.Ico (y / w * w) (y + 1) =
              insert y (Finset.Ico (y / w * w) y) := by
            ext t; simp [Finset.mem_Ico]; omega
          rw [hnewformula, hdiv_succ, hstep j, hIco_succ, Finset.image_insert]
          have hcnot : ∀ t ∈ Finset.Ico (y / w * w) y, col t ≠ col y := by
            intro t ht hceq
            have htlt : t < y := (Finset.mem_Ico.mp ht).2
            have htk : t < k := by omega
            have hupper : t < (y / w + 1) * w := by rw [Nat.add_mul, one_mul]; omega
            have htdiv : t / w = y / w := Nat.div_eq_of_lt_le (Finset.mem_Ico.mp ht).1 hupper
            exact hcol t htk y hyk (by omega) htdiv hceq
          by_cases hcj : col y = j
          · have hjnot : j ∉ (Finset.Ico (y / w * w) y).image col := by
              intro hj; rw [Finset.mem_image] at hj
              obtain ⟨t, ht, hct⟩ := hj
              exact hcnot t ht (hct.trans hcj.symm)
            rw [if_pos hcj, if_neg hjnot, if_pos (by simp [hcj])]
          · rw [if_neg hcj]
            have hmem_insert : j ∈ insert (col y) ((Finset.Ico (y / w * w) y).image col) ↔
                j ∈ (Finset.Ico (y / w * w) y).image col := by
              constructor
              · intro h; rcases Finset.mem_insert.mp h with hcol | h
                · exact False.elim (hcj hcol.symm)
                · exact h
              · intro h; exact Finset.mem_insert_of_mem h
            rw [if_congr hmem_insert rfl rfl]
            omega
        · have hlast : y % w + 1 = w := by omega
          have hdiv_succ : (y + 1) / w = y / w + 1 := by
            have hy1' : y + 1 = (y / w + 1) * w := by rw [Nat.add_mul, one_mul]; omega
            rw [hy1']; exact Nat.mul_div_cancel (y / w + 1) hw
          have hIco_new_empty : Finset.Ico ((y / w + 1) * w) (y + 1) = ∅ := by
            have hlower : (y / w + 1) * w = y + 1 := by rw [Nat.add_mul, one_mul]; omega
            rw [hlower]; simp
          have hIco_succ : Finset.Ico (y / w * w) (y + 1) =
              insert y (Finset.Ico (y / w * w) y) := by
            ext t; simp [Finset.mem_Ico]; omega
          have hcardOld : ((Finset.Ico (y / w * w) y).image col).card = w - 1 := by
            rw [Finset.card_image_of_injOn]
            · have hIcoCard : (Finset.Ico (y / w * w) y).card = w - 1 := by
                simp; omega
              exact hIcoCard
            · intro t1 ht1 t2 ht2
              exact hincol ht1 ht2
          have hcardNew : ((Finset.Ico (y / w * w) (y + 1)).image col).card = w := by
            rw [hIco_succ, Finset.image_insert, Finset.card_insert_of_notMem]
            · rw [hcardOld]; omega
            · intro hmem; rw [Finset.mem_image] at hmem
              obtain ⟨t, ht, hct⟩ := hmem
              have htlt : t < y := (Finset.mem_Ico.mp ht).2
              have htk : t < k := by omega
              have hupper : t < (y / w + 1) * w := by rw [Nat.add_mul, one_mul]; omega
              have htdiv : t / w = y / w := Nat.div_eq_of_lt_le (Finset.mem_Ico.mp ht).1 hupper
              exact hcol t htk y hyk (by omega) htdiv hct
          have hImageUniv : (Finset.Ico (y / w * w) (y + 1)).image col = Finset.univ := by
            apply Finset.eq_of_subset_of_card_le
            · intro j hj; simp
            · rw [hcardNew]; simp
          have hy_notin_old : col y ∉ (Finset.Ico (y / w * w) y).image col := by
            intro hmem; rw [Finset.mem_image] at hmem
            obtain ⟨t, ht, hct⟩ := hmem
            have htlt : t < y := (Finset.mem_Ico.mp ht).2
            have htk : t < k := by omega
            have hupper : t < (y / w + 1) * w := by rw [Nat.add_mul, one_mul]; omega
            have htdiv : t / w = y / w := Nat.div_eq_of_lt_le (Finset.mem_Ico.mp ht).1 hupper
            exact hcol t htk y hyk (by omega) htdiv hct
          rw [hnewformula, hdiv_succ, hIco_new_empty, Finset.image_empty, hstep j]
          simp only [Finset.notMem_empty, if_false, add_zero]
          have hmemOldOr : j = col y ∨ j ∈ (Finset.Ico (y / w * w) y).image col := by
            have : j ∈ insert (col y) ((Finset.Ico (y / w * w) y).image col) := by
              rw [hIco_succ, Finset.image_insert] at hImageUniv
              rw [hImageUniv]; simp
            exact Finset.mem_insert.mp this
          by_cases hcj : col y = j
          · have hjnot : j ∉ (Finset.Ico (y / w * w) y).image col := by
              rw [← hcj]; exact hy_notin_old
            rw [if_neg hjnot, if_pos hcj]
          · have hjmem : j ∈ (Finset.Ico (y / w * w) y).image col := by
              rcases hmemOldOr with h | h
              · exact False.elim (hcj h.symm)
              · exact h
            rw [if_pos hjmem, if_neg hcj]
  intro b hb j1 j2
  have h1 := hformula b hb j1
  have h2 := hformula b hb j2
  rw [h1, h2]
  split_ifs <;> omega
private lemma extend_balanced (A B : Finset ℕ) (k : ℕ) (g : ℕ → ℕ)
    (hk : 0 < k) (hB : B.Nonempty) (hkB : k ≤ A.card * B.card)
    (hgmem : ∀ t < k, g t ∈ A)
    (hgbal : ∀ x ∈ A, ∀ y ∈ A,
      ((Finset.range k).filter fun t => g t = x).card ≤
      ((Finset.range k).filter fun t => g t = y).card + 1) :
    ∃ h : ℕ → ℕ,
      (∀ t < k, h t ∈ B) ∧
      Set.InjOn (fun t => (g t, h t)) (Set.Iio k) ∧
      (∀ b ≤ k, ∀ x ∈ B, ∀ y ∈ B,
        ((Finset.range b).filter fun t => h t = x).card ≤
        ((Finset.range b).filter fun t => h t = y).card + 1) := by
  classical
  let w := B.card
  have hw : 0 < w := Finset.card_pos.mpr hB
  let eB : Fin w ≃ B := (Finset.equivFin B).symm
  let enumB : Fin w → ℕ := fun j => (eB j).1
  have enumB_mem : ∀ j : Fin w, enumB j ∈ B := fun j => (eB j).2
  have enumB_inj : Function.Injective enumB := by
    intro j1 j2 h
    apply eB.injective
    exact Subtype.ext h
  have hsum : (∑ x ∈ A, ((Finset.range k).filter fun t => g t = x).card) = k := by
    rw [← Finset.card_eq_sum_card_fiberwise (s := Finset.range k) (t := A) (f := g)]
    · simp
    · intro t ht; exact hgmem t (Finset.mem_range.mp ht)
  have hleftdeg : ∀ x : ℕ, ((Finset.range k).filter fun t => g t = x).card ≤ w := by
    intro x
    by_cases hx : x ∈ A
    · by_contra hnot
      have hxgt : w < ((Finset.range k).filter fun t => g t = x).card := by omega
      have hall : ∀ y ∈ A, w ≤ ((Finset.range k).filter fun t => g t = y).card := by
        intro y hy
        have hb := hgbal x hx y hy
        omega
      have herase : ((A.erase x).card) * w ≤
          ∑ y ∈ A.erase x, ((Finset.range k).filter fun t => g t = y).card := by
        calc ((A.erase x).card) * w = ∑ y ∈ A.erase x, w := by
              simp [Finset.sum_const, Nat.nsmul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum fun y hy => hall y (Finset.mem_of_mem_erase hy)
      have hAcard : A.card = (A.erase x).card + 1 := by
        have hc := Finset.card_erase_of_mem hx
        have hpos : 0 < A.card := Finset.card_pos.mpr ⟨x, hx⟩
        omega
      have hsplit : (∑ y ∈ A, ((Finset.range k).filter fun t => g t = y).card) =
          (((Finset.range k).filter fun t => g t = x).card) +
            ∑ y ∈ A.erase x, ((Finset.range k).filter fun t => g t = y).card := by
        conv_lhs => rw [← Finset.insert_erase hx]
        rw [Finset.sum_insert (Finset.notMem_erase x A)]
      have hAexp : A.card * w + 1 = (A.erase x).card * w + w + 1 := by
        rw [hAcard, Nat.add_mul, one_mul]
      have hxge : w + 1 ≤ ((Finset.range k).filter fun t => g t = x).card := by omega
      have hbig : A.card * w + 1 ≤ k := by
        calc A.card * w + 1 = (A.erase x).card * w + w + 1 := hAexp
          _ ≤ (∑ y ∈ A.erase x, ((Finset.range k).filter fun t => g t = y).card) +
              ((Finset.range k).filter fun t => g t = x).card := by omega
          _ = ∑ y ∈ A, ((Finset.range k).filter fun t => g t = y).card := by rw [hsplit]; omega
          _ = k := hsum
      have hkB' : k ≤ A.card * w := by simpa [w] using hkB
      omega
    · have hemp : ((Finset.range k).filter fun t => g t = x) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_range] at ht
        exact hx (ht.2 ▸ hgmem t ht.1)
      simp [hemp]
  have hrightdeg : ∀ y : ℕ, ((Finset.range k).filter fun t => t / w = y).card ≤ w := by
    intro y
    let s := (Finset.range k).filter fun t => t / w = y
    have hinj : Set.InjOn (fun t : ℕ => t % w) (s : Set ℕ) := by
      intro t1 ht1 t2 ht2 hmod
      simp only [s, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht1 ht2
      have h1 : w * (t1 / w) + t1 % w = t1 := Nat.div_add_mod t1 w
      have h2 : w * (t2 / w) + t2 % w = t2 := Nat.div_add_mod t2 w
      rw [ht1.2] at h1; rw [ht2.2] at h2
      change t1 % w = t2 % w at hmod
      rw [hmod] at h1
      exact h1.symm.trans h2
    have himg : (s.image fun t : ℕ => t % w).card = s.card := Finset.card_image_of_injOn hinj
    have hsub : (s.image fun t : ℕ => t % w) ⊆ Finset.range w := by
      intro z hz; rw [Finset.mem_image] at hz; obtain ⟨t, _, rfl⟩ := hz
      exact Finset.mem_range.mpr (Nat.mod_lt t hw)
    have hle := Finset.card_le_card hsub
    simp only [Finset.card_range] at hle
    rw [himg] at hle
    exact hle
  obtain ⟨col, hcolL, hcolR⟩ := bip_edge_color g (fun t : ℕ => t / w) w hw (Finset.range k) hleftdeg hrightdeg
  let h : ℕ → ℕ := fun t => if ht : t < k then enumB (col t) else 0
  have hheq : ∀ t < k, h t = enumB (col t) := by intro t ht; simp [h, ht]
  refine ⟨h, ?_, ?_, ?_⟩
  · intro t ht; rw [hheq t ht]; exact enumB_mem (col t)
  · intro t1 ht1 t2 ht2 heq
    simp only [Set.mem_Iio] at ht1 ht2
    have hg1 : g t1 = g t2 := congrArg Prod.fst heq
    have hh1 : h t1 = h t2 := congrArg Prod.snd heq
    rw [hheq t1 ht1, hheq t2 ht2] at hh1
    have hc1 : col t1 = col t2 := enumB_inj hh1
    by_contra hne
    exact hcolL t1 (Finset.mem_range.mpr ht1) t2 (Finset.mem_range.mpr ht2) hne hg1 hc1
  · intro b hb x hx y hy
    let jx : Fin w := eB.symm ⟨x, hx⟩
    let jy : Fin w := eB.symm ⟨y, hy⟩
    have hjx : enumB jx = x := by
      dsimp [enumB, jx, eB]; simp
    have hjy : enumB jy = y := by
      dsimp [enumB, jy, eB]; simp
    have hfilter : ∀ z ∈ B, ∀ jz : Fin w, enumB jz = z →
        ((Finset.range b).filter fun t => h t = z) =
        ((Finset.range b).filter fun t => col t = jz) := by
      intro z hz jz hjz
      ext t
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨htb, htz⟩
        have htk : t < k := by omega
        refine ⟨htb, ?_⟩
        have h1 : enumB (col t) = enumB jz := by rw [← hheq t htk, htz, hjz]
        exact enumB_inj h1
      · rintro ⟨htb, hct⟩
        have htk : t < k := by omega
        refine ⟨htb, ?_⟩
        rw [hheq t htk, hct, hjz]
    rw [hfilter x hx jx hjx, hfilter y hy jy hjy]
    exact block_balanced hw (k := k) (col := col)
      (fun t1 ht1 t2 ht2 hne hdiv =>
        hcolR t1 (Finset.mem_range.mpr ht1) t2 (Finset.mem_range.mpr ht2) hne hdiv)
      b hb jx jy
private def SchedGood (A : ℕ → Finset ℕ) (k n : ℕ) (f : ℕ → ℕ → ℕ) : Prop :=
  (∀ t < k, ∀ i ≤ n, f t i ∈ A i) ∧
  (∀ i < n, Set.InjOn (fun t => (f t i, f t (i + 1))) (Set.Iio k)) ∧
  (∀ b ≤ k, ∀ i ≤ n, ∀ x ∈ A i, ∀ y ∈ A i,
    ((Finset.range b).filter fun t => f t i = x).card ≤
    ((Finset.range b).filter fun t => f t i = y).card + 1)

private lemma schedule_prefix (A : ℕ → Finset ℕ) (k : ℕ) (hk : 0 < k) :
    ∀ n, (∀ i ≤ n, (A i).Nonempty) →
      (∀ i < n, k ≤ (A i).card * (A (i + 1)).card) →
      ∃ f : ℕ → ℕ → ℕ, SchedGood A k n f := by
  intro n
  induction n with
  | zero =>
      intro hNon hProd
      have hB0 : (A 0).Nonempty := hNon 0 le_rfl
      have hkB : k ≤ ((Finset.range k).card * (A 0).card) := by
        rw [Finset.card_range]
        have hcard : 0 < (A 0).card := Finset.card_pos.mpr hB0
        nlinarith
      have hgmem : ∀ t < k, t ∈ Finset.range k := by
        intro t ht; exact Finset.mem_range.mpr ht
      have hgbal : ∀ x ∈ Finset.range k, ∀ y ∈ Finset.range k,
          ((Finset.range k).filter fun t => id t = x).card ≤
          ((Finset.range k).filter fun t => id t = y).card + 1 := by
        intro x hx y hy
        rw [Finset.mem_range] at hx hy
        have hxcard : ((Finset.range k).filter fun t => id t = x).card = 1 := by
          have hf : ((Finset.range k).filter fun t => id t = x) = {x} := by
            ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, id]
            constructor
            · intro h; exact h.2
            · intro h; subst t; exact ⟨hx, rfl⟩
          rw [hf]; simp
        have hycard : ((Finset.range k).filter fun t => id t = y).card = 1 := by
          have hf : ((Finset.range k).filter fun t => id t = y) = {y} := by
            ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, id]
            constructor
            · intro h; exact h.2
            · intro h; subst t; exact ⟨hy, rfl⟩
          rw [hf]; simp
        rw [hxcard, hycard]
        omega
      obtain ⟨h, hmem, _, hbal⟩ := extend_balanced (Finset.range k) (A 0) k id hk hB0 hkB hgmem hgbal
      let f : ℕ → ℕ → ℕ := fun t i => if i = 0 then h t else 0
      refine ⟨f, ?_, ?_, ?_⟩
      · intro t ht i hi
        have hi0 : i = 0 := by omega
        subst i
        simpa [f] using hmem t ht
      · intro i hi
        omega
      · intro b hb i hi x hx y hy
        have hi0 : i = 0 := by omega
        subst i
        simpa [f] using hbal b hb x hx y hy
  | succ n ih =>
      intro hNon hProd
      have hNonn : ∀ i ≤ n, (A i).Nonempty := fun i hi => hNon i (by omega)
      have hProdn : ∀ i < n, k ≤ (A i).card * (A (i + 1)).card :=
        fun i hi => hProd i (by omega)
      obtain ⟨f, hgood⟩ := ih hNonn hProdn
      have hB : (A (n + 1)).Nonempty := hNon (n + 1) le_rfl
      have hprod : k ≤ (A n).card * (A (n + 1)).card := hProd n (Nat.lt_succ_self n)
      have hgmem : ∀ t < k, f t n ∈ A n := by
        intro t ht; exact hgood.1 t ht n le_rfl
      have hgbal : ∀ x ∈ A n, ∀ y ∈ A n,
          ((Finset.range k).filter fun t => f t n = x).card ≤
          ((Finset.range k).filter fun t => f t n = y).card + 1 :=
        fun x hx y hy => hgood.2.2 k le_rfl n le_rfl x hx y hy
      obtain ⟨h, hmem, hpair, hbal⟩ :=
        extend_balanced (A n) (A (n + 1)) k (fun t => f t n) hk hB hprod hgmem hgbal
      let fnew : ℕ → ℕ → ℕ := fun t i => if i = n + 1 then h t else f t i
      refine ⟨fnew, ?_, ?_, ?_⟩
      · intro t ht i hi
        by_cases hi1 : i = n + 1
        · subst i; simpa [fnew] using hmem t ht
        · have hin : i ≤ n := by omega
          have hfi := hgood.1 t ht i hin
          simpa [fnew, hi1] using hfi
      · intro i hi
        by_cases hin : i = n
        · subst i
          simpa [fnew] using hpair
        · have hilt : i < n := by omega
          have hold := hgood.2.1 i hilt
          have hne1 : i ≠ n + 1 := by omega
          have hne2 : i ≠ n := by omega
          simpa [fnew, hne1, hne2] using hold
      · intro b hb i hi x hx y hy
        by_cases hi1 : i = n + 1
        · subst i
          simpa [fnew] using hbal b hb x hx y hy
        · have hin : i ≤ n := by omega
          have hfi := hgood.2.2 b hb i hin x hx y hy
          simpa [fnew, hi1] using hfi

theorem Conjectures.Goldbach.Hpz71aSchedule : (by
  classical
  exact
    ∀ (n k : ℕ) (A : ℕ → Finset ℕ),
      (∀ i ≤ n, (A i).Nonempty) →
      (∀ i < n, k ≤ (A i).card * (A (i+1)).card) →
      ∃ f : ℕ → ℕ → ℕ,
        (∀ t < k, ∀ i ≤ n, f t i ∈ A i) ∧
        (∀ i < n, Set.InjOn (fun t => (f t i, f t (i+1))) (Set.Iio k)) ∧
        ∀ b ≤ k, ∀ i ≤ n, ∀ x ∈ A i, ∀ y ∈ A i,
          ((Finset.range b).filter fun t => f t i = x).card ≤
          ((Finset.range b).filter fun t => f t i = y).card + 1) := by
  classical
  intro n k A hNon hProd
  by_cases hk0 : k = 0
  · subst k
    refine ⟨fun _ _ => 0, ?_, ?_, ?_⟩
    · intro t ht; omega
    · intro i hi t1 ht1 t2 ht2 heq
      simp only [Set.mem_Iio] at ht1
      omega
    · intro b hb i hi x hx y hy
      have hb0 : b = 0 := by omega
      subst b
      simp
  · have hk : 0 < k := Nat.pos_of_ne_zero hk0
    obtain ⟨f, hf⟩ := schedule_prefix A k hk n hNon hProd
    exact ⟨f, hf.1, hf.2.1, hf.2.2⟩