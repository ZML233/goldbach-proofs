import Mathlib

theorem Conjectures.Bsd.ClosureRcSeedPrimaryCalculus : (by
  classical
  exact
    ∀ {V K : Type*} [DecidableEq V] [Field K] {A : Type*} [AddCommGroup A]
      (divisor : K → (V →₀ ℤ)) (Near : (V →₀ ℤ) → Kˣ → Prop) (size : (V →₀ ℤ) → ℕ),
      let bad : (V →₀ ℤ) → Finset V := fun F => F.support.filter (fun v => 0 < F v);
      let atom : V → (V →₀ ℤ) := fun v => Finsupp.single v 1;
      let Away : Finset V → (V →₀ ℤ) → Prop := fun t I => ∀ v ∈ t, I v = 0;
      let Respects : (V →₀ ℤ) → ((V →₀ ℤ) →+ A) → Prop := fun F q => ∀ x : Kˣ, Near F x → q (divisor (x : K)) = 0;
      let Primary : (V →₀ ℤ) → ((V →₀ ℤ) →+ A) → Prop := fun F q =>
        0 ≤ F ∧ Respects F q ∧ ∀ v ∈ bad F, ∃ x : Kˣ, Near (F - atom v) x ∧ Away (bad F) (divisor (x : K)) ∧ q (divisor (x : K)) ≠ 0;
      (∀ {x y : Kˣ}, divisor ((x * y : Kˣ) : K) = divisor (x : K) + divisor (y : K)) →
      (∀ {x : Kˣ}, divisor ((x⁻¹ : Kˣ) : K) = -divisor (x : K)) →
      (∀ (x : Kˣ) (n : ℤ), divisor ((x ^ n : Kˣ) : K) = n • divisor (x : K)) →
      (∀ {x y : Kˣ}, divisor ((x / y : Kˣ) : K) = divisor (x : K) - divisor (y : K)) →
      (∀ F, Near F 1) →
      (∀ {F G : (V →₀ ℤ)} {x : Kˣ}, Near F x → G ≤ F → Near G x) →
      (∀ {F : (V →₀ ℤ)} {x y : Kˣ}, Near F x → Near F y → Near F (x * y)) →
      (∀ {F : (V →₀ ℤ)} {x y : Kˣ}, Near F x → Near F y → Near F (x / y)) →
      (∀ {F : (V →₀ ℤ)} {x : Kˣ}, Near F x → ∀ n : ℤ, Near F (x ^ n)) →
      (∀ {F : (V →₀ ℤ)} {x : Kˣ}, Near F x → Away (bad F) (divisor (x : K))) →
      (∀ (F : (V →₀ ℤ)) (t : Finset V) (J : (V →₀ ℤ)), Away (bad F) J →
         ∃ u : Kˣ, Near F u ∧ Away t (J + divisor (u : K)) ∧ 0 ≤ J + divisor (u : K)) →
      (∀ {F : (V →₀ ℤ)}, 0 ≤ F → 0 < size F) →
      (∀ {F G : (V →₀ ℤ)}, 0 ≤ F → 0 ≤ G → size (F + G) = size F * size G) →
      (∀ v : V, 1 < size (atom v)) →
      ((∀ (F : (V →₀ ℤ)) (q : (V →₀ ℤ) →+ A), 0 ≤ F → Respects F q →
          ∃ G, G ≤ F ∧ ∃ q' : (V →₀ ℤ) →+ A, Primary G q' ∧ ∀ I, Away (bad F) I → q' I = q I) ∧
       (∀ (F : (V →₀ ℤ)) (q : (V →₀ ℤ) →+ A) (v : V), v ∈ bad F →
          (∀ x : Kˣ, Near (F - atom v) x → Away (bad F) (divisor (x : K)) → q (divisor (x : K)) = 0) →
          ∃ q' : (V →₀ ℤ) →+ A, Respects (F - atom v) q' ∧ ∀ I, Away (bad F) I → q' I = q I) ∧
       (∀ {F : (V →₀ ℤ)} {v : V}, 0 ≤ F → v ∈ bad F → atom v ≤ F) ∧
       (∀ {F G : (V →₀ ℤ)}, F ≤ G → bad F ⊆ bad G) ∧
       (∀ {F : (V →₀ ℤ)} {v : V}, 0 ≤ F → v ∈ bad F → size (F - atom v) < size F) ∧
       (∀ (F : (V →₀ ℤ)) (q : (V →₀ ℤ) →+ A), Primary F q → (∀ I, Away (bad F) I → q I = 0) → F = 0 ∧ q = 0))
    
      ∧ (∀ {F : V →₀ ℤ} (q : (V →₀ ℤ) →+ A) {x y : Kˣ},
          Respects F q → Near F (y / x) → q (divisor (y : K)) = q (divisor (x : K)))
      ∧ (∀ {F G : V →₀ ℤ}, 0 ≤ F → 0 ≤ G → bad (F + G) = bad F ∪ bad G)
      ∧ (∀ (q : (V →₀ ℤ) →+ A), Respects (0 : V →₀ ℤ) q → Primary (0 : V →₀ ℤ) q)
      ∧ (Primary (0 : V →₀ ℤ) (0 : (V →₀ ℤ) →+ A))
      ∧ (∀ {F : V →₀ ℤ} (q : (V →₀ ℤ) →+ A), Primary F q → Primary F (-q))
      ∧ (∀ {F G : V →₀ ℤ} (q : (V →₀ ℤ) →+ A), Respects F q → F ≤ G → Respects G q)) := by
  classical
  intro V K _ _ A _ divisor Near size bad atom Away Respects Primary
    hmul _ hpow hdiv _ hmono hnear _ hnearPow haway adjust spos smul satom
  have mem (F : V →₀ ℤ) (v : V) : v ∈ bad F ↔ 0 < F v := by
    simp only [bad,Finset.mem_filter,Finsupp.mem_support_iff]
    exact ⟨And.right,fun h => ⟨h.ne',h⟩⟩
  have inc {F G : V →₀ ℤ} (hle : F ≤ G) : bad F ⊆ bad G :=
    fun v hv => (mem G v).mpr (lt_of_lt_of_le ((mem F v).mp hv) (hle v))
  have ap (v : V) : 0 ≤ atom v := Finsupp.single_nonneg.mpr zero_le_one
  have rem {F : V →₀ ℤ} {v : V} (hF : 0 ≤ F) (hv : v ∈ bad F) : atom v ≤ F := by
    intro w
    simp only [atom,Finsupp.single_apply]
    split
    next h => subst w; have := (mem F v).mp hv; omega
    next => exact hF w
  have drop {F : V →₀ ℤ} {v : V} (hF : 0 ≤ F) (hv : v ∈ bad F) :
      size (F - atom v) < size F := by
    have h0 := sub_nonneg.mpr (rem hF hv)
    have eq := smul h0 (ap v)
    rw [sub_add_cancel] at eq
    rw [eq]
    exact lt_mul_of_one_lt_right (spos h0) (satom v)
  -- Correct just the v-coordinate by a principal divisor. At all other
  -- bad places the vanishing condition survives the decrease of modulus.
  have peel (F : V →₀ ℤ) (q : (V →₀ ℤ) →+ A) (v : V) (hv : v ∈ bad F)
      (hz : ∀ x : Kˣ, Near (F - atom v) x → Away (bad F) (divisor (x : K)) →
        q (divisor (x : K)) = 0) :
      ∃ q' : (V →₀ ℤ) →+ A, Respects (F - atom v) q' ∧
        ∀ I, Away (bad F) I → q' I = q I := by
    let G := F - atom v
    have rest (w : V) (hw : w ∈ bad F) (hne : v ≠ w) : w ∈ bad G := by
      rw [mem]
      simp only [G,Finsupp.sub_apply,atom,Finsupp.single_apply,ite_eq_right hne,sub_zero]
      exact (mem F w).mp hw
    by_cases hg : v ∈ bad G
    · refine ⟨q,fun x hx => hz x hx ?_,fun _ _ => rfl⟩
      intro w hw
      apply haway hx
      exact if h : v = w then h ▸ hg else rest w hw h
    have hab : Away (bad G) (atom v) := by
      intro w hw
      have hne : v ≠ w := by rintro rfl; contradiction
      simp [atom,hne]
    obtain ⟨u,hu,ha,_⟩ := adjust G (bad F) (atom v) hab
    have hud : divisor (u:K) v = -1 := by
      have h := ha v hv
      simp only [atom,Finsupp.add_apply,Finsupp.single_eq_same] at h
      omega
    let q' : (V →₀ ℤ) →+ A :=
      { toFun := fun I => q I + I v • q (divisor (u:K))
        map_zero' := by simp
        map_add' := by
          intro I J
          simp only [map_add,Finsupp.add_apply,add_zsmul]
          abel }
    refine ⟨q',?_,fun I hI => ?_⟩
    · intro x hx
      let k := divisor (x:K) v
      have hy := hnear hx (hnearPow hu k)
      have ha' : Away (bad F) (divisor ((x * u^k : Kˣ) : K)) := by
        intro w hw
        by_cases h : v = w
        · subst w
          rw [hmul,hpow,Finsupp.add_apply,Finsupp.smul_apply,hud]
          simp [k]
        · exact haway hy w (rest w hw h)
      have ht := hz _ hy ha'
      rw [hmul,hpow,map_add,map_zsmul] at ht
      exact ht
    · change q I + I v • q (divisor (u:K)) = q I
      rw [hI v hv,zero_smul,add_zero]
  have minimal (F : V →₀ ℤ) (q : (V →₀ ℤ) →+ A) (hF : 0 ≤ F) (hq : Respects F q) :
      ∃ G, G ≤ F ∧ ∃ q' : (V →₀ ℤ) →+ A, Primary G q' ∧
        ∀ I, Away (bad F) I → q' I = q I := by
    induction F using (measure size).wf.induction generalizing q with
    | h F ih =>
      by_cases prim : Primary F q
      · exact ⟨F,le_rfl,q,prim,fun _ _ => rfl⟩
      have hn : ¬ ∀ v ∈ bad F, ∃ x : Kˣ, Near (F - atom v) x ∧
          Away (bad F) (divisor (x:K)) ∧ q (divisor (x:K)) ≠ 0 :=
        fun h => prim ⟨hF,hq,h⟩
      push Not at hn
      obtain ⟨v,hv,hz⟩ := hn
      obtain ⟨q',hq',he⟩ := peel F q v hv hz
      obtain ⟨G,hG,q'',hp,hagree⟩ := ih (F - atom v) (drop hF hv) q'
        (sub_nonneg.mpr (rem hF hv)) hq'
      have hl : F - atom v ≤ F := sub_le_self _ (ap v)
      exact ⟨G,hG.trans hl,q'',hp,fun I hI =>
        (hagree I (fun w hw => hI w (inc hl hw))).trans (he _ hI)⟩
  have zeroPrimary (q : (V →₀ ℤ) →+ A) (hq : Respects 0 q) : Primary 0 q := by
    refine ⟨le_rfl,hq,fun v hv => ?_⟩
    exact False.elim ((lt_irrefl (0:ℤ)) ((mem _ _).mp hv))
  refine ⟨⟨minimal,peel,rem,inc,drop,?_⟩,?_,?_,zeroPrimary,zeroPrimary _ (fun _ _ => rfl),?_,?_⟩
  · intro F q hp hz
    have hf : F = 0 := by
      apply le_antisymm _ hp.1
      intro v
      by_contra! h
      obtain ⟨x,_,ha,hn⟩ := hp.2.2 v ((mem F v).mpr h)
      exact hn (hz _ ha)
    refine ⟨hf, AddMonoidHom.ext fun I => hz I ?_⟩
    intro v hv
    rw [hf,mem] at hv
    exact False.elim ((lt_irrefl (0:ℤ)) hv)
  · intro F q x y hq hx
    have ht := hq _ hx
    rw [hdiv,map_sub,sub_eq_zero] at ht
    exact ht
  · intro F G hF hG
    ext v
    simp only [Finset.mem_union,mem,Finsupp.add_apply]
    have hf : 0 ≤ F v := hF v
    have hg : 0 ≤ G v := hG v
    omega
  · intro F q hp
    refine ⟨hp.1,fun x h => ?_,fun v hv => ?_⟩
    · simp [hp.2.1 x h]
    · obtain ⟨x,hx,ha,hn⟩ := hp.2.2 v hv
      exact ⟨x,hx,ha,by simpa using hn⟩
  · exact fun q hq hl x hx => hq x (hmono hx hl)
