import Mathlib
noncomputable section
namespace PR
open Finset DirichletCharacter
open scoped Classical

abbrev P (r : ℕ) := {χ : DirichletCharacter ℂ r // χ.IsPrimitive ∧ χ ≠ 1}
def k (r : ℕ) := Nat.card (P r)
def idx (r : ℕ) [NeZero r] : Fin (k r) ≃ P r :=
  (finCongr (Nat.card_eq_fintype_card (α := P r))).trans (Fintype.equivFin _).symm
def X (r : ℕ) (i : Fin (k r)) (n : ℕ) : ℂ :=
  if h : r ≠ 0 then ((@idx r ⟨h⟩) i).val (n : ZMod r) else 0

lemma xval (r : ℕ) [NeZero r] (i : Fin (k r)) (n : ℕ) :
    X r i n = (idx r i).val (n : ZMod r) := by
  unfold X
  rw [dif_pos (NeZero.ne r)]

lemma k1 : k 1 = 0 := by
  letI : IsEmpty (P 1) := ⟨fun χ => χ.2.2 (level_one χ.val)⟩
  unfold k;rw [Nat.card_eq_fintype_card];exact Fintype.card_eq_zero

lemma kl (r : ℕ) [NeZero r] : k r ≤ r := by
  have h := Fintype.card_subtype_le (fun χ : DirichletCharacter ℂ r => χ.IsPrimitive ∧ χ ≠ 1)
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    card_eq_totient_of_hasEnoughRootsOfUnity] at h
  exact h.trans (Nat.totient_le r)

lemma sep (r : ℕ) [NeZero r] (i j : Fin (k r)) (h : i ≠ j) : ∃ n, X r i n ≠ X r j n := by
  by_contra! hn
  apply h
  apply (idx r).injective
  apply Subtype.ext
  apply MulChar.ext
  intro a
  simpa only [xval,ZMod.natCast_zmod_val] using hn (a : ZMod r).val

lemma separate {v : ℕ} [NeZero v] (f : DirichletCharacter ℂ v → ℂ)
    (g : (r : ℕ) → Fin (k r) → ℂ)
    (he : ∀ (r : ℕ) [NeZero r] (h : r ∣ v) (i : Fin (k r)),
      g r i = f (changeLevel h (idx r i).val)) :
    (∑ χ, f χ) = f 1 + ∑ r ∈ v.divisors, ∑ i, g r i := by
  rw [← sum_erase_add _ _ (mem_univ (1 : DirichletCharacter ℂ v)),add_comm]
  congr 1
  have hm : ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ v)).erase 1, χ.conductor ∈ v.divisors :=
    fun χ _ => Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,NeZero.ne v⟩
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun r hr => ?_
  letI : NeZero r := ⟨(Nat.pos_of_mem_divisors hr).ne'⟩
  have hd := Nat.dvd_of_mem_divisors hr
  symm
  refine sum_bij (fun i _ => changeLevel hd (idx r i).val) ?_ ?_ ?_ (fun i _ => he r hd i)
  · intro i _
    rw [mem_filter,mem_erase,ne_eq,changeLevel_eq_one_iff,conductor_changeLevel]
    exact ⟨⟨(idx r i).2.2,mem_univ _⟩,(idx r i).2.1⟩
  · intro i _ j _ hij
    exact (idx r).injective (Subtype.ext (changeLevel_injective hd hij))
  · intro χ hχ
    obtain ⟨hn,hc⟩ := mem_filter.mp hχ
    have hne := (mem_erase.mp hn).1
    have hf : χ.FactorsThrough r := hc ▸ χ.factorsThrough_conductor
    have hp : hf.χ₀.IsPrimitive := by
      have h := congrArg DirichletCharacter.conductor hf.eq_changeLevel
      rw [conductor_changeLevel] at h
      exact h.symm.trans hc
    have hz : hf.χ₀ ≠ 1 := fun e => hne (hf.eq_changeLevel.trans (by rw [e,map_one]))
    obtain ⟨i,hi⟩ := (idx r).surjective ⟨hf.χ₀,hp,hz⟩
    exact ⟨i,mem_univ _,by rw [hi]; exact hf.eq_changeLevel.symm⟩
end PR
end
namespace PR
open DirichletCharacter Finset

theorem props {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) (hp : χ.IsPrimitive) (hne : χ ≠ 1) :
          χ (1:ℕ) = 1 ∧
          (∀ m n : ℕ, χ (↑(m*n) : ZMod r) = χ m * χ n) ∧
          (∀ n : ℕ, χ (↑(n+r) : ZMod r) = χ n) ∧
          (∀ n : ℕ, Nat.Coprime n r → ‖χ n‖ = 1) ∧
          (∀ n : ℕ, ¬ Nat.Coprime n r → χ n = 0) ∧
          (∀ d : ℕ, 1 ≤ d → d ∣ r → d < r →
            ∃ a : ℕ, Nat.Coprime a r ∧ a % d = 1 % d ∧ χ a ≠ 1) ∧
          (∑ j ∈ Finset.Icc 1 r, χ j) = 0 := by
  refine ⟨by simp,by simp,by simp,fun n hn => ?_,fun n hn => ?_,?_,?_⟩
  · exact χ.unit_norm_eq_one ((ZMod.isUnit_iff_coprime n r).mpr hn).unit
  · exact χ.map_nonunit ((ZMod.isUnit_iff_coprime n r).not.mpr hn)
  · intro d hd hdv hlt
    by_contra! hf
    have hh : χ.FactorsThrough d := by
      apply (factorsThrough_iff_ker_unitsMap hdv).mpr
      intro u hu
      rw [MonoidHom.mem_ker] at hu ⊢
      apply Units.ext
      rw [MulChar.coe_toUnitHom,Units.val_one,← ZMod.natCast_zmod_val (u : ZMod r)]
      apply hf
      · rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
        exact u.isUnit
      · rw [← ZMod.natCast_eq_natCast_iff',Nat.cast_one]
        have e := congrArg (fun w : (ZMod d)ˣ => (w : ZMod d)) hu
        change (ZMod.unitsMap hdv u : ZMod d) = 1 at e
        rw [ZMod.unitsMap_val,← ZMod.natCast_zmod_val (u : ZMod r),ZMod.cast_natCast hdv] at e
        exact e
    have he := Nat.le_of_dvd hd (χ.conductor_dvd_of_mem_conductorSet (d := d) hh)
    exact hlt.not_ge (hp ▸ he)
  · rw [← MulChar.sum_eq_zero_of_ne_one hne]
    refine sum_bij (fun j _ => (j : ZMod r)) (by simp) ?_ ?_ (fun _ _ => rfl)
    · intro x hx y hy h
      obtain ⟨h1,h2⟩ := mem_Icc.mp hx
      obtain ⟨h3,h4⟩ := mem_Icc.mp hy
      have e : ((x-1 : ℕ) : ZMod r) = ((y-1 : ℕ) : ZMod r) := by
        rw [Nat.cast_sub h1,Nat.cast_sub h3,h]
      rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (by omega : x-1 < r),
        Nat.mod_eq_of_lt (by omega : y-1 < r)] at e
      omega
    · intro y _
      have hy := y.val_lt
      by_cases e : y.val = 0
      · exact ⟨r,mem_Icc.mpr ⟨by omega,le_rfl⟩,by simpa [e] using (ZMod.natCast_zmod_val y)⟩
      · exact ⟨y.val,mem_Icc.mpr ⟨by omega,hy.le⟩,ZMod.natCast_zmod_val y⟩
end PR
namespace PR
open DirichletCharacter
theorem induce {v r : ℕ} [NeZero v] (hd : r ∣ v) (χ : DirichletCharacter ℂ r) (A q t : ℕ) (ha : A.Coprime v) : star (DirichletCharacter.changeLevel hd χ (A:ℕ)) * (DirichletCharacter.changeLevel hd χ ((q*t:ℕ))) = if q.Coprime (v/r) ∧ t.Coprime (v/r) then star (χ (A:ℕ)) * χ (q:ℕ) * χ (t:ℕ) else 0 := by
  have H (n : ℕ) (h : n.Coprime v) : changeLevel hd χ n = χ n := by
    rw [← ZMod.coe_unitOfCoprime n h, changeLevel_eq_cast_of_dvd, ZMod.coe_unitOfCoprime, ZMod.cast_natCast hd]
  rw [H A ha]
  have hh : (q*t).Coprime v ↔ (q*t).Coprime r ∧ (q.Coprime (v/r) ∧ t.Coprime (v/r)) := by
    rw [← Nat.coprime_mul_iff_left, ← Nat.coprime_mul_iff_right, Nat.mul_div_cancel' hd]
  by_cases h : (q*t).Coprime v
  · rw [H _ h, if_pos (hh.mp h).2, Nat.cast_mul, map_mul, mul_assoc]
  rw [(changeLevel hd χ).map_nonunit (mt (ZMod.isUnit_iff_coprime _ _).mp h), mul_zero]
  split
  next h' =>
    have hn : ¬(q*t).Coprime r := fun h0 => h (hh.mpr ⟨h0,h'⟩)
    rw [mul_assoc, ← map_mul, ← Nat.cast_mul, χ.map_nonunit (mt (ZMod.isUnit_iff_coprime _ _).mp hn), mul_zero]
  next => rfl

theorem ortho {v : ℕ} [NeZero v] (A b : ℕ) (ha : A.Coprime v) : (∑ χ : DirichletCharacter ℂ v, star (χ (A:ℕ)) * χ (b:ℕ)) = if b ≡ A [MOD v] then (v.totient:ℂ) else 0 := by
  have h := (ZMod.isUnit_iff_coprime A v).mpr ha
  have H (χ : DirichletCharacter ℂ v) : star (χ (A:ℕ)) = χ ((A:ZMod v)⁻¹) := by
    have hu : ‖χ (A:ℕ)‖ = 1 := χ.unit_norm_eq_one (ZMod.unitOfCoprime A ha)
    change (starRingEnd ℂ) _ = _
    rw [← Complex.inv_eq_conj hu]
    apply inv_eq_of_mul_eq_one_right
    rw [← map_mul, ZMod.mul_inv_of_unit _ h, map_one]
  simp_rw [H]
  rw [sum_char_inv_mul_char_eq ℂ h]
  exact ite_congr (propext (Eq.comm.trans (ZMod.natCast_eq_natCast_iff b A v))) (fun _ => rfl) (fun _ => rfl)
end PR
namespace PR
open Finset
theorem swap (N u q : ℕ) (hN : 2 ≤ N) (hu : 1 ≤ u) (hq : 1 ≤ q) (hqn : Nat.Coprime q N) (F : ℕ → ℂ) :
    let I := Finset.Ico 1 N
    let a := Nat.gcd N u
    let v := u/a
    (∑ n ∈ I, if u ∣ n ∧ q ∣ N-n then F n else 0) =
      ∑ t ∈ I, if a*q*t < N ∧ q*t ≡ N/a [MOD v] then F (N-a*q*t) else 0 := by
  intro I a v
  have ap : 0 < a := Nat.gcd_pos_of_pos_right _ hu
  have aq := Nat.mul_pos ap hq
  have an : a ∣ N := Nat.gcd_dvd_left _ _
  have au : a ∣ u := Nat.gcd_dvd_right _ _
  have au' : a*v = u := Nat.mul_div_cancel' au
  have an' := Nat.mul_div_cancel' an
  have iff0 (t : ℕ) (h : a*q*t < N) : q*t ≡ N/a [MOD v] ↔ u ∣ N-a*q*t := by
    have le : q*t ≤ N/a := (Nat.le_div_iff_mul_le ap).mpr (by rw [mul_comm,← mul_assoc];exact h.le)
    rw [Nat.modEq_iff_dvd' le,← Nat.mul_dvd_mul_iff_left ap,Nat.mul_sub,an',au',← mul_assoc]
  have dvd0 (n : ℕ) (h : u ∣ n ∧ q ∣ N-n) : a*q ∣ N-n :=
    (hqn.symm.coprime_dvd_left an).mul_dvd_of_dvd_of_dvd (Nat.dvd_sub an (au.trans h.1)) h.2
  rw [← sum_filter,← sum_filter]
  refine sum_bij' (fun n _ => (N-n)/(a*q)) (fun t _ => N-a*q*t) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hi,hd⟩ := mem_filter.mp hn
    obtain ⟨hn1,hn2⟩ := mem_Ico.mp hi
    have h := dvd0 n hd
    have eq := Nat.mul_div_cancel' h
    have lt : a*q*((N-n)/(a*q)) < N := by rw [eq];omega
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) h) aq,
      lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)⟩,lt,(iff0 _ lt).mpr ?_⟩
    rw [eq,Nat.sub_sub_self hn2.le];exact hd.1
  · intro t ht
    obtain ⟨hi,lt,h⟩ := mem_filter.mp ht
    have pos := Nat.mul_pos aq (mem_Ico.mp hi).1
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,(iff0 _ lt).mp h,?_⟩
    rw [Nat.sub_sub_self lt.le]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · intro n hn
    obtain ⟨hi,hd⟩ := mem_filter.mp hn
    exact (congrArg (fun z => N-z) (Nat.mul_div_cancel' (dvd0 n hd))).trans
      (Nat.sub_sub_self (mem_Ico.mp hi).2.le)
  · intro t ht
    rw [Nat.sub_sub_self (mem_filter.mp ht).2.1.le,Nat.mul_div_cancel_left _ aq]
  · intro n hn
    obtain ⟨hi,hd⟩ := mem_filter.mp hn
    rw [Nat.mul_div_cancel' (dvd0 n hd),Nat.sub_sub_self (mem_Ico.mp hi).2.le]
theorem second (N u q : ℕ) (hN : 2 ≤ N) (hu : 1 ≤ u) (hq : 1 ≤ q) (hqn : Nat.Coprime q N) (F : ℕ → ℂ) :
    let I := Finset.Ico 1 N
    (∑ n ∈ I, if u ∣ n ∧ n.Coprime q then F n else 0) =
      if u.Coprime q then (∑ j ∈ I, if u*j < N ∧ j.Coprime q then F (u*j) else 0) else 0 := by
  intro I
  split
  next h =>
    rw [← sum_filter,← sum_filter]
    refine sum_bij' (fun n _ => n/u) (fun j _ => u*j) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨hi,hd,hc⟩ := mem_filter.mp hn
      obtain ⟨h1,h2⟩ := mem_Ico.mp hi
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.div_pos (Nat.le_of_dvd h1 hd) hu,
        lt_of_le_of_lt (Nat.div_le_self _ _) h2⟩,by rw [Nat.mul_div_cancel' hd]; exact h2,
        hc.coprime_dvd_left (Nat.div_dvd_of_dvd hd)⟩
    · intro j hj
      obtain ⟨hi,hlt,hc⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.mul_pos hu (mem_Ico.mp hi).1,hlt⟩,dvd_mul_right _ _,h.mul_left hc⟩
    · exact fun n hn => Nat.mul_div_cancel' (mem_filter.mp hn).2.1
    · exact fun j _ => Nat.mul_div_cancel_left _ hu
    · intro n hn
      rw [Nat.mul_div_cancel' (mem_filter.mp hn).2.1]
  next h =>
    apply sum_eq_zero
    exact fun n _ => if_neg (fun z => h (z.2.coprime_dvd_left z.1))
end PR
open PR Finset DirichletCharacter

theorem Conjectures.Goldbach.RoughPrimitiveReflectedCharacterExpansion : (by
  classical
  exact
    ∃ (k : ℕ → ℕ) (χ : (r : ℕ) → Fin (k r) → ℕ → ℂ),
      k 1 = 0 ∧
      (∀ r : ℕ, 1 ≤ r →
        k r ≤ r ∧
        (∀ i j : Fin (k r), i ≠ j → ∃ n : ℕ, χ r i n ≠ χ r j n) ∧
        ∀ i : Fin (k r),
          χ r i 1 = 1 ∧
          (∀ m n : ℕ, χ r i (m*n) = χ r i m * χ r i n) ∧
          (∀ n : ℕ, χ r i (n+r) = χ r i n) ∧
          (∀ n : ℕ, Nat.Coprime n r → ‖χ r i n‖ = 1) ∧
          (∀ n : ℕ, ¬ Nat.Coprime n r → χ r i n = 0) ∧
          (∀ d : ℕ, 1 ≤ d → d ∣ r → d < r →
            ∃ a : ℕ, Nat.Coprime a r ∧ a % d = 1 % d ∧ χ r i a ≠ 1) ∧
          (∑ j ∈ Finset.Icc 1 r, χ r i j) = 0) ∧
    ∀ N u q : ℕ, 2 ≤ N → 1 ≤ u → 1 ≤ q → Nat.Coprime q N →
    ∀ F : ℕ → ℂ,
    let I := Finset.Ico 1 N
    let a := Nat.gcd N u
    let v := u / a
    let S := fun (d : ℕ) (f : ℕ → ℂ) =>
      ∑ t ∈ I, if a*q*t < N ∧ t.Coprime d then f t * F (N-a*q*t) else 0
    let P := S v (fun _ => 1) / (v.totient : ℂ)
    let C := (∑ j ∈ I, if u*j < N ∧ j.Coprime q then F (u*j) else 0) /
      (q.totient : ℂ)
    let T := ∑ r ∈ v.divisors, ∑ i : Fin (k r),
      if q.Coprime (v/r) then
        star (χ r i (N/a)) * χ r i q * S (v/r) (χ r i)
      else 0
    ((∑ n ∈ I, if u ∣ n ∧ q ∣ N-n then F n else 0) -
      (∑ n ∈ I, if u ∣ n ∧ n.Coprime q then F n else 0) / (q.totient : ℂ)) =
      (if u.Coprime q then P - C else 0) + T / (v.totient : ℂ)) := by
  classical
  refine ⟨k,X,k1,?_,?_⟩
  · intro r hr
    letI : NeZero r := ⟨by omega⟩
    refine ⟨kl r,sep r,fun i => ?_⟩
    simp only [xval]
    exact props _ (idx r i).property.1 (idx r i).property.2
  intro N u q hN hu hq hqn F I a v S P C T
  have ap : 0 < a := Nat.gcd_pos_of_pos_right _ hu
  have au : a ∣ u := Nat.gcd_dvd_right _ _
  have an : a ∣ N := Nat.gcd_dvd_left _ _
  have av : a*v = u := Nat.mul_div_cancel' au
  have vp : 0 < v := Nat.div_pos (Nat.le_of_dvd hu au) ap
  letI : NeZero v := ⟨vp.ne'⟩
  have ha : (N/a).Coprime v := Nat.coprime_div_gcd_div_gcd ap
  have qu : q.Coprime v ↔ u.Coprime q := by
    rw [(Nat.coprime_comm : u.Coprime q ↔ q.Coprime u),← av,Nat.coprime_mul_iff_right,and_iff_right (hqn.coprime_dvd_right an)]
  let f := fun χ : DirichletCharacter ℂ v => ∑ t ∈ I,
    if a*q*t < N then star (χ (N/a : ℕ)) * χ (q*t : ℕ) * F (N-a*q*t) else 0
  let g := fun r (i : Fin (k r)) => if q.Coprime (v/r) then
      star (X r i (N/a)) * X r i q * S (v/r) (X r i) else 0
  have expansion : (∑ χ, f χ) = f 1 + T := by
    refine separate f g ?_
    intro r inst hd i
    unfold f g S
    by_cases e : q.Coprime (v/r)
    · rw [if_pos e,mul_sum]
      refine sum_congr rfl fun t _ => ?_
      rw [induce hd (idx r i).val (N/a) q t ha]
      by_cases b : t.Coprime (v/r)
      · rw [if_pos (And.intro e b)]
        by_cases c : a*q*t < N
        · rw [if_pos (And.intro c b), if_pos c]
          simp only [xval,mul_assoc]
        · rw [if_neg (show ¬ (a*q*t < N ∧ t.Coprime (v/r)) from fun h => c h.1),if_neg c,mul_zero]
      · simp [b]
    · rw [if_neg e]
      symm
      refine sum_eq_zero fun t _ => ?_
      rw [induce hd (idx r i).val (N/a) q t ha]
      simp [e]
  have principal : f 1 = if u.Coprime q then S v (fun _ => 1) else 0 := by
    simp only [← qu]
    have step : (if q.Coprime v then S v (fun _ => 1) else 0) =
        ∑ t ∈ I, if q.Coprime v then (if a*q*t < N ∧ t.Coprime v then (1:ℂ) * F (N-a*q*t) else 0) else 0 := by
      by_cases e : q.Coprime v <;> simp [e,S]
    rw [step]
    unfold f
    refine sum_congr rfl fun t _ => ?_
    rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr ha),star_one,one_mul]
    by_cases ht : (q*t).Coprime v
    · rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr ht)]
      obtain ⟨h1,h2⟩ := Nat.coprime_mul_iff_left.mp ht
      rw [if_pos h1]
      by_cases c : a*q*t < N
      · rw [if_pos c,if_pos (And.intro c h2)]
      · simp [c]
    · rw [MulChar.map_nonunit _ ((ZMod.isUnit_iff_coprime _ _).not.mpr ht)]
      rw [Nat.coprime_mul_iff_left] at ht
      by_cases h1 : q.Coprime v
      · simp [h1,show ¬ t.Coprime v from fun h => ht ⟨h1,h⟩]
      · simp [h1]
  have first : (∑ n ∈ I, if u ∣ n ∧ q ∣ N-n then F n else 0) = (∑ χ, f χ) / (v.totient : ℂ) := by
    have h0 : (v.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr vp).ne'
    rw [swap N u q hN hu hq hqn F,eq_div_iff h0]
    change (∑ t ∈ I, if a*q*t < N ∧ q*t ≡ N/a [MOD v] then F (N-a*q*t) else 0) * (v.totient : ℂ) = _
    unfold f
    rw [sum_mul,sum_comm (s := (univ : Finset (DirichletCharacter ℂ v)))]
    refine sum_congr rfl fun t _ => ?_
    by_cases hc : a*q*t < N
    · simp only [hc, true_and,ite_true,← sum_mul,ortho (N/a) (q*t) ha]
      split <;> ring
    · simp [hc]
  rw [first,expansion,principal,second N u q hN hu hq hqn F]
  unfold P C
  split <;> ring
