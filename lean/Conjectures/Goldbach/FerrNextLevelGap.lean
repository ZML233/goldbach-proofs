import Mathlib
import Conjectures.Goldbach.FerrNextLevelInversion
private lemma sameMod {N d : ℕ} [NeZero N] (hd : d ∣ N) (x y : (ZMod N)ˣ) :
    (x:ZMod N).val % d = (y:ZMod N).val % d ↔ ZMod.unitsMap hd x = ZMod.unitsMap hd y := by
  letI : NeZero d := ⟨fun h => NeZero.ne N (zero_dvd_iff.mp (h ▸ hd))⟩
  have h (a : (ZMod N)ˣ) : ((ZMod.unitsMap hd a : (ZMod d)ˣ) : ZMod d).val = (a:ZMod N).val % d := by
    rw [ZMod.unitsMap_val,ZMod.cast_eq_val,ZMod.val_natCast]
  rw [← h x,← h y]
  exact ⟨fun e => Units.ext (ZMod.val_injective d e),fun e => by rw [e]⟩
lemma coeff {N : ℕ} [NeZero N] (D : Finset (DirichletCharacter ℂ N))
    (S : DirichletCharacter ℂ N → ℂ) (χ : DirichletCharacter ℂ N) (h : χ ∈ D) :
    (∑ u : (ZMod N)ˣ, χ (u:ZMod N) * (∑ ψ ∈ D, star (ψ (u:ZMod N)) * S ψ)) =
    (N.totient : ℂ) * S χ := by
  classical
  have unit (ψ : DirichletCharacter ℂ N) (t : (ZMod N)ˣ) :
      star (ψ (t:ZMod N)) * ψ (t:ZMod N) = 1 := by
    rw [Complex.star_def,Complex.conj_mul',ψ.unit_norm_eq_one]; norm_num
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_eq_single_of_mem χ h]
  · have e (u : (ZMod N)ˣ) : χ (u:ZMod N) * (star (χ (u:ZMod N)) * S χ) = S χ := by
      rw [← mul_assoc,mul_comm _ (star _),unit,one_mul]
    simp only [e,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,ZMod.card_units_eq_totient]
  intro ψ _ ne
  by_contra nz
  apply ne
  apply MulChar.ext
  intro t
  apply mul_right_cancel₀ nz
  rw [Finset.mul_sum,Finset.mul_sum]
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft t) _ _
  intro u
  change _ = ψ (t:ZMod N) * (χ (↑(t*u):ZMod N) * (star (ψ (↑(t*u):ZMod N)) * S ψ))
  simp only [Units.val_mul,map_mul,star_mul]
  linear_combination -(χ (t:ZMod N)*χ (u:ZMod N)*star (ψ (u:ZMod N))*S ψ) * unit ψ t
lemma notFactor {N d : ℕ} [NeZero N] (hd : d ∣ N) (χ : DirichletCharacter ℂ N)
    (h : ¬χ.conductor ∣ d) : ∃ a : (ZMod N)ˣ, ZMod.unitsMap hd a = 1 ∧ χ (a:ZMod N) ≠ 1 := by
  by_contra hx
  apply h
  apply DirichletCharacter.conductor_dvd_of_mem_conductorSet χ
  apply (DirichletCharacter.factorsThrough_iff_ker_unitsMap (χ := χ) hd).mpr
  intro a ha
  apply MonoidHom.mem_ker.mpr
  apply Units.ext
  change χ (a : ZMod N) = 1
  exact Classical.byContradiction fun hne => hx ⟨a,MonoidHom.mem_ker.mp ha,hne⟩
set_option maxHeartbeats 1400000 in
theorem Conjectures.Goldbach.FerrNextLevelGap : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let P := (Finset.univ : Finset (ZMod N)ˣ).filter (fun a : (ZMod N)ˣ => (a : ZMod N).val.Prime ∧ (-(a : ZMod N)).val.Prime)
    let X := (Finset.univ : Finset (DirichletCharacter ℂ N))
    let S := fun χ : DirichletCharacter ℂ N => ∑ a ∈ P, χ (a : ZMod N)
    let D := fun d : ℕ => X.filter (fun χ : DirichletCharacter ℂ N => χ.conductor ∣ d)
    let B := fun (d : ℕ) (u : (ZMod N)ˣ) => (P.filter (fun a => (a : ZMod N).val % d = (u : ZMod N).val % d)).card
    (∀ d e : ℕ, d ∣ e → e ∣ N → ((∃ u v : (ZMod N)ˣ, (u : ZMod N).val % d = (v : ZMod N).val % d ∧ B e u ≠ B e v) ↔ ∃ χ ∈ D e, χ ∉ D d ∧ χ (-1) = 1 ∧ S χ ≠ 0))) := by
  classical
  intro N inst hn he P X S D B d e hde hen
  have hd := hde.trans hen
  have inv (u : (ZMod N)ˣ) : (∑ χ ∈ D e, star (χ (u:ZMod N)) * S χ) =
      (e.totient:ℂ) * (B e u:ℂ) := Conjectures.Goldbach.FerrNextLevelInversion N hn he e hen u
  have parity (χ : DirichletCharacter ℂ N) (nz : S χ ≠ 0) : χ (-1) = 1 := by
    have eq : χ (-1) * S χ = S χ := by
      unfold S
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun a => -a) (fun a => -a) ?_ ?_ ?_ ?_ ?_
      · intro a ha
        simpa [P,and_comm] using ha
      · intro a ha
        simpa [P,and_comm] using ha
      · intros; simp
      · intros; simp
      · intro a _
        rw [← map_mul];simp
    exact mul_right_cancel₀ nz (eq.trans (one_mul _).symm)
  constructor
  · rintro ⟨u,v,hu,ne⟩
    by_contra bad
    apply ne
    have pos : (e.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_dvd_of_pos hen (by omega))).ne'
    suffices (B e u:ℂ) = B e v by exact_mod_cast this
    apply mul_left_cancel₀ pos
    rw [← inv,← inv]
    apply Finset.sum_congr rfl
    intro χ hχ
    by_cases z : S χ = 0
    · simp [z]
    have mem : χ ∈ D d := by
      by_contra nm
      exact bad ⟨χ,hχ,nm,parity χ z,z⟩
    have fac : DirichletCharacter.FactorsThrough χ d :=
      (DirichletCharacter.mem_conductorSet_iff_conductor_dvd (χ := χ) hd).mpr (Finset.mem_filter.mp mem).2
    obtain ⟨hd',ψ,ep⟩ := fac
    have eh := (sameMod hd' u v).mp hu
    have ev (x : (ZMod N)ˣ) : χ (x:ZMod N) = ψ ((ZMod.unitsMap hd' x : (ZMod d)ˣ) : ZMod d) := by
      rw [ep,DirichletCharacter.changeLevel_eq_cast_of_dvd ψ hd' x,ZMod.unitsMap_val]
    rw [ev u,ev v,eh]
  · rintro ⟨χ,hχ,nm,_,nz⟩
    obtain ⟨a,ha,na⟩ := notFactor hd χ (fun h => nm (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    by_contra bad
    let F := fun u : (ZMod N)ˣ => χ (u:ZMod N) * ((e.totient:ℂ) * (B e u:ℂ))
    have fsum : (∑ u, F u) = (N.totient:ℂ)*S χ := by
      simp only [F,← inv]
      exact coeff (D e) S χ hχ
    have tr (u : (ZMod N)ˣ) : F (a*u) = χ (a:ZMod N)*F u := by
      have eb : B e (a*u) = B e u := by
        by_contra ne
        exact bad ⟨a*u,u,(sameMod hd _ _).mpr (by rw [map_mul,ha,one_mul]),ne⟩
      unfold F
      rw [eb,Units.val_mul,map_mul,mul_assoc]
    have hsum := Equiv.sum_comp (Equiv.mulLeft a) F
    change (∑ u, F (a*u)) = ∑ u, F u at hsum
    simp only [tr,← Finset.mul_sum,fsum] at hsum
    have nn : (N.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < N)).ne'
    exact na (mul_right_cancel₀ (mul_ne_zero nn nz) (hsum.trans (one_mul _).symm))
