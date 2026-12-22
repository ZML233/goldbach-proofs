import Mathlib
noncomputable section
open Finset Module
open scoped Classical
namespace ParityDoubleCount
abbrev K := ZMod 2
abbrev V (m : ℕ) := Fin m → K
abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) K
variable {m : ℕ}
def total (m : ℕ) : Dual K (V m) where
  toFun x := ∑ i, x i
  map_add' x y := by simp [sum_add_distrib]
  map_smul' a x := by simp [mul_sum]
lemma switch (f : Dual K (V m)) (hf : f ≠ 0) :
    ∃ e : V m ≃ₗ[K] V m, ∀ v, total m (e v) = f v := by
  let b := Pi.basisFun K (Fin m)
  obtain ⟨i,hi⟩ : ∃ i, f (b i) ≠ 0 := by
    by_contra! h
    exact hf (b.ext fun j => (h j).trans (LinearMap.zero_apply _).symm)
  have hf1 : f (b i) = 1 := (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) _ hi
  have ht : total m (b i) = 1 := by simp [total,b,Pi.basisFun_apply,Pi.single_apply]
  have h : (f - total m) (b i) = 0 := by simp [hf1,ht]
  refine ⟨LinearEquiv.transvection h,fun v => ?_⟩
  rw [LinearEquiv.transvection.coe_apply,LinearMap.transvection.apply,map_add,map_smul,ht]
  simp
def change (e : V m ≃ₗ[K] V m) : Mat m ≃ₗ[K] Mat m :=
  Matrix.toLin'.trans ((e.arrowCongr (LinearEquiv.refl K (V m))).trans Matrix.toLin'.symm)
lemma change_eval (e : V m ≃ₗ[K] V m) (A : Mat m) (v : V m) :
    (change e A).mulVec v = A.mulVec (e.symm v) := by
  rw [← Matrix.toLin'_apply,change,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply,LinearEquiv.arrowCongr_apply]
  rfl
def ker (A : Mat m) := LinearMap.ker A.mulVecLin
lemma invdim (e : V m ≃ₗ[K] V m) (A : Mat m) :
    finrank K (ker (change e A)) = finrank K (ker A) := by
  have hh : ker (change e A) = (ker A).map e.toLinearMap := by
    ext v
    simp only [ker,LinearMap.mem_ker,Matrix.mulVecLin_apply,change_eval,Submodule.mem_map,
      LinearEquiv.coe_coe]
    exact ⟨fun h => ⟨_,h,e.apply_symm_apply v⟩,fun ⟨w,hw,he⟩ => by subst v; simpa⟩
  rw [hh]
  exact (Submodule.equivMapOfInjective e.toLinearMap e.injective (ker A)).finrank_eq.symm

variable {m : ℕ}
def good (f : Dual K (V m)) (A : Mat m) :=
  ∀ v : V m, A.mulVec v = 0 → f v = 0
def space (m h : ℕ) := univ.filter (fun A : Mat m => finrank K (ker A) = h)
lemma same (h : ℕ) (f : Dual K (V m)) (hf : f ≠ 0) :
    ((space m h).filter (good f)).card = ((space m h).filter (good (total m))).card := by
  obtain ⟨e,he⟩ := switch f hf
  apply card_equiv (change e).toEquiv
  intro A
  change _ ↔ change e A ∈ _
  simp only [space,mem_filter,mem_univ,true_and,invdim]
  apply and_congr_right
  intro _
  constructor
  · intro hg v hv
    rw [change_eval] at hv
    simpa [← he] using hg (e.symm v) hv
  · intro hg v hv
    rw [← he]
    apply hg
    simpa [change_eval]
lemma freqs [Fintype (Dual K (V m))] (A : Mat m) :
    (((univ : Finset (Dual K (V m))).erase 0).filter (fun f => good f A)).card =
      2 ^ (m - finrank K (ker A)) - 1 := by
  let P := (ker A).dualAnnihilator
  have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq (ker A)
  have hr : finrank K (V m) = m := by simp [V]
  have hp : finrank K P = m - finrank K (ker A) := by
    change finrank K (ker A) + finrank K P = finrank K (V m) at hd
    have he := hd.trans hr
    exact (Nat.sub_eq_of_eq_add' he.symm).symm
  have he : ∀ f : Dual K (V m), good f A ↔ f ∈ P :=
    fun f => ((ker A).mem_dualAnnihilator f).symm
  rw [filter_erase,card_erase_of_mem (s := univ.filter (fun f => good f A)) (a:=0) (mem_filter.mpr ⟨mem_univ _,(he 0).mpr P.zero_mem⟩)]
  have ht : univ.filter (fun f => good f A) = univ.filter (fun f => f ∈ P) := by ext; simp [he]
  rw [ht,← Fintype.card_subtype]
  change Fintype.card P - 1 = _
  rw [Module.card_eq_pow_finrank (K:=K), hp,ZMod.card]
end ParityDoubleCount


open ParityDoubleCount Module Finset

theorem Conjectures.TriangleLogSaving.PrCut4 : (open scoped Classical in
∀ (m h : ℕ), 1 ≤ m → h ≤ m →
  let M := (Finset.univ : Finset (Matrix (Fin m) (Fin m) (ZMod 2))).filter
    (fun A => Module.finrank (ZMod 2) (LinearMap.ker (Matrix.mulVecLin A)) = h)
  let G := M.filter (fun A =>
    ∀ v : Fin m → ZMod 2, Matrix.mulVec A v = 0 → (∑ j : Fin m, v j) = 0)
  (2 ^ m - 1) * G.card = (2 ^ (m - h) - 1) * M.card) := by
  classical
  intro m h _ _
  letI : Fintype (Dual K (V m)) := Fintype.ofEquiv (V m) (Pi.basisFun K (Fin m)).toDualEquiv.toEquiv
  let F := (univ : Finset (Dual K (V m))).erase 0
  have hf : F.card = 2^m-1 := by
    unfold F
    rw [card_erase_of_mem (mem_univ _),card_univ,
      Module.card_eq_pow_finrank (K:=K),Subspace.dual_finrank_eq,ZMod.card]
    simp [V]
  intro M G
  have he : G = (space m h).filter (good (total m)) := by
    ext A; simp only [G,M,space,mem_filter,good]; rfl
  have hM : M = space m h := by ext A; simp only [M,space,mem_filter]; rfl
  rw [he,hM]
  calc
    _ = ∑ f ∈ F, ((space m h).filter (good f)).card := by
      rw [sum_congr rfl (fun f hf' => same h f (mem_erase.mp hf').1)]
      rw [sum_const, smul_eq_mul, hf]
    _ = ∑ A ∈ space m h, (F.filter (fun f => good f A)).card := by
      simp_rw [card_filter]
      exact sum_comm
    _ = ∑ _A ∈ space m h, (2^(m-h)-1) := by
      refine sum_congr rfl fun A hA => ?_
      exact (freqs A).trans (by rw [(mem_filter.mp hA).2])
    _ = _ := by simp [mul_comm]
