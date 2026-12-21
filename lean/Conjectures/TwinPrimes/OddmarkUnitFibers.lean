import Mathlib

open Polynomial Finset
namespace OddMonic9
noncomputable section
variable {F : Type} [Field F] {n i : ℕ}

def V (x : Fin n → F) := ∑ j, C (x j) * X ^ (j : ℕ)
def read (n : ℕ) (P : Polynomial F) (i : Fin n) := P.coeff i

lemma low (x : Fin n → F) (i : Fin n) : (V x).coeff i = x i := by
  simp [V,Fin.val_inj]

lemma high (x : Fin n → F) (h : n  ≤  i) : (V x).coeff i = 0 := by
  rw [V,finsetSum_coeff]
  exact sum_eq_zero fun j _ => by rw [coeff_C_mul_X_pow,ite_eq_right (by omega)]

lemma inj : Function.Injective (V : (Fin n → F) → Polynomial F) := by
  intro x y e;funext i;rw [← low x i,← low y i,e]

def M (x : Fin n → F) := X ^ n + V x

lemma minj : Function.Injective (M : (Fin n → F) → Polynomial F) :=
  fun _ _ h => inj (add_left_cancel h)

lemma spec (x : Fin n → F) : (M x).Monic ∧ (M x).natDegree = n := by
  have hl : (M x).natDegree  ≤  n := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    rw [M,coeff_add,high x hi.le,coeff_X_pow,ite_eq_right hi.ne',add_zero]
  have ht : (M x).coeff n=1 := by rw [M,coeff_add,high x le_rfl,coeff_X_pow,ite_eq_left rfl,add_zero]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one n hl ht,
    natDegree_eq_of_le_of_coeff_ne_zero hl (ht.symm ▸ one_ne_zero)⟩

lemma recover {P : Polynomial F} (hp : P.Monic) (hn : P.natDegree=n) : M (read n P) = P := by
  ext i
  rw [M,coeff_add,coeff_X_pow]
  rcases lt_trichotomy i n with h|rfl|h
  · rw [ite_eq_right h.ne,zero_add];exact low _ ⟨i,h⟩
  · rw [ite_eq_left rfl,high _ le_rfl,add_zero,← hn,hp.coeff_natDegree]
  rw [ite_eq_right h.ne',high _ h.le,zero_add,coeff_eq_zero_of_natDegree_lt (by omega)]

lemma lo (x : Fin n → F) (hn : 0<n) : (V x).natDegree < n := by
  by_cases he : V x=0
  · simpa [he]
  exact (natDegree_lt_iff_degree_lt he).mpr ((degree_lt_iff_coeff_zero _ _).mpr fun _ => high _)

lemma recV {P : Polynomial F} (h : P.natDegree < n) : V (read n P) = P := by
  ext i
  by_cases hi : i < n
  · exact low _ ⟨i,hi⟩
  rw [high _ (by omega),coeff_eq_zero_of_natDegree_lt (by omega)]

lemma count [Fintype F] {m : ℕ} {g : Polynomial F} (hm : 1 ≤ m) (hn : m ≤ n)
    (hg : g.Monic) (hd : g.natDegree=m) (P : Polynomial F → Prop) [DecidablePred P]
    (hp : ∀ a b, P (a+g*b) ↔ P a) :
    ((univ : Finset (Fin n → F)).filter fun x => P (M x)).card =
      ((univ : Finset (Fin m → F)).filter fun x => P (V x)).card * Fintype.card F ^ (n-m) := by
  classical
  let D := (Fin m → F) × (Fin (n-m) → F)
  let H := fun u : D => V u.1 + g * M u.2
  let f := fun u : D => read n (H u)
  have he (u : D) : M (f u) = H u := by
    have hs := hg.mul (spec u.2).1
    have ht : (g*M u.2).natDegree = n := by rw [hg.natDegree_mul (spec u.2).1,hd,(spec _).2];omega
    have hr := degree_lt_degree (show (V u.1).natDegree < (g*M u.2).natDegree by
      rw [ht];exact (lo _ hm).trans_le hn)
    exact recover (hs.add_of_right hr) ((natDegree_add_eq_right_of_degree_lt hr).trans ht)
  have hdiv (u : D) : H u /ₘ g = M u.2 ∧ H u %ₘ g = V u.1 :=
    div_modByMonic_unique _ _ hg ⟨rfl,degree_lt_degree (by rw [hd];exact lo _ hm)⟩
  have hi : Function.Injective f := by
    intro u v e
    have eq : H u = H v := by rw [← he,← he,e]
    apply Prod.ext
    · exact inj (by rw [← (hdiv u).2,← (hdiv v).2,eq])
    exact minj (by rw [← (hdiv u).1,← (hdiv v).1,eq])
  have hb := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hi,by simp [D,← pow_add,Nat.add_sub_of_le hn]⟩
  let E := Equiv.ofBijective f hb
  rw [card_filter,← E.sum_comp,card_filter]
  change (∑ u : (Fin m → F) × (Fin (n-m) → F), if P (M (f u)) then 1 else 0) = _
  rw [Fintype.sum_prod_type]
  simp only [he,H,hp,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,smul_eq_mul,
    ← sum_mul,mul_comm (Fintype.card F ^ (n-m))]

end
end OddMonic9
open OddMonic9

theorem Conjectures.TwinPrimes.OddmarkUnitFibers : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F],
      Odd (Fintype.card F) →
      let q : ℝ := (Fintype.card F : ℝ)
      let mkV : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      let mkM : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        Polynomial.X ^ k + mkV k c
      ∀ (N m : ℕ) (g : Polynomial F), 1 ≤ m → m ≤ N → g.Monic → g.natDegree = m →
        let phi : ℝ := ((Finset.univ : Finset (Fin m → F)).filter
          (fun r => IsCoprime (mkV m r) g)).card
        0 < phi ∧
        (((Finset.univ : Finset (Fin N → F)).filter (fun x => IsCoprime (mkM _ x) g)).card : ℝ) =
          phi * q^(N-m) ∧
        ∀ a : Polynomial F, ((Finset.univ : Finset (Fin N → F)).filter
          (fun x => g ∣ mkM _ x - a)).card = Fintype.card F ^ (N-m)) := by
  classical
  intro F _ _ _ q _mkV _mkM N m g hm hn hg hd phi
  have hc : 0 < phi := by
    have hp : (1 : Polynomial F).natDegree < m := by simpa
    apply Nat.cast_pos.mpr
    exact card_pos.mpr ⟨OddMonic9.read m 1,mem_filter.mpr ⟨mem_univ _,show
      IsCoprime (V (OddMonic9.read m 1)) g by rw [recV hp];exact isCoprime_one_left⟩⟩
  refine ⟨hc,?_,?_⟩
  · have ht := count hm hn hg hd (fun x => IsCoprime x g) (by
      intro a b
      constructor
      · intro h
        simpa using h.add_mul_left_left (-b)
      exact fun h => h.add_mul_left_left b)
    have he := congrArg (Nat.cast : ℕ → ℝ) ht
    rw [Nat.cast_mul,Nat.cast_pow] at he
    exact he
  intro a
  have ht := count hm hn hg hd (fun x => g ∣ x-a) (by
    intro x y
    rw [add_sub_right_comm]
    exact ⟨fun h => (dvd_add_left (dvd_mul_right g y)).mp h,
      fun h => dvd_add h (dvd_mul_right g y)⟩)
  have hr : (a %ₘ g).natDegree < m := by
    rw [← hd];exact natDegree_modByMonic_lt a hg (hg.natDegree_pos.mp (by omega))
  let u := OddMonic9.read m (a %ₘ g)
  have hu : V u = a %ₘ g := recV hr
  have he : ((univ : Finset (Fin m → F)).filter fun x => g ∣ V x-a) = {u} := by
    ext x
    rw [mem_filter,mem_singleton,and_iff_right (mem_univ _)]
    constructor
    · intro h
      apply inj
      rw [hu,← modByMonic_eq_of_dvd_sub hg h, (modByMonic_eq_self_iff hg).mpr
        (degree_lt_degree (by rw [hd];exact lo _ hm))]
    rintro rfl
    rw [hu,modByMonic_eq_sub_mul_div]
    exact ⟨-(a /ₘ g),by ring⟩
  rw [he,card_singleton,one_mul] at ht
  exact ht
