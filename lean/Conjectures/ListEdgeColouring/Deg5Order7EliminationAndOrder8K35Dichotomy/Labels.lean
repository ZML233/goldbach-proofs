import Conjectures.ListEdgeColouring.Deg5Order7EliminationAndOrder8K35Dichotomy.Paint

open scoped Classical
noncomputable section
namespace D5
variable {V E : Type} {g : E → Sym2 V} {S : Finset E}

def match3 := ∃ f : Fin 6 ↪ V, (∀ i, f i∈act g S) ∧
    ¬has g S (f 0) (f 1) ∧ ¬has g S (f 2) (f 3) ∧ ¬has g S (f 4) (f 5)
def match4 := ∃ f : Fin 8 ↪ V, (∀ i, f i∈act g S) ∧
    ¬has g S (f 0) (f 1) ∧ ¬has g S (f 2) (f 3) ∧ ¬has g S (f 4) (f 5) ∧ ¬has g S (f 6) (f 7)
def cut35 := ∃ A ⊆ act g S, A.card=3 ∧ ∀a∈A,∀b∈act g S \ A,has g S a b

lemma not_same (hl : Loop g) {x y : V} (h : has g S x y) : x≠y := by
  obtain ⟨e,_,he⟩:=h
  exact fun eq=>hl e (he ▸ Sym2.mk_isDiag_iff.mpr eq)

lemma has_symm {x y : V} : has g S x y → has g S y x := by
  rintro ⟨e,he,eq⟩;exact ⟨e,he,eq.trans Sym2.eq_swap⟩

private lemma checkCodes {n : ℕ} (F : Fin n→Fin 8) (x y : Fin n)
    (ne : x ≠ y) (inj : Function.Injective F) (h : forbid (F x) (F y)) :
    (F x=0 ∧ F y=1) ∨ (F x=1 ∧ F y=0) ∨ (F x=2 ∧ F y=3) ∨ (F x=3 ∧ F y=2) ∨
    (F x=4 ∧ F y=5) ∨ (F x=5 ∧ F y=4) ∨ (F x=6 ∧ F y=7) ∨ (F x=7 ∧ F y=6) := by
  have pairs : ∀u v:Fin 8, u≠v → u.val/2=v.val/2 →
      (u=0 ∧ v=1) ∨ (u=1 ∧ v=0) ∨ (u=2 ∧ v=3) ∨ (u=3 ∧ v=2) ∨
      (u=4 ∧ v=5) ∨ (u=5 ∧ v=4) ∨ (u=6 ∧ v=7) ∨ (u=7 ∧ v=6) := by decide +kernel
  exact pairs _ _ (inj.ne ne) h

lemma paint7 (solve : ColorHost) (hl : Loop g) (hs : simple g S) (L:E→Finset ℕ)
    (hL:Exact S L) (hc:(act g S).card=7) (m:match3 (g:=g) (S:=S)) : Sol g S L := by
  classical
  obtain ⟨f,mem,h01,h23,h45⟩:=m
  let f' : Fin 6 ↪ ↥(act g S) := ⟨fun i=>⟨f i,mem i⟩,fun _ _ h=>f.injective (congrArg Subtype.val h)⟩
  have free : ∃z:↥(act g S), z∉Set.range f' := by
    by_contra! h
    have sur : Function.Surjective f' := fun x=>h x
    have hh := Fintype.card_le_of_surjective f' sur
    simp [hc] at hh
  obtain ⟨z,hz⟩:=free
  let p := Fin.Embedding.snoc f' hz
  have pb : Function.Bijective p := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨p.injective,by simp [hc]⟩
  let o := Equiv.ofBijective p pb
  let q := o.symm.toEmbedding.trans (Fin.castSuccEmb : Fin 7 ↪ Fin 8)
  apply paint solve hs L hL q
  intro x y adj forb
  let i := o.symm x
  let j := o.symm y
  have ij : i≠j := fun h=>not_same hl adj (congrArg Subtype.val (o.symm.injective h))
  have h := checkCodes (fun a:Fin 7=>a.castSucc) i j ij (Fin.castSucc_injective _) forb
  have adj' : has g S (p i).val (p j).val := by
    change has g S (o (o.symm x)).val (o (o.symm y)).val;simpa using adj
  have F (a:Fin 6) : (p a.castSucc).val=f a := congrArg Subtype.val (Fin.Embedding.snoc_castSucc (ha:=hz) (i:=a))
  have N01 : ¬has g S (p 0).val (p 1).val := by
    rw [←(show (0:Fin 6).castSucc=(0:Fin 7) by decide), ←(show (1:Fin 6).castSucc=(1:Fin 7) by decide), F, F];exact h01
  have N23 : ¬has g S (p 2).val (p 3).val := by
    rw [←(show (2:Fin 6).castSucc=(2:Fin 7) by decide), ←(show (3:Fin 6).castSucc=(3:Fin 7) by decide), F, F];exact h23
  have N45 : ¬has g S (p 4).val (p 5).val := by
    rw [←(show (4:Fin 6).castSucc=(4:Fin 7) by decide), ←(show (5:Fin 6).castSucc=(5:Fin 7) by decide), F, F];exact h45
  revert adj'
  generalize i = u at h ⊢
  generalize j = v at h ⊢
  fin_cases u <;> fin_cases v <;> norm_num at h <;> first
    | exact N01 | exact N23 | exact N45
    | exact fun he=>N01 (has_symm he) | exact fun he=>N23 (has_symm he)
    | exact fun he=>N45 (has_symm he) | contradiction

lemma paint8 (solve : ColorHost) (hl : Loop g) (hs : simple g S) (L:E→Finset ℕ)
    (hL:Exact S L) (hc:(act g S).card=8) (m:match4 (g:=g) (S:=S)) : Sol g S L := by
  classical
  obtain ⟨f,mem,h01,h23,h45,h67⟩:=m
  let p : Fin 8 ↪ ↥(act g S) := ⟨fun i=>⟨f i,mem i⟩,fun _ _ h=>f.injective (congrArg Subtype.val h)⟩
  have pb : Function.Bijective p := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨p.injective,by simp [hc]⟩
  let o := Equiv.ofBijective p pb
  apply paint solve hs L hL o.symm.toEmbedding
  intro x y adj forb
  let i := o.symm x
  let j := o.symm y
  have ij : i≠j := fun h=>not_same hl adj (congrArg Subtype.val (o.symm.injective h))
  have pairs := checkCodes id i j ij Function.injective_id forb
  have h : has g S (f i) (f j) := by
    change has g S (o (o.symm x)).val (o (o.symm y)).val
    simpa using adj
  rcases pairs with H|H|H|H|H|H|H|H <;> obtain ⟨hi,hj⟩:=H <;>
    simp only [id_eq] at hi hj <;> rw [hi,hj] at h <;> first
      | exact h01 h | exact h23 h | exact h45 h | exact h67 h
      | exact h01 (has_symm h) | exact h23 (has_symm h) | exact h45 (has_symm h) | exact h67 (has_symm h)

end D5
