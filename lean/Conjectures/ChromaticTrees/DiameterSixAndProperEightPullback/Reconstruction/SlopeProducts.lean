module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.Ring.Defs

section

public section


namespace DiameterSix.Slope
noncomputable section

abbrev Wing := ℕ × Multiset ℕ

abbrev wingType (w : Wing) : ℕ × ℕ := (w.2.card, w.1)

abbrev product {R : Type*} [CommRing R] (pool : Multiset ℕ) (z t α : R) : R :=
  (pool.map (fun j => 1 - (1-t*α)*z^(j+1))).prod

abbrev branch {R : Type*} [CommRing R] (w : Wing) (x z t η α : R) : R :=
  product w.2 z t 1 - (1-t*α) * (x^w.2.card*z^w.1) * product w.2 z t η

abbrev twoProducts {R : Type*} [CommRing R] (direct excess : ℕ) (c : Multiset ℕ) (w : Multiset Wing)
    (x z t η : R) : R :=
  product c z t 1 * (w.map (fun v => branch v x z t η 1)).prod -
    (1-t) * (x^excess*z^direct) * product c z t η * (w.map (fun v => branch v x z t η η)).prod

abbrev totalPool (p : Multiset ℕ) (W : Multiset Wing) : Multiset ℕ := p+(W.map Prod.snd).sum

end
end DiameterSix.Slope
end
end
