import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring
open scoped BigOperators

theorem Conjectures.Goldbach.Hpz56aFiber : by
  classical
  exact
    ∀ (d e b w : ℕ), 0 < d → 0 < e → 0 < b → Nat.Coprime w b →
      let P := (Finset.range d).product (Finset.range e)
      let S := P.filter (fun p =>
        (p.1 * e * b) % (d*e*b) = (p.2 * d * b + w*d*e) % (d*e*b))
      S.card = if b ∣ Nat.lcm d e then Nat.gcd d e else 0
:= by
  intro d e b w hd he hb hw
  dsimp only
  let g := Nat.gcd d e
  let L := Nat.lcm d e
  let u := d/g
  let v := e/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left e hd
  have hd' : u*g=d := Nat.div_mul_cancel (Nat.gcd_dvd_left d e)
  have he' : v*g=e := Nat.div_mul_cancel (Nat.gcd_dvd_right d e)
  have hgL : g*L=d*e := Nat.gcd_mul_lcm _ _
  have hL : 0 < L := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd.ne' he.ne')
  have hvd : v*d=L := by
    apply Nat.mul_left_cancel hg
    rw [hgL,← he']
    ring
  have hue : u*e=L := by
    apply Nat.mul_left_cancel hg
    rw [hgL,← hd']
    ring
  have hbase (p q : ℕ) :
      (p*e*b) % (d*e*b) = (q*d*b+w*d*e) % (d*e*b) ↔
      (p*v*b) % (L*b) = (q*u*b+w*L) % (L*b) := by
    have h1 : p*e*b = g*(p*v*b) := by rw [← he']; ring
    have h2 : q*d*b+w*d*e = g*(q*u*b+w*L) := by
      calc
        _ = q*(u*g)*b+w*(g*L) := by rw [hd', hgL]; ring
        _ = _ := by ring
    have h3 : d*e*b = g*(L*b) := by rw [← hgL]; ring
    rw [h1,h2,h3,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left]
    exact ⟨Nat.mul_left_cancel hg, fun h => congrArg (g*·) h⟩
  by_cases hbL : b ∣ L
  · rw [ite_eq_left hbL]
    let a := w*(L/b)
    have ha : a*b=w*L := by dsimp [a]; rw [mul_assoc,Nat.div_mul_cancel hbL]
    have hnorm (p q : ℕ) :
        (p*e*b) % (d*e*b) = (q*d*b+w*d*e) % (d*e*b) ↔
        (p*v) % L = (q*u+a) % L := by
      rw [hbase,← ha,← add_mul, mul_comm (p*v) b,mul_comm (q*u+a) b,mul_comm L b,
        Nat.mul_mod_mul_left,Nat.mul_mod_mul_left]
      exact ⟨Nat.mul_left_cancel hb,fun h => congrArg (b*·) h⟩
    let : NeZero d := ⟨hd.ne'⟩
    let : NeZero e := ⟨he.ne'⟩
    let : NeZero L := ⟨hL.ne'⟩
    let V : ℤ →+ ZMod L := (AddMonoidHom.mulLeft (v : ZMod L)).comp (Int.castAddHom _)
    let U : ℤ →+ ZMod L := (AddMonoidHom.mulLeft (u : ZMod L)).comp (Int.castAddHom _)
    have Hv : V d = 0 := by
      change (v : ZMod L) * ((d : ℤ) : ZMod L) = 0
      rw [Int.cast_natCast, ← Nat.cast_mul,hvd,ZMod.natCast_self]
    have Hu : U e = 0 := by
      change (u : ZMod L) * ((e : ℤ) : ZMod L) = 0
      rw [Int.cast_natCast, ← Nat.cast_mul,hue,ZMod.natCast_self]
    let V' := ZMod.lift d ⟨V,Hv⟩
    let U' := ZMod.lift e ⟨U,Hu⟩
    let f : ZMod d × ZMod e →+ ZMod L :=
      V'.comp (AddMonoidHom.fst _ _) - U'.comp (AddMonoidHom.snd _ _)
    have hf (p q : ℤ) : f (p,q) = (v : ZMod L) * p - (u : ZMod L) * q := by
      change V' (p : ZMod d) - U' (q : ZMod e) = _
      rw [ZMod.lift_coe,ZMod.lift_coe]
      rfl
    have hsurj : Function.Surjective f := by
      have huv : Nat.Coprime v u := (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left e hd)).symm
      have hh := Nat.gcd_eq_gcd_ab v u
      rw [huv.gcd_eq_one] at hh
      intro z
      obtain ⟨j,rfl⟩ := ZMod.intCast_surjective z
      refine ⟨((Nat.gcdA v u*j : ℤ),(-Nat.gcdB v u*j : ℤ)),?_⟩
      rw [hf,Int.cast_mul,Int.cast_mul,Int.cast_neg]
      have hh' : (1 : ZMod L) = v*(Nat.gcdA v u : ZMod L)+u*(Nat.gcdB v u : ZMod L) := by
        simpa using congrArg (fun x : ℤ => (x : ZMod L)) hh
      calc
        _ = ((v : ZMod L)*(Nat.gcdA v u : ZMod L)+(u : ZMod L)*(Nat.gcdB v u : ZMod L))*j := by ring
        _ = _ := by rw [← hh',one_mul]
    let C := fun z : ZMod L => (Finset.univ.filter (fun x => f x=z)).card
    have hC : ∀ z, C z = g := by
      intro z
      have hcard := Finset.card_eq_sum_card_fiberwise (f := f)
        (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      have heq : (∑ y : ZMod L, C y) = ∑ _ : ZMod L, C z :=
        Finset.sum_congr rfl fun y _ => AddMonoidHom.card_fiber_eq_of_mem_range f
          (hsurj y) (hsurj z)
      rw [heq] at hcard
      simp [Fintype.card_prod,ZMod.card] at hcard
      apply Nat.mul_left_cancel hL
      calc
        L*C z = d*e := hcard.symm
        _ = L*g := by rw [mul_comm L g,hgL]
    change _ = g
    rw [← hC (a : ZMod L)]
    apply Finset.card_bij' (fun x _ => ((x.1 : ZMod d),(x.2 : ZMod e)))
      (fun x _ => (x.1.val,x.2.val))
    · intro x hx
      simp only [Finset.mem_filter] at hx
      apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      have hh := (hnorm x.1 x.2).mp hx.2
      have hz := (ZMod.natCast_eq_natCast_iff' (x.1*v) (x.2*u+a) L).mpr hh
      push_cast at hz
      rw [← Int.cast_natCast (R := ZMod d),← Int.cast_natCast (R := ZMod e),hf]
      push_cast
      apply sub_eq_iff_eq_add.mpr
      simpa [mul_comm, add_comm] using hz
    · intro x hx
      have hfx := (Finset.mem_filter.mp hx).2
      have hh : f ((x.1.val : ℕ),(x.2.val : ℕ)) = (a : ZMod L) := by simpa using hfx
      rw [← Int.cast_natCast (R := ZMod d), ← Int.cast_natCast (R := ZMod e), hf] at hh
      push_cast at hh
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _),
        Finset.mem_range.mpr (ZMod.val_lt _)⟩,(hnorm _ _).mpr ?_⟩
      apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
      push_cast
      simpa [mul_comm,add_comm] using (sub_eq_iff_eq_add.mp hh)
    · intro x hx
      simp only [Finset.mem_filter] at hx
      exact Prod.ext (by simp [ZMod.val_natCast,Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_product.mp hx.1).1)])
        (by simp [ZMod.val_natCast,Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_product.mp hx.1).2)])
    · intro x hx
      simp
  · rw [ite_eq_right hbL]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have h := (hbase x.1 x.2).mp (Finset.mem_filter.mp hx).2
    have hh := congrArg (· % b) h
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_left b L),Nat.mod_mod_of_dvd _ (dvd_mul_left b L)] at hh
    have hv : (w*L) % b = 0 := by
      simpa [Nat.add_mod] using hh.symm
    exact hbL (hw.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero hv))

