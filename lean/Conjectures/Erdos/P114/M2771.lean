import Conjectures.Erdos.P114.M2764
import Conjectures.Erdos.P114.M2766
section
namespace EHP.Certificates.FineStrip
def sexticV {K : Type*} [CommRing K] (q t h H : K) (pair : Bool) : K :=
  (if pair then 0 else 2*q*h*H^4+4*t*h^3*H^2+6000*h^5) + 1800*h^2*H^3
def sexticW {K : Type*} [CommRing K] (q t h H : K) : K :=
  2*q*H^5+3600*h*H^4+12*t*h^2*H^3+30000*h^4*H
def sexticZ {K : Type*} [CommRing K] (t h H : K) : K :=
  3600*H^5+24*t*h*H^4+120000*h^3*H^2
def sexticCaps (q t : ℚ) : ℕ → ℚ
  | 2 => q/1000
  | 3 => 600/1000
  | 4 => t/1000
  | 6 => 1000/1000
  | _ => 0
private theorem sextic_constant (q t h H v y Y : ℚ) (hH : 0<H) (hY : 0<Y) (pair : Bool) :
    EHP.hasseStripConstant 5 6 1 (EHP.hasseCoeffBound 6 1 (sexticCaps q t))
      (h/H) (v/1000*(y/Y)) pair =
    (v*y*H^5-Y*sexticV q t h H pair)/(6000*Y*H^5) := by
  cases pair <;> norm_num [EHP.hasseStripConstant,EHP.evenSliceTail,EHP.hasseCoeffBound,
    EHP.hasseRatio,sexticCaps,sexticV,Finset.sum_range_succ,Nat.choose] <;>
    field_simp [hH.ne',hY.ne'] <;> ring
private theorem sextic_first (q t h H Y : ℚ) (hH : 0<H) (hY : 0<Y) :
    EHP.hasseHeightCoefficient 5 1 (EHP.hasseCoeffBound 6 1 (sexticCaps q t)) (h/H) =
    (Y*sexticW q t h H)/(6000*Y*H^5) := by
  norm_num [EHP.hasseHeightCoefficient,EHP.hasseCoeffBound,EHP.hasseRatio,
    sexticCaps,sexticW,Finset.sum_range_succ,Nat.choose]
  field_simp [hH.ne',hY.ne']; ring
private theorem sextic_second (q t h H Y : ℚ) (hH : 0<H) (hY : 0<Y) :
    2*EHP.hasseHeightCoefficient 5 2 (EHP.hasseCoeffBound 6 1 (sexticCaps q t)) (h/H) =
    (Y*sexticZ t h H)/(6000*Y*H^5) := by
  norm_num [EHP.hasseHeightCoefficient,EHP.hasseCoeffBound,EHP.hasseRatio,
    sexticCaps,sexticZ,Finset.sum_range_succ,Nat.choose]
  field_simp [hH.ne',hY.ne']; ring
def sexticStripNumerators {K : Type*} [CommRing K] [LinearOrder K]
    (H X Y A q t v b h x y a : K) (pair : Bool) : Prop :=
  clearedStripTest 5 H X (6000*A) (6000*Y*H^5) h x
    (-8*a*(if 0≤a then b else t))
    (v*y*H^5-Y*sexticV q t h H pair) (Y*sexticW q t h H) (Y*sexticZ t h H)
private theorem sextic_test_rat (H X Y A q t v b h x y a : ℚ) (pair : Bool)
    (hH : 0<H) (hX : 0<X) (hY : 0<Y) (hA : 0<A)
    (test : sexticStripNumerators H X Y A q t v b h x y a pair) :
    EHP.hasseGridTest 5 1 (sexticCaps q t) (h/H) (x/X) (v/1000*(y/Y))
      (correction (EHP.hasseRatio ℚ 6 1 4) (b/1000) (sexticCaps q t 4) (a/A)) pair := by
  have h := signed_of_cleared_strip (m:=5) (by decide) (by decide) _ _ _ _ _ _ _ _ _ _
    hH hX (by positivity : 0<6000*A) (by positivity : 0<6000*Y*H^5) test
  have corr : correction (EHP.hasseRatio ℚ 6 1 4) (b/1000) (sexticCaps q t 4) (a/A) =
      (-8*a*(if 0≤a then b else t))/(6000*A) := by
    by_cases ha : 0≤a
    · have hp := div_nonneg ha hA.le
      norm_num [correction,ha,hp,EHP.hasseRatio,sexticCaps,Nat.choose]; ring
    · have hp : ¬0≤a/A := not_le.mpr (div_neg_of_neg_of_pos (lt_of_not_ge ha) hA)
      norm_num [correction,ha,hp,EHP.hasseRatio,sexticCaps,Nat.choose]; ring
  unfold EHP.hasseGridTest
  dsimp only
  rw [sextic_constant q t _ H v y Y hH hY pair,
    sextic_first q t _ H Y hH hY,sextic_second q t _ H Y hH hY,corr]
  exact h
def Grid.sexticTest (g : Grid) (q t v b : ℤ) (s : Bin) (h : ℕ) (pair : Bool) : Prop :=
  sexticStripNumerators (g.heightDen:ℤ) g.xDen g.yDen g.prodDen q t v b h s.x s.y s.prod pair
instance (g : Grid) (q t v b : ℤ) (s : Bin) (h : ℕ) (pair : Bool) :
    Decidable (g.sexticTest q t v b s h pair) := by
  unfold Grid.sexticTest sexticStripNumerators
  infer_instance
theorem Grid.sexticTest_sound (g : Grid) (q t v b : ℤ) (s : Bin) (h : ℕ) (pair : Bool)
    (hH : 0<g.heightDen) (hX : 0<g.xDen) (hY : 0<g.yDen) (hA : 0<g.prodDen)
    (test : g.sexticTest q t v b s h pair) :
    g.test 5 1 (sexticCaps q t) ((v:ℚ)/1000) ((b:ℚ)/1000) s h pair := by
  unfold Grid.sexticTest sexticStripNumerators at test
  have certified := clearedStripTest_cast _ _ _ _ _ _ _ _ _ _ _ test
  apply sextic_test_rat _ _ _ _ _ _ _ _ _ _ _ _ pair
    (by exact_mod_cast hH) (by exact_mod_cast hX) (by exact_mod_cast hY) (by exact_mod_cast hA)
  unfold sexticStripNumerators
  by_cases ha : 0≤s.prod
  · have hr : (0:ℚ)≤(s.prod:ℚ) := by exact_mod_cast ha
    cases pair <;> simpa [ha,hr,sexticV,sexticW,sexticZ] using certified
  · have hr : ¬(0:ℚ)≤(s.prod:ℚ) := by exact_mod_cast ha
    cases pair <;> simpa [ha,hr,sexticV,sexticW,sexticZ] using certified
def Grid.sexticValid (g : Grid) (q t v b : ℤ) (s : Bin) (h : ℕ×ℕ) : Prop :=
  h.1≤h.2 ∧ (0<h.1 → g.sexticTest q t v b s h.1 false) ∧
    (0<h.2 → g.sexticTest q t v b s h.2 true)
instance (g : Grid) (q t v b : ℤ) (s : Bin) (h : ℕ×ℕ) :
    Decidable (g.sexticValid q t v b s h) := by unfold Grid.sexticValid; infer_instance
theorem Grid.sexticValid_sound (g : Grid) (q t v b : ℤ) (s : Bin) (h : ℕ×ℕ)
    (hH : 0<g.heightDen) (hX : 0<g.xDen) (hY : 0<g.yDen) (hA : 0<g.prodDen)
    (ok : g.sexticValid q t v b s h) :
    g.valid 5 1 (sexticCaps q t) ((v:ℚ)/1000) ((b:ℚ)/1000) s h :=
  ⟨ok.1,fun pos => g.sexticTest_sound q t v b s h.1 false hH hX hY hA (ok.2.1 pos),
    fun pos => g.sexticTest_sound q t v b s h.2 true hH hX hY hA (ok.2.2 pos)⟩
end EHP.Certificates.FineStrip
end
section
namespace EHP.Certificates.FineStrip
def septicV {K : Type*} [CommRing K] (t h H : K) (pair : Bool) : K :=
  (if pair then 0 else 850*h*H^5+2640*h^3*H^3) +
    813*h^2*H^4+5*t*h^4*H^2+7000*h^6
def septicW {K : Type*} [CommRing K] (t h H : K) : K :=
  850*H^6+1626*h*H^5+7920*h^2*H^4+20*t*h^3*H^3+42000*h^5*H
def septicZ {K : Type*} [CommRing K] (t h H : K) : K :=
  1626*H^6+15840*h*H^5+60*t*h^2*H^4+210000*h^4*H^2
def septicCaps (t : ℚ) : ℕ → ℚ
  | 2 => 425/1000
  | 3 => 271/1000
  | 4 => 660/1000
  | 5 => t/1000
  | 7 => 1000/1000
  | _ => 0
private theorem septic_constant (t h H v y Y : ℚ) (hH : 0<H) (hY : 0<Y) (pair : Bool) :
    EHP.hasseStripConstant 6 7 1 (EHP.hasseCoeffBound 7 1 (septicCaps t))
      (h/H) (v/1000*(y/Y)) pair =
    (v*y*H^6-Y*septicV t h H pair)/(7000*Y*H^6) := by
  cases pair <;> norm_num [EHP.hasseStripConstant,EHP.evenSliceTail,EHP.hasseCoeffBound,
    EHP.hasseRatio,septicCaps,septicV,Finset.sum_range_succ,Nat.choose] <;>
    field_simp [hH.ne',hY.ne'] <;> ring
private theorem septic_first (t h H Y : ℚ) (hH : 0<H) (hY : 0<Y) :
    EHP.hasseHeightCoefficient 6 1 (EHP.hasseCoeffBound 7 1 (septicCaps t)) (h/H) =
    (Y*septicW t h H)/(7000*Y*H^6) := by
  norm_num [EHP.hasseHeightCoefficient,EHP.hasseCoeffBound,EHP.hasseRatio,
    septicCaps,septicW,Finset.sum_range_succ,Nat.choose]
  field_simp [hH.ne',hY.ne']
  ring
private theorem septic_second (t h H Y : ℚ) (hH : 0<H) (hY : 0<Y) :
    2*EHP.hasseHeightCoefficient 6 2 (EHP.hasseCoeffBound 7 1 (septicCaps t)) (h/H) =
    (Y*septicZ t h H)/(7000*Y*H^6) := by
  norm_num [EHP.hasseHeightCoefficient,EHP.hasseCoeffBound,EHP.hasseRatio,
    septicCaps,septicZ,Finset.sum_range_succ,Nat.choose]
  field_simp [hH.ne',hY.ne']
  ring
def septicStripNumerators {K : Type*} [CommRing K] [LinearOrder K]
    (H X Y A t v b h x y a : K) (pair : Bool) : Prop :=
  clearedStripTest 6 H X (7000*A) (7000*Y*H^6) h x
    (-10*a*(if 0≤a then b else t))
    (v*y*H^6-Y*septicV t h H pair) (Y*septicW t h H) (Y*septicZ t h H)
private theorem septic_test_rat (H X Y A t v b h x y a : ℚ) (pair : Bool)
    (hH : 0<H) (hX : 0<X) (hY : 0<Y) (hA : 0<A)
    (test : septicStripNumerators H X Y A t v b h x y a pair) :
    EHP.hasseGridTest 6 1 (septicCaps t) (h/H) (x/X) (v/1000*(y/Y))
      (correction (EHP.hasseRatio ℚ 7 1 5) (b/1000) (septicCaps t 5) (a/A)) pair := by
  have h := signed_of_cleared_strip (m:=6) (by decide) (by decide) _ _ _ _ _ _ _ _ _ _
    hH hX (by positivity : 0<7000*A) (by positivity : 0<7000*Y*H^6) test
  have corr : correction (EHP.hasseRatio ℚ 7 1 5) (b/1000) (septicCaps t 5) (a/A) =
      (-10*a*(if 0≤a then b else t))/(7000*A) := by
    by_cases ha : 0≤a
    · have hp := div_nonneg ha hA.le
      norm_num [correction,ha,hp,EHP.hasseRatio,septicCaps,Nat.choose]
      ring
    · have hp : ¬0≤a/A := not_le.mpr (div_neg_of_neg_of_pos (lt_of_not_ge ha) hA)
      norm_num [correction,ha,hp,EHP.hasseRatio,septicCaps,Nat.choose]
      ring
  unfold EHP.hasseGridTest
  dsimp only
  rw [septic_constant t _ H v y Y hH hY pair,
    septic_first t _ H Y hH hY,septic_second t _ H Y hH hY,corr]
  exact h
def Grid.septicTest (g : Grid) (t v b : ℤ) (s : Bin) (h : ℕ) (pair : Bool) : Prop :=
  septicStripNumerators (g.heightDen:ℤ) g.xDen g.yDen g.prodDen t v b h s.x s.y s.prod pair
instance (g : Grid) (t v b : ℤ) (s : Bin) (h : ℕ) (pair : Bool) :
    Decidable (g.septicTest t v b s h pair) := by
  unfold Grid.septicTest septicStripNumerators
  infer_instance
theorem Grid.septicTest_sound (g : Grid) (t v b : ℤ) (s : Bin) (h : ℕ) (pair : Bool)
    (hH : 0<g.heightDen) (hX : 0<g.xDen) (hY : 0<g.yDen) (hA : 0<g.prodDen)
    (test : g.septicTest t v b s h pair) :
    g.test 6 1 (septicCaps t) ((v:ℚ)/1000) ((b:ℚ)/1000) s h pair := by
  unfold Grid.septicTest septicStripNumerators at test
  have certified := clearedStripTest_cast _ _ _ _ _ _ _ _ _ _ _ test
  apply septic_test_rat _ _ _ _ _ _ _ _ _ _ _ pair
    (by exact_mod_cast hH) (by exact_mod_cast hX) (by exact_mod_cast hY) (by exact_mod_cast hA)
  unfold septicStripNumerators
  by_cases ha : 0≤s.prod
  · have hr : (0:ℚ)≤(s.prod:ℚ) := by exact_mod_cast ha
    cases pair <;> simpa [ha,hr,septicV,septicW,septicZ] using certified
  · have hr : ¬(0:ℚ)≤(s.prod:ℚ) := by exact_mod_cast ha
    cases pair <;> simpa [ha,hr,septicV,septicW,septicZ] using certified
def Grid.septicValid (g : Grid) (t v b : ℤ) (s : Bin) (h : ℕ×ℕ) : Prop :=
  h.1≤h.2 ∧ (0<h.1 → g.septicTest t v b s h.1 false) ∧
    (0<h.2 → g.septicTest t v b s h.2 true)
instance (g : Grid) (t v b : ℤ) (s : Bin) (h : ℕ×ℕ) :
    Decidable (g.septicValid t v b s h) := by unfold Grid.septicValid; infer_instance
theorem Grid.septicValid_sound (g : Grid) (t v b : ℤ) (s : Bin) (h : ℕ×ℕ)
    (hH : 0<g.heightDen) (hX : 0<g.xDen) (hY : 0<g.yDen) (hA : 0<g.prodDen)
    (ok : g.septicValid t v b s h) :
    g.valid 6 1 (septicCaps t) ((v:ℚ)/1000) ((b:ℚ)/1000) s h :=
  ⟨ok.1,fun pos => g.septicTest_sound t v b s h.1 false hH hX hY hA (ok.2.1 pos),
    fun pos => g.septicTest_sound t v b s h.2 true hH hX hY hA (ok.2.2 pos)⟩
end EHP.Certificates.FineStrip
end
