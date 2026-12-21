import Conjectures.AbelianCayleyHamilton.ProductAndQuotientEngine.Squares
import Conjectures.AbelianCayleyHamilton.ProductAndQuotientEngine.Expansion
import Conjectures.AbelianCayleyHamilton.ProductAndQuotientEngine.Close3
import Conjectures.AbelianCayleyHamilton.ProductAndQuotientEngine.Close4
import Conjectures.AbelianCayleyHamilton.ProductAndQuotientEngine.Grow3
import Conjectures.AbelianCayleyHamilton.ProductAndQuotientEngine.GrowLeft
import Conjectures.AbelianCayleyHamilton.ProductAndQuotientEngine.GrowRight

section

namespace HamDecomp.Strip

theorem build3010 (b : ℕ) : HasTiles 3 (layout 0 (1+2*b) 0) := by
  have h0 := base 3 0 0 [1,2] [⟨1,0,3,1⟩,⟨2,3,0,1⟩] (by decide +kernel) rfl
  have h1 := base 3 0 0 [] [] (by decide +kernel) rfl
  have h2 := base 3 0 0 [3] [⟨3,0,0,0⟩] (by decide +kernel) rfl
  have h3 := stretchOne stretcher3_1 (by decide +kernel) rfl b
  have h4 := base 3 6 0 [4] [⟨4,6,0,2⟩] (by decide +kernel) rfl
  have h5 := base 3 0 0 [] [] (by decide +kernel) rfl
  exact close (((((h0.append h1).append h2).append h3).append h4).append h5) prog3010

theorem build3011 (b c : ℕ) : HasTiles 3 (layout 0 (1+2*b) (1+2*c)) := by
  have h0 := base 3 0 0 [1,2] [⟨1,0,3,1⟩,⟨2,3,0,1⟩] (by decide +kernel) rfl
  have h1 := base 3 0 0 [] [] (by decide +kernel) rfl
  have h2 := base 3 0 0 [3] [⟨3,0,0,0⟩] (by decide +kernel) rfl
  have h3 := stretchOne stretcher3_1 (by decide +kernel) rfl b
  have h4 := base 3 6 5 [4] [⟨4,6,5,6⟩] (by decide +kernel) rfl
  have h5 := stretchOne stretcher3_2 (by decide +kernel) rfl c
  exact close (((((h0.append h1).append h2).append h3).append h4).append h5) prog3011

theorem build3012 (b c : ℕ) : HasTiles 3 (layout 0 (1+2*b) (2+2*c)) := by
  have h0 := base 3 0 0 [1,2] [⟨1,0,3,1⟩,⟨2,3,0,1⟩] (by decide +kernel) rfl
  have h1 := base 3 0 0 [] [] (by decide +kernel) rfl
  have h2 := base 3 0 0 [3] [⟨3,0,0,0⟩] (by decide +kernel) rfl
  have h3 := stretchOne stretcher3_1 (by decide +kernel) rfl b
  have h4 := base 3 6 5 [4] [⟨4,6,5,6⟩] (by decide +kernel) rfl
  have h5 := stretchTwo stretcher3_3 (by decide +kernel) rfl c ⟨0,6,0,2⟩ (by decide +kernel) rfl rfl
  exact close (((((h0.append h1).append h2).append h3).append h4).append h5) prog3012

theorem build3020 (b : ℕ) : HasTiles 3 (layout 0 (2+2*b) 0) := by
  have h0 := base 3 0 0 [1,2] [⟨1,0,3,1⟩,⟨2,3,0,1⟩] (by decide +kernel) rfl
  have h1 := base 3 0 0 [] [] (by decide +kernel) rfl
  have h2 := base 3 0 0 [3] [⟨3,0,0,0⟩] (by decide +kernel) rfl
  have h3 := stretchTwo stretcher3_1 (by decide +kernel) rfl b ⟨0,6,5,6⟩ (by decide +kernel) rfl rfl
  have h4 := base 3 5 0 [4] [⟨4,5,0,4⟩] (by decide +kernel) rfl
  have h5 := base 3 0 0 [] [] (by decide +kernel) rfl
  exact close (((((h0.append h1).append h2).append h3).append h4).append h5) prog3020

theorem build3021 (b c : ℕ) : HasTiles 3 (layout 0 (2+2*b) (1+2*c)) := by
  have h0 := base 3 0 0 [1,2] [⟨1,0,3,1⟩,⟨2,3,0,1⟩] (by decide +kernel) rfl
  have h1 := base 3 0 0 [] [] (by decide +kernel) rfl
  have h2 := base 3 0 0 [3] [⟨3,0,0,0⟩] (by decide +kernel) rfl
  have h3 := stretchTwo stretcher3_1 (by decide +kernel) rfl b ⟨0,6,5,6⟩ (by decide +kernel) rfl rfl
  have h4 := base 3 5 6 [4] [⟨4,5,6,6⟩] (by decide +kernel) rfl
  have h5 := stretchOne stretcher3_4 (by decide +kernel) rfl c
  exact close (((((h0.append h1).append h2).append h3).append h4).append h5) prog3021

theorem build3022 (b c : ℕ) : HasTiles 3 (layout 0 (2+2*b) (2+2*c)) := by
  have h0 := base 3 0 0 [1,2] [⟨1,0,3,1⟩,⟨2,3,0,1⟩] (by decide +kernel) rfl
  have h1 := base 3 0 0 [] [] (by decide +kernel) rfl
  have h2 := base 3 0 0 [3] [⟨3,0,0,0⟩] (by decide +kernel) rfl
  have h3 := stretchTwo stretcher3_1 (by decide +kernel) rfl b ⟨0,6,5,6⟩ (by decide +kernel) rfl rfl
  have h4 := base 3 5 6 [4] [⟨4,5,6,6⟩] (by decide +kernel) rfl
  have h5 := stretchTwo stretcher3_5 (by decide +kernel) rfl c ⟨0,5,0,4⟩ (by decide +kernel) rfl rfl
  exact close (((((h0.append h1).append h2).append h3).append h4).append h5) prog3022

theorem build3110 (a b : ℕ) : HasTiles 3 (layout (1+2*a) (1+2*b) 0) := by
  have h0 := base 3 0 0 [1,2] [⟨1,0,3,1⟩,⟨2,3,0,1⟩] (by decide +kernel) rfl
  have h1 := stretchOne stretcher3_0 (by decide +kernel) rfl a
  have h2 := base 3 5 0 [3] [⟨3,5,0,4⟩] (by decide +kernel) rfl
  have h3 := stretchOne stretcher3_1 (by decide +kernel) rfl b
  have h4 := base 3 6 0 [4] [⟨4,6,0,2⟩] (by decide +kernel) rfl
  have h5 := base 3 0 0 [] [] (by decide +kernel) rfl
  exact close (((((h0.append h1).append h2).append h3).append h4).append h5) prog3110

theorem build3111 (a b c : ℕ) : HasTiles 3 (layout (1+2*a) (1+2*b) (1+2*c)) := by
  have h0 := base 3 0 0 [1,2] [⟨1,0,3,1⟩,⟨2,3,0,1⟩] (by decide +kernel) rfl
  have h1 := stretchOne stretcher3_0 (by decide +kernel) rfl a
  have h2 := base 3 5 0 [3] [⟨3,5,0,4⟩] (by decide +kernel) rfl
  have h3 := stretchOne stretcher3_1 (by decide +kernel) rfl b
  have h4 := base 3 6 5 [4] [⟨4,6,5,6⟩] (by decide +kernel) rfl
  have h5 := stretchOne stretcher3_2 (by decide +kernel) rfl c
  exact close (((((h0.append h1).append h2).append h3).append h4).append h5) prog3111

theorem build3112 (a b c : ℕ) : HasTiles 3 (layout (1+2*a) (1+2*b) (2+2*c)) := by
  have h0 := base 3 0 0 [1,2] [⟨1,0,3,1⟩,⟨2,3,0,1⟩] (by decide +kernel) rfl
  have h1 := stretchOne stretcher3_0 (by decide +kernel) rfl a
  have h2 := base 3 5 0 [3] [⟨3,5,0,4⟩] (by decide +kernel) rfl
  have h3 := stretchOne stretcher3_1 (by decide +kernel) rfl b
  have h4 := base 3 6 5 [4] [⟨4,6,5,6⟩] (by decide +kernel) rfl
  have h5 := stretchTwo stretcher3_3 (by decide +kernel) rfl c ⟨0,6,0,2⟩ (by decide +kernel) rfl rfl
  exact close (((((h0.append h1).append h2).append h3).append h4).append h5) prog3112

theorem build3120 (a b : ℕ) : HasTiles 3 (layout (1+2*a) (2+2*b) 0) := by
  have h0 := base 3 0 0 [1,2] [⟨1,0,3,1⟩,⟨2,3,0,1⟩] (by decide +kernel) rfl
  have h1 := stretchOne stretcher3_0 (by decide +kernel) rfl a
  have h2 := base 3 5 0 [3] [⟨3,5,0,4⟩] (by decide +kernel) rfl
  have h3 := stretchTwo stretcher3_1 (by decide +kernel) rfl b ⟨0,6,5,6⟩ (by decide +kernel) rfl rfl
  have h4 := base 3 5 0 [4] [⟨4,5,0,4⟩] (by decide +kernel) rfl
  have h5 := base 3 0 0 [] [] (by decide +kernel) rfl
  exact close (((((h0.append h1).append h2).append h3).append h4).append h5) prog3120

theorem build3121 (a b c : ℕ) : HasTiles 3 (layout (1+2*a) (2+2*b) (1+2*c)) := by
  have h0 := base 3 0 0 [1,2] [⟨1,0,3,1⟩,⟨2,3,0,1⟩] (by decide +kernel) rfl
  have h1 := stretchOne stretcher3_0 (by decide +kernel) rfl a
  have h2 := base 3 5 0 [3] [⟨3,5,0,4⟩] (by decide +kernel) rfl
  have h3 := stretchTwo stretcher3_1 (by decide +kernel) rfl b ⟨0,6,5,6⟩ (by decide +kernel) rfl rfl
  have h4 := base 3 5 6 [4] [⟨4,5,6,6⟩] (by decide +kernel) rfl
  have h5 := stretchOne stretcher3_4 (by decide +kernel) rfl c
  exact close (((((h0.append h1).append h2).append h3).append h4).append h5) prog3121

theorem build3122 (a b c : ℕ) : HasTiles 3 (layout (1+2*a) (2+2*b) (2+2*c)) := by
  have h0 := base 3 0 0 [1,2] [⟨1,0,3,1⟩,⟨2,3,0,1⟩] (by decide +kernel) rfl
  have h1 := stretchOne stretcher3_0 (by decide +kernel) rfl a
  have h2 := base 3 5 0 [3] [⟨3,5,0,4⟩] (by decide +kernel) rfl
  have h3 := stretchTwo stretcher3_1 (by decide +kernel) rfl b ⟨0,6,5,6⟩ (by decide +kernel) rfl rfl
  have h4 := base 3 5 6 [4] [⟨4,5,6,6⟩] (by decide +kernel) rfl
  have h5 := stretchTwo stretcher3_5 (by decide +kernel) rfl c ⟨0,5,0,4⟩ (by decide +kernel) rfl rfl
  exact close (((((h0.append h1).append h2).append h3).append h4).append h5) prog3122

theorem build3210 (a b : ℕ) : HasTiles 3 (layout (2+2*a) (1+2*b) 0) := by
  have h0 := base 3 0 0 [1,2] [⟨1,0,3,1⟩,⟨2,3,0,1⟩] (by decide +kernel) rfl
  have h1 := stretchTwo stretcher3_1 (by decide +kernel) rfl a ⟨0,6,5,6⟩ (by decide +kernel) rfl rfl
  have h2 := base 3 5 0 [3] [⟨3,5,0,4⟩] (by decide +kernel) rfl
  have h3 := stretchOne stretcher3_1 (by decide +kernel) rfl b
  have h4 := base 3 6 0 [4] [⟨4,6,0,2⟩] (by decide +kernel) rfl
  have h5 := base 3 0 0 [] [] (by decide +kernel) rfl
  exact close (((((h0.append h1).append h2).append h3).append h4).append h5) prog3210

theorem build3211 (a b c : ℕ) : HasTiles 3 (layout (2+2*a) (1+2*b) (1+2*c)) := by
  have h0 := base 3 0 0 [1,2] [⟨1,0,3,1⟩,⟨2,3,0,1⟩] (by decide +kernel) rfl
  have h1 := stretchTwo stretcher3_1 (by decide +kernel) rfl a ⟨0,6,5,6⟩ (by decide +kernel) rfl rfl
  have h2 := base 3 5 0 [3] [⟨3,5,0,4⟩] (by decide +kernel) rfl
  have h3 := stretchOne stretcher3_1 (by decide +kernel) rfl b
  have h4 := base 3 6 5 [4] [⟨4,6,5,6⟩] (by decide +kernel) rfl
  have h5 := stretchOne stretcher3_2 (by decide +kernel) rfl c
  exact close (((((h0.append h1).append h2).append h3).append h4).append h5) prog3211

theorem build3212 (a b c : ℕ) : HasTiles 3 (layout (2+2*a) (1+2*b) (2+2*c)) := by
  have h0 := base 3 0 0 [1,2] [⟨1,0,3,1⟩,⟨2,3,0,1⟩] (by decide +kernel) rfl
  have h1 := stretchTwo stretcher3_1 (by decide +kernel) rfl a ⟨0,6,5,6⟩ (by decide +kernel) rfl rfl
  have h2 := base 3 5 0 [3] [⟨3,5,0,4⟩] (by decide +kernel) rfl
  have h3 := stretchOne stretcher3_1 (by decide +kernel) rfl b
  have h4 := base 3 6 5 [4] [⟨4,6,5,6⟩] (by decide +kernel) rfl
  have h5 := stretchTwo stretcher3_3 (by decide +kernel) rfl c ⟨0,6,0,2⟩ (by decide +kernel) rfl rfl
  exact close (((((h0.append h1).append h2).append h3).append h4).append h5) prog3212

theorem build3220 (a b : ℕ) : HasTiles 3 (layout (2+2*a) (2+2*b) 0) := by
  have h0 := base 3 0 0 [1,2] [⟨1,0,3,1⟩,⟨2,3,0,1⟩] (by decide +kernel) rfl
  have h1 := stretchTwo stretcher3_1 (by decide +kernel) rfl a ⟨0,6,5,6⟩ (by decide +kernel) rfl rfl
  have h2 := base 3 5 0 [3] [⟨3,5,0,4⟩] (by decide +kernel) rfl
  have h3 := stretchTwo stretcher3_1 (by decide +kernel) rfl b ⟨0,6,5,6⟩ (by decide +kernel) rfl rfl
  have h4 := base 3 5 0 [4] [⟨4,5,0,4⟩] (by decide +kernel) rfl
  have h5 := base 3 0 0 [] [] (by decide +kernel) rfl
  exact close (((((h0.append h1).append h2).append h3).append h4).append h5) prog3220

theorem build3221 (a b c : ℕ) : HasTiles 3 (layout (2+2*a) (2+2*b) (1+2*c)) := by
  have h0 := base 3 0 0 [1,2] [⟨1,0,3,1⟩,⟨2,3,0,1⟩] (by decide +kernel) rfl
  have h1 := stretchTwo stretcher3_1 (by decide +kernel) rfl a ⟨0,6,5,6⟩ (by decide +kernel) rfl rfl
  have h2 := base 3 5 0 [3] [⟨3,5,0,4⟩] (by decide +kernel) rfl
  have h3 := stretchTwo stretcher3_1 (by decide +kernel) rfl b ⟨0,6,5,6⟩ (by decide +kernel) rfl rfl
  have h4 := base 3 5 6 [4] [⟨4,5,6,6⟩] (by decide +kernel) rfl
  have h5 := stretchOne stretcher3_4 (by decide +kernel) rfl c
  exact close (((((h0.append h1).append h2).append h3).append h4).append h5) prog3221

theorem build3222 (a b c : ℕ) : HasTiles 3 (layout (2+2*a) (2+2*b) (2+2*c)) := by
  have h0 := base 3 0 0 [1,2] [⟨1,0,3,1⟩,⟨2,3,0,1⟩] (by decide +kernel) rfl
  have h1 := stretchTwo stretcher3_1 (by decide +kernel) rfl a ⟨0,6,5,6⟩ (by decide +kernel) rfl rfl
  have h2 := base 3 5 0 [3] [⟨3,5,0,4⟩] (by decide +kernel) rfl
  have h3 := stretchTwo stretcher3_1 (by decide +kernel) rfl b ⟨0,6,5,6⟩ (by decide +kernel) rfl rfl
  have h4 := base 3 5 6 [4] [⟨4,5,6,6⟩] (by decide +kernel) rfl
  have h5 := stretchTwo stretcher3_5 (by decide +kernel) rfl c ⟨0,5,0,4⟩ (by decide +kernel) rfl rfl
  exact close (((((h0.append h1).append h2).append h3).append h4).append h5) prog3222

theorem build4010 (b : ℕ) : HasTiles 4 (layout 0 (1+2*b) 0) := by
  have h0 := base 4 0 0 [1,2] [⟨1,0,3,1⟩,⟨2,3,0,1⟩] (by decide +kernel) rfl
  have h1 := base 4 0 0 [] [] (by decide +kernel) rfl
  have h2 := base 4 0 9 [3] [⟨3,0,9,8⟩] (by decide +kernel) rfl
  have h3 := stretchOne stretcher4_13 (by decide +kernel) rfl b
  have h4 := base 4 6 0 [4] [⟨4,6,0,2⟩] (by decide +kernel) rfl
  have h5 := base 4 0 0 [] [] (by decide +kernel) rfl
  exact close (((((h0.append h1).append h2).append h3).append h4).append h5) prog4010

theorem build4011 (b c : ℕ) : HasTiles 4 (layout 0 (1+2*b) (1+2*c)) := by
  have h0 := base 4 1 1 [1,2] [⟨1,1,14,5⟩,⟨2,14,1,5⟩] (by decide +kernel) rfl
  have h1 := base 4 1 1 [] [] (by decide +kernel) rfl
  have h2 := base 4 1 8 [3] [⟨3,1,8,8⟩] (by decide +kernel) rfl
  have h3 := stretchOne stretcher4_9 (by decide +kernel) rfl b
  have h4 := base 4 1 14 [4] [⟨4,1,14,10⟩] (by decide +kernel) rfl
  have h5 := stretchOne stretcher4_22 (by decide +kernel) rfl c
  exact close (((((h0.append h1).append h2).append h3).append h4).append h5) prog4011

theorem build4012 (b c : ℕ) : HasTiles 4 (layout 0 (1+2*b) (2+2*c)) := by
  have h0 := base 4 9 0 [1,2] [⟨1,9,3,9⟩,⟨2,3,0,1⟩] (by decide +kernel) rfl
  have h1 := base 4 0 0 [] [] (by decide +kernel) rfl
  have h2 := base 4 0 0 [3] [⟨3,0,0,0⟩] (by decide +kernel) rfl
  have h3 := stretchOne stretcher4_0 (by decide +kernel) rfl b
  have h4 := base 4 6 9 [4] [⟨4,6,9,10⟩] (by decide +kernel) rfl
  have h5 := stretchTwo stretcher4_14 (by decide +kernel) rfl c ⟨0,12,9,12⟩ (by decide +kernel) rfl rfl
  exact close (((((h0.append h1).append h2).append h3).append h4).append h5) prog4012

theorem build4020 (b : ℕ) : HasTiles 4 (layout 0 (2+2*b) 0) := by
  have h0 := base 4 0 9 [1,2] [⟨1,0,3,1⟩,⟨2,3,9,9⟩] (by decide +kernel) rfl
  have h1 := base 4 9 9 [] [] (by decide +kernel) rfl
  have h2 := base 4 9 0 [3] [⟨3,9,0,8⟩] (by decide +kernel) rfl
  have h3 := stretchTwo stretcher4_2 (by decide +kernel) rfl b ⟨0,12,15,14⟩ (by decide +kernel) rfl rfl
  have h4 := base 4 15 0 [4] [⟨4,15,0,10⟩] (by decide +kernel) rfl
  have h5 := base 4 0 0 [] [] (by decide +kernel) rfl
  exact close (((((h0.append h1).append h2).append h3).append h4).append h5) prog4020

theorem build4021 (b c : ℕ) : HasTiles 4 (layout 0 (2+2*b) (1+2*c)) := by
  have h0 := base 4 0 0 [1,2] [⟨1,0,3,1⟩,⟨2,3,0,1⟩] (by decide +kernel) rfl
  have h1 := base 4 0 0 [] [] (by decide +kernel) rfl
  have h2 := base 4 0 9 [3] [⟨3,0,9,8⟩] (by decide +kernel) rfl
  have h3 := stretchTwo stretcher4_14 (by decide +kernel) rfl b ⟨0,12,6,6⟩ (by decide +kernel) rfl rfl
  have h4 := base 4 6 9 [4] [⟨4,6,9,10⟩] (by decide +kernel) rfl
  have h5 := stretchOne stretcher4_12 (by decide +kernel) rfl c
  exact close (((((h0.append h1).append h2).append h3).append h4).append h5) prog4021

theorem build4022 (b c : ℕ) : HasTiles 4 (layout 0 (2+2*b) (2+2*c)) := by
  have h0 := base 4 1 1 [1,2] [⟨1,1,2,1⟩,⟨2,2,1,1⟩] (by decide +kernel) rfl
  have h1 := base 4 1 1 [] [] (by decide +kernel) rfl
  have h2 := base 4 1 8 [3] [⟨3,1,8,8⟩] (by decide +kernel) rfl
  have h3 := stretchTwo stretcher4_10 (by decide +kernel) rfl b ⟨0,4,2,2⟩ (by decide +kernel) rfl rfl
  have h4 := base 4 2 13 [4] [⟨4,2,13,10⟩] (by decide +kernel) rfl
  have h5 := stretchTwo stretcher4_21 (by decide +kernel) rfl c ⟨0,14,1,10⟩ (by decide +kernel) rfl rfl
  exact close (((((h0.append h1).append h2).append h3).append h4).append h5) prog4022

theorem build4110 (a b : ℕ) : HasTiles 4 (layout (1+2*a) (1+2*b) 0) := by
  have h0 := base 4 1 13 [1,2] [⟨1,1,2,1⟩,⟨2,2,13,5⟩] (by decide +kernel) rfl
  have h1 := stretchOne stretcher4_20 (by decide +kernel) rfl a
  have h2 := base 4 8 1 [3] [⟨3,8,1,8⟩] (by decide +kernel) rfl
  have h3 := stretchOne stretcher4_4 (by decide +kernel) rfl b
  have h4 := base 4 14 1 [4] [⟨4,14,1,10⟩] (by decide +kernel) rfl
  have h5 := base 4 1 1 [] [] (by decide +kernel) rfl
  exact close (((((h0.append h1).append h2).append h3).append h4).append h5) prog4110

theorem build4111 (a b c : ℕ) : HasTiles 4 (layout (1+2*a) (1+2*b) (1+2*c)) := by
  have h0 := base 4 12 0 [1,2] [⟨1,12,3,5⟩,⟨2,3,0,1⟩] (by decide +kernel) rfl
  have h1 := stretchOne stretcher4_1 (by decide +kernel) rfl a
  have h2 := base 4 9 0 [3] [⟨3,9,0,8⟩] (by decide +kernel) rfl
  have h3 := stretchOne stretcher4_2 (by decide +kernel) rfl b
  have h4 := base 4 12 3 [4] [⟨4,12,3,10⟩] (by decide +kernel) rfl
  have h5 := stretchOne stretcher4_5 (by decide +kernel) rfl c
  exact close (((((h0.append h1).append h2).append h3).append h4).append h5) prog4111

theorem build4112 (a b c : ℕ) : HasTiles 4 (layout (1+2*a) (1+2*b) (2+2*c)) := by
  have h0 := base 4 1 13 [1,2] [⟨1,1,2,1⟩,⟨2,2,13,5⟩] (by decide +kernel) rfl
  have h1 := stretchOne stretcher4_20 (by decide +kernel) rfl a
  have h2 := base 4 8 1 [3] [⟨3,8,1,8⟩] (by decide +kernel) rfl
  have h3 := stretchOne stretcher4_4 (by decide +kernel) rfl b
  have h4 := base 4 14 1 [4] [⟨4,14,1,10⟩] (by decide +kernel) rfl
  have h5 := stretchTwo stretcher4_3 (by decide +kernel) rfl c ⟨0,8,1,8⟩ (by decide +kernel) rfl rfl
  exact close (((((h0.append h1).append h2).append h3).append h4).append h5) prog4112

theorem build4120 (a b : ℕ) : HasTiles 4 (layout (1+2*a) (2+2*b) 0) := by
  have h0 := base 4 0 0 [1,2] [⟨1,0,3,1⟩,⟨2,3,0,1⟩] (by decide +kernel) rfl
  have h1 := stretchOne stretcher4_1 (by decide +kernel) rfl a
  have h2 := base 4 9 0 [3] [⟨3,9,0,8⟩] (by decide +kernel) rfl
  have h3 := stretchTwo stretcher4_2 (by decide +kernel) rfl b ⟨0,12,15,14⟩ (by decide +kernel) rfl rfl
  have h4 := base 4 15 0 [4] [⟨4,15,0,10⟩] (by decide +kernel) rfl
  have h5 := base 4 0 0 [] [] (by decide +kernel) rfl
  exact close (((((h0.append h1).append h2).append h3).append h4).append h5) prog4120

theorem build4121 (a b c : ℕ) : HasTiles 4 (layout (1+2*a) (2+2*b) (1+2*c)) := by
  have h0 := base 4 1 13 [1,2] [⟨1,1,2,1⟩,⟨2,2,13,5⟩] (by decide +kernel) rfl
  have h1 := stretchOne stretcher4_20 (by decide +kernel) rfl a
  have h2 := base 4 8 1 [3] [⟨3,8,1,8⟩] (by decide +kernel) rfl
  have h3 := stretchTwo stretcher4_3 (by decide +kernel) rfl b ⟨0,8,7,10⟩ (by decide +kernel) rfl rfl
  have h4 := base 4 7 8 [4] [⟨4,7,8,10⟩] (by decide +kernel) rfl
  have h5 := stretchOne stretcher4_9 (by decide +kernel) rfl c
  exact close (((((h0.append h1).append h2).append h3).append h4).append h5) prog4121

theorem build4122 (a b c : ℕ) : HasTiles 4 (layout (1+2*a) (2+2*b) (2+2*c)) := by
  have h0 := base 4 0 6 [1,2] [⟨1,0,3,1⟩,⟨2,3,6,3⟩] (by decide +kernel) rfl
  have h1 := stretchOne stretcher4_7 (by decide +kernel) rfl a
  have h2 := base 4 0 9 [3] [⟨3,0,9,8⟩] (by decide +kernel) rfl
  have h3 := stretchTwo stretcher4_14 (by decide +kernel) rfl b ⟨0,12,3,10⟩ (by decide +kernel) rfl rfl
  have h4 := base 4 3 12 [4] [⟨4,3,12,10⟩] (by decide +kernel) rfl
  have h5 := stretchTwo stretcher4_17 (by decide +kernel) rfl c ⟨0,6,0,2⟩ (by decide +kernel) rfl rfl
  exact close (((((h0.append h1).append h2).append h3).append h4).append h5) prog4122

theorem build4210 (a b : ℕ) : HasTiles 4 (layout (2+2*a) (1+2*b) 0) := by
  have h0 := base 4 0 6 [1,2] [⟨1,0,3,1⟩,⟨2,3,6,3⟩] (by decide +kernel) rfl
  have h1 := stretchTwo stretcher4_8 (by decide +kernel) rfl a ⟨0,12,0,4⟩ (by decide +kernel) rfl rfl
  have h2 := base 4 0 9 [3] [⟨3,0,9,8⟩] (by decide +kernel) rfl
  have h3 := stretchOne stretcher4_13 (by decide +kernel) rfl b
  have h4 := base 4 6 0 [4] [⟨4,6,0,2⟩] (by decide +kernel) rfl
  have h5 := base 4 0 0 [] [] (by decide +kernel) rfl
  exact close (((((h0.append h1).append h2).append h3).append h4).append h5) prog4210

theorem build4211 (a b c : ℕ) : HasTiles 4 (layout (2+2*a) (1+2*b) (1+2*c)) := by
  have h0 := base 4 1 13 [1,2] [⟨1,1,2,1⟩,⟨2,2,13,5⟩] (by decide +kernel) rfl
  have h1 := stretchTwo stretcher4_20 (by decide +kernel) rfl a ⟨0,8,1,8⟩ (by decide +kernel) rfl rfl
  have h2 := base 4 1 8 [3] [⟨3,1,8,8⟩] (by decide +kernel) rfl
  have h3 := stretchOne stretcher4_9 (by decide +kernel) rfl b
  have h4 := base 4 1 14 [4] [⟨4,1,14,10⟩] (by decide +kernel) rfl
  have h5 := stretchOne stretcher4_22 (by decide +kernel) rfl c
  exact close (((((h0.append h1).append h2).append h3).append h4).append h5) prog4211

theorem build4212 (a b c : ℕ) : HasTiles 4 (layout (2+2*a) (1+2*b) (2+2*c)) := by
  have h0 := base 4 6 15 [1,2] [⟨1,6,9,5⟩,⟨2,9,15,13⟩] (by decide +kernel) rfl
  have h1 := stretchTwo stretcher4_23 (by decide +kernel) rfl a ⟨0,12,9,12⟩ (by decide +kernel) rfl rfl
  have h2 := base 4 9 0 [3] [⟨3,9,0,8⟩] (by decide +kernel) rfl
  have h3 := stretchOne stretcher4_2 (by decide +kernel) rfl b
  have h4 := base 4 12 3 [4] [⟨4,12,3,10⟩] (by decide +kernel) rfl
  have h5 := stretchTwo stretcher4_5 (by decide +kernel) rfl c ⟨0,12,6,6⟩ (by decide +kernel) rfl rfl
  exact close (((((h0.append h1).append h2).append h3).append h4).append h5) prog4212

theorem build4220 (a b : ℕ) : HasTiles 4 (layout (2+2*a) (2+2*b) 0) := by
  have h0 := base 4 0 6 [1,2] [⟨1,0,3,1⟩,⟨2,3,6,3⟩] (by decide +kernel) rfl
  have h1 := stretchTwo stretcher4_8 (by decide +kernel) rfl a ⟨0,12,9,12⟩ (by decide +kernel) rfl rfl
  have h2 := base 4 9 0 [3] [⟨3,9,0,8⟩] (by decide +kernel) rfl
  have h3 := stretchTwo stretcher4_2 (by decide +kernel) rfl b ⟨0,12,15,14⟩ (by decide +kernel) rfl rfl
  have h4 := base 4 15 0 [4] [⟨4,15,0,10⟩] (by decide +kernel) rfl
  have h5 := base 4 0 0 [] [] (by decide +kernel) rfl
  exact close (((((h0.append h1).append h2).append h3).append h4).append h5) prog4220

theorem build4221 (a b c : ℕ) : HasTiles 4 (layout (2+2*a) (2+2*b) (1+2*c)) := by
  have h0 := base 4 0 6 [1,2] [⟨1,0,3,1⟩,⟨2,3,6,3⟩] (by decide +kernel) rfl
  have h1 := stretchTwo stretcher4_8 (by decide +kernel) rfl a ⟨0,12,0,4⟩ (by decide +kernel) rfl rfl
  have h2 := base 4 0 9 [3] [⟨3,0,9,8⟩] (by decide +kernel) rfl
  have h3 := stretchTwo stretcher4_14 (by decide +kernel) rfl b ⟨0,12,6,6⟩ (by decide +kernel) rfl rfl
  have h4 := base 4 6 9 [4] [⟨4,6,9,10⟩] (by decide +kernel) rfl
  have h5 := stretchOne stretcher4_12 (by decide +kernel) rfl c
  exact close (((((h0.append h1).append h2).append h3).append h4).append h5) prog4221

theorem build4222 (a b c : ℕ) : HasTiles 4 (layout (2+2*a) (2+2*b) (2+2*c)) := by
  have h0 := base 4 1 1 [1,2] [⟨1,1,2,1⟩,⟨2,2,1,1⟩] (by decide +kernel) rfl
  have h1 := stretchTwo stretcher4_3 (by decide +kernel) rfl a ⟨0,8,1,8⟩ (by decide +kernel) rfl rfl
  have h2 := base 4 1 8 [3] [⟨3,1,8,8⟩] (by decide +kernel) rfl
  have h3 := stretchTwo stretcher4_10 (by decide +kernel) rfl b ⟨0,4,2,2⟩ (by decide +kernel) rfl rfl
  have h4 := base 4 2 13 [4] [⟨4,2,13,10⟩] (by decide +kernel) rfl
  have h5 := stretchTwo stretcher4_21 (by decide +kernel) rfl c ⟨0,14,1,10⟩ (by decide +kernel) rfl rfl
  exact close (((((h0.append h1).append h2).append h3).append h4).append h5) prog4222

lemma lenForms (n : ℕ) : n = 0 ∨ (∃ k, n = 1+2*k) ∨ ∃ k, n = 2+2*k := by
  by_cases z : n = 0
  · exact Or.inl z
  by_cases h : n % 2 = 1
  · exact Or.inr (Or.inl ⟨n/2,by omega⟩)
  exact Or.inr (Or.inr ⟨n/2-1,by omega⟩)

theorem existTiles {m : ℕ} [NeZero m] (hm : m = 3 ∨ m = 4) (a b c : ℕ) (hb : 1 ≤ b) :
    HasTiles m (layout a b c) := by
  have bs := (lenForms b).resolve_left (by omega)
  rcases hm with rfl|rfl <;>
    rcases lenForms a with rfl|⟨a,rfl⟩|⟨a,rfl⟩ <;>
    rcases bs with ⟨b,rfl⟩|⟨b,rfl⟩ <;>
    rcases lenForms c with rfl|⟨c,rfl⟩|⟨c,rfl⟩
  · exact build3010 b
  · exact build3011 b c
  · exact build3012 b c
  · exact build3020 b
  · exact build3021 b c
  · exact build3022 b c
  · exact build3110 a b
  · exact build3111 a b c
  · exact build3112 a b c
  · exact build3120 a b
  · exact build3121 a b c
  · exact build3122 a b c
  · exact build3210 a b
  · exact build3211 a b c
  · exact build3212 a b c
  · exact build3220 a b
  · exact build3221 a b c
  · exact build3222 a b c
  · exact build4010 b
  · exact build4011 b c
  · exact build4012 b c
  · exact build4020 b
  · exact build4021 b c
  · exact build4022 b c
  · exact build4110 a b
  · exact build4111 a b c
  · exact build4112 a b c
  · exact build4120 a b
  · exact build4121 a b c
  · exact build4122 a b c
  · exact build4210 a b
  · exact build4211 a b c
  · exact build4212 a b c
  · exact build4220 a b
  · exact build4221 a b c
  · exact build4222 a b c
end HamDecomp.Strip

end

section


namespace HamDecomp
open SimpleGraph Equiv
variable {V : Type} [Fintype V] [DecidableEq V] {G R B : SimpleGraph V} {t v x u w : V}

theorem expansion_base {ρ : Perm V} {xs : List V} {a b c m : ℕ} [NeZero m]
    (hc : Cylinder G R B t v x u w ρ xs a b c) (hm : m = 3 ∨ m = 4)
    (pair : ∀ (g : V → Strip.Tile) (Q : SimpleGraph (Fin m × V)), Strip.Assign t v x u ρ m g →
      Blue B v t x u Q → Strip.Pair G ρ g t v x u Q) :
    Expandable G t v x u m := by
  obtain ⟨Q,hq⟩ := blue_exists hc.toSetup hm
  obtain ⟨g,ha,hf⟩ := Strip.assignment hc (Strip.existTiles hm a b c hc.hb)
  obtain ⟨P,T,hp,ht,hp2,ht2,rest⟩ := pair g Q ha hq
  exact ⟨P,Q,T,Strip.connected hc ha hf hp,hq.con,Strip.connected hc ha hf ht,hp2,hq.two,ht2,rest⟩

theorem expansion_all (hc : Setup G R B t v x u w)
    (h0 : ∀ n : ℕ, ∀ [NeZero n], n = 3 ∨ n = 4 → Expandable G t v x u n)
    (m : ℕ) : ∀ [NeZero m], 3 ≤ m → Expandable G t v x u m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro nz hm
    by_cases h : m ≤ 4
    · exact h0 m (by omega)
    have hz : NeZero (m-2) := ⟨by omega⟩
    have he := expand_step hc (show 3 ≤ m-2 by omega)
      (ih (m-2) (by omega) (by omega))
    simpa only [Nat.sub_add_cancel (show 2 ≤ m by omega)] using he

theorem expansion_finish (m : ℕ) [NeZero m] (hm : 3 ≤ m)
    (h : Expandable G t v x u m) :
    HasHamiltonDecomp (boxProd (cycleGraph m) G) 3 := by
  obtain ⟨P,Q,T,p,q,r,a,b,c,hcov,hpq,hpt,hqt,_⟩ := h
  apply (perm_iff _ _ ?_).mpr (threeDecomp p q r a b c hcov hpq hpt hqt)
  have h : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨t⟩
  rw [Fintype.card_prod,Fintype.card_fin]
  exact le_trans hm (Nat.le_mul_of_pos_right _ h)

end HamDecomp

end

section

namespace HamDecomp
open SimpleGraph

theorem fourToSix (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (m : ℕ) (hm : 3 ≤ m) (hd : HasHamiltonDecomp G 2) :
    HasHamiltonDecomp (boxProd (cycleGraph m) G) 3 := by
  obtain ⟨R,B,t,v,x,u,w,ρ,xs,a,b,c,h⟩ := cylinder_of_decomp hd
  have hn : NeZero m := ⟨by omega⟩
  refine expansion_finish m hm (expansion_all h.toSetup ?_ m hm)
  intro n nz start
  exact expansion_base h start (fun _ _ ha hb => Strip.pair_exists h start ha hb)

end HamDecomp

end


theorem Conjectures.AbelianCayleyHamilton.ProductAndQuotientEngine : (
by
  let HasHamiltonDecomp : ∀ {V : Type} [DecidableEq V], (SimpleGraph V → ℕ → Prop) :=
    fun {V} _ G k =>
      ∃ (u : Fin k → V) (c : ∀ i, G.Walk (u i) (u i)),
        (∀ i, (c i).IsHamiltonianCycle) ∧
        (∀ i j, (i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges)) ∧
        (∀ e ∈ G.edgeSet, ∃ i, e ∈ (c i).edges)
  exact
    (∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A),
      ((SimpleGraph.addCayley (S : Set A)).Connected ↔ AddSubgroup.closure (S : Set A) = ⊤)) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ),
      3 ≤ Fintype.card V →
      (HasHamiltonDecomp G k ↔
        ∃ (π : Fin k → Equiv.Perm V),
          (∀ i, (π i).IsCycleOn (Set.univ : Set V)) ∧
          (∀ i x, G.Adj x (π i x)) ∧
          (∀ i j, (i ≠ j → ∀ x, π j x ≠ π i x ∧ π j x ≠ (π i)⁻¹ x)) ∧
          (∀ e ∈ G.edgeSet, ∃ i x, e = s(x, π i x)))) ∧
    (∀ m n : ℕ, 3 ≤ m → 3 ≤ n →
      HasHamiltonDecomp (SimpleGraph.boxProd (SimpleGraph.cycleGraph m) (SimpleGraph.cycleGraph n)) 2) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (m : ℕ),
      3 ≤ m → HasHamiltonDecomp G 2 →
      HasHamiltonDecomp (SimpleGraph.boxProd (SimpleGraph.cycleGraph m) G) 3) ∧
    (∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A]
        (K : AddSubgroup A) (S : Finset A) (k : ℕ),
      (0 : A) ∉ S → (∀ s ∈ S, -s ∈ S) → (∀ s ∈ S, s ∉ K) →
      Set.InjOn ⇑(QuotientAddGroup.mk' K) (S : Set A) →
      3 ≤ Nat.card (A ⧸ K) →
      (∃ (σ : Fin k → Equiv.Perm (A ⧸ K)) (step : Fin k → (A ⧸ K) → A),
        (∀ i, (σ i).IsCycleOn (Set.univ : Set (A ⧸ K))) ∧
        (∀ i q, step i q ∈ S) ∧
        (∀ i q, QuotientAddGroup.mk' K (step i q) = σ i q - q) ∧
        (∀ i j, i ≠ j → ∀ q, σ j q ≠ σ i q ∧ σ j q ≠ (σ i)⁻¹ q) ∧
        (∀ e ∈ (SimpleGraph.addCayley (⇑(QuotientAddGroup.mk' K) '' (S : Set A))).edgeSet,
          ∃ i q, e = s(q, σ i q)) ∧
        (∀ i, AddSubgroup.closure ({finsum (step i)} : Set A) = K)) →
      HasHamiltonDecomp (SimpleGraph.addCayley (S : Set A)) k) ∧
    (∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A]
        (K : AddSubgroup A) (a b : A),
      AddSubgroup.closure ({a} : Set A) = K → 3 ≤ Nat.card K →
      AddSubgroup.closure ({QuotientAddGroup.mk' K b} : Set (A ⧸ K)) = ⊤ →
      3 ≤ Nat.card (A ⧸ K) →
      HasHamiltonDecomp (SimpleGraph.addCayley ({a, -a, b, -b} : Set A)) 2)
) :=
  by
  exact ⟨HamDecomp.connected_iff, fun _ _ _ G k h => HamDecomp.perm_iff G k h, HamDecomp.plain, HamDecomp.fourToSix, HamDecomp.quotient_lift, HamDecomp.twisted⟩
