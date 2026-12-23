import Conjectures.ListEdgeColouring.Deg5Order7EliminationAndOrder8K35Dichotomy.Frame
namespace DegFiveSmall
theorem no8_11_4 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 11 4) : False :=
  sound X (.swap 3 4) h (by decide +kernel)

theorem no8_7_1016 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 7 1016) : False :=
  sound X (.split 10 (.split 11 (.split 12 (.low 1) (.swap 4 7)) (.swap 4 6)) (.swap 4 5)) h (by decide +kernel)

theorem no8_519_65016 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 519 65016) : False :=
  sound X (.split 16 (.split 17 (.low 2) (.swap 5 7)) (.swap 5 6)) h (by decide +kernel)

theorem no8_33287_1015288 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 33287 1015288) : False :=
  sound X (.split 20 (.split 21 (.low 3) (.swap 6 7)) (.split 21 (.split 22 (.split 23 (.split 24 (.low 4) (.mat 16423120)) (.split 24 (.split 25 (.split 26 (.low 5) (.mat 16394952)) (.split 26 (.low 7) (.mat 16394952))) (.mat 16423120))) (.split 23 (.split 24 (.split 25 (.split 26 (.low 7) (.mat 16394952)) (.split 26 (.low 7) (.gap 0 5))) (.mat 16423120)) (.split 24 (.split 25 (.split 26 (.low 7) (.mat 16394952)) (.split 26 (.low 7) (.gap 0 5))) (.gap 0 4)))) (.split 22 (.split 23 (.split 24 (.low 4) (.mat 16423120)) (.mat 14588112)) (.split 23 (.split 24 (.split 25 (.split 26 (.split 27 (.low 6) (.mat 16137352)) (.mat 16394952)) (.mat 14559944)) (.mat 16423120)) (.mat 14588112))))) h (by decide +kernel)

theorem no8_557575_491000 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 557575 491000) : False :=
  sound X (.split 20 (.split 21 (.split 22 (.split 23 (.split 24 (.low 4) (.swap 6 7)) (.split 24 (.split 25 (.split 26 (.low 7) (.split 27 (.low 6) (.mat 16133320))) (.split 26 (.low 7) (.gap 0 5))) (.split 25 (.split 26 (.split 27 (.low 6) (.mat 16133320)) (.swap 6 7)) (.split 26 (.split 27 (.low 7) (.mat 16133320)) (.gap 0 5))))) (.split 23 (.split 24 (.split 25 (.low 6) (.gap 0 5)) (.swap 6 7)) (.split 24 (.split 25 (.split 26 (.low 7) (.gap 0 5)) (.gap 0 5)) (.gap 0 4)))) (.swap 2 3)) (.swap 2 3)) h (by decide +kernel)

theorem no8_295431_228856 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 295431 228856) : False :=
  sound X (.swap 2 3) h (by decide +kernel)

theorem no8_164359_97784 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 164359 97784) : False :=
  sound X (.swap 6 7) h (by decide +kernel)

theorem no8_98823_163320 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 98823 163320) : False :=
  sound X (.split 18 (.split 19 (.split 20 (.split 21 (.low 3) (.split 22 (.split 23 (.split 24 (.low 4) (.split 25 (.split 26 (.low 5) (.mat 16398984)) (.mat 14559944))) (.mat 14588112)) (.mat 12523728))) (.swap 5 6)) (.split 20 (.split 21 (.split 22 (.split 23 (.split 24 (.low 4) (.mat 16193744)) (.split 24 (.split 25 (.split 26 (.low 7) (.mat 16398984)) (.split 26 (.low 7) (.gap 0 5))) (.mat 16193744))) (.split 23 (.split 24 (.split 25 (.split 26 (.low 7) (.gap 0 5)) (.gap 0 5)) (.mat 16193744)) (.split 24 (.split 25 (.split 26 (.low 7) (.gap 0 5)) (.gap 0 5)) (.gap 0 4)))) (.split 22 (.split 23 (.split 24 (.low 4) (.mat 16193744)) (.mat 14588112)) (.mat 12523728))) (.split 21 (.split 22 (.split 23 (.split 24 (.low 4) (.mat 16423120)) (.swap 5 6)) (.split 23 (.split 24 (.split 25 (.split 26 (.low 7) (.gap 0 5)) (.gap 0 5)) (.mat 16423120)) (.split 24 (.split 25 (.split 26 (.low 7) (.gap 0 5)) (.gap 0 5)) (.gap 0 4)))) (.gap 2 3)))) (.swap 2 3)) h (by decide +kernel)

theorem no8_229895_32248 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 229895 32248) : False :=
  sound X (.split 18 (.split 19 (.split 20 (.split 21 (.low 3) (.swap 5 7)) (.swap 5 6)) (.split 20 (.split 21 (.split 22 (.split 23 (.split 24 (.low 4) (.mat 16193744)) (.mat 14129360)) (.split 23 (.split 24 (.split 25 (.split 26 (.split 27 (.low 6) (.mat 16133320)) (.gap 0 5)) (.gap 0 5)) (.gap 2 4)) (.gap 2 4))) (.gap 2 3)) (.gap 2 3))) (.swap 2 3)) h (by decide +kernel)

theorem no8_16903_507384 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 16903 507384) : False :=
  sound X (.split 19 (.split 20 (.split 21 (.low 3) (.swap 5 7)) (.swap 5 6)) (.split 20 (.split 21 (.split 22 (.split 23 (.split 24 (.split 25 (.low 6) (.split 26 (.low 7) (.split 27 (.low 6) (.mat 16129232)))) (.swap 6 7)) (.split 24 (.split 25 (.split 26 (.low 5) (.split 27 (.low 6) (.mat 16129232))) (.split 26 (.low 7) (.split 27 (.low 7) (.mat 16129232)))) (.gap 0 4))) (.split 23 (.split 24 (.split 25 (.low 6) (.split 26 (.low 7) (.gap 0 5))) (.gap 0 4)) (.gap 0 4))) (.swap 6 7)) (.split 21 (.split 22 (.split 23 (.split 24 (.split 25 (.split 26 (.low 5) (.mat 16390864)) (.split 26 (.low 7) (.mat 16390864))) (.split 25 (.split 26 (.low 5) (.mat 16390864)) (.split 26 (.split 27 (.low 7) (.mat 16129232)) (.mat 16390864)))) (.swap 5 6)) (.split 23 (.split 24 (.split 25 (.split 26 (.low 7) (.mat 16390864)) (.split 26 (.low 7) (.gap 0 5))) (.gap 0 4)) (.gap 0 4))) (.split 22 (.split 23 (.split 24 (.split 25 (.split 26 (.low 5) (.mat 16390864)) (.mat 14555856)) (.gap 3 4)) (.gap 3 4)) (.gap 3 4))))) h (by decide +kernel)

theorem no8_279047_245240 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 279047 245240) : False :=
  sound X (.split 19 (.split 20 (.split 21 (.split 22 (.split 23 (.split 24 (.cut 224) (.gap 0 4)) (.gap 0 4)) (.gap 0 4)) (.swap 1 3)) (.swap 1 3)) (.swap 1 3)) h (by decide +kernel)

theorem no8_147975_114168 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 147975 114168) : False :=
  sound X (.swap 1 2) h (by decide +kernel)

theorem no8_82439_48632 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 82439 48632) : False :=
  sound X (.swap 1 2) h (by decide +kernel)

theorem no8_49671_15864 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 49671 15864) : False :=
  sound X (.swap 1 2) h (by decide +kernel)

theorem no8_8711_7672 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 8711 7672) : False :=
  sound X (.swap 1 2) h (by decide +kernel)

theorem no8_4615_3576 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 4615 3576) : False :=
  sound X (.swap 5 7) h (by decide +kernel)

end DegFiveSmall
