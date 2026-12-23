import Conjectures.ListEdgeColouring.Deg5Order7EliminationAndOrder8K35Dichotomy.Frame
namespace DegFiveSmall
theorem no8_4487_3704 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 4487 3704) : False :=
  sound X (.swap 0 1) h (by decide +kernel)

theorem no8_2439_1656 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 2439 1656) : False :=
  sound X (.swap 0 1) h (by decide +kernel)

theorem no8_1415_632 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 1415 632) : False :=
  sound X (.swap 0 1) h (by decide +kernel)

theorem no8_903_120 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 903 120) : False :=
  sound X (.swap 0 1) h (by decide +kernel)

theorem no8_71_56 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 71 56) : False :=
  sound X (.swap 4 7) h (by decide +kernel)

theorem no8_39_24 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 39 24) : False :=
  sound X (.swap 4 6) h (by decide +kernel)

theorem no8_23_8 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 23 8) : False :=
  sound X (.swap 4 5) h (by decide +kernel)

theorem no8_15_2032 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 15 2032) : False :=
  sound X (.split 11 (.split 12 (.low 1) (.swap 5 7)) (.swap 5 6)) h (by decide +kernel)

theorem no8_1039_3056 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 1039 3056) : False :=
  sound X (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.split 17 (.low 2) (.swap 6 7)) (.split 17 (.split 18 (.split 19 (.split 20 (.split 21 (.low 3) (.mat 16434824)) (.split 21 (.split 22 (.split 23 (.split 24 (.low 4) (.mat 16427208)) (.gap 0 6)) (.swap 2 4)) (.mat 16434824))) (.swap 2 3)) (.swap 1 3)) (.split 18 (.split 19 (.split 20 (.split 21 (.low 3) (.mat 16434824)) (.mat 14599816)) (.swap 2 3)) (.swap 1 3)))) (.split 16 (.split 17 (.split 18 (.split 19 (.split 20 (.split 21 (.low 3) (.swap 6 7)) (.split 21 (.split 22 (.split 23 (.split 24 (.low 4) (.mat 16423120)) (.split 24 (.split 25 (.split 26 (.low 7) (.gap 0 5)) (.gap 0 5)) (.mat 16423120))) (.gap 0 5)) (.split 22 (.split 23 (.split 24 (.low 4) (.mat 16423120)) (.mat 14588112)) (.gap 0 5)))) (.gap 0 5)) (.swap 1 3)) (.swap 1 2)) (.swap 1 2))) (.swap 1 2)) (.swap 1 2)) (.swap 6 7)) h (by decide +kernel)

theorem no8_3087_1008 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 3087 1008) : False :=
  sound X (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.split 17 (.low 2) (.split 18 (.split 19 (.split 20 (.split 21 (.low 3) (.split 22 (.split 23 (.split 24 (.low 4) (.gap 0 7)) (.mat 14592200)) (.mat 12527816))) (.mat 14599816)) (.mat 12535432)) (.swap 1 3))) (.swap 5 6)) (.split 16 (.split 17 (.split 18 (.split 19 (.split 20 (.split 21 (.low 3) (.mat 16205448)) (.split 21 (.split 22 (.split 23 (.split 24 (.low 4) (.mat 16423120)) (.gap 0 6)) (.gap 0 5)) (.mat 16205448))) (.gap 0 5)) (.swap 1 3)) (.split 18 (.split 19 (.split 20 (.split 21 (.low 3) (.mat 16205448)) (.mat 14599816)) (.gap 0 5)) (.swap 1 3))) (.split 17 (.split 18 (.split 19 (.split 20 (.split 21 (.low 3) (.mat 16434824)) (.gap 0 6)) (.gap 0 5)) (.swap 1 3)) (.gap 1 2)))) (.swap 1 2)) (.swap 1 2)) (.split 13 (.split 14 (.split 15 (.split 16 (.split 17 (.low 2) (.swap 5 7)) (.swap 5 6)) (.split 16 (.split 17 (.split 18 (.split 19 (.split 20 (.split 21 (.low 3) (.mat 16205448)) (.mat 14141064)) (.gap 0 5)) (.swap 1 3)) (.gap 1 2)) (.gap 1 2))) (.swap 1 2)) (.swap 1 2))) h (by decide +kernel)

theorem no8_527_496 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 527 496) : False :=
  sound X (.swap 2 4) h (by decide +kernel)

theorem no8_271_240 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 271 240) : False :=
  sound X (.swap 2 3) h (by decide +kernel)

theorem no8_143_524144 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 143 524144) : False :=
  sound X (.split 19 (.split 20 (.split 21 (.low 3) (.swap 5 7)) (.swap 5 6)) (.split 20 (.split 21 (.split 22 (.split 23 (.split 24 (.low 4) (.swap 6 7)) (.split 24 (.split 25 (.split 26 (.low 5) (.mat 16333576)) (.split 26 (.low 7) (.gap 0 5))) (.split 25 (.split 26 (.low 5) (.mat 16333576)) (.mat 14498568)))) (.split 23 (.split 24 (.split 25 (.low 6) (.gap 0 5)) (.swap 3 4)) (.swap 3 4))) (.swap 6 7)) (.split 21 (.split 22 (.split 23 (.split 24 (.low 4) (.split 25 (.split 26 (.low 5) (.mat 16337608)) (.mat 14498568))) (.swap 5 6)) (.split 23 (.split 24 (.split 25 (.split 26 (.low 7) (.gap 0 5)) (.gap 0 5)) (.split 25 (.split 26 (.split 27 (.low 6) (.mat 16071944)) (.gap 0 5)) (.gap 0 5))) (.split 24 (.split 25 (.split 26 (.low 7) (.gap 0 5)) (.gap 0 5)) (.gap 3 4)))) (.split 22 (.split 23 (.split 24 (.low 4) (.swap 5 7)) (.swap 5 6)) (.split 23 (.split 24 (.split 25 (.split 26 (.split 27 (.low 6) (.mat 16071944)) (.gap 0 5)) (.gap 0 5)) (.gap 3 4)) (.gap 3 4)))))) h (by decide +kernel)

theorem no8_262287_262000 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 262287 262000) : False :=
  sound X (.split 19 (.split 20 (.split 21 (.split 22 (.split 23 (.split 24 (.cut 224) (.swap 3 4)) (.swap 3 4)) (.swap 3 4)) (.swap 5 7)) (.swap 5 6)) (.split 20 (.split 21 (.split 22 (.split 23 (.split 24 (.split 25 (.low 6) (.split 26 (.low 7) (.gap 0 5))) (.swap 6 7)) (.split 24 (.split 25 (.split 26 (.low 5) (.mat 16333576)) (.split 26 (.low 7) (.gap 0 5))) (.split 25 (.split 26 (.low 5) (.mat 16333576)) (.mat 14498568)))) (.split 23 (.split 24 (.split 25 (.low 6) (.gap 0 5)) (.swap 3 4)) (.swap 3 4))) (.swap 6 7)) (.split 21 (.split 22 (.split 23 (.split 24 (.split 25 (.split 26 (.low 5) (.mat 16337608)) (.split 26 (.low 7) (.gap 0 5))) (.split 25 (.split 26 (.low 5) (.mat 16337608)) (.mat 14498568))) (.swap 5 6)) (.split 23 (.split 24 (.split 25 (.split 26 (.low 7) (.gap 0 5)) (.gap 0 5)) (.split 25 (.split 26 (.split 27 (.low 6) (.mat 16071944)) (.gap 0 5)) (.gap 0 5))) (.split 24 (.split 25 (.split 26 (.low 7) (.gap 0 5)) (.gap 0 5)) (.high 4)))) (.high 3)))) h (by decide +kernel)

theorem no8_131215_130928 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 131215 130928) : False :=
  sound X (.swap 1 2) h (by decide +kernel)

theorem no8_65679_65392 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 65679 65392) : False :=
  sound X (.swap 1 2) h (by decide +kernel)

end DegFiveSmall
