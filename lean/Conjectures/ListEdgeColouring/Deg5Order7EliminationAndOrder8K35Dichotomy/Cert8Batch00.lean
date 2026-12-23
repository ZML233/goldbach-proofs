import Conjectures.ListEdgeColouring.Deg5Order7EliminationAndOrder8K35Dichotomy.Frame
namespace DegFiveSmall
theorem no8_0_1 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 0 1) : False :=
  sound X (.split 1 (.split 2 (.split 3 (.split 4 (.split 5 (.low 0) (.swap 1 6)) (.swap 1 5)) (.swap 1 4)) (.swap 1 3)) (.swap 1 2)) h (by decide +kernel)

theorem no8_1_2 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 1 2) : False :=
  sound X (.split 2 (.split 3 (.split 4 (.split 5 (.split 6 (.low 0) (.swap 2 7)) (.swap 2 6)) (.swap 2 5)) (.swap 2 4)) (.swap 2 3)) h (by decide +kernel)

theorem no8_3_508 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 3 508) : False :=
  sound X (.split 9 (.split 10 (.split 11 (.split 12 (.low 1) (.swap 3 7)) (.swap 3 6)) (.swap 3 5)) (.swap 3 4)) h (by decide +kernel)

theorem no8_259_32508 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 259 32508) : False :=
  sound X (.split 15 (.split 16 (.split 17 (.low 2) (.swap 4 7)) (.swap 4 6)) (.swap 4 5)) h (by decide +kernel)

theorem no8_16643_1031932 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 16643 1031932) : False :=
  sound X (.split 20 (.split 21 (.low 3) (.swap 5 7)) (.swap 5 6)) h (by decide +kernel)

theorem no8_540931_1556220 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 540931 1556220) : False :=
  sound X (.split 21 (.split 22 (.split 23 (.split 24 (.low 4) (.swap 6 7)) (.split 24 (.split 25 (.split 26 (.low 5) (.mat 16362248)) (.split 26 (.low 7) (.mat 16362248))) (.split 25 (.split 26 (.low 5) (.mat 16362248)) (.mat 14527240)))) (.split 23 (.split 24 (.split 25 (.low 6) (.split 26 (.low 7) (.split 27 (.low 6) (.mat 16129232)))) (.swap 6 7)) (.split 24 (.split 25 (.split 26 (.low 7) (.mat 16362248)) (.split 26 (.low 7) (.mat 16362248))) (.split 25 (.split 26 (.split 27 (.low 6) (.mat 16129232)) (.mat 16362248)) (.mat 14527240))))) (.swap 6 7)) h (by decide +kernel)

theorem no8_1589507_507644 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 1589507 507644) : False :=
  sound X (.split 21 (.split 22 (.split 23 (.split 24 (.low 4) (.split 25 (.split 26 (.low 5) (.mat 16390864)) (.mat 14527240))) (.swap 5 6)) (.split 23 (.split 24 (.split 25 (.split 26 (.low 7) (.mat 16390864)) (.split 26 (.low 7) (.mat 16390864))) (.split 25 (.split 26 (.split 27 (.low 6) (.mat 16129232)) (.mat 16390864)) (.mat 14527240))) (.split 24 (.split 25 (.split 26 (.low 7) (.mat 16390864)) (.split 26 (.low 7) (.mat 16390864))) (.gap 3 4)))) (.split 22 (.split 23 (.split 24 (.low 4) (.swap 5 7)) (.swap 5 6)) (.split 23 (.split 24 (.split 25 (.split 26 (.split 27 (.low 6) (.mat 16129232)) (.mat 16390864)) (.mat 14555856)) (.gap 3 4)) (.gap 3 4)))) h (by decide +kernel)

theorem no8_278787_769788 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 278787 769788) : False :=
  sound X (.split 20 (.split 21 (.split 22 (.split 23 (.split 24 (.cut 224) (.swap 5 7)) (.swap 5 6)) (.split 23 (.split 24 (.split 25 (.low 6) (.split 26 (.low 7) (.split 27 (.low 6) (.mat 16100616)))) (.swap 6 7)) (.split 24 (.split 25 (.split 26 (.low 5) (.mat 16362248)) (.split 26 (.low 7) (.mat 16362248))) (.high 4)))) (.swap 5 7)) (.swap 5 6)) h (by decide +kernel)

theorem no8_803075_245500 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 803075 245500) : False :=
  sound X (.split 20 (.split 21 (.split 22 (.split 23 (.split 24 (.split 25 (.low 6) (.split 26 (.low 7) (.split 27 (.low 6) (.mat 16129232)))) (.swap 6 7)) (.split 24 (.split 25 (.split 26 (.low 5) (.mat 16362248)) (.split 26 (.low 7) (.mat 16362248))) (.split 25 (.split 26 (.low 5) (.mat 16362248)) (.mat 14527240)))) (.split 23 (.split 24 (.split 25 (.low 6) (.split 26 (.low 7) (.split 27 (.low 6) (.mat 16129232)))) (.swap 6 7)) (.split 24 (.split 25 (.split 26 (.low 7) (.mat 16362248)) (.split 26 (.low 7) (.mat 16362248))) (.high 4)))) (.swap 6 7)) (.split 21 (.split 22 (.split 23 (.split 24 (.split 25 (.split 26 (.low 5) (.mat 16390864)) (.split 26 (.low 7) (.mat 16390864))) (.split 25 (.split 26 (.low 5) (.mat 16390864)) (.mat 14527240))) (.swap 5 6)) (.split 23 (.split 24 (.split 25 (.split 26 (.low 7) (.mat 16390864)) (.split 26 (.low 7) (.mat 16390864))) (.split 25 (.split 26 (.split 27 (.low 6) (.mat 16129232)) (.mat 16390864)) (.mat 14527240))) (.split 24 (.split 25 (.split 26 (.low 7) (.mat 16390864)) (.split 26 (.low 7) (.mat 16390864))) (.high 4)))) (.high 3))) h (by decide +kernel)

theorem no8_147715_114428 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 147715 114428) : False :=
  sound X (.swap 5 7) h (by decide +kernel)

theorem no8_82179_48892 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 82179 48892) : False :=
  sound X (.swap 5 6) h (by decide +kernel)

theorem no8_49411_474876 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 49411 474876) : False :=
  sound X (.split 19 (.split 20 (.split 21 (.low 3) (.swap 6 7)) (.split 21 (.split 22 (.split 23 (.split 24 (.low 4) (.mat 16423120)) (.split 24 (.split 25 (.split 26 (.low 5) (.mat 16390864)) (.split 26 (.low 7) (.mat 16390864))) (.mat 16423120))) (.split 23 (.split 24 (.split 25 (.split 26 (.low 7) (.mat 16390864)) (.swap 4 5)) (.mat 16423120)) (.split 24 (.split 25 (.split 26 (.low 7) (.mat 16390864)) (.split 26 (.low 7) (.mat 16390864))) (.mat 16423120)))) (.split 22 (.split 23 (.split 24 (.low 4) (.mat 16423120)) (.mat 14588112)) (.split 23 (.split 24 (.split 25 (.split 26 (.split 27 (.low 6) (.mat 16100616)) (.mat 16390864)) (.mat 14555856)) (.mat 16423120)) (.mat 14588112))))) (.swap 4 5)) h (by decide +kernel)

theorem no8_311555_737020 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 311555 737020) : False :=
  sound X (.split 20 (.split 21 (.split 22 (.split 23 (.split 24 (.split 25 (.low 6) (.split 26 (.low 7) (.split 27 (.low 6) (.mat 15899856)))) (.swap 6 7)) (.split 24 (.split 25 (.split 26 (.low 5) (.mat 16362248)) (.split 26 (.low 7) (.mat 16362248))) (.split 25 (.split 26 (.low 5) (.mat 16362248)) (.mat 14527240)))) (.split 23 (.split 24 (.split 25 (.low 6) (.split 26 (.low 7) (.split 27 (.low 6) (.mat 15899856)))) (.swap 6 7)) (.split 24 (.split 25 (.split 26 (.low 7) (.mat 16362248)) (.split 26 (.low 7) (.mat 16362248))) (.high 4)))) (.swap 6 7)) (.split 21 (.split 22 (.split 23 (.split 24 (.split 25 (.split 26 (.low 5) (.mat 16390864)) (.split 26 (.low 7) (.mat 16390864))) (.mat 16423120)) (.split 24 (.split 25 (.split 26 (.low 5) (.mat 16390864)) (.split 26 (.low 7) (.mat 16390864))) (.mat 16423120))) (.split 23 (.split 24 (.split 25 (.split 26 (.low 7) (.mat 16390864)) (.split 26 (.low 7) (.gap 3 5))) (.mat 16423120)) (.split 24 (.split 25 (.split 26 (.low 7) (.mat 16390864)) (.split 26 (.low 7) (.gap 3 5))) (.high 4)))) (.gap 2 3))) h (by decide +kernel)

theorem no8_835843_212732 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 835843 212732) : False :=
  sound X (.split 20 (.split 21 (.split 22 (.split 23 (.split 24 (.split 25 (.low 6) (.swap 4 5)) (.swap 6 7)) (.split 24 (.split 25 (.split 26 (.low 7) (.mat 16362248)) (.split 26 (.low 7) (.gap 4 5))) (.split 25 (.split 26 (.split 27 (.low 6) (.mat 16129232)) (.gap 4 5)) (.gap 4 5)))) (.split 23 (.split 24 (.split 25 (.low 6) (.swap 4 5)) (.swap 6 7)) (.split 24 (.split 25 (.split 26 (.low 7) (.mat 16362248)) (.split 26 (.low 7) (.high 5))) (.high 4)))) (.gap 2 3)) (.gap 2 3)) h (by decide +kernel)

theorem no8_180483_81660 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 180483 81660) : False :=
  sound X (.swap 6 7) h (by decide +kernel)

theorem no8_114947_16124 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 114947 16124) : False :=
  sound X (.split 17 (.split 18 (.split 19 (.split 20 (.split 21 (.low 3) (.split 22 (.split 23 (.split 24 (.low 4) (.split 25 (.split 26 (.low 5) (.gap 2 7)) (.mat 14555856))) (.mat 14588112)) (.mat 12523728))) (.swap 4 6)) (.swap 4 5)) (.split 19 (.split 20 (.split 21 (.split 22 (.split 23 (.split 24 (.split 25 (.split 26 (.low 5) (.mat 15932112)) (.split 26 (.low 7) (.mat 15932112))) (.split 25 (.split 26 (.low 5) (.mat 15932112)) (.mat 14527240))) (.swap 5 6)) (.split 23 (.split 24 (.split 25 (.split 26 (.low 7) (.mat 15932112)) (.split 26 (.low 7) (.mat 15932112))) (.split 25 (.split 26 (.split 27 (.low 6) (.mat 15899856)) (.mat 15932112)) (.mat 14527240))) (.split 24 (.split 25 (.split 26 (.low 7) (.mat 15932112)) (.split 26 (.low 7) (.mat 15932112))) (.high 4)))) (.gap 2 3)) (.gap 2 3)) (.gap 2 3))) (.high 2)) h (by decide +kernel)

end DegFiveSmall
